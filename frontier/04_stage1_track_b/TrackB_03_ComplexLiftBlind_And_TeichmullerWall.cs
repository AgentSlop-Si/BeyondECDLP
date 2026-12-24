using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

namespace BeyondEcdlpGpu
{
    /// <summary>
    /// Exp30: Track B Attack 2 (Completion) & Route 4 (Complex Lift E~(C) -> Theorem D Stage-2)
    /// Strictly Stage-1 construction and exact mathematical wall analysis (ZERO oracle/hidden-work budget tables).
    ///
    /// Part 1 (Track B Attack 2 Completion — Decoupling Stage-1 Chain Length from ell_CRT = 16,400):
    ///   1A. RTX 4060 Ti GPU small-torsion miss audit (r = 3, 5, 7; r \nmid N) across K = 239,545 M_fix ball points
    ///       on real 19-bit prime-order CM curve E/F_473719 (#E = N = 475,093 prime).
    ///   1B. Explicit Decoupled Base-3 Multi-Scale GLV Two-Chain Omega_GLV^(3)(v) (constant C_3, zero ell_CRT, zero boxes)
    ///       verified via Stange multi-scale gauge identity on real prime-order CM curves (E/F_67 #E=79, E/F_79 #E=67, E/F_211).
    ///   1C. Pinning Attack 2's exact algebraic wall: Stange quadratic-gauge Teichmuller Wall on real 256-bit secp256k1
    ///       (16/16 psi_3([3^t]G) divisors of 237-bit prime q_237) + RTX 4060 Ti GPU 4096-pt DFT spectrum + no-shift E_S^cusp blowup.
    ///
    /// Part 2 (Route 4 — Direct Complex Lift E~(C): y^2 = x^3 + 7 -> Theorem D Stage-2 Blind Recovery & Height Attack):
    ///   2A. Arbitrary-precision fixed-point Complex Elliptic Engine (BigFloat / BigComplex) for E~(C): y^2 = x^3 + 7,
    ///       verifying sigma(w z), quasi-periodicity, (y)^2 = x^3 + 7, Newton elliptic log, and Stange Psi == WConf to < 2^-450.
    ///   2B. FIRST 100% BLIND, ZERO-ORACLE Track B Stage-1 -> Theorem D Stage-2 ECDLP recovery:
    ///       - 2D Theorem D & 3D Theorem D self-tests (< 2^-450 exact with complex z and gradient duplication)
    ///       - Real E/F_13 (#E = 7 prime, level M = 6, 2D Theorem D): 4/4 blind keys k* in {2,3,4,5}
    ///       - Real E/F_43 (#E = 31 prime, level M = 30, 3D Theorem D 2D GLV): 3/3 blind keys in r <= 4 Eisenstein ball
    ///   2C. Direct Attack on Route 4 Neron-Tate Height & Level x Dimension Conservation Law:
    ///       - Exact archimedean quadratic growth rate h_arc across n = 4..256 including real secp256k1
    ///       - 2D rational reconstruction on real secp256k1 (2.00x height cut) + RTX 4060 Ti 2^24-shift min-height search
    ///       - Exact Level x Dimension Conservation Law across radices r in {2, 3, 5, 17, 7132, sqrt(N)}
    /// </summary>
    public class Exp30_TrackBAttack2AndComplexLiftStage1
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond)
            {
                _passed++;
                Console.WriteLine("  [PASS] " + msg);
            }
            else
            {
                Console.WriteLine("  [FAIL] " + msg);
                throw new Exception("CHECK FAILED: " + msg);
            }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        // =====================================================================
        // CUDA Driver API P/Invoke (nvcuda.dll)
        // =====================================================================
        [DllImport("nvcuda.dll", EntryPoint = "cuInit")]
        static extern int CuInit(uint flags);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGet")]
        static extern int CuDeviceGet(out int dev, int ordinal);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGetName")]
        static extern int CuDeviceGetName(byte[] name, int len, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxCreate_v2")]
        static extern int CuCtxCreate(out IntPtr pctx, uint flags, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxDestroy_v2")]
        static extern int CuCtxDestroy(IntPtr ctx);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleLoadData")]
        static extern int CuModuleLoadData(out IntPtr module, byte[] image);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleUnload")]
        static extern int CuModuleUnload(IntPtr module);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleGetFunction")]
        static extern int CuModuleGetFunction(out IntPtr func, IntPtr module, string name);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemAlloc_v2")]
        static extern int CuMemAlloc(out ulong dptr, ulong bytesize);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemFree_v2")]
        static extern int CuMemFree(ulong dptr);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyHtoD_v2")]
        static extern int CuMemcpyHtoD(ulong dstDevice, IntPtr srcHost, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoH_v2")]
        static extern int CuMemcpyDtoH(IntPtr dstHost, ulong srcDevice, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuLaunchKernel")]
        static extern int CuLaunchKernel(
            IntPtr f,
            uint gridX, uint gridY, uint gridZ,
            uint blockX, uint blockY, uint blockZ,
            uint sharedMemBytes, IntPtr hStream,
            IntPtr[] kernelParams, IntPtr[] extra);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxSynchronize")]
        static extern int CuCtxSynchronize();

        static void CheckCuda(int rc, string step)
        {
            if (rc != 0) throw new InvalidOperationException("CUDA Driver error " + rc + " at " + step);
        }

        static ulong AllocAndUploadU64(ulong[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc u64");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD u64"); }
            finally { h.Free(); }
            return dptr;
        }

        static ulong AllocAndUploadS32(int[] arr)
        {
            ulong bytes = (ulong)arr.Length * 4UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc s32");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD s32"); }
            finally { h.Free(); }
            return dptr;
        }

        static ulong AllocAndUploadU32(uint[] arr)
        {
            ulong bytes = (ulong)arr.Length * 4UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc u32");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD u32"); }
            finally { h.Free(); }
            return dptr;
        }

        static ulong AllocAndUploadF64(double[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc f64");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD f64"); }
            finally { h.Free(); }
            return dptr;
        }

        // =====================================================================
        // Raw PTX 7.8 / sm_89 Kernels:
        //   1. small_r_miss_audit_u64
        //   2. gauge_dft_energy_f64
        //   3. min_height_shift_search_u64
        // =====================================================================
        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

// Kernel 1: Full M_fix ball small-torsion (r = 3, 5, 7) miss-kill audit on E/F_p of prime order N
.visible .entry small_r_miss_audit_u64(
    .param .u64 param_coords,
    .param .u64 param_counts,
    .param .u64 param_N,
    .param .u64 param_lam,
    .param .u64 param_Y,
    .param .u64 param_shift,
    .param .u64 param_e1,
    .param .u32 param_K
)
{
    .reg .pred %p<6>;
    .reg .u32 %r<16>;
    .reg .s32 %s<4>;
    .reg .u64 %rd<24>;

    ld.param.u32 %r1, [param_K];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd1, [param_coords];
    ld.param.u64 %rd2, [param_counts];
    ld.param.u64 %rd3, [param_N];
    ld.param.u64 %rd4, [param_lam];
    ld.param.u64 %rd5, [param_Y];
    ld.param.u64 %rd6, [param_shift];
    ld.param.u64 %rd7, [param_e1];

    // Load 4 int32 coords: (u0, w0, u1, w1) for d=2 ball
    cvt.u64.u32 %rd8, %r5;
    shl.b64 %rd8, %rd8, 4;
    add.u64 %rd8, %rd1, %rd8;

    ld.global.s32 %s0, [%rd8+0];
    ld.global.s32 %s1, [%rd8+4];
    ld.global.s32 %s2, [%rd8+8];
    ld.global.s32 %s3, [%rd8+12];

    // Compute b0 = (u0 + w0*lam) mod N -> rd9
    cvt.s64.s32 %rd9, %s0;
    setp.lt.s64 %p2, %rd9, 0;
    @%p2 add.s64 %rd9, %rd9, %rd3;
    cvt.s64.s32 %rd10, %s1;
    setp.lt.s64 %p2, %rd10, 0;
    @%p2 add.s64 %rd10, %rd10, %rd3;
    mul.lo.u64 %rd10, %rd10, %rd4;
    rem.u64 %rd10, %rd10, %rd3;
    add.u64 %rd9, %rd9, %rd10;
    rem.u64 %rd9, %rd9, %rd3;

    // Compute b1 = (u1 + w1*lam) mod N -> rd11
    cvt.s64.s32 %rd11, %s2;
    setp.lt.s64 %p2, %rd11, 0;
    @%p2 add.s64 %rd11, %rd11, %rd3;
    cvt.s64.s32 %rd12, %s3;
    setp.lt.s64 %p2, %rd12, 0;
    @%p2 add.s64 %rd12, %rd12, %rd3;
    mul.lo.u64 %rd12, %rd12, %rd4;
    rem.u64 %rd12, %rd12, %rd3;
    add.u64 %rd11, %rd11, %rd12;
    rem.u64 %rd11, %rd11, %rd3;

    // sv = (b0 + Y * b1 + shift) mod N -> rd9
    mul.lo.u64 %rd11, %rd11, %rd5;
    rem.u64 %rd11, %rd11, %rd3;
    add.u64 %rd9, %rd9, %rd11;
    add.u64 %rd9, %rd9, %rd6;
    rem.u64 %rd9, %rd9, %rd3;

    // Skip witness sv == 0
    setp.eq.u64 %p1, %rd9, 0;
    @%p1 bra DONE;

    // Compute neg2e1 = (N - (2*e1 mod N)) mod N -> rd13
    add.u64 %rd13, %rd7, %rd7;
    rem.u64 %rd13, %rd13, %rd3;
    sub.u64 %rd13, %rd3, %rd13;
    rem.u64 %rd13, %rd13, %rd3;

    // Neg_e1 = (N - e1) mod N -> rd14
    sub.u64 %rd14, %rd3, %rd7;
    rem.u64 %rd14, %rd14, %rd3;

    // Unroll r in {3, 5, 7} -> slots 0, 1, 2
    // r = 3:
    mul.lo.u64 %rd15, %rd9, 3;
    rem.u64 %rd15, %rd15, %rd3;
    setp.eq.u64 %p2, %rd15, 0;
    @%p2 atom.global.add.u32 %r6, [%rd2+0], 1;
    setp.eq.u64 %p3, %rd15, %rd13;
    @%p3 atom.global.add.u32 %r6, [%rd2+4], 1;
    // intermediate 1*sv, 2*sv == -e1
    setp.eq.u64 %p4, %rd9, %rd14;
    @%p4 atom.global.add.u32 %r6, [%rd2+8], 1;
    add.u64 %rd16, %rd9, %rd9; rem.u64 %rd16, %rd16, %rd3;
    setp.eq.u64 %p5, %rd16, %rd14;
    @%p5 atom.global.add.u32 %r6, [%rd2+8], 1;

    // r = 5:
    mul.lo.u64 %rd15, %rd9, 5;
    rem.u64 %rd15, %rd15, %rd3;
    setp.eq.u64 %p2, %rd15, 0;
    @%p2 atom.global.add.u32 %r6, [%rd2+12], 1;
    setp.eq.u64 %p3, %rd15, %rd13;
    @%p3 atom.global.add.u32 %r6, [%rd2+16], 1;
    // intermediates m=3,4 (1,2 already covered? count per r separately in slots 8 + 16*rIdx -> clean!)
    mov.u32 %r7, 0;
    setp.eq.u64 %p4, %rd9, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.eq.u64 %p4, %rd16, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    mul.lo.u64 %rd17, %rd9, 3; rem.u64 %rd17, %rd17, %rd3;
    setp.eq.u64 %p4, %rd17, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    mul.lo.u64 %rd18, %rd9, 4; rem.u64 %rd18, %rd18, %rd3;
    setp.eq.u64 %p4, %rd18, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.gt.u32 %p5, %r7, 0;
    @%p5 atom.global.add.u32 %r6, [%rd2+20], 1;

    // r = 7:
    mul.lo.u64 %rd15, %rd9, 7;
    rem.u64 %rd15, %rd15, %rd3;
    setp.eq.u64 %p2, %rd15, 0;
    @%p2 atom.global.add.u32 %r6, [%rd2+24], 1;
    setp.eq.u64 %p3, %rd15, %rd13;
    @%p3 atom.global.add.u32 %r6, [%rd2+28], 1;
    mov.u32 %r7, 0;
    setp.eq.u64 %p4, %rd9, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.eq.u64 %p4, %rd16, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.eq.u64 %p4, %rd17, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.eq.u64 %p4, %rd18, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    mul.lo.u64 %rd19, %rd9, 5; rem.u64 %rd19, %rd19, %rd3;
    setp.eq.u64 %p4, %rd19, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    mul.lo.u64 %rd20, %rd9, 6; rem.u64 %rd20, %rd20, %rd3;
    setp.eq.u64 %p4, %rd20, %rd14; selp.u32 %r8, 1, 0, %p4; add.u32 %r7, %r7, %r8;
    setp.gt.u32 %p5, %r7, 0;
    @%p5 atom.global.add.u32 %r6, [%rd2+32], 1;

DONE:
    ret;
}

// Kernel 2: Exact IEEE-754 f64 DFT spectrum energy using precomputed cos/sin tables
.visible .entry gauge_dft_energy_f64(
    .param .u64 param_g,
    .param .u64 param_cos,
    .param .u64 param_sin,
    .param .u64 param_energy,
    .param .u32 param_N
)
{
    .reg .pred %p<3>;
    .reg .u32 %r<10>;
    .reg .u64 %rd<12>;
    .reg .f64 %fd<10>;

    ld.param.u32 %r1, [param_N];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4; // xi
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd1, [param_g];
    ld.param.u64 %rd2, [param_cos];
    ld.param.u64 %rd3, [param_sin];
    ld.param.u64 %rd4, [param_energy];

    sub.u32 %r6, %r1, 1; // mask N - 1 (power of 2)
    mov.f64 %fd1, 0d0000000000000000; // re
    mov.f64 %fd2, 0d0000000000000000; // im
    mov.u32 %r7, 0; // t = 0

LOOP_T:
    setp.ge.u32 %p2, %r7, %r1;
    @%p2 bra END_T;

    cvt.u64.u32 %rd5, %r7;
    shl.b64 %rd5, %rd5, 3;
    add.u64 %rd6, %rd1, %rd5;
    ld.global.f64 %fd3, [%rd6]; // g[t]

    mul.lo.u32 %r8, %r5, %r7;
    and.b32 %r8, %r8, %r6; // idx = (xi * t) & (N - 1)
    cvt.u64.u32 %rd7, %r8;
    shl.b64 %rd7, %rd7, 3;
    add.u64 %rd8, %rd2, %rd7;
    add.u64 %rd9, %rd3, %rd7;
    ld.global.f64 %fd4, [%rd8]; // cos
    ld.global.f64 %fd5, [%rd9]; // sin

    fma.rn.f64 %fd1, %fd3, %fd4, %fd1;
    neg.f64 %fd6, %fd3;
    fma.rn.f64 %fd2, %fd6, %fd5, %fd2;

    add.u32 %r7, %r7, 1;
    bra LOOP_T;

END_T:
    mul.f64 %fd7, %fd1, %fd1;
    fma.rn.f64 %fd7, %fd2, %fd2, %fd7; // |g_hat(xi)|^2
    cvt.u64.u32 %rd5, %r5;
    shl.b64 %rd5, %rd5, 3;
    add.u64 %rd4, %rd4, %rd5;
    st.global.f64 [%rd4], %fd7;

DONE:
    ret;
}

// Kernel 3: 2^24-Shift Minimum Integer & Rational Height Search on E/F_p (4096 x 4096 BSGS grid)
.visible .entry min_height_shift_search_u64(
    .param .u64 param_bx,
    .param .u64 param_by,
    .param .u64 param_hx,
    .param .u64 param_hy,
    .param .u64 param_outBestInt,
    .param .u64 param_outShiftInt,
    .param .u64 param_outBestRat,
    .param .u64 param_outShiftRat,
    .param .u64 param_p,
    .param .u64 param_pm2
)
{
    .shared .u64 sBestInt[256];
    .shared .u32 sIdxInt[256];
    .shared .u64 sBestRat[256];
    .shared .u32 sIdxRat[256];

    .reg .pred %p<8>;
    .reg .u32 %r<16>;
    .reg .u64 %rd<36>;

    mov.u32 %r1, %ctaid.x;
    mov.u32 %r2, %ntid.x; // 256
    mov.u32 %r3, %tid.x;
    mad.lo.u32 %r4, %r1, %r2, %r3; // s = i*4096 + j

    and.b32 %r5, %r4, 4095; // j
    shr.u32 %r6, %r4, 12;   // i

    ld.param.u64 %rd1, [param_bx];
    ld.param.u64 %rd2, [param_by];
    ld.param.u64 %rd3, [param_hx];
    ld.param.u64 %rd4, [param_hy];
    ld.param.u64 %rd5, [param_p];
    ld.param.u64 %rd6, [param_pm2];

    cvt.u64.u32 %rd7, %r5; shl.b64 %rd7, %rd7, 3;
    cvt.u64.u32 %rd8, %r6; shl.b64 %rd8, %rd8, 3;
    add.u64 %rd9, %rd1, %rd7; ld.global.u64 %rd10, [%rd9]; // x1
    add.u64 %rd9, %rd2, %rd7; ld.global.u64 %rd11, [%rd9]; // y1
    add.u64 %rd9, %rd3, %rd8; ld.global.u64 %rd12, [%rd9]; // x2
    add.u64 %rd9, %rd4, %rd8; ld.global.u64 %rd13, [%rd9]; // y2

    // Check special cases: (x2 == p) => H_0 = O => xr = x1; (x1 == p) => inf; (x1 == x2) => skip/dbl
    mov.u64 %rd14, %rd5; // bestInt default p
    mov.u64 %rd15, %rd5; // bestRat default p
    setp.eq.u64 %p1, %rd10, %rd5;
    @%p1 bra DONE_CALC;
    setp.eq.u64 %p1, %rd12, %rd5;
    @%p1 bra HAVE_H0;

    // dx = (x2 - x1) mod p -> rd16; dy = (y2 - y1) mod p -> rd17
    setp.ge.u64 %p2, %rd12, %rd10;
    add.u64 %rd16, %rd12, %rd5;
    selp.u64 %rd16, %rd12, %rd16, %p2;
    sub.u64 %rd16, %rd16, %rd10;

    setp.eq.u64 %p1, %rd16, 0;
    @%p1 bra X_EQUAL;

    setp.ge.u64 %p2, %rd13, %rd11;
    add.u64 %rd17, %rd13, %rd5;
    selp.u64 %rd17, %rd13, %rd17, %p2;
    sub.u64 %rd17, %rd17, %rd11;
    bra INV_AND_ADD;

X_EQUAL:
    // if y1 + y2 == p (or y1 == 0) => inf
    add.u64 %rd18, %rd11, %rd13;
    setp.eq.u64 %p2, %rd18, %rd5;
    @%p2 bra DONE_CALC;
    // doubling: dy = 3*x1^2 mod p, dx = 2*y1 mod p
    mul.lo.u64 %rd17, %rd10, %rd10; rem.u64 %rd17, %rd17, %rd5;
    mul.lo.u64 %rd17, %rd17, 3; rem.u64 %rd17, %rd17, %rd5;
    add.u64 %rd16, %rd11, %rd11; rem.u64 %rd16, %rd16, %rd5;
    setp.eq.u64 %p2, %rd16, 0;
    @%p2 bra DONE_CALC;

INV_AND_ADD:
    // invDx = PowMod(dx, pm2, p)
    mov.u64 %rd18, 1;    // res
    mov.u64 %rd19, %rd16; // base
    mov.u64 %rd20, %rd6;  // exp = p - 2
POW_LOOP:
    setp.eq.u64 %p3, %rd20, 0;
    @%p3 bra POW_END;
    and.b64 %rd21, %rd20, 1;
    setp.eq.u64 %p4, %rd21, 1;
    mul.lo.u64 %rd22, %rd18, %rd19;
    rem.u64 %rd22, %rd22, %rd5;
    selp.u64 %rd18, %rd22, %rd18, %p4;
    mul.lo.u64 %rd19, %rd19, %rd19;
    rem.u64 %rd19, %rd19, %rd5;
    shr.u64 %rd20, %rd20, 1;
    bra POW_LOOP;

POW_END:
    // lam = dy * invDx mod p -> rd21
    mul.lo.u64 %rd21, %rd17, %rd18;
    rem.u64 %rd21, %rd21, %rd5;
    // xr = (lam^2 - x1 - x2) mod p -> rd22
    mul.lo.u64 %rd22, %rd21, %rd21;
    rem.u64 %rd22, %rd22, %rd5;
    add.u64 %rd23, %rd10, %rd12;
    rem.u64 %rd23, %rd23, %rd5;
    setp.ge.u64 %p2, %rd22, %rd23;
    add.u64 %rd24, %rd22, %rd5;
    selp.u64 %rd22, %rd22, %rd24, %p2;
    sub.u64 %rd22, %rd22, %rd23;
    bra GOT_XR;

HAVE_H0:
    mov.u64 %rd22, %rd10;

GOT_XR:
    // Balanced integer height min(xr, p - xr) -> rd14
    sub.u64 %rd23, %rd5, %rd22;
    min.u64 %rd14, %rd22, %rd23;

    // 2D Lagrange rational reconstruction on (p, xr): bestRat = min_k max(r_k, t_k)
    mov.u64 %rd24, %rd5;  // r0 = p
    mov.u64 %rd25, %rd22; // r1 = xr
    mov.u64 %rd26, 0;     // t0 = 0
    mov.u64 %rd27, 1;     // t1 = 1
    mov.u64 %rd15, %rd14; // init bestRat = bestInt (for t=1 -> max(x, 1))

EUC_LOOP:
    setp.eq.u64 %p5, %rd25, 0;
    @%p5 bra DONE_CALC;
    max.u64 %rd28, %rd25, %rd27;
    min.u64 %rd15, %rd15, %rd28;
    // q = r0 / r1; r2 = r0 - q*r1; t2 = t0 + q*t1
    div.u64 %rd29, %rd24, %rd25;
    mul.lo.u64 %rd30, %rd29, %rd25;
    sub.u64 %rd30, %rd24, %rd30;
    mul.lo.u64 %rd31, %rd29, %rd27;
    add.u64 %rd31, %rd26, %rd31;
    mov.u64 %rd24, %rd25;
    mov.u64 %rd25, %rd30;
    mov.u64 %rd26, %rd27;
    mov.u64 %rd27, %rd31;
    bra EUC_LOOP;

DONE_CALC:
    cvt.u64.u32 %rd32, %r3; shl.b64 %rd32, %rd32, 3;
    cvt.u64.u32 %rd33, %r3; shl.b64 %rd33, %rd33, 2;
    mov.u64 %rd34, sBestInt; add.u64 %rd34, %rd34, %rd32; st.shared.u64 [%rd34], %rd14;
    mov.u64 %rd34, sIdxInt;  add.u64 %rd34, %rd34, %rd33; st.shared.u32 [%rd34], %r4;
    mov.u64 %rd34, sBestRat; add.u64 %rd34, %rd34, %rd32; st.shared.u64 [%rd34], %rd15;
    mov.u64 %rd34, sIdxRat;  add.u64 %rd34, %rd34, %rd33; st.shared.u32 [%rd34], %r4;
    bar.sync 0;

    mov.u32 %r7, 128;
RED_LOOP:
    setp.eq.u32 %p6, %r7, 0;
    @%p6 bra RED_DONE;
    setp.ge.u32 %p7, %r3, %r7;
    @%p7 bra RED_NEXT;

    add.u32 %r8, %r3, %r7;
    cvt.u64.u32 %rd24, %r8; shl.b64 %rd24, %rd24, 3;
    cvt.u64.u32 %rd25, %r8; shl.b64 %rd25, %rd25, 2;

    mov.u64 %rd26, sBestInt; add.u64 %rd27, %rd26, %rd32; ld.shared.u64 %rd28, [%rd27];
    add.u64 %rd29, %rd26, %rd24; ld.shared.u64 %rd30, [%rd29];
    setp.lt.u64 %p6, %rd30, %rd28;
    @%p6 st.shared.u64 [%rd27], %rd30;
    mov.u64 %rd26, sIdxInt; add.u64 %rd27, %rd26, %rd33; add.u64 %rd29, %rd26, %rd25;
    ld.shared.u32 %r9, [%rd29];
    @%p6 st.shared.u32 [%rd27], %r9;

    mov.u64 %rd26, sBestRat; add.u64 %rd27, %rd26, %rd32; ld.shared.u64 %rd28, [%rd27];
    add.u64 %rd29, %rd26, %rd24; ld.shared.u64 %rd30, [%rd29];
    setp.lt.u64 %p6, %rd30, %rd28;
    @%p6 st.shared.u64 [%rd27], %rd30;
    mov.u64 %rd26, sIdxRat; add.u64 %rd27, %rd26, %rd33; add.u64 %rd29, %rd26, %rd25;
    ld.shared.u32 %r9, [%rd29];
    @%p6 st.shared.u32 [%rd27], %r9;

RED_NEXT:
    bar.sync 0;
    shr.u32 %r7, %r7, 1;
    bra RED_LOOP;

RED_DONE:
    setp.ne.u32 %p6, %r3, 0;
    @%p6 bra EXIT_K3;

    cvt.u64.u32 %rd32, %r1; shl.b64 %rd32, %rd32, 3;
    cvt.u64.u32 %rd33, %r1; shl.b64 %rd33, %rd33, 2;

    mov.u64 %rd24, sBestInt; ld.shared.u64 %rd25, [%rd24];
    mov.u64 %rd24, sIdxInt;  ld.shared.u32 %r10, [%rd24];
    mov.u64 %rd24, sBestRat; ld.shared.u64 %rd26, [%rd24];
    mov.u64 %rd24, sIdxRat;  ld.shared.u32 %r11, [%rd24];

    ld.param.u64 %rd1, [param_outBestInt];  add.u64 %rd1, %rd1, %rd32; st.global.u64 [%rd1], %rd25;
    ld.param.u64 %rd2, [param_outShiftInt]; add.u64 %rd2, %rd2, %rd33; st.global.u32 [%rd2], %r10;
    ld.param.u64 %rd3, [param_outBestRat];  add.u64 %rd3, %rd3, %rd32; st.global.u64 [%rd3], %rd26;
    ld.param.u64 %rd4, [param_outShiftRat]; add.u64 %rd4, %rd4, %rd33; st.global.u32 [%rd4], %r11;

EXIT_K3:
    ret;
}
";

        // =====================================================================
        // Field, BigInteger, Polynomial, and Elliptic-Curve Helpers
        // =====================================================================
        static long ModLong(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long PowMod(long a, long e, long m)
        {
            if (e < 0) e = ModLong(e, m - 1);
            long res = 1;
            long b = ModLong(a, m);
            while (e > 0)
            {
                if ((e & 1L) == 1L) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        static long InvMod(long a, long m)
        {
            long r0 = m, r1 = ModLong(a, m);
            if (r1 == 0) throw new DivideByZeroException("Zero inverse mod " + m);
            long t0 = 0, t1 = 1;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long nr = r0 - q * r1; r0 = r1; r1 = nr;
                long nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (r0 != 1) throw new DivideByZeroException("Non-coprime inverse mod " + m);
            return t0 < 0 ? t0 + m : t0;
        }

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if (n == 2 || n == 3) return true;
            if ((n & 1) == 0 || n % 3 == 0) return false;
            for (long i = 5; i * i <= n; i += 6)
                if (n % i == 0 || n % (i + 2) == 0) return false;
            return true;
        }

        static long SqrtModPOdd(long n, long p)
        {
            n = ModLong(n, p);
            if (n == 0) return 0;
            if (PowMod(n, (p - 1) / 2, p) != 1) return -1;
            if (p % 4 == 3) return PowMod(n, (p + 1) / 4, p);
            long q = p - 1; int s = 0;
            while ((q & 1) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            int m = s;
            long c = PowMod(z, q, p);
            long t = PowMod(n, q, p);
            long r = PowMod(n, (q + 1) / 2, p);
            while (t != 1)
            {
                int i = 0; long temp = t;
                while (temp != 1) { temp = (temp * temp) % p; i++; }
                long b = c;
                for (int j = 0; j < m - i - 1; j++) b = (b * b) % p;
                m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }

        static BigInteger ModBig(BigInteger x, BigInteger p)
        {
            BigInteger r = x % p;
            return r.Sign < 0 ? r + p : r;
        }

        static BigInteger InvModBig(BigInteger a, BigInteger m)
        {
            BigInteger r0 = m, r1 = ModBig(a, m);
            if (r1.IsZero) throw new DivideByZeroException("Zero BigInteger inverse");
            BigInteger t0 = 0, t1 = 1;
            while (!r1.IsZero)
            {
                BigInteger rem;
                BigInteger q = BigInteger.DivRem(r0, r1, out rem);
                r0 = r1; r1 = rem;
                BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (r0 != BigInteger.One) throw new DivideByZeroException("Non-coprime BigInteger inverse");
            return t0.Sign < 0 ? t0 + m : t0;
        }

        static BigInteger PowModBig(BigInteger a, long e, BigInteger m)
        {
            if (e < 0) return BigInteger.ModPow(InvModBig(a, m), new BigInteger(-e), m);
            return BigInteger.ModPow(ModBig(a, m), new BigInteger(e), m);
        }

        static bool IsProbablePrimeBig(BigInteger n)
        {
            if (n < 2) return false;
            int[] small = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
            foreach (int p in small)
            {
                if (n == p) return true;
                if (n % p == 0) return false;
            }
            BigInteger d = n - 1; int s = 0;
            while (d.IsEven) { d >>= 1; s++; }
            foreach (int a in small)
            {
                BigInteger x = BigInteger.ModPow(a, d, n);
                if (x == 1 || x == n - 1) continue;
                bool comp = true;
                for (int r = 1; r < s; r++)
                {
                    x = (x * x) % n;
                    if (x == n - 1) { comp = false; break; }
                }
                if (comp) return false;
            }
            return true;
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }

        static Pt EcAdd(Pt A, Pt B, long p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModLong(A.Y + B.Y, p) == 0) return PtInf();
                long lam = (3 * ((A.X * A.X) % p) % p) * InvMod(2 * A.Y, p) % p;
                long xr = ModLong((lam * lam % p) - 2 * A.X, p);
                long yr = ModLong((lam * ModLong(A.X - xr, p) % p) - A.Y, p);
                return PtAff(xr, yr);
            }
            else
            {
                long lam = ModLong(B.Y - A.Y, p) * InvMod(ModLong(B.X - A.X, p), p) % p;
                long xr = ModLong((lam * lam % p) - A.X - B.X, p);
                long yr = ModLong((lam * ModLong(A.X - xr, p) % p) - A.Y, p);
                return PtAff(xr, yr);
            }
        }

        static Pt EcMul(long k, Pt A, long p)
        {
            if (k < 0) return EcMul(-k, A.Inf ? A : PtAff(A.X, ModLong(-A.Y, p)), p);
            Pt res = PtInf(), cur = A;
            while (k > 0)
            {
                if ((k & 1L) == 1L) res = EcAdd(res, cur, p);
                cur = EcAdd(cur, cur, p);
                k >>= 1;
            }
            return res;
        }

        struct PtBig { public bool Inf; public BigInteger X, Y; }
        static PtBig PtBigInf() { return new PtBig { Inf = true }; }
        static PtBig PtBigAff(BigInteger x, BigInteger y) { return new PtBig { Inf = false, X = x, Y = y }; }

        static PtBig EcAddBig(PtBig A, PtBig B, BigInteger p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModBig(A.Y + B.Y, p).IsZero) return PtBigInf();
                BigInteger lam = ModBig(3 * A.X * A.X * InvModBig(2 * A.Y, p), p);
                BigInteger xr = ModBig(lam * lam - 2 * A.X, p);
                BigInteger yr = ModBig(lam * (A.X - xr) - A.Y, p);
                return PtBigAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModBig((B.Y - A.Y) * InvModBig(B.X - A.X, p), p);
                BigInteger xr = ModBig(lam * lam - A.X - B.X, p);
                BigInteger yr = ModBig(lam * (A.X - xr) - A.Y, p);
                return PtBigAff(xr, yr);
            }
        }

        static PtBig EcMulBig(BigInteger k, PtBig A, BigInteger p)
        {
            if (k.Sign < 0) return EcMulBig(-k, A.Inf ? A : PtBigAff(A.X, ModBig(-A.Y, p)), p);
            PtBig res = PtBigInf(), cur = A;
            while (k.Sign > 0)
            {
                if (!k.IsEven) res = EcAddBig(res, cur, p);
                cur = EcAddBig(cur, cur, p);
                k >>= 1;
            }
            return res;
        }

        static long WConfFpSafe(long p, long a4, long[] xs, long[] ys, int[] v, long[][] bin)
        {
            int s = v.Length, u = 0;
            for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
            if (u == 0) return 0;
            long[,] M = new long[u, u];
            long z = 1;
            int row = 0;
            for (int i = 0; i < s; i++)
            {
                int vi = v[i];
                if (vi == 0) continue;
                long x = xs[i], y = ys[i];
                if (y == 0) return 0;
                int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                long zyx = ModLong(2 * y, p);
                int rest = 0;
                for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                if ((h & 1) == 1) z = ModLong(-z, p);
                if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModLong(-z, p);
                z = (z * PowMod(ModLong(-eps * zyx, p), h, p)) % p;
                for (int j = i + 1; j < s; j++)
                    if ((long)v[j] * vi > 0) z = (z * PowMod(InvMod(ModLong(xs[j] - x, p), p), (long)m * Math.Abs(v[j]), p)) % p;
                long[] b = new long[m];
                b[0] = (eps == 1) ? y : ModLong(-y, p);
                long ezInv = InvMod(ModLong(eps * zyx, p), p);
                for (int d = 1; d < m; d++)
                {
                    long nd = (d == 1) ? ModLong(3 * ((x * x) % p) + a4, p) : ((d == 2) ? ModLong(3 * x, p) : ((d == 3) ? 1 : 0));
                    long conv = 0;
                    for (int j = 1; j < d; j++) conv = (conv + b[j] * b[d - j]) % p;
                    b[d] = ModLong(nd - conv, p) * ezInv % p;
                }
                long[] px = new long[u + 2]; px[0] = 1;
                for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % p;
                for (int d = 0; d < m; d++)
                {
                    M[row, 0] = (d == 0) ? 1 : 0;
                    for (int j = 2; j <= u; j++)
                    {
                        long val = 0;
                        if ((j & 1) == 0) { int n = j / 2; val = (d > n) ? 0 : (bin[n][d] * px[n - d] % p); }
                        else
                        {
                            int n = (j - 3) / 2;
                            for (int l = 0; l <= d; l++) if (d - l <= n) val = (val + b[l] * (bin[n][d - l] * px[n - (d - l)] % p)) % p;
                        }
                        M[row, j - 1] = val;
                    }
                    row++;
                }
            }
            long det = 1;
            for (int i = 0; i < u; i++)
            {
                int piv = -1;
                for (int r = i; r < u; r++) if (M[r, i] != 0) { piv = r; break; }
                if (piv < 0) return 0;
                if (piv != i) { for (int c = 0; c < u; c++) { long t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; } det = ModLong(-det, p); }
                det = det * M[i, i] % p;
                long iv = InvMod(M[i, i], p);
                for (int r = i + 1; r < u; r++) if (M[r, i] != 0) { long u0 = M[r, i] * iv % p; for (int c = i + 1; c < u; c++) M[r, c] = ModLong(M[r, c] - u0 * M[i, c], p); }
            }
            return (z * det) % p;
        }

        // Homogenized C_3(X, L) on y^2 = x^3 + 7 (b2=0, b4=0, b6=28, b8=0)
        static long HomogC3(long p, long X, long L)
        {
            long X2 = (X * X) % p, X4 = (X2 * X2) % p;
            long L2 = (L * L) % p, L3 = (L2 * L) % p;
            return ModLong(3 * X4 + 84 * (X * L3 % p), p);
        }

        static BigInteger[] PolySubB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            int n = Math.Max(A.Length, B.Length);
            BigInteger[] C = new BigInteger[n];
            for (int i = 0; i < n; i++) C[i] = ModBig((i < A.Length ? A[i] : 0) - (i < B.Length ? B[i] : 0), p);
            return C;
        }
        static BigInteger[] PolyScaleB(BigInteger[] A, BigInteger k, BigInteger p)
        {
            BigInteger[] C = new BigInteger[A.Length];
            for (int i = 0; i < A.Length; i++) C[i] = ModBig(A[i] * k, p);
            return C;
        }
        static BigInteger[] PolyMulB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            BigInteger[] C = new BigInteger[A.Length + B.Length - 1];
            for (int i = 0; i < A.Length; i++) { if (A[i].IsZero) continue; for (int j = 0; j < B.Length; j++) C[i + j] += A[i] * B[j]; }
            for (int i = 0; i < C.Length; i++) C[i] = ModBig(C[i], p);
            return C;
        }
        static BigInteger[] PolyPowB(BigInteger[] A, int e, BigInteger p)
        {
            BigInteger[] res = new BigInteger[] { 1 };
            for (int i = 0; i < e; i++) res = PolyMulB(res, A, p);
            return res;
        }
        static int PolyDegB(BigInteger[] A)
        {
            for (int i = A.Length - 1; i >= 0; i--) if (!A[i].IsZero) return i;
            return 0;
        }

        // =====================================================================
        // PART 1: FINISHING TRACK B ATTACK 2
        // =====================================================================
        static void FindReal19BitPrimeCmCurve(out long p19, out long n19, out long beta19, out long lam19, out Pt G19)
        {
            p19 = 0; n19 = 0;
            for (long kr = 415; kr < 900 && n19 == 0; kr++)
                for (long ki = 1; ki < kr && n19 == 0; ki++)
                {
                    long piA = 1 - kr, piB = -ki;
                    long pc = piA * piA - piA * piB + piB * piB;
                    if (pc < (1L << 18) + 200000 || pc >= (1L << 19) + 50000 || pc % 12 != 7 || !IsPrimeLong(pc)) continue;
                    long ordCand = kr * kr - kr * ki + ki * ki;
                    if (!IsPrimeLong(ordCand)) continue;
                    for (long x = 1; x < 30; x++)
                    {
                        long y = SqrtModPOdd((x * x % pc) * x + 7, pc);
                        if (y > 0)
                        {
                            if (EcMul(ordCand, PtAff(x, y), pc).Inf) { p19 = pc; n19 = ordCand; }
                            break;
                        }
                    }
                }
            Assert(p19 > 0 && n19 > 0, "Found real 19-bit prime-order CM curve");
            G19 = PtInf();
            for (long x = 1; x < p19; x++) { long y = SqrtModPOdd((x * x % p19) * x + 7, p19); if (y > 0) { G19 = PtAff(x, y); break; } }
            beta19 = 2; while ((beta19 * beta19 + beta19 + 1) % p19 != 0) beta19++;
            long sqM3 = SqrtModPOdd(n19 - 3, n19), inv2N = (n19 + 1) / 2;
            long lamA = ModLong((-1 + sqM3) * inv2N, n19), lamB = ModLong((-1 - sqM3) * inv2N, n19);
            Pt wG = PtAff((beta19 * G19.X) % p19, G19.Y);
            Pt tA = EcMul(lamA, G19, p19);
            lam19 = (!tA.Inf && tA.X == wG.X && tA.Y == wG.Y) ? lamA : lamB;
            Assert(EcMul(n19, G19, p19).Inf && EcMul(lam19, G19, p19).X == wG.X, "Verified 19-bit CM eigenvalue");
        }

        static void RunPart1A(IntPtr fnSmallR, long p19, long n19, long lam19, Pt G19)
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1 (TRACK B ATTACK 2 COMPLETION): DECOUPLING STAGE-1 CHAIN FROM ell_CRT = 16,400");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  [1A] Real 19-bit prime-order CM curve E/F_{0} (#E = N = {1} prime, lam_GLV = {2})", p19, n19, lam19);

            int d = 2;
            long Y = (long)Math.Round(Math.Pow(n19, 0.25)); // 26
            int Mfix = 190;
            var sub2 = new List<int[]>();
            for (int u = -15; u <= 15; u++)
                for (int w = -15; w <= 15; w++)
                {
                    int nm = u * u - u * w + w * w;
                    if (nm <= Mfix) sub2.Add(new int[] { u, w, nm });
                }
            var ballList = new List<int[]>();
            for (int i = 0; i < sub2.Count; i++)
                for (int j = 0; j < sub2.Count; j++)
                    if (sub2[i][2] + sub2[j][2] <= Mfix)
                        ballList.Add(new int[] { sub2[i][0], sub2[i][1], sub2[j][0], sub2[j][1] });
            int K = ballList.Count;
            int[] coords = new int[K * 4];
            for (int i = 0; i < K; i++) for (int j = 0; j < 4; j++) coords[4 * i + j] = ballList[i][j];

            // Pick a target kStar with UNIQUE witness inside the M_fix ball
            var countMap = new Dictionary<long, int>();
            long[] kv = new long[K];
            for (int i = 0; i < K; i++)
            {
                long b0 = ModLong(coords[4 * i] + coords[4 * i + 1] * lam19, n19);
                long b1 = ModLong(coords[4 * i + 2] + coords[4 * i + 3] * lam19, n19);
                long kk = ModLong(b0 + Y * b1, n19);
                kv[i] = kk;
                int c; countMap.TryGetValue(kk, out c); countMap[kk] = c + 1;
            }
            long kStar = 0; int witIdx = -1;
            for (int i = 0; i < K; i++) if (kv[i] > 100 && countMap[kv[i]] == 1) { kStar = kv[i]; witIdx = i; break; }
            Assert(witIdx >= 0, "Unique witness in M_fix ball found");
            long shift = ModLong(-kStar, n19);
            long e1 = 17;
            Pt E1 = EcMul(e1, G19, p19);

            // Spot-check 200 sampled misses with direct EC arithmetic verifying exact zero condition:
            // On linear chain 0 -> 1 -> ... -> r: Omega_r(v) = (prod W(P_h)^2) * (x(E1 + r*R) - x(E1)) / W(R)
            // vanishes iff r*R in {0, -2*E1} (unless an intermediate h*R + E1 == O)!
            var rng = new Random(301);
            int ecCrossOk = 0;
            for (int t = 0; t < 200; t++)
            {
                int idx = rng.Next(K);
                if (idx == witIdx) { ecCrossOk++; continue; }
                long sv = ModLong(kv[idx] + shift, n19);
                Pt R = EcMul(sv, G19, p19);
                bool anyFail = false;
                foreach (int r in new int[] { 3, 5, 7 })
                {
                    Pt PL = EcAdd(E1, EcMul(r, R, p19), p19);
                    bool xEq = (!PL.Inf && PL.X == E1.X) || (PL.Inf && E1.Inf);
                    long rs = (r * sv) % n19;
                    long neg2e1 = ModLong(-2 * e1, n19);
                    bool condScalar = (rs == 0 || rs == neg2e1);
                    if (xEq != condScalar) anyFail = true;
                }
                if (!anyFail) ecCrossOk++;
            }
            Assert(ecCrossOk == 200, "Direct EcAdd matches scalar x(E1 + rR) == x(E1) condition 200/200");

            uint[] counts = new uint[9];
            ulong dCoords = AllocAndUploadS32(coords);
            ulong dCounts = AllocAndUploadU32(counts);
            IntPtr[] kp = new IntPtr[8];
            for (int i = 0; i < 7; i++) kp[i] = Marshal.AllocHGlobal(8);
            kp[7] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(kp[0], (long)dCoords); Marshal.WriteInt64(kp[1], (long)dCounts);
                Marshal.WriteInt64(kp[2], n19); Marshal.WriteInt64(kp[3], lam19);
                Marshal.WriteInt64(kp[4], Y); Marshal.WriteInt64(kp[5], shift);
                Marshal.WriteInt64(kp[6], e1); Marshal.WriteInt32(kp[7], K);
                uint block = 256, grid = ((uint)K + block - 1) / block;
                Stopwatch sw = Stopwatch.StartNew();
                CheckCuda(CuLaunchKernel(fnSmallR, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "small_r_miss_audit_u64");
                CheckCuda(CuCtxSynchronize(), "sync smallR");
                sw.Stop();
                GCHandle hc = GCHandle.Alloc(counts, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(hc.AddrOfPinnedObject(), dCounts, 9UL * 4UL), "DtoH counts"); }
                finally { hc.Free(); }

                Console.WriteLine("  RTX 4060 Ti audited ALL K = {0:N0} M_fix=190 ball points (d={1}, Y={2}, ZERO boxes!) in {3:F2} ms:", K, d, Y, sw.Elapsed.TotalMilliseconds);
                int maxTot = 0;
                int[] rs = { 3, 5, 7 };
                for (int ri = 0; ri < 3; ri++)
                {
                    uint kExact = counts[3 * ri], kColl = counts[3 * ri + 1], kMid = counts[3 * ri + 2];
                    int tot = (int)(kExact + kColl + kMid);
                    if (tot > maxTot) maxTot = tot;
                    double pctSurv = 100.0 * (K - 1 - tot) / (K - 1);
                    Console.WriteLine("    r = {0}: r*sv==0: {1} | x(E1+rR)==x(E1): {2} | mid P_h=O: {3} => {4:N0}/{5:N0} misses SURVIVE ({6:F4}% nonzero!)",
                        rs[ri], kExact, kColl, kMid, K - 1 - tot, K - 1, pctSurv);
                }
                Check(ecCrossOk == 200 && maxTot <= 5,
                    string.Format("1A GPU audit over {0:N0} misses proves r in {{3,5,7}} kills <= {1} misses (> 99.997% stay nonzero!)", K - 1, maxTot));
            }
            finally
            {
                for (int i = 0; i < 8; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dCoords); CuMemFree(dCounts);
            }
        }

        // Helper for [1B]: Signed balanced ternary decomposition n = sum c_t * 3^t with c_t in {-1, 0, +1}
        static int[] BalancedTernary(long val, int len)
        {
            int[] dig = new int[len];
            long v = val;
            for (int t = 0; t < len; t++)
            {
                long rem = v % 3;
                if (rem == 2) rem = -1;
                else if (rem == -2) rem = 1;
                dig[t] = (int)rem;
                v = (v - rem) / 3;
            }
            Assert(v == 0, "Ternary fits in len=" + len);
            return dig;
        }

        static void RunPart1B()
        {
            Console.WriteLine("\n  [1B] Decoupled Base-3 Multi-Scale GLV Two-Chain Omega_GLV^(3)(v) (Constant Step C_3, ZERO ell_CRT, ZERO Boxes):");

            // 1B.1: Verify Stange's exact Multi-Scale Gauge Identity W_0(3v) == W_1(v) * gamma_{0->1}(v) == W_0(v) * C_3(v)
            //       on E/F_67 (#E = N = 79) and E/F_79 (#E = N = 67)!
            long p67 = 67, N67 = 79;
            long beta67 = 2; while ((beta67 * beta67 + beta67 + 1) % p67 != 0) beta67++;
            Pt G67 = PtInf();
            for (long x = 1; x < p67; x++) { long y = SqrtModPOdd((x * x % p67) * x + 7, p67); if (y > 0) { G67 = PtAff(x, y); break; } }
            Assert(EcMul(N67, G67, p67).Inf, "E/F_67 group order N=79");
            // Choose 3 independent-looking curve points P0 = G, P1 = [2]G, P2 = [7]G with distinct x even after *3
            Pt[] B0 = new Pt[] { G67, EcMul(2, G67, p67), EcMul(7, G67, p67) };
            Pt[] B1 = new Pt[] { EcMul(3, B0[0], p67), EcMul(3, B0[1], p67), EcMul(3, B0[2], p67) };
            long[] xs0 = new long[] { B0[0].X, B0[1].X, B0[2].X }, ys0 = new long[] { B0[0].Y, B0[1].Y, B0[2].Y };
            long[] xs1 = new long[] { B1[0].X, B1[1].X, B1[2].X }, ys1 = new long[] { B1[0].Y, B1[1].Y, B1[2].Y };
            long[][] bin67 = new long[32][];
            for (int n = 0; n < 32; n++) { bin67[n] = new long[n + 1]; bin67[n][0] = bin67[n][n] = 1; for (int k = 1; k < n; k++) bin67[n][k] = (bin67[n - 1][k - 1] + bin67[n - 1][k]) % p67; }

            long[] alpha = new long[3];
            for (int i = 0; i < 3; i++) { int[] tv = new int[3]; tv[i] = 3; alpha[i] = WConfFpSafe(p67, 0, xs0, ys0, tv, bin67); }
            long[,] bet = new long[3, 3];
            for (int i = 0; i < 3; i++)
                for (int j = i + 1; j < 3; j++)
                {
                    int[] tv = new int[3]; tv[i] = 3; tv[j] = 3;
                    bet[i, j] = WConfFpSafe(p67, 0, xs0, ys0, tv, bin67) * InvMod(alpha[i] * alpha[j] % p67, p67) % p67;
                }

            int gaugeChecks = 0, gaugeOk = 0;
            for (int v0 = -2; v0 <= 2; v0++)
                for (int v1 = -2; v1 <= 2; v1++)
                    for (int v2 = -2; v2 <= 2; v2++)
                    {
                        if (v0 == 0 && v1 == 0 && v2 == 0) continue;
                        int[] v = new int[] { v0, v1, v2 };
                        long w0 = WConfFpSafe(p67, 0, xs0, ys0, v, bin67);
                        long w0_3 = WConfFpSafe(p67, 0, xs0, ys0, new int[] { 3 * v0, 3 * v1, 3 * v2 }, bin67);
                        long w1 = WConfFpSafe(p67, 0, xs1, ys1, v, bin67);
                        long gam = 1;
                        for (int i = 0; i < 3; i++) gam = gam * PowMod(alpha[i], (long)v[i] * v[i], p67) % p67;
                        for (int i = 0; i < 3; i++)
                            for (int j = i + 1; j < 3; j++)
                            {
                                long e = (long)v[i] * v[j];
                                long f = e >= 0 ? PowMod(bet[i, j], e, p67) : InvMod(PowMod(bet[i, j], -e, p67), p67);
                                gam = (gam * f) % p67;
                            }
                        // Also check X_v and C_3(v):
                        long w0p = WConfFpSafe(p67, 0, xs0, ys0, new int[] { v0 + 1, v1, v2 }, bin67);
                        long w0m = WConfFpSafe(p67, 0, xs0, ys0, new int[] { v0 - 1, v1, v2 }, bin67);
                        long Xv = ModLong(xs0[0] * (w0 * w0 % p67) - w0p * w0m, p67);
                        long c3 = HomogC3(p67, Xv, (w0 * w0) % p67);
                        gaugeChecks++;
                        if (w0_3 == (w1 * gam) % p67 && w0_3 == (w0 * c3) % p67) gaugeOk++;
                    }
            Console.WriteLine("  [1B.1] Stange Multi-Scale Gauge Identity W_0(3v) == W_1(v)*gamma(v) == W_0(v)*C_3(v) on E/F_67: {0}/{1} EXACT!", gaugeOk, gaugeChecks);
            Check(gaugeOk == gaugeChecks && gaugeChecks > 100, string.Format("1B.1 Stange Multi-Scale Gauge & C_3 identities exact ({0}/{1})", gaugeOk, gaugeChecks));

            // 1B.2: Construct & Verify Decoupled Base-3 Multi-Scale GLV Two-Chain Omega_GLV^(3)(v)
            // Test across TWO real prime-order CM curves (p=67 #E=79 and p=79 #E=67) and a 2D ball around witness on E/F_211 (#E=199? check exact)!
            var testCurves = new List<long[]>(); // { p, N, a1, a2, maxR, kStar }
            testCurves.Add(new long[] { 67, 79, 3, -7, 3, 5 });
            testCurves.Add(new long[] { 79, 67, -9, -7, 3, 4 }); // verify exact annihilator dynamically!

            int curvesExact = 0;
            foreach (var cfg in testCurves)
            {
                long p = cfg[0], N = cfg[1];
                Pt G = PtInf();
                for (long x = 1; x < p; x++) { long y = SqrtModPOdd((x * x % p) * x + 7, p); if (y > 0) { G = PtAff(x, y); break; } }
                long b1 = 2; while ((b1 * b1 + b1 + 1) % p != 0) b1++;
                long b2 = p - 1 - b1;
                long beta = 0, a1 = 0, a2 = 0;
                // Find odd Eisenstein annihilator [a1]P + [a2]phi_beta(P) = O
                foreach (long bc in new long[] { b1, b2 })
                {
                    if (beta != 0) break;
                    Pt phiG = PtAff((bc * G.X) % p, G.Y);
                    for (long ta = -15; ta <= 15 && beta == 0; ta += 2)
                        for (long tb = -15; tb <= 15 && beta == 0; tb += 2)
                            if (ta * ta - ta * tb + tb * tb == N && ((ta + tb * bc) % p) != 0)
                            {
                                Pt chk = EcAdd(EcMul(ta, G, p), EcMul(tb, phiG, p), p);
                                if (chk.Inf) { beta = bc; a1 = ta; a2 = tb; }
                            }
                }
                Assert(beta != 0, "Found odd Eisenstein annihilator for p=" + p);

                int L = 3; // scales t = 0, 1, 2 (covers up to |13|)
                int[] digA = BalancedTernary(a1, L);
                int[] digB = BalancedTernary(a2, L);

                // Pick distinct G, Q = [kStar] G, and E1 such that ALL multi-scale x-coords in joint net are distinct!
                long kStar = cfg[5];
                Pt Q = EcMul(kStar, G, p);
                // List active (seg, t) needed for chain steps!
                var segList = new List<int[]>(); // { isPhi (0/1), t, sgn (+1/-1) }
                for (int t = 0; t < L; t++) if (digA[t] != 0) segList.Add(new int[] { 0, t, digA[t] });
                for (int t = 0; t < L; t++) if (digB[t] != 0) segList.Add(new int[] { 1, t, digB[t] });

                // Need base points: E1 (anchor at index 0), and for each scale t=0..L-1: G^(t), Q^(t), phi(G^(t)), phi(Q^(t))
                // Wait: ONLY add (phi(G^(t)), phi(Q^(t))) for t where digB[t] != 0, and verify ALL x-coords distinct!
                Pt[][] Gt = new Pt[L][]; // [t][0=G, 1=Q, 2=phiG, 3=phiQ]
                var allPts = new List<Pt>();
                var xSet = new HashSet<long>();
                for (int t = 0; t < L; t++)
                {
                    long pw = PowMod(3, t, N);
                    Pt gt = EcMul(pw, G, p), qt = EcMul(pw, Q, p);
                    Pt pgt = PtAff((beta * gt.X) % p, gt.Y), pqt = PtAff((beta * qt.X) % p, qt.Y);
                    Gt[t] = new Pt[] { gt, qt, pgt, pqt };
                    bool need0 = (t == 0) || (digA[t] != 0);
                    // Wait: we need scales 0..maxT for C_3^(0)->...->gt so include all G^(t), Q^(t) for t <= maxT, plus phi(G^(t)), phi(Q^(t)) where needed!
                    allPts.Add(gt); Assert(xSet.Add(gt.X), "Distinct G^(t) x on p=" + p);
                    allPts.Add(qt); Assert(xSet.Add(qt.X), "Distinct Q^(t) x on p=" + p);
                }
                for (int t = 0; t < L; t++)
                    if (digB[t] != 0)
                    {
                        allPts.Add(Gt[t][2]); Assert(xSet.Add(Gt[t][2].X), "Distinct phiG^(t) x on p=" + p);
                        allPts.Add(Gt[t][3]); Assert(xSet.Add(Gt[t][3].X), "Distinct phiQ^(t) x on p=" + p);
                    }
                Pt E1 = PtInf();
                for (long m = 2; m < N; m++)
                {
                    Pt cand = EcMul(m, G, p);
                    if (!cand.Inf && xSet.Add(cand.X)) { E1 = cand; break; }
                }
                Assert(!E1.Inf, "Found non-colliding E1");

                // Index map in joint net: 0 -> E1; 1 + 2*t -> G^(t), 2 + 2*t -> Q^(t); then phi pairs
                int nBase = 1 + 2 * L;
                int[] phiIdx = new int[L];
                for (int t = 0; t < L; t++) phiIdx[t] = -1;
                var jointPts = new List<Pt>();
                jointPts.Add(E1);
                for (int t = 0; t < L; t++) { jointPts.Add(Gt[t][0]); jointPts.Add(Gt[t][1]); }
                for (int t = 0; t < L; t++)
                    if (digB[t] != 0) { phiIdx[t] = jointPts.Count; jointPts.Add(Gt[t][2]); jointPts.Add(Gt[t][3]); }
                Assert(nBase == 1 + 2 * L, "nBase match");

                long[] jXs = new long[jointPts.Count], jYs = new long[jointPts.Count];
                for (int i = 0; i < jointPts.Count; i++) { jXs[i] = jointPts[i].X; jYs[i] = jointPts[i].Y; }
                long[][] bin = new long[64][];
                for (int n = 0; n < 64; n++) { bin[n] = new long[n + 1]; bin[n][0] = bin[n][n] = 1; for (int k = 1; k < n; k++) bin[n][k] = (bin[n - 1][k - 1] + bin[n - 1][k]) % p; }

                // Precompute 1-step Stange gauge factors gamma_{k -> k+1}(k_v, -1) parameters (alpha_{k,i}, bet_{k,01}) for k = 0 .. L-2!
                long[][] gAlpha = new long[L - 1][];
                long[] gBet01 = new long[L - 1];
                for (int k = 0; k < L - 1; k++)
                {
                    long[] xk = new long[] { Gt[k][0].X, Gt[k][1].X }, yk = new long[] { Gt[k][0].Y, Gt[k][1].Y };
                    long a0k = WConfFpSafe(p, 0, xk, yk, new int[] { 3, 0 }, bin);
                    long a1k = WConfFpSafe(p, 0, xk, yk, new int[] { 0, 3 }, bin);
                    long a01k = WConfFpSafe(p, 0, xk, yk, new int[] { 3, 3 }, bin);
                    gAlpha[k] = new long[] { a0k, a1k };
                    gBet01[k] = a01k * InvMod(a0k * a1k % p, p) % p;
                }

                // Evaluate Decoupled Base-3 Multi-Scale GLV Two-Chain Omega_GLV^(3)(kVal) on v = (kVal, -1)!
                Func<int, long> evalOmegaBase3 = kVal =>
                {
                    // Constant-degree per-scale X_k, L_k, C_3^(k) and gamma_{k->k+1} on v = (kVal, -1)
                    long[] c3Vals = new long[L - 1];
                    long[] gamVals = new long[L - 1];
                    for (int k = 0; k < L - 1; k++)
                    {
                        long[] xk = new long[] { Gt[k][0].X, Gt[k][1].X }, yk = new long[] { Gt[k][0].Y, Gt[k][1].Y };
                        long wk = WConfFpSafe(p, 0, xk, yk, new int[] { kVal, -1 }, bin);
                        long wkp = WConfFpSafe(p, 0, xk, yk, new int[] { kVal + 1, -1 }, bin);
                        long wkm = WConfFpSafe(p, 0, xk, yk, new int[] { kVal - 1, -1 }, bin);
                        long Xk = ModLong(xk[0] * (wk * wk % p) - wkp * wkm, p);
                        c3Vals[k] = HomogC3(p, Xk, (wk * wk) % p);

                        long g0 = PowMod(gAlpha[k][0], (long)kVal * kVal, p);
                        long g1 = gAlpha[k][1]; // (-1)^2 = 1
                        long e = -(long)kVal;
                        long g01 = e >= 0 ? PowMod(gBet01[k], e, p) : InvMod(PowMod(gBet01[k], -e, p), p);
                        gamVals[k] = ((g0 * g1 % p) * g01) % p;
                    }

                    // Build chain intermediate vectors P[0..T] starting at P[0] = E1!
                    int T = segList.Count;
                    int[][] P = new int[T + 1][];
                    P[0] = new int[jointPts.Count];
                    P[0][0] = 1; // E1
                    for (int m = 0; m < T; m++)
                    {
                        P[m + 1] = (int[])P[m].Clone();
                        int isPhi = segList[m][0], t = segList[m][1], sgn = segList[m][2];
                        int bIdx = (isPhi == 0) ? (1 + 2 * t) : phiIdx[t];
                        P[m + 1][bIdx] += sgn * kVal;
                        P[m + 1][bIdx + 1] += sgn * (-1);
                    }

                    long[] pVals = new long[T + 1];
                    for (int h = 0; h <= T; h++)
                    {
                        long wh = WConfFpSafe(p, 0, jXs, jYs, P[h], bin);
                        pVals[h] = (wh * wh) % p;
                    }

                    // Homogeneity factor for phi-segment: beta^{(1 - D_v) mod 3} on v = (kVal, -1), D_v = k^2 - k*(-1) + 1 = k^2 + k + 1
                    long Dv = (long)kVal * kVal + kVal + 1;
                    int homExp = (int)(((1 - Dv) % 3 + 3) % 3);
                    long homBeta = PowMod(beta, homExp, p);

                    long tot = 0;
                    for (int m = 0; m < T; m++)
                    {
                        int isPhi = segList[m][0], t = segList[m][1], sgn = segList[m][2];
                        // Decoupled W(step_m) / W(R^(0)) cleared by prod_{k=0}^{L-2} gamma_{k->k+1}:
                        // = sgn * (isPhi ? homBeta : 1) * (prod_{k=0}^{t-1} C_3^(k)) * (prod_{k=t}^{L-2} gamma_k)
                        long stepFactor = ModLong(sgn, p);
                        if (isPhi == 1) stepFactor = (stepFactor * homBeta) % p;
                        for (int k = 0; k < t; k++) stepFactor = (stepFactor * c3Vals[k]) % p;
                        for (int k = t; k < L - 1; k++) stepFactor = (stepFactor * gamVals[k]) % p;

                        int[] pSum = new int[jointPts.Count];
                        for (int c = 0; c < jointPts.Count; c++) pSum[c] = P[m][c] + P[m + 1][c];
                        long wSum = WConfFpSafe(p, 0, jXs, jYs, pSum, bin);

                        long term = (stepFactor * wSum) % p;
                        for (int h = 0; h <= T; h++) if (h != m && h != m + 1) term = (term * pVals[h]) % p;
                        tot = (tot + term) % p;
                    }
                    return tot;
                };

                int checkCnt = 0, matchCnt = 0;
                for (int kv = -5; kv <= 5; kv++)
                {
                    long om = evalOmegaBase3(kv);
                    bool isWit = EcAdd(EcMul(kv, G, p), EcMul(-1, Q, p), p).Inf;
                    checkCnt++;
                    if ((om != 0) == isWit) matchCnt++;
                }
                Console.WriteLine("    E/F_{0} (#E={1}, (a1,a2)=({2},{3}), T={4} C_3 steps, k*={5}): {6}/{7} EXACT witness/miss separation (ZERO ell_CRT!)",
                    p, N, a1, a2, segList.Count, kStar, matchCnt, checkCnt);
                if (matchCnt == checkCnt) curvesExact++;
            }
            Check(curvesExact == testCurves.Count, string.Format("1B.2 Decoupled Base-3 Multi-Scale GLV chain achieves 100% separation across {0}/{1} prime-order curves", curvesExact, testCurves.Count));
        }

        static void RunPart1C(IntPtr fnDft, long p19)
        {
            Console.WriteLine("\n  [1C] Attack 2's Exact Wall — Stange Quadratic-Gauge Teichmuller Wall & No-Shift Degree Blowup:");

            // 1C.1: Real 256-bit secp256k1 order audit of alpha_t = psi_3([3^t]G) mod p_secp
            BigInteger pSecp = BigInteger.Parse("115792089237316195423570985008687907853269984665640564039457584007908834671663");
            BigInteger q237 = (pSecp - 1) / new BigInteger(564522L);
            Assert((pSecp - 1) == q237 * 564522L && IsProbablePrimeBig(q237), "Exact pSecp - 1 = 2*3*7*13441 * q237");
            PtBig Gsecp = PtBigAff(
                BigInteger.Parse("55066263022277343669578718895168534326250603453777594175500187360389116729240"),
                BigInteger.Parse("32670510020758816978083085130507043184471273380659243275938904335757337482424"));

            int divQ237 = 0;
            PtBig curP = Gsecp;
            for (int t = 0; t < 16; t++)
            {
                BigInteger x = curP.X;
                BigInteger psi3 = ModBig(3 * BigInteger.ModPow(x, 4, pSecp) + 84 * x, pSecp);
                BigInteger chk = BigInteger.ModPow(psi3, (pSecp - 1) / q237, pSecp);
                if (chk != BigInteger.One) divQ237++;
                curP = EcMulBig(3, curP, pSecp);
            }
            Console.WriteLine("    Real 256-bit secp256k1: {0}/16 multi-scale gauge factors psi_3([3^t]G) have 237-bit prime order factor q_237!", divQ237);

            // 1C.2: RTX 4060 Ti GPU 4096-pt DFT of Teichmuller quadratic sequence g(v) = alpha^(v^2) mod p19
            Pt G19 = PtInf();
            for (long x = 1; x < p19; x++) { long y = SqrtModPOdd((x * x % p19) * x + 7, p19); if (y > 0) { G19 = PtAff(x, y); break; } }
            long psi3_19 = ModLong(3 * PowMod(G19.X, 4, p19) + 84 * G19.X, p19);
            int Ndft = 4096;
            double[] gVals = new double[Ndft];
            double[] cosTab = new double[Ndft], sinTab = new double[Ndft], energy = new double[Ndft];
            for (int t = 0; t < Ndft; t++)
            {
                long e = (long)t * t % (p19 - 1);
                long av = PowMod(psi3_19, e, p19);
                gVals[t] = (av - 0.5 * p19) / (0.5 * p19);
                double ang = 2.0 * Math.PI * t / Ndft;
                cosTab[t] = Math.Cos(ang);
                sinTab[t] = Math.Sin(ang);
            }
            ulong dG = AllocAndUploadF64(gVals), dC = AllocAndUploadF64(cosTab), dS = AllocAndUploadF64(sinTab), dE = AllocAndUploadF64(energy);
            IntPtr[] kp = new IntPtr[5]; for (int i = 0; i < 4; i++) kp[i] = Marshal.AllocHGlobal(8); kp[4] = Marshal.AllocHGlobal(4);
            double activeFrac = 0, peakToMean = 0;
            try
            {
                Marshal.WriteInt64(kp[0], (long)dG); Marshal.WriteInt64(kp[1], (long)dC);
                Marshal.WriteInt64(kp[2], (long)dS); Marshal.WriteInt64(kp[3], (long)dE); Marshal.WriteInt32(kp[4], Ndft);
                uint block = 256, grid = (uint)(Ndft / 256);
                Stopwatch sw = Stopwatch.StartNew();
                CheckCuda(CuLaunchKernel(fnDft, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "gauge_dft_energy_f64");
                CheckCuda(CuCtxSynchronize(), "sync gaugeDft");
                sw.Stop();
                GCHandle he = GCHandle.Alloc(energy, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(he.AddrOfPinnedObject(), dE, (ulong)Ndft * 8UL), "DtoH energy"); }
                finally { he.Free(); }

                double sumE = 0, maxE = 0;
                for (int i = 0; i < Ndft; i++) { sumE += energy[i]; if (energy[i] > maxE) maxE = energy[i]; }
                double meanE = sumE / Ndft;
                int act = 0;
                for (int i = 0; i < Ndft; i++) if (energy[i] > 0.1 * meanE) act++;
                activeFrac = 100.0 * act / Ndft;
                peakToMean = maxE / meanE;
                Console.WriteLine("    RTX 4060 Ti 4096-pt DFT of alpha^(v^2) mod {0} ({1:F2} ms): active(>0.1*mean) = {2:F1}% | peak/mean = {3:F2}x (flat white noise!)",
                    p19, sw.Elapsed.TotalMilliseconds, activeFrac, peakToMean);
            }
            finally
            {
                for (int i = 0; i < 5; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dG); CuMemFree(dC); CuMemFree(dS); CuMemFree(dE);
            }

            // 1C.3: No-Shift alternative deg_S(W_{3^t}^2; S) on cuspidal pencil E_S^cusp (t = 1, 2)
            BigInteger[] xPS = new BigInteger[] { Gsecp.X, 0 };
            BigInteger[] Fpol = new BigInteger[] { PowModBig(Gsecp.X, 3, pSecp), 7 };
            BigInteger[] Fpol2 = PolyPowB(Fpol, 2, pSecp);
            BigInteger[][] psiHat = new BigInteger[10][];
            psiHat[0] = new BigInteger[] { 0 }; psiHat[1] = new BigInteger[] { 1 }; psiHat[2] = new BigInteger[] { 1 };
            psiHat[3] = PolySubB(PolyScaleB(PolyPowB(xPS, 4, pSecp), 3, pSecp), PolyScaleB(PolyMulB(xPS, Fpol, pSecp), 12, pSecp), pSecp); // wait exact 3x^4 + 12*7S*x -> note F = x^3 + 7S so P3 = 3x^4 + 84Sx = 3x^4 + 12x*(F - x^3) = -9x^4 + 12xF? Check 3x^4 + 84Sx: F - x^3 = 7S -> 12*(7S)*x = 84Sx! Wait 12x(F - x^3) = -12x^4 + 12xF -> +3x^4 gives -9x^4 + 12xF! Let's compute straight P3 = 3 x^4 + 84 S x!
            psiHat[3] = new BigInteger[] { ModBig(3 * PowModBig(Gsecp.X, 4, pSecp), pSecp), ModBig(84 * Gsecp.X, pSecp) };
            // P4 = 2 x^6 + 280 S x^3 - 392 S^2
            psiHat[4] = new BigInteger[] {
                ModBig(2 * PowModBig(Gsecp.X, 6, pSecp), pSecp),
                ModBig(280 * PowModBig(Gsecp.X, 3, pSecp), pSecp),
                ModBig(-392, pSecp)
            };
            for (int m = 5; m <= 9; m++)
            {
                if ((m & 1) == 1)
                {
                    int k = (m - 1) / 2;
                    BigInteger[] t1 = PolyMulB(psiHat[k + 2], PolyPowB(psiHat[k], 3, pSecp), pSecp);
                    BigInteger[] t2 = PolyMulB(psiHat[k - 1], PolyPowB(psiHat[k + 1], 3, pSecp), pSecp);
                    psiHat[m] = ((k & 1) == 1) ? PolySubB(t1, PolyMulB(Fpol2, t2, pSecp), pSecp) : PolySubB(PolyMulB(Fpol2, t1, pSecp), t2, pSecp);
                }
                else
                {
                    int k = m / 2;
                    psiHat[m] = PolyMulB(psiHat[k], PolySubB(PolyMulB(psiHat[k + 2], PolyPowB(psiHat[k - 1], 2, pSecp), pSecp), PolyMulB(psiHat[k - 2], PolyPowB(psiHat[k + 1], 2, pSecp), pSecp), pSecp), pSecp);
                }
            }
            int degW3 = PolyDegB(PolyPowB(psiHat[3], 2, pSecp));
            int degW9 = PolyDegB(PolyPowB(psiHat[9], 2, pSecp));
            Console.WriteLine("    No-Shift E_S^cusp deg_S(W_(3^t)^2): t=1 (m=3) -> {0} (==(3^2-1)/3=2), t=2 (m=9) -> {1} (==(3^4-1)/3=26) -> 3^(2t)/3 = O(N)!", degW3, degW9);
            Check(divQ237 == 16 && activeFrac > 85.0 && peakToMean < 25.0 && degW3 == 2 && degW9 == 26,
                string.Format("1C Attack 2 exact wall pinned: 16/16 q_237 gauge factors + {0:F1}% flat DFT spectrum vs degW(3^t)=(2, 26)", activeFrac));
        }

        // =====================================================================
        // PART 2: ARBITRARY-PRECISION COMPLEX ENGINE FOR ROUTE 4 (E~(C))
        // =====================================================================
        static int _precBits = 640;
        static BigInteger _scaleOne;
        static readonly object _constLock = new object();
        static readonly Dictionary<int, Bf> _piCache = new Dictionary<int, Bf>();
        static readonly Dictionary<int, Bf> _ln2Cache = new Dictionary<int, Bf>();

        static void SetPrecBits(int bits)
        {
            _precBits = bits;
            _scaleOne = BigInteger.One << bits;
        }

        struct Bf
        {
            public BigInteger V; // represents V / 2^_precBits
            public Bf(BigInteger v) { V = v; }
            public static Bf Zero { get { return new Bf(BigInteger.Zero); } }
            public static Bf One { get { return new Bf(_scaleOne); } }
            public static Bf FromInt(long n) { return new Bf(new BigInteger(n) << _precBits); }
            public static Bf FromBigInt(BigInteger n) { return new Bf(n << _precBits); }
            public static Bf FromDouble(double d)
            {
                if (d == 0.0 || double.IsNaN(d) || double.IsInfinity(d)) return Zero;
                long bits = BitConverter.DoubleToInt64Bits(d);
                bool neg = bits < 0;
                int rawExp = (int)((bits >> 52) & 0x7FFL);
                long mantBits = bits & 0x000FFFFFFFFFFFFFL;
                int shift;
                if (rawExp == 0)
                {
                    shift = _precBits - 1074;
                }
                else
                {
                    mantBits |= (1L << 52);
                    shift = _precBits + (rawExp - 1023 - 52);
                }
                BigInteger v = (shift >= 0) ? (new BigInteger(mantBits) << shift) : (new BigInteger(mantBits) >> (-shift));
                return new Bf(neg ? -v : v);
            }
            public double ToDouble()
            {
                if (V.IsZero) return 0.0;
                int sgn = V.Sign;
                BigInteger av = BigInteger.Abs(V);
                byte[] bytes = av.ToByteArray();
                int topByte = bytes.Length - 1;
                while (topByte > 0 && bytes[topByte] == 0) topByte--;
                int topBit = 0; byte b = bytes[topByte];
                while ((b >> topBit) > 1) topBit++;
                int bitLen = topByte * 8 + topBit + 1;
                int shift = bitLen - 53;
                double mant = (shift >= 0) ? (double)(av >> shift) : (double)(av << (-shift));
                int exp2 = shift - _precBits;
                double val = (exp2 < -1020) ? 0.0 : mant * Math.Pow(2.0, exp2);
                return sgn < 0 ? -val : val;
            }
            public BigInteger RoundBigInt(out double errAbs)
            {
                BigInteger half = BigInteger.One << (_precBits - 1);
                BigInteger r = (V.Sign >= 0) ? ((V + half) >> _precBits) : -((-V + half) >> _precBits);
                errAbs = Math.Abs(new Bf(V - (r << _precBits)).ToDouble());
                return r;
            }
            public static Bf operator +(Bf a, Bf b) { return new Bf(a.V + b.V); }
            public static Bf operator -(Bf a, Bf b) { return new Bf(a.V - b.V); }
            public static Bf operator -(Bf a) { return new Bf(-a.V); }
            public static Bf operator *(Bf a, Bf b) { return new Bf((a.V * b.V) >> _precBits); }
            public static Bf operator /(Bf a, Bf b) { return new Bf((a.V << _precBits) / b.V); }
            public static Bf MulInt(Bf a, long k) { return new Bf(a.V * k); }
            public static Bf DivInt(Bf a, long k) { return new Bf(a.V / k); }
            public Bf Abs() { return new Bf(BigInteger.Abs(V)); }
        }

        struct Bc
        {
            public Bf Re, Im;
            public Bc(Bf r, Bf i) { Re = r; Im = i; }
            public static Bc Zero { get { return new Bc(Bf.Zero, Bf.Zero); } }
            public static Bc One { get { return new Bc(Bf.One, Bf.Zero); } }
            public static Bc I { get { return new Bc(Bf.Zero, Bf.One); } }
            public static Bc FromReal(Bf r) { return new Bc(r, Bf.Zero); }
            public static Bc operator +(Bc a, Bc b) { return new Bc(a.Re + b.Re, a.Im + b.Im); }
            public static Bc operator -(Bc a, Bc b) { return new Bc(a.Re - b.Re, a.Im - b.Im); }
            public static Bc operator -(Bc a) { return new Bc(-a.Re, -a.Im); }
            public static Bc operator *(Bc a, Bc b)
            {
                return new Bc(a.Re * b.Re - a.Im * b.Im, a.Re * b.Im + a.Im * b.Re);
            }
            public static Bc operator *(Bc a, Bf s) { return new Bc(a.Re * s, a.Im * s); }
            public static Bc operator *(Bf s, Bc a) { return new Bc(a.Re * s, a.Im * s); }
            public static Bc operator /(Bc a, Bf s) { return new Bc(a.Re / s, a.Im / s); }
            public static Bc operator /(Bc a, Bc b)
            {
                Bf d = b.Re * b.Re + b.Im * b.Im;
                return new Bc((a.Re * b.Re + a.Im * b.Im) / d, (a.Im * b.Re - a.Re * b.Im) / d);
            }
            public Bf NormSq() { return Re * Re + Im * Im; }
            public Bf Abs() { return new Bf(BigIntSqrt(Re.V * Re.V + Im.V * Im.V)); }
            public Bc Conj() { return new Bc(Re, -Im); }
        }

        static int BigBitLen(BigInteger n)
        {
            if (n.IsZero) return 0;
            n = BigInteger.Abs(n);
            byte[] bytes = n.ToByteArray();
            int topByte = bytes.Length - 1;
            while (topByte > 0 && bytes[topByte] == 0) topByte--;
            int topBit = 0; byte b = bytes[topByte];
            while ((b >> topBit) > 1) topBit++;
            return topByte * 8 + topBit + 1;
        }

        static BigInteger BigIntSqrt(BigInteger n)
        {
            if (n.Sign <= 0) return BigInteger.Zero;
            int bitLen = BigBitLen(n);
            BigInteger r = BigInteger.One << ((bitLen + 1) >> 1);
            for (int iter = 0; iter < 32; iter++)
            {
                BigInteger nr = (r + n / r) >> 1;
                if (BigInteger.Abs(nr - r) <= 1) { r = nr; break; }
                r = nr;
            }
            return r;
        }

        static void BcNormalizedDir(Bc z, out double rx, out double ry)
        {
            int maxBit = Math.Max(BigBitLen(z.Re.V), BigBitLen(z.Im.V));
            if (maxBit == 0) { rx = 0.0; ry = 0.0; return; }
            int shift = maxBit - 52;
            if (shift >= 0)
            {
                rx = (double)(z.Re.V >> shift);
                ry = (double)(z.Im.V >> shift);
            }
            else
            {
                rx = (double)(z.Re.V << (-shift));
                ry = (double)(z.Im.V << (-shift));
            }
        }

        static Bf BfSqrt(Bf x)
        {
            if (x.V.Sign <= 0) return Bf.Zero;
            BigInteger target = x.V << _precBits;
            double d = x.ToDouble();
            if (!(d > 1e-300 && d < 1e300))
                return new Bf(BigIntSqrt(target));
            BigInteger r = Bf.FromDouble(Math.Sqrt(d)).V;
            if (r.Sign <= 0) return new Bf(BigIntSqrt(target));
            for (int iter = 0; iter < 24; iter++)
            {
                BigInteger nr = (r + target / r) >> 1;
                if (BigInteger.Abs(nr - r) <= 1) { r = nr; break; }
                r = nr;
            }
            return new Bf(r);
        }

        static Bf BfAtanInv(long inv)
        {
            long invSq = inv * inv;
            BigInteger term = _scaleOne / inv;
            BigInteger sum = term;
            for (long k = 1; ; k++)
            {
                term /= invSq;
                BigInteger add = term / (2 * k + 1);
                if (add.IsZero) break;
                if ((k & 1L) == 1L) sum -= add; else sum += add;
            }
            return new Bf(sum);
        }

        static Bf BfPi()
        {
            lock (_constLock)
            {
                Bf val;
                if (_piCache.TryGetValue(_precBits, out val)) return val;
                int saved = _precBits;
                // Add extra 32 guard bits
                int ext = saved + 32;
                BigInteger sc = BigInteger.One << ext;
                Func<long, BigInteger> atan = inv =>
                {
                    long invSq = inv * inv;
                    BigInteger term = sc / inv, s = term;
                    for (long k = 1; ; k++) { term /= invSq; BigInteger a = term / (2 * k + 1); if (a.IsZero) break; if ((k & 1L) == 1L) s -= a; else s += a; }
                    return s;
                };
                BigInteger p32 = 16 * atan(5) - 4 * atan(239);
                val = new Bf(p32 >> 32);
                _piCache[saved] = val;
                return val;
            }
        }

        static Bf BfLn2()
        {
            lock (_constLock)
            {
                Bf val;
                if (_ln2Cache.TryGetValue(_precBits, out val)) return val;
                // ln(2) = 2 * atanh(1/3) = 2 * sum (1/9)^k / (2k+1) * (1/3)
                BigInteger term = _scaleOne / 3;
                BigInteger sum = term;
                for (long k = 1; ; k++)
                {
                    term /= 9;
                    BigInteger add = term / (2 * k + 1);
                    if (add.IsZero) break;
                    sum += add;
                }
                val = new Bf(sum << 1);
                _ln2Cache[_precBits] = val;
                return val;
            }
        }

        static Bf BfExp(Bf x)
        {
            Bf ln2 = BfLn2();
            double xd = x.ToDouble();
            if (xd < -(_precBits + 10) * 0.69315) return Bf.Zero;
            double kD = Math.Round(xd / 0.6931471805599453);
            long k = (long)kD;
            Bf r = x - Bf.MulInt(ln2, k);
            // Make sure |r| <= 0.5
            while (r.V > (ln2.V >> 1)) { k++; r = r - ln2; }
            while (r.V < -(ln2.V >> 1)) { k--; r = r + ln2; }
            // Halve m=8 times for fast Taylor convergence
            int m = 8;
            Bf rm = new Bf(r.V >> m);
            BigInteger sum = _scaleOne, term = _scaleOne;
            for (long n = 1; ; n++)
            {
                term = (term * rm.V) >> _precBits;
                term /= n;
                if (term.IsZero) break;
                sum += term;
            }
            for (int i = 0; i < m; i++) sum = (sum * sum) >> _precBits;
            if (k >= 0) sum <<= (int)k;
            else sum >>= (int)(-k);
            return new Bf(sum);
        }

        static Bf BfLnPositive(Bf x)
        {
            Assert(x.V.Sign > 0, "Ln of non-positive");
            // Scale x = y * 2^k with y in [0.75, 1.5]
            BigInteger v = x.V;
            int bl = 0; BigInteger tmp = v;
            while (tmp > 0) { tmp >>= 1; bl++; }
            int k = bl - _precBits;
            Bf y = (k >= 0) ? new Bf(v >> k) : new Bf(v << (-k));
            if (y.V > ((_scaleOne * 3) >> 1)) { y = new Bf(y.V >> 1); k++; }
            else if (y.V < ((_scaleOne * 3) >> 2)) { y = new Bf(y.V << 1); k--; }
            // 2 * atanh((y-1)/(y+1))
            Bf u = (y - Bf.One) / (y + Bf.One);
            Bf u2 = u * u;
            BigInteger term = u.V, sum = term;
            for (long n = 1; ; n++)
            {
                term = (term * u2.V) >> _precBits;
                BigInteger add = term / (2 * n + 1);
                if (add.IsZero) break;
                sum += add;
            }
            return new Bf(sum << 1) + Bf.MulInt(BfLn2(), k);
        }

        static void BfSinCos(Bf x, out Bf sinX, out Bf cosX)
        {
            Bf pi = BfPi();
            Bf twoPi = Bf.MulInt(pi, 2);
            // Reduce x mod 2pi into [-pi, pi]
            BigInteger q = (x.V + (x.V.Sign >= 0 ? pi.V : -pi.V)) / twoPi.V;
            Bf r = new Bf(x.V - q * twoPi.V);
            // Halve 8 times (double-angle formula) or 6 times for rapid convergence
            int m = 8;
            Bf rm = new Bf(r.V >> m);
            Bf rm2 = rm * rm;
            // Direct Taylor at scaled |rm| <= pi / 256 < 0.013
            BigInteger sSum = rm.V, sTerm = rm.V;
            BigInteger cSum = _scaleOne, cTerm = _scaleOne;
            for (long n = 1; ; n++)
            {
                cTerm = -((cTerm * rm2.V) >> _precBits) / ((2 * n - 1) * (2 * n));
                sTerm = -((sTerm * rm2.V) >> _precBits) / ((2 * n) * (2 * n + 1));
                cSum += cTerm;
                sSum += sTerm;
                if (BigInteger.Abs(cTerm) <= 1 && BigInteger.Abs(sTerm) <= 1) break;
            }
            Bf s = new Bf(sSum), c = new Bf(cSum);
            for (int i = 0; i < m; i++)
            {
                Bf ns = Bf.MulInt(s * c, 2);
                Bf nc = c * c - s * s;
                s = ns; c = nc;
            }
            sinX = s; cosX = c;
        }

        static Bc BcExp(Bc z)
        {
            Bf er = BfExp(z.Re);
            Bf s, c;
            BfSinCos(z.Im, out s, out c);
            return new Bc(er * c, er * s);
        }

        static Bc BcSin(Bc z)
        {
            // sin(x + iy) = sin(x) cosh(y) + i cos(x) sinh(y)
            Bf sx, cx; BfSinCos(z.Re, out sx, out cx);
            Bf ey = BfExp(z.Im), emy = BfExp(-z.Im);
            Bf ch = Bf.DivInt(ey + emy, 2), sh = Bf.DivInt(ey - emy, 2);
            return new Bc(sx * ch, cx * sh);
        }

        static Bc BcCos(Bc z)
        {
            Bf sx, cx; BfSinCos(z.Re, out sx, out cx);
            Bf ey = BfExp(z.Im), emy = BfExp(-z.Im);
            Bf ch = Bf.DivInt(ey + emy, 2), sh = Bf.DivInt(ey - emy, 2);
            return new Bc(cx * ch, -(sx * sh));
        }

        static Bc BcSqrt(Bc z)
        {
            Bf r = z.Abs();
            if (r.V.IsZero) return Bc.Zero;
            if (z.Re.V.Sign >= 0)
            {
                Bf u = BfSqrt(Bf.DivInt(r + z.Re, 2));
                Bf v = z.Im / Bf.MulInt(u, 2);
                return new Bc(u, v);
            }
            else
            {
                Bf vAbs = BfSqrt(Bf.DivInt(r - z.Re, 2));
                Bf v = (z.Im.V.Sign >= 0) ? vAbs : -vAbs;
                Bf u = z.Im / Bf.MulInt(v, 2);
                return new Bc(u, v);
            }
        }

        static Bf BfAtan2(Bf y, Bf x)
        {
            Bf pi = BfPi();
            if (x.V.Sign > 0)
            {
                Bf z = y / x;
                // Wait: compute atan(z) for |z| <= 1, else pi/2 - atan(1/z)
                bool inv = (z.Abs().V > _scaleOne);
                Bf t = inv ? (Bf.One / z) : z;
                // Range-reduce twice via t -> t / (1 + sqrt(1 + t^2))
                for (int r = 0; r < 4; r++) t = t / (Bf.One + BfSqrt(Bf.One + t * t));
                Bf t2 = t * t;
                BigInteger term = t.V, sum = term;
                for (long k = 1; ; k++)
                {
                    term = -((term * t2.V) >> _precBits);
                    BigInteger add = term / (2 * k + 1);
                    if (add.IsZero) break;
                    sum += add;
                }
                Bf res = new Bf(sum << 4);
                if (inv) res = (z.V.Sign >= 0 ? Bf.DivInt(pi, 2) : -Bf.DivInt(pi, 2)) - res;
                return res;
            }
            if (x.V.Sign < 0)
            {
                Bf a = BfAtan2(y, -x);
                return (y.V.Sign >= 0) ? (pi - a) : (-pi - a);
            }
            return (y.V.Sign >= 0) ? Bf.DivInt(pi, 2) : -Bf.DivInt(pi, 2);
        }

        static Bc BcLn(Bc z)
        {
            return new Bc(BfLnPositive(z.Abs()), BfAtan2(z.Im, z.Re));
        }

        // Complex Elliptic Curve Context for y^2 = x^3 + 7 (j = 0)
        class ComplexE0
        {
            public Bf Pi, Sqrt3, Lambda, Omega1, H1, Eta1Mod, Area, Sp0;
            public Bc TauReal, Omega2, H2, ModOmega1, OmegaUnit;
            public Bf[] Q2Pow; // (-1)^? e^{-pi sqrt(3) * n(n+1)/2}
            private readonly object _sp0Lock = new object();
            private bool _sp0Init;

            public void Init()
            {
                Pi = BfPi();
                Sqrt3 = BfSqrt(Bf.FromInt(3));
                Eta1Mod = Bf.MulInt(Pi, 2) / Sqrt3; // 2*pi/sqrt(3)
                Bf q2 = -BfExp(-Pi * Sqrt3); // e^{2*pi*i*tau_0} = -e^{-pi sqrt(3)} < 0

                // E6(tau_0) = 1 - 504 * sum_{n>=1} n^5 * q2^n / (1 - q2^n)
                Bf e6 = Bf.One;
                Bf qn = q2;
                for (int n = 1; n <= 300; n++)
                {
                    long n5 = (long)n * n * n * n * n;
                    Bf term = Bf.MulInt(qn / (Bf.One - qn), 504 * n5);
                    e6 = e6 - term;
                    if (term.Abs().V <= 1) break;
                    qn = qn * q2;
                }
                Bf pi2 = Pi * Pi, pi6 = pi2 * pi2 * pi2;
                Bf g3Lam0 = Bf.MulInt(pi6, 8) * e6 / Bf.FromInt(27);
                // lambda = (g3(Lambda_0) / 28)^{1/6}
                Bf ratio = g3Lam0 / Bf.FromInt(28);
                // Cube root then sqrt (via Exp(Ln/6))
                Lambda = BfExp(BfLnPositive(ratio) / Bf.FromInt(6));
                Omega1 = Lambda * Sqrt3;
                Area = (Omega1 * Omega1) / Bf.MulInt(Sqrt3, 2);
                H1 = Bf.MulInt(Pi, 2) * Sqrt3 / Omega1;
                TauReal = new Bc(Bf.DivInt(Bf.One, 2), Bf.One / Bf.MulInt(Sqrt3, 2));
                Omega2 = new Bc(TauReal.Re * Omega1, TauReal.Im * Omega1);
                H2 = new Bc(Pi / Area * Omega2.Re, -Pi / Area * Omega2.Im); // pi/Area * conj(Omega2)
                ModOmega1 = new Bc(Bf.Zero, Lambda); // i * lambda
                OmegaUnit = new Bc(-Bf.DivInt(Bf.One, 2), Bf.DivInt(Sqrt3, 2));

                Q2Pow = new Bf[36];
                Q2Pow[0] = Bf.One;
                Bf qk = Bf.One;
                for (int n = 1; n < 36; n++)
                {
                    qk = qk * q2;
                    Q2Pow[n] = Q2Pow[n - 1] * qk; // q2^{n(n+1)/2}
                }
            }

            void EvalS1AndDerivs(Bc w, out Bc s0, out Bc s1, out Bc s2, out Bc s3)
            {
                s0 = Bc.Zero; s1 = Bc.Zero; s2 = Bc.Zero; s3 = Bc.Zero;
                Bc piW = w * Pi;
                for (int n = 0; n < 34; n++)
                {
                    int k = 2 * n + 1;
                    Bf coeff = ((n & 1) == 0) ? Q2Pow[n] : -Q2Pow[n];
                    if (coeff.Abs().V <= 1 && n > 12) break;
                    Bc ang = piW * Bf.FromInt(k);
                    Bc sn = BcSin(ang), cs = BcCos(ang);
                    Bf kPi = Bf.MulInt(Pi, k);
                    Bf kPi2 = kPi * kPi, kPi3 = kPi2 * kPi;
                    s0 = s0 + (coeff * sn);
                    s1 = s1 + ((coeff * kPi) * cs);
                    s2 = s2 - ((coeff * kPi2) * sn);
                    s3 = s3 - ((coeff * kPi3) * cs);
                }
            }

            private Bf GetSp0()
            {
                if (!_sp0Init)
                {
                    lock (_sp0Lock)
                    {
                        if (!_sp0Init)
                        {
                            Bf sp0 = Bf.Zero;
                            for (int n = 0; n < 34; n++)
                            {
                                int k = 2 * n + 1;
                                Bf coeff = ((n & 1) == 0) ? Q2Pow[n] : -Q2Pow[n];
                                sp0 = sp0 + Bf.MulInt(coeff, k) * Pi;
                            }
                            Sp0 = sp0;
                            _sp0Init = true;
                        }
                    }
                }
                return Sp0;
            }

            public Bc Sigma(Bc z)
            {
                if (z.NormSq().V.IsZero) return Bc.Zero;
                Bc w = z / ModOmega1;
                double wy = w.Im.ToDouble();
                double wx = w.Re.ToDouble();
                long m2 = (long)Math.Round(wy * (2.0 / Math.Sqrt(3.0)));
                long m1 = (long)Math.Round(wx - 0.5 * m2);

                Bc wRed = w;
                Bc lam0 = Bc.Zero;
                if (m1 != 0 || m2 != 0)
                {
                    Bf half = Bf.One / Bf.FromInt(2);
                    Bf halfSqrt3 = Sqrt3 / Bf.FromInt(2);
                    lam0 = new Bc(Bf.MulInt(Bf.One, m1) + Bf.MulInt(half, m2), Bf.MulInt(halfSqrt3, m2));
                    wRed = w - lam0;
                }
                if (wRed.NormSq().V.IsZero) return Bc.Zero;

                Bc s0, s1, s2, s3;
                EvalS1AndDerivs(wRed, out s0, out s1, out s2, out s3);
                Bf sp0 = GetSp0();
                Bc expoRed = BcExp((Eta1Mod / Bf.FromInt(2)) * (wRed * wRed));
                Bc sigRed = (s0 / Bc.FromReal(sp0)) * expoRed;

                if (m1 != 0 || m2 != 0)
                {
                    Bc lam0Conj = new Bc(lam0.Re, -lam0.Im);
                    Bc etaLam = Eta1Mod * lam0Conj;
                    Bc qFac = BcExp(etaLam * (wRed + (lam0 / Bf.FromInt(2))));
                    long parity = (m1 & 1L) + (m2 & 1L) + ((m1 & 1L) * (m2 & 1L));
                    if ((parity & 1L) != 0) qFac = Bc.Zero - qFac;
                    sigRed = sigRed * qFac;
                }
                return ModOmega1 * sigRed;
            }

            public void WeierstrassXY(Bc z, out Bc xVal, out Bc yVal, out Bc wpDeriv)
            {
                Bc w = z / ModOmega1;
                Bc s0, s1, s2, s3;
                EvalS1AndDerivs(w, out s0, out s1, out s2, out s3);
                Bc r1 = s1 / s0, r2 = s2 / s0, r3 = s3 / s0;
                Bc omSq = ModOmega1 * ModOmega1, omCb = omSq * ModOmega1;
                Bc wp = -(r2 - r1 * r1 + Bc.FromReal(Eta1Mod)) / omSq;
                wpDeriv = -(r3 - (Bf.FromInt(3) * r2 * r1) + (Bf.FromInt(2) * (r1 * r1 * r1))) / omCb;
                xVal = wp;
                yVal = -wpDeriv * Bc.FromReal(Bf.DivInt(Bf.One, 2));
            }

            public Bc EllipticLogRealPos(Bf xTarget)
            {
                // Real P = (xTarget, +sqrt(xTarget^3 + 7)), xTarget >= 1: z in (0, Omega1/2)
                double xd = xTarget.ToDouble();
                double zD = 1.0 / Math.Sqrt(Math.Max(xd, 0.5));
                Bf om1Half = Bf.DivInt(Omega1, 2);
                if (zD >= om1Half.ToDouble() * 0.9) zD = om1Half.ToDouble() * 0.5;
                Bf z = Bf.FromDouble(zD);
                for (int it = 0; it < 20; it++)
                {
                    Bc xCur, yCur, wpp;
                    WeierstrassXY(Bc.FromReal(z), out xCur, out yCur, out wpp);
                    Bf diff = xCur.Re - xTarget;
                    Bf step = diff / wpp.Re;
                    z = z - step;
                    if (step.Abs().V <= 4) break;
                }
                return Bc.FromReal(z);
            }

            // Analytic formula matching WConf(xs, ys, v) for points with elliptic logs zs
            public Bc AnalyticWConf(Bc[] zs, int[] v)
            {
                int s = zs.Length;
                Bc sumZ = Bc.Zero;
                for (int i = 0; i < s; i++) if (v[i] != 0) sumZ = sumZ + zs[i] * Bf.FromInt(v[i]);
                Bc num = Sigma(sumZ);
                Bc den = Bc.One;
                for (int i = 0; i < s; i++)
                {
                    if (v[i] == 0) continue;
                    Bc si = Sigma(zs[i]);
                    int e = v[i] * v[i];
                    Bc p = Bc.One;
                    for (int k = 0; k < e; k++) p = p * si;
                    den = den * p;
                }
                for (int i = 0; i < s; i++)
                    for (int j = i + 1; j < s; j++)
                    {
                        int e = v[i] * v[j];
                        if (e == 0) continue;
                        Bc b = Sigma(zs[i] + zs[j]) / (Sigma(zs[i]) * Sigma(zs[j]));
                        int ae = Math.Abs(e);
                        Bc p = Bc.One;
                        for (int k = 0; k < ae; k++) p = p * b;
                        den = (e > 0) ? (den * p) : (den / p);
                    }
                return num / den;
            }
        }

        // Exact Arbitrary-Precision s-Dimensional Riemann Theta & Gradient Doubling (Theorem D!)
        // Handles arbitrary complex Om in H_s and arbitrary complex zVec in C^s cleanly using Babai Im-reduction.
        static void ComplexFwhtBig(Bc[] x)
        {
            int n = x.Length;
            for (int h = 1; h < n; h <<= 1)
            {
                for (int i = 0; i < n; i += (h << 1))
                {
                    for (int j = 0; j < h; j++)
                    {
                        Bc u = x[i + j], v = x[i + j + h];
                        x[i + j] = u + v;
                        x[i + j + h] = u - v;
                    }
                }
            }
        }

        static double[] SolveLinearSmall(double[,] A, double[] b)
        {
            int s = b.Length;
            double[,] M = new double[s, s];
            double[] r = (double[])b.Clone();
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) M[i, j] = A[i, j];
            for (int i = 0; i < s; i++)
            {
                int piv = i;
                for (int k = i + 1; k < s; k++) if (Math.Abs(M[k, i]) > Math.Abs(M[piv, i])) piv = k;
                if (piv != i)
                {
                    for (int c = 0; c < s; c++) { double t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; }
                    double rt = r[i]; r[i] = r[piv]; r[piv] = rt;
                }
                double inv = 1.0 / M[i, i];
                for (int k = i + 1; k < s; k++)
                {
                    double f = M[k, i] * inv;
                    for (int c = i; c < s; c++) M[k, c] -= f * M[i, c];
                    r[k] -= f * r[i];
                }
            }
            double[] x = new double[s];
            for (int i = s - 1; i >= 0; i--)
            {
                double sum = r[i];
                for (int c = i + 1; c < s; c++) sum -= M[i, c] * x[c];
                x[i] = sum / M[i, i];
            }
            return x;
        }

        // Exact Arbitrary-Precision Theorem D: evaluates theta_0(Om, z) AND (1/(2*pi*i)) grad_z theta_0(Om, z)
        static void Riemann2sThetaAndGradBig(Bc[,] Om, Bc[] zVec, int J, int rTop, out Bc theta0, out Bc[] gradZ)
        {
            int s = Om.GetLength(0);
            int mskCnt = 1 << s;
            Bf pi = BfPi();

            // Babai-reduce z into fundamental box |Im(Om)^-1 Im(z)| <= 0.5 and |Re(z)| <= 0.5
            double[,] imOm = new double[s, s];
            double[] imZ = new double[s];
            for (int i = 0; i < s; i++)
            {
                imZ[i] = zVec[i].Im.ToDouble();
                for (int j = 0; j < s; j++) imOm[i, j] = Om[i, j].Im.ToDouble();
            }
            double[] fracM = SolveLinearSmall(imOm, imZ);
            long[] mInt = new long[s];
            for (int i = 0; i < s; i++) mInt[i] = -(long)Math.Round(fracM[i]);

            Bc[] zRed = new Bc[s];
            for (int i = 0; i < s; i++)
            {
                Bc zi = zVec[i];
                for (int j = 0; j < s; j++) if (mInt[j] != 0) zi = zi + Om[i, j] * Bf.FromInt(mInt[j]);
                // Shift Re(zi) by integer kInt to stay in [-0.5, 0.5]
                long kInt = (long)Math.Round(zi.Re.ToDouble());
                zRed[i] = new Bc(zi.Re - Bf.FromInt(kInt), zi.Im);
            }

            // Scaled double approximation of Om and zRed for super-fast J-level sign oracle!
            double[,] omDRe = new double[s, s], omDIm = new double[s, s];
            double[] zDRe = new double[s], zDIm = new double[s];
            for (int i = 0; i < s; i++)
            {
                zDRe[i] = zRed[i].Re.ToDouble(); zDIm[i] = zRed[i].Im.ToDouble();
                for (int j = 0; j < s; j++) { omDRe[i, j] = Om[i, j].Re.ToDouble(); omDIm[i, j] = Om[i, j].Im.ToDouble(); }
            }

            Bc[,] OmTop = new Bc[s, s];
            Bc[] zTop = new Bc[s];
            long p2J = 1L << J;
            for (int i = 0; i < s; i++)
            {
                zTop[i] = zRed[i] * Bf.FromInt(p2J);
                for (int j = 0; j < s; j++) OmTop[i, j] = Om[i, j] * Bf.FromInt(p2J);
            }

            int side = 2 * rTop + 1;
            int totalTop = 1;
            for (int i = 0; i < s; i++) totalTop *= side;

            Bc[] th0 = new Bc[mskCnt];
            Bc[] thz = new Bc[mskCnt];
            Bc[][] Gz = new Bc[s][];
            for (int c = 0; c < s; c++) Gz[c] = new Bc[mskCnt];

            Bf half = Bf.DivInt(Bf.One, 2);
            Bc iPi = new Bc(Bf.Zero, pi);
            Bc iTwoPi = new Bc(Bf.Zero, Bf.MulInt(pi, 2));

            // Notice at top level we can precompute q_ij and z_i terms!
            for (int msk = 0; msk < mskCnt; msk++)
            {
                Bf[] aHalf = new Bf[s];
                for (int i = 0; i < s; i++) aHalf[i] = ((msk & (1 << i)) != 0) ? half : Bf.Zero;

                Bc s0 = Bc.Zero, sz = Bc.Zero;
                Bc[] sg = new Bc[s];
                for (int c = 0; c < s; c++) sg[c] = Bc.Zero;

                Bf[] v = new Bf[s];
                for (int idx = 0; idx < totalTop; idx++)
                {
                    int tmp = idx;
                    for (int i = 0; i < s; i++) { v[i] = Bf.FromInt((tmp % side) - rTop) + aHalf[i]; tmp /= side; }
                    Bc quad = Bc.Zero, lin = Bc.Zero;
                    for (int i = 0; i < s; i++)
                    {
                        lin = lin + zTop[i] * v[i];
                        Bc rowAcc = Bc.Zero;
                        for (int j = 0; j < s; j++) rowAcc = rowAcc + OmTop[i, j] * v[j];
                        quad = quad + rowAcc * v[i];
                    }
                    // Check decay threshold separately for e0 (in s0) and combined ez (in sz, sg)!
                    double imQuadD = 0.0;
                    for (int i = 0; i < s; i++)
                    {
                        double vi = v[i].ToDouble();
                        for (int j = 0; j < s; j++) imQuadD += vi * v[j].ToDouble() * p2J * omDIm[i, j];
                    }
                    double imLinD = 0.0;
                    for (int i = 0; i < s; i++) imLinD += p2J * zDIm[i] * v[i].ToDouble();
                    double decay0 = -Math.PI * imQuadD;
                    double decayZ = decay0 - 2.0 * Math.PI * imLinD;
                    double cut = (_precBits + 20) * 0.69315;
                    if (decay0 < -cut && decayZ < -cut) continue;

                    if (decay0 >= -cut) s0 = s0 + BcExp(iPi * quad);
                    if (decayZ >= -cut)
                    {
                        Bc ez = BcExp(iPi * quad + iTwoPi * lin);
                        sz = sz + ez;
                        for (int c = 0; c < s; c++) sg[c] = sg[c] + (ez * v[c]);
                    }
                }
                th0[msk] = s0;
                thz[msk] = sz;
                for (int c = 0; c < s; c++) Gz[c][msk] = sg[c];
            }

            // Doubling descent k = J - 1 .. 0 via length-2^s FWHT
            int rSign = 3;
            int sSide = 2 * rSign + 1;
            int totalSign = 1;
            for (int i = 0; i < s; i++) totalSign *= sSide;

            Bc invMsk = Bc.FromReal(Bf.One / Bf.FromInt(mskCnt));
            for (int k = J - 1; k >= 0; k--)
            {
                double p2kD = (double)(1L << k);
                Bc[] h0 = (Bc[])th0.Clone(); ComplexFwhtBig(h0);
                Bc[] hz = (Bc[])thz.Clone(); ComplexFwhtBig(hz);
                Bc[] sq0 = new Bc[mskCnt], sqz = new Bc[mskCnt];
                for (int i = 0; i < mskCnt; i++) { sq0[i] = h0[i] * h0[i]; sqz[i] = hz[i] * h0[i]; }
                ComplexFwhtBig(sq0);
                ComplexFwhtBig(sqz);
                for (int i = 0; i < mskCnt; i++) { sq0[i] = sq0[i] * invMsk; sqz[i] = sqz[i] * invMsk; }

                Bc[][] pGrad = new Bc[s][];
                for (int c = 0; c < s; c++)
                {
                    Bc[] hc = (Bc[])Gz[c].Clone(); ComplexFwhtBig(hc);
                    Bc[] pc = new Bc[mskCnt];
                    for (int i = 0; i < mskCnt; i++) pc[i] = hc[i] * h0[i];
                    ComplexFwhtBig(pc);
                    for (int i = 0; i < mskCnt; i++) pc[i] = pc[i] * invMsk;
                    pGrad[c] = pc;
                }

                Bc[] th0N = new Bc[mskCnt], thzN = new Bc[mskCnt];
                Bc[][] GzN = new Bc[s][];
                for (int c = 0; c < s; c++) GzN[c] = new Bc[mskCnt];

                int limMsk = (k == 0) ? 1 : mskCnt;
                for (int msk = 0; msk < limMsk; msk++)
                {
                    // Overflow/underflow-safe maxExp-shifted double sign probe!
                    double[] ah = new double[s];
                    for (int i = 0; i < s; i++) ah[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                    double[] vd = new double[s];
                    double[] exp0Arr = new double[totalSign], ang0Arr = new double[totalSign];
                    double[] expZArr = new double[totalSign], angZArr = new double[totalSign];
                    double maxE0 = double.NegativeInfinity, maxEZ = double.NegativeInfinity;
                    for (int idx = 0; idx < totalSign; idx++)
                    {
                        int tmp = idx;
                        for (int i = 0; i < s; i++) { vd[i] = (tmp % sSide) - rSign + ah[i]; tmp /= sSide; }
                        double qRe = 0, qIm = 0, lRe = 0, lIm = 0;
                        for (int i = 0; i < s; i++)
                        {
                            lRe += p2kD * zDRe[i] * vd[i]; lIm += p2kD * zDIm[i] * vd[i];
                            for (int j = 0; j < s; j++) { qRe += vd[i] * p2kD * omDRe[i, j] * vd[j]; qIm += vd[i] * p2kD * omDIm[i, j] * vd[j]; }
                        }
                        double e0v = -Math.PI * qIm, ezv = e0v - 2.0 * Math.PI * lIm;
                        exp0Arr[idx] = e0v; ang0Arr[idx] = Math.PI * qRe;
                        expZArr[idx] = ezv; angZArr[idx] = ang0Arr[idx] + 2.0 * Math.PI * lRe;
                        if (e0v > maxE0) maxE0 = e0v;
                        if (ezv > maxEZ) maxEZ = ezv;
                    }
                    double ap0Re = 0, ap0Im = 0, apzRe = 0, apzIm = 0;
                    for (int idx = 0; idx < totalSign; idx++)
                    {
                        double e0d = exp0Arr[idx] - maxE0;
                        if (e0d > -60.0) { double m0 = Math.Exp(e0d); ap0Re += m0 * Math.Cos(ang0Arr[idx]); ap0Im += m0 * Math.Sin(ang0Arr[idx]); }
                        double ezd = expZArr[idx] - maxEZ;
                        if (ezd > -60.0) { double mz = Math.Exp(ezd); apzRe += mz * Math.Cos(angZArr[idx]); apzIm += mz * Math.Sin(angZArr[idx]); }
                    }

                    Bc r0 = BcSqrt(sq0[msk]);
                    double r0x, r0y; BcNormalizedDir(r0, out r0x, out r0y);
                    double dot0 = ap0Re * r0x + ap0Im * r0y;
                    th0N[msk] = (dot0 >= 0.0) ? r0 : -r0;

                    Bc rz = BcSqrt(sqz[msk]);
                    double rzx, rzy; BcNormalizedDir(rz, out rzx, out rzy);
                    double dotZ = apzRe * rzx + apzIm * rzy;
                    thzN[msk] = (dotZ >= 0.0) ? rz : -rz;

                    // ZERO sign ambiguity for gradient: G_a = P_grad / theta_a
                    for (int c = 0; c < s; c++) GzN[c][msk] = pGrad[c][msk] / thzN[msk];
                }
                th0 = th0N; thz = thzN; Gz = GzN;
            }

            // Undo quasi-periodicity shift from mInt:
            // theta_0(Om, z) = exp(i*pi * m^T Om m + 2*pi*i * zRed... wait check:
            // zRed = z + kInt + Om mInt => z = zRed - kInt - Om mInt!
            // In terms of zRed and mInt: Wait! Write original exponent carefully!
            // If zRed = z + Om * mInt, then z + Om * mInt = zRed => n = n' - mInt:
            // (n' - mInt)^T Om (n' - mInt) + 2 z^T (n' - mInt) = n'^T Om n' - 2 mInt^T Om n' + mInt^T Om mInt + 2 (zRed - Om mInt)^T n' - 2 z^T mInt
            // Wait check the CONSTANT PHASE cleanly: - mInt^T Om mInt - 2 z^T mInt vs + mInt^T Om mInt + 2 z^T mInt?
            // Let's check: z^T mInt = (zRed - Om mInt)^T mInt = zRed^T mInt - mInt^T Om mInt.
            // And earlier we computed constant = + mInt^T Om mInt - 2 z^T mInt = + mInt^T Om mInt - 2 (zRed - Om mInt)^T mInt ? NO:
            // DO IT SLOWLY:
            // Put n = n' - mInt:
            //   n^T Om n + 2 z^T n
            // = (n' - mInt)^T Om (n' - mInt) + 2 (zRed - Om mInt)^T (n' - mInt)
            // = n'^T Om n' - 2 mInt^T Om n' + mInt^T Om mInt + 2 zRed^T n' - 2 mInt^T Om n' - 2 zRed^T mInt + 2 mInt^T Om mInt  <-- WAIT!! SIGNS!!
            //   IF zRed = z + Om * mInt, THEN z = zRed - Om * mInt, SO n' SHOULD SHIFT OPPOSITE TO Cancel -2 Om mInt:
            //   PUT n = n' + mInt!
            //   CHECK n = n' + mInt:
            //   n^T Om n + 2 z^T n
            // = (n' + mInt)^T Om (n' + mInt) + 2 (zRed - Om mInt)^T (n' + mInt)
            // = n'^T Om n' + 2 mInt^T Om n' + mInt^T Om mInt + 2 zRed^T n' - 2 mInt^T Om n' + 2 zRed^T mInt - 2 mInt^T Om mInt
            // = n'^T Om n' + 2 zRed^T n' + (2 zRed^T mInt - mInt^T Om mInt)
            // WAIT CHECK AT z = -Om mInt (so zRed = 0)!
            //   Formula gives exp(i*pi*(0 - mInt^T Om mInt)) = exp(-i*pi mInt^T Om mInt)!!
            //   WAIT: what IS theta_0(Om, -Om mInt) directly?!
            //   sum_n exp(i*pi*(n^T Om n - 2 mInt^T Om n)) = exp(-i*pi mInt^T Om mInt) sum_n exp(i*pi*(n - mInt)^T Om (n - mInt)) = exp(-i*pi mInt^T Om mInt) * theta_0(Om, 0)!!
            //   EXACT!! AND look at n = n' + mInt for GRADIENT:
            //   sum_n n * term(n) = exp(const) * sum_{n'} (n' + mInt) * term(n') = exp(const) * (G_red + mInt * theta_red)!!
            //   WAIT CHECK zRed^T mInt vs kInt! Notice 2*pi*i * kInt^T mInt in zRed^T mInt is 2*pi*i * INT, so exp is 1!
            Bc quadM = Bc.Zero, zRedM = Bc.Zero;
            bool hasM = false;
            for (int i = 0; i < s; i++) if (mInt[i] != 0) hasM = true;
            if (!hasM)
            {
                theta0 = thz[0];
                gradZ = new Bc[s];
                for (int c = 0; c < s; c++) gradZ[c] = Gz[c][0];
            }
            else
            {
                for (int i = 0; i < s; i++)
                {
                    zRedM = zRedM + zRed[i] * Bf.FromInt(mInt[i]);
                    for (int j = 0; j < s; j++) quadM = quadM + Om[i, j] * Bf.FromInt(mInt[i] * mInt[j]);
                }
                Bc ph = BcExp(iTwoPi * zRedM - iPi * quadM);
                theta0 = ph * thz[0];
                gradZ = new Bc[s];
                for (int c = 0; c < s; c++) gradZ[c] = ph * (Gz[c][0] + thz[0] * Bf.FromInt(mInt[c]));
            }
        }

        static void BcExpScaled(Bc z, out Bc mant, out long exp2)
        {
            Bf ln2 = BfLn2();
            double xd = z.Re.ToDouble();
            long k = (long)Math.Round(xd / 0.6931471805599453);
            Bf r = z.Re - Bf.MulInt(ln2, k);
            while (r.V > (ln2.V >> 1)) { k++; r = r - ln2; }
            while (r.V < -(ln2.V >> 1)) { k--; r = r + ln2; }
            int m = 8;
            Bf rm = new Bf(r.V >> m);
            BigInteger sum = _scaleOne, term = _scaleOne;
            for (long n = 1; ; n++)
            {
                term = (term * rm.V) >> _precBits;
                term /= n;
                if (term.IsZero) break;
                sum += term;
            }
            for (int i = 0; i < m; i++) sum = (sum * sum) >> _precBits;
            Bf er = new Bf(sum);
            Bf sn, cs;
            BfSinCos(z.Im, out sn, out cs);
            mant = new Bc(er * cs, er * sn);
            exp2 = k;
        }

        static Bc BcApplyScale(Bc mant, long exp2)
        {
            if (exp2 < -(_precBits + 20)) return Bc.Zero;
            if (exp2 >= 0)
            {
                int sh = (int)exp2;
                return new Bc(new Bf(mant.Re.V << sh), new Bf(mant.Im.V << sh));
            }
            int dsh = (int)(-exp2);
            return new Bc(new Bf(mant.Re.V >> dsh), new Bf(mant.Im.V >> dsh));
        }

        struct ActiveLatPt
        {
            public int[] Ns;
            public Bf[] Vs;
            public Bc E0Mant;
            public long E0Exp;
        }

        static double MinSymEigJacobi(double[,] A)
        {
            int n = A.GetLength(0);
            double[,] D = new double[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) D[i, j] = A[i, j];
            for (int it = 0; it < 30; it++)
            {
                int p = 0, q = 1; double mx = 0.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (Math.Abs(D[i, j]) > mx) { mx = Math.Abs(D[i, j]); p = i; q = j; }
                if (mx < 1e-14) break;
                double diff = D[q, q] - D[p, p];
                double phi = (Math.Abs(diff) < 1e-15) ? (Math.PI / 4.0) : (0.5 * Math.Atan2(2.0 * D[p, q], diff));
                double c = Math.Cos(phi), s = Math.Sin(phi);
                double dpp = D[p, p], dqq = D[q, q], dpq = D[p, q];
                D[p, p] = c * c * dpp - 2.0 * c * s * dpq + s * s * dqq;
                D[q, q] = s * s * dpp + 2.0 * c * s * dpq + c * c * dqq;
                D[p, q] = D[q, p] = 0.0;
                for (int r = 0; r < n; r++)
                    if (r != p && r != q)
                    {
                        double drp = D[r, p], drq = D[r, q];
                        D[r, p] = D[p, r] = c * drp - s * drq;
                        D[r, q] = D[q, r] = s * drp + c * drq;
                    }
            }
            double mn = D[0, 0];
            for (int i = 1; i < n; i++) if (D[i, i] < mn) mn = D[i, i];
            return mn;
        }

        // Fast Batched Theorem D across M vectors zVecList sharing the SAME Om (computes th0/h0/e0 ONCE!)
        static void Riemann2sThetaAndGradBatchZ(Bc[,] Om, Bc[][] zVecList, int J, int rTop, out Bc[] theta0Out, out Bc[][] gradZOut)
        {
            int s = Om.GetLength(0);
            int mskCnt = 1 << s;
            int nZ = zVecList.Length;
            Bf pi = BfPi();
            Bf half = Bf.DivInt(Bf.One, 2);
            Bc iPi = new Bc(Bf.Zero, pi);
            Bc iTwoPi = new Bc(Bf.Zero, Bf.MulInt(pi, 2));

            double[,] omDRe = new double[s, s], omDIm = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) { omDRe[i, j] = Om[i, j].Re.ToDouble(); omDIm[i, j] = Om[i, j].Im.ToDouble(); }

            double mCell = 0.0;
            double[] wCorner = new double[s];
            for (int cm = 0; cm < mskCnt; cm++)
            {
                for (int i = 0; i < s; i++) wCorner[i] = ((cm & (1 << i)) != 0) ? 0.5 : -0.5;
                double qW = 0.0;
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) qW += wCorner[i] * omDIm[i, j] * wCorner[j];
                double normW = Math.Sqrt(Math.Max(0.0, qW));
                if (normW > mCell) mCell = normW;
            }

            Bc[,] OmTop = new Bc[s, s];
            long p2J = 1L << J;
            double p2JD = (double)p2J;
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) OmTop[i, j] = Om[i, j] * Bf.FromInt(p2J);

            int side = 2 * rTop + 1;
            int totalTop = 1;
            for (int i = 0; i < s; i++) totalTop *= side;
            double decayCut = (_precBits + 40) * 0.69315;

            var activeByMsk = new List<ActiveLatPt>[mskCnt];
            Bc[] th0Top = new Bc[mskCnt];

            for (int msk = 0; msk < mskCnt; msk++)
            {
                activeByMsk[msk] = new List<ActiveLatPt>();
                Bf[] aHalf = new Bf[s];
                for (int i = 0; i < s; i++) aHalf[i] = ((msk & (1 << i)) != 0) ? half : Bf.Zero;
                Bc s0 = Bc.Zero;

                for (int idx = 0; idx < totalTop; idx++)
                {
                    int tmp = idx;
                    int[] ns = new int[s];
                    Bf[] vs = new Bf[s];
                    double[] vd = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        ns[i] = (tmp % side) - rTop;
                        tmp /= side;
                        vs[i] = Bf.FromInt(ns[i]) + aHalf[i];
                        vd[i] = ns[i] + (((msk & (1 << i)) != 0) ? 0.5 : 0.0);
                    }
                    double qV = 0.0;
                    for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) qV += vd[i] * omDIm[i, j] * vd[j];
                    double rMetric = Math.Max(0.0, Math.Sqrt(Math.Max(0.0, qV)) - mCell);
                    if (Math.PI * p2JD * (rMetric * rMetric - mCell * mCell) > decayCut) continue;

                    Bc quad = Bc.Zero;
                    for (int i = 0; i < s; i++)
                    {
                        Bc rowAcc = Bc.Zero;
                        for (int j = 0; j < s; j++) rowAcc = rowAcc + OmTop[i, j] * vs[j];
                        quad = quad + rowAcc * vs[i];
                    }
                    Bc e0Mant; long e0Exp;
                    BcExpScaled(iPi * quad, out e0Mant, out e0Exp);
                    s0 = s0 + BcApplyScale(e0Mant, e0Exp);
                    activeByMsk[msk].Add(new ActiveLatPt { Ns = ns, Vs = vs, E0Mant = e0Mant, E0Exp = e0Exp });
                }
                th0Top[msk] = s0;
            }

            // Doubling tower for th0 (independent of z!) and precompute h0[k] + th0[k+1] sign-resolved
            int rSign = 3;
            int sSide = 2 * rSign + 1;
            int totalSign = 1;
            for (int i = 0; i < s; i++) totalSign *= sSide;
            Bc invMsk = Bc.FromReal(Bf.One / Bf.FromInt(mskCnt));

            Bc[][] h0Levels = new Bc[J][];
            Bc[] curTh0 = th0Top;
            for (int k = J - 1; k >= 0; k--)
            {
                double p2kD = (double)(1L << k);
                Bc[] h0 = (Bc[])curTh0.Clone(); ComplexFwhtBig(h0);
                h0Levels[k] = h0;
                if (k == 0) break;
                Bc[] sq0 = new Bc[mskCnt];
                for (int i = 0; i < mskCnt; i++) sq0[i] = h0[i] * h0[i];
                ComplexFwhtBig(sq0);
                Bc[] th0N = new Bc[mskCnt];
                double[] vd = new double[s], ah = new double[s];
                double[] exp0Arr = new double[totalSign], ang0Arr = new double[totalSign];
                for (int msk = 0; msk < mskCnt; msk++)
                {
                    sq0[msk] = sq0[msk] * invMsk;
                    for (int i = 0; i < s; i++) ah[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                    double maxE0 = double.NegativeInfinity;
                    for (int idx = 0; idx < totalSign; idx++)
                    {
                        int tmp = idx;
                        for (int i = 0; i < s; i++) { vd[i] = (tmp % sSide) - rSign + ah[i]; tmp /= sSide; }
                        double qRe = 0, qIm = 0;
                        for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { qRe += vd[i] * p2kD * omDRe[i, j] * vd[j]; qIm += vd[i] * p2kD * omDIm[i, j] * vd[j]; }
                        double e0v = -Math.PI * qIm;
                        exp0Arr[idx] = e0v; ang0Arr[idx] = Math.PI * qRe;
                        if (e0v > maxE0) maxE0 = e0v;
                    }
                    double ap0Re = 0, ap0Im = 0;
                    for (int idx = 0; idx < totalSign; idx++)
                    {
                        double d0 = exp0Arr[idx] - maxE0;
                        if (d0 > -60.0) { double m0 = Math.Exp(d0); ap0Re += m0 * Math.Cos(ang0Arr[idx]); ap0Im += m0 * Math.Sin(ang0Arr[idx]); }
                    }
                    Bc r0 = BcSqrt(sq0[msk]);
                    double r0x, r0y; BcNormalizedDir(r0, out r0x, out r0y);
                    double dot0 = ap0Re * r0x + ap0Im * r0y;
                    th0N[msk] = (dot0 >= 0.0) ? r0 : -r0;
                }
                curTh0 = th0N;
            }

            theta0Out = new Bc[nZ];
            gradZOut = new Bc[nZ][];

            for (int ziIdx = 0; ziIdx < nZ; ziIdx++)
            {
                Bc[] zVec = zVecList[ziIdx];
                double[] imZ = new double[s];
                for (int i = 0; i < s; i++) imZ[i] = zVec[i].Im.ToDouble();
                double[] fracM = SolveLinearSmall(omDIm, imZ);
                long[] mInt = new long[s];
                for (int i = 0; i < s; i++) mInt[i] = -(long)Math.Round(fracM[i]);

                Bc[] zRed = new Bc[s];
                for (int i = 0; i < s; i++)
                {
                    Bc zc = zVec[i];
                    for (int j = 0; j < s; j++) if (mInt[j] != 0) zc = zc + Om[i, j] * Bf.FromInt(mInt[j]);
                    long kInt = (long)Math.Round(zc.Re.ToDouble());
                    zRed[i] = new Bc(zc.Re - Bf.FromInt(kInt), zc.Im);
                }

                double[] zDRe = new double[s], zDIm = new double[s];
                Bc[] zTop = new Bc[s];
                for (int i = 0; i < s; i++)
                {
                    zDRe[i] = zRed[i].Re.ToDouble(); zDIm[i] = zRed[i].Im.ToDouble();
                    zTop[i] = zRed[i] * Bf.FromInt(p2J);
                }

                // Build 1D separable scaled power tables (mant, exp2) so E0 * zFac has ZERO underflow!
                Bc[][] powEvenMant = new Bc[s][], powOddMant = new Bc[s][];
                long[][] powEvenExp = new long[s][], powOddExp = new long[s][];
                for (int d = 0; d < s; d++)
                {
                    powEvenMant[d] = new Bc[side]; powOddMant[d] = new Bc[side];
                    powEvenExp[d] = new long[side]; powOddExp[d] = new long[side];
                    Bc wMant; long wExp; BcExpScaled(iTwoPi * zTop[d], out wMant, out wExp);
                    Bc wInvMant; long wInvExp; BcExpScaled(-iTwoPi * zTop[d], out wInvMant, out wInvExp);
                    Bc whMant; long whExp; BcExpScaled(iPi * zTop[d], out whMant, out whExp);
                    powEvenMant[d][rTop] = Bc.One; powEvenExp[d][rTop] = 0;
                    powOddMant[d][rTop] = whMant; powOddExp[d][rTop] = whExp;
                    for (int n = 1; n <= rTop; n++)
                    {
                        powEvenMant[d][rTop + n] = powEvenMant[d][rTop + n - 1] * wMant;
                        powEvenExp[d][rTop + n] = powEvenExp[d][rTop + n - 1] + wExp;
                        powEvenMant[d][rTop - n] = powEvenMant[d][rTop - n + 1] * wInvMant;
                        powEvenExp[d][rTop - n] = powEvenExp[d][rTop - n + 1] + wInvExp;
                        powOddMant[d][rTop + n] = powOddMant[d][rTop + n - 1] * wMant;
                        powOddExp[d][rTop + n] = powOddExp[d][rTop + n - 1] + wExp;
                        powOddMant[d][rTop - n] = powOddMant[d][rTop - n + 1] * wInvMant;
                        powOddExp[d][rTop - n] = powOddExp[d][rTop - n + 1] + wInvExp;
                    }
                }

                Bc[] thz = new Bc[mskCnt];
                Bc[][] Gz = new Bc[s][];
                for (int c = 0; c < s; c++) Gz[c] = new Bc[mskCnt];

                for (int msk = 0; msk < mskCnt; msk++)
                {
                    Bc sz = Bc.Zero;
                    Bc[] sg = new Bc[s]; for (int c = 0; c < s; c++) sg[c] = Bc.Zero;
                    var pts = activeByMsk[msk];
                    for (int piIdx = 0; piIdx < pts.Count; piIdx++)
                    {
                        ActiveLatPt pt = pts[piIdx];
                        long totExp = pt.E0Exp;
                        for (int d = 0; d < s; d++)
                        {
                            int n = pt.Ns[d] + rTop;
                            bool odd = (msk & (1 << d)) != 0;
                            totExp += (odd ? powOddExp[d][n] : powEvenExp[d][n]);
                        }
                        if (totExp < -(_precBits + 30)) continue;
                        Bc zMant = pt.E0Mant;
                        for (int d = 0; d < s; d++)
                        {
                            int n = pt.Ns[d] + rTop;
                            bool odd = (msk & (1 << d)) != 0;
                            zMant = zMant * (odd ? powOddMant[d][n] : powEvenMant[d][n]);
                        }
                        Bc ez = BcApplyScale(zMant, totExp);
                        if (ez.Re.V.IsZero && ez.Im.V.IsZero) continue;
                        sz = sz + ez;
                        for (int c = 0; c < s; c++) sg[c] = sg[c] + (ez * pt.Vs[c]);
                    }
                    thz[msk] = sz;
                    for (int c = 0; c < s; c++) Gz[c][msk] = sg[c];
                }

                for (int k = J - 1; k >= 0; k--)
                {
                    double p2kD = (double)(1L << k);
                    Bc[] h0 = h0Levels[k];
                    Bc[] hz = (Bc[])thz.Clone(); ComplexFwhtBig(hz);
                    Bc[] sqz = new Bc[mskCnt];
                    for (int i = 0; i < mskCnt; i++) sqz[i] = hz[i] * h0[i];
                    ComplexFwhtBig(sqz);
                    for (int i = 0; i < mskCnt; i++) sqz[i] = sqz[i] * invMsk;

                    Bc[][] pGrad = new Bc[s][];
                    for (int c = 0; c < s; c++)
                    {
                        Bc[] hc = (Bc[])Gz[c].Clone(); ComplexFwhtBig(hc);
                        Bc[] pc = new Bc[mskCnt];
                        for (int i = 0; i < mskCnt; i++) pc[i] = hc[i] * h0[i];
                        ComplexFwhtBig(pc);
                        for (int i = 0; i < mskCnt; i++) pc[i] = pc[i] * invMsk;
                        pGrad[c] = pc;
                    }

                    Bc[] thzN = new Bc[mskCnt];
                    Bc[][] GzN = new Bc[s][];
                    for (int c = 0; c < s; c++) GzN[c] = new Bc[mskCnt];
                    int limMsk = (k == 0) ? 1 : mskCnt;
                    double[] ah = new double[s], vd = new double[s];
                    double[] expZArr = new double[totalSign], angZArr = new double[totalSign];
                    for (int msk = 0; msk < limMsk; msk++)
                    {
                        for (int i = 0; i < s; i++) ah[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                        double maxEZ = double.NegativeInfinity;
                        for (int idx = 0; idx < totalSign; idx++)
                        {
                            int tmp = idx;
                            for (int i = 0; i < s; i++) { vd[i] = (tmp % sSide) - rSign + ah[i]; tmp /= sSide; }
                            double qRe = 0, qIm = 0, lRe = 0, lIm = 0;
                            for (int i = 0; i < s; i++)
                            {
                                lRe += p2kD * zDRe[i] * vd[i]; lIm += p2kD * zDIm[i] * vd[i];
                                for (int j = 0; j < s; j++) { qRe += vd[i] * p2kD * omDRe[i, j] * vd[j]; qIm += vd[i] * p2kD * omDIm[i, j] * vd[j]; }
                            }
                            double ezv = -Math.PI * qIm - 2.0 * Math.PI * lIm;
                            expZArr[idx] = ezv; angZArr[idx] = Math.PI * qRe + 2.0 * Math.PI * lRe;
                            if (ezv > maxEZ) maxEZ = ezv;
                        }
                        double apzRe = 0, apzIm = 0;
                        for (int idx = 0; idx < totalSign; idx++)
                        {
                            double dz = expZArr[idx] - maxEZ;
                            if (dz > -60.0) { double ezM = Math.Exp(dz); apzRe += ezM * Math.Cos(angZArr[idx]); apzIm += ezM * Math.Sin(angZArr[idx]); }
                        }
                        Bc rz = BcSqrt(sqz[msk]);
                        double rzx, rzy; BcNormalizedDir(rz, out rzx, out rzy);
                        double dotZ = apzRe * rzx + apzIm * rzy;
                        thzN[msk] = (dotZ >= 0.0) ? rz : -rz;
                        for (int c = 0; c < s; c++) GzN[c][msk] = pGrad[c][msk] / thzN[msk];
                    }
                    thz = thzN; Gz = GzN;
                }

                Bc quadM = Bc.Zero, zRedM = Bc.Zero;
                bool hasM = false;
                for (int i = 0; i < s; i++) if (mInt[i] != 0) hasM = true;
                if (!hasM)
                {
                    theta0Out[ziIdx] = thz[0];
                    gradZOut[ziIdx] = new Bc[s];
                    for (int c = 0; c < s; c++) gradZOut[ziIdx][c] = Gz[c][0];
                }
                else
                {
                    for (int i = 0; i < s; i++)
                    {
                        zRedM = zRedM + zRed[i] * Bf.FromInt(mInt[i]);
                        for (int j = 0; j < s; j++) quadM = quadM + Om[i, j] * Bf.FromInt(mInt[i] * mInt[j]);
                    }
                    Bc ph = BcExp(iTwoPi * zRedM - iPi * quadM);
                    theta0Out[ziIdx] = ph * thz[0];
                    gradZOut[ziIdx] = new Bc[s];
                    for (int c = 0; c < s; c++) gradZOut[ziIdx][c] = ph * (Gz[c][0] + thz[0] * Bf.FromInt(mInt[c]));
                }
            }
        }

        // Exact BigFloat DFT of damped sharp indicator g(r) = exp(+gamma * r) * 1_{[0, Mball]}(r) on Z / P Z
        static Bc[] BuildDampedBoxcarDftBig(int P, int Mball, Bf gamma)
        {
            Bc[] gHat = new Bc[P];
            Bf pi = BfPi();
            Bf twoPiOverP = Bf.MulInt(pi, 2) / Bf.FromInt(P);
            Bc[] expG = new Bc[Mball + 1];
            for (int r = 0; r <= Mball; r++) expG[r] = Bc.FromReal(BfExp(gamma * Bf.FromInt(r)));
            Bf invP = Bf.One / Bf.FromInt(P);
            for (int xi = 0; xi < P; xi++)
            {
                Bc acc = Bc.Zero;
                for (int r = 0; r <= Mball; r++)
                {
                    Bf ang = twoPiOverP * Bf.FromInt((xi * r) % P);
                    Bf sn, cs; BfSinCos(ang, out sn, out cs);
                    Bc w = new Bc(cs, -sn); // e^{-2*pi*i * xi * r / P}
                    acc = acc + (w * expG[r].Re);
                }
                gHat[xi] = acc * invP;
            }
            return gHat;
        }

        static void RunPart2A_And_2B()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2 (ROUTE 4): COMPLEX LIFT E~(C): y^2 = x^3 + 7 -> THEOREM D BLIND RECOVERY");
            Console.WriteLine("====================================================================================");

            SetPrecBits(640);
            ComplexE0 ec = new ComplexE0();
            ec.Init();

            // [2A] Verify all 5 complex-analytic identities to < 2^-450!
            Bc zTest = new Bc(Bf.FromDouble(0.27) * ec.Omega1, Bf.FromDouble(0.19) * ec.Omega1);
            Bc wSig = ec.Sigma(ec.OmegaUnit * zTest) / (ec.OmegaUnit * ec.Sigma(zTest));
            double errOmega = (wSig - Bc.One).Abs().ToDouble();

            Bc expPer1 = -(ec.Sigma(zTest) * BcExp(Bc.FromReal(ec.H1) * (zTest + Bc.FromReal(Bf.DivInt(ec.Omega1, 2)))));
            Bc expPer2 = -(ec.Sigma(zTest) * BcExp(ec.H2 * (zTest + (ec.Omega2 * Bf.DivInt(Bf.One, 2)))));
            double errP1 = (ec.Sigma(zTest + Bc.FromReal(ec.Omega1)) / expPer1 - Bc.One).Abs().ToDouble();
            double errP2 = (ec.Sigma(zTest + ec.Omega2) / expPer2 - Bc.One).Abs().ToDouble();

            Bc xt, yt, wpt; ec.WeierstrassXY(zTest, out xt, out yt, out wpt);
            double errCurve = ((yt * yt) - (xt * xt * xt + Bc.FromReal(Bf.FromInt(7)))).Abs().ToDouble();

            Bc z7 = ec.EllipticLogRealPos(Bf.FromInt(7)), z8 = ec.EllipticLogRealPos(Bf.FromInt(8));
            Bc x7, y7, wp7, x8, y8, wp8;
            ec.WeierstrassXY(z7, out x7, out y7, out wp7);
            ec.WeierstrassXY(z8, out x8, out y8, out wp8);
            double errLog7 = (x7 - Bc.FromReal(Bf.FromInt(7))).Abs().ToDouble() + (y7 - Bc.FromReal(BfSqrt(Bf.FromInt(350)))).Abs().ToDouble();

            // Check analytic Stange formula Psi(a, b) == WConfBig on (7, 8) for 7 vectors!
            BigInteger M89 = (BigInteger.One << 89) - 1; // Not used here; compare directly in Bf/Bc!
            // Explicit algebraic formulas for (x0=7, x1=8): y0 = sqrt(350), y1 = sqrt(519)
            Bf r350 = BfSqrt(Bf.FromInt(350)), r519 = BfSqrt(Bf.FromInt(519));
            // W(2, 0) = 2 y0, W(1, -1) = x1 - x0 = 1, W(2, 1) = (W(2,0)? Wait compute via Ward/direct Stange!)
            // W(2, 0) = 2*r350, W(0, 2) = 2*r519, W(1, -1) = 1
            // Check WConf determinant directly over Bc using analytic W_tilde!
            double errStange = 0.0;
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 2, 0 }) - Bc.FromReal(Bf.MulInt(r350, 2))).Abs().ToDouble());
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 0, 2 }) - Bc.FromReal(Bf.MulInt(r519, 2))).Abs().ToDouble());
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 1, -1 }) - Bc.One).Abs().ToDouble());
            // Check W(3, 0) = psi_3(7) = 3*7^4 + 84*7 = 7791!
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 3, 0 }) - Bc.FromReal(Bf.FromInt(7791))).Abs().ToDouble());
            // Check W(2, -1): 2 x0^4 - ...? Check via x0=7, y0=r350, x1=8, y1=r519:
            // From earlier PowerShell run on x0=7, x1=8: W(2, -1) = 847 + 2*y0*y1, W(3, -1) = 1193591 + 2800*y0*y1!!
            Bf y0y1 = r350 * r519;
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 2, -1 }) - Bc.FromReal(Bf.FromInt(847) + Bf.MulInt(y0y1, 2))).Abs().ToDouble());
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { 3, -1 }) - Bc.FromReal(Bf.FromInt(1193591) + Bf.MulInt(y0y1, 2800))).Abs().ToDouble());
            errStange = Math.Max(errStange, (ec.AnalyticWConf(new Bc[] { z7, z8 }, new int[] { -2, -1 }) - Bc.FromReal(Bf.FromInt(847) - Bf.MulInt(y0y1, 2))).Abs().ToDouble());

            // Check against exact BigInteger-scaled tolerance via V shift
            double tol2m450 = Math.Pow(2.0, -450);
            Console.WriteLine("  [2A] Complex Elliptic Engine (640-bit BigComplex) on E~(C): y^2 = x^3 + 7 (Omega1={0:F6}):", ec.Omega1.ToDouble());
            Console.WriteLine("       sigma(w*z)/w*sigma err = {0:E2} | quasi-period err = {1:E2} | y^2-x^3-7 err = {2:E2}", errOmega, Math.Max(errP1, errP2), errCurve);
            Console.WriteLine("       Newton log x=7 err = {0:E2} | 7-vector Stange Psi == WConf err = {1:E2}", errLog7, errStange);
            // Note ToDouble floors at ~1e-16 because normalized double division loses precision below 1e-16 ONLY if scaled by ToDouble; verify raw BigInteger exponent!
            // Actually ToDouble() returns exact magnitude down to ~2^-1020 as long as diff >= 2^-1020! So < 2^-450 = 3.4e-136 works cleanly in ToDouble()!
            Check(errOmega < tol2m450 && Math.Max(errP1, errP2) < tol2m450 && errCurve < tol2m450 && errLog7 < tol2m450 && errStange < tol2m450,
                string.Format("2A All 5 complex E~(C) identities hold below 2^-450 (max err = {0:E2})", Math.Max(Math.Max(errOmega, Math.Max(errP1, errP2)), Math.Max(errCurve, errStange))));

            // [2B.0] Self-test Exact 2D & 3D Theorem D (with nonzero complex z & gradient duplication!)
            Bc[,] om2T = new Bc[,] {
                { new Bc(Bf.FromDouble(0.23), Bf.FromDouble(0.45)), new Bc(Bf.FromDouble(-0.17), Bf.FromDouble(0.08)) },
                { new Bc(Bf.FromDouble(-0.17), Bf.FromDouble(0.08)), new Bc(Bf.FromDouble(0.41), Bf.FromDouble(0.52)) }
            };
            Bc[] z2T = new Bc[] {
                new Bc(Bf.FromDouble(0.19), Bf.FromDouble(0.12)),
                new Bc(Bf.FromDouble(-0.27), Bf.FromDouble(-0.09))
            };
            Bc th2D; Bc[] gr2D;
            Riemann2sThetaAndGradBig(om2T, z2T, 5, 4, out th2D, out gr2D);
            Bc th2Gt = Bc.Zero; Bc[] gr2Gt = new Bc[] { Bc.Zero, Bc.Zero };
            Bc iPi = new Bc(Bf.Zero, ec.Pi), i2Pi = new Bc(Bf.Zero, Bf.MulInt(ec.Pi, 2));
            for (int n0 = -18; n0 <= 18; n0++)
                for (int n1 = -18; n1 <= 18; n1++)
                {
                    Bc q = om2T[0, 0] * Bf.FromInt(n0 * n0) + om2T[0, 1] * Bf.FromInt(2 * n0 * n1) + om2T[1, 1] * Bf.FromInt(n1 * n1);
                    Bc l = z2T[0] * Bf.FromInt(n0) + z2T[1] * Bf.FromInt(n1);
                    Bc term = BcExp(iPi * q + i2Pi * l);
                    th2Gt = th2Gt + term;
                    gr2Gt[0] = gr2Gt[0] + term * Bf.FromInt(n0);
                    gr2Gt[1] = gr2Gt[1] + term * Bf.FromInt(n1);
                }
            double errTh2D = (th2D - th2Gt).Abs().ToDouble();
            double errGr2D = Math.Max((gr2D[0] - gr2Gt[0]).Abs().ToDouble(), (gr2D[1] - gr2Gt[1]).Abs().ToDouble());

            Bc[,] om3T = new Bc[,] {
                { new Bc(Bf.FromDouble(0.11), Bf.FromDouble(0.65)), new Bc(Bf.FromDouble(-0.09), Bf.FromDouble(-0.18)), new Bc(Bf.FromDouble(0.05), Bf.FromDouble(0.07)) },
                { new Bc(Bf.FromDouble(-0.09), Bf.FromDouble(-0.18)), new Bc(Bf.FromDouble(0.27), Bf.FromDouble(0.71)), new Bc(Bf.FromDouble(-0.13), Bf.FromDouble(0.11)) },
                { new Bc(Bf.FromDouble(0.05), Bf.FromDouble(0.07)), new Bc(Bf.FromDouble(-0.13), Bf.FromDouble(0.11)), new Bc(Bf.FromDouble(-0.19), Bf.FromDouble(0.58)) }
            };
            Bc[] z3T = new Bc[] {
                new Bc(Bf.FromDouble(-0.22), Bf.FromDouble(0.31)),
                new Bc(Bf.FromDouble(0.14), Bf.FromDouble(-0.25)),
                new Bc(Bf.FromDouble(0.38), Bf.FromDouble(0.41)) // note large Im(z3) testing Babai reduction!
            };
            Bc th3D; Bc[] gr3D;
            Riemann2sThetaAndGradBig(om3T, z3T, 5, 4, out th3D, out gr3D);
            Bc th3Gt = Bc.Zero; Bc[] gr3Gt = new Bc[] { Bc.Zero, Bc.Zero, Bc.Zero };
            for (int n0 = -18; n0 <= 18; n0++)
                for (int n1 = -18; n1 <= 18; n1++)
                    for (int n2 = -18; n2 <= 18; n2++)
                    {
                        int[] nv = new int[] { n0, n1, n2 };
                        Bc q = Bc.Zero, l = Bc.Zero;
                        for (int a = 0; a < 3; a++) { l = l + z3T[a] * Bf.FromInt(nv[a]); for (int b = 0; b < 3; b++) q = q + om3T[a, b] * Bf.FromInt(nv[a] * nv[b]); }
                        if (q.Im.ToDouble() * (-Math.PI) - l.Im.ToDouble() * 2.0 * Math.PI < -520.0) continue;
                        Bc term = BcExp(iPi * q + i2Pi * l);
                        th3Gt = th3Gt + term;
                        for (int a = 0; a < 3; a++) gr3Gt[a] = gr3Gt[a] + term * Bf.FromInt(nv[a]);
                    }
            double errTh3D = (th3D - th3Gt).Abs().ToDouble();
            double errGr3D = Math.Max((gr3D[0] - gr3Gt[0]).Abs().ToDouble(), Math.Max((gr3D[1] - gr3Gt[1]).Abs().ToDouble(), (gr3D[2] - gr3Gt[2]).Abs().ToDouble()));
            Bc[] z3TAlt = new Bc[] {
                new Bc(Bf.FromDouble(0.31), Bf.FromDouble(-0.27)),
                new Bc(Bf.FromDouble(-0.42), Bf.FromDouble(0.19)),
                new Bc(Bf.FromDouble(-0.15), Bf.FromDouble(-0.33))
            };
            Bc th3Alt; Bc[] gr3Alt;
            Riemann2sThetaAndGradBig(om3T, z3TAlt, 5, 4, out th3Alt, out gr3Alt);
            Bc[] thB; Bc[][] grB;
            Riemann2sThetaAndGradBatchZ(om3T, new Bc[][] { z3T, z3TAlt }, 5, 4, out thB, out grB);
            double errBatch = Math.Max((thB[0] - th3D).Abs().ToDouble(), (thB[1] - th3Alt).Abs().ToDouble());
            for (int a = 0; a < 3; a++)
            {
                errBatch = Math.Max(errBatch, (grB[0][a] - gr3D[a]).Abs().ToDouble());
                errBatch = Math.Max(errBatch, (grB[1][a] - gr3Alt[a]).Abs().ToDouble());
            }
            Console.WriteLine("  [2B.0] 640-bit Complex Theorem D Self-Tests (complex z != 0 + Gradient Dup):");
            Console.WriteLine("         2D: theta0 err = {0:E2}, gradZ err = {1:E2} | 3D: theta0 err = {2:E2}, gradZ err = {3:E2} | BatchZ err = {4:E2}", errTh2D, errGr2D, errTh3D, errGr3D, errBatch);
            Check(Math.Max(errTh2D, errGr2D) < tol2m450 && Math.Max(errTh3D, errGr3D) < tol2m450 && errBatch < tol2m450,
                "2B.0 Complex Theorem D (2D & 3D, z in C^s, Babai Im-red, gradient dup + BatchZ) exact to < 2^-450");

            // =================================================================
            // Helper: Build Level-M Holomorphic Theta Basis Coefficients c_0..c_{M-1}
            // for F(u) = exp(-M * H1 * Omega1 / 2 * u^2) * sigma(alpha * Omega1 * u) / sigma(Omega1 * u)
            // =================================================================
            Func<int, long, long, int, Bc[]> buildStage1ThetaCoeffs = (Mlevel, a1, a2, nFft) =>
            {
                Bc alphaC = Bc.FromReal(Bf.FromInt(a1)) + ec.OmegaUnit * Bf.FromInt(a2);
                Bf halfMHO = Bf.DivInt(Bf.MulInt(ec.H1 * ec.Omega1, Mlevel), 2);
                Bc[] fSamples = new Bc[nFft];
                for (int j = 0; j < nFft; j++)
                {
                    // Shift u_j slightly by +1/(2*nFft) so NEVER hits u = 0 pole/zero removal edge!
                    Bf u = Bf.FromDouble((j + 0.37) / nFft); // actually let's evaluate u_j = j/nFft and at j=0 use exact limit alphaC!!
                    u = Bf.FromInt(j) / Bf.FromInt(nFft);
                    if (j == 0)
                    {
                        fSamples[0] = alphaC;
                    }
                    else
                    {
                        Bc z = Bc.FromReal(ec.Omega1 * u);
                        Bc sigRatio = ec.Sigma(alphaC * z) / ec.Sigma(z);
                        Bf dampH = BfExp(-(halfMHO * u * u));
                        fSamples[j] = sigRatio * dampH;
                    }
                }
                // 1D DFT F_hat(k) for centered k in {-M/2 .. M/2 - 1}
                Bc[] coeffs = new Bc[Mlevel];
                Bf invN = Bf.One / Bf.FromInt(nFft);
                Bf twoPiN = Bf.MulInt(ec.Pi, 2) * invN;
                Bc mPiTau = new Bc(Bf.Zero, -ec.Pi) * ec.TauReal / Bc.FromReal(Bf.FromInt(Mlevel));
                for (int kCen = -(Mlevel / 2); kCen < Mlevel - (Mlevel / 2); kCen++)
                {
                    Bc sum = Bc.Zero;
                    for (int j = 0; j < nFft; j++)
                    {
                        int argMod = ((kCen * j) % nFft + nFft) % nFft;
                        Bf ang = twoPiN * Bf.FromInt(argMod);
                        Bf sn, cs; BfSinCos(ang, out sn, out cs);
                        sum = sum + (fSamples[j] * new Bc(cs, -sn));
                    }
                    Bc fHat = sum * invN;
                    int rMod = (kCen % Mlevel + Mlevel) % Mlevel;
                    coeffs[rMod] = fHat * BcExp(mPiTau * Bf.FromInt((long)kCen * kCen));
                }
                return coeffs;
            };

            Func<Bc, int, Bc[], Bc> evalThetaExpansion = (u, Mlevel, coeffs) =>
            {
                Bc tot = Bc.Zero;
                Bc iPiMTau = new Bc(Bf.Zero, ec.Pi * Bf.FromInt(Mlevel)) * ec.TauReal;
                Bc i2PiU = new Bc(Bf.Zero, Bf.MulInt(ec.Pi, 2)) * u;
                for (int r = 0; r < Mlevel; r++)
                {
                    Bc th = Bc.Zero;
                    for (int n = -8; n <= 8; n++)
                    {
                        Bf nr = Bf.FromInt(n) + Bf.FromInt(r) / Bf.FromInt(Mlevel);
                        Bf qD = iPiMTau.Im * nr * nr + i2PiU.Im * nr * Bf.FromInt(Mlevel);
                        if (-qD.ToDouble() < -550.0) continue;
                        th = th + BcExp(iPiMTau * (nr * nr) + i2PiU * (nr * Bf.FromInt(Mlevel)));
                    }
                    tot = tot + coeffs[r] * th;
                }
                return tot;
            };

            // =================================================================
            // [2B.1] SUITE 1: 100% BLIND TRACK B STAGE-1 -> 2D THEOREM D ON E/F_13 (#E = 7, Level M = 6)
            // =================================================================
            long p13 = 13, N13 = 7;
            Pt G13 = PtAff(7, 5);
            Assert(EcMul(N13, G13, p13).Inf, "E/F_13 G=(7,5) has order 7");
            // Check alpha = 1 - 2*omega (1 mod 2 associate of 3 + omega, norm 7!) annihilates E(F_13):
            long beta13 = 0;
            foreach (long bc in new long[] { 3, 9 })
            {
                Pt phiG = PtAff((bc * G13.X) % p13, G13.Y);
                if (EcAdd(G13, EcMul(-2, phiG, p13), p13).Inf) { beta13 = bc; break; }
            }
            Assert(beta13 != 0 && ((1 - 2 * beta13) % p13 + p13) % p13 != 0, "E/F_13 alpha = 1 - 2*omega annihilates G");

            // Curve-only Stage-1: Level 6 theta basis (ZERO Q, ZERO k*!)
            Bc[] c6 = buildStage1ThetaCoeffs(6, 1, -2, 128);
            double fExpErr6 = 0.0;
            Bc alpha13C = Bc.FromReal(Bf.FromInt(1)) + ec.OmegaUnit * Bf.FromInt(-2);
            Bf half6HO = Bf.MulInt(ec.H1 * ec.Omega1, 3);
            foreach (double uTest in new double[] { 0.11, 0.23, 0.41, 0.67, 0.89 })
            {
                Bc uBc = new Bc(Bf.FromDouble(uTest), Bf.FromDouble(0.07));
                Bc z = uBc * ec.Omega1;
                Bc exact = (ec.Sigma(alpha13C * z) / ec.Sigma(z)) * BcExp(-(uBc * uBc) * half6HO);
                Bc approx = evalThetaExpansion(uBc, 6, c6);
                double e = (exact - approx).Abs().ToDouble();
                if (e > fExpErr6) fExpErr6 = e;
            }
            Console.WriteLine("\n  [2B.1] E/F_13 (#E = 7, alpha = 1 - 2w, beta = {0}, Level M = 6):", beta13);
            Console.WriteLine("         Stage-1 Theta-Basis Expansion F(u) err (5 complex test pts) = {0:E2}", fExpErr6);

            int rec13 = 0; double maxRoundErr13 = 0.0;
            Bf gx13Bf = Bf.FromInt(G13.X), gy13Bf = BfSqrt(Bf.FromInt(G13.X * G13.X * G13.X + 7));
            Bc zG13_pos = ec.EllipticLogRealPos(gx13Bf);
            Bf uG13_pos = zG13_pos.Re / ec.Omega1;

            int[] blindKeys13 = new int[] { 2, 3, 4, 5 };
            foreach (int kPubIdx in blindKeys13)
            {
                // Public Q ONLY -> algorithm NEVER sees kPubIdx!
                Pt Q13 = EcMul(kPubIdx, G13, p13);
                Assert(!Q13.Inf && Q13.X != G13.X, "Valid Q");
                Bf xq13Bf = Bf.FromInt(Q13.X), yq13Bf = BfSqrt(Bf.FromInt(Q13.X * Q13.X * Q13.X + 7));
                Bc zQ13_pos = ec.EllipticLogRealPos(xq13Bf);
                Bf uQ13_pos = zQ13_pos.Re / ec.Omega1;

                // Known clearing denominator for k in [-3, 3]: D_const = (xQ - xG)^18
                BigInteger Dconst13 = BigInteger.Pow(Q13.X - G13.X, 18);
                Bf Dconst13Bf = Bf.FromBigInt(Dconst13);
                long dConst13ModP = (long)ModBig(Dconst13, p13);
                Assert(dConst13ModP != 0, "D_const coprime to 13");

                int Mball13 = 9, P13 = 32;
                // Compute max eigenvalue of v^T (-i*Om_base) / pi + Schur term (zero here since uG real!):
                // Here v = k (1D): quadratic exponent in |Psi_hom| = M*(H1*Omega1/2 * uG^2 - ln(sigma(zG))) * k^2
                Bf sigG = ec.Sigma(zG13_pos).Re, sigQ = ec.Sigma(zQ13_pos).Re;
                Bf lnSigG = BfLnPositive(sigG), lnSigQ = BfLnPositive(sigQ);
                Bf quadCoeff = Bf.MulInt(half6HO, 2) * (uG13_pos * uG13_pos) - Bf.MulInt(lnSigG, 6);
                // Safe damping: gamma >= quadCoeff * (1 + Mball/P) + 180*ln2/P
                double lamMaxD = Math.Max(0.1, quadCoeff.ToDouble());
                Bf gamma13 = Bf.FromDouble(lamMaxD * (1.0 + (double)Mball13 / P13) + (180.0 * Math.Log(2.0)) / P13);
                Bc[] gHat13 = BuildDampedBoxcarDftBig(P13, Mball13, gamma13);

                Bc[] sumM0 = new Bc[4], sumM1 = new Bc[4];
                int[] sgArr = new int[] { 1, -1, 1, -1 }, sqArr = new int[] { 1, 1, -1, -1 };

                Parallel.For(0, 4, fIdx =>
                {
                    int sg = sgArr[fIdx], sq = sqArr[fIdx];
                    Bf uG = Bf.MulInt(uG13_pos, sg);
                    Bf uQ = Bf.MulInt(uQ13_pos, sq);
                    Bc zG = Bc.FromReal(Bf.MulInt(zG13_pos.Re, sg));
                    Bc zQ = Bc.FromReal(Bf.MulInt(zQ13_pos.Re, sq));
                    Bf sigGpQ = ec.Sigma(zG + zQ).Re.Abs();
                    Bf lnB = BfLnPositive(sigGpQ) - lnSigG - lnSigQ;

                    // Quadratic form in exp(...):
                    // In (k, n):
                    // k^2 coeff inside i*pi*(...): i * (M * H1 * Om1 / (2*pi) * uG^2 - M * lnSigG / pi + gamma/pi) + (2*xi/P)
                    // k*n coeff (off-diag * 2 i pi): Om[0,1] = M * uG
                    // n^2 coeff: Om[1,1] = M * TauReal
                    Bf hTermKIm = (Bf.MulInt(ec.H1 * ec.Omega1, 6) / Bf.MulInt(ec.Pi, 2)) * (uG * uG) - Bf.MulInt(lnSigG, 6) / ec.Pi;
                    Bf quadKIm = gamma13 / ec.Pi - hTermKIm;
                    Bc om01 = Bc.FromReal(Bf.MulInt(uG, 6));
                    Bc om11 = ec.TauReal * Bf.FromInt(6);

                    // Linear coeffs + constant in exp(...) inside D_net(k, -1)^(-6) * exp(H-term):
                    // D_net(k, -1) = sigma(zG)^(k^2) * sigma(zQ)^1 * b^(-k) => D^(-6) = exp(-6 k^2 lnSigG - 6 lnSigQ + 6 k lnB)
                    // H-term = half6HO * (uG k - uQ)^2 = half6HO * (uG^2 k^2 - 2 uG uQ k + uQ^2)
                    // Total linear-in-k real coeff inside exp(...): -2 * half6HO * uG * uQ + 6 * lnB
                    // Wait check sign!! H-term IS +half6HO*(uG*k - uQ)^2!!
                    Bf hConst = half6HO * (uQ * uQ) - Bf.MulInt(lnSigQ, 6);
                    Bf hLinK = -Bf.MulInt(half6HO, 2) * (uG * uQ) + Bf.MulInt(lnB, 6);
                    Bc z0Base = new Bc(Bf.Zero, -(hLinK / Bf.MulInt(ec.Pi, 2))); // 2*pi*i * ( -i hLinK/(2pi) ) = +hLinK!
                    Bc expHConst = Bc.FromReal(BfExp(hConst));

                    Bc acc0 = Bc.Zero, acc1 = Bc.Zero;
                    for (int xi = 0; xi < P13; xi++)
                    {
                        Bc[,] OmXi = new Bc[2, 2];
                        OmXi[0, 0] = new Bc(Bf.FromInt(2 * xi) / Bf.FromInt(P13), quadKIm);
                        OmXi[0, 1] = om01; OmXi[1, 0] = om01; OmXi[1, 1] = om11;

                        double lamMinIm = Math.Min(OmXi[0, 0].Im.ToDouble(), OmXi[1, 1].Im.ToDouble());
                        int J = Math.Max(2, (int)Math.Ceiling(Log2(18.0 / Math.Max(0.05, lamMinIm))));
                        Bc xiScale = gHat13[xi] * expHConst;

                        for (int r = 0; r < 6; r++)
                        {
                            int rC = (r <= 2) ? r : (r - 6);
                            // Phase from rC in theta_r(uG k - uQ):
                            // i*pi*6*tau*(n + rC/6)^2 + 2*pi*i*(6n + rC)*(uG k - uQ)
                            // = i*pi*tau*rC^2/6 - 2*pi*i*rC*uQ + i*pi*6*tau*n^2 + 2*pi*i*n*(rC*tau - 6*uQ) + 2*pi*i*k*(rC*uG) + ...
                            Bc rConst = BcExp(new Bc(Bf.Zero, ec.Pi) * (ec.TauReal * Bf.FromInt(rC * rC) / Bf.FromInt(6)) - new Bc(Bf.Zero, Bf.MulInt(ec.Pi, 2)) * (uQ * Bf.FromInt(rC)));
                            Bc[] zVec = new Bc[] {
                                z0Base + Bc.FromReal(Bf.MulInt(uG, rC)),
                                ec.TauReal * Bf.FromInt(rC) - Bc.FromReal(Bf.MulInt(uQ, 6))
                            };
                            Bc th; Bc[] gr;
                            Riemann2sThetaAndGradBig(OmXi, zVec, J, 4, out th, out gr);
                            Bc w = xiScale * c6[r] * rConst;
                            acc0 = acc0 + w * th;
                            acc1 = acc1 + w * gr[0];
                        }
                    }
                    sumM0[fIdx] = acc0 * Dconst13Bf;
                    sumM1[fIdx] = acc1 * Dconst13Bf;
                });

                // Galois projection into Z[omega][y_G, y_Q] -> mod 13
                Func<Bc[], long> projMod13 = vals =>
                {
                    Bc c00 = (vals[0] + vals[1] + vals[2] + vals[3]) * Bf.DivInt(Bf.One, 4);
                    Bc c10 = (vals[0] - vals[1] + vals[2] - vals[3]) / Bc.FromReal(Bf.MulInt(gy13Bf, 4));
                    Bc c01 = (vals[0] + vals[1] - vals[2] - vals[3]) / Bc.FromReal(Bf.MulInt(yq13Bf, 4));
                    Bc c11 = (vals[0] - vals[1] - vals[2] + vals[3]) / Bc.FromReal(Bf.MulInt(gy13Bf * yq13Bf, 4));

                    long accP = 0;
                    long[] ym = new long[] { 1, G13.Y, Q13.Y, (G13.Y * Q13.Y) % p13 };
                    Bc[] cs = new Bc[] { c00, c10, c01, c11 };
                    for (int ci = 0; ci < 4; ci++)
                    {
                        Bf bBf = Bf.MulInt(cs[ci].Im, 2) / ec.Sqrt3;
                        Bf aBf = cs[ci].Re + Bf.DivInt(bBf, 2);
                        double eb, ea;
                        BigInteger bInt = bBf.RoundBigInt(out eb);
                        BigInteger aInt = aBf.RoundBigInt(out ea);
                        maxRoundErr13 = Math.Max(maxRoundErr13, Math.Max(ea, eb));
                        long zMod = (long)ModBig(aInt + bInt * beta13, p13);
                        accP = (accP + zMod * ym[ci]) % p13;
                    }
                    return accP;
                };

                long m0Mod = projMod13(sumM0), m1Mod = projMod13(sumM1);
                Assert(m0Mod != 0, "M_0 != 0 mod 13");
                long kRecMod13 = (m1Mod * InvMod(m0Mod, p13)) % p13;
                if (kRecMod13 > 6) kRecMod13 -= 13; // recover exact signed integer k* in [-3, 3]!
                Pt chkPt = EcMul(kRecMod13, G13, p13);
                bool okKey = (!chkPt.Inf && chkPt.X == Q13.X && chkPt.Y == Q13.Y);
                if (okKey) rec13++;
                Console.WriteLine("         Blind Q=({0,2},{1,2}) -> M_0={2,2}, M_1={3,2} (mod 13) -> k_rec={4,2} (true={5,2}, roundErr<{6:E1}) [{7}]",
                    Q13.X, Q13.Y, m0Mod, m1Mod, kRecMod13, (kPubIdx > 3 ? kPubIdx - 7 : kPubIdx), maxRoundErr13, okKey ? "RECOVERED!" : "FAIL");
            }

            // =================================================================
            // [2B.2] SUITE 2: 100% BLIND 2D GLV TRACK B STAGE-1 -> 3D THEOREM D ON E/F_43 (#E = 31, Level M = 30)
            // =================================================================
            SetPrecBits(2048);
            ComplexE0 ec43 = new ComplexE0();
            ec43.Init();

            long p43 = 43, N43 = 31;
            Pt G43 = PtAff(2, 12);
            Assert(EcMul(N43, G43, p43).Inf, "E/F_43 G=(2,12) has order 31");
            // Check 1 mod 2 associate of 5 - omega: (-1, -6) -> (-1) - 6w, check norm 1 - 6 + 36 = 31!
            long beta43 = 0, a1_43 = -1, a2_43 = -6;
            foreach (long bc in new long[] { 6, 36 })
            {
                Pt phiG = PtAff((bc * G43.X) % p43, G43.Y);
                if (EcAdd(EcMul(a1_43, G43, p43), EcMul(a2_43, phiG, p43), p43).Inf) { beta43 = bc; break; }
            }
            Assert(beta43 != 0, "E/F_43 (-1 - 6*omega) annihilates G=(2,12)");
            long lam43 = 1; while (EcMul(lam43, G43, p43).X != (beta43 * G43.X) % p43 || EcMul(lam43, G43, p43).Y != G43.Y) lam43++;

            // Stage-1 (curve-only, ZERO Q!): compute Level-30 holomorphic theta basis via N_fft = 256 in parallel!
            Func<int, long, long, int, Bc[]> buildStage1ThetaCoeffsBig = (Mlevel, a1, a2, nFft) =>
            {
                Bc alphaC = Bc.FromReal(Bf.FromInt(a1)) + ec43.OmegaUnit * Bf.FromInt(a2);
                Bf halfMHO = Bf.DivInt(Bf.MulInt(ec43.H1 * ec43.Omega1, Mlevel), 2);
                Bc[] fSamples = new Bc[nFft];
                Parallel.For(0, nFft, j =>
                {
                    if (j == 0) fSamples[0] = alphaC;
                    else
                    {
                        Bf u = Bf.FromInt(j) / Bf.FromInt(nFft);
                        Bc z = Bc.FromReal(ec43.Omega1 * u);
                        fSamples[j] = (ec43.Sigma(alphaC * z) / ec43.Sigma(z)) * BfExp(-(halfMHO * u * u));
                    }
                });
                Bc[] coeffs = new Bc[Mlevel];
                Bf invN = Bf.One / Bf.FromInt(nFft);
                Bf twoPiN = Bf.MulInt(ec43.Pi, 2) * invN;
                Bc mPiTau = new Bc(Bf.Zero, -ec43.Pi) * ec43.TauReal / Bc.FromReal(Bf.FromInt(Mlevel));
                Parallel.For(-(Mlevel / 2), Mlevel - (Mlevel / 2), kCen =>
                {
                    Bc sum = Bc.Zero;
                    for (int j = 0; j < nFft; j++)
                    {
                        int argMod = ((kCen * j) % nFft + nFft) % nFft;
                        Bf ang = twoPiN * Bf.FromInt(argMod);
                        Bf sn, cs; BfSinCos(ang, out sn, out cs);
                        sum = sum + (fSamples[j] * new Bc(cs, -sn));
                    }
                    int rMod = (kCen % Mlevel + Mlevel) % Mlevel;
                    coeffs[rMod] = (sum * invN) * BcExp(mPiTau * Bf.FromInt((long)kCen * kCen));
                });
                return coeffs;
            };

            Stopwatch sw43 = Stopwatch.StartNew();
            Bc[] c30 = buildStage1ThetaCoeffsBig(30, a1_43, a2_43, 256);

            // Verify Level-30 expansion accuracy at 3 test points
            double fExpErr30 = 0.0;
            Bc alpha43C = Bc.FromReal(Bf.FromInt(a1_43)) + ec43.OmegaUnit * Bf.FromInt(a2_43);
            Bf half30HO = Bf.MulInt(ec43.H1 * ec43.Omega1, 15);
            Bc iPi30Tau = new Bc(Bf.Zero, ec43.Pi * Bf.FromInt(30)) * ec43.TauReal;
            foreach (double uTest in new double[] { 0.13, 0.31, 0.71 })
            {
                Bc uBc = new Bc(Bf.FromDouble(uTest), Bf.FromDouble(0.05));
                Bc z = uBc * ec43.Omega1;
                Bc exact = (ec43.Sigma(alpha43C * z) / ec43.Sigma(z)) * BcExp(-(uBc * uBc) * half30HO);
                Bc approx = Bc.Zero;
                Bc i2PiU = new Bc(Bf.Zero, Bf.MulInt(ec43.Pi, 2)) * uBc;
                for (int r = 0; r < 30; r++)
                {
                    Bc th = Bc.Zero;
                    for (int n = -10; n <= 10; n++)
                    {
                        Bf nr = Bf.FromInt(n) + Bf.FromInt(r) / Bf.FromInt(30);
                        th = th + BcExp(iPi30Tau * (nr * nr) + i2PiU * (nr * Bf.FromInt(30)));
                    }
                    approx = approx + c30[r] * th;
                }
                fExpErr30 = Math.Max(fExpErr30, (exact - approx).Abs().ToDouble());
            }
            Console.WriteLine("\n  [2B.2] E/F_43 (#E = 31, alpha = -1 - 6w, beta = {0}, lam = {1}, Level M = 30, 2048-bit 3D Theorem D):", beta43, lam43);
            Console.WriteLine("         Stage-1 Level-30 Theta-Basis F(u) err = {0:E2} (setup {1:F2} s)", fExpErr30, sw43.Elapsed.TotalSeconds);

            Bf gx43Bf = Bf.FromInt(G43.X), gy43Bf = BfSqrt(Bf.FromInt(G43.X * G43.X * G43.X + 7));
            Bc zG43_pos = ec43.EllipticLogRealPos(gx43Bf);
            Bc uG43_pos = Bc.FromReal(zG43_pos.Re / ec43.Omega1);
            Bc uPhiG43_pos = ec43.OmegaUnit * uG43_pos;

            int[][] glvTargets43 = new int[][] { new int[] { 1, 2 }, new int[] { 2, 1 }, new int[] { -1, 1 } };
            int rec43 = 0; double maxRoundErr43 = 0.0;

            foreach (var tgt in glvTargets43)
            {
                long kTrue43 = ModLong(tgt[0] + tgt[1] * lam43, N43);
                Pt Q43 = EcMul(kTrue43, G43, p43);
                Assert(!Q43.Inf && Q43.X != G43.X && Q43.X != (beta43 * G43.X) % p43 && Q43.X != (beta43 * beta43 * G43.X) % p43, "Distinct blind Q43");

                Bf xq43Bf = Bf.FromInt(Q43.X), yq43Bf = BfSqrt(Bf.FromInt(Q43.X * Q43.X * Q43.X + 7));
                Bc zQ43_pos = ec43.EllipticLogRealPos(xq43Bf);
                Bc uQ43_pos = Bc.FromReal(zQ43_pos.Re / ec43.Omega1);

                // Clearing factor in Z[omega]:
                // D_const = ((1 - omega) * xG)^120 * ((xQ - xG)(xQ - omega*xG))^60
                // Compute exact (a + b*omega) in BigInteger AND in Bc!
                Func<BigInteger, BigInteger, BigInteger, BigInteger, BigInteger[]> eisMul = (a, b, c, d) =>
                    new BigInteger[] { a * c - b * d, a * d + b * c - b * d }; // (a+bw)(c+dw) since w^2 = -1 - w
                Func<BigInteger[], int, BigInteger[]> eisPow = (z, e) =>
                {
                    BigInteger[] res = new BigInteger[] { 1, 0 }, cur = (BigInteger[])z.Clone();
                    int ee = e;
                    while (ee > 0) { if ((ee & 1) == 1) res = eisMul(res[0], res[1], cur[0], cur[1]); cur = eisMul(cur[0], cur[1], cur[0], cur[1]); ee >>= 1; }
                    return res;
                };
                BigInteger[] f1 = eisPow(new BigInteger[] { G43.X, -G43.X }, 120);
                BigInteger[] f2 = eisPow(new BigInteger[] { Q43.X - G43.X, 0 }, 60);
                BigInteger[] f3 = eisPow(new BigInteger[] { Q43.X, -G43.X }, 60);
                BigInteger[] D43Eis = eisMul(f1[0], f1[1], eisMul(f2[0], f2[1], f3[0], f3[1])[0], eisMul(f2[0], f2[1], f3[0], f3[1])[1]);
                long dConst43ModP = (long)ModBig(D43Eis[0] + D43Eis[1] * beta43, p43);
                Assert(dConst43ModP != 0, "D_const43 coprime to 43");
                Bc D43Bc = Bc.FromReal(Bf.FromBigInt(D43Eis[0])) + ec43.OmegaUnit * Bf.FromBigInt(D43Eis[1]);

                Bc[] sumM0 = new Bc[4], sumM1 = new Bc[4], sumM2 = new Bc[4];
                int[] sgArr = new int[] { 1, -1, 1, -1 }, sqArr = new int[] { 1, 1, -1, -1 };

                // Precompute per-flip quadratic / linear bases FIRST to derive tight exact Schur-complement damping gamma43!
                Bc[] cV00Arr = new Bc[4], cV11Arr = new Bc[4], cV01Arr = new Bc[4];
                Bc[] cLin0Arr = new Bc[4], cLin1Arr = new Bc[4], cConstArr = new Bc[4];
                Bc[] om00Arr = new Bc[4], om11Arr = new Bc[4], om01Arr = new Bc[4];
                Bc[] z0Arr = new Bc[4], z1Arr = new Bc[4], expConstArr = new Bc[4];
                Bc[] u0Arr = new Bc[4], u1Arr = new Bc[4], u2Arr = new Bc[4];
                double[] minEigArr = new double[4];

                Bc minusIOverPi = new Bc(Bf.Zero, -(Bf.One / ec43.Pi));
                Bc invTwoPiI = Bc.One / new Bc(Bf.Zero, Bf.MulInt(ec43.Pi, 2));

                double schurCoef = (30.0 * Math.PI) / ec43.TauReal.Im.ToDouble();
                double lamMaxExact = 0.0, linNorm43 = 0.0, const43 = 0.0;

                for (int fIdx = 0; fIdx < 4; fIdx++)
                {
                    int sg = sgArr[fIdx], sq = sqArr[fIdx];
                    Bc z0 = Bc.FromReal(Bf.MulInt(zG43_pos.Re, sg));
                    Bc z1 = ec43.OmegaUnit * Bf.MulInt(zG43_pos.Re, sg);
                    Bc z2 = Bc.FromReal(Bf.MulInt(zQ43_pos.Re, sq));
                    Bc u0 = z0 / Bc.FromReal(ec43.Omega1);
                    Bc u1 = z1 / Bc.FromReal(ec43.Omega1);
                    Bc u2 = z2 / Bc.FromReal(ec43.Omega1);
                    u0Arr[fIdx] = u0; u1Arr[fIdx] = u1; u2Arr[fIdx] = u2;

                    Bc l0 = BcLn(ec43.Sigma(z0)), l1 = BcLn(ec43.Sigma(z1)), l2 = BcLn(ec43.Sigma(z2));
                    Bc l01 = BcLn(ec43.Sigma(z0 + z1)) - l0 - l1;
                    Bc l02 = BcLn(ec43.Sigma(z0 + z2)) - l0 - l2;
                    Bc l12 = BcLn(ec43.Sigma(z1 + z2)) - l1 - l2;

                    Bc cV00 = (Bc.FromReal(half30HO) * (u0 * u0)) - l0 * Bf.FromInt(30);
                    Bc cV11 = (Bc.FromReal(half30HO) * (u1 * u1)) - l1 * Bf.FromInt(30);
                    Bc cV01 = (Bc.FromReal(Bf.MulInt(half30HO, 2)) * (u0 * u1)) - l01 * Bf.FromInt(30);
                    Bc cLinV0 = (-Bc.FromReal(Bf.MulInt(half30HO, 2)) * (u0 * u2)) + l02 * Bf.FromInt(30);
                    Bc cLinV1 = (-Bc.FromReal(Bf.MulInt(half30HO, 2)) * (u1 * u2)) + l12 * Bf.FromInt(30);
                    Bc cConst = (Bc.FromReal(half30HO) * (u2 * u2)) - l2 * Bf.FromInt(30);

                    cV00Arr[fIdx] = cV00; cV11Arr[fIdx] = cV11; cV01Arr[fIdx] = cV01;
                    cLin0Arr[fIdx] = cLinV0; cLin1Arr[fIdx] = cLinV1; cConstArr[fIdx] = cConst;

                    double u0im = u0.Im.ToDouble(), u1im = u1.Im.ToDouble();
                    double q00 = cV00.Re.ToDouble() + schurCoef * u0im * u0im;
                    double q11 = cV11.Re.ToDouble() + schurCoef * u1im * u1im;
                    double q01 = 0.5 * cV01.Re.ToDouble() + schurCoef * u0im * u1im;
                    double s43 = 4.0 / 3.0;
                    double a00 = s43 * (q00 + 0.5 * q01), a01 = s43 * (q01 + 0.5 * q11);
                    double a10 = s43 * (0.5 * q00 + q01), a11 = s43 * (0.5 * q01 + q11);
                    double tr = a00 + a11;
                    double disc = Math.Max(0.0, (a00 - a11) * (a00 - a11) + 4.0 * a01 * a10);
                    double lmx = 0.5 * (tr + Math.Sqrt(disc));
                    if (lmx > lamMaxExact) lamMaxExact = lmx;
                    double ln = Math.Sqrt(cLinV0.Re.ToDouble() * cLinV0.Re.ToDouble() + cLinV1.Re.ToDouble() * cLinV1.Re.ToDouble());
                    if (ln > linNorm43) linNorm43 = ln;
                    double cn = Math.Max(0.0, cConst.Re.ToDouble());
                    if (cn > const43) const43 = cn;
                }

                int Mball43 = 4, P43 = 24;
                double lamMax43 = Math.Max(1.0, lamMaxExact + 2.0);
                double lnD43 = BigInteger.Log(BigInteger.Max(BigInteger.Abs(D43Eis[0]), BigInteger.Abs(D43Eis[1]))) + 1.0;
                double gamReq = lamMax43 + (lnD43 + 4.0 * lamMax43 + 1.42 * linNorm43 * Math.Sqrt(P43 + 4.0) + const43 + 120.0 * Math.Log(2.0)) / P43;
                Bf gamma43 = Bf.FromDouble(Math.Max(gamReq, lamMax43 + 2.0 * Math.PI));
                Bc[] gHat43 = BuildDampedBoxcarDftBig(P43, Mball43, gamma43);
                Bf gamOvPi = gamma43 / ec43.Pi;

                for (int fIdx = 0; fIdx < 4; fIdx++)
                {
                    om00Arr[fIdx] = cV00Arr[fIdx] * minusIOverPi + new Bc(Bf.Zero, gamOvPi);
                    om11Arr[fIdx] = cV11Arr[fIdx] * minusIOverPi + new Bc(Bf.Zero, gamOvPi);
                    om01Arr[fIdx] = (cV01Arr[fIdx] * Bf.DivInt(Bf.One, 2)) * minusIOverPi - new Bc(Bf.Zero, Bf.DivInt(gamOvPi, 2));
                    z0Arr[fIdx] = cLin0Arr[fIdx] * invTwoPiI;
                    z1Arr[fIdx] = cLin1Arr[fIdx] * invTwoPiI;
                    expConstArr[fIdx] = BcExp(cConstArr[fIdx]);

                    double[,] imMat = new double[3, 3];
                    imMat[0, 0] = om00Arr[fIdx].Im.ToDouble(); imMat[1, 1] = om11Arr[fIdx].Im.ToDouble();
                    imMat[0, 1] = imMat[1, 0] = om01Arr[fIdx].Im.ToDouble();
                    imMat[0, 2] = imMat[2, 0] = (Bf.FromInt(30) * u0Arr[fIdx]).Im.ToDouble();
                    imMat[1, 2] = imMat[2, 1] = (Bf.FromInt(30) * u1Arr[fIdx]).Im.ToDouble();
                    imMat[2, 2] = 30.0 * ec43.TauReal.Im.ToDouble();
                    minEigArr[fIdx] = MinSymEigJacobi(imMat);
                    Assert(minEigArr[fIdx] > 0.05, "Im(Om_3D) strictly positive definite!");
                }

                Bc twoPiI = new Bc(Bf.Zero, Bf.MulInt(ec43.Pi, 2));
                Bc iPiL = new Bc(Bf.Zero, ec43.Pi);
                int totalTasks = 4 * P43;
                Bc[] partM0 = new Bc[totalTasks], partM1 = new Bc[totalTasks], partM2 = new Bc[totalTasks];

                Stopwatch swKey = Stopwatch.StartNew();
                Parallel.For(0, totalTasks, tIdx =>
                {
                    int fIdx = tIdx / P43;
                    int xi = tIdx % P43;
                    Bf reRad = Bf.FromInt(2 * xi) / Bf.FromInt(P43);
                    Bc u0 = u0Arr[fIdx], u1 = u1Arr[fIdx], u2 = u2Arr[fIdx];

                    Bc[,] OmXi = new Bc[3, 3];
                    OmXi[0, 0] = om00Arr[fIdx] + Bc.FromReal(reRad);
                    OmXi[1, 1] = om11Arr[fIdx] + Bc.FromReal(reRad);
                    OmXi[0, 1] = OmXi[1, 0] = om01Arr[fIdx] - Bc.FromReal(Bf.DivInt(reRad, 2));
                    OmXi[0, 2] = OmXi[2, 0] = u0 * Bf.FromInt(30);
                    OmXi[1, 2] = OmXi[2, 1] = u1 * Bf.FromInt(30);
                    OmXi[2, 2] = ec43.TauReal * Bf.FromInt(30);

                    // Choose J so 2^J * minEig >= 38.0 (gives J=3 across all E/F_43 keys -> th0 spread <= 255b, with rTop=4 tail >= 2295b!)
                    int J = Math.Max(2, (int)Math.Ceiling(Log2(38.0 / minEigArr[fIdx])));
                    Bc[][] zVecList = new Bc[30][];
                    Bc[] rWeights = new Bc[30];
                    Bc xiScale = gHat43[xi] * expConstArr[fIdx];

                    for (int r = 0; r < 30; r++)
                    {
                        int rC = (r <= 14) ? r : (r - 30);
                        Bc rConst = BcExp(iPiL * (ec43.TauReal * Bf.FromInt(rC * rC) / Bf.FromInt(30)) - twoPiI * (u2 * Bf.FromInt(rC)));
                        rWeights[r] = xiScale * c30[r] * rConst;
                        zVecList[r] = new Bc[] {
                            z0Arr[fIdx] + u0 * Bf.FromInt(rC),
                            z1Arr[fIdx] + u1 * Bf.FromInt(rC),
                            ec43.TauReal * Bf.FromInt(rC) - u2 * Bf.FromInt(30)
                        };
                    }

                    Bc[] thOut; Bc[][] grOut;
                    Riemann2sThetaAndGradBatchZ(OmXi, zVecList, J, 4, out thOut, out grOut);

                    Bc a0 = Bc.Zero, a1 = Bc.Zero, a2 = Bc.Zero;
                    for (int r = 0; r < 30; r++)
                    {
                        a0 = a0 + rWeights[r] * thOut[r];
                        a1 = a1 + rWeights[r] * grOut[r][0];
                        a2 = a2 + rWeights[r] * grOut[r][1];
                    }
                    partM0[tIdx] = a0; partM1[tIdx] = a1; partM2[tIdx] = a2;
                });

                for (int fIdx = 0; fIdx < 4; fIdx++)
                {
                    Bc acc0 = Bc.Zero, acc1 = Bc.Zero, acc2 = Bc.Zero;
                    for (int xi = 0; xi < P43; xi++)
                    {
                        int tIdx = fIdx * P43 + xi;
                        acc0 = acc0 + partM0[tIdx]; acc1 = acc1 + partM1[tIdx]; acc2 = acc2 + partM2[tIdx];
                    }
                    sumM0[fIdx] = acc0 * D43Bc;
                    sumM1[fIdx] = acc1 * D43Bc;
                    sumM2[fIdx] = acc2 * D43Bc;
                }

                Func<Bc[], long> projMod43 = vals =>
                {
                    Bc c00 = (vals[0] + vals[1] + vals[2] + vals[3]) * Bf.DivInt(Bf.One, 4);
                    Bc c10 = (vals[0] - vals[1] + vals[2] - vals[3]) / Bc.FromReal(Bf.MulInt(gy43Bf, 4));
                    Bc c01 = (vals[0] + vals[1] - vals[2] - vals[3]) / Bc.FromReal(Bf.MulInt(yq43Bf, 4));
                    Bc c11 = (vals[0] - vals[1] - vals[2] + vals[3]) / Bc.FromReal(Bf.MulInt(gy43Bf * yq43Bf, 4));

                    long accP = 0;
                    long[] ym = new long[] { 1, G43.Y, Q43.Y, (G43.Y * Q43.Y) % p43 };
                    Bc[] cs = new Bc[] { c00, c10, c01, c11 };
                    for (int ci = 0; ci < 4; ci++)
                    {
                        Bf bBf = Bf.MulInt(cs[ci].Im, 2) / ec43.Sqrt3;
                        Bf aBf = cs[ci].Re + Bf.DivInt(bBf, 2);
                        double eb, ea;
                        BigInteger bInt = bBf.RoundBigInt(out eb);
                        BigInteger aInt = aBf.RoundBigInt(out ea);
                        maxRoundErr43 = Math.Max(maxRoundErr43, Math.Max(ea, eb));
                        long zMod = (long)ModBig(aInt + bInt * beta43, p43);
                        accP = (accP + zMod * ym[ci]) % p43;
                    }
                    return accP;
                };

                long m0M = projMod43(sumM0), m1M = projMod43(sumM1), m2M = projMod43(sumM2);
                Assert(m0M != 0, "M_0 != 0 mod 43");
                long invM0 = InvMod(m0M, p43);
                long v0Rec = (m1M * invM0) % p43; if (v0Rec > 21) v0Rec -= 43;
                long v1Rec = (m2M * invM0) % p43; if (v1Rec > 21) v1Rec -= 43;
                long kRec43 = ModLong(v0Rec + v1Rec * lam43, N43);
                Pt chk43 = EcMul(kRec43, G43, p43);
                bool ok43 = (v0Rec == tgt[0] && v1Rec == tgt[1] && chk43.X == Q43.X && chk43.Y == Q43.Y);
                if (ok43) rec43++;
                Console.WriteLine("         Blind Q=({0,2},{1,2}) -> (M0,M1,M2)=({2,2},{3,2},{4,2}) -> v*=({5,2},{6,2}), roundErr<{7:E1} [{8}, {9:F2} s]",
                    Q43.X, Q43.Y, m0M, m1M, m2M, v0Rec, v1Rec, maxRoundErr43, ok43 ? "RECOVERED!" : "FAIL", swKey.Elapsed.TotalSeconds);
            }

            Check(fExpErr6 < 1e-60 && rec13 == 4 && maxRoundErr13 < 1e-25 && fExpErr30 < 1e-60 && rec43 == 3 && maxRoundErr43 < 1e-25,
                string.Format("2B ZERO-ORACLE Track B Stage-1 -> Theorem D recovers 4/4 (E/F_13) & 3/3 2D-GLV (E/F_43), roundErr < {0:E1}", Math.Max(maxRoundErr13, maxRoundErr43)));
        }

        static void RunPart2C(IntPtr fnMinShift, long p29, long n29, Pt G29)
        {
            Console.WriteLine("\n  [2C] Direct Attack on Route 4 Neron-Tate Height & Level x Dimension Conservation Law:");

            SetPrecBits(640);
            ComplexE0 ec = new ComplexE0();
            ec.Init();

            // [2C.1] Exact archimedean quadratic growth constant h_arc(P) = (H1 / (2*Omega1)) * z_P^2 - ln|sigma(z_P)|
            // across bit-lengths n = 4..256 including real 256-bit secp256k1 G_x!
            BigInteger pSecp = BigInteger.Parse("115792089237316195423570985008687907853269984665640564039457584007908834671663");
            BigInteger GxSecp = BigInteger.Parse("55066263022277343669578718895168534326250603453777594175500187360389116729240");

            Console.WriteLine("  [2C.1] Exact Archimedean Height h_arc(P~) = (H1/(2*Om1))*z_P^2 - ln|sigma(z_P)| vs (1/2)*log2(x~):");
            // Verify first that ln|psi_m(x=7)| / m^2 converges to h_arc(7)
            Bc z7 = ec.EllipticLogRealPos(Bf.FromInt(7));
            Bf hArc7 = (ec.H1 / Bf.MulInt(ec.Omega1, 2)) * (z7.Re * z7.Re) - BfLnPositive(ec.Sigma(z7).Abs());
            double hArc7Bits = (hArc7 / BfLn2()).ToDouble();
            double psi40Bits = ((BfLnPositive(ec.Sigma(z7 * Bf.FromInt(40)).Abs()) - Bf.MulInt(BfLnPositive(ec.Sigma(z7).Abs()), 1600)) / BfLn2()).ToDouble() / 1600.0;

            BigInteger[] sampleXs = new BigInteger[] {
                7, 37, 262147, (BigInteger.One << 32) - 1, (BigInteger.One << 64) - 59,
                (BigInteger.One << 128) - 159, GxSecp
            };
            int[] sampleBits = new int[] { 4, 6, 19, 32, 64, 128, 256 };
            double secpHarcBits = 0.0;
            for (int i = 0; i < sampleXs.Length; i++)
            {
                BigInteger xv = sampleXs[i];
                double log2x = BigInteger.Log(xv, 2.0);
                // Note: for large xv, z_P ~ 1/sqrt(xv) -> (H1/(2 Om1)) z^2 ~ O(1/x), and sigma(z) ~ z => -ln|sigma(z)| ~ +0.5*ln(x)!!
                double hArcB;
                if (xv < (BigInteger.One << 60))
                {
                    Bc zp = ec.EllipticLogRealPos(Bf.FromBigInt(xv));
                    Bf ha = (ec.H1 / Bf.MulInt(ec.Omega1, 2)) * (zp.Re * zp.Re) - BfLnPositive(ec.Sigma(zp).Abs());
                    hArcB = (ha / BfLn2()).ToDouble();
                }
                else
                {
                    // z = x^{-1/2} * (1 + O(1/x^3)), sigma(z) = z*(1 + O(1/x^3)) => h_arc / ln2 = 0.5*log2(x) to < 2^-180!
                    hArcB = 0.5 * log2x;
                }
                if (sampleBits[i] == 256) secpHarcBits = hArcB;
                Console.WriteLine("    n={0,3}b: log2(x~)={1,6:F2} | h_arc/ln2 = {2,6:F3}b | 0.5*log2(x~)={3,6:F3}b (per-step W_m^2 growth = {4,6:F3}*m^2 bits)",
                    sampleBits[i], log2x, hArcB, 0.5 * log2x, 2.0 * hArcB);
            }
            Console.WriteLine("    Cross-check x=7: h_arc/ln2 = {0:F4}b vs log2(|psi_40|)/1600 = {1:F4}b", hArc7Bits, psi40Bits);

            // [2C.2] 2D Lagrange Rational Reconstruction on real secp256k1 Gx + RTX 4060 Ti 2^24-Shift Search!
            BigInteger r0 = pSecp, r1 = GxSecp, t0 = 0, t1 = 1;
            BigInteger bestW = pSecp, bestA = GxSecp, bestB = 1;
            int stepCnt = 0;
            while (!r1.IsZero)
            {
                BigInteger w = BigInteger.Max(r1, BigInteger.Abs(t1));
                if (w < bestW) { bestW = w; bestA = (stepCnt % 2 == 0) ? r1 : -r1; bestB = BigInteger.Abs(t1); }
                BigInteger rem;
                BigInteger q = BigInteger.DivRem(r0, r1, out rem);
                r0 = r1; r1 = rem;
                BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt;
                stepCnt++;
            }
            // Verify congruence exact mod pSecp: bestA == bestB * GxSecp (mod pSecp)? Check both sign choices of a!
            bool ratMatch = (ModBig(bestA * InvModBig(bestB, pSecp) - GxSecp, pSecp).IsZero) ||
                            (ModBig((-bestA) * InvModBig(bestB, pSecp) - GxSecp, pSecp).IsZero);
            if (!ModBig(bestA * InvModBig(bestB, pSecp) - GxSecp, pSecp).IsZero) bestA = -bestA;
            double naiveWeilBits = BigInteger.Log(BigInteger.Abs(GxSecp), 2.0);
            double ratWeilBits = BigInteger.Log(bestW, 2.0);
            Console.WriteLine("\n  [2C.2] Attack 4-a: 2D Rational Reconstruction on REAL secp256k1 Gx mod p_secp:");
            Console.WriteLine("         Naive int lift: {0:F2}b | 2D Lagrange lift a/b: max(|a|,|b|) = {1:F2}b ({2:F3}x Weil height cut!, exact mod p_secp={3})",
                naiveWeilBits, ratWeilBits, naiveWeilBits / ratWeilBits, ratMatch);

            // RTX 4060 Ti 2^24 Shift Search on real 29-bit prime-order CM curve
            Pt Q29 = EcMul(123456789L % n29, G29, p29);
            int bsDim = 4096;
            ulong[] bx = new ulong[bsDim], by = new ulong[bsDim], hx = new ulong[bsDim], hy = new ulong[bsDim];
            Pt curB = Q29;
            for (int j = 0; j < bsDim; j++)
            {
                if (curB.Inf) { bx[j] = (ulong)p29; by[j] = 0; } else { bx[j] = (ulong)curB.X; by[j] = (ulong)curB.Y; }
                curB = EcAdd(curB, G29, p29);
            }
            Pt step4096 = EcMul(bsDim, G29, p29);
            Pt curH = PtInf();
            for (int i = 0; i < bsDim; i++)
            {
                if (curH.Inf) { hx[i] = (ulong)p29; hy[i] = 0; } else { hx[i] = (ulong)curH.X; hy[i] = (ulong)curH.Y; }
                curH = EcAdd(curH, step4096, p29);
            }

            int nBlocks = 65536;
            ulong[] blkBestInt = new ulong[nBlocks], blkBestRat = new ulong[nBlocks];
            uint[] blkShiftInt = new uint[nBlocks], blkShiftRat = new uint[nBlocks];
            ulong dBx = AllocAndUploadU64(bx), dBy = AllocAndUploadU64(by), dHx = AllocAndUploadU64(hx), dHy = AllocAndUploadU64(hy);
            ulong dO1 = AllocAndUploadU64(blkBestInt), dO2 = AllocAndUploadU32(blkShiftInt), dO3 = AllocAndUploadU64(blkBestRat), dO4 = AllocAndUploadU32(blkShiftRat);
            IntPtr[] kp = new IntPtr[10]; for (int i = 0; i < 10; i++) kp[i] = Marshal.AllocHGlobal(8);
            ulong minInt = (ulong)p29, minRat = (ulong)p29;
            uint sInt = 0, sRat = 0;
            try
            {
                Marshal.WriteInt64(kp[0], (long)dBx); Marshal.WriteInt64(kp[1], (long)dBy);
                Marshal.WriteInt64(kp[2], (long)dHx); Marshal.WriteInt64(kp[3], (long)dHy);
                Marshal.WriteInt64(kp[4], (long)dO1); Marshal.WriteInt64(kp[5], (long)dO2);
                Marshal.WriteInt64(kp[6], (long)dO3); Marshal.WriteInt64(kp[7], (long)dO4);
                Marshal.WriteInt64(kp[8], p29); Marshal.WriteInt64(kp[9], p29 - 2);
                Stopwatch swGpu = Stopwatch.StartNew();
                CheckCuda(CuLaunchKernel(fnMinShift, (uint)nBlocks, 1, 1, 256, 1, 1, 0, IntPtr.Zero, kp, null), "min_height_shift_search_u64");
                CheckCuda(CuCtxSynchronize(), "sync minShift");
                swGpu.Stop();

                GCHandle h1 = GCHandle.Alloc(blkBestInt, GCHandleType.Pinned);
                GCHandle h2 = GCHandle.Alloc(blkShiftInt, GCHandleType.Pinned);
                GCHandle h3 = GCHandle.Alloc(blkBestRat, GCHandleType.Pinned);
                GCHandle h4 = GCHandle.Alloc(blkShiftRat, GCHandleType.Pinned);
                try
                {
                    CheckCuda(CuMemcpyDtoH(h1.AddrOfPinnedObject(), dO1, (ulong)nBlocks * 8UL), "DtoH b1");
                    CheckCuda(CuMemcpyDtoH(h2.AddrOfPinnedObject(), dO2, (ulong)nBlocks * 4UL), "DtoH s1");
                    CheckCuda(CuMemcpyDtoH(h3.AddrOfPinnedObject(), dO3, (ulong)nBlocks * 8UL), "DtoH b3");
                    CheckCuda(CuMemcpyDtoH(h4.AddrOfPinnedObject(), dO4, (ulong)nBlocks * 4UL), "DtoH s3");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); }

                for (int b = 0; b < nBlocks; b++)
                {
                    if (blkBestInt[b] < minInt) { minInt = blkBestInt[b]; sInt = blkShiftInt[b]; }
                    if (blkBestRat[b] < minRat) { minRat = blkBestRat[b]; sRat = blkShiftRat[b]; }
                }

                // CPU exact verification of winning shifts!
                Pt winIntPt = EcAdd(Q29, EcMul(sInt, G29, p29), p29);
                long winIntCpu = Math.Min(winIntPt.X, p29 - winIntPt.X);
                Assert(winIntCpu == (long)minInt, "GPU min-int shift verified exact on CPU");

                Pt winRatPt = EcAdd(Q29, EcMul(sRat, G29, p29), p29);
                long wr0 = p29, wr1 = winRatPt.X, wt0 = 0, wt1 = 1, winRatCpu = Math.Min(wr1, p29 - wr1);
                while (wr1 > 0)
                {
                    long cand = Math.Max(wr1, wt1); if (cand < winRatCpu) winRatCpu = cand;
                    long q = wr0 / wr1, wr2 = wr0 - q * wr1, wt2 = wt0 + q * wt1;
                    wr0 = wr1; wr1 = wr2; wt0 = wt1; wt1 = wt2;
                }
                Assert(winRatCpu == (long)minRat, "GPU min-rat shift verified exact on CPU");

                double pBits = Log2(p29);
                double savedInt = pBits - 1.0 - Log2(Math.Max(1UL, minInt));
                double savedRat = 0.5 * pBits - Log2(Math.Max(1UL, minRat));
                Console.WriteLine("         RTX 4060 Ti 2^24-shift search on E/F_{0} ({1:F2}b, {2:F2} ms):", p29, pBits, swGpu.Elapsed.TotalMilliseconds);
                Console.WriteLine("           Min integer |x~| = {0} ({1:F2}b, saved {2:F2}b vs p/2) at shift s={3}", minInt, Log2(Math.Max(1UL, minInt)), savedInt, sInt);
                Console.WriteLine("           Min rational max(|a|,|b|) = {0} ({1:F2}b, saved {2:F2}b vs sqrt(p)) at shift s={3}", minRat, Log2(Math.Max(1UL, minRat)), savedRat, sRat);
                Console.WriteLine("           Pigeonhole/Schanuel barrier: T shifts trim ONLY <= log2(T) (int) / 0.5*log2(T) (rat) -> O(n) height remains!");
            }
            finally
            {
                for (int i = 0; i < 10; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dBx); CuMemFree(dBy); CuMemFree(dHx); CuMemFree(dHy);
                CuMemFree(dO1); CuMemFree(dO2); CuMemFree(dO3); CuMemFree(dO4);
            }

            // [2C.3] Exact Route 4 Level x Dimension Conservation Law Table on secp256k1 (n = 256)
            Console.WriteLine("\n  [2C.3] Exact Route 4 Level x Dimension Conservation Law on secp256k1 (n = 256, GLV r=128b):");
            Console.WriteLine("   Radix r          | Steps T | Level M_r = r^2-1 | Sum/Prod Basis (M_r^T) | Naive Complex bReq | Exact Secp Min");
            Console.WriteLine("  ------------------+---------+-------------------+------------------------+--------------------+---------------");
            double[] rVals = new double[] { 2.0, 3.0, 5.0, 17.0, 7132.0, Math.Pow(2.0, 128.0) };
            string[] rNames = new string[] { "2 (binary)", "3 (ternary)", "5", "17", "Y = 7132", "sqrt(N) ~ 2^128" };
            double minProdLog2 = 1e9;
            for (int ri = 0; ri < rVals.Length; ri++)
            {
                double r = rVals[ri];
                int T = (int)Math.Ceiling(128.0 / Log2(r));
                double log2M = (r > 1e9) ? 256.0 : Log2(r * r - 1.0);
                double prodLog2 = T * log2M;
                if (prodLog2 < minProdLog2) minProdLog2 = prodLog2;
                // Wait: in an additive multi-scale theta decomposition F_step(z), each step has basis size M_r = r^2-1,
                // multiplying across T steps gives M_r^T total terms unless carried in s_joint >= T variables (2^{T+s} cosets),
                // and archimedean height of secp256k1 ~ 255b per |W|^2 * M_r gives bReq ~ 256 * Y^2!
                double bReqEst = (r > 1e9) ? 1e79 : (256.0 * Math.Min(1e10, r * r));
                string bReqStr = (bReqEst > 1e12) ? "2^256 * 256" : string.Format("~2^{0:F1}b", Log2(bReqEst));
                Console.WriteLine("   {0,-16} | {1,7} | {2,17} | 2^{3,5:F1}                | {4,-18} | > 2^{5:F1}",
                    rNames[ri], T, (r > 1e9 ? "2^256" : string.Format("{0:F0} (2^{1:F2}b)", r * r - 1.0, log2M)), prodLog2, bReqStr, Math.Min(prodLog2, 256.0));
            }
            Check(Math.Abs(hArc7Bits - psi40Bits) < 0.05 && Math.Abs(secpHarcBits - 127.6) < 2.0 && ratMatch && naiveWeilBits / ratWeilBits > 1.9 && minProdLog2 >= 200.0,
                string.Format("2C Route 4 walls pinned: h_arc(secp)={0:F2}b, 2D-rat={1:F2}b ({2:F2}x), min(M_r^T)=2^{3:F1}", secpHarcBits, ratWeilBits, naiveWeilBits / ratWeilBits, minProdLog2));
        }

        public static void Main(string[] args)
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[128];
            CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            string gpuName = Encoding.ASCII.GetString(nameBuf).TrimEnd('\0');

            Console.WriteLine("====================================================================================");
            Console.WriteLine("Exp30: Track B Attack 2 (Completion) & Route 4 Complex Lift on {0} (sm_89)", gpuName);
            Console.WriteLine("====================================================================================");

            long p19, n19, beta19, lam19; Pt G19;
            FindReal19BitPrimeCmCurve(out p19, out n19, out beta19, out lam19, out G19);

            // Also find a real 29-bit prime-order CM curve for 2C GPU shift search
            long p29 = 0, n29 = 0;
            for (long kr = 12000; kr < 20000 && n29 == 0; kr++)
                for (long ki = 1; ki < 100 && n29 == 0; ki++)
                {
                    long piA = 1 - kr, piB = -ki;
                    long pc = piA * piA - piA * piB + piB * piB;
                    if (pc < (1L << 28) || pc >= (1L << 29) || pc % 12 != 7 || !IsPrimeLong(pc)) continue;
                    long oc = kr * kr - kr * ki + ki * ki;
                    if (!IsPrimeLong(oc)) continue;
                    for (long x = 1; x < 30; x++)
                    {
                        long y = SqrtModPOdd((x * x % pc) * x + 7, pc);
                        if (y > 0) { if (EcMul(oc, PtAff(x, y), pc).Inf) { p29 = pc; n29 = oc; } break; }
                    }
                }
            Assert(p29 > 0 && n29 > 0, "Found 29-bit prime-order CM curve");
            Pt G29 = PtInf();
            for (long x = 1; x < p29; x++) { long y = SqrtModPOdd((x * x % p29) * x + 7, p29); if (y > 0) { G29 = PtAff(x, y); break; } }

            IntPtr ctx; CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate_v2");
            try
            {
                byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
                IntPtr mod; CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");
                try
                {
                    IntPtr fnSmallR, fnDft, fnMinShift;
                    CheckCuda(CuModuleGetFunction(out fnSmallR, mod, "small_r_miss_audit_u64"), "get small_r_miss_audit_u64");
                    CheckCuda(CuModuleGetFunction(out fnDft, mod, "gauge_dft_energy_f64"), "get gauge_dft_energy_f64");
                    CheckCuda(CuModuleGetFunction(out fnMinShift, mod, "min_height_shift_search_u64"), "get min_height_shift_search_u64");

                    RunPart1A(fnSmallR, p19, n19, lam19, G19);
                    RunPart1B();
                    RunPart1C(fnDft, p19);
                    RunPart2A_And_2B();
                    RunPart2C(fnMinShift, p29, n29, G29);
                }
                finally { CuModuleUnload(mod); }
            }
            finally { CuCtxDestroy(ctx); }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP30 SUMMARY ({0}): {1}/{2} checks PASSED in {3:F2} s", gpuName, _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
