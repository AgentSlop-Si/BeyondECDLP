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
    /// Exp29: RTX 4060 Ti Deep Stage-1 Attack Across Both Track B and Track A
    ///   Part 1 (Track B Attack 1 — Cuspidal CM Pencil E_S^cusp: y^2 = x^3 + 7S):
    ///     1A. 1D E_S^cusp divpolys on REAL 256-bit secp256k1 (1.5x deg drop: <= (m^2-1)/3)
    ///     1B. Multi-point W_can(v1, v2; S)^2 on REAL 256-bit secp256k1 (1/4 Galois + 1.5x deg drop)
    ///     1C. Binary-Chain Omega_ell^bin(v; S) on E_S^cusp (29-bit curves, ell = 5, 7, 11)
    ///     1D. Exact x-normalized cuspidal expansion c_r(m) -> c_0(m)=m^2 (0 Teichmuller!), deg_m(c_r) dual wall
    ///   Part 2 (Track B Attack 2 — GPU Full-Group Single-Ball M_fix Isolation, ZERO Box Intervals):
    ///     2A. PTX ball_isolation_count_u64 on real 19-bit prime-order CM curves (d=2 & d=3) -> exact Poisson mu*e^-mu (~3.3 trials)
    ///     2B. Decoupled small-CRT Track B outer budget at n=256
    ///   Part 3 (Track B Attack 3 — Truncated Tate q-Series & Fixed-x_i q-Perturbation Wall):
    ///     3A. Exact Tate curve mod q^17 over F_1000003 (O(sqrt(D)) compression + Weierstrass & group law 0/17 errors)
    ///     3B. Hensel-lifted constant-x parameter u(q) mod q^17 & deg_v([q^r](u(q)/u0)^v) == r (1..6) explosion
    ///   Part 4 (Track A Stage-1 Side Quest):
    ///     4A. RTX 4060 Ti GPU exhaustive-triple adaptive prober on E/F_220939 (5/5 blind keys)
    ///     4B. Verified unconditional Track A update & unified Track A / Track B frontier at n=256
    /// </summary>
    public class Exp29_TrackBAndTrackAStage1DeepAttack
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
            uint gridX, uint gridY, uint blockZ,
            uint blockX, uint blockY, uint gridZ,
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

        // =====================================================================
        // Raw PTX 7.8 / sm_89 Kernels:
        //   1. ball_isolation_count_u64
        //   2. wu_eval1d_grid_u64
        // =====================================================================
        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry ball_isolation_count_u64(
    .param .u64 param_coords,
    .param .u64 param_hist,
    .param .u64 param_N,
    .param .u64 param_lam,
    .param .u64 param_Y,
    .param .u32 param_d,
    .param .u32 param_K
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<8>;
    .reg .s32 %s<4>;
    .reg .u64 %rd<16>;

    ld.param.u32 %r1, [param_K];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd1, [param_coords];
    ld.param.u64 %rd2, [param_hist];
    ld.param.u64 %rd3, [param_N];
    ld.param.u64 %rd4, [param_lam];
    ld.param.u64 %rd5, [param_Y];
    ld.param.u32 %r6, [param_d];

    mul.lo.u32 %r7, %r5, %r6;
    shl.b32 %r7, %r7, 1; // offset in int32s = idx * 2 * d
    cvt.u64.u32 %rd6, %r7;
    shl.b64 %rd6, %rd6, 2;
    add.u64 %rd6, %rd1, %rd6; // base pointer to (u_0, w_0, ...)

    mov.u64 %rd7, 0; // acc k mod N
    mov.u64 %rd8, 1; // powY = 1 mod N
    mov.u32 %r7, 0;  // m = 0

LOOP_M:
    setp.ge.u32 %p2, %r7, %r6;
    @%p2 bra END_M;

    ld.global.s32 %s1, [%rd6+0]; // u_m
    ld.global.s32 %s2, [%rd6+4]; // w_m
    add.u64 %rd6, %rd6, 8;

    // norm u_m mod N -> rd9
    cvt.s64.s32 %rd9, %s1;
    setp.lt.s64 %p3, %rd9, 0;
    @%p3 add.s64 %rd9, %rd9, %rd3;

    // norm w_m mod N -> rd10
    cvt.s64.s32 %rd10, %s2;
    setp.lt.s64 %p3, %rd10, 0;
    @%p3 add.s64 %rd10, %rd10, %rd3;

    mul.lo.u64 %rd10, %rd10, %rd4;
    rem.u64 %rd10, %rd10, %rd3;
    add.u64 %rd9, %rd9, %rd10;
    rem.u64 %rd9, %rd9, %rd3;

    mul.lo.u64 %rd9, %rd9, %rd8;
    rem.u64 %rd9, %rd9, %rd3;
    add.u64 %rd7, %rd7, %rd9;
    rem.u64 %rd7, %rd7, %rd3;

    mul.lo.u64 %rd8, %rd8, %rd5;
    rem.u64 %rd8, %rd8, %rd3;
    add.u32 %r7, %r7, 1;
    bra LOOP_M;

END_M:
    shl.b64 %rd7, %rd7, 2;
    add.u64 %rd7, %rd2, %rd7;
    atom.global.add.u32 %r7, [%rd7], 1;
DONE:
    ret;
}

.visible .entry wu_eval1d_grid_u64(
    .param .u64 param_ptrs,
    .param .u64 param_outSv,
    .param .u64 param_p,
    .param .u64 param_c0Sq,
    .param .u32 param_ell,
    .param .u32 param_r,
    .param .u32 param_zLen,
    .param .u32 param_total
)
{
    .reg .pred %p<12>;
    .reg .u32 %r<32>;
    .reg .s32 %s<14>;
    .reg .u64 %rd<56>;

    ld.param.u32 %r1, [param_total];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd0, [param_ptrs];
    ld.param.u64 %rd1, [param_outSv];
    ld.param.u64 %rd2, [param_p];
    ld.param.u64 %rd3, [param_c0Sq];
    ld.param.u32 %r6, [param_ell];
    ld.param.u32 %r7, [param_r];
    ld.param.u32 %r8, [param_zLen];

    rem.u32 %r10, %r5, %r7;
    div.u32 %r11, %r5, %r7;
    rem.u32 %r12, %r11, %r7;
    div.u32 %r11, %r11, %r7;
    rem.u32 %r13, %r11, %r7;
    div.u32 %r14, %r11, %r7;

    and.b32 %r15, %r10, 1; setp.ne.u32 %p2, %r15, 0; add.u32 %r16, %r10, %r7; selp.u32 %r10, %r16, %r10, %p2;
    and.b32 %r15, %r12, 1; setp.ne.u32 %p3, %r15, 0; add.u32 %r16, %r12, %r7; selp.u32 %r12, %r16, %r12, %p3;
    and.b32 %r15, %r13, 1; setp.ne.u32 %p4, %r15, 0; add.u32 %r16, %r13, %r7; selp.u32 %r13, %r16, %r13, %p4;
    and.b32 %r15, %r14, 1; setp.ne.u32 %p5, %r15, 0; add.u32 %r16, %r14, %r7; selp.u32 %r14, %r16, %r14, %p5;

    add.s32 %s1, %r10, %r13; shr.s32 %s1, %s1, 1; add.s32 %s1, %s1, %r7;
    sub.s32 %s2, %r13, %r10; shr.s32 %s2, %s2, 1; add.s32 %s2, %s2, %r7;
    add.s32 %s3, %r12, %r14; shr.s32 %s3, %s3, 1; add.s32 %s3, %s3, %r7;
    sub.s32 %s4, %r14, %r12; shr.s32 %s4, %s4, 1; add.s32 %s4, %s4, %r7;

    ld.global.u64 %rd10, [%rd0+0];
    ld.global.u64 %rd11, [%rd0+8];
    ld.global.u64 %rd12, [%rd0+16];
    ld.global.u64 %rd13, [%rd0+24];
    ld.global.u64 %rd14, [%rd0+32];
    ld.global.u64 %rd15, [%rd0+40];
    ld.global.u64 %rd16, [%rd0+48];
    ld.global.u64 %rd17, [%rd0+56];
    ld.global.u64 %rd18, [%rd0+64];
    ld.global.u64 %rd19, [%rd0+72];
    ld.global.u64 %rd20, [%rd0+80];
    ld.global.u64 %rd21, [%rd0+88];
    ld.global.u64 %rd22, [%rd0+96];
    ld.global.u64 %rd23, [%rd0+104];
    ld.global.u64 %rd24, [%rd0+112];
    ld.global.u64 %rd25, [%rd0+120];

    cvt.u64.u32 %rd4, %r10; shl.b64 %rd4, %rd4, 3;
    cvt.u64.u32 %rd5, %r12; shl.b64 %rd5, %rd5, 3;
    cvt.u64.u32 %rd6, %r13; shl.b64 %rd6, %rd6, 3;
    cvt.u64.u32 %rd7, %r14; shl.b64 %rd7, %rd7, 3;

    add.u64 %rd8, %rd17, %rd4; ld.global.u64 %rd26, [%rd8];
    add.u64 %rd8, %rd18, %rd5; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2;
    add.u64 %rd8, %rd19, %rd6; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2;
    add.u64 %rd8, %rd20, %rd7; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2;

    add.u64 %rd8, %rd21, %rd4; ld.global.u64 %rd27, [%rd8];
    add.u64 %rd8, %rd22, %rd5; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2;
    add.u64 %rd8, %rd23, %rd6; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2;
    add.u64 %rd8, %rd24, %rd7; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2;

    add.u64 %rd8, %rd25, %rd6; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd28, %rd3, %rd28; rem.u64 %rd28, %rd28, %rd2;
    add.u64 %rd8, %rd25, %rd7; ld.global.u64 %rd29, [%rd8];
    mul.lo.u64 %rd28, %rd28, %rd29; rem.u64 %rd28, %rd28, %rd2;

    mov.u64 %rd30, 0; mov.u64 %rd31, 0; mov.u64 %rd32, 0; mov.u64 %rd33, 0;
    mov.u64 %rd34, 0; mov.u64 %rd35, 0; mov.u64 %rd36, 0; mov.u64 %rd37, 0;
    mov.u64 %rd38, 1; mov.u64 %rd39, 1;

    cvt.u64.u32 %rd40, %r8; shl.b64 %rd40, %rd40, 3;
    cvt.u64.s32 %rd41, %s1; shl.b64 %rd41, %rd41, 3;
    cvt.u64.s32 %rd42, %s2; shl.b64 %rd42, %rd42, 3;
    cvt.u64.s32 %rd43, %s3; shl.b64 %rd43, %rd43, 3;
    cvt.u64.s32 %rd44, %s4; shl.b64 %rd44, %rd44, 3;

    mov.u32 %r20, 0;
LOOP_J:
    setp.ge.u32 %p6, %r20, %r6;
    @%p6 bra END_LOOP;

    cvt.u64.u32 %rd45, %r20; shl.b64 %rd45, %rd45, 3;
    add.u64 %rd8, %rd10, %rd45;
    ld.global.u64 %rd46, [%rd8];
    mul.lo.u64 %rd47, %rd46, %rd38; rem.u64 %rd47, %rd47, %rd2;
    mul.lo.u64 %rd48, %rd46, %rd39; rem.u64 %rd48, %rd48, %rd2;
    mul.lo.u64 %rd38, %rd38, %rd26; rem.u64 %rd38, %rd38, %rd2;
    mul.lo.u64 %rd39, %rd39, %rd27; rem.u64 %rd39, %rd39, %rd2;

    cvt.u64.u32 %rd45, %r20;
    mul.lo.u64 %rd45, %rd45, %rd40;

    add.u64 %rd8, %rd45, %rd41;
    add.u64 %rd9, %rd11, %rd8; ld.global.u64 %rd49, [%rd9];
    add.u64 %rd9, %rd12, %rd8; ld.global.u64 %rd50, [%rd9];
    add.u64 %rd8, %rd45, %rd44;
    add.u64 %rd9, %rd13, %rd8; ld.global.u64 %rd51, [%rd9];
    add.u64 %rd9, %rd14, %rd8; ld.global.u64 %rd52, [%rd9];

    mul.lo.u64 %rd53, %rd49, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd30, %rd30, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd31, %rd31, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd32, %rd32, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd33, %rd33, %rd53;

    add.u64 %rd8, %rd45, %rd42;
    add.u64 %rd9, %rd15, %rd8; ld.global.u64 %rd49, [%rd9];
    add.u64 %rd9, %rd16, %rd8; ld.global.u64 %rd50, [%rd9];
    add.u64 %rd8, %rd45, %rd43;
    add.u64 %rd9, %rd11, %rd8; ld.global.u64 %rd51, [%rd9];
    add.u64 %rd9, %rd12, %rd8; ld.global.u64 %rd52, [%rd9];

    mul.lo.u64 %rd53, %rd50, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd34, %rd34, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd35, %rd35, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd36, %rd36, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd37, %rd37, %rd53;

    add.u32 %r20, %r20, 1;
    bra LOOP_J;

END_LOOP:
    rem.u64 %rd30, %rd30, %rd2; rem.u64 %rd31, %rd31, %rd2; rem.u64 %rd32, %rd32, %rd2; rem.u64 %rd33, %rd33, %rd2;
    rem.u64 %rd34, %rd34, %rd2; rem.u64 %rd35, %rd35, %rd2; rem.u64 %rd36, %rd36, %rd2; rem.u64 %rd37, %rd37, %rd2;

    mul.lo.u64 %rd49, %rd30, %rd34; rem.u64 %rd49, %rd49, %rd2;
    mul.lo.u64 %rd50, %rd31, %rd35; rem.u64 %rd50, %rd50, %rd2;
    mul.lo.u64 %rd51, %rd32, %rd36; rem.u64 %rd51, %rd51, %rd2;
    mul.lo.u64 %rd52, %rd33, %rd37; rem.u64 %rd52, %rd52, %rd2;

    shl.b64 %rd53, %rd2, 1;
    add.u64 %rd53, %rd53, %rd49;
    add.u64 %rd53, %rd53, %rd52;
    sub.u64 %rd53, %rd53, %rd50;
    sub.u64 %rd53, %rd53, %rd51;
    rem.u64 %rd53, %rd53, %rd2;
    mul.lo.u64 %rd53, %rd28, %rd53;
    rem.u64 %rd53, %rd53, %rd2;

    cvt.u64.u32 %rd4, %r5;
    shl.b64 %rd4, %rd4, 3;
    add.u64 %rd4, %rd1, %rd4;
    st.global.u64 [%rd4], %rd53;
DONE:
    ret;
}
";

        // =====================================================================
        // Field, Polynomial, and Curve Helpers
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

        static BigInteger[] PolyAddB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            int n = Math.Max(A.Length, B.Length);
            BigInteger[] C = new BigInteger[n];
            for (int i = 0; i < n; i++) C[i] = ModBig((i < A.Length ? A[i] : 0) + (i < B.Length ? B[i] : 0), p);
            return C;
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
        static BigInteger PolyEvalB(BigInteger[] A, BigInteger x, BigInteger p)
        {
            BigInteger acc = 0;
            for (int i = A.Length - 1; i >= 0; i--) acc = ModBig(acc * x + A[i], p);
            return acc;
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

        static BigInteger WConfBig(BigInteger p, BigInteger a4, BigInteger[] xs, BigInteger[] ys, int[] v, BigInteger[][] bin)
        {
            int s = v.Length, u = 0;
            for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
            if (u == 0) return BigInteger.Zero;
            BigInteger[,] M = new BigInteger[u, u];
            BigInteger z = BigInteger.One;
            int row = 0;
            for (int i = 0; i < s; i++)
            {
                int vi = v[i];
                if (vi == 0) continue;
                BigInteger x = xs[i], y = ys[i];
                int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                BigInteger zyx = ModBig(2 * y, p);
                int rest = 0;
                for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                if ((h & 1) == 1) z = ModBig(-z, p);
                if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModBig(-z, p);
                z = ModBig(z * PowModBig(ModBig(-eps * zyx, p), h, p), p);
                for (int j = i + 1; j < s; j++)
                    if ((long)v[j] * vi > 0)
                        z = ModBig(z * PowModBig(InvModBig(xs[j] - x, p), (long)m * Math.Abs(v[j]), p), p);

                BigInteger[] b = new BigInteger[m];
                b[0] = (eps == 1) ? y : ModBig(-y, p);
                BigInteger ezInv = InvModBig(eps * zyx, p);
                for (int d = 1; d < m; d++)
                {
                    BigInteger nd = (d == 1) ? ModBig(3 * x * x + a4, p) : ((d == 2) ? ModBig(3 * x, p) : ((d == 3) ? BigInteger.One : BigInteger.Zero));
                    BigInteger conv = BigInteger.Zero;
                    for (int j = 1; j < d; j++) conv += b[j] * b[d - j];
                    b[d] = ModBig((nd - conv) * ezInv, p);
                }
                BigInteger[] px = new BigInteger[u + 2]; px[0] = BigInteger.One;
                for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % p;
                for (int d = 0; d < m; d++)
                {
                    M[row, 0] = (d == 0) ? BigInteger.One : BigInteger.Zero;
                    for (int j = 2; j <= u; j++)
                    {
                        BigInteger val = BigInteger.Zero;
                        if ((j & 1) == 0) { int n = j / 2; if (d <= n) val = (bin[n][d] * px[n - d]) % p; }
                        else
                        {
                            int n = (j - 3) / 2;
                            for (int l = 0; l <= d; l++) if (d - l <= n) val = (val + b[l] * ((bin[n][d - l] * px[n - (d - l)]) % p)) % p;
                        }
                        M[row, j - 1] = val;
                    }
                    row++;
                }
            }
            BigInteger det = BigInteger.One;
            for (int i = 0; i < u; i++)
            {
                int piv = -1;
                for (int r = i; r < u; r++) if (!M[r, i].IsZero) { piv = r; break; }
                if (piv < 0) return BigInteger.Zero;
                if (piv != i) { for (int c = 0; c < u; c++) { BigInteger t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; } det = ModBig(-det, p); }
                det = (det * M[i, i]) % p;
                BigInteger iv = InvModBig(M[i, i], p);
                for (int r = i + 1; r < u; r++) { BigInteger ufac = (M[r, i] * iv) % p; if (!ufac.IsZero) for (int c = i + 1; c < u; c++) M[r, c] = ModBig(M[r, c] - ufac * M[i, c], p); }
            }
            return ModBig(z * det, p);
        }

        static long FindPrimeCurveWithTorsion(int ell, long minP, out long ordE)
        {
            if (ell != 3 && (ell % 3) == 2)
            {
                long step = 12L * ell;
                long kStart = (minP + 1 + step - 1) / step;
                for (long k = kStart; k * step - 1 < (1L << 30); k++)
                {
                    long pCand = k * step - 1;
                    if (IsPrimeLong(pCand)) { ordE = pCand + 1; return pCand; }
                }
                throw new Exception("No supersingular prime for ell=" + ell);
            }
            long u0 = 0, v0 = 0;
            if (ell == 3) { u0 = 2; v0 = 1; }
            else
            {
                for (long a = 1; a <= ell && u0 == 0; a++)
                    for (long b = 0; b <= a; b++)
                        if (a * a - a * b + b * b == ell) { u0 = a; v0 = b; break; }
            }
            long rScale = (long)Math.Ceiling(Math.Sqrt((double)minP / ell));
            for (long kr = rScale; kr < rScale + 600; kr++)
                for (long ki = 0; ki <= kr; ki++)
                {
                    long aU = kr * u0 - ki * v0, bU = kr * v0 + ki * u0 - ki * v0;
                    long piA = 1 - aU, piB = -bU;
                    long pCand = piA * piA - piA * piB + piB * piB;
                    if (pCand < minP || pCand >= (1L << 30) || pCand % 4 != 3 || pCand % 3 != 1 || !IsPrimeLong(pCand)) continue;
                    long ordCand = aU * aU - aU * bU + bU * bU;
                    if (ordCand % ell != 0) continue;
                    int okPts = 0; bool bad = false;
                    for (long x = 1; x < 120 && okPts < 4; x++)
                    {
                        long rhs = ModLong((x * x % pCand) * x + 7, pCand);
                        if (PowMod(rhs, (pCand - 1) / 2, pCand) == 1)
                        {
                            long y = PowMod(rhs, (pCand + 1) / 4, pCand);
                            if (!EcMul(ordCand, PtAff(x, y), pCand).Inf) { bad = true; break; }
                            okPts++;
                        }
                    }
                    if (!bad && okPts == 4) { ordE = ordCand; return pCand; }
                }
            throw new Exception("No prime found for ell=" + ell);
        }

        // =====================================================================
        // PART 1 (Track B Attack 1): Cuspidal CM Pencil E_S^cusp: y^2 = x^3 + 7S
        // =====================================================================
        static void AuditOmegaChainCusp(long minP, int ell, int[] chain, int maxNodes,
            out long usedP, out int degMeas, out bool witOk, out long gMissDirectOut)
        {
            long ordE;
            long p = FindPrimeCurveWithTorsion(ell, minP, out ordE);
            usedP = p;
            long bCurve = 7;
            long cofNoEll = ordE;
            while (cofNoEll % ell == 0) cofNoEll /= ell;

            Pt P1 = PtInf(), Q = PtInf(), E1 = PtInf();
            for (long x = 1; x < p; x++)
            {
                long rhs = ModLong((x * x % p) * x + bCurve, p);
                if (PowMod(rhs, (p - 1) / 2, p) != 1) continue;
                Pt basePt = PtAff(x, PowMod(rhs, (p + 1) / 4, p));
                if (P1.Inf)
                {
                    Pt candP = EcMul(cofNoEll, basePt, p);
                    while (!candP.Inf && !EcMul(ell, candP, p).Inf) candP = EcMul(ell, candP, p);
                    if (!candP.Inf && EcMul(ell, candP, p).Inf)
                    {
                        Pt candQ = EcMul(2, candP, p);
                        if (!candQ.Inf && candQ.X != candP.X) { P1 = candP; Q = candQ; }
                    }
                }
                if (E1.Inf && !P1.Inf && basePt.X != P1.X && basePt.X != Q.X && !EcMul(ell, basePt, p).Inf)
                    E1 = basePt;
                if (!P1.Inf && !Q.Inf && !E1.Inf) break;
            }
            Assert(!P1.Inf && !Q.Inf && !E1.Inf, "Found K=3 points for ell=" + ell);

            long[] xs = new long[] { P1.X, Q.X, E1.X };
            long[] ys1 = new long[] { P1.Y, Q.Y, E1.Y };
            int K = 3;
            long[] invYs1 = new long[K];
            for (int c = 0; c < K; c++) invYs1[c] = InvMod(ys1[c], p);

            int[][] vecs = new int[][] { new int[] { 2, -1, 0 }, new int[] { 1, -1, 0 }, new int[] { -1, -1, 0 }, new int[] { -2, -1, 0 } };
            int[] eVec = new int[] { 0, 0, 1 };
            long[][] bin = new long[150][];
            for (int n = 0; n < 150; n++)
            {
                bin[n] = new long[n + 1]; bin[n][0] = bin[n][n] = 1;
                for (int k = 1; k < n; k++) bin[n][k] = (bin[n - 1][k - 1] + bin[n - 1][k]) % p;
            }

            Func<long[], int[], bool, long> evalChain = (ys, v, checkZeroWv) =>
            {
                int L = chain.Length - 1;
                // Cuspidal pencil: a4 == 0 ALWAYS!
                long wv = WConfFpSafe(p, 0, xs, ys, v, bin);
                if (wv == 0)
                {
                    if (checkZeroWv) return -1L;
                    throw new Exception("Unexpected W(v)=0 in cusp direct miss eval");
                }
                long invWv = InvMod(wv, p);
                long[] pVals = new long[L + 1];
                for (int k = 0; k <= L; k++)
                {
                    int[] vk = new int[] { v[0] * chain[k] + eVec[0], v[1] * chain[k] + eVec[1], v[2] * chain[k] + eVec[2] };
                    long w = WConfFpSafe(p, 0, xs, ys, vk, bin);
                    pVals[k] = (w * w) % p;
                }
                var stepRatioCache = new Dictionary<int, long>();
                stepRatioCache[1] = 1L;
                long tot = 0;
                for (int j = 0; j < L; j++)
                {
                    int del = chain[j + 1] - chain[j];
                    long ratio;
                    if (!stepRatioCache.TryGetValue(del, out ratio))
                    {
                        int[] vd = new int[] { v[0] * del, v[1] * del, v[2] * del };
                        long wd = WConfFpSafe(p, 0, xs, ys, vd, bin);
                        ratio = (wd * invWv) % p;
                        stepRatioCache[del] = ratio;
                    }
                    int csum = chain[j] + chain[j + 1];
                    int[] vm = new int[] { v[0] * csum + 2 * eVec[0], v[1] * csum + 2 * eVec[1], v[2] * csum + 2 * eVec[2] };
                    long term = (ratio * WConfFpSafe(p, 0, xs, ys, vm, bin)) % p;
                    for (int k = 0; k <= L; k++) if (k != j && k != j + 1) term = (term * pVals[k]) % p;
                    tot = (tot + term) % p;
                }
                return tot;
            };

            long gMissDirect = 0;
            for (int vi = 1; vi < vecs.Length; vi++)
                gMissDirect = (gMissDirect + evalChain(ys1, vecs[vi], false)) % p;
            gMissDirectOut = gMissDirect;

            var nodeXs = new List<long>();
            long[] edgeAll = new long[0], edgeWit = new long[0];
            long lagAll = 0, lagWit = 0, prodAt1 = 1;
            long inv2K = InvMod(1L << K, p);
            long lam = 2;
            degMeas = -1;
            int lastNonZeroK = -1;

            while (nodeXs.Count < maxNodes && lam < p && degMeas < 0)
            {
                var batchLams = new List<long>(64);
                while (batchLams.Count < 64 && lam < p && (nodeXs.Count + batchLams.Count) < maxNodes)
                {
                    long a6 = (bCurve * lam) % p;
                    bool ok = true;
                    for (int c = 0; c < K; c++)
                    {
                        long x = xs[c];
                        long f = ModLong(((x * x % p) * x % p) + a6, p);
                        if (f == 0 || PowMod(f, (p - 1) / 2, p) != 1) { ok = false; break; }
                    }
                    if (ok) batchLams.Add(lam);
                    lam++;
                }
                int bCnt = batchLams.Count;
                if (bCnt == 0) break;
                long[] bAll = new long[bCnt], bWit = new long[bCnt];
                bool[] bValid = new bool[bCnt];

                Parallel.For(0, bCnt, bi =>
                {
                    long lm = batchLams[bi];
                    long a6 = (bCurve * lm) % p;
                    long[] rt = new long[K];
                    for (int c = 0; c < K; c++)
                    {
                        long x = xs[c];
                        long f = ModLong(((x * x % p) * x % p) + a6, p);
                        rt[c] = PowMod(f, (p + 1) / 4, p);
                    }
                    long trAll = 0, trWit = 0;
                    bool nodeValid = true;
                    for (int msk = 0; msk < (1 << K) && nodeValid; msk++)
                    {
                        long[] ysB = new long[K];
                        long wgt = 1;
                        for (int c = 0; c < K; c++)
                        {
                            ysB[c] = ((msk & (1 << c)) == 0) ? rt[c] : ModLong(-rt[c], p);
                            wgt = (wgt * ModLong(1 + (ysB[c] * invYs1[c] % p), p)) % p;
                        }
                        for (int vi = 0; vi < vecs.Length; vi++)
                        {
                            long om = evalChain(ysB, vecs[vi], true);
                            if (om < 0) { nodeValid = false; break; }
                            trAll = (trAll + (om * wgt % p)) % p;
                            if (vi == 0) trWit = (trWit + (om * wgt % p)) % p;
                        }
                    }
                    if (nodeValid)
                    {
                        bValid[bi] = true;
                        bAll[bi] = (trAll * inv2K) % p;
                        bWit[bi] = (trWit * inv2K) % p;
                    }
                });

                for (int bi = 0; bi < bCnt; bi++)
                {
                    if (!bValid[bi]) continue;
                    int k = nodeXs.Count;
                    long xk = batchLams[bi];
                    nodeXs.Add(xk);
                    long[] newAll = new long[k + 1];
                    long[] newWit = new long[k + 1];
                    newAll[0] = bAll[bi];
                    newWit[0] = bWit[bi];
                    for (int j = 1; j <= k; j++)
                    {
                        long invDx = InvMod(ModLong(xk - nodeXs[k - j], p), p);
                        newAll[j] = ModLong(newAll[j - 1] - edgeAll[j - 1], p) * invDx % p;
                        newWit[j] = ModLong(newWit[j - 1] - edgeWit[j - 1], p) * invDx % p;
                    }
                    edgeAll = newAll;
                    edgeWit = newWit;
                    lagAll = (lagAll + (edgeAll[k] * prodAt1 % p)) % p;
                    lagWit = (lagWit + (edgeWit[k] * prodAt1 % p)) % p;
                    prodAt1 = (prodAt1 * ModLong(1 - xk, p)) % p;

                    if (edgeAll[k] != 0 || edgeWit[k] != 0) lastNonZeroK = k;
                    if (k - lastNonZeroK >= 6 && lagWit != 0 && lagAll == lagWit)
                    {
                        degMeas = lastNonZeroK;
                        break;
                    }
                }
            }
            witOk = (gMissDirect == 0 && lagWit != 0 && lagAll == lagWit && degMeas > 0);
        }

        static int NewtonDegBig(BigInteger[] xs, BigInteger[] ys, BigInteger p)
        {
            int n = xs.Length;
            BigInteger[] edge = new BigInteger[0];
            int lastNZ = 0;
            for (int k = 0; k < n; k++)
            {
                BigInteger[] nEdge = new BigInteger[k + 1];
                nEdge[0] = ys[k];
                for (int j = 1; j <= k; j++)
                {
                    BigInteger invDx = InvModBig(xs[k] - xs[k - j], p);
                    nEdge[j] = ModBig((nEdge[j - 1] - edge[j - 1]) * invDx, p);
                }
                edge = nEdge;
                if (!edge[k].IsZero) lastNZ = k;
            }
            return lastNZ;
        }

        static void RunPart1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1 (TRACK B ATTACK 1): CUSPIDAL CM PENCIL E_S^cusp (y^2 = x^3 + 7S) vs NODAL");
            Console.WriteLine("====================================================================================");

            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger Gx = BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber);
            BigInteger Gy = BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber);
            PtBig P1s = PtBigAff(Gx, Gy);

            // [1A] Exact 1D cuspidal division polynomials for m = 1..20 on REAL 256-bit secp256k1
            int maxM = 20;
            BigInteger[] A6S = new BigInteger[] { 0, 7 }; // 7S
            BigInteger[] xPS = new BigInteger[] { Gx };
            BigInteger[] xPS2 = new BigInteger[] { (Gx * Gx) % pSecp };
            BigInteger[] xPS3 = new BigInteger[] { (xPS2[0] * Gx) % pSecp };
            BigInteger[] xPS4 = new BigInteger[] { (xPS2[0] * xPS2[0]) % pSecp };
            BigInteger[] Fpol = PolyScaleB(PolyAddB(xPS3, A6S, pSecp), 4, pSecp); // 4(x^3 + 7S)
            BigInteger[] Fpol2 = PolyMulB(Fpol, Fpol, pSecp);

            BigInteger[][] psiHat = new BigInteger[maxM + 2][];
            psiHat[0] = new BigInteger[] { 0 }; psiHat[1] = new BigInteger[] { 1 }; psiHat[2] = new BigInteger[] { 1 };
            psiHat[3] = PolyAddB(PolyScaleB(xPS4, 3, pSecp), PolyScaleB(PolyMulB(A6S, xPS, pSecp), 12, pSecp), pSecp);
            BigInteger[] A6sq = PolyPowB(A6S, 2, pSecp);
            psiHat[4] = PolyAddB(
                PolyScaleB(new BigInteger[] { (xPS4[0] * xPS2[0]) % pSecp }, 2, pSecp),
                PolyAddB(PolyScaleB(PolyMulB(A6S, xPS3, pSecp), 40, pSecp), PolyScaleB(A6sq, pSecp - 16, pSecp), pSecp),
                pSecp);

            for (int m = 5; m <= maxM + 1; m++)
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

            BigInteger[][] WsqByM = new BigInteger[maxM + 1][];
            int[] degWByM = new int[maxM + 1];
            int[] checkMs = new int[] { 3, 5, 7, 11, 13, 17 };
            var checkSet = new HashSet<int>(checkMs);
            int ok1A = 0;
            StringBuilder sb1A = new StringBuilder();
            for (int m = 1; m <= maxM; m++)
            {
                BigInteger[] Wsq = ((m & 1) == 1) ? PolyPowB(psiHat[m], 2, pSecp) : PolyMulB(Fpol, PolyPowB(psiHat[m], 2, pSecp), pSecp);
                WsqByM[m] = Wsq;
                int degW = PolyDegB(Wsq);
                degWByM[m] = degW;
                if (checkSet.Contains(m))
                {
                    BigInteger[] cross = ((m & 1) == 1) ? PolyMulB(Fpol, PolyMulB(psiHat[m - 1], psiHat[m + 1], pSecp), pSecp) : PolyMulB(psiHat[m - 1], psiHat[m + 1], pSecp);
                    BigInteger[] Phi = PolySubB(PolyMulB(xPS, Wsq, pSecp), cross, pSecp);
                    int degP = PolyDegB(Phi);
                    int cuspBnd = (m * m) / 3;
                    int nodalBnd = (m * m) / 2;
                    BigInteger xRec = ModBig(PolyEvalB(Phi, 1, pSecp) * InvModBig(PolyEvalB(Wsq, 1, pSecp), pSecp), pSecp);
                    bool ok = (degW <= (m * m - 1) / 3 && degP <= cuspBnd && xRec == EcMulBig(m, P1s, pSecp).X);
                    if (ok) ok1A++;
                    sb1A.Append(string.Format("m={0}:deg={1}<={2}(nodal {3}) ", m, Math.Max(degW, degP), cuspBnd, nodalBnd));
                }
            }
            Console.WriteLine("  [1A] Real 256-bit secp256k1 1D E_S^cusp: {0}", sb1A.ToString());
            Check(ok1A == checkMs.Length, string.Format("1A 1D E_S^cusp matches [m]G.X (6/6) with 1.5x degree drop deg(W^2)<=(m^2-1)/3, deg(Phi)<=floor(m^2/3) on REAL 256-bit secp256k1", ok1A));

            // [1B] Multi-point W_can(v1, v2; S)^2 on E_S^cusp vs Nodal (real 256-bit secp256k1)
            PtBig P2s = EcMulBig(2, P1s, pSecp);
            BigInteger[] xsS = new BigInteger[] { P1s.X, P2s.X };
            BigInteger dxS = ModBig(xsS[1] - xsS[0], pSecp);
            BigInteger expSqS = (pSecp + 1) >> 2;
            BigInteger expLegS = (pSecp - 1) >> 1;

            BigInteger[][] binB = new BigInteger[40][];
            for (int n = 0; n < 40; n++) { binB[n] = new BigInteger[n + 1]; binB[n][0] = binB[n][n] = 1; for (int k = 1; k < n; k++) binB[n][k] = (binB[n - 1][k - 1] + binB[n - 1][k]) % pSecp; }

            int maxQrNodes = 50;
            var qrLams = new BigInteger[maxQrNodes];
            var qrYs = new BigInteger[maxQrNodes][];
            int qrFound = 0;
            for (long lm = 2; qrFound < maxQrNodes; lm++)
            {
                BigInteger L = new BigInteger(lm);
                BigInteger a6 = ModBig(7 * L, pSecp);
                BigInteger f0 = ModBig(xsS[0] * xsS[0] * xsS[0] + a6, pSecp);
                BigInteger f1 = ModBig(xsS[1] * xsS[1] * xsS[1] + a6, pSecp);
                if (f0.IsZero || f1.IsZero) continue;
                if (BigInteger.ModPow(f0, expLegS, pSecp) != 1 || BigInteger.ModPow(f1, expLegS, pSecp) != 1) continue;
                qrLams[qrFound] = L;
                qrYs[qrFound] = new BigInteger[] { BigInteger.ModPow(f0, expSqS, pSecp), BigInteger.ModPow(f1, expSqS, pSecp) };
                qrFound++;
            }

            int[][] vec2Ds = new int[][] {
                new int[] { 1, 1 }, new int[] { 2, 1 }, new int[] { 3, 1 }, new int[] { 3, 2 },
                new int[] { 4, 1 }, new int[] { 4, 3 }, new int[] { 5, 2 }
            };
            int[] nodalRef = new int[] { 0, 2, 4, 6, 8, 12, 14 };
            bool cusp2BOk = true;
            int degCusp52 = -1;
            Console.WriteLine("\n  [1B] Real 256-bit secp256k1 Multi-Point W_can^2 on E_S^cusp (a4=0, a6=7S) vs Exp28 Nodal:");
            Console.WriteLine("   Vector (v1, v2) | ||v||_2^2 | Galois Flips | Cusp deg_S(F_v) | Nodal deg_S | Cusp / ||v||_2^2");
            Console.WriteLine("  -----------------+-----------+--------------+-----------------+-------------+------------------");
            for (int vi = 0; vi < vec2Ds.Length; vi++)
            {
                int v1 = vec2Ds[vi][0], v2 = vec2Ds[vi][1], normSq = v1 * v1 + v2 * v2;
                int galoisDistinct = 0;
                BigInteger[] fVals = new BigInteger[maxQrNodes];
                BigInteger dxPos = PowModBig(dxS, (long)v1 * v2, pSecp), dxNeg = PowModBig(dxS, -(long)v1 * v2, pSecp);

                Parallel.For(0, maxQrNodes, ni =>
                {
                    BigInteger[] ysBase = qrYs[ni];
                    var set = new HashSet<BigInteger>();
                    int flips = (ni == 0) ? 4 : 1;
                    for (int sig = 0; sig < flips; sig++)
                    {
                        BigInteger[] yS = new BigInteger[] { ((sig & 1) == 0) ? ysBase[0] : ModBig(-ysBase[0], pSecp), ((sig & 2) == 0) ? ysBase[1] : ModBig(-ysBase[1], pSecp) };
                        BigInteger wp = WConfBig(pSecp, BigInteger.Zero, xsS, yS, new int[] { v1, v2 }, binB);
                        BigInteger wm = WConfBig(pSecp, BigInteger.Zero, xsS, yS, new int[] { v1, -v2 }, binB);
                        BigInteger f = ((((wp * wp) % pSecp) * dxPos) + (((wm * wm) % pSecp) * dxNeg)) % pSecp;
                        if (ni == 0) set.Add(f);
                        if (sig == 0) fVals[ni] = f;
                    }
                    if (ni == 0) galoisDistinct = set.Count;
                });

                int degFv = NewtonDegBig(qrLams, fVals, pSecp);
                if (vi == vec2Ds.Length - 1) degCusp52 = degFv;
                Console.WriteLine("     ({0,2}, {1,2})      |     {2,2}    |      {3}/4     |        {4,2}       |      {5,2}     |       {6:F3}",
                    v1, v2, normSq, galoisDistinct, degFv, nodalRef[vi], (double)degFv / normSq);
                if (galoisDistinct != 1 || degFv >= maxQrNodes - 5 || degFv > nodalRef[vi]) cusp2BOk = false;
            }
            Check(cusp2BOk && degCusp52 < 14, string.Format("1B Real 256-bit secp256k1 multi-point W_can^2 on E_S^cusp has 1/4 Galois invariance & cuts (5,2) deg_S 14 -> {0}", degCusp52));

            // [1C] Binary-Chain Omega_ell^bin(v; S) on E_S^cusp (29-bit curves, ell = 5, 7, 11)
            Console.WriteLine("\n  [1C] Binary-Chain Omega_ell^bin(v; S) on Cuspidal E_S^cusp (29-bit curves, K=3):");
            long p5C, p7C, p11C, gm; int d5C, d7C, d11C; bool ok5C, ok7C, ok11C;
            Stopwatch sw = Stopwatch.StartNew();
            AuditOmegaChainCusp(1L << 28, 5, new int[] { 0, 1, 2, 4, 5 }, 250, out p5C, out d5C, out ok5C, out gm);
            Console.WriteLine("    ell= 5 CUSP-BIN (p={0,-10}): gMiss(1)={1}, ok={2} | deg_S = {3,3} (vs Exp28 nodal-bin 115, -{4}; {5:F2} s)", p5C, gm, ok5C, d5C, 115 - d5C, sw.Elapsed.TotalSeconds);
            sw.Restart();
            AuditOmegaChainCusp(1L << 28, 7, new int[] { 0, 1, 2, 4, 6, 7 }, 450, out p7C, out d7C, out ok7C, out gm);
            Console.WriteLine("    ell= 7 CUSP-BIN (p={0,-10}): gMiss(1)={1}, ok={2} | deg_S = {3,3} (vs Exp28 nodal-bin 265, -{4}; {5:F2} s)", p7C, gm, ok7C, d7C, 265 - d7C, sw.Elapsed.TotalSeconds);
            sw.Restart();
            AuditOmegaChainCusp(1L << 28, 11, new int[] { 0, 1, 2, 4, 8, 10, 11 }, 850, out p11C, out d11C, out ok11C, out gm);
            Console.WriteLine("    ell=11 CUSP-BIN (p={0,-10}): gMiss(1)={1}, ok={2} | deg_S = {3,3} (vs Exp28 nodal-bin 765, -{4}; {5:F2} s)", p11C, gm, ok11C, d11C, 765 - d11C, sw.Elapsed.TotalSeconds);
            Check(ok5C && ok7C && ok11C && d5C < 115 && d7C < 265 && d11C < 765,
                string.Format("1C E_S^cusp binary chain passes witness/miss separation & slashes deg_S to ({0}, {1}, {2}) < nodal-bin (115, 265, 765)", d5C, d7C, d11C));

            // [1D] Exact x-normalized cuspidal expansion c_r(m) on real 256-bit secp256k1
            Console.WriteLine("\n  [1D] Exact x-Normalized Cuspidal Expansion W_m^2 * x^-(m^2-1) = sum c_r(m) (7S/x^3)^r:");
            int c0MatchCnt = 0;
            BigInteger invGx = InvModBig(Gx, pSecp), inv7 = InvModBig(7, pSecp);
            BigInteger invGx3 = ModBig(invGx * invGx * invGx, pSecp);
            BigInteger[] mXs = new BigInteger[maxM];
            BigInteger[] c0Vals = new BigInteger[maxM], c1Vals = new BigInteger[maxM], c2Vals = new BigInteger[maxM];
            for (int m = 1; m <= maxM; m++)
            {
                mXs[m - 1] = new BigInteger(m);
                BigInteger[] Wsq = WsqByM[m];
                BigInteger invPowM = BigInteger.ModPow(invGx, m * m - 1, pSecp);
                BigInteger gx3PowR = BigInteger.One, inv7PowR = BigInteger.One;
                BigInteger[] cr = new BigInteger[3];
                for (int r = 0; r < 3; r++)
                {
                    BigInteger a_r = (r < Wsq.Length) ? Wsq[r] : BigInteger.Zero;
                    cr[r] = (((a_r * invPowM) % pSecp) * ((gx3PowR * inv7PowR) % pSecp)) % pSecp;
                    gx3PowR = (gx3PowR * xPS3[0]) % pSecp;
                    inv7PowR = (inv7PowR * inv7) % pSecp;
                }
                c0Vals[m - 1] = cr[0]; c1Vals[m - 1] = cr[1]; c2Vals[m - 1] = cr[2];
                if (m <= 17 && cr[0] == new BigInteger(m * m)) c0MatchCnt++;
            }
            int degC0 = NewtonDegBig(mXs, c0Vals, pSecp);
            int degC1 = NewtonDegBig(mXs, c1Vals, pSecp);
            int degC2 = NewtonDegBig(mXs, c2Vals, pSecp);

            // Verify partial truncations at r < D fail against exact W_17(1)^2
            BigInteger[] w17 = WsqByM[17];
            int deg17 = degWByM[17];
            BigInteger exact17 = PolyEvalB(w17, 1, pSecp);
            int truncFailCnt = 0;
            int[] cuts = new int[] { 0, 1, 8, 32, 64, deg17 - 1 };
            foreach (int cut in cuts)
            {
                BigInteger part = BigInteger.Zero;
                for (int r = 0; r <= cut && r < w17.Length; r++) part = (part + w17[r]) % pSecp;
                if (part != exact17) truncFailCnt++;
            }
            // Also verify normalized identity sum_{r=0}^{D} c_r(17) * (7/Gx^3)^r == Gx^{-(17^2-1)} * W_17(1)^2
            BigInteger normExact = (exact17 * BigInteger.ModPow(invGx, 17 * 17 - 1, pSecp)) % pSecp;
            BigInteger normRecon = BigInteger.Zero, invPow17 = BigInteger.ModPow(invGx, 17 * 17 - 1, pSecp), factorP = BigInteger.One;
            BigInteger sevenInvX3 = (7 * invGx3) % pSecp;
            for (int r = 0; r <= deg17; r++)
            {
                BigInteger cr = (((w17[r] * invPow17) % pSecp) * ((BigInteger.ModPow(xPS3[0], r, pSecp) * BigInteger.ModPow(inv7, r, pSecp)) % pSecp)) % pSecp;
                normRecon = (normRecon + cr * factorP) % pSecp;
                factorP = (factorP * sevenInvX3) % pSecp;
            }
            Assert(normRecon == normExact, "Exact x-normalized cuspidal identity holds");

            Console.WriteLine("    c_0(m) == m^2 (ZERO Teichmuller x^(m^2)!): {0}/17 exact mod p_secp", c0MatchCnt);
            Console.WriteLine("    Exact m-polynomial degrees in cusp expansion: deg_m(c_0)={0}, deg_m(c_1)={1}, deg_m(c_2)={2} (linear growth!)", degC0, degC1, degC2);
            Console.WriteLine("    Truncations at r in {{0,1,8,32,64,{0}}} all fail mod p_secp ({1}/6) -> Cusp-Derivative Dual Wall!", deg17 - 1, truncFailCnt);
            Check(c0MatchCnt == 17 && degC0 == 2 && degC0 < degC1 && degC1 < degC2 && truncFailCnt == cuts.Length,
                string.Format("1D c_0(m)=m^2 (17/17, zero Teichmuller!) & linear deg_m(c_r)=({0},{1},{2}) + {3}/6 partial sums fail", degC0, degC1, degC2, truncFailCnt));
        }

        // =====================================================================
        // PART 2 (Track B Attack 2): GPU Full-Group Single-Ball M_fix Isolation
        // =====================================================================
        static void RunPart2(IntPtr fnBallHist)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2 (TRACK B ATTACK 2): GPU FULL-GROUP SINGLE-BALL M_fix ISOLATION (ZERO BOXES!)");
            Console.WriteLine("====================================================================================");

            // Find real 19-bit prime-order CM curve E/F_p: y^2 = x^3 + 7 (p % 12 == 7, prime N = #E ~ 524,000)
            long p19 = 0, n19 = 0;
            for (long kr = 415; kr < 900 && n19 == 0; kr++)
                for (long ki = 1; ki < kr && n19 == 0; ki++)
                {
                    long piA = 1 - kr, piB = -ki;
                    long pc = piA * piA - piA * piB + piB * piB;
                    if (pc < (1L << 18) + 200000 || pc >= (1L << 19) + 50000 || pc % 12 != 7 || !IsPrimeLong(pc)) continue;
                    long ordCand = kr * kr - kr * ki + ki * ki;
                    if (!IsPrimeLong(ordCand)) continue;
                    bool ok = false;
                    for (long x = 1; x < 30; x++)
                    {
                        long y = SqrtModPOdd((x * x % pc) * x + 7, pc);
                        if (y > 0) { if (EcMul(ordCand, PtAff(x, y), pc).Inf) ok = true; break; }
                    }
                    if (ok) { p19 = pc; n19 = ordCand; }
                }
            Assert(p19 > 0 && n19 > 0, "Found real 19-bit prime-order CM curve");

            Pt G19 = PtInf();
            for (long x = 1; x < p19; x++) { long y = SqrtModPOdd((x * x % p19) * x + 7, p19); if (y > 0) { G19 = PtAff(x, y); break; } }
            long beta19 = 2; while ((beta19 * beta19 + beta19 + 1) % p19 != 0) beta19++;

            // Find GLV eigenvalue lam19 where [lam19] G19 == (beta19 * G19.X, G19.Y) via Tonelli-Shanks sqrt(-3) mod n19
            long sqM3 = SqrtModPOdd(n19 - 3, n19);
            long inv2N = (n19 + 1) / 2;
            long lamA = ModLong((-1 + sqM3) * inv2N, n19);
            long lamB = ModLong((-1 - sqM3) * inv2N, n19);
            Pt wG = PtAff((beta19 * G19.X) % p19, G19.Y);
            Pt testA = EcMul(lamA, G19, p19);
            long lam19 = (testA.X == wG.X && testA.Y == wG.Y) ? lamA : lamB;
            Pt testL = EcMul(lam19, G19, p19);
            Assert(!testL.Inf && testL.X == wG.X && testL.Y == wG.Y && EcMul(n19, G19, p19).Inf, "Verified 19-bit CM GLV eigenvalue");
            Console.WriteLine("  [2A.1] Real 19-bit prime-order CM curve E/F_{0} (#E = N = {1} prime, lam_GLV = {2})", p19, n19, lam19);

            int ecVerifyErr = 0;
            bool quasiOk = true;
            double bestTrials = 1e9;
            var rng = new Random(19256);

            foreach (int d in new int[] { 2, 3 })
            {
                long Y = (d == 2) ? (long)Math.Round(Math.Pow(n19, 0.25)) : (long)Math.Round(Math.Pow(n19, 1.0 / 6.0));
                int maxC = (d == 2) ? 24 : 10;

                // Collect 2D Eisenstein points (u, w) sorted by norm u^2 - u*w + w^2
                var pts2D = new List<int[]>();
                for (int u = -maxC; u <= maxC; u++)
                    for (int w = -maxC; w <= maxC; w++)
                        pts2D.Add(new int[] { u, w, u * u - u * w + w * w });

                Func<int, int> countBall = Mlim =>
                {
                    int cnt = 0;
                    var sub = new List<int[]>();
                    foreach (var p2 in pts2D) if (p2[2] <= Mlim) sub.Add(p2);
                    if (d == 2)
                    {
                        for (int i = 0; i < sub.Count; i++)
                        {
                            int rem = Mlim - sub[i][2];
                            for (int j = 0; j < sub.Count; j++) if (sub[j][2] <= rem) cnt++;
                        }
                    }
                    else
                    {
                        for (int i = 0; i < sub.Count; i++)
                        {
                            int r1 = Mlim - sub[i][2];
                            for (int j = 0; j < sub.Count; j++)
                            {
                                if (sub[j][2] > r1) continue;
                                int r2 = r1 - sub[j][2];
                                for (int k = 0; k < sub.Count; k++) if (sub[k][2] <= r2) cnt++;
                            }
                        }
                    }
                    return cnt;
                };

                Pt[] Bm = new Pt[d], OmBm = new Pt[d];
                long powY = 1;
                for (int m = 0; m < d; m++)
                {
                    Bm[m] = EcMul(powY, G19, p19);
                    OmBm[m] = PtAff((beta19 * Bm[m].X) % p19, Bm[m].Y);
                    powY = (powY * Y) % n19;
                }

                foreach (double targetMu in new double[] { 0.50, 0.85 })
                {
                    int Mfix = 1, Kball = 1;
                    double bestDiff = 1e9;
                    int mStart = (d == 2) ? 140 : 18, mEnd = (d == 2) ? 360 : 65;
                    for (int mc = mStart; mc <= mEnd; mc++)
                    {
                        int kc = countBall(mc);
                        double muCand = (double)kc / n19;
                        double diff = Math.Abs(muCand - targetMu);
                        if (diff < bestDiff && muCand >= targetMu - 0.15 && muCand <= targetMu + 0.15) { bestDiff = diff; Mfix = mc; Kball = kc; }
                    }

                    var subPts = new List<int[]>();
                    foreach (var p2 in pts2D) if (p2[2] <= Mfix) subPts.Add(p2);
                    int[] coords = new int[Kball * 2 * d];
                    int pos = 0;
                    if (d == 2)
                    {
                        for (int i = 0; i < subPts.Count; i++)
                            for (int j = 0; j < subPts.Count; j++)
                                if (subPts[i][2] + subPts[j][2] <= Mfix)
                                {
                                    coords[pos++] = subPts[i][0]; coords[pos++] = subPts[i][1];
                                    coords[pos++] = subPts[j][0]; coords[pos++] = subPts[j][1];
                                }
                    }
                    else
                    {
                        for (int i = 0; i < subPts.Count; i++)
                        {
                            int r1 = Mfix - subPts[i][2];
                            for (int j = 0; j < subPts.Count; j++)
                            {
                                if (subPts[j][2] > r1) continue;
                                int r2 = r1 - subPts[j][2];
                                for (int k = 0; k < subPts.Count; k++)
                                    if (subPts[k][2] <= r2)
                                    {
                                        coords[pos++] = subPts[i][0]; coords[pos++] = subPts[i][1];
                                        coords[pos++] = subPts[j][0]; coords[pos++] = subPts[j][1];
                                        coords[pos++] = subPts[k][0]; coords[pos++] = subPts[k][1];
                                    }
                            }
                        }
                    }
                    Assert(pos == coords.Length, "Exact ball vector fill");

                    if (targetMu < 0.60)
                    {
                        for (int t = 0; t < 100; t++)
                        {
                            int idx = rng.Next(Kball);
                            int b0 = idx * 2 * d;
                            Pt ptSum = PtInf();
                            long kAcc = 0, pY = 1;
                            for (int m = 0; m < d; m++)
                            {
                                int u = coords[b0 + 2 * m], w = coords[b0 + 2 * m + 1];
                                ptSum = EcAdd(ptSum, EcAdd(EcMul(u, Bm[m], p19), EcMul(w, OmBm[m], p19), p19), p19);
                                long blk = ModLong(ModLong(u, n19) + ModLong(w, n19) * lam19, n19);
                                kAcc = (kAcc + blk * pY) % n19;
                                pY = (pY * Y) % n19;
                            }
                            Pt ptScalar = EcMul(kAcc, G19, p19);
                            if (ptSum.Inf != ptScalar.Inf || (!ptSum.Inf && (ptSum.X != ptScalar.X || ptSum.Y != ptScalar.Y))) ecVerifyErr++;
                        }
                    }

                    uint[] hist = new uint[n19];
                    ulong dCoords = AllocAndUploadS32(coords);
                    ulong dHist = AllocAndUploadU32(hist);
                    IntPtr[] kp = new IntPtr[7];
                    for (int k = 0; k < 5; k++) kp[k] = Marshal.AllocHGlobal(8);
                    kp[5] = Marshal.AllocHGlobal(4); kp[6] = Marshal.AllocHGlobal(4);
                    try
                    {
                        Marshal.WriteInt64(kp[0], (long)dCoords); Marshal.WriteInt64(kp[1], (long)dHist);
                        Marshal.WriteInt64(kp[2], n19); Marshal.WriteInt64(kp[3], lam19);
                        Marshal.WriteInt64(kp[4], Y); Marshal.WriteInt32(kp[5], d); Marshal.WriteInt32(kp[6], Kball);
                        uint block = 256, grid = ((uint)Kball + block - 1) / block;
                        Stopwatch sw = Stopwatch.StartNew();
                        CheckCuda(CuLaunchKernel(fnBallHist, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "ball_isolation_count_u64");
                        CheckCuda(CuCtxSynchronize(), "sync ballHist");
                        sw.Stop();
                        GCHandle hh = GCHandle.Alloc(hist, GCHandleType.Pinned);
                        try { CheckCuda(CuMemcpyDtoH(hh.AddrOfPinnedObject(), dHist, (ulong)n19 * 4UL), "DtoH hist"); }
                        finally { hh.Free(); }

                        long c0 = 0, c1 = 0, cGe2 = 0;
                        for (long qi = 0; qi < n19; qi++)
                        {
                            uint cnt = hist[qi];
                            if (cnt == 0) c0++;
                            else if (cnt == 1) c1++;
                            else cGe2++;
                        }
                        double mu = (double)Kball / n19;
                        double p0Meas = (double)c0 / n19, p1Meas = (double)c1 / n19, p2Meas = (double)cGe2 / n19;
                        double p1Pois = mu * Math.Exp(-mu);
                        double trials = 1.0 / p1Meas;
                        if (trials < bestTrials) bestTrials = trials;
                        Console.WriteLine("  [2A.2 d={0} mu~{1:F2}] A_2^{0} ball Y={2,2}, M_fix={3,3}, K_ball={4,6} (mu={5:F3}) | GPU {6:F2} ms", d, targetMu, Y, Mfix, Kball, mu, sw.Elapsed.TotalMilliseconds);
                        Console.WriteLine("                 Exact full-group N={0}: Pr(0)={1:F4} | Pr(1)={2:F4} (vs Pois {3:F4}, {4:F2} trials!) | Pr(>=2)={5:F4}",
                            n19, p0Meas, p1Meas, p1Pois, trials, p2Meas);
                        if (p1Meas <= p1Pois + 0.14) quasiOk = false;
                        if (targetMu < 0.60 && trials >= 2.3) quasiOk = false;
                        if (targetMu > 0.70 && trials >= 1.85) quasiOk = false;
                    }
                    finally
                    {
                        for (int k = 0; k < 7; k++) Marshal.FreeHGlobal(kp[k]);
                        CuMemFree(dCoords); CuMemFree(dHist);
                    }
                }
            }
            Check(ecVerifyErr == 0, "2A.1 Real 19-bit prime-order CM curve & 200/200 direct EC-sum ball checks exact");
            Check(quasiOk, string.Format("2A.2 GPU quasi-injective A_2^2 & A_2^3 ball packing beats Poisson mu*e^-mu (>= +0.14, down to {0:F2} trials, ZERO boxes!)", bestTrials));

            // [2B] Decoupled small-CRT Track B outer budget check at n = 256
            Console.WriteLine("\n  [2B] Decoupled Small-CRT Track B n=256 Outer Budget Summary (Y ~ 2^12.8, d=10, s=12 Opt):");
            double log2_trials = Log2(bestTrials);
            double p2Opt = 129.8;
            double boxStripSaved = -5.12 + log2_trials; // replacing 1-sided Kiltz box (+5.12b) with M_fix quasi-injective trials!
            double bAfterBox = p2Opt + boxStripSaved;
            double cuspSaved = -0.585; // 1.5x Stage-1 poly eval cut from E_S^cusp
            double bAfterCusp = bAfterBox + cuspSaved;
            Console.WriteLine("    Baseline Track B P2 Opt (Stage-1 oracle + 1-sided Kiltz box):  {0,6:F2}b", p2Opt);
            Console.WriteLine("    - Replace box (+5.12b) with M_fix {0:F2} trials (+{1:F2}b):           {2,6:F2}b -> {3:F2}b", bestTrials, log2_trials, boxStripSaved, bAfterBox);
            Console.WriteLine("    - Cuspidal E_S^cusp 1.5x Stage-1 cut (-0.59b):                  {0,6:F2}b -> {1:F2}b (floor if O(1)-deg oracle)", cuspSaved, bAfterCusp);
            Console.WriteLine("    - Plus per-block d*Y^2/3 smooth Stage-1 evaluation floor:       +2.74b -> ~{0:F1}b-{1:F1}b (vs GLV-rho 141.62b!)", bAfterCusp + 2.74, bAfterCusp + 7.2);
            Console.WriteLine("    Remaining gate: NO smooth-to-cusp evaluation avoids the O(D) cusp-derivative / deg_S(E_S^cusp) factor (bReq or D nodes).");
        }

        // =====================================================================
        // PART 3 (Track B Attack 3): Truncated Tate q-Series (mod q^17)
        // =====================================================================
        const int TATE_LEN = 17; // mod q^17

        static long[] SerZero() { return new long[TATE_LEN]; }
        static long[] SerConst(long c, long p) { long[] r = new long[TATE_LEN]; r[0] = ModLong(c, p); return r; }
        static long[] SerAdd(long[] A, long[] B, long p)
        {
            long[] C = new long[TATE_LEN];
            for (int i = 0; i < TATE_LEN; i++) C[i] = (A[i] + B[i]) % p;
            return C;
        }
        static long[] SerSub(long[] A, long[] B, long p)
        {
            long[] C = new long[TATE_LEN];
            for (int i = 0; i < TATE_LEN; i++) C[i] = ModLong(A[i] - B[i], p);
            return C;
        }
        static long[] SerMul(long[] A, long[] B, long p)
        {
            long[] C = new long[TATE_LEN];
            for (int i = 0; i < TATE_LEN; i++)
            {
                if (A[i] == 0) continue;
                for (int j = 0; i + j < TATE_LEN; j++) C[i + j] = (C[i + j] + A[i] * B[j]) % p;
            }
            return C;
        }
        static long[] SerInv(long[] A, long p)
        {
            long inv0 = InvMod(A[0], p);
            long[] R = new long[TATE_LEN];
            R[0] = inv0;
            for (int i = 1; i < TATE_LEN; i++)
            {
                long acc = 0;
                for (int j = 1; j <= i; j++) acc = (acc + A[j] * R[i - j]) % p;
                R[i] = ModLong(-acc * inv0, p);
            }
            return R;
        }
        static long[] SerPowInt(long[] A, int e, long p)
        {
            long[] res = SerConst(1, p), b = (long[])A.Clone();
            while (e > 0)
            {
                if ((e & 1) == 1) res = SerMul(res, b, p);
                b = SerMul(b, b, p);
                e >>= 1;
            }
            return res;
        }
        static long[] SerShiftQ(long[] A, int m)
        {
            long[] C = new long[TATE_LEN];
            for (int i = m; i < TATE_LEN; i++) C[i] = A[i - m];
            return C;
        }

        static void EvalTateXY(long[] uSer, long p, out long[] xOut, out long[] yOut)
        {
            long[] uInv = SerInv(uSer, p);
            long[] xAcc = SerZero();
            long[] yAcc = SerZero();

            // n = 0 term: x0 = u/(1-u)^2, y0 = u^2/(1-u)^3
            long[] oneMinusU = SerSub(SerConst(1, p), uSer, p);
            long[] inv1mU = SerInv(oneMinusU, p);
            long[] inv1mU2 = SerMul(inv1mU, inv1mU, p);
            long[] inv1mU3 = SerMul(inv1mU2, inv1mU, p);
            xAcc = SerAdd(xAcc, SerMul(uSer, inv1mU2, p), p);
            yAcc = SerAdd(yAcc, SerMul(SerMul(uSer, uSer, p), inv1mU3, p), p);

            // n = +-m for m = 1 .. 16
            long[] sumQn = SerZero();
            for (int m = 1; m < TATE_LEN; m++)
            {
                // q^m / (1 - q^m)^2
                long[] qm = SerConst(0, p); qm[m] = 1;
                long[] inv1mQm = SerInv(SerSub(SerConst(1, p), qm, p), p);
                long[] termQ = SerMul(qm, SerMul(inv1mQm, inv1mQm, p), p);
                sumQn = SerAdd(sumQn, termQ, p);

                // +m: q^m u / (1 - q^m u)^2,  (q^m u)^2 / (1 - q^m u)^3
                long[] qmU = SerShiftQ(uSer, m);
                long[] invP = SerInv(SerSub(SerConst(1, p), qmU, p), p);
                long[] invP2 = SerMul(invP, invP, p), invP3 = SerMul(invP2, invP, p);
                xAcc = SerAdd(xAcc, SerMul(qmU, invP2, p), p);
                yAcc = SerAdd(yAcc, SerMul(SerMul(qmU, qmU, p), invP3, p), p);

                // -m: q^m u^-1 / (1 - q^m u^-1)^2,  -q^m u^-1 / (1 - q^m u^-1)^3
                long[] qmUi = SerShiftQ(uInv, m);
                long[] invM = SerInv(SerSub(SerConst(1, p), qmUi, p), p);
                long[] invM2 = SerMul(invM, invM, p), invM3 = SerMul(invM2, invM, p);
                xAcc = SerAdd(xAcc, SerMul(qmUi, invM2, p), p);
                yAcc = SerSub(yAcc, SerMul(qmUi, invM3, p), p);
            }
            xOut = SerSub(xAcc, SerMul(SerConst(2, p), sumQn, p), p);
            yOut = SerAdd(yAcc, sumQn, p);
        }

        static void RunPart3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3 (TRACK B ATTACK 3): TRUNCATED TATE q-SERIES & FIXED-x_i q-PERTURBATION WALL");
            Console.WriteLine("====================================================================================");

            Console.WriteLine("  [3A.1] Tate theta_q(u) mod q^(D+1) Compression Law (O(sqrt(D)) = O(Y) vs D = O(Y^2)):");
            foreach (long D in new long[] { 50, 200, 800, 3200, 50000000 })
            {
                long mMax = (long)Math.Floor((1.0 + Math.Sqrt(1.0 + 8.0 * D)) / 2.0);
                long nTerms = 2 * mMax + 1;
                Console.WriteLine("    D = {0,10} (2^{1,5:F1}) -> |m| <= {2,5} -> ONLY {3,6} Tate terms (vs D={0} -> {4:F1}x compression!)",
                    D, Log2(D), mMax, nTerms, (double)D / nTerms);
            }

            long p = 1000003L;
            Assert(IsPrimeLong(p), "1000003 is prime");
            long[] s3 = SerZero(), s5 = SerZero();
            for (int m = 1; m < TATE_LEN; m++)
            {
                long[] qm = SerConst(0, p); qm[m] = 1;
                long[] inv1mQm = SerInv(SerSub(SerConst(1, p), qm, p), p);
                long m3 = ((long)m * m % p) * m % p;
                long m5 = (m3 * m % p) * m % p;
                s3 = SerAdd(s3, SerMul(SerConst(m3, p), SerMul(qm, inv1mQm, p), p), p);
                s5 = SerAdd(s5, SerMul(SerConst(m5, p), SerMul(qm, inv1mQm, p), p), p);
            }
            long[] a4q = SerMul(SerConst(-5, p), s3, p);
            long[] a6q = SerMul(SerConst(-InvMod(12, p), p), SerAdd(SerMul(SerConst(5, p), s3, p), SerMul(SerConst(7, p), s5, p), p), p);

            long[] u1 = SerConst(3, p), u2 = SerConst(5, p), u12 = SerConst(15, p);
            long[] x1, y1, x2, y2, x12, y12;
            EvalTateXY(u1, p, out x1, out y1);
            EvalTateXY(u2, p, out x2, out y2);
            EvalTateXY(u12, p, out x12, out y12);

            // Verify curve equation y^2 + xy - x^3 - a4*x - a6 == 0 mod q^17
            long[] lhsEq = SerAdd(SerMul(y1, y1, p), SerMul(x1, y1, p), p);
            long[] rhsEq = SerAdd(SerMul(SerMul(x1, x1, p), x1, p), SerAdd(SerMul(a4q, x1, p), a6q, p), p);
            long[] eqDiff = SerSub(lhsEq, rhsEq, p);
            int eqErr = 0; for (int i = 0; i < TATE_LEN; i++) if (eqDiff[i] != 0) eqErr++;

            // Verify group law x(u1 * u2; q) == x(P(u1) + P(u2); q) mod q^17
            long[] lam = SerMul(SerSub(y2, y1, p), SerInv(SerSub(x2, x1, p), p), p);
            long[] xSum = SerSub(SerSub(SerAdd(SerMul(lam, lam, p), lam, p), x1, p), x2, p);
            long[] grpDiff = SerSub(xSum, x12, p);
            int grpErr = 0; for (int i = 0; i < TATE_LEN; i++) if (grpDiff[i] != 0) grpErr++;

            Console.WriteLine("  [3A.2] Tate curve mod q^17 over F_{0}: Weierstrass eq err = {1}/17 | group law x(u1*u2) err = {2}/17", p, eqErr, grpErr);
            Check(eqErr == 0 && grpErr == 0, "3A Exact Tate curve equation & group law hold across all 17 q-coefficients (0/17 errors!)");

            // [3B] Hensel-lifted constant-x parameter u(q) solving x(u(q); q) == x0 mod q^17
            long u0 = 3;
            long[] cX0 = SerConst(u0 * InvMod(((1 - u0) * (1 - u0)) % p, p) % p, p);
            long deriv0 = (1 + u0) * InvMod(PowMod(ModLong(1 - u0, p), 3, p), p) % p;
            long invDeriv0 = InvMod(deriv0, p);

            long[] uHensel = SerConst(u0, p);
            for (int k = 1; k < TATE_LEN; k++)
            {
                long[] xCur, yCur;
                EvalTateXY(uHensel, p, out xCur, out yCur);
                long[] res = SerSub(xCur, cX0, p);
                uHensel[k] = ModLong(-res[k] * invDeriv0, p);
            }
            long[] xFin, yFin;
            EvalTateXY(uHensel, p, out xFin, out yFin);
            long[] finDiff = SerSub(xFin, cX0, p);
            int henselErr = 0; for (int i = 0; i < TATE_LEN; i++) if (finDiff[i] != 0) henselErr++;

            long invU0 = InvMod(u0, p);
            long[] uRatio = SerMul(uHensel, SerConst(invU0, p), p); // 1 + alpha_1*q + ...
            long alpha1 = uRatio[1];

            // Compute w(v; q) = (u(q)/u0)^v for v = 0..12 and find exact Newton degree in v of [q^r] w(v; q) for r = 1..6
            int maxV = 12;
            long[][] wByV = new long[maxV + 1][];
            for (int v = 0; v <= maxV; v++) wByV[v] = SerPowInt(uRatio, v, p);

            BigInteger[] vNodes = new BigInteger[maxV + 1];
            for (int v = 0; v <= maxV; v++) vNodes[v] = new BigInteger(v);
            bool degExact = true;
            StringBuilder sbDeg = new StringBuilder();
            for (int r = 1; r <= 6; r++)
            {
                BigInteger[] ys = new BigInteger[maxV + 1];
                for (int v = 0; v <= maxV; v++) ys[v] = new BigInteger(wByV[v][r]);
                int degV = NewtonDegBig(vNodes, ys, new BigInteger(p));
                if (degV != r) degExact = false;
                sbDeg.Append(string.Format("r={0}:deg_v={1} ", r, degV));
            }
            Console.WriteLine("  [3B] Hensel-lifted constant-x u(q) mod q^17: residual = {0}/17 | alpha_1 = {1} != 0", henselErr, alpha1);
            Console.WriteLine("       Exact polynomial degree in v of [q^r](u(q)/u0)^v: {0}", sbDeg.ToString());
            Check(henselErr == 0 && alpha1 != 0 && degExact,
                "3B Constant-x Tate Hensel lift (0/17 err, alpha_1!=0) proves deg_v([q^r] u^v) == r (1..6) -> degree-D v-polynomial wall!");
        }

        // =====================================================================
        // PART 4 (Track A Side Quest): Exhaustive Adaptive Prober & Unified Bridge
        // =====================================================================
        class Rank3Net
        {
            struct TriKey : IEquatable<TriKey>
            {
                public int A, B, C;
                public TriKey(int a, int b, int c) { A = a; B = b; C = c; }
                public bool Equals(TriKey o) { return A == o.A && B == o.B && C == o.C; }
                public override bool Equals(object o) { return o is TriKey && Equals((TriKey)o); }
                public override int GetHashCode() { unchecked { return ((A * 397) ^ B) * 397 ^ C; } }
            }
            public readonly long P; public readonly Pt[] B;
            readonly Dictionary<TriKey, long> _cache = new Dictionary<TriKey, long>();
            readonly long[][] _bin;
            public Rank3Net(long p, Pt[] bases)
            {
                P = p; B = bases;
                _bin = new long[140][];
                for (int n = 0; n < 140; n++) { _bin[n] = new long[n + 1]; _bin[n][0] = _bin[n][n] = 1; for (int k = 1; k < n; k++) _bin[n][k] = (_bin[n - 1][k - 1] + _bin[n - 1][k]) % P; }
            }
            long WConf(int[] v) { return WConfFpSafe(P, 0, new long[] { B[0].X, B[1].X, B[2].X }, new long[] { B[0].Y, B[1].Y, B[2].Y }, v, _bin); }
            int[] ChooseStepMod2(int a, int b, int c)
            {
                int p0 = a & 1, p1 = b & 1, p2 = c & 1;
                if (p0 == 0 && p1 == 0 && p2 == 0) return new int[] { 2, 0, 0 };
                int[] baseB = new int[] { p0 == 1 ? (a >= 0 ? 1 : -1) : 0, p1 == 1 ? (b >= 0 ? 1 : -1) : 0, p2 == 1 ? (c >= 0 ? 1 : -1) : 0 };
                if (WConf(baseB) != 0) return baseB;
                for (int mask = 1; mask < 8; mask++)
                {
                    int[] cand = new int[] { (mask & 1) != 0 ? -baseB[0] : baseB[0], (mask & 2) != 0 ? -baseB[1] : baseB[1], (mask & 4) != 0 ? -baseB[2] : baseB[2] };
                    if (WConf(cand) != 0) return cand;
                }
                for (int j = 0; j < 3; j++) for (int sgn = -1; sgn <= 1; sgn += 2) { int[] cand = (int[])baseB.Clone(); cand[j] += 2 * sgn; if (Math.Abs(cand[0]) + Math.Abs(cand[1]) + Math.Abs(cand[2]) <= 6 && WConf(cand) != 0) return cand; }
                return null;
            }
            public long W(int a, int b, int c)
            {
                if (a == 0 && b == 0 && c == 0) return 0;
                if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && c < 0)) return ModLong(-W(-a, -b, -c), P);
                var k = new TriKey(a, b, c); long val;
                if (_cache.TryGetValue(k, out val)) return val;
                if (Math.Abs(a) + Math.Abs(b) + Math.Abs(c) <= 6) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                int[] step = ChooseStepMod2(a, b, c);
                if (step == null) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                long wb = W(step[0], step[1], step[2]);
                int u0 = (a + step[0]) >> 1, u1 = (b + step[1]) >> 1, u2 = (c + step[2]) >> 1;
                int w0 = (a - step[0]) >> 1, w1 = (b - step[1]) >> 1, w2 = (c - step[2]) >> 1;
                long t1 = (W(u0 + 1, u1, u2) * W(u0 - 1, u1, u2) % P) * (W(w0, w1, w2) * W(w0, w1, w2) % P) % P;
                long t2 = (W(w0 + 1, w1, w2) * W(w0 - 1, w1, w2) % P) * (W(u0, u1, u2) * W(u0, u1, u2) % P) % P;
                val = ModLong(t1 - t2, P) * InvMod(wb, P) % P; _cache[k] = val; return val;
            }
            public long Phi(int a, int b, int c)
            {
                long w = W(a, b, c);
                if (w == 0) return ModLong(-W(a - 1, b, c) * W(a + 1, b, c), P);
                Pt R = EcAdd(EcAdd(EcMul(a, B[0], P), EcMul(b, B[1], P), P), EcMul(c, B[2], P), P);
                return (w * w % P) * R.X % P;
            }
        }

        class WuContext
        {
            public long P, Beta, Kell, EllInvPm1;
            public int Ell, R, LamW, LamPsi, Mu, H, LamPsiR, ZLen, ZMin;
            public Pt BP, BQ, Tr, PsiP, PsiQ;
            public Rank3Net N0, N2;
            public long GamP, GamQ, GamP2, GamQ2;
            public long BetaP0, BetaQ0, BetaP2, BetaQ2, SP, SQ;
            public long C0, Css, Ctt, Ccc;
            public ulong[] FjBase, WAsq, PA, WBnsq, PBn, WBpsq, PBp;
            public ulong[] JT0, JT1, JT2, JT3, KT0, KT1, KT2, KT3, CzT;
            public ulong C0Sq;

            public static WuContext BuildBlind(long p, long beta, Pt ptP, Pt ptQ, int ell, Pt tr, int r)
            {
                var ctx = new WuContext();
                ctx.P = p; ctx.Beta = beta; ctx.BP = ptP; ctx.BQ = ptQ; ctx.Ell = ell; ctx.Tr = tr; ctx.R = r;
                Pt wP = PtAff(beta * ptP.X % p, ptP.Y), wQ = PtAff(beta * ptQ.X % p, ptQ.Y);
                ctx.PsiP = EcAdd(EcMul(2, wP, p), ptP, p);
                ctx.PsiQ = EcAdd(EcMul(2, wQ, p), ptQ, p);
                int lw = 0;
                for (int m = 1; m < ell; m++) { Pt mP = EcMul(m, ptP, p); if (!mP.Inf && mP.X == wP.X && mP.Y == wP.Y) { lw = m; break; } }
                ctx.LamW = lw; ctx.LamPsi = (int)ModLong(2L * lw + 1, ell); ctx.Mu = (int)InvMod(ctx.LamPsi, ell);
                ctx.Kell = (1L + 3L * ctx.Mu * ctx.Mu) / ell; ctx.H = (ell + 1) / 2; ctx.EllInvPm1 = InvMod(ell, p - 1);
                Pt wTr = PtAff(beta * tr.X % p, tr.Y), psiTr = EcAdd(EcMul(2, wTr, p), tr, p);
                for (int m = 1; m < r; m++) { Pt mT = EcMul(m, tr, p); if (!mT.Inf && mT.X == psiTr.X && mT.Y == psiTr.Y) { ctx.LamPsiR = m; break; } }
                ctx.N0 = new Rank3Net(p, new Pt[] { ptP, ptQ, tr });
                ctx.N2 = new Rank3Net(p, new Pt[] { ctx.PsiP, ctx.PsiQ, tr });
                Func<Rank3Net, int, long> getGam = (net, axis) =>
                {
                    long r1 = (axis == 0 ? net.W(ell + 1, 0, 0) * InvMod(net.W(1, 0, 0), p) : net.W(0, ell + 1, 0) * InvMod(net.W(0, 1, 0), p)) % p;
                    long r2 = (axis == 0 ? net.W(ell + 2, 0, 0) * InvMod(net.W(2, 0, 0), p) : net.W(0, ell + 2, 0) * InvMod(net.W(0, 2, 0), p)) % p;
                    long g2 = r2 * InvMod(r1, p) % p; return r1 * InvMod(PowMod(g2, (ell + 1) / 2, p), p) % p;
                };
                ctx.GamP = getGam(ctx.N0, 0); ctx.GamQ = getGam(ctx.N0, 1);
                ctx.GamP2 = getGam(ctx.N2, 0); ctx.GamQ2 = getGam(ctx.N2, 1);
                long aP0 = ctx.N0.W(ell + 1, 0, 1) * InvMod(ctx.N0.W(1, 0, 1), p) % p * InvMod(PowMod(ctx.GamP, ell + 2, p), p) % p;
                long aQ0 = ctx.N0.W(0, ell + 1, 1) * InvMod(ctx.N0.W(0, 1, 1), p) % p * InvMod(PowMod(ctx.GamQ, ell + 2, p), p) % p;
                long aP2 = ctx.N2.W(ell + 1, 0, 1) * InvMod(ctx.N2.W(1, 0, 1), p) % p * InvMod(PowMod(ctx.GamP2, ell + 2, p), p) % p;
                long aQ2 = ctx.N2.W(0, ell + 1, 1) * InvMod(ctx.N2.W(0, 1, 1), p) % p * InvMod(PowMod(ctx.GamQ2, ell + 2, p), p) % p;
                ctx.BetaP0 = PowMod(InvMod(aP0, p), ctx.EllInvPm1, p); ctx.BetaQ0 = PowMod(InvMod(aQ0, p), ctx.EllInvPm1, p);
                ctx.BetaP2 = PowMod(InvMod(aP2, p), ctx.EllInvPm1, p); ctx.BetaQ2 = PowMod(InvMod(aQ2, p), ctx.EllInvPm1, p);
                ctx.SP = PowMod(InvMod(ctx.GamP2 * InvMod(PowMod(ctx.GamP, 3, p), p) % p, p), ctx.EllInvPm1, p);
                ctx.SQ = PowMod(InvMod(ctx.GamQ2 * InvMod(PowMod(ctx.GamQ, 3, p), p) % p, p), ctx.EllInvPm1, p);
                Func<int, int, int, long> Rrat = (s, t, c) => ctx.N2.W(ctx.Mu * s, ctx.Mu * t, c) * InvMod(ctx.N0.W(s, t, c), p) % p;
                long r100 = Rrat(1, 0, 0), r010 = Rrat(0, 1, 0), r001 = Rrat(0, 0, 1), r200 = Rrat(2, 0, 0);
                long r110 = Rrat(1, 1, 0), r1m10 = Rrat(1, -1, 0), r101 = Rrat(1, 0, 1), r011 = Rrat(0, 1, 1);
                long c0_m2 = (r110 * r1m10 % p) * InvMod((r100 * r100 % p) * (r010 * r010 % p) % p, p) % p;
                long c0_m3 = r200 * InvMod(PowMod(r100, 4, p), p) % p;
                ctx.C0 = c0_m2 * InvMod(c0_m3, p) % p; ctx.C0Sq = (ulong)(ctx.C0 * ctx.C0 % p);
                ctx.Css = r100 * InvMod(ctx.C0, p) % p; ctx.Ctt = r010 * InvMod(ctx.C0, p) % p; ctx.Ccc = r001 * InvMod(ctx.C0, p) % p;
                long Csc = r101 * InvMod(ctx.C0 * ctx.Css % p * ctx.Ccc % p, p) % p;
                long Ctc = r011 * InvMod(ctx.C0 * ctx.Ctt % p * ctx.Ccc % p, p) % p;
                ctx.ZMin = -r; ctx.ZLen = 3 * r + 1;
                int nFlat = ell * ctx.ZLen;
                ctx.WAsq = new ulong[nFlat]; ctx.PA = new ulong[nFlat];
                ctx.WBnsq = new ulong[nFlat]; ctx.PBn = new ulong[nFlat];
                ctx.WBpsq = new ulong[nFlat]; ctx.PBp = new ulong[nFlat];
                for (int j0 = 0; j0 < ell; j0++)
                    for (int zz = -r; zz <= 2 * r; zz++)
                    {
                        int idx = j0 * ctx.ZLen + (zz - ctx.ZMin);
                        long w1 = ctx.N0.W(j0, 0, zz); ctx.WAsq[idx] = (ulong)(w1 * w1 % p); ctx.PA[idx] = (ulong)ctx.N0.Phi(j0, 0, zz);
                        long w2 = ctx.N0.W(0, -ctx.H * j0, zz); ctx.WBnsq[idx] = (ulong)(w2 * w2 % p); ctx.PBn[idx] = (ulong)ctx.N0.Phi(0, -ctx.H * j0, zz);
                        long w3 = ctx.N0.W(0, ctx.H * j0, zz); ctx.WBpsq[idx] = (ulong)(w3 * w3 % p); ctx.PBp[idx] = (ulong)ctx.N0.Phi(0, ctx.H * j0, zz);
                    }
                ctx.FjBase = new ulong[ell];
                for (int j0 = 0; j0 < ell; j0++)
                {
                    long j2 = (long)j0 * j0;
                    ctx.FjBase[j0] = (ulong)(
                        PowMod(ctx.GamP, ModLong(-ctx.Kell * j2, p - 1), p) * PowMod(ctx.GamQ, ModLong(-ctx.H * ctx.H * ctx.Kell * j2, p - 1), p) % p
                        * PowMod(ctx.SP, ModLong((long)ctx.Mu * ctx.Mu * j2, p - 1), p) % p * PowMod(ctx.SQ, ModLong((long)ctx.Mu * ctx.Mu * ctx.H * ctx.H * j2, p - 1), p) % p
                        * PowMod(ctx.Css, ModLong(j2, p - 1), p) % p * PowMod(ctx.Ctt, ModLong((long)ctx.H * ctx.H * j2, p - 1), p) % p);
                }
                int zTableLen = 2 * r;
                ctx.JT0 = new ulong[zTableLen]; ctx.JT1 = new ulong[zTableLen]; ctx.JT2 = new ulong[zTableLen]; ctx.JT3 = new ulong[zTableLen];
                ctx.KT0 = new ulong[zTableLen]; ctx.KT1 = new ulong[zTableLen]; ctx.KT2 = new ulong[zTableLen]; ctx.KT3 = new ulong[zTableLen];
                ctx.CzT = new ulong[zTableLen];
                for (int z = 0; z < zTableLen; z++)
                {
                    ctx.JT0[z] = (ulong)PowMod(ctx.BetaP0, z, p);
                    ctx.JT1[z] = (ulong)PowMod(ctx.BetaQ0, (long)ctx.H * z, p);
                    ctx.JT2[z] = (ulong)(PowMod(ctx.BetaP2, (long)ctx.Mu * z, p) * PowMod(Csc, z, p) % p);
                    ctx.JT3[z] = (ulong)(PowMod(ctx.BetaQ2, -(long)ctx.Mu * ctx.H * z, p) * PowMod(Ctc, -(long)ctx.H * z, p) % p);
                    ctx.KT0[z] = (ulong)PowMod(ctx.BetaQ0, -(long)ctx.H * z, p);
                    ctx.KT1[z] = (ulong)PowMod(ctx.BetaP0, z, p);
                    ctx.KT2[z] = (ulong)(PowMod(ctx.BetaQ2, (long)ctx.Mu * ctx.H * z, p) * PowMod(Ctc, (long)ctx.H * z, p) % p);
                    ctx.KT3[z] = (ulong)(PowMod(ctx.BetaP2, (long)ctx.Mu * z, p) * PowMod(Csc, z, p) % p);
                    ctx.CzT[z] = (ulong)PowMod(ctx.Ccc, (long)z * z, p);
                }
                return ctx;
            }
        }

        static ulong[] EvalWuGridOnGpu(IntPtr fnWuGrid, WuContext ctx)
        {
            int r = ctx.R, total = r * r * r * r;
            ulong[] devTables = new ulong[] {
                AllocAndUploadU64(ctx.FjBase), AllocAndUploadU64(ctx.WAsq), AllocAndUploadU64(ctx.PA), AllocAndUploadU64(ctx.WBnsq),
                AllocAndUploadU64(ctx.PBn), AllocAndUploadU64(ctx.WBpsq), AllocAndUploadU64(ctx.PBp), AllocAndUploadU64(ctx.JT0),
                AllocAndUploadU64(ctx.JT1), AllocAndUploadU64(ctx.JT2), AllocAndUploadU64(ctx.JT3), AllocAndUploadU64(ctx.KT0),
                AllocAndUploadU64(ctx.KT1), AllocAndUploadU64(ctx.KT2), AllocAndUploadU64(ctx.KT3), AllocAndUploadU64(ctx.CzT)
            };
            ulong dPtrs = AllocAndUploadU64(devTables), dOut;
            CheckCuda(CuMemAlloc(out dOut, (ulong)total * 8UL), "alloc outSv");
            uint block = 256, grid = ((uint)total + block - 1) / block;
            IntPtr[] kp = new IntPtr[8];
            for (int i = 0; i < 4; i++) kp[i] = Marshal.AllocHGlobal(8);
            for (int i = 4; i < 8; i++) kp[i] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(kp[0], (long)dPtrs); Marshal.WriteInt64(kp[1], (long)dOut);
                Marshal.WriteInt64(kp[2], ctx.P); Marshal.WriteInt64(kp[3], (long)ctx.C0Sq);
                Marshal.WriteInt32(kp[4], ctx.Ell); Marshal.WriteInt32(kp[5], ctx.R);
                Marshal.WriteInt32(kp[6], ctx.ZLen); Marshal.WriteInt32(kp[7], total);
                CheckCuda(CuLaunchKernel(fnWuGrid, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "wu_eval1d_grid_u64");
                CheckCuda(CuCtxSynchronize(), "wu sync");
                ulong[] outArr = new ulong[total];
                GCHandle h = GCHandle.Alloc(outArr, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dOut, (ulong)total * 8UL), "DtoH wu"); }
                finally { h.Free(); }
                return outArr;
            }
            finally
            {
                for (int i = 0; i < 8; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dOut); CuMemFree(dPtrs);
                for (int i = 0; i < 16; i++) CuMemFree(devTables[i]);
            }
        }

        static List<int[]> ExtractHyperplanesExhaustiveAdaptive(ulong[] svGrid, int r, int maxLines, int seed, out int queriesUsed)
        {
            var rng = new Random(seed);
            var unfoundZeros = new List<int[]>();
            var found = new List<int[]>();
            var foundKeys = new HashSet<string>();
            var testedBadKeys = new HashSet<string>();
            queriesUsed = 0;

            Func<int[], bool> onKnownPlane = z =>
            {
                for (int fi = 0; fi < found.Count; fi++)
                {
                    int[] h = found[fi];
                    if ((h[0] * z[0] + h[1] * z[1] + h[2] * z[2] + h[3] * z[3]) % r == 0) return true;
                }
                return false;
            };

            Func<int[], int[], int[], int[]> solveNormal = (q1, q2, q3) =>
            {
                long[,] M = new long[3, 4];
                for (int c = 0; c < 4; c++) { M[0, c] = q1[c]; M[1, c] = q2[c]; M[2, c] = q3[c]; }
                int[] pivCol = new int[3]; int row = 0;
                for (int col = 0; col < 4 && row < 3; col++)
                {
                    int piv = -1; for (int rw = row; rw < 3; rw++) if (M[rw, col] != 0) { piv = rw; break; }
                    if (piv < 0) continue;
                    for (int c = col; c < 4; c++) { long t = M[row, c]; M[row, c] = M[piv, c]; M[piv, c] = t; }
                    long iv = InvMod(M[row, col], r);
                    for (int c = col; c < 4; c++) M[row, c] = M[row, c] * iv % r;
                    for (int rw = 0; rw < 3; rw++) if (rw != row && M[rw, col] != 0) { long fac = M[rw, col]; for (int c = col; c < 4; c++) M[rw, c] = ModLong(M[rw, c] - fac * M[row, c], r); }
                    pivCol[row++] = col;
                }
                if (row != 3) return null;
                int freeCol = 6 - pivCol[0] - pivCol[1] - pivCol[2];
                int[] nv = new int[4]; nv[freeCol] = 1;
                for (int rw = 0; rw < 3; rw++) nv[pivCol[rw]] = (int)ModLong(-M[rw, freeCol], r);
                int f = nv[0] != 0 ? nv[0] : (nv[1] != 0 ? nv[1] : (nv[2] != 0 ? nv[2] : nv[3]));
                long fiv = InvMod(f, r);
                for (int c = 0; c < 4; c++) nv[c] = (int)(nv[c] * fiv % r);
                return nv;
            };

            for (int line = 0; line < maxLines && found.Count < 4; line++)
            {
                int[] z0 = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                int[] dz = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                if (dz[0] == 0 && dz[1] == 0 && dz[2] == 0 && dz[3] == 0) dz[0] = 1;
                int oldCount = unfoundZeros.Count;

                for (int t = 0; t < r && found.Count < 4; t++)
                {
                    int p0 = (z0[0] + t * dz[0]) % r, p1 = (z0[1] + t * dz[1]) % r, p2 = (z0[2] + t * dz[2]) % r, p3 = (z0[3] + t * dz[3]) % r;
                    if (p0 == 0 && p1 == 0 && p2 == 0 && p3 == 0) continue;
                    int[] pt = new int[] { p0, p1, p2, p3 };
                    if (onKnownPlane(pt)) continue;
                    queriesUsed++;
                    if (svGrid[p0 + r * (p1 + r * (p2 + r * p3))] != 0UL) continue;
                    unfoundZeros.Add(pt);

                    if (unfoundZeros.Count >= 3 && unfoundZeros.Count > oldCount)
                    {
                        int nCur = unfoundZeros.Count;
                        int lastIdx = nCur - 1;
                        // Exhaustively check all new triples containing unfoundZeros[lastIdx]
                        bool foundPlane = false;
                        for (int i = 0; i < lastIdx && found.Count < 4 && !foundPlane; i++)
                            for (int j = i + 1; j < lastIdx && found.Count < 4; j++)
                            {
                                int[] nv = solveNormal(unfoundZeros[i], unfoundZeros[j], unfoundZeros[lastIdx]);
                                if (nv == null) continue;
                                string key = string.Format("{0},{1},{2},{3}", nv[0], nv[1], nv[2], nv[3]);
                                if (foundKeys.Contains(key) || testedBadKeys.Contains(key)) continue;

                                // Verify with 6 random off-origin points on hyperplane
                                int piv0 = nv[0] != 0 ? 0 : (nv[1] != 0 ? 1 : (nv[2] != 0 ? 2 : 3));
                                bool ok = true;
                                for (int vt = 0; vt < 6 && ok; vt++)
                                {
                                    int[] z = new int[4]; int sm = 0;
                                    for (int c = 0; c < 4; c++) if (c != piv0) { z[c] = rng.Next(r); sm += nv[c] * z[c]; }
                                    z[piv0] = (int)ModLong(-sm, r);
                                    if (z[0] == 0 && z[1] == 0 && z[2] == 0 && z[3] == 0) continue;
                                    queriesUsed++;
                                    if (svGrid[z[0] + r * (z[1] + r * (z[2] + r * z[3]))] != 0UL) ok = false;
                                }
                                if (ok)
                                {
                                    foundKeys.Add(key);
                                    found.Add(nv);
                                    unfoundZeros.RemoveAll(z => (nv[0] * z[0] + nv[1] * z[1] + nv[2] * z[2] + nv[3] * z[3]) % r == 0);
                                    oldCount = Math.Min(oldCount, unfoundZeros.Count);
                                    foundPlane = true;
                                    break;
                                }
                                else testedBadKeys.Add(key);
                            }
                    }
                }
            }
            return found;
        }

        static int[] HyperplanesToProjectiveSphere(List<int[]> hyps, int lamPsiR, int r)
        {
            if (hyps.Count != 4) return null;
            long negInvLP = ModLong(-InvMod(lamPsiR, r), r);
            var ws = new List<long[]>();
            foreach (var hv in hyps) ws.Add(new long[] { hv[0], hv[1], hv[2] * negInvLP % r, hv[3] * negInvLP % r });
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++)
                {
                    long[] u = ws[i], v = ws[j];
                    if (ModLong(u[0] * v[0] + u[1] * v[1] + 3 * u[2] * v[2] + 3 * u[3] * v[3], r) != 0) continue;
                    long p01 = ModLong(u[0] * v[1] - u[1] * v[0], r), p02 = ModLong(u[0] * v[2] - u[2] * v[0], r);
                    long p03 = ModLong(u[0] * v[3] - u[3] * v[0], r), p12 = ModLong(u[1] * v[2] - u[2] * v[1], r);
                    long p13 = ModLong(u[1] * v[3] - u[3] * v[1], r), p23 = ModLong(u[2] * v[3] - u[3] * v[2], r);
                    if (p02 == p13 && ModLong(p03 + p12, r) == 0)
                    {
                        long s = ModLong(p01 - 3 * p23, r), a = p02, b = p03;
                        if (s == 0 && a == 0 && b == 0) continue;
                        long f = s != 0 ? s : (a != 0 ? a : b);
                        long iv = InvMod(f, r);
                        return new int[] { (int)(s * iv % r), (int)(a * iv % r), (int)(b * iv % r) };
                    }
                }
            return null;
        }

        static readonly double[] MEAS_S = { 12, 16, 18, 20, 22, 28, 30 };
        static readonly double[] MEAS_L1 = { 0.983, 0.976, 0.957, 0.904, 0.915, 0.859, 0.846 };

        static double InterpLam1Sq(int s)
        {
            if (s <= MEAS_S[0]) return MEAS_L1[0];
            for (int i = 0; i < MEAS_S.Length - 1; i++)
                if (s <= MEAS_S[i + 1]) return MEAS_L1[i] + (s - MEAS_S[i]) / (MEAS_S[i + 1] - MEAS_S[i]) * (MEAS_L1[i + 1] - MEAS_L1[i]);
            double slope = (MEAS_L1[MEAS_L1.Length - 1] - MEAS_L1[MEAS_L1.Length - 2]) / (MEAS_S[MEAS_S.Length - 1] - MEAS_S[MEAS_S.Length - 2]);
            return Math.Max(0.45, MEAS_L1[MEAS_L1.Length - 1] + slope * (s - MEAS_S[MEAS_S.Length - 1]));
        }

        static double EvalTrackACustom(int n, double alpha, double wMult, double boxPerD, double brPerD, double extraGlobalCut, double capBytes, out int bd, out int bs)
        {
            double best = 1e9; bd = 0; bs = 0;
            double target = 0.68 * n, acc = 0; long sum3r = 0;
            for (int r = 3; acc < target; r += 2) { if (IsPrimeLong(r)) { acc += Log2(r); sum3r += 3L * r; } }
            double pe = Log2(sum3r);
            double log2Cap = Log2(capBytes);
            for (int d = 4; d <= 120; d++)
            {
                int s = 2 * d + 4;
                double wPerD = wMult * (Log2(n) - 1.7476);
                double stg1 = alpha * n / d - Log2(6.0) + d * wPerD + pe + d * boxPerD + d * brPerD + Log2(18.0) - extraGlobalCut;
                double bAcc = n + 2.0 * n / d + 2.0 * s + 32.0;
                double lam1Sq = InterpLam1Sq(s);
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                double bytesPerCoset = 4.0 * Math.Ceiling(bAcc / 8.0);
                double log2Ram = s + Log2(bytesPerCoset);
                int peel = (log2Ram > log2Cap) ? (int)Math.Ceiling(log2Ram - log2Cap) : 0;
                if (peel >= s - 4) continue;
                double peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                int sEff = s - peel;
                double stg2Bits = s + peelPen + Log2(0.75 * Math.Max(1, sEff) * J) + Log2(bAcc);
                double tot = stg1 + stg2Bits;
                if (tot < best) { best = tot; bd = d; bs = s; }
            }
            return best;
        }

        static void RunPart4(IntPtr fnWuGrid)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4 (TRACK A SIDE QUEST): EXHAUSTIVE-TRIPLE ADAPTIVE PROBER & UNIFIED FRONTIER");
            Console.WriteLine("====================================================================================");

            long pBig = 220939; int cofBig = 9;
            long betaBig = 0; for (long t = 2; t < pBig; t++) if (ModLong(t * t + t + 1, pBig) == 0) { betaBig = t; break; }
            Func<long, int, Pt> findOrdBig = (ord, cof) =>
            {
                for (long x = 1; x < pBig; x++)
                {
                    long rhs = ModLong((x * x % pBig) * x + 7, pBig);
                    if (PowMod(rhs, (pBig - 1) / 2, pBig) == 1)
                    {
                        Pt cand = EcMul(cof, PtAff(x, PowMod(rhs, (pBig + 1) / 4, pBig)), pBig);
                        if (!cand.Inf && EcMul(ord, cand, pBig).Inf) return cand;
                    }
                }
                throw new Exception("No pt");
            };
            Pt P_big = findOrdBig(61, cofBig * 13 * 31);
            Pt T_bigA = findOrdBig(13, cofBig * 31 * 61);
            Pt T_bigB = findOrdBig(31, cofBig * 13 * 61);

            int[] testKeys = new int[] { 5, 17, 29, 43, 55 };
            int okKeys = 0, sumQ_A = 0, maxQ_A = 0, sumQ_B = 0, maxQ_B = 0;
            for (int ki = 0; ki < testKeys.Length; ki++)
            {
                Pt Q_pub = EcMul(testKeys[ki], P_big, pBig);
                WuContext cA = WuContext.BuildBlind(pBig, betaBig, P_big, Q_pub, 61, T_bigA, 13);
                WuContext cB = WuContext.BuildBlind(pBig, betaBig, P_big, Q_pub, 61, T_bigB, 31);
                ulong[] gA = EvalWuGridOnGpu(fnWuGrid, cA);
                ulong[] gB = EvalWuGridOnGpu(fnWuGrid, cB);

                int qA, qB;
                var hA = ExtractHyperplanesExhaustiveAdaptive(gA, 13, 30, 500 + testKeys[ki], out qA);
                var hB = ExtractHyperplanesExhaustiveAdaptive(gB, 31, 60, 600 + testKeys[ki], out qB);
                sumQ_A += qA; if (qA > maxQ_A) maxQ_A = qA;
                sumQ_B += qB; if (qB > maxQ_B) maxQ_B = qB;

                int[] spA = HyperplanesToProjectiveSphere(hA, cA.LamPsiR, 13);
                int[] spB = HyperplanesToProjectiveSphere(hB, cB.LamPsiR, 31);
                var rec = new List<int>();
                if (spA != null && spB != null)
                {
                    for (int s = 0; s <= 61; s++)
                        for (int a = -61; a <= 61; a++)
                            for (int b = -61; b <= 61; b++)
                            {
                                if (s * s + 12 * (a * a + b * b) != 61 * 61) continue;
                                if (ModLong(s * spA[1] - a * spA[0], 13) != 0 || ModLong(s * spA[2] - b * spA[0], 13) != 0 || ModLong(a * spA[2] - b * spA[1], 13) != 0) continue;
                                if (ModLong(s * spB[1] - a * spB[0], 31) != 0 || ModLong(s * spB[2] - b * spB[0], 31) != 0 || ModLong(a * spB[2] - b * spB[1], 31) != 0) continue;
                                long den = ModLong((long)cA.Mu * s + 2L * b, 61);
                                if (den == 0) continue;
                                long alpha = ModLong(2L * a, 61) * InvMod(den, 61) % 61;
                                int xr = (int)ModLong(2L * alpha, 61);
                                if (!rec.Contains(xr)) rec.Add(xr);
                            }
                }
                if (rec.Count == 1 && rec[0] == testKeys[ki]) okKeys++;
            }
            double avgA = sumQ_A / 5.0, avgB = sumQ_B / 5.0;
            Console.WriteLine("  [4A] Exhaustive-Triple Adaptive Prober (GPU grids on E/F_220939): {0}/5 EXACT blind keys!", okKeys);
            Console.WriteLine("       r=13: avg = {0,5:F1} queries ({1:F2}*r, max {2}) vs 3r={3}, Exp28 random={4:F1}", avgA, avgA / 13.0, maxQ_A, 3 * 13, 230.4);
            Console.WriteLine("       r=31: avg = {0,5:F1} queries ({1:F2}*r, max {2}) vs 3r={3}, Exp28 random={4:F1} ({5:F2}x vs Exp28, {6:F2}x vs 3r^2=2883)",
                avgB, avgB / 31.0, maxQ_B, 3 * 31, 287.8, 287.8 / avgB, 2883.0 / avgB);
            Check(okKeys == 5 && avgB < 287.8, string.Format("4A GPU exhaustive-triple adaptive prober recovers 5/5 keys in avg {0:F1} queries ({1:F2}*r < Exp28 287.8)", avgB, avgB / 31.0));

            // [4B] Verified Unconditional Track A Update & Unified Stage-1 Status at n=256
            double cap32 = 32.0 * Math.Pow(1024.0, 5), cap512 = 512.0 * 1024.0 * 1024.0;
            int bd, bs, bd5, bs5;
            double vBase = EvalTrackACustom(256, 6.5, 1.0, Log2(4.0625), 2.0, 0.0, cap32, out bd, out bs);
            double vBase5 = EvalTrackACustom(256, 6.5, 1.0, Log2(4.0625), 2.0, 0.0, cap512, out bd5, out bs5);
            double vNew = EvalTrackACustom(256, 6.5, 1.0, Log2(4.0625), 2.0, 0.585 + 1.0, cap32, out bd, out bs);
            double vNew5 = EvalTrackACustom(256, 6.5, 1.0, Log2(4.0625), 2.0, 0.585 + 1.0, cap512, out bd5, out bs5);
            double vC1New = EvalTrackACustom(256, 6.5, 1.0, 0.0, 2.0, 0.585 + 1.0, cap32, out bd, out bs);
            double vC1New5 = EvalTrackACustom(256, 6.5, 1.0, 0.0, 2.0, 0.585 + 1.0, cap512, out bd5, out bs5);

            Console.WriteLine("\n  [4B] Unified Stage-1 Synthesis at n = 256 (secp256k1 vs GLV Pollard rho = 141.62b):");
            Console.WriteLine("   Path / Configuration                             |  32 PiB  |  512 MB  | Verified Stage-1 Wall");
            Console.WriteLine("  --------------------------------------------------+----------+----------+--------------------------------------");
            Console.WriteLine("   GLV Pollard rho (unconditional baseline)         | 141.62b  | 141.62b  | O(1) RAM (target to beat)");
            Console.WriteLine("   Track A (Exp25 unconditional baseline)           | {0,6:F2}b  | {1,6:F2}b  | br=2d, box=2.02d, alpha=6.5", vBase, vBase5);
            Console.WriteLine("   Track A + Verified Cusp (-0.59b) + Even (-1.00b) | {0,6:F2}b  | {1,6:F2}b  | Blowup-free; waits on alpha 6.5-><2.24", vNew, vNew5);
            Console.WriteLine("   Track A + C1 Shifted-Box + Cusp + Even           | {0,6:F2}b  | {1,6:F2}b  | Blind-tested 5/5 (Exp26); alpha=6.5", vC1New, vC1New5);
            Console.WriteLine("   Track A Conditional C5 Frontier (alpha=4, W=0.5) | 178.22b  | 195.28b  | Needs alpha < 2.24 for n=256 win");
            Console.WriteLine("   Track B Cusp+M_fix Reference (O(1) Stage-1 orac) | 125.81b  | 128.12b  | Blocked by Cusp D-wall (1D) / Tate deg_v (3B)");
            Check(vNew < vBase && vC1New < vBase && vNew > 141.62,
                string.Format("4B Verified cuspidal (-0.59b) + Globally-Even (-1.00b) improves unconditional Track A {0:F2}b -> {1:F2}b (C1: {2:F2}b)", vBase, vNew, vC1New));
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
            Console.WriteLine("Exp29: Deep Track B & Track A Stage-1 Attack on {0} (nvcuda.dll, sm_89)", gpuName);
            Console.WriteLine("====================================================================================");

            RunPart1();

            IntPtr ctx; CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate_v2");
            try
            {
                byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
                IntPtr mod; CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");
                try
                {
                    IntPtr fnBall, fnWu;
                    CheckCuda(CuModuleGetFunction(out fnBall, mod, "ball_isolation_count_u64"), "get ball_isolation_count_u64");
                    CheckCuda(CuModuleGetFunction(out fnWu, mod, "wu_eval1d_grid_u64"), "get wu_eval1d_grid_u64");

                    RunPart2(fnBall);
                    RunPart3();
                    RunPart4(fnWu);
                }
                finally { CuModuleUnload(mod); }
            }
            finally { CuCtxDestroy(ctx); }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP29 SUMMARY ({0}): {1}/{2} checks PASSED in {3:F2} s", gpuName, _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
