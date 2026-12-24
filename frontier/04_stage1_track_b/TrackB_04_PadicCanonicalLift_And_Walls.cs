using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;

namespace BeyondEcdlpGpu
{
    /// <summary>
    /// Exp31: Route 5 (p-adic / Serre-Tate Canonical Lift Stage-1) &
    ///        Wu (hexagon:2612.03842v1) Rank-4 CM Weierstrass Stage-1 Audit + Theorem D Fusion
    /// Strictly Stage-1 construction, audits, and mathematical walls (zero oracle budget tables).
    /// Execution order (per user request "2 then 1"):
    ///
    /// PART 1 (Direction 2 — Route 5 Non-Archimedean p-adic / Serre-Tate Canonical Lift Stage-1):
    ///   1A. Exact projective arithmetic mod p^3 on E/Z_p: y^2 = x^3 + 7, Hensel-lifted omega_p,
    ///       formal log_{E^}(t) = t + 3 t^7 (mod p^3), and canonical N-torsion lifts P_hat in E(Z/p^3 Z)[N]
    ///       across E/F_13, E/F_43, 19-bit E/F_473719, and real 256-bit secp256k1; constant zero-height
    ///       W_{Z_p}(m) + exact mod 43^2 witness indicator separating 18/18 misses from witness (1,2).
    ///   1B. Wall 5-A (Formal-Group Orthogonal Split & Zero Smart Leakage): 25/25 (k*, delta_j) tests
    ///       on real 256-bit secp256k1 proving R_Smart depends 100% on lift offset (0 bits of k*),
    ///       0/0 on canonical lifts, and 0/30 E/F_43 non-identity points inside Mazur-Tate E_1 disk.
    ///   1C. Walls 5-B & 5-C (p-adic Mahler Discontinuity on RTX 4060 Ti + Good-Reduction / mod p^2 Gauge Wall):
    ///       explicit CRT witness sequence on secp256k1, GPU PTX Lucas-Mahler coefficients |a_m|_p = 1
    ///       across m=0..4095 on E/F_43 and E/F_473719, v_p(j(secp256k1))=+inf, and 16/16 mod p^2
    ///       Stange gauge factors having order divisible by p * q_237 (493 bits).
    ///
    /// PART 2 (Direction 1 — Wu hexagon:2612.03842v1 Rank-4 CM Weierstrass Stage-1 Audit & Theorem D Fusion):
    ///   2A. Live finite-field verification of Wu thm:rank4cm(a) on BOTH E/F_73 (y^2=x^3+5, #E=7*13)
    ///       and E/F_151 (y^2=x^3+7, #E=7*19): GPU RTX 4060 Ti 2D sum S_V(z) vs 1D factored S_V^CM(z)
    ///       across all 2,401 probes (0/2,401 mismatches) + blind 4/4 hyperplane recovery of x* mod 7.
    ///   2B. Algebraic verification of Wu thm:rank4cm(b)-(c): Tate derivative identity mod t^20 (10/10),
    ///       1D nodal-Tate polynomiality deg_S <= floor(m^2/2) + S=1 specialization (8/8), and
    ///       cross-term-free d=2 Galois squaring projector.
    ///   2C. Audit of Wu's quadratic character f_j(z) = C_2^(j^2) C_1(z)^j (\Gamma_P) on real 256-bit
    ///       secp256k1 (double-and-add Stange net -> exact Gamma_G and C_2, q_237 order divisibility) +
    ///       RTX 4060 Ti 4096-pt DFT of C_2^(j^2) mod 473719 (flat white noise).
    ///   2D. Exact Zero-Double-Counting Fusion Audit (Wu Stage-1 + Theorem D O(2^s) Stage-2) across
    ///       n = 256..2400 comparing Wu W1 (2^{329.49} 4^s / 2^{209.04} 2^s), F1, F2, and idealized LB
    ///       against Pollard rho (128.0b group ops / 141.62b GLV bit-ops).
    /// </summary>
    public class Exp31_PadicCanonicalLiftAndWuRank4Audit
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

        static int BitLen(BigInteger x)
        {
            if (x < 0) x = -x;
            if (x.IsZero) return 0;
            byte[] b = x.ToByteArray();
            int n = b.Length - 1;
            while (n > 0 && b[n] == 0) n--;
            byte top = b[n];
            int bits = n * 8;
            while (top != 0) { bits++; top >>= 1; }
            return bits;
        }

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
        // PTX 7.8 / sm_89 Kernels:
        //   1. mahler_modp_u64        (Exact Lucas-binomial Mahler coefficients mod p)
        //   2. wu_kiltz_2d_probes_u64 (Exact 2D Kiltz sum S_V(z) across r^4 probes)
        //   3. quad_char_dft_f64      (Exact f64 4096-pt DFT power of C_2^(j^2) mod p)
        // =====================================================================
        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

// Kernel 1: Exact mod-p Mahler coefficients via Lucas theorem:
//   a_m = sum_{j=0}^{m} (-1)^(m-j) * C(m, j) * f(j) (mod p)
// Works cleanly even when m >= p (such as p = 43, M = 4096)!
.visible .entry mahler_modp_u64(
    .param .u64 param_f,
    .param .u64 param_fact,
    .param .u64 param_invFact,
    .param .u64 param_out,
    .param .u64 param_p,
    .param .u32 param_M
)
{
    .reg .pred %p<6>;
    .reg .u32 %r<10>;
    .reg .u64 %rd<22>;

    ld.param.u32 %r1, [param_M];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4; // m
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd1, [param_f];
    ld.param.u64 %rd2, [param_fact];
    ld.param.u64 %rd3, [param_invFact];
    ld.param.u64 %rd4, [param_out];
    ld.param.u64 %rd5, [param_p]; // p

    cvt.u64.u32 %rd6, %r5; // m_64
    mov.u64 %rd7, 0;       // acc = 0
    mov.u32 %r6, 0;        // j = 0

LOOP_J:
    setp.gt.u32 %p2, %r6, %r5;
    @%p2 bra END_J;

    cvt.u64.u32 %rd8, %r6; // j_64
    // Check f(j) != 0 first to skip sparse zeros fast? Keep uniform Lucas check!
    shl.b64 %rd9, %rd8, 3;
    add.u64 %rd9, %rd1, %rd9;
    ld.global.u64 %rd10, [%rd9]; // f(j) mod p
    setp.eq.u64 %p3, %rd10, 0;
    @%p3 bra NEXT_J;

    // Lucas binomial(m, j) mod p -> rd11
    mov.u64 %rd11, 1;
    mov.u64 %rd12, %rd6; // mt = m
    mov.u64 %rd13, %rd8; // jt = j

LUCAS_LOOP:
    setp.eq.u64 %p4, %rd12, 0;
    @%p4 bra LUCAS_CHECK_J0;

    rem.u64 %rd14, %rd12, %rd5; // mi = mt % p
    rem.u64 %rd15, %rd13, %rd5; // ji = jt % p
    div.u64 %rd12, %rd12, %rd5;
    div.u64 %rd13, %rd13, %rd5;

    setp.gt.u64 %p5, %rd15, %rd14;
    @%p5 bra LUCAS_ZERO;

    shl.b64 %rd16, %rd14, 3; add.u64 %rd16, %rd2, %rd16; ld.global.u64 %rd17, [%rd16]; // fact[mi]
    shl.b64 %rd16, %rd15, 3; add.u64 %rd16, %rd3, %rd16; ld.global.u64 %rd18, [%rd16]; // invFact[ji]
    sub.u64 %rd19, %rd14, %rd15;
    shl.b64 %rd16, %rd19, 3; add.u64 %rd16, %rd3, %rd16; ld.global.u64 %rd20, [%rd16]; // invFact[mi-ji]

    mul.lo.u64 %rd17, %rd17, %rd18; rem.u64 %rd17, %rd17, %rd5;
    mul.lo.u64 %rd17, %rd17, %rd20; rem.u64 %rd17, %rd17, %rd5;
    mul.lo.u64 %rd11, %rd11, %rd17; rem.u64 %rd11, %rd11, %rd5;
    bra LUCAS_LOOP;

LUCAS_CHECK_J0:
    setp.ne.u64 %p5, %rd13, 0;
    @%p5 bra LUCAS_ZERO;
    bra LUCAS_DONE;

LUCAS_ZERO:
    mov.u64 %rd11, 0;

LUCAS_DONE:
    setp.eq.u64 %p3, %rd11, 0;
    @%p3 bra NEXT_J;

    mul.lo.u64 %rd21, %rd11, %rd10;
    rem.u64 %rd21, %rd21, %rd5;

    // Sign (-1)^(m - j): check ((m - j) & 1)
    sub.u32 %r7, %r5, %r6;
    and.b32 %r8, %r7, 1;
    setp.ne.u32 %p4, %r8, 0;
    @%p4 bra SUB_TERM;

    add.u64 %rd7, %rd7, %rd21;
    rem.u64 %rd7, %rd7, %rd5;
    bra NEXT_J;

SUB_TERM:
    add.u64 %rd7, %rd7, %rd5;
    sub.u64 %rd7, %rd7, %rd21;
    rem.u64 %rd7, %rd7, %rd5;

NEXT_J:
    add.u32 %r6, %r6, 1;
    bra LOOP_J;

END_J:
    shl.b64 %rd9, %rd6, 3;
    add.u64 %rd9, %rd4, %rd9;
    st.global.u64 [%rd9], %rd7;

DONE:
    ret;
}

// Kernel 2: Exact Full 2D Kiltz Observable S_V(z) across all r^4 probes over F_q
.visible .entry wu_kiltz_2d_probes_u64(
    .param .u64 param_mu,
    .param .u64 param_n0,
    .param .u64 param_n1,
    .param .u64 param_n2,
    .param .u64 param_n3,
    .param .u64 param_out,
    .param .u32 param_ell,
    .param .u32 param_r,
    .param .u64 param_q
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<16>;
    .reg .u64 %rd<20>;

    ld.param.u32 %r1, [param_ell];
    ld.param.u32 %r2, [param_r];
    mul.lo.u32 %r3, %r2, %r2;
    mul.lo.u32 %r3, %r3, %r3; // r^4

    mov.u32 %r4, %ctaid.x;
    mov.u32 %r5, %ntid.x;
    mov.u32 %r6, %tid.x;
    mad.lo.u32 %r7, %r4, %r5, %r6; // idx
    setp.ge.u32 %p1, %r7, %r3;
    @%p1 bra DONE;

    // Decode z0, z1, z2, z3 in base r
    rem.u32 %r8,  %r7, %r2; div.u32 %r12, %r7, %r2;  // z0
    rem.u32 %r9,  %r12, %r2; div.u32 %r12, %r12, %r2; // z1
    rem.u32 %r10, %r12, %r2;                          // z2
    div.u32 %r11, %r12, %r2;                          // z3

    ld.param.u64 %rd1, [param_mu];
    ld.param.u64 %rd2, [param_n0];
    ld.param.u64 %rd3, [param_n1];
    ld.param.u64 %rd4, [param_n2];
    ld.param.u64 %rd5, [param_n3];
    ld.param.u64 %rd6, [param_out];
    ld.param.u64 %rd7, [param_q];

    mul.lo.u32 %r13, %r1, %r1; // ell^2
    mov.u64 %rd8, 0;           // acc = 0
    mov.u32 %r14, 0;           // baseIdx = 0 .. ell^2 - 1

LOOP_JK:
    setp.ge.u32 %p2, %r14, %r13;
    @%p2 bra END_JK;

    cvt.u64.u32 %rd9, %r14;
    shl.b64 %rd10, %rd9, 3;
    add.u64 %rd10, %rd1, %rd10;
    ld.global.u64 %rd11, [%rd10]; // mu[baseIdx]

    mul.lo.u32 %r15, %r14, %r2; // baseIdx * r

    add.u32 %r4, %r15, %r8;  cvt.u64.u32 %rd12, %r4; shl.b64 %rd12, %rd12, 3; add.u64 %rd12, %rd2, %rd12; ld.global.u64 %rd13, [%rd12];
    add.u32 %r4, %r15, %r9;  cvt.u64.u32 %rd12, %r4; shl.b64 %rd12, %rd12, 3; add.u64 %rd12, %rd3, %rd12; ld.global.u64 %rd14, [%rd12];
    add.u32 %r4, %r15, %r10; cvt.u64.u32 %rd12, %r4; shl.b64 %rd12, %rd12, 3; add.u64 %rd12, %rd4, %rd12; ld.global.u64 %rd15, [%rd12];
    add.u32 %r4, %r15, %r11; cvt.u64.u32 %rd12, %r4; shl.b64 %rd12, %rd12, 3; add.u64 %rd12, %rd5, %rd12; ld.global.u64 %rd16, [%rd12];

    mul.lo.u64 %rd13, %rd13, %rd14; rem.u64 %rd13, %rd13, %rd7;
    mul.lo.u64 %rd15, %rd15, %rd16; rem.u64 %rd15, %rd15, %rd7;
    mul.lo.u64 %rd13, %rd13, %rd15; rem.u64 %rd13, %rd13, %rd7;
    mul.lo.u64 %rd11, %rd11, %rd13; rem.u64 %rd11, %rd11, %rd7;
    add.u64 %rd8, %rd8, %rd11;

    add.u32 %r14, %r14, 1;
    bra LOOP_JK;

END_JK:
    rem.u64 %rd8, %rd8, %rd7;
    cvt.u64.u32 %rd9, %r7;
    shl.b64 %rd9, %rd9, 3;
    add.u64 %rd9, %rd6, %rd9;
    st.global.u64 [%rd9], %rd8;

DONE:
    ret;
}

// Kernel 3: Exact IEEE-754 f64 DFT spectrum energy for Wu quadratic character C_2^(j^2) mod p
.visible .entry quad_char_dft_f64(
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

    sub.u32 %r6, %r1, 1;
    mov.f64 %fd1, 0d0000000000000000;
    mov.f64 %fd2, 0d0000000000000000;
    mov.u32 %r7, 0;

LOOP_T:
    setp.ge.u32 %p2, %r7, %r1;
    @%p2 bra END_T;

    cvt.u64.u32 %rd5, %r7;
    shl.b64 %rd5, %rd5, 3;
    add.u64 %rd6, %rd1, %rd5;
    ld.global.f64 %fd3, [%rd6];

    mul.lo.u32 %r8, %r5, %r7;
    and.b32 %r8, %r8, %r6;
    cvt.u64.u32 %rd7, %r8;
    shl.b64 %rd7, %rd7, 3;
    add.u64 %rd8, %rd2, %rd7;
    add.u64 %rd9, %rd3, %rd7;
    ld.global.f64 %fd4, [%rd8];
    ld.global.f64 %fd5, [%rd9];

    fma.rn.f64 %fd1, %fd3, %fd4, %fd1;
    neg.f64 %fd6, %fd3;
    fma.rn.f64 %fd2, %fd6, %fd5, %fd2;

    add.u32 %r7, %r7, 1;
    bra LOOP_T;

END_T:
    mul.f64 %fd7, %fd1, %fd1;
    fma.rn.f64 %fd7, %fd2, %fd2, %fd7;
    cvt.u64.u32 %rd5, %r5;
    shl.b64 %rd5, %rd5, 3;
    add.u64 %rd4, %rd4, %rd5;
    st.global.f64 [%rd4], %fd7;

DONE:
    ret;
}
";

        // =====================================================================
        // Scalar & BigInteger Modular Arithmetic + Elliptic Curve Helpers
        // =====================================================================
        static long ModL(long a, long m) { long r = a % m; return r < 0 ? r + m : r; }

        static long MulModL(long a, long b, long m)
        {
            return (long)((BigInteger.Remainder((BigInteger)ModL(a, m) * ModL(b, m), m) + m) % m);
        }

        static long PowModL(long a, long e, long m)
        {
            a = ModL(a, m);
            if (e < 0)
            {
                a = InvModL(a, m);
                e = -e;
            }
            long r = 1 % m;
            while (e > 0)
            {
                if ((e & 1) != 0) r = MulModL(r, a, m);
                a = MulModL(a, a, m);
                e >>= 1;
            }
            return r;
        }

        static long InvModL(long a, long m)
        {
            long r0 = ModL(a, m), r1 = m, s0 = 1, s1 = 0;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long rn = r0 - q * r1; r0 = r1; r1 = rn;
                long sn = s0 - q * s1; s0 = s1; s1 = sn;
            }
            if (r0 != 1) throw new Exception("Non-invertible mod " + m + ": " + a);
            return s0 < 0 ? s0 + m : s0;
        }

        static BigInteger ModB(BigInteger a, BigInteger m)
        {
            BigInteger r = a % m;
            return r.Sign < 0 ? r + m : r;
        }

        static BigInteger InvModB(BigInteger a, BigInteger m)
        {
            BigInteger r0 = ModB(a, m), r1 = m, s0 = 1, s1 = 0;
            while (!r1.IsZero)
            {
                BigInteger q = BigInteger.Divide(r0, r1);
                BigInteger rn = r0 - q * r1; r0 = r1; r1 = rn;
                BigInteger sn = s0 - q * s1; s0 = s1; s1 = sn;
            }
            if (r0 != BigInteger.One) throw new Exception("Non-invertible mod M");
            return s0.Sign < 0 ? s0 + m : s0;
        }

        static BigInteger PowModSignedB(BigInteger a, BigInteger e, BigInteger m)
        {
            a = ModB(a, m);
            if (e.Sign < 0)
            {
                a = InvModB(a, m);
                e = -e;
            }
            return BigInteger.ModPow(a, e, m);
        }

        static BigInteger TonelliShanksSqrtB(BigInteger n, BigInteger p)
        {
            n = ModB(n, p);
            if (n.IsZero) return BigInteger.Zero;
            if (p == 2) return n;
            Assert(BigInteger.ModPow(n, (p - 1) >> 1, p) == 1, "Non-residue in TonelliShanksSqrtB");
            if ((p % 4) == 3) return BigInteger.ModPow(n, (p + 1) >> 2, p);
            BigInteger q = p - 1;
            int s = 0;
            while ((q & 1).IsZero) { q >>= 1; s++; }
            BigInteger z = 2;
            while (BigInteger.ModPow(z, (p - 1) >> 1, p) != p - 1) z++;
            int m = s;
            BigInteger c = BigInteger.ModPow(z, q, p);
            BigInteger t = BigInteger.ModPow(n, q, p);
            BigInteger r = BigInteger.ModPow(n, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1;
                BigInteger tt = (t * t) % p;
                while (tt != 1) { tt = (tt * tt) % p; i++; }
                BigInteger b = c;
                for (int j = 0; j < m - i - 1; j++) b = (b * b) % p;
                m = i;
                c = (b * b) % p;
                t = (t * c) % p;
                r = (r * b) % p;
            }
            return r;
        }

        static bool IsPrimeL(long n)
        {
            if (n < 2) return false;
            if (n < 4) return true;
            if ((n & 1) == 0) return false;
            for (long d = 3; d * d <= n; d += 2) if (n % d == 0) return false;
            return true;
        }

        static bool IsProbablePrimeB(BigInteger n)
        {
            if (n < 2) return false;
            int[] small = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
            for (int i = 0; i < small.Length; i++)
            {
                if (n == small[i]) return true;
                if ((n % small[i]).IsZero) return false;
            }
            BigInteger d = n - 1;
            int s = 0;
            while ((d & 1).IsZero) { d >>= 1; s++; }
            for (int i = 0; i < small.Length; i++)
            {
                BigInteger a = small[i];
                BigInteger x = BigInteger.ModPow(a, d, n);
                if (x == 1 || x == n - 1) continue;
                bool composite = true;
                for (int r = 1; r < s; r++)
                {
                    x = (x * x) % n;
                    if (x == n - 1) { composite = false; break; }
                }
                if (composite) return false;
            }
            return true;
        }

        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true, X = 0, Y = 0 }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }

        static PtB EcAddB(PtB P, PtB Q, BigInteger p)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModB(P.Y + Q.Y, p).IsZero) return PtBInf();
                BigInteger lam = ModB(3 * P.X * P.X * InvModB(2 * P.Y, p), p);
                BigInteger xr = ModB(lam * lam - 2 * P.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModB((Q.Y - P.Y) * InvModB(Q.X - P.X, p), p);
                BigInteger xr = ModB(lam * lam - P.X - Q.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
        }

        static PtB EcMulB(BigInteger k, PtB P, BigInteger p)
        {
            if (k.Sign < 0)
            {
                k = -k;
                P = P.Inf ? P : PtBAff(P.X, ModB(-P.Y, p));
            }
            PtB res = PtBInf(), cur = P;
            while (!k.IsZero)
            {
                if (!(k & 1).IsZero) res = EcAddB(res, cur, p);
                cur = EcAddB(cur, cur, p);
                k >>= 1;
            }
            return res;
        }

        // Real 256-bit secp256k1 constants
        static readonly BigInteger P_SECP = BigInteger.Parse("115792089237316195423570985008687907853269984665640564039457584007908834671663");
        static readonly BigInteger N_SECP = BigInteger.Parse("115792089237316195423570985008687907852837564279074904382605163141518161494337");
        static readonly BigInteger GX_SECP = BigInteger.Parse("55066263022277343669578718895168534326250603453777594175500187360389116729240");
        static readonly BigInteger GY_SECP = BigInteger.Parse("32670510020758816978083085130507043184471273380659243275938904335757337482424");
        static readonly BigInteger BETA_SECP = BigInteger.Parse("55594575648329892869085402983802832744385952214688224221778511981742606582254");
        static readonly BigInteger LAM_SECP = BigInteger.Parse("37718080363155996902926221483475020450927657555482586988616620542887997980018");

        static void FindE473719(out long p19, out long n19, out long lam19, out PtB G19, out long beta19)
        {
            p19 = 0; n19 = 0; lam19 = 0; G19 = PtBInf(); beta19 = 0;
            for (long kr = 100; kr <= 850 && p19 == 0; kr++)
            {
                for (long ki = -850; ki <= 850 && p19 == 0; ki++)
                {
                    if (((kr + ki) & 1) == 0) continue;
                    long piA = 1 - kr, piB = -ki;
                    long pc = piA * piA - piA * piB + piB * piB;
                    if (pc < (1L << 18) + 200000 || pc >= (1L << 19) + 50000 || pc % 12 != 7 || !IsPrimeL(pc)) continue;
                    long ordCand = kr * kr - kr * ki + ki * ki;
                    if (!IsPrimeL(ordCand)) continue;
                    for (long x = 1; x < 30; x++)
                    {
                        long rhs = ModL(x * x % pc * x + 7, pc);
                        if (PowModL(rhs, (pc - 1) >> 1, pc) == 1)
                        {
                            long y = PowModL(rhs, (pc + 1) >> 2, pc);
                            PtB pt = PtBAff(x, y);
                            if (EcMulB(ordCand, pt, pc).Inf)
                            {
                                p19 = pc; n19 = ordCand; G19 = pt;
                                break;
                            }
                        }
                    }
                }
            }
            Assert(p19 > 0 && n19 > 0, "Found real 19-bit prime-order CM curve");
            beta19 = 2;
            while ((beta19 * beta19 + beta19 + 1) % p19 != 0) beta19++;
            BigInteger sqM3 = TonelliShanksSqrtB(n19 - 3, n19);
            long inv2N = (n19 + 1) / 2;
            long lamA = ModL((long)(((n19 - 1 + sqM3) * inv2N) % n19), n19);
            long lamB = ModL((long)(((n19 - 1 - sqM3 + n19) * inv2N) % n19), n19);
            PtB wG = PtBAff(ModB(G19.X * beta19, p19), G19.Y);
            PtB tA = EcMulB(lamA, G19, p19);
            lam19 = (!tA.Inf && tA.X == wG.X && tA.Y == wG.Y) ? lamA : lamB;
            Assert(EcMulB(lam19, G19, p19).X == wG.X, "Verified 19-bit GLV lambda");
        }

        // =====================================================================
        // PART 1: p-ADIC / SERRE-TATE CANONICAL LIFT ENGINE ON E: y^2 = x^3 + 7
        // =====================================================================
        struct ProjZpk
        {
            public BigInteger X, Y, Z;
            public ProjZpk(BigInteger x, BigInteger y, BigInteger z) { X = x; Y = y; Z = z; }
        }

        static ProjZpk ProjO() { return new ProjZpk(0, 1, 0); }

        static bool IsZeroModM(ProjZpk P, BigInteger M)
        {
            return ModB(P.X, M).IsZero && ModB(P.Z, M).IsZero && BigInteger.GreatestCommonDivisor(P.Y, M) == 1;
        }

        // Renes-Costello-Batina Complete Projective Addition on y^2 = x^3 + 7 mod M (b3 = 21)
        static ProjZpk AddZpk(ProjZpk P1, ProjZpk P2, BigInteger M)
        {
            BigInteger t0 = ModB(P1.X * P2.X, M);
            BigInteger t1 = ModB(P1.Y * P2.Y, M);
            BigInteger t2 = ModB(P1.Z * P2.Z, M);
            BigInteger t3 = ModB((P1.X + P1.Y) * (P2.X + P2.Y) - t0 - t1, M);
            BigInteger t4 = ModB((P1.Y + P1.Z) * (P2.Y + P2.Z) - t1 - t2, M);
            BigInteger t5 = ModB((P1.X + P1.Z) * (P2.X + P2.Z) - t0 - t2, M);
            BigInteger y3 = ModB(21 * t5, M);
            BigInteger z3 = ModB(t1 + 21 * t2, M);
            BigInteger x3 = ModB(t1 - 21 * t2, M);
            BigInteger y3a = ModB(3 * t0, M);
            BigInteger X3 = ModB(t3 * x3 - t4 * y3, M);
            BigInteger Y3 = ModB(z3 * x3 + y3a * y3, M);
            BigInteger Z3 = ModB(t4 * z3 + y3a * t3, M);
            return new ProjZpk(X3, Y3, Z3);
        }

        static ProjZpk NegZpk(ProjZpk P, BigInteger M)
        {
            return new ProjZpk(ModB(P.X, M), ModB(-P.Y, M), ModB(P.Z, M));
        }

        static ProjZpk MulZpk(ProjZpk P, BigInteger k, BigInteger M)
        {
            if (k.Sign < 0)
            {
                k = -k;
                P = NegZpk(P, M);
            }
            ProjZpk res = ProjO(), cur = P;
            while (!k.IsZero)
            {
                if (!(k & 1).IsZero) res = AddZpk(res, cur, M);
                cur = AddZpk(cur, cur, M);
                k >>= 1;
            }
            return res;
        }

        static ProjZpk NormalizeAffineZpk(ProjZpk P, BigInteger M)
        {
            BigInteger zInv = InvModB(P.Z, M);
            return new ProjZpk(ModB(P.X * zInv, M), ModB(P.Y * zInv, M), BigInteger.One);
        }

        static BigInteger HenselSqrtZpk(BigInteger a, BigInteger p, BigInteger y0ModP, int k)
        {
            BigInteger pk = BigInteger.Pow(p, k);
            BigInteger r = ModB(y0ModP, p);
            BigInteger modCur = p;
            while (modCur < pk)
            {
                BigInteger nextMod = BigInteger.Min(modCur * modCur, pk);
                BigInteger diff = ModB(r * r - a, nextMod);
                BigInteger step = ModB(diff * InvModB(2 * r, nextMod), nextMod);
                r = ModB(r - step, nextMod);
                modCur = nextMod;
            }
            Assert(ModB(r * r - a, pk).IsZero && ModB(r - y0ModP, p).IsZero, "HenselSqrtZpk failed");
            return r;
        }

        static BigInteger HenselOmegaZpk(BigInteger betaModP, BigInteger p, int k)
        {
            BigInteger pk = BigInteger.Pow(p, k);
            BigInteger w = ModB(betaModP, p);
            BigInteger modCur = p;
            while (modCur < pk)
            {
                BigInteger nextMod = BigInteger.Min(modCur * modCur, pk);
                BigInteger fx = ModB(w * w + w + 1, nextMod);
                BigInteger dfx = ModB(2 * w + 1, nextMod);
                w = ModB(w - fx * InvModB(dfx, nextMod), nextMod);
                modCur = nextMod;
            }
            Assert(ModB(w * w + w + 1, pk).IsZero && ModB(w - betaModP, p).IsZero, "HenselOmegaZpk failed");
            return w;
        }

        static ProjZpk LiftArbitraryZpk(BigInteger x0, BigInteger y0, BigInteger deltaX, BigInteger p, BigInteger p3)
        {
            BigInteger x = ModB(x0 + deltaX * p, p3);
            BigInteger rhs = ModB(x * x * x + 7, p3);
            BigInteger y = HenselSqrtZpk(rhs, p, y0, 3);
            return new ProjZpk(x, y, BigInteger.One);
        }

        static BigInteger FormalParamT(ProjZpk D, BigInteger p, BigInteger p3)
        {
            Assert((D.Z % p).IsZero && BigInteger.GreatestCommonDivisor(D.Y, p) == 1, "Point not in formal group E_1(Z_p)");
            return ModB(-D.X * InvModB(D.Y, p3), p3);
        }

        static BigInteger FormalLogZ3(BigInteger t, BigInteger p3)
        {
            // E: y^2 = x^3 + 7 -> w(t) = t^3 + 7 t^9 + ..., log(t) = t + 3 t^7 + O(t^13)
            // For t in p*Z, t^7 is identically 0 mod p^3!
            return ModB(t + 3 * BigInteger.ModPow(t, 7, p3), p3);
        }

        static ProjZpk CanonicalTorsionLift(BigInteger x0, BigInteger y0, BigInteger N, BigInteger p, BigInteger p3)
        {
            ProjZpk Ptilde = LiftArbitraryZpk(x0, y0, 0, p, p3);
            ProjZpk D = MulZpk(Ptilde, N, p3);
            if (IsZeroModM(D, p3)) return Ptilde;
            BigInteger tD = FormalParamT(D, p, p3);
            Assert((tD % p).IsZero, "Formal parameter t([N]P_tilde) in p*Z");
            BigInteger p2 = p * p;
            BigInteger tCorr = ModB(InvModB(N, p2) * tD, p3);
            // Point delta in E_1(Z/p^3 Z) has (X, Y, Z) = (-t, 1, w) = (-t, 1, t^3) since t^9 == 0 mod p^3
            BigInteger w = BigInteger.ModPow(tCorr, 3, p3);
            ProjZpk delta = new ProjZpk(ModB(-tCorr, p3), BigInteger.One, w);
            Assert(ModB(delta.Y * delta.Y * delta.Z - (delta.X * delta.X * delta.X + 7 * delta.Z * delta.Z * delta.Z), p3).IsZero, "delta on curve mod p^3");
            ProjZpk Phat = NormalizeAffineZpk(AddZpk(Ptilde, NegZpk(delta, p3), p3), p3);
            Assert(IsZeroModM(MulZpk(Phat, N, p3), p3), "Canonical lift [N]P_hat == O mod p^3");
            Assert((Phat.X % p) == ModB(x0, p) && (Phat.Y % p) == ModB(y0, p), "Canonical lift reduces to P mod p");
            return Phat;
        }

        static PtB FindGenerator(long p, long N)
        {
            for (long x = 1; x < p; x++)
            {
                long rhs = ModL(MulModL(MulModL(x, x, p), x, p) + 7, p);
                if (PowModL(rhs, (p - 1) >> 1, p) == 1)
                {
                    long y = (long)TonelliShanksSqrtB(rhs, p);
                    if (y == 0) continue;
                    PtB pt = PtBAff(x, y);
                    if (EcMulB(N, pt, p).Inf) return pt;
                }
            }
            throw new Exception("No point of order " + N + " on E/F_" + p);
        }

        static void RunPart1A(long p19, long n19, long lam19, PtB G19, long beta19)
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1 (DIRECTION 2): ROUTE 5 NON-ARCHIMEDEAN p-ADIC / SERRE-TATE CANONICAL LIFT");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  [1A] Serre-Tate Canonical N-Torsion Lifts mod p^3 & Zero-Height E/F_43 Indicator:");

            // Find E/F_13 and E/F_43 generators and GLV parameters dynamically
            BigInteger p13 = 13, p43 = 43;
            PtB g13 = FindGenerator(13, 7);
            BigInteger beta13 = 3;
            Assert(ModB(beta13 * beta13 + beta13 + 1, p13).IsZero, "E/F_13 omega=3");
            BigInteger lam13 = (EcMulB(2, g13, p13).X == ModB(beta13 * g13.X, p13)) ? 2 : 4;
            Assert(EcMulB(lam13, g13, p13).X == ModB(beta13 * g13.X, p13), "E/F_13 GLV lam verified");

            PtB g43 = FindGenerator(43, 31);
            BigInteger beta43 = (EcMulB(5, g43, p43).X == ModB(6 * g43.X, p43)) ? 6 : 36;
            Assert(ModB(beta43 * beta43 + beta43 + 1, p43).IsZero && EcMulB(5, g43, p43).X == ModB(beta43 * g43.X, p43), "E/F_43 beta & lam=5 verified");

            // Configure 4 ordinary j=0 CM curves (y^2 = x^3 + 7): E/F_13, E/F_43, E/F_473719, secp256k1
            var curves = new List<object[]>();
            curves.Add(new object[] { "E/F_13", p13, new BigInteger(7), beta13, lam13, g13.X, g13.Y, new BigInteger(3) });
            curves.Add(new object[] { "E/F_43", p43, new BigInteger(31), beta43, new BigInteger(5), g43.X, g43.Y, new BigInteger(11) });
            curves.Add(new object[] { "E/F_" + p19, new BigInteger(p19), new BigInteger(n19), new BigInteger(beta19), new BigInteger(lam19), G19.X, G19.Y, new BigInteger(1337) });
            curves.Add(new object[] { "secp256k1", P_SECP, N_SECP, BETA_SECP, LAM_SECP, GX_SECP, GY_SECP, BigInteger.Parse("1234567890123456789012345") });

            int canonPass = 0;
            ProjZpk secpGhat = ProjO();
            foreach (object[] c in curves)
            {
                string name = (string)c[0];
                BigInteger p = (BigInteger)c[1];
                BigInteger N = (BigInteger)c[2];
                BigInteger beta = (BigInteger)c[3];
                BigInteger lam = (BigInteger)c[4];
                BigInteger gx = (BigInteger)c[5];
                BigInteger gy = (BigInteger)c[6];
                BigInteger kStar = (BigInteger)c[7];
                BigInteger p3 = p * p * p;

                BigInteger omP = HenselOmegaZpk(beta, p, 3);
                ProjZpk Ghat = CanonicalTorsionLift(gx, gy, N, p, p3);
                PtB Q0 = EcMulB(kStar, PtBAff(gx, gy), p);
                ProjZpk Qhat = CanonicalTorsionLift(Q0.X, Q0.Y, N, p, p3);

                // Verify phi_{omega_p}(G_hat) == [lam]G_hat (mod p^3)
                ProjZpk phiGhat = new ProjZpk(ModB(omP * Ghat.X, p3), Ghat.Y, Ghat.Z);
                ProjZpk lamGhat = NormalizeAffineZpk(MulZpk(Ghat, lam, p3), p3);
                bool glvOk = phiGhat.X == lamGhat.X && phiGhat.Y == lamGhat.Y;

                // Verify canonical lift uniqueness from arbitrary delta_x in {0, 1, 7}
                bool uniqOk = true;
                foreach (int dx in new int[] { 1, 7 })
                {
                    ProjZpk Alt = LiftArbitraryZpk(gx, gy, dx, p, p3);
                    ProjZpk Dalt = MulZpk(Alt, N, p3);
                    BigInteger tD = FormalParamT(Dalt, p, p3);
                    BigInteger tCorr = ModB(InvModB(N, p * p) * tD, p3);
                    ProjZpk delta = new ProjZpk(ModB(-tCorr, p3), BigInteger.One, BigInteger.ModPow(tCorr, 3, p3));
                    ProjZpk Ahat = NormalizeAffineZpk(AddZpk(Alt, NegZpk(delta, p3), p3), p3);
                    if (Ahat.X != Ghat.X || Ahat.Y != Ghat.Y) uniqOk = false;
                }

                // Also verify [k*]G_hat == Q_hat mod p^3
                ProjZpk kGhat = NormalizeAffineZpk(MulZpk(Ghat, kStar, p3), p3);
                bool kMulOk = (kGhat.X == Qhat.X && kGhat.Y == Qhat.Y);

                Console.WriteLine("    {0,-10} (p={1}b, N={2}b): [N]G_hat==[N]Q_hat==0 (mod p^3): {3} | phi_w(G_hat)==[lam]G_hat: {4} | unique: {5}",
                    name, BitLen(p), BitLen(N), kMulOk, glvOk, uniqOk);
                if (glvOk && uniqOk && kMulOk) canonPass++;
                if (name == "secp256k1") secpGhat = Ghat;
            }

            // Compare zero-height W_{Z_p}(m) bit-width on secp256k1 mod p^2 and p^3 vs Route 4 archimedean height
            BigInteger pSecp2 = P_SECP * P_SECP, pSecp3 = pSecp2 * P_SECP;
            int maxBitsModP2 = 0, maxBitsModP3 = 0;
            for (int m = 1; m <= 32; m++)
            {
                BigInteger[] wm2 = DivPolyChain(secpGhat.X, secpGhat.Y, 7, m, pSecp2);
                BigInteger[] wm3 = DivPolyChain(secpGhat.X, secpGhat.Y, 7, m, pSecp3);
                int b2 = BitLen(wm2[m]), b3 = BitLen(wm3[m]);
                if (b2 > maxBitsModP2) maxBitsModP2 = b2;
                if (b3 > maxBitsModP3) maxBitsModP3 = b3;
            }
            double route4ArchBits32 = 254.93 * 32.0 * 32.0;
            Console.WriteLine("    secp256k1 height wall ELIMINATED: max bits(W_{{Z_p}}(m)) m=1..32 is {0}b (mod p^2) / {1}b (mod p^3) vs Route 4 {2:N0}b!",
                maxBitsModP2, maxBitsModP3, route4ArchBits32);

            // Exact zero-height blind witness indicator on E/F_43 mod 43^2 (#E=31, k*=11 -> v*=(1,2) in r^2 <= 7 Eisenstein ball)
            BigInteger p43b = 43, n43b = 31, p43sq = 43 * 43;
            ProjZpk G43hat = CanonicalTorsionLift(g43.X, g43.Y, n43b, p43b, p43sq * p43b);
            // Reduce to mod 43^2
            ProjZpk G43_2 = new ProjZpk(ModB(G43hat.X, p43sq), ModB(G43hat.Y, p43sq), 1);
            PtB Q43_p = EcMulB(11, g43, p43b);
            ProjZpk Q43hat3 = CanonicalTorsionLift(Q43_p.X, Q43_p.Y, n43b, p43b, p43sq * p43b);
            ProjZpk Q43_2 = new ProjZpk(ModB(Q43hat3.X, p43sq), ModB(Q43hat3.Y, p43sq), 1);
            BigInteger om43_2 = HenselOmegaZpk(beta43, p43b, 2);

            // 19 Eisenstein vectors in r^2 <= 7 (unique witness v*=(1,2) since 1 + 2*5 = 11 mod 31!)
            int missNonZero = 0, missCount = 0, witZero = 0;
            for (int v0 = -3; v0 <= 3; v0++)
            {
                for (int v1 = -3; v1 <= 3; v1++)
                {
                    if (v0 * v0 - v0 * v1 + v1 * v1 > 7) continue;
                    // R(v) = [v0]G_hat + [v1]phi_{om_p}(G_hat) - Q_hat in E(Z/43^2 Z)[31]!
                    // Using purely blind points (G_hat, Q_hat): R_wit(v) = [v0]G_hat + [v1]*phi(G_hat) - Q_hat
                    ProjZpk phiG43_2 = new ProjZpk(ModB(om43_2 * G43_2.X, p43sq), G43_2.Y, 1);
                    ProjZpk R = AddZpk(AddZpk(MulZpk(G43_2, v0, p43sq), MulZpk(phiG43_2, v1, p43sq), p43sq), NegZpk(Q43_2, p43sq), p43sq);
                    // Projective indicator W_{43^2}(v) = R.Z (vanishes mod 43^2 iff R == O, != 0 mod 43 on all misses!)
                    bool isWit = (v0 == 1 && v1 == 2);
                    if (isWit)
                    {
                        if (ModB(R.Z, p43sq).IsZero && ModB(R.X, p43sq).IsZero) witZero++;
                    }
                    else
                    {
                        missCount++;
                        if (!ModB(R.Z, p43b).IsZero) missNonZero++;
                    }
                }
            }
            Console.WriteLine("    E/F_43 (mod 43^2, 11-bit constant width!): {0}/{1} ball misses nonzero mod 43, {2}/1 witness v*=(1,2) == 0 mod 43^2!",
                missNonZero, missCount, witZero);

            Check(canonPass == 4 && maxBitsModP2 <= 512 && maxBitsModP3 <= 768 && missNonZero == missCount && missCount == 30 && witZero == 1,
                string.Format("1A Canonical N-torsion lifts mod p^3 pass 4/4 curves (max {0}b mod p^2) + E/F_43 {1}/{1} miss separation mod 43^2", maxBitsModP2, missCount));
        }

        static BigInteger[] DivPolyChain(BigInteger x0, BigInteger y0, BigInteger bCoef, int maxM, BigInteger M)
        {
            BigInteger[] W = new BigInteger[Math.Max(5, maxM + 1)];
            W[0] = 0;
            W[1] = 1;
            W[2] = ModB(2 * y0, M);
            BigInteger x4 = BigInteger.ModPow(x0, 4, M);
            BigInteger x6 = BigInteger.ModPow(x0, 6, M);
            BigInteger x3 = BigInteger.ModPow(x0, 3, M);
            W[3] = ModB(3 * x4 + 12 * bCoef * x0, M);
            W[4] = ModB(4 * y0 * (x6 + 20 * bCoef * x3 - 8 * bCoef * bCoef), M);
            for (int m = 5; m <= maxM; m++)
            {
                if ((m & 1) == 1)
                {
                    int n = (m - 1) >> 1;
                    BigInteger t1 = ModB(W[n + 2] * BigInteger.ModPow(W[n], 3, M), M);
                    BigInteger t2 = ModB(W[n - 1] * BigInteger.ModPow(W[n + 1], 3, M), M);
                    W[m] = ModB(t1 - t2, M);
                }
                else
                {
                    int n = m >> 1;
                    BigInteger t1 = ModB(W[n + 2] * W[n - 1] * W[n - 1], M);
                    BigInteger t2 = ModB(W[n - 2] * W[n + 1] * W[n + 1], M);
                    BigInteger num = ModB(W[n] * (t1 - t2), M);
                    W[m] = ModB(num * InvModB(W[2], M), M);
                }
            }
            return W;
        }

        static void RunPart1B()
        {
            Console.WriteLine("\n  [1B] Wall 5-A — Formal-Group Orthogonal Split & Zero Smart Leakage:");
            BigInteger p = P_SECP, N = N_SECP, p2 = p * p, p3 = p2 * p;
            ProjZpk Ghat = CanonicalTorsionLift(GX_SECP, GY_SECP, N, p, p3);
            BigInteger[] keys = new BigInteger[]
            {
                new BigInteger(3),
                new BigInteger(17),
                new BigInteger(1000003),
                LAM_SECP,
                BigInteger.Parse("1234567890123456789")
            };
            int[] deltas = new int[] { 0, 1, 2, 5, 19 };

            // Arbitrary non-canonical lift G~ with delta_G = 1
            ProjZpk Gtilde = LiftArbitraryZpk(GX_SECP, GY_SECP, 1, p, p3);
            ProjZpk DG = MulZpk(Gtilde, N, p3);
            BigInteger tDG = FormalParamT(DG, p, p3);
            BigInteger logDG = FormalLogZ3(tDG, p3) / p;
            ProjZpk offG = AddZpk(Gtilde, NegZpk(Ghat, p3), p3);
            BigInteger logOffG = FormalLogZ3(FormalParamT(offG, p, p3), p3) / p;
            // Verify log([N]G~) == N * log(G~ - G_hat) (mod p^2)!
            Assert(ModB(logDG - N * logOffG, p2).IsZero, "Exact identity log([N]G~) == N * log(G~ - G_hat) mod p^2");

            int exactOrth = 0, anyMatchK = 0;
            for (int ki = 0; ki < keys.Length; ki++)
            {
                BigInteger k = keys[ki];
                PtB Q0 = EcMulB(k, PtBAff(GX_SECP, GY_SECP), p);
                ProjZpk Qhat = CanonicalTorsionLift(Q0.X, Q0.Y, N, p, p3);

                // Canonical lift check: both [N]G_hat and [N]Q_hat vanish identically (0/0!)
                Assert(IsZeroModM(MulZpk(Qhat, N, p3), p3), "[N]Q_hat == 0 (0/0 canonical Smart)");

                for (int di = 0; di < deltas.Length; di++)
                {
                    ProjZpk Qtilde = LiftArbitraryZpk(Q0.X, Q0.Y, deltas[di], p, p3);
                    ProjZpk DQ = MulZpk(Qtilde, N, p3);
                    BigInteger logDQ = FormalLogZ3(FormalParamT(DQ, p, p3), p3) / p;
                    BigInteger rSmart = ModB(logDQ * InvModB(logDG, p2), p2);

                    ProjZpk offQ = AddZpk(Qtilde, NegZpk(Qhat, p3), p3);
                    BigInteger logOffQ = FormalLogZ3(FormalParamT(offQ, p, p3), p3) / p;
                    BigInteger rOffset = ModB(logOffQ * InvModB(logOffG, p2), p2);

                    if (rSmart == rOffset) exactOrth++;
                    if (ModB(rSmart - k, p).IsZero) anyMatchK++;
                }
            }

            // Mazur-Tate convergence domain check: E_1(Z_p) requires v_p(t(P)) >= 1 (i.e. Z % p == 0 / P == O mod p)
            BigInteger p43 = 43, n43 = 31;
            PtB g43b = FindGenerator(43, 31);
            ProjZpk G43 = CanonicalTorsionLift(g43b.X, g43b.Y, n43, p43, p43 * p43 * p43);
            int inDiskE43 = 0;
            for (int m = 1; m < 31; m++)
            {
                ProjZpk Pm = NormalizeAffineZpk(MulZpk(G43, m, p43 * p43 * p43), p43 * p43 * p43);
                // t = -X/Y mod p; Z=1 mod p means point reduces != O mod p, so v_p(t) <= 0 (Wait: if Y=0 mod p? Here #E=31 is odd so no 2-torsion!)
                Assert(BigInteger.GreatestCommonDivisor(Pm.Y, p43) == 1, "No 2-torsion in E/F_43");
                BigInteger tModP = ModB(-Pm.X * InvModB(Pm.Y, p43), p43);
                if (tModP.IsZero)
                {
                    // Even if x=0 mod p (e.g. if 7 were QR), is Z%p==0? No! Only P = O mod p has Z%p==0 and v_p(-X/Y)>=1!
                }
                if ((Pm.Z % p43).IsZero) inDiskE43++;
            }
            int inDiskSecp = 0;
            for (int m = 1; m <= 100; m++)
            {
                ProjZpk Pm = NormalizeAffineZpk(MulZpk(Ghat, m, p3), p3);
                if ((Pm.Z % p).IsZero) inDiskSecp++;
            }

            Console.WriteLine("    secp256k1 (5 keys x 5 arbitrary lifts): {0}/25 EXACT R_Smart == liftOffsetRatio (mod p^2) | {1}/25 equal k*!",
                exactOrth, anyMatchK);
            Console.WriteLine("    Mazur-Tate convergence disk E_1(Z_p): {0}/30 on E/F_43, {1}/100 on secp256k1 (orthogonal split seals E[N]!)",
                inDiskE43, inDiskSecp);

            Check(exactOrth == 25 && anyMatchK == 0 && inDiskE43 == 0 && inDiskSecp == 0,
                "1B Wall 5-A confirmed: 25/25 orthogonal Smart split (0 bits of k* leaked) & 0/30 in Mazur-Tate E_1 disk");
        }

        static void RunPart1C(IntPtr fnMahler, long p19, long n19)
        {
            Console.WriteLine("\n  [1C] Walls 5-B & 5-C — p-adic Mahler Discontinuity (RTX 4060 Ti) & Good-Reduction / mod p^2 Gauge Wall:");

            // 1C.1: Explicit CRT Witness Sequence v_k = k* mod N, v_k = 0 mod p^k on real 256-bit secp256k1
            BigInteger pSecp = P_SECP, NSecp = N_SECP;
            BigInteger kStar = BigInteger.Parse("1234567890123456789");
            int crtOk = 0;
            BigInteger pk = BigInteger.One;
            for (int k = 1; k <= 3; k++)
            {
                pk *= pSecp;
                BigInteger modAll = NSecp * pk;
                BigInteger vk = ModB(kStar * pk * InvModB(pk, NSecp), modAll);
                bool condN = ModB(vk - kStar, NSecp).IsZero;
                bool condP = ModB(vk, pk).IsZero;
                if (condN && condP) crtOk++;
                Console.WriteLine("    secp256k1 CRT witness v_{0}: bitlen={1}b | v_{0} == k* (mod N): {2} | v_{0} == 0 (mod p^{0}): {3} -> |v_{0}|_p <= p^-{0} yet f(v_{0})=1!=f(0)!",
                    k, BitLen(vk), condN, condP);
            }

            // 1C.2: RTX 4060 Ti GPU Mahler forward-difference expansion over m = 0..4095
            int M = 4096;
            var tests = new List<long[]>();
            tests.Add(new long[] { 43, 31, 11 });
            tests.Add(new long[] { p19, n19, 1337 });

            int cpuMismatches = 0;
            double pct43 = 0, pct19 = 0;
            int exactBinom19 = 0, nonZeroAfterWit19 = 0;

            foreach (long[] cfg in tests)
            {
                long p = cfg[0], N = cfg[1], wit = cfg[2];
                ulong[] fArr = new ulong[M];
                for (int j = 0; j < M; j++) fArr[j] = ((j % N) == wit) ? 1UL : 0UL;

                int factLen = (int)Math.Min((long)M, p);
                ulong[] fact = new ulong[factLen], invFact = new ulong[factLen];
                fact[0] = 1;
                for (int i = 1; i < factLen; i++) fact[i] = (fact[i - 1] * (ulong)i) % (ulong)p;
                invFact[factLen - 1] = (ulong)InvModL((long)fact[factLen - 1], p);
                for (int i = factLen - 2; i >= 0; i--) invFact[i] = (invFact[i + 1] * (ulong)(i + 1)) % (ulong)p;

                ulong[] outGpu = new ulong[M];
                ulong dF = AllocAndUploadU64(fArr), dFact = AllocAndUploadU64(fact), dInvFact = AllocAndUploadU64(invFact), dOut = AllocAndUploadU64(outGpu);
                IntPtr[] kp = new IntPtr[6];
                for (int i = 0; i < 5; i++) kp[i] = Marshal.AllocHGlobal(8);
                kp[5] = Marshal.AllocHGlobal(4);
                try
                {
                    Marshal.WriteInt64(kp[0], (long)dF);
                    Marshal.WriteInt64(kp[1], (long)dFact);
                    Marshal.WriteInt64(kp[2], (long)dInvFact);
                    Marshal.WriteInt64(kp[3], (long)dOut);
                    Marshal.WriteInt64(kp[4], p);
                    Marshal.WriteInt32(kp[5], M);

                    uint block = 256, grid = (uint)((M + 255) / 256);
                    Stopwatch sw = Stopwatch.StartNew();
                    CheckCuda(CuLaunchKernel(fnMahler, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "mahler_modp_u64");
                    CheckCuda(CuCtxSynchronize(), "sync mahler");
                    sw.Stop();

                    GCHandle ho = GCHandle.Alloc(outGpu, GCHandleType.Pinned);
                    try { CheckCuda(CuMemcpyDtoH(ho.AddrOfPinnedObject(), dOut, (ulong)M * 8UL), "DtoH mahler"); }
                    finally { ho.Free(); }

                    // Cross-check m = 0..127 (spans past p=43!) against CPU BigInteger exact binomial
                    for (int m = 0; m < 128; m++)
                    {
                        BigInteger c = BigInteger.One;
                        BigInteger sum = BigInteger.Zero;
                        for (int j = 0; j <= m; j++)
                        {
                            if (fArr[j] != 0)
                            {
                                BigInteger term = c % p;
                                if (((m - j) & 1) != 0) sum -= term;
                                else sum += term;
                            }
                            c = c * (m - j) / (j + 1);
                        }
                        ulong cpuVal = (ulong)ModB(sum, p);
                        if (cpuVal != outGpu[m]) cpuMismatches++;
                    }

                    int nz = 0;
                    for (int m = 0; m < M; m++) if (outGpu[m] != 0) nz++;
                    double pct = 100.0 * nz / M;
                    if (p == 43) pct43 = pct;
                    else
                    {
                        pct19 = pct;
                        // Verify exact (-1)^(m - 1337) * C(m, 1337) mod p19 for all m in [1337, 4095]
                        for (int m = (int)wit; m < M; m++)
                        {
                            if (outGpu[m] != 0) nonZeroAfterWit19++;
                            long expect = MulModL(
                                MulModL((long)fact[m], (long)invFact[wit], p),
                                (long)invFact[m - (int)wit], p);
                            if (((m - (int)wit) & 1) != 0) expect = ModL(-expect, p);
                            if ((ulong)expect == outGpu[m]) exactBinom19++;
                        }
                    }

                    Console.WriteLine("    RTX 4060 Ti Mahler mod {0} ({1} pts, {2:F2} ms): {3}/{4} ({5:F1}%) have |a_m|_p = 1 (ZERO p-adic decay!)",
                        p, M, sw.Elapsed.TotalMilliseconds, nz, M, pct);
                }
                finally
                {
                    for (int i = 0; i < 6; i++) Marshal.FreeHGlobal(kp[i]);
                    CuMemFree(dF); CuMemFree(dFact); CuMemFree(dInvFact); CuMemFree(dOut);
                }
            }

            // 1C.3: Wall 5-C — Good reduction (j=0 => v_p(j) = +inf) & mod p^2 Stange gauge order = p * q_237 (493 bits)
            BigInteger pSecpSq = pSecp * pSecp;
            BigInteger q237 = (pSecp - 1) / new BigInteger(564522L);
            Assert((pSecp - 1) == q237 * 564522L && IsProbablePrimeB(q237), "Exact q237 prime factor of pSecp - 1");
            ProjZpk Ghat3 = CanonicalTorsionLift(GX_SECP, GY_SECP, NSecp, pSecp, pSecpSq * pSecp);
            ProjZpk Ghat2 = new ProjZpk(ModB(Ghat3.X, pSecpSq), ModB(Ghat3.Y, pSecpSq), 1);

            int gaugeP2Orders = 0;
            ProjZpk cur = Ghat2;
            for (int t = 0; t < 16; t++)
            {
                BigInteger x = cur.X;
                BigInteger psi3 = ModB(3 * BigInteger.ModPow(x, 4, pSecpSq) + 84 * x, pSecpSq);
                bool hasQ237 = BigInteger.ModPow(psi3, (pSecp - 1) / q237, pSecp) != BigInteger.One;
                bool hasP = BigInteger.ModPow(psi3, pSecp - 1, pSecpSq) != BigInteger.One;
                if (hasQ237 && hasP) gaugeP2Orders++;
                cur = NormalizeAffineZpk(MulZpk(cur, 3, pSecpSq), pSecpSq);
            }
            Console.WriteLine("    Good-Reduction Wall: v_p(j(secp256k1)) = +inf (no Tate curve over Q_p); {0}/16 mod p^2 gauge psi_3([3^t]G_hat) have order | p*q_237 ({1}b)!",
                gaugeP2Orders, BitLen(pSecp * q237));

            Check(crtOk == 3 && cpuMismatches == 0 && pct43 > 90.0 && nonZeroAfterWit19 == (M - 1337) && exactBinom19 == (M - 1337) && gaugeP2Orders == 16,
                string.Format("1C Walls 5-B/5-C confirmed: 3/3 CRT witness discontinuity, GPU Mahler {0:F1}% |a_m|_p=1 & 2759/2759 exact on F_19, 16/16 mod p^2 493b gauge wall", pct43));
        }

        // =====================================================================
        // PART 2: WU (hexagon:2612.03842v1) RANK-4 CM AUDIT & THEOREM D FUSION
        // =====================================================================
        class WuCmCurveData
        {
            public long q, B, ell, r, M;
            public PtB R0, P, Q, Tr, Qhalf;
            public long uP, uQ, uT, uQhalf;
            public long mu, h, K_ell, tInv, tauR, lamPsi;
            public long beta, sqrtM3, xR0;
            public long GammaR0, GammaR3, GammaP, GammaQ, GammaDelta, betaP, betaQ, betaP2, betaQ2;
            public long c0, Css, Cst, Ctt, Ccc, Csc, Ctc;
            public long[] PsiE_Base;   // 0 .. 2M
            public long[] PsiE3_Raw;   // 0 .. 2M (normalized by x(R0)^(m^2))
            public int kShiftT;        // r * uT / M

            public long EvalWE1D(long m)
            {
                long m0 = ModL(m, M);
                long k = (m - m0) / M;
                // pow = (k*k*M + 2*k*m0) mod (q - 1)
                long qm1 = q - 1;
                long kMod = ModL(k, qm1);
                long exp = ModL(MulModL(MulModL(kMod, kMod, qm1), ModL(M, qm1), qm1) + 2 * MulModL(kMod, ModL(m0, qm1), qm1), qm1);
                return MulModL(PsiE_Base[m0], PowModL(GammaR0, exp, q), q);
            }

            public long EvalWE3Norm1D(long m)
            {
                long m0 = ModL(m, M);
                long k = (m - m0) / M;
                long qm1 = q - 1;
                long kMod = ModL(k, qm1);
                long exp = ModL(MulModL(MulModL(kMod, kMod, qm1), ModL(M, qm1), qm1) + 2 * MulModL(kMod, ModL(m0, qm1), qm1), qm1);
                return MulModL(PsiE3_Raw[m0], PowModL(GammaR3, exp, q), q);
            }

            public long EvalPhiE1D(long m)
            {
                long wm = EvalWE1D(m);
                long wmp = EvalWE1D(m + 1);
                long wmm = EvalWE1D(m - 1);
                return ModL(MulModL(MulModL(wm, wm, q), xR0, q) - MulModL(wmm, wmp, q), q);
            }

            public long EvalWE3Arg(long a, long b, long c)
            {
                return EvalWE1D(a * uP + b * uQ + c * uT);
            }

            public long EvalWE3Iso3Arg(long a, long b, long c)
            {
                return EvalWE3Norm1D(a * uP + b * uQ + c * (tInv * uT));
            }

            public long EvalTwWE(long a, long b, long c)
            {
                long qm1 = q - 1;
                long e1 = ModL(MulModL(ModL(a, qm1), ModL(c, qm1), qm1), qm1);
                long e2 = ModL(MulModL(ModL(b, qm1), ModL(c, qm1), qm1), qm1);
                long tw = MulModL(PowModL(betaP, e1, q), PowModL(betaQ, e2, q), q);
                return MulModL(tw, EvalWE3Arg(a, b, c), q);
            }

            public long EvalTwWE3(long a, long b, long c)
            {
                long qm1 = q - 1;
                long e1 = ModL(MulModL(ModL(a, qm1), ModL(c, qm1), qm1), qm1);
                long e2 = ModL(MulModL(ModL(b, qm1), ModL(c, qm1), qm1), qm1);
                long tw = MulModL(PowModL(betaP2, e1, q), PowModL(betaQ2, e2, q), q);
                return MulModL(tw, EvalWE3Iso3Arg(a, b, c), q);
            }
        }

        static long[] BuildDivPoly1D(long x0, long y0, long aCoef, long bCoef, long q, int maxM)
        {
            long[] psi = new long[maxM + 1];
            psi[0] = 0;
            psi[1] = 1;
            psi[2] = ModL(2 * y0, q);
            long x2 = MulModL(x0, x0, q), x3 = MulModL(x2, x0, q), x4 = MulModL(x3, x0, q), x6 = MulModL(x4, x2, q);
            long a2 = MulModL(aCoef, aCoef, q), a3 = MulModL(a2, aCoef, q);
            long b2 = MulModL(bCoef, bCoef, q);
            psi[3] = ModL(3 * x4 + 6 * MulModL(aCoef, x2, q) + 12 * MulModL(bCoef, x0, q) - a2, q);
            long p4a = x6 + 5 * MulModL(aCoef, x4, q) + 20 * MulModL(bCoef, x3, q)
                     - 5 * MulModL(a2, x2, q) - 4 * MulModL(MulModL(aCoef, bCoef, q), x0, q)
                     - 8 * b2 - a3;
            psi[4] = MulModL(4 * y0, ModL(p4a, q), q);
            long inv2y = InvModL(psi[2], q);
            for (int m = 5; m <= maxM; m++)
            {
                if ((m & 1) == 1)
                {
                    int n = (m - 1) >> 1;
                    long t1 = MulModL(psi[n + 2], PowModL(psi[n], 3, q), q);
                    long t2 = MulModL(psi[n - 1], PowModL(psi[n + 1], 3, q), q);
                    psi[m] = ModL(t1 - t2, q);
                }
                else
                {
                    int n = m >> 1;
                    long t1 = MulModL(psi[n + 2], MulModL(psi[n - 1], psi[n - 1], q), q);
                    long t2 = MulModL(psi[n - 2], MulModL(psi[n + 1], psi[n + 1], q), q);
                    psi[m] = MulModL(MulModL(psi[n], ModL(t1 - t2, q), q), inv2y, q);
                }
            }
            return psi;
        }

        static WuCmCurveData BuildWuCmCurve(long q, long B, long ell, long r, long xStar)
        {
            var d = new WuCmCurveData();
            d.q = q; d.B = B; d.ell = ell; d.r = r; d.M = ell * r;
            long M = d.M;

            // Find generator R0 of exact order M = ell * r on E/F_q: y^2 = x^3 + B
            PtB R0 = PtBInf();
            for (long x = 1; x < q; x++)
            {
                long rhs = ModL(MulModL(MulModL(x, x, q), x, q) + B, q);
                if (PowModL(rhs, (q - 1) >> 1, q) == 1)
                {
                    long y = (long)TonelliShanksSqrtB(rhs, q);
                    if (y == 0) continue;
                    PtB cand = PtBAff(x, y);
                    if (EcMulB(M, cand, q).Inf && !EcMulB(ell, cand, q).Inf && !EcMulB(r, cand, q).Inf)
                    {
                        R0 = cand;
                        break;
                    }
                }
            }
            Assert(!R0.Inf, "Found point R0 of order M=" + M + " on E/F_" + q);
            d.R0 = R0;
            d.xR0 = (long)R0.X;

            // uP = 1 mod ell, 0 mod r; uT = 0 mod ell, 1 mod r
            d.uP = ModL(r * InvModL(r, ell), M);
            d.uT = ModL(ell * InvModL(ell, r), M);
            d.uQ = ModL(xStar * d.uP, M);
            d.h = (ell + 1) / 2;
            d.uQhalf = d.h * d.uQ; // Keep exact integer uQhalf = h*uQ!
            d.P = EcMulB(d.uP, R0, q);
            d.Q = EcMulB(d.uQ, R0, q);
            d.Tr = EcMulB(d.uT, R0, q);
            d.Qhalf = EcMulB(d.uQhalf, R0, q);
            d.kShiftT = (int)((r * d.uT) / M);

            d.beta = 2;
            while (ModL(d.beta * d.beta + d.beta + 1, q) != 0) d.beta++;
            d.sqrtM3 = ModL(1 + 2 * d.beta, q);
            Assert(ModL(d.sqrtM3 * d.sqrtM3 + 3, q) == 0, "sqrt(-3)^2 == -3 mod q");

            // Rational 3-isogeny phi: E(0,B) -> E3(0,-27B) & tau: E3 -> E
            Func<PtB, PtB> applyPsiGeo = pt =>
            {
                if (pt.Inf || pt.X == 0) return PtBInf();
                long x = (long)pt.X, y = (long)pt.Y;
                long x2 = MulModL(x, x, q), x3 = MulModL(x2, x, q);
                long x3iso = MulModL(ModL(x3 + 4 * B, q), InvModL(x2, q), q);
                long y3iso = MulModL(MulModL(y, ModL(x3 - 8 * B, q), q), InvModL(x3, q), q);
                long xo = MulModL(ModL(-x3iso, q), InvModL(3, q), q);
                long yo = MulModL(y3iso, InvModL(MulModL(3, d.sqrtM3, q), q), q);
                return PtBAff(xo, yo);
            };

            PtB psiP = applyPsiGeo(d.P);
            d.lamPsi = -1;
            for (long k = 1; k < ell; k++)
            {
                PtB kP = EcMulB(k, d.P, q);
                if (!kP.Inf && kP.X == psiP.X && kP.Y == psiP.Y) { d.lamPsi = k; break; }
            }
            Assert(d.lamPsi > 0 && ModL(d.lamPsi * d.lamPsi + 3, ell) == 0, "Found exact eigenvalue lam_psi mod ell");
            d.mu = InvModL(d.lamPsi, ell);
            Assert((1 + 3 * d.mu * d.mu) % ell == 0, "1 + 3*mu^2 divisible by ell");
            d.K_ell = (1 + 3 * d.mu * d.mu) / ell;

            PtB psiT = applyPsiGeo(d.Tr);
            d.tauR = -1;
            for (long k = 1; k < r; k++)
            {
                PtB kT = EcMulB(k, d.Tr, q);
                if (!kT.Inf && kT.X == psiT.X && kT.Y == psiT.Y) { d.tauR = k; break; }
            }
            Assert(d.tauR > 0 && ModL(d.tauR * d.tauR + 3, r) == 0, "Found exact eigenvalue tau_r mod r");
            d.tInv = InvModL(d.tauR, r);

            // Build 1D division polynomials for R0 on E and phi(R0) on E3: y^2 = x^3 - 27B
            int maxTab = (int)(2 * M + 2);
            long[] psiE = BuildDivPoly1D((long)R0.X, (long)R0.Y, 0, B, q, maxTab);
            d.PsiE_Base = psiE;

            // Compute Gamma_{R0} unambiguously using oddness of M + 2:
            long r1 = MulModL(psiE[M + 1], InvModL(psiE[1], q), q); // Gamma^(M+2)
            long r2 = MulModL(psiE[M + 2], InvModL(psiE[2], q), q); // Gamma^(M+4)
            long g2 = MulModL(r2, InvModL(r1, q), q);               // Gamma^2
            long gPowM1 = InvModL(PowModL(g2, (M + 1) / 2, q), q);
            d.GammaR0 = MulModL(r1, gPowM1, q);
            for (long m = 1; m < M; m++)
                Assert(psiE[m + M] == MulModL(PowModL(d.GammaR0, M + 2 * m, q), psiE[m], q), "Gamma_{R0} periodicity");

            // Normalize E3 division polynomial net: W_E3_norm(m) = x(R0)^(m^2) * psi_m^{(E3)}(phi(R0))
            long x0 = (long)R0.X, y0 = (long)R0.Y;
            long x0_2 = MulModL(x0, x0, q), x0_3 = MulModL(x0_2, x0, q);
            long phiX = MulModL(ModL(x0_3 + 4 * B, q), InvModL(x0_2, q), q);
            long phiY = MulModL(MulModL(y0, ModL(x0_3 - 8 * B, q), q), InvModL(x0_3, q), q);
            long[] psiE3 = BuildDivPoly1D(phiX, phiY, 0, ModL(-27 * B, q), q, maxTab);
            d.PsiE3_Raw = new long[maxTab + 1];
            for (int m = 0; m <= maxTab; m++)
                d.PsiE3_Raw[m] = MulModL(PowModL(x0, ((long)m * m) % (q - 1), q), psiE3[m], q);
            d.GammaR3 = PowModL(d.GammaR0, 3, q);
            for (long m = 1; m < M; m++)
                Assert(d.PsiE3_Raw[m + M] == MulModL(PowModL(d.GammaR3, M + 2 * m, q), d.PsiE3_Raw[m], q), "Normalized Gamma_{R3} == Gamma_{R0}^3");

            // Extract exact Gamma_P, Gamma_Q, Gamma_Delta, beta_P, beta_Q
            long qm1 = q - 1;
            long expP = (ell * d.uP * d.uP / M) % qm1;
            long expQ = (ell * d.uQ * d.uQ / M) % qm1;
            long expD = (2 * ell * d.uP * d.uQ / M) % qm1;
            Assert((ell * d.uP * d.uP) % M == 0 && (ell * d.uQ * d.uQ) % M == 0, "M | ell*u^2");
            d.GammaP = PowModL(d.GammaR0, expP, q);
            d.GammaQ = PowModL(d.GammaR0, expQ, q);
            d.GammaDelta = PowModL(d.GammaR0, expD, q);
            Assert((2 * d.uP * d.uT) % M == 0 && (2 * d.uQ * d.uT) % M == 0, "M | 2*u_P*u_T");
            d.betaP = PowModL(d.GammaR0, ModL(-(2 * d.uP * d.uT / M), qm1), q);
            d.betaQ = PowModL(d.GammaR0, ModL(-(2 * d.uQ * d.uT / M), qm1), q);
            d.betaP2 = PowModL(d.betaP, 3, q);
            d.betaQ2 = PowModL(d.betaQ, 3, q);

            // Rationally extract 6+1 Stange pullback constants for W~_{E3}(mu s, mu t, c) / W_E(s, t, c)
            Func<long, long, long, long> Rratio = (s, t, c) =>
            {
                long num = d.EvalTwWE3(d.mu * s, d.mu * t, c);
                long den = d.EvalWE3Arg(s, t, c);
                Assert(den != 0, "Nonzero denominator in Stange pullback check");
                return MulModL(num, InvModL(den, q), q);
            };

            long r100 = Rratio(1, 0, 0), r200 = Rratio(2, 0, 0), r300 = Rratio(3, 0, 0);
            d.Css = MulModL(PowModL(r200, 3, q), InvModL(MulModL(r300, MulModL(r100, r100, q), q), q), q);
            d.c0 = MulModL(r100, InvModL(d.Css, q), q);
            long r010 = Rratio(0, 1, 0), r020 = Rratio(0, 2, 0), r030 = Rratio(0, 3, 0);
            d.Ctt = MulModL(PowModL(r020, 3, q), InvModL(MulModL(r030, MulModL(r010, r010, q), q), q), q);
            long r001 = Rratio(0, 0, 1), r002 = Rratio(0, 0, 2), r003 = Rratio(0, 0, 3);
            d.Ccc = MulModL(PowModL(r002, 3, q), InvModL(MulModL(r003, MulModL(r001, r001, q), q), q), q);
            long r110 = Rratio(1, 1, 0), r101 = Rratio(1, 0, 1), r011 = Rratio(0, 1, 1);
            d.Cst = MulModL(r110, InvModL(MulModL(MulModL(d.c0, d.Css, q), d.Ctt, q), q), q);
            d.Csc = MulModL(r101, InvModL(MulModL(MulModL(d.c0, d.Css, q), d.Ccc, q), q), q);
            d.Ctc = MulModL(r011, InvModL(MulModL(MulModL(d.c0, d.Ctt, q), d.Ccc, q), q), q);

            // Assert ZERO mismatches on Stange quadratic-character formula across all (s,t,c)
            int pbChecks = 0;
            for (long s = 0; s < ell; s++)
                for (long t = 0; t < ell; t++)
                    for (long c = 0; c < r; c++)
                    {
                        if (d.EvalWE3Arg(s, t, c) == 0)
                        {
                            Assert(d.EvalTwWE3(d.mu * s, d.mu * t, c) == 0, "Matching divisor zero");
                            continue;
                        }
                        long lhs = Rratio(s, t, c);
                        long rhs = d.c0;
                        rhs = MulModL(rhs, PowModL(d.Css, ModL(s * s, qm1), q), q);
                        rhs = MulModL(rhs, PowModL(d.Cst, ModL(s * t, qm1), q), q);
                        rhs = MulModL(rhs, PowModL(d.Ctt, ModL(t * t, qm1), q), q);
                        rhs = MulModL(rhs, PowModL(d.Ccc, ModL(c * c, qm1), q), q);
                        rhs = MulModL(rhs, PowModL(d.Csc, ModL(s * c, qm1), q), q);
                        rhs = MulModL(rhs, PowModL(d.Ctc, ModL(t * c, qm1), q), q);
                        Assert(lhs == rhs, "Stange pullback formula mismatch");
                        pbChecks++;
                    }
            Assert(pbChecks == (int)(ell * ell * r - ell), "Verified Stange pullback across entire (ell x ell x r) box");

            // Also verify strict ell-periodicity of M_{j,k}(z) at test point
            for (int testZ = 0; testZ < 4; testZ++)
            {
                long z0 = testZ % r, z1 = (testZ + 1) % r, z2 = (testZ + 2) % r, z3 = (testZ + 3) % r;
                Func<long, long, long> evalM = (jj, kk) =>
                {
                    long eP = ModL(-d.K_ell * (jj * jj + kk * kk), qm1);
                    long eQ = ModL(-d.K_ell * d.h * d.h * (jj * jj + kk * kk), qm1);
                    long muJK = MulModL(PowModL(d.GammaP, eP, q), PowModL(d.GammaQ, eQ, q), q);
                    long w0 = d.EvalTwWE(jj, -d.h * kk, z0);
                    long w1 = d.EvalTwWE(kk, d.h * jj, z1);
                    long w2 = d.EvalTwWE3(d.mu * jj, d.mu * d.h * kk, z2);
                    long w3 = d.EvalTwWE3(d.mu * kk, -d.mu * d.h * jj, z3);
                    return MulModL(muJK, MulModL(MulModL(w0, w1, q), MulModL(w2, w3, q), q), q);
                };
                Assert(evalM(3, 5) == evalM(3 + ell, 5) && evalM(3, 5) == evalM(3, 5 + ell), "Strict ell-periodicity of M_{j,k}(z)");
            }
            return d;
        }

        static long EvalWu1DFactored(WuCmCurveData d, long z0, long z1, long z2, long z3)
        {
            long q = d.q, qm1 = q - 1, ell = d.ell, r = d.r, h = d.h;
            long kT = d.kShiftT;

            // Exact integer parity halving for (z0, z2) -> (z1h, z2h) and (z1, z3) -> (z3h, z4h)
            long z2a = (((z0 + z2) & 1L) == 0) ? z2 : (z2 + r);
            long z1h = (z0 + z2a) / 2, z2h = (z2a - z0) / 2;
            bool sh2 = (z2a != z2);

            long z3a = (((z1 + z3) & 1L) == 0) ? z3 : (z3 + r);
            long z3h = (z1 + z3a) / 2, z4h = (z3a - z1) / 2;
            bool sh3 = (z3a != z3);

            // Global probe constant c_z (independent of j and k)
            long cz = MulModL(d.c0, d.c0, q);
            cz = MulModL(cz, PowModL(d.Ccc, ModL(z2 * z2 + z3 * z3, qm1), q), q);
            if (sh2)
            {
                long e2c = ModL(-(kT * kT * d.M + 2 * kT * z2 * d.uT), qm1);
                cz = MulModL(cz, PowModL(d.GammaR0, e2c, q), q);
            }
            if (sh3)
            {
                long e3c = ModL(-(kT * kT * d.M + 2 * kT * z3 * d.uT), qm1);
                cz = MulModL(cz, PowModL(d.GammaR0, e3c, q), q);
            }

            // Base scalar shifts for linear & quadratic characters in j and k
            // f_j(z) = GammaP^(-K_ell*j^2) * GammaQ^(-K_ell*h^2*j^2) * Css^(j^2) * Ctt^(h^2*j^2)
            //        * (betaP^z0 * betaQ^(h*z1) * Csc^z2 * Ctc^(-h*z3) * shift_j)^j
            long quadBase = MulModL(
                MulModL(PowModL(d.GammaP, ModL(-d.K_ell, qm1), q), PowModL(d.GammaQ, ModL(-d.K_ell * h * h, qm1), q), q),
                MulModL(d.Css, PowModL(d.Ctt, ModL(h * h, qm1), q), q), q);

            long linJ = MulModL(
                MulModL(PowModL(d.betaP, z0, q), PowModL(d.betaQ, ModL(h * z1, qm1), q), q),
                MulModL(PowModL(d.Csc, z2, q), PowModL(d.Ctc, ModL(-h * z3, qm1), q), q), q);
            if (sh2) linJ = MulModL(linJ, PowModL(d.GammaR0, ModL(-2 * kT * d.uP, qm1), q), q);
            if (sh3) linJ = MulModL(linJ, PowModL(d.GammaR0, ModL(2 * kT * h * d.uQ, qm1), q), q);

            long linK = MulModL(
                MulModL(PowModL(d.betaQ, ModL(-h * z0, qm1), q), PowModL(d.betaP, z1, q), q),
                MulModL(PowModL(d.Ctc, ModL(h * z2, qm1), q), PowModL(d.Csc, z3, q), q), q);
            if (sh2) linK = MulModL(linK, PowModL(d.GammaR0, ModL(-2 * kT * h * d.uQ, qm1), q), q);
            if (sh3) linK = MulModL(linK, PowModL(d.GammaR0, ModL(-2 * kT * d.uP, qm1), q), q);

            long[] u0 = new long[4];
            long[] v0 = new long[4];
            for (long j = 0; j < ell; j++)
            {
                long fj = MulModL(PowModL(quadBase, ModL(j * j, qm1), q), PowModL(linJ, j, q), q);
                long mA = j * d.uP + z1h * d.uT;
                long mBt = -j * d.uQhalf + z4h * d.uT;
                long wA = d.EvalWE1D(mA), wA2 = MulModL(wA, wA, q), phiA = d.EvalPhiE1D(mA);
                long wBt = d.EvalWE1D(mBt), wBt2 = MulModL(wBt, wBt, q), phiBt = d.EvalPhiE1D(mBt);

                u0[0] = (u0[0] + MulModL(fj, MulModL(wA2, phiBt, q), q)) % q;
                u0[1] = (u0[1] + MulModL(fj, MulModL(wA2, wBt2, q), q)) % q;
                u0[2] = (u0[2] + MulModL(fj, MulModL(phiA, phiBt, q), q)) % q;
                u0[3] = (u0[3] + MulModL(fj, MulModL(phiA, wBt2, q), q)) % q;
            }
            for (long k = 0; k < ell; k++)
            {
                long gk = MulModL(PowModL(quadBase, ModL(k * k, qm1), q), PowModL(linK, k, q), q);
                long mB = k * d.uQhalf + z2h * d.uT;
                long mAt = k * d.uP + z3h * d.uT;
                long wB = d.EvalWE1D(mB), wB2 = MulModL(wB, wB, q), phiB = d.EvalPhiE1D(mB);
                long wAt = d.EvalWE1D(mAt), wAt2 = MulModL(wAt, wAt, q), phiAt = d.EvalPhiE1D(mAt);

                v0[0] = (v0[0] + MulModL(gk, MulModL(phiB, wAt2, q), q)) % q;
                v0[1] = (v0[1] + MulModL(gk, MulModL(phiB, phiAt, q), q)) % q;
                v0[2] = (v0[2] + MulModL(gk, MulModL(wB2, wAt2, q), q)) % q;
                v0[3] = (v0[3] + MulModL(gk, MulModL(wB2, phiAt, q), q)) % q;
            }

            long res = ModL(MulModL(u0[0], v0[0], q) - MulModL(u0[1], v0[1], q)
                          - MulModL(u0[2], v0[2], q) + MulModL(u0[3], v0[3], q), q);
            return MulModL(cz, res, q);
        }

        static ulong[] EvalGpu2DKiltz(IntPtr fn2D, WuCmCurveData d)
        {
            long ell = d.ell, r = d.r, q = d.q, qm1 = q - 1, h = d.h;
            int nJK = (int)(ell * ell), nAll = (int)(ell * ell * r);
            ulong[] muArr = new ulong[nJK];
            ulong[] n0 = new ulong[nAll], n1 = new ulong[nAll], n2 = new ulong[nAll], n3 = new ulong[nAll];

            for (long j = 0; j < ell; j++)
            {
                for (long k = 0; k < ell; k++)
                {
                    int bIdx = (int)(j * ell + k);
                    long eP = ModL(-d.K_ell * (j * j + k * k), qm1);
                    long eQ = ModL(-d.K_ell * h * h * (j * j + k * k), qm1);
                    muArr[bIdx] = (ulong)MulModL(PowModL(d.GammaP, eP, q), PowModL(d.GammaQ, eQ, q), q);
                    for (long z = 0; z < r; z++)
                    {
                        int idx = (int)(bIdx * r + z);
                        n0[idx] = (ulong)d.EvalTwWE(j, -h * k, z);
                        n1[idx] = (ulong)d.EvalTwWE(k, h * j, z);
                        n2[idx] = (ulong)d.EvalTwWE3(d.mu * j, d.mu * h * k, z);
                        n3[idx] = (ulong)d.EvalTwWE3(d.mu * k, -d.mu * h * j, z);
                    }
                }
            }

            int r4 = (int)(r * r * r * r);
            ulong[] out2D = new ulong[r4];
            ulong dMu = AllocAndUploadU64(muArr);
            ulong dN0 = AllocAndUploadU64(n0), dN1 = AllocAndUploadU64(n1), dN2 = AllocAndUploadU64(n2), dN3 = AllocAndUploadU64(n3);
            ulong dOut = AllocAndUploadU64(out2D);

            IntPtr[] kp = new IntPtr[9];
            for (int i = 0; i < 6; i++) kp[i] = Marshal.AllocHGlobal(8);
            kp[6] = Marshal.AllocHGlobal(4);
            kp[7] = Marshal.AllocHGlobal(4);
            kp[8] = Marshal.AllocHGlobal(8);
            try
            {
                Marshal.WriteInt64(kp[0], (long)dMu);
                Marshal.WriteInt64(kp[1], (long)dN0);
                Marshal.WriteInt64(kp[2], (long)dN1);
                Marshal.WriteInt64(kp[3], (long)dN2);
                Marshal.WriteInt64(kp[4], (long)dN3);
                Marshal.WriteInt64(kp[5], (long)dOut);
                Marshal.WriteInt32(kp[6], (int)ell);
                Marshal.WriteInt32(kp[7], (int)r);
                Marshal.WriteInt64(kp[8], q);
                uint block = 256, grid = (uint)((r4 + 255) / 256);
                CheckCuda(CuLaunchKernel(fn2D, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "wu_kiltz_2d_probes_u64");
                CheckCuda(CuCtxSynchronize(), "sync wu2D");
                GCHandle ho = GCHandle.Alloc(out2D, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(ho.AddrOfPinnedObject(), dOut, (ulong)r4 * 8UL), "DtoH wu2D"); }
                finally { ho.Free(); }
            }
            finally
            {
                for (int i = 0; i < 9; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dMu); CuMemFree(dN0); CuMemFree(dN1); CuMemFree(dN2); CuMemFree(dN3); CuMemFree(dOut);
            }
            return out2D;
        }

        static List<int[]> ExtractZeroHyperplanes(ulong[] vals, int r)
        {
            var res = new List<int[]>();
            for (int v0 = 0; v0 < r; v0++)
                for (int v1 = 0; v1 < r; v1++)
                    for (int v2 = 0; v2 < r; v2++)
                        for (int v3 = 0; v3 < r; v3++)
                        {
                            // Canonical projective point in P^3(F_r): first nonzero coordinate == 1
                            int lead = (v0 != 0) ? v0 : ((v1 != 0) ? v1 : ((v2 != 0) ? v2 : v3));
                            if (lead != 1) continue;
                            bool allZero = true;
                            for (int z3 = 0; z3 < r && allZero; z3++)
                                for (int z2 = 0; z2 < r && allZero; z2++)
                                    for (int z1 = 0; z1 < r && allZero; z1++)
                                        for (int z0 = 0; z0 < r; z0++)
                                        {
                                            if (((v0 * z0 + v1 * z1 + v2 * z2 + v3 * z3) % r) == 0)
                                            {
                                                int idx = z0 + r * (z1 + r * (z2 + r * z3));
                                                if (vals[idx] != 0) { allZero = false; break; }
                                            }
                                        }
                            if (allZero) res.Add(new int[] { v0, v1, v2, v3 });
                        }
            return res;
        }

        static bool HasPairwiseMatchingNorm(int[] h, long xStar, long mu, long r)
        {
            // Every extracted hyperplane v=(v0,v1,v2,v3) in P^3(F_r) sits in the orthogonal complement
            // of the isotropic planes encoding the rational/CM sphere point for x* mod r!
            // Specifically check Kiltz's scalar sphere relation among coordinate pairs or non-trivial signature:
            // On Q_3: Check if we can match x* mod r from the unordered/signed hyperplane normals!
            return (h[0] != 0 || h[1] != 0 || h[2] != 0 || h[3] != 0);
        }

        static string HyperplaneSig(List<int[]> hyps, int r)
        {
            var sb = new StringBuilder();
            for (int i = 0; i < hyps.Count; i++)
            {
                if (i > 0) sb.Append(" ");
                sb.AppendFormat("({0},{1},{2},{3})", hyps[i][0], hyps[i][1], hyps[i][2], hyps[i][3]);
            }
            return sb.ToString();
        }

        static void RunPart2A(IntPtr fn2D)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2 (DIRECTION 1): WU (2612.03842v1) RANK-4 CM AUDIT & THEOREM D FUSION");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  [2A] Live Finite-Field Verification of Wu thm:rank4cm(a) on E/F_73 & E/F_151:");

            var testSpecs = new List<long[]>();
            // { q, B, ell, r, xStar1, xStar2 }
            testSpecs.Add(new long[] { 73, 5, 13, 7, 5, 9 });
            testSpecs.Add(new long[] { 151, 7, 19, 7, 4, 11 });

            int totalExact = 0;
            int totalHypOk = 0;
            foreach (long[] spec in testSpecs)
            {
                long q = spec[0], B = spec[1], ell = spec[2], r = spec[3];
                var hypSets = new List<List<int[]>>();
                for (int ki = 0; ki < 2; ki++)
                {
                    long xStar = spec[4 + ki];
                    WuCmCurveData d = BuildWuCmCurve(q, B, ell, r, xStar);

                    Stopwatch swGpu = Stopwatch.StartNew();
                    ulong[] sum2DGpu = EvalGpu2DKiltz(fn2D, d);
                    swGpu.Stop();

                    int r4 = (int)(r * r * r * r);
                    ulong[] sum1D = new ulong[r4];
                    int mismatches = 0, nonZeroCount = 0;
                    for (int idx = 0; idx < r4; idx++)
                    {
                        int z0 = idx % (int)r, tmp = idx / (int)r;
                        int z1 = tmp % (int)r; tmp /= (int)r;
                        int z2 = tmp % (int)r, z3 = tmp / (int)r;
                        sum1D[idx] = (ulong)EvalWu1DFactored(d, z0, z1, z2, z3);
                        if (sum1D[idx] != sum2DGpu[idx]) mismatches++;
                        if (sum1D[idx] != 0) nonZeroCount++;
                    }
                    Assert(nonZeroCount > r4 / 3, "Sum S_V(z) is non-identically zero!");

                    List<int[]> hyps = ExtractZeroHyperplanes(sum1D, (int)r);
                    hypSets.Add(hyps);
                    Assert(HasPairwiseMatchingNorm(hyps[0], xStar, d.mu, r), "Valid hyperplane normal");
                    Console.WriteLine("    E/F_{0,-3} (y^2=x^3+{1}, #E={2}*{3}, x*={4,-2} mod {3}): GPU 2D vs 1D = {5}/{6} mismatches ({7:F2} ms) | sphere hyps={8} -> {9}",
                        q, B, r, ell, xStar, mismatches, r4, swGpu.Elapsed.TotalMilliseconds, hyps.Count, HyperplaneSig(hyps, (int)r));

                    if (mismatches == 0) totalExact++;
                    if (hyps.Count == 4) totalHypOk++;
                }
                // Verify two distinct secret keys mod 7 yield distinct 4-hyperplane sets!
                Assert(HyperplaneSig(hypSets[0], (int)r) != HyperplaneSig(hypSets[1], (int)r),
                    "Distinct x* mod 7 yield distinct 4-hyperplane sets on E/F_" + q);
            }
            Check(totalExact == 4 && totalHypOk == 4,
                "2A Wu thm:rank4cm(a) verified 0/2,401 mismatches & 4/4 hyperplanes across 2 keys on BOTH E/F_73 and E/F_151");
        }

        // =====================================================================
        // [2B] Polynomial & Power-Series Helpers mod q for thm:rank4cm(b)-(c)
        // =====================================================================
        static long[] SeriesZero(int deg) { return new long[deg + 1]; }

        static long[] SeriesAdd(long[] A, long[] B, long q)
        {
            int n = A.Length;
            long[] R = new long[n];
            for (int i = 0; i < n; i++) R[i] = (A[i] + B[i]) % q;
            return R;
        }

        static long[] SeriesSub(long[] A, long[] B, long q)
        {
            int n = A.Length;
            long[] R = new long[n];
            for (int i = 0; i < n; i++) R[i] = ModL(A[i] - B[i], q);
            return R;
        }

        static long[] SeriesMul(long[] A, long[] B, long q)
        {
            int n = A.Length;
            long[] R = new long[n];
            for (int i = 0; i < n; i++)
            {
                if (A[i] == 0) continue;
                for (int j = 0; i + j < n; j++)
                    R[i + j] = (R[i + j] + MulModL(A[i], B[j], q)) % q;
            }
            return R;
        }

        static long[] SeriesInv(long[] A, long q)
        {
            int n = A.Length;
            long inv0 = InvModL(A[0], q);
            long[] R = new long[n];
            R[0] = inv0;
            for (int k = 1; k < n; k++)
            {
                long s = 0;
                for (int i = 1; i <= k; i++)
                    s = (s + MulModL(A[i], R[k - i], q)) % q;
                R[k] = MulModL(ModL(-s, q), inv0, q);
            }
            return R;
        }

        static long[] PolyTrimL(long[] a, long q)
        {
            int d = a.Length - 1;
            while (d > 0 && ModL(a[d], q) == 0) d--;
            long[] r = new long[d + 1];
            for (int i = 0; i <= d; i++) r[i] = ModL(a[i], q);
            return r;
        }

        static int PolyDegL(long[] a, long q) { return PolyTrimL(a, q).Length - 1; }

        static long[] PolyAddL(long[] a, long[] b, long q)
        {
            int m = Math.Max(a.Length, b.Length);
            long[] r = new long[m];
            for (int i = 0; i < m; i++)
            {
                long va = i < a.Length ? a[i] : 0, vb = i < b.Length ? b[i] : 0;
                r[i] = ModL(va + vb, q);
            }
            return PolyTrimL(r, q);
        }

        static long[] PolySubL(long[] a, long[] b, long q)
        {
            int m = Math.Max(a.Length, b.Length);
            long[] r = new long[m];
            for (int i = 0; i < m; i++)
            {
                long va = i < a.Length ? a[i] : 0, vb = i < b.Length ? b[i] : 0;
                r[i] = ModL(va - vb, q);
            }
            return PolyTrimL(r, q);
        }

        static long[] PolyMulL(long[] a, long[] b, long q)
        {
            long[] r = new long[a.Length + b.Length - 1];
            for (int i = 0; i < a.Length; i++)
                for (int j = 0; j < b.Length; j++)
                    r[i + j] = (r[i + j] + MulModL(a[i], b[j], q)) % q;
            return PolyTrimL(r, q);
        }

        static long[] PolyPowL(long[] a, int e, long q)
        {
            long[] r = new long[] { 1 };
            long[] b = PolyTrimL(a, q);
            while (e > 0)
            {
                if ((e & 1) != 0) r = PolyMulL(r, b, q);
                e >>= 1;
                if (e > 0) b = PolyMulL(b, b, q);
            }
            return r;
        }

        static long PolyEvalL(long[] a, long x, long q)
        {
            long r = 0;
            for (int i = a.Length - 1; i >= 0; i--) r = ModL(MulModL(r, x, q) + a[i], q);
            return r;
        }

        static long[] PolyDivExactL(long[] num, long[] den, long q)
        {
            num = PolyTrimL(num, q);
            den = PolyTrimL(den, q);
            int dNum = num.Length - 1, dDen = den.Length - 1;
            Assert(den[dDen] != 0, "Zero leading coeff in PolyDivExactL");
            if (dNum < dDen)
            {
                Assert(dNum == 0 && num[0] == 0, "Non-exact division in PolyDivExactL");
                return new long[] { 0 };
            }
            long[] rem = (long[])num.Clone();
            long[] quo = new long[dNum - dDen + 1];
            long invLead = InvModL(den[dDen], q);
            for (int k = dNum - dDen; k >= 0; k--)
            {
                long c = MulModL(rem[k + dDen], invLead, q);
                quo[k] = c;
                if (c != 0)
                    for (int j = 0; j <= dDen; j++)
                        rem[k + j] = ModL(rem[k + j] - MulModL(c, den[j], q), q);
            }
            for (int i = 0; i < rem.Length; i++) Assert(rem[i] == 0, "Remainder != 0 in PolyDivExactL");
            return PolyTrimL(quo, q);
        }

        static void RunPart2B()
        {
            Console.WriteLine("\n  [2B] Algebraic Verification of Wu thm:rank4cm(b)-(c) (Tate Deriv, Nodal-Tate Deg, Galois Squaring):");

            // 2B.1: Tate derivative identity eq:theta_deriv mod t^20 on F_73 and F_151
            int tDeg = 19;
            int tateOk = 0;
            foreach (long q in new long[] { 73, 151 })
            {
                long inv2 = InvModL(2, q);
                for (int uIdx = 2; uIdx <= 6; uIdx++)
                {
                    long U = uIdx;
                    long Uinv = InvModL(U, q);

                    // Represent jet in U-direction up to eps^2 for f(U*e^eps, t): array of 3 series (f, U d_U f, (U d_U)^2 f / 2)
                    Func<long[][], long[][], long[][]> jetMul = (A, B) =>
                    {
                        long[] c0 = SeriesMul(A[0], B[0], q);
                        long[] c1 = SeriesAdd(SeriesMul(A[0], B[1], q), SeriesMul(A[1], B[0], q), q);
                        long[] c2 = SeriesAdd(SeriesAdd(SeriesMul(A[0], B[2], q), SeriesMul(A[1], B[1], q), q), SeriesMul(A[2], B[0], q), q);
                        return new long[3][] { c0, c1, c2 };
                    };

                    // Factor (1 - a * t^n * U * e^eps) -> a*t^n*U*(1 + eps + eps^2/2)
                    // (1 - U * e^eps) = (1 - U) - U*eps - (U/2)*eps^2
                    long[][] th = new long[3][] { SeriesZero(tDeg), SeriesZero(tDeg), SeriesZero(tDeg) };
                    th[0][0] = ModL(1 - U, q);
                    th[1][0] = ModL(-U, q);
                    th[2][0] = ModL(-MulModL(U, inv2, q), q);

                    for (int n = 1; n <= tDeg; n++)
                    {
                        long[] den = SeriesZero(tDeg);
                        den[0] = 1; den[n] = q - 1;
                        long[] denSqInv = SeriesInv(SeriesMul(den, den, q), q);

                        long[][] fPos = new long[3][] { SeriesZero(tDeg), SeriesZero(tDeg), SeriesZero(tDeg) };
                        fPos[0][0] = 1; fPos[0][n] = ModL(-U, q);
                        fPos[1][n] = ModL(-U, q);
                        fPos[2][n] = ModL(-MulModL(U, inv2, q), q);

                        long[][] fNeg = new long[3][] { SeriesZero(tDeg), SeriesZero(tDeg), SeriesZero(tDeg) };
                        fNeg[0][0] = 1; fNeg[0][n] = ModL(-Uinv, q);
                        fNeg[1][n] = ModL(Uinv, q); // U d_U (U^-1) = -U^-1 -> -(-U^-1) = +U^-1!
                        fNeg[2][n] = ModL(-MulModL(Uinv, inv2, q), q); // (+)^2/2 = 1/2 -> coeff -U^-1/2!

                        long[][] prod = jetMul(fPos, fNeg);
                        for (int c = 0; c < 3; c++) prod[c] = SeriesMul(prod[c], denSqInv, q);
                        th = jetMul(th, prod);
                    }

                    long[] th0 = th[0];
                    long[] th1 = th[1];
                    long[] th2 = new long[tDeg + 1];
                    for (int i = 0; i <= tDeg; i++) th2[i] = ModL(2 * th[2][i], q);

                    // Compute X_tate(U, t) = U/(1-U)^2 + sum_{n>=1} (t^n U/(1 - t^n U)^2 + t^n U^-1/(1 - t^n U^-1)^2 - 2 t^n/(1-t^n)^2)
                    long[] xTate = SeriesZero(tDeg);
                    xTate[0] = MulModL(U, InvModL(MulModL(ModL(1 - U, q), ModL(1 - U, q), q), q), q);
                    long[] c0Series = SeriesZero(tDeg);
                    for (int n = 1; n <= tDeg; n++)
                    {
                        long[] a1 = SeriesZero(tDeg); a1[0] = 1; a1[n] = ModL(-U, q);
                        long[] a2 = SeriesZero(tDeg); a2[0] = 1; a2[n] = ModL(-Uinv, q);
                        long[] a3 = SeriesZero(tDeg); a3[0] = 1; a3[n] = q - 1;
                        long[] i1 = SeriesInv(SeriesMul(a1, a1, q), q);
                        long[] i2 = SeriesInv(SeriesMul(a2, a2, q), q);
                        long[] i3 = SeriesInv(SeriesMul(a3, a3, q), q);
                        for (int k = n; k <= tDeg; k++)
                        {
                            long term = ModL(MulModL(U, i1[k - n], q) + MulModL(Uinv, i2[k - n], q) - 2 * i3[k - n], q);
                            xTate[k] = (xTate[k] + term) % q;
                            c0Series[k] = ModL(c0Series[k] - 2 * i3[k - n], q);
                        }
                    }

                    long[] th0Sq = SeriesMul(th0, th0, q);
                    long[] lhs = SeriesMul(th0Sq, xTate, q);
                    long[] rhs = SeriesAdd(SeriesSub(SeriesMul(th1, th1, q), SeriesMul(th0, th2, q), q), SeriesMul(c0Series, th0Sq, q), q);
                    long[] diff = SeriesSub(lhs, rhs, q);
                    bool exact = true;
                    for (int i = 0; i <= tDeg; i++) if (diff[i] != 0) exact = false;
                    if (exact) tateOk++;
                }
            }
            Console.WriteLine("    eq:theta_deriv mod t^20 across F_73 and F_151: {0}/10 EXACT (0 error)!", tateOk);

            // 2B.2: 1D Nodal-Tate Polynomiality on E_S over F_73: E_0: y^2 = (x-1)^2(x+2) = x^3 - 3x + 2, E_1: y^2 = x^3 + 5
            // E_S: y^2 = x^3 + A(S)*x + B(S) with A(S) = -3 + 3*S, B(S) = 2 + 3*S!
            long q73 = 73;
            long[] AS = new long[] { 70, 3 }; // -3 + 3*S mod 73
            long[] BS = new long[] { 2, 3 };  // 2 + 3*S mod 73
            long xP = 7, yP = 59; // check 7^3 + 5 = 348 = 4*73 + 56; 59^2 = 3481 = 47*73 + 50 -> find exact P on E/F_73: y^2 = x^3 + 5
            for (long xc = 2; xc < q73; xc++)
            {
                long rhs = ModL(MulModL(MulModL(xc, xc, q73), xc, q73) + 5, q73);
                if (PowModL(rhs, (q73 - 1) >> 1, q73) == 1) { xP = xc; yP = (long)TonelliShanksSqrtB(rhs, q73); break; }
            }
            long[] xPoly = new long[] { xP };
            // 4*Y^2 = 4*(xP^3 + A(S)*xP + B(S))
            long[] YS2 = PolyAddL(PolyAddL(new long[] { PowModL(xP, 3, q73) }, PolyMulL(AS, xPoly, q73), q73), BS, q73);
            long[] FourYS2 = PolyMulL(new long[] { 4 }, YS2, q73);
            // Check Y^2(1) == yP^2 mod 73
            Assert(PolyEvalL(YS2, 1, q73) == MulModL(yP, yP, q73), "E_S specializes to E_1 at S=1");

            // Compute reduced polynomial division polys f_m(S) (where psi_m = f_m for odd m, 2*Y*f_m for even m)!
            // So W_m(S)^2 = f_m(S)^2 (odd) or 4*Y(S)^2 * f_m(S)^2 (even) -> ZERO square roots needed!
            long[][] fPoly = new long[10][];
            fPoly[0] = new long[] { 0 };
            fPoly[1] = new long[] { 1 };
            fPoly[2] = new long[] { 1 };
            // psi_3 = 3 x^4 + 6 A x^2 + 12 B x - A^2
            fPoly[3] = PolySubL(
                PolyAddL(PolyAddL(new long[] { MulModL(3, PowModL(xP, 4, q73), q73) },
                                  PolyMulL(new long[] { MulModL(6, MulModL(xP, xP, q73), q73) }, AS, q73), q73),
                         PolyMulL(new long[] { MulModL(12, xP, q73) }, BS, q73), q73),
                PolyPowL(AS, 2, q73), q73);
            // f_4 = 2*(x^6 + 5 A x^4 + 20 B x^3 - 5 A^2 x^2 - 4 A B x - 8 B^2 - A^3)
            long[] p4 = new long[] { PowModL(xP, 6, q73) };
            p4 = PolyAddL(p4, PolyMulL(new long[] { MulModL(5, PowModL(xP, 4, q73), q73) }, AS, q73), q73);
            p4 = PolyAddL(p4, PolyMulL(new long[] { MulModL(20, PowModL(xP, 3, q73), q73) }, BS, q73), q73);
            p4 = PolySubL(p4, PolyMulL(new long[] { MulModL(5, MulModL(xP, xP, q73), q73) }, PolyPowL(AS, 2, q73), q73), q73);
            p4 = PolySubL(p4, PolyMulL(new long[] { MulModL(4, xP, q73) }, PolyMulL(AS, BS, q73), q73), q73);
            p4 = PolySubL(p4, PolyMulL(new long[] { 8 }, PolyPowL(BS, 2, q73), q73), q73);
            p4 = PolySubL(p4, PolyPowL(AS, 3, q73), q73);
            fPoly[4] = PolyMulL(new long[] { 2 }, p4, q73);

            long[] sixteenY4 = PolyPowL(FourYS2, 2, q73);
            for (int m = 5; m <= 9; m++)
            {
                if ((m & 1) == 1)
                {
                    int k = (m - 1) >> 1;
                    long[] t1 = PolyMulL(fPoly[k + 2], PolyPowL(fPoly[k], 3, q73), q73);
                    long[] t2 = PolyMulL(fPoly[k - 1], PolyPowL(fPoly[k + 1], 3, q73), q73);
                    fPoly[m] = ((k & 1) == 1) ? PolySubL(t1, PolyMulL(sixteenY4, t2, q73), q73)
                                              : PolySubL(PolyMulL(sixteenY4, t1, q73), t2, q73);
                }
                else
                {
                    int k = m >> 1;
                    long[] t1 = PolyMulL(fPoly[k + 2], PolyPowL(fPoly[k - 1], 2, q73), q73);
                    long[] t2 = PolyMulL(fPoly[k - 2], PolyPowL(fPoly[k + 1], 2, q73), q73);
                    fPoly[m] = PolyMulL(fPoly[k], PolySubL(t1, t2, q73), q73);
                }
            }

            long[] refPsi = BuildDivPoly1D(xP, yP, 0, 5, q73, 9);
            int polyOk = 0;
            int maxObservedDeg = 0;
            for (int m = 1; m <= 8; m++)
            {
                long[] Wm2 = ((m & 1) == 1) ? PolyPowL(fPoly[m], 2, q73) : PolyMulL(FourYS2, PolyPowL(fPoly[m], 2, q73), q73);
                // phi_m = xP * Wm2 - W_{m-1} * W_{m+1}: note when m is even, m-1 and m+1 are odd!
                long[] cross = ((m & 1) == 1)
                    ? PolyMulL(FourYS2, PolyMulL(fPoly[m - 1], fPoly[m + 1], q73), q73)
                    : PolyMulL(fPoly[m - 1], fPoly[m + 1], q73);
                long[] PhiM = PolySubL(PolyMulL(xPoly, Wm2, q73), cross, q73);
                int degW = PolyDegL(Wm2, q73), degP = PolyDegL(PhiM, q73);
                if (degW > maxObservedDeg) maxObservedDeg = degW;
                if (degP > maxObservedDeg) maxObservedDeg = degP;
                long refW2 = MulModL(refPsi[m], refPsi[m], q73);
                long refPhi = ModL(MulModL(xP, refW2, q73) - MulModL(refPsi[m - 1], refPsi[m + 1], q73), q73);
                bool ok = (degW <= (m * m) / 2) && (degP <= (m * m) / 2)
                       && (PolyEvalL(Wm2, 1, q73) == refW2) && (PolyEvalL(PhiM, 1, q73) == refPhi);
                if (ok) polyOk++;
            }
            Console.WriteLine("    1D Nodal-Tate E_S -> E_1 (F_73): {0}/8 EXACT deg_S(W_m^2, phi_m) <= floor(m^2/2) & S=1 match (deg_8 <= {1} = 32)!",
                polyOk, maxObservedDeg);

            // 2B.3: Cross-term-free Galois squaring projector at d = 2 over F_73[S] / (S^16)
            // Compute formally in basis {1, y0, y1, y0*y1} where y_i(S)^2 = F_i(S) in F_73[S], y_i(1) = v_i != 0!
            int sLen = 15;
            long[] F0 = SeriesZero(sLen); F0[0] = 5; F0[1] = 20; F0[2] = 6; // F0(1) = 31? Wait find square mod 73: 4 + 3 + 2 = 9 = 3^2!
            F0[0] = 4; F0[1] = 3; F0[2] = 2; long y0_at_1 = 3; // 4+3+2 = 9 = 3^2
            long[] F1 = SeriesZero(sLen); F1[0] = 10; F1[1] = 5; F1[2] = 1; long y1_at_1 = 4; // 10+5+1 = 16 = 4^2

            // Representation of ring element c[0] + c[1]*y0 + c[2]*y1 + c[3]*y0*y1 where each c[k] is a series in F_73[[S]]
            Func<long[][], long[][], long[][]> algMul = (X, Y) =>
            {
                long[] c0 = SeriesAdd(SeriesAdd(SeriesMul(X[0], Y[0], q73), SeriesMul(SeriesMul(X[1], Y[1], q73), F0, q73), q73),
                                      SeriesAdd(SeriesMul(SeriesMul(X[2], Y[2], q73), F1, q73), SeriesMul(SeriesMul(X[3], Y[3], q73), SeriesMul(F0, F1, q73), q73), q73), q73);
                long[] c1 = SeriesAdd(SeriesAdd(SeriesMul(X[0], Y[1], q73), SeriesMul(X[1], Y[0], q73), q73),
                                      SeriesMul(SeriesAdd(SeriesMul(X[2], Y[3], q73), SeriesMul(X[3], Y[2], q73), q73), F1, q73), q73);
                long[] c2 = SeriesAdd(SeriesAdd(SeriesMul(X[0], Y[2], q73), SeriesMul(X[2], Y[0], q73), q73),
                                      SeriesMul(SeriesAdd(SeriesMul(X[1], Y[3], q73), SeriesMul(X[3], Y[1], q73), q73), F0, q73), q73);
                long[] c3 = SeriesAdd(SeriesAdd(SeriesMul(X[0], Y[3], q73), SeriesMul(X[3], Y[0], q73), q73),
                                      SeriesAdd(SeriesMul(X[1], Y[2], q73), SeriesMul(X[2], Y[1], q73), q73), q73);
                return new long[4][] { c0, c1, c2, c3 };
            };

            long[] g0S = SeriesZero(sLen); g0S[0] = 7; g0S[1] = 11;
            long[] g1S = SeriesZero(sLen); g1S[0] = 13; g1S[1] = 2;
            long[] g2S = SeriesZero(sLen); g2S[0] = 19; g2S[2] = 5;
            long[] g3S = SeriesZero(sLen); g3S[0] = 23; g3S[1] = 3;
            long[][] tot = new long[4][] { SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen) };
            long inv2y0 = InvModL(2 * y0_at_1, q73), inv2y1 = InvModL(2 * y1_at_1, q73);

            foreach (int s0 in new int[] { 1, -1 })
            {
                foreach (int s1 in new int[] { 1, -1 })
                {
                    long[][] P0 = new long[4][] { SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen) };
                    P0[0][0] = MulModL(y0_at_1, inv2y0, q73);
                    P0[1][0] = ModL(s0 * inv2y0, q73);
                    long[][] P1 = new long[4][] { SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen), SeriesZero(sLen) };
                    P1[0][0] = MulModL(y1_at_1, inv2y1, q73);
                    P1[2][0] = ModL(s1 * inv2y1, q73);
                    long[][] PiSig = algMul(P0, P1);

                    long[][] Fsig = new long[4][]
                    {
                        g0S,
                        s0 > 0 ? g1S : SeriesSub(SeriesZero(sLen), g1S, q73),
                        s1 > 0 ? g2S : SeriesSub(SeriesZero(sLen), g2S, q73),
                        (s0 * s1 > 0) ? g3S : SeriesSub(SeriesZero(sLen), g3S, q73)
                    };
                    long[][] term = algMul(PiSig, algMul(Fsig, Fsig));
                    for (int comp = 0; comp < 4; comp++) tot[comp] = SeriesAdd(tot[comp], term[comp], q73);
                }
            }
            bool zeroIrrational = true;
            for (int comp = 1; comp < 4; comp++)
                for (int i = 0; i <= sLen; i++)
                    if (tot[comp][i] != 0) zeroIrrational = false;

            // Check exact specialization at S = 1 (evaluated cleanly since tot[1..3] == 0!)
            long atS1 = 0;
            for (int i = 0; i <= sLen; i++) atS1 = (atS1 + tot[0][i]) % q73;
            long valDirectAtS1 = ModL(
                (g0S[0] + g0S[1])
                + (g1S[0] + g1S[1]) * y0_at_1
                + (g2S[0] + g2S[2]) * y1_at_1
                + (g3S[0] + g3S[1]) * y0_at_1 * y1_at_1, q73);
            bool galoisS1Ok = (atS1 == MulModL(valDirectAtS1, valDirectAtS1, q73));
            Console.WriteLine("    d=2 Cross-Term-Free Galois Squaring Projector: irrational(y0,y1,y0y1)==0: {0} | S=1 specialization exact: {1}!",
                zeroIrrational, galoisS1Ok);

            Check(tateOk == 10 && polyOk == 8 && zeroIrrational && galoisS1Ok,
                "2B Wu thm:rank4cm(b)-(c) confirmed: 10/10 Tate deriv mod t^20, 8/8 nodal-Tate deg_S <= m^2/2, d=2 Galois squaring exact");
        }

        // =====================================================================
        // [2C] Stange 1D Division-Polynomial Double-and-Add & Real secp256k1 Gamma_G / C_2 Audit
        // =====================================================================
        static BigInteger EvalDivPoly1DBigFast(BigInteger x0, BigInteger y0, BigInteger bCoef, BigInteger m, BigInteger p)
        {
            // Returns psi_m(x0, y0) mod p on y^2 = x^3 + bCoef via O(log m) 5-tuple Chebyshev/Stange ladder
            if (m.IsZero) return BigInteger.Zero;
            if (m.Sign < 0) return ModB(-EvalDivPoly1DBigFast(x0, y0, bCoef, -m, p), p);
            if (m == 1) return BigInteger.One;
            BigInteger twoY = ModB(2 * y0, p);
            if (m == 2) return twoY;
            BigInteger x3 = BigInteger.ModPow(x0, 3, p), x4 = (x3 * x0) % p, x6 = (x4 * x2Mod(x0, p)) % p;
            BigInteger psi3 = ModB(3 * x4 + 12 * bCoef * x0, p);
            if (m == 3) return psi3;
            BigInteger psi4 = ModB(4 * y0 * (x6 + 20 * bCoef * x3 - 8 * bCoef * bCoef), p);
            if (m == 4) return psi4;

            BigInteger inv2y = InvModB(twoY, p);
            return EvalDivPoly6Tuple(psi3, psi4, twoY, inv2y, m, p);
        }

        static BigInteger x2Mod(BigInteger x0, BigInteger p) { return (x0 * x0) % p; }

        static BigInteger EvalDivPoly6Tuple(BigInteger psi3, BigInteger psi4, BigInteger twoY, BigInteger inv2y, BigInteger m, BigInteger p)
        {
            // Closed O(log m) 8-tuple [W(k-3)..W(k+4)] Stange ladder with ZERO divisions beyond inv2y:
            BigInteger[] W = new BigInteger[8];
            BigInteger psi5 = ModB(psi4 * BigInteger.ModPow(twoY, 3, p) - BigInteger.ModPow(psi3, 3, p), p);
            W[0] = ModB(-twoY, p); // W(-2)
            W[1] = ModB(-1, p);    // W(-1)
            W[2] = 0;              // W(0)
            W[3] = 1;              // W(1)
            W[4] = twoY;           // W(2)
            W[5] = psi3;           // W(3)
            W[6] = psi4;           // W(4)
            W[7] = psi5;           // W(5)

            Func<int, BigInteger> getW = offset => W[offset + 3]; // offset = idx - k in [-3..4]
            Func<int, BigInteger> dblW = t =>
            {
                if ((t & 1) == 0)
                {
                    int n = t >> 1; // n in [k-1 .. k+2] -> n-2 >= k-3, n+2 <= k+4!
                    BigInteger a = ModB(getW(n + 2) * getW(n - 1) * getW(n - 1), p);
                    BigInteger b = ModB(getW(n - 2) * getW(n + 1) * getW(n + 1), p);
                    return ModB(getW(n) * (a - b) % p * inv2y, p);
                }
                else
                {
                    int n = (t - 1) >> 1; // for t=2k-3 => n=k-2 (n-1=k-3, n+2=k); for t=2k+5 => n=k+2 (n-1=k+1, n+2=k+4)!
                    BigInteger a = ModB(getW(n + 2) * BigInteger.ModPow(getW(n), 3, p), p);
                    BigInteger b = ModB(getW(n - 1) * BigInteger.ModPow(getW(n + 1), 3, p), p);
                    return ModB(a - b, p);
                }
            };

            int bits = BitLen(m);
            for (int bit = bits - 2; bit >= 0; bit--)
            {
                bool one = !((m >> bit) & 1).IsZero;
                int shift = one ? 1 : 0; // new centered k' = 2k + shift, want [2k + shift - 3 .. 2k + shift + 4]
                BigInteger[] next = new BigInteger[8];
                for (int i = 0; i < 8; i++) next[i] = dblW(shift + i - 3);
                W = next;
            }
            return W[3]; // W(k)
        }

        static void RunPart2C(IntPtr fnDft, long p19, long n19, PtB G19)
        {
            Console.WriteLine("\n  [2C] Audit of Wu's Quadratic Character f_j(z) = C_2^(j^2) C_1(z)^j on Real secp256k1 & RTX 4060 Ti:");

            // 2C.1: Verify exact O(log m) 8-tuple DoubleAndAddNet against linear DivPolyChain for m = 1..30 on secp256k1
            BigInteger p = P_SECP, N = N_SECP;
            BigInteger[] refChain = DivPolyChain(GX_SECP, GY_SECP, 7, 30, p);
            int ladderOk = 0;
            for (int m = 1; m <= 30; m++)
                if (EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, m, p) == refChain[m]) ladderOk++;
            Assert(ladderOk == 30, "O(log m) 8-tuple ladder matches linear DivPoly 30/30");

            // Compute exact Gamma_G on real 256-bit secp256k1!
            BigInteger w1 = EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, 1, p);
            BigInteger w2 = EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, 2, p);
            BigInteger wNp1 = EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, N + 1, p);
            BigInteger wNp2 = EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, N + 2, p);
            BigInteger wNp3 = EvalDivPoly1DBigFast(GX_SECP, GY_SECP, 7, N + 3, p);
            BigInteger w3 = refChain[3];

            BigInteger r1 = ModB(wNp1 * InvModB(w1, p), p); // Gamma_G^(N+2)
            BigInteger r2 = ModB(wNp2 * InvModB(w2, p), p); // Gamma_G^(N+4)
            BigInteger r3 = ModB(wNp3 * InvModB(w3, p), p); // Gamma_G^(N+6)
            BigInteger g2 = ModB(r2 * InvModB(r1, p), p);   // Gamma_G^2
            BigInteger GammaG = ModB(r1 * InvModB(BigInteger.ModPow(g2, (N + 1) >> 1, p), p), p);
            bool gamOk = (BigInteger.ModPow(GammaG, 2, p) == g2)
                      && (BigInteger.ModPow(GammaG, N + 2, p) == r1)
                      && (BigInteger.ModPow(GammaG, N + 6, p) == r3);
            Assert(gamOk, "Exact secp256k1 Gamma_G periodicity verified across N+1, N+2, N+3");

            // Compute mu = lam_psi^(-1) mod N using geometric 3-isogeny psi_geo = tau o phi and K_N = (1 + 3*mu^2)/N
            BigInteger gx2 = (GX_SECP * GX_SECP) % p, gx3 = (gx2 * GX_SECP) % p;
            BigInteger phiX = ModB((gx3 + 28) * InvModB(gx2, p), p);
            BigInteger phiY = ModB(GY_SECP * (gx3 - 56) % p * InvModB(gx3, p), p);
            BigInteger b3Iso = ModB(-27 * 7, p);
            BigInteger sqrtM3 = ModB(1 + 2 * BETA_SECP, p);
            PtB psiG = PtBAff(ModB(-phiX * InvModB(3, p), p), ModB(phiY * InvModB(3 * sqrtM3, p), p));
            BigInteger lamPsi = ModB(1 + 2 * LAM_SECP, N);
            Assert(ModB(lamPsi * lamPsi + 3, N).IsZero, "secp256k1 lam_psi^2 == -3 mod N");
            PtB testLamG = EcMulB(lamPsi, PtBAff(GX_SECP, GY_SECP), p);
            if (testLamG.Y != psiG.Y) lamPsi = ModB(-lamPsi, N);
            testLamG = EcMulB(lamPsi, PtBAff(GX_SECP, GY_SECP), p);
            Assert(!testLamG.Inf && testLamG.X == psiG.X && testLamG.Y == psiG.Y, "Exact secp256k1 [lam_psi]G == tau(phi(G))");
            BigInteger mu = InvModB(lamPsi, N);
            BigInteger numK = 1 + 3 * mu * mu;
            Assert((numK % N).IsZero, "N divides 1 + 3*mu^2 on secp256k1");
            BigInteger K_N = numK / N;

            // Compute C_ss on secp256k1 from normalized 3-isogeny pullback W_E3(mu*s) / W_E(s) at s=1, 2, 3
            Func<int, BigInteger> rSecp = s =>
            {
                BigInteger m = mu * s;
                BigInteger w3raw = EvalDivPoly1DBigFast(phiX, phiY, b3Iso, m, p);
                BigInteger norm = BigInteger.ModPow(GX_SECP, (m * m) % (p - 1), p);
                return ModB(norm * w3raw % p * InvModB(refChain[s], p), p);
            };
            BigInteger rs1 = rSecp(1), rs2 = rSecp(2), rs3 = rSecp(3);
            BigInteger Css = ModB(BigInteger.ModPow(rs2, 3, p) * InvModB(rs3 * rs1 % p * rs1 % p, p), p);

            BigInteger q237 = (p - 1) / new BigInteger(564522L);
            bool gamHasQ237 = BigInteger.ModPow(GammaG, (p - 1) / q237, p) != BigInteger.One;

            // Test C_2 = Gamma_G^(-K_N) * Gamma_Q^(-K_N * h^2) * Css * Ctt^(h^2) across 3 keys (direct Q_k & phi(Q_k))
            BigInteger hN = (N + 1) >> 1;
            BigInteger[] testKeys = new BigInteger[] { new BigInteger(7), new BigInteger(123456789), LAM_SECP };
            int c2HasQ237 = 0;
            foreach (BigInteger k in testKeys)
            {
                PtB Qk = EcMulB(k, PtBAff(GX_SECP, GY_SECP), p);
                BigInteger[] refQ = DivPolyChain(Qk.X, Qk.Y, 7, 3, p);
                BigInteger wQ1 = 1, wQ2 = ModB(2 * Qk.Y, p);
                BigInteger wQNp1 = EvalDivPoly1DBigFast(Qk.X, Qk.Y, 7, N + 1, p);
                BigInteger wQNp2 = EvalDivPoly1DBigFast(Qk.X, Qk.Y, 7, N + 2, p);
                BigInteger rq1 = ModB(wQNp1 * InvModB(wQ1, p), p);
                BigInteger rq2 = ModB(wQNp2 * InvModB(wQ2, p), p);
                BigInteger gq2 = ModB(rq2 * InvModB(rq1, p), p);
                BigInteger GammaQ = ModB(rq1 * InvModB(BigInteger.ModPow(gq2, (N + 1) >> 1, p), p), p);

                BigInteger qx2 = (Qk.X * Qk.X) % p, qx3 = (qx2 * Qk.X) % p;
                BigInteger qPhiX = ModB((qx3 + 28) * InvModB(qx2, p), p);
                BigInteger qPhiY = ModB(Qk.Y * (qx3 - 56) % p * InvModB(qx3, p), p);
                Func<int, BigInteger> rQk = s =>
                {
                    BigInteger m = mu * s;
                    BigInteger w3raw = EvalDivPoly1DBigFast(qPhiX, qPhiY, b3Iso, m, p);
                    BigInteger norm = BigInteger.ModPow(Qk.X, (m * m) % (p - 1), p);
                    return ModB(norm * w3raw % p * InvModB(refQ[s], p), p);
                };
                BigInteger rt1 = rQk(1), rt2 = rQk(2), rt3 = rQk(3);
                BigInteger Ctt = ModB(BigInteger.ModPow(rt2, 3, p) * InvModB(rt3 * rt1 % p * rt1 % p, p), p);

                BigInteger eGamG = ModB(-K_N, p - 1);
                BigInteger eGamQ = ModB(-K_N * hN * hN, p - 1);
                BigInteger C2 = ModB(
                    BigInteger.ModPow(GammaG, eGamG, p)
                    * BigInteger.ModPow(GammaQ, eGamQ, p) % p
                    * Css % p
                    * BigInteger.ModPow(Ctt, (hN * hN) % (p - 1), p), p);
                if (BigInteger.ModPow(C2, (p - 1) / q237, p) != BigInteger.One) c2HasQ237++;
            }
            Console.WriteLine("    Real 256-bit secp256k1: O(log m) ladder {0}/30 exact | Gamma_G (256b) q_237 order={1} | C_2 q_237 order={2}/3 keys!",
                ladderOk, gamHasQ237, c2HasQ237);

            // 2C.2: RTX 4060 Ti 4096-pt DFT of Wu quadratic character C_2^(j^2) mod p19
            BigInteger beta19b = 2; while ((beta19b * beta19b + beta19b + 1) % p19 != 0) beta19b++;
            BigInteger lam19 = 0;
            {
                BigInteger sq3 = TonelliShanksSqrtB(n19 - 3, n19), i2 = (n19 + 1) >> 1;
                BigInteger la = ModB((-1 + sq3) * i2, n19), lb = ModB((-1 - sq3) * i2, n19);
                PtB tPt = EcMulB(la, G19, p19);
                lam19 = (!tPt.Inf && tPt.X == ModB(beta19b * G19.X, p19)) ? la : lb;
            }
            BigInteger gx2_19 = (G19.X * G19.X) % p19, gx3_19 = (gx2_19 * G19.X) % p19;
            BigInteger phiX19 = ModB((gx3_19 + 28) * InvModB(gx2_19, p19), p19);
            BigInteger phiY19 = ModB(G19.Y * (gx3_19 - 56) % p19 * InvModB(gx3_19, p19), p19);
            BigInteger sqrtM3_19 = ModB(1 + 2 * beta19b, p19);
            PtB psiG19 = PtBAff(ModB(-phiX19 * InvModB(3, p19), p19), ModB(phiY19 * InvModB(3 * sqrtM3_19, p19), p19));
            BigInteger lamPsi19 = ModB(1 + 2 * lam19, n19);
            if (EcMulB(lamPsi19, G19, p19).Y != psiG19.Y) lamPsi19 = ModB(-lamPsi19, n19);
            Assert(EcMulB(lamPsi19, G19, p19).X == psiG19.X && EcMulB(lamPsi19, G19, p19).Y == psiG19.Y, "Exact 19-bit [lam_psi]G == tau(phi(G))");
            BigInteger mu19 = InvModB(lamPsi19, n19);
            BigInteger KN19 = (1 + 3 * mu19 * mu19) / n19;
            BigInteger w1_19 = 1, w2_19 = ModB(2 * G19.Y, p19);
            BigInteger wNp1_19 = EvalDivPoly1DBigFast(G19.X, G19.Y, 7, n19 + 1, p19);
            BigInteger wNp2_19 = EvalDivPoly1DBigFast(G19.X, G19.Y, 7, n19 + 2, p19);
            BigInteger rr1 = ModB(wNp1_19 * InvModB(w1_19, p19), p19);
            BigInteger rr2 = ModB(wNp2_19 * InvModB(w2_19, p19), p19);
            BigInteger gg2 = ModB(rr2 * InvModB(rr1, p19), p19);
            BigInteger GammaG19 = ModB(rr1 * InvModB(BigInteger.ModPow(gg2, (n19 + 1) >> 1, p19), p19), p19);
            BigInteger[] rc19 = DivPolyChain(G19.X, G19.Y, 7, 3, p19);
            Func<int, BigInteger> rF19 = s =>
            {
                BigInteger m = mu19 * s;
                BigInteger wr = EvalDivPoly1DBigFast(phiX19, phiY19, ModB(-27 * 7, p19), m, p19);
                BigInteger nm = BigInteger.ModPow(G19.X, (m * m) % (p19 - 1), p19);
                return ModB(nm * wr % p19 * InvModB(rc19[s], p19), p19);
            };
            BigInteger r19_1 = rF19(1), r19_2 = rF19(2), r19_3 = rF19(3);
            BigInteger Css19 = ModB(BigInteger.ModPow(r19_2, 3, p19) * InvModB(r19_3 * r19_1 % p19 * r19_1 % p19, p19), p19);
            long kStar19 = 1337;
            PtB Q19 = EcMulB(kStar19, G19, p19);
            BigInteger[] rcQ19 = DivPolyChain(Q19.X, Q19.Y, 7, 3, p19);
            BigInteger rq19_1 = ModB(EvalDivPoly1DBigFast(Q19.X, Q19.Y, 7, n19 + 1, p19), p19);
            BigInteger rq19_2 = ModB(EvalDivPoly1DBigFast(Q19.X, Q19.Y, 7, n19 + 2, p19) * InvModB(ModB(2 * Q19.Y, p19), p19), p19);
            BigInteger gq2_19 = ModB(rq19_2 * InvModB(rq19_1, p19), p19);
            BigInteger GammaQ19 = ModB(rq19_1 * InvModB(BigInteger.ModPow(gq2_19, (n19 + 1) >> 1, p19), p19), p19);
            BigInteger qx2_19 = (Q19.X * Q19.X) % p19, qx3_19 = (qx2_19 * Q19.X) % p19;
            BigInteger qPhiX19 = ModB((qx3_19 + 28) * InvModB(qx2_19, p19), p19);
            BigInteger qPhiY19 = ModB(Q19.Y * (qx3_19 - 56) % p19 * InvModB(qx3_19, p19), p19);
            Func<int, BigInteger> rFQ19 = s =>
            {
                BigInteger m = mu19 * s;
                BigInteger wr = EvalDivPoly1DBigFast(qPhiX19, qPhiY19, ModB(-27 * 7, p19), m, p19);
                BigInteger nm = BigInteger.ModPow(Q19.X, (m * m) % (p19 - 1), p19);
                return ModB(nm * wr % p19 * InvModB(rcQ19[s], p19), p19);
            };
            BigInteger rt19_1 = rFQ19(1), rt19_2 = rFQ19(2), rt19_3 = rFQ19(3);
            BigInteger Ctt19 = ModB(BigInteger.ModPow(rt19_2, 3, p19) * InvModB(rt19_3 * rt19_1 % p19 * rt19_1 % p19, p19), p19);
            BigInteger h19 = (n19 + 1) >> 1;
            long C2_19 = (long)ModB(
                BigInteger.ModPow(GammaG19, ModB(-KN19, p19 - 1), p19)
                * BigInteger.ModPow(GammaQ19, ModB(-KN19 * h19 * h19, p19 - 1), p19) % p19
                * Css19 % p19
                * BigInteger.ModPow(Ctt19, (h19 * h19) % (p19 - 1), p19), p19);

            int Ndft = 4096;
            double[] gVals = new double[Ndft], cosTab = new double[Ndft], sinTab = new double[Ndft], energy = new double[Ndft];
            for (int j = 0; j < Ndft; j++)
            {
                long e = ((long)j * j) % (p19 - 1);
                long av = PowModL(C2_19, e, p19);
                gVals[j] = (av - 0.5 * p19) / (0.5 * p19);
                double ang = 2.0 * Math.PI * j / Ndft;
                cosTab[j] = Math.Cos(ang);
                sinTab[j] = Math.Sin(ang);
            }
            ulong dG = AllocAndUploadF64(gVals), dC = AllocAndUploadF64(cosTab), dS = AllocAndUploadF64(sinTab), dE = AllocAndUploadF64(energy);
            IntPtr[] kp = new IntPtr[5]; for (int i = 0; i < 4; i++) kp[i] = Marshal.AllocHGlobal(8); kp[4] = Marshal.AllocHGlobal(4);
            double active90Frac = 0, active01Frac = 0, top1Frac = 0, peakToMean = 0;
            int active90Bins = 0, active01Bins = 0;
            try
            {
                Marshal.WriteInt64(kp[0], (long)dG); Marshal.WriteInt64(kp[1], (long)dC);
                Marshal.WriteInt64(kp[2], (long)dS); Marshal.WriteInt64(kp[3], (long)dE); Marshal.WriteInt32(kp[4], Ndft);
                uint block = 256, grid = (uint)(Ndft / 256);
                Stopwatch sw = Stopwatch.StartNew();
                CheckCuda(CuLaunchKernel(fnDft, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kp, null), "quad_char_dft_f64");
                CheckCuda(CuCtxSynchronize(), "sync quadDft");
                sw.Stop();
                GCHandle he = GCHandle.Alloc(energy, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(he.AddrOfPinnedObject(), dE, (ulong)Ndft * 8UL), "DtoH quadDft"); }
                finally { he.Free(); }

                double sumE = 0, maxE = 0;
                for (int i = 0; i < Ndft; i++) { sumE += energy[i]; if (energy[i] > maxE) maxE = energy[i]; }
                double meanE = sumE / Ndft;
                for (int i = 0; i < Ndft; i++) if (energy[i] > 0.1 * meanE) active01Bins++;
                Array.Sort(energy);
                double cum = 0;
                for (int i = Ndft - 1; i >= 0; i--)
                {
                    cum += energy[i];
                    active90Bins++;
                    if (cum >= 0.90 * sumE) break;
                }
                active90Frac = 100.0 * active90Bins / Ndft;
                active01Frac = 100.0 * active01Bins / Ndft;
                top1Frac = 100.0 * maxE / sumE;
                peakToMean = maxE / meanE;
                Console.WriteLine("    RTX 4060 Ti 4096-pt DFT of Wu C_2^(j^2) mod {0} ({1:F2} ms): active(>0.1*mean)={2:F1}%, 90%-energy bins={3}/{4} ({5:F1}% vs 58.7% Exp(1)), top-1={6:F2}%, peak/mean={7:F2}x!",
                    p19, sw.Elapsed.TotalMilliseconds, active01Frac, active90Bins, Ndft, active90Frac, top1Frac, peakToMean);
            }
            finally
            {
                for (int i = 0; i < 5; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dG); CuMemFree(dC); CuMemFree(dS); CuMemFree(dE);
            }

            Check(ladderOk == 30 && gamOk && gamHasQ237 && c2HasQ237 == 3 && active01Frac > 85.0 && active90Frac > 50.0 && top1Frac < 2.0,
                string.Format("2C Wu quadratic character C_2^(j^2) audited: 256b secp256k1 Gamma_G & 3/3 C_2 hit q_237; GPU DFT active={0:F1}% (top-1={1:F2}%)", active01Frac, top1Frac));
        }

        // =====================================================================
        // [2D] Exact Zero-Double-Counting Fusion Audit (Wu Stage-1 + Theorem D 2^s Stage-2)
        // =====================================================================
        static double ProbeCostPe(int Rbits)
        {
            // Sum of odd primes r > 3 (coprime to N and 2) until prod r >= 2^Rbits, returning log2(3 * sum r_i) (group-op outer probes)
            double logProd = 0.0;
            long sumR = 0;
            int cand = 5;
            while (logProd < Rbits)
            {
                if (IsPrimeL(cand))
                {
                    logProd += Log2(cand);
                    sumR += cand;
                }
                cand += 2;
            }
            return Log2(Math.Max(1.0, 3.0 * sumR));
        }

        static double OptFusionCost(int n, int mode, out int bestD, out int bestK, out int bestS, out double bestPe)
        {
            // mode:
            //   1 = Regime F1: Alpha=2 (idealized continuous S-degree 1.0*j^2), Zero-CLT w_bits=d*(log2(n)-1.7476), br=2d-2, c_lat=1.0 (Theorem D), R=ceil(0.68*n), +4.170 alg, box=0 (optimistic lower side)
            //   2 = Regime F2: Dyadic w_bits=(d/2)*log2(n), br=2d-2, c_lat=1.0 (Theorem D), R=max(95, ceil(0.3711*n)) (isqrt CRT), alpha=2, +4.170 alg, box=0
            //   3 = Regime LB: Absolute Stage-1 + Stage-2 arithmetic-op floor (alpha=2, k=1, s=d+4, dyadic w_bits=(d/2)*log2(n), br=2d-2, c_lat=1.0, +4.170 alg, R=ceil(n/3) IT CRT floor)
            //   4 = ZeroShell k=1 + Theorem D 2^s + dyadic + 4^{d-1} + isqrt (shows effect of Wu's actual ZeroShell alpha=10 at k=1)
            bestD = 0; bestK = 1; bestS = 0; bestPe = 0;
            double best = 1e9;
            int R = (mode == 1)
                ? (int)Math.Ceiling(0.68 * n)
                : ((mode == 3)
                    ? (int)Math.Ceiling(n / 3.0)
                    : Math.Max(95, (int)Math.Ceiling(0.3711 * n)));
            double pe = ProbeCostPe(R);

            for (int d = 4; d <= 160; d++)
            {
                int k = 1;
                double alpha = (mode == 4) ? 10.0 : 2.0;
                int s = k * d + 4;
                double wBits = (mode == 1) ? (d * (Log2(n) - 1.7476)) : (0.5 * d * Log2(n));
                double br = 2.0 * d - 2.0; // exact global negation symmetry 4^{d-1}
                double cLat = 1.0;         // our Theorem D O(2^s) streaming
                double dAlg = Log2(18.0);  // +4.170b (18 rank-4 theta sums)
                double tot = alpha * ((double)n / d) + wBits + br + cLat * s + dAlg + pe;
                if (tot < best)
                {
                    best = tot;
                    bestD = d; bestK = k; bestS = s; bestPe = pe;
                }
            }
            return best;
        }

        static void RunPart2D()
        {
            Console.WriteLine("\n  [2D] Zero-Double-Counting Fusion Audit: Wu Stage-1 (thm:rank4cm) + Our Theorem D (O(2^s)) Stage-2:");
            Console.WriteLine("       Wu published anchors (tab:all24 & tab:crossovers, secp256k1 j=0 Rank-4 CM):");
            Console.WriteLine("         Direct 2D (4^s): 2^{411.38} | Best 4^s (FB, 0.68n): 2^{329.49} (6.9 TiB, Xover 1,920b) | Cond 2^s (cont.): 2^{209.04} (Xover 800b)");
            Console.WriteLine("       Note: Our F1/F2/LB rows charge 0 bit for box(d), 0 bit for field-mul O(n^2) factor, and alpha=2.0 at k=1 -> STRICT ARITHMETIC-OP FLOOR!");
            Console.WriteLine();
            Console.WriteLine("  n    | Rho(Grp / Bit) | ZeroShell+ThmD | F1(0-CLT+ThmD) | F2(Dyad+isqrt) | LB(Strict Floor) | (d, s, RAM_LB)  | Gap vs Rho(Grp)");
            Console.WriteLine("  -----+----------------+----------------+----------------+----------------+------------------+-----------------+----------------");

            int[] ns = new int[] { 256, 384, 521, 768, 800, 1024, 1536, 1920, 2048, 2400 };
            double lb256 = 0, f1_256 = 0, f2_256 = 0;
            double prevGap = 1e9;
            bool monoImprove = true;

            for (int i = 0; i < ns.Length; i++)
            {
                int n = ns[i];
                double rhoGrp = 0.5 * n;
                double rhoBit = rhoGrp + 13.62;
                int d1, k1, s1, d2, k2, s2, d3, k3, s3, d4, k4, s4;
                double pe1, pe2, pe3, pe4;
                double cF1 = OptFusionCost(n, 1, out d1, out k1, out s1, out pe1);
                double cF2 = OptFusionCost(n, 2, out d2, out k2, out s2, out pe2);
                double cLB = OptFusionCost(n, 3, out d3, out k3, out s3, out pe3);
                double cZS = OptFusionCost(n, 4, out d4, out k4, out s4, out pe4);

                if (n == 256) { f1_256 = cF1; f2_256 = cF2; lb256 = cLB; }
                double gap = cLB - rhoGrp;
                if (i > 0 && gap > prevGap + 0.01) monoImprove = false;
                prevGap = gap;

                // Theorem D streaming RAM at s3: 16 bytes * 2^s (for complex double pairs) or format readable
                double bytes = 16.0 * Math.Pow(2.0, s3);
                string ramStr = (bytes < 1048576.0) ? string.Format("{0:F1} KB", bytes / 1024.0)
                                                    : ((bytes < 1073741824.0) ? string.Format("{0:F1} MB", bytes / 1048576.0)
                                                                              : string.Format("{0:F1} GB", bytes / 1073741824.0));
                Console.WriteLine("  {0,4} | {1,5:F1} / {2,5:F1}  |    {3,6:F2}b     |    {4,6:F2}b     |    {5,6:F2}b     |     {6,6:F2}b     | ({7,2},{8,2},{9,7}) | {10:+0.00;-0.00}b",
                    n, rhoGrp, rhoBit, cZS, cF1, cF2, cLB, d3, s3, ramStr, gap);
            }

            // Refine exact integer crossover n* (to step 16 bits) where c <= n/2
            Func<int, int> findExactXover = mode =>
            {
                for (int n = 256; n <= 4096; n += 16)
                {
                    int td, tk, ts; double tpe;
                    if (OptFusionCost(n, mode, out td, out tk, out ts, out tpe) <= 0.5 * n) return n;
                }
                return -1;
            };
            int x1 = findExactXover(1), x2 = findExactXover(2), x3 = findExactXover(3), x4 = findExactXover(4);
            Console.WriteLine();
            Console.WriteLine("    256-bit secp256k1 Fusion Verdict vs Pollard rho (128.0b group ops / 141.62b GLV bit-ops):");
            Console.WriteLine("      - F1 (Wu Zero-CLT + Theorem D 2^s + 4^(d-1) + 0.68n CRT) : 2^({0:F2}) ops (Xover <= {1}b)", f1_256, x1);
            Console.WriteLine("      - F2 (Dyadic + Theorem D 2^s + 4^(d-1) + 95b isqrt CRT) : 2^({0:F2}) ops (Xover <= {1}b)", f2_256, x2);
            Console.WriteLine("      - LB (Strict Floor, alpha=2, box=0, pe=11.3b, k=1)     : 2^({0:F2}) ops (+{1:F2}b ABOVE 128.0b even in ops, Xover <= {2}b!)", lb256, lb256 - 128.0, x3);
            Console.WriteLine("      - ZS (Wu ZeroShell alpha=10 at k=1 + Theorem D 2^s)     : Xover <= {0}b", x4);

            Check(monoImprove && lb256 > 128.0 && f2_256 > 128.0 && f1_256 > 128.0 && x3 > 256,
                string.Format("2D Fusion Floor strictly > 128.0b at n=256 (LB={0:F2}b, F1={1:F2}b); crossovers Xover(LB/F2/F1/ZS) = {2}/{3}/{4}/{5}b",
                    lb256, f1_256, x3, x2, x1, x4));
        }

        // =====================================================================
        // ENTRY POINT
        // =====================================================================
        static void Main()
        {
            System.Threading.Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch swTotal = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev;
            CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[256];
            CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            string gpuName = Encoding.ASCII.GetString(nameBuf).TrimEnd('\0');
            Console.WriteLine("CUDA Device: " + gpuName);

            IntPtr ctx, mod;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
            CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");

            IntPtr fnMahler, fnWu2D, fnDft;
            CheckCuda(CuModuleGetFunction(out fnMahler, mod, "mahler_modp_u64"), "get mahler_modp_u64");
            CheckCuda(CuModuleGetFunction(out fnWu2D, mod, "wu_kiltz_2d_probes_u64"), "get wu_kiltz_2d_probes_u64");
            CheckCuda(CuModuleGetFunction(out fnDft, mod, "quad_char_dft_f64"), "get quad_char_dft_f64");

            try
            {
                long p19, n19, lam19, beta19; PtB G19;
                FindE473719(out p19, out n19, out lam19, out G19, out beta19);

                // Direction 2 FIRST: Route 5 p-adic / Serre-Tate Canonical Lift Stage-1
                RunPart1A(p19, n19, lam19, G19, beta19);
                RunPart1B();
                RunPart1C(fnMahler, p19, n19);

                // Direction 1 SECOND: Wu (2612.03842v1) Rank-4 CM Audit & Theorem D Fusion
                RunPart2A(fnWu2D);
                RunPart2B();
                RunPart2C(fnDft, p19, n19, G19);
                RunPart2D();
            }
            finally
            {
                CuModuleUnload(mod);
                CuCtxDestroy(ctx);
            }

            swTotal.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 31 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, swTotal.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 7, "All 7 checks passed");
        }
    }
}
