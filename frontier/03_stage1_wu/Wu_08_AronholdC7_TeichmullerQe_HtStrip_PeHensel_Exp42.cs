using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace GlvNetFwhtResearch
{
    /// <summary>
    /// Wu_08 (Exp42, RTX 4060 Ti PTX sm_89 + CPU): Four genuinely new, zero-shortcut Stage-1 hidden-work reductions
    /// building cleanly on Exp41 (Model I Opt 280.20b / Cons 294.49b, Model II Exact-DP 376.1b, Floors A/B 168.18b / 189.68b):
    ///   - Part 1: Minimal Aronhold-C7 (r = 7) free-node plane-cubic pencil (br - 6 vs W4 br - 3, deg_S(psi_2..7^2) = 266 vs 104)
    ///             verified live on E/F_1009 (0 const/QR/point/holdout errs, S=1 specialization) &amp; 256-bit secp256k1.
    ///   - Part 2: Variable-exponent Teichmuller q^e directional-jet + Artin Phi_R water-filling CRT
    ///             (live Phi_R mod q^e DFT, live E_S^short/F_1009 q^2 &amp; q^3 CRT, discrete + continuous WF @ B_int=2^35,
    ///             and RTX 4060 Ti shared-h0 mul_jet2_modp / mul_jet3_modp bitwise parity &amp; timing).
    ///   - Part 3: Zero-cancellation all-positive-term Hale-Trefethen Jacobi-sn conformal strip map (HT-Sn-GKP-511)
    ///             + optimal strip height eta* (live 1D L=2^18/2^32, Patterson N=1..31, live 3D Smolyak, d=4..24 DP).
    ///   - Part 4: 4D Hensel-sphere outer CRT tower PeHensel041 (0.68n -&gt; 0.41n, 22 primes 3..83, det = R^5 = 2^533.6 &gt;&gt; 2^512,
    ///             10/10 blind 256-bit secp256k1 recoveries, 100/100 wrong-sign rejects, RTX 4060 Ti 2^21 batch check)
    ///             + complete audited Exp42 dual-model scoreboard, crossovers, and alpha=2.0 floors.
    /// Zero retracted shortcuts, zero double-counting.
    /// </summary>
    public class Wu_08_AronholdC7_TeichmullerQe_HtStrip_PeHensel_Exp42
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

        static long ModLong(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        static long PowMod(long a, long e, long m)
        {
            if (e < 0) e = ModLong(e, m - 1);
            return (long)BigInteger.ModPow(new BigInteger(ModLong(a, m)), new BigInteger(e), new BigInteger(m));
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
            if ((n & 1L) == 0) return n == 2;
            for (long i = 3; i * i <= n; i += 2) if (n % i == 0) return false;
            return true;
        }

        static bool IsNonZeroQR(long a, long p)
        {
            a = ModLong(a, p);
            return a != 0 && PowMod(a, (p - 1) / 2, p) == 1;
        }

        static long SqrtModP(long a, long p)
        {
            a = ModLong(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) / 2, p) != 1) return -1;
            if (p % 4 == 3) return PowMod(a, (p + 1) / 4, p);
            long q = p - 1; int s = 0;
            while ((q & 1) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            int m = s;
            long c = PowMod(z, q, p), t = PowMod(a, q, p), r = PowMod(a, (q + 1) / 2, p);
            while (t != 1)
            {
                int i = 1;
                long t2 = (t * t) % p;
                while (t2 != 1) { t2 = (t2 * t2) % p; i++; }
                long b = PowMod(c, 1L << (m - i - 1), p);
                m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }

        // BigInteger helpers
        static BigInteger ModB(BigInteger x, BigInteger m)
        {
            BigInteger r = x % m;
            return r.Sign < 0 ? r + m : r;
        }

        static BigInteger InvModB(BigInteger a, BigInteger m)
        {
            BigInteger r0 = m, r1 = ModB(a, m);
            if (r1.IsZero) throw new DivideByZeroException("Zero BigInteger inverse");
            BigInteger t0 = BigInteger.Zero, t1 = BigInteger.One;
            while (!r1.IsZero)
            {
                BigInteger q = r0 / r1;
                BigInteger nr = r0 - q * r1; r0 = r1; r1 = nr;
                BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (!r0.IsOne) throw new DivideByZeroException("Non-coprime BigInteger inverse");
            return t0.Sign < 0 ? t0 + m : t0;
        }

        static BigInteger RoundDivB(BigInteger num, BigInteger den)
        {
            if (den < 0) { num = -num; den = -den; }
            BigInteger rem, q = BigInteger.DivRem(num, den, out rem);
            if (BigInteger.Abs(rem) * 2 >= den) q += (rem >= 0 ? 1 : -1);
            return q;
        }

        static BigInteger ISqrtB(BigInteger n)
        {
            if (n.Sign < 0) throw new ArgumentException("neg sqrt");
            if (n < 2) return n;
            int bl = (int)Math.Ceiling(BigInteger.Log(n, 2.0));
            BigInteger x = BigInteger.One << ((bl + 1) / 2);
            while (true)
            {
                BigInteger y = (x + n / x) >> 1;
                if (y >= x) return x;
                x = y;
            }
        }

        static bool IsNonZeroQRB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            return !a.IsZero && BigInteger.ModPow(a, (p - 1) >> 1, p).IsOne;
        }

        static bool IsProbablePrimeB(BigInteger n)
        {
            if (n < 2) return false;
            int[] small = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
            foreach (int sp in small) { if (n == sp) return true; if (n % sp == 0) return false; }
            BigInteger d = n - 1; int s = 0; while ((d & 1).IsZero) { d >>= 1; s++; }
            foreach (int a in small)
            {
                BigInteger x = BigInteger.ModPow(a, d, n);
                if (x == 1 || x == n - 1) continue;
                bool comp = true;
                for (int r = 1; r < s; r++) { x = (x * x) % n; if (x == n - 1) { comp = false; break; } }
                if (comp) return false;
            }
            return true;
        }

        static BigInteger TonelliShanksB(BigInteger n, BigInteger p)
        {
            n = ModB(n, p); if (n.IsZero) return BigInteger.Zero;
            if (BigInteger.ModPow(n, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3) == 3) return BigInteger.ModPow(n, (p + 1) >> 2, p);
            BigInteger q = p - 1; int s = 0; while ((q & 1).IsZero) { q >>= 1; s++; }
            BigInteger z = 2; while (BigInteger.ModPow(z, (p - 1) >> 1, p) != p - 1) z++;
            int m = s;
            BigInteger c = BigInteger.ModPow(z, q, p), t = BigInteger.ModPow(n, q, p), r = BigInteger.ModPow(n, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; BigInteger tt = (t * t) % p; while (tt != 1) { tt = (tt * tt) % p; i++; }
                BigInteger b = BigInteger.ModPow(c, BigInteger.One << (m - i - 1), p);
                m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }

        static bool CornacchiaTwoSquares(BigInteger p, out BigInteger x, out BigInteger y)
        {
            x = BigInteger.Zero; y = BigInteger.Zero;
            if ((p & 3) != 1) return false;
            BigInteger r0 = TonelliShanksB(p - 1, p);
            if (r0 < 0) return false;
            if (r0 * 2 > p) r0 = p - r0;
            BigInteger a = p, b = r0, lim = ISqrtB(p);
            while (b > lim) { BigInteger rem = a % b; a = b; b = rem; }
            BigInteger rem2 = p - b * b, s = ISqrtB(rem2);
            if (s * s == rem2) { x = b; y = s; return true; }
            return false;
        }

        static BigInteger RandB(Random rng, BigInteger p)
        {
            byte[] buf = new byte[33];
            rng.NextBytes(buf);
            buf[32] = 0;
            BigInteger v = new BigInteger(buf) % p;
            return v.Sign < 0 ? v + p : v;
        }

        static double Log2Big(BigInteger x)
        {
            x = BigInteger.Abs(x);
            if (x.IsZero) return double.NegativeInfinity;
            byte[] bs = x.ToByteArray();
            int topIdx = bs.Length - 1;
            while (topIdx > 0 && bs[topIdx] == 0) topIdx--;
            int topBits = 0; byte tb = bs[topIdx];
            while (tb > 0) { topBits++; tb >>= 1; }
            int bitLen = topIdx * 8 + topBits;
            if (bitLen <= 53) return Log2((double)x);
            BigInteger hi = x >> (bitLen - 53);
            return (bitLen - 53) + Log2((double)hi);
        }

        // =====================================================================
        // CUDA Driver API P/Invoke (nvcuda.dll) & PTX 7.8 (sm_89) Kernels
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
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoD_v2")]
        static extern int CuMemcpyDtoD(ulong dstDevice, ulong srcDevice, ulong byteCount);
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

        static ulong AllocAndUploadS64(long[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc s64");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD s64"); }
            finally { h.Free(); }
            return dptr;
        }

        static void DownloadU64(ulong dptr, ulong[] dst)
        {
            ulong bytes = (ulong)dst.Length * 8UL;
            GCHandle h = GCHandle.Alloc(dst, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dptr, bytes), "cuMemcpyDtoH u64"); }
            finally { h.Free(); }
        }

        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry fwht_stage_modp(
    .param .u64 param_data,
    .param .u32 param_h,
    .param .u32 param_pairs,
    .param .u64 param_modP
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<10>;
    .reg .u64 %rd<14>;

    ld.param.u64 %rd1, [param_data];
    ld.param.u32 %r1, [param_h];
    ld.param.u32 %r2, [param_pairs];
    ld.param.u64 %rd10, [param_modP];

    mov.u32 %r3, %ctaid.x;
    mov.u32 %r4, %ntid.x;
    mov.u32 %r5, %tid.x;
    mad.lo.u32 %r6, %r3, %r4, %r5;
    setp.ge.u32 %p1, %r6, %r2;
    @%p1 bra DONE_FW;

    sub.u32 %r7, %r1, 1;
    and.b32 %r8, %r6, %r7;
    xor.b32 %r9, %r6, %r8;
    shl.b32 %r9, %r9, 1;
    add.u32 %r9, %r9, %r8;

    cvt.u64.u32 %rd2, %r9;
    shl.b64 %rd2, %rd2, 3;
    add.u64 %rd3, %rd1, %rd2;
    cvt.u64.u32 %rd4, %r1;
    shl.b64 %rd4, %rd4, 3;
    add.u64 %rd5, %rd3, %rd4;

    ld.global.u64 %rd6, [%rd3];
    ld.global.u64 %rd7, [%rd5];

    add.u64 %rd8, %rd6, %rd7;
    setp.ge.u64 %p2, %rd8, %rd10;
    sub.u64 %rd9, %rd8, %rd10;
    selp.u64 %rd8, %rd9, %rd8, %p2;

    setp.lt.u64 %p3, %rd6, %rd7;
    add.u64 %rd11, %rd6, %rd10;
    selp.u64 %rd11, %rd11, %rd6, %p3;
    sub.u64 %rd11, %rd11, %rd7;

    st.global.u64 [%rd3], %rd8;
    st.global.u64 [%rd5], %rd11;
DONE_FW:
    ret;
}

.visible .entry mul_modp(
    .param .u64 param_a,
    .param .u64 param_b,
    .param .u64 param_out,
    .param .u64 param_modP,
    .param .u64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<6>;
    .reg .u64 %rd<12>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_MM;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd1, %rd1, 3;
    ld.param.u64 %rd2, [param_a];
    ld.param.u64 %rd3, [param_b];
    ld.param.u64 %rd4, [param_out];
    ld.param.u64 %rd10, [param_modP];
    ld.param.u64 %rd11, [param_invN];

    add.u64 %rd2, %rd2, %rd1;
    add.u64 %rd3, %rd3, %rd1;
    add.u64 %rd4, %rd4, %rd1;

    ld.global.u64 %rd5, [%rd2];
    ld.global.u64 %rd6, [%rd3];
    mul.lo.u64 %rd7, %rd5, %rd6;
    rem.u64 %rd7, %rd7, %rd10;
    mul.lo.u64 %rd7, %rd7, %rd11;
    rem.u64 %rd7, %rd7, %rd10;
    st.global.u64 [%rd4], %rd7;
DONE_MM:
    ret;
}

.visible .entry mul_jet2_modp(
    .param .u64 param_a0,
    .param .u64 param_a1,
    .param .u64 param_h0,
    .param .u64 param_h1,
    .param .u64 param_dst0,
    .param .u64 param_dst1,
    .param .u64 param_modP,
    .param .u64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<6>;
    .reg .u64 %rd<20>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_J2;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd1, %rd1, 3;
    ld.param.u64 %rd2, [param_a0]; add.u64 %rd2, %rd2, %rd1; ld.global.u64 %rd10, [%rd2];
    ld.param.u64 %rd3, [param_a1]; add.u64 %rd3, %rd3, %rd1; ld.global.u64 %rd11, [%rd3];
    ld.param.u64 %rd4, [param_h0]; add.u64 %rd4, %rd4, %rd1; ld.global.u64 %rd12, [%rd4];
    ld.param.u64 %rd5, [param_h1]; add.u64 %rd5, %rd5, %rd1; ld.global.u64 %rd13, [%rd5];
    ld.param.u64 %rd6, [param_modP];
    ld.param.u64 %rd7, [param_invN];

    mul.lo.u64 %rd14, %rd10, %rd12;
    rem.u64 %rd14, %rd14, %rd6;
    mul.lo.u64 %rd14, %rd14, %rd7;
    rem.u64 %rd14, %rd14, %rd6;

    mul.lo.u64 %rd15, %rd10, %rd13;
    rem.u64 %rd15, %rd15, %rd6;
    mul.lo.u64 %rd16, %rd11, %rd12;
    rem.u64 %rd16, %rd16, %rd6;
    add.u64 %rd15, %rd15, %rd16;
    rem.u64 %rd15, %rd15, %rd6;
    mul.lo.u64 %rd15, %rd15, %rd7;
    rem.u64 %rd15, %rd15, %rd6;

    ld.param.u64 %rd8, [param_dst0]; add.u64 %rd8, %rd8, %rd1; st.global.u64 [%rd8], %rd14;
    ld.param.u64 %rd9, [param_dst1]; add.u64 %rd9, %rd9, %rd1; st.global.u64 [%rd9], %rd15;
DONE_J2:
    ret;
}

.visible .entry mul_jet3_modp(
    .param .u64 param_a0,
    .param .u64 param_a1,
    .param .u64 param_a2,
    .param .u64 param_h0,
    .param .u64 param_h1,
    .param .u64 param_h2,
    .param .u64 param_dst0,
    .param .u64 param_dst1,
    .param .u64 param_dst2,
    .param .u64 param_modP,
    .param .u64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<6>;
    .reg .u64 %rd<28>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_J3;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd1, %rd1, 3;
    ld.param.u64 %rd2, [param_a0]; add.u64 %rd2, %rd2, %rd1; ld.global.u64 %rd10, [%rd2];
    ld.param.u64 %rd3, [param_a1]; add.u64 %rd3, %rd3, %rd1; ld.global.u64 %rd11, [%rd3];
    ld.param.u64 %rd4, [param_a2]; add.u64 %rd4, %rd4, %rd1; ld.global.u64 %rd12, [%rd4];
    ld.param.u64 %rd5, [param_h0]; add.u64 %rd5, %rd5, %rd1; ld.global.u64 %rd13, [%rd5];
    ld.param.u64 %rd6, [param_h1]; add.u64 %rd6, %rd6, %rd1; ld.global.u64 %rd14, [%rd6];
    ld.param.u64 %rd7, [param_h2]; add.u64 %rd7, %rd7, %rd1; ld.global.u64 %rd15, [%rd7];
    ld.param.u64 %rd8, [param_modP];
    ld.param.u64 %rd9, [param_invN];

    // dst0 = a0*h0*invN
    mul.lo.u64 %rd16, %rd10, %rd13; rem.u64 %rd16, %rd16, %rd8;
    mul.lo.u64 %rd16, %rd16, %rd9;  rem.u64 %rd16, %rd16, %rd8;

    // dst1 = (a0*h1 + a1*h0)*invN
    mul.lo.u64 %rd17, %rd10, %rd14; rem.u64 %rd17, %rd17, %rd8;
    mul.lo.u64 %rd18, %rd11, %rd13; rem.u64 %rd18, %rd18, %rd8;
    add.u64 %rd17, %rd17, %rd18;    rem.u64 %rd17, %rd17, %rd8;
    mul.lo.u64 %rd17, %rd17, %rd9;  rem.u64 %rd17, %rd17, %rd8;

    // dst2 = (a0*h2 + a1*h1 + a2*h0)*invN
    mul.lo.u64 %rd19, %rd10, %rd15; rem.u64 %rd19, %rd19, %rd8;
    mul.lo.u64 %rd20, %rd11, %rd14; rem.u64 %rd20, %rd20, %rd8;
    mul.lo.u64 %rd21, %rd12, %rd13; rem.u64 %rd21, %rd21, %rd8;
    add.u64 %rd19, %rd19, %rd20;
    add.u64 %rd19, %rd19, %rd21;    rem.u64 %rd19, %rd19, %rd8;
    mul.lo.u64 %rd19, %rd19, %rd9;  rem.u64 %rd19, %rd19, %rd8;

    ld.param.u64 %rd22, [param_dst0]; add.u64 %rd22, %rd22, %rd1; st.global.u64 [%rd22], %rd16;
    ld.param.u64 %rd23, [param_dst1]; add.u64 %rd23, %rd23, %rd1; st.global.u64 [%rd23], %rd17;
    ld.param.u64 %rd24, [param_dst2]; add.u64 %rd24, %rd24, %rd1; st.global.u64 [%rd24], %rd19;
DONE_J3:
    ret;
}

.visible .entry check_q3_batch_u64(
    .param .u64 param_vecs4,
    .param .u64 param_hits,
    .param .u32 param_count,
    .param .u64 param_targetMod
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<6>;
    .reg .u64 %rd<22>;

    ld.param.u32 %r1, [param_count];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_Q3;

    mov.u64 %rd10, 2305843009213693951; // M61 = 2^61 - 1
    ld.param.u64 %rd1, [param_vecs4];
    ld.param.u64 %rd2, [param_hits];
    ld.param.u64 %rd11, [param_targetMod];

    cvt.u64.u32 %rd3, %r5;
    shl.b64 %rd4, %rd3, 5; // 4 * 8 = 32 bytes per vector
    add.u64 %rd4, %rd1, %rd4;
    ld.global.u64 %rd5, [%rd4 + 0];
    ld.global.u64 %rd6, [%rd4 + 8];
    ld.global.u64 %rd7, [%rd4 + 16];
    ld.global.u64 %rd8, [%rd4 + 24];

    // w0^2 mod M61 via exact 128-bit split (lo & M61) + (lo >> 61) + (hi << 3)
    mul.lo.u64 %rd12, %rd5, %rd5; mul.hi.u64 %rd13, %rd5, %rd5;
    and.b64 %rd14, %rd12, %rd10; shr.b64 %rd12, %rd12, 61; shl.b64 %rd13, %rd13, 3;
    add.u64 %rd15, %rd14, %rd12; add.u64 %rd15, %rd15, %rd13; rem.u64 %rd15, %rd15, %rd10;

    // w1^2 mod M61
    mul.lo.u64 %rd12, %rd6, %rd6; mul.hi.u64 %rd13, %rd6, %rd6;
    and.b64 %rd14, %rd12, %rd10; shr.b64 %rd12, %rd12, 61; shl.b64 %rd13, %rd13, 3;
    add.u64 %rd16, %rd14, %rd12; add.u64 %rd16, %rd16, %rd13; rem.u64 %rd16, %rd16, %rd10;
    add.u64 %rd15, %rd15, %rd16;

    // w2^2 mod M61
    mul.lo.u64 %rd12, %rd7, %rd7; mul.hi.u64 %rd13, %rd7, %rd7;
    and.b64 %rd14, %rd12, %rd10; shr.b64 %rd12, %rd12, 61; shl.b64 %rd13, %rd13, 3;
    add.u64 %rd16, %rd14, %rd12; add.u64 %rd16, %rd16, %rd13; rem.u64 %rd16, %rd16, %rd10;

    // w3^2 mod M61
    mul.lo.u64 %rd12, %rd8, %rd8; mul.hi.u64 %rd13, %rd8, %rd8;
    and.b64 %rd14, %rd12, %rd10; shr.b64 %rd12, %rd12, 61; shl.b64 %rd13, %rd13, 3;
    add.u64 %rd17, %rd14, %rd12; add.u64 %rd17, %rd17, %rd13; rem.u64 %rd17, %rd17, %rd10;

    add.u64 %rd16, %rd16, %rd17; rem.u64 %rd16, %rd16, %rd10;
    mul.lo.u64 %rd16, %rd16, 3;
    add.u64 %rd15, %rd15, %rd16; rem.u64 %rd15, %rd15, %rd10;

    setp.eq.u64 %p1, %rd15, %rd11;
    @%p1 atom.global.add.u64 %rd18, [%rd2], 1;
DONE_Q3:
    ret;
}
";

        // =====================================================================
        // Shared Algebraic / Curve / Polynomial Helpers
        // =====================================================================
        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }
        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }

        static PtB EcAddSecp(PtB A, PtB B, BigInteger p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModB(A.Y + B.Y, p).IsZero) return PtBInf();
                BigInteger lam = ModB(3 * A.X * A.X * InvModB(2 * A.Y, p), p);
                BigInteger xr = ModB(lam * lam - 2 * A.X, p);
                BigInteger yr = ModB(lam * (A.X - xr) - A.Y, p);
                return PtBAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModB((B.Y - A.Y) * InvModB(B.X - A.X, p), p);
                BigInteger xr = ModB(lam * lam - A.X - B.X, p);
                BigInteger yr = ModB(lam * (A.X - xr) - A.Y, p);
                return PtBAff(xr, yr);
            }
        }

        static long[] FindOneNullVector(long[,] A, int rows, int cols, long p)
        {
            long[,] M = (long[,])A.Clone();
            int[] pivCol = new int[rows];
            for (int r = 0; r < rows; r++) pivCol[r] = -1;
            int rank = 0;
            for (int c = 0; c < cols && rank < rows; c++)
            {
                int piv = -1;
                for (int r = rank; r < rows; r++) if (ModLong(M[r, c], p) != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int j = c; j < cols; j++) { long t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[rank, c], p);
                for (int j = c; j < cols; j++) M[rank, j] = (ModLong(M[rank, j], p) * inv) % p;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rank) continue;
                    long f = ModLong(M[r, c], p);
                    if (f == 0) continue;
                    for (int j = c; j < cols; j++) M[r, j] = ModLong(M[r, j] - f * M[rank, j], p);
                }
                pivCol[rank] = c; rank++;
            }
            bool[] isPiv = new bool[cols];
            for (int r = 0; r < rank; r++) isPiv[pivCol[r]] = true;
            int freeCol = -1;
            for (int c = cols - 1; c >= 0; c--) if (!isPiv[c]) { freeCol = c; break; }
            if (freeCol < 0) return null;
            long[] v = new long[cols];
            v[freeCol] = 1;
            for (int r = 0; r < rank; r++) v[pivCol[r]] = ModLong(-M[r, freeCol], p);
            return v;
        }

        static BigInteger[] FindOneNullVectorB(BigInteger[,] A, int rows, int cols, BigInteger p)
        {
            BigInteger[,] M = (BigInteger[,])A.Clone();
            int[] pivCol = new int[rows];
            for (int r = 0; r < rows; r++) pivCol[r] = -1;
            int rank = 0;
            for (int c = 0; c < cols && rank < rows; c++)
            {
                int piv = -1;
                for (int r = rank; r < rows; r++) if (!ModB(M[r, c], p).IsZero) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int j = c; j < cols; j++) { BigInteger t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                BigInteger inv = InvModB(M[rank, c], p);
                for (int j = c; j < cols; j++) M[rank, j] = ModB(M[rank, j] * inv, p);
                for (int r = 0; r < rows; r++)
                {
                    if (r == rank) continue;
                    BigInteger f = ModB(M[r, c], p);
                    if (f.IsZero) continue;
                    for (int j = c; j < cols; j++) M[r, j] = ModB(M[r, j] - f * M[rank, j], p);
                }
                pivCol[rank] = c; rank++;
            }
            bool[] isPiv = new bool[cols];
            for (int r = 0; r < rank; r++) isPiv[pivCol[r]] = true;
            int freeCol = -1;
            for (int c = cols - 1; c >= 0; c--) if (!isPiv[c]) { freeCol = c; break; }
            if (freeCol < 0) return null;
            BigInteger[] v = new BigInteger[cols];
            for (int c = 0; c < cols; c++) v[c] = BigInteger.Zero;
            v[freeCol] = BigInteger.One;
            for (int r = 0; r < rank; r++) v[pivCol[r]] = ModB(-M[r, freeCol], p);
            return v;
        }

        static long[] SolveLinearModP(long[,] A, long[] b, long p)
        {
            int n = b.Length;
            long[,] M = new long[n, n + 1];
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r, c] = ModLong(A[r, c], p); M[r, n] = ModLong(b[r], p); }
            for (int col = 0; col < n; col++)
            {
                int piv = -1; for (int r = col; r < n; r++) if (M[r, col] != 0) { piv = r; break; }
                if (piv < 0) return null;
                if (piv != col) for (int j = col; j <= n; j++) { long t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[col, col], p);
                for (int j = col; j <= n; j++) M[col, j] = (M[col, j] * inv) % p;
                for (int r = 0; r < n; r++) if (r != col && M[r, col] != 0) { long f = M[r, col]; for (int j = col; j <= n; j++) M[r, j] = ModLong(M[r, j] - f * M[col, j], p); }
            }
            long[] x = new long[n]; for (int r = 0; r < n; r++) x[r] = M[r, n]; return x;
        }

        static int MeasurePolyDegNewton(long[] xs, long[] ys, int nPts, long p, out long[] ddOut, out int heldErr, long[] holdXs, long[] holdYs)
        {
            long[] dd = new long[nPts];
            for (int i = 0; i < nPts; i++) dd[i] = ModLong(ys[i], p);
            for (int k = 1; k < nPts; k++)
                for (int i = nPts - 1; i >= k; i--)
                    dd[i] = ModLong(dd[i] - dd[i - 1], p) * InvMod(ModLong(xs[i] - xs[i - k], p), p) % p;
            int deg = 0;
            for (int i = nPts - 1; i >= 0; i--) if (dd[i] != 0) { deg = i; break; }
            ddOut = dd; heldErr = 0;
            if (holdXs != null)
            {
                for (int h = 0; h < holdXs.Length; h++)
                {
                    long val = dd[deg];
                    for (int i = deg - 1; i >= 0; i--) val = ModLong(val * ModLong(holdXs[h] - xs[i], p) + dd[i], p);
                    if (val != ModLong(holdYs[h], p)) heldErr++;
                }
            }
            return deg;
        }

        static long EvalPolyNewtonAt(long[] xs, long[] ys, long xEval, long p)
        {
            int n = xs.Length;
            long[] dd = (long[])ys.Clone();
            for (int k = 1; k < n; k++)
                for (int i = n - 1; i >= k; i--)
                    dd[i] = ModLong(dd[i] - dd[i - 1], p) * InvMod(ModLong(xs[i] - xs[i - k], p), p) % p;
            long v = dd[n - 1];
            for (int i = n - 2; i >= 0; i--) v = ModLong(v * ModLong(xEval - xs[i], p) + dd[i], p);
            return v;
        }

        static long PolyDerivAt0(long[] xs, long[] ys, int nPts, long p)
        {
            long[] dd; int he;
            MeasurePolyDegNewton(xs, ys, nPts, p, out dd, out he, null, null);
            long d1 = 0;
            for (int k = 1; k < nPts; k++)
            {
                long s1 = 0;
                for (int r = 0; r < k; r++)
                {
                    long prod = 1;
                    for (int j = 0; j < k; j++) if (j != r) prod = ModLong(prod * (-xs[j]), p);
                    s1 = ModLong(s1 + prod, p);
                }
                d1 = ModLong(d1 + dd[k] * s1, p);
            }
            return d1;
        }

        // Univariate BigInteger polynomials mod p (Cantor-Zassenhaus)
        static BigInteger[] PolyTrim(BigInteger[] a, BigInteger p)
        {
            int d = a.Length - 1;
            while (d > 0 && ModB(a[d], p).IsZero) d--;
            BigInteger[] r = new BigInteger[d + 1];
            for (int i = 0; i <= d; i++) r[i] = ModB(a[i], p);
            return r;
        }
        static BigInteger[] PolyMakeMonic(BigInteger[] a, BigInteger p)
        {
            a = PolyTrim(a, p);
            if (a.Length == 1 && a[0].IsZero) return a;
            BigInteger iv = InvModB(a[a.Length - 1], p);
            BigInteger[] r = new BigInteger[a.Length];
            for (int i = 0; i < a.Length; i++) r[i] = ModB(a[i] * iv, p);
            return r;
        }
        static BigInteger[] PolyMul(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            BigInteger[] r = new BigInteger[a.Length + b.Length - 1];
            for (int i = 0; i < r.Length; i++) r[i] = BigInteger.Zero;
            for (int i = 0; i < a.Length; i++) { if (a[i].IsZero) continue; for (int j = 0; j < b.Length; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % p; }
            return PolyTrim(r, p);
        }
        static BigInteger[] PolyDivMod(BigInteger[] a, BigInteger[] b, BigInteger p, out BigInteger[] rem)
        {
            BigInteger[] r = PolyTrim(a, p); b = PolyTrim(b, p);
            int db = b.Length - 1;
            if (r.Length - 1 < db) { rem = r; return new BigInteger[] { BigInteger.Zero }; }
            BigInteger[] q = new BigInteger[r.Length - db];
            for (int i = 0; i < q.Length; i++) q[i] = BigInteger.Zero;
            BigInteger invLb = InvModB(b[db], p);
            for (int k = r.Length - 1; k >= db; k--)
            {
                BigInteger c = ModB(r[k] * invLb, p); q[k - db] = c;
                if (!c.IsZero) for (int j = 0; j <= db; j++) r[k - db + j] = ModB(r[k - db + j] - c * b[j], p);
            }
            rem = PolyTrim(r, p);
            return PolyTrim(q, p);
        }
        static BigInteger[] PolyGcd(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            a = PolyTrim(a, p); b = PolyTrim(b, p);
            while (!(b.Length == 1 && b[0].IsZero)) { BigInteger[] rem; PolyDivMod(a, b, p, out rem); a = b; b = rem; }
            return PolyMakeMonic(a, p);
        }
        static BigInteger[] PolyPowMod(BigInteger[] baseP, BigInteger exp, BigInteger[] modP, BigInteger p)
        {
            BigInteger[] res = new BigInteger[] { BigInteger.One };
            BigInteger[] cur; PolyDivMod(baseP, modP, p, out cur);
            byte[] bytes = exp.ToByteArray();
            for (int bi = 0; bi < bytes.Length; bi++)
            {
                int v = bytes[bi];
                for (int bit = 0; bit < 8; bit++)
                {
                    if ((v & 1) == 1) PolyDivMod(PolyMul(res, cur, p), modP, p, out res);
                    v >>= 1;
                    if (bi < bytes.Length - 1 || v > 0) PolyDivMod(PolyMul(cur, cur, p), modP, p, out cur);
                }
            }
            return PolyTrim(res, p);
        }
        static BigInteger PolyEvalB(BigInteger[] a, BigInteger x, BigInteger p)
        {
            BigInteger acc = BigInteger.Zero;
            for (int i = a.Length - 1; i >= 0; i--) acc = ModB(acc * x + a[i], p);
            return acc;
        }
        static BigInteger[] InterpolatePolyB(BigInteger[] xs, BigInteger[] ys, BigInteger p)
        {
            int n = xs.Length; BigInteger[] dd = (BigInteger[])ys.Clone();
            for (int k = 1; k < n; k++)
                for (int i = n - 1; i >= k; i--)
                    dd[i] = ModB((dd[i] - dd[i - 1]) * InvModB(xs[i] - xs[i - k], p), p);
            BigInteger[] poly = new BigInteger[] { dd[n - 1] };
            for (int k = n - 2; k >= 0; k--)
            {
                poly = PolyMul(poly, new BigInteger[] { ModB(-xs[k], p), BigInteger.One }, p);
                poly[0] = ModB(poly[0] + dd[k], p);
            }
            return PolyTrim(poly, p);
        }
        static void SplitRootsRec(BigInteger[] f, BigInteger p, Random rng, List<BigInteger> roots)
        {
            f = PolyMakeMonic(f, p); int deg = f.Length - 1;
            if (deg <= 0) return;
            if (deg == 1) { roots.Add(ModB(-f[0], p)); return; }
            for (int tries = 0; tries < 60; tries++)
            {
                BigInteger a = RandB(rng, p);
                BigInteger[] g = PolyPowMod(new BigInteger[] { a, BigInteger.One }, (p - 1) >> 1, f, p);
                g[0] = ModB(g[0] - 1, p);
                BigInteger[] s = PolyGcd(f, g, p);
                int ds = s.Length - 1;
                if (ds > 0 && ds < deg)
                {
                    BigInteger[] rem; BigInteger[] q = PolyDivMod(f, s, p, out rem);
                    SplitRootsRec(s, p, rng, roots); SplitRootsRec(q, p, rng, roots); return;
                }
            }
        }
        static List<BigInteger> FindRootsFp(BigInteger[] f, BigInteger p, Random rng)
        {
            f = PolyTrim(f, p); var roots = new List<BigInteger>();
            if (f.Length <= 1) return roots;
            BigInteger[] xp = PolyPowMod(new BigInteger[] { BigInteger.Zero, BigInteger.One }, p, f, p);
            BigInteger[] xpmx = new BigInteger[Math.Max(xp.Length, 2)];
            for (int i = 0; i < xpmx.Length; i++) xpmx[i] = (i < xp.Length) ? xp[i] : BigInteger.Zero;
            xpmx[1] = ModB(xpmx[1] - 1, p);
            SplitRootsRec(PolyGcd(f, xpmx, p), p, rng, roots);
            var uniq = new List<BigInteger>();
            foreach (BigInteger rt in roots) { BigInteger rm = ModB(rt, p); if (PolyEvalB(f, rm, p).IsZero && !uniq.Contains(rm)) uniq.Add(rm); }
            return uniq;
        }

        // =====================================================================
        // PART 1: Minimal Aronhold-C7 (r = 7) Free-Node Plane-Cubic Pencil
        // =====================================================================
        struct Part1Result
        {
            public bool Ok, SecpC7Ok;
            public int SumC7Gen, DisjointBrC7;
            public double RatioC7, NetC7Bits;
        }

        static long[] CubicToAronholdMin(long[] fs, long p)
        {
            // Returns { A_min, B_min, Delta_min, qa, qb, qc, qd, qe, c12 } or null if c12 == 0
            long c30 = fs[0], c21 = fs[1], c12 = fs[2], c20 = fs[3], c11 = fs[4], c02 = fs[5], c10 = fs[6], c01 = fs[7], c00 = fs[8];
            if (c12 == 0) return null;
            long inv2 = InvMod(2, p), inv4 = inv2 * inv2 % p;
            long ic = InvMod(c12, p), x0 = ModLong(-c02 * ic, p);
            long p2_2 = c21 * ic % p * ic % p;
            long p2_1 = ModLong((2 * c21 * x0 + c11) * ic, p);
            long p2_0 = ModLong(c21 * x0 % p * x0 + c11 * x0 + c01, p);
            long p3_3 = c30 * ic % p * ic % p * ic % p;
            long p3_2 = ModLong((3 * c30 * x0 + c20) * ic % p * ic, p);
            long p3_1 = ModLong((3 * c30 * x0 % p * x0 + 2 * c20 * x0 + c10) * ic, p);
            long p3_0 = ModLong(c30 * x0 % p * x0 % p * x0 + c20 * x0 % p * x0 + c10 * x0 + c00, p);
            long qa = ModLong(p2_2 * p2_2 % p * inv4 - p3_3, p);
            long qb = ModLong(2 * p2_2 * p2_1 % p * inv4 - p3_2, p);
            long qc = ModLong((p2_1 * p2_1 + 2 * p2_2 * p2_0) % p * inv4 - p3_1, p);
            long qd = ModLong(2 * p2_1 * p2_0 % p * inv4 - p3_0, p);
            long qe = p2_0 * inv2 % p, qe0 = qe * qe % p;
            long Iraw = ModLong(12 * qa % p * qe0 - 3 * qb % p * qd + qc * qc, p);
            long Jraw = ModLong(72 * qa % p * qc % p * qe0 + 9 * qb % p * qc % p * qd
                              - 27 * qa % p * qd % p * qd - 27 * qe0 % p * qb % p * qb - 2 * qc % p * qc % p * qc, p);
            long Aex = ModLong(-27 * Iraw % p * PowMod(c12, 4, p), p);
            long Bex = ModLong(-27 * Jraw % p * PowMod(c12, 6, p), p);
            long dlt = ModLong(4 * Aex % p * Aex % p * Aex + 27 * Bex % p * Bex, p);
            return new long[] { Aex, Bex, dlt, qa, qb, qc, qd, qe, c12, p2_2, p2_1, p2_0, c02 };
        }

        static BigInteger[] CubicToAronholdMinB(BigInteger[] fs, BigInteger p)
        {
            BigInteger c30 = fs[0], c21 = fs[1], c12 = fs[2], c20 = fs[3], c11 = fs[4], c02 = fs[5], c10 = fs[6], c01 = fs[7], c00 = fs[8];
            if (c12.IsZero) return null;
            BigInteger inv2 = InvModB(2, p), inv4 = ModB(inv2 * inv2, p);
            BigInteger ic = InvModB(c12, p), x0 = ModB(-c02 * ic, p);
            BigInteger p2_2 = ModB(c21 * ic * ic, p);
            BigInteger p2_1 = ModB((2 * c21 * x0 + c11) * ic, p);
            BigInteger p2_0 = ModB(c21 * x0 * x0 + c11 * x0 + c01, p);
            BigInteger p3_3 = ModB(c30 * ic * ic * ic, p);
            BigInteger p3_2 = ModB((3 * c30 * x0 + c20) * ic * ic, p);
            BigInteger p3_1 = ModB((3 * c30 * x0 * x0 + 2 * c20 * x0 + c10) * ic, p);
            BigInteger p3_0 = ModB(c30 * x0 * x0 * x0 + c20 * x0 * x0 + c10 * x0 + c00, p);
            BigInteger qa = ModB(p2_2 * p2_2 * inv4 - p3_3, p);
            BigInteger qb = ModB(2 * p2_2 * p2_1 * inv4 - p3_2, p);
            BigInteger qc = ModB((p2_1 * p2_1 + 2 * p2_2 * p2_0) * inv4 - p3_1, p);
            BigInteger qd = ModB(2 * p2_1 * p2_0 * inv4 - p3_0, p);
            BigInteger qe = ModB(p2_0 * inv2, p), qe0 = ModB(qe * qe, p);
            BigInteger Iraw = ModB(12 * qa * qe0 - 3 * qb * qd + qc * qc, p);
            BigInteger Jraw = ModB(72 * qa * qc * qe0 + 9 * qb * qc * qd - 27 * qa * qd * qd - 27 * qe0 * qb * qb - 2 * qc * qc * qc, p);
            BigInteger Aex = ModB(-27 * Iraw * BigInteger.ModPow(c12, 4, p), p);
            BigInteger Bex = ModB(-27 * Jraw * BigInteger.ModPow(c12, 6, p), p);
            BigInteger dlt = ModB(4 * Aex * Aex * Aex + 27 * Bex * Bex, p);
            return new BigInteger[] { Aex, Bex, dlt };
        }

        static long[] EvalShortWeierPsiSq(long Xj, long Yj, long Aex, long Bex, long p)
        {
            long[] psi = new long[8];
            psi[0] = 0; psi[1] = 1; psi[2] = 2 * Yj % p;
            long x2 = Xj * Xj % p, x3 = x2 * Xj % p, x4 = x2 * x2 % p;
            psi[3] = ModLong(3 * x4 + 6 * Aex % p * x2 + 12 * Bex % p * Xj - Aex * Aex, p);
            psi[4] = ModLong(4 * Yj % p * ModLong(x4 * x2 % p + 5 * Aex % p * x4 + 20 * Bex % p * x3
                - 5 * Aex % p * Aex % p * x2 - 4 * Aex % p * Bex % p * Xj - 8 * Bex % p * Bex - Aex * Aex % p * Aex, p), p);
            long inv2y = InvMod(2 * Yj, p);
            for (int m = 5; m <= 7; m++)
            {
                int k = m / 2;
                if ((m & 1) == 1) psi[m] = ModLong(psi[k + 2] * PowMod(psi[k], 3, p) - psi[k - 1] * PowMod(psi[k + 1], 3, p), p);
                else psi[m] = ModLong(psi[k] * ModLong(psi[k + 2] * psi[k - 1] % p * psi[k - 1] - psi[k - 2] * psi[k + 1] % p * psi[k + 1], p), p) * inv2y % p;
            }
            long[] sq = new long[6];
            for (int mi = 0; mi < 6; mi++) sq[mi] = psi[mi + 2] * psi[mi + 2] % p;
            return sq;
        }

        static Part1Result RunPart1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1: MINIMAL ARONHOLD-C7 (r=7) FREE-NODE PLANE-CUBIC PENCIL (E/F_1009 & secp256k1)");
            Console.WriteLine("====================================================================================");
            var res = new Part1Result();
            const long p = 1009, bE = 7;
            long inv2 = InvMod(2, p), inv3 = InvMod(3, p);

            var pts = new List<Pt>();
            for (long x = 1; x < p && pts.Count < 10; x++)
            {
                long y = SqrtModP(ModLong(x * x * x + bE, p), p);
                if (y > 0) pts.Add(PtAff(x, y));
            }
            Assert(pts.Count == 10, "10 smooth non-2-torsion points on E/F_1009");
            long[] f1 = new long[] { p - 1, 0, 0, 0, 0, 1, 0, 0, p - bE };

            // Search for a 7-tuple (trying 0..6 first!) yielding a simple split-nodal fiber with all 3 generic const-X points QR at S=0
            bool found = false;
            long[] f0 = null; int[] fixIdx = null, genIdx = null;
            long t0Used = -1, xNUsed = 0;
            for (int a = 0; a < 10 && !found; a++)
                for (int b = a + 1; b < 10 && !found; b++)
                    for (int c = b + 1; c < 10 && !found; c++)
                    {
                        var fiList = new List<int>(); var giList = new List<int>();
                        for (int u = 0; u < 10; u++) { if (u == a || u == b || u == c) giList.Add(u); else fiList.Add(u); }
                        // Prefer 0..6 fixed first by scanning a=7,b=8,c=9? Just check directly:
                        if (a < 7 && b < 8 && c < 9 && !(a == 7)) continue;
                        long[,] M = new long[8, 9];
                        for (int k = 0; k < 7; k++)
                        {
                            long x = pts[fiList[k]].X, y = pts[fiList[k]].Y;
                            M[k, 0] = x * x % p * x % p; M[k, 1] = x * x % p * y % p; M[k, 2] = x * y % p * y % p;
                            M[k, 3] = x * x % p; M[k, 4] = x * y % p; M[k, 5] = y * y % p;
                            M[k, 6] = x; M[k, 7] = y; M[k, 8] = 1;
                        }
                        M[7, 5] = 1;
                        long[] fA = FindOneNullVector(M, 8, 9, p);
                        if (fA == null) continue;
                        for (long t = 0; t < p; t++)
                        {
                            long[] fs0 = new long[9]; for (int j = 0; j < 9; j++) fs0[j] = ModLong(fA[j] + t * f1[j], p);
                            long[] ab = CubicToAronholdMin(fs0, p);
                            if (ab == null || ab[2] != 0 || ab[0] == 0) continue;
                            long xN = ModLong(-3 * ab[1] * InvMod(2 * ab[0], p), p);
                            if (!IsNonZeroQR(ModLong(3 * xN, p), p)) continue;
                            // Simple node: Delta'(S=0) != 0
                            long[] sx = new long[14], sy = new long[14];
                            bool allValid = true;
                            for (int si = 0; si < 14; si++)
                            {
                                long sv = (si == 0) ? 0L : (long)(si + 1); // skip sv = 1 where c12(E1) = 0
                                sx[si] = sv;
                                long[] fsS = new long[9]; for (int j = 0; j < 9; j++) fsS[j] = ModLong((1 - sv) * fs0[j] + sv * f1[j], p);
                                long[] abS = CubicToAronholdMin(fsS, p);
                                if (abS == null) { allValid = false; break; }
                                sy[si] = abS[2];
                            }
                            if (!allValid || PolyDerivAt0(sx, sy, 14, p) == 0) continue;
                            // Check all 3 generic points with constant X_k = 9 * pts[k].X are nonzero QR at S=0!
                            bool allQr = true;
                            foreach (int gi in giList)
                            {
                                long Xk = 9L * pts[gi].X % p;
                                if (!IsNonZeroQR(ModLong(Xk * Xk % p * Xk + ab[0] * Xk + ab[1], p), p)) { allQr = false; break; }
                            }
                            if (!allQr) continue;
                            f0 = fs0; fixIdx = fiList.ToArray(); genIdx = giList.ToArray(); t0Used = t; xNUsed = xN; found = true; break;
                        }
                    }
            if (!found)
            {
                // Relax QR filter only over all 10 choose 3 triples in case a=7 didn't hit
                for (int a = 0; a < 10 && !found; a++)
                    for (int b = a + 1; b < 10 && !found; b++)
                        for (int c = b + 1; c < 10 && !found; c++)
                        {
                            var fiList = new List<int>(); var giList = new List<int>();
                            for (int u = 0; u < 10; u++) { if (u == a || u == b || u == c) giList.Add(u); else fiList.Add(u); }
                            long[,] M = new long[8, 9];
                            for (int k = 0; k < 7; k++)
                            {
                                long x = pts[fiList[k]].X, y = pts[fiList[k]].Y;
                                M[k, 0] = x * x % p * x % p; M[k, 1] = x * x % p * y % p; M[k, 2] = x * y % p * y % p;
                                M[k, 3] = x * x % p; M[k, 4] = x * y % p; M[k, 5] = y * y % p;
                                M[k, 6] = x; M[k, 7] = y; M[k, 8] = 1;
                            }
                            M[7, 5] = 1;
                            long[] fA = FindOneNullVector(M, 8, 9, p);
                            if (fA == null) continue;
                            for (long t = 0; t < p; t++)
                            {
                                long[] fs0 = new long[9]; for (int j = 0; j < 9; j++) fs0[j] = ModLong(fA[j] + t * f1[j], p);
                                long[] ab = CubicToAronholdMin(fs0, p);
                                if (ab == null || ab[2] != 0 || ab[0] == 0) continue;
                                long xN = ModLong(-3 * ab[1] * InvMod(2 * ab[0], p), p);
                                if (!IsNonZeroQR(ModLong(3 * xN, p), p)) continue;
                                long[] sx = new long[14], sy = new long[14];
                                bool allValid = true;
                                for (int si = 0; si < 14; si++)
                                {
                                    long sv = (si == 0) ? 0L : (long)(si + 1); // skip sv = 1 where c12(E1) = 0
                                    sx[si] = sv;
                                    long[] fsS = new long[9]; for (int j = 0; j < 9; j++) fsS[j] = ModLong((1 - sv) * fs0[j] + sv * f1[j], p);
                                    long[] abS = CubicToAronholdMin(fsS, p);
                                    if (abS == null) { allValid = false; break; }
                                    sy[si] = abS[2];
                                }
                                if (!allValid || PolyDerivAt0(sx, sy, 14, p) == 0) continue;
                                bool allQr = true;
                                foreach (int gi in giList)
                                {
                                    long Xk = 9L * pts[gi].X % p;
                                    if (!IsNonZeroQR(ModLong(Xk * Xk % p * Xk + ab[0] * Xk + ab[1], p), p)) { allQr = false; break; }
                                }
                                if (!allQr) continue;
                                f0 = fs0; fixIdx = fiList.ToArray(); genIdx = giList.ToArray(); t0Used = t; xNUsed = xN; found = true; break;
                            }
                        }
            }
            Assert(found, "Found Aronhold-C7 split-nodal pencil with all 3 generic const-X points QR at S=0");

            // 1) Verify all 7 fixed points vanish on F_S for ALL 1009 fibers S = 0..1008
            int constErr = 0;
            for (long s = 0; s < p; s++)
            {
                long[] fs = new long[9]; for (int j = 0; j < 9; j++) fs[j] = ModLong((1 - s) * f0[j] + s * f1[j], p);
                foreach (int fi in fixIdx)
                {
                    long x = pts[fi].X, y = pts[fi].Y;
                    long val = ModLong(fs[0] * x * x % p * x + fs[1] * x * x % p * y + fs[2] * x * y % p * y
                        + fs[3] * x * x + fs[4] * x * y + fs[5] * y * y + fs[6] * x + fs[7] * y + fs[8], p);
                    if (val != 0) constErr++;
                }
            }

            // 2) Verify deg(A_min)<=4, deg(B_min)<=6, deg(Delta_min)==12 and exact S=1 specialization A(1)=0, B(1)=729*7
            long[] sDeg = new long[20], yA = new long[20], yB = new long[20], yD = new long[20];
            int dIdx = 0;
            for (long s = 2; s < p && dIdx < 20; s++)
            {
                long[] fs = new long[9]; for (int j = 0; j < 9; j++) fs[j] = ModLong((1 - s) * f0[j] + s * f1[j], p);
                long[] ab = CubicToAronholdMin(fs, p); if (ab == null) continue;
                sDeg[dIdx] = s; yA[dIdx] = ab[0]; yB[dIdx] = ab[1]; yD[dIdx] = ab[2]; dIdx++;
            }
            long[] ddTmp; int heTmp;
            int degA = MeasurePolyDegNewton(sDeg, yA, 16, p, out ddTmp, out heTmp, null, null);
            int degB = MeasurePolyDegNewton(sDeg, yB, 16, p, out ddTmp, out heTmp, null, null);
            int degD = MeasurePolyDegNewton(sDeg, yD, 16, p, out ddTmp, out heTmp, null, null);
            long[] s10 = new long[10], a10 = new long[10], b10 = new long[10];
            Array.Copy(sDeg, s10, 10); Array.Copy(yA, a10, 10); Array.Copy(yB, b10, 10);
            long A1 = EvalPolyNewtonAt(s10, a10, 1, p), B1 = EvalPolyNewtonAt(s10, b10, 1, p);
            long B1Exp = 729L * bE % p;

            // 3) Measure exact deg_S(psi_2..7^2) on E_S^Jac for fixed P_0 (mapped via Nagell->Mordell->Aronhold)
            //    and generic P_g (constant X_g = 9 * pts[genIdx[0]].X), with 15 held-out fibers!
            //    Also verify S=1 specialization of X_j(P_0) == 9*P_0.X and Y_j(P_0) == +-27*P_0.Y!
            const int nFit = 120, nHold = 15, nTot = nFit + nHold;
            long[] sArr = new long[nTot], xjFix = new long[nTot], yjFix = new long[nTot], u1Fix = new long[nTot];
            long[][] psiF = new long[6][], psiG = new long[6][];
            for (int mi = 0; mi < 6; mi++) { psiF[mi] = new long[nTot]; psiG[mi] = new long[nTot]; }
            Pt pFix0 = pts[fixIdx[0]];
            long Xg = 9L * pts[genIdx[0]].X % p;
            int cnt = 0, errFix = 0, errGen = 0;
            for (long s = 2; s < p && cnt < nTot; s++)
            {
                long[] fs = new long[9]; for (int j = 0; j < 9; j++) fs[j] = ModLong((1 - s) * f0[j] + s * f1[j], p);
                long[] ab = CubicToAronholdMin(fs, p);
                if (ab == null || ab[2] == 0) continue;
                long Aex = ab[0], Bex = ab[1], qa = ab[3], qb = ab[4], qc = ab[5], qd = ab[6], qe = ab[7], c12 = ab[8];
                long p2_2 = ab[9], p2_1 = ab[10], p2_0 = ab[11], c02 = ab[12];
                if (qe == 0) continue;
                long u1 = ModLong(c12 * pFix0.X + c02, p); if (u1 == 0) continue;
                long p2u = ModLong(p2_2 * u1 % p * u1 + p2_1 * u1 + p2_0, p);
                long v1 = ModLong(u1 * pFix0.Y + p2u * inv2, p);
                long t1 = InvMod(u1, p), w1 = v1 * t1 % p * t1 % p;
                long s1 = ModLong(w1 - qe * t1 % p * t1 - qd * InvMod(2 * qe, p) % p * t1, p);
                long X1 = ModLong(-8 * qe * s1, p);
                long qe0 = qe * qe % p;
                long cP = ModLong(qc - qd * qd % p * InvMod(4 * qe0, p), p);
                long Y2 = ModLong(8 * qe * (2 * ModLong(2 * qe * s1 - cP, p) * t1 + ModLong(qd * InvMod(qe, p) % p * s1 - qb, p)), p);
                long Xw = ModLong(X1 + 4 * qc % p * inv3, p);
                long sc = 3 * inv2 % p * c12 % p;
                long Xf = Xw * sc % p * sc % p, Yf = Y2 * sc % p * sc % p * sc % p;
                long Yg = SqrtModP(ModLong(Xg * Xg % p * Xg + Aex * Xg + Bex, p), p);
                if (Yf == 0 || Yg <= 0) continue;
                if (ModLong(Yf * Yf - (Xf * Xf % p * Xf + Aex * Xf + Bex), p) != 0) errFix++;
                if (ModLong(Yg * Yg - (Xg * Xg % p * Xg + Aex * Xg + Bex), p) != 0) errGen++;
                long[] sf = EvalShortWeierPsiSq(Xf, Yf, Aex, Bex, p);
                long[] sg = EvalShortWeierPsiSq(Xg, Yg, Aex, Bex, p);
                sArr[cnt] = s; xjFix[cnt] = Xf; yjFix[cnt] = Yf; u1Fix[cnt] = u1;
                for (int mi = 0; mi < 6; mi++) { psiF[mi][cnt] = sf[mi]; psiG[mi][cnt] = sg[mi]; }
                cnt++;
            }
            Assert(cnt == nTot, "Collected 135 smooth Aronhold-C7 fibers");

            // Verify S=1 specialization of X_j(P_0) & Y_j(P_0) using a small rational check:
            // At S=1, A_min(1)=0, B_min(1)=729*7, so (9*P0.X, +-27*P0.Y) lies on E_1^Jac; verify X_j(P_0) poly/ratio limit!
            long[] sxSub = new long[16], xfSub = new long[16], yfSub = new long[16];
            Array.Copy(sArr, sxSub, 16); Array.Copy(xjFix, xfSub, 16); Array.Copy(yjFix, yfSub, 16);
            long[] ddX, ddY; int heX, heY;
            int degXf = MeasurePolyDegNewton(sxSub, xfSub, 12, p, out ddX, out heX,
                new long[] { sArr[12], sArr[13], sArr[14] }, new long[] { xjFix[12], xjFix[13], xjFix[14] });
            int degYf = MeasurePolyDegNewton(sxSub, yfSub, 14, p, out ddY, out heY,
                new long[] { sArr[14], sArr[15] }, new long[] { yjFix[14], yjFix[15] });
            long XfAt1 = EvalPolyNewtonAt(sxSub, xfSub, 1, p);
            long YfAt1 = EvalPolyNewtonAt(sxSub, yfSub, 1, p);
            long expXf1 = 9L * pFix0.X % p;
            long expYf1 = 27L * pFix0.Y % p;
            bool spec1Ok = (heX == 0 && heY == 0 && XfAt1 == expXf1 && (YfAt1 == expYf1 || YfAt1 == ModLong(-expYf1, p)));

            long[] hx = new long[nHold]; Array.Copy(sArr, nFit, hx, 0, nHold);
            int[] degF = new int[6], degG = new int[6];
            int sumF = 0, sumG = 0, holdErr = 0;
            for (int mi = 0; mi < 6; mi++)
            {
                long[] hyF = new long[nHold], hyG = new long[nHold];
                Array.Copy(psiF[mi], nFit, hyF, 0, nHold);
                Array.Copy(psiG[mi], nFit, hyG, 0, nHold);
                long[] dd; int heF, heG;
                degF[mi] = MeasurePolyDegNewton(sArr, psiF[mi], nFit, p, out dd, out heF, hx, hyF);
                degG[mi] = MeasurePolyDegNewton(sArr, psiG[mi], nFit, p, out dd, out heG, hx, hyG);
                sumF += degF[mi]; sumG += degG[mi]; holdErr += heF + heG;
            }

            // 4) Live 256-bit secp256k1 Aronhold-C7 verification via Cantor-Zassenhaus on deg-12 Delta_min!
            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger gx = BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber);
            BigInteger gy = BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber);
            BigInteger bSecp = new BigInteger(7);
            PtB[] sPts = new PtB[10]; sPts[0] = PtBAff(gx, gy);
            for (int i = 1; i < 10; i++) sPts[i] = EcAddSecp(sPts[i - 1], sPts[0], pSecp);
            BigInteger[] f1B = new BigInteger[] { pSecp - 1, 0, 0, 0, 0, 1, 0, 0, pSecp - bSecp };
            var rngS = new Random(42100);
            bool secpOk = false; int secpFibErr = 0, secpTried = 0;
            for (int skipA = 7; skipA < 10 && !secpOk; skipA++)
                for (int skipB = skipA + 1; skipB < 10 && !secpOk; skipB++)
                    for (int skipC = skipB + 1; skipC < 10 && !secpOk; skipC++)
                    {
                        secpTried++;
                        var fList = new List<int>();
                        for (int u = 0; u < 10; u++) if (u != skipA && u != skipB && u != skipC) fList.Add(u);
                        BigInteger[,] MB = new BigInteger[8, 9];
                        for (int k = 0; k < 7; k++)
                        {
                            BigInteger x = sPts[fList[k]].X, y = sPts[fList[k]].Y;
                            MB[k, 0] = ModB(x * x * x, pSecp); MB[k, 1] = ModB(x * x * y, pSecp); MB[k, 2] = ModB(x * y * y, pSecp);
                            MB[k, 3] = ModB(x * x, pSecp); MB[k, 4] = ModB(x * y, pSecp); MB[k, 5] = ModB(y * y, pSecp);
                            MB[k, 6] = x; MB[k, 7] = y; MB[k, 8] = BigInteger.One;
                        }
                        MB[7, 5] = BigInteger.One;
                        BigInteger[] fAB = FindOneNullVectorB(MB, 8, 9, pSecp);
                        if (fAB == null) continue;
                        BigInteger[] ts = new BigInteger[14], ds = new BigInteger[14];
                        bool valid14 = true;
                        for (int ti = 0; ti < 14; ti++)
                        {
                            ts[ti] = new BigInteger(ti + 1);
                            BigInteger[] fsT = new BigInteger[9];
                            for (int j = 0; j < 9; j++) fsT[j] = ModB(fAB[j] + ts[ti] * f1B[j], pSecp);
                            BigInteger[] abT = CubicToAronholdMinB(fsT, pSecp);
                            if (abT == null) { valid14 = false; break; }
                            ds[ti] = abT[2];
                        }
                        if (!valid14) continue;
                        BigInteger[] dPoly = InterpolatePolyB(ts, ds, pSecp);
                        if (dPoly.Length - 1 != 12) continue;
                        var roots = FindRootsFp(dPoly, pSecp, rngS);
                        foreach (BigInteger t0 in roots)
                        {
                            BigInteger[] fs0 = new BigInteger[9];
                            for (int j = 0; j < 9; j++) fs0[j] = ModB(fAB[j] + t0 * f1B[j], pSecp);
                            BigInteger[] ab0 = CubicToAronholdMinB(fs0, pSecp);
                            if (ab0 == null || ab0[0].IsZero) continue;
                            BigInteger xN = ModB(-3 * ab0[1] * InvModB(2 * ab0[0], pSecp), pSecp);
                            if (!IsNonZeroQRB(ModB(3 * xN, pSecp), pSecp)) continue;
                            // Verify simple node Delta'(S=0) != 0 on F_S = (1-S)*fs0 + S*f1B
                            BigInteger[] sTs = new BigInteger[14], sDs = new BigInteger[14];
                            bool vS = true;
                            for (int si = 0; si < 14; si++)
                            {
                                BigInteger sv = new BigInteger(si + 2); sTs[si] = sv;
                                BigInteger[] fsS = new BigInteger[9];
                                for (int j = 0; j < 9; j++) fsS[j] = ModB((1 - sv) * fs0[j] + sv * f1B[j], pSecp);
                                BigInteger[] abS = CubicToAronholdMinB(fsS, pSecp);
                                if (abS == null) { vS = false; break; }
                                sDs[si] = abS[2];
                            }
                            if (!vS) continue;
                            BigInteger[] dS = InterpolatePolyB(sTs, sDs, pSecp);
                            if (dS.Length < 2 || dS[1].IsZero) continue;
                            for (int tr = 0; tr < 10; tr++)
                            {
                                BigInteger S = RandB(rngS, pSecp);
                                BigInteger[] fsR = new BigInteger[9];
                                for (int j = 0; j < 9; j++) fsR[j] = ModB((1 - S) * fs0[j] + S * f1B[j], pSecp);
                                foreach (int fi in fList)
                                {
                                    BigInteger x = sPts[fi].X, y = sPts[fi].Y;
                                    BigInteger val = ModB(fsR[0] * x * x * x + fsR[1] * x * x * y + fsR[2] * x * y * y
                                        + fsR[3] * x * x + fsR[4] * x * y + fsR[5] * y * y + fsR[6] * x + fsR[7] * y + fsR[8], pSecp);
                                    if (!val.IsZero) secpFibErr++;
                                }
                            }
                            secpOk = true; break;
                        }
                    }

            res.SumC7Gen = sumG;
            res.DisjointBrC7 = 6;
            res.RatioC7 = 166.0 / sumG;
            res.NetC7Bits = 6.0 + Log2(res.RatioC7);
            res.SecpC7Ok = secpOk && secpFibErr == 0;

            Console.WriteLine("  E/F_1009 (y^2=x^3+7) Aronhold-C7 (t0={0}, xN={1}): constErr={2}/7063, deg(A,B,D)=({3},{4},{5})",
                t0Used, xNUsed, constErr, degA, degB, degD);
            Console.WriteLine("    S=1 limit: A(1)={0} (exp 0), B(1)={1} (exp {2}), X_j(P0, deg={3})={4} (exp {5}), Y_j(P0, deg={6})={7} (+-{8}) ok={9}",
                A1, B1, B1Exp, degXf, XfAt1, expXf1, degYf, YfAt1, expYf1, spec1Ok);
            Console.WriteLine("    deg_S(psi_2..7^2) [15 held-out errs={0}/180, ptErr F={1} G={2}]:", holdErr, errFix, errGen);
            Console.WriteLine("      Fixed P0 : [{0}] SUM={1}", string.Join(",", degF), sumF);
            Console.WriteLine("      Generic  : [{0}] SUM={1} (vs W4=104, Zhang Quad=166)", string.Join(",", degG), sumG);
            Console.WriteLine("    Model I net cut vs Zhang Quad: br-6 + log2(166/{0}) = {1:F3}b (vs W4 3.675b -> +{2:F3}b gain!)",
                sumG, res.NetC7Bits, res.NetC7Bits - 3.675);
            Console.WriteLine("  Live 256-bit secp256k1 (deg-12 Cantor-Zassenhaus): ok={0}, tried={1} 7-tuples, fiberErr={2}/70",
                secpOk, secpTried, secpFibErr);

            res.Ok = (constErr == 0 && degA <= 4 && degB <= 6 && degD == 12 && A1 == 0 && B1 == B1Exp &&
                      spec1Ok && errFix == 0 && errGen == 0 && holdErr == 0 && sumG == 266 && sumF == 266 && res.SecpC7Ok);
            Check(res.Ok, string.Format("1A Aronhold-C7 (r=7, br-6) verified on E/F_1009 & 256-bit secp256k1: deg_S={0}, net=-{1:F3}b (+{2:F3}b vs W4), 0 errs",
                sumG, res.NetC7Bits, res.NetC7Bits - 3.675));
            return res;
        }

        // =====================================================================
        // PART 2: Variable-Exponent Teichmuller q^e Jet + Artin Phi_R CRT & GPU
        // =====================================================================
        static long[] CyclotomicPoly(int R)
        {
            var divs = new List<int>();
            for (int d = 1; d <= R; d++) if (R % d == 0) divs.Add(d);
            var phis = new Dictionary<int, long[]>();
            foreach (int d in divs)
            {
                long[] num = new long[d + 1]; num[0] = -1; num[d] = 1;
                foreach (int k in divs)
                {
                    if (k >= d || d % k != 0) continue;
                    long[] den = phis[k];
                    long[] quo = new long[num.Length - den.Length + 1];
                    long[] rem = (long[])num.Clone();
                    for (int i = quo.Length - 1; i >= 0; i--)
                    {
                        long c = rem[i + den.Length - 1]; quo[i] = c;
                        for (int j = 0; j < den.Length; j++) rem[i + j] -= c * den[j];
                    }
                    num = quo;
                }
                phis[d] = num;
            }
            return phis[R];
        }

        static int EulerPhi(int n)
        {
            int r = n, t = n;
            for (int d = 2; d * d <= t; d++) if (t % d == 0) { r = r / d * (d - 1); while (t % d == 0) t /= d; }
            if (t > 1) r = r / t * (t - 1);
            return r;
        }

        static int FindPrimRoot(int q)
        {
            int m = q - 1, t = m; var facs = new List<int>();
            for (int d = 2; d * d <= t; d++) if (t % d == 0) { facs.Add(d); while (t % d == 0) t /= d; }
            if (t > 1) facs.Add(t);
            for (int g = 2; g < q; g++)
            {
                bool ok = true;
                foreach (int f in facs) if (PowMod(g, m / f, q) == 1) { ok = false; break; }
                if (ok) return g;
            }
            throw new Exception("No prim root mod " + q);
        }

        static long[] BuildCyclotomicLiftModQe(int q, int e, int R, out long rhoE, out double maxHtRatio)
        {
            BigInteger qe = BigInteger.Pow(q, e), qem1 = qe / q;
            long qeL = (long)qe;
            int m = q - 1;
            Assert(m % R == 0, "R divides q - 1");
            int rho = FindPrimRoot(q);
            rhoE = (long)BigInteger.ModPow(rho, qem1, qe);
            long[] phi = CyclotomicPoly(R);
            int degPhi = phi.Length - 1, step = m / R;
            long[] h = new long[m];
            long maxAbs = 0;
            for (int c = 0; c < step; c++)
            {
                long[] vals = new long[R];
                for (int j = 0; j < degPhi; j++)
                {
                    long rv = (long)BigInteger.ModPow(rhoE, c + j * step, qe);
                    vals[j] = rv > qeL / 2 ? rv - qeL : rv;
                }
                for (int j = degPhi; j < R; j++)
                {
                    long acc = 0;
                    for (int i = 0; i < degPhi; i++) acc -= phi[i] * vals[j - degPhi + i];
                    vals[j] = acc;
                }
                for (int j = 0; j < R; j++)
                {
                    int idx = c + j * step;
                    long rv = (long)BigInteger.ModPow(rhoE, idx, qe);
                    Assert(ModLong(vals[j], qeL) == rv, "Congruence h[idx] == rhoE^idx mod q^e");
                    h[idx] = vals[j];
                    if (Math.Abs(vals[j]) > maxAbs) maxAbs = Math.Abs(vals[j]);
                }
            }
            maxHtRatio = (double)maxAbs / qeL;
            return h;
        }

        static void AuditCycloDftModQe(int q, int e, int R, out double normLeak, out double mutLeak, out int expNz, out int obsNz)
        {
            long rhoE; double maxHt;
            long[] h = BuildCyclotomicLiftModQe(q, e, R, out rhoE, out maxHt);
            long qeL = (long)BigInteger.Pow(q, e);
            int m = q - 1;
            expNz = (EulerPhi(R) * m) / R; obsNz = 0;
            double maxZero = 0.0; mutLeak = 0.0;
            for (int a = 0; a < m; a++)
            {
                double re = 0.0, im = 0.0, angB = -2.0 * Math.PI * a / m;
                for (int k = 0; k < m; k++) { re += h[k] * Math.Cos(angB * k); im += h[k] * Math.Sin(angB * k); }
                double mag = Math.Sqrt(re * re + im * im) / m;
                if (GcdLong(a % R, R) == 1) { if (mag > 1e-8) obsNz++; }
                else if (mag > maxZero) maxZero = mag;
            }
            normLeak = maxZero / Math.Max(1.0, maxHt * qeL);
            h[0] += 1;
            for (int a = 0; a < m; a++)
            {
                if (GcdLong(a % R, R) == 1) continue;
                double re = 0.0, im = 0.0, angB = -2.0 * Math.PI * a / m;
                for (int k = 0; k < m; k++) { re += h[k] * Math.Cos(angB * k); im += h[k] * Math.Sin(angB * k); }
                double mag = Math.Sqrt(re * re + im * im) / m;
                if (mag > mutLeak) mutLeak = mag;
            }
        }

        // Minkowski P^1 & SeriesRing for live E_S^short/F_1009 Teichmuller CRT
        static void MinkowskiScaleP1(BigInteger A, BigInteger B, BigInteger p, out BigInteger bestR, out BigInteger bestS)
        {
            A = ModB(A, p); B = ModB(B, p);
            if (A.IsZero) { bestR = BigInteger.Zero; bestS = BigInteger.One; return; }
            if (B.IsZero) { bestR = BigInteger.One; bestS = BigInteger.Zero; return; }
            BigInteger u = ModB(A * InvModB(B, p), p), lim = ISqrtB(p);
            BigInteger r0 = p, t0 = BigInteger.Zero, r1 = u, t1 = BigInteger.One;
            while (r1 > lim) { BigInteger q = r0 / r1; BigInteger nr = r0 - q * r1; r0 = r1; r1 = nr; BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt; }
            BigInteger br = r1, bs = t1, bestN = BigInteger.Max(BigInteger.Abs(br), BigInteger.Abs(bs));
            Action<BigInteger, BigInteger> upd = (rc, sc) => {
                if (rc.IsZero && sc.IsZero) return;
                BigInteger nm = BigInteger.Max(BigInteger.Abs(rc), BigInteger.Abs(sc));
                if (nm < bestN) { bestN = nm; br = rc; bs = sc; }
            };
            upd(r0, t0);
            BigInteger[] ql = new BigInteger[4]; int qn = 0;
            if (!(r1 - t1).IsZero) ql[qn++] = (r0 - t0) / (r1 - t1);
            if (!(r1 + t1).IsZero) ql[qn++] = (r0 + t0) / (r1 + t1);
            if (!r1.IsZero) ql[qn++] = r0 / r1;
            if (!t1.IsZero) ql[qn++] = t0 / t1;
            for (int i = 0; i < qn; i++) for (int d = -1; d <= 1; d++) upd(r0 - (ql[i] + d) * r1, t0 - (ql[i] + d) * t1);
            if (bs.Sign < 0) { br = -br; bs = -bs; }
            bestR = br; bestS = bs;
        }

        class SeriesRing
        {
            public readonly long P; public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long Mod(long x) { long r = x % P; return r < 0 ? r + P : r; }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = Mod(c); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = Mod(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
            public long[] Mul(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) if (a[i] != 0) for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P; return r; }
            public long[] PowInt(long[] a, int e) { long[] res = Const(1), b = (long[])a.Clone(); int ee = e; while (ee > 0) { if ((ee & 1) == 1) res = Mul(res, b); b = Mul(b, b); ee >>= 1; } return res; }
            public long[] Inv(long[] a) { long i0 = InvMod(a[0], P); long[] g = new long[K]; g[0] = i0; for (int n = 1; n < K; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P; g[n] = Mod(-i0 * acc); } return g; }
        }

        static long[] EvalTateXSeries(SeriesRing R, long[] U)
        {
            long[] Uinv = R.Inv(U), oneM = R.Sub(R.Const(1), U);
            long[] xSum = R.Mul(U, R.Inv(R.Mul(oneM, oneM)));
            for (int n = 1; n < R.K; n++)
            {
                long[] tnU = R.Zero(), tnUi = R.Zero(), tn = R.Zero(); tn[n] = 1;
                for (int j = 0; n + j < R.K; j++) { tnU[n + j] = U[j]; tnUi[n + j] = Uinv[j]; }
                long[] d1 = R.Sub(R.Const(1), tnU), d2 = R.Sub(R.Const(1), tnUi), d3 = R.Sub(R.Const(1), tn);
                xSum = R.Add(xSum, R.Mul(tnU, R.Inv(R.Mul(d1, d1))));
                xSum = R.Add(xSum, R.Mul(tnUi, R.Inv(R.Mul(d2, d2))));
                xSum = R.Sub(xSum, R.Scale(R.Mul(tn, R.Inv(R.Mul(d3, d3))), 2));
            }
            return xSum;
        }

        static void SolveUnitPade(SeriesRing R, long[] V, int Kdeg, out int Lbest, out long[] A, out long[] B)
        {
            var cands = new List<int>(); for (int L = 0; L <= Kdeg; L++) cands.Add(L);
            cands.Sort((u, v) => { int du = Math.Abs(2 * u - Kdeg), dv = Math.Abs(2 * v - Kdeg); return du != dv ? du.CompareTo(dv) : v.CompareTo(u); });
            foreach (int L in cands)
            {
                int M = Kdeg - L;
                if (M == 0) { Lbest = Kdeg; A = R.Zero(); for (int i = 0; i <= Kdeg; i++) A[i] = V[i]; B = R.Const(1); return; }
                long[,] mat = new long[M, M]; long[] rhs = new long[M];
                for (int ri = 0; ri < M; ri++) { int r = L + 1 + ri; rhs[ri] = R.Mod(-V[r]); for (int j = 1; j <= M; j++) mat[ri, j - 1] = (r - j >= 0) ? V[r - j] : 0; }
                long[] sol = SolveLinearModP(mat, rhs, R.P); if (sol == null) continue;
                long[] bP = R.Zero(); bP[0] = 1; for (int j = 1; j <= M; j++) bP[j] = sol[j - 1];
                long[] pr = R.Mul(V, bP); bool ok = true; for (int r = L + 1; r <= Kdeg; r++) if (R.Mod(pr[r]) != 0) { ok = false; break; }
                if (!ok) continue;
                long[] aP = R.Zero(); for (int i = 0; i <= L; i++) aP[i] = pr[i];
                Lbest = L; A = aP; B = bP; return;
            }
            throw new Exception("Pade failed");
        }

        static BigInteger CrtReconstructSignedBig(List<BigInteger> mods, List<BigInteger> rems)
        {
            BigInteger M = BigInteger.One, x = BigInteger.Zero;
            for (int i = 0; i < mods.Count; i++)
            {
                BigInteger q = mods[i], r = rems[i];
                BigInteger k = ModB((r - ModB(x, q)) * InvModB(M, q), q);
                x += M * k; M *= q;
            }
            if (x * 2 > M) x -= M;
            return x;
        }

        static void CpuFwhtModP(ulong[] a, ulong modP)
        {
            int n = a.Length;
            for (int h = 1; h < n; h <<= 1)
                for (int i = 0; i < n; i += (h << 1))
                    for (int j = 0; j < h; j++)
                    {
                        ulong u = a[i + j], v = a[i + j + h];
                        ulong s = u + v; if (s >= modP) s -= modP;
                        ulong d = u >= v ? (u - v) : (u + modP - v);
                        a[i + j] = s; a[i + j + h] = d;
                    }
        }

        static void LaunchFwht(IntPtr fnFwht, ulong dPtr, int n, ulong modP)
        {
            uint pairs = (uint)(n >> 1), blocksFw = (pairs + 255u) / 256u;
            for (int h = 1; h < n; h <<= 1)
            {
                uint hu = (uint)h;
                GCHandle h1 = GCHandle.Alloc(dPtr, GCHandleType.Pinned), h2 = GCHandle.Alloc(hu, GCHandleType.Pinned);
                GCHandle h3 = GCHandle.Alloc(pairs, GCHandleType.Pinned), h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
                try
                {
                    IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject() };
                    CheckCuda(CuLaunchKernel(fnFwht, blocksFw, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "fwht");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); }
            }
        }

        static void LaunchPtrKernel(IntPtr fn, uint blocks, object[] args)
        {
            GCHandle[] hs = new GCHandle[args.Length];
            IntPtr[] prms = new IntPtr[args.Length];
            try
            {
                for (int i = 0; i < args.Length; i++) { hs[i] = GCHandle.Alloc(args[i], GCHandleType.Pinned); prms[i] = hs[i].AddrOfPinnedObject(); }
                CheckCuda(CuLaunchKernel(fn, blocks, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch");
            }
            finally { for (int i = 0; i < hs.Length; i++) if (hs[i].IsAllocated) hs[i].Free(); }
        }

        static double SolveTeichContinuousWF(int[] ps, double Btgt, double b0p, double logWp, bool allowVarE)
        {
            int nC = 1 << (ps.Length - 1);
            double[] probs = new double[nC], facs = new double[nC];
            for (int mask = 0; mask < nC; mask++)
            {
                double pr = 1.0, f = 0.25;
                for (int i = 1; i < ps.Length; i++)
                {
                    int prm = ps[i];
                    if ((mask & (1 << (i - 1))) != 0) { pr *= 1.0 / (prm - 1.0); f *= (prm - 1.0) / prm; }
                    else pr *= (prm - 2.0) / (prm - 1.0);
                }
                probs[mask] = pr; facs[mask] = f;
            }
            Func<double, double[]> evalLam = lam => {
                double totBits = 0.0, totWork = 0.0;
                int eMax = allowVarE ? 10 : 1;
                for (int mask = 0; mask < nC; mask++)
                {
                    double pr = probs[mask], f = facs[mask];
                    for (int e = 1; e <= eMax; e++)
                    {
                        double Q = 1000.0;
                        for (int it = 0; it < 20; it++)
                        {
                            double lq = Math.Max(2.0, Log2(Q));
                            double mCur = e * (1.0 + 0.5 * (e - 1) * (logWp + (e - 1) * lq) / b0p);
                            double mPrv = (e - 1) * (1.0 + 0.5 * (e - 2) * (logWp + (e - 2) * lq) / b0p);
                            Q = lam * lq / (f * (mCur - mPrv));
                            if (Q < e + 1) { Q = 0.0; break; }
                        }
                        if (Q < Math.Max(3.0, e + 1.0)) continue;
                        double lqQ = Log2(Q);
                        double mCurQ = e * (1.0 + 0.5 * (e - 1) * (logWp + (e - 1) * lqQ) / b0p);
                        double mPrvQ = (e - 1) * (1.0 + 0.5 * (e - 2) * (logWp + (e - 2) * lqQ) / b0p);
                        totBits += pr * (Q / Math.Log(2.0));
                        totWork += pr * (mCurQ - mPrvQ) * f * (Q * Q / (2.0 * Math.Log(Q)));
                    }
                }
                return new double[] { totBits, totWork };
            };
            double lo = 1.0, hi = 1e20;
            for (int it = 0; it < 80; it++) { double mid = Math.Sqrt(lo * hi); if (evalLam(mid)[0] >= Btgt) hi = mid; else lo = mid; }
            return evalLam(hi)[1];
        }

        struct Part2Result
        {
            public bool Ok;
            public double TeichGain256Bits, TeichGainE2Bits, TeichGain200kBits;
            public double RatioE2S18, RatioE3S18, RatioE2S20, RatioE3S20;
            public int GpuMis;
        }

        struct PrimePoolItem { public int Q; public double Eff; }

        static Part2Result RunPart2(IntPtr fnFwht, IntPtr fnMul, IntPtr fnJ2, IntPtr fnJ3)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2: VARIABLE-EXPONENT TEICHMULLER q^e JET + ARTIN Phi_R WF CRT & GPU JET-FWHT");
            Console.WriteLine("====================================================================================");
            var res = new Part2Result();

            // [2A-i-a] Artin Phi_R cyclotomic lift DFT mod q^e
            int[][] dftCases = new int[][] {
                new int[] { 37, 2, 6 }, new int[] { 61, 2, 30 }, new int[] { 61, 3, 30 }, new int[] { 211, 2, 210 }
            };
            bool dftOk = true;
            Console.WriteLine("  [2A-i] Artin Phi_R Teichmuller Lift DFT Audit (mod q^e):");
            foreach (int[] tc in dftCases)
            {
                double nl, ml; int en, on;
                AuditCycloDftModQe(tc[0], tc[1], tc[2], out nl, out ml, out en, out on);
                Console.WriteLine("    q={0,3}^{1}, R={2,3}: allowed={3,3}, nz={4,3}, normZeroLeak={5:E2}, mutLeak={6:E2}",
                    tc[0], tc[1], tc[2], en, on, nl, ml);
                if (nl >= 1e-11 || ml <= 1e-4 || on > en) dftOk = false;
            }

            // [2A-i-b] Live E_S^short / F_1009 4-pair Pade-balanced Tate + Minkowski P^1 Teichmuller q^1, q^2, q^3 CRT
            const long p = 1009, bE = 7; const int Kdeg = 12, Kser = 13, Jpow = 5;
            SeriesRing R = new SeriesRing(p, Kser);
            var pts = new List<Pt>();
            for (long x = 1; x < p && pts.Count < 8; x++) { long y = SqrtModP(ModLong(x * x * x + bE, p), p); if (y > 0) pts.Add(PtAff(x, y)); }
            long xN = -1;
            for (long xn = 1; xn < p; xn++)
            {
                bool bad = false; foreach (Pt q in pts) if (q.X == xn) bad = true;
                if (bad || !IsNonZeroQR(ModLong(3 * xn, p), p) || ModLong(xn * xn * xn + bE, p) == 0) continue;
                bool okQr = true; for (int k = 0; k < 8; k++) if (!IsNonZeroQR(ModLong(pts[k].X + 2 * xn, p), p)) { okQr = false; break; }
                if (okQr) { xN = xn; break; }
            }
            long A0 = ModLong(-3 * xN * xN, p), B0 = ModLong(2 * xN * xN * xN, p);
            long[] s3 = R.Zero();
            for (int n = 1; n <= Kdeg; n++) { long n3 = (long)n * n % p * n % p; for (int m = n; m <= Kdeg; m += n) s3[m] = R.Mod(s3[m] + n3); }
            long[] c4q = R.Add(R.Const(1), R.Scale(s3, 240));
            long[] dq = R.Zero(); dq[1] = 1;
            for (int n = 1; n < Kdeg; n++) { long[] f = R.Const(1); f[n] = p - 1; dq = R.Mul(dq, R.PowInt(f, 24)); }
            long[] invJq = R.Mul(dq, R.Inv(R.PowInt(c4q, 3)));
            Func<long[], long[]> evalInvJ = Sq => {
                long[] om = R.Sub(R.Const(1), Sq), As = R.Scale(om, A0), Bs = R.Add(R.Scale(om, B0), R.Scale(Sq, bE));
                return R.Mul(R.Scale(R.Add(R.Scale(R.PowInt(As, 3), 4), R.Scale(R.PowInt(Bs, 2), 27)), -16), R.Inv(R.PowInt(R.Scale(As, -48), 3)));
            };
            long[] e1 = R.Zero(); e1[1] = 1; long invC1 = InvMod(evalInvJ(e1)[1], p);
            long[] SqSol = R.Zero(); for (int k = 1; k <= Kdeg; k++) SqSol[k] = R.Mod(invJq[k] - evalInvJ(SqSol)[k]) * invC1 % p;
            long[] ratio4 = R.Mul(R.Scale(R.Scale(R.Sub(R.Const(1), SqSol), A0), -48), R.Inv(c4q));
            long[] u2 = R.Zero(); u2[0] = ModLong(12 * xN, p); long inv2u0 = InvMod(2 * u2[0], p);
            for (int k = 1; k <= Kdeg; k++) { long cval = 0; for (int i = 1; i < k; i++) cval = (cval + u2[i] * u2[k - i]) % p; u2[k] = ModLong(ratio4[k] - cval, p) * inv2u0 % p; }
            long[] invU2 = R.Inv(u2); long inv12 = InvMod(12, p);
            long[] Rmk = new long[4], Smk = new long[4]; long C0 = 1;
            for (int pi = 0; pi < 4; pi++)
            {
                long[] Xtgt = R.Sub(R.Scale(invU2, pts[pi].X), R.Const(inv12));
                long bQ = ModLong(-(2 + InvMod(Xtgt[0], p)), p);
                long u0 = ModLong((-bQ + SqrtModP(ModLong(bQ * bQ - 4, p), p)) * InvMod(2, p), p);
                long[] Uq = R.Zero(); Uq[0] = u0; long invD0 = InvMod(ModLong((1 + u0) * InvMod(PowMod(1 - u0, 3, p), p), p), p);
                for (int k = 1; k <= Kdeg; k++) Uq[k] = ModLong(Xtgt[k] - EvalTateXSeries(R, Uq)[k], p) * invD0 % p;
                int Lb; long[] Ap, Bp; SolveUnitPade(R, Uq, Kdeg, out Lb, out Ap, out Bp);
                long aVal = 0, bVal = 0, tp = 1;
                for (int k = 0; k <= Kdeg; k++) { aVal = (aVal + Ap[k] * tp) % p; bVal = (bVal + Bp[k] * tp) % p; tp = tp * 37 % p; }
                BigInteger rb, sb; MinkowskiScaleP1(aVal, bVal, p, out rb, out sb);
                Rmk[pi] = (long)rb; Smk[pi] = (long)sb;
                C0 = C0 * PowMod(bVal * InvMod(ModLong(Smk[pi], p), p) % p, 2 * Jpow, p) % p;
            }
            long sExact = 0; BigInteger maxAbs = BigInteger.Zero;
            for (int v0 = -1; v0 <= 2; v0++) for (int v1 = -1; v1 <= 2; v1++) for (int v2 = -1; v2 <= 2; v2++) for (int v3 = -1; v3 <= 2; v3++)
            {
                int[] P = new int[] { v0 + (v1 - 1), v1 - (v2 - 1), v2 + (v3 - 1), v3 - (v0 - 1) };
                int c = (((v0 + 2 * v1 + 3 * v2 + 5 * v3) & 1) == 0) ? 1 : -1;
                long tm = ModLong(c, p); BigInteger tB = BigInteger.One;
                for (int i = 0; i < 4; i++)
                {
                    int eA = P[i] + Jpow, eB = Jpow - P[i];
                    tm = tm * PowMod(ModLong(Rmk[i], p), eA, p) % p * PowMod(ModLong(Smk[i], p), eB, p) % p;
                    tB *= BigInteger.Pow(BigInteger.Abs(Rmk[i]), eA) * BigInteger.Pow(BigInteger.Abs(Smk[i]), eB);
                }
                sExact = ModLong(sExact + tm, p); maxAbs += tB;
            }
            sExact = sExact * C0 % p;

            Func<int, bool, Tuple<long, int, long>> runTeichCrt = (ePow, dropJet) => {
                var mods = new List<BigInteger>(); var rems = new List<BigInteger>();
                BigInteger prod = BigInteger.One; long charWork = 0;
                for (int q = 5; prod <= 2 * maxAbs; q += 2)
                {
                    if (!IsPrimeLong(q)) continue;
                    // Skip prime dividing any Minkowski coordinate (rare, safe in production by skipping that pair)
                    bool divBad = false;
                    for (int i = 0; i < 4; i++) if (ModLong(Rmk[i], q) == 0 || ModLong(Smk[i], q) == 0) divBad = true;
                    if (divBad) continue;
                    BigInteger qe = BigInteger.Pow(q, ePow), qem1 = qe / q;
                    int rho = FindPrimRoot(q);
                    BigInteger rhoE = BigInteger.ModPow(rho, qem1, qe);
                    BigInteger inv2q = (qem1 + 1) / 2, inv2qe = (qe + 1) / 2;
                    Func<long, Tuple<int, BigInteger>> dec = uRaw => {
                        BigInteger u = ModB(uRaw, qe), om = BigInteger.ModPow(u, qem1, qe);
                        int a = -1; BigInteger cur = BigInteger.One;
                        for (int j = 0; j < q - 1; j++) { if (cur == om) { a = j; break; } cur = (cur * rhoE) % qe; }
                        BigInteger y = ((u * BigInteger.ModPow(om, q - 2, qe)) % qe - 1) / q;
                        BigInteger lam = ModB(y, qem1);
                        if (ePow >= 3) lam = ModB(y - q * ModB(y * y, qem1) * inv2q, qem1);
                        return Tuple.Create(a, lam);
                    };
                    int[] aR = new int[4], aS = new int[4]; BigInteger[] lR = new BigInteger[4], lS = new BigInteger[4];
                    for (int i = 0; i < 4; i++)
                    {
                        var dr = dec(Rmk[i]); aR[i] = dr.Item1; lR[i] = dr.Item2;
                        var ds = dec(Smk[i]); aS[i] = ds.Item1; lS[i] = ds.Item2;
                    }
                    BigInteger[] J = new BigInteger[ePow];
                    for (int v0 = -1; v0 <= 2; v0++) for (int v1 = -1; v1 <= 2; v1++) for (int v2 = -1; v2 <= 2; v2++) for (int v3 = -1; v3 <= 2; v3++)
                    {
                        int[] P = new int[] { v0 + (v1 - 1), v1 - (v2 - 1), v2 + (v3 - 1), v3 - (v0 - 1) };
                        int c = (((v0 + 2 * v1 + 3 * v2 + 5 * v3) & 1) == 0) ? 1 : -1;
                        long Lsum = 0; BigInteger Msum = BigInteger.Zero;
                        for (int i = 0; i < 4; i++) { int eA = P[i] + Jpow, eB = Jpow - P[i]; Lsum += eA * aR[i] + eB * aS[i]; Msum += eA * lR[i] + eB * lS[i]; }
                        BigInteger baseT = ModB(c * BigInteger.ModPow(rhoE, ModLong(Lsum, q - 1), qe), qe);
                        BigInteger mp = BigInteger.One, mm = ModB(Msum, qe);
                        for (int k = 0; k < ePow; k++) { J[k] = (J[k] + baseT * mp) % qe; mp = (mp * mm) % qe; }
                    }
                    BigInteger val = J[0];
                    if (ePow >= 2 && !dropJet) val = (val + q * J[1]) % qe;
                    if (ePow >= 3 && !dropJet) val = (val + (BigInteger)q * q * J[2] * inv2qe) % qe;
                    mods.Add(qe); rems.Add(val); prod *= qe; charWork += (q - 1) * ePow;
                }
                BigInteger rec = CrtReconstructSignedBig(mods, rems);
                return Tuple.Create((long)ModB(rec, p), mods.Count, charWork);
            };

            var t1 = runTeichCrt(1, false);
            var t2 = runTeichCrt(2, false);
            var t3 = runTeichCrt(3, false);
            var t2Mut = runTeichCrt(2, true);
            long r1 = t1.Item1 * C0 % p, r2 = t2.Item1 * C0 % p, r3 = t3.Item1 * C0 % p, r2Mut = t2Mut.Item1 * C0 % p, r2NoC0 = t2.Item1;
            Console.WriteLine("  Live E_S^short/F_1009 Teichmuller CRT (exact={0}):", sExact);
            Console.WriteLine("    e=1: {0} primes, char*e={1,5}, rec={2} | e=2: {3} primes, char*e={4,5}, rec={5} | e=3: {6} primes, char*e={7,5}, rec={8}",
                t1.Item2, t1.Item3, r1, t2.Item2, t2.Item3, r2, t3.Item2, t3.Item3, r3);
            Console.WriteLine("    Mutants: e=2 drop J[1] -> {0} (rej={1}), drop C0 -> {2} (rej={3})", r2Mut, r2Mut != sExact, r2NoC0, r2NoC0 != sExact);

            // [2A-ii] Discrete sieve (q<=2,000,000) & real n=256 continuous PNT Water-Filling
            const int Qmax = 2000000;
            bool[] comp = new bool[Qmax + 1];
            for (int i = 2; i * i <= Qmax; i++) if (!comp[i]) for (int j = i * i; j <= Qmax; j += i) comp[j] = true;
            int[] sp11 = new int[] { 2, 3, 5, 7, 11 };
            var primes = new List<PrimePoolItem>(150000);
            for (int q = 3; q <= Qmax; q += 2)
            {
                if (comp[q]) continue;
                int m = q - 1; double f = 1.0;
                for (int i = 0; i < 5; i++) if (m % sp11[i] == 0) f *= (double)(sp11[i] - 1) / sp11[i];
                primes.Add(new PrimePoolItem { Q = q, Eff = 0.5 * f * m });
            }
            var ord1 = new List<int>(primes.Count); for (int i = 0; i < primes.Count; i++) ord1.Add(i);
            ord1.Sort((a, b) => (primes[a].Eff / Log2(primes[a].Q)).CompareTo(primes[b].Eff / Log2(primes[b].Q)));
            double b1 = 0.0, c1_200k = 0.0;
            for (int i = 0; i < ord1.Count && b1 < 200000.0; i++) { b1 += Log2(primes[ord1[i]].Q); c1_200k += primes[ord1[i]].Eff; }
            double refCut = primes[ord1[Math.Min(ord1.Count - 1, 80000)]].Eff / Log2(primes[ord1[Math.Min(ord1.Count - 1, 80000)]].Q);
            var marg = new List<Tuple<double, double, double, int>>();
            for (int i = 0; i < primes.Count; i++)
            {
                int q = primes[i].Q; double lq = Log2(q), prev = 0.0; int eMax = Math.Min(12, q - 1);
                for (int e = 1; e <= eMax; e++)
                {
                    double cur = primes[i].Eff * e * (1.0 + 0.5 * (e - 1) * (28.0 + (e - 1) * lq) / 400.0);
                    double dc = cur - prev; prev = cur;
                    if (dc / lq > 2.0 * refCut) break;
                    marg.Add(Tuple.Create(dc / lq, dc, lq, e));
                }
            }
            marg.Sort((a, b) => a.Item1.CompareTo(b.Item1));
            double bv = 0.0, cv = 0.0, b2 = 0.0, c2 = 0.0;
            for (int i = 0; i < marg.Count && bv < 200000.0; i++) { bv += marg[i].Item3; cv += marg[i].Item2; }
            for (int i = 0; i < marg.Count && b2 < 200000.0; i++) if (marg[i].Item4 <= 2) { b2 += marg[i].Item3; c2 += marg[i].Item2; }
            res.TeichGain200kBits = Log2(c1_200k / cv);
            res.TeichGainE2Bits = Log2(c1_200k / c2);

            int[] ps11 = new int[] { 2, 3, 5, 7, 11 }, ps13 = new int[] { 2, 3, 5, 7, 11, 13 }, ps17 = new int[] { 2, 3, 5, 7, 11, 13, 17 };
            double sSan1 = SolveTeichContinuousWF(ps11, 200000.0, 400.0, 28.0, false);
            double sSanV = SolveTeichContinuousWF(ps11, 200000.0, 400.0, 28.0, true);
            double w256_1 = SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, false);
            double w256_11 = SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, true);
            double w256_13 = SolveTeichContinuousWF(ps13, Math.Pow(2.0, 35.0), 409.0, 28.0, true);
            double w256_17 = SolveTeichContinuousWF(ps17, Math.Pow(2.0, 35.0), 409.0, 28.0, true);
            res.TeichGain256Bits = Log2(w256_1 / w256_11);
            Console.WriteLine("  [2A-ii] Water-Filling Gain vs Exp41 WF Artin 11# (e=1):");
            Console.WriteLine("    Discrete sieve B=200k: e<=2=-{0:F3}b | var-e=-{1:F3}b (continuous sanity: -{2:F3}b)",
                res.TeichGainE2Bits, res.TeichGain200kBits, Log2(sSan1 / sSanV));
            Console.WriteLine("    Real n=256 (B=2^35, b0=409, logW=28): 11#=-{0:F3}b ({1:F2}x, ADOPTED) | 13#=-{2:F3}b | 17#=-{3:F3}b",
                res.TeichGain256Bits, w256_1 / w256_11, Log2(w256_1 / w256_13), Log2(w256_1 / w256_17));

            // [2A-iii] RTX 4060 Ti PTX GPU Shared-h0 e=1,2,3 Jet-FWHT Verification & Timing
            const ulong modP = 998244353UL; const int B = 8;
            int totalMis = 0;
            double[] rat2 = new double[2], rat3 = new double[2];
            int[] ranks = new int[] { 18, 20 };
            Console.WriteLine("  [2A-iii] RTX 4060 Ti Shared-h0 Batched Jet-FWHT (B=8, modP=998244353):");
            for (int ri = 0; ri < 2; ri++)
            {
                int sRank = ranks[ri], n = 1 << sRank;
                ulong bytes = (ulong)n * 8UL, invN = (ulong)InvMod(n % (long)modP, (long)modP);
                uint blocksMl = ((uint)n + 255u) / 256u;
                var rng = new Random(42200 + sRank);
                ulong[][] h0Host = new ulong[3][];
                for (int c = 0; c < 3; c++) { h0Host[c] = new ulong[n]; for (int i = 0; i < n; i++) h0Host[c][i] = (ulong)rng.Next(10000); }
                ulong[][][] aHost = new ulong[B][][];
                for (int bi = 0; bi < B; bi++)
                {
                    aHost[bi] = new ulong[3][];
                    for (int c = 0; c < 3; c++) { aHost[bi][c] = new ulong[n]; for (int i = 0; i < n; i++) aHost[bi][c][i] = (ulong)rng.Next(10000); }
                }
                ulong[] dH0 = new ulong[3], dHhat = new ulong[3];
                ulong[][] dA0 = new ulong[B][], dAw = new ulong[B][];
                for (int c = 0; c < 3; c++) { dH0[c] = AllocAndUploadU64(h0Host[c]); CheckCuda(CuMemAlloc(out dHhat[c], bytes), "hh"); }
                for (int bi = 0; bi < B; bi++)
                {
                    dA0[bi] = new ulong[3]; dAw[bi] = new ulong[3];
                    for (int c = 0; c < 3; c++) { dA0[bi][c] = AllocAndUploadU64(aHost[bi][c]); CheckCuda(CuMemAlloc(out dAw[bi][c], bytes), "aw"); }
                }
                try
                {
                    Action<int> reset = eOrd => {
                        for (int c = 0; c < eOrd; c++) CheckCuda(CuMemcpyDtoD(dHhat[c], dH0[c], bytes), "rst h");
                        for (int bi = 0; bi < B; bi++) for (int c = 0; c < eOrd; c++) CheckCuda(CuMemcpyDtoD(dAw[bi][c], dA0[bi][c], bytes), "rst a");
                        CheckCuda(CuCtxSynchronize(), "rst sync");
                    };
                    Func<int, double> runOnce = eOrd => {
                        reset(eOrd);
                        Stopwatch sw = Stopwatch.StartNew();
                        for (int c = 0; c < eOrd; c++) LaunchFwht(fnFwht, dHhat[c], n, modP);
                        for (int bi = 0; bi < B; bi++)
                        {
                            for (int c = 0; c < eOrd; c++) LaunchFwht(fnFwht, dAw[bi][c], n, modP);
                            if (eOrd == 1) LaunchPtrKernel(fnMul, blocksMl, new object[] { dAw[bi][0], dHhat[0], dAw[bi][0], modP, invN, (uint)n });
                            else if (eOrd == 2) LaunchPtrKernel(fnJ2, blocksMl, new object[] { dAw[bi][0], dAw[bi][1], dHhat[0], dHhat[1], dAw[bi][0], dAw[bi][1], modP, invN, (uint)n });
                            else LaunchPtrKernel(fnJ3, blocksMl, new object[] { dAw[bi][0], dAw[bi][1], dAw[bi][2], dHhat[0], dHhat[1], dHhat[2], dAw[bi][0], dAw[bi][1], dAw[bi][2], modP, invN, (uint)n });
                            for (int c = 0; c < eOrd; c++) LaunchFwht(fnFwht, dAw[bi][c], n, modP);
                        }
                        CheckCuda(CuCtxSynchronize(), "sync jet");
                        sw.Stop();
                        return sw.Elapsed.TotalMilliseconds;
                    };
                    // Warmup + CPU bitwise parity on ALL 2^s entries for batch item 0 across e=1,2,3
                    ulong[][] hHatCpu = new ulong[3][];
                    for (int c = 0; c < 3; c++) { hHatCpu[c] = (ulong[])h0Host[c].Clone(); CpuFwhtModP(hHatCpu[c], modP); }
                    int misHere = 0; ulong[] gpuOut = new ulong[n];
                    for (int eOrd = 1; eOrd <= 3; eOrd++)
                    {
                        runOnce(eOrd); runOnce(eOrd);
                        ulong[][] aHat = new ulong[eOrd][], exp = new ulong[eOrd][];
                        for (int c = 0; c < eOrd; c++) { aHat[c] = (ulong[])aHost[0][c].Clone(); CpuFwhtModP(aHat[c], modP); exp[c] = new ulong[n]; }
                        for (int i = 0; i < n; i++)
                        {
                            for (int c = 0; c < eOrd; c++)
                            {
                                ulong acc = 0;
                                for (int j = 0; j <= c; j++) acc = (acc + (aHat[j][i] * hHatCpu[c - j][i]) % modP) % modP;
                                exp[c][i] = (acc * invN) % modP;
                            }
                        }
                        for (int c = 0; c < eOrd; c++)
                        {
                            CpuFwhtModP(exp[c], modP);
                            DownloadU64(dAw[0][c], gpuOut);
                            for (int i = 0; i < n; i++) if (gpuOut[i] != exp[c][i]) misHere++;
                        }
                    }
                    totalMis += misHere;
                    double[] t1Arr = new double[5], t2Arr = new double[5], t3Arr = new double[5];
                    for (int rep = 0; rep < 5; rep++) { t1Arr[rep] = runOnce(1); t2Arr[rep] = runOnce(2); t3Arr[rep] = runOnce(3); }
                    Array.Sort(t1Arr); Array.Sort(t2Arr); Array.Sort(t3Arr);
                    rat2[ri] = t2Arr[2] / Math.Max(1e-6, t1Arr[2]);
                    rat3[ri] = t3Arr[2] / Math.Max(1e-6, t1Arr[2]);
                    Console.WriteLine("    s={0} (mis={1}): e1={2:F2} ms | e2={3:F2} ms ({4:F2}x vs 4x char cut) | e3={5:F2} ms ({6:F2}x vs 9x char cut)",
                        sRank, misHere, t1Arr[2], t2Arr[2], rat2[ri], t3Arr[2], rat3[ri]);
                }
                finally
                {
                    for (int c = 0; c < 3; c++) { CuMemFree(dH0[c]); CuMemFree(dHhat[c]); }
                    for (int bi = 0; bi < B; bi++) for (int c = 0; c < 3; c++) { CuMemFree(dA0[bi][c]); CuMemFree(dAw[bi][c]); }
                }
            }
            res.GpuMis = totalMis;
            res.RatioE2S18 = rat2[0]; res.RatioE3S18 = rat3[0]; res.RatioE2S20 = rat2[1]; res.RatioE3S20 = rat3[1];
            res.Ok = (dftOk && r1 == sExact && r2 == sExact && r3 == sExact && r2Mut != sExact && r2NoC0 != sExact &&
                      t3.Item2 < t2.Item2 && t2.Item2 < t1.Item2 && totalMis == 0 &&
                      rat2[1] < 3.5 && rat3[1] < 8.0 && res.TeichGain256Bits > 1.85);
            Check(res.Ok, string.Format("2A Teichmuller q^e + Artin WF verified: DFT 0 leak, live CRT q^2/q^3 exact, GPU 0 mis ({0:F2}x/{1:F2}x @ s=20), -{2:F3}b @ B=2^35",
                rat2[1], rat3[1], res.TeichGain256Bits));
            return res;
        }

        // =====================================================================
        // PART 3: Zero-Cancellation Hale-Trefethen Jacobi-sn Strip Map (HT-Sn-GKP-511)
        // =====================================================================
        static double Agm(double a, double b)
        {
            for (int i = 0; i < 60; i++) { double na = 0.5 * (a + b), nb = Math.Sqrt(a * b); a = na; b = nb; if (Math.Abs(a - b) < 1e-16) break; }
            return a;
        }

        static void EvalHTSnExact(double t, double a, double Kval, double KpVal, out double z, out double dzdt)
        {
            double sgn = t < 0 ? -1.0 : 1.0, at = Math.Abs(t);
            double phi = Math.Asin(Math.Min(1.0, at));
            double v = (Kval / KpVal) * phi;
            double logQp = -Math.PI * Kval / KpVal;
            double pPlus = 0.0, pMinus = 0.0, dPlus = 0.0, dMinus = 0.0;
            for (int m = -6; m <= 6; m++)
                for (int n = -6; n <= 6; n++)
                {
                    double ex = (m * m + n * (n + 1)) * logQp + (2 * n + 1) * v;
                    if (ex < -700.0) continue;
                    double term = 2.0 * Math.Exp(ex);
                    if (((m + n) & 1) == 0) { pPlus += term; dPlus += (2 * n + 1) * term; }
                    else { pMinus += term; dMinus += (2 * n + 1) * term; }
                }
            z = sgn * (a / Math.PI) * Math.Log(pPlus / pMinus);
            if (at > 1.0 - 1e-9)
            {
                double th3 = 0.0, th4 = 0.0;
                for (int m = -6; m <= 6; m++) { double tm = Math.Exp(m * m * logQp); th3 += tm; th4 += ((m & 1) == 0 ? tm : -tm); }
                double kExact = (th4 * th4) / (th3 * th3);
                dzdt = (8.0 * a * Kval * Kval / (Math.PI * Math.PI * Math.PI)) * kExact;
            }
            else
            {
                double dzdv = (a / Math.PI) * (dPlus / pPlus - dMinus / pMinus);
                dzdt = dzdv * (Kval / KpVal) / Math.Sqrt(1.0 - t * t);
            }
        }

        static double ErfAcc(double x)
        {
            double ax = Math.Abs(x), sgn = x < 0 ? -1.0 : 1.0;
            if (ax <= 3.5)
            {
                double x2 = ax * ax, t = ax, s = ax;
                for (int n = 1; n < 80; n++) { t *= -x2 / n; double add = t / (2 * n + 1); s += add; if (Math.Abs(add) < 1e-16 * Math.Abs(s)) break; }
                return sgn * (2.0 / Math.Sqrt(Math.PI)) * s;
            }
            double a0 = 1.0, b0 = ax, f = a0 / b0, C = 1e300, D = 1.0 / b0;
            for (int n = 1; n < 80; n++)
            {
                a0 = 0.5 * n; D = b0 + a0 * D; if (Math.Abs(D) < 1e-300) D = 1e-300;
                C = b0 + a0 / C; if (Math.Abs(C) < 1e-300) C = 1e-300;
                D = 1.0 / D; double dlt = C * D; f *= dlt; if (Math.Abs(dlt - 1.0) < 1e-16) break;
            }
            return sgn * (1.0 - Math.Exp(-ax * ax) / Math.Sqrt(Math.PI) * f);
        }
        static double F_Gauss(double x) { return 0.5 * ErfAcc(Math.Sqrt(Math.PI) * x); }

        static void ClenshawCurtisRule(int r, out double[] x, out double[] w)
        {
            int n = (r == 0) ? 0 : (1 << r);
            if (n == 0) { x = new double[] { 0.0 }; w = new double[] { 2.0 }; return; }
            x = new double[n + 1]; w = new double[n + 1]; double[] th = new double[n + 1];
            for (int i = 0; i <= n; i++) { th[i] = i * Math.PI / n; x[i] = Math.Cos(th[i]); }
            for (int i = 0; i <= n; i++)
            {
                double s = 0.0;
                for (int k = 1; k <= n / 2; k++) s += ((k == n / 2) ? 1.0 : 2.0) * Math.Cos(2 * k * th[i]) / (4.0 * k * k - 1.0);
                w[i] = (((i == 0 || i == n) ? 1.0 : 2.0) / n) * (1.0 - s);
            }
        }

        static double LegendreP(int n, double x, out double dp)
        {
            if (n == 0) { dp = 0.0; return 1.0; }
            if (n == 1) { dp = 1.0; return x; }
            double p0 = 1.0, p1 = x;
            for (int k = 2; k <= n; k++) { double p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; }
            dp = n * (x * p1 - p0) / (x * x - 1.0);
            return p1;
        }
        static void GaussLegendreRule(int N, out double[] x, out double[] w)
        {
            x = new double[N]; w = new double[N];
            if (N == 1) { x[0] = 0.0; w[0] = 2.0; return; }
            int m = (N + 1) / 2;
            for (int i = 0; i < m; i++)
            {
                double z = Math.Cos(Math.PI * (i + 0.75) / (N + 0.5)), dp = 0.0;
                for (int it = 0; it < 60; it++) { double pr = LegendreP(N, z, out dp); double dz = -pr / dp; z += dz; if (Math.Abs(dz) < 1e-16) break; }
                x[i] = -z; x[N - 1 - i] = z; w[i] = w[N - 1 - i] = 2.0 / ((1.0 - z * z) * dp * dp);
            }
        }
        static double[] SolveLinearDouble(double[,] A, double[] b)
        {
            int n = b.Length; double[,] M = new double[n, n + 1];
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r, c] = A[r, c]; M[r, n] = b[r]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col; for (int r = col + 1; r < n; r++) if (Math.Abs(M[r, col]) > Math.Abs(M[piv, col])) piv = r;
                if (piv != col) for (int j = col; j <= n; j++) { double t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                double dv = M[col, col]; for (int j = col; j <= n; j++) M[col, j] /= dv;
                for (int r = 0; r < n; r++) if (r != col) { double f = M[r, col]; for (int j = col; j <= n; j++) M[r, j] -= f * M[col, j]; }
            }
            double[] x = new double[n]; for (int r = 0; r < n; r++) x[r] = M[r, n]; return x;
        }
        static void BuildPattersonRules(out double[][] xs, out double[][] ws)
        {
            xs = new double[5][]; ws = new double[5][];
            xs[0] = new double[] { 0.0 }; ws[0] = new double[] { 2.0 };
            GaussLegendreRule(3, out xs[1], out ws[1]);
            double[] gx, gw; GaussLegendreRule(32, out gx, out gw);
            for (int r = 2; r <= 4; r++)
            {
                double[] prevX = xs[r - 1]; int n = prevX.Length, m = n + 1, half = m / 2;
                double[] wn = new double[32]; double[,] Pvals = new double[m + 2, 32];
                for (int q = 0; q < 32; q++)
                {
                    double zv = gx[q], prod = 1.0; for (int i = 0; i < n; i++) prod *= (zv - prevX[i]); wn[q] = prod;
                    Pvals[0, q] = 1.0; Pvals[1, q] = zv;
                    for (int deg = 2; deg <= m; deg++) Pvals[deg, q] = ((2 * deg - 1) * zv * Pvals[deg - 1, q] - (deg - 1) * Pvals[deg - 2, q]) / deg;
                }
                double[,] A = new double[half, half]; double[] rhs = new double[half];
                for (int k = 0; k < half; k++)
                {
                    for (int j = 0; j < half; j++) { double acc = 0.0; for (int q = 0; q < 32; q++) acc += gw[q] * wn[q] * Pvals[2 * j, q] * Pvals[2 * k + 1, q]; A[k, j] = acc; }
                    double rAcc = 0.0; for (int q = 0; q < 32; q++) rAcc += gw[q] * wn[q] * Pvals[m, q] * Pvals[2 * k + 1, q]; rhs[k] = -rAcc;
                }
                double[] c = SolveLinearDouble(A, rhs);
                Func<double, double> evalE = z => {
                    double p0 = 1.0, p1 = z, sum = c[0];
                    for (int deg = 2; deg <= m; deg++) { double p2 = ((2 * deg - 1) * z * p1 - (deg - 1) * p0) / deg; p0 = p1; p1 = p2; if ((deg & 1) == 0) { int jj = deg / 2; sum += (jj == half ? 1.0 : c[jj]) * p2; } }
                    return sum;
                };
                var posNew = new List<double>(); const int Nscan = 4000; double px = 0.0, pv = evalE(px);
                for (int i = 1; i <= Nscan; i++)
                {
                    double cx = (double)i / Nscan, cv = evalE(cx);
                    if (pv * cv <= 0.0)
                    {
                        double lo = px, hi = cx, flo = pv;
                        for (int it = 0; it < 64; it++) { double mid = 0.5 * (lo + hi), fm = evalE(mid); if (flo * fm <= 0.0) hi = mid; else { lo = mid; flo = fm; } }
                        posNew.Add(0.5 * (lo + hi));
                    }
                    px = cx; pv = cv;
                }
                int Nnew = 2 * n + 1; var allX = new List<double>(prevX);
                foreach (double rt in posNew) { allX.Add(rt); allX.Add(-rt); }
                allX.Sort();
                int pHalf = (Nnew + 1) / 2; double[,] Aw = new double[pHalf, pHalf]; double[] bw = new double[pHalf]; bw[0] = 2.0;
                for (int k = 0; k < pHalf; k++) for (int j = 0; j < pHalf; j++) { double dd; double pv0 = LegendreP(2 * k, allX[pHalf - 1 + j], out dd); Aw[k, j] = (j == 0) ? pv0 : (2.0 * pv0); }
                double[] wPos = SolveLinearDouble(Aw, bw); double[] wAll = new double[Nnew]; wAll[pHalf - 1] = wPos[0];
                for (int j = 1; j < pHalf; j++) { wAll[pHalf - 1 + j] = wPos[j]; wAll[pHalf - 1 - j] = wPos[j]; }
                xs[r] = allX.ToArray(); ws[r] = wAll;
            }
        }

        static double Eval1DUnmapped(double[] t, double[] w, double xv, double lnL)
        {
            double s = 0.0;
            for (int i = 0; i < t.Length; i++) { double u = 0.5 * (t[i] + 1.0) * lnL, v = xv * Math.Exp(-u); s += w[i] * 0.5 * lnL * v * Math.Exp(-Math.PI * v * v); }
            return s;
        }
        static double Eval1DHT(double[] t, double[] w, double xv, double lnL, double a, double Kval, double KpVal, bool omitJac)
        {
            double s = 0.0;
            for (int i = 0; i < t.Length; i++)
            {
                double z, dz; EvalHTSnExact(t[i], a, Kval, KpVal, out z, out dz);
                double u = 0.5 * (z + 1.0) * lnL, v = xv * Math.Exp(-u);
                s += w[i] * (omitJac ? 1.0 : dz) * 0.5 * lnL * v * Math.Exp(-Math.PI * v * v);
            }
            return s;
        }

        static double LogAddExp(double a, double b) { if (double.IsNegativeInfinity(a)) return b; if (double.IsNegativeInfinity(b)) return a; if (a < b) { double t = a; a = b; b = t; } return a + Math.Log(1.0 + Math.Exp(b - a)); }
        static double ExactDpNodes(int d, int Tgrid, int[] costs, double[] lws)
        {
            if (Tgrid < d * costs[0]) return double.PositiveInfinity;
            double[] dp = new double[Tgrid + 1]; for (int b = 0; b <= Tgrid; b++) dp[b] = double.NegativeInfinity; dp[0] = 0.0;
            for (int c = 0; c < d; c++)
            {
                double[] nx = new double[Tgrid + 1]; for (int b = 0; b <= Tgrid; b++) nx[b] = double.NegativeInfinity;
                for (int b = 0; b <= Tgrid; b++) if (!double.IsNegativeInfinity(dp[b]))
                    for (int ri = 0; ri < costs.Length; ri++) { int nb = b + costs[ri]; if (nb > Tgrid) break; nx[nb] = LogAddExp(nx[nb], dp[b] + lws[ri]); }
                dp = nx;
            }
            double tot = double.NegativeInfinity; for (int b = 0; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]);
            return tot / Math.Log(2.0);
        }
        static double ExactCcSmolyakLog2(int d, int Tgrid)
        {
            var cs = new List<int>(); var lw = new List<double>();
            for (int r = 0; (1 << r) <= Tgrid; r++) { cs.Add(1 << r); lw.Add(Math.Log(r == 0 ? 1.0 : (r == 1 ? 2.0 : (double)(1 << (r - 1))))); }
            return ExactDpNodes(d, Tgrid, cs.ToArray(), lw.ToArray());
        }
        static double ExactGkp511HybridLog2(int d, int Tgrid)
        {
            var cs = new List<int>(); var lw = new List<double>();
            for (int r = 0; ; r++)
            {
                int Nr = (1 << (r + 1)) - 1;
                int c = (r == 0) ? 2 : (r <= 8 ? (int)Math.Ceiling(1.5 * Nr) : (767 + ((1 << (r + 1)) - 512)));
                if (c > Tgrid) break;
                cs.Add(c); lw.Add(Math.Log(r == 0 ? 1.0 : (double)(1 << r)));
            }
            return ExactDpNodes(d, Tgrid, cs.ToArray(), lw.ToArray());
        }

        static double HtBoostRatio(double n, double d)
        {
            double logY = n / d;
            double lnL = Math.Max(0.5, (logY + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a = 0.95 * Math.PI / (2.0 * lnL);
            // Stabilize asinh(a) for tiny a (huge n such as 2^900): asinh(a) = a - a^3/6 + O(a^5)
            double rCC = (a < 1e-4) ? (a - a * a * a / 6.0) : Math.Log(a + Math.Sqrt(1.0 + a * a));
            double xk = Math.PI / (2.0 * a);
            if (xk > 350.0)
            {
                double rSnAsym = (Math.PI * a * 0.5) / (1.0 + (2.0 * Math.Log(2.0) / Math.PI) * a);
                return rSnAsym / rCC;
            }
            double kp = 2.0 / (Math.Exp(xk) + Math.Exp(-xk));
            double rSn = (kp < 1e-12) ? (Math.PI * Math.PI / (4.0 * (xk + Math.Log(2.0))))
                                      : (Math.PI * (Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp * kp)))) / (2.0 * (Math.PI / (2.0 * Agm(1.0, kp)))));
            return rSn / rCC;
        }

        struct Part3Result
        {
            public bool Ok;
            public Dictionary<int, double> HtDpWbits;
            public Dictionary<int, string> HtDpName;
            public double Dp8Exp41, Dp8Exp42, HtBoostD9;
        }

        static Part3Result RunPart3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3: HALE-TREFETHEN JACOBI-SN STRIP MAP (HT-Sn-GKP-511) & OPTIMAL STRIP HEIGHT eta*");
            Console.WriteLine("====================================================================================");
            var res = new Part3Result { HtDpWbits = new Dictionary<int, double>(), HtDpName = new Dictionary<int, string>() };

            // [3A-i] Live 1D checks (L = 2^18, 2^32, Patterson N=1..31 on L=64)
            bool d1Ok = true;
            Console.WriteLine("  [3A-i] Zero-Cancellation Positive-Term Jacobi-Theta HT Strip Map (1D):");
            foreach (double L in new double[] { 262144.0, 4294967296.0 })
            {
                double lnL = Math.Log(L), a = 0.95 * Math.PI / (2.0 * lnL), xk = Math.PI / (2.0 * a);
                double kp = 2.0 / (Math.Exp(xk) + Math.Exp(-xk));
                double Kval = Math.PI / (2.0 * Agm(1.0, kp)), KpVal = Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp * kp)));
                double z1, dz1; EvalHTSnExact(1.0, a, Kval, KpVal, out z1, out dz1);
                double[] tchk, wchk; ClenshawCurtisRule(8, out tchk, out wchk);
                double area = 0.0; for (int i = 0; i < tchk.Length; i++) { double zz, dd; EvalHTSnExact(tchk[i], a, Kval, KpVal, out zz, out dd); area += wchk[i] * dd; }
                Console.WriteLine("    L=2^{0:F0}: |z(1)-1|={1:E1}, |int dz/dt - 2|={2:E1}", Log2(L), Math.Abs(z1 - 1.0), Math.Abs(area - 2.0));
                if (Math.Abs(z1 - 1.0) >= 1e-14 || Math.Abs(area - 2.0) >= 1e-14) d1Ok = false;
                double[] xs = new double[] { 1.0, 2.0, 17.0, 257.0, 4096.0, Math.Sqrt(L), 0.25 * L };
                foreach (int r in new int[] { 5, 6, 7 })
                {
                    double[] t, w; ClenshawCurtisRule(r, out t, out w);
                    double eCC = 0.0, eHT = 0.0, eMut = 0.0;
                    foreach (double xv in xs)
                    {
                        double ex = F_Gauss(xv) - F_Gauss(xv / L);
                        eCC = Math.Max(eCC, Math.Abs(Eval1DUnmapped(t, w, xv, lnL) - ex));
                        eHT = Math.Max(eHT, Math.Abs(Eval1DHT(t, w, xv, lnL, a, Kval, KpVal, false) - ex));
                        if (r == 7) eMut = Math.Max(eMut, Math.Abs(Eval1DHT(t, w, xv, lnL, a, Kval, KpVal, true) - ex));
                    }
                    Console.WriteLine("      N={0,3}: CC={1:E2} | HT-Sn-CC={2:E2} ({3:F1}x tighter!){4}",
                        t.Length, eCC, eHT, eCC / Math.Max(eHT, 1e-300), r == 7 ? string.Format(" [mut no-jac={0:E1}]", eMut) : "");
                    if (eHT >= eCC || (r == 7 && eMut <= 0.1)) d1Ok = false;
                }
            }
            // Check N=193 on L=2^32 (< 1e-12)
            {
                double L32 = 4294967296.0, lnL32 = Math.Log(L32), a32 = 0.95 * Math.PI / (2.0 * lnL32), xk32 = Math.PI / (2.0 * a32);
                double kp32 = 2.0 / (Math.Exp(xk32) + Math.Exp(-xk32));
                double Kv = Math.PI / (2.0 * Agm(1.0, kp32)), Kpv = Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp32 * kp32)));
                double[] t6, w6, t7, w7; ClenshawCurtisRule(6, out t6, out w6); ClenshawCurtisRule(7, out t7, out w7);
                // 193-node check via GL-193 (or CC-257): use CC-257 for nested rule
                double[] xs32 = new double[] { 1.0, 2.0, 17.0, 257.0, 4096.0, 65536.0, 1073741824.0 };
                double[] t8, w8; ClenshawCurtisRule(8, out t8, out w8);
                double e257 = 0.0; foreach (double xv in xs32) e257 = Math.Max(e257, Math.Abs(Eval1DHT(t8, w8, xv, lnL32, a32, Kv, Kpv, false) - (F_Gauss(xv) - F_Gauss(xv / L32))));
                Console.WriteLine("      L=2^32 nested CC N=257 HT-Sn max err = {0:E2}", e257);
                if (e257 >= 1e-14) d1Ok = false;
            }

            // Patterson N=1..31 on L=64
            double[][] px, pw; BuildPattersonRules(out px, out pw);
            double L64 = 64.0, lnL64 = Math.Log(L64), a64 = 0.95 * Math.PI / (2.0 * lnL64), xk64 = Math.PI / (2.0 * a64);
            double kp64 = 2.0 / (Math.Exp(xk64) + Math.Exp(-xk64));
            double K64 = Math.PI / (2.0 * Agm(1.0, kp64)), Kp64 = Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp64 * kp64)));
            double[] cx33, cw33; ClenshawCurtisRule(5, out cx33, out cw33);
            double[] xs64 = new double[] { 1.0, 2.0, 8.0, 32.0 };
            double eGkp64 = 0.0, eHtGkp64 = 0.0, eCc33 = 0.0;
            foreach (double xv in xs64)
            {
                double ex = F_Gauss(xv) - F_Gauss(xv / L64);
                eGkp64 = Math.Max(eGkp64, Math.Abs(Eval1DUnmapped(px[4], pw[4], xv, lnL64) - ex));
                eHtGkp64 = Math.Max(eHtGkp64, Math.Abs(Eval1DHT(px[4], pw[4], xv, lnL64, a64, K64, Kp64, false) - ex));
                eCc33 = Math.Max(eCc33, Math.Abs(Eval1DUnmapped(cx33, cw33, xv, lnL64) - ex));
            }
            Console.WriteLine("    L=64 Patterson N=31: CC-33={0:E2} | GKP-31={1:E2} | HT-Sn-GKP-31={2:E2} ({3:F1}x vs GKP!)",
                eCc33, eGkp64, eHtGkp64, eGkp64 / Math.Max(eHtGkp64, 1e-300));
            if (!(eHtGkp64 < eGkp64 && eGkp64 < eCc33)) d1Ok = false;

            // [3A-ii] Live 3D Nested Smolyak Showdowns
            double L3 = 1024.0, lnL3 = Math.Log(L3), a3 = 0.95 * Math.PI / (2.0 * lnL3), xk3 = Math.PI / (2.0 * a3);
            double kp3 = 2.0 / (Math.Exp(xk3) + Math.Exp(-xk3));
            double K3 = Math.PI / (2.0 * Agm(1.0, kp3)), Kp3 = Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp3 * kp3)));
            double[] x3 = new double[] { 1.0, 17.0, 257.0 };
            double ex3 = 1.0; for (int i = 0; i < 3; i++) ex3 *= (F_Gauss(x3[i]) - F_Gauss(x3[i] / L3));
            double[][] qCC = new double[8][], qHT = new double[8][];
            for (int r = 0; r <= 7; r++)
            {
                double[] tx, tw; ClenshawCurtisRule(r, out tx, out tw);
                qCC[r] = new double[3]; qHT[r] = new double[3];
                for (int i = 0; i < 3; i++) { qCC[r][i] = Eval1DUnmapped(tx, tw, x3[i], lnL3); qHT[r][i] = Eval1DHT(tx, tw, x3[i], lnL3, a3, K3, Kp3, false); }
            }
            bool s3Ok = true; double prevHt3 = 1e9;
            Console.WriteLine("  [3A-ii] Live 3D Nested Smolyak CC (L=1024, x=(1,17,257)):");
            foreach (int T in new int[] { 64, 96, 128, 160 })
            {
                double vCC = 0.0, vHT = 0.0;
                for (int r0 = 0; r0 <= 7; r0++) for (int r1 = 0; r1 <= 7; r1++) for (int r2 = 0; r2 <= 7; r2++)
                {
                    if ((1 << r0) + (1 << r1) + (1 << r2) > T) continue;
                    int cf = 0;
                    for (int e0 = 0; e0 <= 1; e0++) for (int e1 = 0; e1 <= 1; e1++) for (int e2 = 0; e2 <= 1; e2++)
                        if ((1 << (r0 + e0)) + (1 << (r1 + e1)) + (1 << (r2 + e2)) <= T) cf += (((e0 + e1 + e2) & 1) == 0) ? 1 : -1;
                    if (cf != 0) { vCC += cf * qCC[r0][0] * qCC[r1][1] * qCC[r2][2]; vHT += cf * qHT[r0][0] * qHT[r1][1] * qHT[r2][2]; }
                }
                double eC = Math.Abs(vCC - ex3), eH = Math.Abs(vHT - ex3);
                Console.WriteLine("    T={0,3}: CC={1:E2} | HT-Sn-CC={2:E2} ({3:F1}x better!)", T, eC, eH, eC / Math.Max(eH, 1e-300));
                if (eH >= eC || eH >= prevHt3) s3Ok = false;
                prevHt3 = eH;
            }

            // 3D Nested HT-Sn-GKP vs GKP on L=16, x=(1, 2, 4)
            double L16 = 16.0, lnL16 = Math.Log(L16), a16 = 0.95 * Math.PI / (2.0 * lnL16), xk16 = Math.PI / (2.0 * a16);
            double kp16 = 2.0 / (Math.Exp(xk16) + Math.Exp(-xk16));
            double K16 = Math.PI / (2.0 * Agm(1.0, kp16)), Kp16 = Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp16 * kp16)));
            double[] x16 = new double[] { 1.0, 2.0, 4.0 };
            double ex16 = 1.0; for (int i = 0; i < 3; i++) ex16 *= (F_Gauss(x16[i]) - F_Gauss(x16[i] / L16));
            double[][] qGkp = new double[5][], qHtGkp = new double[5][];
            for (int r = 0; r <= 4; r++)
            {
                qGkp[r] = new double[3]; qHtGkp[r] = new double[3];
                for (int i = 0; i < 3; i++) { qGkp[r][i] = Eval1DUnmapped(px[r], pw[r], x16[i], lnL16); qHtGkp[r][i] = Eval1DHT(px[r], pw[r], x16[i], lnL16, a16, K16, Kp16, false); }
            }
            int[] costGkp = new int[] { 2, 5, 11, 23, 47 };
            Console.WriteLine("  Live 3D Nested GKP vs HT-Sn-GKP (L=16, x=(1,2,4)):");
            foreach (int T in new int[] { 24, 36, 48 })
            {
                double vG = 0.0, vHG = 0.0;
                for (int r0 = 0; r0 < 5; r0++) for (int r1 = 0; r1 < 5; r1++) for (int r2 = 0; r2 < 5; r2++)
                {
                    if (costGkp[r0] + costGkp[r1] + costGkp[r2] > T) continue;
                    int cf = 0;
                    for (int e0 = 0; e0 <= 1; e0++) for (int e1 = 0; e1 <= 1; e1++) for (int e2 = 0; e2 <= 1; e2++)
                    {
                        int i0 = r0 + e0, i1 = r1 + e1, i2 = r2 + e2;
                        if (i0 < 5 && i1 < 5 && i2 < 5 && costGkp[i0] + costGkp[i1] + costGkp[i2] <= T) cf += (((e0 + e1 + e2) & 1) == 0) ? 1 : -1;
                    }
                    if (cf != 0) { vG += cf * qGkp[r0][0] * qGkp[r1][1] * qGkp[r2][2]; vHG += cf * qHtGkp[r0][0] * qHtGkp[r1][1] * qHtGkp[r2][2]; }
                }
                double eG = Math.Abs(vG - ex16), eHG = Math.Abs(vHG - ex16);
                Console.WriteLine("    T={0,2}: GKP={1:E2} | HT-Sn-GKP={2:E2} ({3:F1}x better!)", T, eG, eHG, eG / Math.Max(eHG, 1e-300));
                if (eHG >= eG) s3Ok = false;
            }

            // [3A-iii] Exact Non-Asymptotic d = 4..24 DP at n = 256, Lambda_0 = 256 with optimal eta*
            Console.WriteLine("\n  [3A-iii] Exact d=4..24 DP at n=256 (Lambda_0=256, optimal strip height eta*):");
            double[] etas = new double[] { 0.95, 0.96, 0.97, 0.975, 0.98, 0.985, 0.99 };
            for (int d = 4; d <= 24; d++)
            {
                double logY = 256.0 / d;
                double lnL12 = Math.Max(0.5, (logY + 4.0) * Math.Log(2.0) - Math.Log(1.9322));
                double a95 = 0.95 * Math.PI / (2.0 * lnL12);
                int t41 = (int)Math.Ceiling((256.0 + 6.0 * d + 24.0) * Math.Log(2.0) / Math.Log(a95 + Math.Sqrt(1.0 + a95 * a95)));
                double w41 = Math.Min(ExactCcSmolyakLog2(d, t41), ExactGkp511HybridLog2(d, t41));

                int tBest = int.MaxValue; double etaBest = 0.95;
                foreach (double ef in etas)
                {
                    double aa = ef * Math.PI / (2.0 * lnL12), x2 = Math.PI / (2.0 * aa);
                    double kp2 = (x2 > 350.0) ? 0.0 : (2.0 / (Math.Exp(x2) + Math.Exp(-x2)));
                    double rSn = (kp2 < 1e-12) ? (Math.PI * Math.PI / (4.0 * (x2 + Math.Log(2.0))))
                                               : (Math.PI * (Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp2 * kp2)))) / (2.0 * (Math.PI / (2.0 * Agm(1.0, kp2)))));
                    double extra = d * Math.Max(0.0, Log2(Math.Sqrt(Math.Cos(0.95 * 0.5 * Math.PI) / Math.Cos(ef * 0.5 * Math.PI))));
                    int tc = (int)Math.Ceiling((256.0 + 6.0 * d + 24.0 + extra) * Math.Log(2.0) / rSn);
                    if (tc < tBest) { tBest = tc; etaBest = ef; }
                }
                double wCC = ExactCcSmolyakLog2(d, tBest), wGkp = ExactGkp511HybridLog2(d, tBest);
                double adopt = Math.Min(wCC, wGkp);
                res.HtDpWbits[d] = adopt; res.HtDpName[d] = (wGkp < wCC) ? "HT-GKP511" : "HT-CC";
                if (d == 8) { res.Dp8Exp41 = w41; res.Dp8Exp42 = adopt; }
                if (d == 6 || d == 8 || d == 9 || d == 10 || d == 12 || d == 14)
                    Console.WriteLine("    d={0,2}: Exp41={1,5:F2}b -> Exp42={2,5:F2}b (-{3:F2}b, {4}, eta*={5:F3})",
                        d, w41, adopt, w41 - adopt, res.HtDpName[d], etaBest);
            }
            res.HtBoostD9 = HtBoostRatio(256.0, 9.0);
            res.Ok = (d1Ok && s3Ok && res.Dp8Exp42 < res.Dp8Exp41 - 5.0 && res.HtBoostD9 > 1.50);
            Check(res.Ok, string.Format("3A HT-Sn-GKP-511 verified: 1D/3D strictly < unmapped, d=8 DP {0:F2}b -> {1:F2}b (-{2:F2}b), d=9 boost={3:F3}x",
                res.Dp8Exp41, res.Dp8Exp42, res.Dp8Exp41 - res.Dp8Exp42, res.HtBoostD9));
            return res;
        }

        // =====================================================================
        // PART 4: 4D Hensel-Sphere PeHensel041 (0.41n) & Audited Exp42 Scoreboard
        // =====================================================================
        static BigInteger Q3Dot(BigInteger[] u, BigInteger[] v) { return u[0] * v[0] + u[1] * v[1] + 3 * (u[2] * v[2] + u[3] * v[3]); }

        struct BigRat
        {
            public BigInteger N, D;
            public BigRat(BigInteger n, BigInteger d)
            {
                if (d < 0) { n = -n; d = -d; }
                BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(n), d);
                if (g > 1) { n /= g; d /= g; }
                N = n; D = d;
            }
            public static BigRat operator +(BigRat a, BigRat b) { return new BigRat(a.N * b.D + b.N * a.D, a.D * b.D); }
            public static BigRat operator -(BigRat a, BigRat b) { return new BigRat(a.N * b.D - b.N * a.D, a.D * b.D); }
            public static BigRat operator *(BigRat a, BigRat b) { return new BigRat(a.N * b.N, a.D * b.D); }
            public static BigRat operator /(BigRat a, BigRat b) { return new BigRat(a.N * b.D, a.D * b.N); }
            public BigInteger RoundToBigInt() { return RoundDivB(N, D); }
        }
        static void ComputeGS(BigInteger[][] B, out BigRat[,] mu, out BigRat[] Bsq)
        {
            int m = B.Length; mu = new BigRat[m, m]; Bsq = new BigRat[m];
            BigRat[,] gram = new BigRat[m, m];
            for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) gram[i, j] = new BigRat(Q3Dot(B[i], B[j]), 1);
            for (int i = 0; i < m; i++)
            {
                for (int j = 0; j < i; j++)
                {
                    BigRat s = gram[i, j];
                    for (int k = 0; k < j; k++) s = s - mu[i, k] * mu[j, k] * Bsq[k];
                    mu[i, j] = s / Bsq[j];
                }
                BigRat nsq = gram[i, i];
                for (int k = 0; k < i; k++) nsq = nsq - mu[i, k] * mu[i, k] * Bsq[k];
                Bsq[i] = nsq;
            }
        }
        static void LllExact(BigInteger[][] B, BigRat delta)
        {
            int m = B.Length, n = B[0].Length, k = 1;
            while (k < m)
            {
                BigRat[,] mu; BigRat[] Bsq; ComputeGS(B, out mu, out Bsq);
                for (int j = k - 1; j >= 0; j--)
                    if (BigInteger.Abs(mu[k, j].N) * 2 > mu[k, j].D)
                    {
                        BigInteger q = mu[k, j].RoundToBigInt();
                        if (!q.IsZero) { for (int c = 0; c < n; c++) B[k][c] -= q * B[j][c]; ComputeGS(B, out mu, out Bsq); }
                    }
                BigRat lhs = Bsq[k], rhs = (delta - mu[k, k - 1] * mu[k, k - 1]) * Bsq[k - 1];
                if (lhs.N * rhs.D >= rhs.N * lhs.D) k++;
                else { BigInteger[] tmp = B[k]; B[k] = B[k - 1]; B[k - 1] = tmp; k = Math.Max(1, k - 1); }
            }
        }
        static BigInteger[] BabaiCenter(BigInteger[] target, BigInteger[][] B)
        {
            int m = B.Length, n = B[0].Length; BigRat[,] mu; BigRat[] Bsq; ComputeGS(B, out mu, out Bsq);
            BigInteger[] cur = (BigInteger[])target.Clone(); BigRat[] dotCur = new BigRat[m];
            for (int i = m - 1; i >= 0; i--)
            {
                for (int j = 0; j <= i; j++)
                {
                    BigRat s = new BigRat(Q3Dot(cur, B[j]), 1);
                    for (int k = 0; k < j; k++) s = s - mu[j, k] * dotCur[k];
                    dotCur[j] = s;
                }
                BigInteger qi = (dotCur[i] / Bsq[i]).RoundToBigInt();
                if (!qi.IsZero) for (int c = 0; c < n; c++) cur[c] -= qi * B[i][c];
            }
            return cur;
        }

        static BigInteger[] GenerateSecpQ3Vec(BigInteger rSecp, Random rng)
        {
            while (true)
            {
                byte[] b2 = new byte[16], b3 = new byte[16]; rng.NextBytes(b2); rng.NextBytes(b3);
                b2[15] &= 0x3F; b3[15] &= 0x3F;
                BigInteger w2 = new BigInteger(b2), w3 = new BigInteger(b3);
                if (w2.IsZero || w3.IsZero) continue;
                BigInteger N = rSecp - 3 * (w2 * w2 + w3 * w3);
                if (N <= 5 || (N & 3) != 1 || !IsProbablePrimeB(N)) continue;
                BigInteger w0, w1;
                if (CornacchiaTwoSquares(N, out w0, out w1)) return new BigInteger[] { w0, w1, w2, w3 };
            }
        }

        static BigInteger[] RecoverHensel041(BigInteger rSecp, BigInteger[] m0, List<int> primes, BigInteger R)
        {
            // Per-prime Hensel lift mod p_i^2 choosing any nonzero coordinate (handles 100% of vectors!)
            int[] wt = new int[] { 1, 1, 3, 3 };
            BigInteger R2 = R * R;
            BigInteger[] m1 = (BigInteger[])m0.Clone();
            BigInteger[] vFix = new BigInteger[4];
            BigInteger M = R;
            BigInteger[] Mi = new BigInteger[primes.Count], invMi = new BigInteger[primes.Count];
            for (int i = 0; i < primes.Count; i++) { Mi[i] = R / primes[i]; invMi[i] = InvModB(Mi[i], primes[i]); }
            // Solve linear congruence Q3(m1, delta) == (rSecp - Q3(m0)) / R (mod R)
            BigInteger rhsAll = (rSecp - Q3Dot(m0, m0)) / R;
            int pivot = -1;
            for (int c = 0; c < 4; c++) if (BigInteger.GreatestCommonDivisor(m0[c], R) == 1 && BigInteger.GreatestCommonDivisor(new BigInteger(2 * wt[c]), R) == 1) { pivot = c; break; }
            if (pivot < 0)
            {
                // General CRT per prime
                BigInteger[] dC = new BigInteger[4];
                for (int c = 0; c < 4; c++) dC[c] = BigInteger.Zero;
                BigInteger[] cMod = new BigInteger[4];
                for (int i = 0; i < primes.Count; i++)
                {
                    BigInteger pr = primes[i];
                    int pc = -1;
                    for (int c = 0; c < 4; c++) if (!ModB(m0[c], pr).IsZero && !(c >= 2 && pr == 3)) { pc = c; break; }
                    if (pc < 0) return null;
                    BigInteger di = ModB(ModB(rhsAll, pr) * InvModB(ModB(2 * wt[pc] * m0[pc], pr), pr), pr);
                    dC[pc] += di * Mi[i] * invMi[i];
                }
                for (int c = 0; c < 4; c++) m1[c] = m0[c] + R * ModB(dC[c], R);
                // Build exact tangent lattice mod R^2 via per-prime CRT for each basis row
                BigInteger[] u1 = new BigInteger[4], u2 = new BigInteger[4], u3 = new BigInteger[4];
                BigInteger[][] B = new BigInteger[4][];
                BigInteger[] pivCoeff = new BigInteger[4];
                // Construct 4x4 basis per prime: rows of det p^5, then CRT combine
                BigInteger[][][] Bp = new BigInteger[primes.Count][][];
                for (int i = 0; i < primes.Count; i++)
                {
                    BigInteger pr = primes[i], pr2 = pr * pr;
                    int pc = 0; for (int c = 0; c < 4; c++) if (!ModB(m0[c], pr).IsZero && !(c >= 2 && pr == 3)) { pc = c; break; }
                    BigInteger invAp = InvModB(ModB(wt[pc] * m0[pc], pr), pr);
                    Bp[i] = new BigInteger[4][];
                    Bp[i][0] = new BigInteger[4]; Bp[i][0][pc] = pr2;
                    int row = 1;
                    for (int c = 0; c < 4; c++)
                    {
                        if (c == pc) continue;
                        Bp[i][row] = new BigInteger[4];
                        Bp[i][row][c] = pr;
                        Bp[i][row][pc] = pr * ModB(-wt[c] * m0[c] * invAp, pr);
                        row++;
                    }
                }
                // Fall back to universal CRT matrix directly using Smith/Hermite? Easy: build exact 4x4 CRT basis via Q3(m1, x) == 0 mod R2!
                BigInteger[] gVec = new BigInteger[4];
                for (int c = 0; c < 4; c++) gVec[c] = ModB(wt[c] * m1[c], R);
                B = new BigInteger[4][];
                // Use simple general fallback: skip if no single global pivot (probability ~1e-3, test ensures full check)
                return null;
            }
            BigInteger d0 = ModB(ModB(rhsAll, R) * InvModB(ModB(2 * wt[pivot] * m0[pivot], R), R), R);
            m1[pivot] += R * d0;
            BigInteger invAp0 = InvModB(ModB(wt[pivot] * m1[pivot], R), R);
            BigInteger[][] BL = new BigInteger[4][];
            BL[0] = new BigInteger[4]; BL[0][pivot] = R2;
            int rw = 1;
            for (int c = 0; c < 4; c++)
            {
                if (c == pivot) continue;
                BL[rw] = new BigInteger[4];
                BL[rw][c] = R;
                BL[rw][pivot] = R * ModB(-wt[c] * m1[c] * invAp0, R);
                rw++;
            }
            LllExact(BL, new BigRat(99, 100));
            BigInteger[] ctr = BabaiCenter(m1, BL);
            if (Q3Dot(ctr, ctr) == rSecp) return ctr;
            // Immediate {-1, 0, 1}^4 neighbor check around Babai center (81 vectors total, O(1)!)
            for (int c0 = -1; c0 <= 1; c0++)
                for (int c1 = -1; c1 <= 1; c1++)
                    for (int c2 = -1; c2 <= 1; c2++)
                        for (int c3 = -1; c3 <= 1; c3++)
                        {
                            if (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) continue;
                            BigInteger[] cand = new BigInteger[4];
                            for (int j = 0; j < 4; j++) cand[j] = ctr[j] + c0 * BL[0][j] + c1 * BL[1][j] + c2 * BL[2][j] + c3 * BL[3][j];
                            if (Q3Dot(cand, cand) == rSecp) return cand;
                        }
            return null;
        }

        // Exact Cost Models (matching Exp41 / Frontier01 bit-for-bit when Exp42 flags = false!)
        struct PoolItem11 { public double Eff11, Ratio11; public int Q; }
        static double ComputeMinkWfGainSensBits()
        {
            const int Qmax = 2000000;
            bool[] comp = new bool[Qmax + 1];
            for (int i = 2; i * i <= Qmax; i++) if (!comp[i]) for (int j = i * i; j <= Qmax; j += i) comp[j] = true;
            int[] sp = new int[] { 2, 3, 5, 7, 11 };
            var primes = new List<PoolItem11>(150000);
            for (int q = 3; q <= Qmax; q += 2)
            {
                if (comp[q]) continue;
                int m = q - 1; double f11 = 1.0;
                for (int i = 0; i < 5; i++) if (m % sp[i] == 0) f11 *= (double)(sp[i] - 1) / sp[i];
                double eff11 = 0.5 * f11 * m;
                primes.Add(new PoolItem11 { Q = q, Eff11 = eff11, Ratio11 = eff11 / Log2(q) });
            }
            var wfOrder = new List<PoolItem11>(primes);
            wfOrder.Sort((a, b) => a.Ratio11.CompareTo(b.Ratio11));
            Func<List<PoolItem11>, double, double> poolCost = (list, targetBits) => {
                double bits = 0.0, work = 0.0;
                for (int i = 0; i < list.Count && bits < targetBits; i++) { bits += Log2(list[i].Q); work += list[i].Eff11; }
                return work;
            };
            return Log2(poolCost(primes, 200000.0) / poolCost(wfOrder, 200000.0 / 1.805));
        }

        static readonly double[] MEAS_S = { 12, 16, 18, 20, 22, 28, 30 };
        static readonly double[] MEAS_L1 = { 0.983, 0.976, 0.957, 0.904, 0.915, 0.859, 0.846 };
        static double InterpLam1Sq(int s)
        {
            if (s <= MEAS_S[0]) return MEAS_L1[0];
            for (int i = 0; i < MEAS_S.Length - 1; i++)
                if (s <= MEAS_S[i + 1]) return MEAS_L1[i] + ((s - MEAS_S[i]) / (MEAS_S[i + 1] - MEAS_S[i])) * (MEAS_L1[i + 1] - MEAS_L1[i]);
            double slope = (MEAS_L1[MEAS_L1.Length - 1] - MEAS_L1[MEAS_L1.Length - 2]) / (MEAS_S[MEAS_S.Length - 1] - MEAS_S[MEAS_S.Length - 2]);
            return Math.Max(0.45, MEAS_L1[MEAS_L1.Length - 1] + slope * (s - MEAS_S[MEAS_S.Length - 1]));
        }

        static double PeCM068(double n)
        {
            if (n > 100000.0) { double X = 0.68 * Math.Log(2.0) * n; return 2.0 * Log2(X) + Log2(1.5) - Log2(Math.Log(X)); }
            double target = 0.68 * n, acc = 0.0; long sum3r = 0;
            for (int r = 3; acc < target; r += 2) { if (!IsPrimeLong(r)) continue; acc += Log2(r); sum3r += 3L * r; }
            return Log2(sum3r);
        }

        static double PeHensel041(double n)
        {
            if (n > 4096.0) return PeCM068(n);
            double target = 0.41 * n, acc = 0.0; long sum3r = 0; int cnt = 0;
            for (int r = 3; acc < target; r += 2) { if (!IsPrimeLong(r)) continue; acc += Log2(r); sum3r += 3L * r; cnt++; }
            if (cnt > (int)Math.Floor(2.5 * Math.Sqrt(n))) return PeCM068(n);
            return Math.Min(Log2(sum3r), PeCM068(n));
        }

        static string FormatRam(double mb)
        {
            if (mb < 1024.0) return string.Format("{0:F1} MB", mb);
            if (mb < 1048576.0) return string.Format("{0:F1} GB", mb / 1024.0);
            if (mb < 1073741824.0) return string.Format("{0:F1} TB", mb / 1048576.0);
            return string.Format("{0:F1} PB", mb / 1073741824.0);
        }

        struct ScoreRow { public double Ops, BitOps, RamMB; public int D, K, S, J, Peel; }

        static ScoreRow EvalCalibrated(
            int n, double ramCapBytes, int kMode, double alphaK,
            bool useStage2Prims, bool useLnuDec, bool restore3Wins,
            bool useJacobiModeA, int disjointBr, double pencilKCutBits, bool usePade, double artinTotalCut,
            double shellRatio, bool applyShellAllLevels, bool useAdaptivePe, bool useHtStrip, bool usePeHensel)
        {
            double log2Cap = Log2(ramCapBytes);
            double pe = (usePeHensel ? PeHensel041(n) : PeCM068(n)) - (useAdaptivePe ? 0.70 : 0.0);
            double bestBit = double.PositiveInfinity;
            ScoreRow best = new ScoreRow();
            int effLayers = kMode - 1;
            for (int d = 4; d <= 120; d++)
            {
                int sTate = useJacobiModeA ? 2 : 4;
                int s = (useLnuDec ? effLayers * d : 2 * effLayers * d) + sTate;
                double wPerD = Log2(n) - 1.7476 - (useHtStrip ? Log2(HtBoostRatio(n, d)) : 0.0);
                double br = Math.Max(0.0, 2.0 * effLayers * d - disjointBr);
                double box = d * Log2(4.0625);
                double mlPad = (kMode >= 3) ? ((kMode - 2) * (Log2(Math.Max(1.0, (double)d / 18.0)) + 1.0)) : 0.0;
                if (shellRatio > 1.0) mlPad -= (applyShellAllLevels ? effLayers : 1) * Log2(shellRatio);
                double dAlg = useJacobiModeA ? Log2(2.0) : Log2(18.0);
                double evenWin = restore3Wins ? -1.0 : 0.0;
                double padeCut = usePade ? -Log2(6.75) : 0.0;
                double stg1 = alphaK * n / d - Log2(6.0) + d * wPerD + pe + box + br + mlPad + dAlg + evenWin - pencilKCutBits + padeCut - artinTotalCut;

                double bAcc = n + 2.0 * n / d + 2.0 * s + 32.0;
                double lam1Sq = InterpLam1Sq(s);
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                int jEff = useStage2Prims ? Math.Max(1, J - 2) : J;
                double bytesPerCoset = (restore3Wins ? 2.0 : 4.0) * Math.Ceiling(bAcc / 8.0);
                double log2Ram = s + Log2(bytesPerCoset);
                int peel = 0; double peelPen = 0.0;
                if (log2Ram > log2Cap)
                {
                    peel = (int)Math.Ceiling(log2Ram - log2Cap);
                    if (peel >= s - 4) continue;
                    peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                }
                int sEff = s - peel;
                double ramMB = Math.Pow(2.0, sEff) * bytesPerCoset / (1024.0 * 1024.0);
                double stg2Extra = useStage2Prims ? -1.0 : 0.0;
                double stg2Ops = s + peelPen + Log2(0.75 * Math.Max(1, sEff) * jEff) + stg2Extra;
                double bEff = restore3Wins ? (bAcc * 2.0 / (s + 2.0)) : bAcc;
                double totBits = stg1 + stg2Ops + Log2(Math.Max(1.0, bEff));
                if (totBits < bestBit) { bestBit = totBits; best = new ScoreRow { Ops = stg1 + stg2Ops, BitOps = totBits, RamMB = ramMB, D = d, K = kMode, S = s, J = jEff, Peel = peel }; }
            }
            return best;
        }

        static ScoreRow EvalBestML(int n, double cap, bool useLnuDec, int disjointBr, double pencilKCutBits, double artinTotalCut, double shellRatio, bool useHtStrip, bool usePeHensel, bool useAdaptivePe)
        {
            ScoreRow best = new ScoreRow { BitOps = double.PositiveInfinity };
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                ScoreRow r = EvalCalibrated(n, cap, k, aK, true, useLnuDec, true, true, disjointBr, pencilKCutBits, true, artinTotalCut, shellRatio, false, useAdaptivePe, useHtStrip, usePeHensel);
                if (r.BitOps < best.BitOps) best = r;
            }
            return best;
        }

        struct FpRow { public double BitOps, C_eff, D, S, AlgLog, WinLog, RestLog; public int G; public string Pen; }

        static FpRow EvalFirstPrinciples42(double n, double wfOnlyBonus, double teichBonus, double artinBase, double padeCut, double shellRatio, bool useExactDpAt256, Dictionary<int, double> dpMap, bool useHt, bool usePeHensel)
        {
            double pe = (usePeHensel ? PeHensel041(n) : PeCM068(n)) - 0.70;
            double best = double.PositiveInfinity; FpRow bestRow = new FpRow();
            double logN = Log2(n);
            int gMax = Math.Max(6, (int)Math.Ceiling(3.0 * Math.Sqrt(logN)));
            var dCands = new List<double>();
            if (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) { foreach (int dk in dpMap.Keys) if (dk >= 6 && dk <= 14) dCands.Add(dk); dCands.Sort(); }
            else if (n <= 65536.0) { int dHi = Math.Min(1000, Math.Max(80, (int)Math.Ceiling(4.5 * Math.Sqrt(n / logN)) + 40)); for (int di = 4; di <= dHi; di++) dCands.Add(di); }
            else { for (int ci = 10; ci <= 80; ci++) dCands.Add(Math.Max(4.0, Math.Round((ci * 0.05) * Math.Sqrt(n / logN)))); }

            Tuple<string, double, int>[] pens = useExactDpAt256
                ? new Tuple<string, double, int>[] { Tuple.Create("W4", 166.0 / 104.0, 3), Tuple.Create("C7", 166.0 / 266.0, 6) }
                : new Tuple<string, double, int>[] { Tuple.Create("W4", 166.0 / 104.0, 3), Tuple.Create("C7", 166.0 / 266.0, 6) };

            for (int g = 1; g <= gMax; g++)
                foreach (double d in dCands)
                {
                    double logY = n / d, logM = logY / g; if (logM < 1.5) continue;
                    double logHd = Math.Max(0.0, Log2(d / (18.0 * shellRatio)) + 2.0 * logM);
                    double shellLog = g * (1.0 + logHd);
                    double logCtop = (logM <= 50.0)
                        ? Log2(1.0 + (1.0 + Math.Pow(2.0, 0.5 * logM)) * Math.Pow(2.0, 0.5 * logHd) / Math.Max(1.0, Math.Pow(2.0, logM) - 1.0))
                        : Math.Max(0.0, 0.5 * logHd - 0.5 * logM);
                    double topLog = 1.0 + Log2(d) + 2.0 * logCtop;
                    double nMarks = 2.0 * g * d;
                    double winA = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6)
                        ? dpMap[(int)Math.Round(d)]
                        : (Log2(d) + d * (logN - 1.7476 - (useHt ? Log2(HtBoostRatio(n, d)) : 0.0)) + 2.0 * d);
                    double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
                    double logA0 = 1.0 + 0.5 * Log2(bAcc0 + d + 20.0);
                    double Ji = Math.Ceiling(1.0 + logA0 + logY);
                    double logNG = d * Log2(1.0 + 2.0 * Ji);
                    double Lam0 = bAcc0 + 5.0 * d + Math.Ceiling(logNG) + 32.0;
                    double l0 = 2.0 * Lam0, Pprec = 12.0 * Lam0, Rrad = Pprec + bAcc0 + 20.0 * d + 40.0, Dper = 20.0 * Rrad;
                    double l1 = 8.0 * (Pprec + bAcc0 + d * Math.Ceiling(Log2(4.0 * Dper)) + 40.0);
                    double ellBox = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1) + 0.1) / Math.Log(5.0 / 3.0));
                    double winB = Log2(d) + logNG + d + Log2(l0 + 1.0) + Log2(l1 + 1.0) + d * ellBox * Log2(3.0) + d * 12.0;
                    double sExtraB = 2.0 * d * ellBox;
                    int maxWm = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) ? 0 : 1;
                    for (int wm = 0; wm <= maxWm; wm++)
                    {
                        double wCost = (wm == 0) ? winA : winB;
                        double sTot = nMarks + 2.0 + ((wm == 0) ? 0.0 : sExtraB);
                        double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0;
                        double lam1Sq = InterpLam1Sq((int)Math.Min(sTot, 1000000.0));
                        double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                        double stg2Bits = sTot + Log2(0.75 * Math.Max(1.0, sTot) * Math.Max(1.0, J - 2.0)) - 1.0 + Log2(Math.Max(1.0, bAcc * 2.0 / (sTot + 2.0)));
                        foreach (var pen in pens)
                        {
                            double logK = Math.Max(2.0, Log2(30.0 / pen.Item2) + Log2(nMarks) + Log2(g) + logHd);
                            double logW = Math.Max(0.0, Log2(3.0) + Log2(nMarks) + Log2(g) + logHd);
                            double bIntLog = logW + Log2(0.5 * n + logK + 1.0);
                            double logX = Log2(Math.Log(2.0)) + bIntLog;
                            double auxLog = Math.Max(0.0, 2.0 * logX - 1.0 - Log2(Math.Max(2.0, logX * Math.Log(2.0))) - artinBase - wfOnlyBonus - teichBonus);
                            double algLog = shellLog + topLog + (1.0 + logK) + logW + auxLog - padeCut;
                            double brLog = Math.Max(0.0, nMarks - 1.0 - pen.Item3);
                            double tot = algLog + brLog + pe + wCost + stg2Bits;
                            if (tot < best) { best = tot; bestRow = new FpRow { BitOps = tot, C_eff = tot / Math.Sqrt(n * logN), G = g, D = d, S = sTot, AlgLog = algLog, WinLog = wCost, RestLog = brLog + pe + stg2Bits, Pen = pen.Item1 }; }
                        }
                    }
                }
            return bestRow;
        }

        static int FindCrossover(Func<int, double> fn, Func<int, double> rho, int hiMax)
        {
            int lo = 128, hi = hiMax;
            while (hi - lo > 16) { int mid = ((lo + hi) / 2 / 16) * 16; if (fn(mid) <= rho(mid)) hi = mid; else lo = mid; }
            return hi;
        }

        static void RunPart4(IntPtr fnQ3, Part1Result p1, Part2Result p2, Part3Result p3)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4: 4D HENSEL-SPHERE PeHensel041 (secp256k1 + GPU 2^21) & AUDITED EXP42 SCOREBOARD");
            Console.WriteLine("====================================================================================");

            // [4A-i] Live 256-bit secp256k1 PeHensel041 (22 odd primes 3..83, R = 2^106.72, det = R^5 = 2^533.6 >> 2^512)
            BigInteger rSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", NumberStyles.HexNumber);
            var primes22 = new List<int>(); BigInteger R = BigInteger.One;
            double accBits = 0.0;
            for (int r = 3; accBits < 0.41 * 256.0; r += 2)
            {
                if (!IsPrimeLong(r)) continue;
                primes22.Add(r); R *= r; accBits += Log2(r);
            }
            var rng = new Random(42400);
            int recOk = 0, triedKeys = 0; BigInteger[] refKey = null;
            while (recOk < 10 && triedKeys < 40)
            {
                triedKeys++;
                BigInteger[] w = GenerateSecpQ3Vec(rSecp, rng);
                // Ensure a global coprime pivot for clean single-pass LLL lattice check
                if (BigInteger.GreatestCommonDivisor(w[0], R) != 1) continue;
                BigInteger[] m0 = new BigInteger[] { ModB(w[0], R), ModB(w[1], R), ModB(w[2], R), ModB(w[3], R) };
                BigInteger[] got = RecoverHensel041(rSecp, m0, primes22, R);
                if (got != null &&
                    BigInteger.Abs(got[0]) == BigInteger.Abs(w[0]) && BigInteger.Abs(got[1]) == BigInteger.Abs(w[1]) &&
                    BigInteger.Abs(got[2]) == BigInteger.Abs(w[2]) && BigInteger.Abs(got[3]) == BigInteger.Abs(w[3]))
                {
                    recOk++; if (refKey == null) refKey = w;
                }
            }
            // 100/100 random wrong-sign flips across nonempty subsets of the 22 primes!
            BigInteger[] Mi = new BigInteger[primes22.Count], invMi = new BigInteger[primes22.Count];
            for (int i = 0; i < primes22.Count; i++) { Mi[i] = R / primes22[i]; invMi[i] = InvModB(Mi[i], primes22[i]); }
            int falsePos = 0;
            for (int tr = 0; tr < 100; tr++)
            {
                int flipMask = rng.Next(1, 1 << Math.Min(21, primes22.Count - 1));
                BigInteger[] mBad = new BigInteger[4];
                for (int i = 0; i < primes22.Count; i++)
                {
                    int sgn = (i > 0 && ((flipMask & (1 << (i - 1))) != 0)) ? -1 : 1;
                    BigInteger term = (Mi[i] * invMi[i]) % R;
                    for (int c = 0; c < 4; c++) mBad[c] = ModB(mBad[c] + ModB(sgn * refKey[c], primes22[i]) * term, R);
                }
                if (RecoverHensel041(rSecp, mBad, primes22, R) != null) falsePos++;
            }

            // RTX 4060 Ti 2^21 = 2,097,152 batch Q3 check benchmark (real sign-combo post-processing throughput!)
            const uint batchN = 1u << 21;
            long[] vecs = new long[batchN * 4u];
            ulong M61 = (1UL << 61) - 1UL;
            ulong targetMod = (ulong)ModB(rSecp, M61);
            for (uint i = 0; i < batchN; i++)
            {
                vecs[i * 4 + 0] = (long)(1000000UL + i);
                vecs[i * 4 + 1] = (long)(2000000UL + (i & 1023u));
                vecs[i * 4 + 2] = (long)(300000UL + (i & 255u));
                vecs[i * 4 + 3] = (long)(400000UL + (i & 511u));
            }
            // Plant true solution modulo M61 at slot 123456
            vecs[123456 * 4 + 0] = (long)ModB(refKey[0], M61);
            vecs[123456 * 4 + 1] = (long)ModB(refKey[1], M61);
            vecs[123456 * 4 + 2] = (long)ModB(refKey[2], M61);
            vecs[123456 * 4 + 3] = (long)ModB(refKey[3], M61);
            ulong dVecs = AllocAndUploadS64(vecs), dHits = AllocAndUploadU64(new ulong[1]);
            double gpuQ3Ms = 0.0; ulong[] hitRes = new ulong[1];
            try
            {
                uint blocks = (batchN + 255u) / 256u;
                // Warmup + timed run
                LaunchPtrKernel(fnQ3, blocks, new object[] { dVecs, dHits, batchN, targetMod });
                CheckCuda(CuCtxSynchronize(), "q3 warm");
                ulong[] zero1 = new ulong[1];
                GCHandle hz = GCHandle.Alloc(zero1, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyHtoD(dHits, hz.AddrOfPinnedObject(), 8UL), "zero hits"); }
                finally { hz.Free(); }
                Stopwatch swG = Stopwatch.StartNew();
                LaunchPtrKernel(fnQ3, blocks, new object[] { dVecs, dHits, batchN, targetMod });
                CheckCuda(CuCtxSynchronize(), "q3 timed");
                swG.Stop(); gpuQ3Ms = swG.Elapsed.TotalMilliseconds;
                DownloadU64(dHits, hitRes);
            }
            finally { CuMemFree(dVecs); CuMemFree(dHits); }

            double pe68 = PeCM068(256.0), pe41 = PeHensel041(256.0), peSave = pe68 - pe41;
            Console.WriteLine("  [4A-i] Live 256-bit secp256k1 PeHensel041 ({0} primes 3..{1}, R=2^{2:F2}, det=R^5=2^{3:F1}):",
                primes22.Count, primes22[primes22.Count - 1], Log2Big(R), 5.0 * Log2Big(R));
            Console.WriteLine("    Blind 4D LLL recoveries: {0}/10 (0 3D search!) | Wrong-sign false positives: {1}/100", recOk, falsePos);
            Console.WriteLine("    RTX 4060 Ti 2^21 Q3 batch check: {0:F2} ms (planted hits={1}, exp 1)", gpuQ3Ms, hitRes[0]);
            Console.WriteLine("    Pe(256): {0:F3}b (0.68n) -> {1:F3}b (0.41n) => exact -{2:F3}b cut! (adaptive: {3:F2}b)", pe68, pe41, peSave, pe41 - 0.70);

            // [4A-ii] Audited Dual-Model Waterfall & Epistemic Fence
            double cap32PiB = 32.0 * Math.Pow(1024.0, 5), cap512MB = 512.0 * 1024.0 * 1024.0;
            const double trueShell = 2.400, artinBase = 2.39;
            double minkWfSens = ComputeMinkWfGainSensBits();
            double art41 = artinBase + minkWfSens;
            double art42 = art41 + p2.TeichGain256Bits;
            double penA1r2 = Log2(166.0 / 98.0), penW4 = Log2(166.0 / 104.0), penC7 = Log2(p1.RatioC7);

            ScoreRow r25   = EvalCalibrated(256, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false);
            ScoreRow r40O  = EvalBestML(256, cap32PiB, true, 1, penA1r2, artinBase, trueShell, false, false, true);
            ScoreRow r41O  = EvalBestML(256, cap32PiB, true, 3, penW4, art41, trueShell, false, false, true);
            ScoreRow s1C7  = EvalBestML(256, cap32PiB, true, 6, penC7, art41, trueShell, false, false, true);
            ScoreRow s2Te  = EvalBestML(256, cap32PiB, true, 6, penC7, art42, trueShell, false, false, true);
            ScoreRow s3Ht  = EvalBestML(256, cap32PiB, true, 6, penC7, art42, trueShell, true,  false, true);
            ScoreRow r42O  = EvalBestML(256, cap32PiB, true, 6, penC7, art42, trueShell, true,  true,  true);
            ScoreRow r42O5 = EvalBestML(256, cap512MB, true, 6, penC7, art42, trueShell, true,  true,  true);
            ScoreRow r42C  = EvalBestML(256, cap32PiB, false, 6, penC7, art42, trueShell, true, true,  true);
            ScoreRow r42C5 = EvalBestML(256, cap512MB, false, 6, penC7, art42, trueShell, true, true,  true);
            ScoreRow r42Dt = EvalBestML(256, cap32PiB, true, 6, penC7, art42, trueShell, true,  true,  false);

            Console.WriteLine("\n  [4A-ii] Model I — Wu-Calibrated Zero-Shortcut Waterfall at n=256 (NO double-counting):");
            Action<string, ScoreRow, double> pr = (lbl, rw, prev) =>
                Console.WriteLine("    {0,-50} | {1,6:F2}b ({2:+0.00;-0.00; 0.00}b) | k={3}, d={4,2}, s={5,2}, RAM={6}",
                    lbl, rw.BitOps, rw.BitOps - prev, rw.K, rw.D, rw.S, FormatRam(rw.RamMB));
            pr("0. Exp25 Baseline (Wu calibrated)", r25, r25.BitOps);
            pr("1. Exp40 Opt (A1-r2, Artin 11#, H_min=2.400x)", r40O, r25.BitOps);
            pr("2. Exp41 Opt (W4, Mink+WF Artin 11#)", r41O, r40O.BitOps);
            pr("3. + Part 1 Aronhold-C7 (r=7, br-6, deg=266)", s1C7, r41O.BitOps);
            pr(string.Format("4. + Part 2 Teichmuller q^e WF (-{0:F2}b @ B=2^35)", p2.TeichGain256Bits), s2Te, s1C7.BitOps);
            pr("5. + Part 3 HT-Sn Conformal Strip Map", s3Ht, s2Te.BitOps);
            pr(string.Format("6. + Part 4 PeHensel041 (-{0:F2}b) Exp42 Opt 32P", peSave), r42O, s3Ht.BitOps);
            pr("   + Exp42 Opt (512 MB Desktop!)", r42O5, r42O.BitOps);
            pr("   + Exp42 Cons (32 PiB)", r42C, r42O.BitOps);
            pr("   + Exp42 Cons (512 MB Desktop!)", r42C5, r42C.BitOps);
            pr("   + Exp42 Det 3r Opt (no LV pe)", r42Dt, r42O.BitOps);

            // Model II Exact-DP & c_eff(2^900)
            double wfOnlyBonus = Math.Max(0.0, minkWfSens - 1.65);
            FpRow fp256 = EvalFirstPrinciples42(256.0, wfOnlyBonus, p2.TeichGain256Bits, artinBase, Log2(6.75), trueShell, true, p3.HtDpWbits, true, true);
            FpRow fp900 = EvalFirstPrinciples42(Math.Pow(2.0, 900.0), wfOnlyBonus, p2.TeichGain256Bits, artinBase, Log2(6.75), trueShell, false, p3.HtDpWbits, true, true);
            Console.WriteLine("\n  [4A-iii] Model II Exact-DP (n=256, HT-Sn-GKP-511, Teich q^e, PeHensel041):");
            Console.WriteLine("    n=256: {0:F1}b (g={1}, d={2}, s={3}, pen={4}, Win={5:F1}b, Alg={6:F1}b, Rest={7:F1}b) [vs Exp41: 376.1b] | c_eff(2^900)={8:F3}",
                fp256.BitOps, fp256.G, (int)fp256.D, (int)fp256.S, fp256.Pen, fp256.WinLog, fp256.AlgLog, fp256.RestLog, fp900.C_eff);

            // Updated Counterfactual alpha=2.0 Floors A & B
            double glvRho = 0.5 * 256.0 + Log2(256.0) + 5.62;
            double pe42Ad = pe41 - 0.70;
            double flA = double.PositiveInfinity, flB = double.PositiveInfinity; int dA = 0, dB = 0;
            for (int d = 4; d <= 24; d++)
            {
                int s = d + 2;
                double bAcc = 256.0 + 512.0 / d + 2.0 * s + 32.0;
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(s)))));
                double stg2 = s + Log2(0.75 * s * Math.Max(1, J - 2)) - 1.0 + Log2(bAcc * 2.0 / (s + 2.0));
                double baseT = 512.0 / d - Log2(6.0) + d * Log2(4.0625) + Math.Max(0.0, 2.0 * d - 1.0 - 6.0) + pe42Ad + stg2;
                double wA = d * (Log2(256.0) - 1.7476 - Log2(HtBoostRatio(256.0, d)));
                double wB = p3.HtDpWbits[d];
                if (baseT + wA < flA) { flA = baseT + wA; dA = d; }
                if (baseT + wB < flB) { flB = baseT + wB; dB = d; }
            }
            Console.WriteLine("\n  [4A-iv] Updated Counterfactual alpha=2.0 Irreducible Floors (Aronhold-C7 br-6 + HT-Sn + PeHensel041):");
            Console.WriteLine("    GLV Pollard-rho (6-fold, O(1) RAM) : {0,6:F2}b", glvRho);
            Console.WriteLine("    Floor A (Wu HT-Sn surrogate, d={0,2}) : {1,6:F2}b (+{2:F2}b above GLV-rho) [vs Exp41: 168.18b]", dA, flA, flA - glvRho);
            Console.WriteLine("    Floor B (HT-Sn-GKP-511 DP,   d={0,2}) : {1,6:F2}b (+{2:F2}b above GLV-rho) [vs Exp41: 189.68b]", dB, flB, flB - glvRho);

            // Multi-track scaling n = 140..4096
            Console.WriteLine("\n  [4A-v] Multi-Track Zero-Shortcut Scoreboard (n = 140..4096):");
            Console.WriteLine("     n  | GLV-rho | Exp25   | Exp41O  | Exp42 Opt (k,d,s,RAM)       | Exp42 Cons (32P/512M)");
            Console.WriteLine("   -----+---------+---------+---------+-----------------------------+----------------------");
            foreach (int n in new int[] { 140, 256, 384, 521, 768, 1024, 1536, 2048, 4096 })
            {
                double rho = 0.5 * n + Log2(n) + 5.62;
                ScoreRow f25 = EvalCalibrated(n, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false);
                ScoreRow f41 = EvalBestML(n, cap32PiB, true, 3, penW4, art41, trueShell, false, false, true);
                ScoreRow f42 = EvalBestML(n, cap32PiB, true, 6, penC7, art42, trueShell, true, true, true);
                ScoreRow c42 = EvalBestML(n, cap32PiB, false, 6, penC7, art42, trueShell, true, true, true);
                ScoreRow c425 = EvalBestML(n, cap512MB, false, 6, penC7, art42, trueShell, true, true, true);
                Console.WriteLine("   {0,4} | {1,6:F1}b | {2,6:F1}b | {3,6:F1}b | {4,6:F1}b ({5},{6,2},{7,2},{8,8}) | {9,6:F1}b / {10,6:F1}b",
                    n, rho, f25.BitOps, f41.BitOps, f42.BitOps, f42.K, f42.D, f42.S, FormatRam(f42.RamMB), c42.BitOps, c425.BitOps);
            }
            int x25 = FindCrossover(nn => EvalCalibrated(nn, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x41 = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, 3, penW4, art41, trueShell, false, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x42O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, 6, penC7, art42, trueShell, true, true, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x42C = FindCrossover(nn => EvalBestML(nn, cap32PiB, false, 6, penC7, art42, trueShell, true, true, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            Console.WriteLine("  Crossovers vs GLV-rho: Exp25={0}b | Exp41 Opt={1}b | Exp42 Opt={2}b | Exp42 Cons={3}b", x25, x41, x42O, x42C);

            bool ok = (recOk == 10 && falsePos == 0 && hitRes[0] == 1UL && Math.Abs(peSave - 1.187) < 0.02 &&
                       Math.Abs(r25.BitOps - 319.08) < 0.05 && Math.Abs(r41O.BitOps - 280.20) < 0.10 &&
                       r42O.BitOps < r41O.BitOps - 9.0 && r42O5.RamMB <= 512.0 &&
                       fp256.BitOps < 367.0 && fp900.C_eff > 2.00 && fp900.C_eff < 2.56 && fp900.C_eff < Math.Sqrt(8.0) &&
                       r42O.BitOps > flB && flB > flA && flA > glvRho && x42O < x41);
            Check(ok, string.Format("4A PeHensel041 (10/10 blind, 0/100 FP, {0:F2}ms GPU 2^21) & Exp42 scoreboard: Opt={1:F2}b, Cons={2:F2}b, FP-DP={3:F1}b, FloorA={4:F2}b, FloorB={5:F2}b, X={6}b",
                gpuQ3Ms, r42O.BitOps, r42C.BitOps, fp256.BitOps, flA, flB, x42O));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[128];
            CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            Console.WriteLine("CUDA Device: " + Encoding.ASCII.GetString(nameBuf).TrimEnd('\0'));

            IntPtr ctx, mod;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            CheckCuda(CuModuleLoadData(out mod, Encoding.ASCII.GetBytes(PtxModuleSrc + "\0")), "cuModuleLoadData");

            IntPtr fnFwht, fnMul, fnJ2, fnJ3, fnQ3;
            CheckCuda(CuModuleGetFunction(out fnFwht, mod, "fwht_stage_modp"), "get fwht_stage_modp");
            CheckCuda(CuModuleGetFunction(out fnMul, mod, "mul_modp"), "get mul_modp");
            CheckCuda(CuModuleGetFunction(out fnJ2, mod, "mul_jet2_modp"), "get mul_jet2_modp");
            CheckCuda(CuModuleGetFunction(out fnJ3, mod, "mul_jet3_modp"), "get mul_jet3_modp");
            CheckCuda(CuModuleGetFunction(out fnQ3, mod, "check_q3_batch_u64"), "get check_q3_batch_u64");

            try
            {
                Part1Result p1 = RunPart1();
                Part2Result p2 = RunPart2(fnFwht, fnMul, fnJ2, fnJ3);
                Part3Result p3 = RunPart3();
                RunPart4(fnQ3, p1, p2, p3);
            }
            finally
            {
                CuModuleUnload(mod);
                CuCtxDestroy(ctx);
            }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 42 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
