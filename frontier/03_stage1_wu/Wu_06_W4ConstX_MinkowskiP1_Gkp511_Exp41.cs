using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace BeyondEcdlpGpu
{
    /// <summary>
    /// Exp41: Higher-Rank Constant-x_k Split-Nodal Pencils (A1-r3 &amp; W4-constX on E/F_1009 &amp; 256-bit secp256k1),
    ///        2D Minkowski Projective Scaling on P^1(F_p) + Water-Filling Optimal Artin CRT Prime Pool,
    ///        Gauss-Legendre Combination Smolyak &amp; Nested Gauss-Kronrod-Patterson (GKP) Exact-DP Audit,
    ///        &amp; RTX 4060 Ti Shared-h0 Batched Theorem D Benchmark + Audited Dual-Model Scoreboard.
    /// </summary>
    public class Exp41_HigherFixedSectionsMinkowskiP1AndGaussLegendreSmolyak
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
            if ((n & 1) == 0) return n == 2;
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
            long q = p - 1;
            int s = 0;
            while ((q & 1) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            int m = s;
            long c = PowMod(z, q, p);
            long t = PowMod(a, q, p);
            long r = PowMod(a, (q + 1) / 2, p);
            while (t != 1)
            {
                int i = 1;
                long t2 = (t * t) % p;
                while (t2 != 1) { t2 = (t2 * t2) % p; i++; }
                long b = PowMod(c, 1L << (m - i - 1), p);
                m = i;
                c = (b * b) % p;
                t = (t * c) % p;
                r = (r * b) % p;
            }
            return r;
        }

        // BigInteger modular arithmetic (256-bit secp256k1 & Minkowski P^1)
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

        static BigInteger ISqrtB(BigInteger n)
        {
            if (n.Sign < 0) throw new ArgumentException("neg sqrt");
            if (n < 2) return n;
            int bits = 0;
            BigInteger t = n;
            while (!t.IsZero) { t >>= 1; bits++; }
            BigInteger x = BigInteger.One << ((bits + 1) / 2);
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
            int topBits = 0;
            byte tb = bs[topIdx];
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
    .reg .u32 %r<8>;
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
";

        // =====================================================================
        // Core Curve, SeriesRing, & Linear Algebra Helpers (from Exp39/40)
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

        static long EvalWeierDelta(long a1, long a2, long a3, long a4, long a6, long p)
        {
            long b2 = ModLong(a1 * a1 + 4L * a2, p);
            long b4 = ModLong(2L * a4 + a1 * a3, p);
            long b6 = ModLong(a3 * a3 + 4L * a6, p);
            long b8 = ModLong(a1 * a1 * a6 + 4L * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4, p);
            return ModLong(-b2 * b2 % p * b8 - 8L * b4 * b4 % p * b4 - 27L * b6 * b6 + 9L * b2 * b4 % p * b6, p);
        }

        static long EvalWeierC4(long a1, long a2, long a3, long a4, long p)
        {
            long b2 = ModLong(a1 * a1 + 4L * a2, p);
            long b4 = ModLong(2L * a4 + a1 * a3, p);
            return ModLong(b2 * b2 - 24L * b4, p);
        }

        static bool ExtractSplitNode(long a1, long a2, long a3, long a4, long a6, long p, out long xN, out long yN, out long discNode)
        {
            xN = 0; yN = 0; discNode = 0;
            long b2 = ModLong(a1 * a1 + 4L * a2, p);
            long b4 = ModLong(2L * a4 + a1 * a3, p);
            long b6 = ModLong(a3 * a3 + 4L * a6, p);
            long c4 = ModLong(b2 * b2 - 24L * b4, p);
            if (c4 == 0) return false;
            xN = ModLong((18L * b6 - b2 * b4) % p * InvMod(c4, p), p);
            yN = ModLong(-(a1 * xN + a3) * InvMod(2, p), p);
            discNode = ModLong(a1 * a1 + 4L * (3L * xN + a2), p);
            // Sanity-check singular equations F=Fx=Fy=0
            long f = ModLong(yN * yN + a1 * xN % p * yN + a3 * yN - (xN * xN % p * xN + a2 * xN % p * xN + a4 * xN + a6), p);
            long fx = ModLong(a1 * yN - (3L * xN * xN + 2L * a2 * xN + a4), p);
            long fy = ModLong(2L * yN + a1 * xN + a3, p);
            if (f != 0 || fx != 0 || fy != 0) return false;
            return IsNonZeroQR(discNode, p);
        }

        static BigInteger EvalWeierDeltaB(BigInteger a1, BigInteger a2, BigInteger a3, BigInteger a4, BigInteger a6, BigInteger p)
        {
            BigInteger b2 = ModB(a1 * a1 + 4 * a2, p);
            BigInteger b4 = ModB(2 * a4 + a1 * a3, p);
            BigInteger b6 = ModB(a3 * a3 + 4 * a6, p);
            BigInteger b8 = ModB(a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4, p);
            return ModB(-b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6, p);
        }

        static BigInteger EvalWeierC4B(BigInteger a1, BigInteger a2, BigInteger a3, BigInteger a4, BigInteger p)
        {
            BigInteger b2 = ModB(a1 * a1 + 4 * a2, p);
            BigInteger b4 = ModB(2 * a4 + a1 * a3, p);
            return ModB(b2 * b2 - 24 * b4, p);
        }

        static bool ExtractSplitNodeB(BigInteger a1, BigInteger a2, BigInteger a3, BigInteger a4, BigInteger a6, BigInteger p, out BigInteger xN, out BigInteger yN, out BigInteger discNode)
        {
            xN = BigInteger.Zero; yN = BigInteger.Zero; discNode = BigInteger.Zero;
            BigInteger b2 = ModB(a1 * a1 + 4 * a2, p);
            BigInteger b4 = ModB(2 * a4 + a1 * a3, p);
            BigInteger b6 = ModB(a3 * a3 + 4 * a6, p);
            BigInteger c4 = ModB(b2 * b2 - 24 * b4, p);
            if (c4.IsZero) return false;
            xN = ModB((18 * b6 - b2 * b4) * InvModB(c4, p), p);
            yN = ModB(-(a1 * xN + a3) * InvModB(2, p), p);
            discNode = ModB(a1 * a1 + 4 * (3 * xN + a2), p);
            BigInteger f = ModB(yN * yN + a1 * xN * yN + a3 * yN - (xN * xN * xN + a2 * xN * xN + a4 * xN + a6), p);
            BigInteger fx = ModB(a1 * yN - (3 * xN * xN + 2 * a2 * xN + a4), p);
            BigInteger fy = ModB(2 * yN + a1 * xN + a3, p);
            if (!f.IsZero || !fx.IsZero || !fy.IsZero) return false;
            return IsNonZeroQRB(discNode, p);
        }

        static long EvalPsiSqAtPoint(int m, long x, long y, long p, long a1, long a2, long a3, long a4, long a6)
        {
            if (m == 0) return 0;
            if (m == 1) return 1;
            long b2 = ModLong(a1 * a1 + 4L * a2, p);
            long b4 = ModLong(2L * a4 + a1 * a3, p);
            long b6 = ModLong(a3 * a3 + 4L * a6, p);
            long b8 = ModLong(a1 * a1 * a6 + 4L * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4, p);
            long f2y = ModLong(2L * y + a1 * x + a3, p);
            long f2y2 = (f2y * f2y) % p;
            long x2 = (x * x) % p, x3 = (x2 * x) % p, x4 = (x2 * x2) % p;
            long psi2 = f2y;
            long psi3 = ModLong(3L * x4 + b2 * x3 + 3L * b4 * x2 + 3L * b6 * x + b8, p);
            long psi4Over2y = ModLong(2L * x3 * x3 + b2 * x4 * x + 5L * b4 * x4 + 10L * b6 * x3 + 10L * b8 * x2 + (b2 * b8 - b4 * b6) * x + (b4 * b8 - b6 * b6), p);
            if (m == 2) return f2y2;
            if (m == 3) return (psi3 * psi3) % p;
            if (m == 4) { long p4 = (psi4Over2y * f2y) % p; return (p4 * p4) % p; }
            long[] psi = new long[m + 2];
            psi[0] = 0; psi[1] = 1; psi[2] = psi2; psi[3] = psi3; psi[4] = (psi4Over2y * f2y) % p;
            long invF2y = InvMod(f2y, p);
            for (int n = 5; n <= m; n++)
            {
                if ((n & 1) == 1)
                {
                    int k = (n - 1) / 2;
                    long t1 = (psi[k + 2] * PowMod(psi[k], 3, p)) % p;
                    long t2 = (psi[k - 1] * PowMod(psi[k + 1], 3, p)) % p;
                    psi[n] = ModLong(t1 - t2, p);
                }
                else
                {
                    int k = n / 2;
                    long t1 = (psi[k + 2] * psi[k - 1] % p) * psi[k - 1] % p;
                    long t2 = (psi[k - 2] * psi[k + 1] % p) * psi[k + 1] % p;
                    psi[n] = ((ModLong(t1 - t2, p) * psi[k]) % p) * invF2y % p;
                }
            }
            return (psi[m] * psi[m]) % p;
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
            for (int c = 0; c < cols; c++) if (!isPiv[c]) { freeCol = c; break; }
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
            for (int c = 0; c < cols; c++) if (!isPiv[c]) { freeCol = c; break; }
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
            for (int r = 0; r < n; r++)
            {
                for (int c = 0; c < n; c++) M[r, c] = ModLong(A[r, c], p);
                M[r, n] = ModLong(b[r], p);
            }
            for (int col = 0; col < n; col++)
            {
                int piv = -1;
                for (int r = col; r < n; r++) if (M[r, col] != 0) { piv = r; break; }
                if (piv < 0) return null;
                if (piv != col) for (int j = col; j <= n; j++) { long t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[col, col], p);
                for (int j = col; j <= n; j++) M[col, j] = (M[col, j] * inv) % p;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    long f = M[r, col];
                    if (f == 0) continue;
                    for (int j = col; j <= n; j++) M[r, j] = ModLong(M[r, j] - f * M[col, j], p);
                }
            }
            long[] x = new long[n];
            for (int r = 0; r < n; r++) x[r] = M[r, n];
            return x;
        }

        static int MeasurePolyDegNewton(long[] xs, long[] ys, int nPts, long p, out long[] ddOut, out int heldErr, long[] holdXs, long[] holdYs)
        {
            long[] dd = (long[])ys.Clone();
            for (int k = 1; k < nPts; k++)
                for (int i = nPts - 1; i >= k; i--)
                    dd[i] = ModLong(dd[i] - dd[i - 1], p) * InvMod(ModLong(xs[i] - xs[i - k], p), p) % p;
            int deg = 0;
            for (int i = nPts - 1; i >= 0; i--) if (dd[i] != 0) { deg = i; break; }
            ddOut = dd;
            heldErr = 0;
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

        static int PolyDegFromFunc(Func<long, long> f, int maxDeg, long p)
        {
            int n = maxDeg + 3;
            long[] xs = new long[n], ys = new long[n], dd; int he;
            for (int i = 0; i < n; i++) { xs[i] = i + 2; ys[i] = f(xs[i]); }
            long[] hx = new long[] { n + 5, n + 6 }, hy = new long[] { f(n + 5), f(n + 6) };
            int deg = MeasurePolyDegNewton(xs, ys, n, p, out dd, out he, hx, hy);
            Assert(he == 0, "PolyDegFromFunc holdout failed");
            return deg;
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

        // Univariate BigInteger polynomials mod p for Cantor-Zassenhaus root finding (deg <= 8)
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
            for (int i = 0; i < a.Length; i++)
            {
                if (a[i].IsZero) continue;
                for (int j = 0; j < b.Length; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % p;
            }
            return PolyTrim(r, p);
        }

        static BigInteger[] PolyDivMod(BigInteger[] a, BigInteger[] b, BigInteger p, out BigInteger[] rem)
        {
            BigInteger[] r = PolyTrim(a, p);
            b = PolyTrim(b, p);
            int db = b.Length - 1;
            Assert(!(db == 0 && b[0].IsZero), "PolyDivMod zero divisor");
            if (r.Length - 1 < db) { rem = r; return new BigInteger[] { BigInteger.Zero }; }
            BigInteger[] q = new BigInteger[r.Length - db];
            for (int i = 0; i < q.Length; i++) q[i] = BigInteger.Zero;
            BigInteger invLb = InvModB(b[db], p);
            for (int k = r.Length - 1; k >= db; k--)
            {
                BigInteger c = ModB(r[k] * invLb, p);
                q[k - db] = c;
                if (!c.IsZero)
                    for (int j = 0; j <= db; j++) r[k - db + j] = ModB(r[k - db + j] - c * b[j], p);
            }
            rem = PolyTrim(r, p);
            return PolyTrim(q, p);
        }

        static BigInteger[] PolyGcd(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            a = PolyTrim(a, p); b = PolyTrim(b, p);
            while (!(b.Length == 1 && b[0].IsZero))
            {
                BigInteger[] rem;
                PolyDivMod(a, b, p, out rem);
                a = b; b = rem;
            }
            return PolyMakeMonic(a, p);
        }

        static BigInteger[] PolyPowMod(BigInteger[] baseP, BigInteger exp, BigInteger[] modP, BigInteger p)
        {
            BigInteger[] res = new BigInteger[] { BigInteger.One };
            BigInteger[] cur;
            PolyDivMod(baseP, modP, p, out cur);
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
            int n = xs.Length;
            BigInteger[] dd = (BigInteger[])ys.Clone();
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
            f = PolyMakeMonic(f, p);
            int deg = f.Length - 1;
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
                    BigInteger[] rem;
                    BigInteger[] q = PolyDivMod(f, s, p, out rem);
                    SplitRootsRec(s, p, rng, roots);
                    SplitRootsRec(q, p, rng, roots);
                    return;
                }
            }
        }

        static List<BigInteger> FindRootsFp(BigInteger[] f, BigInteger p, Random rng)
        {
            f = PolyTrim(f, p);
            var roots = new List<BigInteger>();
            if (f.Length <= 1) return roots;
            BigInteger[] xp = PolyPowMod(new BigInteger[] { BigInteger.Zero, BigInteger.One }, p, f, p);
            BigInteger[] xpmx = new BigInteger[Math.Max(xp.Length, 2)];
            for (int i = 0; i < xpmx.Length; i++) xpmx[i] = (i < xp.Length) ? xp[i] : BigInteger.Zero;
            xpmx[1] = ModB(xpmx[1] - 1, p);
            BigInteger[] lin = PolyGcd(f, xpmx, p);
            SplitRootsRec(lin, p, rng, roots);
            var uniq = new List<BigInteger>();
            foreach (BigInteger rt in roots)
            {
                BigInteger rm = ModB(rt, p);
                if (PolyEvalB(f, rm, p).IsZero && !uniq.Contains(rm)) uniq.Add(rm);
            }
            return uniq;
        }

        // =====================================================================
        // PART 1: Higher-Rank Constant-x_k Split-Nodal Pencils (A1-r3 & W4-constX)
        // =====================================================================
        struct Part1Result
        {
            public bool Ok;
            public string WinName;
            public int WinDisjointBr;
            public double WinPencilRatio, WinNetCutBits;
            public double RatioA1r3P, RatioW4P;
        }

        static Part1Result RunPart1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1: HIGHER-RANK CONSTANT-x_k SPLIT-NODAL PENCILS (A1-r3 & W4-constX)");
            Console.WriteLine("====================================================================================");
            var res = new Part1Result();
            const long p = 1009, bE = 7;

            var pts = new List<Pt>();
            for (long x = 1; x < p && pts.Count < 8; x++)
            {
                long y = SqrtModP(ModLong(x * x * x + bE, p), p);
                if (y > 0) pts.Add(PtAff(x, y));
            }
            Assert(pts.Count == 8, "8 smooth non-2-torsion points on E/F_1009");

            // Baseline Zhang Quad sum deg_S(psi_2..7^2) on generic P3 = pts[2]
            const int nSamp = 110, nFit = 90, nHold = 20;
            Func<Func<long, bool>, long[]> sampleFibers = pred =>
            {
                long[] arr = new long[nSamp]; int idx = 0;
                for (long s = 2; s < p && idx < nSamp; s++) if (pred(s)) arr[idx++] = s;
                Assert(idx == nSamp, "Enough smooth fibers sampled");
                return arr;
            };
            Func<Func<long, long>, long[], int> fitDeg = (fn, xs) =>
            {
                long[] ys = new long[nSamp];
                for (int i = 0; i < nSamp; i++) ys[i] = fn(xs[i]);
                long[] fx = new long[nFit], fy = new long[nFit], hx = new long[nHold], hy = new long[nHold], dd; int he;
                Array.Copy(xs, fx, nFit); Array.Copy(ys, fy, nFit);
                Array.Copy(xs, nFit, hx, 0, nHold); Array.Copy(ys, nFit, hy, 0, nHold);
                int deg = MeasurePolyDegNewton(fx, fy, nFit, p, out dd, out he, hx, hy);
                Assert(he == 0, "Holdout err " + he + "/20 at deg=" + deg);
                return deg;
            };

            Pt PgenZ = pts[2];
            long xi3Z = 3L * InvMod(4, p);
            long[] sZ = sampleFibers(s => {
                long a1 = ModLong(1 - s, p), a6 = ModLong(s + (bE - 1) * s * s, p);
                long x = ModLong(xi3Z + (PgenZ.X - xi3Z) * s, p);
                return EvalWeierDelta(a1, 0, 0, 0, a6, p) != 0 && IsNonZeroQR(ModLong(a1 * a1 % p * x % p * x + 4 * (x * x * x + a6), p), p);
            });
            int sumZ = 0;
            int[] degZ = new int[6];
            for (int mi = 0; mi < 6; mi++)
            {
                int m = mi + 2;
                degZ[mi] = fitDeg(s => {
                    long a1 = ModLong(1 - s, p), a6 = ModLong(s + (bE - 1) * s * s, p), x = ModLong(xi3Z + (PgenZ.X - xi3Z) * s, p);
                    long y = ModLong((SqrtModP(ModLong(a1 * a1 % p * x % p * x + 4 * (x * x * x + a6), p), p) - a1 * x) * InvMod(2, p), p);
                    return EvalPsiSqAtPoint(m, x, y, p, a1, 0, 0, 0, a6);
                }, sZ);
                sumZ += degZ[mi];
            }

            // --- A1-r3 (a1 = 0, r = 3 fixed, constant x_k on all 5 remaining points) on E/F_1009 ---
            bool foundA1r3 = false;
            long r3a2 = 0, r3a3 = 0, r3a4 = 0, r3a6 = 0, r3Xn = 0, r3Yn = 0;
            int[] r3Fix = null, r3Gen = null;
            for (int i = 0; i < 8 && !foundA1r3; i++)
                for (int j = i + 1; j < 8 && !foundA1r3; j++)
                    for (int k = j + 1; k < 8 && !foundA1r3; k++)
                    {
                        int[] fIdx = new int[] { i, j, k };
                        long[,] M = new long[3, 4]; // [c2, c3, c4, c6]: c3*y - c2*x^2 - c4*x - c6 = 0
                        for (int r = 0; r < 3; r++)
                        {
                            long x = pts[fIdx[r]].X, y = pts[fIdx[r]].Y;
                            M[r, 0] = ModLong(-x * x, p); M[r, 1] = y; M[r, 2] = ModLong(-x, p); M[r, 3] = p - 1;
                        }
                        long[] v = FindOneNullVector(M, 3, 4, p);
                        if (v == null) continue;
                        long c2 = v[0], c3 = v[1], c4 = v[2], c6 = v[3];
                        for (long t = 1; t < p; t++)
                        {
                            long a2 = t * c2 % p, a3 = t * c3 % p, a4 = t * c4 % p, a6 = ModLong(bE + t * c6, p);
                            if (EvalWeierDelta(0, a2, a3, a4, a6, p) != 0) continue;
                            long xN, yN, dn;
                            if (!ExtractSplitNode(0, a2, a3, a4, a6, p, out xN, out yN, out dn)) continue;
                            bool allQR = true;
                            var rem = new List<int>();
                            for (int u = 0; u < 8; u++)
                            {
                                if (u == i || u == j || u == k) continue;
                                rem.Add(u);
                                long xu = pts[u].X;
                                long dsc = ModLong(a3 * a3 + 4 * (xu * xu * xu + a2 * xu * xu + a4 * xu + a6), p);
                                if (!IsNonZeroQR(dsc, p)) { allQR = false; break; }
                            }
                            if (!allQR) continue;
                            long[] sx = new long[8], sy = new long[8];
                            for (int si = 0; si < 8; si++) { sx[si] = si; sy[si] = EvalWeierDelta(0, ModLong((1 - si) * a2, p), ModLong((1 - si) * a3, p), ModLong((1 - si) * a4, p), ModLong((1 - si) * a6 + si * bE, p), p); }
                            if (PolyDerivAt0(sx, sy, 8, p) == 0) continue;
                            r3a2 = a2; r3a3 = a3; r3a4 = a4; r3a6 = a6; r3Xn = xN; r3Yn = yN;
                            r3Fix = fIdx; r3Gen = rem.ToArray(); foundA1r3 = true; break;
                        }
                    }
            Assert(foundA1r3, "Found A1-r3 constant-x_k split-nodal pencil on E/F_1009");
            int degDeltaA1r3 = PolyDegFromFunc(s => EvalWeierDelta(0, ModLong((1 - s) * r3a2, p), ModLong((1 - s) * r3a3, p), ModLong((1 - s) * r3a4, p), ModLong((1 - s) * r3a6 + s * bE, p), p), 10, p);
            int r3ConstErr = 0, r3QrErr = 0;
            for (long s = 0; s < p; s++)
            {
                long sa2 = ModLong((1 - s) * r3a2, p), sa3 = ModLong((1 - s) * r3a3, p), sa4 = ModLong((1 - s) * r3a4, p), sa6 = ModLong((1 - s) * r3a6 + s * bE, p);
                foreach (int fi in r3Fix)
                {
                    Pt q = pts[fi];
                    if (ModLong(q.Y * q.Y + sa3 * q.Y - (q.X * q.X * q.X + sa2 * q.X * q.X + sa4 * q.X + sa6), p) != 0) r3ConstErr++;
                }
            }
            foreach (int gi in r3Gen)
            {
                long xu = pts[gi].X;
                if (!IsNonZeroQR(ModLong(r3a3 * r3a3 + 4 * (xu * xu * xu + r3a2 * xu * xu + r3a4 * xu + r3a6), p), p)) r3QrErr++;
            }
            Pt r3F0 = pts[r3Fix[0]], r3G0 = pts[r3Gen[0]];
            long[] sA1r3 = sampleFibers(s => {
                long sa2 = ModLong((1 - s) * r3a2, p), sa3 = ModLong((1 - s) * r3a3, p), sa4 = ModLong((1 - s) * r3a4, p), sa6 = ModLong((1 - s) * r3a6 + s * bE, p);
                long df = ModLong(2 * r3F0.Y + sa3, p);
                long dg = ModLong(sa3 * sa3 + 4 * (r3G0.X * r3G0.X * r3G0.X + sa2 * r3G0.X * r3G0.X + sa4 * r3G0.X + sa6), p);
                return EvalWeierDelta(0, sa2, sa3, sa4, sa6, p) != 0 && df != 0 && IsNonZeroQR(dg, p);
            });
            int[] degA1r3F = new int[6], degA1r3G = new int[6];
            int sumA1r3F = 0, sumA1r3G = 0;
            for (int mi = 0; mi < 6; mi++)
            {
                int m = mi + 2;
                degA1r3F[mi] = fitDeg(s => {
                    long sa2 = ModLong((1 - s) * r3a2, p), sa3 = ModLong((1 - s) * r3a3, p), sa4 = ModLong((1 - s) * r3a4, p), sa6 = ModLong((1 - s) * r3a6 + s * bE, p);
                    return EvalPsiSqAtPoint(m, r3F0.X, r3F0.Y, p, 0, sa2, sa3, sa4, sa6);
                }, sA1r3);
                degA1r3G[mi] = fitDeg(s => {
                    long sa2 = ModLong((1 - s) * r3a2, p), sa3 = ModLong((1 - s) * r3a3, p), sa4 = ModLong((1 - s) * r3a4, p), sa6 = ModLong((1 - s) * r3a6 + s * bE, p);
                    long y = ModLong((SqrtModP(ModLong(sa3 * sa3 + 4 * (r3G0.X * r3G0.X * r3G0.X + sa2 * r3G0.X * r3G0.X + sa4 * r3G0.X + sa6), p), p) - sa3) * InvMod(2, p), p);
                    return EvalPsiSqAtPoint(m, r3G0.X, y, p, 0, sa2, sa3, sa4, sa6);
                }, sA1r3);
                sumA1r3F += degA1r3F[mi]; sumA1r3G += degA1r3G[mi];
            }

            // --- W4-constX (a1 != 0, r = 4 fixed, constant x_k on all 4 remaining points) on E/F_1009 ---
            bool foundW4 = false;
            long w4a1 = 0, w4a2 = 0, w4a3 = 0, w4a4 = 0, w4a6 = 0, w4Xn = 0, w4Yn = 0;
            int[] w4Fix = null, w4Gen = null;
            for (int i = 0; i < 8 && !foundW4; i++)
                for (int j = i + 1; j < 8 && !foundW4; j++)
                    for (int k = j + 1; k < 8 && !foundW4; k++)
                        for (int l = k + 1; l < 8 && !foundW4; l++)
                        {
                            int[] fIdx = new int[] { i, j, k, l };
                            long[,] M = new long[4, 5]; // [c1, c2, c3, c4, c6]: c1*xy + c3*y - c2*x^2 - c4*x - c6 = 0
                            for (int r = 0; r < 4; r++)
                            {
                                long x = pts[fIdx[r]].X, y = pts[fIdx[r]].Y;
                                M[r, 0] = x * y % p; M[r, 1] = ModLong(-x * x, p); M[r, 2] = y; M[r, 3] = ModLong(-x, p); M[r, 4] = p - 1;
                            }
                            long[] v = FindOneNullVector(M, 4, 5, p);
                            if (v == null || v[0] == 0) continue;
                            long c1 = v[0], c2 = v[1], c3 = v[2], c4 = v[3], c6 = v[4];
                            for (long t = 1; t < p; t++)
                            {
                                long a1 = t * c1 % p, a2 = t * c2 % p, a3 = t * c3 % p, a4 = t * c4 % p, a6 = ModLong(bE + t * c6, p);
                                if (EvalWeierDelta(a1, a2, a3, a4, a6, p) != 0) continue;
                                long xN, yN, dn;
                                if (!ExtractSplitNode(a1, a2, a3, a4, a6, p, out xN, out yN, out dn)) continue;
                                bool allQR = true;
                                var rem = new List<int>();
                                for (int u = 0; u < 8; u++)
                                {
                                    if (u == i || u == j || u == k || u == l) continue;
                                    rem.Add(u);
                                    long xu = pts[u].X;
                                    long lin = ModLong(a1 * xu + a3, p);
                                    long dsc = ModLong(lin * lin + 4 * (xu * xu * xu + a2 * xu * xu + a4 * xu + a6), p);
                                    if (!IsNonZeroQR(dsc, p)) { allQR = false; break; }
                                }
                                if (!allQR) continue;
                                long[] sx = new long[10], sy = new long[10];
                                for (int si = 0; si < 10; si++) { sx[si] = si; sy[si] = EvalWeierDelta(ModLong((1 - si) * a1, p), ModLong((1 - si) * a2, p), ModLong((1 - si) * a3, p), ModLong((1 - si) * a4, p), ModLong((1 - si) * a6 + si * bE, p), p); }
                                if (PolyDerivAt0(sx, sy, 10, p) == 0) continue;
                                w4a1 = a1; w4a2 = a2; w4a3 = a3; w4a4 = a4; w4a6 = a6; w4Xn = xN; w4Yn = yN;
                                w4Fix = fIdx; w4Gen = rem.ToArray(); foundW4 = true; break;
                            }
                        }
            Assert(foundW4, "Found W4-constX split-nodal pencil on E/F_1009");
            int degDeltaW4 = PolyDegFromFunc(s => EvalWeierDelta(ModLong((1 - s) * w4a1, p), ModLong((1 - s) * w4a2, p), ModLong((1 - s) * w4a3, p), ModLong((1 - s) * w4a4, p), ModLong((1 - s) * w4a6 + s * bE, p), p), 10, p);
            int w4ConstErr = 0, w4QrErr = 0;
            for (long s = 0; s < p; s++)
            {
                long sa1 = ModLong((1 - s) * w4a1, p), sa2 = ModLong((1 - s) * w4a2, p), sa3 = ModLong((1 - s) * w4a3, p), sa4 = ModLong((1 - s) * w4a4, p), sa6 = ModLong((1 - s) * w4a6 + s * bE, p);
                foreach (int fi in w4Fix)
                {
                    Pt q = pts[fi];
                    if (ModLong(q.Y * q.Y + sa1 * q.X % p * q.Y + sa3 * q.Y - (q.X * q.X * q.X + sa2 * q.X * q.X + sa4 * q.X + sa6), p) != 0) w4ConstErr++;
                }
            }
            foreach (int gi in w4Gen)
            {
                long xu = pts[gi].X;
                long lin = ModLong(w4a1 * xu + w4a3, p);
                if (!IsNonZeroQR(ModLong(lin * lin + 4 * (xu * xu * xu + w4a2 * xu * xu + w4a4 * xu + w4a6), p), p)) w4QrErr++;
            }
            Pt w4F0 = pts[w4Fix[0]], w4G0 = pts[w4Gen[0]];
            long[] sW4 = sampleFibers(s => {
                long sa1 = ModLong((1 - s) * w4a1, p), sa2 = ModLong((1 - s) * w4a2, p), sa3 = ModLong((1 - s) * w4a3, p), sa4 = ModLong((1 - s) * w4a4, p), sa6 = ModLong((1 - s) * w4a6 + s * bE, p);
                long df = ModLong(2 * w4F0.Y + sa1 * w4F0.X + sa3, p);
                long lin = ModLong(sa1 * w4G0.X + sa3, p);
                long dg = ModLong(lin * lin + 4 * (w4G0.X * w4G0.X * w4G0.X + sa2 * w4G0.X * w4G0.X + sa4 * w4G0.X + sa6), p);
                return EvalWeierDelta(sa1, sa2, sa3, sa4, sa6, p) != 0 && df != 0 && IsNonZeroQR(dg, p);
            });
            int[] degW4F = new int[6], degW4G = new int[6];
            int sumW4F = 0, sumW4G = 0;
            for (int mi = 0; mi < 6; mi++)
            {
                int m = mi + 2;
                degW4F[mi] = fitDeg(s => {
                    long sa1 = ModLong((1 - s) * w4a1, p), sa2 = ModLong((1 - s) * w4a2, p), sa3 = ModLong((1 - s) * w4a3, p), sa4 = ModLong((1 - s) * w4a4, p), sa6 = ModLong((1 - s) * w4a6 + s * bE, p);
                    return EvalPsiSqAtPoint(m, w4F0.X, w4F0.Y, p, sa1, sa2, sa3, sa4, sa6);
                }, sW4);
                degW4G[mi] = fitDeg(s => {
                    long sa1 = ModLong((1 - s) * w4a1, p), sa2 = ModLong((1 - s) * w4a2, p), sa3 = ModLong((1 - s) * w4a3, p), sa4 = ModLong((1 - s) * w4a4, p), sa6 = ModLong((1 - s) * w4a6 + s * bE, p);
                    long lin = ModLong(sa1 * w4G0.X + sa3, p);
                    long y = ModLong((SqrtModP(ModLong(lin * lin + 4 * (w4G0.X * w4G0.X * w4G0.X + sa2 * w4G0.X * w4G0.X + sa4 * w4G0.X + sa6), p), p) - lin) * InvMod(2, p), p);
                    return EvalPsiSqAtPoint(m, w4G0.X, y, p, sa1, sa2, sa3, sa4, sa6);
                }, sW4);
                sumW4F += degW4F[mi]; sumW4G += degW4G[mi];
            }

            // --- Live Real 256-Bit secp256k1 (A1-r3 & W4-constX via Cantor-Zassenhaus!) ---
            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger gx = BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber);
            BigInteger gy = BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber);
            BigInteger bSecp = new BigInteger(7);
            PtB[] sPts = new PtB[16];
            sPts[0] = PtBAff(gx, gy);
            for (int i = 1; i < 16; i++) sPts[i] = EcAddSecp(sPts[i - 1], sPts[0], pSecp);
            var rngS = new Random(41100);

            bool secpA1r3Ok = false; int secpA1r3Err = 0, secpA1r3Tried = 0;
            for (int i = 0; i < 16 && !secpA1r3Ok; i++)
                for (int j = i + 1; j < 16 && !secpA1r3Ok; j++)
                    for (int k = j + 1; k < 16 && !secpA1r3Ok; k++)
                    {
                        secpA1r3Tried++;
                        int[] fIdx = new int[] { i, j, k };
                        BigInteger[,] M = new BigInteger[3, 4];
                        for (int r = 0; r < 3; r++)
                        {
                            BigInteger x = sPts[fIdx[r]].X, y = sPts[fIdx[r]].Y;
                            M[r, 0] = ModB(-x * x, pSecp); M[r, 1] = y; M[r, 2] = ModB(-x, pSecp); M[r, 3] = pSecp - 1;
                        }
                        BigInteger[] v = FindOneNullVectorB(M, 3, 4, pSecp);
                        if (v == null) continue;
                        BigInteger[] ts = new BigInteger[7], ds = new BigInteger[7];
                        for (int ti = 0; ti < 7; ti++)
                        {
                            ts[ti] = new BigInteger(ti);
                            ds[ti] = EvalWeierDeltaB(BigInteger.Zero, ModB(ti * v[0], pSecp), ModB(ti * v[1], pSecp), ModB(ti * v[2], pSecp), ModB(bSecp + ti * v[3], pSecp), pSecp);
                        }
                        BigInteger[] dPoly = InterpolatePolyB(ts, ds, pSecp);
                        if (dPoly.Length - 1 < 1) continue;
                        var roots = FindRootsFp(dPoly, pSecp, rngS);
                        foreach (BigInteger t0 in roots)
                        {
                            if (t0.IsZero) continue;
                            BigInteger a2 = ModB(t0 * v[0], pSecp), a3 = ModB(t0 * v[1], pSecp), a4 = ModB(t0 * v[2], pSecp), a6 = ModB(bSecp + t0 * v[3], pSecp);
                            if (EvalWeierC4B(BigInteger.Zero, a2, a3, a4, pSecp).IsZero) continue;
                            BigInteger xN, yN, dn;
                            if (!ExtractSplitNodeB(BigInteger.Zero, a2, a3, a4, a6, pSecp, out xN, out yN, out dn)) continue;
                            // Check Delta'(S=0) != 0
                            BigInteger[] sx = new BigInteger[7], sy = new BigInteger[7];
                            for (int si = 0; si < 7; si++) { sx[si] = si; sy[si] = EvalWeierDeltaB(0, ModB((1 - si) * a2, pSecp), ModB((1 - si) * a3, pSecp), ModB((1 - si) * a4, pSecp), ModB((1 - si) * a6 + si * bSecp, pSecp), pSecp); }
                            BigInteger[] sp = InterpolatePolyB(sx, sy, pSecp);
                            if (sp.Length < 2 || sp[1].IsZero) continue;
                            for (int tr = 0; tr < 10; tr++)
                            {
                                BigInteger S = RandB(rngS, pSecp);
                                BigInteger sa2 = ModB((1 - S) * a2, pSecp), sa3 = ModB((1 - S) * a3, pSecp), sa4 = ModB((1 - S) * a4, pSecp), sa6 = ModB((1 - S) * a6 + S * bSecp, pSecp);
                                foreach (int fi in fIdx)
                                {
                                    PtB q = sPts[fi];
                                    if (!ModB(q.Y * q.Y + sa3 * q.Y - (q.X * q.X * q.X + sa2 * q.X * q.X + sa4 * q.X + sa6), pSecp).IsZero) secpA1r3Err++;
                                }
                            }
                            secpA1r3Ok = true; break;
                        }
                    }

            bool secpW4Ok = false; int secpW4Err = 0, secpW4Tried = 0;
            for (int i = 0; i < 16 && !secpW4Ok; i++)
                for (int j = i + 1; j < 16 && !secpW4Ok; j++)
                    for (int k = j + 1; k < 16 && !secpW4Ok; k++)
                        for (int l = k + 1; l < 16 && !secpW4Ok; l++)
                        {
                            secpW4Tried++;
                            int[] fIdx = new int[] { i, j, k, l };
                            BigInteger[,] M = new BigInteger[4, 5];
                            for (int r = 0; r < 4; r++)
                            {
                                BigInteger x = sPts[fIdx[r]].X, y = sPts[fIdx[r]].Y;
                                M[r, 0] = ModB(x * y, pSecp); M[r, 1] = ModB(-x * x, pSecp); M[r, 2] = y; M[r, 3] = ModB(-x, pSecp); M[r, 4] = pSecp - 1;
                            }
                            BigInteger[] v = FindOneNullVectorB(M, 4, 5, pSecp);
                            if (v == null || v[0].IsZero) continue;
                            BigInteger[] ts = new BigInteger[9], ds = new BigInteger[9];
                            for (int ti = 0; ti < 9; ti++)
                            {
                                ts[ti] = new BigInteger(ti);
                                ds[ti] = EvalWeierDeltaB(ModB(ti * v[0], pSecp), ModB(ti * v[1], pSecp), ModB(ti * v[2], pSecp), ModB(ti * v[3], pSecp), ModB(bSecp + ti * v[4], pSecp), pSecp);
                            }
                            BigInteger[] dPoly = InterpolatePolyB(ts, ds, pSecp);
                            if (dPoly.Length - 1 < 1) continue;
                            var roots = FindRootsFp(dPoly, pSecp, rngS);
                            foreach (BigInteger t0 in roots)
                            {
                                if (t0.IsZero) continue;
                                BigInteger a1 = ModB(t0 * v[0], pSecp), a2 = ModB(t0 * v[1], pSecp), a3 = ModB(t0 * v[2], pSecp), a4 = ModB(t0 * v[3], pSecp), a6 = ModB(bSecp + t0 * v[4], pSecp);
                                if (EvalWeierC4B(a1, a2, a3, a4, pSecp).IsZero) continue;
                                BigInteger xN, yN, dn;
                                if (!ExtractSplitNodeB(a1, a2, a3, a4, a6, pSecp, out xN, out yN, out dn)) continue;
                                BigInteger[] sx = new BigInteger[9], sy = new BigInteger[9];
                                for (int si = 0; si < 9; si++) { sx[si] = si; sy[si] = EvalWeierDeltaB(ModB((1 - si) * a1, pSecp), ModB((1 - si) * a2, pSecp), ModB((1 - si) * a3, pSecp), ModB((1 - si) * a4, pSecp), ModB((1 - si) * a6 + si * bSecp, pSecp), pSecp); }
                                BigInteger[] sp = InterpolatePolyB(sx, sy, pSecp);
                                if (sp.Length < 2 || sp[1].IsZero) continue;
                                for (int tr = 0; tr < 10; tr++)
                                {
                                    BigInteger S = RandB(rngS, pSecp);
                                    BigInteger sa1 = ModB((1 - S) * a1, pSecp), sa2 = ModB((1 - S) * a2, pSecp), sa3 = ModB((1 - S) * a3, pSecp), sa4 = ModB((1 - S) * a4, pSecp), sa6 = ModB((1 - S) * a6 + S * bSecp, pSecp);
                                    foreach (int fi in fIdx)
                                    {
                                        PtB q = sPts[fi];
                                        if (!ModB(q.Y * q.Y + sa1 * q.X * q.Y + sa3 * q.Y - (q.X * q.X * q.X + sa2 * q.X * q.X + sa4 * q.X + sa6), pSecp).IsZero) secpW4Err++;
                                    }
                                }
                                secpW4Ok = true; break;
                            }
                        }

            res.RatioA1r3P = (double)sumZ / sumA1r3G;
            res.RatioW4P = (double)sumZ / sumW4G;
            double ratioA1r2 = 166.0 / 98.0;
            double netA1r2 = 1.0 + Log2(ratioA1r2);
            double netA1r3 = 2.0 + Log2(res.RatioA1r3P);
            double netW4 = 3.0 + Log2(res.RatioW4P);

            Console.WriteLine("  E/F_1009 (y^2=x^3+7) Split-Nodal Constant-x_k Pencils:");
            Console.WriteLine("    A1-r3 (a1=0, r=3, N=({0},{1}), degD={2}): constErr={3}/3027, qrErr={4}/5", r3Xn, r3Yn, degDeltaA1r3, r3ConstErr, r3QrErr);
            Console.WriteLine("    W4    (a1!=0, r=4, N=({0},{1}), degD={2}): constErr={3}/4036, qrErr={4}/4", w4Xn, w4Yn, degDeltaW4, w4ConstErr, w4QrErr);
            Console.WriteLine("\n   m |  Z(gen) | A1r3(F) | A1r3(G) |  W4(F)  |  W4(G)");
            Console.WriteLine("  ---+---------+---------+---------+---------+--------");
            for (int mi = 0; mi < 6; mi++)
                Console.WriteLine("   {0} |   {1,3}   |   {2,3}   |   {3,3}   |   {4,3}   |   {5,3}", mi + 2, degZ[mi], degA1r3F[mi], degA1r3G[mi], degW4F[mi], degW4G[mi]);
            Console.WriteLine("  SUM|   {0,3}   |   {1,3}   |   {2,3}   |   {3,3}   |   {4,3}", sumZ, sumA1r3F, sumA1r3G, sumW4F, sumW4G);

            Console.WriteLine("\n  Live 256-bit secp256k1 (Cantor-Zassenhaus roots over F_p, 10 random fibers each):");
            Console.WriteLine("    A1-r3 (deg-5 Delta): ok={0}, tried={1} triples, fiberErr={2}/30", secpA1r3Ok, secpA1r3Tried, secpA1r3Err);
            Console.WriteLine("    W4    (deg-7 Delta): ok={0}, tried={1} quads,   fiberErr={2}/40", secpW4Ok, secpW4Tried, secpW4Err);

            Console.WriteLine("\n  Model I Net Cuts (disjoint_br + log2(Quad/Pencil_gen), NO double-count with evenWin=-1b):");
            Console.WriteLine("    A1-r2 (Exp39): 1 + {0:F3} = {1:F3}b (Quad/P = {2:F3}x)", Log2(ratioA1r2), netA1r2, ratioA1r2);
            Console.WriteLine("    A1-r3 (NEW)  : 2 + {0:F3} = {1:F3}b (Quad/P = {2:F3}x)", Log2(res.RatioA1r3P), netA1r3, res.RatioA1r3P);
            Console.WriteLine("    W4    (NEW)  : 3 + {0:F3} = {1:F3}b (Quad/P = {2:F3}x)", Log2(res.RatioW4P), netW4, res.RatioW4P);

            res.WinName = "A1-r2"; res.WinDisjointBr = 1; res.WinPencilRatio = ratioA1r2; res.WinNetCutBits = netA1r2;
            if (netA1r3 > res.WinNetCutBits) { res.WinName = "A1-r3"; res.WinDisjointBr = 2; res.WinPencilRatio = res.RatioA1r3P; res.WinNetCutBits = netA1r3; }
            if (netW4 > res.WinNetCutBits) { res.WinName = "W4"; res.WinDisjointBr = 3; res.WinPencilRatio = res.RatioW4P; res.WinNetCutBits = netW4; }

            res.Ok = (r3ConstErr == 0 && r3QrErr == 0 && w4ConstErr == 0 && w4QrErr == 0 &&
                      degDeltaA1r3 == 5 && degDeltaW4 == 7 &&
                      secpA1r3Ok && secpA1r3Err == 0 && secpW4Ok && secpW4Err == 0);
            Check(res.Ok, string.Format("1A Higher-rank constant-x_k pencils verified on F_1009 & 256-bit secp256k1 (0 errs): winner={0} (br-{1}, {2:F3}x -> -{3:F3}b net)",
                res.WinName, res.WinDisjointBr, res.WinPencilRatio, res.WinNetCutBits));
            return res;
        }

        // =====================================================================
        // PART 2: 2D Minkowski Projective Scaling & Water-Filling Artin CRT Pool
        // =====================================================================
        static void MinkowskiScaleP1(BigInteger A, BigInteger B, BigInteger p, out BigInteger bestR, out BigInteger bestS)
        {
            A = ModB(A, p); B = ModB(B, p);
            if (A.IsZero) { bestR = BigInteger.Zero; bestS = BigInteger.One; return; }
            if (B.IsZero) { bestR = BigInteger.One; bestS = BigInteger.Zero; return; }
            BigInteger u = ModB(A * InvModB(B, p), p);
            BigInteger lim = ISqrtB(p);
            BigInteger r0 = p, t0 = BigInteger.Zero;
            BigInteger r1 = u, t1 = BigInteger.One;
            while (r1 > lim)
            {
                BigInteger q = r0 / r1;
                BigInteger nr = r0 - q * r1; r0 = r1; r1 = nr;
                BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            BigInteger br = r1, bs = t1;
            BigInteger bestNorm = BigInteger.Max(BigInteger.Abs(br), BigInteger.Abs(bs));
            Action<BigInteger, BigInteger> consider = (rc, sc) => {
                if (rc.IsZero && sc.IsZero) return;
                BigInteger nm = BigInteger.Max(BigInteger.Abs(rc), BigInteger.Abs(sc));
                if (nm < bestNorm) { bestNorm = nm; br = rc; bs = sc; }
            };
            consider(r0, t0);
            BigInteger[] qList = new BigInteger[4];
            int qn = 0;
            if (!(r1 - t1).IsZero) qList[qn++] = (r0 - t0) / (r1 - t1);
            if (!(r1 + t1).IsZero) qList[qn++] = (r0 + t0) / (r1 + t1);
            if (!r1.IsZero) qList[qn++] = r0 / r1;
            if (!t1.IsZero) qList[qn++] = t0 / t1;
            for (int i = 0; i < qn; i++)
                for (int d = -1; d <= 1; d++)
                {
                    BigInteger qq = qList[i] + d;
                    consider(r0 - qq * r1, t0 - qq * t1);
                }
            if (bs.Sign < 0) { br = -br; bs = -bs; }
            bestR = br; bestS = bs;
        }

        class SeriesRing
        {
            public readonly long P;
            public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long Mod(long x) { long r = x % P; return r < 0 ? r + P : r; }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = Mod(c); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = Mod(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
            public long[] Mul(long[] a, long[] b)
            {
                long[] r = new long[K];
                for (int i = 0; i < K; i++)
                {
                    if (a[i] == 0) continue;
                    for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P;
                }
                return r;
            }
            public long[] PowInt(long[] a, int e)
            {
                if (e == 0) return Const(1);
                if (e < 0) return PowInt(Inv(a), -e);
                long[] res = Const(1), b = (long[])a.Clone();
                int ee = e;
                while (ee > 0) { if ((ee & 1) == 1) res = Mul(res, b); b = Mul(b, b); ee >>= 1; }
                return res;
            }
            public long[] Inv(long[] a)
            {
                long inv0 = InvMod(a[0], P);
                long[] g = new long[K]; g[0] = inv0;
                for (int n = 1; n < K; n++)
                {
                    long acc = 0;
                    for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P;
                    g[n] = Mod(-inv0 * acc);
                }
                return g;
            }
        }

        static long[] EvalTateXSeries(SeriesRing R, long[] U)
        {
            int K = R.K;
            long[] Uinv = R.Inv(U), oneM = R.Sub(R.Const(1), U);
            long[] xSum = R.Mul(U, R.Inv(R.Mul(oneM, oneM)));
            for (int n = 1; n < K; n++)
            {
                long[] tnU = R.Zero(), tnUinv = R.Zero(), tn = R.Zero();
                tn[n] = 1;
                for (int j = 0; n + j < K; j++) { tnU[n + j] = U[j]; tnUinv[n + j] = Uinv[j]; }
                long[] d1 = R.Sub(R.Const(1), tnU), d2 = R.Sub(R.Const(1), tnUinv), d3 = R.Sub(R.Const(1), tn);
                xSum = R.Add(xSum, R.Mul(tnU, R.Inv(R.Mul(d1, d1))));
                xSum = R.Add(xSum, R.Mul(tnUinv, R.Inv(R.Mul(d2, d2))));
                xSum = R.Sub(xSum, R.Scale(R.Mul(tn, R.Inv(R.Mul(d3, d3))), 2));
            }
            return xSum;
        }

        static void SolveUnitPade(SeriesRing R, long[] V, int Kdeg, out int Lbest, out long[] A, out long[] B)
        {
            var cands = new List<int>();
            for (int L = 0; L <= Kdeg; L++) cands.Add(L);
            cands.Sort((u, v) => {
                int du = Math.Abs(2 * u - Kdeg), dv = Math.Abs(2 * v - Kdeg);
                return du != dv ? du.CompareTo(dv) : v.CompareTo(u);
            });
            foreach (int L in cands)
            {
                int M = Kdeg - L;
                if (M == 0) { Lbest = Kdeg; A = R.Zero(); for (int i = 0; i <= Kdeg; i++) A[i] = V[i]; B = R.Const(1); return; }
                long[,] mat = new long[M, M]; long[] rhs = new long[M];
                for (int ri = 0; ri < M; ri++)
                {
                    int r = L + 1 + ri; rhs[ri] = R.Mod(-V[r]);
                    for (int j = 1; j <= M; j++) mat[ri, j - 1] = (r - j >= 0) ? V[r - j] : 0;
                }
                long[] sol = SolveLinearModP(mat, rhs, R.P);
                if (sol == null) continue;
                long[] bPoly = R.Zero(); bPoly[0] = 1;
                for (int j = 1; j <= M; j++) bPoly[j] = sol[j - 1];
                long[] prod = R.Mul(V, bPoly);
                bool ok = true;
                for (int r = L + 1; r <= Kdeg; r++) if (R.Mod(prod[r]) != 0) { ok = false; break; }
                if (!ok) continue;
                long[] aPoly = R.Zero(); for (int i = 0; i <= L; i++) aPoly[i] = prod[i];
                Lbest = L; A = aPoly; B = bPoly; return;
            }
            throw new Exception("Pade failed");
        }

        static BigInteger CrtReconstructSigned(List<int> qs, List<long> rems)
        {
            BigInteger M = BigInteger.One, x = BigInteger.Zero;
            for (int i = 0; i < qs.Count; i++)
            {
                BigInteger q = new BigInteger(qs[i]);
                BigInteger r = new BigInteger(rems[i]);
                BigInteger cur = ModB(x, q);
                BigInteger k = ModB((r - cur) * InvModB(M, q), q);
                x += M * k;
                M *= q;
            }
            if (x * 2 > M) x -= M;
            return x;
        }

        struct Part2Result
        {
            public bool Ok;
            public double MinkWfGainBits, MinkWfGainSensBits, ArtinMinkWfTotalBits;
            public double MeanLog2MinkSecp, MaxLog2MinkSecp;
        }

        struct PoolItem { public int Q; public double Eff11, Ratio11; }

        static Part2Result RunPart2()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2: 2D MINKOWSKI P^1 SCALING & WATER-FILLING OPTIMAL ARTIN CRT PRIME POOL");
            Console.WriteLine("====================================================================================");
            var res = new Part2Result();

            // [2A-i] 1,000 random 256-bit secp256k1 pairs (A, B)
            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger limSecp = ISqrtB(pSecp);
            var rng = new Random(41200);
            int secpOk = 0; double sumLog = 0.0, maxLog = 0.0;
            for (int i = 0; i < 1000; i++)
            {
                BigInteger A = RandB(rng, pSecp - 1) + 1;
                BigInteger B = RandB(rng, pSecp - 1) + 1;
                BigInteger r, s;
                MinkowskiScaleP1(A, B, pSecp, out r, out s);
                BigInteger nm = BigInteger.Max(BigInteger.Abs(r), BigInteger.Abs(s));
                if (ModB(B * r - A * s, pSecp).IsZero && nm <= limSecp && nm > 0) secpOk++;
                double lg = Log2Big(nm);
                sumLog += lg; if (lg > maxLog) maxLog = lg;
            }
            res.MeanLog2MinkSecp = sumLog / 1000.0; res.MaxLog2MinkSecp = maxLog;
            Console.WriteLine("  [2A-i] 2D Minkowski P^1 on 1,000 random 256-bit secp256k1 pairs: {0}/1000 exact & <= isqrt(p)", secpOk);
            Console.WriteLine("         max|r,s|: mean = {0:F2}b, max = {1:F2}b (vs 255.0b balanced lift -> {2:F2}x smaller)", res.MeanLog2MinkSecp, res.MaxLog2MinkSecp, 255.0 / res.MeanLog2MinkSecp);

            // Live End-to-End CRT on real E_S^short / F_1009 Pade-balanced Tate pairs (mod q^13)
            const long p = 1009, bE = 7; const int Kdeg = 12, Kser = 13;
            SeriesRing R = new SeriesRing(p, Kser);
            var pts = new List<Pt>();
            for (long x = 1; x < p && pts.Count < 8; x++)
            {
                long y = SqrtModP(ModLong(x * x * x + bE, p), p);
                if (y > 0) pts.Add(PtAff(x, y));
            }
            long xN = -1;
            for (long xn = 1; xn < p; xn++)
            {
                bool bad = false; foreach (Pt q in pts) if (q.X == xn) bad = true;
                if (bad || !IsNonZeroQR(ModLong(3 * xn, p), p) || ModLong(xn * xn * xn + bE, p) == 0) continue;
                bool okQr = true;
                for (int k = 0; k < 8; k++) if (!IsNonZeroQR(ModLong(pts[k].X + 2 * xn, p), p)) { okQr = false; break; }
                if (okQr) { xN = xn; break; }
            }
            Assert(xN > 0, "Short-W node found");
            long A0 = ModLong(-3 * xN * xN, p), B0 = ModLong(2 * xN * xN * xN, p);
            long[] s3 = R.Zero(), s5 = R.Zero();
            for (int n = 1; n <= Kdeg; n++)
            {
                long n3 = (long)n * n % p * n % p, n5 = n3 * n % p * n % p;
                for (int m = n; m <= Kdeg; m += n) { s3[m] = R.Mod(s3[m] + n3); s5[m] = R.Mod(s5[m] + n5); }
            }
            long[] c4q = R.Add(R.Const(1), R.Scale(s3, 240));
            long[] dq = R.Zero(); dq[1] = 1;
            for (int n = 1; n < Kdeg; n++) { long[] f = R.Const(1); f[n] = p - 1; dq = R.Mul(dq, R.PowInt(f, 24)); }
            long[] invJq = R.Mul(dq, R.Inv(R.PowInt(c4q, 3)));
            Func<long[], long[]> evalInvJ = Sq => {
                long[] om = R.Sub(R.Const(1), Sq);
                long[] As = R.Scale(om, A0), Bs = R.Add(R.Scale(om, B0), R.Scale(Sq, bE));
                long[] c4s = R.Scale(As, -48);
                long[] dl = R.Scale(R.Add(R.Scale(R.PowInt(As, 3), 4), R.Scale(R.PowInt(Bs, 2), 27)), -16);
                return R.Mul(dl, R.Inv(R.PowInt(c4s, 3)));
            };
            long[] e1 = R.Zero(); e1[1] = 1;
            long invC1 = InvMod(evalInvJ(e1)[1], p);
            long[] SqSol = R.Zero();
            for (int k = 1; k <= Kdeg; k++) SqSol[k] = R.Mod(invJq[k] - evalInvJ(SqSol)[k]) * invC1 % p;
            long[] omSol = R.Sub(R.Const(1), SqSol), AsSol = R.Scale(omSol, A0);
            long[] ratio4 = R.Mul(R.Scale(AsSol, -48), R.Inv(c4q));
            long[] u2 = R.Zero(); u2[0] = ModLong(12 * xN, p);
            long inv2u0 = InvMod(2 * u2[0], p);
            for (int k = 1; k <= Kdeg; k++)
            {
                long cv = 0; for (int i = 1; i < k; i++) cv = (cv + u2[i] * u2[k - i]) % p;
                u2[k] = ModLong(ratio4[k] - cv, p) * inv2u0 % p;
            }
            long[] invU2 = R.Inv(u2);
            long inv12 = InvMod(12, p);
            const long t0Eval = 37;
            long[] Araw = new long[4], Braw = new long[4];
            long[] Abal = new long[4], Bbal = new long[4];
            long[] Rmk = new long[4], Smk = new long[4];
            const int Jpow = 5;
            long C0 = 1;
            for (int pi = 0; pi < 4; pi++)
            {
                long[] Xtgt = R.Sub(R.Scale(invU2, pts[pi].X), R.Const(inv12));
                long bQ = ModLong(-(2 + InvMod(Xtgt[0], p)), p);
                long u0 = ModLong((-bQ + SqrtModP(ModLong(bQ * bQ - 4, p), p)) * InvMod(2, p), p);
                long[] Uq = R.Zero(); Uq[0] = u0;
                long invD0 = InvMod(ModLong((1 + u0) * InvMod(PowMod(1 - u0, 3, p), p), p), p);
                for (int k = 1; k <= Kdeg; k++) Uq[k] = ModLong(Xtgt[k] - EvalTateXSeries(R, Uq)[k], p) * invD0 % p;
                int Lb; long[] Ap, Bp;
                SolveUnitPade(R, Uq, Kdeg, out Lb, out Ap, out Bp);
                long aVal = 0, bVal = 0, tp = 1;
                for (int k = 0; k <= Kdeg; k++) { aVal = (aVal + Ap[k] * tp) % p; bVal = (bVal + Bp[k] * tp) % p; tp = tp * t0Eval % p; }
                Araw[pi] = aVal; Braw[pi] = bVal;
                Abal[pi] = aVal > p / 2 ? aVal - p : aVal;
                Bbal[pi] = bVal > p / 2 ? bVal - p : bVal;
                BigInteger rb, sb;
                MinkowskiScaleP1(aVal, bVal, p, out rb, out sb);
                Assert(!sb.IsZero && ModB(bVal * rb - aVal * sb, p).IsZero, "Minkowski exact P^1");
                Rmk[pi] = (long)rb; Smk[pi] = (long)sb;
                long ratioB = bVal * InvMod(ModLong(Smk[pi], p), p) % p;
                C0 = C0 * PowMod(ratioB, 2 * Jpow, p) % p;
            }
            // Exact mod p target S_exact over v in {-1, 0, 1, 2}^4 (256 lattice points, P_i in [-4, 4])
            long sExact = 0;
            BigInteger maxAbsStd = BigInteger.Zero, maxAbsMink = BigInteger.Zero;
            for (int v0 = -1; v0 <= 2; v0++)
                for (int v1 = -1; v1 <= 2; v1++)
                    for (int v2 = -1; v2 <= 2; v2++)
                        for (int v3 = -1; v3 <= 2; v3++)
                        {
                            int[] P = new int[] { v0 + (v1 - 1), v1 - (v2 - 1), v2 + (v3 - 1), v3 - (v0 - 1) };
                            int c = (((v0 + 2 * v1 + 3 * v2 + 5 * v3) & 1) == 0) ? 1 : -1;
                            long termMod = ModLong(c, p);
                            BigInteger tStd = new BigInteger(Math.Abs(c)), tMk = new BigInteger(Math.Abs(c));
                            for (int i = 0; i < 4; i++)
                            {
                                int eA = P[i] + Jpow, eB = Jpow - P[i];
                                termMod = termMod * PowMod(Araw[i], eA, p) % p * PowMod(Braw[i], eB, p) % p;
                                tStd *= BigInteger.Pow(BigInteger.Abs(Abal[i]), eA) * BigInteger.Pow(BigInteger.Abs(Bbal[i]), eB);
                                tMk *= BigInteger.Pow(BigInteger.Abs(Rmk[i]), eA) * BigInteger.Pow(BigInteger.Abs(Smk[i]), eB);
                            }
                            sExact = ModLong(sExact + termMod, p);
                            maxAbsStd += tStd; maxAbsMink += tMk;
                        }
            // Reconstruct via CRT over consecutive odd primes q_j
            Func<long[], long[], BigInteger, Tuple<long, long, int>> runCrt = (aArr, bArr, bound) => {
                var qs = new List<int>(); var rems = new List<long>();
                BigInteger prod = BigInteger.One; long charWork = 0;
                for (int q = 3; prod <= 2 * bound; q += 2)
                {
                    if (!IsPrimeLong(q)) continue;
                    long sq = 0;
                    for (int v0 = -1; v0 <= 2; v0++)
                        for (int v1 = -1; v1 <= 2; v1++)
                            for (int v2 = -1; v2 <= 2; v2++)
                                for (int v3 = -1; v3 <= 2; v3++)
                                {
                                    int[] P = new int[] { v0 + (v1 - 1), v1 - (v2 - 1), v2 + (v3 - 1), v3 - (v0 - 1) };
                                    int c = (((v0 + 2 * v1 + 3 * v2 + 5 * v3) & 1) == 0) ? 1 : -1;
                                    long tm = ModLong(c, q);
                                    for (int i = 0; i < 4; i++)
                                    {
                                        int eA = P[i] + Jpow, eB = Jpow - P[i];
                                        tm = tm * PowMod(ModLong(aArr[i], q), eA, q) % q * PowMod(ModLong(bArr[i], q), eB, q) % q;
                                    }
                                    sq = ModLong(sq + tm, q);
                                }
                    qs.Add(q); rems.Add(sq); prod *= q; charWork += (q - 1);
                }
                BigInteger rec = CrtReconstructSigned(qs, rems);
                return Tuple.Create((long)ModB(rec, p), charWork, qs.Count);
            };
            var crtStd = runCrt(Abal, Bbal, maxAbsStd);
            var crtMink = runCrt(Rmk, Smk, maxAbsMink);
            long minkRecovered = crtMink.Item1 * C0 % p;
            long minkMutant = crtMink.Item1; // dropped C0!
            double bStd = Log2Big(2 * maxAbsStd), bMk = Log2Big(2 * maxAbsMink);
            double charCut = (double)crtStd.Item2 / crtMink.Item2;
            Console.WriteLine("  Live E_S^short/F_1009 CRT (4 Pade Tate pairs, J={0}, 256 lattice pts, t0={1}):", Jpow, t0Eval);
            Console.WriteLine("    Balanced lift: B_int={0:F1}b, {1} primes, charWork={2}, rec={3} (exact={4})", bStd, crtStd.Item3, crtStd.Item2, crtStd.Item1, sExact);
            Console.WriteLine("    Minkowski P^1: B_int={0:F1}b ({1:F3}x), {2} primes, charWork={3} ({4:F2}x cut!), rec={5}, mut(no C0)={6}",
                bMk, bMk / bStd, crtMink.Item3, crtMink.Item2, charCut, minkRecovered, minkMutant);

            // [2A-ii] Water-Filling Cost-Per-Bit Optimal Artin CRT Prime Pool (3 <= q <= 2,000,000)
            const int Qmax = 2000000;
            bool[] comp = new bool[Qmax + 1];
            for (int i = 2; i * i <= Qmax; i++) if (!comp[i]) for (int j = i * i; j <= Qmax; j += i) comp[j] = true;
            int[] sp = new int[] { 2, 3, 5, 7, 11, 13 };
            var primes = new List<PoolItem>(150000);
            for (int q = 3; q <= Qmax; q += 2)
            {
                if (comp[q]) continue;
                int m = q - 1;
                double f11 = 1.0;
                for (int i = 0; i < 5; i++) if (m % sp[i] == 0) f11 *= (double)(sp[i] - 1) / sp[i];
                double eff11 = 0.5 * f11 * m;
                primes.Add(new PoolItem { Q = q, Eff11 = eff11, Ratio11 = eff11 / Log2(q) });
            }
            var wfOrder = new List<PoolItem>(primes);
            wfOrder.Sort((a, b) => a.Ratio11.CompareTo(b.Ratio11));

            Func<List<PoolItem>, double, bool, double> poolCost = (list, targetBits, useEff) => {
                double bits = 0.0, work = 0.0;
                for (int i = 0; i < list.Count && bits < targetBits; i++)
                {
                    bits += Log2(list[i].Q);
                    work += useEff ? list[i].Eff11 : (list[i].Q - 1.0);
                }
                Assert(bits >= targetBits, "Prime pool exhausted for target=" + targetBits);
                return work;
            };

            Console.WriteLine("\n  [2A-ii] Water-Filling Artin 11# CRT Pool (sieved {0} odd primes <= 2,000,000):", primes.Count);
            Console.WriteLine("     B_int  | Exp38 Artin11# | WF Artin11# | Mink(B/2)+WF11# (vs Exp38) | Total vs Naive");
            Console.WriteLine("   ---------+----------------+-------------+----------------------------+---------------");
            foreach (double target in new double[] { 10000, 50000, 200000, 1000000 })
            {
                double cNaive = poolCost(primes, target, false);
                double cExp38 = poolCost(primes, target, true);
                double cWf = poolCost(wfOrder, target, true);
                double cMw = poolCost(wfOrder, 0.5 * target, true);
                double cMwSens = poolCost(wfOrder, target / 1.805, true); // n=256, logK=30 -> (256+31)/(128+31)=1.805x
                double gWf = Log2(cExp38 / cWf);
                double gMw = Log2(cExp38 / cMw);
                double gTot = Log2(cNaive / cMw);
                if (Math.Abs(target - 200000.0) < 1e-6)
                {
                    res.MinkWfGainBits = gMw;
                    res.MinkWfGainSensBits = Log2(cExp38 / cMwSens);
                    res.ArtinMinkWfTotalBits = gTot;
                }
                Console.WriteLine("   {0,8:F0} |    {1,9:G4}   |  -{2:F3}b     |    -{3:F3}b ({4:F2}x)          |   -{5:F3}b",
                    target, cExp38, gWf, gMw, cExp38 / cMw, gTot);
            }
            Console.WriteLine("  Honest n=256 finite-logK sensitivity (B_int / 1.805, logK=30): -{0:F3}b (adopted conservatively in Exp41!)", res.MinkWfGainSensBits);

            res.Ok = (secpOk == 1000 && crtStd.Item1 == sExact && minkRecovered == sExact && minkMutant != sExact &&
                      bMk < 0.56 * bStd && charCut > 3.0 && res.MinkWfGainBits > 1.80);
            Check(res.Ok, string.Format("2A Minkowski P^1 (1000/1000 secp256k1 <=128b, live CRT 0 err & {0:F2}x cut) + WF Artin 11# (-{1:F3}b @ B/2, -{2:F3}b @ B/1.805)",
                charCut, res.MinkWfGainBits, res.MinkWfGainSensBits));
            return res;
        }

        // =====================================================================
        // PART 3: Gauss-Legendre Combination Smolyak & Nested Patterson (GKP)
        // =====================================================================
        static double ErfAccurate(double x)
        {
            double ax = Math.Abs(x), sgn = x < 0 ? -1.0 : 1.0;
            if (ax <= 3.5)
            {
                double x2 = ax * ax, term = ax, sum = ax;
                for (int n = 1; n < 80; n++) { term *= -x2 / n; double add = term / (2 * n + 1); sum += add; if (Math.Abs(add) < 1e-16 * Math.Abs(sum)) break; }
                return sgn * (2.0 / Math.Sqrt(Math.PI)) * sum;
            }
            double a = 1.0, b = ax, f = a / b, C = 1e300, D = 1.0 / b;
            for (int n = 1; n < 80; n++)
            {
                a = 0.5 * n; D = b + a * D; if (Math.Abs(D) < 1e-300) D = 1e-300;
                C = b + a / C; if (Math.Abs(C) < 1e-300) C = 1e-300;
                D = 1.0 / D; double dlt = C * D; f *= dlt; if (Math.Abs(dlt - 1.0) < 1e-16) break;
            }
            return sgn * (1.0 - Math.Exp(-ax * ax) / Math.Sqrt(Math.PI) * f);
        }

        static double F_Gauss(double x) { return 0.5 * ErfAccurate(Math.Sqrt(Math.PI) * x); }

        static void ClenshawCurtisRule(int r, out double[] x, out double[] w)
        {
            int n = (r == 0) ? 0 : (1 << r);
            if (n == 0) { x = new double[] { 0.0 }; w = new double[] { 2.0 }; return; }
            x = new double[n + 1]; w = new double[n + 1];
            double[] th = new double[n + 1];
            for (int i = 0; i <= n; i++) { th[i] = i * Math.PI / n; x[i] = Math.Cos(th[i]); }
            for (int i = 0; i <= n; i++)
            {
                double sum = 0.0;
                for (int k = 1; k <= n / 2; k++) sum += ((k == n / 2) ? 1.0 : 2.0) * Math.Cos(2 * k * th[i]) / (4.0 * k * k - 1.0);
                w[i] = (((i == 0 || i == n) ? 1.0 : 2.0) / n) * (1.0 - sum);
            }
        }

        static double LegendreP(int n, double x, out double dp)
        {
            double p0 = 1.0, p1 = x;
            if (n == 0) { dp = 0.0; return 1.0; }
            if (n == 1) { dp = 1.0; return x; }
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
                double z = Math.Cos(Math.PI * (i + 0.75) / (N + 0.5));
                double dp = 0.0;
                for (int it = 0; it < 60; it++)
                {
                    double p = LegendreP(N, z, out dp);
                    double dz = -p / dp;
                    z += dz;
                    if (Math.Abs(dz) < 1e-16) break;
                }
                x[i] = -z; x[N - 1 - i] = z;
                double wi = 2.0 / ((1.0 - z * z) * dp * dp);
                w[i] = wi; w[N - 1 - i] = wi;
            }
        }

        static double[] SolveLinearDouble(double[,] A, double[] b)
        {
            int n = b.Length;
            double[,] M = new double[n, n + 1];
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r, c] = A[r, c]; M[r, n] = b[r]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                for (int r = col + 1; r < n; r++) if (Math.Abs(M[r, col]) > Math.Abs(M[piv, col])) piv = r;
                if (piv != col) for (int j = col; j <= n; j++) { double t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                double dv = M[col, col];
                for (int j = col; j <= n; j++) M[col, j] /= dv;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    double f = M[r, col];
                    for (int j = col; j <= n; j++) M[r, j] -= f * M[col, j];
                }
            }
            double[] x = new double[n];
            for (int r = 0; r < n; r++) x[r] = M[r, n];
            return x;
        }

        static void BuildPattersonRules(out double[][] xs, out double[][] ws)
        {
            xs = new double[5][]; ws = new double[5][];
            xs[0] = new double[] { 0.0 }; ws[0] = new double[] { 2.0 };
            GaussLegendreRule(3, out xs[1], out ws[1]);
            double[] gx, gw;
            GaussLegendreRule(32, out gx, out gw); // exact up to degree 63 >= 46!
            for (int r = 2; r <= 4; r++)
            {
                double[] prevX = xs[r - 1];
                int n = prevX.Length;     // 3, 7, 15
                int m = n + 1;            // 4, 8, 16 (even Stieltjes polynomial)
                int half = m / 2;         // 2, 4, 8
                // Evaluate omega_n(gx[q]) * P_{2j}(gx[q]) and P_{2k+1}(gx[q]) at 32 GL nodes
                double[] wn = new double[32];
                double[,] Pvals = new double[m + 2, 32];
                for (int q = 0; q < 32; q++)
                {
                    double zv = gx[q], prod = 1.0;
                    for (int i = 0; i < n; i++) prod *= (zv - prevX[i]);
                    wn[q] = prod;
                    Pvals[0, q] = 1.0; Pvals[1, q] = zv;
                    for (int deg = 2; deg <= m; deg++)
                        Pvals[deg, q] = ((2 * deg - 1) * zv * Pvals[deg - 1, q] - (deg - 1) * Pvals[deg - 2, q]) / deg;
                }
                double[,] A = new double[half, half];
                double[] rhs = new double[half];
                for (int k = 0; k < half; k++)
                {
                    for (int j = 0; j < half; j++)
                    {
                        double acc = 0.0;
                        for (int q = 0; q < 32; q++) acc += gw[q] * wn[q] * Pvals[2 * j, q] * Pvals[2 * k + 1, q];
                        A[k, j] = acc;
                    }
                    double rAcc = 0.0;
                    for (int q = 0; q < 32; q++) rAcc += gw[q] * wn[q] * Pvals[m, q] * Pvals[2 * k + 1, q];
                    rhs[k] = -rAcc;
                }
                double[] c = SolveLinearDouble(A, rhs);
                Func<double, double> evalE = z => {
                    double p0 = 1.0, p1 = z, sum = c[0];
                    for (int deg = 2; deg <= m; deg++)
                    {
                        double p2 = ((2 * deg - 1) * z * p1 - (deg - 1) * p0) / deg;
                        p0 = p1; p1 = p2;
                        if ((deg & 1) == 0)
                        {
                            int jj = deg / 2;
                            sum += (jj == half ? 1.0 : c[jj]) * p2;
                        }
                    }
                    return sum;
                };
                // Find 'half' roots in (0, 1) via fine scan + bisection
                var posNew = new List<double>();
                const int Nscan = 4000;
                double px = 0.0, pv = evalE(px);
                for (int i = 1; i <= Nscan; i++)
                {
                    double cx = (double)i / Nscan, cv = evalE(cx);
                    if (pv * cv <= 0.0)
                    {
                        double lo = px, hi = cx, flo = pv;
                        for (int it = 0; it < 64; it++)
                        {
                            double mid = 0.5 * (lo + hi), fm = evalE(mid);
                            if (flo * fm <= 0.0) hi = mid; else { lo = mid; flo = fm; }
                        }
                        posNew.Add(0.5 * (lo + hi));
                    }
                    px = cx; pv = cv;
                }
                Assert(posNew.Count == half, "Patterson Stieltjes roots found: " + posNew.Count + " vs " + half);
                int Nnew = 2 * n + 1;
                var allX = new List<double>(prevX);
                foreach (double rt in posNew) { allX.Add(rt); allX.Add(-rt); }
                allX.Sort();
                Assert(allX.Count == Nnew, "Patterson node count");
                // Solve symmetric weights w_i via Legendre moment system P_{2k}(x_i)
                int pHalf = (Nnew + 1) / 2; // center x=0 + pHalf-1 positive pairs
                double[,] Aw = new double[pHalf, pHalf];
                double[] bw = new double[pHalf];
                bw[0] = 2.0;
                for (int k = 0; k < pHalf; k++)
                    for (int j = 0; j < pHalf; j++)
                    {
                        double xj = allX[pHalf - 1 + j], dpDummy;
                        double pval = LegendreP(2 * k, xj, out dpDummy);
                        Aw[k, j] = (j == 0) ? pval : (2.0 * pval);
                    }
                double[] wPos = SolveLinearDouble(Aw, bw);
                double[] wAll = new double[Nnew];
                wAll[pHalf - 1] = wPos[0];
                for (int j = 1; j < pHalf; j++) { wAll[pHalf - 1 + j] = wPos[j]; wAll[pHalf - 1 - j] = wPos[j]; }
                xs[r] = allX.ToArray(); ws[r] = wAll;
            }
        }

        static double CcDeltaNodes(int r) { return (r == 0) ? 1.0 : (r == 1 ? 2.0 : Math.Pow(2.0, r - 1)); }
        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
        }

        static double ExactDpNodes(int d, int Tgrid, int[] costs, double[] lws, int minB)
        {
            if (Tgrid < d * costs[0]) return double.PositiveInfinity;
            double[] dp = new double[Tgrid + 1];
            for (int b = 0; b <= Tgrid; b++) dp[b] = double.NegativeInfinity;
            dp[0] = 0.0;
            for (int coord = 0; coord < d; coord++)
            {
                double[] nxt = new double[Tgrid + 1];
                for (int b = 0; b <= Tgrid; b++) nxt[b] = double.NegativeInfinity;
                for (int b = 0; b <= Tgrid; b++)
                {
                    if (double.IsNegativeInfinity(dp[b])) continue;
                    for (int ri = 0; ri < costs.Length; ri++)
                    {
                        int nb = b + costs[ri];
                        if (nb > Tgrid) break;
                        nxt[nb] = LogAddExp(nxt[nb], dp[b] + lws[ri]);
                    }
                }
                dp = nxt;
            }
            double tot = double.NegativeInfinity;
            for (int b = minB; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]);
            return tot / Math.Log(2.0);
        }

        static double ExactCcSmolyakLog2(int d, int Tgrid)
        {
            var costs = new List<int>(); var lws = new List<double>();
            for (int r = 0; (1 << r) <= Tgrid; r++) { costs.Add(1 << r); lws.Add(Math.Log(CcDeltaNodes(r))); }
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray(), 0);
        }

        static double ExactGkpSmolyakLog2(int d, int Tgrid)
        {
            var costs = new List<int>(); var lws = new List<double>();
            for (int r = 0; ; r++)
            {
                int Nr = (1 << (r + 1)) - 1;
                int c = (r == 0) ? 2 : (int)Math.Ceiling(1.5 * Nr);
                if (c > Tgrid) break;
                costs.Add(c);
                lws.Add(Math.Log(r == 0 ? 1.0 : (double)(1 << r)));
            }
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray(), 0);
        }

        static double ExactGkp511HybridLog2(int d, int Tgrid)
        {
            var costs = new List<int>(); var lws = new List<double>();
            for (int r = 0; ; r++)
            {
                int Nr = (1 << (r + 1)) - 1;
                int c = (r == 0) ? 2 : (r <= 8 ? (int)Math.Ceiling(1.5 * Nr) : (767 + ((1 << (r + 1)) - 512)));
                if (c > Tgrid) break;
                costs.Add(c);
                lws.Add(Math.Log(r == 0 ? 1.0 : (double)(1 << r)));
            }
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray(), 0);
        }

        static double ExactGlCombSmolyakLog2(int d, int Tgrid)
        {
            var costs = new List<int>(); var lws = new List<double>();
            for (int r = 0; (2 << r) <= Tgrid; r++)
            {
                costs.Add(2 << r);
                lws.Add(Math.Log((double)(1 << r)));
            }
            int minB = (Tgrid / 2) + 1; // strictly > Tgrid / 2
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray(), minB);
        }

        static double Eval1DQuad(double[] x, double[] w, double xv, double lnL)
        {
            double s = 0.0;
            for (int i = 0; i < x.Length; i++)
            {
                double u = 0.5 * (x[i] + 1.0) * lnL, v = xv * Math.Exp(-u);
                s += w[i] * 0.5 * lnL * v * Math.Exp(-Math.PI * v * v);
            }
            return s;
        }

        static double Eval1DFunc(double[] x, double[] w, Func<double, double> f)
        {
            double s = 0.0;
            for (int i = 0; i < x.Length; i++) s += w[i] * f(x[i]);
            return s;
        }

        struct Part3Result
        {
            public bool Ok;
            public Dictionary<int, double> BestDpWbits;
            public Dictionary<int, string> BestDpName;
            public double Dp8Cc, Dp8Best;
        }

        static Part3Result RunPart3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3: TREFETHEN KINK, NESTED PATTERSON (GKP-511 HYBRID) & FALSIFIED GL-COMB AUDIT");
            Console.WriteLine("====================================================================================");
            var res = new Part3Result { BestDpWbits = new Dictionary<int, double>(), BestDpName = new Dictionary<int, string>() };

            // [3A-i] Patterson N=1,3,7,15,31 exactness, nesting, positivity
            double[][] px, pw;
            BuildPattersonRules(out px, out pw);
            bool patOk = true; double maxPatErr = 0.0;
            int[] patDegs = new int[] { 1, 5, 11, 23, 47 };
            Console.WriteLine("  [3A-i] Nested Patterson (GKP) Verification (N=1,3,7,15,31):");
            for (int r = 0; r < 5; r++)
            {
                double minW = 1e9, sumW = 0.0;
                for (int i = 0; i < pw[r].Length; i++) { if (pw[r][i] < minW) minW = pw[r][i]; sumW += pw[r][i]; }
                double lebesgueErr = Math.Abs(sumW - 2.0);
                double nestErr = 0.0;
                if (r > 0)
                {
                    foreach (double ox in px[r - 1])
                    {
                        double bestD = 1e9;
                        foreach (double nx in px[r]) bestD = Math.Min(bestD, Math.Abs(ox - nx));
                        nestErr = Math.Max(nestErr, bestD);
                    }
                }
                double degErr = 0.0;
                for (int deg = 0; deg <= patDegs[r]; deg += 2)
                {
                    double est = 0.0;
                    for (int i = 0; i < px[r].Length; i++) est += pw[r][i] * Math.Pow(px[r][i], deg);
                    degErr = Math.Max(degErr, Math.Abs(est - 2.0 / (deg + 1.0)));
                }
                maxPatErr = Math.Max(maxPatErr, degErr);
                if (minW <= 0.0 || lebesgueErr >= 1e-13 || nestErr > 1e-12 || degErr > 1e-12) patOk = false;
                Console.WriteLine("    r={0}, N={1,2}, maxDeg={2,2}: minW={3:F4}, |sumW-2|={4:E1}, nestErr={5:E1}, maxMonomErr={6:E2}",
                    r, px[r].Length, patDegs[r], minW, lebesgueErr, nestErr, degErr);
            }

            // Pre-kink 1D CC vs GL convergence on F(x) - F(x/L), L = 262144
            double Lq = 262144.0, lnL = Math.Log(Lq);
            double[] testXs = new double[] { 1.0, 2.0, 17.0, 257.0, 4096.0, 65536.0 };
            Console.WriteLine("\n    1D CC vs GL on F(x)-F(x/262144) (pre-kink regime N <= 128, max err over 6 x values):");
            double gl256Err = 1.0, cc257Err = 1.0;
            for (int r = 5; r <= 9; r++)
            {
                int nGL = 1 << r;
                double[] cx, cw, gx, gw;
                ClenshawCurtisRule(r, out cx, out cw);
                GaussLegendreRule(nGL, out gx, out gw);
                double eC = 0.0, eG = 0.0;
                foreach (double xv in testXs)
                {
                    double ex = F_Gauss(xv) - F_Gauss(xv / Lq);
                    eC = Math.Max(eC, Math.Abs(Eval1DQuad(cx, cw, xv, lnL) - ex));
                    eG = Math.Max(eG, Math.Abs(Eval1DQuad(gx, gw, xv, lnL) - ex));
                }
                if (nGL == 256) { gl256Err = eG; cc257Err = eC; }
                Console.WriteLine("      N_GL={0,3} / N_CC={1,3}: CC={2:E2} | GL={3:E2}", nGL, cx.Length, eC, eG);
            }

            // Past-kink 1D test: F(x) - F(x/8), f_pole(z)=1/(1+4z^2), & non-even f_real(z)=1/(1.15-z)
            double L8 = 8.0, lnL8 = Math.Log(L8);
            double[] x8s = new double[] { 1.0, 2.0, 4.0 };
            Func<double, double> fPole = z => 1.0 / (1.0 + 4.0 * z * z);
            double exPole = Math.Atan(2.0);
            Func<double, double> fReal = z => 1.0 / (1.15 - z);
            double exReal = Math.Log(2.15 / 0.15);
            Console.WriteLine("\n    Past-kink 1D CC vs GKP vs GL on F8, f_pole=1/(1+4z^2), & non-even f_real=1/(1.15-z):");
            double ccF8_33 = 1.0, gkpF8_31 = 1.0;
            double ccPole33 = 1.0, gkpPole31 = 1.0, glPole32 = 1.0;
            double ccReal33 = 1.0, gkpReal31 = 1.0, glReal32 = 1.0;
            for (int r = 2; r <= 4; r++)
            {
                int nGL = 1 << (r + 1); // 8, 16, 32
                double[] cx, cw, gx, gw;
                ClenshawCurtisRule(r + 1, out cx, out cw); // 9, 17, 33
                GaussLegendreRule(nGL, out gx, out gw);
                double eC8 = 0.0, eK8 = 0.0, eG8 = 0.0;
                foreach (double xv in x8s)
                {
                    double ex = F_Gauss(xv) - F_Gauss(xv / L8);
                    eC8 = Math.Max(eC8, Math.Abs(Eval1DQuad(cx, cw, xv, lnL8) - ex));
                    eK8 = Math.Max(eK8, Math.Abs(Eval1DQuad(px[r], pw[r], xv, lnL8) - ex));
                    eG8 = Math.Max(eG8, Math.Abs(Eval1DQuad(gx, gw, xv, lnL8) - ex));
                }
                double eCp = Math.Abs(Eval1DFunc(cx, cw, fPole) - exPole);
                double eKp = Math.Abs(Eval1DFunc(px[r], pw[r], fPole) - exPole);
                double eGp = Math.Abs(Eval1DFunc(gx, gw, fPole) - exPole);
                double eCr = Math.Abs(Eval1DFunc(cx, cw, fReal) - exReal);
                double eKr = Math.Abs(Eval1DFunc(px[r], pw[r], fReal) - exReal);
                double eGr = Math.Abs(Eval1DFunc(gx, gw, fReal) - exReal);
                if (r == 4)
                {
                    ccF8_33 = eC8; gkpF8_31 = eK8;
                    ccPole33 = eCp; gkpPole31 = eKp; glPole32 = eGp;
                    ccReal33 = eCr; gkpReal31 = eKr; glReal32 = eGr;
                }
                Console.WriteLine("      r={0} (CC={1,2}, GKP={2,2}, GL={3,2}): F8 [{4:E2}|{5:E2}|{6:E2}] pole [{7:E2}|{8:E2}|{9:E2}] real [{10:E2}|{11:E2}|{12:E2}]",
                    r, cx.Length, px[r].Length, nGL, eC8, eK8, eG8, eCp, eKp, eGp, eCr, eKr, eGr);
            }

            // [3A-ii] Live 3D Smolyak Showdowns
            // (a) Falsified non-nested GL-Comb vs Nested CC on L=1024, x=(1,17,257)
            double L3 = 1024.0, lnL3 = Math.Log(L3);
            double[] x3 = new double[] { 1.0, 17.0, 257.0 };
            double ex3 = 1.0;
            for (int i = 0; i < 3; i++) ex3 *= (F_Gauss(x3[i]) - F_Gauss(x3[i] / L3));
            double[][] qCC = new double[8][], qGL = new double[8][];
            for (int r = 0; r <= 7; r++)
            {
                double[] a, b;
                ClenshawCurtisRule(r, out a, out b);
                qCC[r] = new double[3]; for (int i = 0; i < 3; i++) qCC[r][i] = Eval1DQuad(a, b, x3[i], lnL3);
                GaussLegendreRule(1 << r, out a, out b);
                qGL[r] = new double[3]; for (int i = 0; i < 3; i++) qGL[r][i] = Eval1DQuad(a, b, x3[i], lnL3);
            }
            Console.WriteLine("\n  [3A-ii-a] Falsified Non-Nested GL-Comb vs Nested CC (3D L=1024, x=(1,17,257)):");
            bool glUbValid = true;
            foreach (int Tcc in new int[] { 64, 96, 128, 160 })
            {
                Func<int, int, int, int, int> mobius = (r0, r1, r2, sc) => {
                    int c = 0;
                    for (int e0 = 0; e0 <= 1; e0++)
                        for (int e1 = 0; e1 <= 1; e1++)
                            for (int e2 = 0; e2 <= 1; e2++)
                                if (sc * ((1 << (r0 + e0)) + (1 << (r1 + e1)) + (1 << (r2 + e2))) <= Tcc)
                                    c += (((e0 + e1 + e2) & 1) == 0) ? 1 : -1;
                    return c;
                };
                double vCC = 0.0, vGL = 0.0; long nCC = 0, nGLTrue = 0, nGLBound = 0;
                for (int r0 = 0; r0 <= 7; r0++)
                    for (int r1 = 0; r1 <= 7; r1++)
                        for (int r2 = 0; r2 <= 7; r2++)
                        {
                            int s1 = (1 << r0) + (1 << r1) + (1 << r2);
                            if (s1 <= Tcc)
                            {
                                int c = mobius(r0, r1, r2, 1);
                                if (c != 0) vCC += c * qCC[r0][0] * qCC[r1][1] * qCC[r2][2];
                                nCC += (long)(CcDeltaNodes(r0) * CcDeltaNodes(r1) * CcDeltaNodes(r2));
                            }
                            int s2 = 2 * s1;
                            if (s2 <= Tcc)
                            {
                                int c = mobius(r0, r1, r2, 2);
                                long gn = (long)(1 << r0) * (1 << r1) * (1 << r2);
                                if (c != 0) { vGL += c * qGL[r0][0] * qGL[r1][1] * qGL[r2][2]; nGLTrue += gn; }
                                if (s2 > Tcc / 2) nGLBound += gn;
                            }
                        }
                if (nGLTrue > nGLBound) glUbValid = false;
                Console.WriteLine("    T_CC={0,3}: CC err={1:E2}, nodes={2,5} | GL-Comb err={3:E2}, trueNodes={4,5}, dpUB={5,5}",
                    Tcc, Math.Abs(vCC - ex3), nCC, Math.Abs(vGL - ex3), nGLTrue, nGLBound);
            }

            // (b) Live 3D Nested GKP vs Nested CC on prod_{i=1}^3 f_pole(z_i) (past Trefethen's kink!)
            double exPole3 = exPole * exPole * exPole;
            double[] qPoleCC = new double[6];
            for (int r = 0; r <= 5; r++)
            {
                double[] a, b; ClenshawCurtisRule(r, out a, out b);
                qPoleCC[r] = Eval1DFunc(a, b, fPole);
            }
            double[] qPoleGkp = new double[5];
            for (int r = 0; r <= 4; r++) qPoleGkp[r] = Eval1DFunc(px[r], pw[r], fPole);
            int[] costCC = new int[] { 1, 2, 4, 8, 16, 32 };
            int[] costGkp = new int[] { 2, 5, 11, 23, 47 };
            Console.WriteLine("\n  [3A-ii-b] Live 3D Nested GKP vs Nested CC on prod f_pole(z_i):");
            double gkp3dErr24 = 1.0, gkp3dErr36 = 1.0, gkp3dErr48 = 1.0; long gkp3dNodes48 = 0, cc3dNodes48 = 0;
            foreach (int T in new int[] { 24, 36, 48 })
            {
                Func<int[], int, int, int, int> mobArr = (costs, r0, r1, r2) => {
                    int c = 0;
                    for (int e0 = 0; e0 <= 1; e0++)
                        for (int e1 = 0; e1 <= 1; e1++)
                            for (int e2 = 0; e2 <= 1; e2++)
                            {
                                int i0 = r0 + e0, i1 = r1 + e1, i2 = r2 + e2;
                                if (i0 < costs.Length && i1 < costs.Length && i2 < costs.Length &&
                                    costs[i0] + costs[i1] + costs[i2] <= T)
                                    c += (((e0 + e1 + e2) & 1) == 0) ? 1 : -1;
                            }
                    return c;
                };
                double vCC = 0.0, vK = 0.0; long nCC = 0, nK = 0;
                for (int r0 = 0; r0 < costCC.Length; r0++)
                    for (int r1 = 0; r1 < costCC.Length; r1++)
                        for (int r2 = 0; r2 < costCC.Length; r2++)
                            if (costCC[r0] + costCC[r1] + costCC[r2] <= T)
                            {
                                int c = mobArr(costCC, r0, r1, r2);
                                if (c != 0) vCC += c * qPoleCC[r0] * qPoleCC[r1] * qPoleCC[r2];
                                nCC += (long)(CcDeltaNodes(r0) * CcDeltaNodes(r1) * CcDeltaNodes(r2));
                            }
                for (int r0 = 0; r0 < costGkp.Length; r0++)
                    for (int r1 = 0; r1 < costGkp.Length; r1++)
                        for (int r2 = 0; r2 < costGkp.Length; r2++)
                            if (costGkp[r0] + costGkp[r1] + costGkp[r2] <= T)
                            {
                                int c = mobArr(costGkp, r0, r1, r2);
                                if (c != 0) vK += c * qPoleGkp[r0] * qPoleGkp[r1] * qPoleGkp[r2];
                                long d0 = r0 == 0 ? 1L : (1L << r0), d1 = r1 == 0 ? 1L : (1L << r1), d2 = r2 == 0 ? 1L : (1L << r2);
                                nK += d0 * d1 * d2;
                            }
                double eCC = Math.Abs(vCC - exPole3), eK = Math.Abs(vK - exPole3);
                if (T == 24) gkp3dErr24 = eK;
                if (T == 36) gkp3dErr36 = eK;
                if (T == 48) { gkp3dErr48 = eK; gkp3dNodes48 = nK; cc3dNodes48 = nCC; }
                Console.WriteLine("    T={0,2}: CC err={1:E2}, nodes={2,4} | GKP err={3:E2}, nodes={4,4} ({5:F2}x fewer nodes)",
                    T, eCC, nCC, eK, nK, (double)nCC / Math.Max(1, nK));
            }
            Console.WriteLine("    (Honest Trefethen note: at N<=33 even f_pole, CC rides ~rho^(-1.6N) pre-kink rate (~1.46x GKP equal-error win),");
            Console.WriteLine("     while at Lambda_0=256 bits (N >> N_kink), proven Lebesgue-2.0 Bernstein rates give 1.5x GKP vs 1.0x CC!)");

            // [3A-iii] Exact d-D Non-Asymptotic DP at n=256, Lambda_0=256 (conservative GKP-511 Hybrid adopted!)
            Console.WriteLine("\n  [3A-iii] Exact Non-Asymptotic d-D DP at n=256 (Lambda_0=256, P14+P12 envelope):");
            Console.WriteLine("     d | P14+P12 CC | GL-Comb UB | GKP-511 Hybrid | GKP Unbdd | Adopted vs CC");
            Console.WriteLine("   ----+------------+------------+----------------+-----------+--------------");
            const double n256 = 256.0, lam0 = 256.0;
            for (int d = 4; d <= 24; d++)
            {
                double logY = n256 / d;
                double lnLP14 = (logY + 0.5 * Log2(n256)) * Math.Log(2.0);
                double lnLP12 = Math.Max(0.5, lnLP14 - Math.Log(1.9322));
                double a12 = 0.95 * Math.PI / (2.0 * lnLP12);
                double lnRho12 = Math.Log(a12 + Math.Sqrt(1.0 + a12 * a12));
                int t12 = (int)Math.Ceiling((lam0 + 6.0 * d + 24.0) * Math.Log(2.0) / lnRho12);

                double dCc = ExactCcSmolyakLog2(d, t12);
                double dGl = ExactGlCombSmolyakLog2(d, t12);
                double dGkpHyb = ExactGkp511HybridLog2(d, t12);
                double dGkp = ExactGkpSmolyakLog2(d, t12);
                double adopt = Math.Min(dCc, dGkpHyb);
                string bn = (dGkpHyb < dCc) ? "GKP-511" : "CC";
                res.BestDpWbits[d] = adopt; res.BestDpName[d] = bn;
                if (d == 8) { res.Dp8Cc = dCc; res.Dp8Best = adopt; }
                if (d == 6 || d == 8 || d == 9 || d == 10 || d == 12 || d == 14)
                    Console.WriteLine("    {0,2} |   {1,6:F1}b  |   {2,6:F1}b  |     {3,6:F1}b    |  {4,6:F1}b  | -{5:F1}b ({6})",
                        d, dCc, dGl, dGkpHyb, dGkp, dCc - adopt, bn);
            }

            res.Ok = (patOk && gl256Err < 1e-13 && cc257Err < 1e-13 && glUbValid &&
                      gkpF8_31 < ccF8_33 && gkpPole31 < ccPole33 && glPole32 < 0.05 * gkpPole31 &&
                      gkpReal31 < ccReal33 && glReal32 < gkpReal31 &&
                      gkp3dErr48 < gkp3dErr36 && gkp3dErr36 < gkp3dErr24 && gkp3dNodes48 < cc3dNodes48 &&
                      res.Dp8Best < 75.7 - 3.0);
            Check(res.Ok, string.Format("3A Trefethen kink & GKP-511 Hybrid verified: Pat err={0:E1}, ||Q||_1=2.0, GKP<CC on F8/pole/real, 3D mono ({1:E1}<{2:E1}<{3:E1}), d=8 DP {4:F1}b -> {5:F1}b (-{6:F1}b)",
                maxPatErr, gkp3dErr48, gkp3dErr36, gkp3dErr24, res.Dp8Cc, res.Dp8Best, res.Dp8Cc - res.Dp8Best));
            return res;
        }

        // =====================================================================
        // PART 4: RTX 4060 Ti Shared-h0 Batched Theorem D & Final Exp41 Scoreboard
        // =====================================================================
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
            uint pairs = (uint)(n >> 1);
            uint blocksFw = (pairs + 255u) / 256u;
            for (int h = 1; h < n; h <<= 1)
            {
                uint hu = (uint)h;
                GCHandle h1 = GCHandle.Alloc(dPtr, GCHandleType.Pinned);
                GCHandle h2 = GCHandle.Alloc(hu, GCHandleType.Pinned);
                GCHandle h3 = GCHandle.Alloc(pairs, GCHandleType.Pinned);
                GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
                try
                {
                    IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject() };
                    CheckCuda(CuLaunchKernel(fnFwht, blocksFw, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "fwht");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); }
            }
        }

        static void LaunchMul(IntPtr fnMul, ulong dA, ulong dB, ulong dOut, ulong modP, ulong invN, int n)
        {
            uint nu = (uint)n;
            uint blocksMl = (nu + 255u) / 256u;
            GCHandle h1 = GCHandle.Alloc(dA, GCHandleType.Pinned);
            GCHandle h2 = GCHandle.Alloc(dB, GCHandleType.Pinned);
            GCHandle h3 = GCHandle.Alloc(dOut, GCHandleType.Pinned);
            GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
            GCHandle h5 = GCHandle.Alloc(invN, GCHandleType.Pinned);
            GCHandle h6 = GCHandle.Alloc(nu, GCHandleType.Pinned);
            try
            {
                IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject(), h5.AddrOfPinnedObject(), h6.AddrOfPinnedObject() };
                CheckCuda(CuLaunchKernel(fnMul, blocksMl, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "mul");
            }
            finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); h5.Free(); h6.Free(); }
        }

        static void BenchSharedH0(IntPtr fnFwht, IntPtr fnMul, int sRank, ulong modP, bool checkAll, out int mis, out double medUnb, out double medBat, out double minUnb, out double maxUnb, out double minBat, out double maxBat)
        {
            const int B = 16;
            int n = 1 << sRank;
            ulong bytes = (ulong)n * 8UL;
            ulong invN = (ulong)InvMod(n % (long)modP, (long)modP);
            var rng = new Random(41400 + sRank);
            ulong[] b0 = new ulong[n];
            for (int i = 0; i < n; i++) b0[i] = (ulong)rng.Next(10000);
            ulong[][] aHost = new ulong[B][];
            for (int bi = 0; bi < B; bi++)
            {
                aHost[bi] = new ulong[n];
                for (int i = 0; i < n; i++) aHost[bi][i] = (ulong)rng.Next(10000);
            }

            ulong dB0 = AllocAndUploadU64(b0);
            ulong dBhat = 0; CheckCuda(CuMemAlloc(out dBhat, bytes), "alloc bhat");
            ulong[] dA0 = new ulong[B], dAwork = new ulong[B], dBwork = new ulong[B];
            for (int bi = 0; bi < B; bi++)
            {
                dA0[bi] = AllocAndUploadU64(aHost[bi]);
                CheckCuda(CuMemAlloc(out dAwork[bi], bytes), "alloc aw");
                CheckCuda(CuMemAlloc(out dBwork[bi], bytes), "alloc bw");
            }
            try
            {
                Action resetBufs = () => {
                    CheckCuda(CuMemcpyDtoD(dBhat, dB0, bytes), "rst bhat");
                    for (int bi = 0; bi < B; bi++)
                    {
                        CheckCuda(CuMemcpyDtoD(dAwork[bi], dA0[bi], bytes), "rst a");
                        CheckCuda(CuMemcpyDtoD(dBwork[bi], dB0, bytes), "rst b");
                    }
                    CheckCuda(CuCtxSynchronize(), "rst sync");
                };
                // 2 warm-ups
                for (int w = 0; w < 2; w++)
                {
                    resetBufs();
                    LaunchFwht(fnFwht, dBhat, n, modP);
                    LaunchFwht(fnFwht, dAwork[0], n, modP);
                    LaunchMul(fnMul, dAwork[0], dBhat, dAwork[0], modP, invN, n);
                    LaunchFwht(fnFwht, dAwork[0], n, modP);
                    CheckCuda(CuCtxSynchronize(), "warm sync");
                }
                double[] tUnb = new double[5], tBat = new double[5];
                for (int r = 0; r < 5; r++)
                {
                    resetBufs();
                    Stopwatch swU = Stopwatch.StartNew();
                    for (int bi = 0; bi < B; bi++)
                    {
                        LaunchFwht(fnFwht, dAwork[bi], n, modP);
                        LaunchFwht(fnFwht, dBwork[bi], n, modP);
                        LaunchMul(fnMul, dAwork[bi], dBwork[bi], dAwork[bi], modP, invN, n);
                        LaunchFwht(fnFwht, dAwork[bi], n, modP);
                    }
                    CheckCuda(CuCtxSynchronize(), "unb sync");
                    swU.Stop(); tUnb[r] = swU.Elapsed.TotalMilliseconds;

                    resetBufs();
                    Stopwatch swB = Stopwatch.StartNew();
                    LaunchFwht(fnFwht, dBhat, n, modP);
                    for (int bi = 0; bi < B; bi++)
                    {
                        LaunchFwht(fnFwht, dAwork[bi], n, modP);
                        LaunchMul(fnMul, dAwork[bi], dBhat, dAwork[bi], modP, invN, n);
                        LaunchFwht(fnFwht, dAwork[bi], n, modP);
                    }
                    CheckCuda(CuCtxSynchronize(), "bat sync");
                    swB.Stop(); tBat[r] = swB.Elapsed.TotalMilliseconds;
                }
                // Verify exact CPU/GPU match on batched output (ALL 16 if checkAll, else 0 & 15)
                mis = 0;
                ulong[] bCpu = (ulong[])b0.Clone();
                CpuFwhtModP(bCpu, modP);
                int[] chkIdx = checkAll ? new int[] { 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 } : new int[] { 0, 15 };
                ulong[] gpuOut = new ulong[n];
                foreach (int bi in chkIdx)
                {
                    ulong[] aCpu = (ulong[])aHost[bi].Clone();
                    CpuFwhtModP(aCpu, modP);
                    for (int i = 0; i < n; i++) aCpu[i] = ((aCpu[i] * bCpu[i]) % modP * invN) % modP;
                    CpuFwhtModP(aCpu, modP);
                    DownloadU64(dAwork[bi], gpuOut);
                    for (int i = 0; i < n; i++) if (aCpu[i] != gpuOut[i]) mis++;
                }
                Array.Sort(tUnb); Array.Sort(tBat);
                minUnb = tUnb[0]; medUnb = tUnb[2]; maxUnb = tUnb[4];
                minBat = tBat[0]; medBat = tBat[2]; maxBat = tBat[4];
            }
            finally
            {
                CuMemFree(dB0); CuMemFree(dBhat);
                for (int bi = 0; bi < B; bi++) { CuMemFree(dA0[bi]); CuMemFree(dAwork[bi]); CuMemFree(dBwork[bi]); }
            }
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
            if (n > 100000.0)
            {
                double X = 0.68 * Math.Log(2.0) * n;
                return 2.0 * Log2(X) + Log2(1.5) - Log2(Math.Log(X));
            }
            double target = 0.68 * n, acc = 0.0; long sum3r = 0;
            for (int r = 3; acc < target; r += 2) { if (!IsPrimeLong(r)) continue; acc += Log2(r); sum3r += 3L * r; }
            return Log2(sum3r);
        }

        static string FormatRam(double mb)
        {
            if (mb < 1024.0) return string.Format("{0:F1} MB", mb);
            if (mb < 1048576.0) return string.Format("{0:F1} GB", mb / 1024.0);
            if (mb < 1073741824.0) return string.Format("{0:F1} TB", mb / 1048576.0);
            return string.Format("{0:F1} PB", mb / 1073741824.0);
        }

        struct ScoreRow
        {
            public double Ops, BitOps, RamMB;
            public int D, K, S, J, Peel;
        }

        static ScoreRow EvalCalibrated(
            int n, double ramCapBytes, int kMode, double alphaK,
            bool useStage2Prims, bool useLnuDec, bool restore3Wins,
            bool useJacobiModeA, int disjointBr, double pencilKCutBits, bool usePade, double artinTotalCut,
            double shellRatio, bool applyShellAllLevels, bool useAdaptivePe)
        {
            double log2Cap = Log2(ramCapBytes);
            double wPerD = Log2(n) - 1.7476;
            double pe = useAdaptivePe ? (PeCM068(n) - 0.70) : PeCM068(n);
            double bestBit = double.PositiveInfinity;
            ScoreRow best = new ScoreRow();
            int effLayers = kMode - 1;
            for (int d = 4; d <= 120; d++)
            {
                int sTate = useJacobiModeA ? 2 : 4;
                int s = (useLnuDec ? effLayers * d : 2 * effLayers * d) + sTate;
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
                if (totBits < bestBit)
                {
                    bestBit = totBits;
                    best = new ScoreRow { Ops = stg1 + stg2Ops, BitOps = totBits, RamMB = ramMB, D = d, K = kMode, S = s, J = jEff, Peel = peel };
                }
            }
            return best;
        }

        static ScoreRow EvalBestML(int n, double cap, bool useLnuDec, int disjointBr, double pencilKCutBits, double artinTotalCut, double shellRatio, bool allLvl, bool useAdPe)
        {
            ScoreRow best = new ScoreRow { BitOps = double.PositiveInfinity };
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                ScoreRow r = EvalCalibrated(n, cap, k, aK, true, useLnuDec, true, true, disjointBr, pencilKCutBits, true, artinTotalCut, shellRatio, allLvl, useAdPe);
                if (r.BitOps < best.BitOps) best = r;
            }
            return best;
        }

        struct FpRow
        {
            public double BitOps, C_eff;
            public int G, WinMode;
            public double D, S, AlgLog, WinLog, RestLog;
        }

        static FpRow EvalFirstPrinciples(double n, double ramCapBytes, double pencilRatio, int disjointBr, bool useMinkowski, double wfBonusBits, double artinBaseCut, double padeCut, double shellRatio, bool useExactDpAt256, Dictionary<int, double> dpMap)
        {
            double log2Cap = double.IsPositiveInfinity(ramCapBytes) ? double.PositiveInfinity : Log2(ramCapBytes);
            double pe = PeCM068(n) - 0.70;
            double best = double.PositiveInfinity;
            FpRow bestRow = new FpRow();
            double logN = Log2(n);
            int gMax = Math.Max(6, (int)Math.Ceiling(3.0 * Math.Sqrt(logN)));
            const int colsPerLvl = 2;

            var dCands = new List<double>();
            if (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6)
            {
                foreach (int dKey in dpMap.Keys) if (dKey >= 6 && dKey <= 14) dCands.Add((double)dKey);
                dCands.Sort();
            }
            else if (n <= 65536.0)
            {
                int dHi = Math.Min(1000, Math.Max(80, (int)Math.Ceiling(4.5 * Math.Sqrt(n / logN)) + 40));
                for (int di = 4; di <= dHi; di++) dCands.Add((double)di);
            }
            else
            {
                for (int ci = 10; ci <= 80; ci++) dCands.Add(Math.Max(4.0, Math.Round((ci * 0.05) * Math.Sqrt(n / logN))));
            }

            for (int g = 1; g <= gMax; g++)
            {
                foreach (double d in dCands)
                {
                    double logY = n / d, logM = logY / g;
                    if (logM < 1.5) continue;
                    double logHd = Math.Max(0.0, Log2(d / (18.0 * shellRatio)) + 2.0 * logM);
                    double shellLog = g * (1.0 + logHd);
                    double logCtop = (logM <= 50.0)
                        ? Log2(1.0 + (1.0 + Math.Pow(2.0, 0.5 * logM)) * Math.Pow(2.0, 0.5 * logHd) / Math.Max(1.0, Math.Pow(2.0, logM) - 1.0))
                        : Math.Max(0.0, 0.5 * logHd - 0.5 * logM);
                    double topLog = 1.0 + Log2(d) + 2.0 * logCtop;
                    double nMarks = colsPerLvl * g * d;
                    double logK = Math.Max(2.0, Log2(30.0 / pencilRatio) + Log2(nMarks) + Log2(g) + logHd);
                    double kModeALog = 1.0 + logK;
                    double logW = Math.Max(0.0, Log2(3.0) + Log2(nMarks) + Log2(g) + logHd);
                    // Exact 2D Minkowski P^1 lift replaces n -> n/2 inside B_int = W * (n/2 + logK + 1)!
                    double nLift = useMinkowski ? (0.5 * n) : n;
                    double bIntLog = logW + Log2(nLift + logK + 1.0);
                    double logX = Log2(Math.Log(2.0)) + bIntLog;
                    double auxLog = Math.Max(0.0, 2.0 * logX - 1.0 - Log2(Math.Max(2.0, logX * Math.Log(2.0))) - artinBaseCut - wfBonusBits);
                    double algLog = shellLog + topLog + kModeALog + logW + auxLog - padeCut;
                    double brLog = Math.Max(0.0, nMarks - 1.0 - disjointBr); // evenWin (-1) + disjointBr

                    double winA = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) ? dpMap[(int)Math.Round(d)] : (Log2(d) + d * (logN - 1.7476) + 2.0 * d);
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
                        double jEff = Math.Max(1.0, J - 2.0);
                        double bytesPerCoset = 2.0 * Math.Ceiling(bAcc / 8.0);
                        double log2Ram = sTot + Log2(bytesPerCoset);
                        double peel = 0.0, peelPen = 0.0;
                        if (!double.IsPositiveInfinity(log2Cap) && log2Ram > log2Cap)
                        {
                            peel = Math.Ceiling(log2Ram - log2Cap);
                            if (peel >= sTot - 4.0) continue;
                            peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                        }
                        double sEff = sTot - peel;
                        double stg2Ops = sTot + peelPen + Log2(0.75 * Math.Max(1.0, sEff) * jEff) - 1.0;
                        double stg2Bits = stg2Ops + Log2(Math.Max(1.0, bAcc * 2.0 / (sTot + 2.0)));
                        double tot = algLog + brLog + pe + wCost + stg2Bits;
                        if (tot < best)
                        {
                            best = tot;
                            bestRow = new FpRow { BitOps = tot, C_eff = tot / Math.Sqrt(n * logN), G = g, D = d, S = sTot, WinMode = wm, AlgLog = algLog, WinLog = wCost, RestLog = brLog + pe + stg2Bits };
                        }
                    }
                }
            }
            return bestRow;
        }

        static int FindCrossover(Func<int, double> fn, Func<int, double> rho, int hiMax)
        {
            int lo = 128, hi = hiMax;
            while (hi - lo > 16)
            {
                int mid = ((lo + hi) / 2 / 16) * 16;
                if (fn(mid) <= rho(mid)) hi = mid; else lo = mid;
            }
            return hi;
        }

        static void RunPart4(IntPtr fnFwht, IntPtr fnMul, Part1Result p1, Part2Result p2, Part3Result p3)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4: RTX 4060 Ti SHARED-h0 BATCHED THEOREM D & FINAL EXP 41 AUDITED SCOREBOARD");
            Console.WriteLine("====================================================================================");

            // [4A-i] Shared-h0 Batched Theorem D GPU Benchmark (B = 16)
            const ulong modP = 998244353UL;
            int m18, m20; double u18m, b18m, u18n, u18x, b18n, b18x;
            double u20m, b20m, u20n, u20x, b20n, b20x;
            BenchSharedH0(fnFwht, fnMul, 18, modP, true, out m18, out u18m, out b18m, out u18n, out u18x, out b18n, out b18x);
            BenchSharedH0(fnFwht, fnMul, 20, modP, false, out m20, out u20m, out b20m, out u20n, out u20x, out b20n, out b20x);
            double sp18 = u18m / Math.Max(1e-6, b18m);
            double sp20 = u20m / Math.Max(1e-6, b20m);
            Console.WriteLine("  [4A-i] RTX 4060 Ti Shared-h0 Batched Theorem D (B=16: 33 FWHTs vs 48 FWHTs, 1.455x theoretical):");
            Console.WriteLine("    s=18 (all 4,194,304 entries, mis={0}): Unb min/med/max={1:F2}/{2:F2}/{3:F2} ms | Bat={4:F2}/{5:F2}/{6:F2} ms -> {7:F2}x",
                m18, u18n, u18m, u18x, b18n, b18m, b18x, sp18);
            Console.WriteLine("    s=20 (idx 0 & 15 = 2,097,152 entries, mis={0}): Unb={1:F2}/{2:F2}/{3:F2} ms | Bat={4:F2}/{5:F2}/{6:F2} ms -> {7:F2}x",
                m20, u20n, u20m, u20x, b20n, b20m, b20x, sp20);
            Console.WriteLine("    (Note: NOT double-counted in EvalCalibrated, whose 0.75*s*jEff already budgets <=2 FWHTs/step!)");

            // [4A-ii] Final Audited Dual-Model Scoreboard & Updated Irreducible alpha=2.0 Floors
            const int n256 = 256;
            const double trueShellRatioD9 = 2.400; // audited Exp40 Part 1 (min of (19,9) & (13,9))
            double pe256 = PeCM068(n256) - 0.70;
            double glvRho256 = 0.5 * n256 + Log2(n256) + 5.62;
            double bestFloorA = double.PositiveInfinity, bestFloorB = double.PositiveInfinity;
            int bestDA = 0, bestDB = 0; string brkA = "", brkB = "";
            for (int d = 4; d <= 24; d++)
            {
                int s = d + 2;
                double bAcc = n256 + 2.0 * n256 / d + 2.0 * s + 32.0;
                double lam1Sq = InterpLam1Sq(s);
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                int jEff = Math.Max(1, J - 2);
                double stg2Bits = s + Log2(0.75 * Math.Max(1, s) * jEff) - 1.0 + Log2(Math.Max(1.0, bAcc * 2.0 / (s + 2.0)));
                double alphaTerm = 2.0 * n256 / d - Log2(6.0);
                double boxTerm = d * Log2(4.0625);
                double brTerm = Math.Max(0.0, 2.0 * d - 1.0 - p1.WinDisjointBr);
                double wWu = d * (Log2(n256) - 1.7476);
                double wDp = p3.BestDpWbits[d];
                double flA = alphaTerm + wWu + boxTerm + brTerm + pe256 + stg2Bits;
                double flB = alphaTerm + wDp + boxTerm + brTerm + pe256 + stg2Bits;
                if (flA < bestFloorA) { bestFloorA = flA; bestDA = d; brkA = string.Format("a={0:F1}+w={1:F1}+box={2:F1}+br={3:F1}+pe={4:F1}+S2={5:F1}", alphaTerm, wWu, boxTerm, brTerm, pe256, stg2Bits); }
                if (flB < bestFloorB) { bestFloorB = flB; bestDB = d; brkB = string.Format("a={0:F1}+w={1:F1}+box={2:F1}+br={3:F1}+pe={4:F1}+S2={5:F1} [{6}]", alphaTerm, wDp, boxTerm, brTerm, pe256, stg2Bits, p3.BestDpName[d]); }
            }
            Console.WriteLine("\n  [4A-ii] Updated Counterfactual alpha=2.0 Irreducible Floors at n=256 (0 poly/Pade/Artin, {0} br-{1}):", p1.WinName, p1.WinDisjointBr);
            Console.WriteLine("    GLV Pollard-rho (6-fold, O(1) RAM)  : {0,6:F2}b bit-ops (128.0b group ops)", glvRho256);
            Console.WriteLine("    Floor A (Wu surrogate w_bits, d={0,2}) : {1,6:F2}b (+{2:F2}b above GLV-rho) [{3}]", bestDA, bestFloorA, bestFloorA - glvRho256, brkA);
            Console.WriteLine("    Floor B (Exact DP best,       d={0,2}) : {1,6:F2}b (+{2:F2}b above GLV-rho) [{3}]", bestDB, bestFloorB, bestFloorB - glvRho256, brkB);

            double cap32PiB = 32.0 * Math.Pow(1024.0, 5);
            double cap512MB = 512.0 * 1024.0 * 1024.0;
            double penA1r2 = Log2(166.0 / 98.0);
            double penWin = Log2(p1.WinPencilRatio);
            double artinBase = 2.39;
            double artinPlusMinkWf = artinBase + p2.MinkWfGainSensBits; // honest finite-logK B_int/1.805!
            double padeCut = Log2(6.75);

            Console.WriteLine("\n  [4A-iii] Model I — Wu-Calibrated Surrogate Waterfall at n=256 (trueShellRatioD9=2.400x, NO double-counting):");
            ScoreRow r25   = EvalCalibrated(256, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false);
            ScoreRow e40O  = EvalBestML(256, cap32PiB, true,  1, penA1r2, artinBase, trueShellRatioD9, false, true);
            ScoreRow e41P1 = EvalBestML(256, cap32PiB, true,  p1.WinDisjointBr, penWin, artinBase, trueShellRatioD9, false, true);
            ScoreRow e41O  = EvalBestML(256, cap32PiB, true,  p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
            ScoreRow e41O5 = EvalBestML(256, cap512MB, true,  p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
            ScoreRow e41Al = EvalBestML(256, cap32PiB, true,  p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, true,  true);
            ScoreRow e41C  = EvalBestML(256, cap32PiB, false, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
            ScoreRow e41C5 = EvalBestML(256, cap512MB, false, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
            ScoreRow e41Dt = EvalBestML(256, cap32PiB, true,  p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, false);

            Action<string, ScoreRow, double> pr = (lbl, rw, prev) =>
                Console.WriteLine("    {0,-50} | {1,6:F2}b ({2:+0.00;-0.00; 0.00}b) | k={3}, d={4,2}, s={5,2}, RAM={6}",
                    lbl, rw.BitOps, rw.BitOps - prev, rw.K, rw.D, rw.S, FormatRam(rw.RamMB));

            pr("0. Exp25 Baseline (Wu calibrated)", r25, r25.BitOps);
            pr("1. Exp40 Opt (A1-r2, Artin 11#, true d=9 H_min)", e40O, r25.BitOps);
            pr(string.Format("2. + Part 1 Winner {0} (br-{1}, -{2:F2}K)", p1.WinName, p1.WinDisjointBr, penWin), e41P1, e40O.BitOps);
            pr(string.Format("3. + Part 2 Mink+WF Artin (-{0:F2}b sens) Opt 32P", p2.MinkWfGainSensBits), e41O, e41P1.BitOps);
            pr("   + Exp41 Opt (512 MB Desktop!)", e41O5, e41O.BitOps);
            pr("   [Sensitivity] True H_min on ALL (k-1) lvls", e41Al, e41O.BitOps);
            pr("   + Exp41 Cons (32 PiB)", e41C, e41O.BitOps);
            pr("   + Exp41 Cons (512 MB Desktop!)", e41C5, e41C.BitOps);
            pr("   + Exp41 Det 3r Opt (no LV pe)", e41Dt, e41O.BitOps);

            Console.WriteLine("\n  [4A-iv] Model II — Zero-Omitted-Poly First-Principles Full Count (Exact DP at n=256 + L_p[1/2, 2.000] to 2^900):");
            double wfOnlyBonus = Math.Max(0.0, p2.MinkWfGainSensBits - 1.65); // conservative WF bonus on top of exact n->n/2 Minkowski!
            FpRow fp256 = EvalFirstPrinciples(256.0, double.PositiveInfinity, p1.WinPencilRatio, p1.WinDisjointBr, true, wfOnlyBonus, artinBase, padeCut, trueShellRatioD9, true, p3.BestDpWbits);
            Console.WriteLine("    n=256 Exact DP (NO omitted poly, {0}, Mink n/2 + WF+{1:F2}b, {2}):", p1.WinName, wfOnlyBonus, p3.BestDpName[(int)Math.Round(fp256.D)]);
            Console.WriteLine("      Best: {0:F1}b (g={1}, d={2}, s={3}, Win={4:F1}b, Alg={5:F1}b, Br+Pe+S2={6:F1}b)  [vs Exp40: 383.7b]",
                fp256.BitOps, fp256.G, (int)fp256.D, (int)fp256.S, fp256.WinLog, fp256.AlgLog, fp256.RestLog);
            double c900 = 0.0;
            foreach (double nVal in new double[] { 256, 1024, 65536, 1048576, Math.Pow(2.0, 80), Math.Pow(2.0, 128), Math.Pow(2.0, 256), Math.Pow(2.0, 500), Math.Pow(2.0, 900) })
            {
                FpRow fr = EvalFirstPrinciples(nVal, double.PositiveInfinity, p1.WinPencilRatio, p1.WinDisjointBr, true, wfOnlyBonus, artinBase, padeCut, trueShellRatioD9, false, p3.BestDpWbits);
                c900 = fr.C_eff;
                string ns = (nVal <= 1048576.0) ? ((long)nVal).ToString() : string.Format("2^{0}", (int)Math.Round(Log2(nVal)));
                string ts = (fr.BitOps >= 1e6) ? fr.BitOps.ToString("G4") : string.Format("{0:F1}", fr.BitOps);
                Console.WriteLine("      n={0,7}: {1,9}b | c_eff={2:F3} | g={3,2}, {4}", ns, ts, fr.C_eff, fr.G, fr.WinMode == 0 ? "P14 " : "P08*");
            }

            Console.WriteLine("\n  [4A-v] Final Multi-Track Zero-Shortcut Scoreboard (n = 140..4096):");
            Console.WriteLine("     n  | GLV-rho | Wu 4^s  | Exp25   | Exp40O  | Exp41 Opt (k,d,s,RAM)       | Exp41 Cons (32P/512M)");
            Console.WriteLine("   -----+---------+---------+---------+---------+-----------------------------+----------------------");
            foreach (int n in new int[] { 140, 256, 384, 521, 768, 1024, 1536, 2048, 4096 })
            {
                double rho = 0.5 * n + Log2(n) + 5.62;
                double wu4 = double.PositiveInfinity;
                for (int d = 4; d <= 160; d++)
                {
                    double t = 6.5 * n / d - Log2(6.0) + d * (Log2(n) - 1.7476) + PeCM068(n) + d * Log2(4.0625) + 2.0 * d + Log2(18.0) + 2.0 * (2 * d + 4);
                    if (t < wu4) wu4 = t;
                }
                ScoreRow f25 = EvalCalibrated(n, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false);
                ScoreRow f40 = EvalBestML(n, cap32PiB, true, 1, penA1r2, artinBase, trueShellRatioD9, false, true);
                ScoreRow f41 = EvalBestML(n, cap32PiB, true, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
                ScoreRow c41 = EvalBestML(n, cap32PiB, false, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
                ScoreRow c415 = EvalBestML(n, cap512MB, false, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true);
                Console.WriteLine("   {0,4} | {1,6:F1}b | {2,6:F1}b | {3,6:F1}b | {4,6:F1}b | {5,6:F1}b ({6},{7,2},{8,2},{9,8}) | {10,6:F1}b / {11,6:F1}b",
                    n, rho, wu4, f25.BitOps, f40.BitOps, f41.BitOps, f41.K, f41.D, f41.S, FormatRam(f41.RamMB), c41.BitOps, c415.BitOps);
            }
            int x25 = FindCrossover(nn => EvalCalibrated(nn, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x40O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, 1, penA1r2, artinBase, trueShellRatioD9, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x41O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x41C = FindCrossover(nn => EvalBestML(nn, cap32PiB, false, p1.WinDisjointBr, penWin, artinPlusMinkWf, trueShellRatioD9, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            Console.WriteLine("  Crossovers vs GLV-rho: Exp25={0}b | Exp40 Opt={1}b | Exp41 Opt={2}b | Exp41 Cons={3}b", x25, x40O, x41O, x41C);
            Console.WriteLine("  (Fenced Track B Stage-1-oracle-conditional reference, Exp24: Genus-3 90.5/96.4b, Genus-2 101.5/108.9b, Prime g=1 P2 129.4/139.7b)");

            bool ok = (m18 == 0 && m20 == 0 && sp20 > 1.20 &&
                       Math.Abs(r25.BitOps - 319.08) < 0.05 &&
                       e41O.BitOps < 281.00 && e41O5.RamMB <= 512.0 &&
                       fp256.BitOps < 378.0 && bestFloorA > 165.0 && bestFloorB > 180.0 && c900 < 2.8284);
            Check(ok, string.Format("4A GPU shared-h0 ({0:F2}x @ s=20, 0 mis) & Exp41 scoreboard: Opt={1:F2}b, Cons={2:F2}b, FP-DP={3:F1}b, FloorA={4:F2}b, FloorB={5:F2}b, X={6}b, c(2^900)={7:F3}",
                sp20, e41O.BitOps, e41C.BitOps, fp256.BitOps, bestFloorA, bestFloorB, x41O, c900));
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
            byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
            CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");

            IntPtr fnFwht, fnMul;
            CheckCuda(CuModuleGetFunction(out fnFwht, mod, "fwht_stage_modp"), "get fwht_stage_modp");
            CheckCuda(CuModuleGetFunction(out fnMul, mod, "mul_modp"), "get mul_modp");

            try
            {
                Part1Result p1 = RunPart1();
                Part2Result p2 = RunPart2();
                Part3Result p3 = RunPart3();
                RunPart4(fnFwht, fnMul, p1, p2, p3);
            }
            finally
            {
                CuModuleUnload(mod);
                CuCtxDestroy(ctx);
            }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 41 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
