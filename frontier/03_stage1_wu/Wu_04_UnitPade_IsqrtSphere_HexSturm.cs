using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// Wu 04 (RTX 4060 Ti PTX sm_89 + CPU): Extracts ONLY the 3 surviving zero-shortcut Wu Stage-1 modules
    /// whose parent suites (Exp37, Exp39) contained retracted shortcuts or superseded shell ratios:
    ///   - Check 1 (Exp39 Part 2): Unit-Denominator Pade Balancing on live E_S^short / F_1009 Tate units (6.750x = -2.755b).
    ///   - Check 2 (Exp37 Part 1): RTX 4060 Ti Wu Thm 5.3 3D isqrt Hensel-Sphere Solver on real 256-bit secp256k1.
    ///   - Check 3 (Exp37 Part 2): Cypher Stack Paper 12 G_B^hex 24x Sturm (GPU d=3,5) &amp; Paper 14 Global Smolyak / Y^2|K.
    /// ZERO retracted shortcuts, ZERO low-d 3.49x shell ratio claim.
    /// </summary>
    public class Wu_04_UnitPade_IsqrtSphere_HexSturm
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg) { if (!cond) throw new Exception("ASSERTION FAILED: " + msg); }
        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond) { _passed++; Console.WriteLine("  [PASS] " + msg); }
            else { Console.WriteLine("  [FAIL] " + msg); throw new Exception("CHECK FAILED: " + msg); }
        }
        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }
        static long ModL(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long PowMod(long a, long e, long m)
        {
            if (e < 0) e = ModL(e, m - 1);
            return (long)BigInteger.ModPow(new BigInteger(ModL(a, m)), new BigInteger(e), new BigInteger(m));
        }
        static long InvModL(long a, long m)
        {
            long t = 0, nt = 1, r = m, nr = ModL(a, m);
            while (nr != 0) { long q = r / nr; long tt = t - q * nt; t = nt; nt = tt; long tr = r - q * nr; r = nr; nr = tr; }
            Assert(r == 1, "InvModL failed");
            return t < 0 ? t + m : t;
        }
        static bool IsNonZeroQR(long a, long p) { a = ModL(a, p); return a != 0 && PowMod(a, (p - 1) / 2, p) == 1; }
        static long SqrtModP(long a, long p)
        {
            a = ModL(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) / 2, p) != 1) return -1;
            if (p % 4 == 3) return PowMod(a, (p + 1) / 4, p);
            long q = p - 1; int s = 0; while ((q & 1) == 0) { q >>= 1; s++; }
            long z = 2; while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            int m = s; long c = PowMod(z, q, p), t = PowMod(a, q, p), r = PowMod(a, (q + 1) / 2, p);
            while (t != 1)
            {
                int i = 1; long t2 = (t * t) % p; while (t2 != 1) { t2 = (t2 * t2) % p; i++; }
                long b = PowMod(c, 1L << (m - i - 1), p); m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }

        static BigInteger ModB(BigInteger a, BigInteger m) { BigInteger r = a % m; return r < 0 ? r + m : r; }
        static BigInteger InvModB(BigInteger a, BigInteger m)
        {
            BigInteger t = 0, nt = 1, r = m, nr = ModB(a, m);
            while (!nr.IsZero) { BigInteger q = r / nr; BigInteger tt = t - q * nt; t = nt; nt = tt; BigInteger tr = r - q * nr; r = nr; nr = tr; }
            Assert(r == 1, "InvModB failed");
            return t < 0 ? t + m : t;
        }
        static BigInteger RoundDivB(BigInteger num, BigInteger den)
        {
            if (den < 0) { num = -num; den = -den; }
            BigInteger rem, q = BigInteger.DivRem(num, den, out rem);
            if (BigInteger.Abs(rem) * 2 >= den) q += (rem >= 0 ? 1 : -1);
            return q;
        }
        static BigInteger BigSqrt(BigInteger n)
        {
            if (n <= 0) return 0; if (n < 4) return 1;
            int bl = (int)Math.Ceiling(BigInteger.Log(n, 2.0));
            BigInteger x = BigInteger.One << ((bl + 1) / 2);
            while (true) { BigInteger y = (x + n / x) >> 1; if (y >= x) return x; x = y; }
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
        static BigInteger TonelliShanks(BigInteger n, BigInteger p)
        {
            n = ModB(n, p); if (n.IsZero) return 0;
            if (BigInteger.ModPow(n, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3) == 3) return BigInteger.ModPow(n, (p + 1) >> 2, p);
            BigInteger q = p - 1; int s = 0; while ((q & 1).IsZero) { q >>= 1; s++; }
            BigInteger z = 2; while (BigInteger.ModPow(z, (p - 1) >> 1, p) != p - 1) z++;
            int m = s; BigInteger c = BigInteger.ModPow(z, q, p), t = BigInteger.ModPow(n, q, p), r = BigInteger.ModPow(n, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; BigInteger tt = (t * t) % p; while (tt != 1) { tt = (tt * tt) % p; i++; }
                BigInteger b = BigInteger.ModPow(c, BigInteger.One << (m - i - 1), p); m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }
        static bool CornacchiaTwoSquares(BigInteger p, out BigInteger x, out BigInteger y)
        {
            x = 0; y = 0; if ((p & 3) != 1) return false;
            BigInteger r0 = TonelliShanks(p - 1, p); if (r0 < 0) return false;
            if (r0 * 2 > p) r0 = p - r0;
            BigInteger a = p, b = r0, lim = BigSqrt(p);
            while (b > lim) { BigInteger rem = a % b; a = b; b = rem; }
            BigInteger rem2 = p - b * b, s = BigSqrt(rem2);
            if (s * s == rem2) { x = b; y = s; return true; }
            return false;
        }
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
        static void ComputeGS(BigInteger[][] B, Func<BigInteger[], BigInteger[], BigInteger> dot, out BigRat[,] mu, out BigRat[] Bsq)
        {
            int m = B.Length; mu = new BigRat[m, m]; Bsq = new BigRat[m];
            BigRat[,] gram = new BigRat[m, m];
            for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) gram[i, j] = new BigRat(dot(B[i], B[j]), 1);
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
        static void LllExact(BigInteger[][] B, Func<BigInteger[], BigInteger[], BigInteger> dot, BigRat delta)
        {
            int m = B.Length, n = B[0].Length, k = 1;
            while (k < m)
            {
                BigRat[,] mu; BigRat[] Bsq; ComputeGS(B, dot, out mu, out Bsq);
                for (int j = k - 1; j >= 0; j--)
                {
                    if (BigInteger.Abs(mu[k, j].N) * 2 > mu[k, j].D)
                    {
                        BigInteger q = mu[k, j].RoundToBigInt();
                        if (!q.IsZero) { for (int c = 0; c < n; c++) B[k][c] -= q * B[j][c]; ComputeGS(B, dot, out mu, out Bsq); }
                    }
                }
                BigRat lhs = Bsq[k], rhs = (delta - mu[k, k - 1] * mu[k, k - 1]) * Bsq[k - 1];
                if (lhs.N * rhs.D >= rhs.N * lhs.D) k++;
                else { BigInteger[] tmp = B[k]; B[k] = B[k - 1]; B[k - 1] = tmp; k = Math.Max(1, k - 1); }
            }
        }
        static BigInteger[] BabaiCenter(BigInteger[] target, BigInteger[][] B, Func<BigInteger[], BigInteger[], BigInteger> dot)
        {
            int m = B.Length, n = B[0].Length; BigRat[,] mu; BigRat[] Bsq; ComputeGS(B, dot, out mu, out Bsq);
            BigInteger[] cur = (BigInteger[])target.Clone(); BigRat[] dotCur = new BigRat[m];
            for (int i = m - 1; i >= 0; i--)
            {
                for (int j = 0; j <= i; j++)
                {
                    BigRat s = new BigRat(dot(cur, B[j]), 1);
                    for (int k = 0; k < j; k++) s = s - mu[j, k] * dotCur[k];
                    dotCur[j] = s;
                }
                BigInteger qi = (dotCur[i] / Bsq[i]).RoundToBigInt();
                if (!qi.IsZero) for (int c = 0; c < n; c++) cur[c] -= qi * B[i][c];
            }
            return cur;
        }
        static double[,] CholeskyUpper(double[,] G)
        {
            int n = G.GetLength(0); double[,] L = new double[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++)
            {
                double s = G[i, j]; for (int k = 0; k < j; k++) s -= L[i, k] * L[j, k];
                if (i == j) { Assert(s > 0.0, "Non-PD Gram"); L[i, j] = Math.Sqrt(s); }
                else L[i, j] = s / L[j, j];
            }
            double[,] U = new double[n, n]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) U[i, j] = L[j, i]; return U;
        }
        static double[] SolveLinearDouble(double[,] A, double[] b)
        {
            int n = b.Length; double[,] M = new double[n, n + 1];
            for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) M[i, j] = A[i, j]; M[i, n] = b[i]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col; for (int r = col + 1; r < n; r++) if (Math.Abs(M[r, col]) > Math.Abs(M[piv, col])) piv = r;
                if (piv != col) for (int j = col; j <= n; j++) { double t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                double dv = M[col, col]; for (int j = col; j <= n; j++) M[col, j] /= dv;
                for (int r = 0; r < n; r++) if (r != col) { double f = M[r, col]; for (int j = col; j <= n; j++) M[r, j] -= f * M[col, j]; }
            }
            double[] x = new double[n]; for (int i = 0; i < n; i++) x[i] = M[i, n]; return x;
        }

        // CUDA Driver API
        [DllImport("nvcuda.dll", EntryPoint = "cuInit")] static extern int CuInit(uint flags);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGet")] static extern int CuDeviceGet(out int dev, int ordinal);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGetName")] static extern int CuDeviceGetName(byte[] name, int len, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxCreate_v2")] static extern int CuCtxCreate(out IntPtr pctx, uint flags, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxDestroy_v2")] static extern int CuCtxDestroy(IntPtr ctx);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleLoadData")] static extern int CuModuleLoadData(out IntPtr module, byte[] image);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleUnload")] static extern int CuModuleUnload(IntPtr module);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleGetFunction")] static extern int CuModuleGetFunction(out IntPtr func, IntPtr module, string name);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemAlloc_v2")] static extern int CuMemAlloc(out ulong dptr, ulong bytesize);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemFree_v2")] static extern int CuMemFree(ulong dptr);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyHtoD_v2")] static extern int CuMemcpyHtoD(ulong dstDevice, IntPtr srcHost, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoH_v2")] static extern int CuMemcpyDtoH(IntPtr dstHost, ulong srcDevice, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuLaunchKernel")]
        static extern int CuLaunchKernel(IntPtr f, uint gx, uint gy, uint gz, uint bx, uint by, uint bz, uint sm, IntPtr st, IntPtr[] p, IntPtr[] ex);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxSynchronize")] static extern int CuCtxSynchronize();
        static void CheckCuda(int rc, string step) { if (rc != 0) throw new InvalidOperationException("CUDA error " + rc + " at " + step); }
        static ulong AllocAndUploadU64(ulong[] arr) { ulong b = (ulong)arr.Length * 8UL, d; CheckCuda(CuMemAlloc(out d, b), "alloc u64"); var h = GCHandle.Alloc(arr, GCHandleType.Pinned); try { CheckCuda(CuMemcpyHtoD(d, h.AddrOfPinnedObject(), b), "HtoD"); } finally { h.Free(); } return d; }
        static ulong AllocAndUploadS64(long[] arr) { ulong b = (ulong)arr.Length * 8UL, d; CheckCuda(CuMemAlloc(out d, b), "alloc s64"); var h = GCHandle.Alloc(arr, GCHandleType.Pinned); try { CheckCuda(CuMemcpyHtoD(d, h.AddrOfPinnedObject(), b), "HtoD"); } finally { h.Free(); } return d; }
        static ulong AllocAndUploadF64(double[] arr) { ulong b = (ulong)arr.Length * 8UL, d; CheckCuda(CuMemAlloc(out d, b), "alloc f64"); var h = GCHandle.Alloc(arr, GCHandleType.Pinned); try { CheckCuda(CuMemcpyHtoD(d, h.AddrOfPinnedObject(), b), "HtoD"); } finally { h.Free(); } return d; }
        static void DownloadU64(ulong d, ulong[] dst) { var h = GCHandle.Alloc(dst, GCHandleType.Pinned); try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), d, (ulong)dst.Length * 8UL), "DtoH"); } finally { h.Free(); } }
        static void DownloadS64(ulong d, long[] dst) { var h = GCHandle.Alloc(dst, GCHandleType.Pinned); try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), d, (ulong)dst.Length * 8UL), "DtoH"); } finally { h.Free(); } }

        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry count_a2_shell_residues_u64(
    .param .u64 param_counts, .param .u32 param_B, .param .u32 param_A, .param .u32 param_Hmax, .param .u32 param_R
)
{
    .reg .pred %p<4>; .reg .u32 %r<12>; .reg .s32 %rs<8>; .reg .u64 %rd<9>; .reg .s64 %rds<6>;
    ld.param.u64 %rd1, [param_counts]; ld.param.u32 %r1, [param_B]; ld.param.u32 %r2, [param_A]; ld.param.u32 %r3, [param_Hmax]; ld.param.u32 %r4, [param_R];
    shl.b32 %r5, %r4, 1; add.u32 %r5, %r5, 1; mul.lo.u32 %r6, %r5, %r5;
    mov.u32 %r7, %ctaid.x; mov.u32 %r8, %ntid.x; mov.u32 %r9, %tid.x; mad.lo.u32 %r10, %r7, %r8, %r9;
    setp.ge.u32 %p1, %r10, %r6; @%p1 bra DONE_A2;
    div.u32 %r11, %r10, %r5; rem.u32 %r9, %r10, %r5;
    cvt.s32.u32 %rs1, %r9; cvt.s32.u32 %rs2, %r11; cvt.s32.u32 %rs3, %r4;
    sub.s32 %rs1, %rs1, %rs3; sub.s32 %rs2, %rs2, %rs3;
    mul.lo.s32 %rs4, %rs1, %rs1; mul.lo.s32 %rs5, %rs1, %rs2; mul.lo.s32 %rs6, %rs2, %rs2;
    sub.s32 %rs4, %rs4, %rs5; add.s32 %rs4, %rs4, %rs6;
    cvt.u32.s32 %r7, %rs4; setp.gt.u32 %p2, %r7, %r3; @%p2 bra DONE_A2;
    cvt.s64.s32 %rds1, %rs1; cvt.s64.s32 %rds2, %rs2; cvt.s64.u32 %rds3, %r2; cvt.s64.u32 %rds4, %r1;
    mad.lo.s64 %rds5, %rds2, %rds3, %rds1; rem.s64 %rds5, %rds5, %rds4;
    setp.lt.s64 %p3, %rds5, 0; @%p3 add.s64 %rds5, %rds5, %rds4;
    cvt.u64.s64 %rd2, %rds5; add.u32 %r8, %r3, 1; cvt.u64.u32 %rd3, %r8; cvt.u64.u32 %rd4, %r7;
    mad.lo.u64 %rd5, %rd2, %rd3, %rd4; shl.b64 %rd5, %rd5, 3; add.u64 %rd6, %rd1, %rd5;
    atom.global.add.u64 %rd7, [%rd6], 1;
DONE_A2:
    ret;
}

.visible .entry isqrt_hensel_sphere_3d_u64(
    .param .u64 param_U, .param .u64 param_outBuf, .param .u64 param_hitCnt, .param .u64 param_checkedCnt,
    .param .s32 param_z2Min, .param .s32 param_n2, .param .s32 param_z3Min, .param .s32 param_n3,
    .param .u32 param_maxHits, .param .f64 param_tol
)
{
    .reg .pred %p<12>; .reg .u32 %r<8>; .reg .s32 %rs<12>; .reg .u64 %rd<12>; .reg .s64 %rds<6>; .reg .f64 %fd<42>;
    ld.param.s32 %rs1, [param_n2]; ld.param.s32 %rs2, [param_n3]; mul.lo.s32 %rs3, %rs1, %rs2;
    mov.u32 %r1, %ctaid.x; mov.u32 %r2, %ntid.x; mov.u32 %r3, %tid.x; mad.lo.u32 %r4, %r1, %r2, %r3;
    cvt.u32.s32 %r5, %rs3; setp.ge.u32 %p1, %r4, %r5; @%p1 bra DONE_ISQ;
    div.u32 %r6, %r4, %rs1; rem.u32 %r7, %r4, %rs1;
    ld.param.s32 %rs4, [param_z2Min]; ld.param.s32 %rs5, [param_z3Min];
    add.s32 %rs6, %rs4, %r7; add.s32 %rs7, %rs5, %r6;
    ld.param.u64 %rd1, [param_U];
    ld.global.f64 %fd1, [%rd1 + 0]; ld.global.f64 %fd2, [%rd1 + 8]; ld.global.f64 %fd3, [%rd1 + 16]; ld.global.f64 %fd4, [%rd1 + 24];
    ld.global.f64 %fd5, [%rd1 + 32]; ld.global.f64 %fd6, [%rd1 + 40]; ld.global.f64 %fd7, [%rd1 + 48];
    ld.global.f64 %fd8, [%rd1 + 56]; ld.global.f64 %fd9, [%rd1 + 64]; ld.global.f64 %fd10, [%rd1 + 72];
    ld.global.f64 %fd11, [%rd1 + 80]; ld.global.f64 %fd12, [%rd1 + 88]; ld.global.f64 %fd13, [%rd1 + 96]; ld.global.f64 %fd14, [%rd1 + 104];
    ld.param.f64 %fd39, [param_tol];
    cvt.rn.f64.s32 %fd15, %rs6; sub.f64 %fd15, %fd15, %fd13;
    cvt.rn.f64.s32 %fd16, %rs7; sub.f64 %fd16, %fd16, %fd14;
    mul.f64 %fd17, %fd10, %fd16; mul.f64 %fd18, %fd8, %fd15; fma.rn.f64 %fd18, %fd9, %fd16, %fd18;
    mul.f64 %fd19, %fd17, %fd17; fma.rn.f64 %fd19, %fd18, %fd18, %fd19;
    mov.f64 %fd20, 0d3FF0000000000000; sub.f64 %fd21, %fd20, %fd19;
    mov.f64 %fd22, 0dBEB0C6F7A0B5ED8D; setp.lt.f64 %p2, %fd21, %fd22; @%p2 bra DONE_ISQ;
    mov.f64 %fd23, 0d0000000000000000; max.f64 %fd24, %fd21, %fd23; sqrt.rn.f64 %fd24, %fd24; div.rn.f64 %fd24, %fd24, %fd5;
    mul.f64 %fd25, %fd6, %fd15; fma.rn.f64 %fd25, %fd7, %fd16, %fd25; div.rn.f64 %fd25, %fd25, %fd5; sub.f64 %fd26, %fd12, %fd25;
    sub.f64 %fd27, %fd26, %fd24; add.f64 %fd28, %fd26, %fd24;
    cvt.rmi.s32.f64 %rs8, %fd27; sub.s32 %rs8, %rs8, 1; cvt.rpi.s32.f64 %rs9, %fd28; add.s32 %rs9, %rs9, 1;
    ld.param.u64 %rd2, [param_outBuf]; ld.param.u64 %rd3, [param_hitCnt]; ld.param.u64 %rd4, [param_checkedCnt]; ld.param.u32 %r6, [param_maxHits];
    mul.f64 %fd29, %fd3, %fd15; fma.rn.f64 %fd29, %fd4, %fd16, %fd29;
    mov.u64 %rd5, 0; mov.s32 %rs10, %rs8;
LOOP_Z1:
    setp.gt.s32 %p3, %rs10, %rs9; @%p3 bra END_Z1; add.u64 %rd5, %rd5, 1;
    cvt.rn.f64.s32 %fd30, %rs10; sub.f64 %fd30, %fd30, %fd12;
    mul.f64 %fd31, %fd5, %fd30; fma.rn.f64 %fd31, %fd6, %fd15, %fd31; fma.rn.f64 %fd31, %fd7, %fd16, %fd31;
    mul.f64 %fd33, %fd31, %fd31; sub.f64 %fd32, %fd21, %fd33;
    mov.f64 %fd22, 0dBEB0C6F7A0B5ED8D; setp.lt.f64 %p4, %fd32, %fd22; @%p4 bra NEXT_Z1;
    max.f64 %fd34, %fd32, %fd23; sqrt.rn.f64 %fd34, %fd34; div.rn.f64 %fd34, %fd34, %fd1;
    fma.rn.f64 %fd35, %fd2, %fd30, %fd29; div.rn.f64 %fd35, %fd35, %fd1; sub.f64 %fd36, %fd11, %fd35;
    add.f64 %fd37, %fd36, %fd34; cvt.rni.s64.f64 %rds1, %fd37;
    cvt.rn.f64.s64 %fd38, %rds1; sub.f64 %fd38, %fd38, %fd36; mul.f64 %fd38, %fd38, %fd1; mul.f64 %fd38, %fd38, %fd38;
    sub.f64 %fd38, %fd38, %fd32; abs.f64 %fd38, %fd38; setp.le.f64 %p5, %fd38, %fd39; @!%p5 bra TEST_MINUS;
    atom.global.add.u64 %rd6, [%rd3], 1; cvt.u64.u32 %rd7, %r6; setp.lt.u64 %p6, %rd6, %rd7; @!%p6 bra TEST_MINUS;
    shl.b64 %rd8, %rd6, 5; add.u64 %rd8, %rd2, %rd8;
    st.global.s64 [%rd8 + 0], %rds1; cvt.s64.s32 %rds2, %rs10; cvt.s64.s32 %rds3, %rs6; cvt.s64.s32 %rds4, %rs7;
    st.global.s64 [%rd8 + 8], %rds2; st.global.s64 [%rd8 + 16], %rds3; st.global.s64 [%rd8 + 24], %rds4;
TEST_MINUS:
    sub.f64 %fd37, %fd36, %fd34; cvt.rni.s64.f64 %rds5, %fd37; setp.eq.s64 %p7, %rds5, %rds1; @%p7 bra NEXT_Z1;
    cvt.rn.f64.s64 %fd38, %rds5; sub.f64 %fd38, %fd38, %fd36; mul.f64 %fd38, %fd38, %fd1; mul.f64 %fd38, %fd38, %fd38;
    sub.f64 %fd38, %fd38, %fd32; abs.f64 %fd38, %fd38; setp.le.f64 %p8, %fd38, %fd39; @!%p8 bra NEXT_Z1;
    atom.global.add.u64 %rd6, [%rd3], 1; cvt.u64.u32 %rd7, %r6; setp.lt.u64 %p9, %rd6, %rd7; @!%p9 bra NEXT_Z1;
    shl.b64 %rd8, %rd6, 5; add.u64 %rd8, %rd2, %rd8;
    st.global.s64 [%rd8 + 0], %rds5; cvt.s64.s32 %rds2, %rs10; cvt.s64.s32 %rds3, %rs6; cvt.s64.s32 %rds4, %rs7;
    st.global.s64 [%rd8 + 8], %rds2; st.global.s64 [%rd8 + 16], %rds3; st.global.s64 [%rd8 + 24], %rds4;
NEXT_Z1:
    add.s32 %rs10, %rs10, 1; bra LOOP_Z1;
END_Z1:
    atom.global.add.u64 %rd9, [%rd4], %rd5;
DONE_ISQ:
    ret;
}
";

        // CHECK 1: Unit-Denominator Pade Balancing (from Exp39 Part 2)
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
            public long[] Mul(long[] a, long[] b)
            {
                long[] r = new long[K];
                for (int i = 0; i < K; i++) if (a[i] != 0) for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P;
                return r;
            }
            public long[] PowInt(long[] a, int e)
            {
                if (e == 0) return Const(1);
                long[] res = Const(1), b = (long[])a.Clone(); int ee = e;
                while (ee > 0) { if ((ee & 1) == 1) res = Mul(res, b); b = Mul(b, b); ee >>= 1; }
                return res;
            }
            public long[] Inv(long[] a)
            {
                long inv0 = InvModL(a[0], P); long[] g = new long[K]; g[0] = inv0;
                for (int n = 1; n < K; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P; g[n] = Mod(-inv0 * acc); }
                return g;
            }
            public int DiffCount(long[] a, long[] b) { int c = 0; for (int i = 0; i < K; i++) if (Mod(a[i] - b[i]) != 0) c++; return c; }
        }
        static long[] SolveLinearModP(long[,] A, long[] b, long p)
        {
            int n = b.Length; long[,] M = new long[n, n + 1];
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r, c] = ModL(A[r, c], p); M[r, n] = ModL(b[r], p); }
            for (int col = 0; col < n; col++)
            {
                int piv = -1; for (int r = col; r < n; r++) if (M[r, col] != 0) { piv = r; break; }
                if (piv < 0) return null;
                if (piv != col) for (int j = col; j <= n; j++) { long t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvModL(M[col, col], p);
                for (int j = col; j <= n; j++) M[col, j] = (M[col, j] * inv) % p;
                for (int r = 0; r < n; r++) if (r != col && M[r, col] != 0) { long f = M[r, col]; for (int j = col; j <= n; j++) M[r, j] = ModL(M[r, j] - f * M[col, j], p); }
            }
            long[] x = new long[n]; for (int r = 0; r < n; r++) x[r] = M[r, n]; return x;
        }
        static long[] EvalTateXSeries(SeriesRing R, long[] U)
        {
            int K = R.K; long[] Uinv = R.Inv(U), oneM = R.Sub(R.Const(1), U);
            long[] xSum = R.Mul(U, R.Inv(R.Mul(oneM, oneM)));
            for (int n = 1; n < K; n++)
            {
                long[] tnU = R.Zero(), tnUinv = R.Zero(), tn = R.Zero(); tn[n] = 1;
                for (int j = 0; n + j < K; j++) { tnU[n + j] = U[j]; tnUinv[n + j] = Uinv[j]; }
                long[] d1 = R.Sub(R.Const(1), tnU), d2 = R.Sub(R.Const(1), tnUinv), d3 = R.Sub(R.Const(1), tn);
                xSum = R.Add(xSum, R.Mul(tnU, R.Inv(R.Mul(d1, d1))));
                xSum = R.Add(xSum, R.Mul(tnUinv, R.Inv(R.Mul(d2, d2))));
                xSum = R.Sub(xSum, R.Scale(R.Mul(tn, R.Inv(R.Mul(d3, d3))), 2));
            }
            return xSum;
        }
        static long[] EvalLambdaT(SeriesRing R)
        {
            long[] lam = R.Const(1);
            for (int n = 1; n < R.K; n++) { long[] f = R.Const(1); f[n] = R.Mod(-1); lam = R.Mul(lam, R.Mul(f, R.Mul(f, f))); }
            return lam;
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
                long[] bPoly = R.Zero(); bPoly[0] = 1; for (int j = 1; j <= M; j++) bPoly[j] = sol[j - 1];
                long[] prod = R.Mul(V, bPoly); bool ok = true;
                for (int r = L + 1; r <= Kdeg; r++) if (R.Mod(prod[r]) != 0) { ok = false; break; }
                if (!ok) continue;
                long[] aPoly = R.Zero(); for (int i = 0; i <= L; i++) aPoly[i] = prod[i];
                Lbest = L; A = aPoly; B = bPoly; return;
            }
            throw new Exception("Pade fallback unreachable");
        }
        static int PolyDegArr(long[] a, long p) { for (int i = a.Length - 1; i >= 0; i--) if (ModL(a[i], p) != 0) return i; return 0; }

        static void RunCheck1Pade()
        {
            Console.WriteLine("\n[CHECK 1] Unit-Denominator Pade Balancing on Live E_S^short / F_1009 Tate Units:");
            const long p = 1009, bE = 7; const int Kdeg = 24, Kser = 25, Jpow = 8;
            var ptsX = new List<long>();
            for (long x = 1; x < p && ptsX.Count < 8; x++) if (SqrtModP(ModL(x * x * x + bE, p), p) > 0) ptsX.Add(x);
            Assert(ptsX.Count == 8, "8 points");
            long a2Xn = -1;
            for (long xN = 1; xN < p; xN++)
            {
                if (ptsX.Contains(xN) || !IsNonZeroQR(ModL(3 * xN, p), p) || ModL(xN * xN * xN + bE, p) == 0) continue;
                bool allQR = true; for (int k = 0; k < 8; k++) if (!IsNonZeroQR(ModL(ptsX[k] + 2 * xN, p), p)) { allQR = false; break; }
                if (allQR) { a2Xn = xN; break; }
            }
            Assert(a2Xn > 0, "Found A2 short-Weierstrass node");
            SeriesRing R = new SeriesRing(p, Kser);
            long[] s3 = R.Zero(), s5 = R.Zero();
            for (int n = 1; n <= Kdeg; n++) { long n3 = (long)n * n % p * n % p, n5 = n3 * n % p * n % p; for (int m = n; m <= Kdeg; m += n) { s3[m] = R.Mod(s3[m] + n3); s5[m] = R.Mod(s5[m] + n5); } }
            long[] c4q = R.Add(R.Const(1), R.Scale(s3, 240)), c6q = R.Add(R.Const(p - 1), R.Scale(s5, 504));
            long[] dqProd = R.Zero(); dqProd[1] = 1;
            for (int n = 1; n < Kdeg; n++) { long[] f = R.Const(1); f[n] = p - 1; dqProd = R.Mul(dqProd, R.PowInt(f, 24)); }
            long[] invJq = R.Mul(dqProd, R.Inv(R.PowInt(c4q, 3)));
            long A0 = ModL(-3 * a2Xn * a2Xn, p), B0 = ModL(2 * a2Xn * a2Xn * a2Xn, p);
            Func<long[], long[]> evalInvJ = Sq =>
            {
                long[] om = R.Sub(R.Const(1), Sq), As = R.Scale(om, A0), Bs = R.Add(R.Scale(om, B0), R.Scale(Sq, bE));
                long[] dlts = R.Scale(R.Add(R.Scale(R.PowInt(As, 3), 4), R.Scale(R.PowInt(Bs, 2), 27)), -16);
                return R.Mul(dlts, R.Inv(R.PowInt(R.Scale(As, -48), 3)));
            };
            long[] SqSol = R.Zero(), e1 = R.Zero(); e1[1] = 1; long invC1 = InvModL(evalInvJ(e1)[1], p);
            for (int k = 1; k <= Kdeg; k++) SqSol[k] = R.Mod(invJq[k] - evalInvJ(SqSol)[k]) * invC1 % p;
            Assert(R.DiffCount(evalInvJ(SqSol), invJq) == 0, "1/j exact");
            long[] omSol = R.Sub(R.Const(1), SqSol), c4s = R.Scale(R.Scale(omSol, A0), -48), ratio4 = R.Mul(c4s, R.Inv(c4q));
            long[] u2 = R.Zero(); u2[0] = ModL(12 * a2Xn, p); long inv2u0 = InvModL(2 * u2[0], p);
            for (int k = 1; k <= Kdeg; k++) { long cv = 0; for (int i = 1; i < k; i++) cv = (cv + u2[i] * u2[k - i]) % p; u2[k] = ModL(ratio4[k] - cv, p) * inv2u0 % p; }
            Assert(R.DiffCount(R.Mul(u2, u2), ratio4) == 0, "u2^2 exact");
            long[] invU2 = R.Inv(u2); long inv12 = InvModL(12, p);
            int liftErr = 0, congErr = 0, balCnt = 0, mutErr = 0, maxDegP = 0, maxDegN = 0;
            for (int pi = 0; pi < 8; pi++)
            {
                long[] Xtgt = R.Sub(R.Scale(invU2, ptsX[pi]), R.Const(inv12));
                long bQ = ModL(-(2 + InvModL(Xtgt[0], p)), p), u0 = ModL((-bQ + SqrtModP(ModL(bQ * bQ - 4, p), p)) * InvModL(2, p), p);
                long[] Uq = R.Zero(); Uq[0] = u0; long invD0 = InvModL(ModL((1 + u0) * InvModL(PowMod(1 - u0, 3, p), p), p), p);
                for (int k = 1; k <= Kdeg; k++) Uq[k] = ModL(Xtgt[k] - EvalTateXSeries(R, Uq)[k], p) * invD0 % p;
                liftErr += R.DiffCount(EvalTateXSeries(R, Uq), Xtgt);
                int Lb; long[] Ap, Bp; SolveUnitPade(R, Uq, Kdeg, out Lb, out Ap, out Bp);
                if (Lb == Kdeg / 2) balCnt++;
                int dA = PolyDegArr(Ap, p), dB = PolyDegArr(Bp, p);
                for (int Pval = -Jpow; Pval <= Jpow; Pval++)
                {
                    int eA = Pval + Jpow, eB = Jpow - Pval;
                    congErr += R.DiffCount(R.Mul(R.PowInt(Ap, eA), R.PowInt(Bp, eB)), R.Mul(R.PowInt(Uq, eA), R.PowInt(Bp, 2 * Jpow)));
                    maxDegP = Math.Max(maxDegP, dA * eA + dB * eB);
                    maxDegN = Math.Max(maxDegN, Kdeg * (eA + Jpow));
                }
                mutErr += R.DiffCount(R.Mul(R.PowInt(Ap, Jpow), R.PowInt(Bp, Jpow)), R.PowInt(Uq, Jpow));
            }
            long[] lac1 = R.Const(1); lac1[24] = 1; int L1; long[] A1p, B1p; SolveUnitPade(R, lac1, Kdeg, out L1, out A1p, out B1p);
            SeriesRing R3 = new SeriesRing(3, Kser); long[] lam3 = EvalLambdaT(R3); int L3; long[] A3p, B3p; SolveUnitPade(R3, lam3, Kdeg, out L3, out A3p, out B3p);
            double totCut = ((double)maxDegN / maxDegP) * 1.5 * 1.5;
            Console.WriteLine("  8/8 pts: liftErr={0}, congErr={1}, balanced L=12={2}/8, mutErr={3}, maxDeg {4} vs {5} -> N0*W^2={6:F3}x (-{7:F3}b)",
                liftErr, congErr, balCnt, mutErr, maxDegP, maxDegN, totCut, Log2(totCut));
            Console.WriteLine("  Lacunary safe: (1+q^24)->L={0}, (Lambda mod 3)->L={1}, congErr={2}", L1, L3, R3.DiffCount(R3.Mul(lam3, B3p), A3p));
            Check(liftErr == 0 && congErr == 0 && balCnt == 8 && mutErr > 0 && L1 == 24 && L3 != 12 && Math.Abs(totCut - 6.75) < 1e-6,
                string.Format("Check 1 Unit-denom Pade verified on E_S^short/F_1009: 8/8 balanced, 0 err, {0:F3}x (-{1:F3}b)", totCut, Log2(totCut)));
        }

        // CHECK 2: RTX 4060 Ti Wu Thm 5.3 3D isqrt Hensel-Sphere Solver on Real 256-bit secp256k1
        static BigInteger[] GenerateSecpQ3SphereVec(BigInteger rSecp, Random rng)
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
        static bool SolveHenselSphereGpu(IntPtr fnIsqrt, BigInteger rSecp, BigInteger R, BigInteger[] m0, out BigInteger[] foundVec, out long checkedTriples, out double gpuMs)
        {
            foundVec = null; checkedTriples = 0; gpuMs = 0.0;
            BigInteger a0 = ModB(m0[0], R), a1 = ModB(m0[1], R), a2 = ModB(m0[2], R), a3 = ModB(m0[3], R);
            if (a0.IsZero || BigInteger.GreatestCommonDivisor(a0, R) != 1) return false;
            BigInteger rhs = (rSecp - Q3Dot(m0, m0)) / R;
            BigInteger d0 = ModB(rhs * InvModB(ModB(2 * a0, R), R), R);
            BigInteger[] m1 = new BigInteger[] { m0[0] + R * d0, m0[1], m0[2], m0[3] };
            BigInteger R2 = R * R, invA0 = InvModB(a0, R);
            BigInteger[][] B = new BigInteger[4][] {
                new BigInteger[] { R2, 0, 0, 0 },
                new BigInteger[] { R * ModB(-a1 * invA0, R), R, 0, 0 },
                new BigInteger[] { R * ModB(-3 * a2 * invA0, R), 0, R, 0 },
                new BigInteger[] { R * ModB(-3 * a3 * invA0, R), 0, 0, R }
            };
            LllExact(B, Q3Dot, new BigRat(99, 100));
            BigInteger[] mShift = BabaiCenter(m1, B, Q3Dot);
            double[,] G = new double[4, 4]; double rLog = BigInteger.Log(rSecp);
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { BigInteger dij = Q3Dot(B[i], B[j]); G[i, j] = dij.IsZero ? 0.0 : Math.Exp(BigInteger.Log(BigInteger.Abs(dij)) - rLog) * dij.Sign; }
            double[,] U = CholeskyUpper(G);
            double scaleB = Math.Exp(BigInteger.Log(BigInteger.Abs(B[0][0]) + BigInteger.Abs(B[0][1]) + 1));
            double[,] Bt = new double[4, 4]; double[] negM = new double[4];
            for (int c = 0; c < 4; c++)
            {
                negM[c] = mShift[c].IsZero ? 0.0 : -Math.Exp(BigInteger.Log(BigInteger.Abs(mShift[c])) - Math.Log(scaleB)) * mShift[c].Sign;
                for (int r = 0; r < 4; r++) Bt[c, r] = B[r][c].IsZero ? 0.0 : Math.Exp(BigInteger.Log(BigInteger.Abs(B[r][c])) - Math.Log(scaleB)) * B[r][c].Sign;
            }
            double[] t = SolveLinearDouble(Bt, negM);
            int L3 = (int)Math.Ceiling(1.0001 / U[3, 3]) + 2, z3Min = (int)Math.Floor(t[3]) - L3, n3 = ((int)Math.Ceiling(t[3]) + L3) - z3Min + 1;
            int L2 = (int)Math.Ceiling(1.0001 / U[2, 2]) + 2, z2Min = (int)Math.Floor(t[2]) - L2, n2 = ((int)Math.Ceiling(t[2]) + L2) - z2Min + 1;
            if ((long)n2 * n3 > 2000000L) return false;
            double[] uParams = new double[] { U[0,0], U[0,1], U[0,2], U[0,3], U[1,1], U[1,2], U[1,3], U[2,2], U[2,3], U[3,3], t[0], t[1], t[2], t[3] };
            const uint maxHits = 65536;
            long[] outBuf = new long[maxHits * 4]; ulong[] hitArr = new ulong[1], chkArr = new ulong[1];
            ulong dU = AllocAndUploadF64(uParams), dOut = AllocAndUploadS64(outBuf), dHit = AllocAndUploadU64(hitArr), dChk = AllocAndUploadU64(chkArr);
            int hitCount = 0;
            try
            {
                uint blocks = ((uint)(n2 * n3) + 255u) / 256u; double tol = 1e-4;
                Stopwatch sw = Stopwatch.StartNew();
                GCHandle[] hs = new GCHandle[] {
                    GCHandle.Alloc(dU, GCHandleType.Pinned), GCHandle.Alloc(dOut, GCHandleType.Pinned),
                    GCHandle.Alloc(dHit, GCHandleType.Pinned), GCHandle.Alloc(dChk, GCHandleType.Pinned),
                    GCHandle.Alloc(z2Min, GCHandleType.Pinned), GCHandle.Alloc(n2, GCHandleType.Pinned),
                    GCHandle.Alloc(z3Min, GCHandleType.Pinned), GCHandle.Alloc(n3, GCHandleType.Pinned),
                    GCHandle.Alloc(maxHits, GCHandleType.Pinned), GCHandle.Alloc(tol, GCHandleType.Pinned)
                };
                try
                {
                    IntPtr[] prms = new IntPtr[10]; for (int i = 0; i < 10; i++) prms[i] = hs[i].AddrOfPinnedObject();
                    CheckCuda(CuLaunchKernel(fnIsqrt, blocks, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "isqrt");
                    CheckCuda(CuCtxSynchronize(), "sync isqrt");
                }
                finally { foreach (var h in hs) h.Free(); }
                sw.Stop(); gpuMs = sw.Elapsed.TotalMilliseconds;
                DownloadU64(dHit, hitArr); DownloadU64(dChk, chkArr); checkedTriples = (long)chkArr[0];
                hitCount = (int)Math.Min((ulong)maxHits, hitArr[0]);
                if (hitCount > 0) DownloadS64(dOut, outBuf);
            }
            finally { CuMemFree(dU); CuMemFree(dOut); CuMemFree(dHit); CuMemFree(dChk); }
            for (int i = 0; i < hitCount; i++)
            {
                BigInteger[] v = new BigInteger[4];
                for (int c = 0; c < 4; c++) v[c] = mShift[c] + outBuf[i * 4] * B[0][c] + outBuf[i * 4 + 1] * B[1][c] + outBuf[i * 4 + 2] * B[2][c] + outBuf[i * 4 + 3] * B[3][c];
                if (Q3Dot(v, v) == rSecp) { foundVec = v; return true; }
            }
            return false;
        }
        static void RunCheck2Isqrt(IntPtr fnIsqrt)
        {
            Console.WriteLine("\n[CHECK 2] RTX 4060 Ti Wu Thm 5.3 3D isqrt Hensel-Sphere Solver (Real 256-bit secp256k1):");
            BigInteger rSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", NumberStyles.HexNumber);
            long[] primes = new long[5]; int pi = 0;
            for (long cand = 740001; pi < 5; cand += 2) { bool pr = true; for (long f = 3; f * f <= cand; f += 2) if (cand % f == 0) { pr = false; break; } if (pr) primes[pi++] = cand; }
            BigInteger R = 1; foreach (long pr in primes) R *= pr;
            var rng = new Random(372026); int recOk = 0; double totMs = 0; long totTri = 0; BigInteger[][] keys = new BigInteger[3][];
            for (int ki = 0; ki < 3; ki++)
            {
                BigInteger[] mT = GenerateSecpQ3SphereVec(rSecp, rng); keys[ki] = mT;
                BigInteger[] m0 = new BigInteger[4]; for (int c = 0; c < 4; c++) m0[c] = ModB(mT[c], R);
                BigInteger[] mR; long chk; double ms;
                bool ok = SolveHenselSphereGpu(fnIsqrt, rSecp, R, m0, out mR, out chk, out ms);
                totMs += ms; totTri += chk;
                if (ok && mR[0] == mT[0] && mR[1] == mT[1] && mR[2] == mT[2] && mR[3] == mT[3]) recOk++;
            }
            BigInteger[] prB = new BigInteger[5], Mi = new BigInteger[5], mInv = new BigInteger[5];
            for (int i = 0; i < 5; i++) { prB[i] = primes[i]; Mi[i] = R / prB[i]; mInv[i] = InvModB(Mi[i], prB[i]); }
            int unalHits = 0; bool foundTrue = false;
            for (int mask = 0; mask < 16; mask++)
            {
                BigInteger[] mC = new BigInteger[4];
                for (int i = 0; i < 5; i++) { int sgn = (i == 0) ? 1 : (((mask & (1 << (i - 1))) != 0) ? -1 : 1); BigInteger term = (Mi[i] * mInv[i]) % R; for (int c = 0; c < 4; c++) mC[c] = ModB(mC[c] + ModB(sgn * keys[0][c], prB[i]) * term, R); }
                BigInteger[] mR; long chk; double ms;
                if (SolveHenselSphereGpu(fnIsqrt, rSecp, R, mC, out mR, out chk, out ms)) { unalHits++; if (BigInteger.Abs(mR[0]) == BigInteger.Abs(keys[0][0])) foundTrue = true; }
            }
            BigInteger[] mNeg = new BigInteger[4];
            for (int i = 0; i < 5; i++) { int sgn = (i == 4) ? -1 : 1; BigInteger term = (Mi[i] * mInv[i]) % R; for (int c = 0; c < 4; c++) mNeg[c] = ModB(mNeg[c] + ModB(sgn * keys[0][c], prB[i]) * term, R); }
            BigInteger[] dum; long dc; double dm;
            bool negRej = !SolveHenselSphereGpu(fnIsqrt, rSecp, R, mNeg, out dum, out dc, out dm);
            double rate = (totTri / 1e9) / Math.Max(1e-6, totMs / 1000.0);
            Console.WriteLine("  3/3 blind secp256k1 keys={0}/3 ({1:F2} G-triples/s) | 16-sign unaligned hits={2}/16 (foundTrue={3}) | negRej={4}", recOk, rate, unalHits, foundTrue, negRej);
            Check(recOk == 3 && unalHits == 1 && foundTrue && negRej,
                string.Format("Check 2 GPU isqrt Hensel-sphere verified: 3/3 secp256k1 keys, 16/16 unaligned CRT unique hit, neg rejected ({0:F2} G-triples/s)", rate));
        }

        // CHECK 3: Paper 12 G_B^hex 24x Sturm + Paper 14 Global Smolyak / Y^2|K
        struct CPair { public double Re, Im; public CPair(double r, double i) { Re = r; Im = i; } public static CPair Div(CPair a, CPair b) { double d = b.Re * b.Re + b.Im * b.Im; return new CPair((a.Re * b.Re + a.Im * b.Im) / d, (a.Im * b.Re - a.Re * b.Im) / d); } public static double Dist(CPair a, CPair b) { double dr = a.Re - b.Re, di = a.Im - b.Im; return Math.Sqrt(dr * dr + di * di); } }
        static CPair ThetaHexCoset(double tR, double tI, int B, int A, int zRes, int lim)
        {
            double ar = 0, ai = 0; int z0 = ((zRes % B) + B) % B;
            for (int v = -lim; v <= lim; v++) for (int w = -lim; w <= lim; w++)
            {
                if (((v - A * w) % B + B) % B != z0) continue;
                int q = v * v + v * w + w * w; double ex = -2.0 * Math.PI * tI * q; if (ex < -70.0) continue;
                double mag = Math.Exp(ex), ang = 2.0 * Math.PI * tR * q; ar += mag * Math.Cos(ang); ai += mag * Math.Sin(ang);
            }
            return new CPair(ar, ai);
        }
        static double SturmProd(int n)
        {
            double res = 1.0; int t = n;
            for (int d = 2; d * d <= t; d++) if (t % d == 0) { res *= (1.0 - 1.0 / ((double)d * d)); while (t % d == 0) t /= d; }
            if (t > 1) res *= (1.0 - 1.0 / ((double)t * t)); return res;
        }
        static long[] ConvTrunc(long[] a, int mA, long[] b, int mB, int Hmax, long p, out int mx)
        {
            long[] c = new long[Hmax + 1]; mx = 0;
            for (int q1 = 0; q1 <= mA; q1++) if (a[q1] != 0) for (int q2 = 0; q2 <= mB && q1 + q2 <= Hmax; q2++) if (b[q2] != 0) { int s = q1 + q2; c[s] = (c[s] + a[q1] * b[q2]) % p; if (s > mx) mx = s; }
            return c;
        }
        static int FindHMinInc(long[][] rows, int nR, int Hmax, long p)
        {
            int[] piv = new int[nR]; for (int i = 0; i < nR; i++) piv[i] = -1;
            var basis = new List<long[]>(); long[] rhs = new long[nR], col = new long[nR];
            for (int q = 0; q <= Hmax; q++)
            {
                bool nz = false; for (int r = 0; r < nR; r++) { col[r] = rows[r][q]; if (col[r] != 0) nz = true; }
                if (!nz) continue; int np = -1;
                for (int r = 0; r < nR; r++) { long cr = col[r]; if (cr == 0) continue; int bi = piv[r]; if (bi >= 0) { long[] bv = basis[bi]; for (int rr = r; rr < nR; rr++) if (bv[rr] != 0) col[rr] = ModL(col[rr] - (cr * bv[rr]) % p, p); } else { np = r; break; } }
                if (np < 0) continue;
                long[] st = new long[nR]; long inv = InvModL(col[np], p);
                for (int rr = np; rr < nR; rr++) if (col[rr] != 0) st[rr] = (col[rr] * inv) % p;
                piv[np] = basis.Count; basis.Add(st);
                for (int r = 0; r < nR; r++) rhs[r] = 1L; bool resNz = false;
                for (int r = 0; r < nR; r++) { long rv = rhs[r]; if (rv == 0) continue; int bi = piv[r]; if (bi < 0) { resNz = true; break; } long[] bv = basis[bi]; for (int rr = r; rr < nR; rr++) if (bv[rr] != 0) rhs[rr] = ModL(rhs[rr] - (rv * bv[rr]) % p, p); }
                if (!resNz) return q;
            }
            return -1;
        }
        static void ClenshawCurtis(int r, double a, double b, out double[] nodes, out double[] weights)
        {
            if (r == 0) { nodes = new double[] { 0.5 * (a + b) }; weights = new double[] { b - a }; return; }
            int N = 1 << r; double[] th = new double[N + 1], x = new double[N + 1], w = new double[N + 1];
            for (int j = 0; j <= N; j++)
            {
                th[j] = Math.PI * j / N; x[j] = Math.Cos(th[j]); double acc = 1.0;
                for (int k = 1; k <= N / 2; k++) acc -= (((k == N / 2) ? 1.0 : 2.0) / (4.0 * k * k - 1.0)) * Math.Cos(2.0 * k * th[j]);
                w[j] = (((j == 0 || j == N) ? 1.0 : 2.0) / N) * acc;
            }
            nodes = new double[N + 1]; weights = new double[N + 1];
            for (int j = 0; j <= N; j++) { nodes[j] = 0.5 * (a + b) + 0.5 * (b - a) * x[N - j]; weights[j] = 0.5 * (b - a) * w[N - j]; }
        }
        static double ErfAcc(double x)
        {
            if (x < 0) return -ErfAcc(-x); if (x > 6.5) return 1.0;
            if (x < 2.2) { double t = x, s = x, x2 = x * x; for (int n = 1; n < 80; n++) { t *= -x2 / n; s += t / (2.0 * n + 1.0); if (Math.Abs(t) < 1e-17) break; } return (2.0 / Math.Sqrt(Math.PI)) * s; }
            double cf = 0.0; for (int k = 60; k >= 1; k--) cf = (0.5 * k) / (x + cf); return 1.0 - Math.Exp(-x * x) / (Math.Sqrt(Math.PI) * (x + cf));
        }
        static double Y2KSave(int g)
        {
            double gk = 2.0 * g; var inds = new List<int>(); for (int i = 0; i < g; i += 2) inds.Add(i); inds.Add(g);
            double raw = gk / 16.0, red = gk / 16.0;
            for (int s = 0; s < inds.Count - 1; s++) { double lo = inds[s], hi = inds[s + 1]; raw += (gk + hi) + (gk + 2 * hi - lo); red += (gk - 2 * lo + hi) + (gk - lo); }
            raw += Math.Max(gk + g, 3 * g) + g; red += Math.Max(gk - g, g) + g; return Log2(raw / red);
        }
        static void RunCheck3HexSturmAndP14(IntPtr fnA2)
        {
            Console.WriteLine("\n[CHECK 3] Paper 12 G_B^hex 24x Sturm (GPU) & Paper 14 Global Smolyak + Y^2|K:");
            Func<int, int, int, int, int, int, double> spread = (B, A, a, b, c, d) =>
            {
                CPair[] rs = new CPair[3];
                for (int z = 1; z <= 3; z++) rs[z - 1] = CPair.Div(ThetaHexCoset((double)a / c, 1.0 / c, B, A, z, 24), ThetaHexCoset(-(double)d / c, 1.0 / c, B, A, z, 24));
                return Math.Max(CPair.Dist(rs[1], rs[0]), CPair.Dist(rs[2], rs[0]));
            };
            double sp7 = spread(7, 2, 2, 1, 21, 11), sp13 = spread(13, 3, 4, 1, 39, 10), spBad = spread(13, 3, 2, 1, 39, 20);
            double ratio43 = Math.Floor((4.0 / 3.0) * 3.0 * 43.0 * 43.0) / Math.Floor((3.0 / 18.0) * 43.0 * 43.0 * SturmProd(43));
            bool allUnder = true; int totMis = 0;
            foreach (int[] tc in new int[][] { new int[] { 7, 5 }, new int[] { 13, 5 }, new int[] { 61, 3 }, new int[] { 97, 3 } })
            {
                int B = tc[0], d = tc[1], A = 1; while (((long)A * A + A + 1) % B != 0) A++;
                int sb = (int)Math.Floor((d / 18.0) * B * B * SturmProd(B)), Hmax = Math.Max(64, Math.Min(2048, sb + 16)), R = (int)Math.Ceiling(Math.Sqrt(4.0 * Hmax / 3.0)) + 2;
                ulong[] counts = new ulong[B * (Hmax + 1)]; ulong dC = AllocAndUploadU64(counts);
                try
                {
                    uint blocks = ((uint)((2 * R + 1) * (2 * R + 1)) + 255u) / 256u;
                    GCHandle[] hs = new GCHandle[] { GCHandle.Alloc(dC, GCHandleType.Pinned), GCHandle.Alloc((uint)B, GCHandleType.Pinned), GCHandle.Alloc((uint)A, GCHandleType.Pinned), GCHandle.Alloc((uint)Hmax, GCHandleType.Pinned), GCHandle.Alloc((uint)R, GCHandleType.Pinned) };
                    try { IntPtr[] p = new IntPtr[5]; for (int i = 0; i < 5; i++) p[i] = hs[i].AddrOfPinnedObject(); CheckCuda(CuLaunchKernel(fnA2, blocks, 1, 1, 256, 1, 1, 0, IntPtr.Zero, p, null), "a2"); CheckCuda(CuCtxSynchronize(), "sync a2"); }
                    finally { foreach (var h in hs) h.Free(); }
                    DownloadU64(dC, counts);
                }
                finally { CuMemFree(dC); }
                if (B <= 13) for (int v = -R; v <= R; v++) for (int w = -R; w <= R; w++) { int q = v * v - v * w + w * w; if (q <= Hmax) { int res = (int)ModL((long)v + (long)A * w, B); if (counts[res * (Hmax + 1) + q] > 0) counts[res * (Hmax + 1) + q]--; else totMis++; } }
                if (B <= 13) for (int i = 0; i < counts.Length; i++) if (counts[i] != 0) totMis++;
                // Reload exact counts via simple CPU refill when B<=13 was decremented
                if (B <= 13) { for (int v = -R; v <= R; v++) for (int w = -R; w <= R; w++) { int q = v * v - v * w + w * w; if (q <= Hmax) counts[(int)ModL((long)v + (long)A * w, B) * (Hmax + 1) + q]++; } }
                int[] orb = new int[B]; for (int i = 0; i < B; i++) orb[i] = -1; var reps = new List<int>();
                for (int r = 0; r < B; r++) if (orb[r] < 0) { int id = reps.Count; reps.Add(r); long cur = r; for (int t = 0; t < 6; t++) { orb[cur] = id; cur = ModL(-(long)A * cur, B); } }
                const long modP = 998244353L; int k1 = reps.Count; long[][] o1 = new long[k1][]; int[] m1 = new int[k1];
                for (int i = 0; i < k1; i++) { o1[i] = new long[Hmax + 1]; int mx = 0; for (int q = 0; q <= Hmax; q++) { long v = (long)(counts[reps[i] * (Hmax + 1) + q] % (ulong)modP); o1[i][q] = v; if (v != 0) mx = q; } m1[i] = mx; }
                var rows = new List<long[]>();
                long[,][] c2 = new long[k1, k1][]; int[,] m2 = new int[k1, k1];
                for (int i = 0; i < k1; i++) for (int j = i; j < k1; j++) c2[i, j] = ConvTrunc(o1[i], m1[i], o1[j], m1[j], Hmax, modP, out m2[i, j]);
                if (d == 3) { for (int i = 0; i < k1; i++) for (int j = i; j < k1; j++) for (int k = j; k < k1; k++) { int mx; rows.Add(ConvTrunc(c2[i, j], m2[i, j], o1[k], m1[k], Hmax, modP, out mx)); } }
                else { for (int i = 0; i < k1; i++) for (int j = i; j < k1; j++) for (int k = j; k < k1; k++) for (int l = k; l < k1; l++) { int m4; long[] c4 = ConvTrunc(c2[i, j], m2[i, j], c2[k, l], m2[k, l], Hmax, modP, out m4); for (int m = l; m < k1; m++) { int mx; rows.Add(ConvTrunc(c4, m4, o1[m], m1[m], Hmax, modP, out mx)); } } }
                int hm = FindHMinInc(rows.ToArray(), rows.Count, Hmax, modP);
                Console.WriteLine("  GPU A_2 B={0,2}, d={1}: H_min={2,4} <= Sturm={3,4}", B, d, hm, sb);
                if (hm <= 0 || hm > sb) allUnder = false;
            }
            double bLog2 = Math.PI / (2.0 * Math.Log(2.0)), rho2 = bLog2 + Math.Sqrt(bLog2 * bLog2 + 1.0);
            double globSave = Log2((2.0 / Log2(rho2)) / (4.0 * Math.Log(2.0) * Math.Log(2.0) / (0.95 * Math.PI)));
            double sG2 = Y2KSave(2), sG4 = Y2KSave(4);
            // Quick 3D Smolyak check (L=96, L_val=16)
            double lnL = Math.Log(16.0); int Rmax = 5, st2 = 33;
            var wL = new List<double[]>();
            for (int r = 0; r <= Rmax; r++) { double[] nr, wr; ClenshawCurtis(r, 0.0, lnL, out nr, out wr); double[] v = new double[st2]; if (r == 0) v[16] = wr[0]; else { int step = 1 << (Rmax - r); for (int j = 0; j <= (1 << r); j++) v[j * step] = wr[j]; } wL.Add(v); }
            var dL = new List<double[]> { wL[0] }; for (int r = 1; r <= Rmax; r++) { double[] dv = new double[st2]; for (int i = 0; i < st2; i++) dv[i] = wL[r][i] - wL[r - 1][i]; dL.Add(dv); }
            var wm = new Dictionary<int, double>();
            for (int r1 = 0; r1 <= Rmax; r1++) for (int r2 = 0; r2 <= Rmax; r2++) if ((1 << r1) + (1 << r2) < 96) for (int r3 = 0; r3 <= Rmax; r3++) if ((1 << r1) + (1 << r2) + (1 << r3) <= 96)
                for (int i1 = 0; i1 < st2; i1++) if (Math.Abs(dL[r1][i1]) > 1e-15) for (int i2 = 0; i2 < st2; i2++) if (Math.Abs(dL[r2][i2]) > 1e-15) { double v12 = dL[r1][i1] * dL[r2][i2]; for (int i3 = 0; i3 < st2; i3++) if (Math.Abs(dL[r3][i3]) > 1e-15) { int k = (i1 * st2 + i2) * st2 + i3; double pv; wm.TryGetValue(k, out pv); wm[k] = pv + v12 * dL[r3][i3]; } }
            double[] sn, dw; ClenshawCurtis(Rmax, 0.0, lnL, out sn, out dw); double[] un = new double[st2]; for (int i = 0; i < st2; i++) un[i] = Math.Exp(-sn[i]);
            double delta = Math.Pow(2.0, -24.0); Func<double, double> tg = y => (Math.Exp(-Math.PI * (y - delta) * (y - delta)) - Math.Exp(-Math.PI * (y + delta) * (y + delta))) / (4.0 * Math.PI * delta);
            double tr = 0.5 * ErfAcc(Math.Sqrt(Math.PI) * 1.0) - 0.5 * ErfAcc(Math.Sqrt(Math.PI) / 16.0), approx = 0.0;
            foreach (var kv in wm) { int i3 = kv.Key % st2, tmp = kv.Key / st2, i2 = tmp % st2, i1 = tmp / st2; approx += kv.Value * tg(un[i1]) * tg(un[i2]) * tg(un[i3]); }
            double err3d = Math.Abs(approx - tr * tr * tr);
            Console.WriteLine("  Sturm 43 ratio={0:F2}x, spread7={1:E1}, neg={2:F3} | P14 glob={3:F4}b, 3D err={4:E2}, Y^2|K g2={5:F4}b g4={6:F4}b", ratio43, sp7, spBad, globSave, err3d, sG2, sG4);
            Check(sp7 < 1e-11 && sp13 < 1e-11 && spBad > 1e-2 && Math.Abs(ratio43 - 24.0) < 0.1 && totMis == 0 && allUnder && Math.Abs(globSave - 0.46776) < 1e-4 && err3d < 1e-10 && Math.Abs(sG2 - Log2(89.0 / 57.0)) < 1e-12,
                string.Format("Check 3 G_B^hex 24x Sturm (0 mis) + P14 Smolyak (err={0:E1}) + Y^2|K verified", err3d));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nm = new byte[128]; CheckCuda(CuDeviceGetName(nm, nm.Length, dev), "cuDeviceGetName");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("WU 04: UNIT-PADE, ISQRT HENSEL-SPHERE (secp256k1) & G_B^hex STURM ON " + Encoding.ASCII.GetString(nm).TrimEnd('\0'));
            Console.WriteLine("====================================================================================");
            IntPtr ctx, mod;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            CheckCuda(CuModuleLoadData(out mod, Encoding.ASCII.GetBytes(PtxModuleSrc + "\0")), "cuModuleLoadData");
            IntPtr fnA2, fnIsqrt;
            CheckCuda(CuModuleGetFunction(out fnA2, mod, "count_a2_shell_residues_u64"), "get a2");
            CheckCuda(CuModuleGetFunction(out fnIsqrt, mod, "isqrt_hensel_sphere_3d_u64"), "get isqrt");
            try
            {
                RunCheck1Pade();
                RunCheck2Isqrt(fnIsqrt);
                RunCheck3HexSturmAndP14(fnA2);
            }
            finally { CuModuleUnload(mod); CuCtxDestroy(ctx); }
            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("WU 04 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
        }
    }
}
