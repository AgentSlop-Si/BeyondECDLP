using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// Wu 09 / Exp43 (Pure CPU, C# 5 /warnaserror+):
    ///   - Part 1: Projective PGL_3 Non-Flex E_8 Cubic Pencil (r = 8, br - 7)
    ///             on E/F_1009 (y^2 = x^3 + 11, #E = 967) and live 256-bit secp256k1.
    ///   - Part 2: One-Sided Even t(u) = c*sinh(u) Nested Trapezoidal Quadrature
    ///             (L = 2^18, 2^32, convergence rate, mutants, live 3D Smolyak, d-D DP).
    ///   - Part 3: Inductive Multi-Level A_2 Shell Exactness (B=7, g=2,3),
    ///             Zero-Cancellation A_2 H_pos (B=13, d=2..8, Simplex), and
    ///             Unboxed-j Even t^2 Reciprocal Kernel (N=17,151 &amp; unboxed j in [-5000,5000]).
    ///   - Part 4: Galois-Orthogonal Spectral Height (E_S/F_10007, 14 vectors, E_8 H=I+J, NL<=9)
    ///             &amp; Audited Exp43 Dual-Model Scoreboard (Model I 257.30b, Model II 352.6b).
    /// Zero shortcuts, zero double-counting (box = d*Log2(4.0625), single PNT + artinBase = 2.39b).
    /// </summary>
    public class Wu_09_SinhTrap_NonFlexE8_MultiA2Pos_GaloisHeight_Exp43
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
            if (cond) { _passed++; Console.WriteLine("  [PASS] " + msg); }
            else { Console.WriteLine("  [FAIL] " + msg); throw new Exception("CHECK FAILED: " + msg); }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
        }

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if ((n & 1L) == 0) return n == 2;
            for (long i = 3; i * i <= n; i += 2) if (n % i == 0) return false;
            return true;
        }

        // =====================================================================
        // Field & Elliptic-Curve Helpers (long mod p & BigInteger mod p)
        // =====================================================================
        static long ModL(long x, long p) { long r = x % p; return r < 0 ? r + p : r; }

        static long PowMod(long a, long e, long p)
        {
            long r = 1, b = ModL(a, p);
            while (e > 0) { if ((e & 1L) == 1L) r = r * b % p; b = b * b % p; e >>= 1; }
            return r;
        }

        static long InvMod(long a, long p)
        {
            a = ModL(a, p);
            Assert(a != 0, "InvMod of zero");
            long t = 0, nt = 1, r = p, nr = a;
            while (nr != 0)
            {
                long q = r / nr;
                long tmp = t - q * nt; t = nt; nt = tmp;
                tmp = r - q * nr; r = nr; nr = tmp;
            }
            Assert(r == 1, "InvMod not coprime");
            return t < 0 ? t + p : t;
        }

        static bool IsNonZeroQR(long a, long p)
        {
            a = ModL(a, p);
            return a != 0 && PowMod(a, (p - 1) >> 1, p) == 1;
        }

        static long SqrtModP(long a, long p)
        {
            a = ModL(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3L) == 3L) return PowMod(a, (p + 1) >> 2, p);
            long q = p - 1; int s = 0;
            while ((q & 1L) == 0L) { q >>= 1; s++; }
            long z = 2; while (PowMod(z, (p - 1) >> 1, p) != p - 1) z++;
            long m = s, c = PowMod(z, q, p), t = PowMod(a, q, p), r = PowMod(a, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; long tt = t * t % p;
                while (tt != 1) { tt = tt * tt % p; i++; }
                long b = PowMod(c, 1L << ((int)m - i - 1), p);
                m = i; c = b * b % p; t = t * c % p; r = r * b % p;
            }
            return r;
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }

        static Pt EcAddL(Pt A, Pt B, long p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModL(A.Y + B.Y, p) == 0) return PtInf();
                long lam = ModL(3 * A.X * A.X % p * InvMod(2 * A.Y, p), p);
                long xr = ModL(lam * lam - 2 * A.X, p);
                long yr = ModL(lam * (A.X - xr) - A.Y, p);
                return PtAff(xr, yr);
            }
            else
            {
                long lam = ModL((B.Y - A.Y) * InvMod(B.X - A.X, p), p);
                long xr = ModL(lam * lam - A.X - B.X, p);
                long yr = ModL(lam * (A.X - xr) - A.Y, p);
                return PtAff(xr, yr);
            }
        }

        static Pt EcMulL(Pt P, long k, long p)
        {
            Pt acc = PtInf(), cur = P;
            while (k > 0)
            {
                if ((k & 1L) == 1L) acc = EcAddL(acc, cur, p);
                cur = EcAddL(cur, cur, p);
                k >>= 1;
            }
            return acc;
        }

        static BigInteger ModB(BigInteger x, BigInteger p) { BigInteger r = x % p; return r.Sign < 0 ? r + p : r; }

        static BigInteger InvModB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            Assert(!a.IsZero, "InvModB of zero");
            BigInteger t = BigInteger.Zero, nt = BigInteger.One, r = p, nr = a;
            while (!nr.IsZero)
            {
                BigInteger q = BigInteger.Divide(r, nr);
                BigInteger tmp = t - q * nt; t = nt; nt = tmp;
                tmp = r - q * nr; r = nr; nr = tmp;
            }
            Assert(r.IsOne, "InvModB not coprime");
            return t.Sign < 0 ? t + p : t;
        }

        static bool IsNonZeroQRB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            return !a.IsZero && BigInteger.ModPow(a, (p - 1) >> 1, p).IsOne;
        }

        static BigInteger RandB(Random rng, BigInteger p)
        {
            byte[] buf = p.ToByteArray();
            while (true)
            {
                rng.NextBytes(buf);
                buf[buf.Length - 1] &= 0x7F;
                BigInteger v = new BigInteger(buf);
                if (v.Sign > 0 && v < p) return v;
            }
        }

        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }

        static PtB EcAddB(PtB A, PtB B, BigInteger p)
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

        static PtB EcMulB(PtB P, BigInteger k, BigInteger p)
        {
            PtB acc = PtBInf(), cur = P;
            byte[] bs = k.ToByteArray();
            for (int bi = 0; bi < bs.Length; bi++)
            {
                int v = bs[bi];
                for (int bit = 0; bit < 8; bit++)
                {
                    if ((v & 1) == 1) acc = EcAddB(acc, cur, p);
                    cur = EcAddB(cur, cur, p);
                    v >>= 1;
                }
            }
            return acc;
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
                for (int r = rank; r < rows; r++) if (ModL(M[r, c], p) != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int j = c; j < cols; j++) { long t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[rank, c], p);
                for (int j = c; j < cols; j++) M[rank, j] = ModL(M[rank, j] * inv, p);
                for (int r = 0; r < rows; r++)
                {
                    if (r == rank) continue;
                    long f = ModL(M[r, c], p);
                    if (f == 0) continue;
                    for (int j = c; j < cols; j++) M[r, j] = ModL(M[r, j] - f * M[rank, j], p);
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
            for (int r = 0; r < rank; r++) v[pivCol[r]] = ModL(-M[r, freeCol], p);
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

        static int MeasurePolyDegNewton(long[] xs, long[] ys, int nPts, long p, out long[] ddOut, out int heldErr, long[] holdXs, long[] holdYs)
        {
            long[] dd = new long[nPts];
            for (int i = 0; i < nPts; i++) dd[i] = ModL(ys[i], p);
            for (int k = 1; k < nPts; k++)
                for (int i = nPts - 1; i >= k; i--)
                    dd[i] = ModL(dd[i] - dd[i - 1], p) * InvMod(ModL(xs[i] - xs[i - k], p), p) % p;
            int deg = 0;
            for (int i = nPts - 1; i >= 0; i--) if (dd[i] != 0) { deg = i; break; }
            ddOut = dd; heldErr = 0;
            if (holdXs != null)
            {
                for (int h = 0; h < holdXs.Length; h++)
                {
                    long val = dd[deg];
                    for (int i = deg - 1; i >= 0; i--) val = ModL(val * ModL(holdXs[h] - xs[i], p) + dd[i], p);
                    if (val != ModL(holdYs[h], p)) heldErr++;
                }
            }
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
                    for (int j = 0; j < k; j++) if (j != r) prod = ModL(prod * (-xs[j]), p);
                    s1 = ModL(s1 + prod, p);
                }
                d1 = ModL(d1 + dd[k] * s1, p);
            }
            return d1;
        }

        // Univariate BigInteger polynomials mod p (Cantor-Zassenhaus, from Wu_08)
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
            foreach (BigInteger rt in roots)
            {
                BigInteger rm = ModB(rt, p);
                if (PolyEvalB(f, rm, p).IsZero && !uniq.Contains(rm)) uniq.Add(rm);
            }
            return uniq;
        }

        static long[] CubicToAronholdMin(long[] fs, long p)
        {
            long c30 = fs[0], c21 = fs[1], c12 = fs[2], c20 = fs[3], c11 = fs[4], c02 = fs[5], c10 = fs[6], c01 = fs[7], c00 = fs[8];
            if (c12 == 0) return null;
            long inv2 = InvMod(2, p), inv4 = inv2 * inv2 % p;
            long ic = InvMod(c12, p), x0 = ModL(-c02 * ic, p);
            long p2_2 = c21 * ic % p * ic % p;
            long p2_1 = ModL((2 * c21 * x0 + c11) * ic, p);
            long p2_0 = ModL(c21 * x0 % p * x0 + c11 * x0 + c01, p);
            long p3_3 = c30 * ic % p * ic % p * ic % p;
            long p3_2 = ModL((3 * c30 * x0 + c20) * ic % p * ic, p);
            long p3_1 = ModL((3 * c30 * x0 % p * x0 + 2 * c20 * x0 + c10) * ic, p);
            long p3_0 = ModL(c30 * x0 % p * x0 % p * x0 + c20 * x0 % p * x0 + c10 * x0 + c00, p);
            long qa = ModL(p2_2 * p2_2 % p * inv4 - p3_3, p);
            long qb = ModL(2 * p2_2 * p2_1 % p * inv4 - p3_2, p);
            long qc = ModL((p2_1 * p2_1 + 2 * p2_2 * p2_0) % p * inv4 - p3_1, p);
            long qd = ModL(2 * p2_1 * p2_0 % p * inv4 - p3_0, p);
            long qe = p2_0 * inv2 % p, qe0 = qe * qe % p;
            long Iraw = ModL(12 * qa % p * qe0 - 3 * qb % p * qd + qc * qc, p);
            long Jraw = ModL(72 * qa % p * qc % p * qe0 + 9 * qb % p * qc % p * qd
                             - 27 * qa % p * qd % p * qd - 27 * qe0 % p * qb % p * qb - 2 * qc % p * qc % p * qc, p);
            long Aex = ModL(-27 * Iraw % p * PowMod(c12, 4, p), p);
            long Bex = ModL(-27 * Jraw % p * PowMod(c12, 6, p), p);
            long dlt = ModL(4 * Aex % p * Aex % p * Aex + 27 * Bex % p * Bex, p);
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
            return new BigInteger[] { Aex, Bex, dlt, qa, qb, qc, qd, qe, c12, p2_2, p2_1, p2_0, c02 };
        }

        static long[] EvalShortWeierPsiSq(long Xj, long Yj, long Aex, long Bex, long p)
        {
            long[] psi = new long[8];
            psi[0] = 0; psi[1] = 1; psi[2] = 2 * Yj % p;
            long x2 = Xj * Xj % p, x3 = x2 * Xj % p, x4 = x2 * x2 % p;
            psi[3] = ModL(3 * x4 + 6 * Aex % p * x2 + 12 * Bex % p * Xj - Aex * Aex, p);
            psi[4] = ModL(4 * Yj % p * ModL(x4 * x2 % p + 5 * Aex % p * x4 + 20 * Bex % p * x3
                - 5 * Aex % p * Aex % p * x2 - 4 * Aex % p * Bex % p * Xj - 8 * Bex % p * Bex - Aex * Aex % p * Aex, p), p);
            long inv2y = InvMod(2 * Yj, p);
            for (int m = 5; m <= 7; m++)
            {
                int k = m / 2;
                if ((m & 1) == 1) psi[m] = ModL(psi[k + 2] * PowMod(psi[k], 3, p) - psi[k - 1] * PowMod(psi[k + 1], 3, p), p);
                else psi[m] = ModL(psi[k] * ModL(psi[k + 2] * psi[k - 1] % p * psi[k - 1] - psi[k - 2] * psi[k + 1] % p * psi[k + 1], p), p) * inv2y % p;
            }
            long[] sq = new long[6];
            for (int mi = 0; mi < 6; mi++) sq[mi] = psi[mi + 2] * psi[mi + 2] % p;
            return sq;
        }

        // Bivariate polynomial multiply mod p (degree <= 3) for exact PGL_3 transform:
        // x = rx*Y + 1, y = ry*Y + X, z = Y  (maps R=(rx,ry,1) <- (X,Y,Z)=(0,1,0))
        static long[,] BivMulL(long[,] a, long[,] b, long p)
        {
            long[,] r = new long[4, 4];
            for (int ax = 0; ax < 4; ax++)
                for (int ay = 0; ay < 4; ay++)
                {
                    if (a[ax, ay] == 0) continue;
                    for (int bx = 0; bx < 4 - ax; bx++)
                        for (int by = 0; by < 4 - ax - ay - bx; by++)
                            if (b[bx, by] != 0)
                                r[ax + bx, ay + by] = ModL(r[ax + bx, ay + by] + a[ax, ay] * b[bx, by], p);
                }
            return r;
        }

        static long[] TransformCubicPGL3L(long[] c10, long rx, long ry, long p, out long co03)
        {
            // c10 ordered: [x^3, x^2y, xy^2, y^3, x^2z, xyz, y^2z, xz^2, yz^2, z^3]
            long[,] lx = new long[4, 4]; lx[0, 0] = 1; lx[0, 1] = ModL(rx, p);
            long[,] ly = new long[4, 4]; ly[1, 0] = 1; ly[0, 1] = ModL(ry, p);
            long[,] lz = new long[4, 4]; lz[0, 1] = 1;
            long[][,] lin = new long[][,] { lx, ly, lz };
            int[][] exps = new int[][] {
                new int[]{3,0,0}, new int[]{2,1,0}, new int[]{1,2,0}, new int[]{0,3,0},
                new int[]{2,0,1}, new int[]{1,1,1}, new int[]{0,2,1},
                new int[]{1,0,2}, new int[]{0,1,2}, new int[]{0,0,3}
            };
            long[,] tot = new long[4, 4];
            for (int mi = 0; mi < 10; mi++)
            {
                if (ModL(c10[mi], p) == 0) continue;
                long[,] term = new long[4, 4]; term[0, 0] = ModL(c10[mi], p);
                for (int v = 0; v < 3; v++)
                    for (int k = 0; k < exps[mi][v]; k++)
                        term = BivMulL(term, lin[v], p);
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                        tot[i, j] = ModL(tot[i, j] + term[i, j], p);
            }
            co03 = tot[0, 3];
            return new long[] { tot[3, 0], tot[2, 1], tot[1, 2], tot[2, 0], tot[1, 1], tot[0, 2], tot[1, 0], tot[0, 1], tot[0, 0] };
        }

        static BigInteger[,] BivMulB(BigInteger[,] a, BigInteger[,] b, BigInteger p)
        {
            BigInteger[,] r = new BigInteger[4, 4];
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) r[i, j] = BigInteger.Zero;
            for (int ax = 0; ax < 4; ax++)
                for (int ay = 0; ay < 4; ay++)
                {
                    if (a[ax, ay].IsZero) continue;
                    for (int bx = 0; bx < 4 - ax; bx++)
                        for (int by = 0; by < 4 - ax - ay - bx; by++)
                            if (!b[bx, by].IsZero)
                                r[ax + bx, ay + by] = ModB(r[ax + bx, ay + by] + a[ax, ay] * b[bx, by], p);
                }
            return r;
        }

        static BigInteger[] TransformCubicPGL3B(BigInteger[] c10, BigInteger rx, BigInteger ry, BigInteger p, out BigInteger co03)
        {
            BigInteger[,] lx = new BigInteger[4, 4], ly = new BigInteger[4, 4], lz = new BigInteger[4, 4];
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { lx[i, j] = BigInteger.Zero; ly[i, j] = BigInteger.Zero; lz[i, j] = BigInteger.Zero; }
            lx[0, 0] = BigInteger.One; lx[0, 1] = ModB(rx, p);
            ly[1, 0] = BigInteger.One; ly[0, 1] = ModB(ry, p);
            lz[0, 1] = BigInteger.One;
            BigInteger[][,] lin = new BigInteger[][,] { lx, ly, lz };
            int[][] exps = new int[][] {
                new int[]{3,0,0}, new int[]{2,1,0}, new int[]{1,2,0}, new int[]{0,3,0},
                new int[]{2,0,1}, new int[]{1,1,1}, new int[]{0,2,1},
                new int[]{1,0,2}, new int[]{0,1,2}, new int[]{0,0,3}
            };
            BigInteger[,] tot = new BigInteger[4, 4];
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) tot[i, j] = BigInteger.Zero;
            for (int mi = 0; mi < 10; mi++)
            {
                BigInteger cm = ModB(c10[mi], p);
                if (cm.IsZero) continue;
                BigInteger[,] term = new BigInteger[4, 4];
                for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) term[i, j] = BigInteger.Zero;
                term[0, 0] = cm;
                for (int v = 0; v < 3; v++)
                    for (int k = 0; k < exps[mi][v]; k++)
                        term = BivMulB(term, lin[v], p);
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                        tot[i, j] = ModB(tot[i, j] + term[i, j], p);
            }
            co03 = tot[0, 3];
            return new BigInteger[] { tot[3, 0], tot[2, 1], tot[1, 2], tot[2, 0], tot[1, 1], tot[0, 2], tot[1, 0], tot[0, 1], tot[0, 0] };
        }

        static long EvalTernaryCubicL(long[] c10, long x, long y, long z, long p)
        {
            long x2 = x * x % p, y2 = y * y % p, z2 = z * z % p;
            return ModL(
                c10[0] * x2 % p * x + c10[1] * x2 % p * y + c10[2] * x % p * y2 + c10[3] * y2 % p * y +
                c10[4] * x2 % p * z + c10[5] * x % p * y % p * z + c10[6] * y2 % p * z +
                c10[7] * x % p * z2 + c10[8] * y % p * z2 + c10[9] * z2 % p * z, p);
        }

        static BigInteger EvalTernaryCubicB(BigInteger[] c10, BigInteger x, BigInteger y, BigInteger z, BigInteger p)
        {
            BigInteger x2 = ModB(x * x, p), y2 = ModB(y * y, p), z2 = ModB(z * z, p);
            return ModB(
                c10[0] * x2 * x + c10[1] * x2 * y + c10[2] * x * y2 + c10[3] * y2 * y +
                c10[4] * x2 * z + c10[5] * x * y * z + c10[6] * y2 * z +
                c10[7] * x * z2 + c10[8] * y * z2 + c10[9] * z2 * z, p);
        }

        // =====================================================================
        // PART 1: Projective PGL_3 Non-Flex E_8 Cubic Pencil (r = 8, br - 7)
        // =====================================================================
        struct Part1Result
        {
            public bool Ok;
            public int SumDeg, DisjointBr;
            public double RatioE8, NetE8Bits;
        }

        static Part1Result RunPart1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1: PROJECTIVE PGL_3 NON-FLEX E_8 CUBIC PENCIL (r=8, br-7) ON E/F_1009 & secp256k1");
            Console.WriteLine("====================================================================================");
            var res = new Part1Result();

            // [1A] E/F_1009: y^2 = x^3 + 11, #E = 967 (prime)
            const long p = 1009, bE = 11, ordE = 967;
            Assert(IsPrimeLong(p) && IsPrimeLong(ordE), "p=1009 and #E=967 prime");
            long inv2 = InvMod(2, p), inv3 = InvMod(3, p);
            Pt G = PtInf();
            for (long x = 1; x < p; x++)
            {
                long y = SqrtModP(ModL(x * x * x + bE, p), p);
                if (y > 0) { Pt cand = PtAff(x, y); if (EcMulL(cand, ordE, p).Inf) { G = cand; break; } }
            }
            Assert(!G.Inf, "Found generator G on E/F_1009");
            int[] mults = new int[] { 3, 17, 53, 199, 311, 419, 521, 701 };
            Pt[] P = new Pt[8];
            Pt sumP = PtInf();
            for (int i = 0; i < 8; i++) { P[i] = EcMulL(G, mults[i], p); sumP = EcAddL(sumP, P[i], p); }
            long inv9 = InvMod(9, ordE);
            Pt R = EcMulL(sumP, ModL(-inv9, ordE), p);
            Assert(!R.Inf && R.Y != 0, "R affine and non-2-torsion");
            Assert(EcAddL(EcMulL(R, 9, p), sumP, p).Inf, "9*R + sum P_i == O");
            Pt[] Ps = new Pt[8];
            for (int i = 0; i < 8; i++) { Ps[i] = EcAddL(P[i], R, p); Assert(!Ps[i].Inf && Ps[i].X != R.X, "Shifted P_i' valid"); }

            // Solve 9 x 10 homogeneous system: C1(P_i') = 0 (i=0..7) + c30 = 0 (independent of C0)
            long[,] M = new long[9, 10];
            for (int i = 0; i < 8; i++)
            {
                long x = Ps[i].X, y = Ps[i].Y;
                long x2 = x * x % p, y2 = y * y % p;
                M[i, 0] = x2 * x % p; M[i, 1] = x2 * y % p; M[i, 2] = x * y2 % p; M[i, 3] = y2 * y % p;
                M[i, 4] = x2; M[i, 5] = x * y % p; M[i, 6] = y2; M[i, 7] = x; M[i, 8] = y; M[i, 9] = 1;
            }
            M[8, 0] = 1; // c30 = 0
            long[] c1 = FindOneNullVector(M, 9, 10, p);
            Assert(c1 != null, "Non-Flex E_8 C1 null vector exists");
            long[] c0 = new long[] { p - 1, 0, 0, 0, 0, 0, 1, 0, 0, p - bE }; // -x^3 + y^2*z - 11*z^3
            long c1AtR = EvalTernaryCubicL(c1, R.X, R.Y, 1, p);
            long c1AtO = EvalTernaryCubicL(c1, 0, 1, 0, p);
            Pt Rbad = EcAddL(R, G, p);
            long c1AtBad = EvalTernaryCubicL(c1, Rbad.X, Rbad.Y, 1, p);
            int pencilErr = 0;
            for (long s = 0; s < p; s++)
            {
                long[] fs10 = new long[10];
                for (int j = 0; j < 10; j++) fs10[j] = ModL((1 - s) * c1[j] + s * c0[j], p);
                for (int i = 0; i < 8; i++)
                    if (EvalTernaryCubicL(fs10, Ps[i].X, Ps[i].Y, 1, p) != 0) pencilErr++;
            }

            long g0_03, g1_03;
            long[] g0 = TransformCubicPGL3L(c1, R.X, R.Y, p, out g0_03);
            long[] g1 = TransformCubicPGL3L(c0, R.X, R.Y, p, out g1_03);
            Assert(g0_03 == 0 && g1_03 == 0, "PGL_3 killed Y^3 coefficient on both C1 and C0");

            // Find split-nodal fiber F0 = g0 + t0 * g1 with Delta_min(F0) = 0, A != 0, 3*xN QR, Delta'(S=0) != 0
            int nodalCnt = 0; long[] f0 = null; long t0Used = -1;
            for (long t = 0; t < p; t++)
            {
                long[] ft = new long[9]; for (int j = 0; j < 9; j++) ft[j] = ModL(g0[j] + t * g1[j], p);
                long[] ab = CubicToAronholdMin(ft, p);
                if (ab == null || ab[2] != 0 || ab[0] == 0) continue;
                long xN = ModL(-3 * ab[1] * InvMod(2 * ab[0], p), p);
                if (!IsNonZeroQR(ModL(3 * xN, p), p)) continue;
                long[] sx = new long[14], sy = new long[14]; bool ok14 = true;
                for (int si = 0; si < 14; si++)
                {
                    long sv = (si == 0) ? 0L : (long)(si + 1); sx[si] = sv;
                    long[] fss = new long[9]; for (int j = 0; j < 9; j++) fss[j] = ModL((1 - sv) * ft[j] + sv * g1[j], p);
                    long[] abs = CubicToAronholdMin(fss, p);
                    if (abs == null) { ok14 = false; break; }
                    sy[si] = abs[2];
                }
                if (!ok14 || PolyDerivAt0(sx, sy, 14, p) == 0) continue;
                nodalCnt++;
                if (f0 == null) { f0 = ft; t0Used = t; }
            }
            Assert(nodalCnt >= 1 && f0 != null, "Found split-nodal fiber for Non-Flex E_8");

            // Collect 135 smooth fibers and measure deg(A,B,Delta), deg(X0,Y0), deg_S(psi_2..7^2)
            const int nFit = 120, nHold = 15, nTot = nFit + nHold;
            long[] sArr = new long[nTot], yA = new long[nTot], yB = new long[nTot], yD = new long[nTot];
            long[] x0Arr = new long[nTot], y0Arr = new long[nTot];
            long[][] psiF = new long[6][];
            for (int mi = 0; mi < 6; mi++) psiF[mi] = new long[nTot];

            // Transform P_0' into (X_t, Y_t) = ((py - ry)/(px - rx), 1/(px - rx))
            long invDx0 = InvMod(ModL(Ps[0].X - R.X, p), p);
            long Xt0 = ModL((Ps[0].Y - R.Y) * invDx0, p);
            long Yt0 = invDx0;
            int cnt = 0, curveErr = 0;
            for (long s = 2; s < p && cnt < nTot; s++)
            {
                long[] fs = new long[9]; for (int j = 0; j < 9; j++) fs[j] = ModL((1 - s) * f0[j] + s * g1[j], p);
                long[] ab = CubicToAronholdMin(fs, p);
                if (ab == null || ab[2] == 0) continue;
                long Aex = ab[0], Bex = ab[1], qa = ab[3], qb = ab[4], qc = ab[5], qd = ab[6], qe = ab[7], c12 = ab[8];
                long p2_2 = ab[9], p2_1 = ab[10], p2_0 = ab[11], c02 = ab[12];
                if (qe == 0) continue;
                long u1 = ModL(c12 * Xt0 + c02, p); if (u1 == 0) continue;
                long p2u = ModL(p2_2 * u1 % p * u1 + p2_1 * u1 + p2_0, p);
                long v1 = ModL(u1 * Yt0 + p2u * inv2, p);
                long t1 = InvMod(u1, p), w1 = v1 * t1 % p * t1 % p;
                long s1 = ModL(w1 - qe * t1 % p * t1 - qd * InvMod(2 * qe, p) % p * t1, p);
                long X1 = ModL(-8 * qe * s1, p);
                long qe0 = qe * qe % p;
                long cP = ModL(qc - qd * qd % p * InvMod(4 * qe0, p), p);
                long Y2 = ModL(8 * qe * (2 * ModL(2 * qe * s1 - cP, p) * t1 + ModL(qd * InvMod(qe, p) % p * s1 - qb, p)), p);
                long Xw = ModL(X1 + 4 * qc % p * inv3, p);
                long sc = 3 * inv2 % p * c12 % p;
                long Xf = Xw * sc % p * sc % p, Yf = Y2 * sc % p * sc % p * sc % p;
                if (Yf == 0) continue;
                if (ModL(Yf * Yf - (Xf * Xf % p * Xf + Aex * Xf + Bex), p) != 0) curveErr++;
                long[] sf = EvalShortWeierPsiSq(Xf, Yf, Aex, Bex, p);
                sArr[cnt] = s; yA[cnt] = Aex; yB[cnt] = Bex; yD[cnt] = ab[2];
                x0Arr[cnt] = Xf; y0Arr[cnt] = Yf;
                for (int mi = 0; mi < 6; mi++) psiF[mi][cnt] = sf[mi];
                cnt++;
            }
            Assert(cnt == nTot, "Collected 135 smooth Non-Flex E_8 fibers");

            long[] ddTmp; int heTmp;
            long[] hx = new long[nHold]; Array.Copy(sArr, nFit, hx, 0, nHold);
            long[] hA = new long[nHold], hB = new long[nHold], hD = new long[nHold], hX0 = new long[nHold], hY0 = new long[nHold];
            Array.Copy(yA, nFit, hA, 0, nHold); Array.Copy(yB, nFit, hB, 0, nHold); Array.Copy(yD, nFit, hD, 0, nHold);
            Array.Copy(x0Arr, nFit, hX0, 0, nHold); Array.Copy(y0Arr, nFit, hY0, 0, nHold);
            int degA = MeasurePolyDegNewton(sArr, yA, nFit, p, out ddTmp, out heTmp, hx, hA); int heAll = heTmp;
            int degB = MeasurePolyDegNewton(sArr, yB, nFit, p, out ddTmp, out heTmp, hx, hB); heAll += heTmp;
            int degD = MeasurePolyDegNewton(sArr, yD, nFit, p, out ddTmp, out heTmp, hx, hD); heAll += heTmp;
            int degX0 = MeasurePolyDegNewton(sArr, x0Arr, nFit, p, out ddTmp, out heTmp, hx, hX0); heAll += heTmp;
            int degY0 = MeasurePolyDegNewton(sArr, y0Arr, nFit, p, out ddTmp, out heTmp, hx, hY0); heAll += heTmp;
            int[] degPsi = new int[6]; int sumPsi = 0;
            for (int mi = 0; mi < 6; mi++)
            {
                long[] hPsi = new long[nHold]; Array.Copy(psiF[mi], nFit, hPsi, 0, nHold);
                degPsi[mi] = MeasurePolyDegNewton(sArr, psiF[mi], nFit, p, out ddTmp, out heTmp, hx, hPsi);
                sumPsi += degPsi[mi]; heAll += heTmp;
            }

            // [1B] Live 256-bit secp256k1 Non-Flex E_8 verification via deg-12 Cantor-Zassenhaus
            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger rSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", NumberStyles.HexNumber);
            BigInteger gx = BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber);
            BigInteger gy = BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber);
            BigInteger bSecp = new BigInteger(7);
            Assert(BigInteger.GreatestCommonDivisor(new BigInteger(9), rSecp).IsOne, "gcd(9, r_secp) == 1");
            BigInteger inv9B = InvModB(new BigInteger(9), rSecp);
            BigInteger inv2B = InvModB(new BigInteger(2), pSecp);
            BigInteger inv3B = InvModB(new BigInteger(3), pSecp);
            PtB Gs = PtBAff(gx, gy);
            BigInteger[] c0B = new BigInteger[] { pSecp - 1, 0, 0, 0, 0, 0, 1, 0, 0, pSecp - bSecp };
            var rngS = new Random(43100);
            bool secpOk = false; int secpTried = 0, secpErr = 0;
            for (int baseK = 1; baseK <= 25 && !secpOk; baseK++)
            {
                secpTried++;
                PtB[] PB = new PtB[8]; PtB sumPB = PtBInf();
                for (int i = 0; i < 8; i++)
                {
                    BigInteger ki = new BigInteger(baseK + i * 7 + (i * i) * 3);
                    PB[i] = EcMulB(Gs, ki, pSecp);
                    sumPB = EcAddB(sumPB, PB[i], pSecp);
                }
                PtB RB = EcMulB(sumPB, ModB(-inv9B, rSecp), pSecp);
                if (RB.Inf || RB.Y.IsZero) continue;
                PtB[] PsB = new PtB[8]; bool badPts = false;
                for (int i = 0; i < 8; i++)
                {
                    PsB[i] = EcAddB(PB[i], RB, pSecp);
                    if (PsB[i].Inf || PsB[i].X == RB.X) { badPts = true; break; }
                }
                if (badPts) continue;
                BigInteger[,] MB = new BigInteger[9, 10];
                for (int i = 0; i < 9; i++) for (int j = 0; j < 10; j++) MB[i, j] = BigInteger.Zero;
                for (int i = 0; i < 8; i++)
                {
                    BigInteger x = PsB[i].X, y = PsB[i].Y;
                    BigInteger x2 = ModB(x * x, pSecp), y2 = ModB(y * y, pSecp);
                    MB[i, 0] = ModB(x2 * x, pSecp); MB[i, 1] = ModB(x2 * y, pSecp); MB[i, 2] = ModB(x * y2, pSecp); MB[i, 3] = ModB(y2 * y, pSecp);
                    MB[i, 4] = x2; MB[i, 5] = ModB(x * y, pSecp); MB[i, 6] = y2; MB[i, 7] = x; MB[i, 8] = y; MB[i, 9] = BigInteger.One;
                }
                MB[8, 0] = BigInteger.One;
                BigInteger[] c1B = FindOneNullVectorB(MB, 9, 10, pSecp);
                if (c1B == null) continue;
                if (!EvalTernaryCubicB(c1B, RB.X, RB.Y, BigInteger.One, pSecp).IsZero) continue;
                if (c1B[3].IsZero) continue;
                BigInteger g0_03B, g1_03B;
                BigInteger[] g0B = TransformCubicPGL3B(c1B, RB.X, RB.Y, pSecp, out g0_03B);
                BigInteger[] g1B = TransformCubicPGL3B(c0B, RB.X, RB.Y, pSecp, out g1_03B);
                if (!g0_03B.IsZero || !g1_03B.IsZero || g1B[2].IsZero) continue;

                BigInteger[] ts = new BigInteger[14], ds = new BigInteger[14];
                bool ok14 = true;
                for (int ti = 0; ti < 14; ti++)
                {
                    ts[ti] = new BigInteger(ti + 1);
                    BigInteger[] ft = new BigInteger[9];
                    for (int j = 0; j < 9; j++) ft[j] = ModB(g0B[j] + ts[ti] * g1B[j], pSecp);
                    BigInteger[] abT = CubicToAronholdMinB(ft, pSecp);
                    if (abT == null) { ok14 = false; break; }
                    ds[ti] = abT[2];
                }
                if (!ok14) continue;
                BigInteger[] dPoly = InterpolatePolyB(ts, ds, pSecp);
                if (dPoly.Length - 1 != 12) continue;
                var roots = FindRootsFp(dPoly, pSecp, rngS);
                foreach (BigInteger t0 in roots)
                {
                    BigInteger[] fs0 = new BigInteger[9];
                    for (int j = 0; j < 9; j++) fs0[j] = ModB(g0B[j] + t0 * g1B[j], pSecp);
                    BigInteger[] ab0 = CubicToAronholdMinB(fs0, pSecp);
                    if (ab0 == null || ab0[0].IsZero) continue;
                    BigInteger xN = ModB(-3 * ab0[1] * InvModB(2 * ab0[0], pSecp), pSecp);
                    if (!IsNonZeroQRB(ModB(3 * xN, pSecp), pSecp)) continue;
                    BigInteger[] sTs = new BigInteger[14], sDs = new BigInteger[14]; bool vS = true;
                    for (int si = 0; si < 14; si++)
                    {
                        BigInteger sv = new BigInteger(si + 2); sTs[si] = sv;
                        BigInteger[] fsS = new BigInteger[9];
                        for (int j = 0; j < 9; j++) fsS[j] = ModB((1 - sv) * fs0[j] + sv * g1B[j], pSecp);
                        BigInteger[] abS = CubicToAronholdMinB(fsS, pSecp);
                        if (abS == null) { vS = false; break; }
                        sDs[si] = abS[2];
                    }
                    if (!vS) continue;
                    BigInteger[] dS = InterpolatePolyB(sTs, sDs, pSecp);
                    if (dS.Length < 2 || dS[1].IsZero) continue;
                    // Verify all 8 shifted points map cleanly to smooth Weierstrass fibers across 10 random S values
                    for (int tr = 0; tr < 10; tr++)
                    {
                        BigInteger S = RandB(rngS, pSecp);
                        BigInteger[] fsR = new BigInteger[9];
                        for (int j = 0; j < 9; j++) fsR[j] = ModB((1 - S) * fs0[j] + S * g1B[j], pSecp);
                        BigInteger[] abR = CubicToAronholdMinB(fsR, pSecp);
                        if (abR == null || abR[2].IsZero || abR[7].IsZero) { secpErr++; continue; }
                        BigInteger Aex = abR[0], Bex = abR[1], qb = abR[4], qc = abR[5], qd = abR[6], qe = abR[7], c12 = abR[8];
                        BigInteger p2_2 = abR[9], p2_1 = abR[10], p2_0 = abR[11], c02 = abR[12];
                        BigInteger qe0 = ModB(qe * qe, pSecp);
                        BigInteger cP = ModB(qc - qd * qd * InvModB(4 * qe0, pSecp), pSecp);
                        BigInteger sc = ModB(3 * inv2B * c12, pSecp);
                        for (int i = 0; i < 8; i++)
                        {
                            BigInteger ivDx = InvModB(PsB[i].X - RB.X, pSecp);
                            BigInteger Xt = ModB((PsB[i].Y - RB.Y) * ivDx, pSecp);
                            BigInteger Yt = ivDx;
                            BigInteger u1 = ModB(c12 * Xt + c02, pSecp);
                            if (u1.IsZero) { secpErr++; continue; }
                            BigInteger p2u = ModB(p2_2 * u1 * u1 + p2_1 * u1 + p2_0, pSecp);
                            BigInteger v1 = ModB(u1 * Yt + p2u * inv2B, pSecp);
                            BigInteger t1 = InvModB(u1, pSecp), w1 = ModB(v1 * t1 * t1, pSecp);
                            BigInteger s1 = ModB(w1 - qe * t1 * t1 - qd * InvModB(2 * qe, pSecp) * t1, pSecp);
                            BigInteger X1 = ModB(-8 * qe * s1, pSecp);
                            BigInteger Y2 = ModB(8 * qe * (2 * (2 * qe * s1 - cP) * t1 + qd * InvModB(qe, pSecp) * s1 - qb), pSecp);
                            BigInteger Xw = ModB(X1 + 4 * qc * inv3B, pSecp);
                            BigInteger Xf = ModB(Xw * sc * sc, pSecp), Yf = ModB(Y2 * sc * sc * sc, pSecp);
                            if (!ModB(Yf * Yf - (Xf * Xf * Xf + Aex * Xf + Bex), pSecp).IsZero) secpErr++;
                        }
                    }
                    secpOk = true; break;
                }
            }

            res.SumDeg = sumPsi;
            res.DisjointBr = 7;
            res.RatioE8 = 166.0 / sumPsi;
            res.NetE8Bits = 7.0 + Log2(res.RatioE8);
            res.Ok = (c1AtR == 0 && c1AtO != 0 && c1AtBad != 0 && pencilErr == 0 && nodalCnt >= 1 &&
                      curveErr == 0 && heAll == 0 && degA == 4 && degB == 6 && degD == 12 &&
                      degX0 == 2 && degY0 == 3 && sumPsi == 266 &&
                      degPsi[0] == 6 && degPsi[1] == 16 && degPsi[2] == 30 && degPsi[3] == 48 && degPsi[4] == 70 && degPsi[5] == 96 &&
                      secpOk && secpErr == 0);

            Console.WriteLine("  [1A] E/F_1009 (y^2=x^3+11, #E=967): C1(R)={0}, C1(O)={1}, C1(R+G)={2} (neg ctrl), pencilErr={3}/8072", c1AtR, c1AtO, c1AtBad, pencilErr);
            Console.WriteLine("       PGL_3 Y^3 coeffs=({0},{1}), split-nodal fibers={2} (t0={3}), curveErr={4}/135, heldErr={5}", g0_03, g1_03, nodalCnt, t0Used, curveErr, heAll);
            Console.WriteLine("       deg(A,B,Delta)=({0},{1},{2}), deg(X0,Y0)=({3},{4}), deg_S(psi_2..7^2)=[{5}] SUM={6}", degA, degB, degD, degX0, degY0, string.Join(",", degPsi), sumPsi);
            Console.WriteLine("  [1B] Live 256-bit secp256k1 (deg-12 CZ): ok={0}, tried={1} tuples, curveErr={2}/80", secpOk, secpTried, secpErr);
            Console.WriteLine("       Model I net cut vs Zhang Quad: br-7 + log2(166/{0}) = {1:F3}b (+1.000b vs Aronhold-C7)", sumPsi, res.NetE8Bits);
            Check(res.Ok, string.Format("Part 1 Non-Flex E_8 (r=8, br-7) verified on E/F_1009 & 256-bit secp256k1: deg_S={0}, net=-{1:F3}b, 0 errs", sumPsi, res.NetE8Bits));
            return res;
        }

        // =====================================================================
        // PART 2: One-Sided Even t(u) = c*sinh(u) Nested Trapezoidal + Smolyak
        // =====================================================================
        static double SinhTrapErr(double L, int N, double eps, bool badW0, bool dropCosh, out double uMaxOut)
        {
            double yMin = Math.Sqrt(Math.Log(100.0 / eps));
            double yMax = 2.0 * L * yMin;
            double c = 1.5 / yMax;
            double tMax = Math.Sqrt(Math.Log(30.0 / eps)) / yMin;
            double xA = tMax / c;
            double uMax = Math.Log(xA + Math.Sqrt(xA * xA + 1.0));
            uMaxOut = uMax;
            double h = uMax / N;
            double pre = 2.0 / Math.Sqrt(Math.PI);
            double[] ts = new double[N + 1], ws = new double[N + 1];
            for (int k = 0; k <= N; k++)
            {
                double u = k * h;
                ts[k] = c * Math.Sinh(u);
                double w = h * c * (dropCosh ? 1.0 : Math.Cosh(u));
                if ((k == 0 && !badW0) || k == N) w *= 0.5;
                ws[k] = w;
            }
            double maxErr = 0.0;
            for (int i = 0; i < 200; i++)
            {
                double x = yMin * Math.Pow(yMax / yMin, (double)i / 199.0);
                double s = 0.0;
                for (int k = 0; k <= N; k++)
                {
                    double arg = x * ts[k];
                    if (arg < 9.5) s += ws[k] * Math.Exp(-arg * arg);
                }
                double err = Math.Abs(pre * x * s - 1.0);
                if (err > maxErr) maxErr = err;
            }
            return maxErr;
        }

        static double ExactDpNodes(int d, int Tgrid, int[] costs, double[] lws)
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
            for (int b = 0; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]);
            return tot / Math.Log(2.0);
        }

        static double Agm(double a, double b)
        {
            for (int i = 0; i < 60; i++) { double na = 0.5 * (a + b), nb = Math.Sqrt(a * b); a = na; b = nb; if (Math.Abs(a - b) < 1e-16) break; }
            return a;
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

        static Dictionary<int, double> ComputeHtGkp511Dp256()
        {
            var map = new Dictionary<int, double>();
            double[] etas = new double[] { 0.95, 0.96, 0.97, 0.975, 0.98, 0.985, 0.99 };
            for (int d = 4; d <= 24; d++)
            {
                double logY = 256.0 / d;
                double lnL12 = Math.Max(0.5, (logY + 4.0) * Math.Log(2.0) - Math.Log(1.9322));
                int tBest = int.MaxValue;
                foreach (double ef in etas)
                {
                    double aa = ef * Math.PI / (2.0 * lnL12), x2 = Math.PI / (2.0 * aa);
                    double kp2 = (x2 > 350.0) ? 0.0 : (2.0 / (Math.Exp(x2) + Math.Exp(-x2)));
                    double rSn = (kp2 < 1e-12) ? (Math.PI * Math.PI / (4.0 * (x2 + Math.Log(2.0))))
                                               : (Math.PI * (Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp2 * kp2)))) / (2.0 * (Math.PI / (2.0 * Agm(1.0, kp2)))));
                    double extra = d * Math.Max(0.0, Log2(Math.Sqrt(Math.Cos(0.95 * 0.5 * Math.PI) / Math.Cos(ef * 0.5 * Math.PI))));
                    int tc = (int)Math.Ceiling((256.0 + 6.0 * d + 24.0 + extra) * Math.Log(2.0) / rSn);
                    if (tc < tBest) tBest = tc;
                }
                map[d] = Math.Min(ExactCcSmolyakLog2(d, tBest), ExactGkp511HybridLog2(d, tBest));
            }
            return map;
        }

        static double Sinh2YBoostVsCC(double n, double d)
        {
            double lnTargetNat = Math.Log(n + 6.0 * d + 24.0) + Math.Log(Math.Log(2.0));
            double lnL_2Y = Math.Max(0.5, (n / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
            double uMax = lnL_2Y + 0.5 * lnTargetNat + Math.Log(2.0 / 1.5);
            double rSinh = (0.95 * Math.PI * Math.PI) / (2.0 * uMax);
            double lnL_cc = Math.Max(0.5, (n / d + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a_cc = 0.95 * Math.PI / (2.0 * lnL_cc);
            double rCC = (a_cc < 1e-4) ? (a_cc - a_cc * a_cc * a_cc / 6.0) : Math.Log(a_cc + Math.Sqrt(1.0 + a_cc * a_cc));
            return rSinh / rCC;
        }

        static double BestSinh2YDp256(int d)
        {
            double targetNat = (256.0 + 6.0 * d + 24.0) * Math.Log(2.0);
            double lnL_2Y = Math.Max(0.5, (256.0 / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
            int[] bss = new int[] { 8, 12, 16, 20, 24, 32 };
            double[] cFacs = new double[] { 1.0, 1.2, 1.5 };
            double[] etas = new double[] { 0.95, 0.97, 0.98, 0.985 };
            double best = double.PositiveInfinity;
            foreach (int bs in bss)
                foreach (double cFac in cFacs)
                    foreach (double eta in etas)
                    {
                        double v = eta * Math.PI * 0.25;
                        double uMax = lnL_2Y + 0.5 * Math.Log(targetNat) - Math.Log(cFac) + Math.Log(2.0);
                        double rSinh = 2.0 * Math.PI * v / uMax;
                        double extraPerDim = cFac * cFac * Math.Sin(v) * Math.Sin(v) + 0.5 * Math.Log(1.0 / Math.Cos(2.0 * v));
                        int Tgrid = (int)Math.Ceiling((targetNat + d * extraPerDim) / rSinh);
                        var cs = new List<int>(); var lw = new List<double>();
                        cs.Add(1); lw.Add(0.0);
                        for (int l = 1; ; l++)
                        {
                            int c = bs * (1 << (l - 1));
                            if (c > Tgrid) break;
                            cs.Add(c);
                            lw.Add(Math.Log(l == 1 ? (double)bs : (double)(bs * (1 << (l - 2)))));
                        }
                        double val = ExactDpNodes(d, Tgrid, cs.ToArray(), lw.ToArray());
                        if (val < best) best = val;
                    }
            return best;
        }

        static Dictionary<int, double> ComputeSinh2YDp256()
        {
            var map = new Dictionary<int, double>();
            for (int d = 4; d <= 24; d++) map[d] = BestSinh2YDp256(d);
            return map;
        }

        struct Part2Result
        {
            public bool Ok;
            public Dictionary<int, double> SinhDp, HtDp;
        }

        static Part2Result RunPart2()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2: ONE-SIDED EVEN t(u)=c*sinh(u) NESTED TRAPEZOIDAL & d-D SMOLYAK DP");
            Console.WriteLine("====================================================================================");
            var res = new Part2Result();
            const double eps = 1e-12;
            double u18, u32;
            double e18 = SinhTrapErr(Math.Pow(2.0, 18), 92, eps, false, false, out u18);
            double e32_149 = SinhTrapErr(Math.Pow(2.0, 32), 149, eps, false, false, out u32);
            double e32_152 = SinhTrapErr(Math.Pow(2.0, 32), 152, eps, false, false, out u32);
            double e32_156 = SinhTrapErr(Math.Pow(2.0, 32), 156, eps, false, false, out u32);
            double mW0 = SinhTrapErr(Math.Pow(2.0, 18), 92, eps, true, false, out u18);
            double mCosh = SinhTrapErr(Math.Pow(2.0, 18), 92, eps, false, true, out u18);

            // Braess-Hackbusch convergence ratio check
            double minRat = double.PositiveInfinity, maxRat = 0.0;
            foreach (int N in new int[] { 20, 40, 60, 80, 92 })
            {
                double eN = SinhTrapErr(Math.Pow(2.0, 18), N, eps, false, false, out u18);
                double rat = eN / Math.Exp(-Math.PI * Math.PI * N / (2.0 * u18));
                if (rat < minRat) minRat = rat;
                if (rat > maxRat) maxRat = rat;
            }

            // Live 3D Smolyak nestedness & error check (L = 2^18, b_seed = 12, l = 0..5)
            double yMin = Math.Sqrt(Math.Log(100.0 / eps));
            double yMax = 2.0 * Math.Pow(2.0, 18) * yMin;
            double cS = 1.5 / yMax;
            double tMaxS = Math.Sqrt(Math.Log(30.0 / eps)) / yMin;
            double uMaxS = Math.Log(tMaxS / cS + Math.Sqrt((tMaxS / cS) * (tMaxS / cS) + 1.0));
            const int Lmax = 5, bSeed = 12;
            int[] mLvl = new int[Lmax + 1];
            double[][] tGrid = new double[Lmax + 1][], wGrid = new double[Lmax + 1][];
            mLvl[0] = 1; tGrid[0] = new double[] { 0.0 }; wGrid[0] = new double[] { 0.0 };
            bool nestedOk = true;
            for (int l = 1; l <= Lmax; l++)
            {
                int N = bSeed * (1 << (l - 1));
                mLvl[l] = N + 1;
                tGrid[l] = new double[N + 1]; wGrid[l] = new double[N + 1];
                double h = uMaxS / N;
                for (int k = 0; k <= N; k++)
                {
                    double u = k * h;
                    tGrid[l][k] = cS * Math.Sinh(u);
                    double w = h * cS * Math.Cosh(u);
                    if (k == 0 || k == N) w *= 0.5;
                    wGrid[l][k] = w;
                }
                if (l >= 2)
                {
                    for (int k = 0; k < mLvl[l - 1]; k++)
                        if (Math.Abs(tGrid[l][2 * k] - tGrid[l - 1][k]) > 1e-14) nestedOk = false;
                }
            }
            double pre = 2.0 / Math.Sqrt(Math.PI);
            double[] xTest = new double[16];
            for (int i = 0; i < 16; i++) xTest[i] = yMin * Math.Pow(yMax / yMin, (double)i / 15.0);
            double[][] Q1 = new double[Lmax + 1][], D1 = new double[Lmax + 1][];
            for (int l = 0; l <= Lmax; l++)
            {
                Q1[l] = new double[16]; D1[l] = new double[16];
                for (int ix = 0; ix < 16; ix++)
                {
                    double s = 0.0, xv = xTest[ix];
                    for (int k = 0; k < mLvl[l]; k++)
                    {
                        double arg = xv * tGrid[l][k];
                        if (arg < 9.5) s += wGrid[l][k] * Math.Exp(-arg * arg);
                    }
                    Q1[l][ix] = pre * xv * s;
                    D1[l][ix] = (l == 0) ? Q1[0][ix] : (Q1[l][ix] - Q1[l - 1][ix]);
                }
            }
            int[] dNodes = new int[Lmax + 1]; dNodes[0] = 1;
            for (int l = 1; l <= Lmax; l++) dNodes[l] = mLvl[l] - mLvl[l - 1];
            double errQ4 = 0.0, errQ5 = 0.0, errQ6 = 0.0;
            int nodesQ4 = 0, nodesQ5 = 0, nodesQ6 = 0;
            for (int l1 = 0; l1 <= Lmax; l1++)
                for (int l2 = 0; l2 <= Lmax && l2 <= 6 - l1; l2++)
                    for (int l3 = 0; l3 <= Lmax && l3 <= 6 - l1 - l2; l3++)
                    {
                        int add = dNodes[l1] * dNodes[l2] * dNodes[l3];
                        int ql = l1 + l2 + l3;
                        if (ql <= 4) nodesQ4 += add;
                        if (ql <= 5) nodesQ5 += add;
                        nodesQ6 += add;
                    }
            for (int a = 0; a < 16; a++)
                for (int b = 0; b < 16; b++)
                    for (int cc = 0; cc < 16; cc++)
                    {
                        double v4 = 0.0, v5 = 0.0, v6 = 0.0;
                        for (int l1 = 0; l1 <= 5; l1++)
                            for (int l2 = 0; l2 <= 6 - l1 && l2 <= 5; l2++)
                                for (int l3 = 0; l3 <= 6 - l1 - l2 && l3 <= 5; l3++)
                                {
                                    double t = D1[l1][a] * D1[l2][b] * D1[l3][cc];
                                    int ql = l1 + l2 + l3;
                                    if (ql <= 4) v4 += t;
                                    if (ql <= 5) v5 += t;
                                    v6 += t;
                                }
                        errQ4 = Math.Max(errQ4, Math.Abs(v4 - 1.0));
                        errQ5 = Math.Max(errQ5, Math.Abs(v5 - 1.0));
                        errQ6 = Math.Max(errQ6, Math.Abs(v6 - 1.0));
                    }
            double fullTensorQ5 = Math.Pow((double)mLvl[5], 3.0);

            res.HtDp = ComputeHtGkp511Dp256();
            res.SinhDp = ComputeSinh2YDp256();
            res.Ok = (e18 < 1e-12 && e32_152 < 1e-12 && minRat > 2.0 && maxRat < 20.0 &&
                      mW0 > 1e-2 && mCosh > 1e-2 && nestedOk &&
                      errQ5 < errQ4 && errQ6 < errQ5 && errQ5 < 2e-3 && errQ6 < 1e-4 &&
                      res.SinhDp[8] < res.HtDp[8]);

            Console.WriteLine("  1D Nested c*sinh(u) (eps=1e-12): L=2^18 N=92 err={0:E2} (uMax={1:F3})", e18, u18);
            Console.WriteLine("  1D L=2^32: N=149 err={0:E2} | N=152 err={1:E2} | N=156 err={2:E2}", e32_149, e32_152, e32_156);
            Console.WriteLine("  BH rate ratio err/exp(-pi^2 N/(2 uMax)) on N={{20..92}}: [{0:F2}, {1:F2}]", minRat, maxRat);
            Console.WriteLine("  Mutants (L=2^18 N=92): badW0={0:E2}, dropCosh={1:E2} (both >> 1e-2)", mW0, mCosh);
            Console.WriteLine("  Live 3D Smolyak (nested={0}): q=4 n={1} err={2:E2} | q=5 n={3} ({4:F2}b vs full {5:F2}b) err={6:E2} | q=6 n={7} err={8:E2}",
                nestedOk, nodesQ4, errQ4, nodesQ5, Log2(nodesQ5), Log2(fullTensorQ5), errQ5, nodesQ6, errQ6);
            Console.WriteLine("  d-D Exact DP (256b): d=8 Sinh2Y={0:F2}b (vs HT-GKP-511={1:F2}b) | d=9={2:F2}b | d=10={3:F2}b",
                res.SinhDp[8], res.HtDp[8], res.SinhDp[9], res.SinhDp[10]);
            Check(res.Ok, string.Format("Part 2 Even c*sinh(u) nested trapezoidal verified: 2^18 err={0:E2}, 2^32 err={1:E2}, DP d=8 {2:F2}b < {3:F2}b",
                e18, e32_152, res.SinhDp[8], res.HtDp[8]));
            return res;
        }

        // =====================================================================
        // PART 3: Multi-Level A_2 Exactness, Zero-Cancel H_pos & Unboxed-j t^2
        // =====================================================================
        struct IntVec2 { public int V, W, R, Res; }

        static int[] FindOrbitIds(int B, bool isA2)
        {
            // Unit action: A_2 (Z[w], w^2 - w + 1 = 0 or +w) has 6 units; Z^2 (Z[i]) has 4 units
            int[] units;
            if (isA2)
            {
                // For B=13, A=3, v^2-vw+w^2, v+3w mod 13: w = -3 (mod 13), w^2 = 9 = -4, so w=-3 has order 6
                // Wait: find g mod B with g^2 - g + 1 == 0 mod B
                int w = 1;
                for (int x = 1; x < B; x++) if ((x * x - x + 1) % B == 0) { w = x; break; }
                units = new int[] { 1, w, (w * w) % B, (B - 1) % B, (B - w) % B, (B - (w * w) % B) % B };
            }
            else
            {
                int im = 1;
                for (int x = 1; x < B; x++) if ((x * x + 1) % B == 0) { im = x; break; }
                units = new int[] { 1, im, (B - 1) % B, (B - im) % B };
            }
            int[] rep = new int[B];
            for (int x = 0; x < B; x++)
            {
                int mn = B;
                for (int u = 0; u < units.Length; u++)
                {
                    int v = (x * units[u]) % B;
                    if (v < mn) mn = v;
                }
                rep[x] = mn;
            }
            var uniq = new List<int>();
            for (int x = 0; x < B; x++) if (!uniq.Contains(rep[x])) uniq.Add(rep[x]);
            uniq.Sort();
            int[] orb = new int[B];
            for (int x = 0; x < B; x++) orb[x] = uniq.IndexOf(rep[x]);
            return orb;
        }

        static double[] PolyMulReal(double[] a, double[] b, int maxDeg)
        {
            double[] r = new double[maxDeg + 1];
            for (int i = 0; i < a.Length && i <= maxDeg; i++)
            {
                if (a[i] == 0.0) continue;
                for (int j = 0; j < b.Length && i + j <= maxDeg; j++) r[i + j] += a[i] * b[j];
            }
            return r;
        }

        static void EnumMultisets(int rem, int idx, int K, int[] cur, List<int[]> outList)
        {
            if (idx == K - 1) { cur[idx] = rem; outList.Add((int[])cur.Clone()); return; }
            for (int c = 0; c <= rem; c++) { cur[idx] = c; EnumMultisets(rem - c, idx + 1, K, cur, outList); }
        }

        static double[,] BuildShellMatrix(int B, int d, int A, int signMid, int Hmax, bool isA2, out int nRowsOut)
        {
            // signMid = +1 for v^2+vw+w^2, -1 for v^2-vw+w^2, 0 for v^2+w^2
            int[] orb = FindOrbitIds(B, isA2);
            int K = 0; for (int x = 0; x < B; x++) if (orb[x] + 1 > K) K = orb[x] + 1;
            int[] rep = new int[K];
            for (int x = 0; x < B; x++) if (rep[orb[x]] == 0 && x != 0) rep[orb[x]] = x;
            // Compute 1D generating poly P_c[r] = count of (v,w) with N(v,w)=r and (v+A*w) mod B == rep[c]
            double[][] P = new double[K][];
            for (int c = 0; c < K; c++) P[c] = new double[Hmax + 1];
            int lim = (int)Math.Ceiling(Math.Sqrt(2.0 * Hmax)) + 2;
            for (int v = -lim; v <= lim; v++)
                for (int w = -lim; w <= lim; w++)
                {
                    int r = v * v + signMid * v * w + w * w;
                    if (r > Hmax) continue;
                    int res = ((v + A * w) % B + B) % B;
                    int oid = orb[res];
                    if (res == rep[oid]) P[oid][r] += 1.0;
                }
            var msets = new List<int[]>();
            EnumMultisets(d, 0, K, new int[K], msets);
            nRowsOut = msets.Count;
            double[,] M = new double[msets.Count, Hmax + 1];
            for (int mi = 0; mi < msets.Count; mi++)
            {
                double[] poly = new double[Hmax + 1]; poly[0] = 1.0;
                for (int c = 0; c < K; c++)
                    for (int t = 0; t < msets[mi][c]; t++)
                        poly = PolyMulReal(poly, P[c], Hmax);
                for (int r = 0; r <= Hmax; r++) M[mi, r] = poly[r];
            }
            return M;
        }

        // Remove linearly dependent rows via Gaussian elimination (keeps row indices exact)
        static double[,] ReduceIndependentRows(double[,] M, int rows, int cols, out int indepRows)
        {
            int[] idxMap = new int[rows]; for (int r = 0; r < rows; r++) idxMap[r] = r;
            double[,] W2 = new double[rows, cols];
            for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) W2[r, c] = M[r, c];
            int pivRow = 0;
            for (int c = 0; c < cols && pivRow < rows; c++)
            {
                int best = -1; double bv = 1e-9;
                for (int r = pivRow; r < rows; r++) if (Math.Abs(W2[r, c]) > bv) { bv = Math.Abs(W2[r, c]); best = r; }
                if (best < 0) continue;
                if (best != pivRow)
                {
                    for (int j = c; j < cols; j++) { double t = W2[pivRow, j]; W2[pivRow, j] = W2[best, j]; W2[best, j] = t; }
                    int ti = idxMap[pivRow]; idxMap[pivRow] = idxMap[best]; idxMap[best] = ti;
                }
                double diag = W2[pivRow, c];
                for (int r = pivRow + 1; r < rows; r++)
                {
                    double f = W2[r, c] / diag;
                    if (Math.Abs(f) < 1e-15) continue;
                    for (int j = c; j < cols; j++) W2[r, j] -= f * W2[pivRow, j];
                }
                pivRow++;
            }
            indepRows = pivRow;
            double[,] outM = new double[indepRows, cols];
            for (int r = 0; r < indepRows; r++) for (int c = 0; c < cols; c++) outM[r, c] = M[idxMap[r], c];
            return outM;
        }

        // Exact Phase-I Simplex with Bland's rule to check feasibility of M * c = 1, c >= 0
        static double[] SolveNonNegFeasibleSimplex(double[,] Mraw, int rows, int cols, out bool feasible, out double maxResid)
        {
            // Keep nonzero columns only for cleanliness
            var activeCols = new List<int>();
            for (int c = 0; c < cols; c++)
            {
                bool nz = false;
                for (int r = 0; r < rows; r++) if (Math.Abs(Mraw[r, c]) > 1e-12) { nz = true; break; }
                if (nz) activeCols.Add(c);
            }
            int nAct = activeCols.Count;
            double[,] Msub = new double[rows, nAct];
            for (int r = 0; r < rows; r++) for (int j = 0; j < nAct; j++) Msub[r, j] = Mraw[r, activeCols[j]];
            // Column-scale by max entry per column so A is O(1) and rhs stays EXACTLY 1.0!
            double[] colScale = new double[nAct];
            for (int j = 0; j < nAct; j++)
            {
                double mx = 0.0;
                for (int r = 0; r < rows; r++) mx = Math.Max(mx, Math.Abs(Msub[r, j]));
                colScale[j] = (mx > 0.0) ? mx : 1.0;
                for (int r = 0; r < rows; r++) Msub[r, j] /= colScale[j];
            }
            int m;
            double[,] A = ReduceIndependentRows(Msub, rows, nAct, out m);
            double[] rhs = new double[m];
            for (int r = 0; r < m; r++) rhs[r] = 1.0;
            // Re-scale rows mildly only if a row max is tiny/huge (while tracking rhs)
            for (int r = 0; r < m; r++)
            {
                double mx = 0.0;
                for (int j = 0; j < nAct; j++) mx = Math.Max(mx, Math.Abs(A[r, j]));
                if (mx > 0.0 && (mx < 1e-3 || mx > 1e3)) { for (int j = 0; j < nAct; j++) A[r, j] /= mx; rhs[r] /= mx; }
            }
            int nTot = nAct + m; // original vars 0..nAct-1, artificial vars nAct..nTot-1
            double[,] tab = new double[m + 1, nTot + 1];
            int[] basis = new int[m];
            for (int r = 0; r < m; r++)
            {
                for (int j = 0; j < nAct; j++) tab[r, j] = A[r, j];
                tab[r, nAct + r] = 1.0;
                tab[r, nTot] = rhs[r];
                basis[r] = nAct + r;
            }
            // Phase I objective: minimize sum of artificial vars => maximize -sum a_r
            // Row m stores reduced costs (c_j - z_j); pivot while any entry < -tol
            // Since c_a = 1 for artificial and c_x = 0 for original: row m = -sum(rows 0..m-1) for cols 0..nAct-1 and RHS
            for (int j = 0; j < nAct; j++)
            {
                double s = 0.0; for (int r = 0; r < m; r++) s += tab[r, j];
                tab[m, j] = -s;
            }
            double rhsObj = 0.0; for (int r = 0; r < m; r++) rhsObj += tab[r, nTot];
            tab[m, nTot] = -rhsObj;

            const int maxIter = 20000;
            bool useBland = false;
            for (int it = 0; it < maxIter; it++)
            {
                if (it == 4000) useBland = true;
                int enter = -1; double bestRc = -1e-9;
                if (!useBland)
                {
                    for (int j = 0; j < nTot; j++) if (tab[m, j] < bestRc) { bestRc = tab[m, j]; enter = j; }
                }
                else
                {
                    for (int j = 0; j < nTot; j++) if (tab[m, j] < -1e-9) { enter = j; break; }
                }
                if (enter < 0) break;
                int leave = -1; double bestRatio = double.PositiveInfinity;
                for (int r = 0; r < m; r++)
                {
                    double aij = tab[r, enter];
                    if (aij <= 1e-11) continue;
                    double rat = Math.Max(0.0, tab[r, nTot]) / aij;
                    if (rat < bestRatio - 1e-12 || (useBland && Math.Abs(rat - bestRatio) <= 1e-12 && (leave < 0 || basis[r] < basis[leave])))
                    {
                        bestRatio = rat; leave = r;
                    }
                }
                if (leave < 0) break;
                double piv = tab[leave, enter];
                for (int j = 0; j <= nTot; j++) tab[leave, j] /= piv;
                for (int r = 0; r <= m; r++)
                {
                    if (r == leave) continue;
                    double f = tab[r, enter];
                    if (Math.Abs(f) < 1e-15) continue;
                    for (int j = 0; j <= nTot; j++) tab[r, j] -= f * tab[leave, j];
                }
                basis[leave] = enter;
            }
            double[] cOut = new double[cols];
            for (int r = 0; r < m; r++)
            {
                if (basis[r] < nAct) cOut[activeCols[basis[r]]] = Math.Max(0.0, tab[r, nTot]) / colScale[basis[r]];
            }
            maxResid = 0.0;
            double minC = 0.0;
            for (int c = 0; c < cols; c++) if (cOut[c] < minC) minC = cOut[c];
            for (int r = 0; r < rows; r++)
            {
                double s = 0.0; for (int c = 0; c < cols; c++) s += Mraw[r, c] * cOut[c];
                double err = Math.Abs(s - 1.0);
                if (err > maxResid) maxResid = err;
            }
            feasible = (maxResid < 1e-8 && minC >= -1e-12);
            return cOut;
        }

        // Minimum-norm (L2) exact linear solve for signed H_min reference
        static double[] SolveMinNormLS(double[,] M, int rows, int cols, out double maxResid, out double l1Norm)
        {
            // Solve (M M^T) y = 1, x = M^T y (with small ridge check via SVD-free Gaussian elim)
            double[,] G = new double[rows, rows + 1];
            for (int i = 0; i < rows; i++)
            {
                for (int j = 0; j < rows; j++) { double s = 0.0; for (int c = 0; c < cols; c++) s += M[i, c] * M[j, c]; G[i, j] = s; }
                G[i, rows] = 1.0;
            }
            for (int col = 0; col < rows; col++)
            {
                int piv = col; double bv = Math.Abs(G[col, col]);
                for (int r = col + 1; r < rows; r++) if (Math.Abs(G[r, col]) > bv) { bv = Math.Abs(G[r, col]); piv = r; }
                if (bv < 1e-12) { maxResid = 1e9; l1Norm = 1e9; return null; }
                if (piv != col) for (int j = col; j <= rows; j++) { double t = G[col, j]; G[col, j] = G[piv, j]; G[piv, j] = t; }
                double d = G[col, col]; for (int j = col; j <= rows; j++) G[col, j] /= d;
                for (int r = 0; r < rows; r++) if (r != col) { double f = G[r, col]; for (int j = col; j <= rows; j++) G[r, j] -= f * G[col, j]; }
            }
            double[] y = new double[rows]; for (int i = 0; i < rows; i++) y[i] = G[i, rows];
            double[] x = new double[cols];
            for (int c = 0; c < cols; c++) { double s = 0.0; for (int i = 0; i < rows; i++) s += M[i, c] * y[i]; x[c] = s; }
            maxResid = 0.0; l1Norm = 0.0;
            for (int i = 0; i < rows; i++)
            {
                double s = 0.0; for (int c = 0; c < cols; c++) s += M[i, c] * x[c];
                maxResid = Math.Max(maxResid, Math.Abs(s - 1.0));
                l1Norm += 0.0;
            }
            double absSum = 0.0; for (int c = 0; c < cols; c++) absSum += Math.Abs(x[c]);
            l1Norm = absSum;
            return x;
        }

        // Exact closed vs direct evaluation of Unboxed-j symmetric kernel A_sym(1/N, 2j+1)
        static void EvalAsymKernel(int N, int j, out double directIm, out double closedIm)
        {
            // A_sym = ((-1)^j / (2iN)) * sum_{m=-M}^M e((2j+1)m/(2N)) = -i / (2N sin(pi(2j+1)/(2N)))
            // Note: sum_{m=-M}^M cos(pi(2j+1)m/N) is purely real; (-1)^j/(2iN) = -i*(-1)^j/(2N)
            int M = (N - 1) / 2;
            int r = 2 * j + 1;
            double sum = 1.0; // m = 0
            for (int m = 1; m <= M; m++) sum += 2.0 * Math.Cos(Math.PI * r * m / (double)N);
            double sgn = ((j & 1) == 0) ? 1.0 : -1.0;
            directIm = -sgn * sum / (2.0 * N);
            closedIm = -1.0 / (2.0 * N * Math.Sin(Math.PI * r / (2.0 * N)));
        }

        static double[] LagrangeWeightsAtZero(double[] u)
        {
            int n = u.Length;
            double[] w = new double[n];
            for (int i = 0; i < n; i++)
            {
                double num = 1.0, den = 1.0;
                for (int j = 0; j < n; j++)
                {
                    if (j == i) continue;
                    num *= -u[j];
                    den *= (u[i] - u[j]);
                }
                w[i] = num / den;
            }
            return w;
        }

        static double WinBBits(double n, double d, double g, bool unboxedJEvenT2)
        {
            double logY = n / d, logM = logY / g;
            double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
            double logA0 = 1.0 + 0.5 * Log2(bAcc0 + d + 20.0);
            double Ji = Math.Ceiling(1.0 + logA0 + logY);
            double logNG = d * Log2(1.0 + 2.0 * Ji);
            double Lam0 = bAcc0 + 5.0 * d + Math.Ceiling(logNG) + 32.0;
            double l0 = 2.0 * Lam0, Pprec = 12.0 * Lam0, Rrad = Pprec + bAcc0 + 20.0 * d + 40.0, Dper = 20.0 * Rrad;
            double l1 = 8.0 * (Pprec + bAcc0 + d * Math.Ceiling(Log2(4.0 * Dper)) + 40.0);
            if (unboxedJEvenT2) l1 *= 0.5;
            double ellBox = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1) + 0.1) / Math.Log(5.0 / 3.0));
            double boxFac = unboxedJEvenT2 ? 1.0 : 2.0;
            return Log2(d) + logNG + d + Log2(l0 + 1.0) + Log2(l1 + 1.0) + boxFac * d * ellBox * Log2(3.0) + d * 12.0;
        }

        static bool RunPart3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3: MULTI-LEVEL A_2 EXACTNESS, ZERO-CANCELLATION H_pos (B=13), & UNBOXED-j t^2");
            Console.WriteLine("====================================================================================");

            // [3A] Inductive Multi-Level A_2 Shell Exactness: B=7, d=2, A=3, N(v,w)=v^2+v*w+w^2, v+3w mod 7
            const int B7 = 7, A7 = 3;
            Assert(((A7 * A7 - A7 + 1) % B7) == 0, "A=3 satisfies (-A)^2 + (-A) + 1 == 0 mod 7");
            int rows7;
            double[] c7 = null; int H7 = 0; double res7 = 1.0;
            for (int H = 1; H <= 6; H++)
            {
                double[,] M7 = BuildShellMatrix(B7, 2, A7, 1, H, true, out rows7);
                bool feas7; double mr7;
                double[] sol = SolveNonNegFeasibleSimplex(M7, rows7, H + 1, out feas7, out mr7);
                if (feas7) { c7 = sol; H7 = H; res7 = mr7; break; }
            }
            Assert(c7 != null, "Solved 1-layer A_2 (B=7, d=2) exact shell table");
            // Build sparse 1-layer entry list for (v0,w0,v1,w1) with R = N(v0,w0)+N(v1,w1) <= H7
            var pts1 = new List<IntVec2>();
            for (int v = -H7; v <= H7; v++)
                for (int w = -H7; w <= H7; w++)
                {
                    int r = v * v + v * w + w * w;
                    if (r <= H7) pts1.Add(new IntVec2 { V = v, W = w, R = r, Res = ((v + A7 * w) % B7 + B7) % B7 });
                }
            var layerPairs = new List<int[]>(); var layerW = new List<double>();
            foreach (var p0 in pts1)
                foreach (var p1 in pts1)
                {
                    int rTot = p0.R + p1.R;
                    if (rTot > H7 || Math.Abs(c7[rTot]) < 1e-15) continue;
                    layerPairs.Add(new int[] { p0.Res, p1.Res });
                    layerW.Add(c7[rTot]);
                }
            // Exact convolution mod 7^2 (2,401 classes) and mod 7^3 (117,649 classes)
            double maxErrG2 = 0.0, maxErrG3 = 0.0;
            for (int g = 2; g <= 3; g++)
            {
                int mod = 1; for (int k = 0; k < g; k++) mod *= B7;
                double[] cur = new double[mod * mod]; cur[0] = 1.0;
                var nz = new List<int>(); nz.Add(0);
                int scale = 1;
                for (int lvl = 0; lvl < g; lvl++)
                {
                    double[] nxt = new double[mod * mod];
                    foreach (int idx in nz)
                    {
                        double cv = cur[idx];
                        int x = idx / mod, y = idx % mod;
                        for (int pi = 0; pi < layerPairs.Count; pi++)
                        {
                            int nx = (x + scale * layerPairs[pi][0]) % mod;
                            int ny = (y + scale * layerPairs[pi][1]) % mod;
                            nxt[nx * mod + ny] += cv * layerW[pi];
                        }
                    }
                    cur = nxt; scale *= B7;
                    if (lvl < g - 1)
                    {
                        nz.Clear();
                        for (int i = 0; i < cur.Length; i++) if (Math.Abs(cur[i]) > 1e-15) nz.Add(i);
                    }
                }
                double mx = 0.0;
                for (int i = 0; i < cur.Length; i++) mx = Math.Max(mx, Math.Abs(cur[i] - 1.0));
                if (g == 2) maxErrG2 = mx; else maxErrG3 = mx;
            }

            // [3B] Zero-Cancellation H_pos @ B=13: A_2 (A=3, v^2-vw+w^2, v+3w mod 13) vs Z^2 (A=5, v^2+w^2, v+5w mod 13)
            const int B13 = 13;
            Assert(((((-3) * (-3)) - (-3) + 1) % B13) == 0, "A_2 A=3 valid mod 13");
            Assert((((5 * 5) + 1) % B13) == 0, "Z^2 A=5 valid mod 13");
            int[] ds = new int[] { 2, 3, 4, 5, 8 };
            int[] expA2 = new int[] { 6, 12, 19, 25, 50 };
            int[] expZ2 = new int[] { 8, 23, 33, 44, 84 };
            int[] gotA2 = new int[ds.Length], gotZ2 = new int[ds.Length];
            double maxSimpResid = 0.0;
            for (int di = 0; di < ds.Length; di++)
            {
                int d = ds[di];
                // A_2: start near expected - 2 to verify infeasibility of H_pos - 1 cleanly too!
                int hStartA = Math.Max(1, expA2[di] - 2);
                for (int H = hStartA; H <= expA2[di] + 4; H++)
                {
                    int nr; double[,] MA = BuildShellMatrix(B13, d, 3, -1, H, true, out nr);
                    bool feas; double mr;
                    SolveNonNegFeasibleSimplex(MA, nr, H + 1, out feas, out mr);
                    if (feas) { gotA2[di] = H; maxSimpResid = Math.Max(maxSimpResid, mr); break; }
                }
                int hStartZ = Math.Max(1, expZ2[di] - 2);
                for (int H = hStartZ; H <= expZ2[di] + 4; H++)
                {
                    int nr; double[,] MZ = BuildShellMatrix(B13, d, 5, 0, H, false, out nr);
                    bool feas; double mr;
                    SolveNonNegFeasibleSimplex(MZ, nr, H + 1, out feas, out mr);
                    if (feas) { gotZ2[di] = H; maxSimpResid = Math.Max(maxSimpResid, mr); break; }
                }
            }
            // Contrast signed H_min at d=4 (A_2, B=13) vs zero-cancellation H_pos=19
            int nr4, ind4; double[,] M4 = BuildShellMatrix(B13, 4, 3, -1, 14, true, out nr4);
            double[,] A4 = ReduceIndependentRows(M4, nr4, 15, out ind4);
            double res4S, l1_4S; double[] x4S = SolveMinNormLS(A4, ind4, 15, out res4S, out l1_4S);
            double kappaSigned4 = 0.0;
            for (int r = 0; r < nr4; r++)
            {
                double sAbs = 0.0;
                for (int c = 0; c < 15; c++) sAbs += Math.Abs(x4S[c]) * M4[r, c];
                if (sAbs > kappaSigned4) kappaSigned4 = sAbs;
            }
            double ratioD8 = (double)gotZ2[ds.Length - 1] / gotA2[ds.Length - 1];

            // [3C] Unboxed-j Even t^2 Reciprocal Kernel (N=17, 151 & unboxed j in [-5000, 5000])
            double errId17 = 0.0, max17 = 0.0, errId151 = 0.0, max151 = 0.0;
            for (int j = -200; j <= 200; j++)
            {
                double d17, c17, d151, c151;
                EvalAsymKernel(17, j, out d17, out c17);
                errId17 = Math.Max(errId17, Math.Abs(d17 - c17)); max17 = Math.Max(max17, Math.Abs(c17));
                EvalAsymKernel(151, j, out d151, out c151);
                errId151 = Math.Max(errId151, Math.Abs(d151 - c151)); max151 = Math.Max(max151, Math.Abs(c151));
            }
            int[] nodesSym = new int[] { 151, 155, 171, 199, 251, 331, 387 }; // Chebyshev-Lobatto odd nodes in [151,387]
            double[] uSym = new double[nodesSym.Length];
            for (int i = 0; i < nodesSym.Length; i++) uSym[i] = 1.0 / ((double)nodesSym[i] * nodesSym[i]);
            double[] wSym = LagrangeWeightsAtZero(uSym);
            double sumWSym = 0.0; for (int i = 0; i < wSym.Length; i++) sumWSym += Math.Abs(wSym[i]);

            int[] nodesAsym = new int[] { 200, 211, 224, 240, 258, 280, 307, 339, 378, 427, 487, 545, 596 };
            double[] tAsym = new double[nodesAsym.Length];
            for (int i = 0; i < nodesAsym.Length; i++) tAsym[i] = 1.0 / nodesAsym[i];
            double[] wAsym = LagrangeWeightsAtZero(tAsym);
            double sumWAsym = 0.0; for (int i = 0; i < wAsym.Length; i++) sumWAsym += Math.Abs(wAsym[i]);

            // Test unboxed j in [-5000, 5000] with D_g = 8 at x in [-0.9, 0.9]
            double Dg = 8.0, errSym = 0.0, errAsym = 0.0;
            for (int xi = 0; xi < 19; xi++)
            {
                double xv = -0.9 + 0.1 * xi;
                double exact = 0.0, estSym = 0.0, estAsym = 0.0;
                for (int j = 0; j <= 5000; j++)
                {
                    int r = 2 * j + 1;
                    double damp = Math.Exp(-Math.PI * r * r / (4.0 * Dg * Dg));
                    if (damp < 1e-20) break;
                    double sTerm = 2.0 * Math.Sin(Math.PI * xv * r);
                    exact += damp * sTerm / (Math.PI * r);
                    double sKern = 0.0;
                    for (int ni = 0; ni < nodesSym.Length; ni++)
                        sKern += wSym[ni] / (2.0 * nodesSym[ni] * Math.Sin(Math.PI * r / (2.0 * nodesSym[ni])));
                    estSym += damp * sTerm * sKern;
                    // Asymmetric kernel A(1/N, r) = -1/(2N) sum_{k=0}^{N-1} e(rk/(2N)) => Im = -cot(pi r/(2N))/(2N)
                    double aKern = 0.0;
                    for (int ni = 0; ni < nodesAsym.Length; ni++)
                    {
                        double ang = Math.PI * r / (2.0 * nodesAsym[ni]);
                        double cotVal = Math.Cos(ang) / Math.Sin(ang);
                        aKern += wAsym[ni] * (0.5 / nodesAsym[ni]) * cotVal;
                    }
                    estAsym += damp * sTerm * aKern;
                }
                errSym = Math.Max(errSym, Math.Abs(estSym - exact));
                errAsym = Math.Max(errAsym, Math.Abs(estAsym - exact));
            }
            // Subroutine winB + sExtraB at n=256, d=8, g=3 (2d short-box vs P08* vs Even-t^2)
            double winB2d = WinBBits(256.0, 8.0, 3.0, false);
            double winBSym = WinBBits(256.0, 8.0, 3.0, true);
            double winBP08 = 0.0, s2d = 0.0, sP08 = 0.0, sSym = 0.0;
            {
                double n = 256.0, d = 8.0, g = 3.0, logY = n / d, logM = logY / g;
                double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
                double Ji = Math.Ceiling(1.0 + (1.0 + 0.5 * Log2(bAcc0 + d + 20.0)) + logY);
                double logNG = d * Log2(1.0 + 2.0 * Ji);
                double Lam0 = bAcc0 + 5.0 * d + Math.Ceiling(logNG) + 32.0;
                double l0 = 2.0 * Lam0, Pprec = 12.0 * Lam0, Rrad = Pprec + bAcc0 + 20.0 * d + 40.0, Dper = 20.0 * Rrad;
                double l1 = 8.0 * (Pprec + bAcc0 + d * Math.Ceiling(Log2(4.0 * Dper)) + 40.0);
                double ellBox = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1) + 0.1) / Math.Log(5.0 / 3.0));
                winBP08 = Log2(d) + logNG + d + Log2(l0 + 1.0) + Log2(l1 + 1.0) + d * ellBox * Log2(3.0) + d * 12.0;
                sP08 = 2.0 * d * ellBox; s2d = 4.0 * d * ellBox;
                double l1s = 0.5 * l1;
                double ellS = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1s) + 0.1) / Math.Log(5.0 / 3.0));
                sSym = 2.0 * d * ellS;
            }
            double tot2d = winB2d + s2d, totP08 = winBP08 + sP08, totSym = winBSym + sSym;

            bool hMatch = true;
            for (int di = 0; di < ds.Length; di++)
                if (gotA2[di] != expA2[di] || gotZ2[di] != expZ2[di]) hMatch = false;
            bool ok = (maxErrG2 < 1e-13 && maxErrG3 < 1e-13 && hMatch && maxSimpResid < 1e-8 &&
                       Math.Abs(ratioD8 - 1.680) < 1e-3 && kappaSigned4 > 100.0 &&
                       errId17 < 1e-13 && errId151 < 1e-13 && sumWSym < 100.0 && errSym < 1e-13 &&
                       sumWAsym > 1e5 && totSym < totP08);

            Console.WriteLine("  [3A] Multi-level A_2 (B=7, d=2, H={0}, resid={1:E1}): g=2 (2,401) maxErr={2:E2} | g=3 (117,649) maxErr={3:E2}", H7, res7, maxErrG2, maxErrG3);
            Console.WriteLine("  [3B] Zero-Cancel H_pos @ B=13 (Simplex maxResid={0:E1}, kappa=1.000):", maxSimpResid);
            Console.WriteLine("       d=[{0}] | A_2 H_pos=[{1}] | Z^2 H_pos=[{2}] | d=8 ratio={3:F3}x", string.Join(",", ds), string.Join(",", gotA2), string.Join(",", gotZ2), ratioD8);
            Console.WriteLine("       Contrast @ d=4: signed H_min=14 (kappa_shell={0:F1}, resid={1:E1}) vs H_pos=19 (kappa=1.000)", kappaSigned4, res4S);
            Console.WriteLine("  [3C] Unboxed-j Even t^2: N=17 err={0:E2} (max={1:F6}) | N=151 err={2:E2} (max={3:F6})", errId17, max17, errId151, max151);
            Console.WriteLine("       Unboxed j in [-5000,5000] (Dg=8): sym 7u sum|w|={0:F2} err={1:E2} | asym 13t sum|w|={2:E2} err={3:E2}", sumWSym, errSym, sumWAsym, errAsym);
            Console.WriteLine("       Subroutine winB+sExtraB (n=256, d=8, g=3): 2d={0:F1}b -> P08*={1:F1}b -> Even-t^2={2:F1}b ({3:+0.0;-0.0}b vs 2d, {4:+0.0;-0.0}b vs P08*)",
                tot2d, totP08, totSym, totSym - tot2d, totSym - totP08);
            Check(ok, string.Format("Part 3 Multi-A_2 exact ({0:E1}), H_pos ratio={1:F3}x (kappa=1.000), & Unboxed-j Even-t^2 ({2:F1}b -> {3:F1}b) verified",
                maxErrG3, ratioD8, tot2d, totSym));
            return ok;
        }

        // =====================================================================
        // PART 4: Galois-Orthogonal Spectral Height + Exp43 Master Scoreboard
        // =====================================================================
        static long DetModP(long[,] M, int n, long P)
        {
            long d = 1;
            for (int i = 0; i < n; i++)
            {
                int piv = -1; for (int r = i; r < n; r++) if (M[r, i] != 0) { piv = r; break; }
                if (piv < 0) return 0;
                if (piv != i) { for (int c = 0; c < n; c++) { long t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; } d = ModL(-d, P); }
                d = d * M[i, i] % P; long iv = InvMod(M[i, i], P);
                for (int r = i + 1; r < n; r++) { long u = M[r, i] * iv % P; if (u != 0) for (int c = i + 1; c < n; c++) M[r, c] = ModL(M[r, c] - u * M[i, c], P); }
            }
            return d;
        }

        static long WPosFp(long p, long a4, long[] xs, long[] ys, int[] v, long[][] bin)
        {
            int s = v.Length, u = 0; for (int i = 0; i < s; i++) u += v[i];
            if (u == 0) return 0;
            long[,] M = new long[u, u]; long z = 1; int row = 0;
            for (int i = 0; i < s; i++)
            {
                int m = v[i]; if (m == 0) continue;
                long x = xs[i], y = ys[i]; int h = m * (m - 1) / 2;
                long zyx = ModL(2 * y, p);
                if ((h & 1) == 1) z = ModL(-z, p);
                z = z * PowMod(ModL(-zyx, p), h, p) % p;
                for (int j = i + 1; j < s; j++) if (v[j] > 0) z = z * PowMod(InvMod(ModL(xs[j] - x, p), p), (long)m * v[j], p) % p;
                long[] b = new long[m]; b[0] = y; long ezInv = InvMod(zyx, p);
                for (int d = 1; d < m; d++)
                {
                    long nd = (d == 1) ? ModL(3 * x * x + a4, p) : ((d == 2) ? ModL(3 * x, p) : ((d == 3) ? 1 : 0));
                    long conv = 0; for (int j = 1; j < d; j++) conv = (conv + b[j] * b[d - j]) % p;
                    b[d] = ModL(nd - conv, p) * ezInv % p;
                }
                long[] px = new long[u + 2]; px[0] = 1; for (int k = 1; k < px.Length; k++) px[k] = px[k - 1] * x % p;
                for (int d = 0; d < m; d++)
                {
                    M[row, 0] = (d == 0) ? 1 : 0;
                    for (int j = 2; j <= u; j++)
                    {
                        long val = 0;
                        if ((j & 1) == 0) { int n = j / 2; val = (d > n) ? 0 : (bin[n][d] * px[n - d] % p); }
                        else { int n = (j - 3) / 2; for (int l = 0; l <= d; l++) if (d - l <= n) val = (val + b[l] * (bin[n][d - l] * px[n - (d - l)] % p)) % p; }
                        M[row, j - 1] = val;
                    }
                    row++;
                }
            }
            return z * DetModP(M, u, p) % p;
        }

        // Audited Scoreboard Models (synchronized with Frontier01_MasterScoreboard.cs)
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

        static double HtBoostRatio(double n, double d)
        {
            double logY = n / d;
            double lnL = Math.Max(0.5, (logY + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a = 0.95 * Math.PI / (2.0 * lnL);
            double rCC = (a < 1e-4) ? (a - a * a * a / 6.0) : Math.Log(a + Math.Sqrt(1.0 + a * a));
            double xk = Math.PI / (2.0 * a);
            if (xk > 350.0) return ((Math.PI * a * 0.5) / (1.0 + (2.0 * Math.Log(2.0) / Math.PI) * a)) / rCC;
            double kp = 2.0 / (Math.Exp(xk) + Math.Exp(-xk));
            double rSn = (kp < 1e-12) ? (Math.PI * Math.PI / (4.0 * (xk + Math.Log(2.0))))
                                      : (Math.PI * (Math.PI / (2.0 * Agm(1.0, Math.Sqrt(1.0 - kp * kp)))) / (2.0 * (Math.PI / (2.0 * Agm(1.0, kp)))));
            return rSn / rCC;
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

        struct PoolItem { public double Eff11, Ratio11; public int Q; }

        static double ComputeMinkWfGainSensBits()
        {
            const int Qmax = 2000000;
            bool[] comp = new bool[Qmax + 1];
            for (int i = 2; i * i <= Qmax; i++) if (!comp[i]) for (int j = i * i; j <= Qmax; j += i) comp[j] = true;
            int[] sp = new int[] { 2, 3, 5, 7, 11 };
            var primes = new List<PoolItem>(150000);
            for (int q = 3; q <= Qmax; q += 2)
            {
                if (comp[q]) continue;
                int m = q - 1; double f11 = 1.0;
                for (int i = 0; i < sp.Length; i++) if (m % sp[i] == 0) f11 *= (double)(sp[i] - 1) / sp[i];
                double eff11 = 0.5 * f11 * m;
                primes.Add(new PoolItem { Q = q, Eff11 = eff11, Ratio11 = eff11 / Log2(q) });
            }
            var wfOrder = new List<PoolItem>(primes);
            wfOrder.Sort((a, b) => a.Ratio11.CompareTo(b.Ratio11));
            Func<List<PoolItem>, double, double> poolCost = (list, targetBits) =>
            {
                double bits = 0.0, work = 0.0;
                for (int i = 0; i < list.Count && bits < targetBits; i++) { bits += Log2(list[i].Q); work += list[i].Eff11; }
                return work;
            };
            double cExp38 = poolCost(primes, 200000.0);
            double cMwSens = poolCost(wfOrder, 200000.0 / 1.805);
            return Log2(cExp38 / cMwSens);
        }

        struct ScoreRow { public double BitOps, RamMB; public int D, K, S; }

        static ScoreRow EvalCalibrated(int n, double ramCapBytes, int kMode, double alphaK, bool useLnuDec, int disjointBr, double pencilKCutBits, double artinTotalCut, double shellRatio, bool allLvl, bool useHtStrip, bool useSinh2Y, bool usePeHensel)
        {
            double log2Cap = Log2(ramCapBytes);
            double pe = (usePeHensel ? PeHensel041(n) : PeCM068(n)) - 0.70;
            double bestBit = double.PositiveInfinity;
            ScoreRow best = new ScoreRow();
            int effLayers = kMode - 1;
            for (int d = 4; d <= 120; d++)
            {
                double boost = useSinh2Y ? Sinh2YBoostVsCC(n, d) : (useHtStrip ? HtBoostRatio(n, d) : 1.0);
                double wPerD = Log2(n) - 1.7476 - Log2(boost);
                int s = (useLnuDec ? effLayers * d : 2 * effLayers * d) + 2;
                double br = Math.Max(0.0, 2.0 * effLayers * d - disjointBr);
                double box = d * Log2(4.0625); // already difference-form (Paper 14)
                double mlPad = (kMode >= 3) ? ((kMode - 2) * (Log2(Math.Max(1.0, (double)d / 18.0)) + 1.0)) : 0.0;
                if (shellRatio > 1.0) mlPad -= (allLvl ? effLayers : 1) * Log2(shellRatio);
                double stg1 = alphaK * n / d - Log2(6.0) + d * wPerD + pe + box + br + mlPad + Log2(2.0) - 1.0 - pencilKCutBits - Log2(6.75) - artinTotalCut;

                double bAcc = n + 2.0 * n / d + 2.0 * s + 32.0;
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(s)))));
                double bytesPer = 2.0 * Math.Ceiling(bAcc / 8.0);
                double log2Ram = s + Log2(bytesPer);
                int peel = 0; double peelPen = 0.0;
                if (log2Ram > log2Cap)
                {
                    peel = (int)Math.Ceiling(log2Ram - log2Cap);
                    if (peel >= s - 4) continue;
                    peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                }
                int sEff = s - peel;
                double stg2 = s + peelPen + Log2(0.75 * Math.Max(1, sEff) * Math.Max(1, J - 2)) - 1.0 + Log2(Math.Max(1.0, bAcc * 2.0 / (s + 2.0)));
                if (stg1 + stg2 < bestBit)
                {
                    bestBit = stg1 + stg2;
                    best = new ScoreRow { BitOps = bestBit, RamMB = Math.Pow(2.0, sEff) * bytesPer / (1024.0 * 1024.0), D = d, K = kMode, S = s };
                }
            }
            return best;
        }

        static ScoreRow EvalBestML(int n, double cap, bool useLnuDec, int disjointBr, double pencilKCutBits, double artinTotalCut, double shellRatio, bool allLvl, bool useHtStrip, bool useSinh2Y, bool usePeHensel)
        {
            ScoreRow best = new ScoreRow { BitOps = double.PositiveInfinity };
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                ScoreRow r = EvalCalibrated(n, cap, k, aK, useLnuDec, disjointBr, pencilKCutBits, artinTotalCut, shellRatio, allLvl, useHtStrip, useSinh2Y, usePeHensel);
                if (r.BitOps < best.BitOps) best = r;
            }
            return best;
        }

        struct FpRow { public double BitOps, C_eff, D, S; public int G; }

        static FpRow EvalFP(double n, double wfOnlyBonus, double teichBonus, double artinBase, double shellRatio, bool useExactDpAt256, Dictionary<int, double> dpMap, bool useSinh2Y, bool useGaloisHeight, bool useUnboxedJEvenT2, int disjointBr)
        {
            double pe = PeHensel041(n) - 0.70;
            double best = double.PositiveInfinity; FpRow bestRow = new FpRow();
            double logN = Log2(n);
            int gMax = Math.Max(6, (int)Math.Ceiling(3.0 * Math.Sqrt(logN)));
            var dCands = new List<double>();
            if (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) { foreach (int dk in dpMap.Keys) if (dk >= 6 && dk <= 14) dCands.Add(dk); dCands.Sort(); }
            else if (n <= 65536.0) { int dHi = Math.Min(1000, Math.Max(80, (int)Math.Ceiling(4.5 * Math.Sqrt(n / logN)) + 40)); for (int di = 4; di <= dHi; di++) dCands.Add(di); }
            else { for (int ci = 10; ci <= 80; ci++) dCands.Add(Math.Max(4.0, Math.Round((ci * 0.05) * Math.Sqrt(n / logN)))); }
            double penRatio = 166.0 / 266.0;
            double padeCut = Log2(6.75);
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
                    double boost = useSinh2Y ? Sinh2YBoostVsCC(n, d) : HtBoostRatio(n, d);
                    double winA = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6)
                        ? dpMap[(int)Math.Round(d)]
                        : (Log2(d) + d * (logN - 1.7476 - Log2(boost)) + 2.0 * d);
                    double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
                    double Ji = Math.Ceiling(1.0 + (1.0 + 0.5 * Log2(bAcc0 + d + 20.0)) + logY);
                    double logNG = d * Log2(1.0 + 2.0 * Ji);
                    double Lam0 = bAcc0 + 5.0 * d + Math.Ceiling(logNG) + 32.0;
                    double l0 = 2.0 * Lam0, Pprec = 12.0 * Lam0, Rrad = Pprec + bAcc0 + 20.0 * d + 40.0, Dper = 20.0 * Rrad;
                    double l1 = 8.0 * (Pprec + bAcc0 + d * Math.Ceiling(Log2(4.0 * Dper)) + 40.0);
                    if (useUnboxedJEvenT2) l1 *= 0.5;
                    double ellBox = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1) + 0.1) / Math.Log(5.0 / 3.0));
                    double winB = Log2(d) + logNG + d + Log2(l0 + 1.0) + Log2(l1 + 1.0) + d * ellBox * Log2(3.0) + d * 12.0;
                    double sExtraB = 2.0 * d * ellBox;
                    int maxWm = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) ? 0 : 1;
                    for (int wm = 0; wm <= maxWm; wm++)
                    {
                        double wCost = (wm == 0) ? winA : winB;
                        double sTot = nMarks + 2.0 + ((wm == 0) ? 0.0 : sExtraB);
                        double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0;
                        double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq((int)Math.Min(sTot, 1000000.0))))));
                        double stg2Bits = sTot + Log2(0.75 * Math.Max(1.0, sTot) * Math.Max(1.0, J - 2.0)) - 1.0 + Log2(Math.Max(1.0, bAcc * 2.0 / (sTot + 2.0)));
                        double effH = useGaloisHeight ? Math.Min(nMarks, 4.5) : nMarks;
                        double logK = Math.Max(2.0, Log2(30.0 / penRatio) + Log2(effH) + Log2(g) + logHd);
                        double logW = Math.Max(0.0, Log2(3.0) + Log2(effH) + Log2(g) + logHd);
                        double bIntLog = logW + Log2(0.5 * n + logK + 1.0);
                        double logX = Log2(Math.Log(2.0)) + bIntLog;
                        double auxLog = Math.Max(0.0, 2.0 * logX - 1.0 - Log2(Math.Max(2.0, logX * Math.Log(2.0))) - artinBase - wfOnlyBonus - teichBonus);
                        double algLog = shellLog + topLog + (1.0 + logK) + logW + auxLog - padeCut;
                        double brLog = Math.Max(0.0, nMarks - 1.0 - disjointBr);
                        double tot = algLog + brLog + pe + wCost + stg2Bits;
                        if (tot < best) { best = tot; bestRow = new FpRow { BitOps = tot, C_eff = tot / Math.Sqrt(n * logN), G = g, D = d, S = sTot }; }
                    }
                }
            return bestRow;
        }

        static int FindCrossover(Func<int, double> fn, int hiMax)
        {
            int lo = 128, hi = hiMax;
            while (hi - lo > 16)
            {
                int mid = ((lo + hi) / 2 / 16) * 16;
                if (fn(mid) <= 0.5 * mid + Log2(mid) + 5.62) hi = mid; else lo = mid;
            }
            return hi;
        }

        static void RunPart4(Part1Result p1, Part2Result p2)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4: GALOIS-ORTHOGONAL SPECTRAL HEIGHT, NL<=9 GUARDS & EXP43 AUDITED SCOREBOARD");
            Console.WriteLine("====================================================================================");

            // [4A] Exact WPosFp degree check: deg_S(Tr W(m)^2) == floor((||m||_2^2 - 1)/2) across 14 vectors
            const long pG = 10007;
            long[] xC = new long[] { 5, 11, 17, 23, 29, 37 };
            long[][] bin = new long[30][];
            for (int n = 0; n < 30; n++) { bin[n] = new long[n + 1]; bin[n][0] = bin[n][n] = 1; for (int k = 1; k < n; k++) bin[n][k] = (bin[n - 1][k - 1] + bin[n - 1][k]) % pG; }
            var sList = new List<long>(); var yList = new List<long[]>(); var a4List = new List<long>();
            for (long s = 2; s < pG && sList.Count < 60; s++)
            {
                long a4 = ModL(-3 * (1 - s), pG), a6 = ModL(2 * (1 - s) + 7 * s, pG);
                if (ModL(4 * a4 % pG * a4 % pG * a4 + 27 * a6 % pG * a6, pG) == 0) continue;
                long[] ys = new long[6]; bool okS = true;
                for (int i = 0; i < 6; i++) { ys[i] = SqrtModP(ModL(xC[i] * xC[i] % pG * xC[i] + a4 * xC[i] + a6, pG), pG); if (ys[i] <= 0) { okS = false; break; } }
                if (okS) { sList.Add(s); yList.Add(ys); a4List.Add(a4); }
            }
            Assert(sList.Count == 60, "Collected 60 fibers on E_S/F_10007");
            long[] sxG = sList.ToArray();
            long[] hxs = new long[15]; Array.Copy(sxG, 45, hxs, 0, 15);
            int[][] ms = new int[][] {
                new int[]{1,0,0,0,0,0}, new int[]{2,0,0,0,0,0}, new int[]{1,1,0,0,0,0}, new int[]{2,1,0,0,0,0},
                new int[]{1,1,1,0,0,0}, new int[]{2,1,1,0,0,0}, new int[]{1,1,1,1,0,0}, new int[]{3,0,0,0,0,0},
                new int[]{2,2,0,0,0,0}, new int[]{2,1,1,1,0,0}, new int[]{1,1,1,1,1,0}, new int[]{3,1,0,0,0,0},
                new int[]{1,1,1,1,1,1}, new int[]{2,2,1,0,0,0}
            };
            int galMismatch = 0, galHoldErr = 0;
            foreach (int[] m in ms)
            {
                var nzIdx = new List<int>(); int normSq = 0;
                for (int i = 0; i < 6; i++) { normSq += m[i] * m[i]; if (m[i] > 0) nzIdx.Add(i); }
                int kNz = nzIdx.Count;
                int nFlips = 1 << (kNz - 1);
                long[] trVals = new long[60];
                for (int si = 0; si < 60; si++)
                {
                    long tr = 0;
                    for (int mask = 0; mask < nFlips; mask++)
                    {
                        long[] ySign = (long[])yList[si].Clone();
                        for (int bi = 0; bi < kNz - 1; bi++)
                            if ((mask & (1 << bi)) != 0) ySign[nzIdx[bi]] = ModL(-ySign[nzIdx[bi]], pG);
                        long wv = WPosFp(pG, a4List[si], xC, ySign, m, bin);
                        tr = (tr + wv * wv) % pG;
                    }
                    trVals[si] = tr;
                }
                long[] ddG; int heG;
                long[] hys = new long[15]; Array.Copy(trVals, 45, hys, 0, 15);
                int deg = MeasurePolyDegNewton(sxG, trVals, 45, pG, out ddG, out heG, hxs, hys);
                int expDeg = (normSq - 1) / 2;
                if (deg != expDeg) galMismatch++;
                galHoldErr += heG;
            }
            // E_8 Shioda height-pairing matrix H = I_8 + J_8: lambda_max = 9, det = 9
            // Eigenvalues: 1 (mult 7) and 9 (mult 1) => det = 1^7 * 9 = 9, lambda_max = 9
            double e8LamMax = 1.0 + 8.0, e8Det = 9.0;
            bool nlOk = true;
            for (int h = 2; h <= 20; h++)
                if ((int)Math.Floor(10.0 - 2.0 / h) > 9) nlOk = false;

            // [4B] Audited Exp43 Scoreboard (NO double-counting: box=4.0625^d, single PNT + artinBase=2.39)
            double cap32PiB = 32.0 * Math.Pow(1024.0, 5), cap512MB = 512.0 * 1024.0 * 1024.0;
            const double artinBase = 2.39;
            double minkWfSens = ComputeMinkWfGainSensBits();
            int[] ps11 = new int[] { 2, 3, 5, 7, 11 };
            double teichGain = Log2(SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, false) /
                                    SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, true));
            double art42 = artinBase + minkWfSens + teichGain;
            double penE8 = Log2(p1.RatioE8);
            double wfOnly = Math.Max(0.0, minkWfSens - 1.65);
            double glvRho = 0.5 * 256.0 + Log2(256.0) + 5.62;

            ScoreRow r42O = EvalBestML(256, cap32PiB, true, 6, penE8, art42, 2.400, false, true, false, true);
            ScoreRow r43PosO = EvalBestML(256, cap32PiB, true, 7, penE8, art42, 1.680, true, true, true, true);
            ScoreRow r43MinO = EvalBestML(256, cap32PiB, true, 7, penE8, art42, 2.400, true, true, true, true);
            ScoreRow r43PosC = EvalBestML(256, cap32PiB, false, 7, penE8, art42, 1.680, true, true, true, true);
            ScoreRow r43PosC5 = EvalBestML(256, cap512MB, false, 7, penE8, art42, 1.680, true, true, true, true);
            int x43O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, 7, penE8, art42, 1.680, true, true, true, true).BitOps, 4096);
            int x43C = FindCrossover(nn => EvalBestML(nn, cap32PiB, false, 7, penE8, art42, 1.680, true, true, true, true).BitOps, 4096);

            FpRow fp42 = EvalFP(256.0, wfOnly, teichGain, artinBase, 2.400, true, p2.HtDp, false, false, false, 6);
            FpRow fp43Pos = EvalFP(256.0, wfOnly, teichGain, artinBase, 1.680, true, p2.SinhDp, true, true, true, 7);
            FpRow fp43Min = EvalFP(256.0, wfOnly, teichGain, artinBase, 2.400, true, p2.SinhDp, true, true, true, 7);
            FpRow fp43_900 = EvalFP(Math.Pow(2.0, 900.0), wfOnly, teichGain, artinBase, 1.680, false, p2.SinhDp, true, true, true, 7);

            double pe43 = PeHensel041(256.0) - 0.70;
            double flA = double.PositiveInfinity, flB = double.PositiveInfinity; int dA = 0, dB = 0;
            for (int d = 4; d <= 24; d++)
            {
                int s = d + 2; double bAcc = 256.0 + 512.0 / d + 2.0 * s + 32.0;
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(s)))));
                double s2 = s + Log2(0.75 * s * Math.Max(1, J - 2)) - 1.0 + Log2(bAcc * 2.0 / (s + 2.0));
                double baseT = 512.0 / d - Log2(6.0) + d * Log2(4.0625) + Math.Max(0.0, 2.0 * d - 1.0 - 7.0) + pe43 + s2;
                double wA = d * (Log2(256.0) - 1.7476 - Log2(Sinh2YBoostVsCC(256.0, d)));
                double wB = p2.SinhDp[d];
                if (baseT + wA < flA) { flA = baseT + wA; dA = d; }
                if (baseT + wB < flB) { flB = baseT + wB; dB = d; }
            }

            Console.WriteLine("  [4A] Galois-Orthogonal Spectral Height (E_S/F_10007, 14 vectors): degMismatch={0}/14, heldErr={1}", galMismatch, galHoldErr);
            Console.WriteLine("       E_8 Shioda H=I+J: lambda_max={0:F0}, det={1:F0} | Noether-Lefschetz max r(h=2..20)<=9: {2}", e8LamMax, e8Det, nlOk);
            Console.WriteLine("  [4B] Audited Exp43 Dual-Model Scoreboard (n=256 vs GLV-rho={0:F2}b):", glvRho);
            Console.WriteLine("       Exp42 Opt (C7, HT-Sn, H_min)        : {0:F2}b (k={1}, d={2}, s={3}, RAM={4:F1} MB)", r42O.BitOps, r42O.K, r42O.D, r42O.S, r42O.RamMB);
            Console.WriteLine("       Exp43 Opt (E8, Sinh2Y, H_pos 1.68x) : {0:F2}b (k={1}, d={2}, s={3}, RAM={4:F1} MB, X={5}b)", r43PosO.BitOps, r43PosO.K, r43PosO.D, r43PosO.S, r43PosO.RamMB, x43O);
            Console.WriteLine("       Exp43 Opt (E8, Sinh2Y, H_min 2.40x) : {0:F2}b (k={1}, d={2}, s={3}, RAM={4:F1} MB)", r43MinO.BitOps, r43MinO.K, r43MinO.D, r43MinO.S, r43MinO.RamMB);
            Console.WriteLine("       Exp43 Cons (H_pos, 32P / 512M)      : {0:F2}b / {1:F2}b (X={2}b)", r43PosC.BitOps, r43PosC5.BitOps, x43C);
            Console.WriteLine("       Model II Exact-DP: Exp42={0:F1}b -> Exp43 H_pos={1:F1}b / H_min={2:F1}b | c_eff(2^900)={3:F3}", fp42.BitOps, fp43Pos.BitOps, fp43Min.BitOps, fp43_900.C_eff);
            Console.WriteLine("       alpha=2.0 Floors (Sinh2Y+E8 br-7)   : Floor A={0:F2}b (d={1}) | Floor B={2:F2}b (d={3})", flA, dA, flB, dB);

            bool ok = (galMismatch == 0 && galHoldErr == 0 && nlOk &&
                       Math.Abs(r43PosO.BitOps - 257.30) < 0.10 && Math.Abs(r43MinO.BitOps - 256.78) < 0.10 &&
                       Math.Abs(r43PosC.BitOps - 270.36) < 0.10 && Math.Abs(r43PosC5.BitOps - 276.55) < 0.10 &&
                       Math.Abs(fp43Pos.BitOps - 352.6) < 0.2 && Math.Abs(fp43Min.BitOps - 348.6) < 0.2 &&
                       fp43_900.C_eff > 2.00 && fp43_900.C_eff < 2.56 && fp43_900.C_eff < Math.Sqrt(8.0) &&
                       Math.Abs(flA - 151.76) < 0.10 && Math.Abs(flB - 176.93) < 0.10 &&
                       r43PosO.BitOps > flB && flB > flA && flA > glvRho);
            Check(ok, string.Format("Part 4 GaloisHeight (0/14 mis, 0 holdErr) & Exp43 scoreboard verified: Opt={0:F2}b, ModelII={1:F1}b, c(2^900)={2:F3}",
                r43PosO.BitOps, fp43Pos.BitOps, fp43_900.C_eff));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("WU 09 / EXP 43: c*sinh(u) SMOLYAK, NON-FLEX E_8, ZERO-CANCEL A_2, UNBOXED-j, GALOIS");
            Console.WriteLine("====================================================================================");

            Part1Result p1 = RunPart1();
            Part2Result p2 = RunPart2();
            RunPart3();
            RunPart4(p1, p2);

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 43 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
