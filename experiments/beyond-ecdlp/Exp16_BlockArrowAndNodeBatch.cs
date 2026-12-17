// Exp16_BlockArrowAndNodeBatch.cs
// Sprint Exp16:
//   Part A (Attacking c = 2.000):
//     A.1) Genuine nodal-to-elliptic Tate polynomial deformation over F_103[S]:
//          Exact division polynomials psi_m(S) (m = 3..10), quadratic degree Theta(m^2),
//          exact [m]P_1 check at S = 1, and Lagrange recovery vs N <= deg aliasing failure.
//     A.2) Genuine Tate node-by-frequency matrix G[lam_k, r] SVD / rank audit
//          (p = 103, ell in {257, 769}, s = 4, N = 32 nodes x M = 32 radial freqs, P_rad = 64)
//          plus exact bilinear rank-R factoring verification.
//     A.3) Regrouping conservation (Y, d) -> (Y^(1/r), r*d), ungrouped g = 1 blowup,
//          and generalized (delta, beta) master-rate ladder at q = 2^256.
//   Part B (Attacking Hidden Work D_*):
//     B.1) Exact Block-Arrow Partial-Siegel decoupling engine (SiegelReduceBranchWithTrace),
//          7/7 exactness checks (< 1e-12 vs dense ThmC+ & Direct), global Siegel fill-in vs
//          0% branch-to-branch coupling, modular hub-coset decoupling, live scaling through S = 26,
//          and honest wide modular (m = 65537, b_req = 128) comparisons at s0 = 2 and s0 = 4.
//     B.2) Exact joint finite-n optimizer for n in {256, 384, 521} vs Pollard's rho.
//     B.3) Precision-tightened Primal saddle-ellipsoid vs ThmC+ crossover (b_req <= 4*s).

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;

namespace GlvNetFwhtResearch
{
    static class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static long ModLong(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long PowMod(long b, long e, long mod)
        {
            long res = 1 % mod;
            b = ModLong(b, mod);
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % mod;
                b = (b * b) % mod;
                e >>= 1;
            }
            return res;
        }

        static long InvModGcd(long a, long m)
        {
            long t = 0, newT = 1, r = m, newR = ModLong(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, "Not invertible: " + a + " mod " + m);
            return t < 0 ? t + m : t;
        }

        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        static int Parity(int x)
        {
            int p = 0;
            while (x != 0) { p ^= (x & 1); x >>= 1; }
            return p;
        }

        static string FormatBytes(double bytes)
        {
            string[] u = { "B", "KB", "MB", "GB", "TB", "PB" };
            int idx = 0;
            while (bytes >= 1024.0 && idx < u.Length - 1) { bytes /= 1024.0; idx++; }
            return string.Format(CultureInfo.InvariantCulture, "{0:F2} {1}", bytes, u[idx]);
        }

        // =====================================================================
        // Elliptic Curve mod p & Variable-Degree Polynomial Arithmetic mod p
        // =====================================================================

        struct EcPoint
        {
            public bool Inf;
            public long X;
            public long Y;
        }

        static EcPoint EcAdd(EcPoint P1, EcPoint P2, long p, long a4, long a6)
        {
            if (P1.Inf) return P2;
            if (P2.Inf) return P1;
            if (P1.X == P2.X)
            {
                if (ModLong(P1.Y + P2.Y, p) == 0)
                    return new EcPoint { Inf = true, X = 0, Y = 0 };
                long num = ModLong(3 * P1.X * P1.X + a4, p);
                long den = InvModGcd(2 * P1.Y, p);
                long lam = (num * den) % p;
                long xr = ModLong(lam * lam - 2 * P1.X, p);
                long yr = ModLong(lam * (P1.X - xr) - P1.Y, p);
                return new EcPoint { Inf = false, X = xr, Y = yr };
            }
            else
            {
                long lam = ModLong(P2.Y - P1.Y, p) * InvModGcd(ModLong(P2.X - P1.X, p), p) % p;
                long xr = ModLong(lam * lam - P1.X - P2.X, p);
                long yr = ModLong(lam * (P1.X - xr) - P1.Y, p);
                return new EcPoint { Inf = false, X = xr, Y = yr };
            }
        }

        static EcPoint EcMul(long k, EcPoint P, long p, long a4, long a6)
        {
            EcPoint res = new EcPoint { Inf = true, X = 0, Y = 0 };
            EcPoint cur = P;
            while (k > 0)
            {
                if ((k & 1) == 1) res = EcAdd(res, cur, p, a4, a6);
                cur = EcAdd(cur, cur, p, a4, a6);
                k >>= 1;
            }
            return res;
        }

        static long[] PolyTrim(long[] a, long p)
        {
            int n = a.Length;
            while (n > 1 && ModLong(a[n - 1], p) == 0) n--;
            long[] res = new long[n];
            for (int i = 0; i < n; i++) res[i] = ModLong(a[i], p);
            return res;
        }

        static int PolyDeg(long[] a, long p)
        {
            for (int i = a.Length - 1; i >= 0; i--)
                if (ModLong(a[i], p) != 0) return i;
            return -1;
        }

        static long[] PolyAdd(long[] a, long[] b, long p)
        {
            int n = Math.Max(a.Length, b.Length);
            long[] r = new long[n];
            for (int i = 0; i < n; i++)
            {
                long av = (i < a.Length) ? a[i] : 0;
                long bv = (i < b.Length) ? b[i] : 0;
                r[i] = ModLong(av + bv, p);
            }
            return PolyTrim(r, p);
        }

        static long[] PolySub(long[] a, long[] b, long p)
        {
            int n = Math.Max(a.Length, b.Length);
            long[] r = new long[n];
            for (int i = 0; i < n; i++)
            {
                long av = (i < a.Length) ? a[i] : 0;
                long bv = (i < b.Length) ? b[i] : 0;
                r[i] = ModLong(av - bv, p);
            }
            return PolyTrim(r, p);
        }

        static long[] PolyScale(long[] a, long c, long p)
        {
            long cm = ModLong(c, p);
            long[] r = new long[a.Length];
            for (int i = 0; i < a.Length; i++) r[i] = (ModLong(a[i], p) * cm) % p;
            return PolyTrim(r, p);
        }

        static long[] PolyMul(long[] a, long[] b, long p)
        {
            long[] r = new long[a.Length + b.Length - 1];
            for (int i = 0; i < a.Length; i++)
            {
                long ai = ModLong(a[i], p);
                if (ai == 0) continue;
                for (int j = 0; j < b.Length; j++)
                    r[i + j] = (r[i + j] + ai * ModLong(b[j], p)) % p;
            }
            return PolyTrim(r, p);
        }

        static long[] PolyPow(long[] a, int e, long p)
        {
            long[] res = new long[] { 1 };
            long[] cur = PolyTrim(a, p);
            while (e > 0)
            {
                if ((e & 1) == 1) res = PolyMul(res, cur, p);
                cur = PolyMul(cur, cur, p);
                e >>= 1;
            }
            return res;
        }

        static long PolyEval(long[] a, long x, long p)
        {
            long xm = ModLong(x, p);
            long acc = 0;
            for (int i = a.Length - 1; i >= 0; i--)
                acc = (acc * xm + ModLong(a[i], p)) % p;
            return acc;
        }

        // =====================================================================
        // Truncated Power Series Ring F_p[[t]]/(t^K) (from Exp5_MacroAttack.cs)
        // =====================================================================

        class SeriesRing
        {
            public readonly long P;
            public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long Mod(long x) { long r = x % P; return r < 0 ? r + P : r; }
            public long InvScalar(long a) { return InvModGcd(a, P); }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = Mod(c); return r; }
            public long[] Linear(long c0, long c1) { long[] r = new long[K]; r[0] = Mod(c0); if (K > 1) r[1] = Mod(c1); return r; }
            public long[] Quad(long c0, long c1, long c2) { long[] r = new long[K]; r[0] = Mod(c0); if (K > 1) r[1] = Mod(c1); if (K > 2) r[2] = Mod(c2); return r; }
            public long[] Clone(long[] a) { long[] r = new long[K]; Array.Copy(a, r, K); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = Mod(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = Mod(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
            public long[] Mul(long[] a, long[] b)
            {
                long[] r = new long[K];
                for (int i = 0; i < K; i++) { if (a[i] == 0) continue; for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P; }
                return r;
            }
            public long[] Inv(long[] a)
            {
                Assert(a[0] != 0, "Series not invertible mod " + P);
                long inv0 = InvScalar(a[0]);
                long[] g = new long[K]; g[0] = inv0;
                for (int n = 1; n < K; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P; g[n] = Mod(-inv0 * acc); }
                return g;
            }
            public long[] Compose(long[] f, long[] g)
            {
                Assert(g[0] == 0, "Compose requires g[0] == 0");
                long[] res = Const(f[0]), gPow = Const(1);
                for (int i = 1; i < K; i++) { gPow = Mul(gPow, g); if (f[i] != 0) for (int j = i; j < K; j++) res[j] = (res[j] + f[i] * gPow[j]) % P; }
                return res;
            }
            public long[] Revert(long[] t)
            {
                Assert(t[0] == 0 && t[1] != 0, "Revert requires t[0]==0, t[1]!=0");
                long inv1 = InvScalar(t[1]); long[] s = new long[K]; s[1] = inv1;
                for (int d = 2; d < K; d++) { long[] comp = Compose(t, s); long err = comp[d]; if (err != 0) s[d] = Mod(s[d] - err * inv1); }
                return s;
            }
            public bool Equal(long[] a, long[] b) { for (int i = 0; i < K; i++) if (Mod(a[i] - b[i]) != 0) return false; return true; }
            public long EvalAt(long[] poly, long x) { long xm = Mod(x), acc = 0; for (int i = K - 1; i >= 0; i--) acc = (acc * xm + Mod(poly[i])) % P; return acc; }
        }

        static void BuildTateCurveSeries(SeriesRing R, out long[] A4, out long[] A6)
        {
            int K = R.K;
            long[] s3 = R.Zero();
            for (int m = 1; m < K; m++)
            {
                long sig3 = 0;
                for (int d = 1; d <= m; d++) if (m % d == 0) sig3 += (long)d * d * d;
                s3[m] = R.Mod(sig3);
            }
            A4 = R.Scale(s3, -5);
            A6 = R.Zero();
            for (int m = 1; m < K; m++)
            {
                long coeff = 0;
                for (int d = 1; d <= m; d++)
                    if (m % d == 0) { long d3 = (long)d * d * d; coeff += (5 * d3 + 7 * d3 * d * d) / 12; }
                A6[m] = R.Mod(-coeff);
            }
        }

        static void Solve5EqSystem(SeriesRing R, long[] a1, long[] a2, long[] a3, long[] a4, long[] a6, long[] A4, long[] A6,
            out long[] gamma, out long[] w, out long[] r, out long[] z, out long[] t)
        {
            gamma = R.Const(1); w = R.Zero(); r = R.Zero(); z = R.Zero(); t = R.Zero();
            for (int d = 1; d < R.K; d++)
            {
                long[] f1 = R.Sub(R.Add(a1, R.Scale(w, 2)), gamma);
                long[] f2 = R.Sub(R.Add(R.Sub(a2, R.Mul(a1, w)), R.Scale(r, 3)), R.Mul(w, w));
                long[] f3 = R.Add(R.Add(a3, R.Mul(a1, r)), R.Scale(z, 2));
                long[] A4t = R.Compose(A4, t), A6t = R.Compose(A6, t);
                long[] g2 = R.Mul(gamma, gamma), g4 = R.Mul(g2, g2), g6 = R.Mul(g4, g2);
                long[] f4 = R.Add(a4, R.Scale(R.Mul(a2, r), 2));
                f4 = R.Add(f4, R.Scale(R.Mul(r, r), 3));
                f4 = R.Sub(f4, R.Mul(w, a3));
                f4 = R.Sub(f4, R.Mul(a1, R.Add(z, R.Mul(r, w))));
                f4 = R.Sub(f4, R.Scale(R.Mul(w, z), 2));
                f4 = R.Sub(f4, R.Mul(g4, A4t));
                long[] r2 = R.Mul(r, r);
                long[] f5 = R.Add(a6, R.Mul(a4, r));
                f5 = R.Add(f5, R.Mul(a2, r2));
                f5 = R.Add(f5, R.Mul(r2, r));
                f5 = R.Sub(f5, R.Mul(a3, z));
                f5 = R.Sub(f5, R.Mul(a1, R.Mul(r, z)));
                f5 = R.Sub(f5, R.Mul(z, z));
                f5 = R.Sub(f5, R.Mul(g6, A6t));
                long e1 = f1[d], e2 = f2[d], e3 = f3[d], e4 = f4[d], e5 = f5[d];
                long dt = R.Mod(-e5), dz = R.Mod(e4 + 5 * dt), dr = R.Mod(-e3 - 2 * dz), dw = R.Mod(e2 + 3 * dr), dgam = R.Mod(e1 + 2 * dw);
                t[d] = R.Mod(t[d] + dt); z[d] = R.Mod(z[d] + dz); r[d] = R.Mod(r[d] + dr); w[d] = R.Mod(w[d] + dw); gamma[d] = R.Mod(gamma[d] + dgam);
            }
        }

        static long[] EvalTateX(SeriesRing R, long[] U)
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

        static long[] SolveUSeries(SeriesRing R, long u0, long[] Xt)
        {
            long oneMinus = R.Mod(1 - u0), onePlus = R.Mod(1 + u0);
            long deriv = R.Mod(onePlus * R.InvScalar(R.Mod(oneMinus * oneMinus * oneMinus)));
            long invDeriv = R.InvScalar(deriv);
            long[] U = R.Const(u0);
            for (int d = 1; d < R.K; d++)
            {
                long[] curX = EvalTateX(R, U);
                long err = R.Mod(curX[d] - Xt[d]);
                if (err != 0) U[d] = R.Mod(U[d] - err * invDeriv);
            }
            return U;
        }

        static long[] HenselYOnES(SeriesRing R, long[] a1, long[] a2, long[] a3, long[] a4, long[] a6, long[] xS, long y0)
        {
            long[] yS = R.Const(y0);
            long invFy0 = R.InvScalar(R.Mod(2 * y0 + a1[0] * xS[0] + a3[0]));
            long[] x2 = R.Mul(xS, xS), x3 = R.Mul(x2, xS);
            long[] rhs = R.Add(R.Add(x3, R.Mul(a2, x2)), R.Add(R.Mul(a4, xS), a6));
            long[] linY = R.Add(R.Mul(a1, xS), a3);
            for (int d = 1; d < R.K; d++)
            {
                long[] lhs = R.Add(R.Mul(yS, yS), R.Mul(linY, yS));
                long err = R.Mod(lhs[d] - rhs[d]);
                if (err != 0) yS[d] = R.Mod(yS[d] - err * invFy0);
            }
            return yS;
        }

        static long[] EvalThetaSeries(SeriesRing Rell, long[] Uell)
        {
            int K = Rell.K;
            long[] Uinv = Rell.Inv(Uell), theta = Rell.Sub(Rell.Const(1), Uell);
            for (int n = 1; n < K; n++)
            {
                long[] tnU = Rell.Zero(), tnUinv = Rell.Zero(), tn = Rell.Zero(); tn[n] = 1;
                for (int j = 0; n + j < K; j++) { tnU[n + j] = Uell[j]; tnUinv[n + j] = Uinv[j]; }
                long[] num1 = Rell.Sub(Rell.Const(1), tnU), num2 = Rell.Sub(Rell.Const(1), tnUinv), den1 = Rell.Sub(Rell.Const(1), tn);
                theta = Rell.Mul(theta, Rell.Mul(Rell.Mul(num1, num2), Rell.Inv(Rell.Mul(den1, den1))));
            }
            return theta;
        }

        static int[] BuildDlogTable(long ell, out long primRoot)
        {
            long phi = ell - 1, tmp = phi;
            List<long> facs = new List<long>();
            for (long d = 2; d * d <= tmp; d++) if (tmp % d == 0) { facs.Add(d); while (tmp % d == 0) tmp /= d; }
            if (tmp > 1) facs.Add(tmp);
            primRoot = 2;
            while (primRoot < ell)
            {
                bool ok = true;
                for (int i = 0; i < facs.Count; i++) if (PowMod(primRoot, phi / facs[i], ell) == 1) { ok = false; break; }
                if (ok) break;
                primRoot++;
            }
            int[] dlog = new int[ell]; for (int i = 0; i < ell; i++) dlog[i] = -1;
            long cur = 1; for (int k = 0; k < ell - 1; k++) { dlog[cur] = k; cur = (cur * primRoot) % ell; }
            return dlog;
        }

        // =====================================================================
        // Linear Algebra, SiegelReduce, Theorem C+, & Branch-Trace Partial Siegel
        // =====================================================================

        static double[,] CholeskyLower(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j <= i; j++)
                {
                    double sum = M[i, j];
                    for (int k = 0; k < j; k++) sum -= L[i, k] * L[j, k];
                    if (i == j) { if (sum <= 1e-15) throw new Exception("Matrix not PD: diag=" + sum); L[i, j] = Math.Sqrt(sum); }
                    else L[i, j] = sum / L[j, j];
                }
            return L;
        }

        static double[,] InvertRealMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n], inv = new double[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = 1.0; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            det = 1.0;
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Math.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Math.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                if (best < 1e-15) throw new Exception("Singular real matrix");
                if (piv != col)
                {
                    det = -det;
                    for (int c = 0; c < n; c++) { double t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1; double t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2; }
                }
                double diag = a[col, col]; det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue; double f = a[r, col];
                    if (Math.Abs(f) > 0.0) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static void RealJacobiEigsWithVecs(double[,] M, out double[] evals, out double[,] V)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n]; V = new double[n, n];
            for (int i = 0; i < n; i++) { V[i, i] = 1.0; a[i, i] = M[i, i]; for (int j = i + 1; j < n; j++) { double s = 0.5 * (M[i, j] + M[j, i]); a[i, j] = s; a[j, i] = s; } }
            for (int sweep = 0; sweep < 80; sweep++)
            {
                double maxOff = 0.0;
                for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) maxOff = Math.Max(maxOff, Math.Abs(a[p, q]));
                if (maxOff < 1e-14) break;
                for (int p = 0; p < n; p++)
                    for (int q = p + 1; q < n; q++)
                    {
                        double g = a[p, q]; if (Math.Abs(g) < 1e-15) continue;
                        double d = 0.5 * (a[q, q] - a[p, p]);
                        double t = (d >= 0.0) ? g / (d + Math.Sqrt(d * d + g * g)) : -g / (-d + Math.Sqrt(d * d + g * g));
                        double c = 1.0 / Math.Sqrt(1.0 + t * t), s = c * t, app = a[p, p], aqq = a[q, q];
                        for (int k = 0; k < n; k++)
                        {
                            if (k != p && k != q) { double akp = a[k, p], akq = a[k, q]; a[k, p] = a[p, k] = c * akp - s * akq; a[k, q] = a[q, k] = s * akp + c * akq; }
                            double vkp = V[k, p], vkq = V[k, q]; V[k, p] = c * vkp - s * vkq; V[k, q] = s * vkp + c * vkq;
                        }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            evals = new double[n]; for (int i = 0; i < n; i++) evals[i] = a[i, i];
        }

        static double[] RealJacobiEigs(double[,] M)
        {
            double[] evals; double[,] V;
            RealJacobiEigsWithVecs(M, out evals, out V);
            Array.Sort(evals);
            return evals;
        }

        // Exact Hermitian n x n singular values from G[N, M] via 2M x 2M real symmetric embedding [[R, -J], [J, R]] of H = G^* G
        static double[] ComplexSingularValuesDescending(Complex[,] G)
        {
            int N = G.GetLength(0), M = G.GetLength(1);
            double[,] Hemb = new double[2 * M, 2 * M];
            for (int r1 = 0; r1 < M; r1++)
                for (int r2 = r1; r2 < M; r2++)
                {
                    Complex dot = Complex.Zero;
                    for (int k = 0; k < N; k++) dot += Complex.Conjugate(G[k, r1]) * G[k, r2];
                    double re = dot.Real, im = dot.Imaginary;
                    Hemb[r1, r2] = re; Hemb[r2, r1] = re;
                    Hemb[M + r1, M + r2] = re; Hemb[M + r2, M + r1] = re;
                    Hemb[r1, M + r2] = -im; Hemb[M + r2, r1] = -im;
                    Hemb[M + r1, r2] = im; Hemb[r2, M + r1] = im;
                }
            double[] e2 = RealJacobiEigs(Hemb);
            Array.Reverse(e2);
            double[] sv = new double[M];
            for (int i = 0; i < M; i++)
            {
                double lam = 0.5 * (e2[2 * i] + e2[2 * i + 1]);
                Assert(Math.Abs(e2[2 * i] - e2[2 * i + 1]) <= 1e-8 * Math.Max(1.0, Math.Abs(lam)), "Hermitian multiplicity mismatch");
                sv[i] = Math.Sqrt(Math.Max(0.0, lam));
            }
            return sv;
        }

        static Complex[,] InvertComplexMatrix(Complex[,] M, out Complex det)
        {
            int n = M.GetLength(0);
            Complex[,] a = new Complex[n, n], inv = new Complex[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = Complex.One; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            det = Complex.One;
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Complex.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Complex.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                if (best < 1e-15) throw new Exception("Singular complex matrix");
                if (piv != col)
                {
                    det = -det;
                    for (int c = 0; c < n; c++) { Complex t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1; Complex t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2; }
                }
                Complex diag = a[col, col]; det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue; Complex f = a[r, col];
                    if (f != Complex.Zero) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double[] ForwardSubLower(double[,] L, double[] b)
        {
            int n = b.Length; double[] x = new double[n];
            for (int i = 0; i < n; i++) { double s = b[i]; for (int k = 0; k < i; k++) s -= L[i, k] * x[k]; x[i] = s / L[i, i]; }
            return x;
        }

        static Complex BranchFreeLogDetNegIOmega(double[,] X11, double[,] Y11)
        {
            int k = X11.GetLength(0); double[,] L = CholeskyLower(Y11);
            double logDetY = 0.0; for (int i = 0; i < k; i++) logDetY += 2.0 * Math.Log(L[i, i]);
            double[,] T = new double[k, k], M = new double[k, k]; double[] col = new double[k];
            for (int j = 0; j < k; j++) { for (int i = 0; i < k; i++) col[i] = X11[i, j]; double[] s = ForwardSubLower(L, col); for (int i = 0; i < k; i++) T[i, j] = s[i]; }
            for (int i = 0; i < k; i++) { for (int j = 0; j < k; j++) col[j] = T[i, j]; double[] s = ForwardSubLower(L, col); for (int j = 0; j < k; j++) M[i, j] = s[j]; }
            double[] mus = RealJacobiEigs(M);
            Complex acc = new Complex(logDetY, 0.0); for (int j = 0; j < k; j++) acc += Complex.Log(new Complex(1.0, -mus[j]));
            return acc;
        }

        static long[,] BuildUnimodularBasisFromVector(long[] v)
        {
            int len = v.Length; long[] w = (long[])v.Clone(); long[,] T = new long[len, len];
            for (int i = 0; i < len; i++) T[i, i] = 1;
            for (int r = len - 1; r >= 1; r--)
                while (w[r] != 0)
                {
                    if (w[r - 1] == 0 || Math.Abs(w[r - 1]) > Math.Abs(w[r]))
                    {
                        long tw = w[r - 1]; w[r - 1] = w[r]; w[r] = tw;
                        for (int i = 0; i < len; i++) { long tc = T[i, r - 1]; T[i, r - 1] = T[i, r]; T[i, r] = tc; }
                    }
                    if (w[r] != 0) { long q = w[r] / w[r - 1]; w[r] -= q * w[r - 1]; for (int i = 0; i < len; i++) T[i, r - 1] += q * T[i, r]; }
                }
            if (w[0] < 0) for (int i = 0; i < len; i++) T[i, 0] = -T[i, 0];
            return T;
        }

        static bool EnumShortestProjected(double[,] R, double initBound2, int maxNodes, out long[] bestVec, out double bestNorm2)
        {
            int len = R.GetLength(0); double curBest2 = initBound2; bestVec = null; int nodes = 0; bool found = false;
            long[] bestTmp = new long[len], x = new long[len];
            Action<int, double> dfs = null;
            dfs = delegate(int level, double partial2)
            {
                if (nodes >= maxNodes) return; nodes++;
                double s = 0.0; for (int j = level + 1; j < len; j++) s += R[level, j] * x[j];
                double rii = R[level, level], rem = curBest2 - partial2;
                if (rem <= 0.0 || rii < 1e-12) return;
                double center = -s / rii, rad = Math.Min(Math.Sqrt(rem) / rii, 100000.0);
                long lo = (long)Math.Ceiling(center - rad - 1e-12), hi = (long)Math.Floor(center + rad + 1e-12);
                bool allHighZero = true; for (int j = level + 1; j < len; j++) if (x[j] != 0) { allHighZero = false; break; }
                if (allHighZero && lo < 0) lo = 0; if (lo > hi) return;
                long x0 = Math.Max(lo, Math.Min(hi, (long)Math.Round(center)));
                long maxStep = Math.Min(20000L, Math.Max(Math.Abs(hi - x0), Math.Abs(x0 - lo)) + 1);
                int dir = (center >= x0) ? 1 : -1; long stepOps = 0;
                for (long step = 0; step <= 2 * maxStep; step++)
                {
                    if (++stepOps > 40000 || nodes >= maxNodes) break;
                    long cand = (step == 0) ? x0 : (((step & 1) == 1) ? (x0 + dir * ((step + 1) >> 1)) : (x0 - dir * ((step + 1) >> 1)));
                    if (cand < lo || cand > hi) continue;
                    x[level] = cand; double diff = rii * cand + s, nextP2 = partial2 + diff * diff;
                    if (nextP2 < curBest2)
                    {
                        if (level == 0) { bool nz = false; for (int j = 0; j < len; j++) if (x[j] != 0) { nz = true; break; } if (nz) { curBest2 = nextP2; for (int j = 0; j < len; j++) bestTmp[j] = x[j]; found = true; } }
                        else dfs(level - 1, nextP2);
                    }
                    if (nodes >= maxNodes) break;
                }
            };
            dfs(len - 1, 0.0); bestNorm2 = curBest2; if (found) bestVec = bestTmp; return found;
        }

        static double[,] BkzSeysenReduceMetric(double[,] Y, int blockSize, int maxTours, out long maxAbsU)
        {
            int s = Y.GetLength(0); double[,] L = CholeskyLower(Y), Borig = new double[s, s], B = new double[s, s], U = new double[s, s];
            for (int r = 0; r < s; r++) { U[r, r] = 1.0; for (int c = 0; c < s; c++) { Borig[r, c] = L[c, r]; B[r, c] = Borig[r, c]; } }
            double[,] mu = new double[s, s], Bstar = new double[s, s]; double[] Bnorm = new double[s];
            Action<int> updateGS = delegate(int fromK)
            {
                for (int i = fromK; i < s; i++)
                {
                    for (int r = 0; r < s; r++) Bstar[r, i] = B[r, i];
                    for (int j = 0; j < i; j++) { double dot = 0.0; for (int r = 0; r < s; r++) dot += B[r, i] * Bstar[r, j]; mu[i, j] = dot / Bnorm[j]; for (int r = 0; r < s; r++) Bstar[r, i] -= mu[i, j] * Bstar[r, j]; }
                    double n2 = 0.0; for (int r = 0; r < s; r++) n2 += Bstar[r, i] * Bstar[r, i]; Bnorm[i] = Math.Max(1e-30, n2);
                }
            };
            Action<int> runLll = delegate(int maxIdx)
            {
                updateGS(0); int k = 1, guard = 0;
                while (k <= maxIdx && guard < 15000)
                {
                    guard++;
                    for (int j = k - 1; j >= 0; j--) { double q = Math.Round(mu[k, j]); if (q != 0.0) { for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; } updateGS(k); } }
                    if (0.99 * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1]) { for (int r = 0; r < s; r++) { double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb; double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu; } updateGS(k - 1); k = Math.Max(1, k - 1); }
                    else k++;
                }
            };
            runLll(s - 1);
            int effBeta = Math.Min(blockSize, s);
            if (effBeta >= 3)
            {
                for (int tour = 0; tour < maxTours; tour++)
                {
                    bool changed = false;
                    for (int k = 0; k <= s - 2; k++)
                    {
                        int end = Math.Min(s - 1, k + effBeta - 1), len = end - k + 1; if (len < 3) continue;
                        double[,] Rproj = new double[len, len];
                        for (int i = 0; i < len; i++) { double rii = Math.Sqrt(Bnorm[k + i]); Rproj[i, i] = rii; for (int j = i + 1; j < len; j++) Rproj[i, j] = mu[k + j, k + i] * rii; }
                        long[] v; double best2;
                        if (EnumShortestProjected(Rproj, 0.99 * Bnorm[k], 25000, out v, out best2))
                        {
                            bool isE0 = (Math.Abs(v[0]) == 1); for (int i = 1; i < len; i++) if (v[i] != 0) { isE0 = false; break; }
                            if (!isE0)
                            {
                                long g = 0; for (int i = 0; i < len; i++) g = GcdLong(g, v[i]); if (g > 1) for (int i = 0; i < len; i++) v[i] /= g;
                                long[,] T = BuildUnimodularBasisFromVector(v);
                                long maxT = 0; for (int r = 0; r < len; r++) for (int c = 0; c < len; c++) maxT = Math.Max(maxT, Math.Abs(T[r, c]));
                                if (maxT < 1000000L)
                                {
                                    double[,] Unew = new double[s, len];
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) { double au = 0.0; for (int t = 0; t < len; t++) au += U[r, k + t] * T[t, c]; Unew[r, c] = au; }
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) U[r, k + c] = Math.Round(Unew[r, c]);
                                    for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { double acc = 0.0; for (int t = 0; t < s; t++) acc += Borig[r, t] * U[t, c]; B[r, c] = acc; }
                                    runLll(end); changed = true;
                                }
                            }
                        }
                    }
                    if (!changed) break;
                }
            }
            Func<double[,]> computeCurY = delegate()
            {
                double[,] Yc = new double[s, s];
                for (int i = 0; i < s; i++) for (int j = i; j < s; j++) { double acc = 0.0; for (int r = 0; r < s; r++) acc += B[r, i] * B[r, j]; Yc[i, j] = Yc[j, i] = acc; }
                return Yc;
            };
            double[,] Ycur = computeCurY();
            double dCur; double[,] YinvS = InvertRealMatrix(Ycur, out dCur);
            double sCur = 0.0; for (int r = 0; r < s; r++) sCur += Ycur[r, r] * YinvS[r, r];
            for (int sweep = 0; sweep < Math.Min(2 * s, 12); sweep++)
            {
                bool improved = false;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        if (i == j || YinvS[i, i] < 1e-15 || Ycur[j, j] < 1e-15) continue;
                        double qOpt = 0.5 * (YinvS[i, j] / YinvS[i, i] - Ycur[i, j] / Ycur[j, j]);
                        if (Math.Abs(qOpt) > 1e6) continue;
                        long q = (long)Math.Round(qOpt); if (q == 0) continue;
                        for (int r = 0; r < s; r++) { B[r, i] += q * B[r, j]; U[r, i] += q * U[r, j]; }
                        double[,] Ytry = computeCurY(); double dTry; double[,] YinvTry = InvertRealMatrix(Ytry, out dTry);
                        double sTry = 0.0; for (int r = 0; r < s; r++) sTry += Ytry[r, r] * YinvTry[r, r];
                        if (sTry < sCur * (1.0 - 1e-9)) { Ycur = Ytry; YinvS = YinvTry; sCur = sTry; improved = true; }
                        else { for (int r = 0; r < s; r++) { B[r, i] -= q * B[r, j]; U[r, i] -= q * U[r, j]; } }
                    }
                if (!improved) break;
            }
            maxAbsU = 0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { double rnd = Math.Round(U[i, j]); U[i, j] = rnd; maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd)); }
            return U;
        }

        static void ExtractXY(int s, Complex[,] Omega, out double[,] X, out double[,] Y)
        {
            X = new double[s, s]; Y = new double[s, s];
            for (int i = 0; i < s; i++) { X[i, i] = Omega[i, i].Real; Y[i, i] = Omega[i, i].Imaginary; for (int j = i + 1; j < s; j++) { double xr = 0.5 * (Omega[i, j].Real + Omega[j, i].Real), yi = 0.5 * (Omega[i, j].Imaginary + Omega[j, i].Imaginary); X[i, j] = X[j, i] = xr; Y[i, j] = Y[j, i] = yi; Omega[i, j] = Omega[j, i] = new Complex(xr, yi); } }
        }

        static void ApplyUnimodularTransform(int s, double[,] U, Complex[,] Omega, Complex[] zeta)
        {
            Complex[,] tmp = new Complex[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += Omega[i, k] * U[k, j]; tmp[i, j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * tmp[k, j]; Omega[i, j] = Omega[j, i] = acc; }
            if (zeta != null) { Complex[] zNew = new Complex[s]; for (int i = 0; i < s; i++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * zeta[k]; zNew[i] = acc; } for (int i = 0; i < s; i++) zeta[i] = zNew[i]; }
        }

        static void ApplyKBlockPoissonInversion(int s, int k, Complex[,] Omega, Complex[] zeta, ref Complex logPref,
            out Complex[,] om11InvOut, out Complex[,] om12Out, out Complex logDetOut)
        {
            double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
            double[,] X11 = new double[k, k], Y11 = new double[k, k]; Complex[,] Om11 = new Complex[k, k];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { X11[i, j] = X[i, j]; Y11[i, j] = Y[i, j]; Om11[i, j] = Omega[i, j]; }
            Complex detOm11; Complex[,] Om11Inv = InvertComplexMatrix(Om11, out detOm11);
            Complex logDet = BranchFreeLogDetNegIOmega(X11, Y11);
            int rDim = s - k;
            Complex[,] Om12 = new Complex[k, rDim], invOm11Om12 = new Complex[k, rDim];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) Om12[i, j] = Omega[i, k + j];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex acc = Complex.Zero; for (int t = 0; t < k; t++) acc += Om11Inv[i, t] * Om12[t, j]; invOm11Om12[i, j] = acc; }
            if (zeta != null)
            {
                Complex[] zeta1Inv = new Complex[k]; for (int i = 0; i < k; i++) { Complex acc = Complex.Zero; for (int j = 0; j < k; j++) acc += Om11Inv[i, j] * zeta[j]; zeta1Inv[i] = acc; }
                Complex qZeta = Complex.Zero; for (int i = 0; i < k; i++) qZeta += zeta[i] * zeta1Inv[i];
                logPref += -0.5 * logDet - Complex.ImaginaryOne * Math.PI * qZeta;
                Complex[] newZeta = new Complex[s];
                for (int i = 0; i < k; i++) newZeta[i] = -zeta1Inv[i];
                for (int i = 0; i < rDim; i++) { Complex acc = zeta[k + i]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * zeta1Inv[t]; newZeta[k + i] = acc; }
                for (int i = 0; i < s; i++) zeta[i] = newZeta[i];
            }
            Complex[,] newOm = new Complex[s, s];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) newOm[i, j] = -0.5 * (Om11Inv[i, j] + Om11Inv[j, i]);
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex c = -invOm11Om12[i, j]; newOm[i, k + j] = newOm[k + j, i] = c; }
            for (int i = 0; i < rDim; i++) for (int j = 0; j < rDim; j++) { Complex acc = Omega[k + i, k + j]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * invOm11Om12[t, j]; newOm[k + i, k + j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex sym = 0.5 * (newOm[i, j] + newOm[j, i]); newOm[i, j] = newOm[j, i] = sym; }
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Omega[i, j] = newOm[i, j];
            om11InvOut = Om11Inv; om12Out = Om12; logDetOut = logDet;
        }

        class SiegelResult { public Complex[,] Omega; public double[,] X; public double[,] Y; public Complex[] Zeta; public double[] CenterC; public Complex LogPref; }

        static SiegelResult SiegelReduceBKZ(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length; Complex[,] Omega = new Complex[s, s]; Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++) { double aai = 0.0; for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
            double quadA = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            Complex logPref = new Complex(-Math.PI * quadA, 0.0);
            for (int iter = 0; iter < 200; iter++)
            {
                double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
                long maxAbsU; double[,] U = BkzSeysenReduceMetric(Y, Math.Min(8, s), (s <= 12) ? 3 : 2, out maxAbsU);
                if (maxAbsU > 0) ApplyUnimodularTransform(s, U, Omega, zeta);
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    long sD = -(long)Math.Round(X[i, i]); if (sD != 0) { Omega[i, i] += sD; zeta[i] -= 0.5 * sD; }
                    for (int j = i + 1; j < s; j++) { long sO = -(long)Math.Round(X[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
                }
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
                double detY; double[,] Yinv = InvertRealMatrix(Y, out detY);
                double[] nReal = new double[s]; bool anyN = false;
                for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= Yinv[i, j] * zeta[j].Imaginary; nReal[i] = Math.Round(ci); if (nReal[i] != 0.0) anyN = true; }
                if (anyN)
                {
                    Complex qOm = Complex.Zero, qZ = Complex.Zero;
                    for (int i = 0; i < s; i++) { qZ += nReal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nReal[i] * Omega[i, j] * nReal[j]; }
                    logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                    for (int i = 0; i < s; i++) { Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nReal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                }
                double bestBoost = 1.0; int bestType = 0, bestA = 0, bestB = 0;
                for (int i = 0; i < s; i++) { double m = Complex.Abs(Omega[i, i]); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 1; bestA = i; } }
                for (int k = 2; k <= s; k++) { Complex[,] O11 = new Complex[k, k]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) O11[i, j] = Omega[i, j]; Complex d11; InvertComplexMatrix(O11, out d11); double m = Complex.Abs(d11); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 2; bestA = k; } }
                for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j]; double m = Complex.Abs(d2); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 3; bestA = i; bestB = j; } }
                if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                {
                    Complex[,] dInv, dOm12; Complex dLog;
                    if (bestType == 1)
                    {
                        if (bestA != 0) { double[,] su = new double[s, s]; for (int i = 0; i < s; i++) su[i, i] = 1.0; su[0, 0] = 0.0; su[bestA, bestA] = 0.0; su[0, bestA] = 1.0; su[bestA, 0] = 1.0; ApplyUnimodularTransform(s, su, Omega, zeta); }
                        ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref, out dInv, out dOm12, out dLog); continue;
                    }
                    if (bestType == 2) { ApplyKBlockPoissonInversion(s, bestA, Omega, zeta, ref logPref, out dInv, out dOm12, out dLog); continue; }
                    double[,] sw = new double[s, s]; int[] pMap = new int[s]; pMap[0] = bestA; pMap[1] = bestB; int idxP = 2; for (int t = 0; t < s; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                    for (int col = 0; col < s; col++) sw[pMap[col], col] = 1.0; ApplyUnimodularTransform(s, sw, Omega, zeta);
                    ApplyKBlockPoissonInversion(s, 2, Omega, zeta, ref logPref, out dInv, out dOm12, out dLog); continue;
                }
                break;
            }
            double[,] Xfin, Yfin; ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++)
            {
                long sD = -(long)Math.Round(Xfin[i, i]); if (sD != 0) { Omega[i, i] += sD; zeta[i] -= 0.5 * sD; }
                for (int j = i + 1; j < s; j++) { long sO = -(long)Math.Round(Xfin[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double detYFin; double[,] YinvFin = InvertRealMatrix(Yfin, out detYFin);
            double[] centerC = new double[s]; for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; }
            double[] nFinal = new double[s]; bool anyNF = false; for (int i = 0; i < s; i++) { nFinal[i] = Math.Round(centerC[i]); if (nFinal[i] != 0.0) anyNF = true; }
            if (anyNF)
            {
                Complex qOm = Complex.Zero, qZ = Complex.Zero;
                for (int i = 0; i < s; i++) { qZ += nFinal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nFinal[i] * Omega[i, j] * nFinal[j]; }
                logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                for (int i = 0; i < s; i++) { Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nFinal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; }
            }
            return new SiegelResult { Omega = Omega, X = Xfin, Y = Yfin, Zeta = zeta, CenterC = centerC, LogPref = logPref };
        }

        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length; int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }
        static void EnumEllipsoidRec(double[,] L, double[] shift, double radSq, int idx, double accEnergy, int[] m, Action<int[], double> callback)
        {
            int s = shift.Length; double lin = 0.0;
            for (int r = idx + 1; r < s; r++) lin += L[r, idx] * (m[r] + shift[r]);
            double diag = L[idx, idx], rem = radSq - accEnergy;
            if (rem < -1e-12) return; if (rem < 0.0) rem = 0.0;
            double halfSpan = Math.Sqrt(rem) / diag, center = -shift[idx] - lin / diag;
            int lo = (int)Math.Ceiling(center - halfSpan - 1e-12), hi = (int)Math.Floor(center + halfSpan + 1e-12);
            for (int val = lo; val <= hi; val++)
            {
                m[idx] = val; double diff = diag * (val + shift[idx]) + lin, nextEnergy = accEnergy + diff * diff;
                if (nextEnergy <= radSq + 1e-12) { if (idx == 0) callback(m, nextEnergy); else EnumEllipsoidRec(L, shift, radSq, idx - 1, nextEnergy, m, callback); }
            }
        }

        static Complex EvalThetaFromSiegel(SiegelResult sr, double rad2)
        {
            int s = sr.CenterC.Length; double[,] L = CholeskyLower(sr.Y); double[] shift = new double[s];
            for (int i = 0; i < s; i++) shift[i] = -sr.CenterC[i];
            double[,] Qpi = new double[s, s]; for (int i = 0; i < s; i++) for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * L[i, j];
            double cYc = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Qpi, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < s; i++) { ph += sr.Zeta[i].Real * z[i]; for (int j = 0; j < s; j++) ph += 0.5 * z[i] * sr.X[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)); re += w * Math.Cos(ang); im += w * Math.Sin(ang);
            });
            return Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0)) * new Complex(re, im);
        }

        static void FwhtDouble(double[] x)
        {
            int n = x.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = 0; j < len; j++) { double u = x[i + j], v = x[i + j + len]; x[i + j] = u + v; x[i + j + len] = u - v; }
            }
        }

        static Complex EvalDirectChild(int s, double[,] A, double[] a, double[,] C, double[] L, int epsMask)
        {
            double[,] Q = new double[s, s]; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Q[i, j] = 4.0 * Math.PI * A[i, j];
            double[,] Lchol = CholeskyLower(Q); double[] shift = new double[s]; int[] eps = new int[s];
            for (int i = 0; i < s; i++) { eps[i] = (epsMask >> i) & 1; shift[i] = 0.5 * (eps[i] - a[i]); }
            double reSum = 0.0, imSum = 0.0; double[] x = new double[s];
            EnumEllipsoid(Lchol, shift, 36.0, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double ph = 0.0; for (int i = 0; i < s; i++) { ph += L[i] * x[i]; for (int j = 0; j < s; j++) ph += x[i] * C[i, j] * x[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)), w = Math.Exp(-energy);
                reSum += w * Math.Cos(ang); imSum += w * Math.Sin(ang);
            });
            return new Complex(reSum, imSum);
        }

        static double[] EvalThmAStreaming(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau, bool pureCross, int bit)
        {
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++) { B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dStep[i] * B[i, j] * dStep[j]; }
            }
            double det; double[,] Binv = InvertRealMatrix(Btilde, out det);
            double normF = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(det));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * Binv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);
            double[] sU = new double[s], sK = new double[s], uV = new double[s], om = new double[s];
            int num = 1 << s;
            if (!pureCross)
            {
                double[] W = new double[num];
                for (int g = 0; g < num; g++)
                {
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return; double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            W[kb] += ((Parity(g & kb) == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                FwhtDouble(W); return W;
            }
            else
            {
                int half = 1 << (s - 1), bitMask = 1 << bit;
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                double[] res = new double[half];
                for (int gp = 0; gp < half; gp++)
                {
                    int g = bitMask; for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) g |= (1 << otherBits[r]);
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return; double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            int kbBit = (kb >> bit) & 1, kp = 0; for (int r = 0; r < s - 1; r++) if (((kb >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            int p = Parity(gp & kp);
                            res[kp] += (((kbBit ^ p) == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                FwhtDouble(res); return res;
            }
        }

        static Complex EvalViaTheoremCPlusStreaming(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length, nVerts = 1 << s;
            int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
            double[] Q = EvalThmAStreaming(s, dAll2, A, a, C, L, 1.0, false, 0);
            int anchor = 0; for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchor]) anchor = v;
            if (Q[anchor] <= 1e-30) return Complex.Zero;
            int[] parent = new int[nVerts], parentBit = new int[nVerts], bfsOrder = new int[nVerts];
            bool[] visited = new bool[nVerts]; double[] bestQ = new double[nVerts]; int[] bestP = new int[nVerts], bestB = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestQ[v] = -1.0; bestP[v] = -1; bestB[v] = -1; parent[v] = -1; parentBit[v] = -1; }
            visited[anchor] = true; bfsOrder[0] = anchor;
            for (int bit = 0; bit < s; bit++) { int nb = anchor ^ (1 << bit); bestQ[nb] = Q[anchor]; bestP[nb] = anchor; bestB[nb] = bit; }
            int treeLen = 1;
            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestS = -1.0;
                for (int v = 0; v < nVerts; v++) if (!visited[v] && bestP[v] >= 0 && bestQ[v] > bestS) { bestS = bestQ[v]; nextV = v; }
                if (nextV < 0) break;
                visited[nextV] = true; parent[nextV] = bestP[nextV]; parentBit[nextV] = bestB[nextV]; bfsOrder[treeLen++] = nextV;
                for (int bit = 0; bit < s; bit++) { int nb = nextV ^ (1 << bit); if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestQ[nb]) { bestQ[nb] = Q[nextV]; bestP[nb] = nextV; bestB[nb] = bit; } }
            }
            Complex[] parentEdgeCorr = new Complex[nVerts];
            for (int bit = 0; bit < s; bit++)
            {
                int[] dEdge = new int[s]; for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                double[] reH = EvalThmAStreaming(s, dEdge, A, a, C, L, 1.0, true, bit);
                double[,] Cim = (double[,])C.Clone(); Cim[bit, bit] += 0.25;
                double[] imH = EvalThmAStreaming(s, dEdge, A, a, Cim, L, 1.0, true, bit);
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                for (int v = 0; v < nVerts; v++)
                {
                    if (v == anchor || parentBit[v] != bit) continue;
                    int u = parent[v], ep = 0;
                    for (int r = 0; r < s - 1; r++) if (((u >> otherBits[r]) & 1) != 0) ep |= (1 << r);
                    Complex c01 = new Complex(0.5 * reH[ep], 0.5 * imH[ep]);
                    parentEdgeCorr[v] = (((u >> bit) & 1) == 0) ? c01 : Complex.Conjugate(c01);
                }
            }
            Complex[] recon = new Complex[nVerts]; recon[anchor] = new Complex(Math.Sqrt(Q[anchor]), 0.0);
            for (int idx = 1; idx < treeLen; idx++) { int v = bfsOrder[idx], u = parent[v]; recon[v] = (Q[u] > 1e-28) ? (Complex.Conjugate(parentEdgeCorr[v]) * recon[u] / Q[u]) : Complex.Zero; }
            Complex exactAnchor = EvalDirectChild(s, A, a, C, L, anchor), phase = exactAnchor / recon[anchor], sum = Complex.Zero;
            for (int v = 0; v < nVerts; v++) sum += recon[v];
            return sum * phase;
        }

        // Branch-by-Branch Partial Siegel Reduction with Operation Trace (zero branch-to-branch fill-in!)
        enum TraceOpKind { Unimodular, ShiftDiag, RecenterIm, KInvert }

        class SiegelTraceStep
        {
            public TraceOpKind Kind;
            public double[,] U;
            public double[] HalfDiagS;
            public Complex[,] OmegaCur;
            public double[,] YinvCur;
            public int K;
            public Complex[,] Om11Inv;
            public Complex[,] Om12;
            public Complex LogDet;
        }

        class BranchSiegelTrace
        {
            public int Dim;
            public List<SiegelTraceStep> Steps;
            public Complex[,] OmegaFin;
            public double[,] XFin;
            public double[,] YFin;
            public double[,] YinvFin;
            public double[,] QpiChol; // Cholesky of pi * YFin
        }

        static BranchSiegelTrace SiegelReduceBranchWithTrace(Complex[,] OmegaInit)
        {
            int b = OmegaInit.GetLength(0);
            Complex[,] Omega = (Complex[,])OmegaInit.Clone();
            List<SiegelTraceStep> steps = new List<SiegelTraceStep>();
            for (int iter = 0; iter < 150; iter++)
            {
                double[,] X, Y; ExtractXY(b, Omega, out X, out Y);
                long maxAbsU; double[,] U = BkzSeysenReduceMetric(Y, Math.Min(8, b), 3, out maxAbsU);
                if (maxAbsU > 0)
                {
                    bool isId = true;
                    for (int i = 0; i < b; i++) for (int j = 0; j < b; j++) if (Math.Abs(U[i, j] - (i == j ? 1.0 : 0.0)) > 0.5) { isId = false; break; }
                    if (!isId)
                    {
                        ApplyUnimodularTransform(b, U, Omega, null);
                        steps.Add(new SiegelTraceStep { Kind = TraceOpKind.Unimodular, U = U });
                    }
                }
                ExtractXY(b, Omega, out X, out Y);
                double[] halfDiagS = new double[b]; bool anyShift = false;
                for (int i = 0; i < b; i++)
                {
                    long sD = -(long)Math.Round(X[i, i]);
                    if (sD != 0) { Omega[i, i] += sD; halfDiagS[i] = 0.5 * sD; anyShift = true; }
                    for (int j = i + 1; j < b; j++) { long sO = -(long)Math.Round(X[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
                }
                if (anyShift) steps.Add(new SiegelTraceStep { Kind = TraceOpKind.ShiftDiag, HalfDiagS = halfDiagS });
                ExtractXY(b, Omega, out X, out Y);
                double detY; double[,] Yinv = InvertRealMatrix(Y, out detY);
                steps.Add(new SiegelTraceStep { Kind = TraceOpKind.RecenterIm, OmegaCur = (Complex[,])Omega.Clone(), YinvCur = Yinv });

                double bestBoost = 1.0; int bestType = 0, bestA = 0, bestB = 0;
                for (int i = 0; i < b; i++) { double m = Complex.Abs(Omega[i, i]); double bst = 1.0 / Math.Max(1e-30, m * m); if (bst > bestBoost) { bestBoost = bst; bestType = 1; bestA = i; } }
                for (int k = 2; k <= b; k++) { Complex[,] O11 = new Complex[k, k]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) O11[i, j] = Omega[i, j]; Complex d11; InvertComplexMatrix(O11, out d11); double m = Complex.Abs(d11); double bst = 1.0 / Math.Max(1e-30, m * m); if (bst > bestBoost) { bestBoost = bst; bestType = 2; bestA = k; } }
                for (int i = 0; i < b; i++) for (int j = i + 1; j < b; j++) { Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j]; double m = Complex.Abs(d2); double bst = 1.0 / Math.Max(1e-30, m * m); if (bst > bestBoost) { bestBoost = bst; bestType = 3; bestA = i; bestB = j; } }
                if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                {
                    Complex[,] om11Inv, om12; Complex logDet; Complex dummy = Complex.Zero;
                    if (bestType == 1)
                    {
                        if (bestA != 0)
                        {
                            double[,] su = new double[b, b]; for (int i = 0; i < b; i++) su[i, i] = 1.0;
                            su[0, 0] = 0.0; su[bestA, bestA] = 0.0; su[0, bestA] = 1.0; su[bestA, 0] = 1.0;
                            ApplyUnimodularTransform(b, su, Omega, null);
                            steps.Add(new SiegelTraceStep { Kind = TraceOpKind.Unimodular, U = su });
                        }
                        ApplyKBlockPoissonInversion(b, 1, Omega, null, ref dummy, out om11Inv, out om12, out logDet);
                        steps.Add(new SiegelTraceStep { Kind = TraceOpKind.KInvert, K = 1, Om11Inv = om11Inv, Om12 = om12, LogDet = logDet });
                        continue;
                    }
                    if (bestType == 2)
                    {
                        ApplyKBlockPoissonInversion(b, bestA, Omega, null, ref dummy, out om11Inv, out om12, out logDet);
                        steps.Add(new SiegelTraceStep { Kind = TraceOpKind.KInvert, K = bestA, Om11Inv = om11Inv, Om12 = om12, LogDet = logDet });
                        continue;
                    }
                    double[,] sw = new double[b, b]; int[] pMap = new int[b]; pMap[0] = bestA; pMap[1] = bestB; int idxP = 2; for (int t = 0; t < b; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                    for (int col = 0; col < b; col++) sw[pMap[col], col] = 1.0;
                    ApplyUnimodularTransform(b, sw, Omega, null);
                    steps.Add(new SiegelTraceStep { Kind = TraceOpKind.Unimodular, U = sw });
                    ApplyKBlockPoissonInversion(b, 2, Omega, null, ref dummy, out om11Inv, out om12, out logDet);
                    steps.Add(new SiegelTraceStep { Kind = TraceOpKind.KInvert, K = 2, Om11Inv = om11Inv, Om12 = om12, LogDet = logDet });
                    continue;
                }
                break;
            }
            double[,] Xfin, Yfin; ExtractXY(b, Omega, out Xfin, out Yfin);
            double[] halfFin = new double[b]; bool anyFin = false;
            for (int i = 0; i < b; i++)
            {
                long sD = -(long)Math.Round(Xfin[i, i]); if (sD != 0) { Omega[i, i] += sD; halfFin[i] = 0.5 * sD; anyFin = true; }
                for (int j = i + 1; j < b; j++) { long sO = -(long)Math.Round(Xfin[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
            }
            if (anyFin) steps.Add(new SiegelTraceStep { Kind = TraceOpKind.ShiftDiag, HalfDiagS = halfFin });
            ExtractXY(b, Omega, out Xfin, out Yfin);
            double dYFin; double[,] YinvFin = InvertRealMatrix(Yfin, out dYFin);
            double[,] L = CholeskyLower(Yfin), Qpi = new double[b, b];
            for (int i = 0; i < b; i++) for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * L[i, j];
            return new BranchSiegelTrace { Dim = b, Steps = steps, OmegaFin = Omega, XFin = Xfin, YFin = Yfin, YinvFin = YinvFin, QpiChol = Qpi };
        }

        static Complex EvalBranchFromTrace(BranchSiegelTrace tr, Complex[] zetaIn, double rad2, out long ptsVisited)
        {
            int b = tr.Dim;
            Complex[] zeta = new Complex[b]; Array.Copy(zetaIn, zeta, b);
            Complex logPref = Complex.Zero;
            for (int si = 0; si < tr.Steps.Count; si++)
            {
                SiegelTraceStep st = tr.Steps[si];
                if (st.Kind == TraceOpKind.Unimodular)
                {
                    Complex[] zNew = new Complex[b];
                    for (int i = 0; i < b; i++) { Complex acc = Complex.Zero; for (int k = 0; k < b; k++) acc += st.U[k, i] * zeta[k]; zNew[i] = acc; }
                    zeta = zNew;
                }
                else if (st.Kind == TraceOpKind.ShiftDiag)
                {
                    for (int i = 0; i < b; i++) zeta[i] -= st.HalfDiagS[i];
                }
                else if (st.Kind == TraceOpKind.RecenterIm)
                {
                    for (int i = 0; i < b; i++) zeta[i] -= Math.Round(zeta[i].Real);
                    double[] nReal = new double[b]; bool anyN = false;
                    for (int i = 0; i < b; i++) { double ci = 0.0; for (int j = 0; j < b; j++) ci -= st.YinvCur[i, j] * zeta[j].Imaginary; nReal[i] = Math.Round(ci); if (nReal[i] != 0.0) anyN = true; }
                    if (anyN)
                    {
                        Complex qOm = Complex.Zero, qZ = Complex.Zero;
                        for (int i = 0; i < b; i++) { qZ += nReal[i] * zeta[i]; for (int j = 0; j < b; j++) qOm += nReal[i] * st.OmegaCur[i, j] * nReal[j]; }
                        logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                        for (int i = 0; i < b; i++) { Complex acc = zeta[i]; for (int j = 0; j < b; j++) acc += st.OmegaCur[i, j] * nReal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                    }
                }
                else // KInvert
                {
                    int k = st.K, rDim = b - k;
                    Complex[] z1Inv = new Complex[k];
                    for (int i = 0; i < k; i++) { Complex acc = Complex.Zero; for (int j = 0; j < k; j++) acc += st.Om11Inv[i, j] * zeta[j]; z1Inv[i] = acc; }
                    Complex qZeta = Complex.Zero; for (int i = 0; i < k; i++) qZeta += zeta[i] * z1Inv[i];
                    logPref += -0.5 * st.LogDet - Complex.ImaginaryOne * Math.PI * qZeta;
                    Complex[] newZ = new Complex[b];
                    for (int i = 0; i < k; i++) newZ[i] = -z1Inv[i];
                    for (int i = 0; i < rDim; i++) { Complex acc = zeta[k + i]; for (int t = 0; t < k; t++) acc -= st.Om12[t, i] * z1Inv[t]; newZ[k + i] = acc; }
                    zeta = newZ;
                }
            }
            for (int i = 0; i < b; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double[] centerC = new double[b], nFinal = new double[b]; bool anyNF = false;
            for (int i = 0; i < b; i++) { double ci = 0.0; for (int j = 0; j < b; j++) ci -= tr.YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; nFinal[i] = Math.Round(ci); if (nFinal[i] != 0.0) anyNF = true; }
            if (anyNF)
            {
                Complex qOm = Complex.Zero, qZ = Complex.Zero;
                for (int i = 0; i < b; i++) { qZ += nFinal[i] * zeta[i]; for (int j = 0; j < b; j++) qOm += nFinal[i] * tr.OmegaFin[i, j] * nFinal[j]; }
                logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                for (int i = 0; i < b; i++) { Complex acc = zeta[i]; for (int j = 0; j < b; j++) acc += tr.OmegaFin[i, j] * nFinal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                for (int i = 0; i < b; i++) { double ci = 0.0; for (int j = 0; j < b; j++) ci -= tr.YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; }
            }
            double[] shift = new double[b]; for (int i = 0; i < b; i++) shift[i] = -centerC[i];
            double cYc = 0.0; for (int i = 0; i < b; i++) for (int j = 0; j < b; j++) cYc += centerC[i] * tr.YFin[i, j] * centerC[j];
            double re = 0.0, im = 0.0; long cnt = 0;
            EnumEllipsoid(tr.QpiChol, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                cnt++; double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < b; i++) { ph += zeta[i].Real * z[i]; for (int j = 0; j < b; j++) ph += 0.5 * z[i] * tr.XFin[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)); re += w * Math.Cos(ang); im += w * Math.Sin(ang);
            });
            ptsVisited = cnt;
            return Complex.Exp(logPref + new Complex(Math.PI * cYc, 0.0)) * new Complex(re, im);
        }

        static Complex EvalBlockArrowPartialSiegel(int s0, int h1, int b, double[,] A, double[] a, double[,] C, double[] L,
            out long totalBranchOps, out long totalHubPts, out long peakBytes)
        {
            int S = s0 + h1 * b;
            Complex[,] Om = new Complex[S, S]; Complex[] zeta = new Complex[S];
            for (int i = 0; i < S; i++) { double aai = 0.0; for (int j = 0; j < S; j++) { Om[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
            double quadA = 0.0; for (int i = 0; i < S; i++) for (int j = 0; j < S; j++) quadA += a[i] * A[i, j] * a[j];

            // Compute exact Schur complement A_schur = A00 - sum_{nu} A_{0,nu} A_nu^{-1} A_{0,nu}^T
            double[,] Aschur = new double[s0, s0];
            for (int i = 0; i < s0; i++) for (int j = 0; j < s0; j++) Aschur[i, j] = A[i, j];
            BranchSiegelTrace[] traces = new BranchSiegelTrace[h1];
            for (int nu = 0; nu < h1; nu++)
            {
                int off = s0 + nu * b;
                double[,] Anu = new double[b, b]; Complex[,] OmNu = new Complex[b, b];
                for (int i = 0; i < b; i++) for (int j = 0; j < b; j++) { Anu[i, j] = A[off + i, off + j]; OmNu[i, j] = Om[off + i, off + j]; }
                traces[nu] = SiegelReduceBranchWithTrace(OmNu);
                double detNu; double[,] AnuInv = InvertRealMatrix(Anu, out detNu);
                for (int i = 0; i < s0; i++)
                    for (int j = 0; j < s0; j++)
                    {
                        double sub = 0.0;
                        for (int r = 0; r < b; r++) for (int c = 0; c < b; c++) sub += A[i, off + r] * AnuInv[r, c] * A[j, off + c];
                        Aschur[i, j] -= sub;
                    }
            }

            double[,] LschurPi = CholeskyLower(ScaleRealMat(Aschur, Math.PI));
            double[] shift0 = new double[s0]; for (int i = 0; i < s0; i++) shift0[i] = -a[i];
            Complex total = Complex.Zero;
            long brOps = 0, hubPts = 0;
            Complex[] zetaNu = new Complex[b];
            EnumEllipsoid(LschurPi, shift0, 38.0, delegate(int[] x, double eHub)
            {
                hubPts++;
                Complex xPhase = Complex.Zero;
                for (int i = 0; i < s0; i++) { xPhase += 2.0 * zeta[i] * x[i]; for (int j = 0; j < s0; j++) xPhase += x[i] * Om[i, j] * x[j]; }
                Complex accTerm = Complex.Exp(Complex.ImaginaryOne * Math.PI * xPhase);
                for (int nu = 0; nu < h1; nu++)
                {
                    int off = s0 + nu * b;
                    for (int r = 0; r < b; r++) { Complex z = zeta[off + r]; for (int i = 0; i < s0; i++) z += Om[i, off + r] * x[i]; zetaNu[r] = z; }
                    long pts;
                    accTerm *= EvalBranchFromTrace(traces[nu], zetaNu, 14.0, out pts);
                    brOps += pts;
                }
                total += accTerm;
            });
            totalBranchOps = brOps; totalHubPts = hubPts;
            peakBytes = h1 * (16L * b * b + 16L * b * 6) + 8L * s0 * s0;
            return Complex.Exp(new Complex(-Math.PI * quadA, 0.0)) * total;
        }

        static double[,] ScaleRealMat(double[,] M, double sc)
        {
            int n = M.GetLength(0); double[,] R = new double[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) R[i, j] = sc * M[i, j];
            return R;
        }

        static void BuildBlockArrowModMInstance(int s0, int h1, int b, long m, double lamHub, double lamBr, bool zeroCrossRealA, int seed,
            out double[,] A, out double[] a, out double[,] C, out double[] L)
        {
            int S = s0 + h1 * b;
            A = new double[S, S]; C = new double[S, S]; a = new double[S]; L = new double[S];
            double inv2m = 1.0 / (2.0 * m);
            for (int i = 0; i < S; i++)
            {
                a[i] = -0.31 + 0.17 * ((i % 5) - 2);
                long lNum = ((17L * (i + 1) + seed) % Math.Max(2L, m - 1)) + 1;
                L[i] = (double)lNum / m;
                long diagInt = 2 * (((37L * (i + 1) + 19L * seed) % Math.Max(2L, m - 1)) + 1);
                C[i, i] = (diagInt % (2 * m)) * inv2m;
            }
            for (int i = 0; i < s0; i++)
            {
                A[i, i] = lamHub * (1.0 + 0.08 * ((i % 3) - 1));
                for (int j = i + 1; j < s0; j++)
                {
                    A[i, j] = A[j, i] = 0.03 * lamHub / (1.0 + (j - i));
                    long offInt = Math.Max(1L, (53L * (i + 1) + 29L * (j + 2) + seed) % (2 * m));
                    C[i, j] = C[j, i] = offInt * inv2m;
                }
            }
            double crossAScale = zeroCrossRealA ? 0.0 : (0.015 * Math.Sqrt(lamHub * lamBr));
            for (int nu = 0; nu < h1; nu++)
            {
                int off = s0 + nu * b;
                for (int r = 0; r < b; r++)
                {
                    A[off + r, off + r] = lamBr * (1.0 + 0.06 * (((r + nu) % 3) - 1));
                    for (int c = r + 1; c < b; c++)
                    {
                        A[off + r, off + c] = A[off + c, off + r] = 0.04 * lamBr;
                        long offInt = Math.Max(1L, (41L * (nu + 1) + 23L * (r + 1) + 13L * (c + 2) + seed) % (2 * m));
                        C[off + r, off + c] = C[off + c, off + r] = offInt * inv2m;
                    }
                    for (int i = 0; i < s0; i++)
                    {
                        A[i, off + r] = A[off + r, i] = crossAScale * (((i + nu + r) % 2 == 0) ? 1.0 : -0.7);
                        long offInt = Math.Max(1L, (67L * (i + 1) + 31L * (nu + 2) + 17L * (r + 1) + seed) % (2 * m));
                        C[i, off + r] = C[off + r, i] = offInt * inv2m;
                    }
                }
            }
        }

        static double Theta3(double q)
        {
            if (q >= 1.0 - 1e-12) return 1e300;
            if (q < 1e-18) return 1.0 + 2.0 * q;
            double acc = 1.0; for (int n = 1; n <= 400; n++) { double t = Math.Pow(q, n * n); acc += 2.0 * t; if (t < 1e-16) break; }
            return acc;
        }

        static double SaddlePointLog2Bound(double[] diagSq, double rad2)
        {
            if (diagSq.Length == 0) return 0.0;
            double bestLog2 = 1e30, invLn2 = 1.0 / Math.Log(2.0);
            for (int k = -80; k <= 80; k++)
            {
                double t = Math.Pow(1.12, k), sumLog = Math.PI * t * rad2;
                for (int j = 0; j < diagSq.Length; j++) { double q = Math.Exp(-Math.PI * t * diagSq[j]); if (q >= 1.0 - 1e-12) { sumLog = 1e30; break; } sumLog += Math.Log(Theta3(q)); }
                double lv = sumLog * invLn2; if (lv < bestLog2) bestLog2 = lv;
            }
            return bestLog2;
        }

        // =====================================================================
        // PART A: Attacking c = 2.000 (Node Degree, Tate G[lam_k, r] SVD, Regrouping, (delta, beta))
        // =====================================================================

        static void RunPartA()
        {
            Console.WriteLine("==========================================================================================");
            Console.WriteLine("PART A: ATTACKING c = 2.000 (TATE NODE LIFT DEGREE, G[lam_k,r] SVD, REGROUPING, (delta,beta))");
            Console.WriteLine("==========================================================================================");

            // A.1 Genuine nodal-to-elliptic Tate polynomial deformation mod p = 103
            Console.WriteLine("\n  A.1) Genuine Nodal-to-Elliptic Division Polynomial Degree deg_S(psi_m(S)) = Theta(m^2) over F_103[S]:");
            long pDiv = 103;
            EcPoint P1 = new EcPoint { Inf = true };
            for (long x = 1; x < pDiv; x++)
            {
                long rhs = ModLong(x * x * x + 7, pDiv);
                for (long y = 1; y < pDiv; y++)
                    if (ModLong(y * y, pDiv) == rhs)
                    {
                        EcPoint cand = new EcPoint { Inf = false, X = x, Y = y };
                        bool smallOrd = false;
                        for (int m = 1; m <= 12; m++) if (EcMul(m, cand, pDiv, 0, 7).Inf) { smallOrd = true; break; }
                        if (!smallOrd) { P1 = cand; break; }
                    }
                if (!P1.Inf) break;
            }
            Assert(!P1.Inf, "Point not found mod 103");
            long x0Lin = (P1.X == 5) ? 7 : 5;
            long[] oneMinusS = new long[] { 1, pDiv - 1 }; // 1 - S
            long[] A4S = PolyScale(PolyPow(oneMinusS, 4, pDiv), pDiv - InvModGcd(48, pDiv), pDiv);
            long[] A6S = PolyAdd(PolyScale(PolyPow(oneMinusS, 6, pDiv), InvModGcd(864, pDiv), pDiv), new long[] { 0, 7 }, pDiv);
            // Verify Delta(0) == 0, A4(1) == 0, A6(1) == 7
            long[] discS = PolyScale(PolyAdd(PolyScale(PolyPow(A4S, 3, pDiv), 4, pDiv), PolyScale(PolyPow(A6S, 2, pDiv), 27, pDiv), pDiv), pDiv - 16, pDiv);
            Assert(PolyEval(discS, 0, pDiv) == 0 && PolyEval(discS, 1, pDiv) != 0, "Nodal Delta(0)=0 / Delta(1)!=0 failed");
            Assert(PolyEval(A4S, 1, pDiv) == 0 && PolyEval(A6S, 1, pDiv) == 7, "A4(1)=0 / A6(1)=7 failed");

            // Coordinate lift x(S) = x0Lin + (x1 - x0Lin)*S, F(S) = 4*(x^3 + A4*x + A6)
            long[] xS = new long[] { x0Lin, ModLong(P1.X - x0Lin, pDiv) };
            long[] xS2 = PolyMul(xS, xS, pDiv), xS3 = PolyMul(xS2, xS, pDiv), xS4 = PolyMul(xS2, xS2, pDiv);
            long[] Fpol = PolyScale(PolyAdd(PolyAdd(xS3, PolyMul(A4S, xS, pDiv), pDiv), A6S, pDiv), 4, pDiv);
            long[] Fpol2 = PolyMul(Fpol, Fpol, pDiv);

            long[][] psiHat = new long[12][];
            psiHat[0] = new long[] { 0 };
            psiHat[1] = new long[] { 1 };
            psiHat[2] = new long[] { 1 };
            // psiHat_3 = 3 x^4 + 6 A4 x^2 + 12 A6 x - A4^2
            psiHat[3] = PolySub(
                PolyAdd(PolyAdd(PolyScale(xS4, 3, pDiv), PolyScale(PolyMul(A4S, xS2, pDiv), 6, pDiv), pDiv),
                        PolyScale(PolyMul(A6S, xS, pDiv), 12, pDiv), pDiv),
                PolyPow(A4S, 2, pDiv), pDiv);
            // psiHat_4 = 2 x^6 + 10 A4 x^4 + 40 A6 x^3 - 10 A4^2 x^2 - 8 A4 A6 x - 2 A4^3 - 16 A6^2
            long[] A4sq = PolyPow(A4S, 2, pDiv), A4cu = PolyMul(A4sq, A4S, pDiv), A6sq = PolyPow(A6S, 2, pDiv);
            long[] p4t1 = PolyAdd(PolyScale(PolyMul(xS4, xS2, pDiv), 2, pDiv), PolyScale(PolyMul(A4S, xS4, pDiv), 10, pDiv), pDiv);
            long[] p4t2 = PolyAdd(PolyScale(PolyMul(A6S, xS3, pDiv), 40, pDiv), PolyScale(PolyMul(A4sq, xS2, pDiv), pDiv - 10, pDiv), pDiv);
            long[] p4t3 = PolySub(PolyScale(PolyMul(PolyMul(A4S, A6S, pDiv), xS, pDiv), pDiv - 8, pDiv),
                                  PolyAdd(PolyScale(A4cu, 2, pDiv), PolyScale(A6sq, 16, pDiv), pDiv), pDiv);
            psiHat[4] = PolyAdd(PolyAdd(p4t1, p4t2, pDiv), p4t3, pDiv);

            for (int n = 5; n <= 11; n++)
            {
                if ((n & 1) == 1)
                {
                    int k = (n - 1) / 2;
                    long[] term1 = PolyMul(psiHat[k + 2], PolyPow(psiHat[k], 3, pDiv), pDiv);
                    long[] term2 = PolyMul(psiHat[k - 1], PolyPow(psiHat[k + 1], 3, pDiv), pDiv);
                    if ((k & 1) == 1) psiHat[n] = PolySub(term1, PolyMul(Fpol2, term2, pDiv), pDiv);
                    else psiHat[n] = PolySub(PolyMul(Fpol2, term1, pDiv), term2, pDiv);
                }
                else
                {
                    int k = n / 2;
                    long[] pPlus = PolyMul(psiHat[k + 2], PolyPow(psiHat[k - 1], 2, pDiv), pDiv);
                    long[] pMinus = PolyMul(psiHat[k - 2], PolyPow(psiHat[k + 1], 2, pDiv), pDiv);
                    psiHat[n] = PolyMul(psiHat[k], PolySub(pPlus, pMinus, pDiv), pDiv);
                }
            }

            long F1 = PolyEval(Fpol, 1, pDiv);
            int maxAliasErr = 0, testedLagrange = 0;
            for (int m = 3; m <= 10; m++)
            {
                long psiM1 = PolyEval(psiHat[m], 1, pDiv);
                long psiP1 = PolyEval(psiHat[m + 1], 1, pDiv);
                long psiMminus1 = PolyEval(psiHat[m - 1], 1, pDiv);
                long num, den;
                if ((m & 1) == 1)
                {
                    num = ModLong(P1.X * psiM1 * psiM1 - F1 * psiP1 * psiMminus1, pDiv);
                    den = ModLong(psiM1 * psiM1, pDiv);
                }
                else
                {
                    num = ModLong(P1.X * F1 * psiM1 * psiM1 - psiP1 * psiMminus1, pDiv);
                    den = ModLong(F1 * psiM1 * psiM1, pDiv);
                }
                long xRec = (num * InvModGcd(den, pDiv)) % pDiv;
                EcPoint Pmul = EcMul(m, P1, pDiv, 0, 7);
                Assert(!Pmul.Inf && xRec == Pmul.X, "Division poly mismatch at m=" + m);
                int deg = PolyDeg(psiHat[m], pDiv);
                string lagStr = "deg>=p-1";
                if (deg + 1 <= pDiv - 1)
                {
                    testedLagrange++;
                    // Exact recovery at S = 1 from N = deg + 1 nodes avoiding 1
                    int Nnodes = deg + 1;
                    long[] nodes = new long[Nnodes];
                    long idxNode = 2;
                    for (int j = 0; j < Nnodes; j++) { if (idxNode == 1) idxNode++; nodes[j] = idxNode++; if (idxNode >= pDiv) idxNode = 0; }
                    long lagRec = 0;
                    for (int j = 0; j < Nnodes; j++)
                    {
                        long numL = 1, denL = 1;
                        for (int k = 0; k < Nnodes; k++) if (k != j) { numL = (numL * ModLong(1 - nodes[k], pDiv)) % pDiv; denL = (denL * ModLong(nodes[j] - nodes[k], pDiv)) % pDiv; }
                        long wj = (numL * InvModGcd(denL, pDiv)) % pDiv;
                        lagRec = (lagRec + wj * PolyEval(psiHat[m], nodes[j], pDiv)) % pDiv;
                    }
                    Assert(lagRec == psiM1, "Lagrange recovery failed at m=" + m);
                    // Sub-Nyquist Nsub = deg nodes -> vanishing polynomial nontrivial at S = 1 gives nonzero aliasing
                    int Nsub = deg;
                    long lagSub = 0;
                    for (int j = 0; j < Nsub; j++)
                    {
                        long numL = 1, denL = 1;
                        for (int k = 0; k < Nsub; k++) if (k != j) { numL = (numL * ModLong(1 - nodes[k], pDiv)) % pDiv; denL = (denL * ModLong(nodes[j] - nodes[k], pDiv)) % pDiv; }
                        long wj = (numL * InvModGcd(denL, pDiv)) % pDiv;
                        lagSub = (lagSub + wj * PolyEval(psiHat[m], nodes[j], pDiv)) % pDiv;
                    }
                    if (lagSub != psiM1) maxAliasErr++;
                    lagStr = string.Format(CultureInfo.InvariantCulture, "N={0} rec_err=0 | N={1} alias_diff={2}", Nnodes, Nsub, ModLong(lagSub - psiM1, pDiv));
                }
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       m={0,2}: deg_S(psiHat)={1,3} ({2:F3}*m^2) | x([m]P1)={3,2}=={4,2} | {5} PASS",
                    m, deg, (double)deg / (m * m), xRec, Pmul.X, lagStr));
            }
            Assert(testedLagrange >= 6 && maxAliasErr >= 6, "Sub-Nyquist aliasing did not fire consistently");

            // A.2 Genuine Tate Node-by-Frequency Matrix G[lam_k, r] SVD / Rank Audit
            Console.WriteLine("\n  A.2) Genuine Tate Node-by-Frequency Matrix G[lam_k, r] SVD / Rank Audit (p=103, s=4, K=16):");
            long pTate = 103; int Ktate = 16, sTate = 4;
            SeriesRing Rp = new SeriesRing(pTate, Ktate);
            long[] tA4, tA6; BuildTateCurveSeries(Rp, out tA4, out tA6);
            long[] a1S = Rp.Linear(1, -1), zeroS = Rp.Zero(), a6S = Rp.Quad(0, 1, 6);
            long[] gammaS, wS, rS, zS, tS; Solve5EqSystem(Rp, a1S, zeroS, zeroS, zeroS, a6S, tA4, tA6, out gammaS, out wS, out rS, out zS, out tS);
            long[] St = Rp.Revert(tS);
            long betaT = 2; while ((betaT * betaT + betaT + 1) % pTate != 0) betaT++;
            List<EcPoint> seeds = new List<EcPoint>();
            HashSet<long> usedX = new HashSet<long>();
            for (long x = 1; x < pTate && seeds.Count < 2; x++)
            {
                long bx1 = (betaT * x) % pTate;
                if (x == bx1 || usedX.Contains(x) || usedX.Contains(bx1)) continue;
                long rhs = ModLong(x * x * x + 7, pTate);
                for (long y = 1; y < pTate; y++)
                    if (ModLong(y * y, pTate) == rhs) { seeds.Add(new EcPoint { Inf = false, X = x, Y = y }); usedX.Add(x); usedX.Add(bx1); break; }
            }
            EcPoint[] Rpts = new EcPoint[] {
                seeds[0], seeds[1],
                new EcPoint { Inf = false, X = (betaT * seeds[0].X) % pTate, Y = seeds[0].Y },
                new EcPoint { Inf = false, X = (betaT * seeds[1].X) % pTate, Y = seeds[1].Y }
            };
            long[] gammaT = Rp.Compose(gammaS, St), rT = Rp.Compose(rS, St), invGamT2 = Rp.Inv(Rp.Mul(gammaT, gammaT));
            long[] uRand = new long[] { 11, 17, 29, 41 };
            long[][] UlistP = new long[sTate][];
            for (int j = 0; j < sTate; j++)
            {
                long uj = uRand[j], oneM = ModLong(1 - uj, pTate);
                long xj0 = ModLong(uj * InvModGcd((oneM * oneM) % pTate, pTate), pTate);
                long yj0 = ModLong((uj * uj % pTate) * InvModGcd(((oneM * oneM % pTate) * oneM) % pTate, pTate), pTate);
                long[] xjS = Rp.Linear(xj0, Rpts[j].X - xj0);
                HenselYOnES(Rp, a1S, zeroS, zeroS, zeroS, a6S, xjS, yj0);
                long[] xjT = Rp.Compose(xjS, St);
                long[] XjT = Rp.Mul(Rp.Sub(xjT, rT), invGamT2);
                UlistP[j] = SolveUSeries(Rp, uj, XjT);
            }

            // Eigenvalues / singular values of 4D Eisenstein shell norm form
            double[,] E4norm = new double[4, 4] {
                { 1.0, -0.5, 0.0, 0.0 },
                { -0.5, 1.0, 0.0, 0.0 },
                { 0.0, 0.0, 1.0, -0.5 },
                { 0.0, 0.0, -0.5, 1.0 }
            };
            double[,] Atate = new double[4, 4]; double[] aTate = new double[4], Ltate = new double[4];
            for (int i = 0; i < 4; i++) { aTate[i] = -0.25 + 0.13 * i; Ltate[i] = 0.21 + 0.11 * i; for (int j = 0; j < 4; j++) Atate[i, j] = (i == j ? 0.04 : 0.0) + 0.002 * E4norm[i, j]; }

            foreach (long ell in new long[] { 257, 769 })
            {
                SeriesRing Rell = new SeriesRing(ell, Ktate);
                long rho; int[] dlog = BuildDlogTable(ell, out rho);
                long[][] Uell = new long[sTate][];
                for (int j = 0; j < sTate; j++) { Uell[j] = new long[Ktate]; for (int k = 0; k < Ktate; k++) { long v = UlistP[j][k]; if (v > pTate / 2) v -= pTate; Uell[j][k] = ModLong(v, ell); } }
                long[][] thSingle = new long[sTate][];
                for (int j = 0; j < sTate; j++) thSingle[j] = EvalThetaSeries(Rell, Uell[j]);
                long[,][] thPair = new long[sTate, sTate][];
                for (int i = 0; i < sTate; i++) for (int j = i + 1; j < sTate; j++) thPair[i, j] = EvalThetaSeries(Rell, Rell.Mul(Uell[i], Uell[j]));

                int Nnodes = 24, Mfreq = 24, Prad = 64;
                List<long> validNodes = new List<long>();
                List<long[,]> mList = new List<long[,]>();
                long modM = ell - 1;
                for (long lam = 2; lam < ell && validNodes.Count < Nnodes; lam++)
                {
                    bool ok = true; long[] alpha = new long[sTate], gammaL = new long[sTate];
                    for (int j = 0; j < sTate; j++)
                    {
                        long uv = Rell.EvalAt(Uell[j], lam), tv = Rell.EvalAt(thSingle[j], lam);
                        if (uv <= 0 || tv <= 0) { ok = false; break; }
                        gammaL[j] = dlog[uv]; alpha[j] = dlog[tv];
                    }
                    if (!ok) continue;
                    long[,] Mm = new long[sTate, sTate];
                    for (int i = 0; i < sTate && ok; i++)
                    {
                        Mm[i, i] = ModLong(2 * alpha[i] - gammaL[i], modM);
                        for (int j = i + 1; j < sTate; j++)
                        {
                            long tv = Rell.EvalAt(thPair[i, j], lam);
                            if (tv <= 0) { ok = false; break; }
                            long off = ModLong(dlog[tv] - alpha[i] - alpha[j], modM);
                            Mm[i, j] = Mm[j, i] = off;
                        }
                    }
                    if (!ok) continue;
                    validNodes.Add(lam); mList.Add(Mm);
                }
                Assert(validNodes.Count == Nnodes, "Not enough valid Tate nodes for ell=" + ell);

                // SVD of N x 10 centered discrete-log phase feature vectors
                Complex[,] Mfeat = new Complex[Nnodes, 10];
                for (int k = 0; k < Nnodes; k++)
                {
                    int colIdx = 0;
                    for (int i = 0; i < sTate; i++)
                        for (int j = i; j < sTate; j++)
                        {
                            long v = mList[k][i, j]; if (v > modM / 2) v -= modM;
                            Mfeat[k, colIdx++] = new Complex((double)v / modM, 0.0);
                        }
                }
                double[] svLog = ComplexSingularValuesDescending(Mfeat);

                // Evaluate genuine Nnodes x Mfreq complex theta matrix G[k, r]
                Complex[,] Gmat = new Complex[Nnodes, Mfreq];
                for (int k = 0; k < Nnodes; k++)
                {
                    double[,] Cbase = new double[4, 4];
                    for (int i = 0; i < 4; i++)
                        for (int j = 0; j < 4; j++)
                        {
                            long v = mList[k][i, j]; if (v > modM / 2) v -= modM;
                            Cbase[i, j] = (i == j) ? ((double)v / modM) : ((double)v / (2.0 * modM));
                        }
                    for (int r = 0; r < Mfreq; r++)
                    {
                        double[,] Ckr = new double[4, 4];
                        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) Ckr[i, j] = Cbase[i, j] + ((double)r / Prad) * E4norm[i, j];
                        SiegelResult sr = SiegelReduceBKZ(Atate, aTate, Ckr, Ltate);
                        Complex val = EvalThetaFromSiegel(sr, 14.0);
                        Gmat[k, r] = val;
                        if (k < 2 && r == 3)
                        {
                            // Cross-check EvalViaTheoremCPlusStreaming on reduced coordinates
                            double[,] Cred = new double[4, 4]; double[] Lred = new double[4];
                            for (int i = 0; i < 4; i++) { Lred[i] = sr.Zeta[i].Real; for (int j = 0; j < 4; j++) Cred[i, j] = 0.5 * sr.X[i, j]; }
                            double cYc = 0.0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
                            Complex vStr = Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0)) * EvalViaTheoremCPlusStreaming(sr.Y, sr.CenterC, Cred, Lred);
                            double err = Complex.Abs(val - vStr) / Math.Max(1.0, Complex.Abs(vStr));
                            Assert(err < 1e-11, "Gmat Siegel vs Streaming ThmC+ mismatch: " + err);
                        }
                    }
                }
                double[] svG = ComplexSingularValuesDescending(Gmat);
                int rk6 = 0, rk12 = 0;
                for (int i = 0; i < svG.Length; i++) { if (svG[i] > 1e-6 * svG[0]) rk6++; if (svG[i] > 1e-12 * svG[0]) rk12++; }
                Assert(rk6 >= Nnodes - 2, "Unexpected low-rank collapse in G[lam_k, r]: rk6=" + rk6);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       ell={0} (m={1}, {2}x{3}): dlog sv=[{4:F2}, {5:F2}, {6:F3}] | G sv1={7:F2}, sv4={8:F2}, sv8={9:F2}, sv16={10:F2}, sv24={11:E2} | rk(1e-6)={12}/{3}, rk(1e-12)={13}/{3} PASS",
                    ell, modM, Nnodes, Mfreq, svLog[0], svLog[3], svLog[9], svG[0], svG[3], svG[7], svG[15], svG[23], rk6, rk12));
            }
            // Exact node_freq_bilinear_rank_bound test
            {
                int N = 12, M = 10, R = 4;
                Complex[,] aF = new Complex[R, N], bF = new Complex[R, M], Gf = new Complex[N, M];
                Random rng = new Random(1602);
                for (int u = 0; u < R; u++)
                {
                    for (int k = 0; k < N; k++) aF[u, k] = new Complex(rng.NextDouble() - 0.5, rng.NextDouble() - 0.5);
                    for (int r = 0; r < M; r++) bF[u, r] = new Complex(rng.NextDouble() - 0.5, rng.NextDouble() - 0.5);
                }
                for (int k = 0; k < N; k++) for (int r = 0; r < M; r++) { Complex s = Complex.Zero; for (int u = 0; u < R; u++) s += aF[u, k] * bF[u, r]; Gf[k, r] = s; }
                Complex[] lamVec = new Complex[N], cVec = new Complex[M];
                for (int k = 0; k < N; k++) lamVec[k] = new Complex(rng.NextDouble(), rng.NextDouble());
                for (int r = 0; r < M; r++) cVec[r] = new Complex(rng.NextDouble(), -rng.NextDouble());
                Complex lhs = Complex.Zero; for (int k = 0; k < N; k++) for (int r = 0; r < M; r++) lhs += lamVec[k] * cVec[r] * Gf[k, r];
                Complex rhs = Complex.Zero;
                for (int u = 0; u < R; u++)
                {
                    Complex ak = Complex.Zero, br = Complex.Zero;
                    for (int k = 0; k < N; k++) ak += lamVec[k] * aF[u, k];
                    for (int r = 0; r < M; r++) br += cVec[r] * bF[u, r];
                    rhs += ak * br;
                }
                double rel = Complex.Abs(lhs - rhs) / Complex.Abs(lhs);
                double[] svRank = ComplexSingularValuesDescending(Gf);
                Assert(rel < 1e-13 && svRank[R] < 1e-7 * svRank[0], "Bilinear rank identity failed: ratio=" + (svRank[R] / svRank[0]));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       node_freq_bilinear_rank_bound (12x10, R=4): bilinear err={0:E2}, sv[4]/sv[0]={1:E2} PASS", rel, svRank[R] / svRank[0]));
            }

            // A.3 Regrouping conservation & (delta, beta) ladder
            Console.WriteLine("\n  A.3) Regrouping Rate Invariance (r = 1..4), Ungrouped g=1 Blowup, & (delta, beta) Ladder (q = 2^256):");
            foreach (int r in new int[] { 1, 2, 3, 4 })
            {
                double alphaR = 4.0 / r, betaR = 1.0 * r, cOptR = Math.Sqrt(alphaR / betaR);
                double balancedR = alphaR / (2.0 * cOptR) + betaR * cOptR / 2.0;
                Assert(Math.Abs(cOptR - 2.0 / r) < 1e-14 && Math.Abs(balancedR - 2.0) < 1e-14, "Regrouping invariance failed");
            }
            foreach (int n in new int[] { 256, 4096, 65536, 131072, 262144 })
            {
                double log2n = Math.Log(n, 2.0);
                double grouped = 2.0 * Math.Sqrt(n * log2n), ungrouped = 0.5 * Math.Sqrt(n) * log2n;
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       n={0,4} (log2 n={1,2:F0}): grouped L[1/2,2]={2,6:F2}b | ungrouped g=1 ({3,6:F2}b) {4}",
                    n, log2n, grouped, ungrouped, (grouped < ungrouped) ? "< ungrouped (blowup!)" : ">= ungrouped"));
            }
            double lnq = 256.0 * Math.Log(2.0), sScale = Math.Sqrt(lnq * Math.Log(lnq)) / Math.Log(2.0);
            var ladder = new Tuple<string, double, double>[] {
                Tuple.Create("GLV-2D + discrete shells (ScheduleGLV)", 4.0, 1.0),
                Tuple.Create("GLV-2D + 1-param radial (ScheduleTwo)", 2.0, 1.0),
                Tuple.Create("GLV-2D + Y^1 linear lift (delta=1, beta=1)", 1.0, 1.0),
                Tuple.Create("GLV-2D + N=poly (ScheduleSqrtTwo: delta=0,beta=1)", 0.0, 1.0),
                Tuple.Create("GLS-4D + Y^2 lift (delta=2, beta=0.5)", 2.0, 0.5),
                Tuple.Create("GLS-4D + Y^1 lift (delta=1, beta=0.5)", 1.0, 0.5),
                Tuple.Create("GLS-4D + N=poly (delta=0, beta=0.5)", 0.0, 0.5)
            };
            foreach (var row in ladder)
            {
                double cVal = Math.Sqrt((row.Item2 + 2.0) * row.Item3);
                double bits = cVal * sScale;
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       {0,-50}: delta={1:F0}, beta={2:F1} -> c={3:F3} | q=2^256 bare = 2^{4:F2}",
                    row.Item1, row.Item2, row.Item3, cVal, bits));
            }
            Console.WriteLine("  [PASS] Part A completed.");
        }

        // =====================================================================
        // PART B: Attacking Hidden Work D_* (Block-Arrow Partial Siegel, Finite-n=256, Primal)
        // =====================================================================

        static void RunPartB()
        {
            Console.WriteLine("\n==========================================================================================");
            Console.WriteLine("PART B: ATTACKING HIDDEN WORK D_* (BLOCK-ARROW PARTIAL SIEGEL, FINITE-n=256, PRIMAL)");
            Console.WriteLine("==========================================================================================");

            // B.1 Exactness & zero fill-in verification of EvalBlockArrowPartialSiegel
            Console.WriteLine("\n  B.1) Block-Arrow Partial-Siegel Exactness & Fill-In Audit (vs Dense ThmC+ & Direct):");
            // Dense ThmC+ vs Block-Arrow cross-check at S=4 (s0=2,h1=2,b=1, m=31)
            {
                int s0 = 2, h1 = 2, b = 1, S = 4;
                double[,] A4, C4; double[] a4, L4;
                BuildBlockArrowModMInstance(s0, h1, b, 31L, 0.8, 1.0 / 31.0, false, 100, out A4, out a4, out C4, out L4);
                SiegelResult sr4 = SiegelReduceBKZ(A4, a4, C4, L4);
                double[,] Cred4 = new double[S, S]; double[] Lred4 = new double[S];
                for (int i = 0; i < S; i++) { Lred4[i] = sr4.Zeta[i].Real; for (int j = 0; j < S; j++) Cred4[i, j] = 0.5 * sr4.X[i, j]; }
                double cYc4 = 0.0; for (int i = 0; i < S; i++) for (int j = 0; j < S; j++) cYc4 += sr4.CenterC[i] * sr4.Y[i, j] * sr4.CenterC[j];
                Complex denseThmC4 = Complex.Exp(sr4.LogPref + new Complex(Math.PI * cYc4, 0.0)) * EvalViaTheoremCPlusStreaming(sr4.Y, sr4.CenterC, Cred4, Lred4);
                Complex siegRef4 = EvalThetaFromSiegel(sr4, 16.0);
                long bo4, hp4, pb4;
                Complex arrow4 = EvalBlockArrowPartialSiegel(s0, h1, b, A4, a4, C4, L4, out bo4, out hp4, out pb4);
                double relThmC = Complex.Abs(arrow4 - denseThmC4) / Math.Max(1.0, Complex.Abs(denseThmC4));
                double relSieg4 = Complex.Abs(arrow4 - siegRef4) / Math.Max(1.0, Complex.Abs(siegRef4));
                Assert(relThmC < 1e-11 && relSieg4 < 1e-12, "S=4 Arrow vs Dense ThmC+/Siegel mismatch");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       (s0=2,h1=2,b=1) S=4,  m=31 : rel(DenseThmC+)={0:E2}, rel(Siegel)={1:E2} | hubPts={2}, brOps={3} PASS",
                    relThmC, relSieg4, hp4, bo4));
            }
            var baTests = new Tuple<int, int, int, long, double, double, Tuple<int, string>>[] {
                Tuple.Create(2, 2, 2, 31L,    0.8, 1.0/31.0,    Tuple.Create(101, "(s0=2,h1=2,b=2) S=6,  m=31")),
                Tuple.Create(2, 2, 2, 97L,    0.8, 1.0/97.0,    Tuple.Create(102, "(s0=2,h1=2,b=2) S=6,  m=97")),
                Tuple.Create(2, 2, 2, 1009L,  0.8, 1.0/1009.0,  Tuple.Create(103, "(s0=2,h1=2,b=2) S=6,  m=1009")),
                Tuple.Create(2, 3, 2, 97L,    0.9, 1.0/97.0,    Tuple.Create(104, "(s0=2,h1=3,b=2) S=8,  m=97")),
                Tuple.Create(2, 3, 2, 1009L,  0.9, 1.0/1009.0,  Tuple.Create(105, "(s0=2,h1=3,b=2) S=8,  m=1009")),
                Tuple.Create(2, 2, 3, 97L,    0.9, 1.0/97.0,    Tuple.Create(106, "(s0=2,h1=2,b=3) S=8,  m=97")),
                Tuple.Create(2, 2, 3, 65537L, 0.9, 1.0/65537.0, Tuple.Create(107, "(s0=2,h1=2,b=3) S=8,  m=65537"))
            };
            foreach (var tc in baTests)
            {
                int s0 = tc.Item1, h1 = tc.Item2, b = tc.Item3;
                double[,] A, C; double[] a, L;
                BuildBlockArrowModMInstance(s0, h1, b, tc.Item4, tc.Item5, tc.Item6, false, tc.Item7.Item1, out A, out a, out C, out L);
                SiegelResult srDense = SiegelReduceBKZ(A, a, C, L);
                Complex siegRef = EvalThetaFromSiegel(srDense, 16.0);

                long brOps, hubPts, pkBytes;
                Complex arrowVal = EvalBlockArrowPartialSiegel(s0, h1, b, A, a, C, L, out brOps, out hubPts, out pkBytes);
                double rel = Complex.Abs(arrowVal - siegRef) / Math.Max(1.0, Complex.Abs(siegRef));
                Assert(rel < 1e-12, "BlockArrow vs Global Siegel mismatch on " + tc.Item7.Item2 + ": " + rel);

                // Count nonzero branch-to-branch off-diagonals in Global Siegel vs Partial Siegel (= 0)
                int brPairsTotal = 0, brPairsGlobalFill = 0;
                for (int nu1 = 0; nu1 < h1; nu1++)
                    for (int nu2 = nu1 + 1; nu2 < h1; nu2++)
                        for (int r1 = 0; r1 < b; r1++)
                            for (int r2 = 0; r2 < b; r2++)
                            {
                                brPairsTotal++;
                                if (Complex.Abs(srDense.Omega[s0 + nu1 * b + r1, s0 + nu2 * b + r2]) > 1e-9) brPairsGlobalFill++;
                            }
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       {0,-29}: rel_err={1:E2} | GlobalFill={2}/{3} -> PartialFill=0/{3} | hubPts={4}, brOps={5} PASS",
                    tc.Item7.Item2, rel, brPairsGlobalFill, brPairsTotal, hubPts, brOps));
            }

            // Modular hub-coset decoupling check (A_{0,nu} = 0, x = r + m q) at s0=2, h1=2, b=2, m=5, 7
            foreach (long mCos in new long[] { 5, 7 })
            {
                int s0 = 2, h1 = 2, b = 2, S = 6;
                double[,] A, C; double[] a, L;
                BuildBlockArrowModMInstance(s0, h1, b, mCos, 0.25, 0.45, true, (int)(300 + mCos), out A, out a, out C, out L);
                long d1, d2, d3;
                Complex refVal = EvalBlockArrowPartialSiegel(s0, h1, b, A, a, C, L, out d1, out d2, out d3);
                // Direct coset sum x = r + m * q over r in {0..m-1}^2
                Complex[,] Om = new Complex[S, S]; Complex[] zeta = new Complex[S];
                for (int i = 0; i < S; i++) { double aai = 0.0; for (int j = 0; j < S; j++) { Om[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
                double quadA = 0.0; for (int i = 0; i < S; i++) for (int j = 0; j < S; j++) quadA += a[i] * A[i, j] * a[j];
                BranchSiegelTrace[] trs = new BranchSiegelTrace[h1];
                for (int nu = 0; nu < h1; nu++)
                {
                    Complex[,] OmNu = new Complex[b, b];
                    for (int i = 0; i < b; i++) for (int j = 0; j < b; j++) OmNu[i, j] = Om[s0 + nu * b + i, s0 + nu * b + j];
                    trs[nu] = SiegelReduceBranchWithTrace(OmNu);
                }
                Complex cosetSum = Complex.Zero;
                double[,] m2A00 = ScaleRealMat(new double[,] { { A[0, 0], A[0, 1] }, { A[1, 0], A[1, 1] } }, Math.PI * mCos * mCos);
                double[,] Lhub = CholeskyLower(m2A00);
                for (int r0 = 0; r0 < mCos; r0++)
                    for (int r1 = 0; r1 < mCos; r1++)
                    {
                        Complex brProd = Complex.One;
                        Complex[] zNu = new Complex[b];
                        for (int nu = 0; nu < h1; nu++)
                        {
                            int off = s0 + nu * b;
                            for (int j = 0; j < b; j++) zNu[j] = zeta[off + j] + Om[0, off + j] * r0 + Om[1, off + j] * r1;
                            long tmp; brProd *= EvalBranchFromTrace(trs[nu], zNu, 14.0, out tmp);
                        }
                        double[] shQ = new double[] { (r0 - a[0]) / mCos, (r1 - a[1]) / mCos };
                        Complex hubTheta = Complex.Zero;
                        EnumEllipsoid(Lhub, shQ, 42.0, delegate(int[] qv, double eQ)
                        {
                            double x0 = r0 + mCos * qv[0], x1 = r1 + mCos * qv[1];
                            Complex xp = Om[0, 0] * x0 * x0 + 2.0 * Om[0, 1] * x0 * x1 + Om[1, 1] * x1 * x1 + 2.0 * (zeta[0] * x0 + zeta[1] * x1);
                            hubTheta += Complex.Exp(Complex.ImaginaryOne * Math.PI * xp);
                        });
                        cosetSum += hubTheta * brProd;
                    }
                cosetSum *= Complex.Exp(new Complex(-Math.PI * quadA, 0.0));
                double relCos = Complex.Abs(cosetSum - refVal) / Math.Max(1.0, Complex.Abs(refVal));
                Assert(relCos < 1e-12, "Modular hub-coset decoupling mismatch: " + relCos);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Hub-coset decoupling x = r + {0}*q (A_{{0,nu}}=0): rel_err={1:E2} PASS", mCos, relCos));
            }

            // Live scaling benchmark through S = 26 (s0=2, b=3, h1=2..8) + honest wide m=65537 comparison
            Console.WriteLine("\n  B.1b) Live Partial-Siegel Scaling (s0=2, b=3, Y00~I, S=8..26) & Honest Wide Modular Comparison (m=65537, b_req=128):");
            double invLn2 = 1.0 / Math.Log(2.0);
            foreach (int h1 in new int[] { 2, 3, 4, 6, 8 })
            {
                int s0 = 2, b = 3, S = s0 + h1 * b;
                double[,] A, C; double[] a, L;
                BuildBlockArrowModMInstance(s0, h1, b, 65537L, 1.0, 1.0 / 65537.0, false, 700 + h1, out A, out a, out C, out L);
                Stopwatch swLive = Stopwatch.StartNew();
                long brOps, hubPts, pkBytes;
                Complex val = EvalBlockArrowPartialSiegel(s0, h1, b, A, a, C, L, out brOps, out hubPts, out pkBytes);
                swLive.Stop();
                Assert(!double.IsNaN(val.Real), "NaN in live S=26 block-arrow eval");
                double denseBits = Math.Log(S + 1.0) * invLn2 + 2.0 * S;
                double liveBits = Math.Log(Math.Max(1.0, (double)hubPts * h1 * 4.0 * 64.0)) * invLn2; // if each branch uses ThmC+(b=3)
                double mWide = 65537.0;
                double hubWideS2 = SaddlePointLog2Bound(new double[] { 1.0 / mWide, 1.0 / mWide }, 128.0 * Math.Log(2.0) / Math.PI);
                double hubWideS4 = SaddlePointLog2Bound(new double[] { 1.0 / mWide, 1.0 / mWide, 1.0 / mWide, 1.0 / mWide }, 128.0 * Math.Log(2.0) / Math.PI);
                double brCost = Math.Log(h1 * 4.0 * 64.0) * invLn2; // (b+1)*4^b at b=3 is 256 (8 bits)
                double arrowWideS2 = hubWideS2 + brCost;
                double arrowWideS4 = hubWideS4 + brCost;
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       h1={0} (S={1,2}): Live(Y00~I) {2,5:F2} ms, {3,7}, hub={4,3}, brPts={5,5} | Dense ThmC+={6,5:F1}b | Arrow(m=65537, s0=2)={7,5:F1}b (save {8,6:+0.0;-0.0;0.0}b) | (s0=4)={9,5:F1}b",
                    h1, S, swLive.Elapsed.TotalMilliseconds, FormatBytes(pkBytes), hubPts, brOps, denseBits, arrowWideS2, denseBits - arrowWideS2, arrowWideS4));
            }

            // B.2 Joint Finite-n Optimizer (n = 256, 384, 521)
            Console.WriteLine("\n  B.2) Exact Joint Finite-n=256 (plus 384, 521) Parameter Optimizer vs Pollard's Rho:");
            Console.WriteLine("       (Remember: outer RateSqrtSix numbers assume O_poly/outer 2^(2*C*sqrt(n)) constant factors omitted)");
            {
                int n = 256, a = 16; long B = 273; // B_eis(256) = 16^2+16+1 = 273 (8.093 bits), k_glv=4
                double logB = Math.Log(B, 2.0);
                for (int d = 4; d <= 16; d += 2)
                {
                    int h1 = d / 2;
                    int g = (int)Math.Ceiling((double)a / d);
                    double logY = g * logB;
                    double outerBits = Math.Log(Math.Pow(2.0, 2.0 * logY) + Math.Pow(2.0, 4.0 * logY) * Math.Pow(n, 0.5 * d), 2.0);
                    // Tightest power-of-2 Y >= 2^(128/d)
                    double logYtight = Math.Max(logB, 128.0 / d);
                    double outerTight = Math.Log(Math.Pow(2.0, 2.0 * logYtight) + Math.Pow(2.0, 4.0 * logYtight) * Math.Pow(n, 0.5 * d), 2.0);
                    int sMacro = 2 + 3 * h1; // s0=2 + 3*h1 (or s0=2 + 8*h1? Using baseline s_macro = 2 + 3*h1)
                    double denseBits = Math.Log(sMacro + 1.0) * invLn2 + 2.0 * sMacro;
                    double hubWide2 = SaddlePointLog2Bound(new double[] { 1.0 / 65537.0, 1.0 / 65537.0 }, 128.0 * Math.Log(2.0) / Math.PI);
                    double arrowWide = hubWide2 + Math.Log(h1 * 4.0 * 64.0) * invLn2; // b=3 branch ThmC+
                    double arrowDamped = Math.Log(9.0 * h1 * 4.0 * 64.0) * invLn2; // Y00~I hub (~9 pts)
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "       n=256 d={0,2} (h1={1}, s_mac={2,2}, g={3}): OuterCeil={4,6:F2}b | TightY={5,6:F2}b | +DenseThmC+={6,6:F2}b | +ArrowWide={7,6:F2}b | +ArrowDamp={8,6:F2}b (vs Rho 128.0b)",
                        d, h1, sMacro, g, outerBits, outerTight, outerTight + denseBits, outerTight + arrowWide, outerTight + arrowDamped));
                }
                // Show 384-bit & 521-bit crossover points with ArrowWide vs DenseThmC+
                foreach (int nb in new int[] { 256, 384, 521 })
                {
                    int ab = (int)Math.Ceiling(Math.Sqrt(nb));
                    int kb = (int)Math.Ceiling(nb / (4.0 * ab));
                    double Ab = Math.Pow(2.0, kb), Bb = Ab * Ab + Ab + 1.0, logBb = Math.Log(Bb, 2.0);
                    double bestTightD = 1e30, bestArrowW = 1e30, bestArrowD = 1e30; int bd = 0;
                    for (int d = 4; d <= 24; d += 2)
                    {
                        int h1 = d / 2, sMac = 2 + 3 * h1;
                        double logYt = Math.Max(logBb, (0.5 * nb) / d);
                        double oT = Math.Log(Math.Pow(2.0, 2.0 * logYt) + Math.Pow(2.0, 4.0 * logYt) * Math.Pow(nb, 0.5 * d), 2.0);
                        double dB = Math.Log(sMac + 1.0) * invLn2 + 2.0 * sMac;
                        double hubW2 = SaddlePointLog2Bound(new double[] { 1.0 / 65537.0, 1.0 / 65537.0 }, 128.0 * Math.Log(2.0) / Math.PI);
                        double aW = hubW2 + Math.Log(h1 * 4.0 * 64.0) * invLn2;
                        double aD = Math.Log(9.0 * h1 * 4.0 * 64.0) * invLn2;
                        if (oT + aW < bestArrowW) { bestTightD = oT + dB; bestArrowW = oT + aW; bestArrowD = oT + aD; bd = d; }
                    }
                    double rhoB = 0.5 * nb;
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "       Best nb={0} (d={1,2}): DenseThmC+={2,6:F2}b | ArrowWide={3,6:F2}b | ArrowDamp={4,6:F2}b | PollardRho={5,5:F1}b",
                        nb, bd, bestTightD, bestArrowW, bestArrowD, rhoB));
                }
            }

            // B.3 Precision-Tightened Primal Ellipsoid vs ThmC+ Crossover (primal_beats_thmC_plus_criterion)
            Console.WriteLine("\n  B.3) Precision-Tightened Primal Ellipsoid (det Y' = 1) vs ThmC+ ((s+1)*4^s) Crossover:");
            double thresh = 2.0 * Math.E * Math.Log(2.0);
            Assert(thresh < 4.0, "2 e ln 2 < 4 failed");
            foreach (int bReq in new int[] { 32, 48, 53, 64, 96, 128 })
            {
                Console.Write(string.Format(CultureInfo.InvariantCulture, "       b_req={0,3} (b/4={1,4:F1}): ", bReq, bReq / 4.0));
                foreach (int s in new int[] { 8, 12, 16, 20, 24, 32 })
                {
                    double thmC = Math.Log(s + 1.0) * invLn2 + 2.0 * s;
                    double[] onesS = new double[s]; for (int i = 0; i < s; i++) onesS[i] = 1.0;
                    double primalSad = SaddlePointLog2Bound(onesS, bReq * Math.Log(2.0) / Math.PI);
                    double primalAnalytic = (0.5 * s) * Math.Log(thresh * bReq / s, 2.0);
                    if (bReq <= 4 * s) Assert(primalAnalytic < 2.0 * s, "Analytical Primal bound failed at b<=4s");
                    string tag = (primalSad < thmC) ? string.Format(CultureInfo.InvariantCulture, "{0:F1}<{1:F1}", primalSad, thmC)
                                                    : string.Format(CultureInfo.InvariantCulture, "{0:F1}>{1:F1}", primalSad, thmC);
                    Console.Write(string.Format(CultureInfo.InvariantCulture, "s={0,2}:{1,-10} ", s, tag));
                }
                Console.WriteLine();
            }
            Console.WriteLine("       [INFO] Exp13 padded-plateau ||c||_1 in [2.31, 4.96] cuts filter weight range ~32b -> ~3b (dynamic-range drop toward lower b_req).");
            Console.WriteLine("  [PASS] Part B completed.");
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP16 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
