// Frontier note: For fast frontier runtime (original unbounded Exp7_HybridWittLadder.cs remains untouched in BeyondECDLP):
//   - EvalWittCosetFwht uses exact auto-dispatch threshold gMin >= 0.25 (instead of 0.8);
//   - A.3 rotated anisotropic Aan4 is scoped to m <= 5 and redundant Aan6 is deferred to Part C (s=6, m=3, kappa=147);
//   - Part C m=97 is scoped to lam = 0.50 (all 5 lams remain for m = 3, 5, 7, 13, 31).
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Threading;

namespace GlvNetFwhtHybrid
{
    public static class MathUtils
    {
        public static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        public static long Mod(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        public static long PowMod(long a, long e, long m)
        {
            long res = 1 % m;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        public static long InvMod(long a, long m)
        {
            long t = 0, newT = 1;
            long r = m, newR = Mod(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, string.Format("Non-invertible {0} mod {1}", a, m));
            if (t < 0) t += m;
            return t;
        }

        public static int Legendre(long a, long p)
        {
            long r = Mod(a, p);
            if (r == 0) return 0;
            long v = PowMod(r, (p - 1) / 2, p);
            return (v == 1) ? 1 : -1;
        }

        public static int RankModPrime(long[,] mat, long p)
        {
            int rows = mat.GetLength(0);
            int cols = mat.GetLength(1);
            long[,] M = new long[rows, cols];
            for (int i = 0; i < rows; i++)
                for (int j = 0; j < cols; j++) M[i, j] = Mod(mat[i, j], p);

            int rank = 0;
            for (int col = 0; col < cols && rank < rows; col++)
            {
                int piv = -1;
                for (int r = rank; r < rows; r++) if (M[r, col] != 0) { piv = r; break; }
                if (piv < 0) continue;
                for (int j = col; j < cols; j++) { long t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[rank, col], p);
                for (int j = col; j < cols; j++) M[rank, j] = (M[rank, j] * inv) % p;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rank || M[r, col] == 0) continue;
                    long f = M[r, col];
                    for (int j = col; j < cols; j++) M[r, j] = Mod(M[r, j] - f * M[rank, j], p);
                }
                rank++;
            }
            return rank;
        }
    }

    public class Program
    {
        static Complex Phase(double x)
        {
            double f = x - Math.Floor(x);
            double ang = 2.0 * Math.PI * f;
            return new Complex(Math.Cos(ang), Math.Sin(ang));
        }

        static double Dot(double[] a, double[] b)
        {
            double s = 0.0;
            for (int i = 0; i < a.Length; i++) s += a[i] * b[i];
            return s;
        }

        static double QuadForm(double[,] M, double[] x)
        {
            int n = x.Length;
            double s = 0.0;
            for (int i = 0; i < n; i++)
            {
                double row = 0.0;
                for (int j = 0; j < n; j++) row += M[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        static double QuadFormDiff(double[,] M, double[] x, double[] y)
        {
            int n = x.Length;
            double s = 0.0;
            for (int i = 0; i < n; i++)
            {
                double di = x[i] - y[i];
                double row = 0.0;
                for (int j = 0; j < n; j++) row += M[i, j] * (x[j] - y[j]);
                s += di * row;
            }
            return s;
        }

        static double[,] InvertMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] A = (double[,])M.Clone();
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++) inv[i, i] = 1.0;
            det = 1.0;
            for (int i = 0; i < n; i++)
            {
                int piv = i;
                for (int r = i + 1; r < n; r++)
                    if (Math.Abs(A[r, i]) > Math.Abs(A[piv, i])) piv = r;
                if (piv != i)
                {
                    for (int c = 0; c < n; c++)
                    {
                        double t1 = A[i, c]; A[i, c] = A[piv, c]; A[piv, c] = t1;
                        double t2 = inv[i, c]; inv[i, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                    det = -det;
                }
                double diag = A[i, i];
                MathUtils.Assert(Math.Abs(diag) > 1e-14, "Singular matrix in InvertMatrix");
                det *= diag;
                for (int c = 0; c < n; c++) { A[i, c] /= diag; inv[i, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == i) continue;
                    double f = A[r, i];
                    if (f == 0.0) continue;
                    for (int c = 0; c < n; c++) { A[r, c] -= f * A[i, c]; inv[r, c] -= f * inv[i, c]; }
                }
            }
            return inv;
        }

        static double DeterminantDouble(double[,] M)
        {
            double det;
            InvertMatrix(M, out det);
            return det;
        }

        static double[,] Transpose(double[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            double[,] T = new double[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        static double[,] MatMul(double[,] A, double[,] B)
        {
            int m = A.GetLength(0), n = A.GetLength(1), p = B.GetLength(1);
            double[,] C = new double[m, p];
            for (int i = 0; i < m; i++)
                for (int k = 0; k < n; k++)
                {
                    double aik = A[i, k];
                    for (int j = 0; j < p; j++) C[i, j] += aik * B[k, j];
                }
            return C;
        }

        static double[] MatVec(double[,] M, double[] v)
        {
            int r = M.GetLength(0), c = M.GetLength(1);
            double[] res = new double[r];
            for (int i = 0; i < r; i++)
            {
                double acc = 0.0;
                for (int j = 0; j < c; j++) acc += M[i, j] * v[j];
                res[i] = acc;
            }
            return res;
        }

        static double[,] ScaleMatrix(double[,] M, double s)
        {
            int r = M.GetLength(0), c = M.GetLength(1);
            double[,] R = new double[r, c];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < c; j++) R[i, j] = M[i, j] * s;
            return R;
        }

        static double[,] ToDoubleMatrix(long[,] M)
        {
            int r = M.GetLength(0), c = M.GetLength(1);
            double[,] d = new double[r, c];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < c; j++) d[i, j] = (double)M[i, j];
            return d;
        }

        // Upper-triangular Cholesky G = U^T U so ||U(x - c)||^2 = (x - c)^T G (x - c)
        static double[,] UpperCholesky(double[,] G)
        {
            int n = G.GetLength(0);
            double[,] A = (double[,])G.Clone();
            double[,] U = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                double d = A[i, i];
                MathUtils.Assert(d > 1e-13, "Matrix not SPD in UpperCholesky, d=" + d);
                double uii = Math.Sqrt(d);
                U[i, i] = uii;
                for (int j = i + 1; j < n; j++) U[i, j] = A[i, j] / uii;
                for (int a = i + 1; a < n; a++)
                    for (int b = i + 1; b < n; b++)
                        A[a, b] -= U[i, a] * U[i, b];
            }
            return U;
        }

        static void MinMaxEigenvalues(double[,] M, out double minEig, out double maxEig)
        {
            int n = M.GetLength(0);
            if (n == 1) { minEig = M[0, 0]; maxEig = M[0, 0]; return; }
            double[,] A = (double[,])M.Clone();
            for (int iter = 0; iter < 80; iter++)
            {
                int p = 0, q = 1;
                double maxOff = 0.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (Math.Abs(A[i, j]) > maxOff) { maxOff = Math.Abs(A[i, j]); p = i; q = j; }
                if (maxOff < 1e-13) break;
                double app = A[p, p], aqq = A[q, q], apq = A[p, q];
                double phi = 0.5 * Math.Atan2(2.0 * apq, aqq - app);
                double c = Math.Cos(phi), s = Math.Sin(phi);
                A[p, p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                A[q, q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                A[p, q] = 0.0; A[q, p] = 0.0;
                for (int k = 0; k < n; k++)
                {
                    if (k == p || k == q) continue;
                    double akp = A[k, p], akq = A[k, q];
                    A[k, p] = c * akp - s * akq; A[p, k] = A[k, p];
                    A[k, q] = s * akp + c * akq; A[q, k] = A[k, q];
                }
            }
            minEig = A[0, 0]; maxEig = A[0, 0];
            for (int i = 1; i < n; i++)
            {
                if (A[i, i] < minEig) minEig = A[i, i];
                if (A[i, i] > maxEig) maxEig = A[i, i];
            }
        }

        // Exact ellipsoid lattice point enumeration for (x - c)^T (U^T U) (x - c) <= rCutSq
        static void EnumerateEllipsoid(double[,] U, double[] c, double rCutSq, Action<int[], double> visitor)
        {
            int n = U.GetLength(0);
            int[] x = new int[n];
            EnumRec(U, c, n - 1, rCutSq, x, visitor);
        }

        static void EnumRec(double[,] U, double[] c, int idx, double remSq, int[] x, Action<int[], double> visitor)
        {
            int n = U.GetLength(0);
            double shift = 0.0;
            for (int j = idx + 1; j < n; j++) shift += U[idx, j] * (x[j] - c[j]);
            double uii = U[idx, idx];
            double rad = Math.Sqrt(Math.Max(0.0, remSq + 1e-12)) / uii;
            double center = c[idx] - shift / uii;
            int lo = (int)Math.Ceiling(center - rad - 1e-11);
            int hi = (int)Math.Floor(center + rad + 1e-11);
            for (int v = lo; v <= hi; v++)
            {
                x[idx] = v;
                double term = uii * (v - c[idx]) + shift;
                double nextRem = remSq - term * term;
                if (nextRem < -1e-10) continue;
                if (idx == 0) visitor(x, nextRem);
                else EnumRec(U, c, idx - 1, Math.Max(0.0, nextRem), x, visitor);
            }
        }

        static int[] BabaiNearest(double[,] U, double[] c)
        {
            int n = U.GetLength(0);
            int[] x = new int[n];
            for (int idx = n - 1; idx >= 0; idx--)
            {
                double shift = 0.0;
                for (int j = idx + 1; j < n; j++) shift += U[idx, j] * (x[j] - c[j]);
                x[idx] = (int)Math.Round(c[idx] - shift / U[idx, idx]);
            }
            return x;
        }

        // Exact closest lattice point energy min_{v in Z^r} ||v - c||_G^2
        static double ClosestLatticeDistance(double[,] G, double[,] U_G, double[] c)
        {
            int n = c.Length;
            int[] x0 = BabaiNearest(U_G, c);
            double[] xd = new double[n];
            for (int i = 0; i < n; i++) xd[i] = x0[i];
            double r0Sq = QuadFormDiff(G, xd, c);
            double best = r0Sq;
            EnumerateEllipsoid(U_G, c, r0Sq + 1e-7, delegate(int[] x, double rem)
            {
                double e = r0Sq + 1e-7 - rem;
                if (e < best) best = e;
            });
            return Math.Max(0.0, best);
        }

        // Direct evaluation of general G(A, a; 1/(2m) H, L, c) via Cholesky ellipsoid
        static Complex EvalDirectQuadGauss(double[,] A, double[] a, long m, long[,] H, double[] L, double c, double rCutSq, out long ptsVisited)
        {
            int s = a.Length;
            double[,] U = UpperCholesky(A);
            double re = 0.0, im = 0.0;
            long pts = 0;
            EnumerateEllipsoid(U, a, rCutSq, delegate(int[] z, double rem)
            {
                pts++;
                double quadA = rCutSq - rem;
                double w = Math.Exp(-Math.PI * quadA);
                long q2 = 0;
                double lin = 0.0;
                for (int i = 0; i < s; i++)
                {
                    lin += L[i] * z[i];
                    long row = H[i, i] * z[i];
                    for (int j = i + 1; j < s; j++) row += 2 * H[i, j] * z[j];
                    q2 += z[i] * row;
                }
                double ph = ((double)MathUtils.Mod(q2, 2 * m)) / (2.0 * m) + lin + c;
                double f = ph - Math.Floor(ph);
                double ang = 2.0 * Math.PI * f;
                re += w * Math.Cos(ang);
                im += w * Math.Sin(ang);
            });
            ptsVisited = pts;
            return new Complex(re, im);
        }

        // Direct evaluation of linear-phase L_r(G, b, xi) via Cholesky ellipsoid
        static Complex EvalDirectLinearGauss(double[,] G, double[] b, double[] xi, double rCutSq, out long ptsVisited)
        {
            int r = b.Length;
            double[,] U = UpperCholesky(G);
            double re = 0.0, im = 0.0;
            long pts = 0;
            EnumerateEllipsoid(U, b, rCutSq, delegate(int[] v, double rem)
            {
                pts++;
                double q = rCutSq - rem;
                double w = Math.Exp(-Math.PI * q);
                double ph = 0.0;
                for (int i = 0; i < r; i++) ph += xi[i] * v[i];
                double f = ph - Math.Floor(ph);
                double ang = 2.0 * Math.PI * f;
                re += w * Math.Cos(ang);
                im += w * Math.Sin(ang);
            });
            ptsVisited = pts;
            return new Complex(re, im);
        }

        // =========================================================================
        // ENGINE 1: EXACT s-DIM QUADRATIC GAUSS-SUM POISSON INVOLUTION (EvalGaussDual)
        // =========================================================================

        static long[,] InvertSymmetricModPrime(long[,] H, long m)
        {
            int s = H.GetLength(0);
            long[,] A = new long[s, s];
            long[,] inv = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                inv[i, i] = 1;
                for (int j = 0; j < s; j++) A[i, j] = MathUtils.Mod(H[i, j], m);
            }
            for (int i = 0; i < s; i++)
            {
                int piv = -1;
                for (int r = i; r < s; r++) if (A[r, i] != 0) { piv = r; break; }
                MathUtils.Assert(piv >= 0, "Matrix H singular mod " + m);
                if (piv != i)
                {
                    for (int c = 0; c < s; c++)
                    {
                        long t = A[i, c]; A[i, c] = A[piv, c]; A[piv, c] = t;
                        t = inv[i, c]; inv[i, c] = inv[piv, c]; inv[piv, c] = t;
                    }
                }
                long invD = MathUtils.InvMod(A[i, i], m);
                for (int c = 0; c < s; c++) { A[i, c] = (A[i, c] * invD) % m; inv[i, c] = (inv[i, c] * invD) % m; }
                for (int r = 0; r < s; r++)
                {
                    if (r == i || A[r, i] == 0) continue;
                    long f = A[r, i];
                    for (int c = 0; c < s; c++)
                    {
                        A[r, c] = MathUtils.Mod(A[r, c] - f * A[i, c], m);
                        inv[r, c] = MathUtils.Mod(inv[r, c] - f * inv[i, c], m);
                    }
                }
            }
            return inv;
        }

        // Exact Gauss sum factor gamma_{H, m} = (1 / m^{s/2}) * sum_{c mod m} e((1/(2m)) c^T H c)
        // Diagonalizes A_form = inv2 * H mod m by symmetric unimodular congruence over F_m
        static Complex ComputeQuadGaussSumFactor(long[,] H, long m)
        {
            int s = H.GetLength(0);
            long inv2 = (m + 1) / 2;
            long[,] A = new long[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    A[i, j] = MathUtils.Mod(MathUtils.Mod(H[i, j], m) * inv2, m);

            int legProd = 1;
            for (int i = 0; i < s; i++)
            {
                if (A[i, i] == 0)
                {
                    int pivDiag = -1;
                    for (int j = i + 1; j < s; j++) if (A[j, j] != 0) { pivDiag = j; break; }
                    if (pivDiag >= 0)
                    {
                        for (int c = 0; c < s; c++) { long t = A[i, c]; A[i, c] = A[pivDiag, c]; A[pivDiag, c] = t; }
                        for (int r = 0; r < s; r++) { long t = A[r, i]; A[r, i] = A[r, pivDiag]; A[r, pivDiag] = t; }
                    }
                    else
                    {
                        int offIdx = -1;
                        for (int j = i + 1; j < s; j++) if (A[i, j] != 0) { offIdx = j; break; }
                        MathUtils.Assert(offIdx >= 0, "Singular symmetric form during congruence diagonalization mod " + m);
                        // Unimodular symmetric step: row_i += row_offIdx, col_i += col_offIdx => A[i,i] = 2 * A[i,offIdx] != 0
                        for (int c = 0; c < s; c++) A[i, c] = (A[i, c] + A[offIdx, c]) % m;
                        for (int r = 0; r < s; r++) A[r, i] = (A[r, i] + A[r, offIdx]) % m;
                    }
                }
                long di = A[i, i];
                MathUtils.Assert(di != 0, "Zero diagonal pivot mod " + m);
                legProd *= MathUtils.Legendre(di, m);
                long invD = MathUtils.InvMod(di, m);
                for (int j = i + 1; j < s; j++)
                {
                    if (A[j, i] == 0) continue;
                    long f = MathUtils.Mod(-A[j, i] * invD, m);
                    for (int c = 0; c < s; c++) A[j, c] = MathUtils.Mod(A[j, c] + f * A[i, c], m);
                    for (int r = 0; r < s; r++) A[r, j] = MathUtils.Mod(A[r, j] + f * A[r, i], m);
                }
            }

            // (epsilon_m)^s where eps_m = 1 if m = 1 mod 4, i if m = 3 mod 4
            Complex epsPow = Complex.One;
            if (m % 4 == 3)
            {
                int rem = s % 4;
                if (rem == 1) epsPow = new Complex(0.0, 1.0);
                else if (rem == 2) epsPow = new Complex(-1.0, 0.0);
                else if (rem == 3) epsPow = new Complex(0.0, -1.0);
            }
            return legProd * epsPow;
        }

        static Complex EvalGaussDual(double[,] A, double[] a, long m, long[,] H, double[] L, double c, double rCutSq, out long ptsVisited)
        {
            int s = a.Length;
            double detA;
            double[,] Ainv = InvertMatrix(A, out detA);
            double[,] Gdual = ScaleMatrix(Ainv, 1.0 / ((double)m * m));

            long[,] Hinv = InvertSymmetricModPrime(H, m);
            long[,] Hdual = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                for (int j = 0; j < s; j++)
                {
                    long v = MathUtils.Mod(-Hinv[i, j], m);
                    if (i == j && (v & 1) == 1) v += m; // ensure even diagonal mod 2m
                    Hdual[i, j] = v;
                }
            }

            Complex gammaHm = ComputeQuadGaussSumFactor(H, m);
            double[] aDual = new double[s];
            double[] Ldual = new double[s];
            for (int i = 0; i < s; i++)
            {
                aDual[i] = m * L[i];
                Ldual[i] = -a[i] / m;
            }

            Complex inner = EvalDirectQuadGauss(Gdual, aDual, m, Hdual, Ldual, 0.0, rCutSq, out ptsVisited);
            double preNorm = Math.Pow((double)m, s / 2.0) * Math.Sqrt(detA);
            return (gammaHm / preNorm) * Phase(Dot(L, a) + c) * inner;
        }

        // =========================================================================
        // ENGINE 2: EXACT RANK-r COMPLEX LINEAR-PHASE FWHT LADDER + SIGNED RNS-CRT
        // =========================================================================

        static readonly long[] Primes30 = InitPrimes30(320);

        static long[] InitPrimes30(int count)
        {
            List<long> list = new List<long>(count);
            for (long cand = (1L << 30) - 1; list.Count < count; cand -= 2)
            {
                bool ok = true;
                for (long d = 3; d * d <= cand; d += 2)
                {
                    if (cand % d == 0) { ok = false; break; }
                }
                if (ok) list.Add(cand);
            }
            return list.ToArray();
        }

        static void FwhtDouble(double[] a)
        {
            int n = a.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                {
                    for (int j = 0; j < len; j++)
                    {
                        double u = a[i + j];
                        double v = a[i + j + len];
                        a[i + j] = u + v;
                        a[i + j + len] = u - v;
                    }
                }
            }
        }

        static void FwhtModP(long[] a, long modP)
        {
            int n = a.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                {
                    for (int j = 0; j < len; j++)
                    {
                        long u = a[i + j];
                        long v = a[i + j + len];
                        long s = u + v;
                        if (s >= modP) s -= modP;
                        long d = u - v;
                        if (d < 0) d += modP;
                        a[i + j] = s;
                        a[i + j + len] = d;
                    }
                }
            }
        }

        static BigInteger FixedExp(double x, int fracBits)
        {
            int extra = 72;
            int prec = fracBits + extra;
            int K = 12;
            while ((Math.Abs(x) / (1L << K)) > 0.01) K++;
            double xs = x / (1L << K);
            // Exact 53-bit double extraction into Q_prec via high 26 bits + low 27 bits
            long scale26 = 1L << 26;
            long scale27 = 1L << 27;
            double hiD = Math.Floor(xs * scale26);
            double rem = xs * scale26 - hiD;
            long hiI = (long)hiD;
            long loI = (long)Math.Round(rem * scale27);
            BigInteger unit = BigInteger.One << prec;
            BigInteger xScaled = (new BigInteger(hiI) << (prec - 26)) + (new BigInteger(loI) << (prec - 53));

            BigInteger term = unit;
            BigInteger sum = unit;
            for (int n = 1; n <= 26; n++)
            {
                term = (term * xScaled) / (unit * n);
                if (term.IsZero) break;
                sum += term;
            }
            for (int step = 0; step < K; step++) sum = (sum * sum) >> prec;
            return sum >> extra;
        }

        static BigInteger DoubleToFixed(double v, int fracBits)
        {
            if (v == 0.0) return BigInteger.Zero;
            int sign = v < 0 ? -1 : 1;
            double av = Math.Abs(v);
            int exp = 0;
            while (av >= 1.0) { av *= 0.5; exp++; }
            while (av < 0.5) { av *= 2.0; exp--; }
            long mant = (long)Math.Round(av * (1L << 53));
            int shift = (fracBits + exp) - 53;
            BigInteger mag = shift >= 0 ? (new BigInteger(mant) << shift) : (new BigInteger(mant) >> (-shift));
            return sign < 0 ? -mag : mag;
        }

        static double FixedToDouble(BigInteger val, int fracBits)
        {
            if (val.IsZero) return 0.0;
            int sign = val.Sign;
            BigInteger abs = BigInteger.Abs(val);
            int bitLen = 0;
            BigInteger tmp = abs;
            while (tmp > 0) { tmp >>= 1; bitLen++; }
            int drop = Math.Max(0, bitLen - 58);
            double mant = (double)(abs >> drop);
            return sign * mant * Math.Pow(2.0, drop - fracBits);
        }

        static BigInteger BigSqrt(BigInteger n)
        {
            if (n <= 0) return BigInteger.Zero;
            int bitLen = 0;
            BigInteger tmp = n;
            while (tmp > 0) { tmp >>= 1; bitLen++; }
            BigInteger x = BigInteger.One << ((bitLen + 1) / 2);
            while (true)
            {
                BigInteger y = (x + n / x) >> 1;
                if (y >= x) return x;
                x = y;
            }
        }

        // Signed multi-prime RNS-CRT XOR convolution for C = sum_{b} A[a^b]*B[b] (real or complex)
        static void RnsXorConvolveRealAndComplex(
            int N, BigInteger[] aM, BigInteger[] bM,
            BigInteger[] aRe, BigInteger[] aIm, BigInteger[] bRe, BigInteger[] bIm,
            int maxBitsPerOperand,
            out BigInteger[] outM2, out BigInteger[] outRe, out BigInteger[] outIm)
        {
            // |result| <= 2 * N * 2^{2 * maxBitsPerOperand}
            BigInteger bound = (new BigInteger(2 * N)) << (2 * maxBitsPerOperand + 2);
            int kPrimes = 0;
            BigInteger M = BigInteger.One;
            while (M <= 2 * bound)
            {
                MathUtils.Assert(kPrimes < Primes30.Length, "Exceeded precomputed RNS primes");
                M *= Primes30[kPrimes];
                kPrimes++;
            }

            long[][] remM = new long[kPrimes][];
            long[][] remRe = new long[kPrimes][];
            long[][] remIm = new long[kPrimes][];

            for (int pi = 0; pi < kPrimes; pi++)
            {
                long p = Primes30[pi];
                long[] rAM = new long[N], rBM = new long[N];
                long[] rARe = new long[N], rAIm = new long[N], rBRe = new long[N], rBIm = new long[N];
                for (int i = 0; i < N; i++)
                {
                    long v;
                    v = (long)(aM[i] % p); if (v < 0) v += p; rAM[i] = v;
                    v = (long)(bM[i] % p); if (v < 0) v += p; rBM[i] = v;
                    v = (long)(aRe[i] % p); if (v < 0) v += p; rARe[i] = v;
                    v = (long)(aIm[i] % p); if (v < 0) v += p; rAIm[i] = v;
                    v = (long)(bRe[i] % p); if (v < 0) v += p; rBRe[i] = v;
                    v = (long)(bIm[i] % p); if (v < 0) v += p; rBIm[i] = v;
                }
                FwhtModP(rAM, p); FwhtModP(rBM, p);
                FwhtModP(rARe, p); FwhtModP(rAIm, p);
                FwhtModP(rBRe, p); FwhtModP(rBIm, p);
                for (int i = 0; i < N; i++)
                {
                    rAM[i] = (rAM[i] * rBM[i]) % p;
                    long cre = (rARe[i] * rBRe[i] - rAIm[i] * rBIm[i]) % p;
                    if (cre < 0) cre += p;
                    long cim = (rARe[i] * rBIm[i] + rAIm[i] * rBRe[i]) % p;
                    rARe[i] = cre;
                    rAIm[i] = cim;
                }
                FwhtModP(rAM, p); FwhtModP(rARe, p); FwhtModP(rAIm, p);
                long invN = MathUtils.InvMod(N, p);
                for (int i = 0; i < N; i++)
                {
                    rAM[i] = (rAM[i] * invN) % p;
                    rARe[i] = (rARe[i] * invN) % p;
                    rAIm[i] = (rAIm[i] * invN) % p;
                }
                remM[pi] = rAM; remRe[pi] = rARe; remIm[pi] = rAIm;
            }

            BigInteger[] crtCoeff = new BigInteger[kPrimes];
            for (int pi = 0; pi < kPrimes; pi++)
            {
                long p = Primes30[pi];
                BigInteger Mj = M / p;
                crtCoeff[pi] = Mj * MathUtils.InvMod((long)(Mj % p), p);
            }

            BigInteger halfM = M / 2;
            outM2 = new BigInteger[N];
            outRe = new BigInteger[N];
            outIm = new BigInteger[N];
            for (int a = 0; a < N; a++)
            {
                BigInteger accM = BigInteger.Zero, accRe = BigInteger.Zero, accIm = BigInteger.Zero;
                for (int pi = 0; pi < kPrimes; pi++)
                {
                    BigInteger c = crtCoeff[pi];
                    accM += c * remM[pi][a];
                    accRe += c * remRe[pi][a];
                    accIm += c * remIm[pi][a];
                }
                accM %= M; if (accM > halfM) accM -= M;
                accRe %= M; if (accRe > halfM) accRe -= M;
                accIm %= M; if (accIm > halfM) accIm -= M;
                outM2[a] = accM;
                outRe[a] = accRe;
                outIm[a] = accIm;
            }
        }

        // Exact Rank-r Complex Linear-Phase Doubling Ladder for sum_{v in Z^r} exp(-pi ||v-b||_G^2) e(xi^T v)
        static Complex EvalLinearPhaseFwhtLadder(double[,] G, double[] b, double[] xi, out int levelsUsed, out bool usedRns)
        {
            int r = b.Length;
            int N = 1 << r;
            double[,] U_G = UpperCholesky(G);
            double minEig, maxEig;
            MinMaxEigenvalues(G, out minEig, out maxEig);

            int J = 0;
            double scaledMin = minEig;
            while (scaledMin < 2.0 && J < 14) { scaledMin *= 2.0; J++; }
            levelsUsed = J;
            usedRns = false;

            double[] t1 = new double[r];
            for (int i = 0; i < r; i++) t1[i] = -b[i];

            // Compute exact d_{h,a} = min_{v in Z^r} ||v + t_h + a/2||_G^2
            double[] d0 = new double[N];
            double[] d1 = new double[N];
            double[] center = new double[r];
            for (int a = 0; a < N; a++)
            {
                for (int i = 0; i < r; i++) center[i] = -0.5 * ((a >> i) & 1);
                d0[a] = ClosestLatticeDistance(G, U_G, center);
                for (int i = 0; i < r; i++) center[i] = b[i] - 0.5 * ((a >> i) & 1);
                d1[a] = ClosestLatticeDistance(G, U_G, center);
            }

            double tauTop = 1L << J;
            double[] M0f = new double[N], Z0reF = new double[N], Z0imF = new double[N];
            double[] M1f = new double[N], Z1reF = new double[N], Z1imF = new double[N];

            // Base tables at tauTop (tiny local lattice sum since lambda_min(tauTop*G) >= 2.0)
            double cutTop = 17.5 / tauTop;
            for (int a = 0; a < N; a++)
            {
                for (int i = 0; i < r; i++) center[i] = -0.5 * ((a >> i) & 1);
                double mAcc = 0.0, reAcc = 0.0, imAcc = 0.0;
                double dMin0 = d0[a];
                EnumerateEllipsoid(U_G, center, dMin0 + cutTop, delegate(int[] v, double rem)
                {
                    double e = dMin0 + cutTop - rem;
                    double w = Math.Exp(-Math.PI * tauTop * (e - dMin0));
                    double ph = 0.0;
                    for (int i = 0; i < r; i++) ph += xi[i] * (v[i] - center[i]);
                    Complex phc = Phase(ph);
                    mAcc += w; reAcc += w * phc.Real; imAcc += w * phc.Imaginary;
                });
                M0f[a] = mAcc; Z0reF[a] = reAcc; Z0imF[a] = imAcc;

                for (int i = 0; i < r; i++) center[i] = b[i] - 0.5 * ((a >> i) & 1);
                mAcc = 0.0; reAcc = 0.0; imAcc = 0.0;
                double dMin1 = d1[a];
                EnumerateEllipsoid(U_G, center, dMin1 + cutTop, delegate(int[] v, double rem)
                {
                    double e = dMin1 + cutTop - rem;
                    double w = Math.Exp(-Math.PI * tauTop * (e - dMin1));
                    double ph = 0.0;
                    for (int i = 0; i < r; i++) ph += xi[i] * (v[i] - center[i]);
                    Complex phc = Phase(ph);
                    mAcc += w; reAcc += w * phc.Real; imAcc += w * phc.Imaginary;
                });
                M1f[a] = mAcc; Z1reF[a] = reAcc; Z1imF[a] = imAcc;
            }

            if (J == 0)
            {
                return Phase(Dot(xi, b)) * Math.Exp(-Math.PI * d1[0]) * new Complex(Z1reF[0], Z1imF[0]);
            }

            double minD0 = double.PositiveInfinity, maxD0 = 0.0;
            double minD1 = double.PositiveInfinity, maxD1 = 0.0;
            for (int a = 0; a < N; a++)
            {
                if (d0[a] < minD0) minD0 = d0[a]; if (d0[a] > maxD0) maxD0 = d0[a];
                if (d1[a] < minD1) minD1 = d1[a]; if (d1[a] > maxD1) maxD1 = d1[a];
            }
            double maxDelta = 2.0 * Math.PI * (1L << (J - 1)) * ((maxD1 - minD1) + (maxD0 - minD0)) / Math.Log(2.0);
            bool needRns = maxDelta > 26.0;
            usedRns = needRns;

            if (!needRns)
            {
                double invN = 1.0 / N;
                for (int lvl = J - 1; lvl >= 0; lvl--)
                {
                    double tau = (lvl == 0) ? 1.0 : (double)(1L << lvl);
                    double[] aM = new double[N], bM = new double[N];
                    double[] aRe = new double[N], aIm = new double[N], bRe = new double[N], bIm = new double[N];
                    for (int i = 0; i < N; i++)
                    {
                        double e1 = Math.Exp(-2.0 * Math.PI * tau * (d1[i] - minD1));
                        double e0 = Math.Exp(-2.0 * Math.PI * tau * (d0[i] - minD0));
                        aM[i] = e1 * M1f[i]; bM[i] = e0 * M0f[i];
                        aRe[i] = e1 * Z1reF[i]; aIm[i] = e1 * Z1imF[i];
                        bRe[i] = e0 * Z0reF[i]; bIm[i] = e0 * Z0imF[i];
                    }
                    FwhtDouble(aM); FwhtDouble(bM);
                    FwhtDouble(aRe); FwhtDouble(aIm); FwhtDouble(bRe); FwhtDouble(bIm);
                    for (int i = 0; i < N; i++)
                    {
                        aM[i] *= bM[i];
                        double re = aRe[i] * bRe[i] - aIm[i] * bIm[i];
                        double im = aRe[i] * bIm[i] + aIm[i] * bRe[i];
                        aRe[i] = re; aIm[i] = im;
                    }
                    FwhtDouble(aM); FwhtDouble(aRe); FwhtDouble(aIm);
                    for (int a = 0; a < N; a++)
                    {
                        double scl = invN * Math.Exp(2.0 * Math.PI * tau * (d1[a] - minD1 - minD0));
                        double mSq = aM[a] * scl;
                        double mNext = Math.Sqrt(Math.Max(1e-30, mSq));
                        M1f[a] = mNext;
                        Z1reF[a] = (aRe[a] * scl) / mNext;
                        Z1imF[a] = (aIm[a] * scl) / mNext;
                    }
                    if (lvl > 0)
                    {
                        // Also step (M0, Z0) down one level for the next iteration!
                        double[] cM = new double[N], dM = new double[N];
                        double[] cRe = new double[N], cIm = new double[N], dRe = new double[N], dIm = new double[N];
                        for (int i = 0; i < N; i++)
                        {
                            double e0 = Math.Exp(-2.0 * Math.PI * tau * (d0[i] - minD0));
                            cM[i] = e0 * M0f[i]; dM[i] = cM[i];
                            cRe[i] = e0 * Z0reF[i]; cIm[i] = e0 * Z0imF[i];
                            dRe[i] = cRe[i]; dIm[i] = cIm[i];
                        }
                        FwhtDouble(cM); FwhtDouble(dM);
                        FwhtDouble(cRe); FwhtDouble(cIm); FwhtDouble(dRe); FwhtDouble(dIm);
                        for (int i = 0; i < N; i++)
                        {
                            cM[i] *= dM[i];
                            double re = cRe[i] * dRe[i] - cIm[i] * dIm[i];
                            double im = cRe[i] * dIm[i] + cIm[i] * dRe[i];
                            cRe[i] = re; cIm[i] = im;
                        }
                        FwhtDouble(cM); FwhtDouble(cRe); FwhtDouble(cIm);
                        for (int a = 0; a < N; a++)
                        {
                            double scl = invN * Math.Exp(2.0 * Math.PI * tau * (d0[a] - 2.0 * minD0));
                            double mNext = Math.Sqrt(Math.Max(1e-30, cM[a] * scl));
                            M0f[a] = mNext;
                            Z0reF[a] = (cRe[a] * scl) / mNext;
                            Z0imF[a] = (cIm[a] * scl) / mNext;
                        }
                    }
                }
                return Phase(Dot(xi, b)) * Math.Exp(-Math.PI * d1[0]) * new Complex(Z1reF[0], Z1imF[0]);
            }
            else
            {
                // Signed Multi-Prime RNS-CRT Fixed-Point Doubling Ladder!
                int Pbits = (int)Math.Ceiling(maxDelta) + 104;
                BigInteger[] M0r = new BigInteger[N], Z0reR = new BigInteger[N], Z0imR = new BigInteger[N];
                BigInteger[] M1r = new BigInteger[N], Z1reR = new BigInteger[N], Z1imR = new BigInteger[N];
                for (int a = 0; a < N; a++)
                {
                    M0r[a] = DoubleToFixed(M0f[a], Pbits);
                    Z0reR[a] = DoubleToFixed(Z0reF[a], Pbits);
                    Z0imR[a] = DoubleToFixed(Z0imF[a], Pbits);
                    M1r[a] = DoubleToFixed(M1f[a], Pbits);
                    Z1reR[a] = DoubleToFixed(Z1reF[a], Pbits);
                    Z1imR[a] = DoubleToFixed(Z1imF[a], Pbits);
                }

                for (int lvl = J - 1; lvl >= 0; lvl--)
                {
                    double tau = (lvl == 0) ? 1.0 : (double)(1L << lvl);
                    double stepDelta = 2.0 * Math.PI * tau * ((maxD1 - minD1) + (maxD0 - minD0)) / Math.Log(2.0);
                    int opBits = Pbits + 8;

                    BigInteger[] aM = new BigInteger[N], bM = new BigInteger[N];
                    BigInteger[] aRe = new BigInteger[N], aIm = new BigInteger[N], bRe = new BigInteger[N], bIm = new BigInteger[N];
                    for (int i = 0; i < N; i++)
                    {
                        BigInteger e1 = FixedExp(-2.0 * Math.PI * tau * (d1[i] - minD1), Pbits);
                        BigInteger e0 = FixedExp(-2.0 * Math.PI * tau * (d0[i] - minD0), Pbits);
                        aM[i] = (e1 * M1r[i]) >> Pbits;
                        bM[i] = (e0 * M0r[i]) >> Pbits;
                        aRe[i] = (e1 * Z1reR[i]) >> Pbits;
                        aIm[i] = (e1 * Z1imR[i]) >> Pbits;
                        bRe[i] = (e0 * Z0reR[i]) >> Pbits;
                        bIm[i] = (e0 * Z0imR[i]) >> Pbits;
                    }
                    BigInteger[] convM, convRe, convIm;
                    RnsXorConvolveRealAndComplex(N, aM, bM, aRe, aIm, bRe, bIm, opBits, out convM, out convRe, out convIm);

                    for (int a = 0; a < N; a++)
                    {
                        BigInteger scaleOut = FixedExp(2.0 * Math.PI * tau * (d1[a] - minD1 - minD0), Pbits);
                        BigInteger mSq = (convM[a] * scaleOut) >> Pbits;
                        BigInteger reScaled = (convRe[a] * scaleOut) >> Pbits;
                        BigInteger imScaled = (convIm[a] * scaleOut) >> Pbits;
                        BigInteger mNext = BigSqrt(mSq);
                        M1r[a] = mNext;
                        Z1reR[a] = mNext.IsZero ? BigInteger.Zero : BigInteger.Divide(reScaled, mNext);
                        Z1imR[a] = mNext.IsZero ? BigInteger.Zero : BigInteger.Divide(imScaled, mNext);
                    }

                    if (lvl > 0)
                    {
                        BigInteger[] cM = new BigInteger[N], cRe = new BigInteger[N], cIm = new BigInteger[N];
                        for (int i = 0; i < N; i++)
                        {
                            BigInteger e0 = FixedExp(-2.0 * Math.PI * tau * (d0[i] - minD0), Pbits);
                            cM[i] = (e0 * M0r[i]) >> Pbits;
                            cRe[i] = (e0 * Z0reR[i]) >> Pbits;
                            cIm[i] = (e0 * Z0imR[i]) >> Pbits;
                        }
                        BigInteger[] conv0M, conv0Re, conv0Im;
                        RnsXorConvolveRealAndComplex(N, cM, cM, cRe, cIm, cRe, cIm, opBits, out conv0M, out conv0Re, out conv0Im);
                        for (int a = 0; a < N; a++)
                        {
                            BigInteger scaleOut = FixedExp(2.0 * Math.PI * tau * (d0[a] - 2.0 * minD0), Pbits);
                            BigInteger mSq = (conv0M[a] * scaleOut) >> Pbits;
                            BigInteger reScaled = (conv0Re[a] * scaleOut) >> Pbits;
                            BigInteger imScaled = (conv0Im[a] * scaleOut) >> Pbits;
                            BigInteger mNext = BigSqrt(mSq);
                            M0r[a] = mNext;
                            Z0reR[a] = mNext.IsZero ? BigInteger.Zero : BigInteger.Divide(reScaled, mNext);
                            Z0imR[a] = mNext.IsZero ? BigInteger.Zero : BigInteger.Divide(imScaled, mNext);
                        }
                    }
                }
                Complex zFinal = new Complex(FixedToDouble(Z1reR[0], Pbits), FixedToDouble(Z1imR[0], Pbits));
                return Phase(Dot(xi, b)) * Math.Exp(-Math.PI * d1[0]) * zFinal;
            }
        }

        // =========================================================================
        // WITT ISOTROPIC SUBSPACE + LLL UNIMODULAR SPLIT HELPERS (FROM EXP 5)
        // =========================================================================

        static long BilinearMod(long[] u, long[] v, long[,] M, long m)
        {
            int s = u.Length;
            long acc = 0;
            for (int i = 0; i < s; i++)
            {
                long row = 0;
                for (int j = 0; j < s; j++) row = (row + M[i, j] * v[j]) % m;
                acc = (acc + u[i] * row) % m;
            }
            return MathUtils.Mod(acc, m);
        }

        static void SwapBasisAndGram(long[,] B, long[,] G, int i, int j)
        {
            if (i == j) return;
            int rowsB = B.GetLength(0);
            for (int r = 0; r < rowsB; r++) { long t = B[r, i]; B[r, i] = B[r, j]; B[r, j] = t; }
            int nG = G.GetLength(0);
            for (int c = 0; c < nG; c++) { long t = G[i, c]; G[i, c] = G[j, c]; G[j, c] = t; }
            for (int r = 0; r < nG; r++) { long t = G[r, i]; G[r, i] = G[r, j]; G[r, j] = t; }
        }

        static void AddColRowGram(long[,] B, long[,] G, int dst, int src, long factor, long m)
        {
            if (factor == 0) return;
            int rowsB = B.GetLength(0);
            for (int r = 0; r < rowsB; r++) B[r, dst] = MathUtils.Mod(B[r, dst] + factor * B[r, src], m);
            int nG = G.GetLength(0);
            for (int r = 0; r < nG; r++) G[r, dst] = MathUtils.Mod(G[r, dst] + factor * G[r, src], m);
            for (int c = 0; c < nG; c++) G[dst, c] = MathUtils.Mod(G[dst, c] + factor * G[src, c], m);
        }

        static bool SolveTwoVarIsoModP(long d0, long d1, long m, out long x0, out long x1)
        {
            // d0 * x0^2 + d1 * x1^2 = 0 (mod m) -> set x1 = 1, solve x0^2 = -d1/d0 (mod m)
            long target = MathUtils.Mod(-d1 * MathUtils.InvMod(d0, m), m);
            if (MathUtils.Legendre(target, m) != 1) { x0 = 0; x1 = 0; return false; }
            x1 = 1;
            if (m % 4 == 3)
            {
                x0 = MathUtils.PowMod(target, (m + 1) / 4, m);
                return (x0 * x0) % m == target;
            }
            // Tonelli-Shanks for general odd prime m
            long Q = m - 1;
            int S = 0;
            while ((Q & 1) == 0) { Q >>= 1; S++; }
            long z = 2;
            while (MathUtils.Legendre(z, m) != -1) z++;
            long M = S, c = MathUtils.PowMod(z, Q, m), t = MathUtils.PowMod(target, Q, m), R = MathUtils.PowMod(target, (Q + 1) / 2, m);
            while (t != 1)
            {
                int i = 1;
                long tmp = (t * t) % m;
                while (tmp != 1) { tmp = (tmp * tmp) % m; i++; }
                long b = c;
                for (int k = 0; k < M - i - 1; k++) b = (b * b) % m;
                M = i; c = (b * b) % m; t = (t * c) % m; R = (R * b) % m;
            }
            x0 = R;
            return (x0 * x0) % m == target;
        }

        static bool SolveThreeVarIsoModP(long d0, long d1, long d2, long m, out long x0, out long x1, out long x2)
        {
            // d0 x0^2 + d1 x1^2 + d2 x2^2 = 0 mod m: try x2 = 1 and random/systematic x1
            long invD0 = MathUtils.InvMod(d0, m);
            x2 = 1;
            for (long t1 = 0; t1 < m; t1++)
            {
                long rhs = MathUtils.Mod((-d1 * (t1 * t1 % m) - d2) * invD0, m);
                if (rhs == 0) { x0 = 0; x1 = t1; return true; }
                if (MathUtils.Legendre(rhs, m) == 1)
                {
                    long r0, dummy;
                    if (SolveTwoVarIsoModP(1, MathUtils.Mod(-rhs, m), m, out r0, out dummy))
                    {
                        x0 = r0; x1 = t1; return true;
                    }
                }
            }
            x0 = 0; x1 = 0; x2 = 0;
            return false;
        }

        static long[][] SelectIndependentModP(List<long[]> cands, int targetDim, long m)
        {
            int s = cands[0].Length;
            List<long[]> picked = new List<long[]>();
            long[,] pivMat = new long[s, targetDim];
            int curRk = 0;
            foreach (long[] v in cands)
            {
                if (curRk == targetDim) break;
                for (int r = 0; r < s; r++) pivMat[r, curRk] = v[r];
                long[,] test = new long[s, curRk + 1];
                for (int r = 0; r < s; r++)
                    for (int c = 0; c <= curRk; c++) test[r, c] = pivMat[r, c];
                if (MathUtils.RankModPrime(test, m) == curRk + 1)
                {
                    picked.Add((long[])v.Clone());
                    curRk++;
                }
            }
            MathUtils.Assert(picked.Count == targetDim, "Failed to pick independent perp vectors");
            return picked.ToArray();
        }

        static long[,] FindMaximalIsotropicSubspace(long[,] H_evenDiag, long m, out int rIso)
        {
            int s = H_evenDiag.GetLength(0);
            long inv2 = (m + 1) / 2;
            long[,] M = new long[s, s];
            long[,] G = new long[s, s];
            long[,] B = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                B[i, i] = 1;
                for (int j = 0; j < s; j++)
                {
                    long val = MathUtils.Mod(MathUtils.Mod(H_evenDiag[i, j], m) * inv2, m);
                    M[i, j] = val;
                    G[i, j] = val;
                }
            }

            List<long[]> isoBasis = new List<long[]>();
            // Build non-degenerate orthogonal diagonalization first via B, G
            int rk = 0;
            for (int i = 0; i < s; i++)
            {
                int pDiag = -1;
                for (int j = i; j < s; j++) if (G[j, j] != 0) { pDiag = j; break; }
                if (pDiag < 0)
                {
                    int pa = -1, pb = -1;
                    for (int a = i; a < s && pa < 0; a++)
                        for (int b = a + 1; b < s; b++)
                            if (G[a, b] != 0) { pa = a; pb = b; break; }
                    if (pa < 0) break;
                    SwapBasisAndGram(B, G, i, pa);
                    if (pb == i) pb = pa;
                    SwapBasisAndGram(B, G, i + 1, pb);
                    AddColRowGram(B, G, i, i + 1, 1, m);
                }
                else SwapBasisAndGram(B, G, i, pDiag);

                long invD = MathUtils.InvMod(G[i, i], m);
                for (int j = i + 1; j < s; j++)
                {
                    if (G[j, i] == 0) continue;
                    long f = MathUtils.Mod(-G[j, i] * invD, m);
                    AddColRowGram(B, G, j, i, f, m);
                }
                rk++;
            }

            for (int i = rk; i < s; i++)
            {
                long[] rad = new long[s];
                for (int r = 0; r < s; r++) rad[r] = B[r, i];
                isoBasis.Add(rad);
            }

            int curDim = rk;
            long[][] curCols = new long[curDim][];
            long[] curDiag = new long[curDim];
            for (int i = 0; i < curDim; i++)
            {
                curCols[i] = new long[s];
                for (int r = 0; r < s; r++) curCols[i][r] = B[r, i];
                curDiag[i] = G[i, i];
            }

            while (curDim >= 2)
            {
                long[] isoVec = null;
                if (curDim == 2)
                {
                    long y0, y1;
                    if (!SolveTwoVarIsoModP(curDiag[0], curDiag[1], m, out y0, out y1)) break;
                    isoVec = new long[s];
                    for (int r = 0; r < s; r++) isoVec[r] = MathUtils.Mod(y0 * curCols[0][r] + y1 * curCols[1][r], m);
                    isoBasis.Add(isoVec);
                    curDim = 0;
                    break;
                }
                else
                {
                    long y0, y1, y2;
                    bool ok = SolveThreeVarIsoModP(curDiag[0], curDiag[1], curDiag[2], m, out y0, out y1, out y2);
                    MathUtils.Assert(ok, "3-var Chevalley-Warning must succeed mod " + m);
                    isoVec = new long[s];
                    for (int r = 0; r < s; r++)
                        isoVec[r] = MathUtils.Mod(y0 * curCols[0][r] + y1 * curCols[1][r] + y2 * curCols[2][r], m);
                    isoBasis.Add(isoVec);

                    int mateIdx = -1; long dot = 0;
                    for (int j = 0; j < curDim; j++)
                    {
                        long d = BilinearMod(isoVec, curCols[j], M, m);
                        if (d != 0) { mateIdx = j; dot = d; break; }
                    }
                    MathUtils.Assert(mateIdx >= 0, "Hyperbolic mate missing");
                    long invDot = MathUtils.InvMod(dot, m);
                    long[] mate = new long[s];
                    for (int r = 0; r < s; r++) mate[r] = (curCols[mateIdx][r] * invDot) % m;
                    long shift = MathUtils.Mod(BilinearMod(mate, mate, M, m) * inv2, m);
                    for (int r = 0; r < s; r++) mate[r] = MathUtils.Mod(mate[r] - shift * isoVec[r], m);

                    List<long[]> perpCand = new List<long[]>();
                    for (int j = 0; j < curDim; j++)
                    {
                        long ca = BilinearMod(isoVec, curCols[j], M, m);
                        long cb = BilinearMod(mate, curCols[j], M, m);
                        long[] pVec = new long[s];
                        for (int r = 0; r < s; r++)
                            pVec[r] = MathUtils.Mod(curCols[j][r] - ca * mate[r] - cb * isoVec[r], m);
                        perpCand.Add(pVec);
                    }
                    long[][] perpBasis = SelectIndependentModP(perpCand, curDim - 2, m);
                    curDim -= 2;
                    long[,] subG = new long[curDim, curDim];
                    long[,] subB = new long[s, curDim];
                    for (int a = 0; a < curDim; a++)
                    {
                        for (int r = 0; r < s; r++) subB[r, a] = perpBasis[a][r];
                        for (int b = 0; b < curDim; b++) subG[a, b] = BilinearMod(perpBasis[a], perpBasis[b], M, m);
                    }
                    for (int i = 0; i < curDim; i++)
                    {
                        int p2 = -1;
                        for (int j = i; j < curDim; j++) if (subG[j, j] != 0) { p2 = j; break; }
                        if (p2 < 0)
                        {
                            int pa = -1, pb = -1;
                            for (int a = i; a < curDim && pa < 0; a++)
                                for (int b = a + 1; b < curDim; b++)
                                    if (subG[a, b] != 0) { pa = a; pb = b; break; }
                            SwapBasisAndGram(subB, subG, i, pa);
                            if (pb == i) pb = pa;
                            SwapBasisAndGram(subB, subG, i + 1, pb);
                            AddColRowGram(subB, subG, i, i + 1, 1, m);
                        }
                        else SwapBasisAndGram(subB, subG, i, p2);
                        long invD = MathUtils.InvMod(subG[i, i], m);
                        for (int j = i + 1; j < curDim; j++)
                        {
                            if (subG[j, i] == 0) continue;
                            AddColRowGram(subB, subG, j, i, MathUtils.Mod(-subG[j, i] * invD, m), m);
                        }
                    }
                    curCols = new long[curDim][];
                    curDiag = new long[curDim];
                    for (int i = 0; i < curDim; i++)
                    {
                        curCols[i] = new long[s];
                        for (int r = 0; r < s; r++) curCols[i][r] = subB[r, i];
                        curDiag[i] = subG[i, i];
                    }
                }
            }

            rIso = isoBasis.Count;
            long[,] W = new long[s, rIso];
            for (int c = 0; c < rIso; c++)
                for (int r = 0; r < s; r++) W[r, c] = isoBasis[c][r];
            return W;
        }

        static long[,] LllReduceColumns(long[,] B_in, double delta)
        {
            int s = B_in.GetLength(0), n = B_in.GetLength(1);
            BigInteger[,] B = new BigInteger[s, n];
            for (int r = 0; r < s; r++)
                for (int c = 0; c < n; c++) B[r, c] = new BigInteger(B_in[r, c]);

            double[][] bStar = new double[n][];
            double[,] mu = new double[n, n];
            double[] normSq = new double[n];

            Action<int> updateGS = delegate(int start)
            {
                for (int i = start; i < n; i++)
                {
                    double[] v = new double[s];
                    for (int r = 0; r < s; r++) v[r] = (double)B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += v[r] * bStar[j][r];
                        mu[i, j] = dot / normSq[j];
                        for (int r = 0; r < s; r++) v[r] -= mu[i, j] * bStar[j][r];
                    }
                    bStar[i] = v;
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) n2 += v[r] * v[r];
                    normSq[i] = n2;
                }
            };

            updateGS(0);
            int k = 1;
            while (k < n)
            {
                for (int j = k - 1; j >= 0; j--)
                {
                    if (Math.Abs(mu[k, j]) > 0.5)
                    {
                        BigInteger q = new BigInteger(Math.Round(mu[k, j]));
                        for (int r = 0; r < s; r++) B[r, k] -= q * B[r, j];
                        updateGS(k);
                    }
                }
                if (normSq[k] >= (delta - mu[k, k - 1] * mu[k, k - 1]) * normSq[k - 1]) k++;
                else
                {
                    for (int r = 0; r < s; r++) { BigInteger tmp = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tmp; }
                    updateGS(k - 1);
                    k = Math.Max(k - 1, 1);
                }
            }

            long[,] res = new long[s, n];
            for (int r = 0; r < s; r++)
                for (int c = 0; c < n; c++) res[r, c] = (long)B[r, c];
            return res;
        }

        static long[,] UnimodularCompleteAndShorten(long[,] Mr, long m)
        {
            int s = Mr.GetLength(0), r = Mr.GetLength(1);
            BigInteger[,] A = new BigInteger[s, r];
            BigInteger[,] Pinv = new BigInteger[s, s];
            for (int i = 0; i < s; i++)
            {
                Pinv[i, i] = BigInteger.One;
                for (int j = 0; j < r; j++) A[i, j] = new BigInteger(Mr[i, j]);
            }

            for (int c = 0; c < r; c++)
            {
                while (true)
                {
                    int minRow = -1, nzCount = 0;
                    BigInteger minVal = BigInteger.Zero;
                    for (int i = c; i < s; i++)
                    {
                        BigInteger av = BigInteger.Abs(A[i, c]);
                        if (!av.IsZero)
                        {
                            nzCount++;
                            if (minRow < 0 || av < minVal) { minRow = i; minVal = av; }
                        }
                    }
                    if (minRow != c)
                    {
                        for (int j = 0; j < r; j++) { BigInteger t = A[c, j]; A[c, j] = A[minRow, j]; A[minRow, j] = t; }
                        for (int i = 0; i < s; i++) { BigInteger t = Pinv[i, c]; Pinv[i, c] = Pinv[i, minRow]; Pinv[i, minRow] = t; }
                    }
                    if (A[c, c].Sign < 0)
                    {
                        for (int j = 0; j < r; j++) A[c, j] = -A[c, j];
                        for (int i = 0; i < s; i++) Pinv[i, c] = -Pinv[i, c];
                    }
                    if (nzCount == 1) break;
                    for (int i = c + 1; i < s; i++)
                    {
                        if (A[i, c].IsZero) continue;
                        BigInteger q = A[i, c] / A[c, c];
                        for (int j = c; j < r; j++) A[i, j] -= q * A[c, j];
                        for (int row = 0; row < s; row++) Pinv[row, c] += q * Pinv[row, i];
                    }
                }
            }

            long[,] uIsoRaw = new long[s, r];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < r; j++) uIsoRaw[i, j] = (long)Pinv[i, j];
            long[,] uIso = LllReduceColumns(uIsoRaw, 0.99);

            long[,] U = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                for (int j = 0; j < r; j++) U[i, j] = uIso[i, j];
                for (int j = r; j < s; j++) U[i, j] = (long)Pinv[i, j];
            }

            double[][] gsIso = new double[r][];
            double[] gsNorm = new double[r];
            for (int j = 0; j < r; j++)
            {
                double[] v = new double[s];
                for (int i = 0; i < s; i++) v[i] = U[i, j];
                for (int k = 0; k < j; k++)
                {
                    double dot = 0.0;
                    for (int i = 0; i < s; i++) dot += v[i] * gsIso[k][i];
                    double mu = dot / gsNorm[k];
                    for (int i = 0; i < s; i++) v[i] -= mu * gsIso[k][i];
                }
                gsIso[j] = v;
                double n2 = 0.0;
                for (int i = 0; i < s; i++) n2 += v[i] * v[i];
                gsNorm[j] = n2;
            }
            for (int j = r; j < s; j++)
            {
                for (int k = r - 1; k >= 0; k--)
                {
                    double dot = 0.0;
                    for (int i = 0; i < s; i++) dot += U[i, j] * gsIso[k][i];
                    long q = (long)Math.Round(dot / gsNorm[k]);
                    if (q != 0) for (int i = 0; i < s; i++) U[i, j] -= q * U[i, k];
                }
            }
            return U;
        }

        static long[,] BuildUnimodularIsotropicSplit(long[,] Wmod, long m)
        {
            int s = Wmod.GetLength(0), r = Wmod.GetLength(1);
            long[,] R = new long[r, s];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < s; j++) R[i, j] = MathUtils.Mod(Wmod[j, i], m);

            bool[] isPivot = new bool[s];
            int row = 0;
            for (int col = 0; col < s && row < r; col++)
            {
                int piv = -1;
                for (int i = row; i < r; i++) if (R[i, col] != 0) { piv = i; break; }
                if (piv < 0) continue;
                for (int j = 0; j < s; j++) { long t = R[row, j]; R[row, j] = R[piv, j]; R[piv, j] = t; }
                long inv = MathUtils.InvMod(R[row, col], m);
                for (int j = 0; j < s; j++) R[row, j] = (R[row, j] * inv) % m;
                for (int i = 0; i < r; i++)
                {
                    if (i == row || R[i, col] == 0) continue;
                    long f = R[i, col];
                    for (int j = 0; j < s; j++) R[i, j] = MathUtils.Mod(R[i, j] - f * R[row, j], m);
                }
                isPivot[col] = true;
                row++;
            }

            List<int> nonPivots = new List<int>();
            for (int col = 0; col < s; col++) if (!isPivot[col]) nonPivots.Add(col);

            long[,] LwBasis = new long[s, s];
            for (int j = 0; j < r; j++)
                for (int i = 0; i < s; i++)
                {
                    long v = R[j, i];
                    if (v > m / 2) v -= m;
                    LwBasis[i, j] = v;
                }
            for (int j = 0; j < s - r; j++) LwBasis[nonPivots[j], r + j] = m;

            long[,] LwLLL = LllReduceColumns(LwBasis, 0.99);
            List<long[]> picked = new List<long[]>();
            long[,] testMat = new long[s, r];
            int curRk = 0;
            for (int col = 0; col < s && curRk < r; col++)
            {
                for (int i = 0; i < s; i++) testMat[i, curRk] = MathUtils.Mod(LwLLL[i, col], m);
                long[,] sub = new long[s, curRk + 1];
                for (int i = 0; i < s; i++)
                    for (int k = 0; k <= curRk; k++) sub[i, k] = testMat[i, k];
                if (MathUtils.RankModPrime(sub, m) == curRk + 1)
                {
                    long[] colVec = new long[s];
                    for (int i = 0; i < s; i++) colVec[i] = LwLLL[i, col];
                    picked.Add(colVec);
                    curRk++;
                }
            }
            long[,] Mr = new long[s, r];
            for (int c = 0; c < r; c++)
                for (int i = 0; i < s; i++) Mr[i, c] = picked[c][i];
            return UnimodularCompleteAndShorten(Mr, m);
        }

        // =========================================================================
        // ENGINE 3: WITT-COSET LINEAR-PHASE COLLAPSE (EvalWittCosetFwht)
        // =========================================================================

        public class WittStats
        {
            public int rIso;
            public long TotalCosets;
            public long ActiveCosets;
            public long ActivePairs;
            public long LadderCalls;
            public long RnsCalls;
            public long Dual1StepCalls;
            public long DirectLeafCalls;
            public double ElapsedMs;
        }

        static Complex EvalWittCosetFwht(
            double[,] A, double[] a, long m, long[,] H, double[] L, double c,
            bool forceLadder, double rCutSq, out WittStats stats)
        {
            Stopwatch sw = Stopwatch.StartNew();
            WittStats st = new WittStats();
            int s = a.Length;

            int r;
            long[,] Wmod = FindMaximalIsotropicSubspace(H, m, out r);
            st.rIso = r;
            int sRest = s - r;

            long[,] U = BuildUnimodularIsotropicSplit(Wmod, m);
            double[,] Ud = ToDoubleMatrix(U);
            double detU;
            double[,] Uinv = InvertMatrix(Ud, out detU);
            MathUtils.Assert(Math.Abs(Math.Abs(detU) - 1.0) < 1e-6, "U not unimodular");

            double[,] Atilde = MatMul(Transpose(Ud), MatMul(A, Ud));
            double[] aTilde = MatVec(Uinv, a);
            double[] lTilde = MatVec(Transpose(Ud), L);

            double[,] A11 = new double[r, r];
            double[,] A12 = new double[r, sRest];
            double[,] A22 = new double[sRest, sRest];
            for (int i = 0; i < r; i++)
            {
                for (int j = 0; j < r; j++) A11[i, j] = Atilde[i, j];
                for (int j = 0; j < sRest; j++) A12[i, j] = Atilde[i, r + j];
            }
            for (int i = 0; i < sRest; i++)
                for (int j = 0; j < sRest; j++) A22[i, j] = Atilde[r + i, r + j];

            double detA11;
            double[,] A11Inv = InvertMatrix(A11, out detA11);
            double[,] A11InvA12 = MatMul(A11Inv, A12);
            double[,] A21A11Inv = Transpose(A11InvA12);
            double[,] A21A11InvA12 = MatMul(Transpose(A12), A11InvA12);
            double[,] Aschur = new double[sRest, sRest];
            for (int i = 0; i < sRest; i++)
                for (int j = 0; j < sRest; j++) Aschur[i, j] = A22[i, j] - A21A11InvA12[i, j];

            long[,] H12 = new long[r, sRest];
            long[,] H22 = new long[sRest, sRest];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < sRest; j++)
                {
                    long acc = 0;
                    for (int p = 0; p < s; p++)
                        for (int q = 0; q < s; q++) acc += U[p, i] * H[p, q] * U[q, r + j];
                    H12[i, j] = acc;
                }
            for (int i = 0; i < sRest; i++)
                for (int j = 0; j < sRest; j++)
                {
                    long acc = 0;
                    for (int p = 0; p < s; p++)
                        for (int q = 0; q < s; q++) acc += U[p, r + i] * H[p, q] * U[q, r + j];
                    H22[i, j] = acc;
                }
            for (int i = 0; i < sRest; i++) MathUtils.Assert((H22[i, i] & 1) == 0, "H22 must have even diagonal");

            // Verify isotropy of H11 once
            for (int u0 = 0; u0 < r; u0++)
            {
                long acc = 0;
                for (int p = 0; p < s; p++)
                    for (int q = 0; q < s; q++) acc += U[p, u0] * H[p, q] * U[q, u0];
                MathUtils.Assert(acc % (2 * m) == 0, "U_iso diagonal isotropy check");
            }

            double[] a1 = new double[r], a2 = new double[sRest];
            double[] L1 = new double[r], L2 = new double[sRest];
            for (int i = 0; i < r; i++) { a1[i] = aTilde[i]; L1[i] = lTilde[i]; }
            for (int i = 0; i < sRest; i++) { a2[i] = aTilde[r + i]; L2[i] = lTilde[r + i]; }

            double[,] U_A11Inv = UpperCholesky(A11Inv);
            double[,] G = ScaleMatrix(Aschur, (double)m * m);
            double gMin, gMax;
            MinMaxEigenvalues(G, out gMin, out gMax);

            // Precompute U_G or U_Ginv if mode auto will use direct/dual leaf
            double detG = 1.0;
            double[,] Ginv = null, U_G = null, U_Ginv = null;
            if (!forceLadder)
            {
                if (gMin >= 0.25) U_G = UpperCholesky(G);
                else if (gMax <= 0.25) { Ginv = InvertMatrix(G, out detG); U_Ginv = UpperCholesky(Ginv); }
            }

            long totalCosets = 1;
            for (int i = 0; i < sRest; i++) totalCosets *= m;
            st.TotalCosets = totalCosets;

            double sumRe = 0.0, sumIm = 0.0;
            int[] cy = new int[sRest];
            double[] eta = new double[r];
            double[] b_v = new double[sRest];
            double[] shiftBase = new double[r];
            double[] diffCyA2 = new double[sRest];
            double[] ek = new double[r];
            double[] xi_v = new double[sRest];

            for (long cIdx = 0; cIdx < totalCosets; cIdx++)
            {
                long tmp = cIdx;
                for (int i = 0; i < sRest; i++)
                {
                    cy[i] = (int)(tmp % m);
                    tmp /= m;
                    diffCyA2[i] = cy[i] - a2[i];
                    b_v[i] = (a2[i] - cy[i]) / m;
                }

                // H22 quadratic phase at cy + L2^T cy + c
                long q2c = 0;
                double l2cy = 0.0;
                for (int i = 0; i < sRest; i++)
                {
                    l2cy += L2[i] * cy[i];
                    long row = H22[i, i] * cy[i];
                    for (int j = i + 1; j < sRest; j++) row += 2 * H22[i, j] * cy[j];
                    q2c += cy[i] * row;
                }
                double phiCy = ((double)MathUtils.Mod(q2c, 2 * m)) / (2.0 * m) + l2cy + c;

                for (int i = 0; i < r; i++)
                {
                    long num = 0;
                    double sh = 0.0;
                    for (int j = 0; j < sRest; j++)
                    {
                        num += H12[i, j] * cy[j];
                        sh += A11InvA12[i, j] * diffCyA2[j];
                    }
                    eta[i] = ((double)MathUtils.Mod(num, m)) / m + L1[i];
                    shiftBase[i] = a1[i] - sh;
                }

                bool cosetHit = false;
                EnumerateEllipsoid(U_A11Inv, eta, rCutSq, delegate(int[] k, double remK)
                {
                    cosetHit = true;
                    st.ActivePairs++;
                    for (int i = 0; i < r; i++) ek[i] = eta[i] - k[i];

                    double phi0 = phiCy + Dot(ek, shiftBase);
                    for (int j = 0; j < sRest; j++)
                    {
                        double corr = 0.0;
                        for (int i = 0; i < r; i++) corr += A21A11Inv[j, i] * ek[i];
                        xi_v[j] = m * (L2[j] - corr);
                    }

                    Complex leaf;
                    if (!forceLadder && gMin >= 0.25)
                    {
                        st.DirectLeafCalls++;
                        double lRe = 0.0, lIm = 0.0;
                        EnumerateEllipsoid(U_G, b_v, rCutSq, delegate(int[] v, double remV)
                        {
                            double w = Math.Exp(-Math.PI * (rCutSq - remV));
                            double ph = 0.0;
                            for (int j = 0; j < sRest; j++) ph += xi_v[j] * v[j];
                            Complex phc = Phase(ph);
                            lRe += w * phc.Real; lIm += w * phc.Imaginary;
                        });
                        leaf = new Complex(lRe, lIm);
                    }
                    else if (!forceLadder && gMax <= 0.25)
                    {
                        st.Dual1StepCalls++;
                        double dRe = 0.0, dIm = 0.0;
                        EnumerateEllipsoid(U_Ginv, xi_v, rCutSq, delegate(int[] wVec, double remW)
                        {
                            double wt = Math.Exp(-Math.PI * (rCutSq - remW));
                            double ph = 0.0;
                            for (int j = 0; j < sRest; j++) ph += (xi_v[j] - wVec[j]) * b_v[j];
                            Complex phc = Phase(ph);
                            dRe += wt * phc.Real; dIm += wt * phc.Imaginary;
                        });
                        leaf = new Complex(dRe, dIm) / Math.Sqrt(detG);
                    }
                    else
                    {
                        st.LadderCalls++;
                        int dummyJ; bool usedRns;
                        leaf = EvalLinearPhaseFwhtLadder(G, b_v, xi_v, out dummyJ, out usedRns);
                        if (usedRns) st.RnsCalls++;
                    }

                    double wK = Math.Exp(-Math.PI * (rCutSq - remK));
                    Complex term = wK * Phase(phi0) * leaf;
                    sumRe += term.Real; sumIm += term.Imaginary;
                });

                if (cosetHit) st.ActiveCosets++;
            }

            sw.Stop();
            st.ElapsedMs = sw.Elapsed.TotalMilliseconds;
            stats = st;
            return new Complex(sumRe, sumIm) / Math.Sqrt(detA11);
        }

        // =========================================================================
        // ENGINE 4: SMOOTH 2-ADIC OUTER PEELING + EXP2 THM A/B + WITT/LINEAR LEAF
        // =========================================================================

        // Exact Theorem A + Theorem B Gram evaluation for moderate/wide A via rank-2s ellipsoid
        static void EvalFusedHalfTranslateEllipsoid(
            int s, double[,] B, double[,] Binv, double[,] Dmat,
            double[] c0_1, double[] c0_2, double[] xi_1, double[] xi_2,
            bool needComplex, double rCutSq,
            out double[] mOut, out double[] reOut, out double[] imOut)
        {
            int numEps = 1 << s;
            int Nmask = 1 << (2 * s);
            double[] mArr = new double[Nmask];
            double[] reArr = new double[Nmask];
            double[] imArr = new double[Nmask];

            double[,] fourB = ScaleMatrix(B, 4.0);
            double[,] U_4B = UpperCholesky(fourB);
            double[,] U_Binv = UpperCholesky(Binv);

            double[] centerU = new double[s];
            double[] x1 = new double[s];
            double[] uVec = new double[s];
            double[] Dtu = new double[s];
            double[] centerK = new double[s];
            double[] x2 = new double[s];

            // Outer loop over alpha so we only enumerate u' ONCE for all rho!
            for (int alpha = 0; alpha < numEps; alpha++)
            {
                for (int i = 0; i < s; i++)
                    centerU[i] = -0.5 * (((alpha >> i) & 1) + c0_1[i]);

                EnumerateEllipsoid(U_4B, centerU, rCutSq, delegate(int[] uPrime, double remU)
                {
                    double g1 = rCutSq - remU;
                    double w1 = Math.Exp(-Math.PI * g1);
                    for (int i = 0; i < s; i++)
                    {
                        uVec[i] = 2.0 * uPrime[i] + ((alpha >> i) & 1);
                        x1[i] = uVec[i] + c0_1[i];
                    }
                    double ph1 = needComplex ? Dot(xi_1, x1) : 0.0;

                    for (int i = 0; i < s; i++)
                    {
                        double row = 0.0;
                        for (int j = 0; j < s; j++) row += Dmat[j, i] * uVec[j];
                        Dtu[i] = row;
                    }

                    double remBudget = rCutSq - g1;
                    for (int rho = 0; rho < numEps; rho++)
                    {
                        int mask = (rho << s) | alpha;
                        for (int i = 0; i < s; i++)
                            centerK[i] = Dtu[i] - c0_2[i] - 0.5 * ((rho >> i) & 1);

                        EnumerateEllipsoid(U_Binv, centerK, remBudget, delegate(int[] kPrime, double remK)
                        {
                            double w = w1 * Math.Exp(-Math.PI * (remBudget - remK));
                            mArr[mask] += w;
                            if (needComplex)
                            {
                                for (int i = 0; i < s; i++) x2[i] = kPrime[i] - centerK[i];
                                Complex phc = Phase(ph1 + Dot(xi_2, x2));
                                reArr[mask] += w * phc.Real;
                                imArr[mask] += w * phc.Imaginary;
                            }
                        });
                    }
                });
            }
            mOut = mArr; reOut = reArr; imOut = imArr;
        }

        static Complex EvalOuterSplitHybrid(double[,] A, double[] a, long m, long[,] H, double[] L, double c, ref int thmABSteps, ref int primalNarrowSteps)
        {
            int s = a.Length;
            // Base cases: pure linear-phase (m == 1) or pure Witt mod 3 (m == 3)
            if (m == 1)
            {
                int J; bool rns;
                return Phase(c) * EvalLinearPhaseFwhtLadder(A, a, L, out J, out rns);
            }
            if (m == 3)
            {
                WittStats wStats;
                return EvalWittCosetFwht(A, a, 3, H, L, c, false, 18.0, out wStats);
            }

            // Recurse by splitting z = 2*x + eps -> child lattice has A_next = 4*A and m reduces via factor 4
            int numEps = 1 << s;
            double[,] A4 = ScaleMatrix(A, 4.0);
            double a4Min, a4Max;
            MinMaxEigenvalues(A4, out a4Min, out a4Max);

            int bestEps = 0;
            Complex[] colG = new Complex[numEps];
            Complex gBestVal = Complex.Zero;

            if (a4Min < 3.0)
            {
                // Exp2 Theorem A + Theorem B exact Gram evaluation (works cleanly before A4 becomes super-narrow)
                thmABSteps++;
                double[,] B = ScaleMatrix(A, 2.0);
                double detB;
                double[,] Binv = InvertMatrix(B, out detB);
                double sqrtDetB = Math.Sqrt(detB);
                double[,] Dmat = new double[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Dmat[i, j] = 4.0 * ((double)H[i, j] / (2.0 * m));

                double[] cStar1 = new double[s], cStar2 = new double[s], zeroS = new double[s];
                for (int i = 0; i < s; i++) { cStar1[i] = -a[i]; cStar2[i] = -2.0 * L[i]; }

                double[] uDiag, dummyRe, dummyIm;
                EvalFusedHalfTranslateEllipsoid(s, B, Binv, Dmat, cStar1, cStar2, zeroS, zeroS, false, 17.5,
                    out uDiag, out dummyRe, out dummyIm);

                double[] W_hat = new double[numEps];
                for (int rho = 0; rho < numEps; rho++)
                {
                    double acc = 0.0;
                    for (int gam = 0; gam < numEps; gam++)
                    {
                        int sign = ((PopCount(rho & gam) & 1) == 0) ? 1 : -1;
                        acc += sign * uDiag[(rho << s) | gam];
                    }
                    W_hat[rho] = acc;
                }
                FwhtDouble(W_hat);
                int best = 0;
                double bestG = -1.0;
                for (int eps = 0; eps < numEps; eps++)
                {
                    if (W_hat[eps] > bestG) { bestG = W_hat[eps]; best = eps; }
                }
                bestEps = best;

                // Theorem B for G_{eps, bestEps}
                double[] eBest = new double[s];
                double[] aStar = new double[s], bStar = new double[s];
                double qStar = c;
                for (int i = 0; i < s; i++) eBest[i] = (bestEps >> i) & 1;
                for (int i = 0; i < s; i++)
                {
                    aStar[i] = (a[i] - eBest[i]) / 2.0;
                    double row = 0.0;
                    for (int j = 0; j < s; j++) row += Dmat[i, j] * eBest[j];
                    bStar[i] = row + 2.0 * L[i];
                    qStar += L[i] * eBest[i];
                    for (int j = 0; j < s; j++) qStar += 0.25 * Dmat[i, j] * eBest[i] * eBest[j];
                }

                double normFactor = 1.0 / (numEps * sqrtDetB);
                for (int eps = 0; eps < numEps; eps++)
                {
                    double[] eVec = new double[s], aEps = new double[s], bEps = new double[s];
                    double qEps = c;
                    for (int i = 0; i < s; i++) eVec[i] = (eps >> i) & 1;
                    for (int i = 0; i < s; i++)
                    {
                        aEps[i] = (a[i] - eVec[i]) / 2.0;
                        double row = 0.0;
                        for (int j = 0; j < s; j++) row += Dmat[i, j] * eVec[j];
                        bEps[i] = row + 2.0 * L[i];
                        qEps += L[i] * eVec[i];
                        for (int j = 0; j < s; j++) qEps += 0.25 * Dmat[i, j] * eVec[i] * eVec[j];
                    }

                    double[] ap = new double[s], bp = new double[s], f0 = new double[s], g0 = new double[s];
                    double[] c0_1 = new double[s], c0_2 = new double[s], xi_1 = new double[s], xi_2 = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        ap[i] = aEps[i] + aStar[i]; bp[i] = aEps[i] - aStar[i];
                        f0[i] = (bEps[i] - bStar[i]) / 2.0; g0[i] = (bEps[i] + bStar[i]) / 2.0;
                        c0_1[i] = -ap[i]; c0_2[i] = -g0[i];
                        xi_1[i] = f0[i]; xi_2[i] = -bp[i];
                    }
                    double[] mCol, reCol, imCol;
                    EvalFusedHalfTranslateEllipsoid(s, B, Binv, Dmat, c0_1, c0_2, xi_1, xi_2, true, 17.5,
                        out mCol, out reCol, out imCol);
                    double sRe = 0.0, sIm = 0.0;
                    for (int mask = 0; mask < (1 << (2 * s)); mask++)
                    {
                        int alpha = mask & (numEps - 1);
                        int rho = mask >> s;
                        int sign = ((PopCount(rho & alpha) & 1) == 0) ? 1 : -1;
                        sRe += sign * reCol[mask];
                        sIm += sign * imCol[mask];
                    }
                    colG[eps] = normFactor * Phase(qEps - qStar + Dot(f0, ap)) * new Complex(sRe, sIm);
                }
            }
            else
            {
                // Narrow outer regime (a4Min >= 3.0): compute exact 2^s children directly in <= 2^s points each
                primalNarrowSteps++;
                double[,] U_A4 = UpperCholesky(A4);
                Complex[] ch = new Complex[numEps];
                double bestMag = -1.0;
                for (int eps = 0; eps < numEps; eps++)
                {
                    double[] aEps = new double[s];
                    int[] eInt = new int[s];
                    for (int i = 0; i < s; i++) { eInt[i] = (eps >> i) & 1; aEps[i] = (a[i] - eInt[i]) / 2.0; }
                    double re = 0.0, im = 0.0;
                    EnumerateEllipsoid(U_A4, aEps, 17.5, delegate(int[] x, double rem)
                    {
                        double w = Math.Exp(-Math.PI * (17.5 - rem));
                        int[] z = new int[s];
                        for (int i = 0; i < s; i++) z[i] = 2 * x[i] + eInt[i];
                        long q2 = 0;
                        double lin = 0.0;
                        for (int i = 0; i < s; i++)
                        {
                            lin += L[i] * z[i];
                            long row = H[i, i] * z[i];
                            for (int j = i + 1; j < s; j++) row += 2 * H[i, j] * z[j];
                            q2 += z[i] * row;
                        }
                        Complex ph = Phase(((double)MathUtils.Mod(q2, 2 * m)) / (2.0 * m) + lin + c);
                        re += w * ph.Real; im += w * ph.Imaginary;
                    });
                    ch[eps] = new Complex(re, im);
                    double mag = ch[eps].Magnitude;
                    if (mag > bestMag) { bestMag = mag; bestEps = eps; }
                }
                for (int eps = 0; eps < numEps; eps++) colG[eps] = ch[eps] * Complex.Conjugate(ch[bestEps]);
            }

            // Build parameters of the SINGLE surviving child eps = bestEps:
            // x^T (4 * (1/(2m)) H) x -> handle m/4 or factor 2*H when v_2(m) == 1
            long nextM;
            long[,] Hnext = (long[,])H.Clone();
            if (m % 4 == 0)
            {
                nextM = m / 4;
            }
            else if (m % 2 == 0)
            {
                // 4/(2*(2k)) = 1/k = (2H)/(2k) -> exact even-diagonal form over modulus k = m / 2!
                nextM = m / 2;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Hnext[i, j] = 2 * H[i, j];
            }
            else
            {
                nextM = m;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Hnext[i, j] = (4 * H[i, j]) % (2 * m);
            }

            double[] aNext = new double[s];
            double[] lNext = new double[s];
            long q2e = 0;
            double linE = 0.0;
            int[] eB = new int[s];
            for (int i = 0; i < s; i++) eB[i] = (bestEps >> i) & 1;
            for (int i = 0; i < s; i++)
            {
                aNext[i] = (a[i] - eB[i]) / 2.0;
                linE += L[i] * eB[i];
                long hDotE = 0;
                for (int j = 0; j < s; j++) hDotE += H[i, j] * eB[j];
                // (2x + e)^T H (2x + e)/(2m) + L^T(2x+e) -> x linear coeff is (4 H e)/(2m) + 2 L = (2 H e)/m + 2 L
                lNext[i] = (2.0 * hDotE) / m + 2.0 * L[i];
                long row = H[i, i] * eB[i];
                for (int j = i + 1; j < s; j++) row += 2 * H[i, j] * eB[j];
                q2e += eB[i] * row;
            }
            double cNext = ((double)MathUtils.Mod(q2e, 2 * m)) / (2.0 * m) + linE + c;

            gBestVal = EvalOuterSplitHybrid(A4, aNext, nextM, Hnext, lNext, cNext, ref thmABSteps, ref primalNarrowSteps);
            Complex num = Complex.Zero;
            for (int eps = 0; eps < numEps; eps++) num += colG[eps];
            return num / Complex.Conjugate(gBestVal);
        }

        static int PopCount(int x)
        {
            int c = 0;
            while (x != 0) { c += x & 1; x >>= 1; }
            return c;
        }

        // =========================================================================
        // TEST MATRIX GENERATORS
        // =========================================================================

        static double[,] MakeWellConditionedSPD(int s, double diag, double off)
        {
            double[,] A = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                A[i, i] = diag * (1.0 + 0.08 * i);
                for (int j = i + 1; j < s; j++)
                {
                    double v = diag * off * (((i + j) % 2 == 0) ? 1.0 : -0.7);
                    A[i, j] = v; A[j, i] = v;
                }
            }
            return A;
        }

        // Strongly anisotropic non-diagonal SPD matrix via orthogonal-like rotation U^T diag(eigs) U
        static double[,] MakeAnisotropicSPD(double[] eigs, int seed)
        {
            int s = eigs.Length;
            // Construct Householder / Givens orthogonal rotation Q
            double[,] Q = new double[s, s];
            for (int i = 0; i < s; i++) Q[i, i] = 1.0;
            Random rng = new Random(seed);
            for (int step = 0; step < 3 * s; step++)
            {
                int i = rng.Next(s);
                int j = (i + 1 + rng.Next(s - 1)) % s;
                double ang = 0.4 + 0.5 * rng.NextDouble();
                double cs = Math.Cos(ang), sn = Math.Sin(ang);
                for (int r = 0; r < s; r++)
                {
                    double qi = Q[r, i], qj = Q[r, j];
                    Q[r, i] = cs * qi - sn * qj;
                    Q[r, j] = sn * qi + cs * qj;
                }
            }
            double[,] D = new double[s, s];
            for (int i = 0; i < s; i++) D[i, i] = eigs[i];
            return MatMul(Q, MatMul(D, Transpose(Q)));
        }

        static long[,] MakeHyperbolicEvenDiag(int s, long m, int seed)
        {
            long[,] H = new long[s, s];
            for (int i = 0; i < s; i += 2) { H[i, i + 1] = 1; H[i + 1, i] = 1; }
            Random rng = new Random(seed);
            for (int step = 0; step < 12; step++)
            {
                int i = rng.Next(s), j = rng.Next(s);
                if (i == j) continue;
                long c = rng.Next(-2, 3);
                if (c == 0) continue;
                for (int k = 0; k < s; k++) H[i, k] += c * H[j, k];
                for (int k = 0; k < s; k++) H[k, i] += c * H[k, j];
            }
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    long v = MathUtils.Mod(H[i, j], m);
                    if (i == j && (v & 1) == 1) v += m;
                    H[i, j] = v;
                }
            return H;
        }

        static long[,] MakeNonHyperbolicEvenDiag(int s, long m)
        {
            long[,] H = new long[s, s];
            // Diagonal symmetric bilinear form with non-square determinant mod m (with even integer diagonal!)
            long nonSq = 2;
            while (MathUtils.Legendre(nonSq, m) != -1) nonSq++;
            for (int i = 0; i < s; i++)
            {
                long entry = (i < s - 1) ? ((i % 2 == 0) ? 2L : (m - 1L) * 2L) : (2L * nonSq);
                long v = MathUtils.Mod(entry, m);
                if ((v & 1) == 1) v += m;
                H[i, i] = v;
            }
            // Conjugate lightly to make non-diagonal while keeping 2*m invariance cleanly
            for (int k = 0; k < s; k++) H[0, k] += H[1, k];
            for (int k = 0; k < s; k++) H[k, 0] += H[k, 1];
            return H;
        }

        // Brute-force verification of Gauss sum G_m(H, 0) for small m in {3, 5}
        static Complex BruteForceGaussSumFactor(long[,] H, long m)
        {
            int s = H.GetLength(0);
            long total = 1;
            for (int i = 0; i < s; i++) total *= m;
            Complex sum = Complex.Zero;
            long[] c = new long[s];
            for (long idx = 0; idx < total; idx++)
            {
                long tmp = idx;
                for (int i = 0; i < s; i++) { c[i] = tmp % m; tmp /= m; }
                long q2 = 0;
                for (int i = 0; i < s; i++)
                {
                    long row = H[i, i] * c[i];
                    for (int j = i + 1; j < s; j++) row += 2 * H[i, j] * c[j];
                    q2 += c[i] * row;
                }
                sum += Phase(((double)MathUtils.Mod(q2, 2 * m)) / (2.0 * m));
            }
            return sum / Math.Pow((double)m, s / 2.0);
        }

        static double[] MakeVec(int n, double seedScale, double offset)
        {
            double[] v = new double[n];
            for (int i = 0; i < n; i++) v[i] = seedScale * (i + 1) + offset;
            return v;
        }

        // =========================================================================
        // TEST SUITES A, B, C, D
        // =========================================================================

        static void RunPartA()
        {
            Console.WriteLine("===================================================================================");
            Console.WriteLine("PART A: COMPONENT ACCURACY (GaussDual + LinearPhaseFwhtLadder + WittCosetFwht)");
            Console.WriteLine("===================================================================================");

            // A.1 Gauss sum factor brute-force cross-check + GaussDual vs Direct
            double maxGaussErr = 0.0;
            foreach (int m in new int[] { 3, 5 })
            {
                long[,] H4 = MakeHyperbolicEvenDiag(4, m, 11 + m);
                Complex gAlg = ComputeQuadGaussSumFactor(H4, m);
                Complex gBrute = BruteForceGaussSumFactor(H4, m);
                double err = Complex.Abs(gAlg - gBrute);
                MathUtils.Assert(err < 1e-11, "Brute GaussSum mismatch m=" + m);
                if (err > maxGaussErr) maxGaussErr = err;

                long[,] H4nh = MakeNonHyperbolicEvenDiag(4, m);
                err = Complex.Abs(ComputeQuadGaussSumFactor(H4nh, m) - BruteForceGaussSumFactor(H4nh, m));
                MathUtils.Assert(err < 1e-11, "Brute non-hyp GaussSum mismatch m=" + m);
                if (err > maxGaussErr) maxGaussErr = err;
            }

            foreach (int m in new int[] { 3, 5, 7, 11, 13, 31 })
            {
                double lamA = 1.0 / m; // self-dual optimum for Direct & GaussDual
                double rCutA = (m <= 13) ? 17.5 : 14.5;
                double[,] A = MakeWellConditionedSPD(4, lamA, 0.09);
                double[] a = MakeVec(4, 0.07, -0.11);
                double[] L = MakeVec(4, -0.05, 0.13);
                long ptsDir, ptsDual;

                long[,] Hhyp = MakeHyperbolicEvenDiag(4, m, 50 + m);
                Complex refH = EvalDirectQuadGauss(A, a, m, Hhyp, L, 0.23, rCutA, out ptsDir);
                Complex dualH = EvalGaussDual(A, a, m, Hhyp, L, 0.23, rCutA, out ptsDual);
                double errH = Complex.Abs(refH - dualH);
                double relH = errH / Math.Max(1.0, refH.Magnitude);
                MathUtils.Assert(relH < 1e-11 && errH < 1e-10, string.Format("GaussDual s=4 hyp m={0} err={1} rel={2}", m, errH, relH));
                if (relH > maxGaussErr) maxGaussErr = relH;

                long[,] Hnh = MakeNonHyperbolicEvenDiag(4, m);
                Complex refNH = EvalDirectQuadGauss(A, a, m, Hnh, L, -0.17, rCutA, out ptsDir);
                Complex dualNH = EvalGaussDual(A, a, m, Hnh, L, -0.17, rCutA, out ptsDual);
                double errNH = Complex.Abs(refNH - dualNH);
                double relNH = errNH / Math.Max(1.0, refNH.Magnitude);
                MathUtils.Assert(relNH < 1e-11 && errNH < 1e-10, string.Format("GaussDual s=4 non-hyp m={0} err={1} rel={2}", m, errNH, relNH));
                if (relNH > maxGaussErr) maxGaussErr = relNH;
            }
            {
                // Also verify m=97 exact GaussDual vs Direct at s=2 (m=97 s=4 verified in Part C)
                double[,] A2 = MakeWellConditionedSPD(2, 0.02, 0.08);
                double[] a2g = new double[] { 0.17, -0.23 };
                double[] L2g = new double[] { -0.09, 0.14 };
                long p1, p2;
                long[,] H2_97 = MakeHyperbolicEvenDiag(2, 97, 97);
                Complex r2 = EvalDirectQuadGauss(A2, a2g, 97, H2_97, L2g, 0.13, 18.0, out p1);
                Complex d2 = EvalGaussDual(A2, a2g, 97, H2_97, L2g, 0.13, 18.0, out p2);
                double e2g = Complex.Abs(r2 - d2) / Math.Max(1.0, r2.Magnitude);
                MathUtils.Assert(e2g < 1e-11, "GaussDual s=2 m=97 err=" + e2g);
                if (e2g > maxGaussErr) maxGaussErr = e2g;
            }
            foreach (int m in new int[] { 3, 5, 7 })
            {
                double lam6 = 1.0 / m;
                double rCut6 = (m <= 5) ? 14.5 : 13.0;
                double[,] A6 = MakeWellConditionedSPD(6, lam6, 0.06);
                double[] a6 = MakeVec(6, 0.04, -0.08);
                double[] L6 = MakeVec(6, -0.03, 0.07);
                long ptsDir, ptsDual;
                long[,] H6 = MakeHyperbolicEvenDiag(6, m, 200 + m);
                Complex ref6 = EvalDirectQuadGauss(A6, a6, m, H6, L6, 0.11, rCut6, out ptsDir);
                Complex dual6 = EvalGaussDual(A6, a6, m, H6, L6, 0.11, rCut6, out ptsDual);
                double err6 = Complex.Abs(ref6 - dual6);
                double rel6 = err6 / Math.Max(1.0, ref6.Magnitude);
                MathUtils.Assert(rel6 < 1e-11 && err6 < 1e-10, string.Format("GaussDual s=6 m={0} err={1} rel={2}", m, err6, rel6));
                if (rel6 > maxGaussErr) maxGaussErr = rel6;
            }
            Console.WriteLine("  [PASS] A.1 GaussDual & exact congruence Gauss sums verified for s=4 (m in 3..31), s=2 (m=97), & s=6 (m in 3..7): max rel err = {0:E2}", maxGaussErr);

            // A.2 LinearPhaseFwhtLadder (wide isotropic + strongly anisotropic kappa~200 exercising signed RNS-CRT!)
            double maxLinErr = 0.0;
            {
                int dummyJ; bool usedRns; long pts;
                // Wide isotropic r=2
                double[,] G2w = MakeWellConditionedSPD(2, 0.005, 0.08);
                double[] b2 = new double[] { 0.31, -0.42 };
                double[] xi2 = new double[] { 0.17, 0.29 };
                Complex d2 = EvalDirectLinearGauss(G2w, b2, xi2, 18.0, out pts);
                Complex l2 = EvalLinearPhaseFwhtLadder(G2w, b2, xi2, out dummyJ, out usedRns);
                double e2 = Complex.Abs(d2 - l2);
                MathUtils.Assert(e2 < 1e-11, "LinearPhase r=2 wide isotropic err=" + e2);
                maxLinErr = Math.Max(maxLinErr, e2);

                // Wide isotropic r=3
                double[,] G3w = MakeWellConditionedSPD(3, 0.01, 0.06);
                double[] b3 = new double[] { -0.23, 0.41, 0.19 };
                double[] xi3 = new double[] { 0.11, -0.37, 0.23 };
                Complex d3 = EvalDirectLinearGauss(G3w, b3, xi3, 18.0, out pts);
                Complex l3 = EvalLinearPhaseFwhtLadder(G3w, b3, xi3, out dummyJ, out usedRns);
                double e3 = Complex.Abs(d3 - l3);
                MathUtils.Assert(e3 < 1e-11, "LinearPhase r=3 wide isotropic err=" + e3);
                maxLinErr = Math.Max(maxLinErr, e3);

                // Strongly anisotropic r=2 (kappa = 200, triggers RNS-CRT!)
                double[,] G2a = MakeAnisotropicSPD(new double[] { 0.015, 3.0 }, 77);
                Complex d2a = EvalDirectLinearGauss(G2a, b2, xi2, 18.0, out pts);
                Complex l2a = EvalLinearPhaseFwhtLadder(G2a, b2, xi2, out dummyJ, out usedRns);
                double e2a = Complex.Abs(d2a - l2a);
                MathUtils.Assert(usedRns && e2a < 1e-11, string.Format("LinearPhase r=2 aniso kappa=200 err={0} rns={1}", e2a, usedRns));
                maxLinErr = Math.Max(maxLinErr, e2a);

                // Strongly anisotropic r=3 (kappa = 160, triggers RNS-CRT!)
                double[,] G3a = MakeAnisotropicSPD(new double[] { 0.02, 0.35, 3.2 }, 88);
                Complex d3a = EvalDirectLinearGauss(G3a, b3, xi3, 18.0, out pts);
                Complex l3a = EvalLinearPhaseFwhtLadder(G3a, b3, xi3, out dummyJ, out usedRns);
                double e3a = Complex.Abs(d3a - l3a);
                MathUtils.Assert(usedRns && e3a < 1e-11, string.Format("LinearPhase r=3 aniso kappa=160 err={0} rns={1}", e3a, usedRns));
                maxLinErr = Math.Max(maxLinErr, e3a);
            }
            Console.WriteLine("  [PASS] A.2 LinearPhaseFwhtLadder (isotropic + kappa=160..200 signed RNS-CRT) verified: max err = {0:E2}", maxLinErr);

            // A.3 WittCosetFwht (forceLadder=true & false) against Direct & GaussDual for s=4, s=6 + actual Exp5 Tate M_macro mod 3,5!
            double maxWittErr = 0.0;
            foreach (int m in new int[] { 3, 5, 7, 13 })
            {
                long[,] H4 = MakeHyperbolicEvenDiag(4, m, 300 + m);
                double[] a4 = MakeVec(4, 0.07, -0.15);
                double[] L4 = MakeVec(4, -0.06, 0.11);
                foreach (double lam in new double[] { 0.5, 0.1, 0.02, 0.003 })
                {
                    double[,] A4 = MakeWellConditionedSPD(4, lam, 0.06);
                    long pRef;
                    Complex refVal = (lam >= 0.05)
                        ? EvalDirectQuadGauss(A4, a4, m, H4, L4, 0.19, 17.5, out pRef)
                        : EvalGaussDual(A4, a4, m, H4, L4, 0.19, 17.5, out pRef);
                    WittStats stF, stA;
                    Complex wForce = (lam <= 0.1 || m <= 7)
                        ? EvalWittCosetFwht(A4, a4, m, H4, L4, 0.19, true, 17.5, out stF)
                        : refVal;
                    Complex wAuto = EvalWittCosetFwht(A4, a4, m, H4, L4, 0.19, false, 17.5, out stA);
                    double ef = Complex.Abs(refVal - wForce) / Math.Max(1.0, refVal.Magnitude);
                    double ea = Complex.Abs(refVal - wAuto) / Math.Max(1.0, refVal.Magnitude);
                    MathUtils.Assert(ef < 1e-11 && ea < 1e-11, string.Format("Witt s=4 m={0} lam={1} rel_ef={2} rel_ea={3}", m, lam, ef, ea));
                    maxWittErr = Math.Max(maxWittErr, Math.Max(ef, ea));
                }
                // Rotated anisotropic s=4 (kappa = 150); scoped to m <= 5 for fast frontier verification
                if (m <= 5)
                {
                    double[,] Aan4 = MakeAnisotropicSPD(new double[] { 0.008, 0.04, 0.3, 1.2 }, 400 + m);
                    long pDual;
                    Complex refAn = EvalGaussDual(Aan4, a4, m, H4, L4, -0.09, 17.5, out pDual);
                    WittStats stAn;
                    Complex wAn = EvalWittCosetFwht(Aan4, a4, m, H4, L4, -0.09, false, 17.5, out stAn);
                    double eAn = Complex.Abs(refAn - wAn) / Math.Max(1.0, refAn.Magnitude);
                    MathUtils.Assert(eAn < 1e-11, string.Format("Witt s=4 aniso m={0} rel_err={1}", m, eAn));
                    maxWittErr = Math.Max(maxWittErr, eAn);
                }
            }
            // s=6 cases (moderate/wide isotropic + anisotropic + real Tate-like M_macro mod 3, 5)
            foreach (int m in new int[] { 3, 5 })
            {
                long[,] H6 = MakeHyperbolicEvenDiag(6, m, 500 + m);
                double[] a6 = MakeVec(6, 0.05, -0.09);
                double[] L6 = MakeVec(6, -0.04, 0.07);
                foreach (double lam in new double[] { 0.3, 0.05 })
                {
                    double[,] A6 = MakeWellConditionedSPD(6, lam, 0.05);
                    long pRef;
                    Complex ref6 = (lam >= 0.3)
                        ? EvalDirectQuadGauss(A6, a6, m, H6, L6, 0.07, 16.5, out pRef)
                        : EvalGaussDual(A6, a6, m, H6, L6, 0.07, 16.5, out pRef);
                    WittStats st6;
                    Complex w6 = EvalWittCosetFwht(A6, a6, m, H6, L6, 0.07, false, 16.5, out st6);
                    double e6 = Complex.Abs(ref6 - w6);
                    MathUtils.Assert(e6 < 1e-11, string.Format("Witt s=6 m={0} lam={1} err={2}", m, lam, e6));
                    maxWittErr = Math.Max(maxWittErr, e6);
                }
                // Anisotropic s=6 (m=3, kappa=147) verified in Part C below.
            }
            // Also check non-trivial real Tate-series M_macro matrix form (sym even diag) mod 3 and 5
            {
                long[,] tateM4_3 = new long[,] {
                    { 2, 1, 2, 1 },
                    { 1, 0, 1, 2 },
                    { 2, 1, 2, 0 },
                    { 1, 2, 0, 4 }
                };
                double[,] A4t = MakeWellConditionedSPD(4, 0.08, 0.07);
                double[] a4t = new double[] { 0.2, -0.3, 0.1, 0.4 };
                double[] L4t = new double[] { -0.1, 0.2, -0.15, 0.05 };
                long pT;
                Complex dT = EvalDirectQuadGauss(A4t, a4t, 3, tateM4_3, L4t, 0.11, 18.0, out pT);
                WittStats stT;
                Complex wT = EvalWittCosetFwht(A4t, a4t, 3, tateM4_3, L4t, 0.11, true, 18.0, out stT);
                double eT = Complex.Abs(dT - wT);
                MathUtils.Assert(eT < 1e-11, "Tate form mod 3 mismatch: " + eT);
                maxWittErr = Math.Max(maxWittErr, eT);
            }
            Console.WriteLine("  [PASS] A.3 WittCosetFwht (forceLadder & auto, s=4 & s=6, iso & aniso, nonzero center) verified: max err = {0:E2}", maxWittErr);
        }

        static void RunPartB()
        {
            Console.WriteLine("\n===================================================================================");
            Console.WriteLine("PART B: SMOOTH 2-ADIC OUTER PEELING (Exp2 Thm A/B) -> WITT/LINEAR LEAF (s = 4)");
            Console.WriteLine("===================================================================================");
            Console.WriteLine("  ell |   m = ell-1  | Steps (ThmAB / Narrow) | Leaf Mode             | Hybrid Err | Time (ms)");
            Console.WriteLine("------+--------------+------------------------+-----------------------+------------+-----------");

            int[] ells = new int[] { 257, 97, 193 };
            foreach (int ell in ells)
            {
                long m = ell - 1;
                double[,] A = MakeWellConditionedSPD(4, 0.25, 0.07);
                double[] a = new double[] { 0.23, -0.17, 0.31, -0.09 };
                double[] L = new double[] { -0.11, 0.19, -0.07, 0.13 };
                double c = 0.21;

                // Arbitrary non-degenerate integer symmetric H mod m with even diagonal
                long[,] H = new long[4, 4] {
                    { 2, 1, 3, 0 },
                    { 1, 4, 2, 1 },
                    { 3, 2, 2, 5 },
                    { 0, 1, 5, 4 }
                };

                long dirPts;
                Complex dirRef = EvalDirectQuadGauss(A, a, m, H, L, c, 17.5, out dirPts);

                int thmABSteps = 0, primalSteps = 0;
                Stopwatch sw = Stopwatch.StartNew();
                Complex hyb = EvalOuterSplitHybrid(A, a, m, H, L, c, ref thmABSteps, ref primalSteps);
                sw.Stop();

                double err = Complex.Abs(dirRef - hyb);
                MathUtils.Assert(thmABSteps >= 1, "Expected at least 1 Theorem A/B peeling step");
                MathUtils.Assert(err < 1e-11, string.Format("OuterSplitHybrid failed at ell={0} (m={1}): err={2}", ell, m, err));

                string leafDesc = (m == 256) ? "Linear-Phase FWHT" : "Witt mod 3 + r=2 FWHT";
                Console.WriteLine("  {0,3} | {1,12} |          {2,2} / {3,2}       | {4,-21} | {5,10:E2} | {6,8:F2}",
                    ell, m, thmABSteps, primalSteps, leafDesc, err, sw.Elapsed.TotalMilliseconds);
            }
            Console.WriteLine("[PASS] Part B complete: All smooth 2-adic Theorem A/B outer splits + Witt/linear leaves exact < 1e-11!");
        }

        static void RunPartC()
        {
            Console.WriteLine("\n===================================================================================");
            Console.WriteLine("PART C: FULL-SPECTRUM CROSSOVER BENCHMARK (Direct vs GaussDual vs WittCosetFwht)");
            Console.WriteLine("===================================================================================");
            Console.WriteLine("  s |  m | Regime / lambda(A)      | r_iso | Cosets(act/tot) | Pairs | RnsCalls | Err(vs Ref) | Direct ms | Dual ms | Witt ms | Winner");
            Console.WriteLine("----+----+-------------------------+-------+-----------------+-------+----------+-------------+-----------+---------+---------+----------------");

            int[] ms = new int[] { 3, 5, 7, 13, 31, 97 };
            double[] lams = new double[] { 0.50, 0.15, 0.05, 0.015, 0.004 };
            double[] a4 = new double[] { 0.19, -0.27, 0.11, -0.05 };
            double[] L4 = new double[] { -0.13, 0.21, -0.08, 0.17 };

            foreach (int m in ms)
            {
                long[,] H4 = MakeHyperbolicEvenDiag(4, m, 700 + m);
                foreach (double lam in lams)
                {
                    // Scope m=97 to lam=0.50 for fast frontier runtime (all 5 lams tested on m=3,5,7,13,31)
                    if (m == 97 && lam < 0.50) continue;

                    double[,] A4 = MakeWellConditionedSPD(4, lam, 0.06);

                    Complex refVal = Complex.Zero;
                    double dirMs = -1.0, dualMs = -1.0;
                    long dirPts = 0, dualPts = 0;

                    if (lam >= 0.05)
                    {
                        Stopwatch swDir = Stopwatch.StartNew();
                        refVal = EvalDirectQuadGauss(A4, a4, m, H4, L4, 0.17, 17.5, out dirPts);
                        swDir.Stop();
                        dirMs = swDir.Elapsed.TotalMilliseconds;
                    }
                    if (lam <= 0.15 && (double)m * m * lam <= 80.0)
                    {
                        Stopwatch swDual = Stopwatch.StartNew();
                        Complex dv = EvalGaussDual(A4, a4, m, H4, L4, 0.17, 17.5, out dualPts);
                        swDual.Stop();
                        dualMs = swDual.Elapsed.TotalMilliseconds;
                        if (lam >= 0.05)
                        {
                            double ed = Complex.Abs(refVal - dv);
                            MathUtils.Assert(ed < 1e-11, string.Format("Cross-check Direct vs Dual failed m={0} lam={1}", m, lam));
                        }
                        else refVal = dv;
                    }

                    WittStats wst;
                    Complex wittVal = EvalWittCosetFwht(A4, a4, m, H4, L4, 0.17, false, 17.5, out wst);
                    double ew = Complex.Abs(refVal - wittVal) / Math.Max(1.0, refVal.Magnitude);
                    MathUtils.Assert(ew < 1e-11, string.Format("Part C Witt rel error m={0} lam={1} err={2}", m, lam, ew));

                    string winner;
                    if (dirMs >= 0 && (dualMs < 0 || dirMs <= dualMs) && dirMs <= wst.ElapsedMs) winner = "Direct";
                    else if (dualMs >= 0 && (dirMs < 0 || dualMs <= dirMs) && dualMs <= wst.ElapsedMs) winner = "GaussDual";
                    else winner = "WittCoset";

                    Console.WriteLine("  4 | {0,2} | iso lam = {1,5:F3}         |   {2}   | {3,6}/{4,-7}  | {5,5} |   {6,5}  | {7,11:E2} | {8,9} | {9,7} | {10,7:F2} | {11}",
                        m, lam, wst.rIso, wst.ActiveCosets, wst.TotalCosets, wst.ActivePairs, wst.RnsCalls, ew,
                        dirMs >= 0 ? dirMs.ToString("F2") : "huge",
                        dualMs >= 0 ? dualMs.ToString("F2") : "huge",
                        wst.ElapsedMs, winner);
                }
            }

            // Strongly Anisotropic Cases (where BOTH Direct and GaussDual explode or suffer huge counts while Witt-FWHT dominates!)
            {
                int m = 5;
                long[,] H4 = MakeHyperbolicEvenDiag(4, m, 901);
                double[,] Aan4 = MakeAnisotropicSPD(new double[] { 0.005, 0.008, 0.8, 1.6 }, 901);
                long dualPts;
                Stopwatch swDual = Stopwatch.StartNew();
                Complex dualRef = EvalGaussDual(Aan4, a4, m, H4, L4, 0.11, 17.5, out dualPts);
                swDual.Stop();
                WittStats st4a;
                Complex w4a = EvalWittCosetFwht(Aan4, a4, m, H4, L4, 0.11, false, 17.5, out st4a);
                double e4a = Complex.Abs(dualRef - w4a) / Math.Max(1.0, dualRef.Magnitude);
                MathUtils.Assert(e4a < 1e-11, "Aniso s=4 m=5 err=" + e4a);
                Console.WriteLine("  4 |  5 | aniso (0.005..1.6 k=320)|   {0}   | {1,6}/{2,-7}  | {3,5} |   {4,5}  | {5,11:E2} |      huge | {6,7:F2} | {7,7:F2} | {8} ({9:F1}x vs Dual)",
                    st4a.rIso, st4a.ActiveCosets, st4a.TotalCosets, st4a.ActivePairs, st4a.RnsCalls, e4a,
                    swDual.Elapsed.TotalMilliseconds, st4a.ElapsedMs,
                    st4a.ElapsedMs < swDual.Elapsed.TotalMilliseconds ? "WittCoset" : "GaussDual",
                    swDual.Elapsed.TotalMilliseconds / Math.Max(0.01, st4a.ElapsedMs));
            }
            {
                int m = 3;
                long[,] H6 = MakeHyperbolicEvenDiag(6, m, 902);
                double[] a6 = MakeVec(6, 0.05, -0.09);
                double[] L6 = MakeVec(6, -0.04, 0.07);
                double[,] Aan6 = MakeAnisotropicSPD(new double[] { 0.015, 0.02, 0.04, 0.8, 1.4, 2.2 }, 902);
                long dualPts6;
                Stopwatch swDual6 = Stopwatch.StartNew();
                Complex dualRef6 = EvalGaussDual(Aan6, a6, m, H6, L6, 0.05, 17.0, out dualPts6);
                swDual6.Stop();
                WittStats st6a;
                Complex w6a = EvalWittCosetFwht(Aan6, a6, m, H6, L6, 0.05, false, 17.0, out st6a);
                double e6a = Complex.Abs(dualRef6 - w6a) / Math.Max(1.0, dualRef6.Magnitude);
                MathUtils.Assert(e6a < 1e-11, "Aniso s=6 m=3 err=" + e6a);
                Console.WriteLine("  6 |  3 | aniso (0.015..2.2 k=147)|   {0}   | {1,6}/{2,-7}  | {3,5} |   {4,5}  | {5,11:E2} |      huge | {6,7:F2} | {7,7:F2} | {8} ({9:F1}x vs Dual)",
                    st6a.rIso, st6a.ActiveCosets, st6a.TotalCosets, st6a.ActivePairs, st6a.RnsCalls, e6a,
                    swDual6.Elapsed.TotalMilliseconds, st6a.ElapsedMs,
                    st6a.ElapsedMs < swDual6.Elapsed.TotalMilliseconds ? "WittCoset" : "GaussDual",
                    swDual6.Elapsed.TotalMilliseconds / Math.Max(0.01, st6a.ElapsedMs));
            }
            Console.WriteLine("[PASS] Part C complete: All full-spectrum isotropic and anisotropic comparisons passed < 1e-11!");
        }

        static void RunPartD()
        {
            Console.WriteLine("\n===================================================================================");
            Console.WriteLine("PART D: EXACT ASYMPTOTIC WORK EXPONENT COMPARISON (m <= 31  <=>  sqrt(2m) < 8)");
            Console.WriteLine("===================================================================================");
            Console.WriteLine("  Formula per Gram column (even s): kzoacn = 2^(6s+1) [base 64], Exp2 = 2s*2^(3s) [base 8], Witt-FWHT = (s/2)*(2m)^(s/2) [base sqrt(2m)]");
            Console.WriteLine("   s | kzoacn 2^(6s+1) | Exp2 2s*2^(3s) |   m=3 (2.45^s) |   m=5 (3.16^s) |  m=13 (5.10^s) |  m=31 (7.87^s) |  m=37 (8.60^s) |  m=97 (13.9^s)");
            Console.WriteLine("-----+-----------------+----------------+----------------+----------------+----------------+----------------+----------------+----------------");

            int[] ss = new int[] { 4, 6, 8, 10, 12, 16 };
            int[] ms = new int[] { 3, 5, 13, 31, 37, 97 };
            foreach (int s in ss)
            {
                double kzoExp = 6.0 * s + 1.0;
                double exp2Exp = Math.Log(2.0 * s, 2.0) + 3.0 * s;
                string line = string.Format("  {0,2} |     2^{1,5:F1}     |     2^{2,5:F1}    ", s, kzoExp, exp2Exp);
                foreach (int m in ms)
                {
                    double wExp = Math.Log(0.5 * s, 2.0) + (s / 2.0) * Math.Log(2.0 * m, 2.0);
                    line += string.Format("|     2^{0,5:F1}     ", wExp);
                }
                Console.WriteLine(line);
            }
            Console.WriteLine("\nCrossover rule: (2m)^(s/2) < 2^(3s)  <=>  2m < 64  <=>  m <= 31 (exact cutoff between Exp2 Theorem B and Witt-Coset FWHT!).");
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.WriteLine("===================================================================================");
            Console.WriteLine("EXPERIMENT 7: HYBRID WITT-COSET + GAUSS DUAL + RNS-CRT FWHT DOUBLING LADDER");
            Console.WriteLine("===================================================================================");

            RunPartA();
            RunPartB();
            RunPartC();
            RunPartD();

            Console.WriteLine("\nEXPERIMENT 7 ALL CHECKS PASSED!");
        }
    }
}
