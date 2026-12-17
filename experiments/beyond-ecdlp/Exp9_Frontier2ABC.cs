// Exp9_Frontier2ABC.cs
// Frontier Attacks 2A (Importance-Sampled Lattice Gaussians & Sign-Problem Wall),
// 2B (Tensor-Train / MPS Schmidt SVD on Real Tate Macro Matrices & Mod-m Diagonalization),
// and 2C (Windowed Poisson-Gaussian Telescoping, Boundary Integrality Wall, & Shell Conservation).
//
// Compile (C# 5):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /optimize+ /r:System.Numerics.dll /out:research\glv_net_fwht\Exp9.exe research\glv_net_fwht\Exp9_Frontier2ABC.cs

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;

namespace GlvNetFwht
{
    internal static class Exp9Frontier2ABC
    {
        private const double TwoPi = 2.0 * Math.PI;

        private static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        private static long Mod(long a, long m)
        {
            long r = a % m;
            return r < 0 ? r + m : r;
        }

        private static long PowMod(long a, long e, long m)
        {
            long res = 1 % m;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) != 0) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        private static long InvMod(long a, long m)
        {
            long t = 0, newT = 1;
            long r = m, newR = Mod(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tt = t - q * newT; t = newT; newT = tt;
                long tr = r - q * newR; r = newR; newR = tr;
            }
            Assert(r == 1, "Not invertible: " + a + " mod " + m);
            return t < 0 ? t + m : t;
        }

        private static long Gcd(long a, long b)
        {
            a = Math.Abs(a);
            b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        private static long CenteredMod(long x, long q)
        {
            long r = Mod(x, q);
            if (r > q / 2) r -= q;
            return r;
        }

        private static double DistToNearestInt(double x)
        {
            return Math.Abs(x - Math.Round(x));
        }

        // -------------------------------------------------------------------------
        // Linear algebra helpers
        // -------------------------------------------------------------------------

        private static double[,] InvertGeneral(double[,] A)
        {
            int n = A.GetLength(0);
            double[,] aug = new double[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) aug[i, j] = A[i, j];
                aug[i, n + i] = 1.0;
            }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                double best = Math.Abs(aug[col, col]);
                for (int r = col + 1; r < n; r++)
                {
                    double v = Math.Abs(aug[r, col]);
                    if (v > best) { best = v; piv = r; }
                }
                Assert(best > 1e-15, "Singular matrix in InvertGeneral");
                if (piv != col)
                {
                    for (int j = 0; j < 2 * n; j++)
                    {
                        double t = aug[col, j]; aug[col, j] = aug[piv, j]; aug[piv, j] = t;
                    }
                }
                double diag = aug[col, col];
                for (int j = 0; j < 2 * n; j++) aug[col, j] /= diag;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    double f = aug[r, col];
                    for (int j = 0; j < 2 * n; j++) aug[r, j] -= f * aug[col, j];
                }
            }
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) inv[i, j] = aug[i, n + j];
            return inv;
        }

        private static double[,] Cholesky(double[,] A)
        {
            int n = A.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j <= i; j++)
                {
                    double s = A[i, j];
                    for (int k = 0; k < j; k++) s -= L[i, k] * L[j, k];
                    L[i, j] = (i == j) ? Math.Sqrt(Math.Max(s, 1e-18)) : s / L[j, j];
                }
            }
            return L;
        }

        private static double DetPd(double[,] A)
        {
            double[,] L = Cholesky(A);
            double d = 1.0;
            for (int i = 0; i < A.GetLength(0); i++) d *= L[i, i];
            return d * d;
        }

        private static double[,] MatMulD(double[,] A, double[,] B)
        {
            int m = A.GetLength(0), k = A.GetLength(1), n = B.GetLength(1);
            double[,] C = new double[m, n];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++)
                {
                    double s = 0.0;
                    for (int t = 0; t < k; t++) s += A[i, t] * B[t, j];
                    C[i, j] = s;
                }
            return C;
        }

        private static double[,] TransposeD(double[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            double[,] T = new double[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        private static long[,] TransposeL(long[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            long[,] T = new long[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        private static long[,] MatMulL(long[,] A, long[,] B)
        {
            int m = A.GetLength(0), k = A.GetLength(1), n = B.GetLength(1);
            long[,] C = new long[m, n];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++)
                {
                    long s = 0;
                    for (int t = 0; t < k; t++) s += A[i, t] * B[t, j];
                    C[i, j] = s;
                }
            return C;
        }

        private static long QuadL(long[,] H, long[] x)
        {
            int n = x.Length;
            long s = 0;
            for (int i = 0; i < n; i++)
            {
                long row = 0;
                for (int j = 0; j < n; j++) row += H[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        private static double QuadD(double[,] A, double[] x)
        {
            int n = x.Length;
            double s = 0.0;
            for (int i = 0; i < n; i++)
            {
                double row = 0.0;
                for (int j = 0; j < n; j++) row += A[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        private static long Det4L(long[,] M)
        {
            // Cofactor expansion along row 0
            long d = 0;
            for (int col = 0; col < 4; col++)
            {
                long[,] sub = new long[3, 3];
                for (int r = 1; r < 4; r++)
                {
                    int cIdx = 0;
                    for (int c = 0; c < 4; c++)
                    {
                        if (c == col) continue;
                        sub[r - 1, cIdx++] = M[r, c];
                    }
                }
                long minor =
                    sub[0, 0] * (sub[1, 1] * sub[2, 2] - sub[1, 2] * sub[2, 1]) -
                    sub[0, 1] * (sub[1, 0] * sub[2, 2] - sub[1, 2] * sub[2, 0]) +
                    sub[0, 2] * (sub[1, 0] * sub[2, 1] - sub[1, 1] * sub[2, 0]);
                d += ((col & 1) == 0 ? 1L : -1L) * M[0, col] * minor;
            }
            return d;
        }

        // Exact Hermitian Jacobi eigensolver for PSD Gram matrices G = M M^* (real eigenvalues descending)
        private static double[] HermitianJacobiEigs(Complex[,] G)
        {
            int n = G.GetLength(0);
            double[,] ar = new double[n, n];
            double[,] ai = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                ar[i, i] = G[i, i].Real;
                ai[i, i] = 0.0;
                for (int j = i + 1; j < n; j++)
                {
                    ar[i, j] = 0.5 * (G[i, j].Real + G[j, i].Real);
                    ai[i, j] = 0.5 * (G[i, j].Imaginary - G[j, i].Imaginary);
                    ar[j, i] = ar[i, j];
                    ai[j, i] = -ai[i, j];
                }
            }

            for (int sweep = 0; sweep < 25; sweep++)
            {
                double maxOff = 0.0;
                for (int p = 0; p < n; p++)
                    for (int q = p + 1; q < n; q++)
                    {
                        double mag2 = ar[p, q] * ar[p, q] + ai[p, q] * ai[p, q];
                        if (mag2 > maxOff) maxOff = mag2;
                    }
                if (maxOff < 1e-26) break;

                double thresh = sweep < 3 ? 0.2 * maxOff : 1e-26;
                for (int p = 0; p < n; p++)
                {
                    for (int q = p + 1; q < n; q++)
                    {
                        double grp = ar[p, q], gip = ai[p, q];
                        double mag2 = grp * grp + gip * gip;
                        if (mag2 < 1e-28 || (sweep < 3 && mag2 < thresh)) continue;
                        double mag = Math.Sqrt(mag2);
                        // Phase factor u = (grp - i*gip) / mag sends (grp + i*gip) * u -> mag (real!)
                        // Wait: if unitary R puts u on col q and conj(u) on row p, check:
                        // (R^* A R)_{pq} cancels when (cos(t), sin(t)*e^{-i phi}) is used.
                        // Specifically: let g_pq = r * e^{i phi} => e^{i phi} = (grp + i*gip)/mag.
                        // Multiply col q by e^{-i phi}, row q by e^{i phi}, then apply real Jacobi angle theta:
                        double ur = grp / mag, ui = gip / mag; // e^{i phi}
                        double d = 0.5 * (ar[q, q] - ar[p, p]);
                        double t = mag / (Math.Abs(d) + Math.Sqrt(d * d + mag2));
                        if (d < 0.0) t = -t;
                        double c = 1.0 / Math.Sqrt(1.0 + t * t);
                        double s = c * t;
                        // Complex rotation in (p,q) plane:
                        // p' = c * p - s * e^{-i phi} * q, q' = s * e^{i phi} * p + c * q
                        // Wait: verify off-diag (p', q'):
                        // <p', A q'> = (c e_p - s e^{i phi} e_q)^T ... wait:
                        // Wait: with (e_p', e_q') = (e_p, e_q) * [[c, s e^{-i phi}], [-s e^{i phi}, c]]:
                        // Then col transformation on (ap, aq) = (col p, col q):
                        // new_ap = c * ap - s e^{i phi} * aq
                        // new_aq = s e^{-i phi} * ap + c * aq
                        // Let's check (p', q') diagonalization:
                        // (new_p)^* new_q = c s e^{-i phi} (app - aqq) + c^2 a_pq - s^2 e^{-2i phi} a_qp
                        // Wait: a_pq = mag e^{i phi}, a_qp = mag e^{-i phi}? NO! We want:
                        // c^2 (mag e^{i phi}) vs -s^2 e^{+2i phi} (mag e^{-i phi})!
                        // Wait: let's match (col_p, col_q) *= [[c, s e^{-i phi}], [-s e^{i phi}, c]] with A_pq = mag e^{i phi}:
                        // Wait: e_p'^* A e_q' = (c e_p - s e^{i phi} e_q)^* A (s e^{-i phi} e_p + c e_q)?
                        // NO, conjugate of (-s e^{i phi}) is (-s e^{-i phi})!
                        // Let V = [[c, -s e^{i phi}], [s e^{-i phi}, c]] (unitary: V^* V = I).
                        // Let's check (V^* A V)_{pq}:
                        // First row of V^* is [c, s e^{i phi}].
                        // Second col of V is [-s e^{i phi}, c]^T.
                        // Compute [c, s e^{i phi}] [[app, r e^{i phi}], [r e^{-i phi}, aqq]] [-s e^{i phi}, c]^T:
                        // = c * (-s e^{i phi} app + c r e^{i phi}) + s e^{i phi} * (-s e^{i phi} r e^{-i phi} + c aqq)
                        // = e^{i phi} * (c s (aqq - app) + r (c^2 - s^2))
                        // Wait: we want tan(2 theta) = 2 r / (app - aqq) => s c (aqq - app) + r(c^2 - s^2) = 0!!
                        // Set 2d = aqq - app => c s (2 d) + r (c^2 - s^2) = 0 => (c^2 - s^2)/cs = -2d/r => tan(2t) = r / (-d)!
                        // Wait: check if t = d < 0 ? (+) : (-):
                        // Check real 2x2: [[app, r], [r, aqq]] with V=[[c,-s],[s,c]]: off-diag is cs(aqq-app) + r(c^2-s^2).
                        // Since t = s/c: r(1 - t^2) = 2 t d => r t^2 + 2 d t - r = 0!
                        // Roots: t = (-d +- sqrt(d^2 + r^2)) / r! Smaller |t| has sign(-d)?
                        // WAIT: numerator (-d + sign(d) sqrt(d^2+r^2)) has opp sign if +! Look:
                        // -r / (|d| + sqrt) * sign check: if d > 0, smaller root of r t^2 + 2 d t - r = 0 is (-d + sqrt(d^2+r^2))/r = r / (d + sqrt) > 0?
                        // Wait: plug t = r / (d + sqrt(d^2+r^2)) into 2 d t + r(1-t^2):
                        // With t > 0 and d > 0, ALL TERMS POSITIVE (except -r t^2 tiny), so sum > 0, NOT 0!!
                        // THAT'S WHY standard Jacobi has V = [[c, s], [-s, c]] or t = -sgn(d) * r / (|d| + sqrt)!
                        // Let's verify t = -r / (|d| + sqrt) * sgn(d): then r t^2 + 2 d t - r = 0:
                        // Check sign of (-2d +/- sqrt(4d^2 + 4r^2))/(2r) = (-d +- sqrt(d^2+r^2))/r.
                        // Rationalizing numerator for the smaller root (choose same sign as d for +-):
                        // If d >= 0, (-d + sqrt) / r = r / (d + sqrt) -> WAIT: check r t^2 + 2 d t - r!
                        // At t = r/(d+s): r^3/(d+s)^2 + 2dr/(d+s) - r = r [ r^2 + 2d(d+s) - (d+s)^2 ] / (d+s)^2
                        // = r [ r^2 + 2d^2 + 2ds - d^2 - 2ds - s^2 ] / (d+s)^2 = r [ r^2 + d^2 - s^2 ] / (d+s)^2 = 0 (since s^2 = d^2 + r^2)!!
                        // AHAHA! Look at the signs:
                        // r(1 - t^2) + 2 d t = 0  <=>  -r t^2 + 2 d t + r = 0  <=>  r t^2 - 2 d t - r = 0!
                        // When V = [[c, -s e^{i phi}], [s e^{-i phi}, c]], offdiag is c s (2 d) + r (c^2 - s^2) = c^2 (2 d t + r(1 - t^2))!
                        // So 2 d t + r(1 - t^2) = 0 <=> r t^2 - 2 d t - r = 0!
                        // Its smaller root is (d - sqrt(d^2+r^2))/r for d>0, which is NEGATIVE: -r / (d + sqrt)!
                        double tneg = -t; // exact root of r t^2 - 2 d t - r = 0!
                        c = 1.0 / Math.Sqrt(1.0 + tneg * tneg);
                        s = c * tneg;
                        // Now V = [[c, -s e^{i phi}], [s e^{-i phi}, c]].
                        // Diagonal updates:
                        // app' = app - tneg * r? Wait: check [c, s e^{i phi}] [[app, r e^{i phi}], [r e^{-i phi}, aqq]] [c, s e^{-i phi}]^T
                        // = c^2 app + 2 c s r + s^2 aqq = app + tneg * r (Wait: 2cs r = 2 c^2 tneg r; s^2(aqq - app) = c^2 tneg^2 (2d) = c^2 tneg (2d tneg) = c^2 tneg (r tneg^2 - r)...)
                        // Simply: app_new = c^2 app + 2 c s r + s^2 aqq, aqq_new = s^2 app - 2 c s r + c^2 aqq!
                        // Off-diagonal rows/cols k != p, q:
                        // Since we replace A -> V^* A V, col transform first (A V), then row transform V^* (...).
                        // Col update for k != p, q:
                        // a_{kp}' = c a_{kp} + s e^{-i phi} a_{kq}
                        // a_{kq}' = -s e^{i phi} a_{kp} + c a_{kq}
                        // And since A' is Hermitian, a_{pk}' = conj(a_{kp}'), a_{qk}' = conj(a_{kq}')!
                        double app = ar[p, p], aqq = ar[q, q];
                        for (int k = 0; k < n; k++)
                        {
                            if (k == p || k == q) continue;
                            double rkp = ar[k, p], ikp = ai[k, p];
                            double rkq = ar[k, q], ikq = ai[k, q];
                            // e^{-i phi} * a_{kq} = (ur - i ui) * (rkq + i ikq)
                            double em_r = ur * rkq + ui * ikq;
                            double em_i = ur * ikq - ui * rkq;
                            // e^{+i phi} * a_{kp} = (ur + i ui) * (rkp + i ikp)
                            double ep_r = ur * rkp - ui * ikp;
                            double ep_i = ur * ikp + ui * rkp;

                            double nrp = c * rkp + s * em_r;
                            double nip = c * ikp + s * em_i;
                            double nrq = -s * ep_r + c * rkq;
                            double niq = -s * ep_i + c * ikq;

                            ar[k, p] = nrp; ai[k, p] = nip;
                            ar[p, k] = nrp; ai[p, k] = -nip;
                            ar[k, q] = nrq; ai[k, q] = niq;
                            ar[q, k] = nrq; ai[q, k] = -niq;
                        }
                        ar[p, p] = c * c * app + 2.0 * c * s * mag + s * s * aqq;
                        ar[q, q] = s * s * app - 2.0 * c * s * mag + c * c * aqq;
                        ar[p, q] = 0.0; ai[p, q] = 0.0;
                        ar[q, p] = 0.0; ai[q, p] = 0.0;
                    }
                }
            }

            double[] evals = new double[n];
            for (int i = 0; i < n; i++) evals[i] = ar[i, i];
            Array.Sort(evals);
            Array.Reverse(evals);
            return evals;
        }

        private static double[] ComputeSingularValues(Complex[,] M)
        {
            int rows = M.GetLength(0), cols = M.GetLength(1);
            // Form smaller of M M^* (rows x rows) or M^* M (cols x cols)
            Complex[,] G;
            if (rows <= cols)
            {
                G = new Complex[rows, rows];
                for (int i = 0; i < rows; i++)
                {
                    for (int j = i; j < rows; j++)
                    {
                        double re = 0.0, im = 0.0;
                        for (int k = 0; k < cols; k++)
                        {
                            Complex a = M[i, k];
                            Complex b = M[j, k];
                            re += a.Real * b.Real + a.Imaginary * b.Imaginary;
                            im += a.Imaginary * b.Real - a.Real * b.Imaginary;
                        }
                        G[i, j] = new Complex(re, im);
                        if (j != i) G[j, i] = new Complex(re, -im);
                    }
                }
            }
            else
            {
                G = new Complex[cols, cols];
                for (int i = 0; i < cols; i++)
                {
                    for (int j = i; j < cols; j++)
                    {
                        double re = 0.0, im = 0.0;
                        for (int k = 0; k < rows; k++)
                        {
                            Complex a = M[k, i];
                            Complex b = M[k, j];
                            re += a.Real * b.Real + a.Imaginary * b.Imaginary;
                            im += b.Imaginary * a.Real - a.Imaginary * b.Real;
                        }
                        G[i, j] = new Complex(re, im);
                        if (j != i) G[j, i] = new Complex(re, -im);
                    }
                }
            }
            double[] evals = HermitianJacobiEigs(G);
            double[] sv = new double[evals.Length];
            for (int i = 0; i < evals.Length; i++)
                sv[i] = Math.Sqrt(Math.Max(0.0, evals[i]));
            return sv;
        }

        private static double[] ComputeRealMatrixSingularValues(double[,] M)
        {
            int rows = M.GetLength(0), cols = M.GetLength(1);
            Complex[,] Mc = new Complex[rows, cols];
            for (int i = 0; i < rows; i++)
                for (int j = 0; j < cols; j++)
                    Mc[i, j] = new Complex(M[i, j], 0.0);
            return ComputeSingularValues(Mc);
        }

        private static int SchmidtRank(double[] sv, double relFrobTol)
        {
            double totSq = 0.0;
            for (int i = 0; i < sv.Length; i++) totSq += sv[i] * sv[i];
            if (totSq <= 0.0) return 0;
            double thresh = relFrobTol * relFrobTol * totSq;
            double tailSq = 0.0;
            int rank = sv.Length;
            for (int i = sv.Length - 1; i >= 0; i--)
            {
                tailSq += sv[i] * sv[i];
                if (tailSq < thresh) rank = i;
                else break;
            }
            return rank;
        }

        // -------------------------------------------------------------------------
        // Gaussian lattice enumeration & exact Witt/Poisson evaluators
        // -------------------------------------------------------------------------

        private static void EnumEllipsoid(double[,] A, double[] center, double r2, Action<long[], double> visit)
        {
            int n = center.Length;
            double[,] L = Cholesky(A);
            long[] z = new long[n];
            double[] diff = new double[n];
            Action<int, double> dfs = null;
            dfs = (idx, rem) =>
            {
                double shift = 0.0;
                for (int j = idx + 1; j < n; j++) shift += L[j, idx] * diff[j];
                double rii = L[idx, idx];
                double mid = center[idx] - shift / rii;
                double rad = Math.Sqrt(Math.Max(0.0, rem)) / rii;
                long lo = (long)Math.Ceiling(mid - rad - 1e-12);
                long hi = (long)Math.Floor(mid + rad + 1e-12);
                for (long v = lo; v <= hi; v++)
                {
                    z[idx] = v;
                    diff[idx] = v - center[idx];
                    double t = rii * diff[idx] + shift;
                    double nrem = rem - t * t;
                    if (nrem < -1e-11) continue;
                    if (nrem < 0.0) nrem = 0.0;
                    if (idx == 0)
                        visit(z, r2 - nrem);
                    else
                        dfs(idx - 1, nrem);
                }
            };
            dfs(n - 1, r2);
        }

        private static void BuildDenseSmoothHyperbolic(long m, int seed, out long[,] H, out long[,] Umix, out long[,] Uiso, out long[,] Hbase)
        {
            Random rng = new Random(seed);
            int s = 4, r = 2;
            Hbase = new long[s, s];
            long[,] B = new long[,] { { 1, 2 }, { 1, 3 } }; // det = 1
            long[,] H22 = new long[,] { { 2 * (1 + rng.Next(4)), 1 + rng.Next(5) }, { 0, 2 * (1 + rng.Next(4)) } };
            H22[1, 0] = H22[0, 1];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                {
                    Hbase[i, r + j] = B[i, j];
                    Hbase[r + j, i] = B[i, j];
                    Hbase[r + i, r + j] = H22[i, j];
                }
            Umix = new long[s, s];
            Uiso = new long[s, s];
            for (int i = 0; i < s; i++) { Umix[i, i] = 1; Uiso[i, i] = 1; }
            for (int step = 0; step < 6; step++)
            {
                int i = rng.Next(s), j = rng.Next(s);
                if (i == j) continue;
                long c = rng.Next(2) == 0 ? 1 : -1;
                for (int col = 0; col < s; col++) Umix[i, col] += c * Umix[j, col];
                for (int row = 0; row < s; row++) Uiso[row, j] -= c * Uiso[row, i];
            }
            H = MatMulL(TransposeL(Umix), MatMulL(Hbase, Umix));
        }

        private static Complex EvalDirect(double[,] A, double[] a, long[,] H, long m, double[] L, double r2, out double zPlus, out long pts)
        {
            int s = a.Length;
            double re = 0.0, im = 0.0, zp = 0.0;
            long count = 0;
            double inv2m = 1.0 / (2.0 * m);
            EnumEllipsoid(A, a, r2, (z, q) =>
            {
                count++;
                double w = Math.Exp(-Math.PI * q);
                zp += w;
                long qh = QuadL(H, z);
                double ph = Mod(qh, 2 * m) * inv2m;
                for (int i = 0; i < s; i++) ph += L[i] * z[i];
                double ang = TwoPi * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang);
                im += w * Math.Sin(ang);
            });
            zPlus = zp;
            pts = count;
            return new Complex(re, im);
        }

        // Exact Z_+ = sum_{z in Z^s} exp(-pi (z-a)^T A (z-a)) via Poisson summation (for wide A) or direct
        private static double EvalZPlusPoisson(double[,] A, double[] a, double r2Dual)
        {
            int s = a.Length;
            double[,] Ainv = InvertGeneral(A);
            double pref = 1.0 / Math.Sqrt(DetPd(A));
            double sum = 0.0;
            double[] zeroC = new double[s];
            EnumEllipsoid(Ainv, zeroC, r2Dual, (k, qk) =>
            {
                double dot = 0.0;
                for (int i = 0; i < s; i++) dot += k[i] * a[i];
                sum += Math.Exp(-Math.PI * qk) * Math.Cos(TwoPi * (dot - Math.Floor(dot)));
            });
            return pref * sum;
        }

        // Exact O(1)-Gauss-sum wide Poisson evaluation of S when H = U_mix^T [[0, B],[B^T, H22]] U_mix, det(B)=1:
        // Under z = U_iso * [u; y], split u = c_u + m u', y = c_y + m y' in R^4.
        // Poisson summation over [u'; y'] in Z^4 gives dual [k_u; k_y] with matrix (m^2 At)^{-1},
        // and the finite sum over c_u mod m forces B c_y == -k_u mod m (uniquely fixing c_y in O(1)!),
        // collapsing the m^4 finite Gauss sum to m^2 * phase(c_y) in O(1) ops!
        private static Complex EvalWideHyperbolicDual(
            double[,] A, double[] a, long[,] Uiso, long[,] Hbase, long m, double[] L, double r2Dual)
        {
            int s = 4, r = 2;
            double[,] Ud = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Ud[i, j] = Uiso[i, j];
            double[,] Uinv = InvertGeneral(Ud);
            double[,] At = MatMulD(TransposeD(Ud), MatMulD(A, Ud));
            double[] at = new double[s];
            double[] Lt = new double[s];
            for (int i = 0; i < s; i++)
            {
                double sa = 0.0, sl = 0.0;
                for (int j = 0; j < s; j++)
                {
                    sa += Uinv[i, j] * a[j];
                    sl += Ud[j, i] * L[j];
                }
                at[i] = sa;
                Lt[i] = sl;
            }
            // Also include integer part? No, Lt = U^T L. Split L = L_mod_m + delta: actually keep exact continuous Lt!
            // In Poisson on [u'; y']: z' = [c_u; c_y] + m * v, where v in Z^4.
            // Phase = (1/m) c_u^T B c_y + (1/(2m)) c_y^T H22 c_y + Lt^T c + (m Lt)^T v  (since B, H22 even diag kill m-terms!)
            //Wait: check cross terms with m*v:
            // (c_u + m v1)^T B (c_y + m v2) / m = c_u^T B c_y / m + v1^T B c_y + c_u^T B v2 + m v1^T B v2 == c_u^T B c_y / m (mod 1)!!
            // (c_y + m v2)^T H22 (c_y + m v2) / (2m) = c_y^T H22 c_y / (2m) + c_y^T H22 v2 + (m/2) v2^T H22 v2 == c_y^T H22 c_y / (2m) (mod 1)!!
            // So v-phase is purely (m Lt)^T v!
            // Poisson sum over v in Z^4 of exp(-pi m^2 (v - (at - c)/m)^T At (v - (at - c)/m)) e((m Lt)^T v)
            // = m^{-s} det(At)^{-1/2} sum_{k in Z^4} exp(-pi (k - m Lt)^T (m^2 At)^{-1} (k - m Lt))
            //      * e( -(k - m Lt)^T (at - c) / m )
            // = m^{-s} det(At)^{-1/2} sum_k exp(...) e( -(k - m Lt)^T at / m - Lt^T c ) * e( k^T c / m )!
            // Multiply by coset phase e(c_u^T B c_y / m + c_y^T H22 c_y / (2m) + Lt^T c):
            // Note Lt^T c CANCELS IDENTICALLY!
            // Remaining c-sum is sum_{c_u, c_y mod m} e( (c_u^T (B c_y + k_u)) / m ) * e( c_y^T H22 c_y / (2m) + k_y^T c_y / m )
            // = m^r * e( cy0^T H22 cy0 / (2m) + k_y^T cy0 / m ), where B cy0 == -k_u (mod m)!
            double[,] m2AtInv = InvertGeneral(At);
            double invM2 = 1.0 / ((double)m * m);
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) m2AtInv[i, j] *= invM2;

            // B is [[1, 2], [1, 3]], so B^{-1} = [[3, -2], [-1, 1]] identically over Z!
            long[,] Binv = new long[,] { { 3, -2 }, { -1, 1 } };
            long[,] H22 = new long[,] { { Hbase[2, 2], Hbase[2, 3] }, { Hbase[3, 2], Hbase[3, 3] } };

            double[] eta = new double[s];
            for (int i = 0; i < s; i++) eta[i] = m * Lt[i];

            double pref = Math.Pow((double)m, -r) / Math.Sqrt(DetPd(At)); // m^{-s} * m^r = m^{-r} since s = 2r
            double re = 0.0, im = 0.0;
            EnumEllipsoid(m2AtInv, eta, r2Dual, (k, qk) =>
            {
                double w = Math.Exp(-Math.PI * qk);
                long ku0 = k[0], ku1 = k[1], ky0 = k[2], ky1 = k[3];
                long cy0 = Mod(-(Binv[0, 0] * ku0 + Binv[0, 1] * ku1), m);
                long cy1 = Mod(-(Binv[1, 0] * ku0 + Binv[1, 1] * ku1), m);
                long qh22 = cy0 * H22[0, 0] * cy0 + 2 * cy0 * H22[0, 1] * cy1 + cy1 * H22[1, 1] * cy1;
                double ph = (double)Mod(qh22, 2 * m) / (2.0 * m);
                ph += (double)(ky0 * cy0 + ky1 * cy1) / m;
                for (int i = 0; i < s; i++) ph -= ((k[i] - eta[i]) * at[i]) / m;
                double ang = TwoPi * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang);
                im += w * Math.Sin(ang);
            });
            return new Complex(pref * re, pref * im);
        }

        // Exact coset-resolved Witt evaluation for s=4, returning sum and per-coset contributions
        private static Complex EvalCrtWittCosets(
            double[,] A, double[] a, long[,] H, long m, double[] L, long[,] Uiso, double r2,
            out Complex[] cosetVals)
        {
            int s = 4, r = 2;
            double[,] Ud = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Ud[i, j] = Uiso[i, j];
            double[,] Uinv = InvertGeneral(Ud);
            double[,] At = MatMulD(TransposeD(Ud), MatMulD(A, Ud));
            long[,] Ht = MatMulL(TransposeL(Uiso), MatMulL(H, Uiso));
            double[] at = new double[s];
            double[] Lt = new double[s];
            for (int i = 0; i < s; i++)
            {
                double sa = 0.0, sl = 0.0;
                for (int j = 0; j < s; j++)
                {
                    sa += Uinv[i, j] * a[j];
                    sl += Ud[j, i] * L[j];
                }
                at[i] = sa;
                Lt[i] = sl;
            }
            double[,] A11 = new double[r, r], A12 = new double[r, r], A22 = new double[r, r];
            long[,] H12 = new long[r, r], H22 = new long[r, r];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                {
                    A11[i, j] = At[i, j]; A12[i, j] = At[i, r + j]; A22[i, j] = At[r + i, r + j];
                    H12[i, j] = Ht[i, r + j]; H22[i, j] = Ht[r + i, r + j];
                }
            double[,] A11Inv = InvertGeneral(A11);
            double pref = 1.0 / Math.Sqrt(DetPd(A11));
            double[,] M = MatMulD(A11Inv, A12);
            double[,] S = new double[r, r];
            double[,] A12TM = MatMulD(TransposeD(A12), M);
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++) S[i, j] = (A22[i, j] - A12TM[i, j]) * m * m;

            double[] a1 = new double[] { at[0], at[1] };
            double[] a2 = new double[] { at[2], at[3] };
            double[] L1 = new double[] { Lt[0], Lt[1] };
            double[] L2 = new double[] { Lt[2], Lt[3] };

            cosetVals = new Complex[m * m];
            double totRe = 0.0, totIm = 0.0;
            for (long c0 = 0; c0 < m; c0++)
            {
                for (long c1 = 0; c1 < m; c1++)
                {
                    long[] cy = new long[] { c0, c1 };
                    double[] eta = new double[r];
                    for (int i = 0; i < r; i++)
                        eta[i] = L1[i] + (double)(H12[i, 0] * c0 + H12[i, 1] * c1) / m;
                    double constPh = (double)Mod(QuadL(H22, cy), 2 * m) / (2.0 * m) + L2[0] * c0 + L2[1] * c1;
                    double[] vCenter = new double[] { (a2[0] - c0) / m, (a2[1] - c1) / m };
                    double[] cyMinusA2 = new double[] { c0 - a2[0], c1 - a2[1] };

                    double cRe = 0.0, cIm = 0.0;
                    EnumEllipsoid(A11Inv, eta, r2, (k, qk) =>
                    {
                        double wk = Math.Exp(-Math.PI * qk);
                        double k0 = k[0] - eta[0], k1 = k[1] - eta[1];
                        double ph0 = constPh
                            - k0 * (a1[0] - (M[0, 0] * cyMinusA2[0] + M[0, 1] * cyMinusA2[1]))
                            - k1 * (a1[1] - (M[1, 0] * cyMinusA2[0] + M[1, 1] * cyMinusA2[1]));
                        double Lv0 = m * (L2[0] + (k0 * M[0, 0] + k1 * M[1, 0]));
                        double Lv1 = m * (L2[1] + (k0 * M[0, 1] + k1 * M[1, 1]));
                        double remV = r2 - qk;
                        if (remV < 0.0) return;
                        double vRe = 0.0, vIm = 0.0;
                        EnumEllipsoid(S, vCenter, remV, (v, qv) =>
                        {
                            double wv = Math.Exp(-Math.PI * qv);
                            double ph = ph0 + Lv0 * v[0] + Lv1 * v[1];
                            double ang = TwoPi * (ph - Math.Floor(ph));
                            vRe += wv * Math.Cos(ang);
                            vIm += wv * Math.Sin(ang);
                        });
                        cRe += pref * wk * vRe;
                        cIm += pref * wk * vIm;
                    });
                    cosetVals[c0 * m + c1] = new Complex(cRe, cIm);
                    totRe += cRe;
                    totIm += cIm;
                }
            }
            return new Complex(totRe, totIm);
        }

        // Exact i.i.d. sampler for p(z) = exp(-pi (z-a)^T A (z-a)) / Z_+ via 1D-product envelope rejection
        private sealed class GaussianEnvelopeSampler
        {
            private readonly double[,] _A;
            private readonly double[] _a;
            private readonly double _lamMin;
            private readonly long[][] _vals;
            private readonly double[][] _cdfs;
            private readonly double[] _zScratch;

            public GaussianEnvelopeSampler(double[,] A, double[] a, double cutR2)
            {
                int s = a.Length;
                _A = A;
                _a = a;
                _zScratch = new double[s];
                Complex[,] Ac = new Complex[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Ac[i, j] = new Complex(A[i, j], 0.0);
                double[] evals = HermitianJacobiEigs(Ac);
                _lamMin = evals[s - 1] * 0.999; // strictly <= smallest eigenvalue so (A - lamMin I) >= 0

                _vals = new long[s][];
                _cdfs = new double[s][];
                double rad = Math.Sqrt(cutR2 / _lamMin) + 2.0;
                for (int i = 0; i < s; i++)
                {
                    long lo = (long)Math.Floor(a[i] - rad);
                    long hi = (long)Math.Ceiling(a[i] + rad);
                    int len = (int)(hi - lo + 1);
                    _vals[i] = new long[len];
                    _cdfs[i] = new double[len];
                    double sum = 0.0;
                    for (int k = 0; k < len; k++)
                    {
                        long v = lo + k;
                        _vals[i][k] = v;
                        double d = v - a[i];
                        sum += Math.Exp(-Math.PI * _lamMin * d * d);
                        _cdfs[i][k] = sum;
                    }
                    for (int k = 0; k < len; k++) _cdfs[i][k] /= sum;
                    _cdfs[i][len - 1] = 1.0;
                }
            }

            private static long Sample1D(long[] vals, double[] cdf, double u)
            {
                int lo = 0, hi = cdf.Length - 1;
                while (lo < hi)
                {
                    int mid = (lo + hi) >> 1;
                    if (cdf[mid] < u) lo = mid + 1;
                    else hi = mid;
                }
                return vals[lo];
            }

            public void NextSample(Random rng, long[] zOut)
            {
                int s = _a.Length;
                while (true)
                {
                    double norm2 = 0.0;
                    for (int i = 0; i < s; i++)
                    {
                        long zi = Sample1D(_vals[i], _cdfs[i], rng.NextDouble());
                        zOut[i] = zi;
                        double d = zi - _a[i];
                        _zScratch[i] = d;
                        norm2 += d * d;
                    }
                    double qA = QuadD(_A, _zScratch);
                    double diff = qA - _lamMin * norm2;
                    if (diff <= 0.0 || rng.NextDouble() <= Math.Exp(-Math.PI * diff))
                        return;
                }
            }
        }

        // -------------------------------------------------------------------------
        // Minimal Tate Series Matrix Builder (ported cleanly from Exp5)
        // -------------------------------------------------------------------------

        private sealed class SeriesRing
        {
            public readonly long P;
            public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long ModP(long x) { long r = x % P; return r < 0 ? r + P : r; }
            public long InvS(long a) { return InvMod(a, P); }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = ModP(c); return r; }
            public long[] Linear(long c0, long c1) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); return r; }
            public long[] Quad(long c0, long c1, long c2) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); if (K > 2) r[2] = ModP(c2); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = ModP(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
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
            public long[] Inv(long[] a)
            {
                Assert(a[0] != 0, "Series not invertible mod " + P);
                long inv0 = InvS(a[0]);
                long[] g = new long[K];
                g[0] = inv0;
                for (int n = 1; n < K; n++)
                {
                    long acc = 0;
                    for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P;
                    g[n] = ModP(-inv0 * acc);
                }
                return g;
            }
            public long[] Compose(long[] f, long[] g)
            {
                long[] res = Const(f[0]);
                long[] gPow = Const(1);
                for (int i = 1; i < K; i++)
                {
                    gPow = Mul(gPow, g);
                    if (f[i] != 0)
                        for (int j = i; j < K; j++) res[j] = (res[j] + f[i] * gPow[j]) % P;
                }
                return res;
            }
            public long[] Revert(long[] t)
            {
                long inv1 = InvS(t[1]);
                long[] s = new long[K];
                s[1] = inv1;
                for (int d = 2; d < K; d++)
                {
                    long[] comp = Compose(t, s);
                    if (comp[d] != 0) s[d] = ModP(s[d] - comp[d] * inv1);
                }
                return s;
            }
            public long EvalAt(long[] poly, long x)
            {
                long xm = ModP(x);
                long acc = 0;
                for (int i = K - 1; i >= 0; i--) acc = (acc * xm + ModP(poly[i])) % P;
                return acc;
            }
        }

        private static void BuildTateCurveSeries(SeriesRing R, out long[] A4, out long[] A6)
        {
            int K = R.K;
            long[] s3 = R.Zero();
            A6 = R.Zero();
            for (int m = 1; m < K; m++)
            {
                long sig3 = 0, coeff = 0;
                for (int d = 1; d <= m; d++)
                {
                    if (m % d == 0)
                    {
                        long d3 = (long)d * d * d;
                        long d5 = d3 * d * d;
                        sig3 += d3;
                        coeff += (5 * d3 + 7 * d5) / 12;
                    }
                }
                s3[m] = R.ModP(sig3);
                A6[m] = R.ModP(-coeff);
            }
            A4 = R.Scale(s3, -5);
        }

        private static void Solve5EqSystem(SeriesRing R, long[] a1, long[] a2, long[] a3, long[] a4, long[] a6,
            long[] A4, long[] A6, out long[] gamma, out long[] r, out long[] t)
        {
            gamma = R.Const(1);
            long[] w = R.Zero();
            r = R.Zero();
            long[] z = R.Zero();
            t = R.Zero();
            for (int d = 1; d < R.K; d++)
            {
                long[] f1 = R.Sub(R.Add(a1, R.Scale(w, 2)), gamma);
                long[] f2 = R.Sub(R.Add(R.Sub(a2, R.Mul(a1, w)), R.Scale(r, 3)), R.Mul(w, w));
                long[] f3 = R.Add(R.Add(a3, R.Mul(a1, r)), R.Scale(z, 2));
                long[] gam2 = R.Mul(gamma, gamma), gam4 = R.Mul(gam2, gam2), gam6 = R.Mul(gam4, gam2);
                long[] f4 = R.Sub(R.Sub(R.Sub(R.Sub(R.Add(a4, R.Scale(R.Mul(a2, r), 2)), R.Zero()),
                    R.Mul(w, a3)), R.Mul(a1, R.Add(z, R.Mul(r, w)))), R.Add(R.Scale(R.Mul(w, z), 2), R.Mul(gam4, R.Compose(A4, t))));
                f4 = R.Add(f4, R.Scale(R.Mul(r, r), 3));
                long[] r2 = R.Mul(r, r);
                long[] f5 = R.Sub(R.Sub(R.Sub(R.Add(R.Add(a6, R.Mul(a4, r)), R.Add(R.Mul(a2, r2), R.Mul(r2, r))),
                    R.Mul(a3, z)), R.Add(R.Mul(a1, R.Mul(r, z)), R.Mul(z, z))), R.Mul(gam6, R.Compose(A6, t)));

                long dt = R.ModP(-f5[d]);
                long dz = R.ModP(f4[d] + 5 * dt);
                long dr = R.ModP(-f3[d] - 2 * dz);
                long dw = R.ModP(f2[d] + 3 * dr);
                long dg = R.ModP(f1[d] + 2 * dw);
                t[d] = R.ModP(t[d] + dt); z[d] = R.ModP(z[d] + dz); r[d] = R.ModP(r[d] + dr);
                w[d] = R.ModP(w[d] + dw); gamma[d] = R.ModP(gamma[d] + dg);
            }
        }

        private static long[] EvalTateX(SeriesRing R, long[] U)
        {
            int K = R.K;
            long[] Uinv = R.Inv(U);
            long[] inv1mU = R.Inv(R.Sub(R.Const(1), U));
            long[] res = R.Mul(U, R.Mul(inv1mU, inv1mU));
            long[][] Upow = new long[K][], UinvPow = new long[K][];
            Upow[0] = R.Const(1); UinvPow[0] = R.Const(1);
            for (int d = 1; d < K; d++) { Upow[d] = R.Mul(Upow[d - 1], U); UinvPow[d] = R.Mul(UinvPow[d - 1], Uinv); }
            for (int m = 1; m < K; m++)
            {
                long[] term = R.Zero();
                for (int d = 1; d <= m; d++)
                    if (m % d == 0)
                        term = R.Add(term, R.Scale(R.Sub(R.Add(Upow[d], UinvPow[d]), R.Const(2)), d));
                for (int j = 0; m + j < K; j++) res[m + j] = R.ModP(res[m + j] + term[j]);
            }
            return res;
        }

        private static long[] SolveUSeries(SeriesRing R, long u0, long[] Xt)
        {
            long oneMinus = R.ModP(1 - u0);
            long invDeriv = R.InvS(R.ModP(R.ModP(1 + u0) * R.InvS(R.ModP(oneMinus * oneMinus * oneMinus))));
            long[] U = R.Const(u0);
            for (int d = 1; d < R.K; d++)
            {
                long[] curX = EvalTateX(R, U);
                long err = R.ModP(curX[d] - Xt[d]);
                if (err != 0) U[d] = R.ModP(U[d] - err * invDeriv);
            }
            return U;
        }

        private static long[] EvalThetaSeries(SeriesRing Rell, long[] Uell)
        {
            int K = Rell.K;
            long[] Uinv = Rell.Inv(Uell);
            long[] theta = Rell.Sub(Rell.Const(1), Uell);
            for (int n = 1; n < K; n++)
            {
                long[] tnU = Rell.Zero(), tnUinv = Rell.Zero(), tn = Rell.Zero();
                tn[n] = 1;
                for (int j = 0; n + j < K; j++) { tnU[n + j] = Uell[j]; tnUinv[n + j] = Uinv[j]; }
                long[] den1 = Rell.Sub(Rell.Const(1), tn);
                long[] factor = Rell.Mul(Rell.Mul(Rell.Sub(Rell.Const(1), tnU), Rell.Sub(Rell.Const(1), tnUinv)),
                    Rell.Inv(Rell.Mul(den1, den1)));
                theta = Rell.Mul(theta, factor);
            }
            return theta;
        }

        private static long[,] BuildRealTateMacroMatrix(long p, long ell, int s, int K, out long[] uChoices, out long lamUsed)
        {
            // Points on y^2 = x^3 + 7 mod p = 43
            List<long> xs = new List<long>();
            for (long x = 1; x < p && xs.Count < s; x++)
            {
                long rhs = (x * x % p * x + 7) % p;
                if (PowMod(rhs, (p - 1) / 2, p) == 1) xs.Add(x);
            }
            Assert(xs.Count == s, "Need s affine curve points");

            SeriesRing Rp = new SeriesRing(p, K);
            long[] A4, A6;
            BuildTateCurveSeries(Rp, out A4, out A6);
            long[] a1S = Rp.Linear(1, -1), zeroS = Rp.Zero(), a6S = Rp.Quad(0, 1, 6);
            long[] gamS, rS, tS;
            Solve5EqSystem(Rp, a1S, zeroS, zeroS, zeroS, a6S, A4, A6, out gamS, out rS, out tS);
            long[] St = Rp.Revert(tS);
            long[] gammaT = Rp.Compose(gamS, St), rT = Rp.Compose(rS, St);
            long[] invGammaT2 = Rp.Inv(Rp.Mul(gammaT, gammaT));

            uChoices = new long[s];
            long[][] Ulist = new long[s][];
            Random rng = new Random((int)(p * 97 + ell));
            HashSet<long> usedU = new HashSet<long>();
            for (int j = 0; j < s; j++)
            {
                while (true)
                {
                    long cand = rng.Next(2, (int)p - 1);
                    if (cand == p - 1 || cand % ell <= 1) continue;
                    long invC = InvMod(cand, p);
                    if (usedU.Contains(cand) || usedU.Contains(invC)) continue;
                    bool bad = false;
                    foreach (long prev in usedU) if ((cand * prev) % ell == 1) { bad = true; break; }
                    if (bad) continue;
                    uChoices[j] = cand;
                    usedU.Add(cand);
                    break;
                }
                long u = uChoices[j];
                long oneM = Rp.ModP(1 - u);
                long x0 = Rp.ModP(u * Rp.InvS(oneM * oneM % p));
                long[] xjS = Rp.Linear(x0, xs[j] - x0);
                long[] XjT = Rp.Mul(Rp.Sub(Rp.Compose(xjS, St), rT), invGammaT2);
                Ulist[j] = SolveUSeries(Rp, u, XjT);
            }

            SeriesRing Rell = new SeriesRing(ell, K);
            long[][] Uell = new long[s][];
            for (int j = 0; j < s; j++)
            {
                Uell[j] = new long[K];
                for (int k = 0; k < K; k++) Uell[j][k] = Mod(Ulist[j][k], ell);
            }

            // Build discrete log table mod ell
            long prim = 2;
            while (prim < ell)
            {
                bool ok = true;
                for (long f = 2; f < ell - 1; f++)
                    if ((ell - 1) % f == 0 && PowMod(prim, (ell - 1) / f, ell) == 1) { ok = false; break; }
                if (ok) break;
                prim++;
            }
            int[] dlog = new int[ell];
            for (int i = 0; i < ell; i++) dlog[i] = -1;
            long cur = 1;
            for (int e = 0; e < ell - 1; e++) { dlog[cur] = e; cur = (cur * prim) % ell; }

            long modM = ell - 1;
            for (int e = 1; e < ell - 1; e++)
            {
                long lam = PowMod(prim, e, ell);
                long[] alpha = new long[s];
                long[,] betaMat = new long[s, s];
                bool good = true;
                for (int j = 0; j < s; j++)
                {
                    long tv = Rell.EvalAt(EvalThetaSeries(Rell, Uell[j]), lam);
                    if (tv <= 0) { good = false; break; }
                    alpha[j] = dlog[tv];
                }
                if (!good) continue;
                for (int i = 0; i < s && good; i++)
                    for (int j = i + 1; j < s; j++)
                    {
                        long tv = Rell.EvalAt(EvalThetaSeries(Rell, Rell.Mul(Uell[i], Uell[j])), lam);
                        if (tv <= 0) { good = false; break; }
                        betaMat[i, j] = dlog[tv];
                    }
                if (!good) continue;
                long[,] H = new long[s, s];
                for (int i = 0; i < s; i++)
                {
                    H[i, i] = Mod(2 * alpha[i], modM);
                    for (int j = i + 1; j < s; j++)
                    {
                        long off = Mod(betaMat[i, j] - alpha[i] - alpha[j], modM);
                        H[i, j] = off; H[j, i] = off;
                    }
                }
                lamUsed = lam;
                return H;
            }
            throw new Exception("No valid lam node found for ell=" + ell);
        }

        private static int RankModFq(long[,] M, long q)
        {
            int rows = M.GetLength(0), cols = M.GetLength(1);
            long[,] A = new long[rows, cols];
            for (int i = 0; i < rows; i++)
                for (int j = 0; j < cols; j++) A[i, j] = Mod(M[i, j], q);
            int rk = 0;
            for (int c = 0; c < cols && rk < rows; c++)
            {
                int piv = -1;
                for (int r = rk; r < rows; r++) if (A[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rk)
                    for (int j = c; j < cols; j++) { long t = A[rk, j]; A[rk, j] = A[piv, j]; A[piv, j] = t; }
                long inv = InvMod(A[rk, c], q);
                for (int r = rk + 1; r < rows; r++)
                {
                    long f = (A[r, c] * inv) % q;
                    if (f == 0) continue;
                    for (int j = c; j < cols; j++) A[r, j] = Mod(A[r, j] - f * A[rk, j], q);
                }
                rk++;
            }
            return rk;
        }

        // Lift F_q congruence diagonalization of H (mod q) into SL_4(Z) with q-coset size reduction
        private static long[,] DiagonalizeModQInSL4Z(long[,] Hmod, long q)
        {
            int s = 4;
            long[,] Hc = new long[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Hc[i, j] = Mod(Hmod[i, j], q);

            long[,] U = new long[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1;

            Action<int, int, long> applyShear = (targetCol, srcCol, mult) =>
            {
                if (mult == 0) return;
                for (int row = 0; row < s; row++) U[row, targetCol] += mult * U[row, srcCol];
                for (int row = 0; row < s; row++) Hc[row, targetCol] = Mod(Hc[row, targetCol] + mult * Hc[row, srcCol], q);
                for (int col = 0; col < s; col++) Hc[targetCol, col] = Mod(Hc[targetCol, col] + mult * Hc[srcCol, col], q);
            };
            Action<int, int> signedSwap = (c1, c2) =>
            {
                if (c1 == c2) return;
                // (col c1, col c2) <- (col c2, -col c1) has det = +1!
                for (int row = 0; row < s; row++)
                {
                    long t = U[row, c1]; U[row, c1] = U[row, c2]; U[row, c2] = -t;
                }
                for (int row = 0; row < s; row++)
                {
                    long t = Hc[row, c1]; Hc[row, c1] = Hc[row, c2]; Hc[row, c2] = Mod(-t, q);
                }
                for (int col = 0; col < s; col++)
                {
                    long t = Hc[c1, col]; Hc[c1, col] = Hc[c2, col]; Hc[c2, col] = Mod(-t, q);
                }
            };

            for (int k = 0; k < s - 1; k++)
            {
                int piv = -1;
                for (int i = k; i < s; i++) if (Hc[i, i] != 0) { piv = i; break; }
                if (piv < 0)
                {
                    int pi = -1, pj = -1;
                    for (int i = k; i < s && pi < 0; i++)
                        for (int j = i + 1; j < s; j++)
                            if (Hc[i, j] != 0) { pi = i; pj = j; break; }
                    if (pi >= 0) { applyShear(pi, pj, 1); piv = pi; }
                }
                if (piv < 0) continue;
                signedSwap(k, piv);
                long invD = InvMod(Hc[k, k], q);
                for (int j = k + 1; j < s; j++)
                {
                    long c = CenteredMod(-Hc[k, j] * invD, q);
                    applyShear(j, k, c);
                }
            }

            // Greedy q-coset size reduction inside Gamma(q) = ker(SL_4(Z) -> SL_4(Z/qZ)):
            // U[:, j] -= q * t * U[:, i] keeps det(U) == 1 AND U^T H U == diag (mod q)!
            bool improved = true;
            for (int pass = 0; pass < 30 && improved; pass++)
            {
                improved = false;
                for (int j = 0; j < s; j++)
                {
                    for (int i = 0; i < s; i++)
                    {
                        if (i == j) continue;
                        long num = 0, den = 0;
                        for (int r = 0; r < s; r++) { num += U[r, j] * U[r, i]; den += U[r, i] * U[r, i]; }
                        if (den == 0) continue;
                        long t = (long)Math.Round((double)num / (q * den));
                        if (t != 0)
                        {
                            long oldN = 0, newN = 0;
                            for (int r = 0; r < s; r++)
                            {
                                long nv = U[r, j] - t * q * U[r, i];
                                oldN += U[r, j] * U[r, j];
                                newN += nv * nv;
                            }
                            if (newN < oldN) { applyShear(j, i, -t * q); improved = true; }
                        }
                    }
                }
            }

            // Verify det(U) == 1 and U^T H U off-diagonal == 0 mod q
            Assert(Det4L(U) == 1, "det(U) != 1");
            long[,] Hdiag = MatMulL(TransposeL(U), MatMulL(Hmod, U));
            for (int i = 0; i < s; i++)
                for (int j = i + 1; j < s; j++)
                    Assert(Mod(Hdiag[i, j], q) == 0, "Not diagonal mod q at (" + i + "," + j + ")");
            return U;
        }

        // -------------------------------------------------------------------------
        // Eisenstein & 1D shell theta helpers for Part C
        // -------------------------------------------------------------------------

        private static double[] EisensteinCosetWeights(int A, int B, double tau, int cutNorm)
        {
            double[] w = new double[B];
            int yLim = (int)Math.Ceiling(Math.Sqrt(4.0 * cutNorm / 3.0)) + 2;
            for (int y = -yLim; y <= yLim; y++)
            {
                int rem = 4 * cutNorm - 3 * y * y;
                if (rem < 0) continue;
                int s = (int)Math.Floor(Math.Sqrt(rem));
                int xLo = (-s + y) / 2 - 2;
                int xHi = (s + y) / 2 + 2;
                for (int x = xLo; x <= xHi; x++)
                {
                    long q = (long)x * x - (long)x * y + (long)y * y;
                    if (q > cutNorm) continue;
                    int r = (int)Mod((long)x + (long)A * y, B);
                    w[r] += Math.Exp(-Math.PI * tau * q);
                }
            }
            return w;
        }

        private static double[] Gauss1DCosetWeights(int B, double tau, int cutSq)
        {
            double[] w = new double[B];
            int lim = (int)Math.Ceiling(Math.Sqrt(cutSq)) + 1;
            for (int d = -lim; d <= lim; d++)
            {
                long d2 = (long)d * d;
                if (d2 > cutSq) continue;
                int r = (int)Mod(d, B);
                w[r] += Math.Exp(-Math.PI * tau * d2);
            }
            return w;
        }

        // =========================================================================
        // MAIN ENTRY POINT
        // =========================================================================

        public static int Main(string[] args)
        {
            CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
            var totalSw = Stopwatch.StartNew();

            Console.WriteLine("============================================================================");
            Console.WriteLine("EXP 9: FRONTIER ATTACKS 2A (MC SIGN), 2B (TATE MPS), & 2C (POISSON-GAUSS)");
            Console.WriteLine("============================================================================");

            // ---------------------------------------------------------------------
            // PART A: Attack 2A — Importance Sampling & Exact Sign-Problem Wall
            // ---------------------------------------------------------------------
            Console.WriteLine("\n[PART A] Attack 2A: Exact-Distribution Importance Sampling & Sign-Problem Wall (s=4, r=2)");
            Console.WriteLine("  m  | regime    | lam=c/m^p | |S|      | Z_+        | rho_sign | m^(s/2) | M_req(1%) | empir_std(1e5) | theo_std | 256+2lg(rho)");
            Console.WriteLine("  ---+-----------+-----------+----------+------------+----------+---------+-----------+----------------+----------+-------------");

            long[] modsA = new long[] { 5, 7, 13, 31 };
            double r2Direct = 11.5, r2Dual = 20.0;
            Random rngMc = new Random(20261216);

            foreach (long m in modsA)
            {
                long[,] H, Umix, Uiso, Hbase;
                BuildDenseSmoothHyperbolic(m, 300 + (int)m, out H, out Umix, out Uiso, out Hbase);
                double[] a = new double[] { 0.17, -0.23, 0.31, -0.11 };
                double[] Lgen = new double[] { 0.09, -0.14, 0.21, -0.07 };

                var regimes = new Tuple<string, double, double[]>[]
                {
                    Tuple.Create("narrow",    2.0 / m,            Lgen),
                    Tuple.Create("self-dual", 1.0 / m,            Lgen),
                    Tuple.Create("wide-1/m",  (m <= 13 ? 0.25 : 0.40) / m, Lgen),
                    Tuple.Create("wide-1/m2", 0.5 / ((double)m * m), new double[] { 0.0, 0.0, 0.0, 0.0 })
                };

                foreach (var reg in regimes)
                {
                    string rname = reg.Item1;
                    double lam = reg.Item2;
                    double[] L = reg.Item3;
                    double[,] A = new double[,]
                    {
                        { lam * 1.10, lam * 0.08, -lam * 0.04, lam * 0.03 },
                        { lam * 0.08, lam * 0.96,  lam * 0.05, -lam * 0.02 },
                        { -lam * 0.04, lam * 0.05, lam * 1.05, lam * 0.06 },
                        { lam * 0.03, -lam * 0.02, lam * 0.06, lam * 0.94 }
                    };

                    double zPlus;
                    Complex exactS;
                    if (lam >= 0.08) // direct feasible cleanly and fast (< 70,000 points)
                    {
                        long dPts;
                        exactS = EvalDirect(A, a, H, m, L, r2Direct, out zPlus, out dPts);
                        if (m <= 7 && (rname == "narrow" || rname == "self-dual"))
                        {
                            // Cross-check EvalDirect vs EvalWideHyperbolicDual!
                            Complex sDual = EvalWideHyperbolicDual(A, a, Uiso, Hbase, m, L, 35.0);
                            double zpDual = EvalZPlusPoisson(A, a, 35.0);
                            Assert(Complex.Abs(exactS - sDual) / Math.Max(1.0, Complex.Abs(exactS)) < 1e-12, "Dual vs direct S mismatch");
                            Assert(Math.Abs(zPlus - zpDual) / zPlus < 1e-12, "Dual vs direct Z+ mismatch");
                        }
                    }
                    else
                    {
                        exactS = EvalWideHyperbolicDual(A, a, Uiso, Hbase, m, L, r2Dual);
                        zPlus = EvalZPlusPoisson(A, a, r2Dual);
                    }

                    double absS = Complex.Abs(exactS);
                    double rho = zPlus / absS;
                    double mHalf = (double)m * m;
                    double mReq1pct = (rho * rho - 1.0) / 1e-4;
                    double log2M128 = 256.0 + 2.0 * (Math.Log(Math.Max(1.0, rho)) / Math.Log(2.0));

                    if (rname == "wide-1/m2")
                    {
                        double ratioToMH = rho / mHalf;
                        Assert(ratioToMH >= 0.5 && ratioToMH <= 2.0, "Wide rho_sign/m^(s/2) out of [0.5,2.0]: " + ratioToMH);
                    }

                    // Empirical Monte Carlo checks via exact i.i.d. envelope rejection sampling
                    var sampler = new GaussianEnvelopeSampler(A, a, 12.0);
                    long[] zBuf = new long[4];
                    double inv2m = 1.0 / (2.0 * m);
                    int nTrials = 20;
                    int M = 5000; // 20 * 5,000 = 100,000 draws total per row!
                    double sumErrSq = 0.0;
                    for (int tr = 0; tr < nTrials; tr++)
                    {
                        double mcRe = 0.0, mcIm = 0.0;
                        for (int k = 0; k < M; k++)
                        {
                            sampler.NextSample(rngMc, zBuf);
                            long qh = QuadL(H, zBuf);
                            double ph = Mod(qh, 2 * m) * inv2m;
                            for (int i = 0; i < 4; i++) ph += L[i] * zBuf[i];
                            double ang = TwoPi * (ph - Math.Floor(ph));
                            mcRe += Math.Cos(ang);
                            mcIm += Math.Sin(ang);
                        }
                        Complex est = new Complex(zPlus * (mcRe / M), zPlus * (mcIm / M));
                        double relErr = Complex.Abs(est - exactS) / absS;
                        sumErrSq += relErr * relErr;
                    }
                    double empStd = Math.Sqrt(sumErrSq / nTrials);
                    double theoStd = Math.Sqrt(Math.Max(0.0, rho * rho - 1.0) / M);
                    double stdRatio = empStd / Math.Max(1e-9, theoStd);
                    Assert(stdRatio >= 0.4 && stdRatio <= 2.5,
                        string.Format("MC std mismatch m={0} {1}: emp={2:E2}, theo={3:E2}", m, rname, empStd, theoStd));

                    Console.WriteLine(string.Format("  {0,2} | {1,-9} | {2,9:F5} | {3,8:F3} | {4,10:F2} | {5,8:F2} | {6,7:F0} | {7,9:E2} | {8,14:F4} | {9,8:F4} | {10,11:F1}",
                        m, rname, lam, absS, zPlus, rho, mHalf, mReq1pct, empStd, theoStd, log2M128));
                }
            }

            // Witt-Coset Importance Sampling test (m=13, s=4, lam=1/13)
            {
                long mW = 13;
                long[,] H, Umix, Uiso, Hbase;
                BuildDenseSmoothHyperbolic(mW, 313, out H, out Umix, out Uiso, out Hbase);
                double lam = 1.0 / mW;
                double[,] A = new double[,] { { lam, 0, 0, 0 }, { 0, lam, 0, 0 }, { 0, 0, lam, 0 }, { 0, 0, 0, lam } };
                double[] a = new double[] { 0.17, -0.23, 0.31, -0.11 };
                double[] L = new double[] { 0.09, -0.14, 0.21, -0.07 };
                Complex[] cVals;
                Complex sTot = EvalCrtWittCosets(A, a, H, mW, L, Uiso, 11.0, out cVals);
                double zpW; long dpW;
                Complex sRef = EvalDirect(A, a, H, mW, L, 11.5, out zpW, out dpW);
                double wittDiff = Complex.Abs(sTot - sRef) / Math.Max(1.0, Complex.Abs(sRef));
                Assert(wittDiff < 1e-10, "Witt coset sum mismatch vs Direct: " + wittDiff);
                double absS = Complex.Abs(sTot);
                double sumAbs = 0.0, sumSq = 0.0;
                for (int i = 0; i < cVals.Length; i++)
                {
                    double ab = Complex.Abs(cVals[i]);
                    sumAbs += ab;
                    sumSq += ab * ab;
                }
                double rhoWittIdeal = sumAbs / absS;
                double rhoWittUnif = Math.Sqrt(cVals.Length * sumSq) / absS;
                Console.WriteLine(string.Format("\n  [Witt-Coset Importance Sampling Check, m=13, s=4, lam=1/13]: |S|={0:F4} (diff={1:E2}), sum|W(cy)|={2:F2}, rho_witt_ideal={3:F2}, rho_witt_unif={4:F2}",
                    absS, wittDiff, sumAbs, rhoWittIdeal, rhoWittUnif));
                Assert(rhoWittIdeal > 4.0 && rhoWittUnif > 10.0, "Expected Witt sign problem >> 1");
            }
            Console.WriteLine("  [PASS] Part A: Exact MC variance identity and exponential sign wall M >= eps^-2 (m^s - 1) verified.");

            // ---------------------------------------------------------------------
            // PART B: Attack 2B — Tate MPS Schmidt SVD & Unimodular Congruence Tradeoff
            // ---------------------------------------------------------------------
            Console.WriteLine("\n[PART B] Attack 2B: Tensor-Train / MPS Schmidt SVD on Real Tate Macro Matrices (p=43, y^2=x^3+7, s=4)");
            Console.WriteLine("\n  B.1) Unweighted Mod-q Phase Tensor M_{zI, zJ} = e(zI^T H_{IJ} zJ / q) across all 6 bipartitions:");
            Console.WriteLine("  ell | q  | pair | F_q rk | chi=q^rk | sigma_1..chi (exact flat) | sv_flat_err | max_tail_(k>chi)");
            Console.WriteLine("  ----+----+------+--------+----------+---------------------------+-------------+-----------------");

            long pCurve = 43;
            int Kseries = 12;
            var tateCases = new Tuple<long, long, int>[]
            {
                Tuple.Create(97L,  3L,  3),
                Tuple.Create(71L,  5L,  4),
                Tuple.Create(71L,  7L,  4),
                Tuple.Create(67L, 11L,  5) // 5 -> (2*5+1)^2 = 121x121 >= q^2=121!
            };
            int[][] bipartitions = new int[][]
            {
                new int[] { 0, 1, 2, 3 },
                new int[] { 0, 2, 1, 3 },
                new int[] { 0, 3, 1, 2 },
                new int[] { 2, 3, 0, 1 },
                new int[] { 1, 3, 0, 2 },
                new int[] { 1, 2, 0, 3 }
            };

            var tateMatrices = new List<Tuple<long, long, int, long[,]>>();
            foreach (var tc in tateCases)
            {
                long ell = tc.Item1, q = tc.Item2;
                int Lbox = tc.Item3;
                long[] uCh;
                long lamNode;
                long[,] H = BuildRealTateMacroMatrix(pCurve, ell, 4, Kseries, out uCh, out lamNode);
                tateMatrices.Add(Tuple.Create(ell, q, Lbox, H));

                int q2 = (int)(q * q);
                for (int bp = 0; bp < bipartitions.Length; bp++)
                {
                    int[] perm = bipartitions[bp];
                    long[,] Hij = new long[2, 2]
                    {
                        { H[perm[0], perm[2]], H[perm[0], perm[3]] },
                        { H[perm[1], perm[2]], H[perm[1], perm[3]] }
                    };
                    int rkFq = RankModFq(Hij, q);
                    int chi = (rkFq == 2) ? (int)(q * q) : (rkFq == 1 ? (int)q : 1);

                    // Build exact q^2 x q^2 matrix
                    Complex[,] M = new Complex[q2, q2];
                    double invQ = 1.0 / q;
                    for (int a0 = 0; a0 < q; a0++)
                        for (int a1 = 0; a1 < q; a1++)
                        {
                            int row = a0 * (int)q + a1;
                            for (int b0 = 0; b0 < q; b0++)
                                for (int b1 = 0; b1 < q; b1++)
                                {
                                    int col = b0 * (int)q + b1;
                                    long phInt = (a0 * Hij[0, 0] * b0 + a0 * Hij[0, 1] * b1 + a1 * Hij[1, 0] * b0 + a1 * Hij[1, 1] * b1) % q;
                                    double ang = TwoPi * (phInt * invQ);
                                    M[row, col] = new Complex(Math.Cos(ang), Math.Sin(ang));
                                }
                        }
                    double[] sv = ComputeSingularValues(M);
                    double expectedSig = Math.Sqrt((double)q2 * q2 / chi);
                    double flatErr = 0.0, tailMax = 0.0;
                    for (int k = 0; k < chi; k++) flatErr = Math.Max(flatErr, Math.Abs(sv[k] - expectedSig));
                    for (int k = chi; k < q2; k++) tailMax = Math.Max(tailMax, sv[k]);
                    Console.WriteLine(string.Format("  {0,3} | {1,2} | ({2}{3}|{4}{5}) |   {6}    | {7,8} | {8,25:F10} | {9,11:E2} | {10,15:E2}",
                        ell, q, perm[0], perm[1], perm[2], perm[3], rkFq, chi, expectedSig, flatErr, tailMax));
                    Assert(flatErr < 1e-10 && tailMax < 1e-6, "Non-flat unweighted MPS spectrum!");
                }
            }

            Console.WriteLine("\n  B.2) Gaussian-Envelope Schmidt Decay (A = lam * I_4 on {-L..L}^4, cut (0,1)|(2,3)):");
            Console.WriteLine("  q  | L | dim_cut | lam factor | lam     | q^2 | chi_{1e-6} | chi_{1e-12} | sigma_1..4");
            Console.WriteLine("  ---+---+---------+------------+---------+-----+------------+-------------+------------------------------");
            foreach (var tm in tateMatrices)
            {
                long ell = tm.Item1, q = tm.Item2;
                int Lbox = tm.Item3;
                long[,] H = tm.Item4;
                if (q == 3) continue; // focus q in {5, 7, 11}
                int dLoc = 2 * Lbox + 1;
                int dimCut = dLoc * dLoc;
                double[] lamMults = new double[] { 2.0, 1.0, 0.5 };
                foreach (double mult in lamMults)
                {
                    double lam = mult / q;
                    Complex[,] Menv = new Complex[dimCut, dimCut];
                    double inv2q = 1.0 / (2.0 * q);
                    for (int i0 = -Lbox; i0 <= Lbox; i0++)
                        for (int i1 = -Lbox; i1 <= Lbox; i1++)
                        {
                            int row = (i0 + Lbox) * dLoc + (i1 + Lbox);
                            double wi = Math.Exp(-Math.PI * lam * (i0 * i0 + i1 * i1));
                            for (int j0 = -Lbox; j0 <= Lbox; j0++)
                                for (int j1 = -Lbox; j1 <= Lbox; j1++)
                                {
                                    int col = (j0 + Lbox) * dLoc + (j1 + Lbox);
                                    double w = wi * Math.Exp(-Math.PI * lam * (j0 * j0 + j1 * j1));
                                    long[] zv = new long[] { i0, i1, j0, j1 };
                                    long qh = QuadL(H, zv);
                                    double ang = TwoPi * (Mod(qh, 2 * q) * inv2q);
                                    Menv[row, col] = new Complex(w * Math.Cos(ang), w * Math.Sin(ang));
                                }
                        }
                    double[] sv = ComputeSingularValues(Menv);
                    int chi6 = SchmidtRank(sv, 1e-6);
                    int chi12 = SchmidtRank(sv, 1e-12);
                    Console.WriteLine(string.Format("  {0,2} | {1,1} | {2,7} | {3,7:F1}/q  | {4,7:F4} | {5,3} | {6,10} | {7,11} | {8:F2}, {9:F2}, {10:F2}, {11:F2}",
                        q, Lbox, dimCut, mult, lam, q * q, chi6, chi12, sv[0], sv[1], sv[2], sv[3]));
                }
            }

            Console.WriteLine("\n  B.3) Unimodular SL_4(Z) Mod-q Diagonalization Tradeoff (Phase chi=1 vs Real Gaussian kappa(U^T A U)):");
            Console.WriteLine("  q  | det(U) | offdiag_mod_q | max|U_ij| | lam_min(At) | lam_max(At) | kappa(U^T A U) | real_Gauss chi_{1e-6} (on {-4..4}^4)");
            Console.WriteLine("  ---+--------+---------------+-----------+-------------+-------------+----------------+--------------------------------------");
            foreach (var tm in tateMatrices)
            {
                long ell = tm.Item1, q = tm.Item2;
                long[,] H = tm.Item4;
                if (q == 3) continue;
                long[,] U = DiagonalizeModQInSL4Z(H, q);
                long maxU = 0;
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++) maxU = Math.Max(maxU, Math.Abs(U[i, j]));

                // Atilde = (1/q) * U^T U
                double[,] Atilde = new double[4, 4];
                Complex[,] Ac = new Complex[4, 4];
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                    {
                        double sum = 0.0;
                        for (int k = 0; k < 4; k++) sum += U[k, i] * U[k, j];
                        Atilde[i, j] = sum / q;
                        Ac[i, j] = new Complex(Atilde[i, j], 0.0);
                    }
                double[] ev = HermitianJacobiEigs(Ac); // descending
                double lamMax = ev[0], lamMin = ev[3];
                double kappa = lamMax / lamMin;

                double[,] AinvTilde = InvertGeneral(Atilde);
                double detI = AinvTilde[0, 0] * AinvTilde[1, 1] - AinvTilde[0, 1] * AinvTilde[1, 0];
                double detJ = AinvTilde[2, 2] * AinvTilde[3, 3] - AinvTilde[2, 3] * AinvTilde[3, 2];
                double detTot = DetPd(AinvTilde);
                double iGaussBits = 0.5 * (Math.Log((detI * detJ) / detTot) / Math.Log(2.0));

                // Evaluate pure real Gaussian entanglement across (0,1)|(2,3) on {-4..4}^4
                int Lb = 4, dL = 9, dimC = 81;
                double[,] Mreal = new double[dimC, dimC];
                for (int i0 = -Lb; i0 <= Lb; i0++)
                    for (int i1 = -Lb; i1 <= Lb; i1++)
                    {
                        int row = (i0 + Lb) * dL + (i1 + Lb);
                        for (int j0 = -Lb; j0 <= Lb; j0++)
                            for (int j1 = -Lb; j1 <= Lb; j1++)
                            {
                                int col = (j0 + Lb) * dL + (j1 + Lb);
                                double[] z = new double[] { i0, i1, j0, j1 };
                                Mreal[row, col] = Math.Exp(-Math.PI * QuadD(Atilde, z));
                            }
                    }
                double[] svR = ComputeRealMatrixSingularValues(Mreal);
                int chiReal6 = SchmidtRank(svR, 1e-6);
                Assert(kappa > 5.0 && chiReal6 > 1 && iGaussBits > 1.0, "Expected diagonalizing U in SL_4(Z) to inflate kappa(U^T A U) & entanglement");
                Console.WriteLine(string.Format("  {0,2} |    1   |       0       | {1,9} | {2,11:E2} | {3,11:E2} | {4,14:F2} | chi={5,2}, I_G={6:F2} bits (vs 1, 0.00)",
                    q, maxU, lamMin, lamMax, kappa, chiReal6, iGaussBits));
            }
            Console.WriteLine("  [PASS] Part B: Exact flat MPS spectrum, self-dual rank saturation, and symplectic U^T A U tradeoff verified.");

            // ---------------------------------------------------------------------
            // PART C: Attack 2C — Windowed Poisson-Gaussian Telescoping & Boundary Wall
            // ---------------------------------------------------------------------
            Console.WriteLine("\n[PART C] Attack 2C: Poisson-Gaussian Shell Smoothing, Boundary Wall, & Y^4 Conservation");
            Console.WriteLine("\n  C.1) Exact 2D Eisenstein vs 1D Gaussian Uniformity at Same tau = 4*pi/(3*B*Lambda):");
            Console.WriteLine("  A |  B | Lambda |    tau    | Eis C_tau  | Eis rel_err | 1D rel_err  | Gain vs 1D");
            Console.WriteLine("  --+----+--------+-----------+------------+-------------+-------------+-----------");
            var eisParams = new Tuple<int, int>[]
            {
                Tuple.Create(2, 7),
                Tuple.Create(3, 13),
                Tuple.Create(4, 21),
                Tuple.Create(5, 31)
            };
            foreach (var ep in eisParams)
            {
                int A = ep.Item1, B = ep.Item2;
                foreach (int Lam in new int[] { 8, 16, 32 })
                {
                    double tau = (4.0 * Math.PI) / (3.0 * B * Lam);
                    int cutNorm = (int)Math.Ceiling(42.0 / (Math.PI * tau)) + 20;
                    double[] wEis = EisensteinCosetWeights(A, B, tau, cutNorm);
                    double avgE = 0.0;
                    for (int r = 0; r < B; r++) avgE += wEis[r];
                    avgE /= B;
                    double maxRelE = 0.0;
                    for (int r = 0; r < B; r++) maxRelE = Math.Max(maxRelE, Math.Abs(wEis[r] - avgE) / avgE);

                    double[] w1D = Gauss1DCosetWeights(B, tau, cutNorm);
                    double avg1 = 0.0;
                    for (int r = 0; r < B; r++) avg1 += w1D[r];
                    avg1 /= B;
                    double maxRel1 = 0.0;
                    for (int r = 0; r < B; r++) maxRel1 = Math.Max(maxRel1, Math.Abs(w1D[r] - avg1) / avg1);

                    if (Lam == 32) Assert(maxRelE < 1e-13, "Eisenstein Lambda=32 not uniform: " + maxRelE);
                    Console.WriteLine(string.Format("  {0,1} | {1,2} | {2,6} | {3,9:F6} | {4,10:F4} | {5,11:E2} | {6,11:E2} | {7,9:E2}x",
                        A, B, Lam, tau, avgE, maxRelE, maxRel1, maxRel1 / Math.Max(1e-16, maxRelE)));
                }
            }

            // 2-level unrestricted Eisenstein telescoping (B=7, A=2, g=2, Lambda=32)
            {
                int Ae = 2, Be = 7;
                double tau = (4.0 * Math.PI) / (3.0 * Be * 32.0);
                int cutNorm = (int)Math.Ceiling(42.0 / (Math.PI * tau)) + 20;
                // Compute weights g(d) = sum_{x + A y = d} exp(-pi tau (x^2 - xy + y^2)) for integers d!
                int dMax = 120;
                double[] gFiber = new double[2 * dMax + 1];
                int yLim = (int)Math.Ceiling(Math.Sqrt(4.0 * cutNorm / 3.0)) + 2;
                for (int y = -yLim; y <= yLim; y++)
                {
                    int rem = 4 * cutNorm - 3 * y * y;
                    if (rem < 0) continue;
                    int s = (int)Math.Floor(Math.Sqrt(rem));
                    for (int x = (-s + y) / 2 - 2; x <= (s + y) / 2 + 2; x++)
                    {
                        long q = (long)x * x - (long)x * y + (long)y * y;
                        if (q > cutNorm) continue;
                        int d = x + Ae * y;
                        if (Math.Abs(d) <= dMax) gFiber[d + dMax] += Math.Exp(-Math.PI * tau * q);
                    }
                }
                double cTau = 2.0 / (Math.Sqrt(3.0) * Be * tau);
                double cTau2 = cTau * cTau;
                double maxTeleErr = 0.0;
                // Two-level sum: k = d0 + B * d1 + B^2 * zTop (exact Poisson dual normalization checks C_tau!)
                // Actually C_tau = average Theta_B(r; tau) = (1/B) * (2/(sqrt(3) tau)) = 2 / (sqrt(3)*B*tau)!
                double avgCheck = 0.0;
                for (int d = -dMax; d <= dMax; d++) avgCheck += gFiber[d + dMax];
                avgCheck /= Be;
                Assert(Math.Abs(avgCheck - cTau) / cTau < 1e-13, "C_tau analytical mismatch");

                for (int k = -20; k <= 120; k++)
                {
                    // W^{(2)}(k) = sum_{d0 == k mod B} g(d0) * (sum_{d1 == (k-d0)/B mod B} g(d1)) (since zTop sums freely!)
                    double w2 = 0.0;
                    for (int d0 = -dMax; d0 <= dMax; d0++)
                    {
                        if (Mod(k - d0, Be) != 0) continue;
                        int m1 = (k - d0) / Be;
                        double inner = 0.0;
                        for (int d1 = -dMax; d1 <= dMax; d1++)
                            if (Mod(m1 - d1, Be) == 0) inner += gFiber[d1 + dMax];
                        w2 += gFiber[d0 + dMax] * inner;
                    }
                    maxTeleErr = Math.Max(maxTeleErr, Math.Abs(w2 / cTau2 - 1.0));
                }
                Assert(maxTeleErr < 1e-12, "2-level Eisenstein telescoping error: " + maxTeleErr);
                Console.WriteLine(string.Format("\n  [2-Level Unrestricted Telescoping, B=7, g=2, Lam=32]: max |W^(2)(k)/C_tau^2 - 1| over k in [-20..120] = {0:E2} (EXACT!)", maxTeleErr));

                // C.2: Add Hard Top Ball |z_top| <= Zmax (g=1, Zmax=10 so boundary = +-73.5, interior [-10,10] has < 1e-12 error)
                Console.WriteLine("\n  C.2) Boundary Transition-Zone Integrality Wall (B=7, g=1, Lam=32, |z_top| <= Zmax=10):");
                int Zmax = 10;
                double[] wk = new double[301]; // index k + 150 for k in [-150..150]
                for (int k = -150; k <= 150; k++)
                {
                    double acc = 0.0;
                    for (int zTop = -Zmax; zTop <= Zmax; zTop++)
                    {
                        int d0 = k - Be * zTop;
                        if (Math.Abs(d0) <= dMax) acc += gFiber[d0 + dMax];
                    }
                    wk[k + 150] = acc / cTau;
                }
                double maxIntErr = 0.0, maxExtVal = 0.0;
                for (int k = -10; k <= 10; k++) maxIntErr = Math.Max(maxIntErr, Math.Abs(wk[k + 150] - 1.0));
                for (int k = 140; k <= 150; k++) maxExtVal = Math.Max(maxExtVal, wk[k + 150]);
                int nTrans = 0;
                for (int k = 60; k <= 90; k++) if (wk[k + 150] >= 0.05 && wk[k + 150] <= 0.95) nTrans++;
                Console.WriteLine(string.Format("     Interior k in [-10..10]: max |w(k)-1| = {0:E2}", maxIntErr));
                Console.WriteLine(string.Format("     Transition k in [60..90] (around (Zmax+0.5)*B = 73.5): {0} fractional weights in [0.05,0.95], w(73)={1:F4}, w(74)={2:F4}",
                    nTrans, wk[73 + 150], wk[74 + 150]));
                Console.WriteLine(string.Format("     Far-exterior |k| >= 140: max w(k) = {0:E2}", maxExtVal));
                Assert(maxIntErr < 1e-11 && maxExtVal < 1e-12 && nTrans >= 10, "Unexpected boundary profile");

                // Synthetic mod-ell=97 evaluation across 8 interpolation nodes: H_hat(lam) = sum_k w(k) * (lam^{k mod 96} mod 97)
                long ellC = 97;
                long[] nodes = new long[] { 2, 3, 5, 7, 11, 13, 17, 19 };
                int brokenNodes = 0;
                Console.WriteLine("     Node lam | H_hat_Gauss(lam) | dist(H_hat, Z) | Discrete Z[w] dist | Breaks arithmetic.tex (< 0.25)?");
                Console.WriteLine("     ---------+------------------+----------------+--------------------+----------------------------------");
                foreach (long nd in nodes)
                {
                    double hGauss = 0.0;
                    for (int k = -150; k <= 150; k++)
                    {
                        long valModEll = PowMod(nd, Mod(k, ellC - 1), ellC);
                        hGauss += wk[k + 150] * valModEll;
                    }
                    double dInt = DistToNearestInt(hGauss);
                    if (dInt > 0.10) brokenNodes++;
                    Console.WriteLine(string.Format("     {0,8} | {1,16:F4} | {2,14:F6} |       0.000000     | {3}",
                        nd, hGauss, dInt, dInt > 0.25 ? "YES (EXCEEDS 0.25!)" : (dInt > 0.10 ? "YES (>0.10)" : "no")));
                }
                Assert(brokenNodes >= 6, "Expected >= 6/8 nodes to break integrality!");

                // C.3: Shell Factorization Invariance & Master Rate Table c* = sqrt(alpha * beta)
                Console.WriteLine("\n  C.3) Shell Factorization Invariance ((prod B_i^2) * Z^2 == Y^4) & Master Rate Table c* = sqrt(alpha*beta):");
                long Y2 = 1L << 24;
                long Y4 = Y2 * Y2;
                long[][] splits = new long[][]
                {
                    new long[] { Y2, 1L },                    // no shell
                    new long[] { 1L << 12, 1L << 12 },        // g=1
                    new long[] { 1L << 6, 1L << 6, 1L << 12}, // g=2
                    new long[] { 1L << 4, 1L << 4, 1L << 4, 1L << 12 } // g=3
                };
                foreach (long[] sp in splits)
                {
                    long prodSq = 1;
                    for (int i = 0; i < sp.Length; i++) prodSq *= sp[i] * sp[i];
                    Assert(prodSq == Y4, "Y^4 factorization invariance failed");
                }
                Console.WriteLine("     Verified prod(B_i^2) * Z_top^2 == Y^4 = 2^48 across g in {0, 1, 2, 3} splits.");
                Console.WriteLine("     Scheme                                | alpha | beta | c* = sqrt(ab) | Status");
                Console.WriteLine("     --------------------------------------+-------+------+---------------+-----------------------------");
                Console.WriteLine("     kzoacn original (1-chain + shells)    |   12  |   1  |     3.464     | Baseline [L_q[1/2, sqrt(12)]]");
                Console.WriteLine("     GLV + shells (our Lean Thm)           |    6  |   1  |     2.449     | PROVED [L_q[1/2, sqrt(6)]]");
                Console.WriteLine("     Zero-shell GLV (eps-extrapolation)    |    8  |   1  |     2.828     | WORSE (sqrt(8) > sqrt(6))");
                Console.WriteLine("     Smooth-shell GLV + truncated Z_top    |    4  |   1  |     2.000     | BLOCKED by C.2 integrality");
            }

            totalSw.Stop();
            Console.WriteLine("\n============================================================================");
            Console.WriteLine(string.Format("ALL EXP 9 CHECKS PASSED in {0:F2} s.", totalSw.Elapsed.TotalSeconds));
            Console.WriteLine("============================================================================");
            return 0;
        }
    }
}
