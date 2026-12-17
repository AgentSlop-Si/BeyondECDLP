// Exp18_ShellElimAndGenus2Net.cs
// Sprint Exp18 ("1 and 2"):
//   Part A (Hidden Work D_* -- Shell-Elimination Dichotomy, l_nu / g = 0 Shrink, & Honest Outer-Constant Audit):
//     A.1a) Disconnected 1D l_nu factorization (s0 = 2, h1 in {2, 3}, S in {8, 11}):
//           exact match < 1e-12 between full S-dim SiegelReduceBKZ and (S - h1)-dim * prod 1D theta.
//     A.1b) Shell-elimination dichotomy (S_mac = 4, S_sh = 4 -> S_full = 8, A_sh = 0.02*I4, x_rad in {0, 0.125, 0.25, 0.375}):
//           (i) continuous k = 0 Schur collapse matches 8D at x_rad = 0 (Im(-1/omega) = 50.0, < 1e-12)
//               yet fails at generic radial harmonics x_rad != 0 (Im(-1/omega) < 2.0, err > 1e-2);
//           (ii) fixed-macro branch-local 1D shell trace factorization matches 8D GlobalSiegel to < 1e-12 across ALL x_rad.
//     A.1c) Direct single-level g = 0 radial padded-plateau check (h1 in {2, 3}, Y_test = 6, Q_in = h1*Y_test^2,
//           P_rad = 4*h1*Y_test^2): zero sub-shell digits, ||c||_1 <= 6.0, Zone 1/2/3 < 1e-5, and 0/8 broken mod-97 nodes.
//     A.2) Shrunk S_macro = 2 + 2*h1 zero-omission concrete bit-op budget & honest C*sqrt(n) outer-constant audit
//          (n in {256, 384, 521, 768, 1024} & scan 128..1600, step 32).
//   Part B (Live Genus-2 4-Chain Indicator Omega_{g=2}^{(1)}, Omega_{g=2}^{(2)} on C/F_p: y^2 = x^5 + a, c = sqrt(2)):
//     B.1) Kummer embedding K = (K1, K2, K3, K4), cancellation-free K4 identity, phi(zeta_5) homogeneity weights,
//          Grant uniformizers (t1, t2) on F_61((t)) (generic c1=1,c2=2 & near-opposite alpha=2 families) + non-circular
//          Laurent CantorAdd 4-chain jet check + F_p[eps]/(eps^2) tangent jets across 4 curves & 10 random vectors.
//     B.2) Exhaustive rank-1 sweep (k = 0..r-1 across p in {11,31,41,61}), intermediate Theta survival (K1 = 0),
//          codimension-1 singular locus audit, rank-2 s = 2 exact support (289 vectors/curve), & Baker sigma-loop non-vanishing.
//
// Compile (C# 5, isolated):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /reference:System.Numerics.dll /out:research\glv_net_fwht\Exp18.exe research\glv_net_fwht\Exp18_ShellElimAndGenus2Net.cs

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

        static List<long> DistinctPrimeFactors(long n)
        {
            List<long> fs = new List<long>();
            long tmp = n;
            for (long d = 2; d * d <= tmp; d++)
            {
                if (tmp % d == 0)
                {
                    fs.Add(d);
                    while (tmp % d == 0) tmp /= d;
                }
            }
            if (tmp > 1) fs.Add(tmp);
            return fs;
        }

        static int NextPow2(int n)
        {
            int p = 1;
            while (p < n) p <<= 1;
            return p;
        }

        // =====================================================================
        // Linear Algebra, SiegelReduceBKZ, BranchTrace, FFT, & Saddle Bounds
        // =====================================================================

        static double[,] ScaleRealMat(double[,] M, double sc)
        {
            int n = M.GetLength(0); double[,] R = new double[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) R[i, j] = sc * M[i, j];
            return R;
        }

        static double[,] CholeskyLower(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j <= i; j++)
                {
                    double sum = M[i, j];
                    for (int k = 0; k < j; k++) sum -= L[i, k] * L[j, k];
                    if (i == j) { if (sum <= 1e-18) throw new Exception("Matrix not PD: diag=" + sum); L[i, j] = Math.Sqrt(sum); }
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
                if (best < 1e-30) throw new Exception("Singular real matrix");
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
                if (best < 1e-30) throw new Exception("Singular complex matrix");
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

        static double[] RealJacobiEigs(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            for (int i = 0; i < n; i++) { a[i, i] = M[i, i]; for (int j = i + 1; j < n; j++) { double s = 0.5 * (M[i, j] + M[j, i]); a[i, j] = s; a[j, i] = s; } }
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
                            if (k != p && k != q) { double akp = a[k, p], akq = a[k, q]; a[k, p] = a[p, k] = c * akp - s * akq; a[k, q] = a[q, k] = s * akp + c * akq; }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            double[] evals = new double[n]; for (int i = 0; i < n; i++) evals[i] = a[i, i];
            Array.Sort(evals);
            return evals;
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
                        if (i == j || YinvS[i, i] < 1e-18 || Ycur[j, j] < 1e-18) continue;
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

        static SiegelResult SiegelReduceFromOmega(Complex[,] OmegaIn, Complex[] zetaIn, Complex logPrefIn)
        {
            int s = zetaIn.Length;
            Complex[,] Omega = (Complex[,])OmegaIn.Clone();
            Complex[] zeta = (Complex[])zetaIn.Clone();
            Complex logPref = logPrefIn;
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

        static SiegelResult SiegelReduceBKZ(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length; Complex[,] Omega = new Complex[s, s]; Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++) { double aai = 0.0; for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
            double quadA = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            return SiegelReduceFromOmega(Omega, zeta, new Complex(-Math.PI * quadA, 0.0));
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
            public double[,] QpiChol;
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
                else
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

        static void FftRadix2(Complex[] data, bool inverse)
        {
            int n = data.Length;
            Assert((n & (n - 1)) == 0 && n > 0, "FFT length must be power of 2");
            for (int i = 1, j = 0; i < n; i++)
            {
                int bit = n >> 1;
                for (; (j & bit) != 0; bit >>= 1) j ^= bit;
                j ^= bit;
                if (i < j) { Complex tmp = data[i]; data[i] = data[j]; data[j] = tmp; }
            }
            for (int len = 2; len <= n; len <<= 1)
            {
                double ang = (inverse ? 2.0 : -2.0) * Math.PI / len;
                Complex wLen = new Complex(Math.Cos(ang), Math.Sin(ang));
                int half = len >> 1;
                for (int i = 0; i < n; i += len)
                {
                    Complex w = Complex.One;
                    for (int j = 0; j < half; j++)
                    {
                        Complex u = data[i + j], v = data[i + j + half] * w;
                        data[i + j] = u + v; data[i + j + half] = u - v; w *= wLen;
                    }
                }
            }
            if (inverse) { double invN = 1.0 / n; for (int i = 0; i < n; i++) data[i] *= invN; }
        }

        static double[] BuildDampedRadialTopBall(int Mtop, int Ptop, out double alphaTop, out double amp, out double primalDualErr)
        {
            alphaTop = 1.0 / Mtop; amp = Math.Exp(alphaTop * Mtop);
            Assert(Ptop >= 45 * Mtop, "Ptop too small");
            Complex[] cHat = new Complex[Ptop];
            for (int u = 0; u < Ptop; u++)
            {
                double th = -2.0 * Math.PI * u / Ptop;
                Complex r = new Complex(Math.Exp(alphaTop) * Math.Cos(th), Math.Exp(alphaTop) * Math.Sin(th));
                if (u == 0) cHat[u] = new Complex((Math.Exp(alphaTop * (Mtop + 1)) - 1.0) / (Math.Exp(alphaTop) - 1.0), 0.0);
                else { Complex rPow = Complex.Exp((Mtop + 1) * new Complex(alphaTop, th)); cHat[u] = (Complex.One - rPow) / (Complex.One - r); }
            }
            Complex[] buf = (Complex[])cHat.Clone(); FftRadix2(buf, true);
            double[] fBall = new double[Ptop]; double maxErr = 0.0;
            for (int q = 0; q < Ptop; q++)
            {
                double valDual = buf[q].Real * Math.Exp(-alphaTop * q);
                double expected = (q <= Mtop) ? 1.0 : 0.0;
                maxErr = Math.Max(maxErr, Math.Abs(valDual - expected));
                fBall[q] = valDual;
            }
            primalDualErr = maxErr;
            Assert(primalDualErr < 1e-11, "Damped top-ball FFT err: " + primalDualErr);
            return fBall;
        }

        static Complex[] BuildRadialPlateauDft(int Qin, int Prad)
        {
            Complex[] iHat = new Complex[Prad]; iHat[0] = new Complex(Qin + 1.0, 0.0);
            for (int u = 1; u < Prad; u++)
            {
                double mag = Math.Sin(Math.PI * (Qin + 1) * u / Prad) / Math.Sin(Math.PI * u / Prad);
                double ph = -Math.PI * u * Qin / Prad;
                iHat[u] = new Complex(mag * Math.Cos(ph), mag * Math.Sin(ph));
            }
            return iHat;
        }

        static double EvalRadialPlateauFourier(Complex[] iHat, long Q, int Prad)
        {
            long qm = ModLong(Q, Prad);
            double acc = iHat[0].Real; int half = Prad / 2;
            for (int u = 1; u < half; u++)
            {
                double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad;
                acc += 2.0 * (iHat[u].Real * Math.Cos(ang) - iHat[u].Imaginary * Math.Sin(ang));
            }
            if ((Prad & 1) == 0) acc += (((qm & 1) == 0) ? 1.0 : -1.0) * iHat[half].Real;
            else for (int u = half; u < Prad; u++) { double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad; acc += iHat[u].Real * Math.Cos(ang) - iHat[u].Imaginary * Math.Sin(ang); }
            return acc / Prad;
        }

        // =====================================================================
        // PART A: Shell-Elimination Dichotomy, l_nu / g=0 Shrink, Outer-Constant Audit
        // =====================================================================

        static void RunPartA()
        {
            Console.WriteLine("==========================================================================================");
            Console.WriteLine("PART A: HIDDEN WORK D_* -- SHELL-ELIMINATION DICHOTOMY, l_nu/g=0 SHRINK, & OUTER AUDIT");
            Console.WriteLine("==========================================================================================");

            // A.1a Disconnected 1D l_nu Factorization
            Console.WriteLine("\n  A.1a) Disconnected 1D l_nu Factorization (s0 = 2, h1 in {2, 3}):");
            foreach (int h1 in new int[] { 2, 3 })
            {
                int sMac = 2 + 2 * h1; // x_hub[2], nu[h1], zTop[h1]
                int sFull = sMac + h1; // plus l[h1] disconnected 1D
                double[,] A = new double[sFull, sFull], C = new double[sFull, sFull];
                double[] a = new double[sFull], L = new double[sFull];
                for (int i = 0; i < sMac; i++)
                {
                    A[i, i] = 0.42 + 0.07 * i;
                    a[i] = -0.22 + 0.13 * ((i % 4) - 1);
                    L[i] = ((i + 1) % 7) / 7.0;
                    C[i, i] = (2.0 * ((i % 5) + 1)) / 14.0;
                    for (int j = i + 1; j < sMac; j++)
                    {
                        double aij = ((i + j) % 3 == 0) ? 0.04 : 0.0;
                        A[i, j] = A[j, i] = aij;
                        double cij = ((3 * i + 5 * j + 1) % 7) / 14.0;
                        C[i, j] = C[j, i] = cij;
                    }
                }
                for (int nu = 0; nu < h1; nu++)
                {
                    int idxL = sMac + nu;
                    A[idxL, idxL] = 0.55 + 0.08 * nu;
                    a[idxL] = 0.25 - 0.11 * nu;
                    L[idxL] = (nu + 1.0) / 7.0;
                    C[idxL, idxL] = (3 * nu + 1.0) / 14.0;
                }
                SiegelResult srFull = SiegelReduceBKZ(A, a, C, L);
                Complex fullVal = EvalThetaFromSiegel(srFull, 18.0);

                double[,] Amac = new double[sMac, sMac], Cmac = new double[sMac, sMac];
                double[] amac = new double[sMac], Lmac = new double[sMac];
                for (int i = 0; i < sMac; i++)
                {
                    amac[i] = a[i]; Lmac[i] = L[i];
                    for (int j = 0; j < sMac; j++) { Amac[i, j] = A[i, j]; Cmac[i, j] = C[i, j]; }
                }
                SiegelResult srMac = SiegelReduceBKZ(Amac, amac, Cmac, Lmac);
                Complex factVal = EvalThetaFromSiegel(srMac, 18.0);
                for (int nu = 0; nu < h1; nu++)
                {
                    int idxL = sMac + nu;
                    SiegelResult sr1 = SiegelReduceBKZ(
                        new double[,] { { A[idxL, idxL] } },
                        new double[] { a[idxL] },
                        new double[,] { { C[idxL, idxL] } },
                        new double[] { L[idxL] });
                    factVal *= EvalThetaFromSiegel(sr1, 18.0);
                }
                double relErr = Complex.Abs(fullVal - factVal) / Math.Max(1.0, Complex.Abs(fullVal));
                Assert(relErr < 1e-12, "Disconnected l_nu factorization mismatch for h1=" + h1 + ": " + relErr);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        h1={0} (S={1} -> S_mac={2} x {3} 1D): relErr = {4:E2} PASS",
                    h1, sFull, sMac, h1, relErr));
            }

            // A.1b Shell-Elimination Dichotomy (S_mac=4, S_sh=4 -> S_full=8)
            Console.WriteLine("\n  A.1b) Shell-Elimination Dichotomy (S_mac=4, S_sh=4, A_sh=0.02*I4):");
            foreach (double xRad in new double[] { 0.0, 0.125, 0.25, 0.375 })
            {
                int sM = 4, sS = 4, S = 8;
                double[,] A = new double[S, S], C = new double[S, S];
                double[] a = new double[S], L = new double[S];
                double[] uMac = new double[] { 0.13, -0.09, 0.07, -0.11 };
                double[] wSh = new double[] { 0.10, 0.20, 0.30, -0.15 };

                for (int i = 0; i < sM; i++)
                {
                    A[i, i] = 0.62 + 0.04 * i;
                    a[i] = -0.18 + 0.09 * i;
                    L[i] = 0.12 * (i + 1);
                    C[i, i] = 0.07 * (i + 1);
                    for (int j = i + 1; j < sM; j++)
                    {
                        A[i, j] = A[j, i] = 0.05;
                        C[i, j] = C[j, i] = 0.04 * ((i + j) % 3 + 1);
                    }
                }
                for (int k = 0; k < sS; k++)
                {
                    A[sM + k, sM + k] = 0.02;
                    a[sM + k] = 0.15 - 0.05 * k;
                    L[sM + k] = 0.11 * (k + 1);
                    C[sM + k, sM + k] = 0.5 * xRad; // so Omega_ss[k,k] = x_rad + 0.02 i
                    for (int i = 0; i < sM; i++)
                    {
                        C[i, sM + k] = C[sM + k, i] = uMac[i] * wSh[k];
                    }
                }

                // 1) Exact 8D Reference via GlobalSiegel
                SiegelResult sr8 = SiegelReduceBKZ(A, a, C, L);
                Complex ref8 = EvalThetaFromSiegel(sr8, 22.0);

                // 2) Continuous k=0 Schur Complement (8D -> 4D)
                Complex[,] OmSS = new Complex[sS, sS];
                double[,] Xss = new double[sS, sS], Yss = new double[sS, sS];
                Complex[,] OmMS = new Complex[sM, sS], OmMM = new Complex[sM, sM];
                Complex[] zM = new Complex[sM], zS = new Complex[sS];
                double quadA = 0.0;
                for (int i = 0; i < S; i++)
                {
                    double aai = 0.0;
                    for (int j = 0; j < S; j++) { aai += A[i, j] * a[j]; quadA += a[i] * A[i, j] * a[j]; }
                    Complex zi = new Complex(L[i], -aai);
                    if (i < sM) zM[i] = zi; else zS[i - sM] = zi;
                }
                for (int i = 0; i < sM; i++) for (int j = 0; j < sM; j++) OmMM[i, j] = new Complex(2.0 * C[i, j], A[i, j]);
                for (int i = 0; i < sM; i++) for (int j = 0; j < sS; j++) OmMS[i, j] = new Complex(2.0 * C[i, sM + j], A[i, sM + j]);
                for (int i = 0; i < sS; i++) for (int j = 0; j < sS; j++)
                {
                    Xss[i, j] = 2.0 * C[sM + i, sM + j];
                    Yss[i, j] = A[sM + i, sM + j];
                    OmSS[i, j] = new Complex(Xss[i, j], Yss[i, j]);
                }
                Complex detOmSS; Complex[,] OmSSInv = InvertComplexMatrix(OmSS, out detOmSS);
                Complex logDetNegIOmSS = BranchFreeLogDetNegIOmega(Xss, Yss);
                double imNegInv = (-Complex.One / OmSS[0, 0]).Imaginary;

                Complex[] invOmSS_zS = new Complex[sS];
                for (int i = 0; i < sS; i++) { Complex acc = Complex.Zero; for (int j = 0; j < sS; j++) acc += OmSSInv[i, j] * zS[j]; invOmSS_zS[i] = acc; }
                Complex zSOmInvZS = Complex.Zero; for (int i = 0; i < sS; i++) zSOmInvZS += zS[i] * invOmSS_zS[i];
                Complex logPrefSchur = new Complex(-Math.PI * quadA, 0.0) - 0.5 * logDetNegIOmSS - Complex.ImaginaryOne * Math.PI * zSOmInvZS;

                Complex[,] OmEff = new Complex[sM, sM];
                Complex[] zEff = new Complex[sM];
                for (int i = 0; i < sM; i++)
                {
                    Complex zAcc = zM[i];
                    for (int t = 0; t < sS; t++) zAcc -= OmMS[i, t] * invOmSS_zS[t];
                    zEff[i] = zAcc;
                    for (int j = 0; j < sM; j++)
                    {
                        Complex oAcc = OmMM[i, j];
                        for (int t1 = 0; t1 < sS; t1++)
                            for (int t2 = 0; t2 < sS; t2++)
                                oAcc -= OmMS[i, t1] * OmSSInv[t1, t2] * OmMS[j, t2];
                        OmEff[i, j] = oAcc;
                    }
                }
                SiegelResult srSchur = SiegelReduceFromOmega(OmEff, zEff, logPrefSchur);
                Complex valSchur = EvalThetaFromSiegel(srSchur, 22.0);
                double errSchur = Complex.Abs(valSchur - ref8) / Math.Max(1.0, Complex.Abs(ref8));

                // 3) Exact Fixed-Macro Branch-Local Shell Factorization
                BranchSiegelTrace[] shTraces = new BranchSiegelTrace[sS];
                for (int k = 0; k < sS; k++)
                    shTraces[k] = SiegelReduceBranchWithTrace(new Complex[,] { { OmSS[k, k] } });

                double[,] Amac = new double[sM, sM], Cmac = new double[sM, sM];
                double[] amac = new double[sM], Lmac = new double[sM];
                for (int i = 0; i < sM; i++) { amac[i] = a[i]; Lmac[i] = L[i]; for (int j = 0; j < sM; j++) { Amac[i, j] = A[i, j]; Cmac[i, j] = C[i, j]; } }
                double[,] LmacChol = CholeskyLower(Amac);
                double[,] QpiMac = new double[sM, sM];
                for (int i = 0; i < sM; i++) for (int j = 0; j <= i; j++) QpiMac[i, j] = Math.Sqrt(Math.PI) * LmacChol[i, j];
                double[] shiftMac = new double[sM]; for (int i = 0; i < sM; i++) shiftMac[i] = -amac[i];
                double quadAs = 0.0; for (int k = 0; k < sS; k++) quadAs += a[sM + k] * A[sM + k, sM + k] * a[sM + k];

                Complex valFixedMac = Complex.Zero;
                long macPts = 0, shPtsTot = 0;
                Complex[] z1Arr = new Complex[1];
                EnumEllipsoid(QpiMac, shiftMac, Math.PI * 20.0, delegate(int[] zm, double piQ)
                {
                    macPts++;
                    double phM = 0.0;
                    for (int i = 0; i < sM; i++) { phM += Lmac[i] * zm[i]; for (int j = 0; j < sM; j++) phM += zm[i] * Cmac[i, j] * zm[j]; }
                    double angM = 2.0 * Math.PI * (phM - Math.Floor(phM));
                    Complex prod = Math.Exp(-piQ) * new Complex(Math.Cos(angM), Math.Sin(angM));
                    for (int k = 0; k < sS; k++)
                    {
                        double shiftLin = 0.0;
                        for (int i = 0; i < sM; i++) shiftLin += 2.0 * C[i, sM + k] * zm[i];
                        z1Arr[0] = zS[k] + shiftLin;
                        long shPts;
                        prod *= EvalBranchFromTrace(shTraces[k], z1Arr, 20.0, out shPts);
                        shPtsTot += shPts;
                    }
                    valFixedMac += prod;
                });
                valFixedMac *= Math.Exp(-Math.PI * quadAs);
                double errFixedMac = Complex.Abs(valFixedMac - ref8) / Math.Max(1.0, Complex.Abs(ref8));

                if (xRad == 0.0)
                    Assert(Math.Abs(imNegInv - 50.0) < 1e-12 && errSchur < 1e-12, "Expected continuous Schur match at x_rad=0");
                else
                    Assert(imNegInv < 2.0 && errSchur > 1e-2, "Expected continuous Schur failure at x_rad=" + xRad + ", got " + errSchur);
                Assert(errFixedMac < 1e-12, "Fixed-macro branch-local shell factorization failed at x_rad=" + xRad + ": " + errFixedMac);

                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        x_rad={0:F3}, Im(-1/om)={1,5:F2}: ContSchur(8D->4D) err={2:E2} ({3}) | FixedMacroBr err={4:E2} (macPts={5}, shPts/mac={6:F1}) PASS",
                    xRad, imNegInv, errSchur, (errSchur < 1e-9) ? "MATCH" : "FAILS", errFixedMac, macPts, (double)shPtsTot / macPts));
            }

            // A.1c Direct Single-Level g = 0 Radial Padded-Plateau Check (h1 in {2, 3}, Y_test = 6)
            Console.WriteLine("\n  A.1c) Direct Single-Level g = 0 Radial Padded-Plateau Check (Y_test = 6, ZERO B-shells):");
            long[] nodes97 = new long[] { 2, 3, 5, 7, 11, 13, 17, 19 };
            foreach (int h1 in new int[] { 2, 3 })
            {
                int Ytest = 6;
                int Qin = h1 * Ytest * Ytest;      // 72 or 108
                int Mtop = 2 * Qin;                // 144 or 216
                int Prad = 4 * h1 * Ytest * Ytest; // 288 or 432
                int Ptop = NextPow2(45 * Mtop);    // 8192 or 16384
                double alphaTop, ampTop, topErr;
                double[] fBall = BuildDampedRadialTopBall(Mtop, Ptop, out alphaTop, out ampTop, out topErr);
                Complex[] iHat = BuildRadialPlateauDft(Qin, Prad);

                double l1Norm = 0.0;
                for (int u = 0; u < Prad; u++) l1Norm += Complex.Abs(iHat[u]) / Prad;

                int Kscan = (h1 == 2) ? 20 : 16; // max Q = 800 or 768 > Prad, < Ptop
                double z1Err = 0.0, z23Leak = 0.0;
                long[] exSums = new long[nodes97.Length];
                double[] wSums = new double[nodes97.Length];

                if (h1 == 2)
                {
                    for (int k1 = -Kscan; k1 <= Kscan; k1++)
                        for (int k2 = -Kscan; k2 <= Kscan; k2++)
                        {
                            int Q = k1 * k1 + k2 * k2;
                            double W = fBall[Q] * EvalRadialPlateauFourier(iHat, Q, Prad);
                            if (Q <= Qin) z1Err = Math.Max(z1Err, Math.Abs(W - 1.0));
                            else z23Leak = Math.Max(z23Leak, Math.Abs(W));
                            long expR = ModLong(k1 + 3L * k2, 96);
                            for (int ni = 0; ni < nodes97.Length; ni++)
                            {
                                long pv = PowMod(nodes97[ni], expR, 97);
                                if (Q <= Qin) exSums[ni] += pv;
                                wSums[ni] += W * pv;
                            }
                        }
                }
                else
                {
                    for (int k1 = -Kscan; k1 <= Kscan; k1++)
                        for (int k2 = -Kscan; k2 <= Kscan; k2++)
                            for (int k3 = -Kscan; k3 <= Kscan; k3++)
                            {
                                int Q = k1 * k1 + k2 * k2 + k3 * k3;
                                double W = fBall[Q] * EvalRadialPlateauFourier(iHat, Q, Prad);
                                if (Q <= Qin) z1Err = Math.Max(z1Err, Math.Abs(W - 1.0));
                                else z23Leak = Math.Max(z23Leak, Math.Abs(W));
                                long expR = ModLong(k1 + 3L * k2 + 5L * k3, 96);
                                for (int ni = 0; ni < nodes97.Length; ni++)
                                {
                                    long pv = PowMod(nodes97[ni], expR, 97);
                                    if (Q <= Qin) exSums[ni] += pv;
                                    wSums[ni] += W * pv;
                                }
                            }
                }

                int broken = 0; double maxModErr = 0.0;
                for (int ni = 0; ni < nodes97.Length; ni++)
                {
                    double d = Math.Abs(wSums[ni] - exSums[ni]);
                    maxModErr = Math.Max(maxModErr, d);
                    if (Math.Abs(wSums[ni] - Math.Round(wSums[ni])) > 0.10 || (long)Math.Round(wSums[ni]) != exSums[ni]) broken++;
                }
                Assert(z1Err < 1e-5 && z23Leak < 1e-5 && l1Norm <= 6.0 && broken == 0 && maxModErr < 1e-4,
                    "Direct g=0 radial check failed for h1=" + h1);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        h1={0}, Q_in={1,3}, P_rad={2,3}, ||c||_1={3:F3}<=6.0: Z1_err={4:E2}, Z2/3_leak={5:E2}, mod-97={6}/8 broken (maxErr={7:E2}) PASS",
                    h1, Qin, Prad, l1Norm, z1Err, z23Leak, broken, maxModErr));
            }

            // A.2 Shrunk S_macro = 2 + 2*h1 Zero-Omission Concrete Bit-Op Budget & Honest Outer-Constant Audit
            Console.WriteLine("\n  A.2) Shrunk S_macro = 2 + 2*h1 Zero-Omission Bit-Op Budget & Honest Outer-Constant 2^{2C sqrt(n)} Audit:");
            Func<int, double, int, double[]> evalBudgetAtD = delegate(int n, double outerC, int d)
            {
                int a = (int)Math.Ceiling(Math.Sqrt(n));
                int k = (int)Math.Ceiling(n / (4.0 * a));
                double B = Math.Pow(2.0, k) * Math.Pow(2.0, k) + Math.Pow(2.0, k) + 1.0;
                double logB = Math.Log(B, 2.0);
                int h1 = d / 2;
                double logY = Math.Max(logB, (0.5 * n) / d);
                int g = Math.Max(1, (int)Math.Ceiling(logY / logB));
                int bBr = 2 + 2 * g;
                int sMac3 = 2 + 3 * h1;
                int sMac2 = 2 + 2 * h1;
                int sFull = 2 + h1 * bBr;
                int sMac4 = 4 + 2 * h1;

                double log2Nnodes = 2.0 * logY;
                double log2Prad = Math.Log(4.0 * h1, 2.0) + 2.0 * logY;
                double normC1 = 2.0 + (2.0 / Math.PI) * (log2Prad * Math.Log(2.0));
                int dBfilt = (int)Math.Ceiling(Math.Log(normC1, 2.0));
                int bReq = n + (int)Math.Ceiling(log2Nnodes + log2Prad) + dBfilt;
                double bitMul = Math.Log(bReq * Math.Log(bReq, 2.0), 2.0);
                double log2Stage1 = log2Nnodes + Math.Log(Math.Max(1.0, log2Nnodes) * 64.0, 2.0);
                double log2OuterCalls = log2Prad + 2.0 * logY + (0.5 * d) * Math.Log(n, 2.0) + 2.0 * outerC * Math.Sqrt(n);

                Func<double, double> tot = delegate(double inner)
                {
                    double s2 = log2OuterCalls + inner + bitMul;
                    double hi = Math.Max(log2Stage1, s2);
                    return hi + Math.Log(1.0 + Math.Pow(2.0, Math.Min(log2Stage1, s2) - hi), 2.0);
                };

                double tFull = tot(Math.Log(sFull + 1.0, 2.0) + 2.0 * sFull);
                double tMac3 = tot(Math.Log(sMac3 + 1.0, 2.0) + 2.0 * sMac3);
                double tMac2 = tot(Math.Log(sMac2 + 1.0, 2.0) + 2.0 * sMac2);
                double searchMult = Math.Log((double)n * d, 2.0);
                double tFullSearch2 = tMac2 + searchMult;
                double tFullSearch4 = tot(Math.Log(sMac4 + 1.0, 2.0) + 2.0 * sMac4) + searchMult;
                return new double[] { d, g, tFull, tMac3, tMac2, tFullSearch2, tFullSearch4 };
            };

            Func<int, double, double[]> evalBestBudget = delegate(int n, double outerC)
            {
                double[] best = null;
                for (int d = 4; d <= 36; d += 2)
                {
                    double[] cur = evalBudgetAtD(n, outerC, d);
                    if (best == null || cur[4] < best[4]) best = cur;
                }
                double rhoBitOps = 0.5 * n + Math.Log(12.0 * n * Math.Log(n, 2.0), 2.0);
                return new double[] { best[0], best[1], best[2], best[3], best[4], best[5], best[6], rhoBitOps };
            };

            foreach (int n in new int[] { 256, 384, 521, 768, 1024 })
            {
                double[] r = evalBestBudget(n, 0.0);
                double cCrit0 = (r[7] - r[4]) / (2.0 * Math.Sqrt(n));
                double cCritSearch = (r[7] - r[5]) / (2.0 * Math.Sqrt(n));
                if (n == 256) Assert(r[4] < r[7] && r[5] > r[7], "Expected DenseMac2(256) < Rho < FullSearch2(256)");
                if (n == 384) Assert(r[5] < r[7], "Expected FullSearch2(384) < Rho(384)");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        n={0,4} (d={1,2}, g={2}): DenseFull={3,6:F2}b | DenseMac3={4,6:F2}b | DenseMac2={5,6:F2}b | FullSearch2={6,6:F2}b | FullSearch4={7,6:F2}b | Rho={8,6:F2}b | C_crit(0/Srch)=({9:F3},{10:F3})",
                    n, (int)r[0], (int)r[1], r[2], r[3], r[4], r[5], r[6], r[7], cCrit0, cCritSearch));
            }
            Console.WriteLine("        Outer-constant sensitivity scan on [128..1600] (step 32):");
            foreach (double outerC in new double[] { 0.0, 0.25, 0.50, 0.75, 1.00 })
            {
                int crossDense2 = -1, crossSearch2 = -1, crossSearch4 = -1;
                for (int n = 128; n <= 1600; n += 32)
                {
                    double[] r = evalBestBudget(n, outerC);
                    if (crossDense2 < 0 && r[4] < r[7]) crossDense2 = n;
                    if (crossSearch2 < 0 && r[5] < r[7]) crossSearch2 = n;
                    if (crossSearch4 < 0 && r[6] < r[7]) crossSearch4 = n;
                }
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "          outerC = {0:F2} (+{1,4:F1}b @ 256): n*(DenseMac2)={2,4}, n*(FullSearch2)={3,4}, n*(FullSearch4)={4,4}",
                    outerC, 2.0 * outerC * 16.0, crossDense2, crossSearch2, crossSearch4));
            }
            Console.WriteLine("  [PASS] Part A completed.");
        }

        // =====================================================================
        // PART B: Live Genus-2 4-Chain Indicator on C/F_p: y^2 = x^5 + a
        // =====================================================================

        static long[] PolyTrim(long[] a, long p)
        {
            int n = a.Length; while (n > 1 && ModLong(a[n - 1], p) == 0) n--;
            long[] res = new long[n]; for (int i = 0; i < n; i++) res[i] = ModLong(a[i], p); return res;
        }
        static int PolyDeg(long[] a, long p) { for (int i = a.Length - 1; i >= 0; i--) if (ModLong(a[i], p) != 0) return i; return -1; }
        static bool PolyIsZero(long[] a, long p) { return PolyDeg(a, p) < 0; }
        static long[] PolyMonic(long[] a, long p) { long[] t = PolyTrim(a, p); int d = PolyDeg(t, p); if (d < 0) return new long[] { 0 }; long inv = InvModGcd(t[d], p); for (int i = 0; i <= d; i++) t[i] = (t[i] * inv) % p; return t; }
        static long[] PolyAdd(long[] a, long[] b, long p) { int n = Math.Max(a.Length, b.Length); long[] r = new long[n]; for (int i = 0; i < n; i++) r[i] = ModLong((i < a.Length ? a[i] : 0) + (i < b.Length ? b[i] : 0), p); return PolyTrim(r, p); }
        static long[] PolySub(long[] a, long[] b, long p) { int n = Math.Max(a.Length, b.Length); long[] r = new long[n]; for (int i = 0; i < n; i++) r[i] = ModLong((i < a.Length ? a[i] : 0) - (i < b.Length ? b[i] : 0), p); return PolyTrim(r, p); }
        static long[] PolyScale(long[] a, long c, long p) { long cm = ModLong(c, p); long[] r = new long[a.Length]; for (int i = 0; i < a.Length; i++) r[i] = (ModLong(a[i], p) * cm) % p; return PolyTrim(r, p); }
        static long[] PolyMul(long[] a, long[] b, long p) { long[] r = new long[a.Length + b.Length - 1]; for (int i = 0; i < a.Length; i++) { long ai = ModLong(a[i], p); if (ai == 0) continue; for (int j = 0; j < b.Length; j++) r[i + j] = (r[i + j] + ai * ModLong(b[j], p)) % p; } return PolyTrim(r, p); }
        static void PolyDivMod(long[] a, long[] b, long p, out long[] q, out long[] rem)
        {
            int db = PolyDeg(b, p); Assert(db >= 0, "Poly div by 0"); long invB = InvModGcd(b[db], p);
            rem = PolyTrim(a, p); int da = PolyDeg(rem, p);
            if (da < db) { q = new long[] { 0 }; return; }
            q = new long[da - db + 1]; long[] rW = new long[da + 1]; for (int i = 0; i <= da; i++) rW[i] = (i < rem.Length) ? rem[i] : 0;
            for (int k = da - db; k >= 0; k--) { long lead = rW[k + db]; if (lead == 0) continue; long c = (lead * invB) % p; q[k] = c; for (int j = 0; j <= db; j++) rW[k + j] = ModLong(rW[k + j] - c * b[j], p); }
            q = PolyTrim(q, p); rem = PolyTrim(rW, p);
        }
        static void PolyExtGcd(long[] a, long[] b, long p, out long[] g, out long[] u, out long[] v)
        {
            long[] r0 = PolyTrim(a, p), r1 = PolyTrim(b, p), u0 = new long[] { 1 }, u1 = new long[] { 0 }, v0 = new long[] { 0 }, v1 = new long[] { 1 };
            while (!PolyIsZero(r1, p)) { long[] q, rem; PolyDivMod(r0, r1, p, out q, out rem); r0 = r1; r1 = rem; long[] nu = PolySub(u0, PolyMul(q, u1, p), p); u0 = u1; u1 = nu; long[] nv = PolySub(v0, PolyMul(q, v1, p), p); v0 = v1; v1 = nv; }
            int dg = PolyDeg(r0, p);
            if (dg >= 0) { long inv = InvModGcd(r0[dg], p); g = PolyScale(r0, inv, p); u = PolyScale(u0, inv, p); v = PolyScale(v0, inv, p); }
            else { g = new long[] { 0 }; u = new long[] { 0 }; v = new long[] { 0 }; }
        }
        static long PolyEval(long[] a, long x, long p) { long xm = ModLong(x, p), acc = 0; for (int i = a.Length - 1; i >= 0; i--) acc = (acc * xm + ModLong(a[i], p)) % p; return acc; }

        struct G2Div { public long[] U; public long[] V; }
        static G2Div CantorZero() { return new G2Div { U = new long[] { 1 }, V = new long[] { 0 } }; }
        static bool CantorIsZero(G2Div D, long p) { return PolyDeg(D.U, p) == 0; }
        static bool CantorEq(G2Div A, G2Div B, long p)
        {
            long[] u1 = PolyMonic(A.U, p), u2 = PolyMonic(B.U, p); if (u1.Length != u2.Length) return false;
            for (int i = 0; i < u1.Length; i++) if (u1[i] != u2[i]) return false;
            long[] q1, r1, q2, r2; PolyDivMod(A.V, u1, p, out q1, out r1); PolyDivMod(B.V, u2, p, out q2, out r2);
            if (r1.Length != r2.Length) return false; for (int i = 0; i < r1.Length; i++) if (r1[i] != r2[i]) return false; return true;
        }
        static G2Div CantorNeg(G2Div D, long p) { long[] q, vNeg; PolyDivMod(PolyScale(D.V, -1, p), D.U, p, out q, out vNeg); return new G2Div { U = D.U, V = vNeg }; }
        static G2Div CantorAdd(G2Div D1, G2Div D2, long[] f, long p)
        {
            if (CantorIsZero(D1, p)) return D2; if (CantorIsZero(D2, p)) return D1;
            long[] d1, e1, e2; PolyExtGcd(D1.U, D2.U, p, out d1, out e1, out e2);
            long[] d, c1, c2; PolyExtGcd(d1, PolyAdd(D1.V, D2.V, p), p, out d, out c1, out c2);
            long[] s1 = PolyMul(c1, e1, p), s2 = PolyMul(c1, e2, p), s3 = c2;
            long[] u, remU; PolyDivMod(PolyMul(D1.U, D2.U, p), PolyMul(d, d, p), p, out u, out remU);
            Assert(PolyIsZero(remU, p), "Cantor non-exact u"); u = PolyMonic(u, p);
            long[] vNum = PolyAdd(PolyAdd(PolyMul(PolyMul(s1, D1.U, p), D2.V, p), PolyMul(PolyMul(s2, D2.U, p), D1.V, p), p), PolyMul(s3, PolyAdd(PolyMul(D1.V, D2.V, p), f, p), p), p);
            long[] vDivD, remV, qV, v; PolyDivMod(vNum, d, p, out vDivD, out remV);
            Assert(PolyIsZero(remV, p), "Cantor non-exact v"); PolyDivMod(vDivD, u, p, out qV, out v);
            while (PolyDeg(u, p) > 2)
            {
                long[] uP, remR, qVR, vP; PolyDivMod(PolySub(f, PolyMul(v, v, p), p), u, p, out uP, out remR);
                Assert(PolyIsZero(remR, p), "Cantor red non-exact"); uP = PolyMonic(uP, p);
                PolyDivMod(PolyScale(v, -1, p), uP, p, out qVR, out vP); u = uP; v = vP;
            }
            return new G2Div { U = PolyMonic(u, p), V = v };
        }
        static G2Div CantorMul(long k, G2Div D, long[] f, long p)
        {
            if (k < 0) { D = CantorNeg(D, p); k = -k; }
            G2Div acc = CantorZero(), cur = D;
            while (k > 0) { if ((k & 1) == 1) acc = CantorAdd(acc, cur, f, p); cur = CantorAdd(cur, cur, f, p); k >>= 1; }
            return acc;
        }
        static G2Div CantorPhiZeta5(G2Div D, long zeta5, long p)
        {
            int d = PolyDeg(D.U, p); if (d == 0) return CantorZero();
            long[] uNew = new long[d + 1]; for (int k = 0; k <= d; k++) uNew[k] = (ModLong(D.U[k], p) * PowMod(zeta5, d - k, p)) % p;
            long[] vNew = new long[d]; for (int k = 0; k < d; k++) { long vk = (k < D.V.Length) ? ModLong(D.V[k], p) : 0; vNew[k] = (vk * PowMod(zeta5, (5 - k) % 5, p)) % p; }
            return new G2Div { U = PolyTrim(uNew, p), V = PolyTrim(vNew, p) };
        }
        static long ComputeGenus2Order(long p, long a)
        {
            long n1 = 1, halfP = (p - 1) / 2;
            for (long x = 0; x < p; x++) { long fx = ModLong(PowMod(x, 5, p) + a, p); if (fx == 0) n1 += 1; else if (PowMod(fx, halfP, p) == 1) n1 += 2; }
            long nr = 2; while (PowMod(nr, halfP, p) == 1) nr++;
            long n2 = 1;
            for (long c0 = 0; c0 < p; c0++) for (long c1 = 0; c1 < p; c1++)
            {
                long sq0 = (c0 * c0 + (c1 * c1 % p) * nr) % p, sq1 = (2 * c0 * c1) % p;
                long q0 = (sq0 * sq0 + (sq1 * sq1 % p) * nr) % p, q1 = (2 * sq0 * sq1) % p;
                long f0 = (q0 * c0 + (q1 * c1 % p) * nr + a) % p, f1 = (q0 * c1 + q1 * c0) % p;
                if (f0 == 0 && f1 == 0) { n2 += 1; continue; }
                long norm = ModLong(f0 * f0 - (f1 * f1 % p) * nr, p);
                if (PowMod(norm, halfP, p) == 1) n2 += 2;
            }
            long e1 = p + 1 - n1, twoE2 = n2 - p * p - 1 + e1 * e1;
            return p * p + 1 - (p + 1) * e1 + (twoE2 / 2);
        }
        static G2Div SampleRandomDiv(Random rng, long[] f, long a, long p)
        {
            long halfP = (p - 1) / 2;
            for (int tries = 0; tries < 500; tries++)
            {
                long x1 = rng.Next((int)p), fx1 = ModLong(PowMod(x1, 5, p) + a, p);
                if (fx1 == 0 || PowMod(fx1, halfP, p) != 1) continue;
                long y1 = 1; while ((y1 * y1) % p != fx1) y1++; if (rng.Next(2) == 1) y1 = ModLong(-y1, p);
                G2Div D1 = new G2Div { U = new long[] { ModLong(-x1, p), 1 }, V = new long[] { y1 } };
                long x2 = rng.Next((int)p), fx2 = ModLong(PowMod(x2, 5, p) + a, p);
                if (fx2 == 0 || PowMod(fx2, halfP, p) != 1) return D1;
                long y2 = 1; while ((y2 * y2) % p != fx2) y2++; if (rng.Next(2) == 1) y2 = ModLong(-y2, p);
                return CantorAdd(D1, new G2Div { U = new long[] { ModLong(-x2, p), 1 }, V = new long[] { y2 } }, f, p);
            }
            throw new Exception("Could not sample divisor");
        }

        // Mumford tuple extractor on deg u == 2
        static void ExtractMumford2(G2Div D, long p, out long u1, out long u0, out long v1, out long v0)
        {
            Assert(PolyDeg(D.U, p) == 2, "Expected deg U == 2");
            u0 = ModLong(D.U[0], p);
            u1 = ModLong(D.U[1], p);
            v0 = (D.V.Length > 0) ? ModLong(D.V[0], p) : 0;
            v1 = (D.V.Length > 1) ? ModLong(D.V[1], p) : 0;
        }

        // Kummer coordinates (K1, K2, K3, K4) in P^3
        static long[] KummerCoords(G2Div D, long p)
        {
            int d = PolyDeg(D.U, p);
            if (d == 0) return new long[] { 0, 0, 0, 1 };
            if (d == 1)
            {
                long u0 = ModLong(D.U[0], p);
                return new long[] { 0, 1, ModLong(-u0, p), (u0 * u0) % p };
            }
            long u1, u0d, v1, v0;
            ExtractMumford2(D, p, out u1, out u0d, out v1, out v0);
            long k4 = ModLong(v1 * v1 + u1 * ModLong(u1 * u1 - u0d, p), p);
            return new long[] { 1, ModLong(-u1, p), u0d, k4 };
        }

        static long EvalWp111(long u1, long u0, long v1, long v0, long p)
        {
            long u1_2 = (u1 * u1) % p, u1_3 = (u1_2 * u1) % p, v1_3 = ((v1 * v1) % p * v1) % p;
            return ModLong(-2 * v1_3 - 2 * ((u1_3 * v1) % p) + 6 * (((u1 * u0) % p * v1) % p)
                - 4 * ((u1_2 * v0) % p) + 2 * ((u0 * v0) % p), p);
        }

        static long EvalNt2(long u1, long u0, long v1, long v0, long p)
        {
            long u1_2 = (u1 * u1) % p;
            return ModLong(2 * ((v1 * v0) % p) + 2 * ((u1_2 * u0) % p), p);
        }

        static void TryEvalGrantT1T2(G2Div D, long p, out bool hasT1, out long t1, out bool hasT2, out long t2, out long wp111Out)
        {
            int d = PolyDeg(D.U, p);
            if (d == 0) { hasT1 = true; t1 = 0; hasT2 = true; t2 = 0; wp111Out = 0; return; }
            if (d == 1)
            {
                long x0 = ModLong(-D.U[0], p);
                long y0 = (D.V.Length > 0) ? ModLong(D.V[0], p) : 0;
                hasT1 = false; t1 = 0;
                wp111Out = 0;
                if (x0 != 0 && y0 != 0)
                {
                    hasT2 = true;
                    long x0_3 = ((x0 * x0) % p * x0) % p;
                    t2 = ModLong(-y0 * InvModGcd(x0_3, p), p);
                }
                else { hasT2 = false; t2 = 0; }
                return;
            }
            long u1, u0, v1, v0;
            ExtractMumford2(D, p, out u1, out u0, out v1, out v0);
            long k4 = ModLong(v1 * v1 + u1 * ModLong(u1 * u1 - u0, p), p);
            long wp = EvalWp111(u1, u0, v1, v0, p);
            long nt2 = EvalNt2(u1, u0, v1, v0, p);
            wp111Out = wp;
            if (wp == 0) { hasT1 = false; t1 = 0; hasT2 = false; t2 = 0; return; }
            long invWp = InvModGcd(wp, p);
            hasT1 = true; t1 = ModLong(-2 * k4 * invWp, p);
            hasT2 = true; t2 = ModLong(nt2 * invWp, p);
        }

        // Fixed-precision Laurent series mod p: sum_{i=0}^{Len-1} C[i] * t^{Ord + i}
        struct Laurent
        {
            public readonly long P;
            public readonly int Ord;
            public readonly long[] C;
            public const int Len = 16;

            public Laurent(long p, int ord, long[] c)
            {
                P = p;
                long[] nc = new long[Len];
                int n = Math.Min(Len, c.Length);
                for (int i = 0; i < n; i++) nc[i] = ModLong(c[i], p);
                int shift = 0;
                while (shift < Len - 1 && nc[shift] == 0) shift++;
                if (nc[shift] == 0) { Ord = 0; C = new long[Len]; }
                else
                {
                    Ord = ord + shift;
                    C = new long[Len];
                    for (int i = 0; i + shift < Len; i++) C[i] = nc[i + shift];
                }
            }
            public static Laurent Const(long p, long val) { long[] c = new long[Len]; c[0] = ModLong(val, p); return new Laurent(p, 0, c); }
            public static Laurent Zero(long p) { return new Laurent(p, 0, new long[Len]); }
            public bool IsZero { get { for (int i = 0; i < Len; i++) if (C[i] != 0) return false; return true; } }
            public long CoeffAt(int exp) { int idx = exp - Ord; return (idx >= 0 && idx < Len) ? C[idx] : 0; }
            public static Laurent Scale(Laurent a, long s) { long[] c = new long[Len]; for (int i = 0; i < Len; i++) c[i] = (a.C[i] * ModLong(s, a.P)) % a.P; return new Laurent(a.P, a.Ord, c); }
            public static Laurent Neg(Laurent a) { return Scale(a, a.P - 1); }
            public static Laurent Add(Laurent a, Laurent b)
            {
                if (a.IsZero) return b; if (b.IsZero) return a;
                int minO = Math.Min(a.Ord, b.Ord); long[] c = new long[Len];
                for (int i = 0; i < Len; i++) c[i] = ModLong(a.CoeffAt(minO + i) + b.CoeffAt(minO + i), a.P);
                return new Laurent(a.P, minO, c);
            }
            public static Laurent Sub(Laurent a, Laurent b) { return Add(a, Neg(b)); }
            public static Laurent Mul(Laurent a, Laurent b)
            {
                if (a.IsZero || b.IsZero) return Zero(a.P);
                long[] c = new long[Len];
                for (int i = 0; i < Len; i++) if (a.C[i] != 0) for (int j = 0; i + j < Len; j++) c[i + j] = (c[i + j] + a.C[i] * b.C[j]) % a.P;
                return new Laurent(a.P, a.Ord + b.Ord, c);
            }
            public static Laurent Inv(Laurent a)
            {
                Assert(!a.IsZero && a.C[0] != 0, "Laurent inverse of zero");
                long inv0 = InvModGcd(a.C[0], a.P);
                long[] g = new long[Len]; g[0] = inv0;
                for (int n = 1; n < Len; n++)
                {
                    long acc = 0;
                    for (int i = 1; i <= n; i++) acc = (acc + a.C[i] * g[n - i]) % a.P;
                    g[n] = ModLong(-inv0 * acc, a.P);
                }
                return new Laurent(a.P, -a.Ord, g);
            }
            public static Laurent Div(Laurent a, Laurent b) { return Mul(a, Inv(b)); }
            public static Laurent SqrtOnePlus(long p, Laurent eps)
            {
                Assert(eps.IsZero || eps.Ord > 0, "Sqrt(1+eps) requires positive valuation");
                Laurent acc = Const(p, 1), curPow = Const(p, 1);
                // Binomial coeff C(1/2, k) mod p for k = 1..7
                long inv2 = InvModGcd(2, p);
                long bin = 1;
                for (int k = 1; k <= 7; k++)
                {
                    bin = (bin * ModLong(1 - 2 * (k - 1), p) % p) * InvModGcd(2 * k, p) % p;
                    curPow = Mul(curPow, eps);
                    acc = Add(acc, Scale(curPow, bin));
                }
                return acc;
            }
        }

        // Formal Cantor composition of two deg<=2 divisors D1, D2 with distinct roots over F_p((t))
        static void LaurentCantorAdd(Laurent[] U1, Laurent[] V1, Laurent[] U2, Laurent[] V2, long aCurve, long p,
            out Laurent[] Uout, out Laurent[] Vout)
        {
            // U_i = x^2 + U_i[1]*x + U_i[0], V_i = V_i[1]*x + V_i[0]
            // Generic Resultant / Bezout when gcd(U1, U2) = 1:
            // Product Uprod = U1 * U2 (deg 4: x^4 + p3 x^3 + p2 x^2 + p1 x + p0)
            Laurent one = Laurent.Const(p, 1);
            Laurent p0 = Laurent.Mul(U1[0], U2[0]);
            Laurent p1 = Laurent.Add(Laurent.Mul(U1[1], U2[0]), Laurent.Mul(U1[0], U2[1]));
            Laurent p2 = Laurent.Add(Laurent.Add(U1[0], U2[0]), Laurent.Mul(U1[1], U2[1]));
            Laurent p3 = Laurent.Add(U1[1], U2[1]);
            // Bezout U1*e1 + U2*e2 = 1 via resultant of quadratics U1, U2:
            Laurent dU1 = Laurent.Sub(U1[1], U2[1]), dU0 = Laurent.Sub(U1[0], U2[0]); // U1 - U2 = dU1*x + dU0
            // Wait: simpler! Resultant res = dU0*(dU0 - dU1*U2[1]) + dU1^2*U2[0]
            // Use explicit Sylvester inverse (since generic deg <= 1 remainder):
            // Let r(x) = dU1*x + dU0; eliminate x against U2 = x^2 + U2[1]*x + U2[0]:
            // dU1 * U2 - (x + U2[1] - dU0/dU1 ...) => multiply by dU1^2 to stay division-free!
            // Wait: over Laurent field, just run 2-step PolyExtGcd of deg-2 quadratics in O(1)!
            // Step 1: U1 - U2 = dU1*x + dU0. Assume dU1 != 0 (generic here!).
            Assert(!dU1.IsZero, "Expected distinct x1+x2 in LaurentCantorAdd");
            Laurent q1a = Laurent.Inv(dU1); // coeff of x in U2 / (dU1 x + dU0) = 1/dU1
            Laurent r1 = Laurent.Sub(U2[1], Laurent.Mul(dU0, q1a));
            Laurent rem2 = Laurent.Sub(U2[0], Laurent.Mul(dU0, Laurent.Mul(r1, q1a)));
            Assert(!rem2.IsZero, "Singular resultant in LaurentCantorAdd");
            Laurent invRem = Laurent.Inv(rem2);
            // U2 = (x * q1a + r1*q1a) * (U1 - U2) + rem2 =>
            // rem2 = U2 - (x*q1a + r1*q1a)*(U1 - U2)
            // => U1 * (-(x*q1a + r1*q1a)) + U2 * (1 + x*q1a + r1*q1a) = rem2
            Laurent e1_1 = Laurent.Neg(q1a);
            Laurent e1_0 = Laurent.Neg(Laurent.Mul(r1, q1a));
            // Compute V = e1*(V2 - V1)*U1 + V1 mod Uprod
            // Wait: if U1*e1 + U2*e2 = 1, then Vtilde = (U1*e1*V2 + U2*e2*V1) mod Uprod = V1 + U1*e1*(V2 - V1) mod Uprod
            Laurent dv1 = Laurent.Sub(V2[1], V1[1]), dv0 = Laurent.Sub(V2[0], V1[0]);
            // S(x) = invRem * (e1_1 x + e1_0) * (dv1 x + dv0) = s2 x^2 + s1 x + s0
            Laurent s2 = Laurent.Mul(invRem, Laurent.Mul(e1_1, dv1));
            Laurent s1 = Laurent.Mul(invRem, Laurent.Add(Laurent.Mul(e1_1, dv0), Laurent.Mul(e1_0, dv1)));
            Laurent s0 = Laurent.Mul(invRem, Laurent.Mul(e1_0, dv0));
            // Reduce S(x) mod U2(x) first so deg S <= 1! (Since U1 * (S mod U2) == U1 * S mod U1*U2!!)
            // s2*(x^2) = s2*(-U2[1]*x - U2[0]) mod U2
            Laurent qS1 = Laurent.Sub(s1, Laurent.Mul(s2, U2[1]));
            Laurent qS0 = Laurent.Sub(s0, Laurent.Mul(s2, U2[0]));
            // Now Vtilde = V1 + U1*(qS1*x + qS0) (exact deg <= 3!)
            Laurent vt3 = Laurent.Mul(one, qS1);
            Laurent vt2 = Laurent.Add(Laurent.Mul(U1[1], qS1), qS0);
            Laurent vt1 = Laurent.Add(V1[1], Laurent.Add(Laurent.Mul(U1[0], qS1), Laurent.Mul(U1[1], qS0)));
            Laurent vt0 = Laurent.Add(V1[0], Laurent.Mul(U1[0], qS0));
            // Reduce step 1: f - Vtilde^2 divided by Uprod -> Ured (deg 2, Wait deg(Vtilde^2) = 6, divided by Uprod (deg 4) -> deg 2 monic!).
            // Compute W(x) = Vtilde^2 - (x^5 + a): coeffs c6..c0
            Laurent[] vt = new Laurent[] { vt0, vt1, vt2, vt3 };
            Laurent[] w = new Laurent[7];
            for (int i = 0; i < 7; i++) w[i] = Laurent.Zero(p);
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) w[i + j] = Laurent.Add(w[i + j], Laurent.Mul(vt[i], vt[j]));
            w[5] = Laurent.Sub(w[5], one);
            w[0] = Laurent.Sub(w[0], Laurent.Const(p, aCurve));
            // Divide W (deg 6) by Uprod = x^4 + p3 x^3 + p2 x^2 + p1 x + p0 -> Q_w (deg 2): uRed2 x^2 + uRed1 x + uRed0
            Laurent uR2 = w[6];
            Laurent rem5 = Laurent.Sub(w[5], Laurent.Mul(uR2, p3));
            Laurent rem4 = Laurent.Sub(w[4], Laurent.Mul(uR2, p2));
            Laurent rem3 = Laurent.Sub(w[3], Laurent.Mul(uR2, p1));
            Laurent rem2w = Laurent.Sub(w[2], Laurent.Mul(uR2, p0));
            Laurent uR1 = rem5;
            rem4 = Laurent.Sub(rem4, Laurent.Mul(uR1, p3));
            rem3 = Laurent.Sub(rem3, Laurent.Mul(uR1, p2));
            rem2w = Laurent.Sub(rem2w, Laurent.Mul(uR1, p1));
            Laurent uR0 = rem4;
            Laurent invUR2 = Laurent.Inv(uR2);
            Uout = new Laurent[] { Laurent.Mul(uR0, invUR2), Laurent.Mul(uR1, invUR2) };
            // Vout = -Vtilde mod (x^2 + Uout[1]x + Uout[0])
            Laurent nv3 = Laurent.Neg(vt3), nv2 = Laurent.Neg(vt2), nv1 = Laurent.Neg(vt1), nv0 = Laurent.Neg(vt0);
            // Eliminate nv3 * x^3 -> -nv3*(Uout[1] x^2 + Uout[0] x)
            nv2 = Laurent.Sub(nv2, Laurent.Mul(nv3, Uout[1]));
            nv1 = Laurent.Sub(nv1, Laurent.Mul(nv3, Uout[0]));
            // Eliminate nv2 * x^2 -> -nv2*(Uout[1] x + Uout[0])
            nv1 = Laurent.Sub(nv1, Laurent.Mul(nv2, Uout[1]));
            nv0 = Laurent.Sub(nv0, Laurent.Mul(nv2, Uout[0]));
            Vout = new Laurent[] { nv0, nv1 };
        }

        // Exact F_p[eps]/(eps^2) tangent pair (a + b*eps)
        struct DualFp
        {
            public readonly long A;
            public readonly long B;
            public readonly long P;
            public DualFp(long a, long b, long p) { P = p; A = ModLong(a, p); B = ModLong(b, p); }
            public static DualFp Add(DualFp x, DualFp y) { return new DualFp(x.A + y.A, x.B + y.B, x.P); }
            public static DualFp Sub(DualFp x, DualFp y) { return new DualFp(x.A - y.A, x.B - y.B, x.P); }
            public static DualFp Mul(DualFp x, DualFp y) { return new DualFp(x.A * y.A, x.A * y.B + x.B * y.A, x.P); }
            public static DualFp Scale(long s, DualFp x) { return new DualFp(s * x.A, s * x.B, x.P); }
        }

        static List<int> BuildSmallChain(long target)
        {
            List<int> steps = new List<int>();
            long rem = target;
            while (rem >= 2) { steps.Add(2); rem -= 2; }
            if (rem == 1) steps.Add(1);
            while (rem <= -2) { steps.Add(-2); rem += 2; }
            if (rem == -1) steps.Add(-1);
            return steps;
        }

        static int[] SolveHomogKernelModP(long[,] mat, long p, out long[] vec)
        {
            int R = mat.GetLength(0), C = mat.GetLength(1);
            long[,] m = new long[R, C];
            for (int i = 0; i < R; i++) for (int j = 0; j < C; j++) m[i, j] = ModLong(mat[i, j], p);
            int[] pivCol = new int[R]; for (int i = 0; i < R; i++) pivCol[i] = -1;
            int rank = 0; bool[] isPivCol = new bool[C];
            for (int col = 0; col < C && rank < R; col++)
            {
                int piv = -1; for (int r = rank; r < R; r++) if (m[r, col] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int c = col; c < C; c++) { long t = m[rank, c]; m[rank, c] = m[piv, c]; m[piv, c] = t; }
                long inv = InvModGcd(m[rank, col], p);
                for (int c = col; c < C; c++) m[rank, c] = (m[rank, c] * inv) % p;
                for (int r = 0; r < R; r++) { if (r == rank || m[r, col] == 0) continue; long f = m[r, col]; for (int c = col; c < C; c++) m[r, c] = ModLong(m[r, c] - f * m[rank, c], p); }
                pivCol[rank] = col; isPivCol[col] = true; rank++;
            }
            vec = new long[C]; if (rank == C) return new int[] { rank, 0 };
            int freeCol = -1; for (int c = C - 1; c >= 0; c--) if (!isPivCol[c]) { freeCol = c; break; }
            vec[freeCol] = 1; for (int r = 0; r < rank; r++) vec[pivCol[r]] = ModLong(-m[r, freeCol], p);
            return new int[] { rank, C - rank };
        }

        static void RunPartB()
        {
            Console.WriteLine("\n==========================================================================================");
            Console.WriteLine("PART B: LIVE GENUS-2 4-CHAIN INDICATOR Omega_{g=2}^{(1)}, Omega_{g=2}^{(2)} (c = sqrt(2))");
            Console.WriteLine("==========================================================================================");

            // B.1a Exact Formal Laurent Series F_61((t)) verification for Grant (t1, t2)
            Console.WriteLine("\n  B.1a) Formal Group F_61((t)) Verification of Grant Uniformizers (t1, t2) on y^2 = x^5 + 2:");
            {
                long pF = 61, aF = 2;
                // Case 1: Generic c1=1, c2=2: x1 = t^-2, y1 = t^-5*S1; x2 = 4*t^-2, y2 = -32*t^-5*S2
                Laurent tPow10_c1 = new Laurent(pF, 10, new long[] { aF });
                Laurent tPow10_c2 = new Laurent(pF, 10, new long[] { ModLong(aF * InvModGcd(1024, pF), pF) }); // (4^-5) = 1/1024
                Laurent x1_1 = new Laurent(pF, -2, new long[] { 1 });
                Laurent y1_1 = Laurent.Mul(new Laurent(pF, -5, new long[] { 1 }), Laurent.SqrtOnePlus(pF, tPow10_c1));
                Laurent x2_1 = new Laurent(pF, -2, new long[] { 4 });
                Laurent y2_1 = Laurent.Mul(new Laurent(pF, -5, new long[] { pF - 32 }), Laurent.SqrtOnePlus(pF, tPow10_c2));

                Laurent dx1 = Laurent.Sub(x1_1, x2_1), dy1 = Laurent.Sub(y1_1, y2_1);
                Laurent u1_1 = Laurent.Neg(Laurent.Add(x1_1, x2_1)), u0_1 = Laurent.Mul(x1_1, x2_1);
                Laurent v1_1 = Laurent.Div(dy1, dx1);
                Laurent v0_1 = Laurent.Div(Laurent.Sub(Laurent.Mul(y2_1, x1_1), Laurent.Mul(y1_1, x2_1)), dx1);
                Laurent k4_1 = Laurent.Add(Laurent.Mul(v1_1, v1_1), Laurent.Mul(u1_1, Laurent.Sub(Laurent.Mul(u1_1, u1_1), u0_1)));
                Laurent wp_1 = Laurent.Sub(Laurent.Add(
                    Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(v1_1, v1_1), v1_1), -2),
                                Laurent.Scale(Laurent.Mul(Laurent.Mul(Laurent.Mul(u1_1, u1_1), u1_1), v1_1), -2)),
                    Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_1, u0_1), v1_1), 6),
                                Laurent.Scale(Laurent.Mul(u0_1, v0_1), 2))),
                    Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_1, u1_1), v0_1), 4));
                Laurent nt2_1 = Laurent.Add(Laurent.Scale(Laurent.Mul(v1_1, v0_1), 2), Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_1, u1_1), u0_1), 2));
                Laurent t1_1 = Laurent.Div(Laurent.Scale(k4_1, -2), wp_1);
                Laurent t2_1 = Laurent.Div(nt2_1, wp_1);
                long expNegQuarter = ModLong(-InvModGcd(4, pF), pF); // 15
                long expNegHalf = ModLong(-InvModGcd(2, pF), pF);    // 30
                Assert(t1_1.Ord == 3 && t1_1.C[0] == expNegQuarter && t1_1.C[1] == 0, "Generic t1 series mismatch");
                Assert(t2_1.Ord == 1 && t2_1.C[0] == expNegHalf && t2_1.C[1] == 0, "Generic t2 series mismatch");

                // Case 2: Near-opposite alpha=2: x1 = t^-2, x2 = t^-2*(1+2t^2)^-2, y1 = t^-5*S1, y2 = -t^-5*(1+2t^2)^-5*S2
                Laurent oneP2t2 = new Laurent(pF, 0, new long[] { 1, 0, 2 });
                Laurent oneP2t2Inv = Laurent.Inv(oneP2t2);
                Laurent invSq = Laurent.Mul(oneP2t2Inv, oneP2t2Inv);
                Laurent inv5 = Laurent.Mul(Laurent.Mul(invSq, invSq), oneP2t2Inv);
                Laurent x2_2 = Laurent.Mul(x1_1, invSq);
                Laurent s2Arg = Laurent.Mul(new Laurent(pF, 10, new long[] { aF }), Laurent.Mul(inv5, inv5));
                Laurent y2_2 = Laurent.Neg(Laurent.Mul(Laurent.Mul(new Laurent(pF, -5, new long[] { 1 }), inv5), Laurent.SqrtOnePlus(pF, s2Arg)));
                Laurent dx2 = Laurent.Sub(x1_1, x2_2), dy2 = Laurent.Sub(y1_1, y2_2);
                Laurent u1_2 = Laurent.Neg(Laurent.Add(x1_1, x2_2)), u0_2 = Laurent.Mul(x1_1, x2_2);
                Laurent v1_2 = Laurent.Div(dy2, dx2);
                Laurent v0_2 = Laurent.Div(Laurent.Sub(Laurent.Mul(y2_2, x1_1), Laurent.Mul(y1_1, x2_2)), dx2);
                Laurent k4_2 = Laurent.Add(Laurent.Mul(v1_2, v1_2), Laurent.Mul(u1_2, Laurent.Sub(Laurent.Mul(u1_2, u1_2), u0_2)));
                Laurent wp_2 = Laurent.Sub(Laurent.Add(
                    Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(v1_2, v1_2), v1_2), -2),
                                Laurent.Scale(Laurent.Mul(Laurent.Mul(Laurent.Mul(u1_2, u1_2), u1_2), v1_2), -2)),
                    Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_2, u0_2), v1_2), 6),
                                Laurent.Scale(Laurent.Mul(u0_2, v0_2), 2))),
                    Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_2, u1_2), v0_2), 4));
                Laurent nt2_2 = Laurent.Add(Laurent.Scale(Laurent.Mul(v1_2, v0_2), 2), Laurent.Scale(Laurent.Mul(Laurent.Mul(u1_2, u1_2), u0_2), 2));
                Laurent t1_2 = Laurent.Div(Laurent.Scale(k4_2, -2), wp_2);
                Laurent t2_2 = Laurent.Div(nt2_2, wp_2);
                Assert(t1_2.Ord == 5 && t1_2.C[0] == 2 && t1_2.C[1] == 0, "Alpha=2 t1 series mismatch: ord=" + t1_2.Ord + ", c0=" + t1_2.C[0]);
                Assert(t2_2.Ord == 3 && t2_2.C[0] == 2 && t2_2.C[1] == 0, "Alpha=2 t2 series mismatch: ord=" + t2_2.Ord + ", c0=" + t2_2.C[0]);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        Generic c1=1,c2=2: t1 = {0}*t^3 + O(t^5) (-1/4={0}), t2 = {1}*t + O(t^3) (-1/2={1}) PASS",
                    t1_1.C[0], t2_1.C[0]));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        Near-opp alpha=2:  t1 = {0}*t^5 + O(t^7),          t2 = {1}*t^3 + O(t^5) PASS",
                    t1_2.C[0], t2_2.C[0]));
            }

            // B.1b & B.2 Exhaustive Curve Sweep across p in {11, 31, 41, 61}
            Console.WriteLine("\n  B.1b & B.2) Live 4-Chain Indicator Omega_{g=2}^{(1)}, Omega_{g=2}^{(2)} on C/F_p: y^2 = x^5 + a:");
            long[] candidatePrimes = new long[] { 11, 31, 41, 61, 71, 101 };
            int testedCurves = 0;
            bool checkedLaurentChain = false;

            foreach (long p in candidatePrimes)
            {
                if (testedCurves >= 4) break;
                long zeta5 = 2; while (zeta5 < p && (PowMod(zeta5, 5, p) != 1 || zeta5 == 1)) zeta5++;
                long bestA = -1, bestOrder = 0, bestR = 0;
                for (long a = 1; a < p; a++)
                {
                    long ord = ComputeGenus2Order(p, a);
                    List<long> fs = DistinctPrimeFactors(ord);
                    long candR = 0;
                    for (int i = fs.Count - 1; i >= 0; i--) if (fs[i] >= 11 && fs[i] % 5 == 1) { candR = fs[i]; break; }
                    if (candR > bestR) { bestR = candR; bestA = a; bestOrder = ord; if (bestR >= 100) break; }
                }
                if (bestR < 11) continue;
                testedCurves++;

                long[] f = new long[] { bestA, 0, 0, 0, 0, 1 };
                Random rng = new Random((int)(1800 + p));
                long r = bestR;
                List<long> roots = new List<long>();
                for (long x = 2; x < r; x++) if ((PowMod(x, 4, r) + PowMod(x, 3, r) + PowMod(x, 2, r) + x + 1) % r == 0) roots.Add(x);

                G2Div G = CantorZero();
                long lam = 0, cofac = bestOrder / r; while (cofac % r == 0) cofac /= r;
                for (int tries = 0; tries < 200; tries++)
                {
                    G2Div D = CantorMul(cofac, SampleRandomDiv(rng, f, bestA, p), f, p);
                    if (CantorIsZero(D, p)) continue;
                    while (!CantorIsZero(CantorMul(r, D, f, p), p)) D = CantorMul(r, D, f, p);
                    if (CantorIsZero(D, p)) continue;
                    for (int ri = 0; ri < 4; ri++)
                    {
                        G2Div cur = D;
                        for (int rj = 0; rj < 4; rj++)
                        {
                            if (rj == ri) continue;
                            cur = CantorAdd(CantorPhiZeta5(cur, zeta5, p), CantorNeg(CantorMul(roots[rj], cur, f, p), p), f, p);
                        }
                        if (!CantorIsZero(cur, p) && CantorIsZero(CantorMul(r, cur, f, p), p) &&
                            CantorEq(CantorPhiZeta5(cur, zeta5, p), CantorMul(roots[ri], cur, f, p), p)) { G = cur; lam = roots[ri]; break; }
                    }
                    if (!CantorIsZero(G, p)) break;
                }
                Assert(!CantorIsZero(G, p), "Eigenvector G not found mod p=" + p);

                // 4D BKZ annihilator
                double[,] Bcols = new double[4, 4]; Bcols[0, 0] = r;
                for (int j = 1; j < 4; j++) { Bcols[0, j] = -ModLong(PowMod(lam, j, r), r); Bcols[j, j] = 1.0; }
                double[,] Ylat = new double[4, 4];
                for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { double acc = 0.0; for (int k = 0; k < 4; k++) acc += Bcols[k, i] * Bcols[k, j]; Ylat[i, j] = acc; }
                long maxAbsU; double[,] Ured = BkzSeysenReduceMetric(Ylat, 4, 5, out maxAbsU);
                long[,] Bred = new long[4, 4];
                for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { double acc = 0.0; for (int k = 0; k < 4; k++) acc += Bcols[i, k] * Ured[k, j]; Bred[i, j] = (long)Math.Round(acc); }

                long[] ann = null; long alpha1 = 0, alpha2 = 0;
                double bestNorm = 1e30;
                for (int c1 = 0; c1 < 4; c1++)
                    for (int c2 = -2; c2 <= 2; c2++)
                    {
                        long[] cand = new long[4];
                        double n2 = 0.0; bool allZ = true;
                        for (int i = 0; i < 4; i++)
                        {
                            cand[i] = Bred[i, c1] + (c2 != 0 ? c2 * Bred[i, (c1 + 1) % 4] : 0);
                            if (cand[i] != 0) allZ = false;
                            n2 += (double)cand[i] * cand[i];
                        }
                        if (allZ) continue;
                        long sMod = 0, a1 = 0, a2 = 0;
                        for (int i = 0; i < 4; i++)
                        {
                            sMod = ModLong(sMod + ModLong(cand[i], r) * PowMod(lam, i, r), r);
                            a1 = ModLong(a1 + ModLong(cand[i], p) * PowMod(zeta5, i, p), p);
                            a2 = ModLong(a2 + ModLong(cand[i], p) * PowMod(zeta5, 2 * i, p), p);
                        }
                        if (sMod == 0 && a1 != 0 && a2 != 0 && n2 < bestNorm) { bestNorm = n2; ann = cand; alpha1 = a1; alpha2 = a2; }
                    }
                Assert(ann != null && alpha1 != 0 && alpha2 != 0, "Valid 4D annihilator with alpha1,alpha2 != 0 not found for p=" + p);

                // Pick base shift B1 with deg U = 2 and Y12 != 0 mod p
                G2Div B1 = CantorZero(); long bu1 = 0, bu0 = 0, bv1 = 0, bv0 = 0, y12 = 0;
                for (int kB = 2; kB < r; kB++)
                {
                    G2Div candB = CantorMul(kB, G, f, p);
                    if (PolyDeg(candB.U, p) != 2) continue;
                    long u1c, u0c, v1c, v0c; ExtractMumford2(candB, p, out u1c, out u0c, out v1c, out v0c);
                    long yTest = ModLong(v0c * v0c - ((v1c * v0c) % p * u1c) + (((v1c * v1c) % p) * u0c), p);
                    if (yTest != 0) { B1 = candB; bu1 = u1c; bu0 = u0c; bv1 = v1c; bv0 = v0c; y12 = yTest; break; }
                }
                Assert(!CantorIsZero(B1, p) && y12 != 0, "Base shift B1 not found");
                long c1_1 = bv0, c1_2 = bv1;
                long c2_1 = ModLong(bv1 * bu0 - bv0 * bu1, p), c2_2 = ModLong(-bv0, p);

                // Verify K4 cancellation-free formula & phi-homogeneity across multiples
                long homLimit = Math.Min(r, 400L);
                long halfP = (p - 1) / 2;
                int splitK4Ok = 0;
                for (long k = 1; k < homLimit; k++)
                {
                    G2Div D = CantorMul(k, G, f, p), phiD = CantorPhiZeta5(D, zeta5, p);
                    long[] K = KummerCoords(D, p), Kp = KummerCoords(phiD, p);
                    if (PolyDeg(D.U, p) == 2)
                    {
                        long u1d, u0d, v1d, v0d; ExtractMumford2(D, p, out u1d, out u0d, out v1d, out v0d);
                        Assert(Kp[0] == K[0] && Kp[1] == (K[1] * zeta5) % p &&
                               Kp[2] == (K[2] * PowMod(zeta5, 2, p)) % p && Kp[3] == (K[3] * PowMod(zeta5, 3, p)) % p, "Kummer phi hom failed");
                        long wp = EvalWp111(u1d, u0d, v1d, v0d, p), nt2 = EvalNt2(u1d, u0d, v1d, v0d, p);
                        long u1p, u0p, v1p, v0p; ExtractMumford2(phiD, p, out u1p, out u0p, out v1p, out v0p);
                        Assert(EvalWp111(u1p, u0p, v1p, v0p, p) == (wp * PowMod(zeta5, 2, p)) % p, "wp111 hom failed");
                        Assert(EvalNt2(u1p, u0p, v1p, v0p, p) == (nt2 * PowMod(zeta5, 4, p)) % p, "Nt2 hom failed");

                        // Check symmetric rational formula for K4 on split F_p roots
                        long disc = ModLong(u1d * u1d - 4 * u0d, p);
                        if (disc != 0 && PowMod(disc, halfP, p) == 1)
                        {
                            long sqD = 1; while ((sqD * sqD) % p != disc) sqD++;
                            long inv2 = InvModGcd(2, p);
                            long x1r = ModLong((-u1d + sqD) * inv2, p), x2r = ModLong((-u1d - sqD) * inv2, p);
                            long y1r = ModLong(v1d * x1r + v0d, p), y2r = ModLong(v1d * x2r + v0d, p);
                            long s1r = ModLong(x1r + x2r, p), s2r = (x1r * x2r) % p;
                            long dx = ModLong(x1r - x2r, p);
                            long k4Sym = ModLong(2 * bestA + (((s2r * s2r) % p) * s1r) - 2 * y1r * y2r, p) * InvModGcd((dx * dx) % p, p) % p;
                            Assert(k4Sym == K[3], "Symmetric K4 cancellation formula mismatch");
                            splitK4Ok++;
                        }
                    }
                    bool ht1, ht2, pht1, pht2; long gt1, gt2, pgt1, pgt2, gwp, pgwp;
                    TryEvalGrantT1T2(D, p, out ht1, out gt1, out ht2, out gt2, out gwp);
                    TryEvalGrantT1T2(phiD, p, out pht1, out pgt1, out pht2, out pgt2, out pgwp);
                    if (ht1 && pht1) Assert(pgt1 == (gt1 * zeta5) % p, "t1 phi hom failed");
                    if (ht2 && pht2) Assert(pgt2 == (gt2 * PowMod(zeta5, 2, p)) % p, "t2 phi hom failed");
                }
                Assert(splitK4Ok > 0, "Expected at least one split K4 check");

                // Build 4-chain steps from ann
                List<int> chainSteps = new List<int>(), chainPow = new List<int>();
                for (int kSeg = 0; kSeg < 4; kSeg++)
                {
                    List<int> seg = BuildSmallChain(ann[kSeg]);
                    foreach (int bStep in seg) { chainSteps.Add(bStep); chainPow.Add(kSeg); }
                }
                int T = chainSteps.Count;

                // Non-circular CantorAdd over F_61((t)) verification (on p == 61)
                if (p == 61)
                {
                    Laurent oneP2t2 = new Laurent(p, 0, new long[] { 1, 0, 2 });
                    Laurent oneP2t2Inv = Laurent.Inv(oneP2t2), invSq = Laurent.Mul(oneP2t2Inv, oneP2t2Inv);
                    Laurent inv5 = Laurent.Mul(Laurent.Mul(invSq, invSq), oneP2t2Inv);
                    Laurent x1L = new Laurent(p, -2, new long[] { 1 }), x2L = Laurent.Mul(x1L, invSq);
                    Laurent s1L = Laurent.SqrtOnePlus(p, new Laurent(p, 10, new long[] { bestA }));
                    Laurent s2L = Laurent.SqrtOnePlus(p, Laurent.Mul(new Laurent(p, 10, new long[] { bestA }), Laurent.Mul(inv5, inv5)));
                    Laurent y1L = Laurent.Mul(new Laurent(p, -5, new long[] { 1 }), s1L);
                    Laurent y2L = Laurent.Neg(Laurent.Mul(Laurent.Mul(new Laurent(p, -5, new long[] { 1 }), inv5), s2L));
                    Laurent dxL = Laurent.Sub(x1L, x2L), dyL = Laurent.Sub(y1L, y2L);
                    Laurent u1L = Laurent.Neg(Laurent.Add(x1L, x2L)), u0L = Laurent.Mul(x1L, x2L);
                    Laurent v1L = Laurent.Div(dyL, dxL), v0L = Laurent.Div(Laurent.Sub(Laurent.Mul(y2L, x1L), Laurent.Mul(y1L, x2L)), dxL);
                    Laurent k4L = Laurent.Add(Laurent.Mul(v1L, v1L), Laurent.Mul(u1L, Laurent.Sub(Laurent.Mul(u1L, u1L), u0L)));
                    Laurent wpL = Laurent.Sub(Laurent.Add(
                        Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(v1L, v1L), v1L), -2),
                                    Laurent.Scale(Laurent.Mul(Laurent.Mul(Laurent.Mul(u1L, u1L), u1L), v1L), -2)),
                        Laurent.Add(Laurent.Scale(Laurent.Mul(Laurent.Mul(u1L, u0L), v1L), 6),
                                    Laurent.Scale(Laurent.Mul(u0L, v0L), 2))),
                        Laurent.Scale(Laurent.Mul(Laurent.Mul(u1L, u1L), v0L), 4));
                    Laurent nt2L = Laurent.Add(Laurent.Scale(Laurent.Mul(v1L, v0L), 2), Laurent.Scale(Laurent.Mul(Laurent.Mul(u1L, u1L), u0L), 2));
                    Laurent t2L = Laurent.Div(nt2L, wpL); // = 2 * t^3 + O(t^5)

                    Laurent[] UB = new Laurent[] { Laurent.Const(p, bu0), Laurent.Const(p, bu1) };
                    Laurent[] VB = new Laurent[] { Laurent.Const(p, bv0), Laurent.Const(p, bv1) };
                    Laurent[] curU = (Laurent[])UB.Clone(), curV = (Laurent[])VB.Clone();
                    Laurent[] nodeK2 = new Laurent[T + 1], nodeK3 = new Laurent[T + 1];
                    nodeK2[0] = Laurent.Neg(curU[1]); nodeK3[0] = curU[0];
                    for (int j = 0; j < T; j++)
                    {
                        // Phi^k(s * D(t)) scales u1 by z, u0 by z^2, v1 by z^4*sgn, v0 by sgn
                        long zStep = PowMod(zeta5, chainPow[j], p);
                        long sgn = (chainSteps[j] > 0) ? 1 : (p - 1);
                        int absB = Math.Abs(chainSteps[j]);
                        // Step once or twice via CantorAdd in F_61((t))
                        Laurent[] dU = new Laurent[] { Laurent.Scale(u0L, PowMod(zStep, 2, p)), Laurent.Scale(u1L, zStep) };
                        Laurent[] dV = new Laurent[] { Laurent.Scale(v0L, sgn), Laurent.Scale(v1L, (sgn * PowMod(zStep, 4, p)) % p) };
                        for (int rep = 0; rep < absB; rep++)
                        {
                            Laurent[] nU, nV;
                            LaurentCantorAdd(curU, curV, dU, dV, bestA, p, out nU, out nV);
                            curU = nU; curV = nV;
                        }
                        nodeK2[j + 1] = Laurent.Neg(curU[1]);
                        nodeK3[j + 1] = curU[0];
                    }
                    Laurent sumD2 = Laurent.Zero(p);
                    for (int j = 0; j < T; j++)
                    {
                        Laurent d2 = Laurent.Sub(
                            Laurent.Add(Laurent.Scale(nodeK2[j + 1], c2_1), Laurent.Scale(nodeK3[j + 1], c2_2)),
                            Laurent.Add(Laurent.Scale(nodeK2[j], c2_1), Laurent.Scale(nodeK3[j], c2_2)));
                        sumD2 = Laurent.Add(sumD2, d2);
                    }
                    Laurent ratio2 = Laurent.Div(sumD2, t2L);
                    long expectedLim2 = ModLong(2 * y12 * alpha2, p);
                    Assert(ratio2.Ord == 0 && ratio2.C[0] == expectedLim2, "Non-circular Laurent CantorAdd limit failed!");
                    checkedLaurentChain = true;
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "        Non-circular F_61((t)) Laurent CantorAdd 4-chain limit: (sum d2)/t2 = {0} == 2*Y12*alpha2 = {1} PASS",
                        ratio2.C[0], expectedLim2));
                }

                // B.1b F_p[eps]/(eps^2) tangent jet test across 10 random vectors (dt1, dt2) in (F_p^*)^2
                for (int tv = 0; tv < 10; tv++)
                {
                    long dt1 = 1 + ((tv * 7 + 1) % (p - 1));
                    long dt2 = 1 + ((tv * 13 + 3) % (p - 1));
                    DualFp[] K2j = new DualFp[T + 1], K3j = new DualFp[T + 1];
                    long tau1 = 0, tau2 = 0;
                    for (int h = 0; h <= T; h++)
                    {
                        // Evaluate u1(P_h), u0(P_h) in F_p[eps]/(eps^2) and verify curve equation u | v^2 - (x^5+a)
                        long du1 = ModLong(-2 * ((bv0 * tau1 + bv1 * tau2) % p), p);
                        long du0 = ModLong(2 * ((ModLong(bv1 * bu0 - bv0 * bu1, p) * tau1 - bv0 * tau2) % p), p);
                        K2j[h] = new DualFp(-bu1, -du1, p);
                        K3j[h] = new DualFp(bu0, du0, p);
                        if (h < T)
                        {
                            long zk1 = PowMod(zeta5, chainPow[h], p), zk2 = (zk1 * zk1) % p;
                            tau1 = ModLong(tau1 + ModLong(chainSteps[h], p) * ((zk1 * dt1) % p), p);
                            tau2 = ModLong(tau2 + ModLong(chainSteps[h], p) * ((zk2 * dt2) % p), p);
                        }
                    }
                    DualFp sumJ1 = new DualFp(0, 0, p), sumJ2 = new DualFp(0, 0, p);
                    for (int j = 0; j < T; j++)
                    {
                        DualFp n1p = DualFp.Add(DualFp.Scale(c1_1, K2j[j + 1]), DualFp.Scale(c1_2, K3j[j + 1]));
                        DualFp n1c = DualFp.Add(DualFp.Scale(c1_1, K2j[j]), DualFp.Scale(c1_2, K3j[j]));
                        DualFp n2p = DualFp.Add(DualFp.Scale(c2_1, K2j[j + 1]), DualFp.Scale(c2_2, K3j[j + 1]));
                        DualFp n2c = DualFp.Add(DualFp.Scale(c2_1, K2j[j]), DualFp.Scale(c2_2, K3j[j]));
                        sumJ1 = DualFp.Add(sumJ1, DualFp.Sub(n1p, n1c));
                        sumJ2 = DualFp.Add(sumJ2, DualFp.Sub(n2p, n2c));
                    }
                    long jet1 = (sumJ1.B * InvModGcd(dt1, p)) % p, jet2 = (sumJ2.B * InvModGcd(dt2, p)) % p;
                    Assert(sumJ1.A == 0 && sumJ2.A == 0 &&
                           jet1 == ModLong(2 * y12 * alpha1, p) && jet2 == ModLong(2 * y12 * alpha2, p),
                           "F_p[eps]/(eps^2) tangent jet limit mismatch for p=" + p);
                }

                // Helper evaluating S^(1), S^(2) & normalized Omega^(1), Omega^(2) on D_v
                Func<G2Div, long[]> evalOmegaOnDiv = delegate(G2Div Dv)
                {
                    if (CantorIsZero(Dv, p))
                    {
                        long om1 = ModLong(2 * y12 * alpha1, p), om2 = ModLong(2 * y12 * alpha2, p);
                        return new long[] { 0, 0, om1, om2, 0, 1, 1, 0 }; // isZero=1
                    }
                    G2Div[] dPhi = new G2Div[4]; dPhi[0] = Dv;
                    for (int kSeg = 1; kSeg < 4; kSeg++) dPhi[kSeg] = CantorPhiZeta5(dPhi[kSeg - 1], zeta5, p);

                    G2Div[] nodes = new G2Div[T + 1]; nodes[0] = B1;
                    long[] K1 = new long[T + 1], N1 = new long[T + 1], N2 = new long[T + 1];
                    int thetaHits = 0;
                    for (int h = 0; h <= T; h++)
                    {
                        long[] Kh = KummerCoords(nodes[h], p);
                        K1[h] = Kh[0];
                        if (K1[h] == 0) thetaHits++;
                        N1[h] = ModLong(c1_1 * Kh[1] + c1_2 * Kh[2], p);
                        N2[h] = ModLong(c2_1 * Kh[1] + c2_2 * Kh[2], p);
                        if (h < T) nodes[h + 1] = CantorAdd(nodes[h], CantorMul(chainSteps[h], dPhi[chainPow[h]], f, p), f, p);
                    }
                    Assert(CantorEq(nodes[T], B1, p), "4-chain did not close at D_v!");
                    long s1 = 0, s2 = 0;
                    for (int j = 0; j < T; j++)
                    {
                        long prodOth = 1;
                        for (int h = 0; h <= T; h++) if (h != j && h != j + 1) prodOth = (prodOth * K1[h]) % p;
                        long d1 = ModLong(N1[j + 1] * K1[j] - K1[j + 1] * N1[j], p);
                        long d2 = ModLong(N2[j + 1] * K1[j] - K1[j + 1] * N2[j], p);
                        s1 = (s1 + d1 * prodOth) % p;
                        s2 = (s2 + d2 * prodOth) % p;
                    }
                    bool ht1, ht2; long gt1, gt2, gwp;
                    TryEvalGrantT1T2(Dv, p, out ht1, out gt1, out ht2, out gt2, out gwp);
                    long o1 = (ht1 && gt1 != 0) ? (s1 * InvModGcd(gt1, p)) % p : s1;
                    long o2 = (ht2 && gt2 != 0) ? (s2 * InvModGcd(gt2, p)) % p : s2;
                    long baker = 0;
                    if (thetaHits == 0)
                    {
                        for (int j = 0; j < T; j++)
                        {
                            long[] Kj = KummerCoords(nodes[j], p), Kjp = KummerCoords(nodes[j + 1], p);
                            long wp22j = Kj[1], wp12j = ModLong(-Kj[2], p);
                            long wp22jp = Kjp[1], wp12jp = ModLong(-Kjp[2], p);
                            baker = ModLong(baker + wp12jp * wp22j - wp22jp * wp12j, p);
                        }
                    }
                    return new long[] { s1, s2, o1, o2, thetaHits, (ht1 && gt1 != 0) ? 1L : 0L, (ht2 && gt2 != 0) ? 1L : 0L, baker };
                };

                // B.2 Rank s = 1 Exhaustive Sweep k = 0..r-1
                long totThetaHits = 0, cntDTheta = 0, cntT1ZeroOut = 0, cntWp0 = 0, cntBothSing = 0, bakerNonzero = 0, bakerChecked = 0;
                G2Div curG = CantorZero();
                for (long k = 0; k < r; k++)
                {
                    long[] res = evalOmegaOnDiv(curG);
                    if (k == 0)
                    {
                        Assert(res[2] == ModLong(2 * y12 * alpha1, p) && res[3] == ModLong(2 * y12 * alpha2, p) && res[2] != 0 && res[3] != 0,
                            "Expected nonzero Omega^(m)(0) for p=" + p);
                    }
                    else
                    {
                        Assert(res[0] == 0 && res[1] == 0 && res[2] == 0 && res[3] == 0, "False positive in s=1 sweep at k=" + k);
                        totThetaHits += res[4];
                        int degD = PolyDeg(curG.U, p);
                        bool ht1, ht2; long gt1, gt2, gwp;
                        TryEvalGrantT1T2(curG, p, out ht1, out gt1, out ht2, out gt2, out gwp);
                        if (degD == 1) cntDTheta++;
                        if (degD == 2 && ht1 && gt1 == 0) cntT1ZeroOut++;
                        if (degD == 2 && gwp == 0) cntWp0++;
                        if (!(ht1 && gt1 != 0) && !(ht2 && gt2 != 0)) cntBothSing++;
                        if (k <= 100 && res[4] == 0) { bakerChecked++; if (res[7] != 0) bakerNonzero++; }
                    }
                    curG = CantorAdd(curG, G, f, p);
                }
                Assert(bakerNonzero > 0, "Expected nonzero Baker symplectic area on closed loops for p=" + p);

                // B.2 Rank s = 2 Grid Sweep v in [-8, 8]^2 (289 vectors) with kSec = 3/2 mod r (>= 4 nontrivial relations)
                long kSec = (3 * ((r + 1) / 2)) % r;
                G2Div G2 = CantorMul(kSec, G, f, p);
                int s2Total = 0, s2Hits = 0, s2Fp = 0, s2Fn = 0;
                for (int v1 = -8; v1 <= 8; v1++)
                    for (int v2 = -8; v2 <= 8; v2++)
                    {
                        s2Total++;
                        G2Div Dv = CantorAdd(CantorMul(v1, G, f, p), CantorMul(v2, G2, f, p), f, p);
                        bool isZero = CantorIsZero(Dv, p);
                        long[] res = evalOmegaOnDiv(Dv);
                        bool nzInd = (res[2] != 0 && res[3] != 0);
                        if (isZero) { if (!nzInd) s2Fn++; else s2Hits++; }
                        else { if (res[0] != 0 || res[1] != 0 || nzInd) s2Fp++; }
                    }
                Assert(s2Fp == 0 && s2Fn == 0 && s2Hits >= 3, "Rank s=2 grid sweep failed for p=" + p);

                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "        p={0,2}, #J={1,4}, r={2,4}, ann=[{3},{4},{5},{6}] (T={7}): s=1 {8}/{8} exact (ThetaHits={9}), s=2 {10}/{10} ({11} hits), 10/10 jets PASS",
                    p, bestOrder, r, ann[0], ann[1], ann[2], ann[3], T, r, totThetaHits, s2Total, s2Hits));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "          Locus audit: #Theta_nz={0}, #(t1=0 off-Theta)={1}, #(wp111=0)={2}, #(both sing)={3} | Baker loop nonzero={4}/{5} PASS",
                    cntDTheta, cntT1ZeroOut, cntWp0, cntBothSing, bakerNonzero, bakerChecked));
            }
            Assert(testedCurves == 4 && checkedLaurentChain, "Did not complete all 4 curves + F_61((t)) chain jet");
            Console.WriteLine("  [PASS] Part B completed.");
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP18 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
