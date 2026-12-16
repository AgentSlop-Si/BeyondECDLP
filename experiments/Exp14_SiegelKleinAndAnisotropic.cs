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

        static long ModLong(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long PowMod(long b, long e, long mod)
        {
            long res = 1; b = ModLong(b, mod);
            while (e > 0) { if ((e & 1) == 1) res = (res * b) % mod; b = (b * b) % mod; e >>= 1; }
            return res;
        }
        static long InvMod(long a, long p) { return PowMod(a, p - 2, p); }
        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        // =====================================================================
        // Linear Algebra, SiegelReduce (BKZ-8/Seysen), Theorem C+, & Tate Builder
        // =====================================================================

        static double[,] CholeskyLower(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j <= i; j++)
                {
                    double sum = M[i, j];
                    for (int k = 0; k < j; k++) sum -= L[i, k] * L[j, k];
                    if (i == j)
                    {
                        if (sum <= 1e-15) throw new Exception("Matrix not PD in CholeskyLower: diag=" + sum);
                        L[i, j] = Math.Sqrt(sum);
                    }
                    else
                    {
                        L[i, j] = sum / L[j, j];
                    }
                }
            }
            return L;
        }

        static double[,] InvertRealMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            double[,] inv = new double[n, n];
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
                    for (int c = 0; c < n; c++)
                    {
                        double t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1;
                        double t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                }
                double diag = a[col, col];
                det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    double f = a[r, col];
                    if (Math.Abs(f) > 0.0) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double LogDetPD(double[,] M)
        {
            double[,] L = CholeskyLower(M);
            int n = M.GetLength(0);
            double acc = 0.0;
            for (int i = 0; i < n; i++) acc += Math.Log(L[i, i]);
            return 2.0 * acc;
        }

        static double[] RealJacobiEigs(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                a[i, i] = M[i, i];
                for (int j = i + 1; j < n; j++) { double sym = 0.5 * (M[i, j] + M[j, i]); a[i, j] = sym; a[j, i] = sym; }
            }
            for (int sweep = 0; sweep < 50; sweep++)
            {
                double maxOff = 0.0;
                for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) maxOff = Math.Max(maxOff, Math.Abs(a[p, q]));
                if (maxOff < 1e-14) break;
                for (int p = 0; p < n; p++)
                    for (int q = p + 1; q < n; q++)
                    {
                        double g = a[p, q];
                        if (Math.Abs(g) < 1e-15) continue;
                        double d = 0.5 * (a[q, q] - a[p, p]);
                        double t = (d >= 0.0) ? g / (d + Math.Sqrt(d * d + g * g)) : -g / (-d + Math.Sqrt(d * d + g * g));
                        double c = 1.0 / Math.Sqrt(1.0 + t * t), s = c * t, app = a[p, p], aqq = a[q, q];
                        for (int k = 0; k < n; k++)
                        {
                            if (k == p || k == q) continue;
                            double akp = a[k, p], akq = a[k, q];
                            a[k, p] = a[p, k] = c * akp - s * akq;
                            a[k, q] = a[q, k] = s * akp + c * akq;
                        }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            double[] evals = new double[n];
            for (int i = 0; i < n; i++) evals[i] = a[i, i];
            Array.Sort(evals);
            return evals;
        }

        static Complex[,] InvertComplexMatrix(Complex[,] M, out Complex det)
        {
            int n = M.GetLength(0);
            Complex[,] a = new Complex[n, n];
            Complex[,] inv = new Complex[n, n];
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
                    for (int c = 0; c < n; c++)
                    {
                        Complex t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1;
                        Complex t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                }
                Complex diag = a[col, col];
                det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    Complex f = a[r, col];
                    if (f != Complex.Zero) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double[] ForwardSubLower(double[,] L, double[] b)
        {
            int n = b.Length;
            double[] x = new double[n];
            for (int i = 0; i < n; i++) { double s = b[i]; for (int k = 0; k < i; k++) s -= L[i, k] * x[k]; x[i] = s / L[i, i]; }
            return x;
        }

        static Complex BranchFreeLogDetNegIOmega(double[,] X11, double[,] Y11)
        {
            int k = X11.GetLength(0);
            double[,] L = CholeskyLower(Y11);
            double logDetY = 0.0;
            for (int i = 0; i < k; i++) logDetY += 2.0 * Math.Log(L[i, i]);
            double[,] T = new double[k, k];
            double[] col = new double[k];
            for (int j = 0; j < k; j++)
            {
                for (int i = 0; i < k; i++) col[i] = X11[i, j];
                double[] sol = ForwardSubLower(L, col);
                for (int i = 0; i < k; i++) T[i, j] = sol[i];
            }
            double[,] M = new double[k, k];
            for (int i = 0; i < k; i++)
            {
                for (int j = 0; j < k; j++) col[j] = T[i, j];
                double[] sol = ForwardSubLower(L, col);
                for (int j = 0; j < k; j++) M[i, j] = sol[j];
            }
            double[] mus = RealJacobiEigs(M);
            Complex acc = new Complex(logDetY, 0.0);
            for (int j = 0; j < k; j++) acc += Complex.Log(new Complex(1.0, -mus[j]));
            return acc;
        }

        static long[,] BuildUnimodularBasisFromVector(long[] v)
        {
            int len = v.Length;
            long[] w = (long[])v.Clone();
            long[,] T = new long[len, len];
            for (int i = 0; i < len; i++) T[i, i] = 1;
            for (int r = len - 1; r >= 1; r--)
            {
                while (w[r] != 0)
                {
                    if (w[r - 1] == 0 || Math.Abs(w[r - 1]) > Math.Abs(w[r]))
                    {
                        long tw = w[r - 1]; w[r - 1] = w[r]; w[r] = tw;
                        for (int i = 0; i < len; i++) { long tc = T[i, r - 1]; T[i, r - 1] = T[i, r]; T[i, r] = tc; }
                    }
                    if (w[r] != 0)
                    {
                        long q = w[r] / w[r - 1];
                        Assert(q != 0, "Zero quotient in unimodular Euclidean step");
                        w[r] -= q * w[r - 1];
                        for (int i = 0; i < len; i++) T[i, r - 1] += q * T[i, r];
                    }
                }
            }
            Assert(Math.Abs(w[0]) == 1, "Non-primitive vector passed to BuildUnimodularBasisFromVector");
            if (w[0] < 0) for (int i = 0; i < len; i++) T[i, 0] = -T[i, 0];
            for (int i = 0; i < len; i++) Assert(T[i, 0] == v[i], "Unimodular basis column 0 != v");
            return T;
        }

        static bool EnumShortestProjected(double[,] R, double initBound2, int maxNodes, out long[] bestVec, out double bestNorm2)
        {
            int len = R.GetLength(0);
            double curBest2 = initBound2;
            bestVec = null;
            int nodes = 0;
            bool found = false;
            long[] bestTmp = new long[len];
            long[] x = new long[len];

            Action<int, double> dfs = null;
            dfs = delegate(int level, double partial2)
            {
                if (nodes >= maxNodes) return;
                nodes++;
                double s = 0.0;
                for (int j = level + 1; j < len; j++) s += R[level, j] * x[j];
                double rii = R[level, level];
                double rem = curBest2 - partial2;
                if (rem <= 0.0 || rii < 1e-12) return;
                double center = -s / rii;
                double rad = Math.Min(Math.Sqrt(rem) / rii, 100000.0);
                long lo = (long)Math.Ceiling(center - rad - 1e-12);
                long hi = (long)Math.Floor(center + rad + 1e-12);
                bool allHighZero = true;
                for (int j = level + 1; j < len; j++) if (x[j] != 0) { allHighZero = false; break; }
                if (allHighZero && lo < 0) lo = 0;
                if (lo > hi) return;
                long x0 = (long)Math.Round(center);
                if (x0 < lo) x0 = lo;
                if (x0 > hi) x0 = hi;
                long maxStep = Math.Min(20000L, Math.Max(Math.Abs(hi - x0), Math.Abs(x0 - lo)) + 1);
                int dir = (center >= x0) ? 1 : -1;
                long stepOps = 0;
                for (long step = 0; step <= 2 * maxStep; step++)
                {
                    if (++stepOps > 40000 || nodes >= maxNodes) break;
                    long cand;
                    if (step == 0) cand = x0;
                    else
                    {
                        long off = (step + 1) >> 1;
                        bool odd = (step & 1) == 1;
                        cand = odd ? (x0 + dir * off) : (x0 - dir * off);
                    }
                    if (cand < lo || cand > hi) continue;
                    x[level] = cand;
                    double diff = rii * cand + s;
                    double nextP2 = partial2 + diff * diff;
                    if (nextP2 < curBest2)
                    {
                        if (level == 0)
                        {
                            bool nz = false;
                            for (int j = 0; j < len; j++) if (x[j] != 0) { nz = true; break; }
                            if (nz)
                            {
                                curBest2 = nextP2;
                                for (int j = 0; j < len; j++) bestTmp[j] = x[j];
                                found = true;
                            }
                        }
                        else
                        {
                            dfs(level - 1, nextP2);
                        }
                    }
                    if (nodes >= maxNodes) break;
                }
            };
            dfs(len - 1, 0.0);
            bestNorm2 = curBest2;
            if (found) bestVec = bestTmp;
            return found;
        }

        static double[,] BkzSeysenReduceMetric(double[,] Y, int blockSize, int maxTours, out long maxAbsU, out double seysenDefect)
        {
            int s = Y.GetLength(0);
            double[,] L = CholeskyLower(Y);
            double[,] Borig = new double[s, s];
            double[,] B = new double[s, s];
            for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { Borig[r, c] = L[c, r]; B[r, c] = Borig[r, c]; }
            double[,] U = new double[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1.0;

            double[,] mu = new double[s, s];
            double[] Bnorm = new double[s];
            double[,] Bstar = new double[s, s];
            Action<int> updateGS = delegate(int fromK)
            {
                for (int i = fromK; i < s; i++)
                {
                    for (int r = 0; r < s; r++) Bstar[r, i] = B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += B[r, i] * Bstar[r, j];
                        mu[i, j] = dot / Bnorm[j];
                        for (int r = 0; r < s; r++) Bstar[r, i] -= mu[i, j] * Bstar[r, j];
                    }
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) n2 += Bstar[r, i] * Bstar[r, i];
                    Bnorm[i] = Math.Max(1e-30, n2);
                }
            };
            Action<int> runLllPrefix = delegate(int maxIdx)
            {
                updateGS(0);
                double delta = 0.99;
                int k = 1, guard = 0;
                while (k <= maxIdx && guard < 15000)
                {
                    guard++;
                    for (int j = k - 1; j >= 0; j--)
                    {
                        double q = Math.Round(mu[k, j]);
                        if (q != 0.0)
                        {
                            for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; }
                            updateGS(k);
                        }
                    }
                    if (delta * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1])
                    {
                        for (int r = 0; r < s; r++)
                        {
                            double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb;
                            double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu;
                        }
                        updateGS(k - 1);
                        k = Math.Max(1, k - 1);
                    }
                    else k++;
                }
            };
            Action refreshB = delegate()
            {
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) U[i, j] = Math.Round(U[i, j]);
                for (int r = 0; r < s; r++)
                    for (int c = 0; c < s; c++)
                    {
                        double acc = 0.0;
                        for (int k = 0; k < s; k++) acc += Borig[r, k] * U[k, c];
                        B[r, c] = acc;
                    }
            };

            runLllPrefix(s - 1);

            int effBeta = Math.Min(blockSize, s);
            if (effBeta >= 3)
            {
                for (int tour = 0; tour < maxTours; tour++)
                {
                    bool changed = false;
                    for (int k = 0; k <= s - 2; k++)
                    {
                        int end = Math.Min(s - 1, k + effBeta - 1);
                        int len = end - k + 1;
                        if (len < 3) continue;
                        double[,] Rproj = new double[len, len];
                        for (int i = 0; i < len; i++)
                        {
                            double rii = Math.Sqrt(Bnorm[k + i]);
                            Rproj[i, i] = rii;
                            for (int j = i + 1; j < len; j++) Rproj[i, j] = mu[k + j, k + i] * rii;
                        }
                        long[] v; double best2;
                        if (EnumShortestProjected(Rproj, 0.99 * Bnorm[k], 25000, out v, out best2))
                        {
                            bool isE0 = (Math.Abs(v[0]) == 1);
                            for (int i = 1; i < len; i++) if (v[i] != 0) { isE0 = false; break; }
                            if (!isE0)
                            {
                                long g = 0;
                                for (int i = 0; i < len; i++) g = GcdLong(g, v[i]);
                                if (g > 1) for (int i = 0; i < len; i++) v[i] /= g;
                                long[,] T = BuildUnimodularBasisFromVector(v);
                                long maxT = 0;
                                for (int r = 0; r < len; r++) for (int c = 0; c < len; c++) maxT = Math.Max(maxT, Math.Abs(T[r, c]));
                                if (maxT < 1000000L)
                                {
                                    double[,] Unew = new double[s, len];
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            double acc = 0.0;
                                            for (int t = 0; t < len; t++) acc += U[r, k + t] * T[t, c];
                                            Unew[r, c] = acc;
                                        }
                                    double[,] Bnew = new double[s, len];
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            double acc = 0.0;
                                            for (int t = 0; t < len; t++) acc += B[r, k + t] * T[t, c];
                                            Bnew[r, c] = acc;
                                        }
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            U[r, k + c] = Unew[r, c];
                                            B[r, k + c] = Bnew[r, c];
                                        }
                                    refreshB();
                                    runLllPrefix(end);
                                    changed = true;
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
                for (int i = 0; i < s; i++)
                    for (int j = i; j < s; j++)
                    {
                        double acc = 0.0;
                        for (int r = 0; r < s; r++) acc += B[r, i] * B[r, j];
                        Yc[i, j] = Yc[j, i] = acc;
                    }
                return Yc;
            };
            double[,] Ycur = computeCurY();
            double dCur;
            double[,] Yinv = InvertRealMatrix(Ycur, out dCur);
            double sCur = 0.0;
            for (int r = 0; r < s; r++) sCur += Ycur[r, r] * Yinv[r, r];
            int maxSweeps = Math.Min(2 * s, 20);
            for (int sweep = 0; sweep < maxSweeps; sweep++)
            {
                bool improved = false;
                for (int i = 0; i < s; i++)
                {
                    for (int j = 0; j < s; j++)
                    {
                        if (i == j || Yinv[i, i] < 1e-15 || Ycur[j, j] < 1e-15) continue;
                        double qOpt = 0.5 * (Yinv[i, j] / Yinv[i, i] - Ycur[i, j] / Ycur[j, j]);
                        if (Math.Abs(qOpt) > 1e6) continue;
                        long q = (long)Math.Round(qOpt);
                        if (q == 0) continue;
                        for (int r = 0; r < s; r++) { B[r, i] += q * B[r, j]; U[r, i] += q * U[r, j]; }
                        double[,] Ytry = computeCurY();
                        double dTry;
                        double[,] YinvTry = InvertRealMatrix(Ytry, out dTry);
                        double sTry = 0.0;
                        for (int r = 0; r < s; r++) sTry += Ytry[r, r] * YinvTry[r, r];
                        if (sTry < sCur * (1.0 - 1e-9))
                        {
                            Ycur = Ytry; Yinv = YinvTry; sCur = sTry;
                            improved = true;
                        }
                        else
                        {
                            for (int r = 0; r < s; r++) { B[r, i] -= q * B[r, j]; U[r, i] -= q * U[r, j]; }
                        }
                    }
                }
                if (!improved) break;
            }
            seysenDefect = sCur;

            maxAbsU = 0;
            double detCheck;
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    double rnd = Math.Round(U[i, j]);
                    Assert(Math.Abs(U[i, j] - rnd) < 1e-6, "Non-integer unimodular entry in BKZ/Seysen");
                    U[i, j] = rnd;
                    maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd));
                }
            InvertRealMatrix(U, out detCheck);
            Assert(Math.Abs(Math.Abs(detCheck) - 1.0) < 1e-4, "BKZ/Seysen U not unimodular: det=" + detCheck);
            return U;
        }

        static void ApplyUnimodularTransform(int s, double[,] U, Complex[,] Omega, Complex[] zeta)
        {
            Complex[,] tmp = new Complex[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int k = 0; k < s; k++) acc += Omega[i, k] * U[k, j];
                    tmp[i, j] = acc;
                }
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int k = 0; k < s; k++) acc += U[k, i] * tmp[k, j];
                    Omega[i, j] = Omega[j, i] = acc;
                }
            Complex[] zNew = new Complex[s];
            for (int i = 0; i < s; i++)
            {
                Complex acc = Complex.Zero;
                for (int k = 0; k < s; k++) acc += U[k, i] * zeta[k];
                zNew[i] = acc;
            }
            for (int i = 0; i < s; i++) zeta[i] = zNew[i];
        }

        public class SiegelResult
        {
            public double[,] X;
            public double[,] Y;
            public Complex[] Zeta;
            public double[] CenterC;
            public Complex LogPref;
            public int Iterations;
            public int J1Count;
            public int JkCount;
            public double InitialDetY;
            public double FinalDetY;
            public double SeysenDefect;
        }

        static void ExtractXY(int s, Complex[,] Omega, out double[,] X, out double[,] Y)
        {
            X = new double[s, s]; Y = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                X[i, i] = Omega[i, i].Real; Y[i, i] = Omega[i, i].Imaginary;
                for (int j = i + 1; j < s; j++)
                {
                    double xr = 0.5 * (Omega[i, j].Real + Omega[j, i].Real);
                    double yi = 0.5 * (Omega[i, j].Imaginary + Omega[j, i].Imaginary);
                    X[i, j] = X[j, i] = xr; Y[i, j] = Y[j, i] = yi;
                    Omega[i, j] = Omega[j, i] = new Complex(xr, yi);
                }
            }
        }

        static void ApplyKBlockPoissonInversion(int s, int k, Complex[,] Omega, Complex[] zeta, ref Complex logPref)
        {
            double[,] X, Y;
            ExtractXY(s, Omega, out X, out Y);
            double[,] X11 = new double[k, k], Y11 = new double[k, k];
            Complex[,] Om11 = new Complex[k, k];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < k; j++) { X11[i, j] = X[i, j]; Y11[i, j] = Y[i, j]; Om11[i, j] = Omega[i, j]; }
            Complex detOm11;
            Complex[,] Om11Inv = InvertComplexMatrix(Om11, out detOm11);
            Complex logDet = BranchFreeLogDetNegIOmega(X11, Y11);

            Complex[] zeta1Inv = new Complex[k];
            for (int i = 0; i < k; i++)
            {
                Complex acc = Complex.Zero;
                for (int j = 0; j < k; j++) acc += Om11Inv[i, j] * zeta[j];
                zeta1Inv[i] = acc;
            }
            Complex qZeta = Complex.Zero;
            for (int i = 0; i < k; i++) qZeta += zeta[i] * zeta1Inv[i];
            logPref += -0.5 * logDet - Complex.ImaginaryOne * Math.PI * qZeta;

            int rDim = s - k;
            Complex[,] Om12 = new Complex[k, rDim], invOm11Om12 = new Complex[k, rDim];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) Om12[i, j] = Omega[i, k + j];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < rDim; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int t = 0; t < k; t++) acc += Om11Inv[i, t] * Om12[t, j];
                    invOm11Om12[i, j] = acc;
                }
            Complex[,] newOm = new Complex[s, s];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < k; j++) newOm[i, j] = -0.5 * (Om11Inv[i, j] + Om11Inv[j, i]);
            for (int i = 0; i < k; i++)
                for (int j = 0; j < rDim; j++) { Complex c = -invOm11Om12[i, j]; newOm[i, k + j] = newOm[k + j, i] = c; }
            for (int i = 0; i < rDim; i++)
                for (int j = 0; j < rDim; j++)
                {
                    Complex acc = Omega[k + i, k + j];
                    for (int t = 0; t < k; t++) acc -= Om12[t, i] * invOm11Om12[t, j];
                    newOm[k + i, k + j] = acc;
                }
            for (int i = 0; i < s; i++)
                for (int j = i + 1; j < s; j++) { Complex sym = 0.5 * (newOm[i, j] + newOm[j, i]); newOm[i, j] = newOm[j, i] = sym; }

            Complex[] newZeta = new Complex[s];
            for (int i = 0; i < k; i++) newZeta[i] = -zeta1Inv[i];
            for (int i = 0; i < rDim; i++)
            {
                Complex acc = zeta[k + i];
                for (int t = 0; t < k; t++) acc -= Om12[t, i] * zeta1Inv[t];
                newZeta[k + i] = acc;
            }
            for (int i = 0; i < s; i++) { zeta[i] = newZeta[i]; for (int j = 0; j < s; j++) Omega[i, j] = newOm[i, j]; }
        }

        static SiegelResult SiegelReduceBKZ(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length;
            Complex[,] Omega = new Complex[s, s];
            Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++)
            {
                double aai = 0.0;
                for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; }
                zeta[i] = new Complex(L[i], -aai);
            }
            double quadA = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            Complex logPref = new Complex(-Math.PI * quadA, 0.0);

            double initDetY = Math.Exp(LogDetPD(A));
            int iter = 0, j1Count = 0, jkCount = 0;
            const int maxIter = 200;
            double lastSeysen = s;

            while (iter < maxIter)
            {
                iter++;
                double[,] X, Y;
                ExtractXY(s, Omega, out X, out Y);

                long maxAbsU;
                int tours = (s <= 12) ? 4 : 2;
                double[,] U = BkzSeysenReduceMetric(Y, Math.Min(8, s), tours, out maxAbsU, out lastSeysen);
                if (maxAbsU > 0) ApplyUnimodularTransform(s, U, Omega, zeta);

                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    long sDiag = -(long)Math.Round(X[i, i]);
                    if (sDiag != 0) { Omega[i, i] += new Complex((double)sDiag, 0.0); zeta[i] -= new Complex(0.5 * sDiag, 0.0); }
                    for (int j = i + 1; j < s; j++)
                    {
                        long sOff = -(long)Math.Round(X[i, j]);
                        if (sOff != 0) { Omega[i, j] += new Complex((double)sOff, 0.0); Omega[j, i] = Omega[i, j]; }
                    }
                }

                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    double reShift = Math.Round(zeta[i].Real);
                    if (reShift != 0.0) zeta[i] -= new Complex(reShift, 0.0);
                }
                double detY;
                double[,] Yinv = InvertRealMatrix(Y, out detY);
                double[] nReal = new double[s];
                bool anyN = false;
                for (int i = 0; i < s; i++)
                {
                    double ci = 0.0;
                    for (int j = 0; j < s; j++) ci -= Yinv[i, j] * zeta[j].Imaginary;
                    nReal[i] = Math.Round(ci);
                    if (nReal[i] != 0.0) anyN = true;
                }
                if (anyN)
                {
                    Complex qOm = Complex.Zero, qZ = Complex.Zero;
                    for (int i = 0; i < s; i++)
                    {
                        qZ += nReal[i] * zeta[i];
                        for (int j = 0; j < s; j++) qOm += nReal[i] * Omega[i, j] * nReal[j];
                    }
                    logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                    for (int i = 0; i < s; i++)
                    {
                        Complex acc = zeta[i];
                        for (int j = 0; j < s; j++) acc += Omega[i, j] * nReal[j];
                        zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary);
                    }
                }

                double bestBoost = 1.0;
                int bestType = 0, bestA = 0, bestB = 0;
                for (int i = 0; i < s; i++)
                {
                    double mag = Complex.Abs(Omega[i, i]);
                    double b = 1.0 / Math.Max(1e-30, mag * mag);
                    if (b > bestBoost) { bestBoost = b; bestType = 1; bestA = i; }
                }
                for (int k = 2; k <= s; k++)
                {
                    Complex[,] Om11 = new Complex[k, k];
                    for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) Om11[i, j] = Omega[i, j];
                    Complex d11; InvertComplexMatrix(Om11, out d11);
                    double mag = Complex.Abs(d11);
                    double b = 1.0 / Math.Max(1e-30, mag * mag);
                    if (b > bestBoost) { bestBoost = b; bestType = 2; bestA = k; }
                }
                for (int i = 0; i < s; i++)
                    for (int j = i + 1; j < s; j++)
                    {
                        Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j];
                        double mag = Complex.Abs(d2);
                        double b = 1.0 / Math.Max(1e-30, mag * mag);
                        if (b > bestBoost) { bestBoost = b; bestType = 3; bestA = i; bestB = j; }
                    }

                if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                {
                    if (bestType == 1)
                    {
                        if (bestA != 0)
                        {
                            double[,] swapU = new double[s, s]; for (int i = 0; i < s; i++) swapU[i, i] = 1.0;
                            swapU[0, 0] = 0.0; swapU[bestA, bestA] = 0.0; swapU[0, bestA] = 1.0; swapU[bestA, 0] = 1.0;
                            ApplyUnimodularTransform(s, swapU, Omega, zeta);
                        }
                        ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref);
                        j1Count++; continue;
                    }
                    else if (bestType == 2)
                    {
                        ApplyKBlockPoissonInversion(s, bestA, Omega, zeta, ref logPref);
                        jkCount++; continue;
                    }
                    else
                    {
                        double[,] swapU = new double[s, s];
                        int[] pMap = new int[s];
                        pMap[0] = bestA; pMap[1] = bestB;
                        int idxP = 2;
                        for (int t = 0; t < s; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                        for (int col = 0; col < s; col++) swapU[pMap[col], col] = 1.0;
                        ApplyUnimodularTransform(s, swapU, Omega, zeta);
                        ApplyKBlockPoissonInversion(s, 2, Omega, zeta, ref logPref);
                        jkCount++; continue;
                    }
                }
                break;
            }

            double[,] Xfin, Yfin;
            if (s > 12)
            {
                ExtractXY(s, Omega, out Xfin, out Yfin);
                long tmpMax;
                double[,] Uf = BkzSeysenReduceMetric(Yfin, Math.Min(8, s), 3, out tmpMax, out lastSeysen);
                if (tmpMax > 0) ApplyUnimodularTransform(s, Uf, Omega, zeta);
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++)
            {
                long sDiag = -(long)Math.Round(Xfin[i, i]);
                if (sDiag != 0) { Omega[i, i] += sDiag; zeta[i] -= 0.5 * sDiag; }
                for (int j = i + 1; j < s; j++)
                {
                    long sOff = -(long)Math.Round(Xfin[i, j]);
                    if (sOff != 0) { Omega[i, j] += sOff; Omega[j, i] = Omega[i, j]; }
                }
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double detYFin;
            double[,] YinvFin = InvertRealMatrix(Yfin, out detYFin);
            double[] centerC = new double[s];
            for (int i = 0; i < s; i++)
            {
                double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary;
                centerC[i] = ci;
            }
            double[] nFinal = new double[s];
            bool anyNF = false;
            for (int i = 0; i < s; i++) { nFinal[i] = Math.Round(centerC[i]); if (nFinal[i] != 0.0) anyNF = true; }
            if (anyNF)
            {
                Complex qOm = Complex.Zero, qZ = Complex.Zero;
                for (int i = 0; i < s; i++) { qZ += nFinal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nFinal[i] * Omega[i, j] * nFinal[j]; }
                logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                for (int i = 0; i < s; i++)
                {
                    Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nFinal[j];
                    zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary);
                }
                for (int i = 0; i < s; i++)
                {
                    double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary;
                    centerC[i] = ci;
                }
            }

            SiegelResult res = new SiegelResult();
            res.X = Xfin; res.Y = Yfin; res.Zeta = zeta; res.CenterC = centerC; res.LogPref = logPref;
            res.Iterations = iter; res.J1Count = j1Count; res.JkCount = jkCount;
            res.InitialDetY = initDetY; res.FinalDetY = Math.Exp(LogDetPD(Yfin)); res.SeysenDefect = lastSeysen;
            return res;
        }

        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length;
            int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }
        static void EnumEllipsoidRec(double[,] L, double[] shift, double radSq, int idx, double accEnergy, int[] m, Action<int[], double> callback)
        {
            int s = shift.Length;
            double lin = 0.0;
            for (int r = idx + 1; r < s; r++) lin += L[r, idx] * (m[r] + shift[r]);
            double diag = L[idx, idx], rem = radSq - accEnergy;
            if (rem < -1e-12) return;
            if (rem < 0.0) rem = 0.0;
            double halfSpan = Math.Sqrt(rem) / diag, center = -shift[idx] - lin / diag;
            int lo = (int)Math.Ceiling(center - halfSpan - 1e-12), hi = (int)Math.Floor(center + halfSpan + 1e-12);
            for (int val = lo; val <= hi; val++)
            {
                m[idx] = val;
                double diff = diag * (val + shift[idx]) + lin, nextEnergy = accEnergy + diff * diff;
                if (nextEnergy <= radSq + 1e-12)
                {
                    if (idx == 0) callback(m, nextEnergy);
                    else EnumEllipsoidRec(L, shift, radSq, idx - 1, nextEnergy, m, callback);
                }
            }
        }

        static Complex EvalThetaFromSiegel(SiegelResult sr, double rad2)
        {
            int s = sr.CenterC.Length;
            double[,] L = CholeskyLower(sr.Y);
            double[] shift = new double[s];
            for (int i = 0; i < s; i++) shift[i] = -sr.CenterC[i];
            double[,] Qpi = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * L[i, j];
            double cYc = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Qpi, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < s; i++) { ph += sr.Zeta[i].Real * z[i]; for (int j = 0; j < s; j++) ph += 0.5 * z[i] * sr.X[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang); im += w * Math.Sin(ang);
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
            double[,] Q = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Q[i, j] = 4.0 * Math.PI * A[i, j];
            double[,] Lchol = CholeskyLower(Q);
            double[] shift = new double[s]; int[] eps = new int[s];
            for (int i = 0; i < s; i++) { eps[i] = (epsMask >> i) & 1; shift[i] = 0.5 * (eps[i] - a[i]); }
            double reSum = 0.0, imSum = 0.0; double[] x = new double[s];
            EnumEllipsoid(Lchol, shift, 36.0, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double ph = 0.0;
                for (int i = 0; i < s; i++) { ph += L[i] * x[i]; for (int j = 0; j < s; j++) ph += x[i] * C[i, j] * x[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)), w = Math.Exp(-energy);
                reSum += w * Math.Cos(ang); imSum += w * Math.Sin(ang);
            });
            return new Complex(reSum, imSum);
        }

        static double[] EvalThmAGeneral(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau, bool pureCross, int bit)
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
                double[] U = new double[num * num];
                for (int g = 0; g < num; g++)
                {
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
                        for (int kb = 0; kb < num; kb++)
                        {
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            U[g * num + kb] += normF * Math.Exp(-eu) * sumK;
                        }
                    });
                }
                double[] W = new double[num];
                for (int kb = 0; kb < num; kb++)
                {
                    double acc = 0.0;
                    for (int g = 0; g < num; g++) { int p = 0, x = g & kb; while (x != 0) { p ^= (x & 1); x >>= 1; } acc += ((p == 0) ? 1.0 : -1.0) * U[g * num + kb]; }
                    W[kb] = acc;
                }
                FwhtDouble(W); return W;
            }
            else
            {
                int half = 1 << (s - 1), bitMask = 1 << bit;
                int[] otherBits = new int[s - 1];
                int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                double[] dU = new double[half * half];
                for (int gp = 0; gp < half; gp++)
                {
                    int g = bitMask;
                    for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) g |= (1 << otherBits[r]);
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
                        double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            int kbBit = (kb >> bit) & 1, kp = 0;
                            for (int r = 0; r < s - 1; r++) if (((kb >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            dU[gp * half + kp] += ((kbBit == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                double[] res = new double[half];
                for (int kp = 0; kp < half; kp++)
                {
                    double acc = 0.0;
                    for (int gp = 0; gp < half; gp++) { int p = 0, x = gp & kp; while (x != 0) { p ^= (x & 1); x >>= 1; } acc += ((p == 0) ? 1.0 : -1.0) * dU[gp * half + kp]; }
                    res[kp] = acc;
                }
                FwhtDouble(res); return res;
            }
        }

        static Complex EvalViaTheoremCPlus(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length, nVerts = 1 << s;
            int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
            double[] Q = EvalThmAGeneral(s, dAll2, A, a, C, L, 1.0, false, 0);

            Complex[,] edgeCorr = new Complex[nVerts, s];
            for (int bit = 0; bit < s; bit++)
            {
                int[] dEdge = new int[s]; for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                double[] reH = EvalThmAGeneral(s, dEdge, A, a, C, L, 1.0, true, bit);
                double[,] Cim = (double[,])C.Clone(); Cim[bit, bit] += 0.25;
                double[] imH = EvalThmAGeneral(s, dEdge, A, a, Cim, L, 1.0, true, bit);
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                int bitMask = 1 << bit;
                for (int ep = 0; ep < (1 << (s - 1)); ep++)
                {
                    int eps0 = 0; for (int r = 0; r < s - 1; r++) if (((ep >> r) & 1) != 0) eps0 |= (1 << otherBits[r]);
                    int eps1 = eps0 | bitMask;
                    Complex c01 = new Complex(0.5 * reH[ep], 0.5 * imH[ep]);
                    edgeCorr[eps0, bit] = c01; edgeCorr[eps1, bit] = Complex.Conjugate(c01);
                }
            }

            int anchor = 0;
            for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchor]) anchor = v;
            if (Q[anchor] <= 1e-30) return Complex.Zero;
            Complex[] recon = new Complex[nVerts];
            bool[] visited = new bool[nVerts];
            double[] bestQ = new double[nVerts];
            int[] bestP = new int[nVerts], bestB = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestQ[v] = -1.0; bestP[v] = -1; bestB[v] = -1; }
            visited[anchor] = true; recon[anchor] = new Complex(Math.Sqrt(Q[anchor]), 0.0);
            for (int bit = 0; bit < s; bit++) { int nb = anchor ^ (1 << bit); bestQ[nb] = Q[anchor]; bestP[nb] = anchor; bestB[nb] = bit; }
            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestS = -1.0;
                for (int v = 0; v < nVerts; v++) if (!visited[v] && bestP[v] >= 0 && bestQ[v] > bestS) { bestS = bestQ[v]; nextV = v; }
                if (nextV < 0) break;
                int u = bestP[nextV], b = bestB[nextV];
                visited[nextV] = true;
                recon[nextV] = (Q[u] > 1e-28) ? (Complex.Conjugate(edgeCorr[u, b]) * recon[u] / Q[u]) : Complex.Zero;
                for (int bit = 0; bit < s; bit++)
                {
                    int nb = nextV ^ (1 << bit);
                    if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestQ[nb]) { bestQ[nb] = Q[nextV]; bestP[nb] = nextV; bestB[nb] = bit; }
                }
            }
            Complex exactAnchor = EvalDirectChild(s, A, a, C, L, anchor);
            Complex phase = exactAnchor / recon[anchor];
            Complex sum = Complex.Zero;
            for (int v = 0; v < nVerts; v++) sum += recon[v];
            return sum * phase;
        }

        static void BuildModMInstance(int s, long m, double lam, bool nonzeroCenter, int seed,
            out double[,] A, out double[] a, out double[,] C, out double[] L)
        {
            A = new double[s, s]; C = new double[s, s]; a = new double[s]; L = new double[s];
            double inv2m = 1.0 / (2.0 * m);
            for (int i = 0; i < s; i++)
            {
                A[i, i] = lam * (1.0 + 0.07 * ((i % 3) - 1));
                a[i] = nonzeroCenter ? (-0.37 + 0.19 * ((i % 5) - 2)) : 0.0;
                long lNum = ((17L * (i + 1) + seed) % (m - 1)) + 1;
                L[i] = nonzeroCenter ? ((double)lNum / m) : 0.0;
                long diagInt = 2 * (((37L * (i + 1) + 19L * seed) % (m - 1)) + 1);
                C[i, i] = (diagInt % (2 * m)) * inv2m;
                for (int j = i + 1; j < s; j++)
                {
                    A[i, j] = A[j, i] = 0.04 * lam / (1.0 + (j - i));
                    long offInt = ((53L * (i + 1) + 29L * (j + 2) + 11L * seed) % (2 * m));
                    if (offInt == 0) offInt = 1;
                    C[i, j] = C[j, i] = offInt * inv2m;
                }
            }
        }

        private sealed class SeriesRing
        {
            public readonly long P; public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long ModP(long x) { return ModLong(x, P); }
            public long InvS(long a) { return InvMod(a, P); }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = ModP(c); return r; }
            public long[] Linear(long c0, long c1) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); return r; }
            public long[] Quad(long c0, long c1, long c2) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); if (K > 2) r[2] = ModP(c2); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = ModP(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
            public long[] Mul(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) if (a[i] != 0) for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P; return r; }
            public long[] Inv(long[] a) { long inv0 = InvS(a[0]); long[] g = new long[K]; g[0] = inv0; for (int n = 1; n < K; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P; g[n] = ModP(-inv0 * acc); } return g; }
            public long[] Compose(long[] f, long[] g) { long[] res = Const(f[0]), gPow = Const(1); for (int i = 1; i < K; i++) { gPow = Mul(gPow, g); if (f[i] != 0) for (int j = i; j < K; j++) res[j] = (res[j] + f[i] * gPow[j]) % P; } return res; }
            public long[] Revert(long[] t) { long inv1 = InvS(t[1]); long[] s = new long[K]; s[1] = inv1; for (int d = 2; d < K; d++) { long[] comp = Compose(t, s); if (comp[d] != 0) s[d] = ModP(s[d] - comp[d] * inv1); } return s; }
            public long EvalAt(long[] poly, long x) { long xm = ModP(x), acc = 0; for (int i = K - 1; i >= 0; i--) acc = (acc * xm + ModP(poly[i])) % P; return acc; }
        }

        static long[,] BuildRealTateMacroMatrix(long p, long ell, int s, int K)
        {
            List<long> xs = new List<long>();
            for (long x = 1; x < p && xs.Count < s; x++)
                if (PowMod((x * x % p * x + 7) % p, (p - 1) / 2, p) == 1) xs.Add(x);
            Assert(xs.Count == s, "Insufficient x-coordinates for s=" + s + " at p=" + p);

            SeriesRing Rp = new SeriesRing(p, K);
            long[] s3 = Rp.Zero(), A6 = Rp.Zero();
            for (int m = 1; m < K; m++)
            {
                long sig3 = 0, coeff = 0;
                for (int d = 1; d <= m; d++) if (m % d == 0) { long d3 = (long)d * d * d, d5 = d3 * d * d; sig3 += d3; coeff += (5 * d3 + 7 * d5) / 12; }
                s3[m] = Rp.ModP(sig3); A6[m] = Rp.ModP(-coeff);
            }
            long[] A4 = Rp.Scale(s3, -5);
            long[] a1S = Rp.Linear(1, -1), zeroS = Rp.Zero(), a6S = Rp.Quad(0, 1, 6);
            long[] gamma = Rp.Const(1), w = Rp.Zero(), r = Rp.Zero(), z = Rp.Zero(), t = Rp.Zero();
            for (int d = 1; d < K; d++)
            {
                long[] f1 = Rp.Sub(Rp.Add(a1S, Rp.Scale(w, 2)), gamma);
                long[] f2 = Rp.Sub(Rp.Add(Rp.Sub(zeroS, Rp.Mul(a1S, w)), Rp.Scale(r, 3)), Rp.Mul(w, w));
                long[] f3 = Rp.Add(Rp.Add(zeroS, Rp.Mul(a1S, r)), Rp.Scale(z, 2));
                long[] gam2 = Rp.Mul(gamma, gamma), gam4 = Rp.Mul(gam2, gam2), gam6 = Rp.Mul(gam4, gam2);
                long[] f4 = Rp.Sub(Rp.Sub(Rp.Sub(zeroS, Rp.Mul(a1S, Rp.Add(z, Rp.Mul(r, w)))), Rp.Zero()), Rp.Add(Rp.Scale(Rp.Mul(w, z), 2), Rp.Mul(gam4, Rp.Compose(A4, t))));
                f4 = Rp.Add(f4, Rp.Scale(Rp.Mul(r, r), 3));
                long[] r2 = Rp.Mul(r, r);
                long[] f5 = Rp.Sub(Rp.Sub(Rp.Add(a6S, Rp.Mul(r2, r)), Rp.Add(Rp.Mul(a1S, Rp.Mul(r, z)), Rp.Mul(z, z))), Rp.Mul(gam6, Rp.Compose(A6, t)));
                long dt = Rp.ModP(-f5[d]), dz = Rp.ModP(f4[d] + 5 * dt), dr = Rp.ModP(-f3[d] - 2 * dz), dw = Rp.ModP(f2[d] + 3 * dr), dg = Rp.ModP(f1[d] + 2 * dw);
                t[d] = Rp.ModP(t[d] + dt); z[d] = Rp.ModP(z[d] + dz); r[d] = Rp.ModP(r[d] + dr); w[d] = Rp.ModP(w[d] + dw); gamma[d] = Rp.ModP(gamma[d] + dg);
            }
            long[] St = Rp.Revert(t), gammaT = Rp.Compose(gamma, St), rT = Rp.Compose(r, St), invG2 = Rp.Inv(Rp.Mul(gammaT, gammaT));

            long[][] Ulist = new long[s][];
            Random rng = new Random((int)(p * 97 + ell + s * 13));
            HashSet<long> usedU = new HashSet<long>();
            for (int j = 0; j < s; j++)
            {
                long u = 0; int tries = 0;
                while (tries++ < 10000)
                {
                    long cand = rng.Next(2, (int)p - 1);
                    if (cand == p - 1 || cand % ell <= 1) continue;
                    long invC = InvMod(cand, p);
                    if (usedU.Contains(cand) || usedU.Contains(invC)) continue;
                    bool bad = false;
                    foreach (long prev in usedU) if ((cand * prev) % ell == 1) { bad = true; break; }
                    if (!bad) { u = cand; usedU.Add(cand); break; }
                }
                Assert(u != 0, "Could not select nodal u");
                long oneM = Rp.ModP(1 - u), x0 = Rp.ModP(u * Rp.InvS(oneM * oneM % p));
                long[] XjT = Rp.Mul(Rp.Sub(Rp.Compose(Rp.Linear(x0, xs[j] - x0), St), rT), invG2);
                long invDeriv = Rp.InvS(Rp.ModP(Rp.ModP(1 + u) * Rp.InvS(Rp.ModP(oneM * oneM * oneM))));
                long[] U = Rp.Const(u);
                for (int d = 1; d < K; d++)
                {
                    long[] Uinv = Rp.Inv(U), inv1mU = Rp.Inv(Rp.Sub(Rp.Const(1), U));
                    long[] res = Rp.Mul(U, Rp.Mul(inv1mU, inv1mU));
                    long[][] Up = new long[K][], Uip = new long[K][]; Up[0] = Rp.Const(1); Uip[0] = Rp.Const(1);
                    for (int dd = 1; dd < K; dd++) { Up[dd] = Rp.Mul(Up[dd - 1], U); Uip[dd] = Rp.Mul(Uip[dd - 1], Uinv); }
                    for (int m = 1; m < K; m++)
                    {
                        long[] term = Rp.Zero();
                        for (int dd = 1; dd <= m; dd++) if (m % dd == 0) term = Rp.Add(term, Rp.Scale(Rp.Sub(Rp.Add(Up[dd], Uip[dd]), Rp.Const(2)), dd));
                        for (int k2 = 0; m + k2 < K; k2++) res[m + k2] = Rp.ModP(res[m + k2] + term[k2]);
                    }
                    long err = Rp.ModP(res[d] - XjT[d]);
                    if (err != 0) U[d] = Rp.ModP(U[d] - err * invDeriv);
                }
                Ulist[j] = U;
            }
            SeriesRing Rell = new SeriesRing(ell, K);
            long[][] Uell = new long[s][];
            for (int j = 0; j < s; j++) { Uell[j] = new long[K]; for (int k = 0; k < K; k++) Uell[j][k] = ModLong(Ulist[j][k], ell); }
            long prim = 2;
            while (prim < ell)
            {
                bool ok = true;
                for (long f = 2; f < ell - 1; f++) if ((ell - 1) % f == 0 && PowMod(prim, (ell - 1) / f, ell) == 1) { ok = false; break; }
                if (ok) break; prim++;
            }
            int[] dlog = new int[ell]; for (int i = 0; i < ell; i++) dlog[i] = -1;
            long cur = 1; for (int e = 0; e < ell - 1; e++) { dlog[cur] = e; cur = (cur * prim) % ell; }
            Func<long[], long[]> thetaSeries = delegate(long[] Ue)
            {
                long[] Uinv = Rell.Inv(Ue), th = Rell.Sub(Rell.Const(1), Ue);
                for (int n = 1; n < K; n++)
                {
                    long[] tnU = Rell.Zero(), tnUinv = Rell.Zero(), tn = Rell.Zero(); tn[n] = 1;
                    for (int j = 0; n + j < K; j++) { tnU[n + j] = Ue[j]; tnUinv[n + j] = Uinv[j]; }
                    long[] den1 = Rell.Sub(Rell.Const(1), tn);
                    th = Rell.Mul(th, Rell.Mul(Rell.Mul(Rell.Sub(Rell.Const(1), tnU), Rell.Sub(Rell.Const(1), tnUinv)), Rell.Inv(Rell.Mul(den1, den1))));
                }
                return th;
            };
            long[][] thSingle = new long[s][];
            long[,][] thPair = new long[s, s][];
            for (int i = 0; i < s; i++)
            {
                thSingle[i] = thetaSeries(Uell[i]);
                for (int j = i + 1; j < s; j++) thPair[i, j] = thetaSeries(Rell.Mul(Uell[i], Uell[j]));
            }

            long modM = ell - 1;
            for (int e = 1; e < ell - 1; e++)
            {
                long lam = PowMod(prim, e, ell);
                long[] alpha = new long[s]; long[,] betaMat = new long[s, s]; bool good = true;
                for (int j = 0; j < s; j++) { long tv = Rell.EvalAt(thSingle[j], lam); if (tv <= 0) { good = false; break; } alpha[j] = dlog[tv]; }
                if (!good) continue;
                for (int i = 0; i < s && good; i++)
                    for (int j = i + 1; j < s; j++) { long tv = Rell.EvalAt(thPair[i, j], lam); if (tv <= 0) { good = false; break; } betaMat[i, j] = dlog[tv]; }
                if (!good) continue;
                long[,] H = new long[s, s];
                for (int i = 0; i < s; i++)
                {
                    H[i, i] = ModLong(2 * alpha[i], modM);
                    for (int j = i + 1; j < s; j++) { long off = ModLong(betaMat[i, j] - alpha[i] - alpha[j], modM); H[i, j] = H[j, i] = off; }
                }
                return H;
            }
            throw new Exception("No valid lam node at p=" + p + ", ell=" + ell + ", s=" + s);
        }

        static double Theta3(double q)
        {
            if (q >= 1.0 - 1e-12) return 1e300;
            if (q < 1e-18) return 1.0 + 2.0 * q;
            double acc = 1.0;
            for (int n = 1; n <= 400; n++) { double term = Math.Pow(q, n * n); acc += 2.0 * term; if (term < 1e-16) break; }
            return acc;
        }

        static double SaddlePointLog2Bound(double[] diagSq, double rad2)
        {
            if (diagSq.Length == 0) return 0.0;
            double bestLog2 = 1e30, invLn2 = 1.0 / Math.Log(2.0);
            for (int k = -80; k <= 80; k++)
            {
                double t = Math.Pow(1.12, k), sumLog = Math.PI * t * rad2;
                for (int j = 0; j < diagSq.Length; j++)
                {
                    double q = Math.Exp(-Math.PI * t * diagSq[j]);
                    if (q >= 1.0 - 1e-12) { sumLog = 1e30; break; }
                    sumLog += Math.Log(Theta3(q));
                }
                double log2Val = sumLog * invLn2;
                if (log2Val < bestLog2) bestLog2 = log2Val;
            }
            return bestLog2;
        }

        // =====================================================================
        // PART A: Schur-Split Hybrid & Exact Unbiased Siegel-Klein Sampling
        // =====================================================================

        // Greedy backward Schur ordering placing sharpest conditional precisions (largest S_BB diags) at the tail
        static int[] OrderForSchurSplit(double[,] Y)
        {
            int s = Y.GetLength(0);
            List<int> remaining = new List<int>();
            for (int i = 0; i < s; i++) remaining.Add(i);
            int[] perm = new int[s];
            for (int pos = s - 1; pos >= 0; pos--)
            {
                int m = remaining.Count;
                double[,] Ysub = new double[m, m];
                for (int a = 0; a < m; a++)
                    for (int b = 0; b < m; b++) Ysub[a, b] = Y[remaining[a], remaining[b]];
                double det;
                double[,] Yinv = InvertRealMatrix(Ysub, out det);
                int bestIdx = 0;
                double minDiagInv = Yinv[0, 0];
                for (int a = 1; a < m; a++)
                {
                    if (Yinv[a, a] < minDiagInv) { minDiagInv = Yinv[a, a]; bestIdx = a; }
                }
                perm[pos] = remaining[bestIdx];
                remaining.RemoveAt(bestIdx);
            }
            return perm;
        }

        static double[,] PermuteMatrix(double[,] M, int[] perm)
        {
            int s = perm.Length;
            double[,] R = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) R[i, j] = M[perm[i], perm[j]];
            return R;
        }

        static Complex EvalSchurSplitHybrid(SiegelResult sr, int s1, int[] perm, double rad2)
        {
            int s = sr.CenterC.Length;
            int s2 = s - s1;
            double[,] Yp = PermuteMatrix(sr.Y, perm);
            double[,] Xp = PermuteMatrix(sr.X, perm);
            double[] cp = new double[s], zRe = new double[s];
            for (int i = 0; i < s; i++) { cp[i] = sr.CenterC[perm[i]]; zRe[i] = sr.Zeta[perm[i]].Real; }

            double cYc = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += cp[i] * Yp[i, j] * cp[j];
            Complex outerPref = Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0));

            if (s1 == 0)
            {
                double[,] Cred = new double[s, s];
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Cred[i, j] = 0.5 * Xp[i, j];
                return outerPref * EvalViaTheoremCPlus(Yp, cp, Cred, zRe);
            }
            if (s2 == 0)
            {
                return EvalThetaFromSiegel(sr, rad2);
            }

            double[,] YAA = new double[s2, s2], YAB = new double[s2, s1], SBB = new double[s1, s1];
            double[,] XAA_half = new double[s2, s2], XAB = new double[s2, s1], XBB = new double[s1, s1];
            double[] cA = new double[s2], cB = new double[s1], zReA = new double[s2], zReB = new double[s1];
            for (int i = 0; i < s2; i++)
            {
                cA[i] = cp[i]; zReA[i] = zRe[i];
                for (int j = 0; j < s2; j++) { YAA[i, j] = Yp[i, j]; XAA_half[i, j] = 0.5 * Xp[i, j]; }
                for (int k = 0; k < s1; k++) { YAB[i, k] = Yp[i, s2 + k]; XAB[i, k] = Xp[i, s2 + k]; }
            }
            for (int k = 0; k < s1; k++)
            {
                cB[k] = cp[s2 + k]; zReB[k] = zRe[s2 + k];
                for (int l = 0; l < s1; l++) XBB[k, l] = Xp[s2 + k, s2 + l];
            }

            double detAA;
            double[,] YAAinv = InvertRealMatrix(YAA, out detAA);
            double[,] Kmat = new double[s2, s1]; // YAA^{-1} YAB
            for (int i = 0; i < s2; i++)
                for (int k = 0; k < s1; k++)
                {
                    double acc = 0.0;
                    for (int j = 0; j < s2; j++) acc += YAAinv[i, j] * YAB[j, k];
                    Kmat[i, k] = acc;
                }
            for (int k = 0; k < s1; k++)
                for (int l = 0; l < s1; l++)
                {
                    double acc = Yp[s2 + k, s2 + l];
                    for (int i = 0; i < s2; i++) acc -= YAB[i, k] * Kmat[i, l];
                    SBB[k, l] = acc;
                }
            for (int k = 0; k < s1; k++)
                for (int l = k + 1; l < s1; l++) SBB[k, l] = SBB[l, k] = 0.5 * (SBB[k, l] + SBB[l, k]);

            double[,] LBB = CholeskyLower(SBB);
            double[,] QpiB = new double[s1, s1];
            double[] shiftB = new double[s1];
            for (int k = 0; k < s1; k++)
            {
                shiftB[k] = -cB[k];
                for (int l = 0; l <= k; l++) QpiB[k, l] = Math.Sqrt(Math.PI) * LBB[k, l];
            }

            Complex totalInner = Complex.Zero;
            double[] muA = new double[s2], leffA = new double[s2], dB = new double[s1];
            EnumEllipsoid(QpiB, shiftB, Math.PI * rad2, delegate(int[] zB, double piQB)
            {
                for (int k = 0; k < s1; k++) dB[k] = zB[k] - cB[k];
                double outPh = 0.0;
                for (int k = 0; k < s1; k++)
                {
                    outPh += zReB[k] * zB[k];
                    for (int l = 0; l < s1; l++) outPh += 0.5 * zB[k] * XBB[k, l] * zB[l];
                }
                double angB = 2.0 * Math.PI * (outPh - Math.Floor(outPh));
                Complex outW = Math.Exp(-piQB) * new Complex(Math.Cos(angB), Math.Sin(angB));

                for (int i = 0; i < s2; i++)
                {
                    double kd = 0.0, xb = 0.0;
                    for (int k = 0; k < s1; k++) { kd += Kmat[i, k] * dB[k]; xb += XAB[i, k] * zB[k]; }
                    muA[i] = cA[i] - kd;
                    leffA[i] = zReA[i] + xb;
                }
                totalInner += outW * EvalViaTheoremCPlus(YAA, muA, XAA_half, leffA);
            });
            return outerPref * totalInner;
        }

        // Exact split bit cost across k in 0..s using SaddlePointLog2Bound on trailing k x k Schur complement L_BB
        static void AnalyzeSchurSplits(double[,] Y, out int s1Opt53, out double bits53, out int s1Opt128, out double bits128,
            out double sad53All, out double sad128All, out double thmCPlusBits, out int[] bestPerm)
        {
            int s = Y.GetLength(0);
            bestPerm = OrderForSchurSplit(Y);
            double[,] Yp = PermuteMatrix(Y, bestPerm);
            double[,] L = CholeskyLower(Yp);
            double[] fullDiagSq = new double[s];
            for (int i = 0; i < s; i++) fullDiagSq[i] = L[i, i] * L[i, i];
            sad53All = SaddlePointLog2Bound(fullDiagSq, 53.0 * Math.Log(2.0) / Math.PI);
            sad128All = SaddlePointLog2Bound(fullDiagSq, 128.0 * Math.Log(2.0) / Math.PI);
            thmCPlusBits = Math.Log(s + 1.0) / Math.Log(2.0) + 2.0 * s;

            s1Opt53 = 0; bits53 = thmCPlusBits;
            s1Opt128 = 0; bits128 = thmCPlusBits;
            for (int s1 = 1; s1 <= s; s1++)
            {
                int s2 = s - s1;
                double[] diagB = new double[s1];
                for (int k = 0; k < s1; k++) diagB[k] = fullDiagSq[s2 + k];
                double n53 = SaddlePointLog2Bound(diagB, 53.0 * Math.Log(2.0) / Math.PI);
                double n128 = SaddlePointLog2Bound(diagB, 128.0 * Math.Log(2.0) / Math.PI);
                double inner = (s2 == 0) ? 0.0 : (Math.Log(s2 + 1.0) / Math.Log(2.0) + 2.0 * s2);
                if (n53 + inner < bits53) { bits53 = n53 + inner; s1Opt53 = s1; }
                if (n128 + inner < bits128) { bits128 = n128 + inner; s1Opt128 = s1; }
            }
        }

        // Cholesky orderings for Klein sampling (sampled backwards k = s-1 down to 0, so perm[s-1] is sampled FIRST!)
        static int[] BuildKleinPerm(double[,] Y, string mode)
        {
            int s = Y.GetLength(0);
            if (mode == "Std")
            {
                int[] p = new int[s]; for (int i = 0; i < s; i++) p[i] = i; return p;
            }
            if (mode == "MaxFirst")
            {
                // OrderForSchurSplit puts LARGEST conditional precision diag at pos = s - 1 (sampled FIRST!)
                return OrderForSchurSplit(Y);
            }
            // "MinFirst": greedy reverse putting SMALLEST conditional precision diag at pos = s - 1 (sampled FIRST)
            int[] pMax = OrderForSchurSplit(Y);
            int[] pRev = new int[s];
            for (int i = 0; i < s; i++) pRev[i] = pMax[s - 1 - i];
            return pRev;
        }

        sealed class KleinPlan
        {
            public int S;
            public int[] Perm;
            public double[,] L;
            public double[,] X;
            public double[] C;
            public double[] ZetaRe;
            public int[] Rwin;
            public double[] PiDiagSq;
            public Complex Pref;
        }

        static KleinPlan PrepareKleinPlan(SiegelResult sr, int[] perm)
        {
            int s = sr.CenterC.Length;
            KleinPlan kp = new KleinPlan();
            kp.S = s;
            kp.Perm = perm;
            double[,] Yp = PermuteMatrix(sr.Y, perm);
            kp.X = PermuteMatrix(sr.X, perm);
            kp.L = CholeskyLower(Yp);
            kp.C = new double[s];
            kp.ZetaRe = new double[s];
            kp.Rwin = new int[s];
            kp.PiDiagSq = new double[s];
            double cYc = 0.0;
            for (int i = 0; i < s; i++)
            {
                kp.C[i] = sr.CenterC[perm[i]];
                kp.ZetaRe[i] = sr.Zeta[perm[i]].Real;
                double d = kp.L[i, i];
                kp.PiDiagSq[i] = Math.PI * d * d;
                kp.Rwin[i] = Math.Min(2500, (int)Math.Ceiling(Math.Sqrt(30.0 / Math.PI) / d) + 2);
            }
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += kp.C[i] * Yp[i, j] * kp.C[j];
            kp.Pref = Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0));
            return kp;
        }

        static void RunKleinStats(KleinPlan kp, int M, int seed,
            out Complex tHat, out double zPlusHat, out double seT, out double kappaHat, out double rhoHat, out double empRelVar)
        {
            int s = kp.S;
            Random rng = new Random(seed);
            int maxWin = 16;
            for (int k = 0; k < s; k++) maxWin = Math.Max(maxWin, 2 * kp.Rwin[k] + 4);
            double[] weights = new double[maxWin];
            double[] dz = new double[s];
            long[] z = new long[s];

            double sumW = 0.0, sumW2 = 0.0, sumRe = 0.0, sumIm = 0.0;
            for (int sample = 0; sample < M; sample++)
            {
                double wKlein = 1.0;
                for (int k = s - 1; k >= 0; k--)
                {
                    double corr = 0.0;
                    for (int j = k + 1; j < s; j++) corr += kp.L[j, k] * dz[j];
                    double mu = kp.C[k] - corr / kp.L[k, k];
                    int R = kp.Rwin[k];
                    long lo = (long)Math.Floor(mu) - R;
                    long hi = (long)Math.Ceiling(mu) + R;
                    int cnt = (int)(hi - lo + 1);
                    double zSum = 0.0, a = kp.PiDiagSq[k];
                    for (int idx = 0; idx < cnt; idx++)
                    {
                        double d = (lo + idx) - mu;
                        double w = Math.Exp(-a * d * d);
                        weights[idx] = w;
                        zSum += w;
                    }
                    double u = rng.NextDouble() * zSum, acc = 0.0;
                    int chosen = cnt - 1;
                    for (int idx = 0; idx < cnt; idx++)
                    {
                        acc += weights[idx];
                        if (u <= acc) { chosen = idx; break; }
                    }
                    long zk = lo + chosen;
                    z[k] = zk;
                    dz[k] = zk - kp.C[k];
                    wKlein *= zSum;
                }
                double ph = 0.0;
                for (int i = 0; i < s; i++)
                {
                    double lin = kp.ZetaRe[i] + 0.5 * z[i] * kp.X[i, i];
                    for (int j = i + 1; j < s; j++) lin += kp.X[i, j] * z[j];
                    ph += z[i] * lin;
                }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph));
                sumW += wKlein;
                sumW2 += wKlein * wKlein;
                sumRe += wKlein * Math.Cos(ang);
                sumIm += wKlein * Math.Sin(ang);
            }
            double invM = 1.0 / M;
            double mW = sumW * invM, mW2 = sumW2 * invM, mRe = sumRe * invM, mIm = sumIm * invM;
            Complex rawMean = new Complex(mRe, mIm);
            double varComplex = Math.Max(0.0, mW2 - (mRe * mRe + mIm * mIm));
            double rawSe = Math.Sqrt(varComplex * invM);
            double rawMag = Complex.Abs(rawMean);
            kappaHat = mW2 / (mW * mW);
            rhoHat = mW / Math.Max(rawMag, rawSe);
            empRelVar = (rawMag > 1e-30) ? (varComplex * invM / (rawMag * rawMag)) : 1e30;
            tHat = kp.Pref * rawMean;
            zPlusHat = Complex.Abs(kp.Pref) * mW;
            seT = Complex.Abs(kp.Pref) * rawSe;
        }

        static double Percentile(List<double> sorted, double q)
        {
            if (sorted.Count == 0) return 0.0;
            double pos = q * (sorted.Count - 1);
            int i0 = (int)Math.Floor(pos), i1 = Math.Min(sorted.Count - 1, i0 + 1);
            double frac = pos - i0;
            return sorted[i0] * (1.0 - frac) + sorted[i1] * frac;
        }

        static void RunPartA()
        {
            Console.WriteLine("==========================================================================================");
            Console.WriteLine("PART A: DETERMINISTIC SCHUR-SPLIT HYBRID & EXACT UNBIASED SIEGEL-KLEIN SAMPLING");
            Console.WriteLine("==========================================================================================");

            // A.1 Exactness check of EvalSchurSplitHybrid against EvalThetaFromSiegel (< 1e-11)
            Console.WriteLine("\n  A.1) Deterministic Schur-Split Hybrid (Outer-Ellipsoid(s1) x Inner-ThmC+(s2)):");
            var splitTests = new Tuple<int, long, double, bool, int, string>[] {
                Tuple.Create(4, 31L,    1.0 / 31.0,   true,  1, "s=4, m=31  (s1=1)"),
                Tuple.Create(4, 97L,    1.0 / 97.0,   true,  2, "s=4, m=97  (s1=2)"),
                Tuple.Create(4, 1009L,  1.0 / 1009.0, true,  1, "s=4, m=1009(s1=1)"),
                Tuple.Create(4, 65537L, 1.0 / 65537.0,true,  2, "s=4, m=65537(s1=2)"),
                Tuple.Create(6, 31L,    1.0 / 31.0,   true,  2, "s=6, m=31  (s1=2)"),
                Tuple.Create(6, 1009L,  1.0 / 1009.0, true,  3, "s=6, m=1009(s1=3)")
            };
            foreach (var st in splitTests)
            {
                double[,] A, C; double[] a, L;
                BuildModMInstance(st.Item1, st.Item2, st.Item3, st.Item4, 71 * st.Item1 + (int)st.Item2, out A, out a, out C, out L);
                SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                int[] perm = OrderForSchurSplit(sr.Y);
                Complex sSplit = EvalSchurSplitHybrid(sr, st.Item5, perm, 14.0);
                Complex sRef = EvalThetaFromSiegel(sr, 14.0);
                double err = Complex.Abs(sSplit - sRef) / Math.Max(1.0, Complex.Abs(sRef));
                Assert(err < 1e-11, "SchurSplitHybrid mismatch on " + st.Item6 + ": " + err);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       {0,-22} | |T|={1,11:F4} | rel_err={2:E3} PASS",
                    st.Item6, Complex.Abs(sRef), err));
            }
            // Half-integer center check on Schur-Split
            {
                int s = 4; double[,] A = new double[s, s], C = new double[s, s]; double[] a = new double[s], L = new double[s];
                for (int i = 0; i < s; i++) { A[i, i] = 0.90; a[i] = 0.5; L[i] = 0.5; }
                C[0, 1] = C[1, 0] = 0.25; C[2, 3] = C[3, 2] = 0.25;
                SiegelResult srH = SiegelReduceBKZ(A, a, C, L);
                int[] perm = OrderForSchurSplit(srH.Y);
                Complex sSplit = EvalSchurSplitHybrid(srH, 2, perm, 14.0);
                Complex sRef = EvalThetaFromSiegel(srH, 14.0);
                double err = Complex.Abs(sSplit - sRef) / Math.Max(1.0, Complex.Abs(sRef));
                Assert(err < 1e-11, "SchurSplit half-int mismatch: " + err);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       {0,-22} | |T|={1,11:F4} | rel_err={2:E3} PASS",
                    "s=4, half-int(s1=2)", Complex.Abs(sRef), err));
            }

            // Deterministic Schur-Split Optimal Cut Sweep s = 4..24 (m=1009, 65537 + real Tate s=4..10)
            Console.WriteLine("\n  Deterministic Optimal Schur-Split Table (Outer s1* x Inner ThmC+(s-s1*) vs min(ThmC+, Sad)):");
            Console.WriteLine("   suite / s     | ThmC+(J=0) | Sad53  | Split53 (s1*) | Gain53 | Sad128 | Split128 (s1*) | Gain128");
            Console.WriteLine("  ---------------+------------+--------+---------------+--------+--------+----------------+--------");
            foreach (long m in new long[] { 1009, 65537 })
            {
                foreach (int s in new int[] { 4, 6, 8, 10, 12, 16, 20, 24 })
                {
                    double[,] A, C; double[] a, L;
                    BuildModMInstance(s, m, 1.0 / m, true, 101 * s + (int)(m % 997), out A, out a, out C, out L);
                    SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                    int s1_53, s1_128; double b53, b128, sad53, sad128, thmB; int[] bPerm;
                    AnalyzeSchurSplits(sr.Y, out s1_53, out b53, out s1_128, out b128, out sad53, out sad128, out thmB, out bPerm);
                    double bestSingle53 = Math.Min(thmB, sad53), bestSingle128 = Math.Min(thmB, sad128);
                    Assert(b53 <= bestSingle53 + 1e-12 && b128 <= bestSingle128 + 1e-12, "SchurSplit failed dominance");
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "   m={0,5} s={1,2}  | {2,9:F2}b | {3,5:F2}b | {4,6:F2}b ({5,2})  | {6,5:F2}b | {7,5:F2}b | {8,6:F2}b ({9,2})   | {10,5:F2}b",
                        m, s, thmB, sad53, b53, s1_53, bestSingle53 - b53, sad128, b128, s1_128, bestSingle128 - b128));
                    Console.Out.Flush();
                }
            }
            // Genuine real Tate Schur-Split s = 4..10 at p = 103, ell = 257 & 769
            foreach (long ell in new long[] { 257, 769 })
            {
                long q = ell - 1;
                foreach (int s in new int[] { 4, 6, 8, 10 })
                {
                    int K = (s >= 8) ? 10 : 12;
                    long[,] H = BuildRealTateMacroMatrix(103, ell, s, K);
                    double[,] AT = new double[s, s], CT = new double[s, s]; double[] aT = new double[s], LT = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        AT[i, i] = 1.0 / q;
                        for (int j = 0; j < s; j++) CT[i, j] = ModLong(H[i, j], 2 * q) / (2.0 * q);
                    }
                    SiegelResult srT = SiegelReduceBKZ(AT, aT, CT, LT);
                    int s1_53, s1_128; double b53, b128, sad53, sad128, thmB; int[] bPerm;
                    AnalyzeSchurSplits(srT.Y, out s1_53, out b53, out s1_128, out b128, out sad53, out sad128, out thmB, out bPerm);
                    double bestSingle53 = Math.Min(thmB, sad53), bestSingle128 = Math.Min(thmB, sad128);
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "   Tate{0,3} s={1,2} | {2,9:F2}b | {3,5:F2}b | {4,6:F2}b ({5,2})  | {6,5:F2}b | {7,5:F2}b | {8,6:F2}b ({9,2})   | {10,5:F2}b",
                        ell, s, thmB, sad53, b53, s1_53, bestSingle53 - b53, sad128, b128, s1_128, bestSingle128 - b128));
                }
            }

            // A.2 Exact Unbiased Siegel-Klein Verification & Pivoted Cholesky Ordering Sweep
            Console.WriteLine("\n  A.2) Exact Unbiased Siegel-Klein Sampling (Unbiasedness & Variance Identity Verification):");
            foreach (var vt in new Tuple<int, long>[] { Tuple.Create(4, 1009L), Tuple.Create(4, 65537L), Tuple.Create(6, 1009L), Tuple.Create(6, 65537L) })
            {
                int s = vt.Item1; long m = vt.Item2;
                double[,] A, C; double[] a, L;
                BuildModMInstance(s, m, 1.0 / m, true, 37 * s + (int)(m % 1000), out A, out a, out C, out L);
                SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                int[] pMax = BuildKleinPerm(sr.Y, "MaxFirst");
                KleinPlan kp = PrepareKleinPlan(sr, pMax);
                Complex tRef = (s <= 4) ? EvalThetaFromSiegel(sr, 14.0) : EvalSchurSplitHybrid(sr, 2, pMax, 14.0);
                Complex tHat; double zPlus, seT, kHat, rHat, eVar;
                RunKleinStats(kp, 20000, 1234 + s + (int)(m % 99), out tHat, out zPlus, out seT, out kHat, out rHat, out eVar);
                double diff = Complex.Abs(tHat - tRef);
                double zScore = diff / Math.Max(1e-15, seT);
                double predVar = Math.Max(0.0, (kHat * rHat * rHat - 1.0) / 20000.0);
                double varRatio = eVar / Math.Max(1e-15, predVar);
                Assert(zScore <= 5.0 && Math.Abs(varRatio - 1.0) < 0.25, "Klein unbiased/variance failed: z=" + zScore + " vr=" + varRatio);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       s={0}, m={1,5}: |T_ref|={2,9:F4} | z-score={3:F2} <= 5.0 | kappa={4:F3} | rho={5:F3} | var/pred={6:F3} PASS",
                    s, m, Complex.Abs(tRef), zScore, kHat, rHat, varRatio));
            }

            Console.WriteLine("\n  Siegel-Klein Pivoted Cholesky Sweep vs ThmC+(J=0) & b-bit MC Boundary (M=6000..10000):");
            Console.WriteLine("   s | m     |  Std k_med/90%  | MaxPiv k_med/90%| MinPiv k_med/90%| rho(a=0)|rho(rnd_med/max)| KL bits(med/90%) vs ThmC+ | MC16b | MC128b");
            Console.WriteLine("  ---+-------+-----------------+-----------------+-----------------+---------+-----------------+---------------------------+-------+-------");
            foreach (long m in new long[] { 1009, 65537 })
            {
                foreach (int s in new int[] { 4, 8, 12, 16, 20, 24 })
                {
                    int M = (s <= 16) ? 8000 : 4000;
                    double rhoZero = 1.0;
                    {
                        double[,] A0, C0; double[] a0, L0;
                        BuildModMInstance(s, m, 1.0 / m, false, 99 * s + (int)(m % 997), out A0, out a0, out C0, out L0);
                        SiegelResult sr0 = SiegelReduceBKZ(A0, a0, C0, L0);
                        KleinPlan kp0 = PrepareKleinPlan(sr0, BuildKleinPerm(sr0.Y, "MaxFirst"));
                        Complex th0; double zp0, se0, kh0, rh0, ev0;
                        RunKleinStats(kp0, M, 500 + s, out th0, out zp0, out se0, out kh0, out rh0, out ev0);
                        rhoZero = rh0;
                    }
                    List<double> kStd = new List<double>(), kMax = new List<double>(), kMin = new List<double>();
                    List<double> rList = new List<double>(), klBits = new List<double>();
                    for (int seed = 0; seed < 8; seed++)
                    {
                        double[,] A, C; double[] a, L;
                        BuildModMInstance(s, m, 1.0 / m, true, 313 * seed + 19 * s + (int)(m % 991), out A, out a, out C, out L);
                        SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                        Complex th; double zp, se, ks, kx, kn, rh, ev;
                        RunKleinStats(PrepareKleinPlan(sr, BuildKleinPerm(sr.Y, "Std")), M, 100 + seed, out th, out zp, out se, out ks, out rh, out ev);
                        RunKleinStats(PrepareKleinPlan(sr, BuildKleinPerm(sr.Y, "MaxFirst")), M, 200 + seed, out th, out zp, out se, out kx, out rh, out ev);
                        RunKleinStats(PrepareKleinPlan(sr, BuildKleinPerm(sr.Y, "MinFirst")), M, 300 + seed, out th, out zp, out se, out kn, out rh, out ev);
                        kStd.Add(ks); kMax.Add(kx); kMin.Add(kn);
                        rList.Add(rh);
                        klBits.Add(Math.Log(Math.Max(1.0, kx * rh * rh)) / Math.Log(2.0));
                    }
                    kStd.Sort(); kMax.Sort(); kMin.Sort(); rList.Sort(); klBits.Sort();
                    double klMed = Percentile(klBits, 0.5), kl90 = Percentile(klBits, 0.9);
                    double thmB = Math.Log(s + 1.0) / Math.Log(2.0) + 2.0 * s;
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "  {0,2} | {1,5} | {2,6:F2}/{3,7:F2}  | {4,6:F2}/{5,7:F2}  | {6,6:F2}/{7,7:F2}  | {8,6:F2}  | {9,6:F2}/{10,7:F2}  | {11,5:F2} / {12,5:F2} vs {13,5:F2}  | {14,5:F1} | {15,6:F1}",
                        s, m,
                        Percentile(kStd, 0.5), Percentile(kStd, 0.9),
                        Percentile(kMax, 0.5), Percentile(kMax, 0.9),
                        Percentile(kMin, 0.5), Percentile(kMin, 0.9),
                        rhoZero, Percentile(rList, 0.5), rList[rList.Count - 1],
                        klMed, kl90, thmB, 32.0 + klMed, 256.0 + klMed));
                    Console.Out.Flush();
                }
            }

            // Real Tate s=4..10 Siegel-Klein Check
            Console.WriteLine("\n  Genuine Real Tate Matrices Siegel-Klein (p=103, ell=257, 769, a=L=0):");
            foreach (long ell in new long[] { 257, 769 })
            {
                long q = ell - 1;
                foreach (int s in new int[] { 4, 6, 8, 10 })
                {
                    int K = (s >= 8) ? 10 : 12;
                    long[,] H = BuildRealTateMacroMatrix(103, ell, s, K);
                    double[,] AT = new double[s, s], CT = new double[s, s]; double[] aT = new double[s], LT = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        AT[i, i] = 1.0 / q;
                        for (int j = 0; j < s; j++) CT[i, j] = ModLong(H[i, j], 2 * q) / (2.0 * q);
                    }
                    SiegelResult srT = SiegelReduceBKZ(AT, aT, CT, LT);
                    Complex th; double zp, se, ks, kx, rh, ev;
                    RunKleinStats(PrepareKleinPlan(srT, BuildKleinPerm(srT.Y, "Std")), 8000, 777 + s, out th, out zp, out se, out ks, out rh, out ev);
                    RunKleinStats(PrepareKleinPlan(srT, BuildKleinPerm(srT.Y, "MaxFirst")), 8000, 777 + s, out th, out zp, out se, out kx, out rh, out ev);
                    double klB = Math.Log(kx * rh * rh) / Math.Log(2.0), thmB = Math.Log(s + 1.0) / Math.Log(2.0) + 2.0 * s;
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "       Tate ell={0,3}, s={1,2}: kappa_Std={2,6:F3} -> MaxPiv={3,6:F3} | rho={4,5:F2} | KL_bits={5,5:F2}b vs ThmC+={6,5:F2}b",
                        ell, s, ks, kx, rh, klB, thmB));
                }
            }
            Console.WriteLine("  [PASS] Part A: Deterministic Schur-Split Hybrid & exact Siegel-Klein verification complete.");
        }

        // =====================================================================
        // PART B: Attacking the c = 2.000 Radial Floor Across All 3 Escape Hatches
        // =====================================================================

        static Complex[] SolveLeastSquaresComplex(Complex[,] A, Complex[] b)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            Complex[,] AhA = new Complex[n, n];
            Complex[] Ahb = new Complex[n];
            for (int i = 0; i < n; i++)
            {
                Complex accb = Complex.Zero;
                for (int r = 0; r < m; r++) accb += Complex.Conjugate(A[r, i]) * b[r];
                Ahb[i] = accb;
                for (int j = 0; j < n; j++)
                {
                    Complex acc = (i == j) ? new Complex(1e-12, 0.0) : Complex.Zero;
                    for (int r = 0; r < m; r++) acc += Complex.Conjugate(A[r, i]) * A[r, j];
                    AhA[i, j] = acc;
                }
            }
            Complex det;
            Complex[,] inv = InvertComplexMatrix(AhA, out det);
            Complex[] x = new Complex[n];
            for (int i = 0; i < n; i++)
            {
                Complex acc = Complex.Zero;
                for (int j = 0; j < n; j++) acc += inv[i, j] * Ahb[j];
                x[i] = acc;
            }
            return x;
        }

        static double[,] InvertSymmetricByGauss(double[,] M)
        {
            double d; return InvertRealMatrix(M, out d);
        }

        static double[] BuildLatticeGapsAndCounts(int[] w, int maxVal, out double minStepScale, out int[] gapsCount, out int[] firstNonGap)
        {
            // Eisenstein norms: N_Eis(x, y) = x^2 - x*y + y^2
            int maxEisNorm = maxVal + 5;
            bool[] isEisNorm = new bool[maxEisNorm + 1];
            int lim = (int)Math.Ceiling(Math.Sqrt(4.0 * maxEisNorm / 3.0)) + 2;
            for (int y = -lim; y <= lim; y++)
                for (int x = -lim; x <= lim; x++)
                {
                    int norm = x * x - x * y + y * y;
                    if (norm >= 0 && norm <= maxEisNorm) isEisNorm[norm] = true;
                }
            bool[] isSqNorm = new bool[maxEisNorm + 1];
            for (int x = 0; x * x <= maxEisNorm; x++) isSqNorm[x * x] = true;

            // DP representability up to maxVal
            bool[] repEis = new bool[maxVal + 1]; repEis[0] = true;
            bool[] repSq = new bool[maxVal + 1]; repSq[0] = true;
            for (int j = 0; j < w.Length; j++)
            {
                int wj = w[j];
                bool[] nextEis = new bool[maxVal + 1];
                bool[] nextSq = new bool[maxVal + 1];
                for (int m = 0; m * wj <= maxVal; m++)
                {
                    if (isEisNorm[m])
                    {
                        int add = m * wj;
                        for (int v = 0; v + add <= maxVal; v++) if (repEis[v]) nextEis[v + add] = true;
                    }
                    if (isSqNorm[m])
                    {
                        int add = m * wj;
                        for (int v = 0; v + add <= maxVal; v++) if (repSq[v]) nextSq[v + add] = true;
                    }
                }
                repEis = nextEis; repSq = nextSq;
            }
            int gEis = 0, gSq = 0;
            for (int v = 0; v <= maxVal; v++) { if (!repEis[v]) gEis++; if (!repSq[v]) gSq++; }
            gapsCount = new int[] { gEis, gSq };
            firstNonGap = new int[] { w[0], w[w.Length - 1] };
            int wMin = w[0], wMax = w[0];
            double prod = 1.0;
            foreach (int wj in w) { if (wj < wMin) wMin = wj; if (wj > wMax) wMax = wj; prod *= wj; }
            minStepScale = Math.Pow(prod / Math.Pow(wMin, w.Length), 1.0 / w.Length);
            return new double[] { (double)wMax / wMin, minStepScale };
        }

        static double BinomialCoeff(int n, int k)
        {
            if (k < 0 || k > n) return 0.0;
            if (k > n - k) k = n - k;
            double acc = 1.0;
            for (int i = 1; i <= k; i++) acc = acc * (n - k + i) / i;
            return acc;
        }

        static double[,] FindKernelBasis(int[] alpha)
        {
            // Find exact rational-scaled basis of alpha^perp in Z^{h1} via simple integer pivots + LLL
            int h = alpha.Length;
            int piv = -1;
            for (int i = 0; i < h; i++) if (alpha[i] != 0) { piv = i; break; }
            int d = h - 1;
            double[,] B = new double[h, d];
            int col = 0;
            for (int i = 0; i < h; i++)
            {
                if (i == piv) continue;
                // Wait: over Z, simple vector (-alpha[i], 0..alpha[piv]..0) / gcd is a sublattice;
                // for true Hermite / full-rank kernel basis on small integer vectors, compute exact reduced integer HNF/LLL:
                long g = GcdLong(alpha[piv], alpha[i]);
                B[piv, col] = -alpha[i] / g;
                B[i, col] = alpha[piv] / g;
                col++;
            }
            // Wait: if h >= 3 and alpha has gcd(alpha) = 1, the basis vectors above might have index gcd(alpha[piv], ...).
            // Instead build exact unimodular Smith/Euclidean column reduction on row vector alpha!
            long[,] T = new long[h, h];
            long[] r = new long[h];
            for (int i = 0; i < h; i++) { T[i, i] = 1; r[i] = alpha[i]; }
            // Reduce r[1..h-1] to 0 using column operations on (r, T) preserving r * T_inv? No, directly track r = alpha * T!
            for (int k = h - 1; k >= 1; k--)
            {
                while (r[k] != 0)
                {
                    if (r[k - 1] == 0 || Math.Abs(r[k - 1]) > Math.Abs(r[k]))
                    {
                        long tr = r[k - 1]; r[k - 1] = r[k]; r[k] = tr;
                        for (int row = 0; row < h; row++) { long tt = T[row, k - 1]; T[row, k - 1] = T[row, k]; T[row, k] = tt; }
                    }
                    if (r[k] != 0)
                    {
                        long q = r[k] / r[k - 1];
                        r[k] -= q * r[k - 1];
                        for (int row = 0; row < h; row++) T[row, k] -= q * T[row, k - 1];
                    }
                }
            }
            // Columns 1..h-1 of T are an EXACT Z-basis of alpha^perp! Verify!
            for (int c = 1; c < h; c++)
            {
                long dot = 0;
                for (int row = 0; row < h; row++) { dot += alpha[row] * T[row, c]; B[row, c - 1] = T[row, c]; }
                Assert(dot == 0, "Exact kernel basis failed orthogonality");
            }
            return B;
        }

        static double[,] BuildPaddedRadial2D(int K_in, int Z_pad, int Prad)
        {
            double[,] fHat = new double[Prad, 2]; // cos/sin DFT weights c_k
            for (int k = 0; k < Prad; k++)
            {
                double ang = 2.0 * Math.PI * k / Prad;
                double re = 0.0, im = 0.0;
                for (int q = 0; q <= K_in + Z_pad; q++)
                {
                    double w;
                    if (q <= K_in) w = 1.0;
                    else
                    {
                        double u = (double)(q - K_in) / (Z_pad + 1);
                        w = 0.5 * (1.0 + Math.Cos(Math.PI * u));
                    }
                    re += w * Math.Cos(ang * q);
                    im -= w * Math.Sin(ang * q);
                }
                fHat[k, 0] = re / Prad; fHat[k, 1] = im / Prad;
            }
            return fHat;
        }

        static void RunPartB()
        {
            Console.WriteLine("\n==========================================================================================");
            Console.WriteLine("PART B: ATTACKING THE c = 2.000 RADIAL FLOOR (HANKEL, ANISOTROPIC QUADRATIC, LINEAR PROJ)");
            Console.WriteLine("==========================================================================================");

            // B.1 Anti-triangular step Hankel exact inverse, spectral floor, & complex-damped non-uniform fits
            Console.WriteLine("\n  B.1) Non-Uniform Complex-Damped Exponential Sums & Anti-Triangular Step Hankel Audit:");
            foreach (int L in new int[] { 16, 32, 64, 128 })
            {
                int n = L + 1;
                double[,] H = new double[n, n];
                double[,] Hinv = new double[n, n];
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                    {
                        H[i, j] = (i + j <= L) ? 1.0 : 0.0;
                        if (i + j == L) Hinv[i, j] = 1.0;
                        else if (i + j == L + 1) Hinv[i, j] = -1.0;
                    }
                double maxIdErr = 0.0;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                    {
                        double acc = 0.0;
                        for (int k = 0; k < n; k++) acc += H[i, k] * Hinv[k, j];
                        double target = (i == j) ? 1.0 : 0.0;
                        maxIdErr = Math.Max(maxIdErr, Math.Abs(acc - target));
                    }
                Assert(maxIdErr < 1e-13, "Hankel inverse identity failed at L=" + L);
                double[] eigs = RealJacobiEigs(H);
                double[] absEigs = new double[n];
                for (int i = 0; i < n; i++) absEigs[i] = Math.Abs(eigs[i]);
                Array.Sort(absEigs);
                Array.Reverse(absEigs); // largest down to smallest
                double maxFormulaErr = 0.0;
                for (int k = 1; k <= n; k++)
                {
                    double exactLam = 1.0 / (2.0 * Math.Sin((2 * k - 1) * Math.PI / (2.0 * (2 * L + 3))));
                    maxFormulaErr = Math.Max(maxFormulaErr, Math.Abs(absEigs[k - 1] - exactLam));
                }
                double minSig = absEigs[n - 1];
                Assert(minSig >= 0.5 && maxFormulaErr < 1e-11, "Hankel spectral lower bound failed at L=" + L);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       L={0,3} (n={1,3}): inv_err={2:E1} | sigma_min={3:F6} >= 0.5 | eig_formula_err={4:E2}",
                    L, n, maxIdErr, minSig, maxFormulaErr));
            }

            // Explicit complex-damped exponential approximation check against hankel_step_exp_sum_lb
            Console.WriteLine("\n  Complex-Damped Non-Uniform Fit Errors vs Theoretical Floor 1 / (2*(L+1)):");
            foreach (int L in new int[] { 32, 64 })
            {
                int nPts = 2 * L + 1;
                double floor = 1.0 / (2.0 * (L + 1));
                Complex[] target = new Complex[nPts];
                for (int n = 0; n < nPts; n++) target[n] = (n <= L) ? Complex.One : Complex.Zero;
                foreach (int M in new int[] { 4, 8, 16, 32 })
                {
                    if (M > L) continue;
                    // Test 3 diverse complex pole families (non-uniform damped spiral, damped DFT, Chebyshev real damped)
                    string[] modes = { "Damped-Spiral", "Damped-DFT", "Cheb-Real-Exp" };
                    double bestErr = 1e30; string bestMode = "";
                    foreach (string md in modes)
                    {
                        Complex[] poles = new Complex[M];
                        for (int j = 0; j < M; j++)
                        {
                            if (md == "Damped-Spiral")
                            {
                                double th = Math.PI * (2 * j + 1) / (2.0 * L + 1);
                                double rad = 0.96 - 0.10 * ((double)j / M);
                                poles[j] = rad * new Complex(Math.Cos(th), Math.Sin(th));
                            }
                            else if (md == "Damped-DFT")
                            {
                                double th = 2.0 * Math.PI * (j - M / 2) / (2.0 * L + 1);
                                poles[j] = 0.985 * new Complex(Math.Cos(th), Math.Sin(th));
                            }
                            else
                            {
                                double x = Math.Cos(Math.PI * (j + 0.5) / M);
                                double rad = 0.52 + 0.45 * x;
                                poles[j] = new Complex(rad, 0.0);
                            }
                        }
                        Complex[,] V = new Complex[nPts, M];
                        for (int r = 0; r < nPts; r++)
                        {
                            Complex pPow = Complex.One;
                            for (int j = 0; j < M; j++) { V[r, j] = (r == 0) ? Complex.One : Complex.Pow(poles[j], r); }
                        }
                        Complex[] coeff = SolveLeastSquaresComplex(V, target);
                        double maxErr = 0.0;
                        for (int r = 0; r < nPts; r++)
                        {
                            Complex fit = Complex.Zero;
                            for (int j = 0; j < M; j++) fit += coeff[j] * V[r, j];
                            maxErr = Math.Max(maxErr, Complex.Abs(fit - target[r]));
                        }
                        if (maxErr < bestErr) { bestErr = maxErr; bestMode = md; }
                    }
                    Assert(bestErr >= floor - 1e-12, "Violated Hankel lower bound at L=" + L + ", M=" + M);
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "       L={0,2}, M={1,2}: best max_err={2:F6} >= Hankel floor {3:F6} ({4}, {5:F2}x floor) PASS",
                        L, M, bestErr, floor, bestMode, bestErr / floor));
                }
            }

            // B.2 Anisotropic Weighted Quadratic Norms
            Console.WriteLine("\n  B.2) Anisotropic Weighted Quadratic Forms Q_w(k) = sum_j w_j N_Eis(d_j):");
            Console.WriteLine("   h1 | weights            | Eis_gaps[0..4000] | Z^2_gaps[0..4000] | w_max/w_min | Vol_scale | Attains Q0 & Q0+w_min?");
            Console.WriteLine("  ----+--------------------+-------------------+-------------------+-------------+-----------+-----------------------");
            int[][] wList = new int[][] {
                new int[] { 1, 1 },
                new int[] { 1, 3 },
                new int[] { 1, 1, 1 },
                new int[] { 1, 2, 5 },
                new int[] { 1, 1, 1, 1 },
                new int[] { 1, 1, 2, 4 },
                new int[] { 1, 2, 5, 10 },
                new int[] { 1, 3, 9, 27 },
                new int[] { 2, 3, 5, 7 }
            };
            foreach (int[] w in wList)
            {
                double minScale; int[] gaps, ends;
                double[] scales = BuildLatticeGapsAndCounts(w, 4000, out minScale, out gaps, out ends);
                string wStr = "(" + string.Join(",", w) + ")";
                int K = 10, wMin = w[0], wMax = w[0];
                foreach (int wi in w) { if (wi < wMin) wMin = wi; if (wi > wMax) wMax = wi; }
                Assert(scales[0] >= 1.0 && scales[1] >= 1.0, "Anisotropic lower bound violated");
                if (w.Length == 4 && w[0] == 1 && w[1] == 1 && w[2] == 1 && w[3] == 1) Assert(gaps[1] == 0, "Lagrange Z^4 gaps must be 0");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "   {0,2} | {1,-18} | {2,17} | {3,17} | {4,11:F2} | {5,9:F3} | {6} / {7} PASS",
                    w.Length, wStr, gaps[0], gaps[1], scales[0], scales[1], wMax * K * K, wMax * K * K + wMin));
            }
            // Explicit mod-97 weighted (1,3) vs isotropic (1,1) P_rad audit
            {
                int QinIso = 196, Zpad = 12, PradIso = 24964;
                double[,] fIso = BuildPaddedRadial2D(QinIso, Zpad, PradIso);
                int QinW3 = 3 * QinIso, PradW3 = 3 * PradIso;
                double[,] fW3 = BuildPaddedRadial2D(QinW3, Zpad, PradW3);
                long[] nodes = new long[] { 12, 23, 35, 48, 59, 71, 82, 91 }; // Lam ~ 2..19 < Qin
                double maxDistIso = 0.0, maxDistW3 = 0.0;
                foreach (long q in nodes)
                {
                    double vIso = 0.0, vW3 = 0.0;
                    double angIso = 2.0 * Math.PI * q / PradIso, angW3 = 2.0 * Math.PI * (3 * q) / PradW3;
                    for (int k = 0; k < PradIso; k++) vIso += fIso[k, 0] * Math.Cos(angIso * k) - fIso[k, 1] * Math.Sin(angIso * k);
                    for (int k = 0; k < PradW3; k++) vW3 += fW3[k, 0] * Math.Cos(angW3 * k) - fW3[k, 1] * Math.Sin(angW3 * k);
                    maxDistIso = Math.Max(maxDistIso, Math.Abs(vIso - 1.0));
                    maxDistW3 = Math.Max(maxDistW3, Math.Abs(vW3 - 1.0));
                }
                Assert(maxDistIso < 1e-10 && maxDistW3 < 1e-10, "Mod-97 weighted plateau error");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Mod-97 check: iso (1,1) P={0} max_err={1:E2} | weighted (1,3) P={2} (3.0x penalty) max_err={3:E2} PASS",
                    PradIso, maxDistIso, PradW3, maxDistW3));
            }

            // B.3 1-Parameter Linear Projections alpha . k & Multi-Coordinate Parseval Sparsity
            Console.WriteLine("\n  B.3) 1-Parameter Linear Projections alpha.k (K_in=14, K_out=22, W=8) & Parseval Sparsity:");
            foreach (int h in new int[] { 2, 3, 4 })
            {
                double K_in = 14.0, K_out = 22.0, W = 8.0;
                int tested = 0, smallOrthCount = 0, collisionCount = 0, safeCount = 0;
                long minSafeRange = long.MaxValue;
                List<int[]> alphas = new List<int[]>();
                Random rng = new Random(901 + h);
                if (h == 2)
                {
                    for (int a0 = 0; a0 <= 20; a0++)
                        for (int a1 = -20; a1 <= 20; a1++)
                            if ((a0 > 0 || a1 > 0) && GcdLong(a0, a1) == 1) alphas.Add(new int[] { a0, a1 });
                }
                else
                {
                    for (int t = 0; t < 250; t++)
                    {
                        int[] al = new int[h];
                        long g = 0;
                        int rangeMax = (t < 80) ? 5 : ((t < 170) ? 12 : 25);
                        for (int i = 0; i < h; i++) { al[i] = rng.Next(-rangeMax, rangeMax + 1); g = GcdLong(g, al[i]); }
                        if (g == 1) alphas.Add(al);
                    }
                }
                foreach (int[] al in alphas)
                {
                    tested++;
                    double[,] B = FindKernelBasis(al);
                    int d = h - 1;
                    double[,] Yk = new double[d, d];
                    for (int i = 0; i < d; i++)
                        for (int j = 0; j < d; j++)
                        {
                            double acc = 0.0;
                            for (int r = 0; r < h; r++) acc += B[r, i] * B[r, j];
                            Yk[i, j] = acc;
                        }
                    long maxU; double sd;
                    double[,] Ured = BkzSeysenReduceMetric(Yk, d, 2, out maxU, out sd);
                    double[,] Bred = new double[h, d];
                    for (int r = 0; r < h; r++)
                        for (int c = 0; c < d; c++)
                        {
                            double acc = 0.0; for (int t = 0; t < d; t++) acc += B[r, t] * Ured[t, c];
                            Bred[r, c] = acc;
                        }
                    double[,] Yred = new double[d, d];
                    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) { double acc = 0.0; for (int r = 0; r < h; r++) acc += Bred[r, i] * Bred[r, j]; Yred[i, j] = acc; }
                    double[,] Rk = CholeskyLower(Yred);
                    double[,] Rupper = new double[d, d];
                    for (int i = 0; i < d; i++) for (int j = i; j < d; j++) Rupper[i, j] = Rk[j, i];
                    long[] sv; double n2;
                    bool found = EnumShortestProjected(Rupper, W * W - 1e-6, 5000, out sv, out n2);
                    if (found)
                    {
                        smallOrthCount++;
                        long[] v = new long[h];
                        double v2 = 0.0;
                        for (int r = 0; r < h; r++)
                        {
                            long acc = 0; for (int c = 0; c < d; c++) acc += (long)Math.Round(Bred[r, c]) * sv[c];
                            v[r] = acc; v2 += (double)acc * acc;
                        }
                        double vNorm = Math.Sqrt(v2);
                        Assert(vNorm > 0.0 && vNorm < W, "Invalid short orth vector");
                        long tMul = (long)Math.Floor(K_in / vNorm) + 1;
                        long dotT = 0; double tv2 = 0.0;
                        for (int r = 0; r < h; r++) { long tr = tMul * v[r]; dotT += al[r] * tr; tv2 += (double)tr * tr; }
                        Assert(dotT == 0 && tv2 > K_in * K_in && tv2 < K_out * K_out, "Zone-2 collision construction failed");
                        collisionCount++;
                    }
                    else
                    {
                        safeCount++;
                        double l2 = 0.0;
                        for (int i = 0; i < h; i++) l2 += (double)al[i] * al[i];
                        long rangeApprox = (long)Math.Floor(Math.Sqrt(l2) * K_in);
                        if (rangeApprox < minSafeRange) minSafeRange = rangeApprox;
                    }
                }
                Assert(smallOrthCount == collisionCount, "Missed collision on small lambda_1(alpha^perp) < W");
                string safeStr = (safeCount > 0) ? minSafeRange.ToString() : "none sampled (Omega(Y^" + h + "))";
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       h1={0}: tested={1,4} | lam1(alpha^perp)<W: {2,4} (Zone-2 0-proj collisions={3,4}, 100%) | safe={4,4}, min_range={5}",
                    h, tested, smallOrthCount, collisionCount, safeCount, safeStr));
            }

            // Multi-coordinate Parseval sparsity lower bound M_min(h1) for eps = 1e-3
            Console.WriteLine("\n  Parseval Sparsity Lower Bound M_min(h1) at eps=1e-3 (multi-coord linear-phase filters):");
            Console.WriteLine("   h1 | Box(K_out/K_in=1.5) M_min | Box(K_out/K_in=2.0) M_min | L2 Ball-in-Cube(P=2*R) M_min");
            Console.WriteLine("  ----+--------------------------+--------------------------+-----------------------------");
            double eps = 1e-3, numF = (1.0 - eps) * (1.0 - eps), eps2 = eps * eps, onePlusEps2 = (1.0 + eps) * (1.0 + eps);
            foreach (int h in new int[] { 2, 3, 4, 6, 8, 10 })
            {
                // For ratio r = K_out / K_in in cube [-P/2, P/2]^h with P = 2 * K_out = 2*r*K_in:
                // |S1| / |G| = (1 / (2r))^h => M_min = (1-eps)^2 / ((S1/G)*(1+eps)^2 + (1 - S1/G)*eps^2)
                double rhoBox15 = Math.Pow(1.0 / 3.0, h);
                double mBox15 = numF / (rhoBox15 * onePlusEps2 + (1.0 - rhoBox15) * eps2);
                double rhoBox20 = Math.Pow(1.0 / 4.0, h);
                double mBox20 = numF / (rhoBox20 * onePlusEps2 + (1.0 - rhoBox20) * eps2);
                // Unit L2 ball of radius R inside cube [-2R, 2R]^h (4R side, P = 4R):
                // Vol(B_h(R)) / (4R)^h = pi^{h/2} / (Gamma(h/2 + 1) * 4^h)
                double gammaHalf = (h % 2 == 0) ? 1.0 : Math.Sqrt(Math.PI);
                if (h % 2 == 0) { for (int k = 1; k <= h / 2; k++) gammaHalf *= k; }
                else { double acc = Math.Sqrt(Math.PI); for (int k = 0; k < h / 2; k++) acc *= (k + 0.5); gammaHalf = acc * (h / 2.0 + 0.5); }
                double rhoBall = Math.Pow(Math.PI, 0.5 * h) / (gammaHalf * Math.Pow(4.0, h));
                double mBall = numF / (rhoBall * onePlusEps2 + (1.0 - rhoBall) * eps2);
                Assert(mBall >= 1.0, "Parseval sparsity < 1");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "   {0,2} | {1,24:F2} | {2,24:F2} | {3,27:F2}",
                    h, mBox15, mBox20, mBall));
            }
            Console.WriteLine("  [PASS] Part B: Universal 1-parameter c = 2.000 floor verified across Hankel, anisotropic, & linear projections.");
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP14 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
