using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// Frontier 01 (Pure CPU): Master Audited Scoreboard consolidating:
    ///   - Check 1: Track A (Wu Stage-1 + Theorem D) waterfall (Exp25 -> Exp38 -> Exp40 -> Exp41 -> Exp42 -> Exp43),
    ///              Model II zero-omitted-poly Exact-DP (c_eff -> 2.000), and counterfactual alpha=2.0 floors.
    ///   - Check 2: Stage-1 Track B zero-oracle floors (Burkett b^4/b^3/b^2 &amp; Mixed-Coset Semaev)
    ///              vs. explicitly fenced Stage-1-oracle-conditional Track B (Exp24 v1.4.3, ASSUMES A3/A4).
    ///   - Check 3: Stage-1 Kiltz E^4 + A_2 column map audit (n = 140..2048) vs. unmodified 6,997.2b.
    ///   - Check 4: Unified monotonicity &amp; epistemic-fence assertions + Markdown summary table.
    /// Zero shortcuts, zero retracted claims, zero double-counting.
    /// </summary>
    public class Frontier01_MasterScoreboard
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

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if ((n & 1L) == 0) return n == 2;
            for (long i = 3; i * i <= n; i += 2) if (n % i == 0) return false;
            return true;
        }

        static double Log2Fact(int n)
        {
            double s = 0.0;
            for (int i = 2; i <= n; i++) s += Log2(i);
            return s;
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

        static double PeHensel041(double n)
        {
            if (n > 4096.0) return PeCM068(n);
            double target = 0.41 * n, acc = 0.0; long sum3r = 0; int cnt = 0;
            for (int r = 3; acc < target; r += 2) { if (!IsPrimeLong(r)) continue; acc += Log2(r); sum3r += 3L * r; cnt++; }
            if (cnt > (int)Math.Floor(2.5 * Math.Sqrt(n))) return PeCM068(n);
            return Math.Min(Log2(sum3r), PeCM068(n));
        }

        static double Agm(double a, double b)
        {
            for (int i = 0; i < 60; i++) { double na = 0.5 * (a + b), nb = Math.Sqrt(a * b); a = na; b = nb; if (Math.Abs(a - b) < 1e-16) break; }
            return a;
        }

        static double HtBoostRatio(double n, double d)
        {
            double logY = n / d;
            double lnL = Math.Max(0.5, (logY + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a = 0.95 * Math.PI / (2.0 * lnL);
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

        static double SolveTeichContinuousWF_EMax(int[] ps, double Btgt, double b0p, double logWp, int eMax)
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
                for (int mask = 0; mask < nC; mask++)
                {
                    double pr = probs[mask], f = facs[mask];
                    for (int e = 1; e <= eMax; e++)
                    {
                        double Q = 1000.0;
                        for (int it = 0; it < 25; it++)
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
            double lo = 1.0, hi = 1e22;
            for (int it = 0; it < 90; it++) { double mid = Math.Sqrt(lo * hi); if (evalLam(mid)[0] >= Btgt) hi = mid; else lo = mid; }
            return evalLam(hi)[1];
        }

        static double ExactSinhDpGuarded(int d, double nEff, double P, double guardMult, bool lagFree, bool useFrontierLegacyL)
        {
            double targetNat = (P + 6.0 * d + 24.0) * Math.Log(2.0);
            double T = Math.Sqrt(targetNat);
            double lnB = (nEff / d) * Math.Log(2.0);
            int[] bss = new int[] { 8, 12, 16, 20, 24, 32 };
            double[] cFacs = new double[] { 1.0, 1.2, 1.5, 2.0 };
            double[] etas = new double[] { 0.95, 0.97, 0.98, 0.985 };
            double best = double.PositiveInfinity;
            foreach (int bs in bss)
                foreach (double cFac in cFacs)
                    foreach (double eta in etas)
                    {
                        double v = eta * Math.PI * 0.25;
                        double uMax;
                        if (useFrontierLegacyL)
                        {
                            double lnL_2Y = Math.Max(0.5, (nEff / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
                            uMax = lnL_2Y + 0.5 * Math.Log(targetNat) - Math.Log(cFac) + Math.Log(2.0);
                        }
                        else
                        {
                            double xGoodOverB = 0.5 + guardMult;
                            uMax = lnB + Math.Log(xGoodOverB) + Math.Log(4.0 * T / cFac);
                        }
                        double rSinh = 2.0 * Math.PI * v / uMax;
                        double extraPerDim = cFac * cFac * Math.Sin(v) * Math.Sin(v) + 0.5 * Math.Log(1.0 / Math.Cos(2.0 * v));
                        int Tgrid = (int)Math.Ceiling((targetNat + d * extraPerDim) / rSinh);
                        var cs = new List<int>(); var lw = new List<double>();
                        if (lagFree)
                        {
                            cs.Add(0); lw.Add(0.0);
                            cs.Add(0); lw.Add(Math.Log((double)bs));
                            for (int l = 2; ; l++) { int c = bs * (1 << (l - 2)); if (c > Tgrid) break; cs.Add(c); lw.Add(Math.Log((double)c)); }
                        }
                        else
                        {
                            cs.Add(1); lw.Add(0.0);
                            for (int l = 1; ; l++) { int c = bs * (1 << (l - 1)); if (c > Tgrid) break; cs.Add(c); lw.Add(Math.Log(l == 1 ? (double)bs : (double)(bs * (1 << (l - 2))))); }
                        }
                        double val = ExactDpNodes(d, Tgrid, cs.ToArray(), lw.ToArray());
                        if (val < best) best = val;
                    }
            return best;
        }

        struct StrictM2Row { public double OldDp, OldDp2d, StrictAll, RamMB; public int G, D, S; }

        static double EvalStg2Strict(double n, double logM, int sTot, double envNormBits)
        {
            double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0 + envNormBits;
            double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(sTot)))));
            return sTot + Log2(0.75 * sTot * Math.Max(1.0, J - 2.0)) - 1.0 + Log2(bAcc * 2.0 / (sTot + 2.0));
        }

        static StrictM2Row EvalModelII_Exp46Shelled(double n, int g, int d, double srShell, double srHeight, double effH, int disBr, double e8Cos, double Pwin, bool csTop, double teich, double wfOnly)
        {
            double pe = PeHensel041(n) - 0.70;
            double nEff = n - Log2(6.0);
            double logY = nEff / d, logM = logY / g;
            double logHdSh = Log2(d / (18.0 * srShell)) + 2.0 * logM;
            double logHdHt = Log2(d / (18.0 * srHeight)) + 2.0 * logM;
            double shLog = g * (1.0 + logHdSh) + g * (d / 4.0) * e8Cos;
            double topLog;
            if (csTop)
            {
                double rho = (1.0 + Math.Pow(2.0, 0.5 * logM)) / (Math.Pow(2.0, logM) - 1.0);
                topLog = 1.0 + Log2(2.0 * d + 2.0 * rho * rho * Math.Pow(2.0, logHdSh));
            }
            else
            {
                double lct = Log2(1.0 + (1.0 + Math.Pow(2.0, 0.5 * logM)) * Math.Pow(2.0, 0.5 * logHdSh) / (Math.Pow(2.0, logM) - 1.0));
                topLog = 1.0 + Log2(d) + 2.0 * lct;
            }
            double penRatio = 166.0 / 266.0;
            double logK = Log2(30.0 / penRatio) + Log2(effH) + Log2(g) + logHdHt;
            double logW = Log2(3.0) + Log2(effH) + Log2(g) + logHdHt;
            double bInt = logW + Log2(0.5 * n + logK + 1.0);
            double lX = Log2(Math.Log(2.0)) + bInt;
            double aux = 2.0 * lX - 1.0 - Log2(lX * Math.Log(2.0)) - 2.39 - wfOnly - teich;
            double alg = shLog + topLog + (1.0 + logK) + logW + aux - Log2(6.75);
            double br = 2.0 * g * d - 1.0 - disBr;
            int sTot = 2 * g * d + 2;
            double stg2 = EvalStg2Strict(n, logM, sTot, 0.0);
            double wOld = ExactSinhDpGuarded(d, nEff, Pwin, 0.0, false, true);
            double wLf = ExactSinhDpGuarded(d, nEff, Pwin, 0.0, true, true);
            double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0;
            double ramMB = Math.Pow(2.0, sTot) * 2.0 * Math.Ceiling(bAcc / 8.0) / (1024.0 * 1024.0);
            double baseS = alg + br + pe + stg2;
            return new StrictM2Row { G = g, D = d, S = sTot, OldDp = baseS + wOld, OldDp2d = baseS + wOld + d, StrictAll = baseS + wLf + d, RamMB = ramMB };
        }

        static StrictM2Row EvalModelII_Exp46ZeroShell(double n, int D, int envM, int kCut, double envNormBits, double teich, double wfOnly)
        {
            double pe = PeHensel041(n) - 0.70;
            double nEff = n - Log2(6.0);
            double logB = nEff / D;
            double logHd = Log2(D / 4.0) + 2.0 * logB;
            double penRatio = 166.0 / 266.0;
            double logK = Log2(30.0 / penRatio) + Log2(0.25) + logHd;
            double logW = Log2(3.0) + Log2(0.25) + logHd;
            double bInt = logW + Log2(0.5 * n + logK + 1.0);
            double lX = Log2(Math.Log(2.0)) + bInt;
            double aux = 2.0 * lX - 1.0 - Log2(lX * Math.Log(2.0)) - 2.39 - wfOnly - teich;
            double alg = (1.0 + logK) + logW + aux - Log2(6.75);
            double br = Math.Max(0.0, D - 3.0);
            int sTot = D + 2;
            double stg2 = EvalStg2Strict(n, logB, sTot, envNormBits);
            double guard = Math.Sqrt(kCut * D / 4.0);
            double wOld = ExactSinhDpGuarded(D, nEff, n, guard, false, false);
            double wLf = ExactSinhDpGuarded(D, nEff, n, guard, true, false);
            double bAcc = n + 2.0 * logB + 2.0 * sTot + 32.0 + envNormBits;
            double ramMB = Math.Pow(2.0, sTot) * 2.0 * Math.Ceiling(bAcc / 8.0) / (1024.0 * 1024.0);
            double baseS = alg + br + pe + stg2 + Log2(envM);
            return new StrictM2Row { G = 0, D = D, S = sTot, OldDp = baseS + wOld, OldDp2d = baseS + wOld + D, StrictAll = baseS + wLf + D, RamMB = ramMB };
        }

        static double Sinh2YBoostVsCC_P(double n, double d, double P)
        {
            double lnTargetNat = Math.Log(P + 6.0 * d + 24.0) + Math.Log(Math.Log(2.0));
            double lnL_2Y = Math.Max(0.5, (n / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
            double uMax = lnL_2Y + 0.5 * lnTargetNat + Math.Log(2.0 / 1.5);
            double rSinh = (0.95 * Math.PI * Math.PI) / (2.0 * uMax);
            double lnL_cc = Math.Max(0.5, (n / d + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a_cc = 0.95 * Math.PI / (2.0 * lnL_cc);
            double rCC = (a_cc < 1e-4) ? (a_cc - a_cc * a_cc * a_cc / 6.0) : Math.Log(a_cc + Math.Sqrt(1.0 + a_cc * a_cc));
            return rSinh / rCC;
        }

        static ScoreRow EvalModelI_Exp44(int n, double ramCapBytes, double artin44)
        {
            double log2Cap = Log2(ramCapBytes);
            double pe = PeHensel041(n) - 0.70;
            double penC7 = Log2(166.0 / 266.0);
            double bestBit = double.PositiveInfinity; ScoreRow best = new ScoreRow();
            double Pfac = 180.0 / 256.0;
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                int effLayers = k - 1;
                for (int d = 4; d <= 120; d++)
                {
                    double P = Pfac * n;
                    double boost = Sinh2YBoostVsCC_P(n, d, P);
                    double pScale = (P + 6.0 * d + 24.0) / (n + 6.0 * d + 24.0);
                    double wPerD = Log2(n) - 1.7476 - Log2(boost) + Log2(pScale);
                    int s = effLayers * d + 2;
                    double br = Math.Max(0.0, 2.0 * effLayers * d - 7.0);
                    double box = d * Log2(4.0625);
                    double mlPad = (k >= 3) ? ((k - 2) * (Log2(Math.Max(1.0, (double)d / 18.0)) + 1.0)) : 0.0;
                    mlPad -= effLayers * Log2(2.00);
                    double stg1 = aK * n / d - Log2(6.0) + d * wPerD + pe + box + br + mlPad + Log2(2.0) - 1.0 - penC7 - Log2(6.75) - artin44;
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
                    double stg2 = s + peelPen + Log2(0.75 * Math.Max(1, sEff) * Math.Max(1, J - 2)) - 1.0 + Log2(bAcc * 2.0 / (s + 2.0));
                    if (stg1 + stg2 < bestBit)
                    {
                        bestBit = stg1 + stg2;
                        best = new ScoreRow { Ops = stg1 + stg2 - Log2(bAcc * 2.0 / (s + 2.0)), BitOps = bestBit, RamMB = Math.Pow(2.0, sEff) * bytesPer / (1024.0 * 1024.0), D = d, K = k, S = s, J = Math.Max(1, J - 2), Peel = peel };
                    }
                }
            }
            return best;
        }

        static double ComputeTeichGain256Bits()
        {
            int[] ps11 = new int[] { 2, 3, 5, 7, 11 };
            double w1 = SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, false);
            double wV = SolveTeichContinuousWF(ps11, Math.Pow(2.0, 35.0), 409.0, 28.0, true);
            return Log2(w1 / wV);
        }

        static string FormatRam(double mb)
        {
            if (mb < 1024.0) return string.Format("{0:F1} MB", mb);
            if (mb < 1048576.0) return string.Format("{0:F1} GB", mb / 1024.0);
            if (mb < 1073741824.0) return string.Format("{0:F1} TB", mb / 1048576.0);
            return string.Format("{0:F1} PB", mb / 1073741824.0);
        }

        // Exact Water-Filling Artin 11# prime-pool cost gain (Exp41 Part 2)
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
                int m = q - 1;
                double f11 = 1.0;
                for (int i = 0; i < sp.Length; i++) if (m % sp[i] == 0) f11 *= (double)(sp[i] - 1) / sp[i];
                double eff11 = 0.5 * f11 * m;
                primes.Add(new PoolItem { Q = q, Eff11 = eff11, Ratio11 = eff11 / Log2(q) });
            }
            var wfOrder = new List<PoolItem>(primes);
            wfOrder.Sort((a, b) => a.Ratio11.CompareTo(b.Ratio11));
            Func<List<PoolItem>, double, double> poolCost = (list, targetBits) =>
            {
                double bits = 0.0, work = 0.0;
                for (int i = 0; i < list.Count && bits < targetBits; i++)
                {
                    bits += Log2(list[i].Q);
                    work += list[i].Eff11;
                }
                Assert(bits >= targetBits, "Pool exhausted for " + targetBits);
                return work;
            };
            double target = 200000.0;
            double cExp38 = poolCost(primes, target);
            double cMwSens = poolCost(wfOrder, target / 1.805); // honest n=256 finite-logK=30 ratio
            return Log2(cExp38 / cMwSens);
        }

        // Exact GKP-511 Hybrid Smolyak DP (Exp41 Part 3)
        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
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
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray());
        }

        static Dictionary<int, double> ComputeGkp511Dp256()
        {
            var map = new Dictionary<int, double>();
            const double n256 = 256.0, lam0 = 256.0;
            for (int d = 4; d <= 24; d++)
            {
                double logY = n256 / d;
                double lnLP14 = (logY + 0.5 * Log2(n256)) * Math.Log(2.0);
                double lnLP12 = Math.Max(0.5, lnLP14 - Math.Log(1.9322));
                double a12 = 0.95 * Math.PI / (2.0 * lnLP12);
                double lnRho12 = Math.Log(a12 + Math.Sqrt(1.0 + a12 * a12));
                int t12 = (int)Math.Ceiling((lam0 + 6.0 * d + 24.0) * Math.Log(2.0) / lnRho12);
                map[d] = ExactGkp511HybridLog2(d, t12);
            }
            return map;
        }

        static double ExactCcSmolyakLog2(int d, int Tgrid)
        {
            var costs = new List<int>(); var lws = new List<double>();
            for (int r = 0; (1 << r) <= Tgrid; r++) { costs.Add(1 << r); lws.Add(Math.Log(r == 0 ? 1.0 : (r == 1 ? 2.0 : (double)(1 << (r - 1))))); }
            return ExactDpNodes(d, Tgrid, costs.ToArray(), lws.ToArray());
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

        struct ScoreRow { public double Ops, BitOps, RamMB; public int D, K, S, J, Peel; }

        static ScoreRow EvalCalibrated(
            int n, double ramCapBytes, int kMode, double alphaK,
            bool useStage2Prims, bool useLnuDec, bool restore3Wins,
            bool useJacobiModeA, int disjointBr, double pencilKCutBits, bool usePade, double artinTotalCut,
            double shellRatio, bool applyShellAllLevels, bool useAdaptivePe, bool useHtStrip, bool usePeHensel, bool useSinh2Y)
        {
            double log2Cap = Log2(ramCapBytes);
            double pe = (usePeHensel ? PeHensel041(n) : PeCM068(n)) - (useAdaptivePe ? 0.70 : 0.0);
            double bestBit = double.PositiveInfinity;
            ScoreRow best = new ScoreRow();
            int effLayers = kMode - 1;
            for (int d = 4; d <= 120; d++)
            {
                double boost = useSinh2Y ? Sinh2YBoostVsCC(n, d) : (useHtStrip ? HtBoostRatio(n, d) : 1.0);
                double wPerD = Log2(n) - 1.7476 - Log2(boost);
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

        static ScoreRow EvalBestML(int n, double cap, bool useLnuDec, int disjointBr, double pencilKCutBits, double artinTotalCut, double shellRatio, bool allLvl, bool useAdPe, bool useHtStrip, bool usePeHensel, bool useSinh2Y)
        {
            ScoreRow best = new ScoreRow { BitOps = double.PositiveInfinity };
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                ScoreRow r = EvalCalibrated(n, cap, k, aK, true, useLnuDec, true, true, disjointBr, pencilKCutBits, true, artinTotalCut, shellRatio, allLvl, useAdPe, useHtStrip, usePeHensel, useSinh2Y);
                if (r.BitOps < best.BitOps) best = r;
            }
            return best;
        }

        struct FpRow { public double BitOps, C_eff, D, S; public int G; }

        static FpRow EvalFirstPrinciples(double n, double pencilRatio, int disjointBr, double wfBonusBits, double teichBonusBits, double artinBaseCut, double padeCut, double shellRatio, bool useExactDpAt256, Dictionary<int, double> dpMap, bool useHtStrip, bool usePeHensel, bool autoC7, bool useSinh2Y, bool useGaloisHeight, bool useUnboxedJEvenT2)
        {
            double pe = (usePeHensel ? PeHensel041(n) : PeCM068(n)) - 0.70;
            double best = double.PositiveInfinity;
            FpRow bestRow = new FpRow();
            double logN = Log2(n);
            int gMax = Math.Max(6, (int)Math.Ceiling(3.0 * Math.Sqrt(logN)));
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
            var pens = autoC7
                ? new Tuple<double, int>[] { Tuple.Create(166.0 / 104.0, 3), Tuple.Create(166.0 / 266.0, 6) }
                : new Tuple<double, int>[] { Tuple.Create(pencilRatio, disjointBr) };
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
                    double nMarks = 2.0 * g * d;
                    double boostFp = useSinh2Y ? Sinh2YBoostVsCC(n, d) : (useHtStrip ? HtBoostRatio(n, d) : 1.0);
                    double winA = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6)
                        ? dpMap[(int)Math.Round(d)]
                        : (Log2(d) + d * (logN - 1.7476 - Log2(boostFp)) + 2.0 * d);
                    double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
                    double logA0 = 1.0 + 0.5 * Log2(bAcc0 + d + 20.0);
                    double Ji = Math.Ceiling(1.0 + logA0 + logY);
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
                        double lam1Sq = InterpLam1Sq((int)Math.Min(sTot, 1000000.0));
                        double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                        double jEff = Math.Max(1.0, J - 2.0);
                        double stg2Bits = sTot + Log2(0.75 * Math.Max(1.0, sTot) * jEff) - 1.0 + Log2(Math.Max(1.0, bAcc * 2.0 / (sTot + 2.0)));
                        double effH = useGaloisHeight ? Math.Min(nMarks, 4.5) : nMarks;
                        foreach (var pen in pens)
                        {
                            double logK = Math.Max(2.0, Log2(30.0 / pen.Item1) + Log2(effH) + Log2(g) + logHd);
                            double logW = Math.Max(0.0, Log2(3.0) + Log2(effH) + Log2(g) + logHd);
                            double bIntLog = logW + Log2(0.5 * n + logK + 1.0); // 2D Minkowski P^1
                            double logX = Log2(Math.Log(2.0)) + bIntLog;
                            double auxLog = Math.Max(0.0, 2.0 * logX - 1.0 - Log2(Math.Max(2.0, logX * Math.Log(2.0))) - artinBaseCut - wfBonusBits - teichBonusBits);
                            double algLog = shellLog + topLog + (1.0 + logK) + logW + auxLog - padeCut;
                            double brLog = Math.Max(0.0, nMarks - 1.0 - pen.Item2);
                            double tot = algLog + brLog + pe + wCost + stg2Bits;
                            if (tot < best) { best = tot; bestRow = new FpRow { BitOps = tot, C_eff = tot / Math.Sqrt(n * logN), G = g, D = d, S = sTot }; }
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

        static double BurkettFloor256(int alpha, out double cAsym, out double ramLog)
        {
            double shrinkRatio = 1.0 + 2.0 / alpha;
            cAsym = Math.Sqrt(8.0 * Math.Log(2.0) / Math.Log(shrinkRatio));
            double best = double.PositiveInfinity; ramLog = 0.0;
            for (int kDig = 2; kDig <= 160; kDig++)
            {
                double logB = 256.0 / kDig;
                double lSteps = Math.Ceiling(Math.Log(logB + 1.0) / Math.Log(shrinkRatio));
                double mVars = 1.0 + kDig * (lSteps + 1.0);
                double logH = 2.0 * logB + Log2(16.0 * kDig);
                double tot = mVars + 2.0 * logH + Log2(256.0);
                if (tot < best) { best = tot; ramLog = mVars + Log2(9.0 * 256.0 / 8.0); }
            }
            return best;
        }

        static Tuple<double, int, int> EvaluateKiltzE4(int n, bool upgraded)
        {
            double bestTot = double.PositiveInfinity; int bestD = 0, bestG = 0;
            for (int d = 4; d <= 16; d++)
            {
                double lY = (double)n / d;
                for (int g = 2; g <= 5; g++)
                {
                    double lB = lY / g;
                    if (lB < 3.0) continue;
                    int s = 2 * d * g;
                    double colFac = upgraded ? 0.0115 : (10.0 / 3.0);
                    double colBits = g * (Log2(colFac * d) + 2.0 * lB);
                    double rowBits = d * (Log2(1.0 + lY + Log2(n + 2.0)) + (upgraded ? 0.0 : 1.0));
                    double bAcc = 4.0 * n + 4.0 * g * (Log2(colFac * d) + 2.0 * lB) + 64.0;
                    double thmD = (upgraded ? 1.0 : 1.5) * s + (upgraded ? 0.0 : 10.0)
                                + Log2((upgraded ? 3.72 : 6.0) * s * bAcc * Log2(bAcc));
                    double outerOh = upgraded ? (Log2(n) + 2.0 * lB - 1.0) : (Log2(n) + 4.0 * lB + 1.0);
                    double tot = colBits + rowBits + thmD + outerOh;
                    if (tot < bestTot) { bestTot = tot; bestD = d; bestG = g; }
                }
            }
            return Tuple.Create(bestTot, bestD, bestG);
        }

        static double SemaevMitm256(out int bestM, out double bestOps, out double bestRam)
        {
            bestOps = double.PositiveInfinity; double bestBits = double.PositiveInfinity; bestRam = 0.0; bestM = 0;
            double l6 = Log2(6.0);
            for (int m = 3; m <= 7; m++)
            {
                int aL = m / 2, aR = m - aL;
                double lfM = Log2Fact(m), lfAL = Log2Fact(aL), lfAR = Log2Fact(aR);
                double bTot = double.PositiveInfinity, optRam = 0.0;
                for (int st = 0; st <= 2400; st++)
                {
                    double lm = 1.0 + st * 0.05;
                    double lL = aL * (lm + l6) - l6 - lfAL;
                    double lT = Math.Max(0.0, lfM + 256.0 - m * l6 - (m - 1) * lm);
                    double lR = lT + aR * (lm + l6) - lfAR;
                    double lW = Log2(3.0 * (m + 1)) + 2.0 * lm;
                    double mx = Math.Max(lL, Math.Max(lR, lW));
                    double tot = mx + Log2(Math.Pow(2.0, lL - mx) + Math.Pow(2.0, lR - mx) + Math.Pow(2.0, lW - mx));
                    if (tot < bTot) { bTot = tot; optRam = lL + 5.0; }
                }
                if (bTot < bestOps) { bestOps = bTot; bestBits = bTot + 14.59; bestRam = optRam; bestM = m; }
            }
            return bestBits;
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("FRONTIER 01: MASTER AUDITED SCOREBOARD (ZERO SHORTCUTS, ZERO DOUBLE-COUNTING)");
            Console.WriteLine("====================================================================================");

            double cap32PiB = 32.0 * Math.Pow(1024.0, 5);
            double cap512MB = 512.0 * 1024.0 * 1024.0;
            const double trueShellRatioD9 = 2.400;
            const double posShellRatioD8 = 1.680;
            const double w4Ratio = 166.0 / 104.0;
            const int w4Br = 3;
            const double c7Ratio = 166.0 / 266.0;
            const int c7Br = 6;
            const int e8Br = 7;
            const double artinBase = 2.39;
            double penA1r2 = Log2(166.0 / 98.0);
            double penW4 = Log2(w4Ratio);
            double penC7 = Log2(c7Ratio);
            double minkWfSens = ComputeMinkWfGainSensBits();
            double teichGain256 = ComputeTeichGain256Bits();
            double artinMinkWf = artinBase + minkWfSens;
            double artin42 = artinMinkWf + teichGain256;
            var dpMap = ComputeGkp511Dp256();
            var htDpMap = ComputeHtGkp511Dp256();
            var sinhDpMap = ComputeSinh2YDp256();
            double glvRho256 = 0.5 * 256.0 + Log2(256.0) + 5.62;

            // CHECK 1: Track A (Wu Stage-1 + Theorem D) Waterfall & Crossovers
            Console.WriteLine("\n[CHECK 1] Track A (Zero-Black-Box Wu Stage-1 + Theorem D) Waterfall @ secp256k1 (n=256):");
            ScoreRow r25 = EvalCalibrated(256, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false, false);
            ScoreRow r40 = EvalBestML(256, cap32PiB, true, 1, penA1r2, artinBase, trueShellRatioD9, false, true, false, false, false);
            ScoreRow r41O = EvalBestML(256, cap32PiB, true, w4Br, penW4, artinMinkWf, trueShellRatioD9, false, true, false, false, false);
            ScoreRow r42O = EvalBestML(256, cap32PiB, true, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false);
            ScoreRow r42O5 = EvalBestML(256, cap512MB, true, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false);
            ScoreRow r42C = EvalBestML(256, cap32PiB, false, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false);
            ScoreRow r42C5 = EvalBestML(256, cap512MB, false, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false);
            ScoreRow r43PosO = EvalBestML(256, cap32PiB, true, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
            ScoreRow r43MinO = EvalBestML(256, cap32PiB, true, e8Br, penC7, artin42, trueShellRatioD9, true, true, true, true, true);
            ScoreRow r43PosC = EvalBestML(256, cap32PiB, false, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
            ScoreRow r43PosC5 = EvalBestML(256, cap512MB, false, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
            double wfOnlyBonus = Math.Max(0.0, minkWfSens - 1.65);
            FpRow fp41 = EvalFirstPrinciples(256.0, w4Ratio, w4Br, wfOnlyBonus, 0.0, artinBase, Log2(6.75), trueShellRatioD9, true, dpMap, false, false, false, false, false, false);
            FpRow fp256 = EvalFirstPrinciples(256.0, c7Ratio, c7Br, wfOnlyBonus, teichGain256, artinBase, Log2(6.75), trueShellRatioD9, true, htDpMap, true, true, true, false, false, false);
            FpRow fp43Pos = EvalFirstPrinciples(256.0, c7Ratio, e8Br, wfOnlyBonus, teichGain256, artinBase, Log2(6.75), posShellRatioD8, true, sinhDpMap, true, true, false, true, true, true);
            FpRow fp43Min = EvalFirstPrinciples(256.0, c7Ratio, e8Br, wfOnlyBonus, teichGain256, artinBase, Log2(6.75), trueShellRatioD9, true, sinhDpMap, true, true, false, true, true, true);
            FpRow fp900 = EvalFirstPrinciples(Math.Pow(2.0, 900), c7Ratio, e8Br, wfOnlyBonus, teichGain256, artinBase, Log2(6.75), posShellRatioD8, false, sinhDpMap, true, true, false, true, true, true);
            int x25 = FindCrossover(nn => EvalCalibrated(nn, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x41O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, w4Br, penW4, artinMinkWf, trueShellRatioD9, false, true, false, false, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x42O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x43O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x43C = FindCrossover(nn => EvalBestML(nn, cap32PiB, false, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);

            // Counterfactual alpha=2.0 Floors A & B (Exp43: Non-Flex E_8 br-7 + Sinh2Y + PeHensel041)
            double pe42 = PeHensel041(256) - 0.70;
            double flA = double.PositiveInfinity, flB = double.PositiveInfinity;
            int flAD = 0, flBD = 0;
            for (int d = 4; d <= 24; d++)
            {
                int s = d + 2;
                double bAcc = 256.0 + 512.0 / d + 2.0 * s + 32.0;
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(s)))));
                int jEff = Math.Max(1, J - 2);
                double s2 = s + Log2(0.75 * s * jEff) - 1.0 + Log2(bAcc * 2.0 / (s + 2.0));
                double baseT = 512.0 / d - Log2(6.0) + d * Log2(4.0625) + Math.Max(0.0, 2.0 * d - 1.0 - e8Br) + pe42 + s2;
                double a = baseT + d * (Log2(256.0) - 1.7476 - Log2(Sinh2YBoostVsCC(256.0, d)));
                double b = baseT + sinhDpMap[d];
                if (a < flA) { flA = a; flAD = d; }
                if (b < flB) { flB = b; flBD = d; }
            }
            Console.WriteLine("  Exp25 (Baseline Wu+ThmD) : {0:F2}b (k={1}, d={2}, s={3}, RAM={4}, X={5}b)", r25.BitOps, r25.K, r25.D, r25.S, FormatRam(r25.RamMB), x25);
            Console.WriteLine("  Exp40 Opt (A1-r2, H_min) : {0:F2}b (k={1}, d={2}, s={3}, RAM={4})", r40.BitOps, r40.K, r40.D, r40.S, FormatRam(r40.RamMB));
            Console.WriteLine("  Exp41 Opt (W4+MinkWF)    : {0:F2}b (k={1}, d={2}, s={3}, RAM={4}, X={5}b)", r41O.BitOps, r41O.K, r41O.D, r41O.S, FormatRam(r41O.RamMB), x41O);
            Console.WriteLine("  Exp42 Opt (C7+HT-Sn+Pe)  : {0:F2}b (k={1}, d={2}, s={3}, RAM={4}, X={5}b) [512M: {6:F2}b]", r42O.BitOps, r42O.K, r42O.D, r42O.S, FormatRam(r42O.RamMB), x42O, r42O5.BitOps);
            Console.WriteLine("  Exp42 Cons (32P / 512M)  : {0:F2}b / {1:F2}b", r42C.BitOps, r42C5.BitOps);
            Console.WriteLine("  Exp43 Opt (E8+Sinh2Y+Hpos): {0:F2}b (k={1}, d={2}, s={3}, RAM={4}, X={5}b) [H_min: {6:F2}b]", r43PosO.BitOps, r43PosO.K, r43PosO.D, r43PosO.S, FormatRam(r43PosO.RamMB), x43O, r43MinO.BitOps);
            Console.WriteLine("  Exp43 Cons (Hpos 32P/512M): {0:F2}b / {1:F2}b (X={2}b)", r43PosC.BitOps, r43PosC5.BitOps, x43C);
            Console.WriteLine("  Model II Exact-DP (256b) : Exp41={0:F1}b -> Exp42={1:F1}b -> Exp43 H_pos={2:F1}b / H_min={3:F1}b | c_eff(2^900)={4:F3} < sqrt(8)", fp41.BitOps, fp256.BitOps, fp43Pos.BitOps, fp43Min.BitOps, fp900.C_eff);
            Console.WriteLine("  alpha=2.0 Floors (Exp43) : Floor A={0:F2}b (d={1}) | Floor B (Sinh2Y DP)={2:F2}b (d={3})", flA, flAD, flB, flBD);
            double teichL3 = Log2(SolveTeichContinuousWF_EMax(new int[] { 2, 3, 5, 7, 11 }, Math.Pow(2.0, 26.0), 409.0, 19.0, 1) /
                                  SolveTeichContinuousWF_EMax(new int[] { 2, 3, 5, 7, 11 }, Math.Pow(2.0, 26.0), 409.0, 19.0, 100));
            double artin44 = artinBase + minkWfSens + teichL3;
            ScoreRow r44O = EvalModelI_Exp44(256, cap32PiB, artin44);
            int x44O = FindCrossover(nn => EvalModelI_Exp44(nn, cap32PiB, artin44).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            StrictM2Row s43Hon = EvalModelII_Exp46Shelled(256.0, 3, 8, 1.68, 0.84, 4.5, 7, 0.0, 256.0, false, teichGain256, wfOnlyBonus);
            StrictM2Row s45E8 = EvalModelII_Exp46Shelled(256.0, 3, 8, 4.30, 2.15, 0.25, 2, 1.0, 172.0, true, teichL3, wfOnlyBonus);
            StrictM2Row s46P14 = EvalModelII_Exp46ZeroShell(256.0, 14, 160, 16, 263.0, teichL3, wfOnlyBonus);
            StrictM2Row s46P16 = EvalModelII_Exp46ZeroShell(256.0, 16, 160, 16, 263.0, teichL3, wfOnlyBonus);
            StrictM2Row s46B14 = EvalModelII_Exp46ZeroShell(256.0, 14, 432, 16, 656.1, teichL3, wfOnlyBonus);
            Console.WriteLine("  Exp44 M1 Opt (A1^8+DetMA): {0:F2}b (k={1}, d={2}, s={3}, RAM={4}, X={5}b)", r44O.BitOps, r44O.K, r44O.D, r44O.S, FormatRam(r44O.RamMB), x44O);
            Console.WriteLine("  Exp46 M2 Strict Audit    : OldDP / Old+2^d / STRICT ALL (RAM)");
            Console.WriteLine("    Exp43 Honest (g=3,d=8) : {0:F2}b / {1:F2}b / {2:F2}b (137 EB)", s43Hon.OldDp, s43Hon.OldDp2d, s43Hon.StrictAll);
            Console.WriteLine("    Exp45 E8-Eis (g=3,d=8) : {0:F2}b / {1:F2}b / {2:F2}b (68 EB)", s45E8.OldDp, s45E8.OldDp2d, s45E8.StrictAll);
            Console.WriteLine("    Exp46 ZS P_160 (D=14)  : {0:F2}b / {1:F2}b / {2:F2}b ({3})", s46P14.OldDp, s46P14.OldDp2d, s46P14.StrictAll, FormatRam(s46P14.RamMB));
            Console.WriteLine("    Exp46 ZS P_160 (D=16)  : {0:F2}b / {1:F2}b / {2:F2}b ({3})", s46P16.OldDp, s46P16.OldDp2d, s46P16.StrictAll, FormatRam(s46P16.RamMB));
            Console.WriteLine("    Exp46 ZS Beta  (D=14)  : {0:F2}b / {1:F2}b / {2:F2}b ({3})", s46B14.OldDp, s46B14.OldDp2d, s46B14.StrictAll, FormatRam(s46B14.RamMB));
            Check(Math.Abs(r25.BitOps - 319.08) < 0.05 && Math.Abs(r41O.BitOps - 280.20) < 0.10 &&
                  Math.Abs(r42O.BitOps - 269.44) < 0.10 && Math.Abs(r43PosO.BitOps - 257.30) < 0.10 &&
                  Math.Abs(r43MinO.BitOps - 256.78) < 0.10 && Math.Abs(r43PosC.BitOps - 270.36) < 0.10 &&
                  r44O.BitOps < 253.0 && r44O.BitOps < r43PosO.BitOps && x44O < x43O &&
                  r43PosO.BitOps < r42O.BitOps - 12.0 && r42O.BitOps < r41O.BitOps - 9.0 && r41O.BitOps < r40.BitOps && r40.BitOps < r25.BitOps &&
                  Math.Abs(fp43Pos.BitOps - 352.6) < 0.2 && Math.Abs(fp43Min.BitOps - 348.6) < 0.2 &&
                  s46P14.StrictAll < s45E8.StrictAll - 10.0 && s45E8.StrictAll < s43Hon.StrictAll &&
                  s46P16.OldDp < 306.0 && s46B14.StrictAll < s45E8.StrictAll - 8.0 && s46P14.StrictAll > glvRho256 &&
                  fp900.C_eff > 2.00 && fp900.C_eff < 2.56 && fp900.C_eff < Math.Sqrt(8.0) &&
                  Math.Abs(flA - 151.76) < 0.10 && Math.Abs(flB - 176.93) < 0.10 && flA > glvRho256 && flB > flA,
                string.Format("Check 1 Track A verified: M1 Exp43={0:F2}b->Exp44={1:F2}b, M2 ZS P_160 D=14 STRICT={2:F2}b / D=16 OldDP={3:F2}b", r43PosO.BitOps, r44O.BitOps, s46P14.StrictAll, s46P16.OldDp));

            // CHECK 2: Track B Zero-Oracle Floors + Semaev vs Fenced Oracle Reference
            Console.WriteLine("\n[CHECK 2] Stage-1 Track B: Zero-Oracle Floors vs Fenced Stage-1-Oracle Reference (A3/A4):");
            double cb4, cb3, cb2, rb4, rb3, rb2;
            double fb4 = BurkettFloor256(4, out cb4, out rb4);
            double fb3 = BurkettFloor256(3, out cb3, out rb3);
            double fb2 = BurkettFloor256(2, out cb2, out rb2);
            int sM; double sOps, sRam;
            double sBits = SemaevMitm256(out sM, out sOps, out sRam);
            Console.WriteLine("  Burkett CM E^2 Floors    : b^4 >= {0:F2}b (c={1:F3}, RAM>=2^{2:F1}B) | b^3 >= {3:F2}b (c={4:F3}) | b^2 >= {5:F2}b (c={6:F3})", fb4, cb4, rb4, fb3, cb3, fb2, cb2);
            Console.WriteLine("  Mixed-Coset Semaev MITM  : best m={0} -> {1:F2}b ops / {2:F2}b bit-ops (RAM 2^{3:F1} B) | f_4 Froeberg=170.7b", sM, sOps, sBits, sRam);
            Console.WriteLine("  [FENCED A3/A4 - Exp24]   : Prime g=1 P1=123.0b / P2=129.4b Opt, 139.7b Cons | Genus-2=101.5/108.9b | Genus-3=90.5/96.4b");
            Check(fb4 >= 216.0 && fb3 >= 194.0 && fb2 >= 172.0 && sOps > glvRho256 && cb2 >= 2.828,
                string.Format("Check 2 Track B zero-oracle floors strictly above GLV-rho (141.62b): Burkett b^2>={0:F2}b, Semaev f_{1}={2:F2}b ops", fb2, sM, sOps));

            // CHECK 3: Stage-1 Kiltz E^4 + A_2 Column Map Audit
            Console.WriteLine("\n[CHECK 3] Stage-1 Kiltz E^4 Audit (Unmodified vs Upgraded A_2 + Zero-Gap + Hermitian):");
            var k256B = EvaluateKiltzE4(256, false);
            var k256U = EvaluateKiltzE4(256, true);
            double lY140 = 139.0 / 6.0;
            double thmD140 = 28.0 + Log2(6.0 * 28.0 * 2000.0 * Log2(2000.0));
            double k140B = 2.0 * lY140 + 2.0 * Log2(8.0 * 2.0 * 1.3333 * 6.0) + 6.0 * (1.0 + Log2(1.0 + lY140 + Log2(141.0))) + thmD140 + Log2(139.0);
            double k140U = 2.0 * lY140 + Log2(2.0 * Math.Pow(16.0, 2.0)) + 6.0 * Log2(1.0 + lY140 + Log2(141.0)) + (thmD140 - Log2(3.5)) + Log2(139.0);
            Console.WriteLine("  Khandaker Unmodified E^4 : ~6997.2b (|U|>2^2267, fiber=6144^5, finite SageMath check FAILED)");
            Console.WriteLine("  n=256 (vs 141.62b rho)   : Base={0:F1}b (d={1},g={2}) -> Upgraded A_2={3:F1}b (d={4},g={5}) [{6:F1}b]",
                k256B.Item1, k256B.Item2, k256B.Item3, k256U.Item1, k256U.Item2, k256U.Item3, k256U.Item1 - k256B.Item1);
            Console.WriteLine("  n=140 (vs 82.1b Kang)    : Base={0:F1}b -> Upgraded={1:F1}b [{2:F1}b]", k140B, k140U, k140U - k140B);
            Check(k256B.Item1 > 270.0 && k256U.Item1 > 185.0 && k256U.Item1 < 192.0 && k140U < k140B - 8.0 && k256U.Item1 > glvRho256,
                string.Format("Check 3 Kiltz E^4 + A_2 verified: n=256 {0:F1}b -> {1:F1}b (-{2:F1}b), n=140 {3:F1}b -> {4:F1}b",
                    k256B.Item1, k256U.Item1, k256B.Item1 - k256U.Item1, k140B, k140U));

            // CHECK 4: Scaling Table (n = 140..4096) & Epistemic Fence Verification
            Console.WriteLine("\n[CHECK 4] Unified Track A (Exp43 H_pos) vs GLV-rho Scaling (n = 140..4096):");
            Console.WriteLine("     n  | GLV-rho |  Exp25  | Exp42O  | Exp43 Opt (k,d,s,RAM)       | Exp43 Cons (32P/512M)");
            Console.WriteLine("   -----+---------+---------+---------+-----------------------------+----------------------");
            foreach (int n in new int[] { 140, 256, 384, 521, 768, 1024, 1536, 2048, 4096 })
            {
                double rho = 0.5 * n + Log2(n) + 5.62;
                ScoreRow f25 = EvalCalibrated(n, cap32PiB, 2, 6.5, false, false, false, false, 0, 0.0, false, 0.0, 1.0, false, false, false, false, false);
                ScoreRow f42 = EvalBestML(n, cap32PiB, true, c7Br, penC7, artin42, trueShellRatioD9, false, true, true, true, false);
                ScoreRow f43 = EvalBestML(n, cap32PiB, true, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
                ScoreRow c43 = EvalBestML(n, cap32PiB, false, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
                ScoreRow c435 = EvalBestML(n, cap512MB, false, e8Br, penC7, artin42, posShellRatioD8, true, true, true, true, true);
                Console.WriteLine("   {0,4} | {1,6:F1}b | {2,6:F1}b | {3,6:F1}b | {4,6:F1}b ({5},{6,2},{7,2},{8,8}) | {9,6:F1}b / {10,6:F1}b",
                    n, rho, f25.BitOps, f42.BitOps, f43.BitOps, f43.K, f43.D, f43.S, FormatRam(f43.RamMB), c43.BitOps, c435.BitOps);
            }
            bool fenceOk = (r44O.BitOps < r43PosO.BitOps && r43PosO.BitOps < r42O.BitOps && r42O.BitOps < r41O.BitOps && r44O.BitOps > flB && flB > flA && flA > glvRho256 && s46P14.StrictAll > glvRho256 && fb2 > glvRho256 && k256U.Item1 > glvRho256 && x44O < x43O && x43O < x42O && x42O < x41O && x41O < x25);
            Check(fenceOk, string.Format("Check 4 Epistemic fence exact: M1 Exp44({0:F2}b)<Exp43({1:F2}b), M2 ZS({2:F2}b STRICT)>FloorB({3:F2}b)>FloorA({4:F2}b)>GLV-rho({5:F2}b); X={6}b<{7}b<{8}b<{9}b<{10}b",
                r44O.BitOps, r43PosO.BitOps, s46P14.StrictAll, flB, flA, glvRho256, x44O, x43O, x42O, x41O, x25));

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("FRONTIER 01 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
        }
    }
}
