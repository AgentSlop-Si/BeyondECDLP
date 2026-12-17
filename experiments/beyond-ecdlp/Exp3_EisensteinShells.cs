using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

namespace GlvNetFwhtShells
{
    public struct BigRat
    {
        public BigInteger Num;
        public BigInteger Den; // always > 0

        public BigRat(BigInteger num, BigInteger den)
        {
            if (den.IsZero) throw new DivideByZeroException();
            if (den.Sign < 0) { num = -num; den = -den; }
            if (num.IsZero)
            {
                Num = BigInteger.Zero;
                Den = BigInteger.One;
            }
            else
            {
                BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(num), den);
                Num = num / g;
                Den = den / g;
            }
        }

        public static BigRat Zero = new BigRat(BigInteger.Zero, BigInteger.One);
        public static BigRat One = new BigRat(BigInteger.One, BigInteger.One);

        public static BigRat FromLong(long v)
        {
            return new BigRat(new BigInteger(v), BigInteger.One);
        }

        public static BigRat operator +(BigRat a, BigRat b)
        {
            return new BigRat(a.Num * b.Den + b.Num * a.Den, a.Den * b.Den);
        }

        public static BigRat operator -(BigRat a, BigRat b)
        {
            return new BigRat(a.Num * b.Den - b.Num * a.Den, a.Den * b.Den);
        }

        public static BigRat operator *(BigRat a, BigRat b)
        {
            return new BigRat(a.Num * b.Num, a.Den * b.Den);
        }

        public static BigRat operator /(BigRat a, BigRat b)
        {
            return new BigRat(a.Num * b.Den, a.Den * b.Num);
        }

        public bool IsZero { get { return Num.IsZero; } }
        public bool IsOne { get { return Num.IsOne && Den.IsOne; } }
    }

    public class ShellFamily
    {
        public string Name;
        public bool IsEisenstein;
        public int A;
        public int B;
        public int ValenceLevelN0;
        public List<int[]> Orbits; // each orbit is array of residues in [0..B-1], Rep = Orbits[idx][0]
        public int[] ResToOrbit;
    }

    public class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static long Mod(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long PowMod(long a, long e, long m)
        {
            long res = 1;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        static long InvMod(long a, long p)
        {
            return PowMod(a, p - 2, p);
        }

        static ShellFamily BuildShellFamily(bool eisenstein, int A)
        {
            int B = eisenstein ? (A * A + A + 1) : (A * A + 1);
            int[] resToOrbit = new int[B];
            for (int i = 0; i < B; i++) resToOrbit[i] = -1;
            List<int[]> orbits = new List<int[]>();

            for (int z0 = 0; z0 < B; z0++)
            {
                if (resToOrbit[z0] >= 0) continue;
                int orbId = orbits.Count;
                List<int> members = new List<int>();
                Queue<int> q = new Queue<int>();
                resToOrbit[z0] = orbId;
                q.Enqueue(z0);
                while (q.Count > 0)
                {
                    int z = q.Dequeue();
                    members.Add(z);
                    int[] nexts = new int[] {
                        (B - z) % B,
                        (A * z) % B
                    };
                    foreach (int nz in nexts)
                    {
                        if (resToOrbit[nz] < 0)
                        {
                            resToOrbit[nz] = orbId;
                            q.Enqueue(nz);
                        }
                    }
                }
                members.Sort();
                orbits.Add(members.ToArray());
            }

            // Verify lattice Gram matrix and symmetries
            if (eisenstein)
            {
                // Basis e1 = (B, 0), e2 = (-A, 1); even form <x,y> = 2(v1 v2 + w1 w2) - v1 w2 - w1 v2
                long g11 = 2L * B * B;
                long g12 = -B * (2L * A + 1);
                long g22 = 2L * (A * A + A + 1);
                Assert(g22 == 2L * B, "Eis g22 == 2B");
                long det = g11 * g22 - g12 * g12;
                Assert(det == 3L * B * B, "Eis det == 3 B^2");

                // Test 6-fold unit symmetry on small grid
                for (int v = -4; v <= 4; v++)
                {
                    for (int w = -4; w <= 4; w++)
                    {
                        long q0 = (long)v * v - (long)v * w + (long)w * w;
                        int z0 = (int)Mod(v + (long)A * w, B);
                        // Multiply (v + w*omega) by omega -> -w + (v - w)*omega
                        int v1 = -w, w1 = v - w;
                        long q1 = (long)v1 * v1 - (long)v1 * w1 + (long)w1 * w1;
                        int z1 = (int)Mod(v1 + (long)A * w1, B);
                        Assert(q1 == q0 && z1 == (A * z0) % B, "Eisenstein omega-symmetry failed");
                    }
                }
            }
            else
            {
                long g11 = 2L * B * B;
                long g12 = -2L * A * B;
                long g22 = 2L * (A * A + 1);
                long det = g11 * g22 - g12 * g12;
                Assert(det == 4L * B * B, "Gauss det == 4 B^2");
            }

            ShellFamily sf = new ShellFamily();
            sf.Name = eisenstein ? "Eisenstein Z[w]" : "Gaussian Z[i]";
            sf.IsEisenstein = eisenstein;
            sf.A = A;
            sf.B = B;
            sf.ValenceLevelN0 = eisenstein ? (3 * B) : (4 * B);
            sf.Orbits = orbits;
            sf.ResToOrbit = resToOrbit;
            return sf;
        }

        // Compute 1D counts a_j(orbId) for j in [0..cap]
        static long[,] Compute1DOrbitCounts(ShellFamily sf, int cap)
        {
            int B = sf.B;
            int A = sf.A;
            int nOrb = sf.Orbits.Count;
            long[] raw = new long[B * (cap + 1)];

            if (sf.IsEisenstein)
            {
                // Enumerate (v, w) with v^2 - v*w + w^2 <= cap
                // Rewrite: (v - w/2)^2 + (3/4)*w^2 <= cap
                int maxW = (int)Math.Floor(Math.Sqrt((4.0 * cap) / 3.0)) + 1;
                for (int w = -maxW; w <= maxW; w++)
                {
                    double rem = cap - 0.75 * w * w;
                    if (rem < -1e-9) continue;
                    double rad = Math.Sqrt(Math.Max(0.0, rem));
                    int minV = (int)Math.Ceiling(0.5 * w - rad) - 1;
                    int maxV = (int)Math.Floor(0.5 * w + rad) + 1;
                    for (int v = minV; v <= maxV; v++)
                    {
                        int q = v * v - v * w + w * w;
                        if (q <= cap)
                        {
                            int z = (int)Mod(v + (long)A * w, B);
                            raw[z * (cap + 1) + q]++;
                        }
                    }
                }
            }
            else
            {
                // Gaussian: v^2 + w^2 <= cap
                int maxW = (int)Math.Floor(Math.Sqrt(cap)) + 1;
                for (int w = -maxW; w <= maxW; w++)
                {
                    int rem = cap - w * w;
                    if (rem < 0) continue;
                    int maxV = (int)Math.Floor(Math.Sqrt(rem));
                    for (int v = -maxV; v <= maxV; v++)
                    {
                        int q = v * v + w * w;
                        int z = (int)Mod(v + (long)A * w, B);
                        raw[z * (cap + 1) + q]++;
                    }
                }
            }

            // Assert exact orbit invariance across all members of every orbit!
            long[,] orbCounts = new long[nOrb, cap + 1];
            for (int oid = 0; oid < nOrb; oid++)
            {
                int rep = sf.Orbits[oid][0];
                for (int q = 0; q <= cap; q++)
                {
                    orbCounts[oid, q] = raw[rep * (cap + 1) + q];
                }
                for (int m = 1; m < sf.Orbits[oid].Length; m++)
                {
                    int z = sf.Orbits[oid][m];
                    for (int q = 0; q <= cap; q++)
                    {
                        Assert(raw[z * (cap + 1) + q] == orbCounts[oid, q],
                            string.Format("Orbit invariance broken at B={0}, z={1}, q={2}", B, z, q));
                    }
                }
            }
            return orbCounts;
        }

        static long[,] BuildMultiCoordOrbitCounts(long[,] orb1D, int h, int cap)
        {
            int nOrb = orb1D.GetLength(0);
            if (h == 1) return orb1D;
            if (h == 2)
            {
                // Sorted pairs (o1 <= o2)
                int rows = nOrb * (nOrb + 1) / 2;
                long[,] res = new long[rows, cap + 1];
                int r = 0;
                for (int o1 = 0; o1 < nOrb; o1++)
                {
                    for (int o2 = o1; o2 < nOrb; o2++)
                    {
                        for (int q1 = 0; q1 <= cap; q1++)
                        {
                            long c1 = orb1D[o1, q1];
                            if (c1 == 0) continue;
                            for (int q2 = 0; q1 + q2 <= cap; q2++)
                            {
                                long c2 = orb1D[o2, q2];
                                if (c2 != 0) res[r, q1 + q2] += c1 * c2;
                            }
                        }
                        r++;
                    }
                }
                return res;
            }
            if (h == 3)
            {
                // Sorted triples (o1 <= o2 <= o3); compute 2D first then convolve with o3
                int rows2 = nOrb * (nOrb + 1) / 2;
                long[,] conv2 = BuildMultiCoordOrbitCounts(orb1D, 2, cap);
                int[,] pairIdx = new int[nOrb, nOrb];
                int idx2 = 0;
                for (int a = 0; a < nOrb; a++)
                    for (int b = a; b < nOrb; b++)
                        pairIdx[a, b] = idx2++;

                int rows = nOrb * (nOrb + 1) * (nOrb + 2) / 6;
                long[,] res = new long[rows, cap + 1];
                int r = 0;
                for (int o1 = 0; o1 < nOrb; o1++)
                {
                    for (int o2 = o1; o2 < nOrb; o2++)
                    {
                        int pRow = pairIdx[o1, o2];
                        for (int o3 = o2; o3 < nOrb; o3++)
                        {
                            for (int q12 = 0; q12 <= cap; q12++)
                            {
                                long c12 = conv2[pRow, q12];
                                if (c12 == 0) continue;
                                for (int q3 = 0; q12 + q3 <= cap; q3++)
                                {
                                    long c3 = orb1D[o3, q3];
                                    if (c3 != 0) res[r, q12 + q3] += c12 * c3;
                                }
                            }
                            r++;
                        }
                    }
                }
                return res;
            }
            throw new NotSupportedException("h > 3");
        }

        class IncrementalBasisModP
        {
            public readonly long P;
            public readonly int Rows;
            private readonly List<int> _pivotRows = new List<int>();
            private readonly List<int> _pivotCols = new List<int>();
            private readonly List<long[]> _basisCols = new List<long[]>();

            public IncrementalBasisModP(int rows, long p)
            {
                Rows = rows;
                P = p;
            }

            public int[] PivotRows { get { return _pivotRows.ToArray(); } }
            public int[] PivotCols { get { return _pivotCols.ToArray(); } }

            public bool AddColumn(int colIdx, long[] rawCol)
            {
                long[] col = new long[Rows];
                for (int i = 0; i < Rows; i++) col[i] = Mod(rawCol[i], P);

                for (int k = 0; k < _basisCols.Count; k++)
                {
                    int pr = _pivotRows[k];
                    long factor = col[pr];
                    if (factor == 0) continue;
                    long[] b = _basisCols[k];
                    for (int i = 0; i < Rows; i++)
                    {
                        col[i] = (col[i] - factor * b[i]) % P;
                        if (col[i] < 0) col[i] += P;
                    }
                }

                int newPiv = -1;
                for (int i = 0; i < Rows; i++)
                {
                    if (col[i] != 0) { newPiv = i; break; }
                }
                if (newPiv < 0) return false;

                long inv = InvMod(col[newPiv], P);
                for (int i = 0; i < Rows; i++) col[i] = (col[i] * inv) % P;
                _pivotRows.Add(newPiv);
                _pivotCols.Add(colIdx);
                _basisCols.Add(col);
                return true;
            }

            public bool IsInSpan(long[] rawTarget)
            {
                long[] v = new long[Rows];
                for (int i = 0; i < Rows; i++) v[i] = Mod(rawTarget[i], P);

                for (int k = 0; k < _basisCols.Count; k++)
                {
                    int pr = _pivotRows[k];
                    long factor = v[pr];
                    if (factor == 0) continue;
                    long[] b = _basisCols[k];
                    for (int i = 0; i < Rows; i++)
                    {
                        v[i] = (v[i] - factor * b[i]) % P;
                        if (v[i] < 0) v[i] += P;
                    }
                }
                for (int i = 0; i < Rows; i++) if (v[i] != 0) return false;
                return true;
            }
        }

        // Exact Q solver on square invertible submatrix (pivotRows x pivotCols)
        static BigRat[] SolveExactRational(long[,] counts, int[] pivotRows, int[] pivotCols, int totalRows, out bool verifiedAllRows)
        {
            int n = pivotCols.Length;
            BigRat[,] M = new BigRat[n, n + 1];
            for (int r = 0; r < n; r++)
            {
                int rowIdx = pivotRows[r];
                for (int c = 0; c < n; c++)
                {
                    M[r, c] = BigRat.FromLong(counts[rowIdx, pivotCols[c]]);
                }
                M[r, n] = BigRat.One;
            }

            for (int i = 0; i < n; i++)
            {
                int piv = -1;
                for (int r = i; r < n; r++)
                {
                    if (!M[r, i].IsZero) { piv = r; break; }
                }
                if (piv < 0)
                {
                    verifiedAllRows = false;
                    return null;
                }
                if (piv != i)
                {
                    for (int c = 0; c <= n; c++)
                    {
                        BigRat tmp = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = tmp;
                    }
                }
                BigRat inv = BigRat.One / M[i, i];
                for (int c = i; c <= n; c++) M[i, c] = M[i, c] * inv;
                for (int r = 0; r < n; r++)
                {
                    if (r == i || M[r, i].IsZero) continue;
                    BigRat f = M[r, i];
                    for (int c = i; c <= n; c++) M[r, c] = M[r, c] - f * M[i, c];
                }
            }

            BigRat[] sol = new BigRat[n];
            for (int i = 0; i < n; i++) sol[i] = M[i, n];

            // Verify across ALL totalRows orbit equations in exact Q!
            verifiedAllRows = true;
            for (int row = 0; row < totalRows; row++)
            {
                BigRat acc = BigRat.Zero;
                for (int c = 0; c < n; c++)
                {
                    long a = counts[row, pivotCols[c]];
                    if (a != 0) acc = acc + BigRat.FromLong(a) * sol[c];
                }
                if (!acc.IsOne)
                {
                    verifiedAllRows = false;
                    break;
                }
            }
            return sol;
        }

        static BigInteger Lcm(BigInteger a, BigInteger b)
        {
            if (a.IsZero || b.IsZero) return BigInteger.Zero;
            return (a / BigInteger.GreatestCommonDivisor(a, b)) * b;
        }

        static void AnalyzeCase(ShellFamily sf, int h)
        {
            int valenceBound = (int)Math.Floor((double)h * sf.ValenceLevelN0 * sf.ValenceLevelN0 / 12.0);
            long[,] orb1D = Compute1DOrbitCounts(sf, valenceBound);
            long[,] counts = BuildMultiCoordOrbitCounts(orb1D, h, valenceBound);
            int rows = counts.GetLength(0);

            long[] ones = new long[rows];
            for (int i = 0; i < rows; i++) ones[i] = 1;

            IncrementalBasisModP b1 = new IncrementalBasisModP(rows, 1000000007L);
            IncrementalBasisModP b2 = new IncrementalBasisModP(rows, 1000000009L);

            int hMin = -1;
            BigRat[] exactWeights = null;
            int[] usedCols = null;

            long[] colBuf = new long[rows];
            for (int j = 0; j <= valenceBound; j++)
            {
                bool anyNonZero = false;
                for (int r = 0; r < rows; r++)
                {
                    colBuf[r] = counts[r, j];
                    if (colBuf[r] != 0) anyNonZero = true;
                }
                if (!anyNonZero) continue;

                b1.AddColumn(j, colBuf);
                b2.AddColumn(j, colBuf);

                if (b1.IsInSpan(ones) && b2.IsInSpan(ones))
                {
                    // Solve exact Q system on pivot submatrix and verify ALL orbit rows
                    bool okQ;
                    int[] pivCols = b1.PivotCols;
                    int[] pivRows = b1.PivotRows;
                    // For safety, verify b1.PivotCols.Length == b2.PivotCols.Length; if not, keep going
                    if (b1.PivotCols.Length == b2.PivotCols.Length)
                    {
                        BigRat[] sol = SolveExactRational(counts, pivRows, pivCols, rows, out okQ);
                        if (okQ)
                        {
                            hMin = j;
                            exactWeights = sol;
                            usedCols = pivCols;
                            break;
                        }
                    }
                }
            }

            Assert(hMin >= 0 && exactWeights != null, string.Format("Failed to solve {0} B={1} h={2} within valenceBound={3}", sf.Name, sf.B, h, valenceBound));

            // Compute exact common denominator D_w and nonzero count
            BigInteger denom = BigInteger.One;
            int nonZero = 0;
            foreach (BigRat w in exactWeights)
            {
                if (!w.IsZero)
                {
                    nonZero++;
                    denom = Lcm(denom, w.Den);
                }
            }
            double log2Dw = denom.IsOne ? 0.0 : BigInteger.Log(denom, 2.0);
            int Lval = 8 * h * (valenceBound + 1);
            int Lmin = 8 * h * (hMin + 1);

            // Brute-force check ALL B^h raw residues when B^h <= 2500
            long rawLimit = 1;
            for (int t = 0; t < h; t++) rawLimit *= sf.B;
            if (rawLimit <= 2500)
            {
                if (h == 1)
                {
                    for (int z = 0; z < sf.B; z++)
                    {
                        int oid = sf.ResToOrbit[z];
                        BigRat acc = BigRat.Zero;
                        for (int c = 0; c < usedCols.Length; c++)
                            acc = acc + BigRat.FromLong(counts[oid, usedCols[c]]) * exactWeights[c];
                        Assert(acc.IsOne, "Raw h=1 residue check failed");
                    }
                }
                else if (h == 2)
                {
                    int nOrb = sf.Orbits.Count;
                    int[,] pairIdx = new int[nOrb, nOrb];
                    int idx2 = 0;
                    for (int a = 0; a < nOrb; a++)
                        for (int b = a; b < nOrb; b++)
                            pairIdx[a, b] = idx2++;
                    for (int z1 = 0; z1 < sf.B; z1++)
                    {
                        for (int z2 = 0; z2 < sf.B; z2++)
                        {
                            int o1 = sf.ResToOrbit[z1];
                            int o2 = sf.ResToOrbit[z2];
                            int r = o1 <= o2 ? pairIdx[o1, o2] : pairIdx[o2, o1];
                            BigRat acc = BigRat.Zero;
                            for (int c = 0; c < usedCols.Length; c++)
                                acc = acc + BigRat.FromLong(counts[r, usedCols[c]]) * exactWeights[c];
                            Assert(acc.IsOne, "Raw h=2 residue check failed");
                        }
                    }
                }
            }

            Console.WriteLine(" {0,-15} | {1,3} | {2,1} | {3,5} | {4,7} | {5,6} | {6,7:F3} | {7,8:F4} | {8,4} | {9,7:F1} | {10,6:F2}x",
                sf.Name, sf.B, h, rows, valenceBound, hMin, (double)hMin / (h * sf.B), (double)hMin / (h * (double)sf.B * sf.B),
                nonZero, log2Dw, (double)Lval / Lmin);
        }

        public static void Main()
        {
            Console.WriteLine("===========================================================================");
            Console.WriteLine("EXPERIMENT 3: MINIMAL SHELL RADIUS H_min(B, h) — EISENSTEIN Z[w] vs GAUSSIAN Z[i]");
            Console.WriteLine("===========================================================================");

            // Baseline reference check_lift.py / check_shells: B=5 Gauss h=2 -> valence H=66; test what H_min is!
            Console.WriteLine(" Ring            |   B | h | Orbits| H_val   |  H_min | H/(h*B) | H/(hB^2) | nnz  | log2(D) | L' cut ");
            Console.WriteLine("-----------------+-----+---+-------+---------+--------+---------+----------+------+---------+--------");

            // h = 1 comparison across full sweep
            int[] gaussAs1 = new int[] { 2, 4, 6, 8, 10 }; // B = 5, 17, 37, 65, 101
            int[] eisAs1 = new int[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 }; // B = 3, 7, 13, 21, 31, 43, 57, 73, 91, 111

            Console.WriteLine("--- h = 1 (Single Coordinate Shells) ---");
            foreach (int A in gaussAs1) AnalyzeCase(BuildShellFamily(false, A), 1);
            foreach (int A in eisAs1) AnalyzeCase(BuildShellFamily(true, A), 1);

            Console.WriteLine("--- h = 2 (Joint 2-Coordinate Shells) ---");
            foreach (int A in new int[] { 2, 4, 6 }) AnalyzeCase(BuildShellFamily(false, A), 2);
            foreach (int A in new int[] { 1, 2, 3, 4, 5, 6 }) AnalyzeCase(BuildShellFamily(true, A), 2);

            Console.WriteLine("--- h = 3 (Joint 3-Coordinate Shells) ---");
            foreach (int A in new int[] { 2, 4 }) AnalyzeCase(BuildShellFamily(false, A), 3);
            foreach (int A in new int[] { 1, 2, 3, 4 }) AnalyzeCase(BuildShellFamily(true, A), 3);

            Console.WriteLine("\nEXPERIMENT 3 ALL EXACT RATIONAL VERIFICATIONS PASSED!");
        }
    }
}
