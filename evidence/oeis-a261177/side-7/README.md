# The maximum 7×7 Delacorte number is 57,192

The winning grid from Al Zimmermann’s 2015 contest scores **57,192**. The exhaustive certificate excludes every grid scoring 57,193 or more. Lean checks the attaining grid. VeriPB independently checks the cutting-planes proofs for the upper bound. The mathematical correspondence between grids and integer models is given below. The upper bound has yet to be formalized in Lean. [OEIS A261177](https://oeis.org/A261177) · [Archived contest final report](https://web.archive.org/web/20240227065655/http://azspcs.com/Contest/DelacorteNumbers/FinalReport)

```
24 20 16 39 15 18 42
44 35 38 11 49 27 12
32 25  2 29 17 23 10
 9  3 41  1 47  7  8
14 13 37 43 31  4 22
30 46 34  5 19 26 45
36 21  6 33 28 40 48
```

## Replay

The replay needs Python 3.9 or later, a C++17 compiler, the `zstd` command and VeriPB 3.0.2. It checks complete coverage of the branch tree, recomputes every group maximum and retained layout, verifies the winning grid, regenerates each integer model, checks its SHA-256 and proof SHA-256, and runs VeriPB. It reuses one temporary proof file between branches.

```sh
python3 -B replay.py --veripb /path/to/veripb
```

For a second independent check of the 31 group bounds, 8,659 arrangements and 181 case prefixes, run `python3 -B independent_audit.py` with NumPy installed. The complete replay and audit outputs are included.

The solver was RoundingSat 2 at commit `d4edbf7908a9bb951fd181940919e0f3ac7ab1ee`. The proof checker was VeriPB 3.0.2 at `fec3e4c9f58e551642c2d9fa26ed915837064be7`. Only the checker is needed for replay. [RoundingSat](https://gitlab.com/MIAOresearch/software/roundingsat) · [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB)

For the Lean lower bound, use the project’s Lean 4.33.1 environment at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and run `lake env lean /absolute/path/to/Witness.lean`. The generic certificate lemma is credited to @thehalvo in the source.

## Score identity

For each label $i$ from 1 to 49, let $p_i=(x_i,y_i)$ be its location relative to the center. Each coordinate runs from −3 to 3. The score is the sum over unordered pairs of $\gcd(i,j)\lVert p_i-p_j\rVert^2$.

Let $D_d$ contain the multiples of $d$ from 1 through 49, put $k_d=|D_d|$, $S_d=\sum_{i\in D_d}p_i$ and $w_i=\sum_{d\mid i,\ d\le24}\varphi(d)k_d$. The sum of squared pairwise distances among $k$ vectors equals $k\sum_i\lVert p_i\rVert^2-\lVert\sum_i p_i\rVert^2$. Apply this identity to each $D_d$ and use $\sum_{d\mid\gcd(i,j)}\varphi(d)=\gcd(i,j)$. Classes with $d>24$ have at most one member, so their contribution vanishes. Thus

$$
\mathrm{score}=\sum_i w_i\lVert p_i\rVert^2-\sum_{d=1}^{24}\varphi(d)\lVert S_d\rVert^2.
$$

The $d=1$ moment vanishes because the full grid is centered. The adjacent `Centroids.lean` verifies the gcd-to-centroid identity in Lean, including the project’s double sum, division by two and the doubled-coordinate version. The informal identity is credited to @thehalvo. The remaining group enumeration and Boolean encoding are covered by the argument and checks here.

## A 70-point gap

Assign each cell a price according to its squared radius.

| Squared radius | 0 | 1 | 2 | 4 | 5 | 8 | 9 | 10 | 13 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Price | 0 | 49 | 98 | 266 | 357 | 680 | 801 | 926 | 1397 | 2358 |

Use these ten groups and put each remaining label in its own singleton group.

```
(14,28,21,42) (16,32,24,48) (11,33,22,44) (13,26,39) (15,30,45)
(17,34) (18,36) (19,38) (20,40) (23,46)
```

For each group, take its radial contribution, subtract its cell prices, then subtract every moment for $d\ge2$ whose entire class lies in that group. Let $A_g$ be its maximum over injective placements, and let the loss of a placement be $A_g$ minus its contribution. The losses are nonnegative integers. The groups partition the labels, so every internal divisor class is charged once. `source/generate_layouts.cpp` computes every maximum by exhaustive enumeration without a symmetry restriction.

The sum of the maxima and all 49 cell prices is exactly 57,262. For every board,

$$
57\,262-\mathrm{score}=\sum_g\mathrm{loss}_g+\sum_{d\ \mathrm{uncharged}}\varphi(d)\lVert S_d\rVert^2.
$$

The winning board has group loss 34 and remaining moment loss 36. A better board could spend at most 69. The table retains all group placements within that budget.

## Covering all boards

The square’s eight rigid symmetries preserve the score. They can move label 48 into the wedge $0\le x\le y$. Every retained arrangement for its group then places it at the lower right corner. Reflection about the diagonal through this corner remains available. Independently, labels $i,j$ may exchange when $\gcd(i,k)=\gcd(j,k)$ for every third label $k$. Their own mutual edge retains its gcd. Sort each such class by cell index. Label 48 has no interchangeable partner. Among orientations with these labels sorted, take the lexicographically smallest cell tuple for $(16,32,24,48)$. Labels 16 and 32 are interchangeable and occur first in the tuple. Sorting them after transposition can only decrease the raw reflected tuple. The chosen tuple therefore satisfies the comparison in the generator. The other interchangeable classes have no member in this tuple.

There are 39 primary choices. Thirty-three are excluded there. The other six are subdivided by the locations of $(18,36)$. One secondary branch also requires the locations of $(20,40)$. The covering tree has 33 primary, 123 secondary and 25 tertiary leaves.

Fixed cells are unavailable to the remaining groups. Subtracting the minimum possible losses of other groups leaves an upper budget for any particular group. At deeper levels the generator merges choices and charges the exact moments for divisors 8, 9, 10 or 12, including all fixed multiples. Repeated cells and choices above the available budget are discarded. If a necessary group has no admissible choice, or if the group minima already exceed the budget, that branch closes by finite arithmetic. This happens at 100 leaves. The generator emits a standard contradictory Boolean instance for those leaves. The other 81 leaves each have a separate cutting-planes exclusion proof.

A Boolean variable chooses one layout per group. Cell variables agree with those choices and give each cell exactly one occupant. The seven labels $1,29,31,37,41,43,47$ have weight 49 and no nontrivial divisor class. One occupancy variable per available cell represents them because the other 42 labels leave exactly seven cells. For each remaining divisor, the model chooses integer moment coordinates within the available budget, ties them to the actual coordinate sums, and includes their squared costs. Every board scoring at least 57,193 would yield a satisfying assignment in its leaf. The replay excludes all leaves.

`manifest.json` identifies the branch, the exact version of the model generator, the ordered model’s hash and its proof hash. Identical traces are stored once. The manifest contains 181 leaves and 82 distinct traces.

Abomination81’s Codex workers produced the upper-bound certificate. The grid and lower-bound value come from the contest. This result establishes the 7×7 term of the OEIS sequence.

