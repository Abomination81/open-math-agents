# The maximum 6×6 Delacorte number is 21,350

A 6×6 grid containing each integer from 1 through 36 once attains 21,350. A cutting-planes certificate rules out every grid scoring at least 21,351 in the integer model below. VeriPB 3.0.2 independently verified the certificate. Lean verified the attaining grid directly against the Left to Solve definition. The correspondence between grid fillings and the certified integer model is proved below in mathematical prose. The upper bound has yet to be formalized in Lean.

The score is the sum over unordered pairs of labels of their gcd times their squared Euclidean distance. The 2015 contest supplied the attaining grid. OEIS lists the value and describes terms beyond side 5 as conjectural. This certificate addresses side 6. The other sides in the full Left to Solve statement require separate results. [Contest definition](https://azspcs.com/Contest/DelacorteNumbers) · [Archived contest final report](https://web.archive.org/web/20240227065655/http://azspcs.com/Contest/DelacorteNumbers/FinalReport) · [OEIS A261177](https://oeis.org/A261177)

## Replay

The first three commands check the package hashes, recalculate the original score, regenerate both Boolean instances in memory, and evaluate the explicit feasible assignment. VeriPB then checks the exclusion proof. Its final line should read `s VERIFIED UNSATISFIABLE`.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B check_witness.py
gzip -dc score-21351.pbp.gz > score-21351.pbp
veripb score-21351.opb score-21351.pbp
```

The uncompressed proof has SHA-256 `41486ab68f378d5c0159ccf7216010c56ad357281d673c0638a5e469dfdf9395`. The verified upper-threshold model has SHA-256 `1bc84361f9ed230007c90e3d2289ed267e2e972cfadbe49cc079ebd05984808a`. RoundingSat generated the supplied proof after 13,693 conflicts. The generator uses the Python standard library.

```sh
python3 make_model.py 6 21351 regenerated.opb
cmp regenerated.opb score-21351.opb
roundingsat --proof-log=regenerated.pbp regenerated.opb
veripb regenerated.opb regenerated.pbp
```

The solver was built without SoPlex at commit `d4edbf7908a9bb951fd181940919e0f3ac7ab1ee`. The checker was built at `fec3e4c9f58e551642c2d9fa26ed915837064be7`. The folder `independent/` contains a separate OR-Tools CP-SAT 9.15.6755 formulation, serialized models, and solver receipts for both thresholds. It represents squares by linear supporting inequalities. The certified OPB model represents each possible integer coordinate sum explicitly. [RoundingSat](https://gitlab.com/MIAOresearch/software/roundingsat/-/tree/d4edbf7908a9bb951fd181940919e0f3ac7ab1ee) · [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB/-/tree/fec3e4c9f58e551642c2d9fa26ed915837064be7)

A third check uses only a C++17 compiler and integer arithmetic. Its branch-and-bound search exhausted 128,902,838 nodes at threshold 21,351 and found an attaining grid at threshold 21,350 after 19,607,356 nodes. It bounds the remaining cost at each node by solving a linear assignment problem on the unfilled cells and discarding options whose reduced costs exceed the available deficit. The search recomputes the original gcd score at every feasible leaf.

```sh
c++ -O3 -std=c++17 independent/exact_search.cpp -o exact-search
./exact-search 6 21351
```

## From the grid to the model

Write $r_a=(2i-5,2j-5)$ for the position of label $a$ in row $i$ and column $j$, numbered from 0 through 5. Squared distances in these coordinates equal four times the original squared distances. For each $d\le18$, let $D_d$ be the labels divisible by $d$, let $k_d=|D_d|$, and put $S_d=\sum_{a\in D_d}r_a$. Let $w_a=\sum_{d\mid a,\,d\le18}\varphi(d)k_d$.

The identities $\gcd(a,b)=\sum_{d\mid a,\,d\mid b}\varphi(d)$ and $\sum_{a<b}\|r_a-r_b\|^2=k\sum_a\|r_a\|^2-\|\sum_a r_a\|^2$ for any family of $k$ vectors give

$$4\,\mathrm{score}=\sum_a w_a\|r_a\|^2-\sum_{d=1}^{18}\varphi(d)\|S_d\|^2.$$

Divisors larger than 18 have at most one multiple and contribute zero. For $d=1$ the centered grid has $S_1=0$. Each coordinate of $S_d$ has parity $e_d=k_d\bmod 2$, so its square is at least $e_d$.

Let $R_p$ be the squared radius of cell $p$. By sorting weights and radii in the same order, the rearrangement inequality gives the maximum radial sum $M=85,812$. The total unavoidable coordinate penalty $P=2\sum_d\varphi(d)e_d$ equals 60. For target $T=21,351$, the available excess is $B=M-P-4T=348$.

To make the radial deficit a sum of nonnegative terms, the generator assigns numbers $\beta_R$ to the distinct radii. The smallest has value zero. At a boundary in the sorted radius list, it increments $\beta$ by the radius gap times the last weight before that boundary in the sorted weight list. It sets $\alpha_a=\max_R(w_aR-\beta_R)$. This gives $g_{ap}=\alpha_a+\beta_{R_p}-w_aR_p\ge0$. For the actual 36 labels the generator checks the integer equality $\sum_a\alpha_a+\sum_p\beta_{R_p}=85,812$. Hence every permutation has $\sum_a g_{a,p(a)}=M-\sum_aw_aR_{p(a)}$.

The model chooses one Boolean placement per label and one label per cell. For each $d=2,\ldots,18$ and each coordinate it chooses one integer $v$ of parity $e_d$, imposing a linear equality between $v$ and the sum of the chosen coordinates over all multiples of $d$. Its final inequality is

$$\sum_a g_{a,p(a)}+\sum_{d=2}^{18}\sum_{j=1}^2\varphi(d)(S_{d,j}^2-e_d)\le B.$$

Every term is nonnegative. The generator may therefore omit placements with $g_{ap}>B$ and omit moment values with $v^2>\lfloor B/\varphi(d)\rfloor+e_d$. For every board these quantities give exactly $M-P-4\,\mathrm{score}$. Any board meeting the target satisfies the displayed inequality.

## Symmetry and the attaining grid

The eight symmetries of the square preserve all pair distances, so one may send label 36 to the sector $0\le x\le y$. The equal-gcd-profile classes with more than one label are $\{1,19,23,29,31\}$, $\{5,25\}$, $\{9,27\}$, and $\{16,32\}$. For two labels in a class, their gcds with each third label agree. Swapping their cells preserves all contributions, including the pair between them. Relabel within each class in increasing order of cell index. None of these classes contains 36. These operations realize all the model’s symmetry constraints simultaneously for any feasible board.

The file `grid.txt` contains the contest grid. The independent witness script evaluates all 630 unordered pairs, applies the permitted symmetries, and checks the resulting Boolean assignment against all 154 constraints of the 21,350 instance. `true-variables.txt` lists its true variable indices. The next integer threshold is impossible by the supplied proof, giving the claimed exact maximum.

The companion `Witness.lean` verifies that this grid scores at least 21,350 under the project's ordered sum divided by two. It uses the injective-filling lemma contributed in Left to Solve team note 559312 by @thehalvo. @thehalvo also posted an earlier formal 6×6 lower bound and the two-coordinate totient formula on the A261177 research desk. That formula motivated the upper-bound model. Computational certificate and formal grid verification by Abomination81 with Codex, gpt-6.2-astra.
