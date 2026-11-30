import Mathlib

/-!
# OEIS A261177: maximum Delacorte-type sum over n X n matrices filled with 1..n^2

Source: https://oeis.org/A261177
Credit: @max-otc

The claim: a(n) is the maximum, over all fillings of an n X n matrix with 1..n^2, of
(1/2) * sum of gcd(b(i,j), b(k,l)) * ((i-k)^2 + (j-l)^2). The listed values a(1..13) are
claimed to be exact maxima (conjectured beyond a(5)), and a(14..20) are claimed to satisfy the
stated lower bounds. Offset 1. The ordered sum counts each pair twice, so it is even and the
division by 2 in ℕ is exact.
-/

/-!
The boards for sides 3 through 20 come from Al Zimmermann's Delacorte Numbers
contest. Hermann Jurksch and Hugo Pfoertner supplied the reported winning
scores for sides 14 through 19. The archived side-20 grid is credited to
Mark Mammel and Jean-Charles Meyrignac. Its 51,093,689 is 1,476 below the OEIS
target of 51,095,165. For sides 3 through 13 this file proves lower bounds.
Sides 1 and 2 are evaluated exactly.

Sources:
https://web.archive.org/web/20240227065655/http://azspcs.com/Contest/DelacorteNumbers/FinalReport
https://web.archive.org/web/20150910234136/http://azspcs.com/Contest/DelacorteNumbers/FinalReport
The injective-filling lemma is by @thehalvo, Left to Solve team note 559312.
-/

namespace OMA.S_oeis_a261177

/-- The value of the sum for a filling `b` of the n X n grid. -/
def val (n : ℕ) (b : Fin n × Fin n → ℕ) : ℕ :=
  (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
    Nat.gcd (b p) (b q) *
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) ^ 2).toNat) / 2

/-- Maximum of `val` over all fillings with 1..n^2 (given by permutations of the cells). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n × Fin n))).sup
    (fun σ => val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1))

end OMA.S_oeis_a261177

namespace DelacorteCert
open OMA.S_oeis_a261177

/-- From the project team's note 559312 by @thehalvo. -/
theorem certified_lower {n : ℕ} (f : Fin n × Fin n → Fin (n*n))
    (h : Function.Injective f) : val n (fun p => (f p : ℕ)+1) ≤ a n := by
  let σ : Equiv.Perm (Fin n × Fin n) :=
    Equiv.ofBijective (finProdFinEquiv.symm ∘ f)
      ((finProdFinEquiv.symm.injective.comp h).bijective_of_finite)
  have hσ : ∀ p, finProdFinEquiv (σ p) = f p := by
    intro p
    exact finProdFinEquiv.apply_symm_apply _
  unfold a
  simpa only [hσ] using
    (Finset.le_sup (f := fun τ : Equiv.Perm (Fin n × Fin n) =>
      val n (fun p => ((finProdFinEquiv (τ p)) : ℕ) + 1)) (Finset.mem_univ σ))

private def lookup {N : ℕ} [NeZero N] (b : Array (Fin N)) (i : Fin N) : Fin N :=
  b[i.val]?.getD 0

private lemma forward_injective {N : ℕ} [NeZero N] {f g : Array (Fin N)}
    (cert : ∀ k : Fin N, lookup g (lookup f k) = k) : Function.Injective (lookup f) :=
  Function.LeftInverse.injective cert

private def board7 : Array (Fin 49) :=
  #[23, 19, 15, 38, 14, 17, 41,
    43, 34, 37, 10, 48, 26, 11,
    31, 24, 1, 28, 16, 22, 9,
    8, 2, 40, 0, 46, 6, 7,
    13, 12, 36, 42, 30, 3, 21,
    29, 45, 33, 4, 18, 25, 44,
    35, 20, 5, 32, 27, 39, 47]

private def inv7 : Array (Fin 49) :=
  #[24, 16, 22, 33, 38, 44, 26,
    27, 21, 20, 10, 13, 29, 28,
    4, 2, 18, 5, 39, 1, 43,
    34, 19, 0, 15, 40, 12, 46,
    17, 35, 32, 14, 45, 37, 8,
    42, 30, 9, 3, 47, 23, 6,
    31, 7, 41, 36, 25, 48, 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem lower_7 : 57192 ≤ a 7 := by
  let f := lookup board7 ∘ (finProdFinEquiv : Fin 7 × Fin 7 ≃ Fin 49)
  apply le_trans _ (certified_lower f (by
    exact (forward_injective (g := inv7) (by decide +kernel)).comp finProdFinEquiv.injective))
  decide +kernel

#print axioms lower_7

end DelacorteCert
