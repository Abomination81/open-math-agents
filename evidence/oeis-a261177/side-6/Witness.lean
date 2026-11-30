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

private def board6 : Array (Fin 36) :=
  #[17, 27, 32, 9, 15, 23,
    34, 3, 12, 1, 33, 14,
    26, 24, 0, 18, 6, 5,
    7, 2, 30, 28, 10, 8,
    11, 16, 22, 4, 25, 19,
    29, 31, 21, 20, 13, 35]

private def inv6 : Array (Fin 36) :=
  #[14, 9, 19, 7, 27, 17,
    16, 18, 23, 3, 22, 24,
    8, 34, 11, 4, 25, 0,
    15, 29, 33, 32, 26, 5,
    13, 28, 12, 1, 21, 30,
    20, 31, 2, 10, 6, 35]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem lower_6 : 21350 ≤ a 6 := by
  let f := lookup board6 ∘ (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36)
  apply le_trans _ (certified_lower f (by
    exact (forward_injective (g := inv6) (by decide +kernel)).comp finProdFinEquiv.injective))
  decide +kernel

#print axioms lower_6

end DelacorteCert
