import Mathlib

/-! The divisor decomposition of the Delacorte grid score, suggested in the
Left to Solve research notes by @thehalvo. -/
namespace Delacorte

lemma gcd_weight {a b N : ℕ} (ha : 0 < a) (hN : a ≤ N) :
    (∑ d ∈ Finset.range (N+1), if d ∣ a ∧ d ∣ b then (d.totient : ℤ) else 0) =
      (a.gcd b : ℤ) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have heq : (Finset.range (N+1)).filter (fun d => d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_,hda,hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, hg.ne'⟩
    · rintro ⟨hd,_⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd ha hda).trans hN),hda,hd.trans (Nat.gcd_dvd_right a b)⟩
  rw [← Finset.sum_filter, heq]
  exact_mod_cast Nat.sum_totient (a.gcd b)

lemma sum_sq_diff {P : Type*} (s : Finset P) (x : P → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2) =
      2*((s.card : ℤ)*(∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i)^2) := by
  classical
  have row (i : P) : (∑ j ∈ s, (x i-x j)^2) =
      (s.card : ℤ)*(x i)^2 - 2*x i*(∑ j ∈ s, x j) + ∑ j ∈ s, (x j)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

lemma divisor_centroids {P : Type*} [Fintype P] (lab : P → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < lab i) (hle : ∀ i, lab i ≤ N) (x : P → ℤ) :
    (∑ i, ∑ j, (Nat.gcd (lab i) (lab j) : ℤ) * (x i-x j)^2) =
      ∑ d ∈ Finset.range (N+1), (d.totient : ℤ) *
        (let s := Finset.univ.filter (fun i => d ∣ lab i)
         2*((s.card : ℤ)*(∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i)^2)) := by
  classical
  let ds := Finset.range (N+1)
  let term := fun (i j : P) (d : ℕ) =>
    if d ∣ lab i ∧ d ∣ lab j then (d.totient : ℤ)*(x i-x j)^2 else 0
  have field (i j : P) : (Nat.gcd (lab i) (lab j) : ℤ)*(x i-x j)^2 =
      ∑ d ∈ ds, term i j d := by
    rw [← gcd_weight (b := lab j) (hpos i) (hle i), Finset.sum_mul]
    simp [term, ds, ite_mul]
  simp_rw [field]
  calc
    _ = ∑ d ∈ ds, ∑ i, ∑ j, term i j d := by
      simp_rw [Finset.sum_comm (t := ds)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← sum_sq_diff, Finset.mul_sum]
      simp only [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hdi : d ∣ lab i
      · simp [term, hdi, mul_ite]
      · simp [term, hdi]

def moment {P : Type*} [Fintype P] (lab : P → ℕ) (d : ℕ) (x : P → ℤ) : ℤ :=
  let s := Finset.univ.filter (fun i => d ∣ lab i)
  (s.card : ℤ)*(∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i)^2

/-- The project's natural-valued objective, with its ordered pairs and
integer division by two, equals the integer divisor-centroid expression.
This identity applies to any pair of integral coordinates. -/
theorem score_exact {P : Type*} [Fintype P] (lab : P → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < lab i) (hle : ∀ i, lab i ≤ N) (x y : P → ℤ) :
    (((∑ i, ∑ j, Nat.gcd (lab i) (lab j) *
      ((x i-x j)^2+(y i-y j)^2).toNat) / 2 : ℕ) : ℤ) =
      ∑ d ∈ Finset.range (N+1), (d.totient : ℤ)*(moment lab d x + moment lab d y) := by
  let raw := ∑ i, ∑ j, Nat.gcd (lab i) (lab j) * ((x i-x j)^2+(y i-y j)^2).toNat
  let val := ∑ d ∈ Finset.range (N+1), (d.totient : ℤ)*(moment lab d x + moment lab d y)
  have identity (z : P → ℤ) := divisor_centroids lab N hpos hle z
  have cast_raw : (raw : ℤ) = ∑ i, ∑ j, (Nat.gcd (lab i) (lab j) : ℤ) *
        ((x i-x j)^2+(y i-y j)^2) := by
    unfold raw
    push_cast
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Int.toNat_of_nonneg (by positivity)]
  have hraw : (raw : ℤ) = 2*val := by
    rw [cast_raw]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [identity x, identity y]
    unfold val moment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _; ring
  change ((raw/2 : ℕ) : ℤ) = val
  omega

/-- Twice the grid coordinate minus a common offset gives the centered
coordinates in the solver. The squared-distance numerator is multiplied
by four. -/
theorem score_centered {P : Type*} [Fintype P] (lab : P → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < lab i) (hle : ∀ i, lab i ≤ N) (x y : P → ℤ) (a b : ℤ) :
    4*((((∑ i, ∑ j, Nat.gcd (lab i) (lab j) *
      ((x i-x j)^2+(y i-y j)^2).toNat) / 2 : ℕ) : ℤ)) =
      ∑ d ∈ Finset.range (N+1), (d.totient : ℤ)*
        (moment lab d (fun p => 2*x p+a) + moment lab d (fun p => 2*y p+b)) := by
  have transform (d : ℕ) (z : P → ℤ) (c : ℤ) :
      moment lab d (fun i => 2*z i+c) = 4*moment lab d z := by
    let s := Finset.univ.filter (fun i => d ∣ lab i)
    have h₁ := sum_sq_diff s (fun i => 2*z i+c)
    have h₂ := sum_sq_diff s z
    have h (i j : P) : (2*z i+c-(2*z j+c))^2 = 4*(z i-z j)^2 := by ring
    simp_rw [h, ← Finset.mul_sum] at h₁
    rw [h₂] at h₁
    change _ = 4*((s.card : ℤ)*(∑ i ∈ s, (z i)^2) - (∑ i ∈ s,z i)^2)
    change (s.card : ℤ)*(∑ i ∈ s, (2*z i+c)^2)-(∑ i ∈ s, (2*z i+c))^2 = _
    omega
  rw [score_exact lab N hpos hle x y, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [transform, transform]
  ring

lemma singleton_moment {P : Type*} [Fintype P] (lab : P → ℕ) (d : ℕ) (z : P → ℤ)
    (h : (Finset.univ.filter (fun i => d ∣ lab i)).card ≤ 1) : moment lab d z = 0 := by
  let s := Finset.univ.filter (fun i => d ∣ lab i)
  have ident := sum_sq_diff s z
  have hz : (∑ i ∈ s, ∑ j ∈ s, (z i - z j)^2) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    have hij := Finset.card_le_one_iff.mp h hi hj
    simp [hij]
  rw [hz] at ident
  change (s.card : ℤ)*(∑ i ∈ s, (z i)^2) - (∑ i ∈ s, z i)^2 = 0
  omega

def group {P : Type*} [Fintype P] (lab : P → ℕ) (d : ℕ) :=
  Finset.univ.filter (fun i => d ∣ lab i)

/-- The contribution of all multi-label divisor classes is a linear
assignment score minus the squared centroid penalties. -/
theorem radial_decomposition {P : Type*} [Fintype P] (ds : Finset ℕ)
    (lab : P → ℕ) (x y : P → ℤ) :
    (∑ d ∈ ds, (d.totient : ℤ)*(moment lab d x + moment lab d y)) =
      (∑ i, (∑ d ∈ ds, if d ∣ lab i then (d.totient : ℤ)*(group lab d).card else 0) *
        ((x i)^2+(y i)^2)) -
      ∑ d ∈ ds, (d.totient : ℤ)*((∑ i ∈ group lab d, x i)^2+(∑ i ∈ group lab d, y i)^2) := by
  classical
  have one (d : ℕ) : (d.totient : ℤ)*(moment lab d x + moment lab d y) =
      (∑ i, if d ∣ lab i then (d.totient : ℤ)*(group lab d).card*((x i)^2+(y i)^2) else 0) -
      (d.totient : ℤ)*((∑ i ∈ group lab d, x i)^2+(∑ i ∈ group lab d, y i)^2) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib]
    unfold moment group
    ring
  simp_rw [one]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  simp only [Finset.sum_mul, ite_mul, zero_mul]

end Delacorte
#print axioms Delacorte.divisor_centroids
#print axioms Delacorte.score_exact
#print axioms Delacorte.score_centered
#print axioms Delacorte.radial_decomposition
