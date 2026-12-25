/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Defs

/-!
# The space `𝒫_k` and its isometries (Section 1)

The inner product by coefficients, the orthonormal basis `e_{k,j}`, the reproducing kernel, the
rotations `φ_a` and the isometries `T_a`; Lemma 10; the coordinates in the basis `T_a e_{k,j}` and
the zeros at `a`.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {k : ℕ} {p q : ℂ[X]} {a : ℂ}

/-! ### Inner product and norm

The proofs of the first lemmas come from `ConcStab/Basic.lean` of the formalization of
"Stability of the concentration inequality on polynomials" (MR4895872), by the same author. -/

/-- A monomial `zⁿ z̄ᵐ` with `n, m ≤ k` over the weight `(1 + |z|²)^k` is integrable. -/
theorem integrable_pow_mul_conj_pow_div {n m : ℕ} (hn : n ≤ k) (hm : m ≤ k) :
    Integrable (fun z : ℂ ↦ z ^ n * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ))
      chordalMeasure := by
  refine Integrable.of_bound (Continuous.div (by fun_prop) (by fun_prop) fun z ↦
    Complex.ofReal_ne_zero.2 (by positivity)).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  have h1 : ∀ i ≤ k, ‖z‖ ^ i ≤ √(1 + ‖z‖ ^ 2) ^ k := fun i hk ↦ by
    have h2 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : 1 ≤ √(1 + ‖z‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖])
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 i).trans (pow_le_pow_right₀ h3 hk)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_pow,
    norm_pow, Complex.norm_conj, div_le_one (by positivity)]
  refine (mul_le_mul (h1 n hn) (h1 m hm) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

/-- The integrals of the monomials `zⁿ z̄ᵐ` over the weight, normalized. -/
private lemma integral_monomial {n m : ℕ} (hn : n ≤ k) :
    (k + 1) * ∫ z : ℂ, z ^ n * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) ∂chordalMeasure =
      if n = m then (k.choose n : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    have h1 : ∀ z : ℂ, z ^ n * conj z ^ n / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) =
        ((‖z‖ ^ (2 * n) / (1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) := fun z ↦ by
      rw [← mul_pow, Complex.mul_conj']
      push_cast
      rw [pow_mul]
    have h2 : (k.choose n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    have h3 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    simp only [h1]
    rw [integral_complex_ofReal, integral_norm_pow_div_one_add_pow hn]
    push_cast
    field_simp
  · have h1 := integral_pow_mul_conj_pow_of_ne k h
    simp only [← Complex.ofReal_pow] at h1
    rw [h1, mul_zero]

/-- The inner product of `𝒫_k` in terms of the coefficients. -/
theorem polyInner_eq_sum (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    polyInner k p q =
      ∑ j ∈ Finset.range (k + 1), p.coeff j * conj (q.coeff j) / (k.choose j : ℂ) := by
  have h : ∀ z : ℂ, p.eval z * conj (q.eval z) / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1), p.coeff n * conj (q.coeff m) *
        (z ^ n * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ)) := fun z ↦ by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), eval_eq_sum_range' (Nat.lt_succ_of_le hq),
      map_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow]
    ring
  have hi : ∀ n ∈ Finset.range (k + 1), ∀ m ∈ Finset.range (k + 1),
      Integrable (fun z : ℂ ↦ p.coeff n * conj (q.coeff m) *
        (z ^ n * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ))) chordalMeasure := fun n hn m hm ↦
    (integrable_pow_mul_conj_pow_div (Finset.mem_range_succ_iff.1 hn)
      (Finset.mem_range_succ_iff.1 hm)).const_mul _
  rw [polyInner]
  simp only [h]
  rw [integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ (hi n hn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (hi n hn), Finset.mul_sum]
  have h2 : ∀ m, (k + 1) * ∫ z : ℂ, p.coeff n * conj (q.coeff m) *
      (z ^ n * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ)) ∂chordalMeasure =
      if n = m then p.coeff n * conj (q.coeff m) / (k.choose n : ℂ) else 0 := fun m ↦ by
    rw [integral_const_mul, mul_left_comm, integral_monomial (Finset.mem_range_succ_iff.1 hn),
      mul_ite, mul_zero, div_eq_mul_inv]
  simp only [h2]
  rw [Finset.sum_ite_eq, ite_eq_left hn]

/-- The inner product is hermitian. -/
theorem conj_polyInner (k : ℕ) (p q : ℂ[X]) : conj (polyInner k p q) = polyInner k q p := by
  rw [polyInner, polyInner, map_mul, ← integral_conj]
  congr 1
  · simp
  · congr 1
    funext z
    rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm]

/-- The inner product is homogeneous in the first variable. -/
theorem polyInner_C_mul_left (k : ℕ) (c : ℂ) (p q : ℂ[X]) :
    polyInner k (C c * p) q = c * polyInner k p q := by
  rw [polyInner, polyInner, mul_left_comm c, ← integral_const_mul c]
  congr 2
  funext z
  rw [eval_mul, eval_C, mul_assoc, mul_div_assoc]

/-- The inner product is conjugate homogeneous in the second variable. -/
theorem polyInner_C_mul_right (k : ℕ) (c : ℂ) (p q : ℂ[X]) :
    polyInner k p (C c * q) = conj c * polyInner k p q := by
  rw [← conj_polyInner k (C c * q), polyInner_C_mul_left, map_mul, conj_polyInner]

/-- The density is nonnegative. -/
theorem density_nonneg (k : ℕ) (p : ℂ[X]) (z : ℂ) : 0 ≤ density k p z := by
  unfold density
  positivity

/-- `‖p‖² = (k + 1) ∫ |p|² / (1 + |z|²)^k dν`. -/
theorem polyNorm_sq_eq_integral (k : ℕ) (p : ℂ[X]) :
    polyNorm k p ^ 2 = (k + 1) * ∫ z, density k p z ∂chordalMeasure :=
  Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg (density_nonneg k p)))

/-- `⟨p, p⟩ = ‖p‖²`. -/
theorem polyInner_self (k : ℕ) (p : ℂ[X]) :
    polyInner k p p = ((polyNorm k p ^ 2 : ℝ) : ℂ) := by
  rw [polyNorm_sq_eq_integral, polyInner, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  congr 2
  funext z
  rw [Complex.mul_conj', density]
  push_cast
  rfl

/-- The norm is nonnegative. -/
theorem polyNorm_nonneg (k : ℕ) (p : ℂ[X]) : 0 ≤ polyNorm k p := Real.sqrt_nonneg _

/-- The norm of `𝒫_k` in terms of the coefficients: `‖p‖² = ∑ |a_j|² / (k choose j)`. -/
theorem polyNorm_sq_eq_sum (hp : p.natDegree ≤ k) :
    polyNorm k p ^ 2 = ∑ j ∈ Finset.range (k + 1), ‖p.coeff j‖ ^ 2 / (k.choose j : ℝ) := by
  apply Complex.ofReal_injective
  rw [← polyInner_self, polyInner_eq_sum hp hp, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- The inner product is additive in the first variable. -/
theorem polyInner_add_left {r : ℂ[X]} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (hr : r.natDegree ≤ k) : polyInner k (p + q) r = polyInner k p r + polyInner k q r := by
  rw [polyInner_eq_sum ((natDegree_add_le _ _).trans (max_le hp hq)) hr, polyInner_eq_sum hp hr,
    polyInner_eq_sum hq hr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_add, add_mul, add_div]

/-- The inner product of a difference. -/
theorem polyInner_sub_left {r : ℂ[X]} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (hr : r.natDegree ≤ k) : polyInner k (p - q) r = polyInner k p r - polyInner k q r := by
  rw [polyInner_eq_sum ((natDegree_sub_le _ _).trans (max_le hp hq)) hr, polyInner_eq_sum hp hr,
    polyInner_eq_sum hq hr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_sub, sub_mul, sub_div]

/-- The norm vanishes only at `0`. -/
theorem polyNorm_eq_zero_iff (hp : p.natDegree ≤ k) : polyNorm k p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, polyNorm, density]⟩
  have h0 := polyNorm_sq_eq_sum hp
  rw [h, zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
    fun n _ ↦ by positivity] at h0
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ k
  · have h1 := h0 n (Finset.mem_range_succ_iff.2 hn)
    have h2 : (k.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    simpa [h2] using h1
  · exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.1 hn))

/-- The triangle inequality in `𝒫_k`. -/
theorem polyNorm_add_le (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    polyNorm k (p + q) ≤ polyNorm k p + polyNorm k q := by
  set v : ℂ[X] → EuclideanSpace ℂ (Fin (k + 1)) := fun r ↦
    WithLp.toLp 2 fun j ↦ r.coeff j / ((√(k.choose j) : ℝ) : ℂ) with hv
  have h : ∀ r : ℂ[X], r.natDegree ≤ k → polyNorm k r = ‖v r‖ := fun r hr ↦ by
    refine (pow_left_inj₀ (polyNorm_nonneg k r) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, polyNorm_sq_eq_sum hr, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 : v (p + q) = v p + v q := by
    ext j
    simp [hv, add_div]
  rw [h _ ((natDegree_add_le _ _).trans (max_le hp hq)), h p hp, h q hq, h1]
  exact norm_add_le _ _

/-- The constant `1` has norm `1`. -/
theorem polyNorm_one (k : ℕ) : polyNorm k 1 = 1 := by
  have h : polyNorm k 1 ^ 2 = 1 := by
    rw [polyNorm_sq_eq_sum (natDegree_one.trans_le (Nat.zero_le k)), Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [coeff_one, hj]
    · simp
  exact (pow_eq_one_iff_of_nonneg (polyNorm_nonneg k 1) two_ne_zero).1 h

/-- The density is continuous. -/
theorem continuous_density (k : ℕ) (p : ℂ[X]) : Continuous (density k p) := by
  unfold density
  exact Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity

/-- Lemma 10: `|p(z)|² / (1 + |z|²)^k ≤ ‖p‖_{k,2}²`. -/
theorem density_le (hp : p.natDegree ≤ k) (z : ℂ) : density k p z ≤ polyNorm k p ^ 2 := by
  rw [polyNorm_sq_eq_integral]
  exact norm_eval_sq_div_le hp z

/-- The density of an element of `𝒫_k` is integrable. -/
theorem integrable_density (hp : p.natDegree ≤ k) :
    Integrable (density k p) chordalMeasure := by
  refine Integrable.of_bound (continuous_density k p).aestronglyMeasurable (polyNorm k p ^ 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (density_nonneg k p z)]
  exact density_le hp z

/-- The basis polynomials belong to `𝒫_k`. -/
theorem natDegree_basisPoly_le (k j : ℕ) : (basisPoly k j).natDegree ≤ k := by
  rcases le_or_gt j k with h | h
  · exact (natDegree_C_mul_X_pow_le _ _).trans h
  · simp [basisPoly, Nat.choose_eq_zero_of_lt h]

/-- The density of `e_{k,j}`. -/
theorem density_basisPoly (k j : ℕ) (z : ℂ) :
    density k (basisPoly k j) z = k.choose j * (‖z‖ ^ 2) ^ j / (1 + ‖z‖ ^ 2) ^ k := by
  rw [density, basisPoly, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), pow_right_comm]

/-- `(k choose j)^{1/2}` squared, in `ℂ`. -/
private lemma ofReal_sqrt_choose_mul_self (k j : ℕ) :
    ((√(k.choose j) : ℝ) : ℂ) * ((√(k.choose j) : ℝ) : ℂ) = k.choose j := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- `(k choose j)^{1/2} ≠ 0` for `j ≤ k`. -/
private lemma ofReal_sqrt_choose_ne_zero {j : ℕ} (hj : j ≤ k) :
    ((√(k.choose j) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos hj))).ne'

/-- The coordinates in the basis `e_{k,j}`: `⟨p, e_{k,j}⟩ = a_j / (k choose j)^{1/2}`. For `j > k`
both sides are `0`. -/
theorem polyInner_basisPoly_right (hp : p.natDegree ≤ k) (j : ℕ) :
    polyInner k p (basisPoly k j) = p.coeff j / ((√(k.choose j) : ℝ) : ℂ) := by
  rw [polyInner_eq_sum hp (natDegree_basisPoly_le k j)]
  rcases le_or_gt j k with h | h
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range_succ_iff.2 h) fun i _ hi ↦ by
      simp [basisPoly, hi]]
    rw [basisPoly, coeff_C_mul_X_pow, ite_eq_left rfl, Complex.conj_ofReal,
      ← ofReal_sqrt_choose_mul_self, mul_div_mul_right _ _ (ofReal_sqrt_choose_ne_zero h)]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), zero_div]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [basisPoly, Nat.choose_eq_zero_of_lt h]

/-- (3): the polynomials `e_{k,j}`, `j ≤ k`, are orthonormal (and `e_{k,i} = 0` for `i > k`). -/
theorem polyInner_basisPoly (i : ℕ) {j : ℕ} (hj : j ≤ k) :
    polyInner k (basisPoly k i) (basisPoly k j) = if i = j then 1 else 0 := by
  rw [polyInner_basisPoly_right (natDegree_basisPoly_le k i), basisPoly, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rw [h2, div_self (ofReal_sqrt_choose_ne_zero hj)]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [zero_div]

/-- The reproducing property `⟨p, K_w⟩ = p(w)`. -/
theorem polyInner_reprKernel (hp : p.natDegree ≤ k) (w : ℂ) :
    polyInner k p (reprKernel k w) = p.eval w := by
  rw [polyInner, ← integral_reproducing_polynomial hp w]
  congr 2
  funext z
  simp [reprKernel]

/-- The reproducing kernel in the basis `e_{k,j}`. -/
theorem eval_reprKernel_eq_sum (k : ℕ) (w z : ℂ) :
    (reprKernel k w).eval z =
      ∑ j ∈ Finset.range (k + 1), conj ((basisPoly k j).eval w) * (basisPoly k j).eval z := by
  rw [reprKernel, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [basisPoly, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, Complex.conj_ofReal,
    one_pow, mul_one]
  rw [← ofReal_sqrt_choose_mul_self]
  ring

/-- The norm of `𝒫_k` is homogeneous. -/
theorem polyNorm_C_mul (k : ℕ) (c : ℂ) (p : ℂ[X]) :
    polyNorm k (C c * p) = ‖c‖ * polyNorm k p := by
  have h : density k (C c * p) = fun z ↦ ‖c‖ ^ 2 * density k p z := funext fun z ↦ by
    simp only [density, eval_mul, eval_C, norm_mul, mul_pow, mul_div_assoc]
  rw [polyNorm, polyNorm, h, integral_const_mul, mul_left_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The triangle inequality for finite sums. -/
theorem polyNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i, (f i).natDegree ≤ k) : polyNorm k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyNorm k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [(polyNorm_eq_zero_iff (k := k) (p := 0) (by simp)).2 rfl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (polyNorm_add_le (hf i) (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ hf j)).trans ?_
    gcongr

/-! ### The rotations `φ_a` -/

/-- The chordal distance is continuous in the first variable. -/
theorem continuous_chordalDist_left (a : ℂ) : Continuous fun z ↦ chordalDist z a :=
  continuous_chordalDist.comp (continuous_id.prodMk continuous_const)

/-- `φ_a(0) = a`. -/
theorem mobius_zero (a : ℂ) : mobius a 0 = a := by simp [mobius]

/-- `φ_a(a) = 0`. -/
theorem mobius_self (a : ℂ) : mobius a a = 0 := by simp [mobius]

/-- (5): `1 + |φ_a(z)|² = (1 + |a|²)(1 + |z|²) / |1 + ā z|²`. -/
theorem one_add_norm_mobius_sq {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    1 + ‖mobius a z‖ ^ 2 = (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have h : ‖1 + conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : ‖1 + conj a * z‖ ^ 2 + ‖a - z‖ ^ 2 = (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.mul_conj', map_sub, map_add, map_mul, map_one, Complex.conj_conj]
    ring
  rw [mobius, norm_div, div_pow, ← h1, add_div, div_self (pow_ne_zero 2 h)]

/-- (9): `d(z, a)² = |φ_a(z)|² / (1 + |φ_a(z)|²)`. -/
theorem chordalDist_sq_eq_mobius {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    chordalDist z a ^ 2 = ‖mobius a z‖ ^ 2 / (1 + ‖mobius a z‖ ^ 2) := by
  have h : ‖1 + conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [one_add_norm_mobius_sq hz, mobius, norm_div, div_pow, chordalDist_sq_eq,
    div_div_div_cancel_right₀ (pow_ne_zero 2 h), norm_sub_rev, mul_comm (1 + ‖a‖ ^ 2)]

/-- `1 + ā a ≠ 0`. -/
private lemma one_add_conj_mul_self_ne_zero (a : ℂ) : (1 : ℂ) + conj a * a ≠ 0 := by
  rw [Complex.conj_mul']
  exact_mod_cast (by positivity : (1 : ℝ) + ‖a‖ ^ 2 ≠ 0)

/-- `1 + ā φ_a(z) = (1 + |a|²) / (1 + ā z)`. -/
private lemma one_add_conj_mul_mobius {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    1 + conj a * mobius a z = (1 + conj a * a) / (1 + conj a * z) := by
  rw [mobius, eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
  ring

/-- `φ_a` is an involution. -/
theorem mobius_mobius {z : ℂ} (hz : 1 + conj a * z ≠ 0) : mobius a (mobius a z) = z := by
  have h := one_add_conj_mul_self_ne_zero a
  have h1 : a - mobius a z = z * (1 + conj a * a) / (1 + conj a * z) := by
    rw [mobius, eq_div_iff hz, sub_mul, div_mul_cancel₀ _ hz]
    ring
  rw [mobius, h1, one_add_conj_mul_mobius hz, div_div_div_cancel_right₀ hz,
    mul_div_cancel_right₀ _ h]

/-- `φ_a(z)` is not the pole of `φ_a`. -/
theorem one_add_conj_mul_mobius_ne_zero {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    1 + conj a * mobius a z ≠ 0 := by
  rw [one_add_conj_mul_mobius hz]
  exact div_ne_zero (one_add_conj_mul_self_ne_zero a) hz

/-- `1 + ā z = 0` means that `z` and `a` are antipodal. -/
theorem one_add_conj_mul_ne_zero_of_chordalDist_lt_one {z : ℂ} (h : chordalDist z a < 1) :
    1 + conj a * z ≠ 0 := by
  intro h0
  have h1 := norm_chordalCoh_sq z a
  rw [chordalCoh, mul_comm z, h0, zero_div, norm_zero, zero_pow two_ne_zero] at h1
  nlinarith [chordalDist_nonneg z a]

/-- The pole of `φ_a`, in the notation of the library (`chordalRotation_exchange`). -/
private lemma pole_ne_zero_iff {z : ℂ} :
    -conj (-Complex.I * a / (√(1 + ‖a‖ ^ 2) : ℝ)) * z +
      conj (Complex.I / (√(1 + ‖a‖ ^ 2) : ℝ)) ≠ 0 ↔ 1 + conj a * z ≠ 0 := by
  have h : ((√(1 + ‖a‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : -conj (-Complex.I * a / (√(1 + ‖a‖ ^ 2) : ℝ)) * z +
      conj (Complex.I / (√(1 + ‖a‖ ^ 2) : ℝ)) =
      -Complex.I / (√(1 + ‖a‖ ^ 2) : ℝ) * (1 + conj a * z) := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h1]
  exact mul_ne_zero_iff_left (div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h)

/-- The rotations preserve the chordal distance. -/
theorem chordalDist_mobius {z w : ℂ} (hz : 1 + conj a * z ≠ 0) (hw : 1 + conj a * w ≠ 0) :
    chordalDist (mobius a z) (mobius a w) = chordalDist z w := by
  simp only [mobius, ← chordalRotation_exchange]
  exact chordalDist_chordalRotation (norm_sq_add_norm_sq_exchange a) (pole_ne_zero_iff.2 hz)
    (pole_ne_zero_iff.2 hw)

/-- The rotation `φ_a` preserves the measure `ν`: the case `θ = 0` of `measurePreserving_mobius`. -/
theorem measurePreserving_mobius_zero (a : ℂ) :
    MeasurePreserving (mobius a) chordalMeasure chordalMeasure := by
  have h := measurePreserving_chordalRotation (norm_sq_add_norm_sq_exchange a)
  rwa [show chordalRotation _ _ = mobius a from funext (chordalRotation_exchange a)] at h

/-- Almost all the points are not the pole of `φ_a`. -/
theorem ae_one_add_conj_mul_ne_zero (a : ℂ) :
    ∀ᵐ z ∂chordalMeasure, 1 + conj a * z ≠ 0 :=
  (ae_ne_pole_chordalRotation (norm_sq_add_norm_sq_exchange a)).mono fun _ ↦ pole_ne_zero_iff.1

/-- The rotations `e^{iθ} φ_a` preserve the measure `ν`. -/
theorem measurePreserving_mobius (a : ℂ) (θ : ℝ) :
    MeasurePreserving (fun z ↦ Complex.exp (θ * Complex.I) * mobius a z) chordalMeasure
      chordalMeasure := by
  have h : ‖Complex.exp ((θ / 2 : ℝ) * Complex.I)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
    simp
  have h1 : chordalRotation (Complex.exp ((θ / 2 : ℝ) * Complex.I)) 0 =
      fun z ↦ Complex.exp (θ * Complex.I) * z := by
    funext z
    rw [chordalRotation, map_zero, neg_zero, zero_mul, zero_add, add_zero, ← Complex.exp_conj,
      mul_div_right_comm, ← Complex.exp_sub]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h2 := measurePreserving_chordalRotation h
  rw [h1] at h2
  exact h2.comp (measurePreserving_mobius_zero a)

/-! ### The isometries `T_a` -/

/-- `T_a` maps `𝒫_k` into `𝒫_k`. -/
theorem natDegree_translate_le (k : ℕ) (a : ℂ) (p : ℂ[X]) : (translate k a p).natDegree ≤ k := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
  have h1 : (C a - X : ℂ[X]).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (C a) (X : ℂ[X])
  have h2 : (1 + C (conj a) * X : ℂ[X]).natDegree ≤ 1 := by
    rw [add_comm, ← C_1]
    exact natDegree_linear_le
  have h3 := natDegree_pow_le_of_le j h1
  have h4 := natDegree_pow_le_of_le (k - j) h2
  have h5 := natDegree_C_mul_le (p.coeff j) ((C a - X) ^ j)
  have h6 := Finset.mem_range_succ_iff.1 hj
  refine natDegree_mul_le.trans ?_
  omega

/-- The formula of the paper for `T_a p`, off the pole of `φ_a`. -/
theorem eval_translate (hp : p.natDegree ≤ k) {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    (translate k a p).eval z =
      (1 + conj a * z) ^ k / ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) * p.eval (mobius a z) := by
  have h : ∀ j ∈ Finset.range (k + 1), p.coeff j * (a - z) ^ j * (1 + conj a * z) ^ (k - j) =
      (1 + conj a * z) ^ k * (p.coeff j * mobius a z ^ j) := fun j hj ↦ by
    rw [mobius, div_pow, ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hj)]
    generalize 1 + conj a * z = w at hz
    field_simp
  rw [translate, eval_mul, eval_C, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X, eval_one]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

/-- The density of `T_a p` is the density of `p` composed with `φ_a`. -/
theorem density_translate (hp : p.natDegree ≤ k) {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    density k (translate k a p) z = density k p (mobius a z) := by
  have h : ‖1 + conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : 0 < 1 + ‖a‖ ^ 2 := by positivity
  rw [density, density, eval_translate hp hz, one_add_norm_mobius_sq hz, norm_mul, norm_div,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    ← pow_mul (√(1 + ‖a‖ ^ 2)), mul_comm k 2, pow_mul (√(1 + ‖a‖ ^ 2)), Real.sq_sqrt h1.le,
    div_pow, mul_pow]
  generalize ‖1 + conj a * z‖ = w at h
  field_simp
  ring

/-- `T_a` is linear: multiples. -/
theorem translate_C_mul (k : ℕ) (a c : ℂ) (p : ℂ[X]) :
    translate k a (C c * p) = C c * translate k a p := by
  simp only [translate, coeff_C_mul, C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Two polynomials with the same values off the pole of `φ_a` are equal. -/
private lemma eq_of_forall_eval_eq (h : ∀ z, 1 + conj a * z ≠ 0 → p.eval z = q.eval z) :
    p = q := by
  refine eq_of_infinite_eval_eq p q (Infinite.mono (s := {-(conj a)⁻¹}ᶜ) (fun z hz ↦ ?_)
    (finite_singleton _).infinite_compl)
  refine h z fun h0 ↦ hz ?_
  have ha : conj a ≠ 0 := fun ha ↦ by simp [ha] at h0
  rw [mem_singleton_iff, eq_neg_iff_add_eq_zero, ← mul_right_inj' ha, mul_add, mul_inv_cancel₀ ha,
    mul_zero, add_comm, h0]

/-- `T_a` is an involution of `𝒫_k`. -/
theorem translate_translate (hp : p.natDegree ≤ k) :
    translate k a (translate k a p) = p := by
  refine eq_of_forall_eval_eq (a := a) fun z hz ↦ ?_
  have h := one_add_conj_mul_self_ne_zero a
  have h1 : ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) * ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) =
      (1 + conj a * a) ^ k := by
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by positivity), Complex.conj_mul']
    push_cast
    rfl
  rw [eval_translate (natDegree_translate_le k a p) hz,
    eval_translate hp (one_add_conj_mul_mobius_ne_zero hz), mobius_mobius hz, ← mul_assoc,
    div_mul_div_comm, h1, ← mul_pow, one_add_conj_mul_mobius hz, mul_div_cancel₀ _ hz,
    div_self (pow_ne_zero k h), one_mul]

/-- `T_a` is unitary. -/
theorem polyInner_translate (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    polyInner k (translate k a p) (translate k a q) = polyInner k p q := by
  have hmp := measurePreserving_mobius_zero a
  have hc : Continuous fun z ↦ p.eval z * conj (q.eval z) / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z ↦
      Complex.ofReal_ne_zero.2 (by positivity)
  rw [polyInner, polyInner]
  congr 1
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable, hmp.map_eq]
  refine integral_congr_ae ((ae_one_add_conj_mul_ne_zero a).mono fun z hz ↦ ?_)
  have h : ‖1 + conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  have h3 : ∀ u v : ℂ, (1 + conj a * z) ^ k / ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) * u *
      conj ((1 + conj a * z) ^ k / ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) * v) =
      (((‖1 + conj a * z‖ ^ 2 / (1 + ‖a‖ ^ 2)) ^ k : ℝ) : ℂ) * (u * conj v) := fun u v ↦ by
    have h4 : (((‖1 + conj a * z‖ ^ 2 / (1 + ‖a‖ ^ 2)) ^ k : ℝ) : ℂ) =
        (1 + conj a * z) ^ k * conj ((1 + conj a * z) ^ k) /
          (((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ) * ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt h1.le, Complex.mul_conj', norm_pow]
      push_cast
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
    rw [h4, map_mul, map_div₀, Complex.conj_ofReal]
    ring
  simp only [eval_translate hp hz, eval_translate hq hz, h3]
  rw [mul_div_right_comm, mul_comm (_ / _), ← Complex.ofReal_div, one_add_norm_mobius_sq hz,
    div_eq_mul_inv (_ * conj _), ← Complex.ofReal_inv, ← div_pow, ← inv_pow]
  congr 4
  field_simp

/-- `T_a` is an isometry of `𝒫_k`. -/
theorem polyNorm_translate (hp : p.natDegree ≤ k) :
    polyNorm k (translate k a p) = polyNorm k p := by
  have h := polyInner_translate (a := a) hp hp
  rw [polyInner_self, polyInner_self, Complex.ofReal_inj] at h
  exact (pow_left_inj₀ (polyNorm_nonneg _ _) (polyNorm_nonneg _ _) two_ne_zero).1 h

/-- `T_a` is self-adjoint. -/
theorem polyInner_translate_right (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    polyInner k p (translate k a q) = polyInner k (translate k a p) q := by
  rw [← polyInner_translate (a := a) (natDegree_translate_le k a p) hq, translate_translate hp]

/-- `T_a 1` is the normalized reproducing kernel at `a`. -/
theorem translate_one (k : ℕ) (a : ℂ) :
    translate k a 1 = C ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ)⁻¹ * reprKernel k a := by
  rw [translate, Finset.sum_eq_single 0]
  · simp [reprKernel]
  · intro j _ hj
    simp [coeff_one, hj]
  · simp

/-- `|T_a 1|² / (1 + |z|²)^k = (1 - d(z, a)²)^k`. -/
theorem density_translate_one (k : ℕ) (a z : ℂ) :
    density k (translate k a 1) z = (1 - chordalDist z a ^ 2) ^ k := by
  have h : (reprKernel k a).eval z = (1 + z * conj a) ^ k := by simp [reprKernel, mul_comm z]
  rw [← norm_chordalCoh_sq, density, translate_one, eval_mul, eval_C, h, chordalCoh, norm_mul,
    norm_div, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), norm_pow, div_pow, mul_pow (√_),
    Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), mul_pow, inv_pow, ← pow_mul (√_), mul_comm k 2, pow_mul (√_),
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul, div_pow, mul_pow]
  field_simp

/-! ### Lemma 10 -/

/-- Lemma 10, as in the paper: `‖p‖_{k,∞} ≤ ‖p‖_{k,2}`. -/
theorem lemma10 (hp : p.natDegree ≤ k) :
    ⨆ z : ℂ, ‖p.eval z‖ / √(1 + ‖z‖ ^ 2) ^ k ≤ polyNorm k p := by
  refine ciSup_le fun z ↦ ?_
  have h1 : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
  refine (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  refine Eq.trans_le ?_ (density_le hp z)
  rw [density, div_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt h1]

/-! ### Coordinates in the basis `T_a e_{k,j}` -/

/-- There is `q ∈ 𝒫_k` with given coordinates `v` in the basis `T_a e_{k,j}`, and
`‖q‖² = ∑ |v_j|²`. -/
theorem exists_coords (k : ℕ) (a : ℂ) (v : ℕ → ℂ) : ∃ q : ℂ[X], q.natDegree ≤ k ∧
    (∀ j ≤ k, polyInner k q (translate k a (basisPoly k j)) = v j) ∧
      polyNorm k q ^ 2 = ∑ j ∈ Finset.range (k + 1), ‖v j‖ ^ 2 := by
  set r : ℂ[X] := ∑ j ∈ Finset.range (k + 1), C (v j) * basisPoly k j with hr
  have hc : ∀ j ≤ k, r.coeff j = v j * ((√(k.choose j) : ℝ) : ℂ) := fun j hj ↦ by
    rw [hr, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range_succ_iff.2 hj)
      fun i _ hi ↦ by simp [basisPoly, hi.symm]]
    simp [basisPoly]
  have hd : r.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_basisPoly_le k j)
  have h0 : ∀ j ≤ k, 0 < √(k.choose j : ℝ) := fun j hj ↦
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos hj))
  refine ⟨translate k a r, natDegree_translate_le k a r, fun j hj ↦ ?_, ?_⟩
  · rw [polyInner_translate hd (natDegree_basisPoly_le k j), polyInner_basisPoly_right hd, hc j hj,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (h0 j hj).ne')]
  · rw [polyNorm_translate hd, polyNorm_sq_eq_sum hd]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range_succ_iff.1 hj
    rw [hc j hj', norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 j hj').le, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (Nat.choose_pos hj').ne')]

/-- The coordinates of `p` in the basis `T_a e_{k,j}` are the ones of `T_a p` in the basis
`e_{k,j}`. -/
private lemma localCoeffSq_eq_sum (hp : p.natDegree ≤ k) (a : ℂ) (m : ℕ) :
    localCoeffSq k p a m =
      ∑ j ∈ Finset.range m, ‖(translate k a p).coeff j‖ ^ 2 / (k.choose j : ℝ) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyInner_translate_right hp (natDegree_basisPoly_le k j),
    polyInner_basisPoly_right (natDegree_translate_le k a p), norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Parseval's identity in the basis `T_a e_{k,j}`. -/
theorem localCoeffSq_eq_polyNorm_sq (hp : p.natDegree ≤ k) (a : ℂ) {m : ℕ} (hm : k < m) :
    localCoeffSq k p a m = polyNorm k p ^ 2 := by
  rw [localCoeffSq_eq_sum hp, ← polyNorm_translate (a := a) hp,
    polyNorm_sq_eq_sum (natDegree_translate_le k a p)]
  refine (Finset.sum_subset (Finset.range_mono hm) fun j _ hj ↦ ?_).symm
  rw [Nat.choose_eq_zero_of_lt (not_le.1 fun h ↦ hj (Finset.mem_range_succ_iff.2 h)),
    Nat.cast_zero, div_zero]

/-- The sum of the squares of the first coordinates is at most the square of the norm. -/
theorem localCoeffSq_le (hp : p.natDegree ≤ k) (a : ℂ) (m : ℕ) :
    localCoeffSq k p a m ≤ polyNorm k p ^ 2 := by
  rw [← localCoeffSq_eq_polyNorm_sq hp a (Nat.lt_succ_of_le (le_max_right m k))]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono ((le_max_left m k).trans (Nat.le_succ _))) fun _ _ _ ↦ by positivity

/-! ### Vanishing at a point -/

/-- A polynomial with zeros of order `m_a` at the points `a ∈ s` has degree at least `∑ m_a`. -/
theorem sum_le_natDegree_of_dvd {s : Finset ℂ} {m : ℂ → ℕ} (hp : p ≠ 0)
    (h : ∀ a ∈ s, (X - C a) ^ m a ∣ p) : ∑ a ∈ s, m a ≤ p.natDegree := by
  have hprod : ∏ a ∈ s, (X - C a) ^ m a ∣ p := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ (pairwise_coprime_X_sub_C (s := id) Function.injective_id hab).pow) h
  have h1 := natDegree_le_of_dvd hprod hp
  rwa [natDegree_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _,
    Finset.sum_congr rfl fun a _ ↦ by rw [natDegree_pow, natDegree_X_sub_C, mul_one]] at h1

/-- `T_a` transports a zero of order `m` at `b` to `φ_a(b)`. -/
private lemma pow_dvd_translate {b : ℂ} {m : ℕ} (hp : p.natDegree ≤ k)
    (h : (X - C b) ^ m ∣ p) (hb : 1 + conj a * b ≠ 0) :
    (X - C (mobius a b)) ^ m ∣ translate k a p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [translate]
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := fun h0 ↦ hp0 (by rw [hr, h0, mul_zero])
  have hd : p.natDegree = m + r.natDegree := by
    rw [hr, natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero b)) hr0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hmk : m ≤ k := by omega
  refine ⟨C ((-(1 + conj a * b) / ((√(1 + ‖a‖ ^ 2) : ℝ) : ℂ)) ^ m) * translate (k - m) a r,
    eq_of_forall_eval_eq (a := a) fun z hz ↦ ?_⟩
  have h1 : mobius a z - b = -(1 + conj a * b) * (z - mobius a b) / (1 + conj a * z) := by
    rw [eq_div_iff hz, sub_mul, neg_mul, mul_sub, mobius, mobius, div_mul_cancel₀ _ hz,
      mul_div_cancel₀ _ hb]
    ring
  rw [eval_translate hp hz, hr, eval_mul, eval_mul, eval_mul, eval_C,
    eval_translate (by omega : r.natDegree ≤ k - m) hz, eval_pow, eval_pow, eval_sub, eval_sub,
    eval_X, eval_X, eval_C, eval_C, h1, Complex.ofReal_pow, Complex.ofReal_pow,
    ← pow_sub_mul_pow (1 + conj a * z) hmk, ← pow_sub_mul_pow _ hmk]
  generalize 1 + conj a * z = w at hz
  rw [div_pow, div_pow, mul_pow]
  field_simp

/-- The first `m` numbers `⟨p, T_a e_{k,j}⟩` are `0` if and only if `(z - a)^m` divides `p`. -/
theorem forall_polyInner_translate_eq_zero_iff (hp : p.natDegree ≤ k) (a : ℂ)
    (m : ℕ) :
    (∀ j < m, polyInner k p (translate k a (basisPoly k j)) = 0) ↔
      (Polynomial.X - C a) ^ m ∣ p := by
  have h0 : (∀ j < m, polyInner k p (translate k a (basisPoly k j)) = 0) ↔
      X ^ m ∣ translate k a p := by
    rw [X_pow_dvd_iff]
    refine forall₂_congr fun j _ ↦ ?_
    rw [polyInner_translate_right hp (natDegree_basisPoly_le k j),
      polyInner_basisPoly_right (natDegree_translate_le k a p), div_eq_zero_iff,
      or_iff_left_iff_imp]
    intro h
    refine coeff_eq_zero_of_natDegree_lt ((natDegree_translate_le k a p).trans_lt ?_)
    by_contra! hj
    exact (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos hj))).ne' (Complex.ofReal_eq_zero.1 h)
  rw [h0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := pow_dvd_translate (a := a) (b := 0) (natDegree_translate_le k a p)
      (by rwa [C_0, sub_zero]) (by simp)
    rwa [translate_translate hp, mobius_zero] at h1
  · have h1 := pow_dvd_translate (a := a) (b := a) hp h
      (one_add_conj_mul_self_ne_zero a)
    rwa [mobius_self, C_0, sub_zero] at h1

end MultSampling
