/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Space
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# Incomplete beta functions and local norms (Section 3.1)

Lemma 8, the binomial formula for the incomplete beta function, and the local norm of a polynomial
in terms of its coefficients.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {k : ℕ} {p : ℂ[X]}

/-! ### The incomplete beta function -/

/-- `β(j + 1, l + 1) = j! l! / (j + l + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (j l : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ l =
      (j.factorial * l.factorial : ℝ) / (j + l + 1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact Complex.integral_pow_mul_one_sub_pow j l

/-- The complete beta integral is positive. -/
theorem integral_pow_mul_one_sub_pow_pos (j l : ℕ) :
    0 < ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ l := by
  rw [integral_pow_mul_one_sub_pow]
  positivity

/-- `β(j + 1, k - j + 1) = 1 / ((k + 1) (k choose j))`. -/
private lemma integral_pow_mul_one_sub_pow_eq_inv {j : ℕ} (hj : j ≤ k) :
    ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (k - j) = ((k + 1) * k.choose j : ℝ)⁻¹ := by
  have h : (k.choose j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h0 : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hj).ne'
  rw [integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hj, Nat.factorial_succ, Nat.cast_mul, ← h]
  push_cast
  field_simp

/-- The incomplete beta function increases with `x`. -/
theorem incBeta_mono (j l : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    incBeta j l x ≤ incBeta j l y := by
  refine div_le_div_of_nonneg_right ?_ (integral_pow_mul_one_sub_pow_pos j l).le
  refine intervalIntegral.integral_mono_interval le_rfl hx hxy ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
  exact mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.2 (ht.2.trans hy)) _)

/-- The incomplete beta function is nonnegative. -/
theorem incBeta_nonneg (j l : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ incBeta j l x := by
  refine Eq.trans_le ?_ (incBeta_mono j l le_rfl hx hx1)
  simp [incBeta]

/-- The incomplete beta function is at most `1`. -/
theorem incBeta_le_one (j l : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : incBeta j l x ≤ 1 := by
  refine (incBeta_mono j l hx hx1 le_rfl).trans_eq ?_
  exact div_self (integral_pow_mul_one_sub_pow_pos j l).ne'

/-- The derivative of the tail of the binomial distribution is a single Bernstein polynomial. -/
private lemma derivative_sum_bernstein {j : ℕ} (hj : j ≤ k) :
    derivative (∑ l ∈ Finset.Ico (j + 1) (k + 2), bernsteinPolynomial ℝ (k + 1) l) =
      (k + 1 : ℕ) * bernsteinPolynomial ℝ k j := by
  rw [derivative_sum, ← Finset.sum_Ico_add' _ j (k + 1) 1]
  simp only [bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel]
  rw [← Finset.mul_sum]
  congr 1
  have h := Finset.sum_Ico_sub (fun i ↦ -bernsteinPolynomial ℝ k i) (Nat.le_succ_of_le hj)
  simp only [neg_sub_neg] at h
  rw [h, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self k), sub_zero]

/-- `I(j + 1, k - j + 1; x) = ∑_{l > j} (k+1 choose l) x^l (1 - x)^{k + 1 - l}`: the probability
that a binomial variable is larger than `j`. -/
theorem incBeta_eq_sum {j : ℕ} (hj : j ≤ k) (x : ℝ) :
    incBeta j (k - j) x =
      ∑ l ∈ Finset.Ico (j + 1) (k + 2), ((k + 1).choose l : ℝ) * x ^ l * (1 - x) ^ (k + 1 - l) := by
  set P := ∑ l ∈ Finset.Ico (j + 1) (k + 2), bernsteinPolynomial ℝ (k + 1) l with hP
  have hev : ∀ y : ℝ, P.eval y =
      ∑ l ∈ Finset.Ico (j + 1) (k + 2), ((k + 1).choose l : ℝ) * y ^ l * (1 - y) ^ (k + 1 - l) :=
    fun y ↦ by
      rw [hP, eval_finsetSum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [bernsteinPolynomial]
  have h0 : P.eval 0 = 0 := by
    rw [hev]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have : l ≠ 0 := by
      have := (Finset.mem_Ico.1 hl).1
      omega
    simp [this]
  have hd : ∀ t : ℝ, P.derivative.eval t =
      (k + 1) * (k.choose j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) := fun t ↦ by
    rw [hP, derivative_sum_bernstein hj]
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    push_cast
    ring
  have hftc : ∫ t in (0 : ℝ)..x, P.derivative.eval t = P.eval x - P.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ P.hasDerivAt t)
      (P.derivative.continuous.intervalIntegrable _ _)
  rw [h0, sub_zero] at hftc
  rw [← hev, ← hftc, incBeta, integral_pow_mul_one_sub_pow_eq_inv hj, div_inv_eq_mul, mul_comm]
  simp only [hd]
  rw [intervalIntegral.integral_const_mul]

/-- `I(j + 1, k - j + 1; x)` decreases with `j`. -/
theorem incBeta_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    incBeta j (k - j) x ≤ incBeta i (k - i) x := by
  rw [incBeta_eq_sum hj, incBeta_eq_sum (hij.trans hj)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
    fun l _ _ ↦ ?_
  have := sub_nonneg.2 hx1
  positivity

/-! ### Lemma 8 -/

/-- The integral over a chordal disc of a function of the squared distance to the centre. -/
private lemma setIntegral_chordalBall_comp {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t) (w : ℂ) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    ∫ z in chordalBall w R, φ (chordalDist z w ^ 2) ∂chordalMeasure =
      ∫ t in (0 : ℝ)..R ^ 2, φ t := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR hR1
  have hc : Continuous fun z : ℂ ↦ chordalDist z w :=
    continuous_chordalDist_left w
  have h01 : ∀ z, chordalDist z w ^ 2 ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨sq_nonneg _, pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _)⟩
  have hi : ∀ z, (chordalBall w R).indicator
        (fun z ↦ ENNReal.ofReal (φ (chordalDist z w ^ 2))) z =
      (Iio (R ^ 2)).indicator (fun t ↦ ENNReal.ofReal (φ t)) (chordalDist z w ^ 2) := fun z ↦ by
    have : chordalDist z w ^ 2 ∈ Iio (R ^ 2) ↔ z ∈ chordalBall w R :=
      pow_lt_pow_iff_left₀ (chordalDist_nonneg _ _) hR two_ne_zero
    by_cases hz : z ∈ chordalBall w R
    · rw [indicator_of_mem hz, indicator_of_mem (this.2 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt this.1 hz)]
  have hset : Iio (R ^ 2) ∩ Ioo (0 : ℝ) 1 = Ioo 0 (R ^ 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_le hR2⟩⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ h0 _ (h01 z))
      (hφ.comp (hc.pow 2)).aestronglyMeasurable,
    ← lintegral_indicator (measurableSet_chordalBall w R), lintegral_congr hi,
    lintegral_comp_chordalDist_sq (φ := (Iio (R ^ 2)).indicator fun t ↦ ENNReal.ofReal (φ t))
      ((by fun_prop : Measurable fun t ↦ ENNReal.ofReal (φ t)).indicator measurableSet_Iio) w,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset,
    intervalIntegral.integral_of_le (sq_nonneg R), integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae _ hφ.aestronglyMeasurable]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h0 t ⟨ht.1.le, ht.2.le.trans hR2⟩

/-- Lemma 8: `‖e_{k,j}‖²_{k, D(0, R)} = I(j + 1, k - j + 1; R²)`. -/
theorem lemma8 {j : ℕ} (hj : j ≤ k) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    localNormSq k (basisPoly k j) 0 R = incBeta j (k - j) (R ^ 2) := by
  have h : ∀ z : ℂ, density k (basisPoly k j) z = (k.choose j : ℝ) *
      ((chordalDist z 0 ^ 2) ^ j * (1 - chordalDist z 0 ^ 2) ^ (k - j)) := fun z ↦ by
    have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : chordalDist z 0 ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      simp [chordalDist_sq_eq]
    rw [h2, one_sub_div this.ne', add_sub_cancel_right, density_basisPoly, div_pow, one_div,
      inv_pow, ← div_eq_mul_inv, div_div, pow_mul_pow_sub _ hj, mul_div_assoc]
  have h1 := setIntegral_chordalBall_comp (φ := fun t ↦ t ^ j * (1 - t) ^ (k - j)) (by fun_prop)
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.2 ht.2) _)) 0 hR hR1
  rw [localNormSq, incBeta, integral_pow_mul_one_sub_pow_eq_inv hj]
  simp only [h]
  rw [integral_const_mul, h1, div_inv_eq_mul]
  ring

/-! ### Local norms -/

/-- The local norm is nonnegative. -/
theorem localNormSq_nonneg (k : ℕ) (p : ℂ[X]) (a : ℂ) (R : ℝ) : 0 ≤ localNormSq k p a R :=
  mul_nonneg (by positivity) (integral_nonneg fun z ↦ density_nonneg k p z)

/-- The local norm increases with the disc, also if the centre changes. -/
theorem localNormSq_mono_of_subset (hp : p.natDegree ≤ k) {a a' : ℂ} {R R' : ℝ}
    (h : chordalBall a R ⊆ chordalBall a' R') : localNormSq k p a R ≤ localNormSq k p a' R' :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrable_density hp).integrableOn
    (ae_of_all _ (density_nonneg k p)) (ae_of_all _ h)) (by positivity)

/-- The local norm increases with the radius. -/
theorem localNormSq_mono (hp : p.natDegree ≤ k) (a : ℂ) {R R' : ℝ} (h : R ≤ R') :
    localNormSq k p a R ≤ localNormSq k p a R' :=
  localNormSq_mono_of_subset hp fun _ hz ↦ lt_of_lt_of_le hz h

/-- The local norm is at most the norm. -/
theorem localNormSq_le (hp : p.natDegree ≤ k) (a : ℂ) (R : ℝ) :
    localNormSq k p a R ≤ polyNorm k p ^ 2 := by
  rw [polyNorm_sq_eq_integral]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_density hp)
    (ae_of_all _ fun z ↦ density_nonneg k p z)) (by positivity)

/-- Rotation invariance: distinct monomials are orthogonal in the discs of centre `0`. -/
private lemma setIntegral_monomial_eq_zero (k : ℕ) {i m : ℕ} (him : i ≠ m) (R : ℝ) :
    ∫ z in chordalBall 0 R, z ^ i * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ)
      ∂chordalMeasure = 0 := by
  set α : ℝ := Real.pi / ((i : ℝ) - m) with hα
  set c : ℂ := Complex.exp (α * Complex.I) with hc
  set g : ℂ → ℂ := (chordalBall 0 R).indicator
    fun z ↦ z ^ i * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ) with hg
  have hmp := measurePreserving_mobius 0 (α + Real.pi)
  have hrot : (fun z ↦ Complex.exp ((α + Real.pi : ℝ) * Complex.I) * mobius 0 z) =
      fun z ↦ c * z := by
    funext z
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← hc, mobius,
      map_zero, zero_mul, add_zero, div_one, zero_sub, mul_neg_one, neg_mul_neg]
  rw [hrot] at hmp
  have hc1 : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hcim : c ^ i * conj c ^ m = -1 := by
    have h1 : (i : ℂ) - m ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne him)
    rw [hc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      ← Complex.exp_pi_mul_I, hα]
    congr 1
    push_cast
    field_simp
    ring
  have hgc : ∀ z, g (c * z) = -g z := fun z ↦ by
    have hn : ‖c * z‖ = ‖z‖ := by rw [norm_mul, hc1, one_mul]
    have hmem : c * z ∈ chordalBall 0 R ↔ z ∈ chordalBall 0 R := by
      simp only [mem_chordalBall, chordalDist, sub_zero, hn]
    by_cases hz : z ∈ chordalBall 0 R
    · rw [hg, indicator_of_mem (hmem.2 hz), indicator_of_mem hz, hn, mul_pow, map_mul, mul_pow,
        mul_mul_mul_comm, hcim, neg_one_mul, neg_div]
    · rw [hg, indicator_of_notMem (mt hmem.1 hz), indicator_of_notMem hz, neg_zero]
  have hgm : AEStronglyMeasurable g chordalMeasure := by
    refine (Continuous.aestronglyMeasurable ?_).indicator (measurableSet_chordalBall 0 R)
    exact Continuous.div (by fun_prop) (by fun_prop) fun z ↦
      Complex.ofReal_ne_zero.2 (by positivity)
  have h : ∫ z, g z ∂chordalMeasure = -∫ z, g z ∂chordalMeasure := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]
    simp only [hgc, integral_neg]
  rw [← integral_indicator (measurableSet_chordalBall 0 R), ← hg]
  linear_combination (1 / 2 : ℂ) * h

/-- The integral of the density over a disc of centre `0`, term by term. -/
private lemma setIntegral_density_zero (hp : p.natDegree ≤ k) (R : ℝ) :
    ∫ z in chordalBall 0 R, density k p z ∂chordalMeasure =
      ∑ j ∈ Finset.range (k + 1), ‖p.coeff j‖ ^ 2 / (k.choose j : ℝ) *
        ∫ z in chordalBall 0 R, density k (basisPoly k j) z ∂chordalMeasure := by
  set M : ℕ → ℕ → ℂ → ℂ := fun i m z ↦ z ^ i * conj z ^ m / (((1 + ‖z‖ ^ 2) ^ k : ℝ) : ℂ)
    with hM
  have hsum : ∀ z, ((density k p z : ℝ) : ℂ) = ∑ i ∈ Finset.range (k + 1),
      ∑ m ∈ Finset.range (k + 1), p.coeff i * conj (p.coeff m) * M i m z := fun z ↦ by
    rw [density, Complex.ofReal_div, Complex.ofReal_pow ‖p.eval z‖, ← Complex.mul_conj',
      eval_eq_sum_range' (Nat.lt_succ_of_le hp), map_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hM, map_mul, map_pow]
    ring
  have hint : ∀ i ∈ Finset.range (k + 1), ∀ m ∈ Finset.range (k + 1),
      Integrable (fun z ↦ p.coeff i * conj (p.coeff m) * M i m z)
        (chordalMeasure.restrict (chordalBall 0 R)) := fun i hi m hm ↦
    ((integrable_pow_mul_conj_pow_div (Finset.mem_range_succ_iff.1 hi)
      (Finset.mem_range_succ_iff.1 hm)).const_mul _).integrableOn
  have hbasis : ∀ j z, ((density k (basisPoly k j) z : ℝ) : ℂ) = k.choose j * M j j z :=
    fun j z ↦ by
      simp only [hM]
      rw [density_basisPoly, ← mul_pow, Complex.mul_conj', mul_div_assoc]
      push_cast
      rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp only [hsum]
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ (hint i hi)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range_succ_iff.1 hj
  have hC : (k.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hj').ne'
  rw [integral_finsetSum _ (hint j hj), Finset.sum_eq_single_of_mem j hj fun m _ hm ↦ by
      rw [integral_const_mul]
      simp only [hM]
      rw [setIntegral_monomial_eq_zero k hm.symm, mul_zero],
    Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [hbasis]
  rw [integral_const_mul, integral_const_mul, Complex.mul_conj']
  push_cast
  field_simp

/-- The monomials are orthogonal in every disc of centre `0`: the local norm in terms of the
coefficients. -/
theorem localNormSq_zero_eq_sum (hp : p.natDegree ≤ k) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    localNormSq k p 0 R =
      ∑ j ∈ Finset.range (k + 1), ‖polyInner k p (basisPoly k j)‖ ^ 2 *
        incBeta j (k - j) (R ^ 2) := by
  rw [localNormSq, setIntegral_density_zero hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range_succ_iff.1 hj
  rw [← lemma8 hj' hR hR1, polyInner_basisPoly_right hp, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    localNormSq]
  ring

/-- The local norm of `p` in `D(a, R)` is the one of `T_a p` in `D(0, R)`. -/
theorem localNormSq_translate (hp : p.natDegree ≤ k) (a : ℂ) (R : ℝ) :
    localNormSq k (translate k a p) 0 R = localNormSq k p a R := by
  have hmp := measurePreserving_mobius_zero a
  set g : ℂ → ℝ := (chordalBall a R).indicator (density k p) with hg
  have hgm : AEStronglyMeasurable g chordalMeasure :=
    (continuous_density k p).aestronglyMeasurable.indicator (measurableSet_chordalBall a R)
  rw [localNormSq, localNormSq, ← integral_indicator (measurableSet_chordalBall 0 R),
    ← integral_indicator (measurableSet_chordalBall a R), ← hg]
  congr 1
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]
  refine integral_congr_ae ((ae_one_add_conj_mul_ne_zero a).mono fun z hz ↦ ?_)
  dsimp only
  have hdist : chordalDist (mobius a z) a = chordalDist z 0 := by
    have h := chordalDist_mobius (w := 0) hz (by simp)
    rwa [mobius_zero] at h
  have hmem : mobius a z ∈ chordalBall a R ↔ z ∈ chordalBall 0 R := by
    rw [mem_chordalBall, mem_chordalBall, hdist]
  by_cases h : z ∈ chordalBall 0 R
  · rw [hg, indicator_of_mem h, indicator_of_mem (hmem.2 h), density_translate hp hz]
  · rw [hg, indicator_of_notMem h, indicator_of_notMem (mt hmem.1 h)]

/-- The local norm in `D(a, R)` in terms of the coordinates in the basis `T_a e_{k,j}`. -/
theorem localNormSq_eq_sum (hp : p.natDegree ≤ k) (a : ℂ) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    localNormSq k p a R =
      ∑ j ∈ Finset.range (k + 1), ‖polyInner k p (translate k a (basisPoly k j))‖ ^ 2 *
        incBeta j (k - j) (R ^ 2) := by
  rw [← localNormSq_translate hp a, localNormSq_zero_eq_sum (natDegree_translate_le k a p) hR hR1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyInner_translate_right hp (natDegree_basisPoly_le k j)]

/-- The computation of the integral `I_k` in the proof of Theorem 3(a):
`(k + 1) ∫_{D(a, R)} |T_a 1|² / (1 + |z|²)^k dν = 1 - (1 - R²)^{k+1}`. -/
theorem localNormSq_translate_one (k : ℕ) (a : ℂ) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    localNormSq k (translate k a 1) a R = 1 - (1 - R ^ 2) ^ (k + 1) := by
  have h := setIntegral_chordalBall_comp (φ := fun t ↦ (1 - t) ^ k) (by fun_prop)
    (fun t ht ↦ pow_nonneg (sub_nonneg.2 ht.2) _) a hR hR1
  rw [localNormSq]
  simp only [density_translate_one]
  rw [h, intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ k) 1, sub_zero, integral_pow,
    one_pow]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end MultSampling
