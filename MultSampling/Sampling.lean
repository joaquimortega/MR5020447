/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Local

/-!
# Sampling arrays (Section 4)

Proposition 13 and Theorems 4 and 6.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {X : MultArray}

/-! ### Finite overlap -/

/-- The disc `openDisc k m c a` is the chordal disc of radius `(√m + c) / √k`. -/
theorem openDisc_eq_chordalBall {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (c : ℝ) (a : ℂ) :
    openDisc k m c a = chordalBall a ((√m + c) / √k) := by
  have hk' : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  ext z
  simp only [openDisc, chordalBall, mem_ofPred_eq]
  rw [lt_div_iff₀' hk']

/-- Finite overlap: `∑_a ∫_{D_a} f ≤ S ∫ f` for `f ≥ 0`, with the critical discs `D_a`. -/
private theorem sum_setIntegral_le {S : ℕ} (hS : HasOverlapLE X S) {k : ℕ} (hk : 1 ≤ k)
    {f : ℂ → ℝ} (hf : Integrable f chordalMeasure) (h0 : ∀ z, 0 ≤ f z) :
    ∑ a ∈ X.pts k, ∫ z in chordalBall a (√(X.mult k a) / √k), f z ∂chordalMeasure ≤
      S * ∫ z, f z ∂chordalMeasure := by
  classical
  have hi : ∀ a ∈ X.pts k, Integrable
      ((chordalBall a (√(X.mult k a) / √k)).indicator f) chordalMeasure :=
    fun a _ ↦ hf.indicator (measurableSet_chordalBall _ _)
  simp only [← integral_indicator (measurableSet_chordalBall _ _)]
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hf.const_mul _) fun z ↦ ?_
  have hov : overlap X k z ≤ S := hS k hk z
  have : ∑ a ∈ X.pts k, (chordalBall a (√(X.mult k a) / √k)).indicator f z =
      overlap X k z * f z := by
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, overlap]
    simp only [openDisc_eq_chordalBall hk, add_zero]
  dsimp only
  rw [this]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hov) (h0 z)

/-- Condition (7) in the form used in the proofs. -/
theorem HasSmallMult.exists_forall_le (hX : HasSmallMult X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ a ∈ X.pts k, (X.mult k a : ℝ) ≤ δ * k := by
  obtain ⟨k₀, h⟩ := exists_forall_le_mul (ms := fun k ↦ (X.pts k).sup (X.mult k)) hX hδ
  refine ⟨max k₀ 1, le_max_right _ _, fun k hk a ha ↦ ?_⟩
  exact h k (le_trans (le_max_left _ _) hk) _ (Finset.le_sup ha)

/-- The remark after the definition of finite overlap: `∑ m_a / k ≤ S_X`. -/
theorem HasOverlapLE.sum_mult_div_le {S : ℕ} (hS : HasOverlapLE X S) {k : ℕ} (hk : 1 ≤ k)
    (hm : ∀ a ∈ X.pts k, X.mult k a ≤ k) : ∑ a ∈ X.pts k, (X.mult k a : ℝ) / k ≤ S := by
  have h := sum_setIntegral_le hS hk (f := fun _ ↦ 1) (integrable_const _)
    (fun _ ↦ zero_le_one)
  simp only [integral_const, measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul,
    mul_one] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha ↦ ?_)) h
  have h1 : √(X.mult k a) / √k ≤ 1 :=
    div_le_one_of_le₀ (Real.sqrt_le_sqrt (Nat.cast_le.2 (hm a ha))) (Real.sqrt_nonneg _)
  rw [measureReal_def, chordalMeasure_chordalBall a (by positivity) h1,
    ENNReal.toReal_ofReal (sq_nonneg _), div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

/-- The finite overlap condition and the norms in the critical discs. -/
theorem HasOverlapLE.sum_localNormSq_le {S : ℕ} (hS : HasOverlapLE X S) {k : ℕ} (hk : 1 ≤ k)
    {p : ℂ[X]} (hp : p.natDegree ≤ k) :
    ∑ a ∈ X.pts k, localNormSq k p a (√(X.mult k a) / √k) ≤ S * polyNorm k p ^ 2 := by
  have h := sum_setIntegral_le hS hk (integrable_density hp) (density_nonneg k p)
  simp only [localNormSq]
  rw [← Finset.mul_sum, polyNorm_sq_eq_integral, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### Proposition 13 -/

/-- `|⟨T_z 1, q⟩|²` is the density of `q` at `z`. -/
private theorem normSq_polyInner_translate_one (k : ℕ) (z : ℂ) {q : ℂ[X]}
    (hq : q.natDegree ≤ k) : ‖polyInner k (translate k z 1) q‖ ^ 2 = density k q z := by
  have h : polyInner k (reprKernel k z) q = conj (q.eval z) := by
    rw [← conj_polyInner, polyInner_reprKernel hq]
  rw [translate_one, polyInner_C_mul_left, h, norm_mul, norm_inv, Complex.norm_real,
    RCLike.norm_conj, Real.norm_of_nonneg (by positivity), density, mul_pow, inv_pow,
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity), inv_mul_eq_div]

/-- The sum of the first coordinates of `T_z 1` at `a` is an incomplete binomial sum, if `z` is not
the pole of `φ_a`. -/
private theorem localCoeffSq_translate_one {k m : ℕ} {a z : ℂ}
    (hz : 1 + conj a * z ≠ 0) :
    localCoeffSq k (translate k z 1) a m = binomSum k m (‖mobius a z‖ ^ 2) := by
  rw [localCoeffSq, binomSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normSq_polyInner_translate_one k z (natDegree_translate_le _ _ _),
    density_translate (natDegree_basisPoly_le _ _) hz, density_basisPoly]

/-- Lemma 17 gives a lower bound of the local sum of `T_z 1` for `z` in the critical disc. -/
private theorem exists_le_localCoeffSq_translate_one : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → (m : ℝ) ≤ δ * k → ∀ a z : ℂ, z ∈ openDisc k m 0 a →
      c ≤ localCoeffSq k (translate k z 1) a m := by
  obtain ⟨c, hc, δ, hδ, h⟩ := lemma17
  refine ⟨c, hc.1, min δ (1 / 2), lt_min hδ (by norm_num), fun k m hk hm1 hm a z hz ↦ ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmδ : (m : ℝ) ≤ δ * k := hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le)
  have hm2 : (m : ℝ) ≤ 1 / 2 * k :=
    hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le)
  have hmk : m ≤ k := by
    have : (m : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hr : (m : ℝ) / k < 1 := by rw [div_lt_one hk']; linarith
  rw [openDisc_eq_chordalBall hk, add_zero] at hz
  have hd : chordalDist z a < √m / √k := hz
  have h1 : √m / √k ≤ 1 :=
    div_le_one_of_le₀ (Real.sqrt_le_sqrt (Nat.cast_le.2 hmk)) (Real.sqrt_nonneg _)
  have hz0 := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (hd.trans_le h1)
  rw [localCoeffSq_translate_one hz0]
  refine h k m hm1 hmδ _ ⟨sq_nonneg _, ?_⟩
  have h2 : chordalDist z a ^ 2 < m / k := by
    have := pow_lt_pow_left₀ hd (chordalDist_nonneg _ _) two_ne_zero
    rwa [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
  rw [chordalDist_sq_eq_mobius hz0, div_lt_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Proposition 13: finite overlap is equivalent to the upper sampling inequality. -/
theorem proposition13 (hX : HasSmallMult X) : HasFiniteOverlap X ↔
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ p : ℂ[X], p.natDegree ≤ k →
      sampleSum X k p ≤ C * polyNorm k p ^ 2 := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨C₁, hC₁, δ, hδ, h⟩ := lemma11_zero
    obtain ⟨k₀, hk₀, hm⟩ := hX.exists_forall_le hδ
    refine ⟨C₁ * (S + 1), by positivity, k₀, fun k hk p hp ↦ ?_⟩
    calc sampleSum X k p
        ≤ ∑ a ∈ X.pts k, C₁ * localNormSq k p a (√(X.mult k a) / √k) :=
          Finset.sum_le_sum fun a ha ↦
            h k _ (hm k hk a ha) p hp a
      _ ≤ C₁ * (S * polyNorm k p ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hS.sum_localNormSq_le (hk₀.trans hk) hp) hC₁.le
      _ ≤ C₁ * (S + 1) * polyNorm k p ^ 2 := by
          rw [mul_assoc]
          gcongr
          linarith
  · rintro ⟨C, _, k₀, h⟩
    classical
    obtain ⟨c, hc, δ, hδ, hlow⟩ := exists_le_localCoeffSq_translate_one
    obtain ⟨k₁, _, hm⟩ := hX.exists_forall_le hδ
    refine ⟨max ⌈C / c⌉₊ ((Finset.range (max k₀ k₁)).sup fun k ↦ (X.pts k).card),
      fun k hk z ↦ ?_⟩
    rcases lt_or_ge k (max k₀ k₁) with hlt | hge
    · refine le_trans ?_ (le_max_right _ _)
      exact le_trans (Finset.card_filter_le _ _)
        (Finset.le_sup (f := fun k ↦ (X.pts k).card) (Finset.mem_range.2 hlt))
    refine le_trans ?_ (le_max_left _ _)
    have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hge
    have hk1 : k₁ ≤ k := le_trans (le_max_right _ _) hge
    have hup := h k hk0 (translate k z 1) (natDegree_translate_le _ _ _)
    rw [polyNorm_translate (by simp), polyNorm_one, one_pow, mul_one] at hup
    have hcount : (overlap X k z : ℝ) * c ≤ sampleSum X k (translate k z 1) := by
      rw [overlap, ← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun a _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.mem_filter] at ha
      exact hlow k _ hk (X.one_le_mult k a ha.1) (hm k hk1 a ha.1) a z ha.2
    have : (overlap X k z : ℝ) ≤ C / c := (le_div_iff₀ hc).2 (hcount.trans hup)
    exact_mod_cast this.trans (Nat.le_ceil _)

/-! ### Theorem 4 -/

/-- Theorem 4(a): sampling arrays have finite overlap. -/
theorem theorem4_a (hX : HasSmallMult X) (h : IsEventuallySampling X) : HasFiniteOverlap X := by
  obtain ⟨C, hC, k₀, hs⟩ := h
  exact (proposition13 hX).2 ⟨C, hC, k₀, fun k hk p hp ↦ (hs k hk p hp).2⟩

/-- If the critical discs avoid the disc `D(w, r)`, then the sum of the norms of `p` in them is
controlled by the norm of `p` off `D(w, r)`. -/
private theorem sum_localNormSq_le_of_disjoint {S : ℕ} (hS : HasOverlapLE X S) {k : ℕ}
    (hk : 1 ≤ k) {p : ℂ[X]} (hp : p.natDegree ≤ k) (w : ℂ) (r : ℝ)
    (hd : ∀ a ∈ X.pts k, Disjoint (chordalBall a (√(X.mult k a) / √k)) (chordalBall w r)) :
    ∑ a ∈ X.pts k, localNormSq k p a (√(X.mult k a) / √k) ≤
      S * (polyNorm k p ^ 2 - localNormSq k p w r) := by
  have hf := integrable_density hp
  have hB : MeasurableSet (chordalBall w r)ᶜ := (measurableSet_chordalBall _ _).compl
  have h := sum_setIntegral_le hS hk (hf.indicator hB)
    (fun z ↦ indicator_nonneg (fun y _ ↦ density_nonneg k p y) z)
  have he : ∀ a ∈ X.pts k, ∫ z in chordalBall a (√(X.mult k a) / √k),
      (chordalBall w r)ᶜ.indicator (density k p) z ∂chordalMeasure =
      ∫ z in chordalBall a (√(X.mult k a) / √k), density k p z ∂chordalMeasure :=
    fun a ha ↦ setIntegral_congr_fun (measurableSet_chordalBall _ _) fun z hz ↦
      indicator_of_mem ((hd a ha).subset_compl_right hz) _
  rw [Finset.sum_congr rfl he, integral_indicator hB,
    setIntegral_compl (measurableSet_chordalBall _ _) hf] at h
  simp only [localNormSq]
  rw [← Finset.mul_sum, polyNorm_sq_eq_integral, ← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `C (1 - c²/k)^{k+1} < 1` if `c = C + 1` and `c² ≤ k`. -/
private theorem mul_one_sub_pow_lt_one {C c : ℝ} (hC : 0 ≤ C) (hc : c = C + 1) {k : ℕ}
    (hk : 1 ≤ k) (hck : c ^ 2 ≤ k) : C * (1 - (c / √k) ^ 2) ^ (k + 1) < 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_pow, Real.sq_sqrt hk'.le]
  have h0 : 0 ≤ 1 - c ^ 2 / k := by
    rw [sub_nonneg, div_le_one hk']
    exact hck
  have h1 : (1 - c ^ 2 / k) ^ (k + 1) ≤ Real.exp (-c ^ 2) := by
    refine le_trans (pow_le_pow_of_le_one h0 ?_ k.le_succ) ?_
    · have : 0 ≤ c ^ 2 / k := by positivity
      linarith
    exact Real.one_sub_div_pow_le_exp_neg hck
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hC) ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have := Real.add_one_le_exp (c ^ 2)
  nlinarith

/-- Theorem 4(b): for a sampling array the dilated discs cover the plane. -/
theorem theorem4_b (hX : HasSmallMult X) (h : IsEventuallySampling X) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ⋃ a ∈ X.pts k, openDisc k (X.mult k a) c a = univ := by
  obtain ⟨S, hS⟩ := theorem4_a hX h
  obtain ⟨C, hC, k₀, hs⟩ := h
  obtain ⟨C₁, hC₁, δ, hδ, h11⟩ := lemma11_zero
  obtain ⟨k₁, hk₁, hm⟩ := hX.exists_forall_le hδ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * C₁ * S + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨c, hc0, max (max k₀ k₁) ⌈c ^ 2⌉₊, fun k hk ↦ eq_univ_iff_forall.2 fun w ↦ ?_⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk1 : k₁ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hkk : 1 ≤ k := hk₁.trans hk1
  have hck : c ^ 2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hkk)
  by_contra hw
  simp only [mem_iUnion, not_exists] at hw
  have hp : (translate k w 1).natDegree ≤ k := natDegree_translate_le _ _ _
  have hn : polyNorm k (translate k w 1) = 1 := by
    rw [polyNorm_translate (by simp), polyNorm_one]
  have hr : c / √k ≤ 1 := by
    rw [div_le_one hsk]
    exact Real.le_sqrt_of_sq_le hck
  have hd : ∀ a ∈ X.pts k,
      Disjoint (chordalBall a (√(X.mult k a) / √k)) (chordalBall w (c / √k)) := by
    intro a ha
    refine disjoint_left.2 fun z hza hzw ↦ hw a ha ?_
    rw [openDisc_eq_chordalBall hkk, add_div]
    change chordalDist w a < _
    have h1 : chordalDist z a < √(X.mult k a) / √k := hza
    have h2 : chordalDist z w < c / √k := hzw
    have := chordalDist_triangle w z a
    rw [chordalDist_comm w z] at this
    linarith
  have hlow := (hs k hk0 _ hp).1
  rw [hn, one_pow, mul_one] at hlow
  have hsum : sampleSum X k (translate k w 1) ≤
      C₁ * (S * (1 - (c / √k) ^ 2) ^ (k + 1)) := by
    have h1 := sum_localNormSq_le_of_disjoint hS hkk hp w _ hd
    rw [hn, localNormSq_translate_one k w (by positivity) hr, one_pow, sub_sub_cancel] at h1
    refine le_trans (Finset.sum_le_sum fun a ha ↦
      h11 k _ (hm k hk1 a ha) _ hp a) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 hC₁.le
  have hlt := mul_one_sub_pow_lt_one (by positivity) hc hkk hck
  have h3 := mul_le_mul_of_nonneg_left (hlow.trans hsum) hC.le
  rw [mul_inv_cancel₀ hC.ne'] at h3
  refine absurd (lt_of_le_of_lt h3 ?_) (lt_irrefl _)
  linear_combination hlt

/-! ### Theorem 6 -/

/-- The union of the contracted discs is measurable. -/
private theorem measurableSet_contractedUnion (X : MultArray) (k : ℕ) (c : ℝ) :
    MeasurableSet (contractedUnion X k c) := by
  refine Finset.measurableSet_biUnion _ fun a _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_le ((continuous_chordalDist_left a).const_mul _).measurable
    measurable_const

/-- The norm in the union of the contracted discs is at most the sum over the discs. -/
private theorem setIntegral_contractedUnion_le {k : ℕ} (hk : 1 ≤ k) {p : ℂ[X]}
    (hp : p.natDegree ≤ k) (b : ℝ) :
    (k + 1) * ∫ z in contractedUnion X k (b + 1), density k p z ∂chordalMeasure ≤
      ∑ a ∈ X.pts k with b + 1 < √(X.mult k a),
        localNormSq k p a ((√(X.mult k a) - b) / √k) := by
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hf := integrable_density hp
  have hU := measurableSet_contractedUnion X k (b + 1)
  simp only [localNormSq]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← integral_indicator (measurableSet_chordalBall _ _)]
  have hi : ∀ a ∈ (X.pts k).filter (fun a ↦ b + 1 < √(X.mult k a)), Integrable
      ((chordalBall a ((√(X.mult k a) - b) / √k)).indicator (density k p)) chordalMeasure :=
    fun a _ ↦ hf.indicator (measurableSet_chordalBall _ _)
  rw [← integral_indicator hU, ← integral_finsetSum _ hi]
  refine integral_mono (hf.indicator hU) (integrable_finsetSum _ hi) fun z ↦ ?_
  have h0 : ∀ a : ℂ, 0 ≤
      (chordalBall a ((√(X.mult k a) - b) / √k)).indicator (density k p) z :=
    fun a ↦ indicator_nonneg (fun y _ ↦ density_nonneg k p y) z
  refine indicator_apply_le' (fun hz ↦ ?_) fun _ ↦ Finset.sum_nonneg fun a _ ↦ h0 a
  simp only [contractedUnion, mem_iUnion] at hz
  obtain ⟨a, ha, hc, hz⟩ := hz
  refine le_trans (le_of_eq (indicator_of_mem ?_ (density k p)).symm)
    (Finset.single_le_sum (fun a _ ↦ h0 a) (Finset.mem_filter.2 ⟨ha, hc⟩))
  change chordalDist z a < _
  rw [lt_div_iff₀' hsk]
  change √k * chordalDist z a ≤ √(X.mult k a) + -(b + 1) at hz
  linarith

/-- The lower sampling inequality of Theorem 6, for one polynomial. -/
private theorem polyNorm_sq_le_two_mul_sampleSum {S : ℕ} (hS : HasOverlapLE X S) {η b : ℝ}
    (hη : 0 < η) (hηS : η * S ≤ 1 / 4) {k : ℕ} (hk : 1 ≤ k) {p : ℂ[X]} (hp : p.natDegree ≤ k)
    (hb : ∀ a : ℂ, ∀ m : ℕ, localNormSq k p a ((√m - b) / √k) ≤
      localCoeffSq k p a m + η * localNormSq k p a (√m / √k))
    (hU : (k : ℝ) * chordalMeasure.real (contractedUnion X k (b + 1))ᶜ ≤ 1 / 8) :
    polyNorm k p ^ 2 ≤ 2 * sampleSum X k p := by
  have hle := setIntegral_contractedUnion_le (X := X) hk hp b
  have hsum : (∑ a ∈ X.pts k with b + 1 < √(X.mult k a),
      localNormSq k p a ((√(X.mult k a) - b) / √k)) ≤
      sampleSum X k p + η * (S * polyNorm k p ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun a _ ↦ hb a _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hη.le (localNormSq_nonneg _ _ _ _))) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS.sum_localNormSq_le hk hp) hη.le)
  have hc : ∫ z in (contractedUnion X k (b + 1))ᶜ, density k p z ∂chordalMeasure ≤
      chordalMeasure.real (contractedUnion X k (b + 1))ᶜ * polyNorm k p ^ 2 := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono (integrable_density hp).integrableOn
      (integrable_const _).integrableOn (density_le hp)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hν : (k + 1) * chordalMeasure.real (contractedUnion X k (b + 1))ᶜ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hk'
      (measureReal_nonneg (μ := chordalMeasure) (s := (contractedUnion X k (b + 1))ᶜ))
    linarith
  have hsplit : polyNorm k p ^ 2 =
      (k + 1) * (∫ z in contractedUnion X k (b + 1), density k p z ∂chordalMeasure) +
      (k + 1) * ∫ z in (contractedUnion X k (b + 1))ᶜ, density k p z ∂chordalMeasure := by
    rw [← mul_add, integral_add_compl (measurableSet_contractedUnion X k _)
      (integrable_density hp), polyNorm_sq_eq_integral]
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ k + 1)
  have h2 := mul_le_mul_of_nonneg_right hν (sq_nonneg (polyNorm k p))
  have h3 := mul_le_mul_of_nonneg_right hηS (sq_nonneg (polyNorm k p))
  linarith only [hsplit, hle, hsum, h1, h2, h3]

/-- Theorem 6: sampling for `k` large, with `c` that depends only on the overlap constant. -/
theorem theorem6 (S : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ X : MultArray, HasSmallMult X → HasOverlapLE X S →
    Tendsto (fun k : ℕ ↦ (k : ℝ) * chordalMeasure.real (contractedUnion X k c)ᶜ) atTop (𝓝 0) →
      IsEventuallySampling X := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / (4 * (S + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηS : η * S ≤ 1 / 4 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨b, hb0, hb⟩ := localNormSq_le_add hη
  refine ⟨b + 1, by linarith, fun X hX hS hU ↦ ?_⟩
  obtain ⟨C₂, _, k₂, hup⟩ := (proposition13 hX).1 ⟨S, hS⟩
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1
    (hU.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨max 2 C₂, lt_max_of_lt_left two_pos, max (max k₂ k₃) 1, fun k hk p hp ↦ ?_⟩
  have hk2 : k₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk3 : k₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hlow := polyNorm_sq_le_two_mul_sampleSum hS hη hηS hk1 hp
    (fun a m ↦ hb k m p hp a) (hk₃ k hk3)
  refine ⟨?_, le_trans (hup k hk2 p hp)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  have h2 : (max 2 C₂)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (le_max_left _ _)
  refine le_trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) ?_
  linarith

end MultSampling
