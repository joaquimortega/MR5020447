/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Covering
public import MultSampling.Necessity
public import MultSampling.Sampling

/-!
# No array is sampling and interpolating (Section 5); Final Remark

Corollary 5 and the Final Remark of the Appendix (p. 33), from the lemma on coverings
`exists_deep_pair`.

## Main results

* `corollary5`: with (7), an array whose multiplicities tend to infinity is not at the same time
  interpolating and sampling.
* `finalRemark`: if `∑ m_a ≤ k`, the critical discs leave out a set of measure `≳ 1 / k`.
* `not_isZeroArray`: the consequence for zero arrays.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {X : MultArray}

/-! ### Corollary 5 -/

/-- Corollary 5: if the multiplicities tend to infinity, an array with (7) is not at the same time
interpolating and sampling, not even for `k` large. Condition (7) is needed: see
`exists_isInterpolating_and_isSampling`. -/
theorem corollary5 (hX : HasSmallMult X)
    (hm : ∀ N : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a ∈ X.pts k, N ≤ X.mult k a) :
    ¬(IsEventuallyInterpolating X ∧ IsEventuallySampling X) := by
  rintro ⟨⟨M, -, hint⟩, hsam⟩
  obtain ⟨C₁, hC₁, h3⟩ := theorem3_a M
  obtain ⟨k₁, hdisj⟩ := h3 X hint
  obtain ⟨C₂, hC₂, k₂, hcov⟩ := theorem4_b hX hsam
  obtain ⟨k₃, hk₃1, hsmall⟩ := hX.exists_forall_le (δ := 1 / 256) (by norm_num)
  obtain ⟨k₄, hbig⟩ := hm ⌈(40 * (C₁ + C₂) + C₁) ^ 2⌉₊
  obtain ⟨k₅, hk₅⟩ := exists_nat_ge ((16 * C₂) ^ 2)
  set k := max k₁ (max k₂ (max k₃ (max k₄ k₅)))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by linarith)
  set τ : ℝ := 8 * (C₁ + C₂) / √k with hτ
  have hτ0 : 0 < τ := by positivity
  set R : ℂ → ℝ := fun a ↦ (√(X.mult k a) + C₂) / √k with hR
  have hroot : ∀ a ∈ X.pts k, 40 * (C₁ + C₂) + C₁ ≤ √(X.mult k a) := by
    intro a ha
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast hbig k (by omega) a ha
  have hRb : ∀ a ∈ X.pts k, τ ≤ R a ∧ R a ≤ 1 / 8 := by
    intro a ha
    have h1 := hroot a ha
    refine ⟨div_le_div_of_nonneg_right (by linarith) hsk.le, ?_⟩
    have h2 : √(X.mult k a) ≤ √k / 16 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have := hsmall k (by omega) a ha
      linarith
    have : 16 * C₂ ≤ √k := by
      refine Real.le_sqrt_of_sq_le (hk₅.trans ?_)
      exact_mod_cast (show k₅ ≤ k by omega)
    rw [hR, div_le_iff₀ hsk]
    linarith
  have hc : ⋃ a ∈ X.pts k, chordalBall a (R a) = univ := by
    rw [← hcov k (by omega)]
    exact iUnion₂_congr fun a _ ↦ (openDisc_eq_chordalBall (by omega) _ _ a).symm
  obtain ⟨a, ha, b, hb, hab, w, hwa, hwb⟩ := exists_deep_pair hτ0 hRb hc
  have key : ∀ c ∈ X.pts k, chordalDist w c ≤ max (R c - τ / 8) (5 * τ) →
      C₁ < √(X.mult k c) ∧ w ∈ closedDisc k (X.mult k c) (-C₁) c := by
    intro c hcΛ hw
    have h1 := hroot c hcΛ
    refine ⟨by linarith, ?_⟩
    have h2 : max (R c - τ / 8) (5 * τ) ≤ (√(X.mult k c) - C₁) / √k := by
      refine max_le (le_of_eq ?_) ?_
      · rw [hR, hτ]
        ring
      · rw [hτ, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hsk.le
    have h3 := hw.trans h2
    rw [le_div_iff₀' hsk] at h3
    rwa [closedDisc, mem_ofPred_eq, ← sub_eq_add_neg]
  obtain ⟨hca, hwa'⟩ := key a ha hwa
  obtain ⟨hcb, hwb'⟩ := key b hb hwb
  exact (hdisj k (by omega) a ha b hb hab hca hcb).le_bot ⟨hwa', hwb'⟩

/-! ### The Final Remark -/

/-- `ν(D(c, ρ)) = ρ²` for `ρ ≤ 1`. -/
private lemma measureReal_chordalBall (c : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    chordalMeasure.real (chordalBall c ρ) = ρ ^ 2 := by
  rw [measureReal_def, chordalMeasure_chordalBall c h0 h1, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- If a point `w` is at depth `δ` in two of the discs, the area of the union of all of them is at
most the sum of the areas minus `δ²`. -/
private lemma measureReal_iUnion_chordalBall_le {Λ : Finset ℂ} {r : ℂ → ℝ} {a b w : ℂ} {δ : ℝ}
    (ha : a ∈ Λ) (hb : b ∈ Λ) (hab : a ≠ b) (hr : ∀ c ∈ Λ, 0 ≤ r c ∧ r c ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hwa : chordalDist w a ≤ r a - δ) (hwb : chordalDist w b ≤ r b - δ) :
    chordalMeasure.real (⋃ c ∈ Λ, chordalBall c (r c)) ≤ ∑ c ∈ Λ, r c ^ 2 - δ ^ 2 := by
  classical
  have hsub : ∀ c, chordalDist w c ≤ r c - δ → chordalBall w δ ⊆ chordalBall c (r c) := by
    intro c hc z hz
    have h1 := chordalDist_triangle z w c
    have h2 : chordalDist z w < δ := hz
    rw [mem_chordalBall]
    linarith
  have hU : ⋃ c ∈ Λ, chordalBall c (r c) ⊆
      (⋃ c ∈ Λ.erase b, chordalBall c (r c)) ∪ (chordalBall b (r b) \ chordalBall w δ) := by
    refine iUnion₂_subset fun c hc z hz ↦ ?_
    by_cases hzw : z ∈ chordalBall w δ
    · exact Or.inl (mem_iUnion₂.2 ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩, hsub a hwa hzw⟩)
    rcases eq_or_ne c b with rfl | hcb
    · exact Or.inr ⟨hz, hzw⟩
    · exact Or.inl (mem_iUnion₂.2 ⟨c, Finset.mem_erase.2 ⟨hcb, hc⟩, hz⟩)
  refine (measureReal_mono hU).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measureReal_biUnion_finset_le (μ := chordalMeasure) (Λ.erase b)
    fun c ↦ chordalBall c (r c)
  rw [Finset.sum_congr rfl fun c hc ↦ measureReal_chordalBall c
    (hr c (Finset.mem_of_mem_erase hc)).1 (hr c (Finset.mem_of_mem_erase hc)).2] at h1
  rw [measureReal_sdiff (hsub b hwb) (measurableSet_chordalBall _ _),
    measureReal_chordalBall b (hr b hb).1 (hr b hb).2, measureReal_chordalBall w hδ0 hδ1,
    ← Finset.sum_erase_add Λ _ hb]
  linarith

/-- If the discs of radii `r + δ` do not cover the plane, the discs of radii `r` leave out a disc of
radius `δ`. -/
private lemma sq_le_measureReal_compl_iUnion {Λ : Finset ℂ} {r : ℂ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (h : ⋃ a ∈ Λ, chordalBall a (r a + δ) ≠ univ) :
    δ ^ 2 ≤ chordalMeasure.real (⋃ a ∈ Λ, chordalBall a (r a))ᶜ := by
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 h
  rw [← measureReal_chordalBall z hδ0 hδ1]
  refine measureReal_mono fun w (hw : chordalDist w z < δ) hwU ↦ ?_
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hwU
  refine hz (mem_iUnion₂.2 ⟨a, ha, ?_⟩)
  have h1 := chordalDist_triangle z w a
  have h2 : chordalDist w a < r a := hwa
  rw [chordalDist_comm] at hw
  rw [mem_chordalBall]
  linarith

/-- The estimate of the Final Remark: if `∑ m_a ≤ k`, the critical discs leave out a set of measure
at least `κ / k`, with `κ` an absolute constant. -/
theorem finalRemark : ∃ κ : ℝ, 0 < κ ∧ ∀ X : MultArray, HasSmallMult X →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∑ a ∈ X.pts k, X.mult k a ≤ k →
      κ / k ≤ chordalMeasure.real (criticalUnion X k)ᶜ := by
  refine ⟨(1 / 160) ^ 2, by positivity, fun X hX ↦ ?_⟩
  obtain ⟨k₀, hk₀, hsmall⟩ := hX.exists_forall_le (δ := 1 / 256) (by norm_num)
  refine ⟨k₀, fun k hk hsum ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsk1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hkR
  set δ : ℝ := 1 / 160 / √k with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ16 : δ ≤ 1 / 16 :=
    (div_le_self (by norm_num) hsk1).trans (by norm_num)
  have hκ : (1 / 160) ^ 2 / (k : ℝ) = δ ^ 2 := by
    rw [hδ, div_pow _ (√(k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
  set r : ℂ → ℝ := fun a ↦ √(X.mult k a) / √k with hr
  have hr16 : ∀ a ∈ X.pts k, r a ≤ 1 / 16 := by
    intro a ha
    rw [hr, div_le_iff₀ hsk, Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have := hsmall k hk a ha
    linarith
  have hrlow : ∀ a ∈ X.pts k, 1 / √k ≤ r a := fun a ha ↦
    div_le_div_of_nonneg_right
      (Real.one_le_sqrt.2 (by exact_mod_cast X.one_le_mult k a ha)) hsk.le
  have hU : criticalUnion X k = ⋃ a ∈ X.pts k, chordalBall a (r a) :=
    iUnion₂_congr fun a _ ↦ by rw [openDisc_eq_chordalBall hk1, add_zero]
  rw [hκ, hU]
  by_cases hc : ⋃ a ∈ X.pts k, chordalBall a (r a + δ) = univ
  swap
  · exact sq_le_measureReal_compl_iUnion hδ0.le (hδ16.trans (by norm_num)) hc
  -- the dilated discs cover: two of them have a common point well inside both
  have h10 : δ = 1 / √k / 10 / 16 := by rw [hδ]; ring
  have : 0 < 1 / √(k : ℝ) := by positivity
  have hR : ∀ a ∈ X.pts k, 1 / √k / 10 ≤ r a + δ ∧ r a + δ ≤ 1 / 8 := fun a ha ↦
    ⟨by linarith [hrlow a ha], by linarith [hr16 a ha]⟩
  obtain ⟨a, ha, b, hb, hab, w, hwa, hwb⟩ := exists_deep_pair (by positivity) hR hc
  have key : ∀ c ∈ X.pts k,
      chordalDist w c ≤ max (r c + δ - 1 / √k / 10 / 8) (5 * (1 / √k / 10)) →
        chordalDist w c ≤ r c - δ := fun c hcΛ h ↦
    h.trans (max_le (by linarith) (by linarith [hrlow c hcΛ]))
  have h1 := measureReal_iUnion_chordalBall_le (r := r) ha hb hab
    (fun c hcΛ ↦ ⟨by positivity, (hr16 c hcΛ).trans (by norm_num)⟩) hδ0.le
    (hδ16.trans (by norm_num)) (key a ha hwa) (key b hb hwb)
  have h2 : ∑ c ∈ X.pts k, r c ^ 2 ≤ 1 := by
    simp only [hr, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← Finset.sum_div, div_le_one (by linarith)]
    exact_mod_cast hsum
  rw [probReal_compl_eq_one_sub
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_chordalBall _ _)]
  linarith

/-- The multiplicities of a zero array have sum at most `k`. -/
theorem IsZeroArray.sum_mult_le (h : IsZeroArray X) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ X.pts k, X.mult k a ≤ k := by
  obtain ⟨p, hp0, hpk, hdvd⟩ := h k hk
  exact (sum_le_natDegree_of_dvd hp0 hdvd).trans hpk

/-- The conclusion of the Final Remark: if `k ν(ℂ ∖ 𝒰_k) → 0`, `X` is not a zero array. -/
theorem not_isZeroArray (hX : HasSmallMult X)
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) * chordalMeasure.real (criticalUnion X k)ᶜ) atTop (𝓝 0)) :
    ¬IsZeroArray X := by
  intro hz
  obtain ⟨κ, hκ, hfr⟩ := finalRemark
  obtain ⟨k₀, hk₀⟩ := hfr X hX
  have h1 := h.eventually (gt_mem_nhds hκ)
  obtain ⟨k, hlt, hk, hk1⟩ :=
    (h1.and ((eventually_ge_atTop k₀).and (eventually_ge_atTop 1))).exists
  have h2 := hk₀ k hk (hz.sum_mult_le hk1)
  rw [div_le_iff₀' (Nat.cast_pos.2 hk1)] at h2
  exact absurd hlt h2.not_gt

end MultSampling
