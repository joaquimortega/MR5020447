/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Appendix

/-!
# Local estimates (Section 3.2)

Lemmas 11 and 12: the comparison of the norm of `p` in a disc `D(a, (√m - b) / √k)` with the first
`m` coordinates of `p` at `a`.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-- If the first `m` incomplete beta functions are at least `ε` at `R²`, then the disc of radius
`R` controls the first `m` coordinates. -/
private lemma mul_localCoeffSq_le {k m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ k) (a : ℂ) {R ε : ℝ}
    (hm : m ≤ k) (hR : 0 ≤ R) (hR1 : R ≤ 1) (h : ∀ j < m, ε ≤ incBeta j (k - j) (R ^ 2)) :
    ε * localCoeffSq k p a m ≤ localNormSq k p a R := by
  rw [localNormSq_eq_sum hp a hR hR1, localCoeffSq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ_of_le hm))
      fun j _ _ ↦ mul_nonneg (sq_nonneg _)
        (incBeta_nonneg _ _ (sq_nonneg R) (pow_le_one₀ hR hR1)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h j (Finset.mem_range.1 hj)) (sq_nonneg _)

/-- The radius `(√m - b) / √k` for `0 ≤ b ≤ √m` and `m ≤ k`. -/
private lemma radius_mem_Icc {k m : ℕ} {b : ℝ} (hb : 0 ≤ b) (hbm : b ≤ √m) (hm : m ≤ k) :
    (√m - b) / √k ∈ Icc (0 : ℝ) 1 ∧ ((√m - b) / √k) ^ 2 = (√m - b) ^ 2 / k := by
  refine ⟨⟨div_nonneg (sub_nonneg.2 hbm) (Real.sqrt_nonneg _), ?_⟩, ?_⟩
  · refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    exact (sub_le_self _ hb).trans (Real.sqrt_le_sqrt (Nat.cast_le.2 hm))
  · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Lemma 11: the first `m` coordinates of `p` at `a` are controlled by the `L²` norm of `p` in the
disc `D(a, (√m - b) / √k)`. -/
theorem lemma11 {b : ℝ} (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ,
    ∀ k m : ℕ, m₀ ≤ m → (m : ℝ) ≤ δ * k → ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ,
      localCoeffSq k p a m ≤ C * localNormSq k p a ((√m - b) / √k) := by
  obtain ⟨ε, hε, δ, hδ, m₀, h⟩ := lemma9_a (a := 2 * b) (by positivity)
  refine ⟨ε⁻¹, inv_pos.2 hε, min δ 1, lt_min hδ one_pos, max m₀ 1, fun k m hm₀ hm p hp a ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmk : m ≤ k := by
    exact_mod_cast hm.trans (mul_le_of_le_one_left hk0 (min_le_right δ 1))
  obtain ⟨h2b, hI⟩ := h k m ((le_max_left _ _).trans hm₀)
    (hm.trans (mul_le_mul_of_nonneg_right (min_le_left δ 1) hk0))
  have h2 : 2 * b ≤ √m := Real.le_sqrt_of_sq_le h2b
  obtain ⟨hR, hR2⟩ := radius_mem_Icc hb (by linarith : b ≤ √m) hmk
  have hsq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀' hε]
  refine mul_localCoeffSq_le hp a hmk hR.1 hR.2 fun j hj ↦ (hI j hj).trans ?_
  refine incBeta_mono _ _ (div_nonneg ?_ hk0) ?_ (pow_le_one₀ hR.1 hR.2)
  · nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg m)]
  · rw [hR2]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg b]) hk0

/-- Lemma 11 with `b = 0`, for all `m`, also the small ones. -/
theorem lemma11_zero : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k m : ℕ, (m : ℝ) ≤ δ * k →
    ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ,
      localCoeffSq k p a m ≤ C * localNormSq k p a (√m / √k) := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_le_incBeta
  refine ⟨ε⁻¹, inv_pos.2 hε, min δ 1, lt_min hδ one_pos, fun k m hm p hp a ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmk : m ≤ k := by
    exact_mod_cast hm.trans (mul_le_of_le_one_left hk0 (min_le_right δ 1))
  have hI := h k m (hm.trans (mul_le_mul_of_nonneg_right (min_le_left δ 1) hk0))
  obtain ⟨hR, hR2⟩ := radius_mem_Icc le_rfl (Real.sqrt_nonneg m) hmk
  rw [sub_zero] at hR hR2
  rw [inv_mul_eq_div, le_div_iff₀' hε]
  refine mul_localCoeffSq_le hp a hmk hR.1 hR.2 fun j hj ↦ ?_
  rw [hR2, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hI j hj

/-- The main case `b² ≤ m ≤ k` of `localNormSq_le_add`. -/
private lemma localNormSq_le_add_of_le {η : ℝ} (hη : 0 < η) : ∃ b : ℝ, 0 < b ∧ ∀ k m : ℕ,
    b ^ 2 ≤ m → m ≤ k → ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ,
      localNormSq k p a ((√m - b) / √k) ≤
        localCoeffSq k p a m + η * localNormSq k p a (√m / √k) := by
  obtain ⟨b, hb, h⟩ := lemma9_b hη
  refine ⟨b, hb, fun k m hbm hmk p hp a ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hbs : b ≤ √m := Real.le_sqrt_of_sq_le hbm
  have hsq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨hR, hR2⟩ := radius_mem_Icc hb.le hbs hmk
  obtain ⟨hS, hS2⟩ := radius_mem_Icc le_rfl (Real.sqrt_nonneg m) hmk
  rw [sub_zero] at hS hS2
  rw [hsq] at hS2
  have hbb : b * b ≤ b * √m := mul_le_mul_of_nonneg_left hbs hb.le
  have hx1 : (m - b * √m) / (k : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ hk0
    exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.2 hmk)
  have hRx : ((√m - b) / √k) ^ 2 ≤ (m - b * √m) / (k : ℝ) := by
    rw [hR2]
    exact div_le_div_of_nonneg_right (by nlinarith) hk0
  rw [localNormSq_eq_sum hp a hR.1 hR.2, localNormSq_eq_sum hp a hS.1 hS.2, localCoeffSq,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hmk),
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hmk), hS2]
  have hmk1 : (m : ℝ) / k ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 hmk) hk0
  have hmk0 : 0 ≤ (m : ℝ) / k := by positivity
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (sq_nonneg _)
    (incBeta_le_one _ _ (sq_nonneg _) (pow_le_one₀ hR.1 hR.2))) ?_
  rw [mul_add, Finset.mul_sum _ _ η, Finset.mul_sum _ _ η]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ ↦ mul_nonneg hη.le
    (mul_nonneg (sq_nonneg _) (incBeta_nonneg _ _ hmk0 hmk1)))
    (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj' : j ∈ Finset.Icc m k :=
    Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1, Nat.le_of_lt_succ (Finset.mem_Ico.1 hj).2⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((incBeta_mono _ _ (sq_nonneg _) hRx hx1).trans (h k m hbm j hj')) (sq_nonneg _)

/-- The estimate behind Lemma 12, without normalization. For `√m ≤ b` the disc is empty. -/
theorem localNormSq_le_add {η : ℝ} (hη : 0 < η) : ∃ b : ℝ, 0 < b ∧ ∀ k m : ℕ,
    ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ,
      localNormSq k p a ((√m - b) / √k) ≤
        localCoeffSq k p a m + η * localNormSq k p a (√m / √k) := by
  obtain ⟨b, hb, h⟩ := localNormSq_le_add_of_le hη
  refine ⟨b, hb, fun k m p hp a ↦ ?_⟩
  have h2 := mul_nonneg hη.le (localNormSq_nonneg k p a (√m / √k))
  rcases lt_or_ge k m with hkm | hkm
  · rw [localCoeffSq_eq_polyNorm_sq hp a hkm]
    linarith [localNormSq_le hp a ((√m - b) / √k)]
  rcases le_or_gt (b ^ 2) (m : ℝ) with hbm | hbm
  · exact h k m hbm hkm p hp a
  · have hR : (√m - b) / √k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ((Real.sqrt_le_left hb.le).2 hbm.le)) (by positivity)
    have h0 : chordalBall a ((√m - b) / √k) = ∅ := by
      ext z
      simpa using hR.trans (chordalDist_nonneg z a)
    have h1 : localNormSq k p a ((√m - b) / √k) = 0 := by simp [localNormSq, h0]
    have h3 : 0 ≤ localCoeffSq k p a m := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Lemma 12: if the first `m` coordinates of `p` at `a` are small and the norm of `p` in the disc
`D(a, √m / √k)` is at most `1`, then the norm in `D(a, (√m - b) / √k)` is small. -/
theorem lemma12 {η : ℝ} (hη : 0 < η) : ∃ b : ℝ, 0 < b ∧ ∀ k m : ℕ,
    ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ, localCoeffSq k p a m ≤ η / 2 →
      localNormSq k p a (√m / √k) ≤ 1 → localNormSq k p a ((√m - b) / √k) ≤ η := by
  obtain ⟨b, hb, h⟩ := localNormSq_le_add (half_pos hη)
  refine ⟨b, hb, fun k m p hp a hc hn ↦ ?_⟩
  have h1 := mul_le_of_le_one_right (half_pos hη).le hn
  linarith [h k m p hp a]

end MultSampling
