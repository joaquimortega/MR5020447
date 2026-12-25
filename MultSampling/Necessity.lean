/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Local

/-!
# Necessary conditions for interpolation (Section 5)

Theorem 3(a).
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-- `‖q‖² ≤ 2 ‖p‖² + 2 ‖q - p‖²` in a disc. -/
private theorem localNormSq_le_two_mul_add {k : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ k)
    (hq : q.natDegree ≤ k) (a : ℂ) (R : ℝ) :
    localNormSq k q a R ≤ 2 * localNormSq k p a R + 2 * localNormSq k (q - p) a R := by
  have hqp : (q - p).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hq hp)
  have h1 := ((integrable_density hp).const_mul 2).integrableOn (s := chordalBall a R)
  have h2 := ((integrable_density hqp).const_mul 2).integrableOn (s := chordalBall a R)
  have h : ∫ z in chordalBall a R, density k q z ∂chordalMeasure ≤
      ∫ z in chordalBall a R, (2 * density k p z + 2 * density k (q - p) z) ∂chordalMeasure := by
    refine setIntegral_mono (integrable_density hq).integrableOn (h1.add h2) fun z ↦ ?_
    simp only [density, eval_sub, ← mul_div_assoc, ← add_div]
    gcongr
    have h3 := norm_le_norm_add_norm_sub' (q.eval z) (p.eval z)
    nlinarith only [h3, norm_nonneg (q.eval z), sq_nonneg (‖p.eval z‖ - ‖q.eval z - p.eval z‖)]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at h
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ k + 1)
  simp only [localNormSq]
  linear_combination this

/-- The square of the norm of `T_w 1` in the disc `D(w, 1 / √k)` is more than `1 / 2`. -/
private theorem half_lt_localNormSq_translate_one {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    1 / 2 < localNormSq k (translate k w 1) w (1 / √k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hR : 1 / √k ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hk0)]
    exact Real.one_le_sqrt.2 hk'
  rw [localNormSq_translate_one k w (by positivity) hR, div_pow, one_pow, Real.sq_sqrt hk0.le]
  have h1 : (1 - 1 / k : ℝ) ^ (k + 1) ≤ Real.exp (-1) := by
    refine le_trans (pow_le_pow_of_le_one ?_ ?_ k.le_succ) (Real.one_sub_div_pow_le_exp_neg hk')
    · rw [sub_nonneg, div_le_one hk0]
      exact hk'
    · have : (0 : ℝ) ≤ 1 / k := by positivity
      linarith
  have h2 : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_d9.trans (by norm_num)
  linarith

/-- The disc of radius `1 / √k` centred at a point of the disc `{√k d(z, a) ≤ √m - (b + 1)}` is in
the disc `D(a, (√m - b) / √k)`. -/
private theorem chordalBall_subset_of_mem_closedDisc {k m : ℕ} (hk : 1 ≤ k) {b : ℝ} {a w : ℂ}
    (hw : w ∈ closedDisc k m (-(b + 1)) a) :
    chordalBall w (1 / √k) ⊆ chordalBall a ((√m - b) / √k) := by
  intro z hz
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have h1 : chordalDist z w < 1 / √k := hz
  change √k * chordalDist w a ≤ √m + -(b + 1) at hw
  change chordalDist z a < _
  have h2 := chordalDist_triangle z w a
  rw [lt_div_iff₀ hsk] at h1 ⊢
  have h3 := mul_le_mul_of_nonneg_right h2 hsk.le
  linarith

/-- If the first `m` coordinates of `q` at `x` are `0`, then the norm of `q` is small in the discs
of radius `1 / √k` centred in the contracted disc of `x`. The hypothesis `hb` is the conclusion of
`localNormSq_le_add`. -/
private theorem localNormSq_le_of_localCoeffSq_eq_zero {k m : ℕ} (hk : 1 ≤ k) {η b : ℝ}
    (hη : 0 ≤ η) {q : ℂ[X]} (hq : q.natDegree ≤ k) {x w : ℂ}
    (hb : localNormSq k q x ((√m - b) / √k) ≤
      localCoeffSq k q x m + η * localNormSq k q x (√m / √k))
    (h0 : localCoeffSq k q x m = 0) (hw : w ∈ closedDisc k m (-(b + 1)) x) {B : ℝ}
    (hB : polyNorm k q ≤ B) : localNormSq k q w (1 / √k) ≤ η * B ^ 2 := by
  refine (localNormSq_mono_of_subset hq (chordalBall_subset_of_mem_closedDisc hk hw)).trans
    (hb.trans ?_)
  rw [h0, zero_add]
  exact mul_le_mul_of_nonneg_left ((localNormSq_le hq _ _).trans
    (pow_le_pow_left₀ (polyNorm_nonneg _ _) hB 2)) hη

/-- Interpolation separates two points `a ≠ a'` of `Λ_k`: for each `t ∈ 𝒫_k` there is `p ∈ 𝒫_k` such
that the first coordinates of `p` at `a` and those of `t - p` at `a'` are `0`. -/
private theorem InterpolatesAt.exists_localCoeffSq_eq_zero {X : MultArray} {k : ℕ} {M : ℝ}
    (h : InterpolatesAt X k M) {a a' : ℂ} (ha : a ∈ X.pts k) (ha' : a' ∈ X.pts k) (hne : a ≠ a')
    {t : ℂ[X]} (ht : t.natDegree ≤ k) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ polyNorm k p ≤ |M| * polyNorm k t ∧
      localCoeffSq k p a (X.mult k a) = 0 ∧ localCoeffSq k (t - p) a' (X.mult k a') = 0 := by
  classical
  obtain ⟨p, hpd, hpv, hpn⟩ := h fun x j ↦
    if x = a' then polyInner k t (translate k a' (basisPoly k j)) else 0
  refine ⟨p, hpd, hpn.trans (mul_le_mul (le_abs_self M) (Real.sqrt_le_iff.2
    ⟨polyNorm_nonneg k t, ?_⟩) (Real.sqrt_nonneg _) (abs_nonneg M)),
    Finset.sum_eq_zero fun j hj ↦ ?_, Finset.sum_eq_zero fun j hj ↦ ?_⟩
  · rw [Finset.sum_eq_single_of_mem a' ha' fun x _ hx ↦ by simp [hx]]
    simp only [ite_true]
    exact localCoeffSq_le ht a' (X.mult k a')
  · rw [hpv a ha j (Finset.mem_range.1 hj)]
    simp [hne]
  · rw [polyInner_sub_left ht hpd (natDegree_translate_le _ _ _),
      hpv a' ha' j (Finset.mem_range.1 hj)]
    simp

/-- Theorem 3(a): the contracted discs of an interpolating array are pairwise disjoint for `k`
large. The constant `c` depends only on the interpolation constant `M`. Condition (7)
is not needed. -/
theorem theorem3_a (M : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ X : MultArray,
    (∃ k₁ : ℕ, ∀ k ≥ k₁, InterpolatesAt X k M) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a ∈ X.pts k, ∀ b ∈ X.pts k, a ≠ b → c < √(X.mult k a) →
        c < √(X.mult k b) →
          Disjoint (closedDisc k (X.mult k a) (-c) a) (closedDisc k (X.mult k b) (-c) b) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |M| ^ 2 + (|M| + 1) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (8 * D) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηD : η * D = 1 / 8 := by rw [hη]; field_simp
  obtain ⟨b, hb0, hb⟩ := localNormSq_le_add hη0
  refine ⟨b + 1, by linarith, fun X ⟨k₁, hint⟩ ↦ ⟨max k₁ 1, fun k hk a ha a' ha' hne _ _ ↦ ?_⟩⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  refine disjoint_left.2 fun w hw hw' ↦ ?_
  have htd : (translate k w 1).natDegree ≤ k := natDegree_translate_le _ _ _
  have htn : polyNorm k (translate k w 1) = 1 := by
    rw [polyNorm_translate (by simp), polyNorm_one]
  obtain ⟨p, hpd, hpn, hpa, hqa⟩ :=
    (hint k (le_trans (le_max_left _ _) hk)).exists_localCoeffSq_eq_zero ha ha' hne htd
  rw [htn, mul_one] at hpn
  have hqd : (translate k w 1 - p).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le htd hpd)
  have hqn : polyNorm k (translate k w 1 - p) ≤ |M| + 1 := by
    have hneg : polyNorm k (-p) = polyNorm k p := by simp [polyNorm, density]
    have := polyNorm_add_le htd (q := -p) (by rwa [natDegree_neg])
    rw [← sub_eq_add_neg, hneg, htn] at this
    linarith
  have h1 := localNormSq_le_of_localCoeffSq_eq_zero hk1 hη0.le hpd (hb k _ p hpd a) hpa hw hpn
  have h2 := localNormSq_le_of_localCoeffSq_eq_zero hk1 hη0.le hqd (hb k _ _ hqd a') hqa hw' hqn
  have h3 := localNormSq_le_two_mul_add hpd htd w (1 / √k)
  have h4 := half_lt_localNormSq_translate_one hk1 w
  rw [hD] at hηD
  linarith only [h1, h2, h3, h4, hηD]

end MultSampling
