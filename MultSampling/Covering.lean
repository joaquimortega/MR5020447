/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Space

/-!
# Coverings of the sphere by small discs

If small discs cover the sphere, two of them have an intersection of a size comparable to the
smaller radius. This replaces Lemma 2.1 of Borichev, Hartmann, Kellay, Massaneda (reference [8] of
the paper) in the proof of Corollary 5 and in the Final Remark.

## Main results

* `exists_triple`: three discs of the covering have a common point.
* `exists_closer_point`: a common point of two discs whose centres are seen from it at an angle of
  at most `2π/3` can be moved towards both centres.
* `exists_deep_pair`: two discs of the covering have a common point well inside both.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-! ### Angles -/

/-- `Re(z w̄) = |z| |w| Re(e^{i arg z} e^{-i arg w})`. -/
private lemma re_mul_conj_eq (z w : ℂ) : (z * conj w).re = ‖z‖ * ‖w‖ *
    (Complex.exp (z.arg * Complex.I) * conj (Complex.exp (w.arg * Complex.I))).re := by
  rw [← Complex.re_ofReal_mul]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  congr 1
  ring

/-- `|e^{ix}|² = 1`. -/
private lemma normSq_exp_ofReal_mul_I (x : ℝ) :
    Complex.normSq (Complex.exp (x * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Among three complex numbers there are two that form an angle of at most `2π/3`. -/
theorem exists_neg_half_le_re (z₁ z₂ z₃ : ℂ) :
    -(‖z₁‖ * ‖z₂‖) / 2 ≤ (z₁ * conj z₂).re ∨ -(‖z₁‖ * ‖z₃‖) / 2 ≤ (z₁ * conj z₃).re ∨
      -(‖z₂‖ * ‖z₃‖) / 2 ≤ (z₂ * conj z₃).re := by
  set u : ℂ → ℂ := fun z ↦ Complex.exp (z.arg * Complex.I)
  have hu : ∀ z, Complex.normSq (u z) = 1 := fun z ↦ normSq_exp_ofReal_mul_I _
  have key : ∀ z w, -1 / 2 ≤ (u z * conj (u w)).re → -(‖z‖ * ‖w‖) / 2 ≤ (z * conj w).re := by
    intro z w h
    rw [re_mul_conj_eq]
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
  refine Or.imp (key _ _) (Or.imp (key _ _) (key _ _)) ?_
  by_contra! h
  have h0 := Complex.normSq_nonneg (u z₁ + u z₂ + u z₃)
  rw [Complex.normSq_add, Complex.normSq_add, add_mul, Complex.add_re, hu, hu, hu] at h0
  linarith [h.1, h.2.1, h.2.2]

/-- For two complex numbers that form an angle of at most `2π/3` there is a unit vector at an angle
of at most `π/3` with both. -/
private lemma exists_unit_le_re (A B : ℂ) (h : -(‖A‖ * ‖B‖) / 2 ≤ (A * conj B).re) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖A‖ / 2 ≤ (A * conj u).re ∧ ‖B‖ / 2 ≤ (B * conj u).re := by
  set α := Complex.exp (A.arg * Complex.I)
  set β := Complex.exp (B.arg * Complex.I)
  have nα : Complex.normSq α = 1 := normSq_exp_ofReal_mul_I _
  have nβ : Complex.normSq β = 1 := normSq_exp_ofReal_mul_I _
  have eA : A = ‖A‖ * α := (Complex.norm_mul_exp_arg_mul_I A).symm
  have eB : B = ‖B‖ * β := (Complex.norm_mul_exp_arg_mul_I B).symm
  rcases eq_or_ne A 0 with rfl | hA
  · refine ⟨β, Complex.norm_exp_ofReal_mul_I _, by simp, ?_⟩
    conv_rhs => rw [eB]
    rw [mul_assoc, Complex.mul_conj, nβ, Complex.re_ofReal_mul, Complex.ofReal_one, Complex.one_re]
    linarith [norm_nonneg B]
  rcases eq_or_ne B 0 with rfl | hB
  · refine ⟨α, Complex.norm_exp_ofReal_mul_I _, ?_, by simp⟩
    conv_rhs => rw [eA]
    rw [mul_assoc, Complex.mul_conj, nα, Complex.re_ofReal_mul, Complex.ofReal_one, Complex.one_re]
    linarith [norm_nonneg A]
  have hαβ : -1 / 2 ≤ (α * conj β).re := by
    rw [re_mul_conj_eq] at h
    refine le_of_mul_le_mul_left ?_ (mul_pos (norm_pos_iff.2 hA) (norm_pos_iff.2 hB))
    linarith
  -- the direction of `u` is that of `α + β`
  set v := α + β with hv
  have hv2 : ‖v‖ ^ 2 = 2 + 2 * (α * conj β).re := by
    rw [← Complex.normSq_eq_norm_sq, hv, Complex.normSq_add, nα, nβ]
    ring
  have hv1 : 1 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have hv0 : ‖v‖ ≠ 0 := by positivity
  have hα : (α * conj v).re = ‖v‖ ^ 2 / 2 := by
    rw [hv2, hv, map_add, mul_add, Complex.add_re, Complex.mul_conj, nα, Complex.ofReal_one,
      Complex.one_re]
    ring
  have hβ : (β * conj v).re = ‖v‖ ^ 2 / 2 := by
    have e : (β * conj α).re = (α * conj β).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
    rw [hv2, hv, map_add, mul_add, Complex.add_re, Complex.mul_conj β, nβ, Complex.ofReal_one,
      Complex.one_re, e]
    ring
  have key : ∀ C γ : ℂ, C = ‖C‖ * γ → (γ * conj v).re = ‖v‖ ^ 2 / 2 →
      ‖C‖ / 2 ≤ (C * conj (v / (‖v‖ : ℂ))).re := by
    intro C γ eC hγ
    have e : C * conj (v / (‖v‖ : ℂ)) = ((‖C‖ / ‖v‖ : ℝ) : ℂ) * (γ * conj v) := by
      conv_lhs => rw [eC]
      rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_div]
      ring
    have e' : ‖C‖ / ‖v‖ * (‖v‖ ^ 2 / 2) = ‖C‖ * ‖v‖ / 2 := by field_simp
    rw [e, Complex.re_ofReal_mul, hγ, e']
    linarith [le_mul_of_one_le_right (norm_nonneg C) hv1]
  exact ⟨v / (‖v‖ : ℂ), by rw [norm_div, Complex.norm_real, norm_norm, div_self hv0],
    key A α eA hα, key B β eB hβ⟩

/-! ### The distance to `0` and the circles -/

/-- The distance `sin α` of `z` to `0`. -/
private lemma chordalDist_zero_right (z : ℂ) : chordalDist z 0 = ‖z‖ / √(1 + ‖z‖ ^ 2) := by
  simp [chordalDist]

/-- The number `cos α` if `sin α` is the distance of `z` to `0`. -/
private lemma sqrt_one_sub_chordalDist_zero_sq (z : ℂ) :
    √(1 - chordalDist z 0 ^ 2) = 1 / √(1 + ‖z‖ ^ 2) := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [chordalDist_zero_right, div_pow, Real.sq_sqrt h.le, one_sub_div h.ne', add_sub_cancel_right,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- `|v| = R / √(1 - R²)` is the circle of radius `R` and centre `0`. -/
private lemma chordalDist_zero_of_norm_eq {v : ℂ} {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1)
    (hv : ‖v‖ = R / √(1 - R ^ 2)) : chordalDist v 0 = R := by
  have h2 : 0 < 1 - R ^ 2 := by nlinarith
  rw [← pow_left_inj₀ (chordalDist_nonneg _ _) h0 two_ne_zero, chordalDist_sq_eq, sub_zero, hv,
    norm_zero, div_pow, Real.sq_sqrt h2.le]
  field_simp
  ring

/-- `φ_a` sends `a` to `0`. -/
private lemma chordalDist_mobius_zero {a z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    chordalDist (mobius a z) 0 = chordalDist z a := by
  have h := chordalDist_mobius (a := a) (z := z) (w := a) hz
    (one_add_conj_mul_ne_zero_of_chordalDist_lt_one (by simp))
  rwa [mobius_self] at h

/-- The points `φ_a(v)` with `|v| = R / √(1 - R²)` are on the circle of radius `R` and
centre `a`. -/
private lemma chordalDist_mobius_circle {a v : ℂ} {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1)
    (hv : ‖v‖ = R / √(1 - R ^ 2)) (hp : 1 + conj a * v ≠ 0) :
    chordalDist (mobius a v) a = R := by
  rw [← chordalDist_mobius_zero (one_add_conj_mul_mobius_ne_zero hp), mobius_mobius hp,
    chordalDist_zero_of_norm_eq h0 h1 hv]

/-- Every point of the circle of radius `R < 1` and centre `a` is `φ_a(v)` with
`|v| = R / √(1 - R²)`. -/
private lemma exists_mobius_eq_of_chordalDist_eq {a w : ℂ} {R : ℝ} (h1 : R < 1)
    (hw : chordalDist w a = R) :
    ∃ v : ℂ, ‖v‖ = R / √(1 - R ^ 2) ∧ mobius a v = w := by
  have h0 : 0 ≤ R := hw ▸ chordalDist_nonneg _ _
  have h2 : 0 < 1 - R ^ 2 := by nlinarith
  have hp := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (a := a) (z := w) (hw ▸ h1)
  refine ⟨mobius a w, ?_, mobius_mobius hp⟩
  have h3 := chordalDist_sq_eq_mobius hp
  rw [hw, eq_div_iff (by positivity)] at h3
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, div_pow, Real.sq_sqrt h2.le,
    eq_div_iff h2.ne']
  linarith

/-- A parametrization of the circle of radius `R` and centre `a`, for a small disc around `a` that
contains `0`. -/
private lemma exists_circle_param {a : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 8)
    (ha : chordalDist 0 a < 1 / 8) : ∃ γ : ℝ → ℂ, Continuous γ ∧
      (∀ θ, chordalDist (γ θ) a = R) ∧ ∀ w, chordalDist w a = R → ∃ θ, γ θ = w := by
  have hR1 : R < 1 := by linarith
  have h2 : 0 < 1 - R ^ 2 := by nlinarith
  have han : ‖a‖ < 1 / 7 := by
    have h := pow_lt_pow_left₀ ha (chordalDist_nonneg _ _) two_ne_zero
    rw [chordalDist_comm, chordalDist_sq_eq, sub_zero, norm_zero, div_lt_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg a]
  set ρ := R / √(1 - R ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ7 : ρ < 1 / 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hρ, div_pow, Real.sq_sqrt h2.le, div_lt_iff₀ h2]
    nlinarith
  set v : ℝ → ℂ := fun θ ↦ ρ * Complex.exp (θ * Complex.I) with hv
  have hvn : ∀ θ, ‖v θ‖ = ρ := fun θ ↦ by
    simp [hv, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ0]
  have hp : ∀ θ, 1 + conj a * v θ ≠ 0 := by
    intro θ h
    have h1 : ‖conj a * v θ‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj, hvn] at h1
    nlinarith [norm_nonneg a]
  refine ⟨fun θ ↦ mobius a (v θ), Continuous.div (by fun_prop) (by fun_prop) hp,
    fun θ ↦ chordalDist_mobius_circle hR0 hR1 (hvn θ) (hp θ), fun w hw ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_mobius_eq_of_chordalDist_eq hR1 hw
  exact ⟨u.arg, by simp only [hv, hρ, ← hu, Complex.norm_mul_exp_arg_mul_I]⟩

/-! ### Three discs with a common point -/

/-- If open discs of radius at most `1/8` cover the plane, either three of the closed discs have a
common point, or one of the circles is contained in another disc. -/
theorem exists_triple_or_circle_subset {Λ : Finset ℂ} {R : ℂ → ℝ}
    (hR : ∀ a ∈ Λ, 0 < R a ∧ R a ≤ 1 / 8) (hc : ⋃ a ∈ Λ, chordalBall a (R a) = univ) :
    (∃ a ∈ Λ, ∃ b ∈ Λ, ∃ b' ∈ Λ, a ≠ b ∧ a ≠ b' ∧ b ≠ b' ∧ ∃ w, chordalDist w a ≤ R a ∧
      chordalDist w b ≤ R b ∧ chordalDist w b' ≤ R b') ∨
    ∃ a ∈ Λ, ∃ b ∈ Λ, a ≠ b ∧ ∀ w, chordalDist w a = R a → chordalDist w b < R b := by
  have hcov : ∀ z, ∃ b ∈ Λ, chordalDist z b < R b := fun z ↦ by
    simpa using (hc ▸ mem_univ z : z ∈ ⋃ a ∈ Λ, chordalBall a (R a))
  obtain ⟨a, ha, h0a⟩ := hcov 0
  obtain ⟨γ, hγc, hγa, hγs⟩ := exists_circle_param (hR a ha).1.le (hR a ha).2
    (h0a.trans_le (hR a ha).2)
  -- the parts of the circle of `a` in the other discs
  set U : ℂ → Set ℝ := fun b ↦ γ ⁻¹' chordalBall b (R b)
  have hUo : ∀ b, IsOpen (U b) := fun b ↦ (isOpen_chordalBall _ _).preimage hγc
  have hcov' : ∀ θ, ∃ b ∈ Λ.erase a, θ ∈ U b := fun θ ↦ by
    obtain ⟨b, hb, hθ⟩ := hcov (γ θ)
    refine ⟨b, Finset.mem_erase.2 ⟨?_, hb⟩, hθ⟩
    rintro rfl
    exact (hγa θ).not_lt hθ
  obtain ⟨b, hb, hθb⟩ := hcov' 0
  obtain ⟨hba, hbΛ⟩ := Finset.mem_erase.1 hb
  by_cases hall : U b = univ
  · refine Or.inr ⟨a, ha, b, hbΛ, hba.symm, fun w hw ↦ ?_⟩
    obtain ⟨θ, rfl⟩ := hγs w hw
    exact (hall ▸ mem_univ θ : θ ∈ U b)
  left
  set V := ⋃ b' ∈ (Λ.erase a).erase b, U b'
  have hUV : univ ⊆ U b ∪ V := by
    intro θ _
    obtain ⟨b', hb', hθ⟩ := hcov' θ
    rcases eq_or_ne b' b with rfl | h
    · exact Or.inl hθ
    · exact Or.inr (mem_iUnion₂.2 ⟨b', Finset.mem_erase.2 ⟨h, hb'⟩, hθ⟩)
  obtain ⟨θ₁, hθ₁⟩ := (ne_univ_iff_exists_notMem _).1 hall
  obtain ⟨θ, -, hθU, hθV⟩ := isPreconnected_univ (U b) V (hUo b)
    (isOpen_biUnion fun b' _ ↦ hUo b') hUV
    ⟨0, mem_univ _, hθb⟩ ⟨θ₁, mem_univ _, (hUV (mem_univ θ₁)).resolve_left hθ₁⟩
  obtain ⟨b', hb', hθ'⟩ := mem_iUnion₂.1 hθV
  simp only [Finset.mem_erase] at hb'
  exact ⟨a, ha, b, hbΛ, b', hb'.2.2, hba.symm, hb'.2.1.symm, hb'.1.symm, γ θ, (hγa θ).le,
    le_of_lt hθU, le_of_lt hθ'⟩

/-- For all `W`, `1 + ā W e^{iε} ≠ 0` for the small `ε ≠ 0`. -/
private lemma eventually_one_add_conj_mul_exp_ne_zero (a W : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, 1 + conj a * (W * Complex.exp (ε * Complex.I)) ≠ 0 := by
  by_cases h : 1 + conj a * W = 0
  · have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ∈ Ioo (-1 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε hε0 h2
    have h3 : Complex.exp (ε * Complex.I) = 1 := by
      linear_combination (Complex.exp (ε * Complex.I)) * h - h2
    have h4 : Real.sin ε = 0 := by
      simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h3
    refine hε0 ((Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 h4)
    · linarith [hε.1, Real.pi_gt_three]
    · linarith [hε.2, Real.pi_gt_three]
  · refine eventually_nhdsWithin_of_eventually_nhds (ContinuousAt.eventually_ne ?_ ?_)
    · fun_prop
    · simpa using h

/-- The number `sin (α + β) = sin α cos β + cos α sin β`, where `sin α`, `sin β` are the distances
of `Z` and `B` to `0`. -/
private lemma chordalDist_zero_mul_sqrt_add (Z B : ℂ) :
    chordalDist Z 0 * √(1 - chordalDist B 0 ^ 2) + chordalDist B 0 * √(1 - chordalDist Z 0 ^ 2) =
      (‖Z‖ + ‖B‖) / (√(1 + ‖Z‖ ^ 2) * √(1 + ‖B‖ ^ 2)) := by
  rw [sqrt_one_sub_chordalDist_zero_sq, sqrt_one_sub_chordalDist_zero_sq, chordalDist_zero_right,
    chordalDist_zero_right]
  ring

/-- The triangle inequality through `0`, in the sharp spherical form
`sin (α + β) = sin α cos β + cos α sin β`. -/
private lemma chordalDist_le_add_of_zero (Z B : ℂ) :
    chordalDist Z B ≤ chordalDist Z 0 * √(1 - chordalDist B 0 ^ 2) +
      chordalDist B 0 * √(1 - chordalDist Z 0 ^ 2) := by
  rw [chordalDist_zero_mul_sqrt_add]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)

/-- The point `W` of a circle of centre `0` opposite to `B`: there is equality in
`chordalDist_le_add_of_zero`. -/
private lemma exists_chordalDist_eq_add (B : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ W : ℂ, ‖W‖ = ρ ∧
    chordalDist W B = chordalDist W 0 * √(1 - chordalDist B 0 ^ 2) +
      chordalDist B 0 * √(1 - chordalDist W 0 ^ 2) := by
  set u := Complex.exp (B.arg * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hW : ‖-(ρ : ℂ) * u‖ = ρ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ, hu1, mul_one]
  refine ⟨-(ρ : ℂ) * u, hW, ?_⟩
  have h : -(ρ : ℂ) * u - B = -((ρ + ‖B‖ : ℝ) : ℂ) * u := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I B, ← hu]
    push_cast
    ring
  rw [chordalDist_zero_mul_sqrt_add, chordalDist, h, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), hu1, mul_one, hW]

/-- The function `x ↦ x √(1 - s²) + s √(1 - x²)` increases on `[0, 1/8]` if `s ≤ 1/4`. -/
private lemma sinAdd_lt {s x t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) (hx : 0 ≤ x) (hxt : x < t)
    (ht : t ≤ 1 / 8) :
    x * √(1 - s ^ 2) + s * √(1 - x ^ 2) < t * √(1 - s ^ 2) + s * √(1 - t ^ 2) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 4 → 9 / 10 ≤ √(1 - y ^ 2) := fun y h0 h1 ↦
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp := h x hx (by linarith)
  have hq := h t (by linarith) (by linarith)
  have hr := h s hs0 hs
  have hp2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hpq : √(1 - x ^ 2) - √(1 - t ^ 2) ≤ t - x := by
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_right hlt
      (show 0 < √(1 - x ^ 2) + √(1 - t ^ 2) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hpq hs0]

/-- If the circle of radius `t` and centre `a` is in the disc `D(b, r)`, all the points `W` of the
circle `φ_a({w : d(w, a) = t})` of centre `0` are at distance at most `r` from `φ_a(b)`, also the
pole of `φ_a`, by continuity. -/
private lemma chordalDist_mobius_le_of_circle {a b W : ℂ} {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : ∀ w, chordalDist w a = t → chordalDist w b < r) (hb : 1 + conj a * b ≠ 0)
    (hW : ‖W‖ = t / √(1 - t ^ 2)) : chordalDist W (mobius a b) ≤ r := by
  have hcont : Tendsto (fun ε : ℝ ↦ chordalDist (W * Complex.exp (ε * Complex.I)) (mobius a b))
      (𝓝[≠] 0) (𝓝 (chordalDist W (mobius a b))) := by
    have : Continuous fun ε : ℝ ↦ chordalDist (W * Complex.exp (ε * Complex.I)) (mobius a b) :=
      continuous_chordalDist.comp ((by fun_prop : Continuous fun ε : ℝ ↦
        W * Complex.exp (ε * Complex.I)).prodMk continuous_const)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [eventually_one_add_conj_mul_exp_ne_zero a W] with ε hε
  have h3 := chordalDist_mobius hε (one_add_conj_mul_mobius_ne_zero hb)
  rw [mobius_mobius hb] at h3
  rw [← h3]
  refine (h _ (chordalDist_mobius_circle ht0 ht1 ?_ hε)).le
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hW]

/-- A small disc whose circle is inside another small disc is inside that disc. -/
private lemma chordalBall_subset_of_circle {a b : ℂ} {t r : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8)
    (hr : r ≤ 1 / 8) (h : ∀ w, chordalDist w a = t → chordalDist w b < r) :
    chordalBall a t ⊆ chordalBall b r := by
  have ht1 : t < 1 := by linarith
  set ρ := t / √(1 - t ^ 2)
  have hρ0 : 0 ≤ ρ := by positivity
  -- the distance of the centres, from a point of the circle that is not the image of the pole
  have hs : chordalDist b a ≤ 1 / 4 := by
    obtain ⟨ε, hε⟩ := (eventually_one_add_conj_mul_exp_ne_zero a ρ).exists
    have hw := chordalDist_mobius_circle ht0 ht1
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg hρ0]) hε
    have h1 := chordalDist_triangle b (mobius a (ρ * Complex.exp (ε * Complex.I))) a
    rw [chordalDist_comm b (mobius _ _), hw] at h1
    linarith [h _ hw]
  have hb := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (a := a) (z := b) (by linarith)
  obtain ⟨W, hW, hWB⟩ := exists_chordalDist_eq_add (mobius a b) hρ0
  have hWr := chordalDist_mobius_le_of_circle ht0 ht1 h hb hW
  rw [hWB, chordalDist_zero_of_norm_eq ht0 ht1 hW, chordalDist_mobius_zero hb] at hWr
  intro z (hz : chordalDist z a < t)
  have hpz := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (hz.trans ht1)
  have h4 := chordalDist_le_add_of_zero (mobius a z) (mobius a b)
  rw [chordalDist_mobius hpz hb, chordalDist_mobius_zero hpz, chordalDist_mobius_zero hb] at h4
  exact h4.trans_lt ((sinAdd_lt (chordalDist_nonneg _ _) hs (chordalDist_nonneg _ _) hz
    ht).trans_le hWr)

/-- Three discs of a covering of the plane by small discs have a common point (used without proof in
the proof of Corollary 5). -/
theorem exists_triple {Λ : Finset ℂ} {R : ℂ → ℝ}
    (hR : ∀ a ∈ Λ, 0 < R a ∧ R a ≤ 1 / 8) (hc : ⋃ a ∈ Λ, chordalBall a (R a) = univ) :
    ∃ a ∈ Λ, ∃ b ∈ Λ, ∃ b' ∈ Λ, a ≠ b ∧ a ≠ b' ∧ b ≠ b' ∧ ∃ w, chordalDist w a ≤ R a ∧
      chordalDist w b ≤ R b ∧ chordalDist w b' ≤ R b' := by
  classical
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    rcases exists_triple_or_circle_subset hR hc with h | ⟨a, ha, b, hb, hab, hcirc⟩
    · exact h
    have hsub := chordalBall_subset_of_circle (hR a ha).1.le (hR a ha).2 (hR b hb).2 hcirc
    have hc' : ⋃ c ∈ Λ.erase a, chordalBall c (R c) = univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      have : z ∈ ⋃ c ∈ Λ, chordalBall c (R c) := hc ▸ mem_univ _
      obtain ⟨c, hcΛ, hz⟩ := mem_iUnion₂.1 this
      rcases eq_or_ne c a with rfl | hca
      · exact mem_iUnion₂.2 ⟨b, Finset.mem_erase.2 ⟨hab.symm, hb⟩, hsub hz⟩
      · exact mem_iUnion₂.2 ⟨c, Finset.mem_erase.2 ⟨hca, hcΛ⟩, hz⟩
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := ih (Λ.erase a) (Finset.erase_ssubset ha)
      (fun c hc ↦ hR c (Finset.mem_of_mem_erase hc)) hc'
    exact ⟨x, Finset.mem_of_mem_erase hx, y, Finset.mem_of_mem_erase hy, z,
      Finset.mem_of_mem_erase hz, h⟩

/-! ### Two discs with a common point well inside both -/

/-- The distance from `ρu` to `A` if `u` is at an angle of at most `π/3` with `A`. -/
private lemma chordalDist_smul_unit_le {A u : ℂ} {ρ s τ : ℝ} (hu : ‖u‖ = 1)
    (hAu : ‖A‖ / 2 ≤ (A * conj u).re) (hρ0 : 0 < ρ) (hρτ : ρ ≤ τ) (hρ9 : 9 / 10 * τ ≤ ρ)
    (hs : chordalDist A 0 ≤ s) (hs8 : s ≤ 1 / 8) :
    chordalDist (ρ * u) A ≤ max (s - τ / 8) (5 * τ) := by
  have hWn : ‖(ρ : ℂ) * u‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hu, mul_one]
  rcases lt_or_ge ‖A‖ (4 * ρ) with h | h
  · refine le_max_of_le_right ((chordalDist_le_norm _ _).trans ((norm_sub_le _ _).trans ?_))
    linarith
  refine le_max_of_le_left ?_
  have h1 : 0 < 1 + ‖A‖ ^ 2 := by positivity
  set s₀ := chordalDist A 0 with hs₀
  have hs₀0 : 0 ≤ s₀ := chordalDist_nonneg _ _
  have hsq : s₀ ^ 2 = ‖A‖ ^ 2 / (1 + ‖A‖ ^ 2) := by
    rw [hs₀, chordalDist_zero_right, div_pow, Real.sq_sqrt h1.le]
  have hroot : 99 / 100 ≤ 1 / √(1 + ‖A‖ ^ 2) := by
    rw [← sqrt_one_sub_chordalDist_zero_sq]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hfac : 99 / 100 * s₀ ≤ ‖A‖ / (1 + ‖A‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hroot hs₀0).trans_eq ?_
    rw [hs₀, chordalDist_zero_right, div_mul_div_comm, one_mul, Real.mul_self_sqrt h1.le]
  have hA : 99 / 100 * ‖A‖ ≤ s₀ := by
    rw [hs₀, chordalDist_zero_right, div_eq_mul_one_div ‖A‖, mul_comm ‖A‖]
    exact mul_le_mul_of_nonneg_right hroot (norm_nonneg _)
  have hnum : ‖(ρ : ℂ) * u - A‖ ^ 2 ≤ ‖A‖ ^ 2 - ρ * ‖A‖ + ρ ^ 2 := by
    have e : (ρ : ℂ) * u * conj A = (ρ : ℂ) * conj (A * conj u) := by
      rw [map_mul, Complex.conj_conj]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hWn, e, Complex.re_ofReal_mul, Complex.conj_re]
    linarith [mul_le_mul_of_nonneg_left hAu hρ0.le]
  have hd : chordalDist (ρ * u) A ^ 2 ≤ (s₀ - 3 / 10 * ρ) ^ 2 := by
    have h2 : chordalDist (ρ * u) A ^ 2 ≤ (‖A‖ ^ 2 - 3 / 4 * ρ * ‖A‖) / (1 + ‖A‖ ^ 2) := by
      rw [chordalDist_sq_eq, hWn]
      refine div_le_div₀ ?_ ?_ h1 ?_
      · nlinarith [norm_nonneg A]
      · nlinarith [mul_le_mul_of_nonneg_left h hρ0.le]
      · exact le_mul_of_one_le_left h1.le (le_add_of_nonneg_right (sq_nonneg _))
    rw [sub_div, ← hsq, mul_div_assoc] at h2
    nlinarith [mul_le_mul_of_nonneg_left hfac hρ0.le, mul_nonneg hρ0.le hs₀0]
  have h3 := (pow_le_pow_iff_left₀ (chordalDist_nonneg _ _) (by linarith) two_ne_zero).1 hd
  linarith

/-- Moving a common point of two discs towards both centres. -/
theorem exists_closer_point {a b w : ℂ} {s t τ : ℝ} (ha : chordalDist w a ≤ s)
    (hb : chordalDist w b ≤ t) (hs : s ≤ 1 / 8) (ht : t ≤ 1 / 8) (hτ : 0 < τ)
    (hab : -(‖mobius w a‖ * ‖mobius w b‖) / 2 ≤ (mobius w a * conj (mobius w b)).re) :
    ∃ w', chordalDist w' a ≤ max (s - τ / 8) (5 * τ) ∧
      chordalDist w' b ≤ max (t - τ / 8) (5 * τ) := by
  have hpa := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (a := w) (z := a)
    (by rw [chordalDist_comm]; linarith)
  have hpb := one_add_conj_mul_ne_zero_of_chordalDist_lt_one (a := w) (z := b)
    (by rw [chordalDist_comm]; linarith)
  obtain ⟨u, hu, huA, huB⟩ := exists_unit_le_re _ _ hab
  obtain ⟨ρ, hρ0, hρτ, hρ9, hp⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ τ ∧ 9 / 10 * τ ≤ ρ ∧
      1 + conj w * (ρ * u) ≠ 0 := by
    by_cases h0 : 1 + conj w * ((τ : ℂ) * u) = 0
    · refine ⟨9 / 10 * τ, by positivity, by linarith, le_rfl, fun h1 ↦ ?_⟩
      have : (1 : ℂ) = 0 := by
        push_cast at h1
        linear_combination 10 * h1 - 9 * h0
      exact one_ne_zero this
    · exact ⟨τ, hτ, le_rfl, by linarith, h0⟩
  have key : ∀ (c : ℂ) (r : ℝ), 1 + conj w * c ≠ 0 → chordalDist w c ≤ r → r ≤ 1 / 8 →
      ‖mobius w c‖ / 2 ≤ (mobius w c * conj u).re →
      chordalDist (mobius w (ρ * u)) c ≤ max (r - τ / 8) (5 * τ) := by
    intro c r hpc hcr hr hcu
    have h1 := chordalDist_mobius (a := w) hp (one_add_conj_mul_mobius_ne_zero hpc)
    rw [mobius_mobius hpc] at h1
    rw [h1]
    refine chordalDist_smul_unit_le hu hcu hρ0 hρτ hρ9 ?_ hr
    rwa [chordalDist_mobius_zero hpc, chordalDist_comm]
  exact ⟨mobius w (ρ * u), key a s hpa ha hs huA, key b t hpb hb ht huB⟩

/-- If small open discs cover the plane, two of them have a common point well inside both. -/
theorem exists_deep_pair {Λ : Finset ℂ} {R : ℂ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hR : ∀ a ∈ Λ, τ ≤ R a ∧ R a ≤ 1 / 8) (hc : ⋃ a ∈ Λ, chordalBall a (R a) = univ) :
    ∃ a ∈ Λ, ∃ b ∈ Λ, a ≠ b ∧ ∃ w, chordalDist w a ≤ max (R a - τ / 8) (5 * τ) ∧
      chordalDist w b ≤ max (R b - τ / 8) (5 * τ) := by
  obtain ⟨a, ha, b, hb, b', hb', hab, hab', hbb', w, hwa, hwb, hwb'⟩ :=
    exists_triple (fun c hc ↦ ⟨hτ.trans_le (hR c hc).1, (hR c hc).2⟩) hc
  have key : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → chordalDist w x ≤ R x → chordalDist w y ≤ R y →
      -(‖mobius w x‖ * ‖mobius w y‖) / 2 ≤ (mobius w x * conj (mobius w y)).re →
      ∃ a ∈ Λ, ∃ b ∈ Λ, a ≠ b ∧ ∃ w, chordalDist w a ≤ max (R a - τ / 8) (5 * τ) ∧
        chordalDist w b ≤ max (R b - τ / 8) (5 * τ) := fun x hx y hy hxy h1 h2 h ↦
    ⟨x, hx, y, hy, hxy,
      exists_closer_point h1 h2 (hR x hx).2 (hR y hy).2 hτ h⟩
  rcases exists_neg_half_le_re (mobius w a) (mobius w b) (mobius w b') with h | h | h
  · exact key a ha b hb hab hwa hwb h
  · exact key a ha b' hb' hab' hwa hwb' h
  · exact key b hb b' hb' hbb' hwb hwb' h

end MultSampling
