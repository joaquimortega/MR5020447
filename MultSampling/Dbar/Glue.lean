/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Laplacian

/-!
# The smooth interpolation of the proof of Theorem 3(b)

The local interpolating polynomials `q_a` are glued with cut-off functions of `√k d(z, a) - √m_a`.

## Main results

* `exists_cutoff`: the cut-off functions, with the bound of `∂̄` that gives (15).
* `exists_glue`: the function `F_k = ∑ q_a χ_a`, with the pointwise forms of (14) and (15).
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-- A smooth step from `1` to `0` between `t₁` and `t₂`, with bounded derivative. -/
private lemma exists_step {t₁ t₂ : ℝ} (h12 : t₁ < t₂) : ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ≤ t₁, η x = 1) ∧ (∀ x, t₂ ≤ x → η x = 0) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ x, |deriv η x| ≤ A := by
  have h0 : 0 < t₂ - t₁ := sub_pos.2 h12
  set η : ℝ → ℝ := fun x ↦ Real.smoothTransition ((t₂ - x) / (t₂ - t₁))
  have hs : ContDiff ℝ (⊤ : ℕ∞) η :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have h1 : ∀ x ≤ t₁, η x = 1 := fun x hx ↦ by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div h0]
    linarith
  have h2 : ∀ x, t₂ ≤ x → η x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  have hsupp : HasCompactSupport (deriv η) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := t₁) (b := t₂)) fun x hx ↦ ?_
    rcases not_and_or.1 hx with h | h
    · have he : η =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy using h1 y (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have he : η =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy using h2 y (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  obtain ⟨A, hA⟩ := hsupp.exists_bound_of_continuous (hs.continuous_deriv (mod_cast le_top))
  refine ⟨η, hs, fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h1, h2,
    max A 1, lt_max_of_lt_right one_pos, fun x ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hA x).trans (le_max_left _ _)

/-- Chain rule for `∂̄` with a real outer function: `∂̄(η ∘ f) = η'(f) ∂̄f`. -/
private lemma dbar_cplx_comp {η : ℝ → ℝ} {η' : ℝ} {f : ℂ → ℝ} {z : ℂ}
    (hη : HasDerivAt η η' (f z)) (hf : DifferentiableAt ℝ f z) :
    dbar (cplx fun w ↦ η (f w)) z = (η' : ℂ) * dbar (cplx f) z := by
  have h : fderiv ℝ (fun w ↦ η (f w)) z = η' • fderiv ℝ f z :=
    (hη.comp_hasFDerivAt z hf.hasFDerivAt).fderiv
  simp only [dbar, fderiv_cplx, h, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    _root_.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The cut-off: for `0 < t₁ < t₂` there is `A` such that for all `k`, `m`, `a` there is a
smooth `χ` with `χ = 1` for `√k d(z, a) ≤ √m + t₁`, `χ = 0` for `√k d(z, a) ≥ √m + t₂`, and
`(1 + |z|²) |∂̄χ| ≤ A √k`. -/
theorem exists_cutoff {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂) : ∃ A : ℝ, 0 < A ∧ ∀ k m : ℕ,
    ∀ a : ℂ, ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, √k * chordalDist z a ≤ √m + t₁ → χ z = 1) ∧
      (∀ z, √m + t₂ ≤ √k * chordalDist z a → χ z = 0) ∧
      ∀ z, (1 + ‖z‖ ^ 2) * ‖dbar (cplx χ) z‖ ≤ A * √k := by
  obtain ⟨η, hηs, hη01, hη1, hη0, A, hA0, hA⟩ := exists_step h12
  refine ⟨A, hA0, fun k m a ↦ ?_⟩
  set χ : ℂ → ℝ := fun z ↦ η (√k * chordalDist z a - √m)
  have hcont : Continuous fun z ↦ √k * chordalDist z a - √m :=
    (continuous_const.mul (continuous_chordalDist_left a)).sub continuous_const
  have hloc : ∀ z, √k * chordalDist z a - √m < t₁ → χ =ᶠ[𝓝 z] fun _ ↦ 1 := fun z hz ↦ by
    filter_upwards [hcont.continuousAt.eventually_lt_const hz] with w hw
    exact hη1 _ hw.le
  have hne : ∀ z, t₁ ≤ √k * chordalDist z a - √m → z ≠ a := fun z hz h ↦ by
    rw [h, chordalDist_self, mul_zero] at hz
    linarith [Real.sqrt_nonneg m]
  refine ⟨χ, contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ hη01 _, fun z hz ↦ hη1 _ (by linarith),
    fun z hz ↦ hη0 _ (by linarith), fun z ↦ ?_⟩
  · rcases lt_or_ge (√k * chordalDist z a - √m) t₁ with hz | hz
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc z hz)
    · exact hηs.contDiffAt.comp z
        ((contDiffAt_const.mul (contDiffAt_chordalDist (hne z hz))).sub contDiffAt_const)
  rcases lt_or_ge (√k * chordalDist z a - √m) t₁ with hz | hz
  · have he : cplx χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [hloc z hz] with w hw
      rw [cplx_apply, hw, Complex.ofReal_one]
    rw [dbar_congr he, dbar_const, norm_zero, mul_zero]
    positivity
  set x : ℝ := √k * chordalDist z a - √m
  have hx : HasDerivAt (fun s ↦ √k * s - √m) (√k * 1) (chordalDist z a) :=
    ((hasDerivAt_id _).const_mul √k).sub_const √m
  have hη : HasDerivAt (fun s ↦ η (√k * s - √m)) (deriv η x * (√k * 1)) (chordalDist z a) :=
    HasDerivAt.comp (h₂ := η) _ (hηs.differentiable (by simp) x).hasDerivAt hx
  have hdbar : dbar (cplx χ) z = _ := dbar_cplx_comp (η := fun s ↦ η (√k * s - √m)) hη
    ((contDiffAt_chordalDist (hne z hz)).differentiableAt (by simp))
  rw [hdbar, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_one,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_dbar_chordalDist (hne z hz)]
  calc (1 + ‖z‖ ^ 2) * (|deriv η x| * √k * (‖chordalCoh z a‖ / (2 * (1 + ‖z‖ ^ 2))))
      = |deriv η x| * ‖chordalCoh z a‖ * √k / 2 := by field_simp
    _ ≤ A * 1 * √k / 2 := by gcongr; exacts [hA x, norm_chordalCoh_le_one z a]
    _ ≤ A * √k := by linarith [mul_nonneg hA0.le (Real.sqrt_nonneg k)]

/-- `∂̄ ∑ q_a f_a = ∑ q_a ∂̄f_a` for polynomials `q_a`. -/
private lemma dbar_sum_eval_mul (Λ : Finset ℂ) (q : ℂ → ℂ[X]) {f : ℂ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) z) :
    dbar (fun w ↦ ∑ a ∈ Λ, (q a).eval w * f a w) z = ∑ a ∈ Λ, (q a).eval z * dbar (f a) z := by
  have hq : ∀ a, DifferentiableAt ℝ (fun w ↦ (q a).eval w) z := fun a ↦
    ((q a).differentiable z).restrictScalars ℝ
  rw [dbar_eq_conjWirtingerDeriv,
    TauCeti.conjWirtingerDeriv_fun_sum fun a _ ↦ (hq a).fun_mul (hf a), _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← dbar_eq_conjWirtingerDeriv, dbar_mul (hq a) (hf a),
    dbar_eq_zero_of_differentiableAt ((q a).differentiable z), zero_mul, zero_add]

/-- If at most one of the numbers `c a`, `a ∈ Λ`, is not zero, and `|c a|² ≤ B`, then
`|∑ q_a(z) c_a|² / (1 + |z|²)^k ≤ B ∑ |q_a(z)|² / (1 + |z|²)^k`. -/
private lemma norm_sum_eval_mul_sq_le (k : ℕ) {Λ : Finset ℂ} (q : ℂ → ℂ[X]) {c : ℂ → ℂ} (z : ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ a ∈ Λ, ‖c a‖ ^ 2 ≤ B)
    (h : ∀ a ∈ Λ, ∀ b ∈ Λ, c a ≠ 0 → c b ≠ 0 → b = a) :
    ‖∑ a ∈ Λ, (q a).eval z * c a‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤ B * ∑ a ∈ Λ, density k (q a) z := by
  have hsum : 0 ≤ ∑ a ∈ Λ, density k (q a) z := Finset.sum_nonneg fun a _ ↦ density_nonneg k _ z
  by_cases h0 : ∃ a ∈ Λ, c a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := h0
    rw [Finset.sum_eq_single a (fun b hb hba ↦ by
      rw [by_contra fun hb0 ↦ hba (h a ha b hb ha0 hb0), mul_zero]) fun h ↦ (h ha).elim]
    calc ‖(q a).eval z * c a‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k = ‖c a‖ ^ 2 * density k (q a) z := by
          rw [norm_mul, density]
          ring
      _ ≤ B * ∑ a ∈ Λ, density k (q a) z :=
          mul_le_mul (hc a ha) (Finset.single_le_sum (fun b _ ↦ density_nonneg k (q b) z) ha)
            (density_nonneg k _ z) hB
  · push Not at h0
    rw [Finset.sum_eq_zero fun a ha ↦ by rw [h0 a ha, mul_zero], norm_zero, zero_pow two_ne_zero,
      zero_div]
    positivity

/-- The function `F_k = ∑ q_a χ_a`: it is `q_a` near `a ∈ Λ`, and the pointwise estimates of (14)
and (15) hold. The `q a` are the local interpolating polynomials. -/
theorem exists_glue {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (Λ : Finset ℂ) (m : ℂ → ℕ)
    (q : ℂ → ℂ[X]),
      (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → Disjoint (openDisc k (m a) c a) (openDisc k (m b) c b)) →
      ∃ F : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
        (∀ a ∈ Λ, ∀ z, √k * chordalDist z a ≤ √(m a) + 2 * c / 3 → F z = (q a).eval z) ∧
        (∀ z, dbar F z ≠ 0 → ∀ a ∈ Λ, √(m a) + 2 * c / 3 ≤ √k * chordalDist z a) ∧
        (∀ z, ‖F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤ ∑ a ∈ Λ, density k (q a) z) ∧
        ∀ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤
          A * k * ∑ a ∈ Λ, density k (q a) z := by
  obtain ⟨A, hA0, hcut⟩ := exists_cutoff (t₁ := 2 * c / 3) (t₂ := 5 * c / 6)
    (by positivity) (by linarith)
  refine ⟨A ^ 2, by positivity, fun k Λ m q hdisj ↦ ?_⟩
  choose χ hχs hχ01 hχ1 hχ0 hχd using fun a ↦ hcut k (m a) a
  have hcs a : ContDiff ℝ (⊤ : ℕ∞) (cplx (χ a)) := contDiff_cplx (hχs a)
  have hcont a : Continuous fun z ↦ √k * chordalDist z a :=
    continuous_const.mul (continuous_chordalDist_left a)
  -- at each point at most one of the numbers `χ_a(z)`, and of the `∂̄χ_a(z)`, is not zero
  have hone : ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ z, √k * chordalDist z a ≤ √(m a) + 5 * c / 6 →
      √k * chordalDist z b ≤ √(m b) + 5 * c / 6 → b = a := fun a ha b hb z hza hzb ↦
    by_contra fun hba ↦ Set.disjoint_left.1 (hdisj a ha b hb (Ne.symm hba))
      (show √k * chordalDist z a < √(m a) + c by linarith)
      (show √k * chordalDist z b < √(m b) + c by linarith)
  have hsupp : ∀ a z, cplx (χ a) z ≠ 0 → √k * chordalDist z a ≤ √(m a) + 5 * c / 6 :=
    fun a z h ↦ le_of_not_ge fun h' ↦ h (by rw [cplx_apply, hχ0 a z h', Complex.ofReal_zero])
  have hdsupp : ∀ a z, dbar (cplx (χ a)) z ≠ 0 → √k * chordalDist z a ≤ √(m a) + 5 * c / 6 := by
    refine fun a z h ↦ by_contra fun h' ↦ h ?_
    have he : cplx (χ a) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(hcont a).continuousAt.eventually_const_lt (not_le.1 h')] with w hw
      exact by_contra fun h0 ↦ (hsupp a w h0).not_gt hw
    rw [dbar_congr he, dbar_const]
  have hF1 : ∀ a ∈ Λ, ∀ z, √k * chordalDist z a ≤ √(m a) + 2 * c / 3 →
      ∑ b ∈ Λ, (q b).eval z * cplx (χ b) z = (q a).eval z := fun a ha z hz ↦ by
    rw [Finset.sum_eq_single a (fun b hb hba ↦ ?_) fun h ↦ (h ha).elim, cplx_apply, hχ1 a z hz,
      Complex.ofReal_one, mul_one]
    rw [by_contra fun h0 ↦ hba (hone a ha b hb z (by linarith) (hsupp b z h0)), mul_zero]
  refine ⟨fun z ↦ ∑ a ∈ Λ, (q a).eval z * cplx (χ a) z, ContDiff.sum fun a _ ↦
    (((q a).contDiff_aeval (𝕜 := ℂ) (⊤ : ℕ∞)).restrict_scalars ℝ).mul (hcs a), hF1,
    fun z hz a ha ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine le_of_not_gt fun h ↦ hz ?_
    have he : (fun w ↦ ∑ b ∈ Λ, (q b).eval w * cplx (χ b) w) =ᶠ[𝓝 z] fun w ↦ (q a).eval w := by
      filter_upwards [(hcont a).continuousAt.eventually_lt_const h] with w hw
      exact hF1 a ha w hw.le
    rw [dbar_congr he, dbar_eq_zero_of_differentiableAt ((q a).differentiable z)]
  · refine (norm_sum_eval_mul_sq_le k q z zero_le_one (fun a _ ↦ ?_) fun a ha b hb ha0 hb0 ↦
      hone a ha b hb z (hsupp a z ha0) (hsupp b z hb0)).trans_eq (one_mul _)
    rw [cplx_apply, Complex.norm_real, Real.norm_of_nonneg (hχ01 a z).1]
    exact pow_le_one₀ (hχ01 a z).1 (hχ01 a z).2
  · have h1 : 0 < (1 + ‖z‖ ^ 2) ^ 2 := by positivity
    rw [dbar_sum_eval_mul Λ q fun a ↦ (hcs a).differentiable (by simp) z, mul_div_assoc,
      ← le_div_iff₀' h1, mul_div_right_comm]
    refine norm_sum_eval_mul_sq_le k q z (by positivity) (fun a _ ↦ ?_) fun a ha b hb ha0 hb0 ↦
      hone a ha b hb z (hdsupp a z ha0) (hdsupp b z hb0)
    rw [le_div_iff₀' h1, ← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) (hχd a z) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

end MultSampling
