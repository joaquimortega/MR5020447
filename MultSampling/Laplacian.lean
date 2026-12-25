/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Space
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# The invariant Laplacian (Section 2)

`ddbar ψ` is `∂²ψ/∂z∂z̄`; the operator `Δψ` of the paper is the measure `ddbar ψ dm(z) / π`, and
`Δ̃ = (1 + |z|²)² ∂²/∂z∂z̄` is the invariant Laplacian.

## Main results

* `ddbar_comp_mobius`: the invariance of `Δ̃` under the rotations `φ_a`; `lemma7`.
* `ddbar_comp_chordalDist_sq`: the Laplacian of a function of `d(z, a)²`.
* `norm_dbar_chordalDist`: the modulus of `∂̄_z d(z, a)`, used for (15).
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {a : ℂ}

/-! ### The invariant Laplacian -/

/-- `Δφ = ν` for `φ = log(1 + |z|²)`: `∂∂̄φ = (1 + |z|²)^{-2}`. -/
theorem ddbar_log_one_add_norm_sq (z : ℂ) :
    ddbar (fun z ↦ Real.log (1 + ‖z‖ ^ 2)) z = 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≠ 0 := fun t ht ↦ by positivity
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 + t)) (‖z‖ ^ 2) :=
    (contDiffAt_const.add contDiffAt_id).log (h1 _ (sq_nonneg _))
  have hd : deriv (fun t : ℝ ↦ Real.log (1 + t)) = fun t ↦ (1 + t)⁻¹ := by
    funext t
    rw [deriv_comp_const_add, Real.deriv_log]
  have hd2 : deriv (fun t : ℝ ↦ (1 + t)⁻¹) (‖z‖ ^ 2) = -((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [deriv_comp_const_add (f := Inv.inv), deriv_inv]
  rw [ddbar_comp_norm_sq (F := fun t ↦ Real.log (1 + t)) hF, hd, hd2]
  have := h1 _ (sq_nonneg ‖z‖)
  field_simp
  ring

/-- The invariance of `Δ̃` under `φ_a`. -/
theorem ddbar_comp_mobius {u : ℂ → ℝ} {z : ℂ} (hz : 1 + conj a * z ≠ 0)
    (hu : ContDiffAt ℝ 2 u (mobius a z)) :
    (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun w ↦ u (mobius a w)) z =
      (1 + ‖mobius a z‖ ^ 2) ^ 2 * ddbar u (mobius a z) := by
  have han : AnalyticAt ℂ (mobius a) z :=
    (analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) hz
  have hder : HasDerivAt (mobius a) (-((1 + ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * z) ^ 2) z := by
    have h := ((hasDerivAt_id z).const_sub a).div
      (((hasDerivAt_id z).const_mul (conj a)).const_add 1) hz
    refine h.congr_deriv ?_
    simp only [id_eq]
    congr 1
    push_cast
    rw [← Complex.conj_mul']
    ring
  have h1 : (0 : ℝ) ≤ 1 + ‖a‖ ^ 2 := by positivity
  have h2 : ‖1 + conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [ddbar_comp_of_analyticAt hu han, hder.deriv, one_add_norm_mobius_sq hz, norm_div, norm_neg,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg h1]
  field_simp

/-- The function `log(1 + |z|²)` is of class `C²`. -/
theorem contDiff_log_one_add_norm_sq :
    ContDiff ℝ 2 fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ by positivity

/-- (10): `∂∂̄ log(1 + |φ_a|²) = (1 + |z|²)^{-2}` off the pole. -/
theorem ddbar_log_one_add_norm_mobius_sq {z : ℂ} (hz : 1 + conj a * z ≠ 0) :
    ddbar (fun z ↦ Real.log (1 + ‖mobius a z‖ ^ 2)) z = 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h := ddbar_comp_mobius (u := fun w ↦ Real.log (1 + ‖w‖ ^ 2)) hz
    contDiff_log_one_add_norm_sq.contDiffAt
  rw [ddbar_log_one_add_norm_sq] at h
  have h1 : (1 + ‖mobius a z‖ ^ 2) ≠ 0 := by positivity
  have h2 : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  rw [mul_one_div_cancel (pow_ne_zero 2 h1)] at h
  rw [eq_div_iff (pow_ne_zero 2 h2), mul_comm]
  exact h

/-- Lemma 7: `∫_{D(a, R)} Δ log(1 + |φ_a|²) = R²` for `R ≤ 1`. -/
theorem lemma7 (a : ℂ) {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    ∫ z in chordalBall a R, ddbar (fun z ↦ Real.log (1 + ‖mobius a z‖ ^ 2)) z / Real.pi =
      R ^ 2 := by
  have h : EqOn (fun z ↦ ddbar (fun z ↦ Real.log (1 + ‖mobius a z‖ ^ 2)) z / Real.pi)
      (fun z ↦ (ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2))).toReal • (1 : ℝ))
      (chordalBall a R) := fun z hz ↦ by
    have hz' := one_add_conj_mul_ne_zero_of_chordalDist_lt_one
      (lt_of_lt_of_le (mem_chordalBall.1 hz) hR1)
    simp only
    rw [ddbar_log_one_add_norm_mobius_sq hz', ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_one, div_div, mul_comm]
  rw [setIntegral_congr_fun (measurableSet_chordalBall a R) h,
    ← setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ (measurableSet_chordalBall a R),
    ← chordalMeasure, setIntegral_const, measureReal_def, chordalMeasure_chordalBall a hR hR1,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul, mul_one]

/-! ### Functions of the chordal distance -/

/-- The square of the chordal distance is positive off the diagonal. -/
theorem chordalDist_sq_pos {z : ℂ} (hz : z ≠ a) : 0 < chordalDist z a ^ 2 :=
  pow_pos ((chordalDist_nonneg z a).lt_of_ne' (mt chordalDist_eq_zero_iff.1 hz)) 2

/-- The square of the chordal distance is smooth. -/
theorem contDiff_chordalDist_sq (a : ℂ) : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ chordalDist z a ^ 2 := by
  simp_rw [chordalDist_sq_eq]
  refine ((contDiff_id.sub contDiff_const).norm_sq ℝ).div
    ((contDiff_const.add (contDiff_norm_sq ℝ)).mul contDiff_const) fun z ↦ ?_
  positivity

/-- The chordal distance is smooth off the diagonal. -/
theorem contDiffAt_chordalDist {z : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ chordalDist z a) z :=
  ((contDiff_chordalDist_sq a).contDiffAt.sqrt (chordalDist_sq_pos hz).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (Real.sqrt_sq (chordalDist_nonneg w a)).symm)

/-- The radial computation: `∂∂̄ h(|w|² / (1 + |w|²)) = g / (1 + |w|²)²`, where `g` is the
derivative of `s (1 - s) h'(s)` at `s = |w|² / (1 + |w|²)`. For `H(t) = h(t / (1 + t))` it is
`(t H'(t))' = g / (1 + t)²`. -/
private lemma ddbar_comp_div_one_add_norm_sq {h h' : ℝ → ℝ} {g : ℝ} {w : ℂ}
    (hh : ContDiffAt ℝ 2 h (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)))
    (hd : ∀ᶠ s in 𝓝 (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)), HasDerivAt h (h' s) s)
    (hd2 : HasDerivAt (fun s ↦ s * (1 - s) * h' s) g (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))) :
    ContDiffAt ℝ 2 (fun v : ℂ ↦ h (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))) w ∧
      ddbar (fun v : ℂ ↦ h (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))) w = g / (1 + ‖w‖ ^ 2) ^ 2 := by
  set t : ℝ := ‖w‖ ^ 2
  have h1 : 1 + t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖w‖)).ne'
  have hσ : ContDiffAt ℝ 2 (fun τ : ℝ ↦ τ / (1 + τ)) t :=
    contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) h1
  have hσd : ∀ τ : ℝ, 1 + τ ≠ 0 →
      HasDerivAt (fun τ : ℝ ↦ τ / (1 + τ)) (1 / (1 + τ) ^ 2) τ := fun τ hτ ↦ by
    refine ((hasDerivAt_id τ).div ((hasDerivAt_id τ).const_add 1) hτ).congr_deriv ?_
    simp only [id_eq]
    ring
  set H : ℝ → ℝ := fun τ ↦ h (τ / (1 + τ))
  have hHc : ContDiffAt ℝ 2 H t := hh.comp t hσ
  have hcomp : ContDiffAt ℝ 2 (fun v : ℂ ↦ H (‖v‖ ^ 2)) w :=
    ContDiffAt.comp (g := H) (f := fun v : ℂ ↦ ‖v‖ ^ 2) w hHc (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨hcomp, ?_⟩
  change ddbar (fun v : ℂ ↦ H (‖v‖ ^ 2)) w = _
  have hev : ∀ᶠ τ in 𝓝 t, τ * deriv H τ =
      (fun s ↦ s * (1 - s) * h' s) (τ / (1 + τ)) := by
    have hne : ∀ᶠ τ : ℝ in 𝓝 t, 1 + τ ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne h1
    filter_upwards [hne, hσ.continuousAt.eventually hd] with τ hτ hτd
    have hHd : HasDerivAt H (h' (τ / (1 + τ)) * (1 / (1 + τ) ^ 2)) τ := hτd.comp τ (hσd τ hτ)
    rw [hHd.deriv]
    field_simp
    ring
  have hdH : DifferentiableAt ℝ (deriv H) t :=
    (hHc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e1 : HasDerivAt (fun τ ↦ τ * deriv H τ) (1 * deriv H t + t * deriv (deriv H) t) t :=
    (hasDerivAt_id t).mul hdH.hasDerivAt
  have e2 := hd2.comp t (hσd t h1)
  have e := e1.unique (e2.congr_of_eventuallyEq hev)
  rw [one_mul, mul_one_div] at e
  rw [ddbar_comp_norm_sq (F := H) hHc]
  exact e

/-- The Laplacian of a function of `s = d(z, a)²`: if `h` has derivative `h'` near `s`, and
`s (1 - s) h'(s)` has derivative `g` at `s`, then `Δ̃ h(d(z, a)²) = g`. For
`h(s) = s` and `a = 0` it is `Δ̃(|z|² / (1 + |z|²)) = (1 - |z|²) / (1 + |z|²)`, p. 22. -/
theorem ddbar_comp_chordalDist_sq {h h' : ℝ → ℝ} {g : ℝ} {z : ℂ} (h1 : chordalDist z a < 1)
    (hh : ContDiffAt ℝ 2 h (chordalDist z a ^ 2))
    (hd : ∀ᶠ s in 𝓝 (chordalDist z a ^ 2), HasDerivAt h (h' s) s)
    (hd2 : HasDerivAt (fun s ↦ s * (1 - s) * h' s) g (chordalDist z a ^ 2)) :
    ddbar (fun w ↦ h (chordalDist w a ^ 2)) z = g / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hz := one_add_conj_mul_ne_zero_of_chordalDist_lt_one h1
  have hne : ∀ᶠ w in 𝓝 z, 1 + conj a * w ≠ 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne hz
  have hev : (fun w ↦ h (chordalDist w a ^ 2)) =ᶠ[𝓝 z]
      fun w ↦ (fun v : ℂ ↦ h (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))) (mobius a w) := by
    filter_upwards [hne] with w hw
    rw [chordalDist_sq_eq_mobius hw]
  rw [chordalDist_sq_eq_mobius hz] at hh hd hd2
  obtain ⟨hc, he⟩ := ddbar_comp_div_one_add_norm_sq hh hd hd2
  have h2 := ddbar_comp_mobius (u := fun v : ℂ ↦ h (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2))) hz hc
  have h3 : (1 + ‖mobius a z‖ ^ 2) ≠ 0 := by positivity
  have h4 : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  rw [he, mul_div_cancel₀ g (pow_ne_zero 2 h3)] at h2
  rw [ddbar_congr hev, eq_div_iff (pow_ne_zero 2 h4), mul_comm]
  exact h2

/-- `∂̄_z d(z, a)² = (z - a) (1 + ā z) / ((1 + |z|²)² (1 + |a|²))`. -/
private lemma dbar_chordalDist_sq (a z : ℂ) :
    dbar (cplx fun w ↦ chordalDist w a ^ 2) z =
      (z - a) * (1 + conj a * z) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖a‖ ^ 2) : ℝ) : ℂ) := by
  have hid : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hsub : DifferentiableAt ℝ (fun w : ℂ ↦ w - a) z := hid.sub_const a
  have hcs : DifferentiableAt ℝ (fun w : ℂ ↦ conj (w - a)) z := hsub.conj_comp
  have hci : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := hid.conj_comp
  set c : ℂ := ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) with hc
  set M : ℂ → ℂ := fun w ↦ c * (1 + w * conj w) with hM
  have hMd : DifferentiableAt ℝ M z := ((hid.mul hci).const_add 1).const_mul c
  have hD : DifferentiableAt ℝ (cplx fun w ↦ chordalDist w a ^ 2) z :=
    (contDiffAt_cplx (n := 1) ((contDiff_chordalDist_sq a).contDiffAt.of_le
      (mod_cast le_top))).differentiableAt one_ne_zero
  have heq : (fun w ↦ cplx (fun w ↦ chordalDist w a ^ 2) w * M w) =
      fun w ↦ (w - a) * conj (w - a) := by
    funext w
    have h1 : (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
    have h2 : (1 + ‖a‖ ^ 2) ≠ 0 := by positivity
    have h3 : chordalDist w a ^ 2 * ((1 + ‖a‖ ^ 2) * (1 + ‖w‖ ^ 2)) = ‖w - a‖ ^ 2 := by
      rw [chordalDist_sq_eq, mul_comm (1 + ‖a‖ ^ 2), div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
    simp only [cplx_apply, hM, hc, Complex.mul_conj']
    exact_mod_cast h3
  have hdM : dbar M z = c * z := by
    simp only [hM]
    rw [dbar_const_mul, dbar_add (differentiableAt_const _) (hid.fun_mul hci), dbar_const,
      dbar_mul hid hci, dbar_id, dbar_conj, dz_id, map_one]
    ring
  have hdN : dbar (fun w ↦ (w - a) * conj (w - a)) z = z - a := by
    rw [dbar_mul hsub hcs, dbar_sub hid (differentiableAt_const _), dbar_conj,
      dz_sub hid (differentiableAt_const _), dbar_id, dbar_const, dz_id, dz_const]
    simp
  have key := congrArg (fun F ↦ dbar F z) heq
  rw [dbar_mul hD hMd, hdM, hdN] at key
  have h1 : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : c ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hMz : M z = c * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hM, Complex.mul_conj']
    push_cast
    ring
  have hDz : cplx (fun w ↦ chordalDist w a ^ 2) z =
      (z - a) * conj (z - a) / (c * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hMz, eq_div_iff (hMz ▸ mul_ne_zero h2 h1)]
    exact congrFun heq z
  have hzz : z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) - 1 := by
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hMz, hDz] at key
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (by positivity)), Complex.ofReal_mul,
    Complex.ofReal_pow, ← hc]
  generalize ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = Q at key h1 hzz ⊢
  field_simp at key
  rw [map_sub] at key
  linear_combination key - (z - a) * hzz

/-- The modulus of `∂̄_z d(z, a)`: the computation before (15). -/
theorem norm_dbar_chordalDist {z : ℂ} (hz : z ≠ a) :
    ‖dbar (cplx fun w ↦ chordalDist w a) z‖ = ‖chordalCoh z a‖ / (2 * (1 + ‖z‖ ^ 2)) := by
  have hd : DifferentiableAt ℝ (cplx fun w ↦ chordalDist w a) z :=
    (contDiffAt_cplx (n := 1) ((contDiffAt_chordalDist hz).of_le
      (mod_cast le_top))).differentiableAt one_ne_zero
  have h0 : chordalDist z a ≠ 0 := mt chordalDist_eq_zero_iff.1 hz
  have hsq : (cplx fun w ↦ chordalDist w a ^ 2) =
      fun w ↦ cplx (fun w ↦ chordalDist w a) w * cplx (fun w ↦ chordalDist w a) w := by
    funext w
    simp [sq]
  have h := dbar_chordalDist_sq a z
  rw [hsq, dbar_mul hd hd, mul_comm (dbar _ z), ← two_mul] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, norm_div, norm_mul, cplx_apply, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (chordalDist_nonneg _ _), Real.norm_of_nonneg (by positivity),
    Complex.norm_two] at hn
  have h1 : √(1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  have h2 : √(1 + ‖a‖ ^ 2) ≠ 0 := by positivity
  have h3 : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  have hcoh : ‖chordalCoh z a‖ = ‖1 + conj a * z‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖a‖ ^ 2)) := by
    rw [chordalCoh, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm z]
  have hz2 : 1 + ‖z‖ ^ 2 = √(1 + ‖z‖ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have ha2 : 1 + ‖a‖ ^ 2 = √(1 + ‖a‖ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) ?_
  rw [mul_assoc, hn, hcoh, chordalDist, hz2, ha2, Real.sqrt_sq (Real.sqrt_nonneg _),
    Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

end MultSampling
