/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Dbar.Weight
public import MultSampling.Dbar.Glue
public import MultSampling.Sampling
import MultSampling.EntireGrowth
import AnalysisToolkit.Dbar.Hormander
import AnalysisToolkit.Complex.WeakDbar
import AnalysisToolkit.Complex.RemovableSingularity
import TauCeti.Analysis.Polynomial.Order

/-!
# Sufficient conditions for interpolation (Section 5)

Theorem 3(b): the local interpolating polynomials are glued (`Dbar/Glue`), and the sum is corrected
by Hörmander's estimate for the `∂̄` equation with the weight of `Dbar/Weight`.

## Main results

* `exists_polynomial_of_lintegral_lt_top`, `exists_eq_pow_mul_of_lintegral_lt_top`: from finite
  integrals to polynomials and to zeros of order `m`.
* `exists_interpolatesAt`: one level of Theorem 3(b), with a constant that depends only on `c`.
* `theorem3_b`: Theorem 3(b) for `k` large.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-! ### Integrals for `ν` -/

/-- `∫ g / (1 + |z|²)² dm = π ∫ g dν`. -/
private lemma lintegral_div_sq_eq (g : ℂ → ℝ) :
    ∫⁻ z, ENNReal.ofReal (g z / (1 + ‖z‖ ^ 2) ^ 2) =
      ENNReal.ofReal Real.pi * ∫⁻ z, ENNReal.ofReal (g z) ∂chordalMeasure := by
  rw [chordalMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- `∫ |q|² (1 + |z|²)^{-k} dν = ‖q‖² / (k + 1)`. -/
private lemma lintegral_density_eq {k : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ k) :
    ∫⁻ z, ENNReal.ofReal (density k q z) ∂chordalMeasure =
      ENNReal.ofReal (polyNorm k q ^ 2 / (k + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_density hq)
    (ae_of_all _ (density_nonneg k q)), polyNorm_sq_eq_integral,
    mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero k)]

/-- `∫ ∑ |q_a|² (1 + |z|²)^{-k} dν = ∑ ‖q_a‖² / (k + 1)`. -/
private lemma lintegral_sum_density_eq {k : ℕ} {Λ : Finset ℂ} {q : ℂ → ℂ[X]}
    (hq : ∀ a, (q a).natDegree ≤ k) :
    ∫⁻ z, ENNReal.ofReal (∑ a ∈ Λ, density k (q a) z) ∂chordalMeasure =
      ENNReal.ofReal ((∑ a ∈ Λ, polyNorm k (q a) ^ 2) / (k + 1)) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ density_nonneg k (q a) _]
  rw [lintegral_finsetSum _ fun a _ ↦ (continuous_density k (q a)).measurable.ennreal_ofReal,
    Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
  exact Finset.sum_congr rfl fun a _ ↦ lintegral_density_eq (hq a)

/-! ### Growth and zeros from finite integrals -/

/-- An entire function with `∫ |f|² (1 + |z|²)^{-k} dν < ∞` is a polynomial of degree at most
`k`. -/
theorem exists_polynomial_of_lintegral_lt_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {k : ℕ}
    (h : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k) ∂chordalMeasure < ∞) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ ∀ z, f z = p.eval z := by
  have hpow : ∀ z : ℂ, ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-((k : ℝ) + 1) - 1) =
      ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k / (1 + ‖z‖ ^ 2) ^ 2 := fun z ↦ by
    rw [show -((k : ℝ) + 1) - 1 = -((k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, div_div, ← pow_add, div_eq_mul_inv]
  have hint : Integrable fun z : ℂ ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-((k : ℝ) + 1) - 1) := by
    have hc : Continuous fun z : ℂ ↦ ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k / (1 + ‖z‖ ^ 2) ^ 2 := by
      have := hf.continuous
      exact ((this.norm.pow 2).div (by fun_prop) fun z ↦ by positivity).div (by fun_prop)
        fun z ↦ by positivity
    simp only [hpow]
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity), lintegral_div_sq_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  obtain ⟨p, hp, he⟩ := SamplingPolynomials.exists_polynomial_of_integrableOn hf
    (t := (k : ℝ) + 1) (R := 0) hint.integrableOn
  refine ⟨p, ?_, he⟩
  rw [show ⌈(k : ℝ) + 1⌉₊ = k + 1 by exact_mod_cast Nat.ceil_natCast (R := ℝ) (k + 1),
    Polynomial.mem_degreeLT] at hp
  refine Polynomial.natDegree_le_iff_degree_le.2 ?_
  exact Order.le_of_lt_succ (by exact_mod_cast hp)

/-- A function holomorphic in a punctured disc with `∫ |u|² / |z - a|^{2m} < ∞`, `m ≥ 1`, agrees
there with `(z - a)^m` times a holomorphic function. -/
theorem exists_eq_pow_mul_of_lintegral_lt_top {u : ℂ → ℂ} {a : ℂ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : 1 ≤ m) (hu : DifferentiableOn ℂ u (Metric.ball a ε \ {a}))
    (h : ∫⁻ z in Metric.ball a ε, ENNReal.ofReal (‖u z‖ ^ 2 * (‖z - a‖ ^ (2 * m))⁻¹) < ∞) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball a ε) ∧
      ∀ z ∈ Metric.ball a ε, z ≠ a → u z = (z - a) ^ m * g z := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set w : ℂ → ℂ := fun z ↦ u z / (z - a) ^ n with hw
  have hwd : DifferentiableOn ℂ w (Metric.ball a ε \ {a}) :=
    hu.div (by fun_prop) fun z hz ↦ pow_ne_zero _ (sub_ne_zero.2 (by simpa using hz.2))
  have hwi : ∫⁻ z in Metric.ball a ε, ENNReal.ofReal (‖w z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) h
    congr 1
    simp only [hw, norm_div, norm_pow]
    rw [div_pow, div_div, ← pow_mul, ← pow_add, div_eq_mul_inv]
    congr 3
    ring
  have hball : Metric.ball a ε ∈ 𝓝 a := Metric.ball_mem_nhds a hε
  have hv := differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top hball hwd hwi
  refine ⟨dslope (Function.update w a 0) a, (Complex.differentiableOn_dslope hball).2 hv,
    fun z _ hz ↦ ?_⟩
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz
  rw [dslope_of_ne _ hz, slope_def_field, Function.update_of_ne hz, Function.update_self,
    sub_zero]
  simp only [hw]
  field_simp
  ring

/-- If a polynomial is `(z - a)^m g(z)` near `a` with `g` analytic, then `(X - a)^m` divides it. -/
private lemma pow_dvd_of_eventually_eq {a : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a) {m : ℕ}
    {s : ℂ[X]} (h : ∀ᶠ z in 𝓝 a, s.eval z = (z - a) ^ m * g z) : (X - C a) ^ m ∣ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact dvd_zero _
  rw [← le_rootMultiplicity_iff hs, ← Nat.cast_le (α := ℕ∞), ← analyticOrderAt_eval hs]
  exact (natCast_le_analyticOrderAt (AnalyticOnNhd.eval_polynomial s a (mem_univ a))).2 ⟨g, hg, h⟩

/-! ### The correction -/

/-- Hörmander's estimate and Weyl's lemma on the complement of the finite set `Λ`. -/
private lemma exists_holomorphic_correction {Λ : Finset ℂ} {ψ : ℂ → ℝ} {F : ℂ → ℂ}
    (h1 : ContDiffOn ℝ 2 ψ (↑Λ : Set ℂ)ᶜ) (h2 : ∀ z ∉ Λ, 2 / (1 + ‖z‖ ^ 2) ^ 2 ≤ ddbar ψ z)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {B : ℝ≥0∞} (hB : B < ∞)
    (hI : ∫⁻ z in (↑Λ : Set ℂ)ᶜ,
      ENNReal.ofReal (‖dbar F z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z) ≤ B) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (↑Λ : Set ℂ)ᶜ ∧
      ∫⁻ z, ENNReal.ofReal (‖F z - f z‖ ^ 2 * Real.exp (-ψ z)) ≤ B := by
  have hO : IsOpen (↑Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  obtain ⟨U, hU, hb⟩ := exists_isWeakDbarSol_setLIntegral_le hO h1 (continuousOn_ddbar hO h1)
    (fun z hz ↦ lt_of_lt_of_le (by positivity) (h2 z (by simpa using hz))) (fun _ _ ↦ le_rfl)
    (continuous_dbar hF1).aestronglyMeasurable (hI.trans_lt hB)
  have := (isWeakDbarSol_of_contDiffOn hO hF1.contDiffOn).sub hU
  rw [sub_self] at this
  obtain ⟨f, hf, he⟩ := this.exists_differentiableOn_ae_eq hO
  refine ⟨f, hf, ?_⟩
  have hae : ∀ᵐ z : ℂ, z ∈ (↑Λ : Set ℂ)ᶜ := Λ.finite_toSet.countable.ae_notMem volume
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hb.trans hI)
  filter_upwards [he] with z hz
  rw [← hz, Pi.sub_apply, sub_sub_cancel]

/-- Near `a ∈ Λ`, where `F = q`, the finite integral of `|F - f|² e^{-ψ}` gives
`q - f = (z - a)^m g` with `g` holomorphic. -/
private lemma exists_eq_pow_mul_near {Λ : Finset ℂ} {a : ℂ} {m : ℕ} {q : ℂ[X]} {ψ : ℂ → ℝ}
    {F f : ℂ → ℂ} (hm : 1 ≤ m) (hf : DifferentiableOn ℂ f (↑Λ : Set ℂ)ᶜ)
    (hF : ∀ᶠ z in 𝓝 a, F z = q.eval z)
    (hψ : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball a ε, z ≠ a →
      (‖z - a‖ ^ (2 * m))⁻¹ ≤ C * Real.exp (-ψ z))
    (hI : ∫⁻ z, ENNReal.ofReal (‖F z - f z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, z ≠ a → z ∉ Λ ∧ q.eval z - f z = (z - a) ^ m * g z := by
  classical
  obtain ⟨ε, hε, C, hC, hw⟩ := hψ
  have hother : ∀ᶠ z in 𝓝 a, z ∉ Λ.erase a :=
    (Λ.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ z in 𝓝 a, z ∈ Metric.ball a ε from Metric.ball_mem_nhds a hε).and (hF.and hother))
  have hnot : ∀ z ∈ Metric.ball a δ, z ≠ a → z ∉ Λ := fun z hz hza hzΛ ↦
    (hball z hz).2.2 (Finset.mem_erase.2 ⟨hza, hzΛ⟩)
  have hud : DifferentiableOn ℂ (fun z ↦ q.eval z - f z) (Metric.ball a δ \ {a}) :=
    q.differentiable.differentiableOn.sub (hf.mono fun z hz ↦ hnot z hz.1 (by simpa using hz.2))
  have hui : ∫⁻ z in Metric.ball a δ,
      ENNReal.ofReal (‖q.eval z - f z‖ ^ 2 * (‖z - a‖ ^ (2 * m))⁻¹) < ∞ := by
    have hle : ∫⁻ z in Metric.ball a δ,
        ENNReal.ofReal (‖q.eval z - f z‖ ^ 2 * (‖z - a‖ ^ (2 * m))⁻¹) ≤
        ∫⁻ z in Metric.ball a δ,
          ENNReal.ofReal C * ENNReal.ofReal (‖F z - f z‖ ^ 2 * Real.exp (-ψ z)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (volume.ae_ne a)] with z hz hza
      rw [← ENNReal.ofReal_mul hC.le, (hball z hz).2.1, mul_left_comm]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hw z (hball z hz).1 hza) (sq_nonneg _))
    refine hle.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt hI)
  obtain ⟨g, hg, he⟩ := exists_eq_pow_mul_of_lintegral_lt_top hδ hm hud hui
  refine ⟨g, hg.analyticAt (Metric.ball_mem_nhds a hδ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds a hδ] with z hz hza
  exact ⟨hnot z hz hza, he z hz hza⟩

/-- The function `f` of `exists_holomorphic_correction` extends to an entire function with the
same `m_a`-jet as `q_a` at each `a ∈ Λ`. -/
private lemma exists_entire_extension {Λ : Finset ℂ} {m : ℂ → ℕ} {q : ℂ → ℂ[X]} {ψ : ℂ → ℝ}
    {F f : ℂ → ℂ} (hm : ∀ a ∈ Λ, 1 ≤ m a) (hf : DifferentiableOn ℂ f (↑Λ : Set ℂ)ᶜ)
    (hF : ∀ a ∈ Λ, ∀ᶠ z in 𝓝 a, F z = (q a).eval z)
    (hψ : ∀ a ∈ Λ, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball a ε, z ≠ a →
      (‖z - a‖ ^ (2 * m a))⁻¹ ≤ C * Real.exp (-ψ z))
    (hI : ∫⁻ z, ENNReal.ofReal (‖F z - f z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ z ∉ Λ, P z = f z) ∧
      ∀ a ∈ Λ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        ∀ᶠ z in 𝓝 a, (q a).eval z - P z = (z - a) ^ m a * g z := by
  classical
  have hO : IsOpen (↑Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  set P : ℂ → ℂ := fun z ↦ if z ∈ Λ then (q z).eval z else f z with hPdef
  have hP : ∀ z ∉ Λ, P z = f z := fun z hz ↦ ite_eq_right hz
  have key : ∀ a ∈ Λ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, (q a).eval z - P z = (z - a) ^ m a * g z := by
    intro a ha
    obtain ⟨g, hg, he⟩ := exists_eq_pow_mul_near (hm a ha) hf (hF a ha) (hψ a ha) hI
    refine ⟨g, hg, he.mono fun z hz ↦ ?_⟩
    rcases eq_or_ne z a with rfl | hza
    · simp [hPdef, ha, zero_pow (Nat.one_le_iff_ne_zero.1 (hm z ha))]
    · rw [hP z (hz hza).1, (hz hza).2]
  refine ⟨P, fun z ↦ ?_, hP, key⟩
  by_cases hz : z ∈ Λ
  · obtain ⟨g, hg, he⟩ := key z hz
    have hd : DifferentiableAt ℂ (fun w ↦ (q z).eval w - (w - z) ^ m z * g w) z :=
      (q z).differentiableAt.sub
        (((differentiableAt_id.sub_const z).pow _).mul hg.differentiableAt)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with w hw
    rw [← hw, sub_sub_cancel]
  · refine (hf.differentiableAt (hO.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hz] with w hw using hP w hw

/-- The bound for the datum of Hörmander's estimate. -/
private lemma lintegral_datum_le {k : ℕ} {Λ : Finset ℂ} {q : ℂ → ℂ[X]} {ψ : ℂ → ℝ} {F : ℂ → ℂ}
    {A : ℝ} (hA : 0 < A) (hq : ∀ a, (q a).natDegree ≤ k)
    (hw : ∀ z ∉ Λ, dbar F z ≠ 0 → ψ z = (k + 2) * Real.log (1 + ‖z‖ ^ 2) ∧
      ddbar ψ z = (k + 2) / (1 + ‖z‖ ^ 2) ^ 2)
    (hF : ∀ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤
      A * k * ∑ a ∈ Λ, density k (q a) z) :
    ∫⁻ z in (↑Λ : Set ℂ)ᶜ,
        ENNReal.ofReal (‖dbar F z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z) ≤
      ENNReal.ofReal (Real.pi * (A * (∑ a ∈ Λ, polyNorm k (q a) ^ 2) / (k + 1))) := by
  have hpt : ∀ z ∉ Λ, ‖dbar F z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z ≤
      A * (∑ a ∈ Λ, density k (q a) z) / (1 + ‖z‖ ^ 2) ^ 2 := by
    intro z hz
    have hS : 0 ≤ ∑ a ∈ Λ, density k (q a) z :=
      Finset.sum_nonneg fun a _ ↦ density_nonneg k (q a) z
    by_cases h0 : dbar F z = 0
    · simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_div]
      positivity
    obtain ⟨h1, h2⟩ := hw z hz h0
    have h1r : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have hexp : Real.exp (-ψ z) = ((1 + ‖z‖ ^ 2) ^ (k + 2))⁻¹ := by
      rw [h1, Real.exp_neg, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.exp_natCast_mul, Real.exp_log h1r]
    have h3 := hF z
    rw [mul_div_assoc, mul_comm ((1 + ‖z‖ ^ 2) ^ 2), ← le_div_iff₀ (by positivity)] at h3
    rw [hexp, h2]
    calc ‖dbar F z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (k + 2))⁻¹ / ((k + 2) / (1 + ‖z‖ ^ 2) ^ 2)
        = ‖dbar F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k / (k + 2) := by
          rw [pow_add]; field_simp
      _ ≤ A * k * (∑ a ∈ Λ, density k (q a) z) / (1 + ‖z‖ ^ 2) ^ 2 / (k + 2) := by gcongr
      _ ≤ A * (∑ a ∈ Λ, density k (q a) z) / (1 + ‖z‖ ^ 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
          gcongr ?_ / _
          nlinarith [mul_nonneg hA.le hS]
  have hO : MeasurableSet (↑Λ : Set ℂ)ᶜ := Λ.finite_toSet.measurableSet.compl
  refine (setLIntegral_mono' hO fun z hz ↦ ENNReal.ofReal_le_ofReal
    (hpt z (by simpa using hz))).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_div_sq_eq]
  simp_rw [ENNReal.ofReal_mul hA.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sum_density_eq hq,
    ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul Real.pi_nonneg, mul_div_assoc]

/-- The norm of the corrected function. -/
private lemma lintegral_entire_le {k : ℕ} {Λ : Finset ℂ} {q : ℂ → ℂ[X]} {ψ : ℂ → ℝ}
    {F P : ℂ → ℂ} {A : ℝ} (hA : 0 < A) (hq : ∀ a, (q a).natDegree ≤ k)
    (hψ : ∀ z ∉ Λ, ψ z ≤ (k + 2) * Real.log (1 + ‖z‖ ^ 2)) (hFc : Continuous F)
    (hF : ∀ z, ‖F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤ ∑ a ∈ Λ, density k (q a) z)
    (hI : ∫⁻ z, ENNReal.ofReal (‖F z - P z‖ ^ 2 * Real.exp (-ψ z)) ≤
      ENNReal.ofReal (Real.pi * (A * (∑ a ∈ Λ, polyNorm k (q a) ^ 2) / (k + 1)))) :
    ∫⁻ z, ENNReal.ofReal (‖P z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k) ∂chordalMeasure ≤
      ENNReal.ofReal (2 * (1 + A) * (∑ a ∈ Λ, polyNorm k (q a) ^ 2) / (k + 1)) := by
  set T := ∑ a ∈ Λ, polyNorm k (q a) ^ 2 with hT
  have : 0 ≤ T := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  set f : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k with hfdef
  set w : ℂ → ℝ := fun z ↦ ‖F z - P z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k
  have hfm : Measurable fun z ↦ ENNReal.ofReal (f z) :=
    ((hFc.norm.pow 2).div (by fun_prop) fun z ↦ by positivity).measurable.ennreal_ofReal
  have hf : ∫⁻ z, ENNReal.ofReal (f z) ∂chordalMeasure ≤ ENNReal.ofReal (T / (k + 1)) := by
    rw [hT, ← lintegral_sum_density_eq hq]
    exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hF z)
  have hw : ∫⁻ z, ENNReal.ofReal (w z) ∂chordalMeasure ≤
      ENNReal.ofReal (A * T / (k + 1)) := by
    have hπ : ENNReal.ofReal Real.pi ≠ 0 := by simp [Real.pi_pos]
    rw [← ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top, ← lintegral_div_sq_eq,
      ← ENNReal.ofReal_mul Real.pi_nonneg]
    refine le_trans (lintegral_mono_ae ?_) hI
    filter_upwards [Λ.finite_toSet.countable.ae_notMem volume] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    have h1r : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have hexp : ((1 + ‖z‖ ^ 2) ^ (k + 2))⁻¹ ≤ Real.exp (-ψ z) := by
      rw [← Real.exp_log h1r, ← Real.exp_natCast_mul, ← Real.exp_neg,
        Real.exp_le_exp, neg_le_neg_iff]
      exact_mod_cast hψ z hz
    simp only [w]
    rw [div_div, ← pow_add, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  have hpt : ∀ z, ENNReal.ofReal (‖P z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k) ≤
      2 * ENNReal.ofReal (f z) + 2 * ENNReal.ofReal (w z) := by
    intro z
    rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hfdef, w]
    rw [← add_div, ← mul_div_assoc]
    gcongr
    have h1 : ‖P z‖ ≤ ‖F z‖ + ‖F z - P z‖ := norm_le_norm_add_norm_sub (F z) (P z)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (add_sq_le.trans_eq rfl)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (hfm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (add_le_add (mul_right_mono hf) (mul_right_mono hw)).trans_eq ?_
  beta_reduce
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### One level -/

/-- The weight for pairwise disjoint dilated discs `√k d(z, a) < √m_a + c`: outside the discs
`√k d(z, a) ≤ √m_a + c / 2` it is `(k + 2) log(1 + |z|²)`. -/
private lemma exists_weight_of_disjoint {c : ℝ} (hc : 0 < c) {k : ℕ} {Λ : Finset ℂ} {m : ℂ → ℕ}
    (hsm : ∀ a ∈ Λ, √(m a) + c < √k)
    (hd : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → Disjoint (openDisc k (m a) c a) (openDisc k (m b) c b)) :
    ∃ ψ : ℂ → ℝ, ContDiffOn ℝ 2 ψ (↑Λ : Set ℂ)ᶜ ∧
      (∀ z ∉ Λ, 2 / (1 + ‖z‖ ^ 2) ^ 2 ≤ ddbar ψ z) ∧
      (∀ z ∉ Λ, ψ z ≤ (k + 2) * Real.log (1 + ‖z‖ ^ 2)) ∧
      (∀ z, (∀ a ∈ Λ, √(m a) + c / 2 < √k * chordalDist z a) →
        ψ z = (k + 2) * Real.log (1 + ‖z‖ ^ 2) ∧ ddbar ψ z = (k + 2) / (1 + ‖z‖ ^ 2) ^ 2) ∧
      ∀ a ∈ Λ, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball a ε, z ≠ a →
        (‖z - a‖ ^ (2 * m a))⁻¹ ≤ C * Real.exp (-ψ z) := by
  have hm0 : ∀ a, 0 ≤ √(m a : ℝ) := fun a ↦ Real.sqrt_nonneg _
  have hsk : ∀ a ∈ Λ, 0 < √(k : ℝ) := fun a ha ↦ by linarith [hm0 a, hsm a ha]
  -- the radius `(√m_a + c / 2) / √k` of the disc of `a`
  set ρ : ℂ → ℝ := fun a ↦ (√(m a) + c / 2) / √k with hρ
  have hρ0 : ∀ a, 0 ≤ ρ a := fun a ↦ by positivity
  have hlt : ∀ a ∈ Λ, ∀ z, √(m a) + c / 2 < √k * chordalDist z a →
      ρ a ^ 2 < chordalDist z a ^ 2 := fun a ha z hz ↦
    pow_lt_pow_left₀ ((div_lt_iff₀' (hsk a ha)).2 hz) (hρ0 a) two_ne_zero
  have hr : ∀ a ∈ Λ, ρ a ^ 2 < 1 := fun a ha ↦
    pow_lt_one₀ (hρ0 a) ((div_lt_one (hsk a ha)).2 (by linarith [hsm a ha])) two_ne_zero
  have hmr : ∀ a ∈ Λ, (m a : ℝ) < k * ρ a ^ 2 := fun a ha ↦ by
    rw [hρ, div_pow, Real.sq_sqrt (Nat.cast_nonneg k),
      mul_div_cancel₀ _ (Real.sqrt_pos.1 (hsk a ha)).ne']
    exact Real.lt_sq_of_sqrt_lt (by linarith)
  obtain ⟨ψ, hψ2, hψL, hψle, hψfar, hψpole⟩ := exists_weight hr hmr fun a ha b hb hab z hz ↦ by
    have h1 : √k * chordalDist z a < √(m a) + c / 2 :=
      (lt_div_iff₀' (hsk a ha)).1 (lt_of_pow_lt_pow_left₀ 2 (hρ0 a) hz)
    have h2 : ¬√k * chordalDist z b < √(m b) + c :=
      (hd a ha b hb hab).notMem_of_mem_left (show √k * chordalDist z a < √(m a) + c by linarith)
    exact hlt b hb z (by linarith [not_lt.1 h2])
  exact ⟨ψ, hψ2, hψL, hψle, fun z hz ↦ hψfar z fun a ha ↦ hlt a ha z (hz a ha), hψpole⟩

/-- The correction: from the function `F` of `exists_glue` to a polynomial of `𝒫_k` with the same
`m_a`-jet as `q_a` at each `a ∈ Λ`. -/
private lemma exists_global_polynomial {c A : ℝ} (hc : 0 < c) (hA : 0 < A) {k : ℕ} {Λ : Finset ℂ}
    {m : ℂ → ℕ} {q : ℂ → ℂ[X]} (hq : ∀ a, (q a).natDegree ≤ k) (hm : ∀ a ∈ Λ, 1 ≤ m a)
    (hsm : ∀ a ∈ Λ, √(m a) + c < √k)
    (hd : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → Disjoint (openDisc k (m a) c a) (openDisc k (m b) c b))
    {F : ℂ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFq : ∀ a ∈ Λ, ∀ z, √k * chordalDist z a ≤ √(m a) + 2 * c / 3 → F z = (q a).eval z)
    (hFd : ∀ z, dbar F z ≠ 0 → ∀ a ∈ Λ, √(m a) + 2 * c / 3 ≤ √k * chordalDist z a)
    (hF0 : ∀ z, ‖F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤ ∑ a ∈ Λ, density k (q a) z)
    (hF1 : ∀ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar F z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k ≤
      A * k * ∑ a ∈ Λ, density k (q a) z) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ (∀ a ∈ Λ, (X - C a) ^ m a ∣ p - q a) ∧
      polyNorm k p ^ 2 ≤ 2 * (1 + A) * ∑ a ∈ Λ, polyNorm k (q a) ^ 2 := by
  obtain ⟨ψ, hψ2, hψL, hψle, hψfar, hψpole⟩ := exists_weight_of_disjoint hc hsm hd
  obtain ⟨f, hf, hfI⟩ := exists_holomorphic_correction hψ2 hψL hF ENNReal.ofReal_lt_top
    (lintegral_datum_le hA hq
      (fun z _ h ↦ hψfar z fun a ha ↦ by linarith [hFd z h a ha]) hF1)
  have hFev : ∀ a ∈ Λ, ∀ᶠ z in 𝓝 a, F z = (q a).eval z := by
    intro a ha
    have h0 : √k * chordalDist a a < √(m a) + 2 * c / 3 := by
      rw [chordalDist_self, mul_zero]
      positivity
    filter_upwards [(continuous_const.mul
      (continuous_chordalDist_left a)).continuousAt.eventually_lt_const h0] with z hz
    exact hFq a ha z hz.le
  obtain ⟨P, hP, hPf, hPjet⟩ := exists_entire_extension (m := m) (q := q) hm hf hFev hψpole
    (hfI.trans_lt ENNReal.ofReal_lt_top)
  have hPI : ∫⁻ z, ENNReal.ofReal (‖F z - P z‖ ^ 2 * Real.exp (-ψ z)) ≤
      ENNReal.ofReal (Real.pi * (A * (∑ a ∈ Λ, polyNorm k (q a) ^ 2) / (k + 1))) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hfI
    filter_upwards [Λ.finite_toSet.countable.ae_notMem volume] with z hz
    rw [hPf z hz]
  have hnorm := lintegral_entire_le hA hq hψle hF.continuous hF0 hPI
  obtain ⟨p, hp, hPp⟩ := exists_polynomial_of_lintegral_lt_top hP
    (hnorm.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨p, hp, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨g, hg, he⟩ := hPjet a ha
    rw [← dvd_neg, neg_sub]
    refine pow_dvd_of_eventually_eq hg (he.mono fun z hz ↦ ?_)
    rw [eval_sub, ← hPp, hz]
  · have h1 : ∫⁻ z, ENNReal.ofReal (‖P z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k) ∂chordalMeasure =
        ENNReal.ofReal (polyNorm k p ^ 2 / (k + 1)) := by
      simp only [← lintegral_density_eq hp, density, hPp]
    rw [h1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hnorm
    exact (div_le_div_iff_of_pos_right (by positivity)).1 hnorm

/-- One level of Theorem 3(b): interpolation with a constant that depends only on `c`. -/
theorem exists_interpolatesAt {c : ℝ} (hc : 0 < c) : ∃ M : ℝ, 0 < M ∧ ∀ (X : MultArray) (k : ℕ),
    1 ≤ k → (∀ a ∈ X.pts k, √(X.mult k a) + c < √k) →
    (∀ a ∈ X.pts k, ∀ b ∈ X.pts k, a ≠ b →
      Disjoint (openDisc k (X.mult k a) c a) (openDisc k (X.mult k b) c b)) →
    InterpolatesAt X k M := by
  obtain ⟨A, hA, hglue⟩ := exists_glue hc
  refine ⟨√(2 * (1 + A)), by positivity, fun X k _ hsm hd v ↦ ?_⟩
  have hco := fun a ↦ exists_coords k a fun j ↦ if j < X.mult k a then v a j else 0
  choose q hq hqv hqn using hco
  have hmk : ∀ a ∈ X.pts k, X.mult k a < k := fun a ha ↦ by
    exact_mod_cast (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _)).1
      ((lt_add_of_pos_right _ hc).trans (hsm a ha))
  have hT : ∑ a ∈ X.pts k, polyNorm k (q a) ^ 2 =
      ∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a), ‖v a j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have := hmk a ha
    rw [hqn, ← Finset.sum_subset (Finset.range_mono (by omega : X.mult k a ≤ k + 1))
      fun j _ hj ↦ by rw [ite_eq_right (by simpa using hj)]; simp]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (by simpa using hj)]
  obtain ⟨F, hF, hFq, hFd, hF0, hF1⟩ := hglue k (X.pts k) (X.mult k) q hd
  obtain ⟨p, hp, hdvd, hn⟩ :=
    exists_global_polynomial hc hA hq (X.one_le_mult k) hsm hd hF hFq hFd hF0 hF1
  refine ⟨p, hp, fun a ha j hj ↦ ?_, ?_⟩
  · have hsub : (p - q a).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp (hq a))
    have h0 := (forall_polyInner_translate_eq_zero_iff hsub a _).2 (hdvd a ha) j hj
    rw [polyInner_sub_left hp (hq a) (natDegree_translate_le _ _ _), sub_eq_zero] at h0
    have := hmk a ha
    rw [h0, hqv a j (by omega), ite_eq_left hj]
  · rw [← hT, ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hn

/-- Theorem 3(b): if the dilated discs are pairwise disjoint for `k` large, the array is
interpolating for `k` large. -/
theorem theorem3_b {X : MultArray} (hX : HasSmallMult X) {c : ℝ} (hc : 0 < c) {k₀ : ℕ}
    (hd : ∀ k ≥ k₀, ∀ a ∈ X.pts k, ∀ b ∈ X.pts k, a ≠ b →
      Disjoint (openDisc k (X.mult k a) c a) (openDisc k (X.mult k b) c b)) :
    IsEventuallyInterpolating X := by
  obtain ⟨M, hM, h⟩ := exists_interpolatesAt hc
  obtain ⟨k₁, hk₁, hsm⟩ := hX.exists_forall_le (δ := 1 / 4) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * c ^ 2)
  refine ⟨M, hM, max k₀ (max k₁ n), fun k hk ↦ ?_⟩
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkn : n ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  refine h X k (hk₁.trans hk1) (fun a ha ↦ ?_) (hd k hk0)
  have h1 := hsm k hk1 a ha
  have h2 : 4 * c ^ 2 < k := hn.trans_le (by exact_mod_cast hkn)
  have hsk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have h3 : √(X.mult k a) ≤ √k / 2 := by
    rw [Real.sqrt_le_left (by positivity), div_pow, hsk]
    linarith
  have h4 : c < √k / 2 := by
    rw [lt_div_iff₀ two_pos]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

end MultSampling
