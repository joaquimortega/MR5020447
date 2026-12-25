/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The weight of the proof of Theorem 3(b)

The weight is `(k + 2) log(1 + |z|²) + v_k`, with `v_k` a sum of functions of `d(z, a)²` that have a
logarithmic pole of mass `m_a` at `a` and support in the disc `D(a, (√m_a + c/2) / √k)`. The `v_k`
printed in the paper (p. 22) is not continuous on the boundary of the critical discs, and with the
continuous version the weight is not subharmonic: see `NOTEBOOK.md`. Here `v_k` is given by a
continuous density `σ ≤ k` on the disc.

## Main results

* `exists_profile`: the function of `d(z, a)²` for one point.
* `exists_weight`: the weight.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-! ### The radial profile -/

/-- A continuous density `0 ≤ σ ≤ k`, supported in `[0, r]` on the half-line, of mass `m`. -/
private lemma exists_density {k m : ℕ} {r : ℝ} (hr : 0 < r) (hmr : (m : ℝ) < k * r) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ x, 0 ≤ σ x) ∧ (∀ x, σ x ≤ k) ∧ (∀ x, r ≤ x → σ x = 0) ∧
      ∫ x in (0 : ℝ)..r, σ x = m := by
  have hgap : 0 < k * r - m := sub_pos.2 hmr
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / (k * r - m))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn' : n ≠ 0 := by exact_mod_cast hn0.ne'
  set K : ℝ := m * (n + 1) / (n * r) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKk : K ≤ k := by
    rw [hK, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hgap] at hn
    linarith
  refine ⟨fun x ↦ K * max 0 (1 - (max x 0 / r) ^ n), by fun_prop,
    fun x ↦ mul_nonneg hK0 (le_max_left _ _), fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h1 : max (0 : ℝ) (1 - (max x 0 / r) ^ n) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (pow_nonneg (div_nonneg (le_max_right _ _) hr.le) _))
    exact (mul_le_of_le_one_right hK0 h1).trans hKk
  · have h1 : 1 ≤ (max x 0 / r) ^ n := by
      refine one_le_pow₀ ?_
      rw [one_le_div hr]
      exact hx.trans (le_max_left _ _)
    simp only [max_eq_left (sub_nonpos.2 h1), mul_zero]
  · have he : EqOn (fun x ↦ K * max 0 (1 - (max x 0 / r) ^ n))
        (fun x ↦ K * (1 - x ^ n / r ^ n)) (uIcc 0 r) := fun x hx ↦ by
      rw [uIcc_of_le hr.le] at hx
      have h1 : (x / r) ^ n ≤ 1 :=
        pow_le_one₀ (div_nonneg hx.1 hr.le) ((div_le_one hr).2 hx.2)
      simp only [max_eq_left hx.1]
      rw [max_eq_right (sub_nonneg.2 h1), div_pow]
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegral.intervalIntegrable_pow n).div_const _),
      intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const,
      zero_pow (Nat.succ_ne_zero n), sub_zero, sub_zero, smul_eq_mul, mul_one, hK, pow_succ]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : r ^ n ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring

/-- The mass `N(t)` of the density outside `[0, t]`. -/
private lemma exists_mass {k m : ℕ} {r : ℝ} (hr : 0 < r) (hmr : (m : ℝ) < k * r) :
    ∃ N σ : ℝ → ℝ, Continuous σ ∧ (∀ t, HasDerivAt N (-σ t) t) ∧ (∀ x, σ x ≤ k) ∧
      (∀ x, r ≤ x → σ x = 0) ∧ (∀ t, 0 ≤ N t) ∧ (∀ t, r ≤ t → N t = 0) ∧
      ∀ t, 0 ≤ t → m - k * t ≤ N t := by
  obtain ⟨σ, hc, h0, hk, hsupp, hmass⟩ := exists_density hr hmr
  have hint : ∀ a b : ℝ, IntervalIntegrable σ volume a b := fun a b ↦ hc.intervalIntegrable a b
  have hN0 : ∀ t, r ≤ t → ∫ x in t..r, σ x = 0 := fun t ht ↦ by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx ↦ hsupp x ?_)
    rw [uIoc_of_ge ht] at hx
    exact hx.1.le
  refine ⟨fun t ↦ ∫ x in t..r, σ x, σ, hc, fun t ↦ ?_, hk, hsupp, fun t ↦ ?_, hN0,
    fun t ht ↦ ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_left (hint _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  · rcases le_total t r with ht | ht
    · exact intervalIntegral.integral_nonneg ht fun x _ ↦ h0 x
    · exact (hN0 t ht).ge
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t r)
    have h2 : ∫ x in (0 : ℝ)..t, σ x ≤ ∫ _ in (0 : ℝ)..t, (k : ℝ) :=
      intervalIntegral.integral_mono_on ht (hint _ _) intervalIntegrable_const fun x _ ↦ hk x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    rw [hmass] at h1
    linarith

/-- The primitive of a function of class `C¹` on `(0, 1)` is of class `C²`. -/
private lemma contDiffOn_two_integral {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ t in r..s, f t) (f s) s) ∧
      ContDiffOn ℝ 2 (fun s ↦ ∫ t in r..s, f t) (Ioo 0 1) := by
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ t in r..s, f t) (f s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (hf.continuousOn.mono (ordConnected_Ioo.uIcc_subset hr hs)).intervalIntegrable
      (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hf.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs))
  refine ⟨hd, ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt, by simp,
    hf.congr fun s hs ↦ (hd s hs).deriv⟩

/-- The pole of the profile: `∫_s^r f ≥ m log(r/s) - k r` if `f(t) ≥ (m - k t) / t`. -/
private lemma inv_pow_le_exp_integral {k m : ℕ} {r s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hf : IntervalIntegrable f volume s r) (h : ∀ t ∈ Icc s r, (m - k * t) / t ≤ f t) :
    (s ^ m)⁻¹ ≤ (r ^ m)⁻¹ * Real.exp (k * r) * Real.exp (∫ t in s..r, f t) := by
  have hr : 0 < r := hs.trans_le hsr
  have hinv : IntervalIntegrable (fun t : ℝ ↦ m * t⁻¹) volume s r :=
    (intervalIntegral.intervalIntegrable_inv
      (fun t ht ↦ (hs.trans_le (uIcc_of_le hsr ▸ ht).1).ne') continuousOn_id).const_mul _
  have hle : ∫ t in s..r, (m * t⁻¹ - k) ≤ ∫ t in s..r, f t := by
    refine intervalIntegral.integral_mono_on hsr (hinv.sub intervalIntegrable_const) hf
      fun t ht ↦ (le_of_eq ?_).trans (h t ht)
    have := (hs.trans_le ht.1).ne'
    field_simp
  rw [intervalIntegral.integral_sub hinv intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hs hr,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  have h1 : m * Real.log (r / s) ≤ k * r + ∫ t in s..r, f t := by
    have : 0 ≤ s * k := mul_nonneg hs.le (Nat.cast_nonneg k)
    linarith
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_natCast_mul, Real.exp_log (div_pos hr hs), div_pow, Real.exp_add] at h2
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr m), ← div_eq_inv_mul]
  exact h2

/-- The radial profile: `h(s)`, `s = d(z, a)²`, with a pole of mass `m` at `0`, support in `[0, r]`
and `(s (1 - s) h')' = -σ ≥ -k`. -/
theorem exists_profile {k m : ℕ} {r : ℝ} (hr : r < 1) (hmr : (m : ℝ) < k * r) :
    ∃ h h' σ : ℝ → ℝ, ContDiffOn ℝ 2 h (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' s) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ s * (1 - s) * h' s) (-σ s) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, σ s ≤ k) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, h s ≤ 0) ∧
      (∀ s, r ≤ s → h s = 0) ∧ (∀ s, r ≤ s → σ s = 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (s ^ m)⁻¹ ≤ C * Real.exp (-h s) := by
  have hr0 : 0 < r :=
    pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg m) hmr) (Nat.cast_nonneg k)
  have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr⟩
  obtain ⟨N, σ, hσc, hNd, hσk, hσ0, hN0, hNr, hNm⟩ := exists_mass hr0 hmr
  set h' : ℝ → ℝ := fun t ↦ N t / (t * (1 - t)) with hh'
  have hden : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < t * (1 - t) := fun t ht ↦ mul_pos ht.1 (sub_pos.2 ht.2)
  have hh'1 : ContDiffOn ℝ 1 h' (Ioo 0 1) := by
    have hN1 : ContDiff ℝ 1 N := by
      refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hNd t).differentiableAt, ?_⟩
      rw [show deriv N = fun t ↦ -σ t from funext fun t ↦ (hNd t).deriv]
      exact hσc.neg
    exact hN1.contDiffOn.div (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
      fun t ht ↦ (hden t ht).ne'
  have hh'0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ h' t := fun t ht ↦ div_nonneg (hN0 t) (hden t ht).le
  obtain ⟨hhd, hhc⟩ := contDiffOn_two_integral hh'1 hrI
  have hhr : ∀ s, r ≤ s → ∫ t in r..s, h' t = 0 := fun s hs ↦ by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hs] at ht
    simp only [hh', hNr t ht.1.le, zero_div]
  refine ⟨fun s ↦ ∫ t in r..s, h' t, h', σ, hhc, hhd, fun s hs ↦ ?_, fun s _ ↦ hσk s,
    fun s hs ↦ ?_, hhr, hσ0, (r ^ m)⁻¹ * Real.exp (k * r), by positivity, fun s hs ↦ ?_⟩
  · refine (hNd s).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact mul_div_cancel₀ (N t) (hden t ht).ne'
  · rcases le_total r s with hrs | hsr
    · exact (hhr s hrs).le
    beta_reduce
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hsr fun t ht ↦
      hh'0 t ⟨hs.1.trans_le ht.1, ht.2.trans_lt hr⟩
  beta_reduce
  rcases le_total r s with hrs | hsr
  · rw [hhr s hrs, neg_zero, Real.exp_zero, mul_one]
    exact (inv_anti₀ (pow_pos hr0 m) (pow_le_pow_left₀ hr0.le hrs m)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  rw [← intervalIntegral.integral_symm]
  refine inv_pow_le_exp_integral hs.1 hsr
    (hh'1.continuousOn.mono (ordConnected_Ioo.uIcc_subset hs hrI)).intervalIntegrable fun t ht ↦ ?_
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1, ht.2.trans_lt hr⟩
  rcases le_total 0 ((m : ℝ) - k * t) with - | hneg
  · exact div_le_div₀ (hN0 t) (hNm t htI.1.le) (hden t htI)
      (mul_le_of_le_one_right htI.1.le (sub_le_self _ htI.1.le))
  · exact (div_nonpos_of_nonpos_of_nonneg hneg htI.1.le).trans (hh'0 t htI)

/-! ### The weight -/

/-- `∂∂̄` of a finite sum of `C²` functions. -/
private lemma ddbar_finset_sum {ι : Type*} {t : Finset ι} {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ t, ContDiffAt ℝ 2 (f i) z) :
    ddbar (fun w ↦ ∑ i ∈ t, f i w) z = ∑ i ∈ t, ddbar (f i) z := by
  simp only [ddbar, TauCeti.laplacian_fun_sum hf, Finset.mul_sum]

/-- The term of the weight with pole at `a`, away from `a`: `Δ̃ h(d(z, a)²) = -τ` with `τ ≤ k`, and
`τ = 0` outside the disc of `a`. -/
private lemma weight_term {a z : ℂ} {k : ℕ} {r : ℝ} {h h' σ : ℝ → ℝ} (hr : r < 1)
    (hc : ContDiffOn ℝ 2 h (Ioo 0 1)) (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' s) s)
    (hd2 : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ s * (1 - s) * h' s) (-σ s) s)
    (hσ : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ≤ k) (hh0 : ∀ s, r ≤ s → h s = 0)
    (hσ0 : ∀ s, r ≤ s → σ s = 0) (hz : z ≠ a) :
    ContDiffAt ℝ 2 (fun w ↦ h (chordalDist w a ^ 2)) z ∧
      ∃ τ : ℝ, ddbar (fun w ↦ h (chordalDist w a ^ 2)) z = -τ / (1 + ‖z‖ ^ 2) ^ 2 ∧
        τ ≤ k ∧ (τ ≠ 0 → chordalDist z a ^ 2 < r) := by
  rcases lt_or_ge r (chordalDist z a ^ 2) with hrs | hsr
  · have he : (fun w ↦ h (chordalDist w a ^ 2)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [((continuous_chordalDist_left a).pow 2).continuousAt.eventually_const_lt hrs]
        with w hw using hh0 _ hw.le
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, 0, ?_, Nat.cast_nonneg k,
      fun h ↦ (h rfl).elim⟩
    rw [ddbar_congr he, ddbar_const, neg_zero, zero_div]
  have hsI : chordalDist z a ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨chordalDist_sq_pos hz, hsr.trans_lt hr⟩
  have hhc := hc.contDiffAt (isOpen_Ioo.mem_nhds hsI)
  refine ⟨hhc.comp z ((contDiff_infty.1 (contDiff_chordalDist_sq a) 2).contDiffAt),
    σ (chordalDist z a ^ 2), ?_, hσ _ hsI, fun h ↦ lt_of_le_of_ne hsr fun he ↦
      h (hσ0 _ he.ge)⟩
  refine ddbar_comp_chordalDist_sq (h' := h') ?_ hhc ?_ (hd2 _ hsI)
  · exact (pow_lt_one_iff_of_nonneg (chordalDist_nonneg _ _) two_ne_zero).1 hsI.2
  · filter_upwards [isOpen_Ioo.mem_nhds hsI] with s hs using hd s hs

/-- Near the pole `a` only the disc of `a` contains the point. -/
private lemma exists_ball_near_pole {Λ : Finset ℂ} {r : ℂ → ℝ} {a : ℂ} (hr0 : 0 < r a)
    (hd : ∀ b ∈ Λ, a ≠ b → ∀ z, chordalDist z a ^ 2 < r a → r b < chordalDist z b ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball a ε, chordalDist z a ^ 2 < r a ∧
      ∀ b ∈ Λ, b ≠ a → r b < chordalDist z b ^ 2 := by
  have hcont : ∀ b : ℂ, Continuous fun z ↦ chordalDist z b ^ 2 := fun b ↦
    (continuous_chordalDist_left b).pow 2
  have h0 : chordalDist a a ^ 2 < r a := by
    rwa [chordalDist_self, zero_pow two_ne_zero]
  refine Metric.eventually_nhds_iff_ball.1
    (((hcont a).continuousAt.eventually_lt_const h0).and ?_)
  refine (Finset.eventually_all Λ).2 fun b hb ↦ ?_
  by_cases hba : b = a
  · exact Eventually.of_forall fun _ h ↦ (h hba).elim
  filter_upwards [(hcont b).continuousAt.eventually_const_lt (hd b hb (Ne.symm hba) a h0)]
    with z hz _ using hz

/-- If at most one of the numbers `τ i ≤ K` is not zero, their sum is at most `K`. -/
private lemma sum_le_of_forall_ne_zero_eq {ι : Type*} [Fintype ι] {τ : ι → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hτ : ∀ i, τ i ≤ K) (h : ∀ i j, τ i ≠ 0 → τ j ≠ 0 → j = i) : ∑ i, τ i ≤ K := by
  by_cases h0 : ∃ i, τ i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Fintype.sum_eq_single i fun j hj ↦ by_contra fun hj' ↦ hj (h i j hi hj')]
    exact hτ i
  · push Not at h0
    rwa [Fintype.sum_eq_zero _ h0]

/-- The pole of the weight at `a`: near `a` the terms of the other points are zero. -/
private lemma exists_inv_pow_le_exp_weight {k : ℕ} {Λ : Finset ℂ} {m : ℂ → ℕ} {r : ℂ → ℝ}
    {h : Λ → ℝ → ℝ} (h0 : ∀ b : Λ, ∀ s, r b ≤ s → h b s = 0) (a : Λ) (hr0 : 0 < r a)
    (hr : r a < 1)
    (hd : ∀ b ∈ Λ, (a : ℂ) ≠ b → ∀ z, chordalDist z a ^ 2 < r a → r b < chordalDist z b ^ 2)
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ s ∈ Ioo (0 : ℝ) 1, (s ^ m a)⁻¹ ≤ C * Real.exp (-h a s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ z ∈ Metric.ball (a : ℂ) ε, z ≠ a →
      (‖z - a‖ ^ (2 * m a))⁻¹ ≤ C' * Real.exp
        (-((k + 2) * Real.log (1 + ‖z‖ ^ 2) + ∑ b : Λ, h b (chordalDist z b ^ 2))) := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_near_pole hr0 hd
  set B : ℝ := (k + 2) * Real.log (1 + (‖(a : ℂ)‖ + ε) ^ 2)
  refine ⟨ε, hε, C * Real.exp B, mul_pos hC0 (Real.exp_pos _), fun z hz hza ↦ ?_⟩
  obtain ⟨hza1, hzb⟩ := hball z hz
  have hs0 : 0 < chordalDist z a ^ 2 := chordalDist_sq_pos hza
  have hsum : ∑ b : Λ, h b (chordalDist z b ^ 2) = h a (chordalDist z a ^ 2) :=
    Fintype.sum_eq_single a fun b hba ↦
      h0 b _ (hzb b b.property fun he ↦ hba (Subtype.ext he)).le
  have hnorm : ‖z‖ ≤ ‖(a : ℂ)‖ + ε := by
    have h1 := norm_le_norm_add_norm_sub' z (a : ℂ)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hB : (k + 2) * Real.log (1 + ‖z‖ ^ 2) ≤ B :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (by positivity)
  have h1 : (‖z - a‖ ^ (2 * m a))⁻¹ ≤ ((chordalDist z a ^ 2) ^ m a)⁻¹ := by
    rw [pow_mul]
    refine inv_anti₀ (pow_pos hs0 _) (pow_le_pow_left₀ hs0.le ?_ _)
    exact pow_le_pow_left₀ (chordalDist_nonneg _ _) (chordalDist_le_norm z a) 2
  refine h1.trans ((hC _ ⟨hs0, hza1.trans hr⟩).trans ?_)
  rw [mul_assoc, ← Real.exp_add, hsum]
  gcongr
  linarith

/-- The weight. The points `a ∈ Λ` have multiplicities `m a`, and the discs `d(z, a)² < r a`
are pairwise disjoint, with `m a < k r a` and `r a < 1`. -/
theorem exists_weight {k : ℕ} {Λ : Finset ℂ} {m : ℂ → ℕ} {r : ℂ → ℝ}
    (hr : ∀ a ∈ Λ, r a < 1) (hmr : ∀ a ∈ Λ, (m a : ℝ) < k * r a)
    (hd : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ∀ z, chordalDist z a ^ 2 < r a → r b < chordalDist z b ^ 2) :
    ∃ ψ : ℂ → ℝ, ContDiffOn ℝ 2 ψ (↑Λ : Set ℂ)ᶜ ∧
      (∀ z ∉ Λ, 2 / (1 + ‖z‖ ^ 2) ^ 2 ≤ ddbar ψ z) ∧
      (∀ z ∉ Λ, ψ z ≤ (k + 2) * Real.log (1 + ‖z‖ ^ 2)) ∧
      (∀ z, (∀ a ∈ Λ, r a < chordalDist z a ^ 2) → ψ z = (k + 2) * Real.log (1 + ‖z‖ ^ 2) ∧
        ddbar ψ z = (k + 2) / (1 + ‖z‖ ^ 2) ^ 2) ∧
      ∀ a ∈ Λ, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball a ε, z ≠ a →
        (‖z - a‖ ^ (2 * m a))⁻¹ ≤ C * Real.exp (-ψ z) := by
  choose h h' σ hc hd1 hd2 hσk hhle hh0 hσ0 C hC0 hC using
    fun a : Λ ↦ exists_profile (hr a a.property) (hmr a a.property)
  have hr0 : ∀ a ∈ Λ, 0 < r a := fun a ha ↦
    pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg _) (hmr a ha)) (Nat.cast_nonneg k)
  set T : Λ → ℂ → ℝ := fun a w ↦ h a (chordalDist w a ^ 2)
  set φ : ℂ → ℝ := fun w ↦ (k + 2) * Real.log (1 + ‖w‖ ^ 2) with hφ
  have hφc : ContDiff ℝ 2 φ := contDiff_const.mul contDiff_log_one_add_norm_sq
  have hne : ∀ z ∉ Λ, ∀ a : Λ, z ≠ a := fun z hz a he ↦ hz (he ▸ a.property)
  have hterm : ∀ z ∉ Λ, ∀ a : Λ, ContDiffAt ℝ 2 (T a) z ∧
      ∃ τ : ℝ, ddbar (T a) z = -τ / (1 + ‖z‖ ^ 2) ^ 2 ∧ τ ≤ k ∧
        (τ ≠ 0 → chordalDist z a ^ 2 < r a) := fun z hz a ↦
    weight_term (hr a a.property) (hc a) (hd1 a) (hd2 a) (hσk a) (hh0 a) (hσ0 a) (hne z hz a)
  have hTc : ∀ z ∉ Λ, ContDiffAt ℝ 2 (fun w ↦ ∑ a, T a w) z := fun z hz ↦
    ContDiffAt.sum fun a _ ↦ (hterm z hz a).1
  have hψd : ∀ z ∉ Λ, ddbar (fun w ↦ φ w + ∑ a, T a w) z =
      (k + 2) / (1 + ‖z‖ ^ 2) ^ 2 + ∑ a, ddbar (T a) z := fun z hz ↦ by
    rw [ddbar_add hφc.contDiffAt (hTc z hz), ddbar_finset_sum fun a _ ↦ (hterm z hz a).1, hφ,
      ddbar_const_mul, ddbar_log_one_add_norm_sq, mul_one_div]
  refine ⟨fun w ↦ φ w + ∑ a, T a w, fun z hz ↦ (hφc.contDiffAt.add (hTc z hz)).contDiffWithinAt,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · choose τ hτ hτk hτr using fun a ↦ (hterm z hz a).2
    have hsum : ∑ a, τ a ≤ k := sum_le_of_forall_ne_zero_eq (Nat.cast_nonneg k) hτk
      fun a b ha hb ↦ by_contra fun hba ↦ lt_asymm (hτr b hb)
        (hd a a.property b b.property (fun he ↦ hba (Subtype.ext he.symm)) z (hτr a ha))
    rw [hψd z hz, Finset.sum_congr rfl fun a _ ↦ hτ a, ← Finset.sum_div, Finset.sum_neg_distrib,
      ← add_div]
    gcongr
    linarith
  · refine add_le_of_nonpos_right (Finset.sum_nonpos fun a _ ↦ ?_)
    rcases lt_or_ge (chordalDist z a ^ 2) (r a) with hs | hs
    · exact hhle a _ ⟨chordalDist_sq_pos (hne z hz a), hs.trans (hr a a.property)⟩
    · exact (hh0 a _ hs).le
  · have hzΛ : z ∉ Λ := fun hzm ↦ by
      have := hz z hzm
      rw [chordalDist_self, zero_pow two_ne_zero] at this
      exact lt_asymm this (hr0 z hzm)
    have h0 : ∑ a, T a z = 0 := Fintype.sum_eq_zero _ fun a ↦ hh0 a _ (hz a a.property).le
    have h1 : ∑ a, ddbar (T a) z = 0 := Fintype.sum_eq_zero _ fun a ↦ by
      obtain ⟨τ, hτ, -, hτr⟩ := (hterm z hzΛ a).2
      rw [hτ, by_contra fun h ↦ lt_asymm (hτr h) (hz a a.property), neg_zero, zero_div]
    exact ⟨by simp only [h0, add_zero, hφ], by rw [hψd z hzΛ, h1, add_zero]⟩
  · exact exists_inv_pow_le_exp_weight hh0 ⟨a, ha⟩ (hr0 a ha) (hr a ha) (hd a ha) (hC0 ⟨a, ha⟩)
      (hC ⟨a, ha⟩)

end MultSampling
