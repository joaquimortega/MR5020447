/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Beta

/-!
# Estimates of the incomplete beta function (Appendix)

Lemmas 14, 15, 16, 9 and 17. The paper takes a sequence `m_k` with `m_k / k → 0` and says "there are
`k₀`, `m₀` such that for `k ≥ k₀` and `m₀ ≤ m ≤ m_k`". Here the condition is `m₀ ≤ m ≤ δ k`, with
`δ > 0` that does not depend on any sequence. This is stronger, see `exists_forall_le_mul`.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-- The conditions `k ≥ k₀`, `m ≤ m_k` of the paper imply the condition `m ≤ δ k`, if
`m_k / k → 0`. -/
theorem exists_forall_le_mul {ms : ℕ → ℕ} (h : Tendsto (fun k : ℕ ↦ (ms k : ℝ) / k) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ m ≤ ms k, (m : ℝ) ≤ δ * k := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (h.eventually_lt_const hδ)
  refine ⟨max k₁ 1, fun k hk m hm ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast (le_max_right k₁ 1).trans hk
  have := (div_lt_iff₀ hk0).1 (hk₁ k ((le_max_left _ _).trans hk))
  exact (Nat.cast_le.2 hm).trans this.le

/-! ### Elementary inequalities -/

/-- `exp (-t - t²) ≤ 1 - t` for `0 ≤ t ≤ 1/2`. -/
private theorem exp_le_one_sub {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    Real.exp (-t - t ^ 2) ≤ 1 - t := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t + t ^ 2 by positivity)
  have h2 : 0 ≤ 1 - t - t ^ 2 - t ^ 3 := by
    nlinarith [mul_le_mul ht2 ht2 ht (by norm_num), pow_le_pow_left₀ ht ht2 3]
  have h3 : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg t) h2]
  have h4 : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    h3.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -t - t ^ 2 = -(t + t ^ 2) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀
    (Real.exp_pos _)]
  exact h4

/-- `exp (t - t²/2) ≤ 1 + t` for `0 ≤ t`. -/
private theorem exp_le_one_add {t : ℝ} (ht : 0 ≤ t) : Real.exp (t - t ^ 2 / 2) ≤ 1 + t := by
  rw [← Real.le_log_iff_exp_le (by linarith)]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg ht)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg ht 3]

/-- `1 - t ≤ exp (-t - t²/2)` for `0 ≤ t ≤ 1`. -/
private theorem one_sub_le_exp {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ Real.exp (-t - t ^ 2 / 2) := by
  rcases ht1.eq_or_lt with rfl | h
  · rw [sub_self]; positivity
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := t) (by rwa [abs_of_nonneg ht])
  have := sum_le_hasSum (Finset.range 2) (fun i _ ↦ by positivity) hs
  norm_num [Finset.sum_range_succ] at this
  rw [← Real.log_le_iff_le_exp (by linarith)]
  linarith

/-- `exp (-2 n t) ≤ (1 - t)^n` for `0 ≤ t ≤ 1/2`. -/
private theorem exp_le_one_sub_pow {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) (n : ℕ) :
    Real.exp (n * (-2 * t)) ≤ (1 - t) ^ n := by
  rw [Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_le_exp.2 ?_).trans (exp_le_one_sub ht ht2)) _
  nlinarith

/-- A lower bound for `(1 - t)^p (1 + u)^q`, from the bounds of the logarithm of the factors. -/
private theorem exp_le_one_sub_pow_mul_one_add_pow {t u E : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2)
    (hu : 0 ≤ u) {p q : ℕ} (h : E ≤ p * (-t - t ^ 2) + q * (u - u ^ 2 / 2)) :
    Real.exp E ≤ (1 - t) ^ p * (1 + u) ^ q := by
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_sub ht ht2) _)
    (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_add hu) _) (by positivity)
    (pow_nonneg (by linarith) _)

/-- The bound `m! ≤ e √m (m/e)^m`. -/
private theorem factorial_le_exp_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * √m * (m / Real.exp 1) ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]
  field_simp

/-! ### Lemmas 14 and 15 -/

/-- Lemma 14: `k^m (k - m)! / k! ≤ e^m (1 - m/k)^{k-m}`, for all `m ≤ k`. -/
theorem lemma14 {k m : ℕ} (hm : m ≤ k) :
    (k : ℝ) ^ m * (k - m).factorial / k.factorial ≤
      Real.exp m * (1 - (m : ℝ) / k) ^ (k - m) := by
  induction m with
  | zero => simp [Nat.factorial_ne_zero]
  | succ m ih =>
    have ih := ih (by omega)
    obtain ⟨n, hn⟩ : ∃ n, k = m + (n + 1) := ⟨k - m - 1, by omega⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have e1 : k - m = n + 1 := by omega
    have e2 : k - (m + 1) = n := by omega
    have e3 : 1 - (m : ℝ) / k = (n + 1) / k := by
      rw [eq_div_iff hk0.ne', sub_mul, div_mul_cancel₀ _ hk0.ne', hn]; push_cast; ring
    have e4 : 1 - ((m + 1 : ℕ) : ℝ) / k = n / k := by
      rw [eq_div_iff hk0.ne', sub_mul, div_mul_cancel₀ _ hk0.ne', hn]; push_cast; ring
    have key : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (Real.one_add_inv_pow_le_exp (n := n)) (pow_nonneg (Nat.cast_nonneg n) n))
      rw [← mul_pow, add_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn0.ne'), one_mul]
    have step : (k : ℝ) ^ (m + 1) * n.factorial / k.factorial =
        (k : ℝ) ^ m * (n + 1).factorial / k.factorial * (k / (n + 1)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e1, e3] at ih
    rw [e2, e4, step]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have e5 : Real.exp m * (((n : ℝ) + 1) / k) ^ (n + 1) * (k / (n + 1)) =
        Real.exp m / (k : ℝ) ^ n * ((n : ℝ) + 1) ^ n := by
      rw [div_pow, pow_succ, pow_succ]; field_simp
    have e6 : Real.exp ((m + 1 : ℕ) : ℝ) * ((n : ℝ) / k) ^ n =
        Real.exp m / (k : ℝ) ^ n * (Real.exp 1 * (n : ℝ) ^ n) := by
      rw [Nat.cast_add_one, Real.exp_add, div_pow]; ring
    rw [e5, e6]
    exact mul_le_mul_of_nonneg_left key (by positivity)

/-- The Remark after Lemma 14: `k^m (k - m)! / k! ≤ exp(m² / (2k) + o(m² / k))`, with `m³ / (3k²)`
for the term `o(m² / k)`. -/
theorem lemma14_remark {k m : ℕ} (hm : 2 * m ≤ k) :
    (k : ℝ) ^ m * (k - m).factorial / k.factorial ≤
      Real.exp ((m : ℝ) ^ 2 / (2 * k) + (m : ℝ) ^ 3 / (3 * k ^ 2)) := by
  refine (lemma14 (by omega)).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : m = 0 := by omega
    simp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := m / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hk0]
    have : (2 : ℝ) * m ≤ k := by exact_mod_cast hm
    linarith
  have hmx : (m : ℝ) = x * k := by rw [hx, div_mul_cancel₀ _ hk0.ne']
  have hlog : Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_of_nonneg hx0]; linarith)
    have := sum_le_hasSum (Finset.range 3) (fun i _ ↦ by positivity) hs
    norm_num [Finset.sum_range_succ] at this
    linarith
  have hsub : ((k - m : ℕ) : ℝ) = k * (1 - x) := by
    rw [Nat.cast_sub (by omega), hmx]; ring
  have hpow : (1 - x) ^ (k - m) = Real.exp (k * (1 - x) * Real.log (1 - x)) := by
    rw [← hsub, Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rw [hpow, ← Real.exp_add, Real.exp_le_exp]
  have e1 : (m : ℝ) ^ 2 / (2 * k) + (m : ℝ) ^ 3 / (3 * k ^ 2) =
      k * (x ^ 2 / 2 + x ^ 3 / 3) := by
    rw [hmx]; field_simp
  rw [e1, hmx, show x * k + k * (1 - x) * Real.log (1 - x) =
    k * (x + (1 - x) * Real.log (1 - x)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hk0.le
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 - x by linarith)
  have h2 := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx0 3)
  nlinarith

/-- A lower bound for `t^m (1-t)^{k-m}` at `t = (m-x)/k`, `0 ≤ x ≤ c √m`. -/
private theorem lemma15_aux {c x : ℝ} {k m : ℕ} (hc : c ∈ Ioo (0 : ℝ) 1) (hm : 4 ≤ m)
    (hmk : 2 * m ≤ k) (hx0 : 0 ≤ x) (hx : x ≤ c * √m) :
    Real.exp (-2 * c ^ 2) * (((m : ℝ) / k) ^ m * (1 - (m : ℝ) / k) ^ (k - m)) ≤
      (((m : ℝ) - x) / k) ^ m * (1 - ((m : ℝ) - x) / k) ^ (k - m) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : 2 * (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) < m := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkm : (0 : ℝ) < k - m := by linarith
  have hrm : √m * √m = (m : ℝ) := Real.mul_self_sqrt hm0.le
  have h2 : 2 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have : x ≤ √m := hx.trans (by nlinarith [Real.sqrt_nonneg (m : ℝ)])
  have hxm : x ≤ m / 2 := by nlinarith
  have hx2 : x ^ 2 ≤ c ^ 2 * m := by
    have := pow_le_pow_left₀ hx0 hx 2
    rwa [mul_pow, Real.sq_sqrt hm0.le] at this
  set t := x / m with ht
  set u := x / (k - m) with hu
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have ht2 : t ≤ 1 / 2 := by rw [div_le_iff₀ hm0]; linarith
  have e1 : ((m : ℝ) - x) / k = m / k * (1 - t) := by
    rw [ht]; field_simp
  have e2 : 1 - ((m : ℝ) - x) / k = (1 - (m : ℝ) / k) * (1 + u) := by
    rw [hu]; field_simp; ring
  have h0 : 0 ≤ 1 - (m : ℝ) / k := by
    rw [sub_nonneg, div_le_one hk0]; linarith
  have hH : -2 * c ^ 2 ≤ m * (-t - t ^ 2) + ((k - m : ℕ) : ℝ) * (u - u ^ 2 / 2) := by
    rw [Nat.cast_sub (by omega : m ≤ k)]
    have e : m * (-t - t ^ 2) + (k - m) * (u - u ^ 2 / 2) =
        -(x ^ 2 / m) - x ^ 2 / (k - m) / 2 := by
      rw [ht, hu]; field_simp; ring
    have h4 : x ^ 2 / m ≤ c ^ 2 := by rwa [div_le_iff₀ hm0]
    have h5 : x ^ 2 / (k - m) ≤ c ^ 2 := by
      rw [div_le_iff₀ hkm]
      exact hx2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c))
    rw [e]
    nlinarith
  rw [e2, e1, mul_pow, mul_pow]
  calc Real.exp (-2 * c ^ 2) * (((m : ℝ) / k) ^ m * (1 - (m : ℝ) / k) ^ (k - m))
      ≤ ((1 - t) ^ m * (1 + u) ^ (k - m)) *
          (((m : ℝ) / k) ^ m * (1 - (m : ℝ) / k) ^ (k - m)) := by
        exact mul_le_mul_of_nonneg_right (exp_le_one_sub_pow_mul_one_add_pow ht0 ht2 hu0 hH)
          (mul_nonneg (by positivity) (pow_nonneg h0 _))
    _ = ((m : ℝ) / k) ^ m * (1 - t) ^ m *
        ((1 - (m : ℝ) / k) ^ (k - m) * (1 + u) ^ (k - m)) := by ring

/-- `m! (k-m)! / k! ≤ e √m ψ(m/k)` where `ψ(t) = t^m (1-t)^{k-m}`: Lemma 14 and Stirling's
formula. -/
private theorem lemma15_peak {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    (m.factorial : ℝ) * (k - m).factorial / k.factorial ≤
      Real.exp 1 * √m * (((m : ℝ) / k) ^ m * (1 - (m : ℝ) / k) ^ (k - m)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h14 := lemma14 hmk
  have hst := factorial_le_exp_sqrt hm
  have : 0 ≤ 1 - (m : ℝ) / k := by
    rw [sub_nonneg, div_le_one hk0]; exact_mod_cast hmk
  have hA : ((k - m).factorial : ℝ) / k.factorial ≤
      Real.exp m * (1 - (m : ℝ) / k) ^ (k - m) / (k : ℝ) ^ m := by
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_comm]
    exact h14
  rw [mul_div_assoc]
  refine (mul_le_mul hst hA (by positivity) (by positivity)).trans_eq ?_
  have e : Real.exp m = Real.exp 1 ^ m := by rw [← Real.exp_natCast_mul, mul_one]
  rw [e, div_pow, div_pow]
  field_simp

/-- Lemma 15: the mass of `t^m (1 - t)^{k-m}` in `[(m - c √m)/k, m/k]` is at least a fixed part of
the total mass. -/
theorem lemma15 {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ m₀ : ℕ, ∀ k m : ℕ, m₀ ≤ m → (m : ℝ) ≤ δ * k →
      C * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (k - m) ≤
        ∫ t in ((m - c * √m) / k : ℝ)..(m / k), t ^ m * (1 - t) ^ (k - m) := by
  have hc0 := hc.1
  refine ⟨c * Real.exp (-2 * c ^ 2) / Real.exp 1, by positivity, 1 / 2, by norm_num, 4,
    fun k m hm hmk ↦ ?_⟩
  have h2mk : 2 * m ≤ k := by exact_mod_cast (show (2 : ℝ) * m ≤ k by linarith)
  have hmkn : m ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have : 0 < √m := Real.sqrt_pos.2 hm0
  set P := ((m : ℝ) / k) ^ m * (1 - (m : ℝ) / k) ^ (k - m) with hP
  have hlow : c * √m / k * (Real.exp (-2 * c ^ 2) * P) ≤
      ∫ t in ((m - c * √m) / k : ℝ)..(m / k), t ^ m * (1 - t) ^ (k - m) := by
    have hle : ((m : ℝ) - c * √m) / k ≤ m / k :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hk0.le
    have := intervalIntegral.integral_mono_on (μ := volume) hle
      (intervalIntegrable_const (c := Real.exp (-2 * c ^ 2) * P))
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ m * (1 - t) ^ (k - m)).intervalIntegrable _ _)
      (fun t ht ↦ by
        have h1 := (div_le_iff₀ hk0).1 ht.1
        have h2 := (le_div_iff₀ hk0).1 ht.2
        have := lemma15_aux (x := m - t * k) hc hm h2mk (by linarith) (by linarith)
        rwa [sub_sub_cancel, mul_div_cancel_right₀ _ hk0.ne'] at this)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine le_of_eq_of_le ?_ this
    rw [div_sub_div_same, sub_sub_cancel]
  refine le_trans ?_ hlow
  have hpk := lemma15_peak (by omega : 1 ≤ m) hmkn
  rw [← hP] at hpk
  have htot : ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (k - m) ≤
      (m.factorial : ℝ) * (k - m).factorial / k.factorial / k := by
    rw [integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hmkn, Nat.factorial_succ, div_div]
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial])
  refine (mul_le_mul_of_nonneg_left (htot.trans (div_le_div_of_nonneg_right hpk hk0.le))
    (by positivity)).trans_eq ?_
  field_simp

/-! ### Lemma 16 -/

/-- The exponent estimate in the proof of Lemma 16(a). -/
private theorem lemma16_aux {a s m k : ℝ} (ha : 0 < a) (hm : 25 * a ^ 2 ≤ m) (hmk : 10 * m ≤ k)
    (hs1 : m - a * √m ≤ s) (hs2 : s ≤ m) :
    4 * m / 5 ≤ s ∧ a / √s ≤ 1 / 2 ∧
      -3 * a ^ 2 ≤ m * (-(a / √s) - (a / √s) ^ 2) +
        (k - m) * (a * √s / (k - s) - (a * √s / (k - s)) ^ 2 / 2) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hm0 : 0 < m := by linarith
  have h5 : 5 * a ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have hrm : √m * √m = m := Real.mul_self_sqrt hm0.le
  have h6 : a * √m ≤ m / 5 := by
    nlinarith [mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg m)]
  have hs45 : 4 * m / 5 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hr : 0 < √s := Real.sqrt_pos.2 hs0
  have : √s * √s = s := Real.mul_self_sqrt hs0.le
  have h2a : 2 * a ≤ √s := Real.le_sqrt_of_sq_le (by linarith)
  have ht2 : a / √s ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
  refine ⟨hs45, ht2, ?_⟩
  have hks : 0 < k - s := by linarith
  have h1 : m * (a / √s) ^ 2 ≤ 5 / 4 * a ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs0.le, mul_div_assoc', div_le_iff₀ hs0]
    nlinarith
  have h2 : (k - m) * (a * √s / (k - s)) ^ 2 ≤ a ^ 2 / 9 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hs0.le, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h3 : (k - m) * s ≤ (k - s) * ((k - s) / 9) :=
      mul_le_mul (by linarith) (by linarith) hs0.le hks.le
    nlinarith [mul_le_mul_of_nonneg_left h3 ha2.le]
  have h3 : m * (a / √s) - (k - m) * (a * √s / (k - s)) ≤ 5 / 4 * a ^ 2 := by
    have e : m * (a / √s) - (k - m) * (a * √s / (k - s)) = a * k * (m - s) / (√s * (k - s)) := by
      field_simp; rw [Real.sq_sqrt hs0.le]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h4 : √m ≤ 9 / 8 * √s := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hs0.le]; linarith
    have h7 : m - s ≤ a * (9 / 8 * √s) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_left h4 ha.le)
    have h8 : k ≤ 10 / 9 * (k - s) := by linarith
    have h9 : k * (m - s) ≤ 10 / 9 * (k - s) * (a * (9 / 8 * √s)) :=
      mul_le_mul h8 h7 (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h9 ha.le]
  nlinarith

/-- Lemma 16(a), for `s ∈ [m - a √m, m]`. -/
theorem lemma16_a {a : ℝ} (ha : 0 ≤ a) : ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ k m : ℕ,
    m₀ ≤ m → (m : ℝ) ≤ δ * k → ∀ s ∈ Icc (m - a * √m) (m : ℝ),
      Real.exp (-3 * a ^ 2) * (s ^ m * (1 - s / k) ^ (k - m)) ≤
        (s - a * √s) ^ m * (1 - (s - a * √s) / k) ^ (k - m) := by
  rcases ha.eq_or_lt with rfl | ha0
  · exact ⟨1, one_pos, 0, fun k m _ _ s _ ↦ by simp⟩
  refine ⟨1 / 10, by norm_num, ⌈25 * a ^ 2⌉₊, fun k m hm hmk s hs ↦ ?_⟩
  have hm' : 25 * a ^ 2 ≤ m := Nat.ceil_le.1 hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm'
  have hmk' : 10 * (m : ℝ) ≤ k := by linarith
  have hmkn : m ≤ k := by exact_mod_cast (show (m : ℝ) ≤ k by linarith)
  obtain ⟨hs45, ht2, hH⟩ := lemma16_aux ha0 hm' hmk' hs.1 hs.2
  have hs0 : 0 < s := by linarith
  have hsm := hs.2
  have hk0 : (0 : ℝ) < k := by linarith
  have hks : 0 < (k : ℝ) - s := by linarith
  have : 0 < √s := Real.sqrt_pos.2 hs0
  have hrr : √s * √s = s := Real.mul_self_sqrt hs0.le
  set t := a / √s with ht
  set u := a * √s / (k - s) with hu
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have e1 : s - a * √s = s * (1 - t) := by
    rw [ht]; field_simp; linear_combination (-a) * hrr
  have e2 : 1 - (s - a * √s) / k = (1 - s / k) * (1 + u) := by
    rw [hu]; field_simp; ring
  have h0 : 0 ≤ 1 - s / k := by
    rw [sub_nonneg, div_le_one hk0]; linarith
  rw [← Nat.cast_sub hmkn] at hH
  rw [e1] at e2 ⊢
  rw [e2, mul_pow, mul_pow]
  calc Real.exp (-3 * a ^ 2) * (s ^ m * (1 - s / k) ^ (k - m))
      ≤ ((1 - t) ^ m * (1 + u) ^ (k - m)) * (s ^ m * (1 - s / k) ^ (k - m)) := by
        exact mul_le_mul_of_nonneg_right (exp_le_one_sub_pow_mul_one_add_pow ht0 ht2 hu0 hH)
          (mul_nonneg (by positivity) (pow_nonneg h0 _))
    _ = s ^ m * (1 - t) ^ m * ((1 - s / k) ^ (k - m) * (1 + u) ^ (k - m)) := by ring

/-- Lemma 16(b): for `m ≤ j ≤ k` and `s ∈ [a², m]`. -/
theorem lemma16_b {a : ℝ} (ha : 0 ≤ a) {k m j : ℕ} (hmj : m ≤ j) (hjk : j ≤ k)
    {s : ℝ} (hs : s ∈ Icc (a ^ 2) (m : ℝ)) :
    (s - a * √s) ^ j * (1 - (s - a * √s) / k) ^ (k - j) ≤
      Real.exp (-a ^ 2 / 2) * (s ^ j * (1 - s / k) ^ (k - j)) := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hsj : s ≤ j := hs.2.trans (by exact_mod_cast hmj)
  have hsk : s ≤ k := hsj.trans (by exact_mod_cast hjk)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le hs0 hsk
  have hr : 0 < √s := Real.sqrt_pos.2 hs0
  have hrr : √s * √s = s := Real.mul_self_sqrt hs0.le
  have har : a ≤ √s := Real.le_sqrt_of_sq_le hs.1
  set t := a / √s with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hr).2 har
  have e1 : s - a * √s = s * (1 - t) := by
    rw [ht]; field_simp; linear_combination (-a) * hrr
  have h1 : (1 - t) ^ j ≤ Real.exp (j * (-t - t ^ 2 / 2)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp ht0 ht1) _
  have hjt : a ^ 2 ≤ j * t ^ 2 := by
    rw [ht, div_pow, Real.sq_sqrt hs0.le, mul_div_assoc', le_div_iff₀ hs0, mul_comm (j : ℝ)]
    exact mul_le_mul_of_nonneg_left hsj (sq_nonneg _)
  have : 0 ≤ 1 - t := by linarith
  rcases hjk.eq_or_lt with rfl | hlt
  · rw [Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one, e1, mul_pow, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.2 ?_)) (by positivity)
    have : 0 ≤ (j : ℝ) * t := by positivity
    linarith
  have hsk' : s < k := hsj.trans_lt (by exact_mod_cast hlt)
  have : 0 < (k : ℝ) - s := by linarith
  set u := a * √s / (k - s) with hu
  have hu0 : 0 ≤ u := by positivity
  have e2 : 1 - (s - a * √s) / k = (1 - s / k) * (1 + u) := by
    rw [hu]; field_simp; ring
  have h2 : (1 + u) ^ (k - j) ≤ Real.exp (((k - j : ℕ) : ℝ) * u) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact Real.add_one_le_exp u) _
  have hexp : j * (-t - t ^ 2 / 2) + ((k - j : ℕ) : ℝ) * u ≤ -a ^ 2 / 2 := by
    have h3 : ((k - j : ℕ) : ℝ) * u - j * t ≤ 0 := by
      have e : ((k - j : ℕ) : ℝ) * u - j * t = a * k * (s - j) / (√s * (k - s)) := by
        rw [Nat.cast_sub hjk, hu, ht]; field_simp; rw [Real.sq_sqrt hs0.le]; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
    linarith
  have h0 : 0 ≤ 1 - s / k := by
    rw [sub_nonneg, div_le_one hk0]; exact hsk
  rw [e1] at e2 ⊢
  rw [e2, mul_pow, mul_pow]
  calc s ^ j * (1 - t) ^ j * ((1 - s / k) ^ (k - j) * (1 + u) ^ (k - j))
      = ((1 - t) ^ j * (1 + u) ^ (k - j)) * (s ^ j * (1 - s / k) ^ (k - j)) := by ring
    _ ≤ Real.exp (-a ^ 2 / 2) * (s ^ j * (1 - s / k) ^ (k - j)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (pow_nonneg h0 _))
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 hexp

/-! ### The function `s^j (1 - s/k)^{k-j}` -/

/-- The function `s^j (1 - s/k)^{k-j}`: it is `k^j ψ_{j,k}(s/k)`, with the function
`ψ_{j,k}(t) = t^j (1 - t)^{k-j}` of the paper. -/
private noncomputable def betaKernel (k j : ℕ) (s : ℝ) : ℝ := s ^ j * (1 - s / k) ^ (k - j)

/-- `betaKernel k j` is continuous. -/
private theorem continuous_betaKernel (k j : ℕ) : Continuous (betaKernel k j) := by
  unfold betaKernel
  fun_prop

/-- `betaKernel k j` is nonnegative on `[0, k]`. -/
private theorem betaKernel_nonneg {k : ℕ} (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) k) :
    0 ≤ betaKernel k j s :=
  mul_nonneg (pow_nonneg hs.1 _)
    (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hs.2 (Nat.cast_nonneg k))) _)

/-- The change of variables `s = k t`. -/
private theorem integral_betaKernel {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (A B : ℝ) :
    ∫ s in A..B, betaKernel k j s =
      (k : ℝ) ^ (j + 1) * ∫ t in (A / k)..(B / k), t ^ j * (1 - t) ^ (k - j) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : betaKernel k j =
      fun s ↦ (k : ℝ) ^ j * ((fun t : ℝ ↦ t ^ j * (1 - t) ^ (k - j)) (s / k)) := by
    funext s
    dsimp only [betaKernel]
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hk0]
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ ↦ t ^ j * (1 - t) ^ (k - j)) hk0, smul_eq_mul,
    pow_succ, mul_assoc]

/-- The incomplete beta function `I(j + 1, k - j + 1; A/k)` in terms of `betaKernel`. -/
private theorem incBeta_div_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (A : ℝ) :
    incBeta j (k - j) (A / k) =
      (∫ s in (0 : ℝ)..A, betaKernel k j s) / ∫ s in (0 : ℝ)..k, betaKernel k j s := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [integral_betaKernel hk, integral_betaKernel hk, zero_div, div_self hk0,
    mul_div_mul_left _ _ (pow_ne_zero _ hk0), incBeta]

/-- The integral of `betaKernel k j` over `[0, k]` is positive. -/
private theorem integral_betaKernel_pos {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    0 < ∫ s in (0 : ℝ)..k, betaKernel k j s := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [integral_betaKernel hk, zero_div, div_self hk0.ne']
  exact mul_pos (pow_pos hk0 _) (integral_pow_mul_one_sub_pow_pos _ _)

/-! ### The change of variables `u = s - a √s` -/

/-- For `s ≥ a²`, `s - a √s ≥ 0` and its derivative is between `1/2` and `1`. -/
private theorem sub_mul_sqrt_nonneg_and_deriv_mem {a s : ℝ} (ha : 0 < a) (hs : a ^ 2 ≤ s) :
    0 ≤ s - a * √s ∧ 1 - a * (1 / (2 * √s)) ∈ Icc (1 / 2 : ℝ) 1 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hr : 0 < √s := Real.sqrt_pos.2 hs0
  have har : a ≤ √s := Real.le_sqrt_of_sq_le hs
  have h : a * (1 / (2 * √s)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, by linarith, sub_le_self _ (by positivity)⟩
  have := mul_le_mul_of_nonneg_right har hr.le
  rwa [Real.mul_self_sqrt hs0.le, ← sub_nonneg] at this

/-- `s ↦ s - a √s` increases: the values at `x ≤ y` for `y ≥ a²`. -/
private theorem sub_mul_sqrt_le_sub_mul_sqrt {a x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ha : a ^ 2 ≤ y) : x - a * √x ≤ y - a * √y := by
  have h1 : a ≤ √y := Real.le_sqrt_of_sq_le ha
  have h2 : a * (√y - √x) ≤ (√y + √x) * (√y - √x) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x])
      (sub_nonneg.2 (Real.sqrt_le_sqrt hxy))
  nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt (hx.trans hxy)]

/-- The change of variables `u = s - a √s` in an integral over `[A, B]`, `a² ≤ A`. -/
private theorem integral_comp_sub_mul_sqrt {a A B : ℝ} (ha : 0 < a) (hA : a ^ 2 ≤ A)
    (hAB : A ≤ B) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun s ↦ f (s - a * √s) * (1 - a * (1 / (2 * √s)))) volume A B ∧
      ∫ s in A..B, f (s - a * √s) * (1 - a * (1 / (2 * √s))) =
        ∫ u in (A - a * √A)..(B - a * √B), f u := by
  have h0 : ∀ s ∈ Icc A B, 0 < s := fun s hs ↦
    lt_of_lt_of_le (by positivity) (hA.trans hs.1)
  have hg : Continuous fun s : ℝ ↦ s - a * √s := by fun_prop
  have hd : ContinuousOn (fun s ↦ 1 - a * (1 / (2 * √s))) (Icc A B) := by
    refine continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.div (by fun_prop) fun s hs ↦ ?_))
    have := h0 s hs
    positivity
  rw [← uIcc_of_le hAB] at hd
  refine ⟨((hf.comp hg).continuousOn.mul hd).intervalIntegrable,
    intervalIntegral.integral_comp_mul_deriv'' hg.continuousOn (fun s hs ↦ ?_) hd
      hf.continuousOn⟩
  rw [min_eq_left hAB, max_eq_right hAB] at hs
  exact ((hasDerivAt_id s).sub
    ((Real.hasDerivAt_sqrt (h0 s ⟨hs.1.le, hs.2.le⟩).ne').const_mul a)).hasDerivWithinAt

/-- If `c f(s) ≤ f(s - a √s)` in `[A, B]`, then the integral of `f` over `[0, B - a √B]` is at least
`c / 2` times the one over `[A, B]`. -/
private theorem mul_integral_le_two_mul_integral {a c A B : ℝ} (ha : 0 < a) (hA : a ^ 2 ≤ A)
    (hAB : A ≤ B) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ s ∈ Icc 0 B, 0 ≤ f s)
    (h : ∀ s ∈ Icc A B, c * f s ≤ f (s - a * √s)) :
    c * ∫ s in A..B, f s ≤ 2 * ∫ u in (0 : ℝ)..(B - a * √B), f u := by
  obtain ⟨hi, he⟩ := integral_comp_sub_mul_sqrt ha hA hAB hf
  have hA0 : 0 ≤ A := (sq_nonneg a).trans hA
  have hB : B - a * √B ≤ B := sub_le_self _ (by positivity)
  have h1 : c * ∫ s in A..B, f s ≤
      2 * ∫ s in A..B, f (s - a * √s) * (1 - a * (1 / (2 * √s))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hAB ((hf.const_mul _).intervalIntegrable _ _)
      (hi.const_mul _) fun s hs ↦ ?_
    obtain ⟨h2, h3, -⟩ := sub_mul_sqrt_nonneg_and_deriv_mem ha (hA.trans hs.1)
    have h4 := mul_le_mul_of_nonneg_left h3
      (hf0 _ ⟨h2, (sub_le_self _ (by positivity)).trans hs.2⟩)
    linarith [h s hs]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [he]
  exact intervalIntegral.integral_mono_interval (sub_mul_sqrt_nonneg_and_deriv_mem ha hA).1
    (sub_mul_sqrt_le_sub_mul_sqrt hA0 hAB (hA.trans hAB)) le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hf0 s ⟨hs.1.le, hs.2.trans hB⟩)
    (hf.intervalIntegrable _ _)

/-- If `f(s - a √s) ≤ c f(s)` in `[a², B]`, then the integral of `f` over `[0, B - a √B]` is at most
`c` times the one over `[0, B]`. -/
private theorem integral_le_mul_integral {a c B : ℝ} (ha : 0 < a) (hB : a ^ 2 ≤ B) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ s ∈ Icc 0 B, 0 ≤ f s)
    (h : ∀ s ∈ Icc (a ^ 2) B, f (s - a * √s) ≤ c * f s) :
    ∫ u in (0 : ℝ)..(B - a * √B), f u ≤ c * ∫ s in (0 : ℝ)..B, f s := by
  obtain ⟨hi, he⟩ := integral_comp_sub_mul_sqrt ha le_rfl hB hf
  rw [Real.sqrt_sq ha.le, ← sq, sub_self] at he
  have h1 : ∫ s in (a ^ 2)..B, f (s - a * √s) * (1 - a * (1 / (2 * √s))) ≤
      ∫ s in (a ^ 2)..B, c * f s := by
    refine intervalIntegral.integral_mono_on hB hi ((hf.const_mul _).intervalIntegrable _ _)
      fun s hs ↦ ?_
    obtain ⟨h2, -, h3⟩ := sub_mul_sqrt_nonneg_and_deriv_mem ha hs.1
    exact (mul_le_of_le_one_right
      (hf0 _ ⟨h2, (sub_le_self _ (by positivity)).trans hs.2⟩) h3).trans (h s hs)
  rw [← he]
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact intervalIntegral.integral_mono_interval (sq_nonneg a) hB le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hf0 s ⟨hs.1.le, hs.2⟩)
    (hf.intervalIntegrable _ _)

/-! ### Lemma 9 -/

/-- The main estimate in the proof of Lemma 9(a), the case `j = n`, from the conclusions of
Lemmas 15 and 16(a). -/
private theorem lemma9_a_aux {a C : ℝ} {k n : ℕ} (ha : 1 ≤ a) (hn : 4 * a ^ 2 ≤ n) (hnk : n ≤ k)
    (h16 : ∀ s ∈ Icc (n - a * √n) (n : ℝ),
      Real.exp (-3 * a ^ 2) * betaKernel k n s ≤ betaKernel k n (s - a * √s))
    (h15 : C * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ (k - n) ≤
      ∫ t in ((n - 1 / 2 * √n) / k : ℝ)..(n / k), t ^ n * (1 - t) ^ (k - n)) :
    C * Real.exp (-3 * a ^ 2) / 2 ≤ incBeta n (k - n) ((n - a * √n) / k) := by
  have ha0 : 0 < a := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hk : 1 ≤ k := (Nat.cast_pos.1 hn0).trans_le hnk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2a : 2 * a ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have han : a * √n ≤ n / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h2a (Real.sqrt_nonneg n), Real.mul_self_sqrt hn0.le]
  have haA : a ^ 2 ≤ n - a * √n := by linarith
  have hf0 : ∀ s ∈ Icc (0 : ℝ) n, 0 ≤ betaKernel k n s := fun s hs ↦
    betaKernel_nonneg n ⟨hs.1, hs.2.trans (Nat.cast_le.2 hnk)⟩
  have h1 := mul_integral_le_two_mul_integral ha0 haA (sub_le_self _ (by positivity))
    (continuous_betaKernel k n) hf0 h16
  have h2 : ∫ s in (n - 1 / 2 * √n : ℝ)..n, betaKernel k n s ≤
      ∫ s in (n - a * √n : ℝ)..n, betaKernel k n s :=
    intervalIntegral.integral_mono_interval
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) _)
      (sub_le_self _ (by positivity)) le_rfl
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hf0 s ⟨((sq_nonneg a).trans haA).trans hs.1.le, hs.2⟩)
      ((continuous_betaKernel k n).intervalIntegrable _ _)
  have h3 : C * ∫ s in (0 : ℝ)..k, betaKernel k n s ≤
      ∫ s in (n - 1 / 2 * √n : ℝ)..n, betaKernel k n s := by
    rw [integral_betaKernel hk, integral_betaKernel hk, zero_div, div_self hk0.ne', mul_left_comm]
    exact mul_le_mul_of_nonneg_left h15 (by positivity)
  rw [incBeta_div_eq hk, le_div_iff₀ (integral_betaKernel_pos hk n)]
  have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) (Real.exp_pos (-3 * a ^ 2)).le
  linarith

/-- Lemma 9(a). The hypothesis `a² ≤ m`, implied by `m₀ ≤ m`, is part of the conclusion. -/
theorem lemma9_a {a : ℝ} (ha : 0 ≤ a) : ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ,
    ∀ k m : ℕ, m₀ ≤ m → (m : ℝ) ≤ δ * k → a ^ 2 ≤ m ∧
      ∀ j < m, ε ≤ incBeta j (k - j) ((m - a * √m) / k) := by
  set b := max a 1
  have hab : a ≤ b := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  obtain ⟨δ₁, hδ₁, m₁, h16⟩ := lemma16_a hb0
  obtain ⟨C, hC, δ₂, hδ₂, m₂, h15⟩ := lemma15 (c := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨C * Real.exp (-3 * b ^ 2) / 2, by positivity, min (min δ₁ δ₂) 1,
    lt_min (lt_min hδ₁ hδ₂) one_pos, max (max m₁ m₂) ⌈4 * b ^ 2⌉₊ + 1, fun k m hm hmk ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hnb : 4 * b ^ 2 ≤ n := Nat.ceil_le.1 (by omega)
  have hle : ∀ δ, min (min δ₁ δ₂) 1 ≤ δ → ((n + 1 : ℕ) : ℝ) ≤ δ * k := fun δ h ↦
    hmk.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))
  have hnm : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.le_succ
  have hnk : n + 1 ≤ k := by exact_mod_cast (hle 1 (min_le_right _ _)).trans_eq (one_mul _)
  have hbn : b ^ 2 ≤ n := by linarith [sq_nonneg b]
  have hbm := hbn.trans hnm
  refine ⟨(pow_le_pow_left₀ ha hab 2).trans hbm, fun j hj ↦ ?_⟩
  have hmain := lemma9_a_aux hb1 hnb (by omega)
    (h16 k n (by omega) (hnm.trans (hle _ ((min_le_left _ _).trans (min_le_left _ _)))))
    (h15 k n (by omega) (hnm.trans (hle _ ((min_le_left _ _).trans (min_le_right _ _)))))
  have hlow : 0 ≤ (n - b * √n) / k := div_nonneg
    (sub_mul_sqrt_nonneg_and_deriv_mem (by linarith) hbn).1 (Nat.cast_nonneg k)
  have hmid : (n - b * √n) / k ≤ (((n + 1 : ℕ) : ℝ) - a * √(n + 1 : ℕ)) / k :=
    div_le_div_of_nonneg_right ((sub_mul_sqrt_le_sub_mul_sqrt (Nat.cast_nonneg n) hnm hbm).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)) _))
      (Nat.cast_nonneg k)
  have hhigh : (((n + 1 : ℕ) : ℝ) - a * √(n + 1 : ℕ)) / k ≤ 1 :=
    div_le_one_of_le₀ ((sub_le_self _ (by positivity)).trans (Nat.cast_le.2 hnk))
      (Nat.cast_nonneg k)
  exact hmain.trans ((incBeta_mono _ _ hlow hmid hhigh).trans
    (incBeta_anti (Nat.lt_succ_iff.1 hj) (by omega) (hlow.trans hmid) hhigh))

/-- Lemma 9(b), with `a` that depends only on `ε`. -/
theorem lemma9_b {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ ∀ k m : ℕ, a ^ 2 ≤ m →
    ∀ j ∈ Finset.Icc m k,
      incBeta j (k - j) ((m - a * √m) / k) ≤ ε * incBeta j (k - j) (m / k) := by
  set a := √(2 * |Real.log ε|) + 1 with hadef
  have ha : 0 < a := by positivity
  have haε : Real.exp (-a ^ 2 / 2) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε]
    have h1 := Real.sq_sqrt (show 0 ≤ 2 * |Real.log ε| by positivity)
    have h2 := Real.sqrt_nonneg (2 * |Real.log ε|)
    have h3 := neg_abs_le (Real.log ε)
    have : 2 * |Real.log ε| ≤ a ^ 2 := by rw [hadef]; nlinarith
    linarith
  refine ⟨a, ha, fun k m ham j hj ↦ ?_⟩
  obtain ⟨hmj, hjk⟩ := Finset.mem_Icc.1 hj
  have hmk : m ≤ k := hmj.trans hjk
  have hk : 1 ≤ k :=
    (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) ham : (0 : ℝ) < m)).trans_le hmk
  have hf0 : ∀ s ∈ Icc (0 : ℝ) m, 0 ≤ betaKernel k j s := fun s hs ↦
    betaKernel_nonneg j ⟨hs.1, hs.2.trans (Nat.cast_le.2 hmk)⟩
  have key := integral_le_mul_integral ha ham hε.le (continuous_betaKernel k j) hf0 fun s hs ↦
    (lemma16_b ha.le hmj hjk hs).trans
      (mul_le_mul_of_nonneg_right haε (hf0 s ⟨(sq_nonneg a).trans hs.1, hs.2⟩))
  rw [incBeta_div_eq hk, incBeta_div_eq hk, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (integral_betaKernel_pos hk j).le

/-- A lower bound that depends only on `m`, for `2m ≤ k`: one term of the binomial sum
`incBeta_eq_sum`. -/
private theorem le_incBeta_of_two_mul_le {k m j : ℕ} (hmk : 2 * m ≤ k) (hj : j < m) :
    Real.exp (-2 * m) / (2 ^ m * m.factorial) ≤ incBeta j (k - j) (m / k) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (by omega)
  set x : ℝ := m / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hk0]
    have : (2 : ℝ) * m ≤ k := by exact_mod_cast hmk
    linarith
  refine le_trans ?_ (incBeta_anti (Nat.le_sub_one_of_lt hj) (by omega) hx0 (by linarith))
  rw [incBeta_eq_sum (by omega : m - 1 ≤ k), Nat.sub_add_cancel (by omega : 1 ≤ m)]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg (by linarith) _))
    (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  have hchoose : 1 / (2 ^ m * m.factorial : ℝ) ≤ ((k + 1).choose m : ℝ) * x ^ m := by
    have h1 : (k : ℝ) / 2 ≤ ((k + 1 + 1 - m : ℕ) : ℝ) := by
      rw [div_le_iff₀ two_pos]
      exact_mod_cast (by omega : k ≤ (k + 1 + 1 - m) * 2)
    calc 1 / (2 ^ m * m.factorial : ℝ) = (1 / 2) ^ m / m.factorial := by
          rw [div_pow, one_pow, div_div]
      _ ≤ (k / 2 * x) ^ m / m.factorial := by
          gcongr
          rw [hx, div_mul_div_cancel₀' hk0.ne']
          linarith
      _ = (k / 2) ^ m / m.factorial * x ^ m := by rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.pow_le_choose m (k + 1)))
            (pow_nonneg hx0 _)
          gcongr
  have hpow : Real.exp (-2 * m) ≤ (1 - x) ^ (k + 1 - m) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_one_sub_pow hx0 hx2 _)
    have h1 : ((k + 1 - m : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    have h2 : k * x = m := by rw [hx, mul_div_cancel₀ _ hk0.ne']
    linarith [mul_le_mul_of_nonneg_right h1 hx0]
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul hchoose hpow (Real.exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))

/-- The case `a = 0` of Lemma 9(a) for all `m`, also the small ones. -/
theorem exists_le_incBeta : ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k m : ℕ,
    (m : ℝ) ≤ δ * k → ∀ j < m, ε ≤ incBeta j (k - j) (m / k) := by
  obtain ⟨ε, hε, δ, hδ, m₀, h⟩ := lemma9_a (a := 0) le_rfl
  refine ⟨min ε (Real.exp (-2 * m₀) / (2 ^ m₀ * m₀.factorial)), lt_min hε (by positivity),
    min δ (1 / 2), lt_min hδ (by norm_num), fun k m hmk j hj ↦ ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_or_gt m₀ m with hm₀ | hm₀
  · have := (h k m hm₀ (hmk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk))).2 j hj
    rw [zero_mul, sub_zero] at this
    exact (min_le_left _ _).trans this
  have hmk2 : 2 * m ≤ k := by
    have := hmk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk)
    exact_mod_cast (show (2 : ℝ) * m ≤ k by linarith)
  refine (min_le_right _ _).trans (le_trans ?_ (le_incBeta_of_two_mul_le hmk2 hj))
  have hmm : (m : ℝ) ≤ m₀ := Nat.cast_le.2 hm₀.le
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by positivity) ?_
  exact mul_le_mul (pow_le_pow_right₀ one_le_two hm₀.le)
    (Nat.cast_le.2 (Nat.factorial_le hm₀.le)) (by positivity) (by positivity)

/-! ### Lemma 17 -/

/-- The incomplete binomial sum `F_{k,m}(x) = (1 + x)^{-k} ∑_{j < m} (k choose j) x^j`. -/
@[expose] noncomputable def binomSum (k m : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range m, (k.choose j : ℝ) * x ^ j) / (1 + x) ^ k

/-- The inequality `(1 + x) N' ≤ k N` for the numerator `N` of `binomSum`. -/
private theorem binomSum_deriv_le (k m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * ∑ j ∈ Finset.range m, (k.choose j : ℝ) * (j * x ^ (j - 1)) ≤
      k * ∑ j ∈ Finset.range m, (k.choose j : ℝ) * x ^ j := by
  rcases m with _ | n
  · simp
  have h1 : ∑ j ∈ Finset.range (n + 1), (k.choose j : ℝ) * (j * x ^ (j - 1)) =
      ∑ i ∈ Finset.range n, ((k : ℝ) - i) * (k.choose i) * x ^ i := by
    rw [Finset.sum_range_succ']
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : (k.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = (k.choose i) * ((k : ℝ) - i) := by
      rcases le_or_gt i k with hi | hi
      · rw [← Nat.cast_sub hi]; exact_mod_cast Nat.choose_succ_right_eq k i
      · rw [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [← mul_assoc, h]; ring
  have h2 : x * ∑ j ∈ Finset.range (n + 1), (k.choose j : ℝ) * (j * x ^ (j - 1)) =
      ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (k.choose j) * x ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [add_mul, one_mul, h2, h1, Finset.sum_range_succ (fun j ↦ (j : ℝ) * (k.choose j) * x ^ j),
    Finset.sum_range_succ (fun j ↦ (k.choose j : ℝ) * x ^ j), mul_add, Finset.mul_sum,
    ← add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)) ?_
  rcases le_or_gt n k with hn | hn
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt hn]; simp

/-- `F_{k,m}` decreases on `[0, ∞)`. -/
theorem antitoneOn_binomSum (k m : ℕ) : AntitoneOn (binomSum k m) (Ici 0) := by
  set N : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range m, (k.choose j : ℝ) * x ^ j with hN
  set N' : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range m, (k.choose j : ℝ) * (j * x ^ (j - 1)) with hN'
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (binomSum k m)
      ((N' x * (1 + x) ^ k - N x * (k * (1 + x) ^ (k - 1) * 1)) / ((1 + x) ^ k) ^ 2) x := by
    intro x hx
    have hx' : 0 < 1 + x := by
      have : (0 : ℝ) ≤ x := hx
      linarith
    have h1 : HasDerivAt N (N' x) x :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j x).const_mul _
    exact h1.div (((hasDerivAt_id x).const_add 1).pow k) (pow_pos hx' k).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
  have hx0 : (0 : ℝ) ≤ x := interior_subset (s := Ici 0) hx
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h := binomSum_deriv_le k m hx0
  rw [sub_nonpos, mul_one]
  rcases k with _ | k
  · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, pow_zero, mul_one] at h ⊢
    exact nonpos_of_mul_nonpos_right h (by linarith)
  · rw [Nat.add_sub_cancel, pow_succ]
    have := mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith : 0 ≤ 1 + x) k)
    simp only [hN, hN']
    linarith

/-- The terms of the binomial sum increase up to `j = m - 1` at `x = m / (k - m)`. -/
private theorem term_mono {k m i j : ℕ} (hmk : m < k) (hij : i ≤ j) (hj : j < m) :
    (k.choose i : ℝ) * ((m : ℝ) / (k - m)) ^ i ≤
      (k.choose j : ℝ) * ((m : ℝ) / (k - m)) ^ j := by
  have hkm : (0 : ℝ) < k - m := by
    rw [sub_pos]; exact_mod_cast hmk
  set ρ : ℝ := (m : ℝ) / (k - m) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    have h : (k.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (k.choose j) * ((k : ℝ) - j) := by
      rw [← Nat.cast_sub (by omega : j ≤ k)]; exact_mod_cast Nat.choose_succ_right_eq k j
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ ρ * ((k : ℝ) - j) := by
      have hjm : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj.le
      have hkj : (k : ℝ) - m ≤ k - j := by
        have : (j : ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
        linarith
      refine hjm.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hkj hρ0))
      rw [hρ, div_mul_cancel₀ _ hkm.ne']
    have h2 : (k.choose j : ℝ) ≤ (k.choose (j + 1)) * ρ := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity)
      rw [mul_right_comm _ ρ, h, mul_assoc, mul_comm _ ρ]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    rw [pow_succ' ρ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0 _)

/-- The weights of the binomial law of parameter `m / k` in terms of `ρ = m / (k - m)`. -/
private theorem pow_div_one_add_pow_eq {k m i : ℕ} (hmk : m < k) (hi : i ≤ k) :
    ((m : ℝ) / (k - m)) ^ i / (1 + (m : ℝ) / (k - m)) ^ k =
      ((m : ℝ) / k) ^ i * (1 - (m : ℝ) / k) ^ (k - i) := by
  have hkm : (0 : ℝ) < k - m := sub_pos.2 (Nat.cast_lt.2 hmk)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have e1 : 1 + (m : ℝ) / (k - m) = k / (k - m) := by
    field_simp
    ring
  rw [e1, one_sub_div hk0.ne', ← Nat.add_sub_cancel' hi, pow_add, Nat.add_sub_cancel' hi]
  simp only [div_pow]
  field_simp

/-- `(1 - x/p)^p (1 + x/i)^i ≥ e⁻⁴` for `0 ≤ x ≤ √m + 1`, `p ≥ m`, `i ≥ m/2`. -/
private theorem exp_neg_four_le {p i : ℕ} {m x : ℝ} (hm : 9 ≤ m) (hx0 : 0 ≤ x) (hx : x ≤ √m + 1)
    (hp : m ≤ p) (hi : m / 2 ≤ i) :
    Real.exp (-4) ≤ (1 - x / p) ^ p * (1 + x / i) ^ i := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hi0 : (0 : ℝ) < i := by linarith
  have h3 : 3 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have hrm : √m * √m = m := Real.mul_self_sqrt (by linarith)
  have hxm : x ≤ m / 2 := by nlinarith
  have hx2 : x ^ 2 ≤ 2 * m := by
    have := pow_le_pow_left₀ hx0 (by linarith : x ≤ 4 / 3 * √m) 2
    rw [mul_pow, sq √m, hrm] at this
    linarith
  refine exp_le_one_sub_pow_mul_one_add_pow (by positivity)
    (by rw [div_le_iff₀ hp0]; linarith) (by positivity) ?_
  have e : (p : ℝ) * (-(x / p) - (x / p) ^ 2) + i * (x / i - (x / i) ^ 2 / 2) =
      -(x ^ 2 / p) - x ^ 2 / i / 2 := by
    field_simp
    ring
  have h1 : x ^ 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have h2 : x ^ 2 / i ≤ 4 := by rw [div_le_iff₀ hi0]; linarith
  rw [e]
  linarith

/-- A lower bound for one term of the binomial sum, at distance `m - i ≤ √m + 1` of `m`. -/
private theorem term_lower {k m i : ℕ} (hm : 9 ≤ m) (hmk : 2 * m ≤ k) (hi : i < m)
    (hx : (m : ℝ) - i ≤ √m + 1) :
    Real.exp (-5) / √m ≤
      (k.choose i : ℝ) * ((m : ℝ) / (k - m)) ^ i / (1 + (m : ℝ) / (k - m)) ^ k := by
  have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : 2 * (m : ℝ) ≤ k := by exact_mod_cast hmk
  have him : (i : ℝ) < m := Nat.cast_lt.2 hi
  have hik : i ≤ k := by omega
  have hr0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hi2 : (m : ℝ) / 2 ≤ i := by
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m),
      (Real.le_sqrt_of_sq_le (by linarith) : 3 ≤ √(m : ℝ))]
  have hi0 : (0 : ℝ) < i := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hki : (0 : ℝ) < k - i := by linarith
  have hsub : ((k - i : ℕ) : ℝ) = k - i := Nat.cast_sub hik
  have hW := exp_neg_four_le (p := k - i) hm9 (sub_nonneg.2 him.le) hx
    (by rw [hsub]; linarith) hi2
  set Q : ℝ := k.choose i * (((i : ℝ) / k) ^ i * (1 - (i : ℝ) / k) ^ (k - i)) with hQ
  have hQ1 : 1 ≤ Real.exp 1 * √m * Q := by
    have h1 := mul_le_mul_of_nonneg_left (lemma15_peak (Nat.cast_pos.1 hi0) hik)
      (Nat.cast_nonneg (α := ℝ) (k.choose i))
    have h2 : (k.choose i : ℝ) * (i.factorial * (k - i).factorial / k.factorial) = 1 := by
      rw [Nat.cast_choose ℝ hik]
      field_simp
    have hQ0 : 0 ≤ Q := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.2 ((div_le_one hk0).2 (by linarith))) _))
    calc 1 ≤ Real.exp 1 * √i * Q := by
          rw [h2] at h1
          exact h1.trans_eq (by rw [hQ]; ring)
      _ ≤ Real.exp 1 * √m * Q := by gcongr
  have e : (k.choose i : ℝ) * ((m : ℝ) / (k - m)) ^ i / (1 + (m : ℝ) / (k - m)) ^ k =
      Q * ((1 - ((m : ℝ) - i) / (k - i : ℕ)) ^ (k - i) * (1 + ((m : ℝ) - i) / i) ^ i) := by
    have e1 : (m : ℝ) / k = i / k * (1 + ((m : ℝ) - i) / i) := by
      field_simp
      ring
    have e2 : 1 - (m : ℝ) / k = (1 - (i : ℝ) / k) * (1 - ((m : ℝ) - i) / (k - i : ℕ)) := by
      rw [hsub]
      field_simp
      ring
    rw [mul_div_assoc, pow_div_one_add_pow_eq (by omega) hik, e2, e1, mul_pow, mul_pow, hQ]
    ring
  have e5 : Real.exp (-5) * Real.exp 1 = Real.exp (-4) := by
    rw [← Real.exp_add]
    norm_num
  rw [e, div_le_iff₀ hr0]
  have h1 := mul_le_mul_of_nonneg_left hQ1 (Real.exp_pos (-5)).le
  have h2 : 0 ≤ Q * √m := by
    refine nonneg_of_mul_nonneg_right (a := Real.exp 1) ?_ (Real.exp_pos 1)
    linarith
  linarith [mul_le_mul_of_nonneg_left hW h2, congrArg (· * (√m * Q)) e5]

/-- The bound of Lemma 17 at `x = m / (k - m)` for small `m`: the term `j = 0`. -/
private theorem exp_neg_two_mul_le_binomSum {k m : ℕ} (hm : 1 ≤ m) (hmk : 2 * m ≤ k) :
    Real.exp (-2 * m) ≤ binomSum k m ((m : ℝ) / (k - m)) := by
  have hmk' : 2 * (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hkm : (0 : ℝ) < k - m := by linarith [(Nat.cast_pos (α := ℝ)).2 hm]
  have h1 : 1 ≤ ∑ j ∈ Finset.range m, (k.choose j : ℝ) * ((m : ℝ) / (k - m)) ^ j := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_range.2 hm))
    simp
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
  have e := pow_div_one_add_pow_eq (k := k) (m := m) (by omega) (Nat.zero_le k)
  rw [pow_zero, pow_zero, one_mul, Nat.sub_zero] at e
  rw [e]
  refine le_trans (le_of_eq ?_)
    (exp_le_one_sub_pow (by positivity) (by rw [div_le_iff₀ hk0]; linarith) k)
  rw [mul_left_comm, mul_div_cancel₀ _ hk0.ne']

/-- The bound of Lemma 17 at `x = m / (k - m)` for `m ≥ 9`: the last `⌈√m⌉` terms. -/
private theorem exp_neg_five_le_binomSum {k m : ℕ} (hm : 9 ≤ m) (hmk : 2 * m ≤ k) :
    Real.exp (-5) ≤ binomSum k m ((m : ℝ) / (k - m)) := by
  have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hkm : (0 : ℝ) < k - m := sub_pos.2 (Nat.cast_lt.2 (by omega))
  have hr3 : 3 ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hr0 : 0 < √(m : ℝ) := by linarith
  set r := ⌈√(m : ℝ)⌉₊
  have hr1 : √m ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) ≤ √m + 1 := (Nat.ceil_lt_add_one hr0.le).le
  have hrm : r < m := by
    have : (r : ℝ) < m := by
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast this
  have hr0' : 0 < r := Nat.ceil_pos.2 hr0
  have hmi : (m : ℝ) - (m - r : ℕ) = r := by
    rw [Nat.cast_sub hrm.le]
    ring
  set T : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * ((m : ℝ) / (k - m)) ^ j
  have hsum : (r : ℝ) * T (m - r) ≤ ∑ j ∈ Finset.range m, T j := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico (m - r) m) T (T (m - r)) fun j hj ↦
      term_mono (by omega) (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub_self hrm.le] at h
    refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      fun j _ _ ↦ by positivity)
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  refine le_trans ?_ (div_le_div_of_nonneg_right hsum (by positivity))
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul hr1 (term_lower hm hmk (by omega) (hmi.trans_le hr2))
    (by positivity) (Nat.cast_nonneg _))
  rw [mul_div_cancel₀ _ hr0.ne']

/-- The bound of Lemma 17 at the point `x = m / (k - m)`. -/
private theorem lemma17_at {k m : ℕ} (hm : 1 ≤ m) (hmk : 2 * m ≤ k) :
    Real.exp (-18) ≤ binomSum k m ((m : ℝ) / (k - m)) := by
  rcases le_or_gt m 9 with hm9 | hm9
  · have h : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    exact le_trans (Real.exp_le_exp.2 (by linarith)) (exp_neg_two_mul_le_binomSum hm hmk)
  · exact le_trans (Real.exp_le_exp.2 (by norm_num)) (exp_neg_five_le_binomSum hm9.le hmk)

/-- Lemma 17, for all the `m ≥ 1`, also the small ones: `F_{k,m} ≥ c` on
`[0, (m/k) / (1 - m/k)]`. -/
theorem lemma17 : ∃ c ∈ Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧ ∀ k m : ℕ, 1 ≤ m → (m : ℝ) ≤ δ * k →
    ∀ x ∈ Icc (0 : ℝ) ((m / k) / (1 - m / k)), c ≤ binomSum k m x := by
  refine ⟨Real.exp (-18), ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩, 1 / 2,
    by norm_num, fun k m hm hmk x hx ↦ ?_⟩
  have h2mk : 2 * m ≤ k := by exact_mod_cast (show (2 : ℝ) * m ≤ k by linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have e : ((m : ℝ) / k) / (1 - m / k) = m / (k - m) := by
    rw [one_sub_div hk0.ne', div_div_div_cancel_right₀ hk0.ne']
  rw [e] at hx
  exact (lemma17_at hm h2mk).trans
    (antitoneOn_binomSum k m hx.1 (hx.1.trans hx.2) hx.2)

end MultSampling
