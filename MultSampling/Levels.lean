/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Dbar.Sufficiency
public import MultSampling.Necessity
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Single levels and equivalent definitions (Section 1.3)

Remarks 1 and 2, the interpolation constant, and Theorems 3(b) and 6 for all the levels `k ≥ 1`.

## Main results

* `remark1_sampling`, `remark1_interpolation`: the definitions with the quotient norms.
* `SamplesAt.lt_sum_mult`, `InterpolatesAt.sum_mult_le`: Remark 2, with the correct bound `k + 1`.
* `isSampling_iff`, `isInterpolating_iff`: from the levels `k` large to all the levels `k ≥ 1`.
* `theorem3_b_all`, `theorem6_all`, `theorem3_a_interpConst`: the theorems as in the paper.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {X : MultArray} {k : ℕ}

/-! ### Coordinates -/

/-- `e_{k,j} = 0` for `j > k`. -/
private lemma basisPoly_eq_zero {j : ℕ} (hj : k < j) : basisPoly k j = 0 := by
  simp [basisPoly, Nat.choose_eq_zero_of_lt hj]

/-- The coordinates with `j > k` are `0`. -/
private lemma polyInner_translate_basisPoly_eq_zero {j : ℕ} (hj : k < j) (p : ℂ[X]) (a : ℂ) :
    polyInner k p (translate k a (basisPoly k j)) = 0 := by
  have : translate k a (basisPoly k j) = C 0 * translate k a (basisPoly k j) := by
    rw [← translate_C_mul, basisPoly_eq_zero hj, mul_zero]
  rw [this, polyInner_C_mul_right, map_zero, zero_mul]

/-- `(X - a)^m` divides `p` if and only if the derivatives of `p` of order `< m` vanish at `a`. -/
private lemma dvd_iff_forall_iterate_derivative (a : ℂ) (m : ℕ) (p : ℂ[X]) :
    (Polynomial.X - C a) ^ m ∣ p ↔ ∀ j < m, (derivative^[j] p).eval a = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [← le_rootMultiplicity_iff hp]
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.succ_le_iff, lt_rootMultiplicity_iff_isRoot_iterate_derivative hp]
    simp only [Nat.lt_succ_iff, IsRoot.def]

/-! ### Remark 1 -/

/-- `N_{a,m}` in terms of the coordinates. -/
theorem isVanishing_iff {p : ℂ[X]} (hp : p.natDegree ≤ k) (a : ℂ) (m : ℕ) :
    IsVanishing k a m p ↔ ∀ j < m, polyInner k p (translate k a (basisPoly k j)) = 0 := by
  rw [forall_polyInner_translate_eq_zero_iff hp, dvd_iff_forall_iterate_derivative]
  exact and_iff_right hp

/-- The infimum in the definition of the quotient norm. -/
private lemma quotNorm_eq {p : ℂ[X]} (hp : p.natDegree ≤ k) (a : ℂ) (m : ℕ) :
    quotNorm k a m p = √(localCoeffSq k p a m) := by
  set x : ℕ → ℂ := fun j ↦ polyInner k p (translate k a (basisPoly k j))
  have hsub : ∀ q : ℂ[X], q.natDegree ≤ k → ∀ j,
      polyInner k (p - q) (translate k a (basisPoly k j)) =
        x j - polyInner k q (translate k a (basisPoly k j)) := fun q hq j ↦
    polyInner_sub_left hp hq (natDegree_translate_le _ _ _)
  have hdeg : ∀ q : ℂ[X], q.natDegree ≤ k → (p - q).natDegree ≤ k := fun q hq ↦
    (natDegree_sub_le _ _).trans (max_le hp hq)
  have hbdd : BddBelow (range fun q : {q : ℂ[X] // IsVanishing k a m q} ↦ polyNorm k (p - q)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact polyNorm_nonneg _ _⟩
  have : Nonempty {q : ℂ[X] // IsVanishing k a m q} := ⟨⟨0, by simp, by simp⟩⟩
  refine le_antisymm ?_ (le_ciInf fun q ↦ ?_)
  · obtain ⟨q, hq, hqx, -⟩ := exists_coords k a fun j ↦ if j < m then 0 else x j
    have hqv : IsVanishing k a m q := by
      refine (isVanishing_iff hq a m).2 fun j hj ↦ ?_
      rcases le_or_gt j k with h | h
      · rw [hqx j h, ite_eq_left hj]
      · exact polyInner_translate_basisPoly_eq_zero h q a
    refine ciInf_le_of_le hbdd ⟨q, hqv⟩ (Real.le_sqrt_of_sq_le (le_of_eq ?_))
    rw [← localCoeffSq_eq_polyNorm_sq (hdeg q hq) a (Nat.lt_succ_self k), localCoeffSq,
      localCoeffSq]
    have h1 : ∀ j ∈ Finset.range (k + 1),
        ‖polyInner k (p - q) (translate k a (basisPoly k j))‖ ^ 2 =
          if j < m then ‖x j‖ ^ 2 else 0 := by
      intro j hj
      rw [hsub q hq, hqx j (Finset.mem_range_succ_iff.1 hj)]
      split <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    · have : k < j := by
        by_contra h
        exact hj' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.1 hj⟩)
      rw [show x j = 0 from polyInner_translate_basisPoly_eq_zero this p a, norm_zero,
        zero_pow two_ne_zero]
  · have hq := q.property.1
    have h0 := (isVanishing_iff hq a m).1 q.property
    have h1 : localCoeffSq k (p - q) a m = localCoeffSq k p a m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hsub _ hq, h0 j (Finset.mem_range.1 hj), sub_zero]
    rw [← h1, ← Real.sqrt_sq (polyNorm_nonneg k (p - q))]
    exact Real.sqrt_le_sqrt (localCoeffSq_le (hdeg _ hq) a m)

/-- The quotient norm is the norm of the first `m` coordinates. -/
theorem quotNorm_sq {p : ℂ[X]} (hp : p.natDegree ≤ k) (a : ℂ) (m : ℕ) :
    quotNorm k a m p ^ 2 = localCoeffSq k p a m := by
  rw [quotNorm_eq hp, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The sampling sum is the sum of the squares of the quotient norms. -/
private lemma sum_quotNorm_sq {p : ℂ[X]} (hp : p.natDegree ≤ k) :
    ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) p ^ 2 = sampleSum X k p :=
  Finset.sum_congr rfl fun a _ ↦ quotNorm_sq hp a _

/-- Remark 1, sampling. -/
theorem remark1_sampling :
    IsSampling X ↔ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : ℂ[X], p.natDegree ≤ k →
      C⁻¹ * polyNorm k p ^ 2 ≤ ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) p ^ 2 ∧
        ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) p ^ 2 ≤ C * polyNorm k p ^ 2 := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  refine forall₂_congr fun p hp ↦ ?_
  rw [sum_quotNorm_sq hp]

/-- Remark 1, interpolation. If `m_a > k + 1` the functions `T_a e_{k,j}` with `j > k` are `0` and
only the definition with the quotient norms makes sense. -/
theorem remark1_interpolation (hm : ∀ k : ℕ, 1 ≤ k → ∀ a ∈ X.pts k, X.mult k a ≤ k + 1) :
    IsInterpolating X ↔ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℂ → ℂ[X],
      (∀ a ∈ X.pts k, (q a).natDegree ≤ k) → ∃ p : ℂ[X], p.natDegree ≤ k ∧
        (∀ a ∈ X.pts k, IsVanishing k a (X.mult k a) (p - q a)) ∧
          polyNorm k p ^ 2 ≤ C * ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) (q a) ^ 2 := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨M ^ 2, by positivity, fun k hk q hq ↦ ?_⟩
    obtain ⟨p, hp, hpv, hn⟩ := h k hk fun a j ↦ polyInner k (q a) (translate k a (basisPoly k j))
    refine ⟨p, hp, fun a ha ↦ ?_, ?_⟩
    · have hsub : (p - q a).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp (hq a ha))
      refine (isVanishing_iff hsub a _).2 fun j hj ↦ ?_
      rw [polyInner_sub_left hp (hq a ha) (natDegree_translate_le _ _ _), hpv a ha j hj,
        sub_self]
    · have hS : ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) (q a) ^ 2 =
          ∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a),
            ‖polyInner k (q a) (translate k a (basisPoly k j))‖ ^ 2 :=
        Finset.sum_congr rfl fun a ha ↦ quotNorm_sq (hq a ha) a _
      have h2 := pow_le_pow_left₀ (polyNorm_nonneg k p) hn 2
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hS] at h2
  · rintro ⟨C, hC, h⟩
    refine ⟨√C, Real.sqrt_pos.2 hC, fun k hk v ↦ ?_⟩
    choose q hq hqv _ using fun a ↦ exists_coords k a (v a)
    obtain ⟨p, hp, hpv, hn⟩ := h k hk q fun a _ ↦ hq a
    have hj : ∀ a ∈ X.pts k, ∀ j < X.mult k a,
        polyInner k (q a) (translate k a (basisPoly k j)) = v a j := fun a ha j hj ↦
      hqv a j (by have := hm k hk a ha; omega)
    refine ⟨p, hp, fun a ha j hja ↦ ?_, ?_⟩
    · have hsub : (p - q a).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp (hq a))
      have h0 := (isVanishing_iff hsub a _).1 (hpv a ha) j hja
      rw [polyInner_sub_left hp (hq a) (natDegree_translate_le _ _ _), sub_eq_zero] at h0
      rw [h0, hj a ha j hja]
    · have hS : ∑ a ∈ X.pts k, quotNorm k a (X.mult k a) (q a) ^ 2 =
          ∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a), ‖v a j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [quotNorm_sq (hq a), localCoeffSq]
        exact Finset.sum_congr rfl fun j hja ↦ by rw [hj a ha j (Finset.mem_range.1 hja)]
      rw [← Real.sqrt_mul hC.le, ← hS]
      exact Real.le_sqrt_of_sq_le hn

/-! ### The linear algebra of one level -/

/-- The polynomials of degree `< N ≤ k + 1` belong to `𝒫_k`. -/
private lemma natDegree_le_of_mem_degreeLT {N : ℕ} (hN : N ≤ k + 1) {p : ℂ[X]}
    (hp : p ∈ degreeLT ℂ N) : p.natDegree ≤ k :=
  mem_degreeLT_succ_iff_natDegree_le.1 (degreeLT_mono hN hp)

/-- The polynomials of degree `< N` have finite dimension. -/
private instance (N : ℕ) : Module.Finite ℂ (degreeLT ℂ N) := .equiv (degreeLTEquiv ℂ N).symm

/-- The degree of the polynomial with zeros of order `m_a` at the points `a ∈ Λ_k`. -/
private lemma natDegree_prod_X_sub_C_pow (X : MultArray) (k : ℕ) :
    (∏ a ∈ X.pts k, (Polynomial.X - C a) ^ X.mult k a).natDegree =
      ∑ a ∈ X.pts k, X.mult k a := by
  rw [natDegree_prod _ _ fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- The indices `(a, j)` with `a ∈ Λ_k` and `j < m_a`. -/
private abbrev Idx (X : MultArray) (k : ℕ) := (a : X.pts k) × Fin (X.mult k a)

/-- The number of indices is `∑ m_a`. -/
private lemma card_idx : Fintype.card (Idx X k) = ∑ a ∈ X.pts k, X.mult k a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (X.pts k) (X.mult k)

/-- A sum over the indices is a double sum. -/
private lemma sum_idx (f : ℂ → ℕ → ℝ) :
    ∑ i : Idx X k, f i.1 i.2 = ∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a), f a j := by
  rw [Fintype.sum_sigma,
    ← Finset.sum_coe_sort (X.pts k) fun a ↦ ∑ j ∈ Finset.range (X.mult k a), f a j]
  exact Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_eq_sum_range (f a) _

/-- The coordinates `⟨p, T_a e_{k,j}⟩`, `j < m_a`, of the polynomials of degree `< N`. -/
private noncomputable def coordMap (X : MultArray) (k N : ℕ) (hN : N ≤ k + 1) :
    degreeLT ℂ N →ₗ[ℂ] (Idx X k → ℂ) where
  toFun p i := polyInner k p (translate k i.1 (basisPoly k i.2))
  map_add' p q := funext fun _ ↦ polyInner_add_left (natDegree_le_of_mem_degreeLT hN p.property)
    (natDegree_le_of_mem_degreeLT hN q.property) (natDegree_translate_le _ _ _)
  map_smul' c p := funext fun i ↦ by
    simp only [SetLike.val_smul, smul_eq_C_mul, polyInner_C_mul_left, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]

/-- A polynomial of degree `< N ≤ ∑ m_a` is determined by its coordinates. -/
private lemma coordMap_injective {N : ℕ} (hN : N ≤ k + 1) (h : N ≤ ∑ a ∈ X.pts k, X.mult k a) :
    Function.Injective (coordMap X k N hN) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨p, hp⟩ h0
  have hpk := natDegree_le_of_mem_degreeLT hN hp
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := sum_le_natDegree_of_dvd hne fun a ha ↦
      (forall_polyInner_translate_eq_zero_iff hpk a _).1 fun j hj ↦ congr_fun h0 ⟨⟨a, ha⟩, ⟨j, hj⟩⟩
    rw [mem_degreeLT, degree_eq_natDegree hne, Nat.cast_lt] at hp
    omega
  exact Subtype.ext hp0

/-- A linear map from `ℂ^ι` to `𝒫_k` is bounded. -/
private lemma exists_polyNorm_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : N ≤ k + 1)
    (g : (ι → ℂ) →ₗ[ℂ] degreeLT ℂ N) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ι → ℂ, polyNorm k (g v) ≤ M * √(∑ i, ‖v i‖ ^ 2) := by
  classical
  set e : ι → ℂ[X] := fun i ↦ (g (Pi.single i 1) : ℂ[X]) with he
  have hek : ∀ i, (e i).natDegree ≤ k := fun i ↦ natDegree_le_of_mem_degreeLT hN (g _).property
  have h0 : 0 ≤ ∑ i, polyNorm k (e i) := Finset.sum_nonneg fun i _ ↦ polyNorm_nonneg _ _
  refine ⟨∑ i, polyNorm k (e i) + 1, by linarith, fun v ↦ ?_⟩
  have hg : (g v : ℂ[X]) = ∑ i, C (v i) * e i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      smul_eq_C_mul, he]
  have hv : ∀ i, ‖v i‖ ≤ √(∑ i, ‖v i‖ ^ 2) := fun i ↦ Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  rw [hg]
  refine (polyNorm_sum_le _ _ fun i ↦ (natDegree_C_mul_le _ _).trans (hek i)).trans ?_
  calc ∑ i, polyNorm k (C (v i) * e i)
      ≤ ∑ i, √(∑ i, ‖v i‖ ^ 2) * polyNorm k (e i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [polyNorm_C_mul]
        exact mul_le_mul_of_nonneg_right (hv i) (polyNorm_nonneg _ _)
    _ ≤ (∑ i, polyNorm k (e i) + 1) * √(∑ i, ‖v i‖ ^ 2) := by
        rw [← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### Remark 2 and the levels with a constant that may depend on `k` -/

/-- Remark 2: if sampling holds at the level `k`, then `∑ m_a ≥ k + 1`. -/
theorem SamplesAt.lt_sum_mult {C : ℝ} (hC : 0 < C) (h : SamplesAt X k C) :
    k < ∑ a ∈ X.pts k, X.mult k a := by
  by_contra hle
  set p : ℂ[X] := ∏ a ∈ X.pts k, (Polynomial.X - Polynomial.C a) ^ X.mult k a
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)
  have hpk : p.natDegree ≤ k := (natDegree_prod_X_sub_C_pow X k).trans_le (not_lt.1 hle)
  have hs : sampleSum X k p = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [(forall_polyInner_translate_eq_zero_iff hpk a _).2
      (Finset.dvd_prod_of_mem _ ha) j (Finset.mem_range.1 hj), norm_zero, zero_pow two_ne_zero]
  have h1 := (h p hpk).1
  rw [hs] at h1
  have h2 : 0 < polyNorm k p :=
    (polyNorm_nonneg _ _).lt_of_ne fun h ↦ hp0 ((polyNorm_eq_zero_iff hpk).1 h.symm)
  exact h1.not_gt (by positivity)

/-- Remark 2: if interpolation holds at the level `k`, then `∑ m_a ≤ k + 1`. The bound `k` of the
paper is not true. -/
theorem InterpolatesAt.sum_mult_le {M : ℝ} (h : InterpolatesAt X k M) :
    ∑ a ∈ X.pts k, X.mult k a ≤ k + 1 := by
  have hs : Function.Surjective (coordMap X k (k + 1) le_rfl) := by
    intro w
    classical
    obtain ⟨p, hp, hpv, -⟩ := h fun a j ↦
      if h : a ∈ X.pts k ∧ j < X.mult k a then w ⟨⟨a, h.1⟩, ⟨j, h.2⟩⟩ else 0
    refine ⟨⟨p, mem_degreeLT_succ_iff_natDegree_le.2 hp⟩, funext fun ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ ↦ ?_⟩
    exact (hpv a ha j hj).trans (dite_eq_left ⟨ha, hj⟩)
  have h1 := LinearMap.finrank_le_finrank_of_surjective hs
  rwa [finrank_degreeLT, Module.finrank_fintype_fun_eq_card, card_idx] at h1

/-- Interpolation with constant `M` gives interpolation with every larger constant. -/
private lemma InterpolatesAt.mono {M M' : ℝ} (h : InterpolatesAt X k M) (hM : M ≤ M') :
    InterpolatesAt X k M' := fun v ↦ by
  obtain ⟨p, hp, hv, hn⟩ := h v
  exact ⟨p, hp, hv, hn.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))⟩

/-- Sampling with constant `C` gives sampling with every larger constant. -/
private lemma SamplesAt.mono {C C' : ℝ} (h : SamplesAt X k C) (hC : 0 < C) (hC' : C ≤ C') :
    SamplesAt X k C' := fun p hp ↦
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC hC') (sq_nonneg _)).trans (h p hp).1,
    (h p hp).2.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))⟩

/-- Finitely many levels, each with its constant, have a common constant. -/
private lemma exists_uniform_const {P : ℕ → ℝ → Prop} (hP : ∀ k M M', 0 < M → M ≤ M' → P k M →
    P k M') (s : Finset ℕ) (h : ∀ k ∈ s, ∃ M : ℝ, 0 < M ∧ P k M) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ M : ℝ, M₀ ≤ M ∧ ∀ k ∈ s, P k M := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨M₀, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨M, hM, hMs⟩ := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
    obtain ⟨M', hM', hMi⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨max M M', hM.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hP _ _ _ hM' (le_max_right _ _) hMi
    · exact hP _ _ _ (hM₀.trans_le hM) (le_max_left _ _) (hMs k hk)

/-- If `∑ m_a ≤ k + 1` one can interpolate at the level `k`, with some constant. -/
theorem exists_interpolatesAt_of_sum_le (h : ∑ a ∈ X.pts k, X.mult k a ≤ k + 1) :
    ∃ M : ℝ, 0 < M ∧ InterpolatesAt X k M := by
  set N := ∑ a ∈ X.pts k, X.mult k a
  have hinj := coordMap_injective (X := X) h le_rfl
  have hdim : Module.finrank ℂ (degreeLT ℂ N) = Module.finrank ℂ (Idx X k → ℂ) := by
    rw [finrank_degreeLT, Module.finrank_fintype_fun_eq_card, card_idx]
  set e := LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim
  obtain ⟨M, hM, hb⟩ := exists_polyNorm_le h e.symm.toLinearMap
  refine ⟨M, hM, fun v ↦ ?_⟩
  set w : Idx X k → ℂ := fun i ↦ v i.1 i.2
  have he : coordMap X k N h (e.symm w) = w := e.apply_symm_apply w
  refine ⟨e.symm w, natDegree_le_of_mem_degreeLT h (e.symm w).property, fun a ha j hj ↦
    congr_fun he ⟨⟨a, ha⟩, ⟨j, hj⟩⟩, ?_⟩
  rw [← sum_idx fun a j ↦ ‖v a j‖ ^ 2]
  exact hb w

/-- If `∑ m_a ≥ k + 1` the sampling inequalities hold at the level `k`, with some constant. -/
theorem exists_samplesAt_of_lt_sum (h : k < ∑ a ∈ X.pts k, X.mult k a) :
    ∃ C : ℝ, 0 < C ∧ SamplesAt X k C := by
  have hinj := coordMap_injective (X := X) (le_refl (k + 1)) h
  obtain ⟨g, hg⟩ := (coordMap X k (k + 1) le_rfl).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨M, hM, hb⟩ := exists_polyNorm_le le_rfl g
  have : (0 : ℝ) ≤ (X.pts k).card := Nat.cast_nonneg _
  have hC : 0 < M ^ 2 + (X.pts k).card := by positivity
  refine ⟨_, hC, fun p hp ↦ ⟨?_, ?_⟩⟩
  · set q : degreeLT ℂ (k + 1) := ⟨p, mem_degreeLT_succ_iff_natDegree_le.2 hp⟩
    have hq : g (coordMap X k (k + 1) le_rfl q) = q := LinearMap.congr_fun hg q
    have hS : ∑ i : Idx X k, ‖coordMap X k (k + 1) le_rfl q i‖ ^ 2 = sampleSum X k p :=
      sum_idx fun a j ↦ ‖polyInner k p (translate k a (basisPoly k j))‖ ^ 2
    have hS0 : 0 ≤ sampleSum X k p := hS ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := hb (coordMap X k (k + 1) le_rfl q)
    rw [hq, hS] at h1
    have h2 := pow_le_pow_left₀ (polyNorm_nonneg _ _) h1 2
    rw [mul_pow, Real.sq_sqrt hS0] at h2
    rw [inv_mul_le_iff₀ hC]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    linarith
  · have h1 : sampleSum X k p ≤ (X.pts k).card * polyNorm k p ^ 2 := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ localCoeffSq_le hp a _
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

/-- An array with `∑ m_a = k + 1` at the level `k = 1` that is interpolating: Remark 2 of the paper
is false with the bound `k`. -/
theorem exists_isInterpolating_sum_mult_eq :
    ∃ X : MultArray, HasSmallMult X ∧ IsInterpolating X ∧ ∑ a ∈ X.pts 1, X.mult 1 a = 2 := by
  set X : MultArray := ⟨fun k ↦ if k = 1 then {1, -1} else {0}, fun _ _ ↦ 1,
    fun _ _ _ ↦ le_rfl⟩ with hX
  have h2 : ∑ a ∈ X.pts 1, X.mult 1 a = 2 := by
    simp only [hX, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_pair (by norm_num)
  refine ⟨X, ?_, ?_, h2⟩
  · have h1 : ∀ k, (X.pts k).sup (X.mult k) = 1 := fun k ↦ by
      refine Finset.sup_const ?_ 1
      simp only [hX]
      split <;> simp
    unfold HasSmallMult
    simp only [h1, Nat.cast_one]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, h⟩ := exists_interpolatesAt_of_sum_le (X := X) (k := 1) h2.le
  refine ⟨max M 1, lt_max_of_lt_left hM, fun k _ ↦ ?_⟩
  rcases eq_or_ne k 1 with rfl | hk1
  · exact h.mono (le_max_left _ _)
  refine InterpolatesAt.mono (M := 1) (fun v ↦ ?_) (le_max_right _ _)
  have hpts : X.pts k = {0} := ite_eq_right hk1
  have hmult : ∀ a, X.mult k a = 1 := fun _ ↦ rfl
  obtain ⟨q, hq, hqv, hqn⟩ := exists_coords k 0 fun j ↦ if j = 0 then v 0 0 else 0
  refine ⟨q, hq, fun a ha j hj ↦ ?_, ?_⟩
  · obtain rfl : a = 0 := by simpa [hpts] using ha
    obtain rfl : j = 0 := by rw [hmult] at hj; omega
    rw [hqv 0 (Nat.zero_le k), ite_eq_left rfl]
  · have h0 : polyNorm k q ^ 2 = ‖v 0 0‖ ^ 2 := by
      rw [hqn, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp), ite_eq_left rfl]
    simp only [hpts, hmult, Finset.sum_singleton, Finset.range_one, one_mul, ← h0,
      Real.sqrt_sq (polyNorm_nonneg k q), le_refl]

/-- An array that is interpolating and sampling, with `∑ m_a = k + 1` at every level and
multiplicities that tend to infinity: one point with `m = k + 1`. So condition (7) is needed in
Corollary 5, and Remark 2 of the paper is false with the bound `k` at every level. -/
theorem exists_isInterpolating_and_isSampling :
    ∃ X : MultArray, IsInterpolating X ∧ IsSampling X ∧
      (∀ k, ∑ a ∈ X.pts k, X.mult k a = k + 1) ∧
      ∀ N : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a ∈ X.pts k, N ≤ X.mult k a := by
  refine ⟨⟨fun _ ↦ {0}, fun k _ ↦ k + 1, fun k _ _ ↦ by omega⟩, ⟨1, one_pos, fun k _ v ↦ ?_⟩,
    ⟨1, one_pos, fun k _ p hp ↦ ?_⟩, fun k ↦ by simp, fun N ↦ ⟨N, fun k hk a _ ↦ by
      change N ≤ k + 1; omega⟩⟩
  · obtain ⟨q, hq, h1, h2⟩ := exists_coords k 0 (v 0)
    refine ⟨q, hq, fun a ha j hj ↦ ?_, ?_⟩
    · obtain rfl : a = 0 := by simpa using ha
      exact h1 j (by change j < k + 1 at hj; omega)
    · simp only [Finset.sum_singleton, one_mul, ← h2, Real.sqrt_sq (polyNorm_nonneg k q), le_refl]
  · simp only [sampleSum, Finset.sum_singleton]
    rw [localCoeffSq_eq_polyNorm_sq hp 0 (Nat.lt_succ_self k)]
    simp

/-! ### All the levels -/

/-- An array is interpolating if and only if it is so for `k` large and `∑ m_a ≤ k + 1` for all
`k ≥ 1`. -/
theorem isInterpolating_iff : IsInterpolating X ↔
    IsEventuallyInterpolating X ∧ ∀ k : ℕ, 1 ≤ k → ∑ a ∈ X.pts k, X.mult k a ≤ k + 1 := by
  constructor
  · rintro ⟨M, hM, h⟩
    exact ⟨⟨M, hM, 1, h⟩, fun k hk ↦ (h k hk).sum_mult_le⟩
  · rintro ⟨⟨M, hM, k₀, h⟩, hs⟩
    obtain ⟨M', hM', h'⟩ := exists_uniform_const (P := fun k M ↦ InterpolatesAt X k M)
      (fun _ _ _ _ hle h ↦ h.mono hle) (Finset.Ico 1 k₀)
      (fun k hk ↦ exists_interpolatesAt_of_sum_le (hs k (Finset.mem_Ico.1 hk).1)) hM
    refine ⟨M', hM.trans_le hM', fun k hk ↦ ?_⟩
    rcases lt_or_ge k k₀ with hlt | hge
    · exact h' k (Finset.mem_Ico.2 ⟨hk, hlt⟩)
    · exact (h k hge).mono hM'

/-- An array is sampling if and only if it is so for `k` large and `∑ m_a ≥ k + 1` for all
`k ≥ 1`. -/
theorem isSampling_iff : IsSampling X ↔
    IsEventuallySampling X ∧ ∀ k : ℕ, 1 ≤ k → k < ∑ a ∈ X.pts k, X.mult k a := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨⟨C, hC, 1, h⟩, fun k hk ↦ (h k hk).lt_sum_mult hC⟩
  · rintro ⟨⟨C, hC, k₀, h⟩, hs⟩
    obtain ⟨C', hC', h'⟩ := exists_uniform_const (P := fun k C ↦ 0 < C ∧ SamplesAt X k C)
      (fun _ _ _ hM hle h ↦ ⟨hM.trans_le hle, h.2.mono h.1 hle⟩) (Finset.Ico 1 k₀)
      (fun k hk ↦ by
        obtain ⟨M, hM, h⟩ := exists_samplesAt_of_lt_sum (hs k (Finset.mem_Ico.1 hk).1)
        exact ⟨M, hM, hM, h⟩) hC
    refine ⟨C', hC.trans_le hC', fun k hk ↦ ?_⟩
    rcases lt_or_ge k k₀ with hlt | hge
    · exact (h' k (Finset.mem_Ico.2 ⟨hk, hlt⟩)).2
    · exact (h k hge).mono hC hC'

/-- Theorem 3(b) for all the levels. -/
theorem theorem3_b_all (hX : HasSmallMult X) {c : ℝ} (hc : 0 < c) {k₀ : ℕ}
    (hd : ∀ k ≥ k₀, ∀ a ∈ X.pts k, ∀ b ∈ X.pts k, a ≠ b →
      Disjoint (openDisc k (X.mult k a) c a) (openDisc k (X.mult k b) c b))
    (hs : ∀ k : ℕ, 1 ≤ k → ∑ a ∈ X.pts k, X.mult k a ≤ k + 1) : IsInterpolating X :=
  isInterpolating_iff.2 ⟨theorem3_b hX hc hd, hs⟩

/-- Theorem 6 for all the levels. -/
theorem theorem6_all (S : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ X : MultArray, HasSmallMult X →
    HasOverlapLE X S →
    Tendsto (fun k : ℕ ↦ (k : ℝ) * chordalMeasure.real (contractedUnion X k c)ᶜ) atTop (𝓝 0) →
    (∀ k : ℕ, 1 ≤ k → k < ∑ a ∈ X.pts k, X.mult k a) → IsSampling X := by
  obtain ⟨c, hc, h⟩ := theorem6 S
  exact ⟨c, hc, fun X hX hS ht hs ↦ isSampling_iff.2 ⟨h X hX hS ht, hs⟩⟩

/-! ### The interpolation constant -/

/-- The norm of `𝒫_k` on the coefficient space. -/
private lemma polyNorm_degreeLTEquiv_symm (c : Fin (k + 1) → ℂ) :
    polyNorm k ((degreeLTEquiv ℂ (k + 1)).symm c : ℂ[X]) =
      √(∑ j : Fin (k + 1), ‖c j‖ ^ 2 / (k.choose j : ℝ)) := by
  set p := (degreeLTEquiv ℂ (k + 1)).symm c
  have hc : ∀ j : Fin (k + 1), (p : ℂ[X]).coeff j = c j := fun j ↦ by
    rw [← degreeLTEquiv_apply, LinearEquiv.apply_symm_apply]
  have hpk := natDegree_le_of_mem_degreeLT le_rfl p.property
  rw [← Real.sqrt_sq (polyNorm_nonneg k (p : ℂ[X])), polyNorm_sq_eq_sum hpk,
    ← Fin.sum_univ_eq_sum_range fun j ↦ ‖(p : ℂ[X]).coeff j‖ ^ 2 / (k.choose j : ℝ)]
  simp only [hc]

/-- A bound of the norm in `𝒫_k` gives a bound of the coefficients. -/
private lemma isBounded_of_polyNorm_le (R : ℝ) : Bornology.IsBounded {c : Fin (k + 1) → ℂ |
    polyNorm k ((degreeLTEquiv ℂ (k + 1)).symm c : ℂ[X]) ≤ R} := by
  refine (Metric.isBounded_closedBall (x := 0)
    (r := ∑ j : Fin (k + 1), √(k.choose j) * R)).subset fun c hc ↦ ?_
  have hR : 0 ≤ R := (polyNorm_nonneg _ _).trans hc
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) hR)]
  intro j
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) hR) (Finset.mem_univ j))
  have hch : (0 : ℝ) < k.choose j := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 j.isLt)
  have h1 : ‖c j‖ ^ 2 / (k.choose j : ℝ) ≤ R ^ 2 := by
    have h2 : √(∑ j : Fin (k + 1), ‖c j‖ ^ 2 / (k.choose j : ℝ)) ≤ R :=
      (polyNorm_degreeLTEquiv_symm c).symm.le.trans hc
    rw [Real.sqrt_le_left hR] at h2
    exact (Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ ‖c j‖ ^ 2 / (k.choose j : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans h2
  rw [div_le_iff₀ hch] at h1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)
    two_ne_zero).1 ?_
  rwa [mul_pow, Real.sq_sqrt hch.le, mul_comm]

/-- The infimum in the definition of the interpolation constant is attained. -/
theorem interpolatesAt_interpConst (h : IsInterpolating X) (hk : 1 ≤ k) :
    InterpolatesAt X k (interpConst X) := by
  intro v
  set S := {M : ℝ | 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → InterpolatesAt X k M}
  have hne : S.Nonempty := by
    obtain ⟨M, hM, h⟩ := h
    exact ⟨M, hM.le, h⟩
  set N := √(∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a), ‖v a j‖ ^ 2)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set w : Idx X k → ℂ := fun i ↦ v i.1 i.2
  set L := (coordMap X k (k + 1) le_rfl).comp (degreeLTEquiv ℂ (k + 1)).symm.toLinearMap
  set f : (Fin (k + 1) → ℂ) → ℝ :=
    fun c ↦ polyNorm k ((degreeLTEquiv ℂ (k + 1)).symm c : ℂ[X]) with hf
  have hfc : Continuous f := by
    rw [show f = _ from funext fun c ↦ polyNorm_degreeLTEquiv_symm c]
    fun_prop
  -- every constant of `S` gives a solution
  have hsol : ∀ M ∈ S, ∃ c, L c = w ∧ f c ≤ M * N := by
    intro M hM
    obtain ⟨p, hp, hpv, hn⟩ := hM.2 k hk v
    set q : degreeLT ℂ (k + 1) := ⟨p, mem_degreeLT_succ_iff_natDegree_le.2 hp⟩
    have hq : (degreeLTEquiv ℂ (k + 1)).symm (degreeLTEquiv ℂ (k + 1) q) = q :=
      LinearEquiv.symm_apply_apply _ _
    refine ⟨degreeLTEquiv ℂ (k + 1) q, ?_, ?_⟩
    · change coordMap X k (k + 1) le_rfl ((degreeLTEquiv ℂ (k + 1)).symm _) = w
      rw [hq]
      exact funext fun ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ ↦ hpv a ha j hj
    · simp only [hf, hq]
      exact hn
  set R := (sInf S + 1) * N
  set K := {c | L c = w ∧ f c ≤ R}
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq L.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le hfc continuous_const))
    ((isBounded_of_polyNorm_le R).subset fun c hc ↦ hc.2)
  have hKne : K.Nonempty := by
    obtain ⟨M, hM, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf S))
    obtain ⟨c, hc, hfc⟩ := hsol M hM
    exact ⟨c, hc, hfc.trans (mul_le_mul_of_nonneg_right hlt.le hN0)⟩
  obtain ⟨c, hcK, hmin⟩ := hKc.exists_isMinOn hKne hfc.continuousOn
  have hle : ∀ M ∈ S, f c ≤ M * N := by
    intro M hM
    obtain ⟨d, hd, hfd⟩ := hsol M hM
    refine le_trans ?_ hfd
    rcases le_or_gt (f d) R with h | h
    · exact hmin ⟨hd, h⟩
    · exact hcK.2.trans h.le
  have hfin : f c ≤ interpConst X * N := by
    change f c ≤ sInf S * N
    rcases hN0.eq_or_lt with h0 | h0
    · obtain ⟨M, hM⟩ := hne
      simpa [← h0] using hle M hM
    · rw [← div_le_iff₀ h0]
      exact le_csInf hne fun M hM ↦ (div_le_iff₀ h0).2 (hle M hM)
  set p := (degreeLTEquiv ℂ (k + 1)).symm c
  have hp : coordMap X k (k + 1) le_rfl p = w := hcK.1
  exact ⟨p, natDegree_le_of_mem_degreeLT le_rfl p.property,
    fun a ha j hj ↦ congr_fun hp ⟨⟨a, ha⟩, ⟨j, hj⟩⟩, hfin⟩

/-- Theorem 3(a) as in the paper, with `c = c(M_X)`. -/
theorem theorem3_a_interpConst (M : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ X : MultArray,
    IsInterpolating X → interpConst X = M →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a ∈ X.pts k, ∀ b ∈ X.pts k, a ≠ b → c < √(X.mult k a) →
        c < √(X.mult k b) →
          Disjoint (closedDisc k (X.mult k a) (-c) a) (closedDisc k (X.mult k b) (-c) b) := by
  obtain ⟨c, hc, h⟩ := theorem3_a M
  refine ⟨c, hc, fun X hI hM ↦ h X ⟨1, fun k hk ↦ ?_⟩⟩
  exact hM ▸ interpolatesAt_interpConst hI hk

end MultSampling
