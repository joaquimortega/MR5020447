/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MultSampling.Space
public import AnalysisToolkit.Sphere.Stereographic
public import AnalysisToolkit.Sphere.Euclidean.Defs
import AnalysisToolkit.Sphere.Euclidean.Plane
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The norm of homogeneous polynomials (Section 1)

The norm (1) of a homogeneous polynomial on the unit sphere of `ℂ²`, and the norm of `𝒫_k` as an
integral on the sphere `𝕊²`.

## Main results

* `integral_norm_homogenize_sq`: the norm (1) of `Q` is the norm of `p` in `𝒫_k`.
* `map_stereoProj`: `ν` is the image of the normalized area of `𝕊²` by the stereographic projection.
* `polyNorm_sq_eq_integral_sphere`: the norm of `𝒫_k` as an integral on `𝕊²`.
-/

public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

variable {k : ℕ} {p : ℂ[X]}

/-! ### The unit sphere of `ℂ²` -/

/-- The unit sphere of `ℂ²`. -/
abbrev UnitSphereC2 : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The normalized surface measure on the unit sphere of `ℂ²`. -/
@[expose] noncomputable def sphereProb : Measure UnitSphereC2 :=
  ((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere

/-- The homogeneous polynomial `Q(z, w) = ∑ a_j z^j w^{k-j}` with `p(z) = Q(z, 1)`. -/
@[expose] noncomputable def homogenize (k : ℕ) (p : ℂ[X]) (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j * x 0 ^ j * x 1 ^ (k - j)

/-! ### The moments of the surface measure -/

/-- The Gaussian moment `∫ z^a z̄^b e^{-|z|²} dm = δ_{ab} π a!` of the plane. -/
private theorem integral_pow_mul_conj_pow_mul_exp (a b : ℕ) :
    ∫ z : ℂ, z ^ a * conj z ^ b * (Real.exp (-‖z‖ ^ 2) : ℂ) =
      if a = b then (Real.pi : ℂ) * a.factorial else 0 := by
  have h : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ a = a.factorial := by
    have h1 := Real.Gamma_eq_integral (Nat.cast_add_one_pos (α := ℝ) a)
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h1
    simp only [Real.rpow_natCast] at h1
    rw [← Complex.ofReal_natCast, h1, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← h, ← TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow (fun t ↦ (Real.exp (-t) : ℂ))]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

/-- The identification of `ℂ × ℂ`, with the `L²` norm, with `ℂ²`. -/
private noncomputable def pairIso : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun p := !₂[p.fst, p.snd]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    change ‖(!₂[p.fst, p.snd] : EuclideanSpace ℂ (Fin 2))‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, Fin.sum_univ_two]
    rfl

/-- Fubini on `ℂ²` for a product of functions of the two coordinates. -/
private theorem integral_coord_mul (f g : ℂ → ℂ) :
    ∫ x : EuclideanSpace ℂ (Fin 2), f (x 0) * g (x 1) = (∫ z, f z) * ∫ z, g z := by
  have h : MeasurePreserving (fun q : ℂ × ℂ ↦ pairIso (WithLp.toLp 2 q)) volume volume :=
    pairIso.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ)
  have he : MeasurableEmbedding (fun q : ℂ × ℂ ↦ pairIso (WithLp.toLp 2 q)) :=
    ((WithLp.homeomorphProd 2 ℂ ℂ).symm.trans pairIso.toHomeomorph).measurableEmbedding
  rw [← h.integral_comp he]
  exact integral_prod_mul (μ := volume) (ν := volume) f g

/-- The radial integral `∫_0^∞ r^{2n+3} e^{-r²} dr = (n+1)!/2`. -/
private theorem integral_volumeIoiPow_pow_mul_exp (n : ℕ) :
    ∫ r : Ioi (0 : ℝ), r.val ^ (2 * n) * Real.exp (-r.val ^ 2) ∂Measure.volumeIoiPow 3 =
      (n + 1).factorial / 2 := by
  rw [TauCeti.integral_volumeIoiPow 3 fun r ↦ r ^ (2 * n) * Real.exp (-r ^ 2)]
  have h : ∀ r : ℝ, r ^ 3 • (r ^ (2 * n) * Real.exp (-r ^ 2)) =
      r ^ ((2 * n + 3 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ)) := fun r ↦ by
    rw [smul_eq_mul, Real.rpow_natCast, Real.rpow_two, pow_add]
    ring
  simp_rw [h]
  rw [integral_rpow_mul_exp_neg_rpow two_pos
    ((neg_lt_zero.2 one_pos).trans_le (Nat.cast_nonneg _))]
  have h2 : (((2 * n + 3 : ℕ) : ℝ) + 1) / 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h2, Real.Gamma_nat_eq_factorial]
  ring

/-- The monomial `x₀^a x̄₀^b x₁^c x̄₁^d` on `ℂ²`. -/
private noncomputable def monomialC2 (a b c d : ℕ) (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  x 0 ^ a * conj (x 0) ^ b * (x 1 ^ c * conj (x 1) ^ d)

/-- The monomial is homogeneous of degree `a + b + c + d`. -/
private theorem monomialC2_smul (a b c d : ℕ) (r : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    monomialC2 a b c d (r • x) = (r : ℂ) ^ (a + b + (c + d)) * monomialC2 a b c d x := by
  simp only [monomialC2, PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_pow,
    pow_add]
  ring

/-- The Gaussian integral of a monomial, as a product of integrals in the plane. -/
private theorem integral_monomialC2_mul_exp (a b c d : ℕ) :
    ∫ x, monomialC2 a b c d x * (Real.exp (-‖x‖ ^ 2) : ℂ) =
      (if a = b then (Real.pi : ℂ) * a.factorial else 0) *
        (if c = d then (Real.pi : ℂ) * c.factorial else 0) := by
  rw [← integral_pow_mul_conj_pow_mul_exp, ← integral_pow_mul_conj_pow_mul_exp,
    ← integral_coord_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [monomialC2, h, neg_add, Real.exp_add, Complex.ofReal_mul]
  ring

/-- The Gaussian integral of a monomial of degree `2n`, in polar coordinates. -/
private theorem integral_monomialC2_mul_exp_eq_toSphere {a b c d n : ℕ}
    (hn : a + b + (c + d) = 2 * n) :
    ∫ x, monomialC2 a b c d x * (Real.exp (-‖x‖ ^ 2) : ℂ) =
      (∫ x : UnitSphereC2, monomialC2 a b c d x
        ∂(volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere) * ((n + 1).factorial / 2) := by
  set μ : Measure (EuclideanSpace ℂ (Fin 2)) := volume
  set F : EuclideanSpace ℂ (Fin 2) → ℂ := fun x ↦
    monomialC2 a b c d x * (Real.exp (-‖x‖ ^ 2) : ℂ) with hF
  set g : UnitSphereC2 × Ioi (0 : ℝ) → ℂ := fun q ↦
    monomialC2 a b c d q.1 * ((q.2.val ^ (2 * n) * Real.exp (-q.2.val ^ 2) : ℝ) : ℂ)
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) - 1 = 3 := by
    rw [← pairIso.toLinearEquiv.finrank_eq,
      (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex]
  have h : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin 2))),
      F x = g (homeomorphUnitSphereProd _ x) := fun x ↦ by
    have h1 := TauCeti.homeomorphUnitSphereProd_snd_smul_fst x
    set q := homeomorphUnitSphereProd (EuclideanSpace ℂ (Fin 2)) x
    have h2 : ‖(x : EuclideanSpace ℂ (Fin 2))‖ = q.2 := by
      rw [← h1, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (le_of_lt q.2.property)]
    simp only [hF, g, h2]
    rw [← h1, monomialC2_smul, hn]
    push_cast
    ring
  calc ∫ x, F x ∂μ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin 2))), F x ∂μ.comap (↑) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ q, g q ∂μ.toSphere.prod (Measure.volumeIoiPow 3) := by
        rw [← hdim]
        simp_rw [h]
        exact μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) g
    _ = _ := by
        rw [integral_prod_mul (fun x : UnitSphereC2 ↦ monomialC2 a b c d x)
          (fun r : Ioi (0 : ℝ) ↦ ((r.val ^ (2 * n) * Real.exp (-r.val ^ 2) : ℝ) : ℂ)),
          integral_complex_ofReal, integral_volumeIoiPow_pow_mul_exp]
        push_cast
        rfl

/-- The moments of the surface measure of the unit sphere of `ℂ²`, by computing the Gaussian
integral of the monomial in two ways. -/
private theorem integral_monomialC2_toSphere (a b c d n : ℕ) (hac : a + c = n)
    (hbd : b + d = n) :
    (∫ x : UnitSphereC2, monomialC2 a b c d x
        ∂(volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere) * ((n + 1).factorial / 2) =
      (if a = b then (Real.pi : ℂ) * a.factorial else 0) *
        (if c = d then (Real.pi : ℂ) * c.factorial else 0) := by
  rw [← integral_monomialC2_mul_exp_eq_toSphere (by omega), integral_monomialC2_mul_exp]

/-- The area of the unit sphere of `ℂ²` is `2 π²`. -/
private theorem toSphere_real_univ_C2 :
    (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere.real univ = 2 * Real.pi ^ 2 := by
  have h := integral_monomialC2_toSphere 0 0 0 0 0 rfl rfl
  simp only [monomialC2, pow_zero, mul_one, integral_const, Complex.real_smul, zero_add,
    Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, ite_true] at h
  have h2 : ((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere.real univ : ℂ) =
      ((2 * Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h2

/-! ### The norm on the unit sphere of `ℂ²` -/

/-- The `L²` norm of `Q` on the unit sphere of `ℂ²`, for the area measure. -/
private theorem integral_norm_homogenize_sq_toSphere (k : ℕ) (p : ℂ[X]) :
    ∫ x : UnitSphereC2, ‖homogenize k p x‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere =
      ∑ i ∈ Finset.range (k + 1), ‖p.coeff i‖ ^ 2 *
        (2 * Real.pi ^ 2 * i.factorial * (k - i).factorial / (k + 1).factorial) := by
  set σ := (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere
  have hint : ∀ a b c d : ℕ, ∀ z : ℂ,
      Integrable (fun x : UnitSphereC2 ↦ z * monomialC2 a b c d x) σ := fun a b c d z ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    unfold monomialC2
    fun_prop
  have hexp : ∀ x : UnitSphereC2, ((‖homogenize k p x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        p.coeff i * conj (p.coeff j) * monomialC2 i j (k - i) (k - j) x := fun x ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', homogenize, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [monomialC2, map_mul, map_pow]
    ring
  have h : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      ∫ x : UnitSphereC2, p.coeff i * conj (p.coeff j) * monomialC2 i j (k - i) (k - j) x ∂σ =
        if i = j then ((‖p.coeff i‖ ^ 2 * (2 * Real.pi ^ 2 * i.factorial *
          (k - i).factorial / (k + 1).factorial) : ℝ) : ℂ) else 0 := fun i hi j hj ↦ by
    have hik : i ≤ k := Finset.mem_range_succ_iff.1 hi
    have hjk : j ≤ k := Finset.mem_range_succ_iff.1 hj
    have hm := integral_monomialC2_toSphere i j (k - i) (k - j) k (by omega) (by omega)
    rw [integral_const_mul]
    split_ifs with hij
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl] at hm
      have hf : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [Complex.mul_conj']
      push_cast
      rw [mul_div_assoc', eq_div_iff hf]
      linear_combination (2 * (‖p.coeff i‖ : ℂ) ^ 2) * hm
    · rw [ite_eq_right hij, zero_mul] at hm
      have hf : (((k + 1).factorial : ℕ) : ℂ) / 2 ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) two_ne_zero
      rw [(mul_eq_zero.1 hm).resolve_right hf, mul_zero]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ _ _ _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _ _ _ _, Finset.sum_congr rfl (h i hi),
    Finset.sum_ite_eq, ite_eq_left hi]

/-- (1): `(k + 1) ∫ |Q|² dμ = ∑ |a_j|² / (k choose j) = ‖p‖_k²`. -/
theorem integral_norm_homogenize_sq (hp : p.natDegree ≤ k) :
    (k + 1) * ∫ x, ‖homogenize k p x‖ ^ 2 ∂sphereProb = polyNorm k p ^ 2 := by
  have hσ : ((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere univ)⁻¹.toReal =
      (2 * Real.pi ^ 2)⁻¹ := by
    rw [ENNReal.toReal_inv, ← measureReal_def, toSphere_real_univ_C2]
  rw [sphereProb, integral_smul_measure, hσ, integral_norm_homogenize_sq_toSphere,
    polyNorm_sq_eq_sum hp, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Finset.mem_range_succ_iff.1 hi
  rw [Nat.cast_choose ℝ hik, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (k : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h3 : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

/-! ### The norm on `𝕊²` -/

/-- The stereographic projection `Π` from the north pole of `𝕊²` to the plane. The value at the pole
is `0`, a junk value. -/
@[expose] noncomputable def stereoProj (x : Sph 2) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 2),
    (x : EuclideanSpace ℝ (Fin 3)) 1 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 2)⟩

/-- The stereographic projection is measurable. -/
private theorem measurable_stereoProj : Measurable stereoProj := by
  have h : Measurable fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ) :=
    Complex.measurableEquivRealProd.symm.measurable
  unfold stereoProj
  exact h.comp (f := fun x : Sph 2 ↦
    ((x : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 2),
      (x : EuclideanSpace ℝ (Fin 3)) 1 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 2)))
    (by fun_prop)

/-- `ν` is the image of the normalized area `Θ` of `𝕊²` by the stereographic projection. -/
theorem map_stereoProj : (normSphereMeasure 2).map stereoProj = chordalMeasure := by
  have hid : stereoProj ∘ sphereOfComplex = id := by
    funext z
    have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : 1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
      field_simp
      ring
    refine Complex.ext ?_ ?_
    all_goals
      simp only [Function.comp_apply, stereoProj, sphereOfComplex, Matrix.cons_val, id_eq]
      rw [h2]
      field_simp
  rw [← map_sphereOfComplex_eq_normSphereMeasure,
    Measure.map_map measurable_stereoProj continuous_sphereOfComplex.measurable,
    hid, Measure.map_id]

/-- The norm of `𝒫_k` on the sphere: `‖p‖² = (k + 1) ∫ s(Π(w))² dΘ(w)`, where
`s(z) = |p(z)| / (1 + |z|²)^{k/2}`. -/
theorem polyNorm_sq_eq_integral_sphere (k : ℕ) (p : ℂ[X]) :
    polyNorm k p ^ 2 = (k + 1) * ∫ w, density k p (stereoProj w) ∂normSphereMeasure 2 := by
  rw [polyNorm_sq_eq_integral, ← map_stereoProj,
    integral_map measurable_stereoProj.aemeasurable
      (continuous_density k p).aestronglyMeasurable]

end MultSampling
