/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.PolynomialKernel

/-!
# Definitions

The notions of C. A. Cruz, X. Massaneda, J. Ortega-Cerdà, *Multiple sampling and interpolation in a
space of polynomials*, J. Fourier Anal. Appl. 32 (2026), 20. The measure `ν` of the paper is
`AnalysisToolkit.chordalMeasure`, the probability `dm(z) / (π (1 + |z|²)²)` on `ℂ`, and the distance
`d` is `AnalysisToolkit.chordalDist`. The space `𝒫_k` is the set of the polynomials `p : ℂ[X]` with
`p.natDegree ≤ k`.

## Main definitions

* `polyInner`, `polyNorm`: the inner product and the norm of `𝒫_k`; `basisPoly k j` is `e_{k,j}` and
  `reprKernel k w` is the reproducing kernel `K_w`.
* `mobius a` is `φ_a` and `translate k a` is the isometry `T_a` of `𝒫_k`.
* `MultArray`: arrays `X = {(Λ_k, m^{(k)})}`; `HasSmallMult` is the condition (7).
* `IsSampling`, `IsInterpolating`: `L²`-sampling and `L²`-interpolating arrays, with constants for
  all `k ≥ 1`. `IsEventuallySampling`, `IsEventuallyInterpolating`: the same for `k` large.
* `overlap`, `HasOverlapLE`, `HasFiniteOverlap`: the number of critical discs over a point.
* `openDisc k m c a`, `closedDisc k m c a`: the discs `√k d(z, a) < √m + c` and `≤ √m + c`.
* `incBeta j l x`: the normalized incomplete beta function `I(j + 1, l + 1; x)`.
* `localNormSq k p a R`: the square of the norm `‖p‖_{k, D(a, R)}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace MultSampling

/-! ### The space `𝒫_k` -/

/-- The function `|p(z)|² / (1 + |z|²)^k`. -/
def density (k : ℕ) (p : ℂ[X]) (z : ℂ) : ℝ := ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ k

/-- The inner product `⟨p, q⟩_k = (k + 1) ∫ p q̄ / (1 + |z|²)^k dν` of `𝒫_k`. -/
def polyInner (k : ℕ) (p q : ℂ[X]) : ℂ :=
  (k + 1) * ∫ z, p.eval z * conj (q.eval z) / ((1 + ‖z‖ ^ 2) ^ k : ℝ) ∂chordalMeasure

/-- The norm `‖p‖_{k,2}` of `𝒫_k`. -/
def polyNorm (k : ℕ) (p : ℂ[X]) : ℝ := √((k + 1) * ∫ z, density k p z ∂chordalMeasure)

/-- The polynomial `e_{k,j} = (k choose j)^{1/2} z^j` of (3). It is `0` for `j > k`. -/
def basisPoly (k j : ℕ) : ℂ[X] := C ((√(k.choose j) : ℝ) : ℂ) * X ^ j

/-- The reproducing kernel `K_w = (1 + w̄ z)^k` of `𝒫_k`. -/
def reprKernel (k : ℕ) (w : ℂ) : ℂ[X] := (1 + C (conj w) * X) ^ k

/-- The rotation of the sphere `φ_a(z) = (a - z) / (1 + ā z)` of (4). The value at the pole
`-1/ā` is a junk value. -/
def mobius (a z : ℂ) : ℂ := (a - z) / (1 + conj a * z)

/-- The operator `T_a p(z) = ((1 + ā z)² / (1 + |a|²))^{k/2} p(φ_a(z))`, written as a polynomial,
see `eval_translate`. -/
def translate (k : ℕ) (a : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C ((√(1 + ‖a‖ ^ 2) ^ k : ℝ) : ℂ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * (C a - X) ^ j * (1 + C (conj a) * X) ^ (k - j)

/-- The square of the norm `‖p‖_{k, D(a, R)}` of the restriction to the disc `D(a, R)`, as in
(12). -/
def localNormSq (k : ℕ) (p : ℂ[X]) (a : ℂ) (R : ℝ) : ℝ :=
  (k + 1) * ∫ z in chordalBall a R, density k p z ∂chordalMeasure

/-- The normalized incomplete beta function `I(j + 1, l + 1; x)` of the paper, for integer
parameters. -/
def incBeta (j l : ℕ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ j * (1 - t) ^ l) / ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ l

/-! ### Arrays -/

/-- An array `X = {(Λ_k, m^{(k)})}_k`: finite sets `Λ_k = pts k` of points of the plane with
multiplicities `m_a = mult k a ≥ 1`. The level `k = 0` plays no role. -/
structure MultArray where
  /-- The finite set `Λ_k`. -/
  pts : ℕ → Finset ℂ
  /-- The multiplicity of the point `a` of `Λ_k`. -/
  mult : ℕ → ℂ → ℕ
  one_le_mult : ∀ k, ∀ a ∈ pts k, 1 ≤ mult k a

/-- Condition (7): `sup_{a ∈ Λ_k} m_a / k → 0`. -/
def HasSmallMult (X : MultArray) : Prop :=
  Tendsto (fun k : ℕ ↦ (((X.pts k).sup (X.mult k) : ℕ) : ℝ) / k) atTop (𝓝 0)

/-- The sum `∑_{j < m} |⟨p, T_a e_{k,j}⟩_k|²`. -/
def localCoeffSq (k : ℕ) (p : ℂ[X]) (a : ℂ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ‖polyInner k p (translate k a (basisPoly k j))‖ ^ 2

/-- The sum `∑_{a ∈ Λ_k} ∑_{j < m_a} |⟨p, T_a e_{k,j}⟩_k|²`. -/
def sampleSum (X : MultArray) (k : ℕ) (p : ℂ[X]) : ℝ :=
  ∑ a ∈ X.pts k, localCoeffSq k p a (X.mult k a)

/-- The sampling inequalities with constant `C` at the level `k`. -/
def SamplesAt (X : MultArray) (k : ℕ) (C : ℝ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ k →
    C⁻¹ * polyNorm k p ^ 2 ≤ sampleSum X k p ∧ sampleSum X k p ≤ C * polyNorm k p ^ 2

/-- `X` is an `L²`-sampling array. -/
def IsSampling (X : MultArray) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → SamplesAt X k C

/-- `X` satisfies the sampling inequalities for `k` large, with a constant independent of `k`. -/
def IsEventuallySampling (X : MultArray) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, SamplesAt X k C

/-- At the level `k` one can interpolate with constant `M`: for all values `v` there is `p ∈ 𝒫_k`
with `⟨p, T_a e_{k,j}⟩_k = v a j` for `a ∈ Λ_k`, `j < m_a`, and `‖p‖ ≤ M ‖v‖_{ℓ²}`. If some
`m_a > k + 1` this fails, because `e_{k,j} = 0` for `j > k`. -/
def InterpolatesAt (X : MultArray) (k : ℕ) (M : ℝ) : Prop :=
  ∀ v : ℂ → ℕ → ℂ, ∃ p : ℂ[X], p.natDegree ≤ k ∧
    (∀ a ∈ X.pts k, ∀ j < X.mult k a, polyInner k p (translate k a (basisPoly k j)) = v a j) ∧
    polyNorm k p ≤ M * √(∑ a ∈ X.pts k, ∑ j ∈ Finset.range (X.mult k a), ‖v a j‖ ^ 2)

/-- `X` is an `L²`-interpolating array. -/
def IsInterpolating (X : MultArray) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k → InterpolatesAt X k M

/-- `X` is interpolating for `k` large, with a constant independent of `k`. -/
def IsEventuallyInterpolating (X : MultArray) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, InterpolatesAt X k M

/-- The interpolation constant `M_X`: the smallest constant for all the levels `k ≥ 1`. It is `0`, a
junk value, if `X` is not interpolating. -/
def interpConst (X : MultArray) : ℝ := sInf {M | 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → InterpolatesAt X k M}

/-! ### Discs -/

/-- The open disc `D(a, (√m + c) / √k) = {z : √k d(z, a) < √m + c}`. For `c = 0` it is the critical
disc `D_{a,m}` of (6). -/
def openDisc (k m : ℕ) (c : ℝ) (a : ℂ) : Set ℂ := {z | √k * chordalDist z a < √m + c}

/-- The closed disc `{z : √k d(z, a) ≤ √m + c}`. -/
def closedDisc (k m : ℕ) (c : ℝ) (a : ℂ) : Set ℂ := {z | √k * chordalDist z a ≤ √m + c}

open scoped Classical in
/-- The number `∑_{a ∈ Λ_k} χ_{D_{a,m_a}}(z)` of critical discs that contain `z`. -/
def overlap (X : MultArray) (k : ℕ) (z : ℂ) : ℕ :=
  ((X.pts k).filter fun a ↦ z ∈ openDisc k (X.mult k a) 0 a).card

/-- `S_X ≤ S`: every point is in at most `S` critical discs of each level `k ≥ 1`. -/
def HasOverlapLE (X : MultArray) (S : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → ∀ z, overlap X k z ≤ S

/-- The finite overlap condition `S_X < ∞`. -/
def HasFiniteOverlap (X : MultArray) : Prop := ∃ S : ℕ, HasOverlapLE X S

/-- The union `𝒰_k(-c)` of the contracted discs with `√m_a > c`. -/
def contractedUnion (X : MultArray) (k : ℕ) (c : ℝ) : Set ℂ :=
  ⋃ a ∈ X.pts k, ⋃ _ : c < √(X.mult k a), closedDisc k (X.mult k a) (-c) a

/-- The union `𝒰_k` of the critical discs. -/
def criticalUnion (X : MultArray) (k : ℕ) : Set ℂ := ⋃ a ∈ X.pts k, openDisc k (X.mult k a) 0 a

/-- `X` is a zero array: at each level `k ≥ 1` there is `p ∈ 𝒫_k`, `p ≠ 0`, that vanishes at each
`a ∈ Λ_k` with multiplicity at least `m_a`. -/
def IsZeroArray (X : MultArray) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧
    ∀ a ∈ X.pts k, (Polynomial.X - C a) ^ X.mult k a ∣ p

/-! ### Vanishing subspaces -/

/-- `p` belongs to the subspace `N_{a,m}` of `𝒫_k`: the derivatives of order `< m` vanish at `a`. -/
def IsVanishing (k : ℕ) (a : ℂ) (m : ℕ) (p : ℂ[X]) : Prop :=
  p.natDegree ≤ k ∧ ∀ j < m, (derivative^[j] p).eval a = 0

/-- The norm of `p` in the quotient `𝒫_k / N_{a,m}`. -/
def quotNorm (k : ℕ) (a : ℂ) (m : ℕ) (p : ℂ[X]) : ℝ :=
  ⨅ q : {q : ℂ[X] // IsVanishing k a m q}, polyNorm k (p - q)

end MultSampling
