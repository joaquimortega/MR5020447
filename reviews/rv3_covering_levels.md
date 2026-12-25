# Referee rv3: `Covering`, `Incompatibility`, `Levels`, `Intro`; notebook items 1-3, 17-19, 28; completeness

*The scripts in `scratch/` mentioned here are not in the repository. The review is about the scaffold, before the implementation; its corrections were applied.*

Scripts and Lean checks: `scratch/rv3/` (`num.py`, `more.py`, `cover.py`, `eq16.py`, `Check.lean`). PDF read in full (pages 7, 24, 33 also as images).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `Covering` | all true; one unused hypothesis (6) | correct, one step in the wrong order (5); can be made closer to the PDF (2) |
| `Incompatibility` | all true and faithful | correct, constants checked (`κ = 1/25600`) |
| `Levels` | all true for all extreme values tried | correct; small remarks (9, 10) |
| `Intro` | all true and faithful | correct; two library references to complete (11) |
| Notebook 1, 2, 19, 28 | right | |
| Notebook 3, 17 | right in substance, text to be changed (3, 8) | |
| Notebook 18 | **contains a false assertion** (1) | |

No blockers. Majors: 1, 4. The statements can be frozen after deciding on 2, 4, 6 and 7.

## Majors
1. **NOTEBOOK item 18, major (false assertion about the paper).** "It is not always so (one disc can contain another one)" is wrong. Every covering by open discs of radius `≤ 1/8` has three discs, with different centres, with a common point; the PDF is right, only the proof is missing. Proof, by induction on `|Λ|`. Take `a` with `0 ∈ D(a,R_a)`, as in I.2. If the first case of `exists_triple_or_circle_subset` fails, the circle of `a` is in some `D(b,R_b)`, `b ≠ a`. Then `D(a,R_a) ⊂ D(b,R_b)`: put `t = R_a`, `s = d(a,b) ≤ 1/4`, `B = φ_a(b)`. The point `w = φ_a(-ρB/|B|)` is on the circle (`ρ|a| < 1`, no pole), so `f(t) := t√(1-s²)+s√(1-t²) = d(w,b) < R_b`. If `d(z,a) = r < t`, the formula of I.4 gives `d(z,b) ≤ f(r)`, and `f(r) ≤ f(t)` because `f(t)-f(r) ≥ (t-r)(√(15/16) - s(t+r)/(√(1-t²)+√(1-r²))) ≥ 0`. So `D(a,R_a)` can be removed from the covering, and the induction hypothesis applies to `Λ∖{a}`.
   *Fix*, text of item 18: "(G) **Corollary 5** (p. 24): that a covering by small discs has three with a common point is true but needs a proof: remove discs contained in others, and use that a circle is connected. The formalization uses [the dichotomy / this proof]."
   The sentence of `I_covering.md` "is not proved in the PDF" is right and can stay.

4. **Completeness, major: the Remark after Lemma 14 (p. 25) has no counterpart.** The PDF states `k^m (k-m)!/k! ≤ exp(m²/(2k) + o(m²/k))` when `m_k/k → 0`. It is true. *Fix*: add to `Appendix.lean`
   ```lean
   /-- The Remark after Lemma 14: `k^m (k - m)! / k! ≤ exp (m² / (2k) + o(m² / k))`. -/
   theorem lemma14_remark {k m : ℕ} (hm : 2 * m ≤ k) :
       (k : ℝ) ^ m * (k - m).factorial / k.factorial ≤
         Real.exp ((m : ℝ) ^ 2 / (2 * k) + (m : ℝ) ^ 3 / (3 * k ^ 2)) := by
   ```
   Proof: Lemma 14, and with `x = m/k ≤ 1/2`, `x+(1-x)log(1-x) = ∑_{n≥2} xⁿ/(n(n-1)) ≤ x²/2 + (x³/6)/(1-x) ≤ x²/2+x³/3`. Checked numerically for all `k < 400`, `m ≤ k/2`; `k = m = 0` gives `1 ≤ 1`.

## Minors
2. **`exists_triple_or_circle_subset`, `exists_deep_pair`, minor (recommended).** With 1, the claim of the PDF can be a theorem (it elaborates, `Check.lean`):
   ```lean
   theorem exists_triple {Λ : Finset ℂ} {R : ℂ → ℝ}
       (hR : ∀ a ∈ Λ, 0 < R a ∧ R a ≤ 1 / 8) (hc : ⋃ a ∈ Λ, chordalBall a (R a) = univ) :
       ∃ a ∈ Λ, ∃ b ∈ Λ, ∃ b' ∈ Λ, a ≠ b ∧ a ≠ b' ∧ b ≠ b' ∧ ∃ w, chordalDist w a ≤ R a ∧
         chordalDist w b ≤ R b ∧ chordalDist w b' ≤ R b'
   ```
   The proof of `exists_deep_pair` is then only its first case, and is the one of the PDF (three discs, then Lemma 2.1 of [8]). The computation of the second case moves to `exists_triple`, so the length is the same. The present statement is true; keeping it is acceptable if the notebook is corrected.

3. **NOTEBOOK item 17: decision: it is right**, and more can be said.
   (a) (16) does not follow from Theorem 3(a) for the chordal distance. Discs of radii `r = sin α`, `r' = sin α'` are disjoint iff `d(λ,λ') ≥ sin(α+α') = r√(1-r'²)+r'√(1-r²)`, which is `< r+r'`.
   (b) (16) is even **false for interpolating arrays**. Take two points of multiplicity `m ≈ k^{3/4}` with the dilated discs (`c = 1`) tangent. (7) and the hypothesis of Theorem 3(b) hold, so the array is interpolating for `k` large, and `√m+√m'-√k d(λ,λ') ≈ m^{3/2}/k-2c → ∞`. Computed (`eq16.py`): `8.05` for `k = 10⁸`, `98` for `10¹⁶`, `998` for `10²⁴`.
   (c) The proof of the PDF has a **one-line repair** that the notebook should give in fairness: `r+r'-sin(α+α') ≤ rr'(r+r') ≤ 2 max(r,r')² min(r,r')` (since `1-cos ≤ sin²`; checked numerically), so (16) becomes `√m+√m'-√k d(λ,λ') ≤ 2C₁+2(max_{Λ_k}m/k)·min(√m,√m')`. By (7) the last term is `o(1)·min(√m,√m')`, still incompatible with the lower bound `c min(√m,√m')`. Equivalently, use the geodesic distance, for which (16) holds with another constant.
   The repair of the blueprint (common points) is also correct, avoids the case of a common point only at `∞`, and serves the Final Remark; it can stay, with this as the reason.
   *Fix*: replace "need not be bounded" by "is not bounded for some interpolating arrays (two points, `m ≈ k^{3/4}`, dilated discs tangent)" and add (c) as "Shortest repair".

5. **`I_covering.md`, item 4, second case, minor (order).** `B = φ_a(b) ≠ 0` is used before `d(a,b) < 1` is known. If `b` is the antipode of `a`, `mobius a b = x/0 = 0`. *Fix*: first take any point `w₀` of the circle of `a` (`φ_a(ρ)` or `φ_a(-ρ)`, one of them is not a pole); `s = d(a,b) ≤ d(a,w₀)+d(w₀,b) < R_a+R_b ≤ 1/4`. Then define `B`, `W`.

6. **`exists_closer_point`, minor (unused hypothesis).** `hτ1 : τ ≤ 1/8` is not used: in the case `|A| ≥ 4ρ`, `s₀ ≤ 1/8` is enough, and in the other case the bound is `5ρ ≤ 5τ` for every `τ`. Checked numerically for `τ` up to `0.9`. *Fix*: delete `(hτ1 : τ ≤ 1 / 8)`.

7. **Corollary 5 without (7), minor (recommended).** The corollary is false without `hX`, and Remark 2 is false at every level, by the same example: `Λ_k = {0}`, `m = k+1`. The `T_0e_{k,j} = (-1)^je_{k,j}`, `j ≤ k`, are an orthonormal basis, so the array is sampling and interpolating with constant `1`, `min m_λ → ∞`, and `∑m_λ = k+1` for all `k`. This is stronger than `exists_isInterpolating_sum_mult_eq` (only `k = 1`), and also answers negatively the question after Corollary 5 (p. 9) if "the restrictions on the multiplicities" includes (7). *Fix*: add to `Levels.lean` (proof complete in `scratch/rv3/Check.lean`, from `exists_coords` and `localCoeffSq_eq_polyNorm_sq`)
   ```lean
   theorem exists_isInterpolating_and_isSampling :
       ∃ X : MultArray, IsInterpolating X ∧ IsSampling X ∧
         (∀ k, ∑ a ∈ X.pts k, X.mult k a = k + 1) ∧
         ∀ N : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a ∈ X.pts k, N ≤ X.mult k a
   ```
   and mention it in NOTEBOOK item 2. Keep the present example too: it satisfies (7). (7) is also needed in the Final Remark: `Λ_k = {0}`, `m = k`, `p = z^k`, where `𝒰_k = ℂ`.

8. **NOTEBOOK items 2 and 3, minor.**
   Item 3: `‖p_k‖_{𝒫_k/N_{λ,m_λ}}` in Remark 1(b) is not an error: by (a) `p_k - p_λ ∈ N_{λ,m_λ}`, so both quotient norms are equal (`J_levels.md` says so). Write "clearer with `p_λ`; both are equal by (a)". The rest of the item is right (`λ ∈ λ_k`, `dim(𝒫_K)`).
   Item 2: add that "a uniqueness set must have at least `k` points" should be `k+1`.

9. **`I_covering.md`, first lines, minor.** "when `m ≫ k^{1/3}`" is wrong: `√k(m/k)^{3/2} = m^{3/2}/k ≫ 1` iff `m ≫ k^{2/3}`.

10. **`finalRemark`, minor (weaker hypothesis).** The proof is at one level, so the hypothesis on `∑ m_a` is needed only at that level:
   ```lean
   theorem finalRemark : ∃ κ : ℝ, 0 < κ ∧ ∀ X : MultArray, HasSmallMult X →
       ∃ k₀ : ℕ, ∀ k ≥ k₀, ∑ a ∈ X.pts k, X.mult k a ≤ k →
         κ / k ≤ chordalMeasure.real (criticalUnion X k)ᶜ
   ```
   (elaborates). It implies the present one.

11. **`K_intro.md`, minor (library).** In 2, `map_sphereOfComplex_eq_normSphereMeasure` (`AnalysisToolkit.Sphere.Euclidean.Plane`, not imported by `Intro.lean`) is exactly `chordalMeasure.map sphereOfComplex = normSphereMeasure 2`; use it instead of `map_sphereOfComplex_chordalMeasure` and the constant `4π`. In 1, `lintegral_comp_norm_sub_sq` exists but needs the import `AnalysisToolkit.Complex.Polar` (unknown identifier with the present imports). *Fix*: name both imports.

12. **`J_levels.md`, item 4, minor (shorter).** The dimension of the kernel is not needed for `∑m_a = N ≤ k+1`: on the polynomials of degree `< N` the map `L` is injective (`∏(X-a)^{m_a}` divides `p`) and both dimensions are `N`, so it is bijective.

13. **`interpConst`, minor (docstring).** For an array that is not interpolating it is `sInf ∅ = 0`, a junk value; say so. To have `c = c(M_X)` as in the PDF one can add, after `interpolatesAt_interpConst`, the one-line corollary of `theorem3_a` with `M = interpConst X`.

## Checks without findings
- **`exists_neg_half_le_re`**: true, also with zero vectors; 10⁶ random triples.
- **`exists_triple_or_circle_subset`**: `|a| < 1/7`, `ρ < 1/7` (from `1/√63`), `γ` never meets the pole; `Λ = ∅` and `|Λ| = 1` contradict `hc`; it is right also when the discs cover `ℂ` but not `∞`.
- **`exists_closer_point`**: the chain `¾√(1-s₀²) ≥ 0.6`, `0.3·0.9τ ≥ τ/8`, `5ρ ≤ 5τ` is right; the pole is avoided with one of `ρ = τ, 9τ/10`; 2·10⁶ random configurations with `w` anywhere, angle `2π/3` included, for both values of `ρ`: minimum of the slack `0` up to rounding (`-4·10⁻¹⁷`).
- **`exists_deep_pair`**: second case, `t²(1-2s²)+1.8st√(1-s²)√(1-t²) ≥ st/4+t²/64`: right, also with the angle `1/4`. Random coverings by about 1000 caps with `τ = min R, min R/10, min R/100`: a deep pair always exists.
- **`corollary5`**: `max(R_a-τ/8, 5τ)√k = max(√m_a-C₁, 40K)`: right. If `Λ_k = ∅` for large `k`, sampling fails: consistent.
- **`finalRemark`**: `δ = 1/(160√k)`, both cases give `δ²`; `r_a-τ/16 ≥ 5τ`: right. `k = 0`: `κ/0 = 0`. `Λ_k = ∅`: the measure is `1`. `κ` is absolute, `k₀` depends on `X`: as in the PDF.
- **`Levels`**: `k = 0`; `Λ_k = ∅`; `m = 0`; `m_a > k+1` (`e_{k,j} = 0`, consistent in `isVanishing_iff`, `quotNorm_sq`, `sum_mult_le`; `hm` is needed only for `⇐` in `remark1_interpolation`). `hC` in `lt_sum_mult` is needed (`C = 0`, `Λ_k = ∅`). `M ≤ 0` is harmless in `sum_mult_le`. In `isSampling_iff`, `isInterpolating_iff` the maximum of the constants works.
- **`Intro`**: the moments `j!l!/(j+l+1)!` (numerically too) and `σ(S) = 2π²`. `polyNorm_sq_eq_integral_sphere` is true also without `natDegree ≤ k` (both integrals are the same, `0` if not integrable).
- Notebook 1, 19, 28: right. In 19 the PDF prints `c min(√m_λ,√m_λ')+C₂`; what follows is `c min(…)+cC₂`.
- Names of `I`, `J`, `K` in Mathlib: exist (`#check` in `Check.lean`).

## Completeness: content of the PDF without a counterpart in the Lean files
Section 1.1 with (2) is left out on purpose. All the numbered theorems, propositions, lemmas, corollaries, Remarks 1 and 2 and the Final Remark have one. Missing:
1. The Remark after Lemma 14 (p. 25): finding 4.
2. p. 6: "Alternatively, `X` is `L²`-sampling if `{T_λe_{k,j}}` is a frame with constants independent of `k`". It is the definition read in another way; optional, the library has frames (`Kernels/Frames`).
3. p. 4: `d` is the distance of `𝕊²` (normalized), the discs are the caps. In the library: `dist_sphereOfComplex`. Mention it in `Intro.lean`.
4. p. 10: `Δ(z,r) = D(z, r/√(1+r²))`, `r_{λ,m} = √(m/(k-m))`; p. 11: the rephrasing of Lemma 7 for `Δ(λ,r)`, and (11). (11) is `chordalMeasure_chordalBall` of the library; the rest is `chordalDist_sq_eq_mobius`. Optional.
5. p. 9, Remarks 1.1: functions of the Fock space are limits of `p_k(z/√k)`, and the theorems of [8] are limit cases. Quoted from [12], without a statement; note in the README that it is left out.
6. p. 25: `ψ_{m,k}` increases on `[0,m/k]`, decreases on `[m/k,1]`, and is concave near the maximum. Internal to the proof of Lemma 15; no statement needed.
7. p. 22: `Δ̃(|z|²/(1+|z|²)) = (1-|z|²)/(1+|z|²)` is the case `h(s) = s` of `ddbar_comp_chordalDist_sq`; say it in a docstring.
