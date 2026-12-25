# Review rv1: Defs, Space, Beta, Appendix, Local; NOTEBOOK items 1-8, 12, 20-27

*The scripts in `scratch/` mentioned here are not in the repository. The review is about the scaffold, before the implementation; its corrections were applied.*

Scope: `MultSampling/{Defs,Space,Beta,Appendix,Local}.lean`, `blueprint/{A_space,B_beta,C_appendix,D_local}.md`, against the PDF (pages 1-9, 11-16, 24-32, formulas checked on page images where the text layer is ambiguous).

| Module | Verdict |
|---|---|
| `Defs` | accept (faithful); minor 7, 8 |
| `Space` + A | accept |
| `Beta` + B | accept; minor 3 |
| `Appendix` + C | accept; all statements true, constants of the proofs right; minor 1, 4, 5, 6 |
| `Local` + D | accept; all statements true; minor 2 |
| NOTEBOOK 1-8, 12, 20-27 | one wrong erratum (item 20, finding 9, major); the others are right; minor 10-13 |

**No blockers. One major (NOTEBOOK only).**

## How it was checked
- Every statement read by hand with `k = 0`, `m = 0`, `m = k`, `m > k`, `j > k`, `a = 0`, `R = 0`, `R = 1`, `z` antipodal to `a`, degree `> k` where there is no degree hypothesis (`polyInner_self`, `conj_polyInner`, `polyInner_C_mul_left`: true, both sides use the same junk value). No counterexample.
- Quantifiers: in Lemmas 15, 16(a), 9, 17, 11, 12 the constants come before `k`, `m`, `p`, `a`. Right. `k = 0` in `m₀ ≤ m ≤ δk` forces `m = 0`, which is excluded when the proof takes `m₀ ≥ 1` (in 16(a) with `m = 0` both sides are `1`).
- Elaboration: the five files compile with no message other than `sorry`. The casts in `lemma9_b`, `lemma14`, `lemma16_a`, `exists_le_incBeta`, `lemma17` are the intended ones (`#check` with `pp.coercions.types`): real division everywhere, `k - m` and `k - j` in ℕ only as exponent or under the factorial.
- Library names cited in A-C: all those I looked up exist (`chordalRotation_exchange`, `norm_sq_add_norm_sq_exchange`, `one_add_norm_chordalRotation_sq`, `ae_ne_pole_chordalRotation`, `norm_chordalCoh_sq`, `chordalDist_sq_eq`, `lintegral_comp_chordalDist_sq`, `norm_eval_sq_div_le`, `integral_pow_mul_conj_pow_of_ne`, `Polynomial.X_pow_dvd_iff`, `Polynomial.eq_of_infinite_eval_eq`, `Complex.betaIntegral`, `Complex.Gamma_mul_Gamma_eq_betaIntegral`; the 12 lemmas to copy from `MR4895872/ConcStab/Basic.lean`). Not looked up: `EuclideanSpace.norm_eq`, `norm_add_le`, `add_pow`, `ciSup_le` (standard Mathlib).
- Numerics, `scratch/rv1/num.py`, `num2.py` (finite samples, not proofs):
  - Lemma 14, all `m ≤ k ≤ 40`: maximal ratio 1 (`m = 0`).
  - Lemma 16(a), `a ∈ {.1,.3,1,3}`, on `[m-a√m, m]`: slack positive, near `1.5a²`.
  - Lemma 16(b), also with `m = k`: holds. Lemma 9(b), also with `m = k`: ratio at most `0.73 e^{-a²/2}`.
  - Lemma 9(a), worst `j = m-1`: `≥ 0.5` for `a = 0`, about `0.13`, `0.009`, `1e-4` for `a = 1, 2, 3`, stable in `m`, `k`.
  - Lemma 15: ratio/`c` at least `0.27`. Lemma 17: `≥ 0.25`. The claim in C.8: `√m B ≥ 0.11`.
  - Parseval, `T_aT_a = 1`, `localNormSq_eq_sum`, `localNormSq_translate_one`: error `1e-13` for `k ≤ 9`, `a ∈ {0, .7-.2i, 3+4i}`, `R` from `0` to nearly `1`.

## Findings: statements
1. **`lemma16_b`, minor (unneeded hypotheses).** `hm : 1 ≤ m` and `hmk : m < k` are not needed.
   - `m = 0`: `s ∈ [a², 0]` gives `a = 0`, equality. If `a > 0`, then `m ≥ a² > 0`.
   - `m = k`: then `j = k`, the exponent `k - j` is `0`, and `k log(1-a/√s) ≤ -ka²/(2s) ≤ -a²/2`.

   Fix: delete `hm`, `hmk`. In C.4 treat `j = k` apart (no factor in `k-s`); for `j < k` one has `s ≤ m ≤ j < k`. In the docstring: "for `m ≤ j ≤ k` and `s ∈ [a², m]`".
2. **`lemma9_b`, `localNormSq_le_add`, `lemma12`, minor (unneeded hypotheses).**
   - `lemma9_b`: `m < k` is not needed. `m = k` follows from 1; for `m > k`, `Finset.Icc m k` is empty; `k = m = 0` is excluded by `0 < a² ≤ m`. Keep `a² ≤ m`.
   - `localNormSq_le_add`: neither `b² ≤ m` nor `m < k` is needed. If `√m ≤ b`, the radius is `≤ 0`, the disc is empty, the left side is `0`. If `m > k`, `localCoeffSq k p a m = ‖p‖²` (`localCoeffSq_eq_polyNorm_sq`) and `localNormSq ≤ ‖p‖²` for every radius. If `k = 0`, the radius is `0`.
   - `lemma12`: the same.

   Fix: `∃ b : ℝ, 0 < b ∧ ∀ k m : ℕ, ∀ p : ℂ[X], p.natDegree ≤ k → ∀ a : ℂ, …` in both, and delete `m < k →` in `lemma9_b`. Add the three cases to D.3. This also removes the side condition from the applications in E.5 and F. If you prefer to stay near the paper, the present statements are true and can be frozen.
3. **`Beta`, minor (missing interface).** F uses "monotonicity of `localNormSq` in the disc" and "`localNormSq ≤ ‖·‖²`", and finding 2 uses the second; no public lemma states them. Fix: add to `Beta.lean`
   ```lean
   theorem localNormSq_nonneg (k : ℕ) (p : ℂ[X]) (a : ℂ) (R : ℝ) : 0 ≤ localNormSq k p a R
   theorem localNormSq_mono (hp : p.natDegree ≤ k) (a : ℂ) {R R' : ℝ} (h : R ≤ R') :
       localNormSq k p a R ≤ localNormSq k p a R'
   theorem localNormSq_le (hp : p.natDegree ≤ k) (a : ℂ) (R : ℝ) :
       localNormSq k p a R ≤ polyNorm k p ^ 2
   ```
   (`setIntegral_mono_set`, `setIntegral_le_integral`, `integrable_density`.) Proofs that elaborate: `scratch/rv1/New.lean` (they use `integrable_density`, still a `sorry` in `Space`). The same file derives the form of finding 2 for `localNormSq_le_add` from the one with `b² ≤ m`, `m ≤ k`.

## Findings: written proofs
4. **C.3 (Lemma 16(a)), minor.** `δ` and `m₀` are not given, and the last bound needs more than the text says: `√(5/4)/(1-δ) ≤ 5/4` requires `δ ≤ 0.105`. Fix: write "`δ = 1/10`, `m₀ ≥ max(1, 25a²)`". Then `m/s ≤ 5/4`, `a/√s ≤ 1/2`, `m/(k-m) ≤ 1/9`, and the sum is `≤ 2.75a²`.
5. **C.5 (Lemma 9(a)), minor.** "with `a' = 2a` or `a`" is a leftover: the argument is right with `a' = a`, and only so as written. Fix: "Apply Lemma 16(a) to `n` with the same `a`". Say also `m₀ ≥ a² + 1`, so that `n ≥ a²` and `n - a√n ≥ 0`. The step `n-a√n ≤ m-a√m` is right.
6. **C.8 (Lemma 17), minor.** Say what `m₀`, `δ` must give: `i ≥ 1` (`m = 2` has `i = 0`) and `x/(k-i) ≤ 1/2` for `log(1-t) ≥ -t-t²`. `δ ≤ 1/2`, `m₀ = 9` are enough: `k-i ≥ m`, `x ≤ √m+1 ≤ m/2`, `i ≥ m/2`, hence `x²/(k-i) + x²/(2i) ≤ 2(√m+1)²/m ≤ 4`.

   Other checks of C, all right: C.1 (the induction step is exactly `(1+1/(n-1))^{n-1} ≤ e`); C.2 (the roots of `ψ''`, the condition `δ = 1-c²`, the elementary bound, in fact `≥ -(3/2)c²`; `m! ≤ e√m(m/e)^m` from `Stirling.stirlingSeq'_antitone` and `stirlingSeq_one`); C.4; C.6; C.7.

## Findings: definitions
7. **`interpConst`, minor.** It is `0` when `X` is not interpolating (`sInf ∅`). Fix the docstring: "… for all the levels `k ≥ 1`; it is `0` if `X` is not interpolating".
8. **`InterpolatesAt`, minor (docstring).** If `m_a > k + 1`, the condition for `k < j < m_a` reads `0 = v a j`, so interpolation fails. This is the right reading of the paper (`e_{k,j}` exists only for `j ≤ k`), but it should be said there, as it is in `remark1_interpolation`.

## Findings: NOTEBOOK
9. **Item 20, major (wrong erratum).** "In the proof the product starts at `j = 0`" is not an error of the paper. The PDF (p. 25) has `A = k/(k-m+1) ⋯ k/k = ∏_{j=1}^{m-1} k/(k-j)`, which is correct: the factor `j = 0` is `1`. Fix: keep only "true for all `m ≤ k`; `k₀`, `m₀` are not needed". Do not change the product in the fixed TeX.
10. **Item 8, minor (add the reasons).** (i) The printed interval `(m-√m, m)` gives a false statement for small `a`: at `s ≈ m-√m` the logarithm of the quotient tends to `-(a+a²/2)`, less than `-3a²` for `0 < a < 2/5` (numerically, `a = 0.1`, `m = 160`, `k = 16000`: `-0.11 < -0.03`). For `a > 1` it is shorter than what Lemma 9(a) uses. (ii) Without `m ≤ m_k` it is false: `a = 1`, `k = 101`, `s → m = 100` gives `(0.9)^{100}·11 ≈ 3·10⁻⁴ < e^{-3}`.
11. **Item 2, minor (add).** The same remark says "a uniqueness set must have at least `k` points": it is `k + 1`.
12. **Item 3, minor (add).** With the quotient definition of Remark 1, "`∑ m_λ ≤ k+1` is necessary" fails when `Λ_k` is one point with `m_λ > k+1`: `N_{λ,m_λ} = {0}` and `p_k = p_λ` works.
13. **Missing misprints, minor.** p. 6, definition of sampling: "`p ∈ 𝒫_k²`" should be `𝒫_k`. p. 12: "Given `a, b > 1`" should be `a, b > 0` (`j = 0` gives `a = 1`). Proofs of Lemmas 11 and 12 (pp. 14, 15): after the reduction to `λ = 0` the discs are still written `D(λ, …)`. p. 32: the sum over `m-√m < j < m` can have fewer than `√m` terms (`m = 4`: one); it must start at `⌊m-√m⌋`, as in the Claim.
14. Item 12, first half, is not an error (the larger sum is also a correct bound); it can stay as a remark. Items 1, 4-7, 21-27 agree with the PDF. For 24, the misprint is `√m` for `m` in the denominator of the middle expression, and from it the final one.
