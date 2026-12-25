# Quality pass

After the proofs were complete, two readers who had not written them went through the files with the criteria of Tau Ceti (`AGENTS.md` of that repository): duplicates of the libraries, duplicates in the project, imports and hypotheses that are not needed, long proofs, names and docstrings. No main statement became weaker.

## First half
`Space`, `Beta`, `Appendix`, `Local`, `Sampling`, `Necessity`, and the documents A to F.

### A1. Library duplicates: changed
* `measurableSet_chordalBall` (AnalysisToolkit) instead of a private copy in `Beta`.
* `Real.one_add_inv_pow_le_exp` (Mathlib) for `(1 + 1/n)^n ≤ e` in Lemma 14.
* The null set of the pole of `φ_a` was proved again in `Beta`; it now comes from `ae_ne_pole_chordalRotation` (AnalysisToolkit), through `Space`.

Left:
* `incBeta_eq_sum` is close to `sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta` of `TauCeti.Probability.Distributions.Binomial.Tail`, but that module is not compiled in the store.

### A2. Project duplicates: changed
* `Space` now has, each proved once and public: `polyNorm_sq_eq_integral` (was private in `Sampling` and repeated inline in `Space` and `Beta`), `density_basisPoly` (`Beta`, `Sampling`), `integrable_pow_mul_conj_pow_div` (`Space`, `Beta`), `measurePreserving_mobius_zero` and `ae_one_add_conj_mul_ne_zero` (`Space`, `Beta`). Inside `Space`, the pole condition (`pole_ne_zero_iff`) and the two facts on `(k choose j)^{1/2}` are one private lemma each.
* `Beta`: `integral_pow_mul_one_sub_pow_pos` is public (it was proved in `Beta` and in `Appendix`, and did not use the theorem next to it); the value `1/((k+1)(k choose j))` of the beta integral is one lemma (two copies); `localNormSq_mono_of_subset` is public (`Beta`, `Necessity`).
* `Appendix`: one lemma for `exp E ≤ (1-t)^p (1+u)^q` (three copies), one for `exp(-2nt) ≤ (1-t)^n` (two), one for the change of variables `u = s - a√s` (Lemma 9(a) and 9(b)).
* `Sampling`: `openDisc_eq_chordalBall` is public, for the other half.
* `density_nonneg` and `polyNorm_nonneg` were already public in `Space`, with no other copy; two inline proofs now use them.
* The integral of a function of the chordal distance over a disc (`setIntegral_chordalBall_comp`) is only in `Beta` and stays private.

`Incompatibility`, `Dbar/Sufficiency` and `Intro` (second half) already use `openDisc_eq_chordalBall` and `polyNorm_sq_eq_integral` instead of their own copies.

### A3. Imports, helpers, hypotheses: changed
* No private helper of these files is unused.
* Hypotheses removed from private lemmas: `√m ≤ m - i` in `term_lower`, `1 ≤ n` in `lemma9_a_aux`.
* Tried: `Beta` needs its Tau Ceti import. `Necessity` now imports `Local` instead of `Sampling`.

* Public statements: `natDegree_reprKernel_le` and `translate_add`, used nowhere, were removed; the hypothesis `1 ≤ m` was removed from `exists_le_incBeta` and `lemma11_zero`.

Weaker hypotheses were not searched for systematically.

### A4. Proofs: changed
Seven declarations had more than 60 lines: `lemma9_a_aux` (97), `lemma9_a` (61), `lemma9_b` (79), `exists_le_incBeta` (70), `term_lower` (95), `lemma17_at` (64), `theorem3_a` (67). None has now; the longest is `lemma16_b` (58). The arguments are those of the documents.
* Lemma 9: the integrals are in the variable `s = kt` with the private function `betaKernel k j s = s^j (1 - s/k)^{k-j}`; the two estimates after the change of variables are lemmas for a continuous function.
* `exists_le_incBeta`: the small `m` are the lemma `le_incBeta_of_two_mul_le`.
* Lemma 17: the bound of one term uses `lemma15_peak` (Lemma 14 and Stirling's formula), which was proved again there; small and large `m` are two lemmas.
* Theorem 3(a): the choice of `p` and the estimate from vanishing coordinates are two lemmas; the auxiliary constant `|M| + 1` for the norm of `p` is now `|M|`.
* `setIntegral_contractedUnion_le` was a conjunction with the measurability of the union; now two lemmas.

### A5. Names and docstrings: changed
Docstrings for the private declarations that had none; wrong or vague ones corrected (`natDegree_reprKernel_le` had the notation of another paper; `exists_coords`, `lemma12`, `lemma14_remark`, the coordinates of `T_z 1`). Section headers in `Beta`, `Appendix`, `Sampling`. The numbers (3), (5), (7), (9) and those of the lemmas and theorems were compared with the published PDF.

Left: public names `exists_coords`, `HasSmallMult.exists_forall_le`, `measurePreserving_mobius` (it is about `e^{iθ} φ_a`) could be better.

### A6. Blueprint: changed
Implementation notes of A (they were missing), B, C, D and F describe the final proofs. References to scratch files were removed. `check_names.py` on A to F lists only mathematical notation.

## Second half
`Laplacian`, `Dbar/Weight`, `Dbar/Glue`, `Dbar/Sufficiency`, `Covering`, `Incompatibility`, `Levels`, `Intro`, and the documents G to K. `EntireGrowth` is a copied file: it is used by `exists_polynomial_of_lintegral_lt_top` (`Dbar/Sufficiency`), and was not edited.

### B1. Library duplicates: changed
* `Intro`: the moments `∫ zᵃ z̄ᵇ e^{-|z|²} dm` of the plane come from `TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow` instead of an argument with rotations; the radial integral from `TauCeti.integral_volumeIoiPow`; the polar coordinates of a point from `TauCeti.homeomorphUnitSphereProd_snd_smul_fst`.
* `Levels`: `Polynomial.finrank_degreeLT`, `Polynomial.mem_degreeLT_succ_iff_natDegree_le` and `degreeLTEquiv_apply` (Tau Ceti) instead of private copies.
* `Dbar/Sufficiency`: `(X - a)^m ∣ p` from the order of vanishing, by `Polynomial.analyticOrderAt_eval` (Tau Ceti), instead of an induction.
* `Dbar/Weight`, `Dbar/Glue`: `ddbar` and `dbar` of a finite sum from `TauCeti.laplacian_fun_sum` and `TauCeti.conjWirtingerDeriv_fun_sum`; `fderiv_cplx` (AnalysisToolkit) in the chain rule for `∂̄`.

Left:
* `dvd_iff_forall_iterate_derivative` (`Levels`) is close to `X_sub_C_pow_dvd_iff_forall_eval_iterate_derivative_eq_zero` of `TauCeti.Algebra.Polynomial.HasseDeriv`, but that module is not compiled in the store. The same for `sum_rootMultiplicity_le_natDegree` (`TauCeti.Algebra.Polynomial.Roots`).

### B2. Project duplicates: changed
* `Dbar/Glue`: (14) and (15) are two cases of one lemma, `norm_sum_eval_mul_sq_le`.
* `Dbar/Sufficiency`: the two lemmas that change `ν` into `dm` are one, `lintegral_div_sq_eq`; `polyNorm_sq_eq_integral` (`Space`) instead of an inline proof, also in `Intro`.
* `Covering`: `d(φ_a(z), 0) = d(z, a)` (three copies) is `chordalDist_mobius_zero`; the formulas for `d(z, 0)` and `√(1 - d(z,0)²)` are one lemma each; the decomposition `z = |z| e^{i arg z}` replaces the case distinctions `z = 0` in `exists_neg_half_le_re`.
* `Incompatibility`: `openDisc_eq_chordalBall` (`Sampling`) instead of a private copy and an inline proof.
* `Levels`: one instance for the finite dimension of `degreeLT` (three copies), one lemma for the degree of `∏ (X - a)^{m_a}` (two copies).
* New public lemmas of `Laplacian`: `chordalDist_sq_pos`, `contDiff_log_one_add_norm_sq` (it was private).

Between the two halves, now in `Space` and public: `mobius_zero`, `mobius_self`, `continuous_chordalDist_left`, `polyNorm_C_mul`, `polyNorm_sum_le`, and `sum_le_natDegree_of_dvd` (the bound `∑ m_a ≤ deg p` for a polynomial with zeros of order `m_a`, proved before in `Levels` and `Incompatibility`).

### B3. Imports, helpers, hypotheses: changed
* Each import was removed in turn and the file elaborated: all the present ones are needed. `Intro` does not import Mathlib files directly any more.
* No private helper is unused.
* Hypotheses removed from private lemmas: `a ≠ b` and `0 < t` (now `0 ≤ t`) in `chordalBall_subset_of_circle`; `1 ≤ k` in `exists_global_polynomial`, whose long hypothesis on the function `F` is replaced by `F` and its properties. Weaker hypotheses were not searched for systematically.

### B4. Proofs: changed
Eleven declarations had more than 60 lines; none has now (the longest is `interpolatesAt_interpConst`, 58). The arguments are those of the documents.
* `exists_profile` (88), `exists_weight` (96): the regularity of `h`, the two bounds at the pole and the bound of the sum of the masses are lemmas.
* `exists_cutoff` (63), `exists_glue` (98): the chain rule `dbar_cplx_comp` and `norm_sum_eval_mul_sq_le`.
* `exists_entire_extension` (65), `exists_global_polynomial` (86): the factorization `q_a - f = (z - a)^{m_a} g` near `a` and the weight for the discs of an array are lemmas.
* `exists_unit_le_re` (68), `exists_triple_or_circle_subset` (75), `chordalBall_subset_of_circle` (86): unit vectors; the parametrization of the circle; the limit at the pole and the opposite point.
* `finalRemark` (66): the case where the discs do not cover is a lemma.
* `integral_monomialC2_toSphere` (65): the Gaussian integral as a product and in polar coordinates are two lemmas.

`EntireGrowth.coeff_eq_zero_of_integrableOn` (83, copied file) was left.

### B5. Names and docstrings: changed
Every declaration of these files has a docstring; the module docstrings have a list of main results (`Dbar/*`, `Laplacian`, `Covering`, `Incompatibility`, `Levels`, `Intro`) and the files have section headers. Corrected: the docstrings of `ddbar_comp_div_one_add_norm_sq` and `measureReal_iUnion_chordalBall_le`. The places of (1), (7), (10), (14), (15) and of the results cited were found in the text of the published PDF. No public name was changed.

### B6. Blueprint: changed
* The implementation notes of G to K describe the final proofs; those of H and I are one list per file. References to scratch files and to agents were removed.
* `I_covering`, item 2: the text of `exists_triple` now gives the argument of the Lean proof. The former text used `ρ|a| < 1`, which is not known for the centre `a` of the induction step; the pole of `φ_a` can be on the circle `|W| = ρ`, and the bound there is a limit. Item 3: the unit vector `u`, and the case `|A| < 4ρ`, as in the proof.
* `J_levels`, item 5: the example with `m = k + 1` has its argument in the text instead of a reference to a scratch file.
* `check_names.py` on G to K and on these files lists only mathematical notation.

## Candidates for the library
(p) marks private lemmas. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was checked by name and keyword only.

| Name | File | Statement |
|---|---|---|
| `setIntegral_chordalBall_comp` (p) | `Beta` | `∫_{D(w,R)} φ(d(z,w)²) dν = ∫₀^{R²} φ` for `φ ≥ 0` continuous, `0 ≤ R ≤ 1` (the library has the integral over the plane) |
| `setIntegral_monomial_eq_zero` (p) | `Beta` | `∫_{D(0,R)} zⁱ z̄ᵐ / (1+\|z\|²)^k dν = 0` for `i ≠ m` (the library has the plane) |
| `integrable_pow_mul_conj_pow_div` | `Space` | `zⁿ z̄ᵐ / (1+\|z\|²)^k` is integrable for `ν`, `n, m ≤ k` |
| `one_add_norm_mobius_sq`, `chordalDist_sq_eq_mobius`, `mobius_mobius`, `chordalDist_mobius`, `measurePreserving_mobius` | `Space` | the involution `φ_a(z) = (a-z)/(1+āz)` of the sphere: formulas (5) and (9), invariance of `d` and `ν` |
| `translate_translate`, `polyInner_translate`, `density_translate_one` | `Space` | the unitary involutions `T_a` of `𝒫_k`, and `\|T_a 1\|²/(1+\|z\|²)^k = (1-d(z,a)²)^k` |
| `integral_pow_mul_one_sub_pow`, `integral_pow_mul_one_sub_pow_pos` | `Beta` | `∫₀¹ tʲ(1-t)ˡ = j! l!/(j+l+1)!` in `ℝ` (Tau Ceti has it in `ℂ`) |
| `derivative_sum_bernstein` (p) | `Beta` | the derivative of `∑_{l>j} B_{k+1,l}` is `(k+1) B_{k,j}` |
| `incBeta_eq_sum` | `Beta` | the incomplete beta function with integer parameters is a binomial tail (Tau Ceti: `Binomial.Tail`, for the real parameters) |
| `lemma14` | `Appendix` | `k^m (k-m)!/k! ≤ e^m (1-m/k)^{k-m}` for `m ≤ k` |
| `factorial_le_exp_sqrt` (p) | `Appendix` | `m! ≤ e √m (m/e)^m` for `m ≥ 1` |
| `lemma15_peak` (p) | `Appendix` | `m!(k-m)!/k! ≤ e √m (m/k)^m (1-m/k)^{k-m}` for `1 ≤ m ≤ k` |
| `exp_le_one_sub`, `exp_le_one_add`, `one_sub_le_exp` (p) | `Appendix` | `e^{-t-t²} ≤ 1-t` on `[0,1/2]`, `e^{t-t²/2} ≤ 1+t` for `t ≥ 0`, `1-t ≤ e^{-t-t²/2}` on `[0,1]` |
| `antitoneOn_binomSum` | `Appendix` | `(1+x)^{-k} ∑_{j<m} (k choose j) x^j` decreases on `[0,∞)` |
| `dbar_cplx_comp` (p) | `Dbar/Glue` | `∂̄(η ∘ u) = η'(u) ∂̄u` for `η : ℝ → ℝ`, `u : ℂ → ℝ` differentiable (AnalysisToolkit has it for `u = \|w\|²`) |
| `ddbar_finset_sum` (p) | `Dbar/Weight` | `∂∂̄` of a finite sum of `C²` functions |
| `continuous_chordalDist_left`, `chordalDist_sq_pos` | `Space`, `Laplacian` | `z ↦ d(z,a)` is continuous; `0 < d(z,a)²` for `z ≠ a` |
| `contDiff_chordalDist_sq`, `contDiffAt_chordalDist` | `Laplacian` | regularity of `d(·,a)²`, and of `d(·,a)` off `a` |
| `norm_dbar_chordalDist` | `Laplacian` | `\|∂̄_z d(z,a)\| = \|chordalCoh z a\| / (2(1+\|z\|²))` for `z ≠ a` |
| `ddbar_comp_mobius`, `ddbar_comp_chordalDist_sq` | `Laplacian` | invariance of the spherical Laplacian under `φ_a`; the Laplacian of `h(d(z,a)²)` |
| `lintegral_div_sq_eq` (p) | `Dbar/Sufficiency` | change between `ν` and `dm` for integrals in `ℝ≥0∞` |
| `exists_polynomial_of_lintegral_lt_top` | `Dbar/Sufficiency` | an entire function with finite `𝒫_k` norm is a polynomial of degree `≤ k` |
| `exists_eq_pow_mul_of_lintegral_lt_top` | `Dbar/Sufficiency` | `u` holomorphic near `a`, except at `a`, with `∫ \|u\|² \|z-a\|^{-2m} < ∞`, is `(z-a)^m g` with `g` holomorphic |
| `pow_dvd_of_eventually_eq` (p) | `Dbar/Sufficiency` | `(X-a)^m ∣ p` if `p(z) = (z-a)^m g(z)` near `a`, `g` analytic |
| `exists_neg_half_le_re` | `Covering` | among three complex numbers two form an angle of at most `2π/3` |
| `chordalDist_le_add_of_zero` (p) | `Covering` | `sin(α+β)` form of the triangle inequality of the chordal distance, through `0` |
| `exists_triple` | `Covering` | three discs of a finite covering of the sphere by discs of radius `≤ 1/8` have a common point |
| `measureReal_chordalBall` (p) | `Incompatibility` | `chordalMeasure.real (chordalBall c ρ) = ρ²` for `0 ≤ ρ ≤ 1` (AnalysisToolkit has it in `ℝ≥0∞`) |
| `natDegree_prod_X_sub_C_pow` (p) | `Levels` | the degree of `∏ (X - a)^{m_a}` is `∑ m_a` |
| `integral_monomialC2_toSphere` (p) | `Intro` | the moments `∫ x₀ᵃ x̄₀ᵇ x₁ᶜ x̄₁ᵈ dσ` of the unit sphere of `ℂ²`, for `a+c = b+d` |
| `map_stereoProj` | `Intro` | `ν` is the image of the normalized area of `𝕊²` by the stereographic projection (AnalysisToolkit has the inverse direction, `map_sphereOfComplex_eq_normSphereMeasure`) |
