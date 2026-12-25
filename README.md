# Formalization of Cruz, Massaneda and Ortega-Cerdà, *Multiple sampling and interpolation in a space of polynomials* (2026)

A Lean 4 / Mathlib formalization of

> C. A. Cruz, X. Massaneda, J. Ortega-Cerdà, *Multiple sampling and interpolation in a space of polynomials*, J. Fourier Anal. Appl. **32** (2026), Paper No. 20, 34 pp. [doi:10.1007/s00041-025-10228-w](https://doi.org/10.1007/s00041-025-10228-w). MR5020447.

The formalization was directed by one of the authors. The published PDF is the source; page and equation numbers are those of the PDF.

`𝒫_k` is the space of polynomials of degree at most `k` with the norm of `L²` of the sphere. An array gives, for each `k`, a finite set of points with multiplicities. The paper gives necessary conditions and sufficient conditions, in terms of discs of radius about `√(m/k)`, for the array to be sampling or interpolating with constants that do not depend on `k`. If the multiplicities tend to infinity (and are small compared to `k`), no array has both properties.

## What is proved

All the numbered results of the paper, without `sorry`, without literature hypotheses and with the three standard axioms of Lean. The estimates for the `∂̄` equation come from the library AnalysisToolkit, where they are proved.

| Paper | Lean | File |
|---|---|---|
| (1), the norm on the sphere of `ℂ²` | `integral_norm_homogenize_sq` | `Intro.lean` |
| The norm and the measure `ν` on `𝕊²` | `map_stereoProj`, `polyNorm_sq_eq_integral_sphere` | `Intro.lean` |
| Basis, kernel, isometries `T_λ`, (3)-(5), (9), Lemma 10 | `polyInner_basisPoly`, `polyInner_reprKernel`, `polyNorm_translate`, `lemma10`, ... | `Space.lean` |
| Remarks 1 and 2 | `remark1_sampling`, `remark1_interpolation`, `SamplesAt.lt_sum_mult`, `InterpolatesAt.sum_mult_le` | `Levels.lean` |
| Lemma 7 | `lemma7` | `Laplacian.lean` |
| Lemma 8 | `lemma8` | `Beta.lean` |
| Lemmas 9, 14-17 (incomplete beta functions) | `lemma9_a`, `lemma9_b`, `lemma14`, `lemma14_remark`, `lemma15`, `lemma16_a`, `lemma16_b`, `lemma17` | `Appendix.lean` |
| Lemmas 11, 12 | `lemma11`, `lemma11_zero`, `lemma12`, `localNormSq_le_add` | `Local.lean` |
| Proposition 13 | `proposition13` | `Sampling.lean` |
| Theorem 3(a) (necessary, interpolation) | `theorem3_a`, `theorem3_a_interpConst` | `Necessity.lean`, `Levels.lean` |
| Theorem 3(b) (sufficient, interpolation) | `theorem3_b`, `theorem3_b_all` | `Dbar/Sufficiency.lean`, `Levels.lean` |
| Theorem 4 (necessary, sampling) | `theorem4_a`, `theorem4_b` | `Sampling.lean` |
| Theorem 6 (sufficient, sampling) | `theorem6`, `theorem6_all` | `Sampling.lean`, `Levels.lean` |
| Corollary 5 | `corollary5` | `Incompatibility.lean` |
| Final Remark (zero arrays) | `finalRemark`, `not_isZeroArray` | `Incompatibility.lean` |

Not formalized: the survey in Section 1.1, and the comments of p. 9 on the Fock space as a limit.

## Statements

- The definitions are in [`MultSampling/Defs.lean`](MultSampling/Defs.lean).
- The sphere is the plane with the probability measure `chordalMeasure` (`ν` in the paper) and the distance `chordalDist` (`d` in the paper, with maximum 1).
- **Levels.** The paper asks for constants that serve for all `k ≥ 1`, but the hypotheses of Theorems 3(b) and 6 are only on large `k`. They are proved for `k ≥ k₀` (`IsEventuallyInterpolating`, `IsEventuallySampling`), and for all `k ≥ 1` if `∑ m_λ ≤ k + 1` (respectively `≥ k + 1`) at each level, which is necessary. The necessary conditions are proved from the property for `k ≥ k₀` only.
- The constants depend only on what the paper says: `c = c(M_X)` in Theorem 3(a), `c = c(S_X)` in Theorem 6. Theorem 3(a) does not need condition (7).
- The errors found in the paper are in [`NOTEBOOK.md`](NOTEBOOK.md). The main one is the weight in the proof of Theorem 3(b), which is not subharmonic as printed; the theorem is true, with another weight. The proofs of Theorems 4(b), 6 and Corollary 5 also need small repairs.

## Repository

| Path | Content |
|---|---|
| `MultSampling/` | the formalization |
| `MultSamplingChallenge.lean`, `MultSamplingSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, departures and simplifications |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 80 main theorems. `MultSamplingChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `MultSampling/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the declarations of `MultSampling/` are `propext`, `Classical.choice` and `Quot.sound`.
- `MultSampling/` has 16 files and about 6000 lines. `EntireGrowth.lean` and part of `Space.lean` are copied from two other formalizations of the same author, as said in the files.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.4.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build MultSampling
```
