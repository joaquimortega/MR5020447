# Blueprint of MR5020447
Paper: C. A. Cruz, X. Massaneda, J. Ortega-Cerdà, *Multiple sampling and interpolation in a space of polynomials*, JFAA 32 (2026), 20. The PDF is authoritative. Statements: the Lean files of `MultSampling/`. Each document gives the proofs, and in "Implementation notes" what is different in the Lean proofs.

| Doc | Lean files | Paper | Needs |
|---|---|---|---|
| A | `Space` | Sect. 1.2, 1.3, (3)-(5), (9), Lemma 10 | - |
| B | `Beta` | Sect. 3.1, (12), Lemma 8 | A |
| C | `Appendix` | Lemmas 14-17, 9 | B |
| D | `Local` | Lemmas 11, 12 | A-C |
| E | `Sampling` | Sect. 4: Prop. 13, Theorems 4, 6 | A-D |
| F | `Necessity` | Theorem 3(a) | A, B, D |
| G | `Laplacian` | Sect. 2: Lemma 7, (10); computation before (15) | A |
| H | `Dbar/Weight`, `Dbar/Glue`, `Dbar/Sufficiency`, `EntireGrowth` (copied; its theorem is in the namespace `SamplingPolynomials`) | Theorem 3(b) | A, B, E, G |
| I | `Covering`, `Incompatibility` | Corollary 5, Final Remark | A, D, E, F |
| J | `Levels` | Remarks 1 and 2, `M_X`, Theorems 3(b) and 6 for all `k ≥ 1` | A, E, F, H |
| K | `Intro` | (1), the norm on `𝕊²`, `ν = Π_* Θ` | A |

Conventions. `𝒫_k` = polynomials `p : ℂ[X]` with `p.natDegree ≤ k`. `ν = chordalMeasure`, `d = chordalDist` (`d ≤ 1`). `‖p‖ = polyNorm k p`. `u_p = density k p`. `m = m_a = X.mult k a`.
**Levels.** The definitions of the paper ask for constants for all `k ≥ 1`, but the hypotheses of Theorems 3(b) and 6 are asymptotic, so they say nothing on small `k` and the theorems are false as printed. We prove them in the form "for `k ≥ k₀`" (`IsEventually…`), and in `Levels` for all `k ≥ 1` under the necessary condition on `∑ m_a`. The necessary conditions (Theorems 3(a), 4, Corollary 5) are proved from the weaker hypothesis "for `k ≥ k₀`".
**Uniformity.** The paper fixes `m_k` with `m_k/k → 0` and works with `k ≥ k₀`, `m₀ ≤ m ≤ m_k`. We use `m₀ ≤ m ≤ δ k`; so constants do not depend on the array (this is what "`c = c(M_X)`", "`c = c(S_X)`" need). Small `m` (`1 ≤ m < m₀`), which the paper forgets in Prop. 13 and Theorem 4(b), are treated apart.
No hypothesis is taken from the literature. Not formalized: Section 1.1 (survey), and the comments of p. 9 on the Fock space as a limit, which have no statement.
