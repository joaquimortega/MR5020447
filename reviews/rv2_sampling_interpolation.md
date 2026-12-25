# Review rv2: `Sampling`, `Necessity`, `Laplacian`, `Dbar/*`, and items 1, 6, 9-16 of `NOTEBOOK.md`

*The scripts in `scratch/` mentioned here are not in the repository. The review is about the scaffold, before the implementation; its corrections were applied.*

Checked against the PDF (pp. 7-23; pages 16 and 19-22 also as images). Scripts: `scratch/rv2/w.py` (weights, `∂̄d`, profile), `scratch/rv2/v.py` (Lemma 9(b), interpolation constants), `scratch/rv2/T.lean` (Hörmander and Weyl step, compiled without `sorry`; it also `#check`s the library names).

| Module | Verdict |
|---|---|
| `Sampling` + E | accept; statements true and faithful. Minor 5 (document) |
| `Necessity` + F | accept, no change |
| `Laplacian` + G | accept. Minor 6 (document) |
| `Dbar/Weight` + H1 | accept; repaired weight correct. Minor 1, 7 |
| `Dbar/Glue` + H2 | accept; statement true. Minor 2, 3 |
| `Dbar/Sufficiency` + H3 | accept; whole proof correct. Minor 4, 7, 8 |
| `NOTEBOOK` 1, 6, 9-12, 14, 16 | right (10 and 14 can say a little more: 11, 12) |
| `NOTEBOOK` 13, 15 | right except for one clause in each: minor 9, 10 |

**No blocker. No major.** All six files elaborate with the present statements.

## Decision on item 14 (own computation)
With `s = d(z,λ)²` one has `Δ̃h(s) = (s(1-s)h')'` (sympy; also finite differences in the plane).
- **Printed** `m[log s+1-s]χ`: at `s = m/k` it is `m[log(m/k)+1-m/k] < 0` for `m < k`, and `0` outside. So `v_k` is not continuous, against "`v_k ∈ 𝒞¹(ℂ∖Λ_k)`" (p. 22). Inside the disc the computation of the PDF is right (`Δ̃φ_k = k+2-2m+2ms`). The error is only at the boundary: the jump, upwards in the outward direction, gives a distributional Laplacian that is not `≥ 0`.
- **Correction** `m[log(ks/m)+1-ks/m]`: value and derivative are `0` at `s = m/k`, so it is `𝒞¹`. `Δ̃φ_k = 2-m+2ks`, negative near `λ` for `m > 2`. Numerically (`k = 100`, `m = 16`) it is `-13.8` near `λ`.
- **Same function, radius `(√m+c')/√k`**: near `λ`, `Δ̃φ_k → k+2-m-km/(√m+c')² ≈ 2c'k/√m-m`. So it needs `m^{3/2} ≲ k`, as item 14 says.
- **Repair** `m[log(s/ρ)+(1/ρ-1)log((1-s)/(1-ρ))]`, `ρ = (√m+c/2)²/k < 1`: `s(1-s)h' = m(1-s/ρ)`, value and derivative `0` at `ρ`, `h ≤ 0`, `Δ̃h = -m/ρ > -k`. Correct.

**Item 14 is right.** The Lean variant (continuous density `σ`, `𝒞²` weight) is also right, and it is needed, because the library theorem asks `ContDiffOn ℝ 2`.

## The repaired proof of Theorem 3(b), step by step
- `exists_profile`: `K = m(n+1)/(nr) ≤ k` is possible as `m/r < k`; `∫_0^rσ = m`; `N(t) ≥ m-kt`; pole bound with `C = r^{-m}e^{kr}`. Checked by hand and numerically for `(k,m,r) = (10,1,.11), (10,8,.9), (50,40,.81)`.
- `exists_weight`: true for `Λ = ∅` (also `k = 0`), on the circles `d² = r_a` (`σ(r) = 0`) and at the poles `d(z,a) = 1` (`r_a < 1`, the term is `0` near them).
- `r_a = (√m_a+c/2)²/k` satisfies the hypotheses of `exists_weight`; `hd` follows from the disjointness of the discs `√m+c`.
- `∂̄F(z) ≠ 0` gives `√k d(z,a) ≥ √m_a+2c/3 > √m_a+c/2` for all `a`, so there `e^{-ψ}/ddbar ψ = (1+|z|²)^{-k}/(k+2)`.
- **Hörmander on `Ω = ℂ∖Λ_k`**, every hypothesis of `exists_isWeakDbarSol_setLIntegral_le`: `Ω` open (`Λ_k` finite); `ψ` `𝒞²` on `Ω`; `Λ := ddbar ψ` continuous (`continuousOn_ddbar`) and `≥ 2/(1+|z|²)² > 0`; `Λ ≤ ddbar ψ` trivial; `∂̄F` continuous; right side `≤ πAkT/((k+1)(k+2)) < ∞`. The theorem is for an arbitrary open set, so no condition at the points of `Λ_k` is needed.
- Weyl: `(isWeakDbarSol_of_contDiffOn …).sub hU`, then `IsWeakDbarSol.exists_differentiableOn_ae_eq`. These two steps are proved in `scratch/rv2/T.lean` from the conclusions of `exists_weight`, the smoothness of `F` and the finiteness of the right side.
- Constants: `(k+1)∫|U|²(1+|z|²)^{-k}dν ≤ AkT/(k+2) ≤ AT`, `‖P‖² ≤ 2(1+A)T`. `A` depends only on `c`, so `M` does too.
- Removable singularity: `w = u/(z-a)^{m-1}` satisfies the hypotheses of the library theorem, whose conclusion gives `w(a) = 0`; so `w = (z-a)g`. Degree: `t = k+1`, `⌈k+1⌉₊ = k+1`, `degreeLT` gives `natDegree ≤ k`.

## Other checks
- Constants and quantifiers: `theorem3_a`, `c` from `M` only (`b` from `η`, `η` from `M`; `M < 0` harmless with `M' = |M|+1`). `theorem6`, `c` from `S` only. `exists_interpolatesAt`, `M` from `c` only.
- `theorem4_b`: `∑_a localNormSq ≤ S(1-c²/k)^{k+1} ≤ Se^{-c²}`, and `0` if `c² > k`. True with the open discs, also for `Λ_k = ∅` (sampling fails for `p = 1`).
- Open and closed discs: each Lean statement is at least as strong as the printed one (open discs in the hypothesis of 3(b), closed ones in the conclusion of 3(a), open ones in 4(b), closed ones in 6).
- `m_a > k`: excluded for `k` large by (7); in `sum_mult_div_le` the hypothesis `m_a ≤ k` is necessary; `exists_interpolatesAt` has `√m_a+c < √k`. The small levels in Prop. 13 (`⟸`) are covered by `overlap ≤ |Λ_k|`.
- `localNormSq_le_add` (used in E and F) for all `b² ≤ m < k`, `k ∈ {5,20,100,400}`: the ratios are below `e^{-b²/2}`.

## Findings (all minor)
1. **`exists_profile`, `exists_weight`: `hm` is not needed.** `0 ≤ m < kr` already gives `r > 0`, and for `m = 0` the construction gives `σ = 0`, `h = 0`. Fix: delete `(hm : 1 ≤ m)` and `(hm : ∀ a ∈ Λ, 1 ≤ m a)`; in H1.1 write "`r > 0` as `0 ≤ m < kr`".
2. **`exists_glue`: three hypotheses are not used.** `1 ≤ k`, `∀ a ∈ Λ, 1 ≤ m a` and `∀ a ∈ Λ, (q a).natDegree ≤ k`. The degree matters only for `∫ density = ‖q_a‖²`, in `exists_interpolatesAt`. Fix: delete them. The docstring speaks of `T = ∑‖q_a‖²`, which is not in the statement: delete that sentence.
3. **`exists_cutoff`: `1 ≤ m` is not needed.** As `t₁ > 0`, `√k d < √m+t₁` is a neighbourhood of `a` for every `m`. Fix: delete it, and in H2.3 replace "Near `a`: `√k d < √m` (`m ≥ 1`)" by "`√k d < √m+t₁`".
4. **`Dbar/Sufficiency` imports `Necessity` without need.** Only `HasSmallMult.exists_forall_le` is used, from `Sampling`; the README table agrees (H needs A, B, E, G). Fix: `public import MultSampling.Sampling`. Optional: `1 ≤ k` in `exists_interpolatesAt` is redundant (`Λ_k = ∅`, or `√k > c > 0`); `hm` in `exists_eq_pow_mul_of_lintegral_lt_top` is needed only by the proof (`m-1`), the statement is true for `m = 0`.
5. **E, items 2, 4: say "`δ ≤ 1/2`".** `lemma17` and `lemma11_zero` give some `δ > 0`, not known to be `< 1`. With `m = k` the bound `(m/k)/(1-m/k)` is `1/0 = 0` in Lean. Fix: add "replace `δ` by `min δ (1/2)`, so `m < k`" before `x < (m/k)/(1-m/k)`.
6. **G4**: "it is not in the disc if `R < 1`" is true also for `R = 1`, since `chordalBall` is open and `d = 1` at the pole. So (10) holds at every point of the disc and no a.e. argument is needed. Fix: say so.
7. **H1.2 and H3.7, the choice of `ε`.** `h_b(0)` is a junk value about which `exists_profile` says nothing (`h ≤ 0` is only on `(0,1)`), so "the other terms have `e^{-h} ≥ 1`" fails if the ball contains another `b ∈ Λ`. Fix in H1.2: "`ε` so small that `d(z,b)² > r_b` for `b ≠ a` in the ball (`hd` at `z = a`), so `h_b = 0` there". Fix in H3.7: the ball must be inside `√k d(z,a) < √m_a+2c/3`, inside the ball of `exists_weight`, and contain no other point of `Λ_k`.
8. **README**: `EntireGrowth` (copied file, H3.5) is not in the table. Fix: add it to row H, and note that its theorem is in the namespace `SamplingPolynomials`.
9. **NOTEBOOK 13**: "the factor `k+1` is missing in the first display" is not an error: both sides of that display omit it, and `k+1` enters with `I_k`. Fix: replace the clause by "`I_k = ε(c)M_X²` should be `≤`". The rest of item 13 is right.
10. **NOTEBOOK 15**: `1+λz` occurs twice on p. 21 (last line of `∂̄d`, and (15)), not three times. The formula with the bar is confirmed numerically. Fix: "twice".
11. **NOTEBOOK 14, addition**: say that the computation inside the disc is right for the printed function and that the error is the jump at the boundary. Otherwise a reader who checks only `Δ̃φ_k ≥ k+2-2m` will not see the problem.
12. **NOTEBOOK, not listed**: (m) p. 21, Hörmander's estimate has a factor `1/π` that pp. 22-23 do not use: there `Δφ_k = (k+2)/(1+|z|²)²`, which is `∂²φ/∂z∂z̄` without `1/π`, and the estimate for it is `∫|u|²e^{-φ} ≤ ∫|∂̄F|²e^{-φ}/Δφ`. The final bound is not affected. (m) p. 17, proof of Theorem 4(b): Lemma 11 needs `k_n ≥ k₀`, so `k(c)` must be taken arbitrarily large, which the negation of the statement allows; the PDF does not say it.

## Items confirmed without change
1 (both counterexamples and both true versions), 6, 9 (`(1-m/k)^k ≥ e^{-2m₀}` for `m/k ≤ 1/2`), 10 (`(k+1)(1-c²/k)^k ~ (k+1)e^{-c²}`; the exact integral repairs it), 11 (hypothesis (i) of Lemma 12 is not relative to the norm in `D_λ`; the version without normalization is enough), 12, 16.
