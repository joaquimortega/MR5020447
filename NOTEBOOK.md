# Notebook: Cruz, Massaneda, Ortega-Cerdà, *Multiple sampling and interpolation in a space of polynomials* (JFAA 32 (2026), 20)
Pages and numbers are those of the published PDF. (E) error in a statement or proof, (G) gap, (m) misprint or small imprecision, (S) simplification or change in the formalization.

## 1. Errors, gaps, clarifications
### Statements
1. (E) **Theorem 3(b) and Theorem 6, small levels** (pp. 8, 9). The definitions of `L²`-sampling and `L²`-interpolating arrays ask for a constant for all `k ≥ 1`, but the hypotheses are only on `k ≥ k₀` or on `k → ∞`. For example `Λ_1` can have three points (no interpolation at level 1) or be empty (no sampling), and nothing in the hypotheses sees it. True versions: the conclusion holds for `k ≥ k₀`; or for all `k ≥ 1` if also `∑_{λ∈Λ_k}m_λ ≤ k+1` (interpolation), `≥ k+1` (sampling) for all `k ≥ 1`. These conditions are necessary (Remark 2). Both versions are proved.
2. (E) **Remark 2** (p. 7). In an interpolating array `∑m_λ ≤ k+1`, not `≤ k` (Remark 1 has it right). Example: `k = 1`, `Λ_1 = {1,-1}`, where `(1±z)/√2` is an orthonormal basis; or `Λ_k = {0}`, `m = k+1`, at every level. The last array is interpolating and sampling, so Corollary 5 needs (7), and the restriction (7) cannot be removed in the question after it (p. 9). Also, a uniqueness set must have at least `k+1` points, not `k`.
3. (m) **Remark 1(b)** (p. 7): clearer with `‖p_λ‖_{𝒫_k/N_{λ,m_λ}}` instead of `‖p_k‖` (they are equal by (a)); `λ ∈ Λ_k`; `dim 𝒫_k`. The equivalence for interpolation needs `m_λ ≤ k+1`, since `e_{k,j}` is defined for `j ≤ k`: with the quotient norms, one point with `m_λ > k+1` is interpolating.
4. (m) p. 4: discs `D(z,r)` with `0 < r ≤ 1`, not `r > 1`. The discs are open on p. 4 and closed on p. 8; it does not matter, because the constant `c` can be changed.
5. (m) Lemma 7 (p. 11): `R ≤ 1`.
6. (m) (10) and the lines before (p. 10): `Δψ` is a measure and also a function. `Δ̃ log(1+|φ_λ|²) = 1` as a function, off the pole.
7. (m) p. 12: `e_{k,j} = C(k,j)^{1/2}z^j`.
8. (E) **Lemma 16(a)** (p. 26): the interval must be `(m-a√m, m)`, as in the proof and in the application, and it needs `m ≤ m_k` with `m_k/k → 0`. The printed interval gives a false statement for `0 < a < 2/5` (at `s ≈ m-√m` the logarithm of the quotient tends to `-(a+a²/2) < -3a²`), and it is too short for the application if `a > 1`. Without `m ≤ m_k`: `a = 1`, `k = 101`, `s → m = 100` gives `11·(0.9)^{100} < e^{-3}`.

### Section 4
9. (G) **Proposition 13** (p. 16): the proof is for `m_λ ≥ m₀` only (Lemmas 11 and 17). The multiplicities below `m₀` must be treated: `F_{k,m}(ρ) ≥ (1-m/k)^k ≥ e^{-2m₀}`, and similarly for Lemma 11 with `a = 0`. The same in Theorem 4(b).
10. (E) **Theorem 4(b)** (p. 17): the factor `k+1` of Lemma 11 is lost. With it, the last bound is `(k_n+1)(1-c_n²/k_n)^{k_n}`, which need not tend to `0` (`c_n² < log k_n`). Repair: the exact value `(k+1)∫_{d(w,ζ)≥c/√k}(1-d²)^kdν = (1-c²/k)^{k+1} ≤ e^{-c²}`.
11. (E) **Theorem 6** (p. 18): the estimate in each disc, `∫_{D(λ,(√m-a)/√k)} ≤ 2ε∫_{D_λ}`, does not follow from Lemma 12, because `∑_j|⟨p,T_λe_j⟩|² ≤ ε` is not relative to the norm in `D_λ`. Repair: Lemma 12 without normalization, `∫_{D(λ,(√m-a)/√k)} ≤ ∑_{j<m}|⟨p,T_λe_j⟩|²+ε∫_{D_λ}`, and sum in `λ`. Also `k(ε) → ∞` is used and not said; it is false for the definition with all `k ≥ 1` (item 1). In the proof of Theorem 4(b) the PDF does not say either that `k_n → ∞`, which Lemma 11 needs; there it can be assumed.
12. (m) Lemma 12 (p. 15): last display, `m₀` is `m(a)`.

### Section 5
13. (m) Theorem 3(a) (p. 19): factors `2` in `|x|² ≤ 2|x-y|²+2|y|²`; the norm of `T_{w_k}1-p` is at most `1+M_X`, so the bound is `ε(c)(1+M_X)²`; and `I_k ≤ …`, not `=`.
14. (E) **Theorem 3(b), the weight** (p. 22). `v_k = m[log d²+1-d²]` is not `0` at the boundary `d² = m/k` of the disc: `v_k` is not continuous, against "`v_k ∈ 𝒞¹`". The function that is meant is `m[log(kd²/m)+1-kd²/m]`. But then `Δ̃φ_k = (k+2)-m-k(1-2d²) = 2-m+2kd²`, negative near `λ` for `m > 2` (inside the disc the computation of the PDF is right for the printed function; the error is the jump at the boundary): **the weight is not subharmonic**. With a disc of radius `(√m+c')/√k` the same function works only if `m^{3/2} ≲ k`. Repair: spread the mass uniformly for the invariant measure, `v = m[log(d²/r²)+(1/r²-1)log((1-d²)/(1-r²))]` for `d < r`, `r² = (√m+c/2)²/k`; it is `≤ 0`, `𝒞¹`, and `Δ̃φ_k = k+2-m/r² ≥ 2`. The transition of the cut-off must then be in `√m+c/2 < √kd < √m+c`.
15. (m) p. 21: `|∂̄F_k|² ≲ k|q_λ|²|∂̄d|²` (square), `1+λ̄z` for `1+λz` (twice). Hörmander's estimate has a factor `1/π` that is not used later; it depends on the normalization of `Δφ`.
16. (m) p. 20: `⟨p_λ,e_{k,j}⟩`.
17. (E) **Corollary 5, (16)** (p. 24). That the discs `D(λ,(√m-C₁)/√k)`, `D(λ',(√m'-C₁)/√k)` are disjoint does not give `√kd(λ,λ') ≥ √m+√m'-2C₁`: chordal distances are not additive. For tangent caps `r+r'-d(λ,λ') ~ r³`, and `√k(m/k)^{3/2} = m^{3/2}/k` is not bounded for some interpolating arrays (two points, `m ≈ k^{3/4}`, dilated discs tangent). Shortest repair (the one in `fixed/`): `r√(1-r'²)+r'√(1-r²) ≥ r+r'-rr'(r+r')`, so `√m+√m'-√kd(λ,λ') ≤ 2C₁+ε_k min(√m,√m')`, `ε_k = 2max m/k → 0`, and the rest of the proof does not change. Repair of the formalization, which serves also for the Final Remark: do not compare distances of centres; from a point common to three discs of the covering, whose directions to two centres form an angle `≤ 2π/3`, move a distance `τ/√k` along the bisector; the distances to both centres decrease by a fixed part of `τ/√k`, and the new point is in both contracted discs.
18. (G) **Corollary 5** (p. 24): that a covering by small discs has three with a common point is true, but it needs a proof: remove discs contained in others, and use that a circle is connected (`exists_triple`, `blueprint/I_covering.md`).
19. (m) Corollary 5: "`≥ c min(√m,√m')+C₂`" should be "`≥ c min(√m,√m')`".

### Appendix
20. (m) Lemma 14: true for all `m ≤ k`. `k₀` and `m₀` are not needed.
21. (m) p. 25: `ψ_{m,k}` is **concave**, not convex, in the interval, whose right end is `m/k + …`; the same in the proof of Lemma 15.
22. (m) Lemma 15 (p. 26): the trapezoid has width `c√m/k`; a factor `c` is missing.
23. (m) Lemma 16(a) (p. 27): with the bounds `m/s ≤ 2`, `a/(1-m/k) ≤ 2a` the sum is more than `3a²`; with `m/s → 1`, `m/k → 0` it is `2a²+o(1)`. "`(m-a√m,m)`" and "for some `c > 0`".
24. (m) Lemma 16(b) (p. 28): `G_{m,k}(m) = a√m[(k-j)/(k-m)-j/m] = -ak(j-m)/(√m(k-m))`.
25. (m) Lemma 9(a) (p. 29): Lemma 16(a) is used with `m-1` for `m`, but the integral goes to `m`. Repair: the interval `[n-a√n,n]`, `n = m-1`.
26. (m) Lemma 9(b) (p. 30): the integral at the right is up to `m/k`.
27. (m) Lemma 17 (p. 32): `√(2π(m-√m))`; the sum must start at `j = ⌊m-√m⌋`, as in the Claim, to have `√m` terms (`m = 4`).
28. (G) **Final Remark** (p. 33): "the result is clear in case there are no three such discs intersecting" is not clear: three discs can almost meet, with a gap much smaller than `1/k`, and then two of them have an intersection of size `≳ 1/k`. A proof for both cases together: `blueprint/I_covering.md`, item 6. The constant is absolute.

### Other misprints
29. (m) p. 6: `p ∈ 𝒫_k`, not `𝒫_k²`. p. 11: `[-1/(1+t)]`. p. 12: `a, b > 0`. pp. 14, 15: after the reduction to `λ = 0` the discs are `D(0,…)`, with radius `(√m-a)/√k` also in the norm. p. 18: `e_{k,j}`. p. 23: a parenthesis in `log(d²(z,λ))`. Spelling: Wehrl, Glauber, infinity, conclude.

## 2. Changes and simplifications in the formalization
1. (S) `m ≤ δk` instead of sequences `m_k`; constants that depend only on what the paper says.
2. (S) Theorems 3(a), 4 and Corollary 5 from the hypothesis for `k` large only. Theorem 3(a) does not need (7): Lemma 12 without normalization holds for all `m` and `k`.
3. (S) Theorem 6 is direct, not by contradiction.
4. (S) Weight of Theorem 3(b): a continuous density instead of the uniform one of item 14, so that the weight is `𝒞²` and Hörmander's theorem for `𝒞²` weights applies.
