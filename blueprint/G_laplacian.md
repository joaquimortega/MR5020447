# G. `Laplacian`
`ddbar ψ = ∂²ψ/∂z∂z̄ = ¼Δψ` (library `Complex/Wirtinger`). In the PDF `Δψ` is a measure and also a function, and `Δ̃` too; here all are functions.
1. `ddbar_log_one_add_norm_sq`: `ddbar_comp_norm_sq` with `F(t) = log(1+t)`: `F'+tF'' = 1/(1+t)-t/(1+t)² = 1/(1+t)²`.
2. `ddbar_comp_mobius`: `ddbar_comp_of_analyticAt`: `∂∂̄(u∘φ_a) = (∂∂̄u∘φ_a)|φ_a'|²`, `φ_a'(z) = -(1+|a|²)/(1+āz)²`, and (5) squared.
3. `ddbar_log_one_add_norm_mobius_sq`: 1 and 2.
4. **Lemma 7**: 3 at every point of the disc (it is open and `d = 1` at the pole, so the pole is not in it, also for `R = 1`); `(1/π)(1+|z|²)^{-2}dm = ν` (`chordalMeasure`), `ν(D(a,R)) = R²` (`chordalMeasure_chordalBall`). The integral is for `dm`: `∫_{D}f/π dm`.
5. `contDiff_chordalDist_sq`: `chordalDist_sq_eq`. Off the diagonal `d = √(d²)`, `d² > 0`.
6. **`ddbar_comp_chordalDist_sq`.** `z` is not the pole. Near `z`: `h(d(w,a)²) = H(|φ_a(w)|²)`, `H(t) = h(t/(1+t))` (9). By 2, `Δ̃` at `z` equals `(1+t)²∂∂̄(H(|·|²))` at `φ_a(z)`, `t = |φ_a z|²`, and `∂∂̄ = H'+tH'' = (tH'(t))'`. With `s = t/(1+t)`, `ds/dt = (1-s)²`, `tH'(t) = t(1-s)²h'(s) = s(1-s)h'(s)`; so `(tH')' = (1-s)² d/ds[s(1-s)h']`, and `(1+t)²(1-s)² = 1`. Derivatives of second order: `h` is `C²` at `s`, so `h'` is differentiable at `s`.
7. **`norm_dbar_chordalDist`.** The computation before (15). `d(z,a) = |z-a|(1+|z|²)^{-1/2}(1+|a|²)^{-1/2}`, `∂̄|z-a| = (z-a)/(2|z-a|)`, `∂̄(1+|z|²)^{-1/2} = -z(1+|z|²)^{-3/2}/2`; so `∂̄d = ½(1+|a|²)^{-1/2}(1+|z|²)^{-3/2}((z-a)/|z-a|)(1+āz)`, since `1+|z|²-(z̄-ā)z = 1+āz` (the PDF has `1+λz`: the bar is missing). `|1+āz| = |1+zā|`, and `chordalCoh z a = (1+zā)/(√·√·)`. Shorter: differentiate `d²`.

## Implementation notes
- Item 5: `chordalDist_sq_pos` and `continuous_chordalDist_left` (continuity in the first variable) are stated apart, for `Dbar/*`.
- Item 6 is split: the private lemma `ddbar_comp_div_one_add_norm_sq` is the computation for `h(|w|²/(1+|w|²))`, and the theorem follows by composition with `φ_a`.
- Item 7 uses `d²`: the private lemma `dbar_chordalDist_sq` is obtained by differentiating `d²·(1+|a|²)(1+ww̄) = (w-a)(w̄-ā)`, and `∂̄(d²) = 2d∂̄d`.
