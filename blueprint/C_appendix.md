# C. `Appendix`: Lemmas 14-17 and 9
`ψ_{m,k}(t) = t^m(1-t)^{k-m}`.
0. `exists_forall_le_mul`: `m ≤ m_k ≤ δk` for `k` large (`k ≥ 1`).
1. **Lemma 14.** `A = k^m(k-m)!/k! = ∏_{j<m} k/(k-j)`. `log A = ∑_{j<m} log(k/(k-j)) ≤ ∫_0^m log(k/(k-x))dx = m + (k-m)log(1-m/k)`. In Lean easier by induction on `m` (equivalent): `A_{m+1}/A_m = k/(k-m)`, so it is enough that `k/(k-m) ≤ e (1-(m+1)/k)^{k-m-1}/(1-m/k)^{k-m}`, i.e. with `n = k-m ≥ 1`: `1 ≤ e((n-1)/n)^{n-1}`, i.e. `(1+1/(n-1))^{n-1} ≤ e` (`n ≥ 2`; `n = 1`: `0^0 = 1`). This is the comparison sum/integral step by step. `m = k`: `0^0 = 1`.
   **Remark** (`lemma14_remark`): with `x = m/k ≤ 1/2`, `x+(1-x)log(1-x) = ∑_{n≥2}xⁿ/(n(n-1)) ≤ x²/2+x³/3` (only the first three terms of the series of `log(1-x)` and `x ≤ 1/2` are needed), times `k`, and Lemma 14.
2. **Lemma 15.** (The PDF says "convex"; it is concave, and that is what is used.) `ψ'' = t^{m-2}(1-t)^{k-m-2}·(quadratic)`, roots `m/k ± (√m/k)√((k-m)/(k-1))`. So `ψ` is concave on `[(m-c√m)/k, m/k]` if `c² ≤ (k-m)/(k-1)`, true for `m/k ≤ δ = 1-c²`. For a concave function the integral is at least the trapezoid: `∫ ≥ (c√m/k)·½ψ(m/k)` (drop the other end, `ψ ≥ 0`; the PDF forgets the factor `c`).
   In Lean avoid second derivatives: it is enough that `ψ(t) ≥ θψ(m/k)` on the interval, `θ = θ(c) > 0`; with `t = (m-x)/k`, `0 ≤ x ≤ c√m`, this is Lemma-16-like: `log ψ(t)-log ψ(m/k) = m log(1-x/m)+(k-m)log(1+x/(k-m)) ≥ m(-x/m-(x/m)²)+(k-m)(x/(k-m)-x²/(2(k-m)²)) = -x²/m - x²/(2(k-m)) ≥ -2c²` when `x/m ≤ 1/2` (`m ≥ 4`) and `k-m ≥ m`. This second way is the one of the Lean proof.
   Then `ψ(m/k) = m^me^{-m}/k^m · e^m(1-m/k)^{k-m} ≥ m^me^{-m}/k^m · k^m(k-m)!/k!` (Lemma 14), and `m! ≤ e√m(m/e)^m` (`Stirling.stirlingSeq` is antitone, `stirlingSeq 1 = e/√2`; or `Nat.factorial` bounds of Mathlib). So `∫ ≥ C √m/k · m!/√m · (k-m)!/k! ≥ C m!(k-m)!/(k+1)! = Cβ(m+1,k-m+1)`.
3. **Lemma 16(a)**, `s ∈ [m-a√m, m]` (the PDF has `(m-√m,m)` in the statement and `(m-a√m,m)` in the proof; the second is needed). `a = 0`: equality. `a > 0`: divide by `s^m(1-s/k)^{k-m}`: `m log(1-a/√s)+(k-m)log(1+a√s/(k-s)) ≥ -3a²`. With `log(1-t) ≥ -t-t²` (`0 ≤ t ≤ 1/2`), `log(1+t) ≥ t-t²/2`: the left side is `≥ -H`, `H = a²m/s + (a²/2)(k-m)s/(k-s)² + a(m-s)/(√s(1-s/k))` (since `m/√s-(k-m)√s/(k-s) = k(m-s)/(√s(k-s))`). Take `δ = 1/10`, `m₀ ≥ max(1, 25a²)`. Then `a/√s ≤ 1/2`, `m/(k-m) ≤ 1/9`, and: `m/s ≤ 1/(1-a/√m) ≤ 5/4`, `(k-m)s/(k-s)² ≤ s/(k-s) ≤ m/(k-m) ≤ 1/2`, and the last term `≤ a²√m/(√s(1-δ)) ≤ (5/4)a²`. Sum `≤ (5/4+1/4+5/4)a² ≤ 3a²`. (The bounds of the PDF, `m/s ≤ 2` and `1/(1-m/k) ≤ 2`, give more than `3a²`; the statement is right with these.)
4. **Lemma 16(b).** `a = 0`: equality. So `a > 0`, `m ≥ a² > 0`. `j = k`: there is no factor in `k-s`, and `k log(1-a/√s) ≤ -ka²/(2s) ≤ -a²/2`. Now `j < k`, so `s < k`. `s = a²`: the left side is `0` (`j ≥ 1`). `s > a² > 0`: `j log(1-a/√s)+(k-j)log(1+a√s/(k-s)) ≤ -j(a/√s+a²/(2s))+(k-j)a√s/(k-s)`, with `log(1-t) ≤ -t-t²/2`, `log(1+t) ≤ t`. `-ja²/(2s) ≤ -a²/2` as `s ≤ j`; and `-aj/√s+(k-j)a√s/(k-s) = a k(s-j)/(√s(k-s)) ≤ 0`. `s ≤ m < k`.
5. **Lemma 9(a).** By monotonicity in `a` (`incBeta_mono`) assume `a ≥ 1`. By `incBeta_anti` take `j = m-1 =: n`, `ψ = ψ_{n,k}`. Take `m₀ ≥ a²+1`, so that `n ≥ a²`. Apply Lemma 16(a) to `n` with the same `a`: for `s ∈ [n-a√n,n]`: `e^{-3a²}ψ(s/k) ≤ ψ((s-a√s)/k)`. Change of variable `u = s-a√s`, `du = (1-a/(2√s))ds`, `1-a/(2√s) ≥ 1/2` for `m` large: `e^{-3a²}∫_{n-a√n}^nψ(s/k)ds ≤ 2∫_{u(n-a√n)}^{n-a√n}ψ(u/k)du ≤ 2∫_0^{n-a√n}ψ(u/k)du`. The left integral contains the one of Lemma 15 (`c = 1/2 ≤ a`). So `I(n+1,k-n+1;(n-a√n)/k) ≥ ε`. Finally `n-a√n ≤ m-a√m`: `a(√m-√n) = a/(√m+√n) ≤ 1` for `m ≥ a²`. (The PDF applies Lemma 16(a), stated for `s ≤ m-1`, up to `s = m`; the choice of the interval above avoids it.)
6. **Lemma 9(b).** `ψ = ψ_{j,k}`, `j ≥ m`. `∫_0^{m-a√m}ψ(u/k)du ≤ ∫_{a²}^mψ((s-a√s)/k)ds` (change `u = s-a√s`, increasing for `s ≥ a²/4`, `du ≤ ds`) `≤ e^{-a²/2}∫_0^mψ(s/k)ds` (16(b)). Take `a = √(2log(1/ε))`, or `a = 1` if `ε ≥ 1` … any `a > 0` with `e^{-a²/2} ≤ ε`. (In the PDF both sides of the display have the same upper limit; the right one is `m/k`.)
7. **`exists_le_incBeta`.** For `m ≥ m₀`: 9(a) with `a = 0`. For `m < m₀`, `k ≥ 2m` (take `δ ≤ 1/2`; for `m = 0` there is nothing to prove): by `incBeta_anti`, `incBeta_eq_sum` and the single term `l = m`: `C(k+1,m)(m/k)^m(1-m/k)^{k+1-m} ≥ ((k+1)/m)^m(m/k)^m(1-m/k)^{k+1} ≥ (1-m/k)^{k+1} ≥ e^{-2m(k+1)/k} ≥ e^{-4m₀}` (`1-t ≥ e^{-2t}` for `t ≤ 1/2`).
8. **Lemma 17.** `F' = -C(k,m-1)(k-m+1)x^{m-1}/(1+x)^{k+1} ≤ 0` (for `m ≥ k+1` `F = 1`; `m = 0`: `F = 0`). So take `x = ρ = m/(k-m)`. The terms `C(k,j)ρ^j` increase for `j ≤ m-1`, as `ρ ≥ (j+1)/(k-j)`. With `i = m-⌈√m⌉` there are `⌈√m⌉ ≥ √m` indices `j ∈ [i,m)`, so `F(ρ) ≥ √m·B`, `B = (1+ρ)^{-k}C(k,i)ρ^i`. Claim `B ≥ ε/√m`: `B = ((k-m)/k)^{k-i} · k!/(k^i(k-i)!) · m^i/i! ≥ ((k-m)/k)^{k-i}e^{-i}(1-i/k)^{-(k-i)}m^i/i!` (Lemma 14) `= ((k-m)/(k-i))^{k-i}(m/i)^i · (i/e)^i/i!`, and `(i/e)^i/i! ≥ 1/(e√i)`. With `x = m-i ∈ [√m, √m+1]`: `(k-i)log(1-x/(k-i))+i log(1+x/i) ≥ -x-x²/(k-i)+x-x²/(2i) ≥ -C`. (`δ ≤ 1/2`, `m₀ = 9` are enough: `k-i ≥ m`, `x ≤ m/2`, `i ≥ m/2`, so `x²/(k-i)+x²/(2i) ≤ 2(√m+1)²/m ≤ 4`.) For `1 ≤ m < m₀`: the term `j = 0`: `(1+ρ)^{-k} = (1-m/k)^k ≥ e^{-2m₀}`.

## Implementation notes

- The estimates of `log(1-t)` and `log(1+u)` are used in the form `exp E ≤ (1-t)^p (1+u)^q`
  (`exp_le_one_sub_pow_mul_one_add_pow`), in Lemmas 15, 16(a) and 17.
- Lemma 14 is proved by induction on `m`, as in item 1. The Remark uses Lemma 14, the first three
  terms of the series of `-log(1-x)` and `x ≤ 1/2`.
- Lemma 15: no second derivatives. `t^m(1-t)^{k-m} ≥ e^{-2c²} ψ(m/k)` on `[(m-c√m)/k, m/k]`
  (`lemma15_aux`, with `δ = 1/2`, `m₀ = 4`), so no factor `½`; `C = c e^{-2c²-1}`. The bound
  `m!(k-m)!/k! ≤ e√m ψ(m/k)`, from Lemma 14 and Stirling's formula, is `lemma15_peak`.
- Lemma 16(a): `m₀ = ⌈25a²⌉`, `δ = 1/10`, constants of item 3.
- Lemma 16(b): `1-t ≤ e^{-t-t²/2}` on all of `[0,1]`, so `s = a²` is not a separate case.
- Lemma 9: the integrals are written in the variable `s = kt`, with the function
  `betaKernel k j s = s^j(1-s/k)^{k-j}`; `I(j+1,k-j+1;A/k)` is the quotient of its integrals over
  `[0,A]` and `[0,k]` (`incBeta_div_eq`). The change `u = s-a√s` is one lemma for a continuous `f`
  (`integral_comp_sub_mul_sqrt`), with two consequences, for (a) (`mul_integral_le_two_mul_integral`,
  where the derivative is at least `1/2`) and for (b) (`integral_le_mul_integral`, where it is at
  most `1`).
- Lemma 9(a): `m₀ = max(m₁, m₂, ⌈4b²⌉) + 1` with `b = max(a,1)`, so that `n - b√n ≥ b²`.
  `n-a√n ≤ m-a√m` because `s-a√s` increases (`sub_mul_sqrt_le_sub_mul_sqrt`).
- Lemma 9(b): `a = √(2|log ε|) + 1` for every `ε > 0`.
- `exists_le_incBeta`, small `m` (`le_incBeta_of_two_mul_le`, for `2m ≤ k`): instead of
  `C(k+1,m) ≥ ((k+1)/m)^m`, Mathlib's `Nat.pow_le_choose` gives `C(k+1,m) ≥ (k/2)^m/m!`, and
  `(1-m/k)^{k+1-m} ≥ e^{-2m}` as `k+1-m ≤ k`. The bound is `e^{-2m₀}/(2^{m₀} m₀!)`.
- Lemma 17: `F' ≤ 0` is proved from `(1+x)N' ≤ kN` (`binomSum_deriv_le`), valid for all `m`, so
  `m ≥ k+1` and `m = 0` are not separate cases. For the bound of one term, `ρ^i/(1+ρ)^k` is written
  as `(m/k)^i(1-m/k)^{k-i}`; the quotient by `(i/k)^i(1-i/k)^{k-i}` is at least `e^{-4}`
  (`exp_neg_four_le`) and `lemma15_peak` for `i` gives the rest. `m ≤ 9` is the case of the term
  `j = 0`. `δ = 1/2`, `c = e^{-18}`.
