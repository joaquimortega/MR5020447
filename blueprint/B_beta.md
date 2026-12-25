# B. `Beta`: incomplete beta functions, Lemma 8
`incBeta j l x = I(j+1,l+1;x)`.
1. `integral_pow_mul_one_sub_pow`: Euler's beta integral at natural exponents (Tau Ceti). It is positive (`integral_pow_mul_one_sub_pow_pos`), and for `l = k-j` it is `1/((k+1)C(k,j))`.
2. Monotone, `≥ 0`, `≤ 1` on `[0,1]`: the integrand is nonnegative there.
3. **`incBeta_eq_sum`.** Both sides are polynomials in `x`, `0` at `x = 0` (`l ≥ j+1 ≥ 1`). Derivative of the right side: with `n = k+1`, `d/dx [C(n,l)x^l(1-x)^{n-l}] = n[C(n-1,l-1)x^{l-1}(1-x)^{n-l} - C(n-1,l)x^l(1-x)^{n-1-l}]`, telescopic over `l = j+1..n`: `n C(n-1,j) x^j(1-x)^{n-1-j} = (k+1)C(k,j)x^j(1-x)^{k-j}`; and `(k+1)C(k,j) = (k+1)!/(j!(k-j)!)` is `1/β`.
4. `incBeta_anti`: from 3, a sum of nonnegative terms over a smaller set.
5. **Lemma 8 and `localNormSq_zero_eq_sum`.** `d(z,0)² = |z|²/(1+|z|²) =: s`; `s` is uniform on `(0,1)` for `ν` (`lintegral_comp_chordalDist_sq`, library). `density k e_j z = C(k,j)|z|^{2j}/(1+|z|²)^k = C(k,j)s^j(1-s)^{k-j}` (`1-s = 1/(1+|z|²)`). So `localNormSq k e_j 0 R = (k+1)C(k,j)∫_0^{R²}s^j(1-s)^{k-j}ds = incBeta j (k-j) (R²)`. This is the substitution of the paper.
   For general `p = ∑a_jz^j`: `|p|² = ∑a_iā_j z^iz̄^j`; over the disc `|z|² < R²/(1-R²)` (all the plane if `R = 1`) the terms `i ≠ j` integrate to `0`: rotation invariance `z ↦ e^{iθ}z` of `ν` and of the disc (as in the library's proof of `integral_pow_mul_conj_pow_of_ne`), or circle averages. Then `|a_j|²/C(k,j) = |⟨p,e_j⟩|²`.
6. `localNormSq_translate`: `measurePreserving_mobius a 0`, `density_translate` a.e., and `φ_a^{-1}(D(0,R)) = D(a,R)` off the pole (`d(φ_a z,0) = d(z,a)`; `φ_a(a) = 0`). Integral over a set: write it with indicators.
7. `localNormSq_eq_sum`: 5 for `T_ap`, and `⟨T_ap,e_j⟩ = ⟨p,T_ae_j⟩`.
8. `localNormSq_translate_one`: `density k (T_a1) z = (1-d(z,a)²)^k`; `(k+1)∫_0^{R²}(1-s)^kds = 1-(1-R²)^{k+1}`.
9. `localNormSq_nonneg`, `localNormSq_mono`, `localNormSq_le`: from `integrable_density` and `0 ≤ u_p`. `localNormSq_mono_of_subset` is the monotonicity for two discs with different centres, one inside the other.

## Implementation notes
- Step 1 is the real form of `Complex.integral_pow_mul_one_sub_pow` of `TauCeti.Analysis.SpecialFunctions.Beta.Complex`.
- Step 3 uses `bernsteinPolynomial.derivative_succ` and a telescopic sum.
- Lemma 8 and step 8 share a private lemma: the integral over `D(w, R)` of `φ(d(z,w)²)` is `∫₀^{R²} φ`
  (from `lintegral_comp_chordalDist_sq`, any centre `w`).
- Step 5: rotation invariance with `z ↦ e^{iπ/(i-m)} z`; the integrability of `z^i z̄^m / (1+|z|²)^k` is
  `integrable_pow_mul_conj_pow_div` of `Space`.
