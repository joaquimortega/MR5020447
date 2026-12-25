# J. `Levels`
1. `isVanishing_iff`: `(X-a)^m ∣ p ⟺` the derivatives of order `< m` vanish at `a` (Mathlib: `Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative` and variants, char 0), and `forall_polyInner_translate_eq_zero_iff`.
2. **`quotNorm_sq`.** `x_j = ⟨p,T_ae_j⟩`. For `q ∈ N_{a,m}`: `‖p-q‖² = ∑_{j≤k}|x_j-⟨q,T_ae_j⟩|² ≥ ∑_{j<m}|x_j|²` (`⟨q,T_ae_j⟩ = 0` for `j < m`; `localCoeffSq_le`). Equality for `q` with coordinates `0` (`j < m`), `x_j` (`m ≤ j ≤ k`) (`exists_coords`). The infimum is over a nonempty set (`q = 0`), bounded below by `0`.
3. **Remark 1**: 2, and for interpolation: `v a j = ⟨q_a,T_ae_j⟩`, `‖v_a‖² = quotNorm(q_a)²`; `p-q_a ∈ N` iff the coordinates agree. Given `v`, `q_a` from `exists_coords`. (In the PDF, (b) has `‖p_k‖` in the quotient norm at the right; it must be `‖p_λ‖`. Both are equal by (a).)
4. **Linear algebra of a level.** `L : 𝒫_k → ∏_{a∈Λ_k}ℂ^{m_a}`, `p ↦ (⟨p,T_ae_j⟩)`. Kernel: the multiples of `∏(X-a)^{m_a}` of degree `≤ k`; `0` if `∑m_a ≥ k+1`; of dimension `k+1-∑m_a` if `∑m_a ≤ k+1`, so `L` is onto then (rank-nullity; shorter: with `N = ∑m_a`, `L` is injective on the polynomials of degree `< N`, of dimension `N`, so it is bijective there). Conversely, onto implies `∑m_a ≤ k+1`, and injective implies `∑m_a ≥ k+1`. Norms: in finite dimension a linear injective map is bounded below, and a linear map onto has a linear right inverse, bounded. The upper sampling inequality at a level: `localCoeffSq_le`, constant `|Λ_k|`.
   `SamplesAt.lt_sum_mult`: if `∑m_a ≤ k`, `p = ∏(X-a)^{m_a}` has `sampleSum = 0`, `‖p‖ > 0`.
   In 4 the case of `m_a > k+1`: `j > k` gives a zero coordinate, so `L` is not onto; it is consistent with the statements.
5. `exists_isInterpolating_sum_mult_eq`: `Λ_1 = {1,-1}`, `m = 1`: `T_{±1}1 = (1±z)/√2`, orthonormal in `𝒫_1`. `Λ_k = {0}`, `m = 1`, for `k ≠ 1`: `p = v`. Constant `1`.
   `exists_isInterpolating_and_isSampling`: `Λ_k = {0}`, `m = k+1`: the `k+1` coordinates at `0` are all the coordinates, so there is exactly one `p ∈ 𝒫_k` with given values and `‖p‖² = ∑|v_j|²`; constant `1` for both.
6. `isInterpolating_iff`, `isSampling_iff`: finitely many levels `1 ≤ k < k₀`, with their constants from 4; the maximum. `InterpolatesAt` and `SamplesAt` (`C > 0`) are monotone in the constant. `theorem3_b_all`, `theorem6_all`: 6.
7. **`interpolatesAt_interpConst`.** For fixed `v`, let `p*` be the solution of least norm: by hypothesis there are solutions `p_n` with `‖p_n‖ ≤ (M_X+1/n)‖v‖`; bounded, `𝒫_k` has finite dimension, a limit point is a solution with `‖p‖ ≤ M_X‖v‖`. Or: the projection of a solution on the span of the `T_ae_j` does not depend on the solution and has the least norm.
8. `theorem3_a_interpConst`: `theorem3_a` and 7.

## Implementation notes
- Item 4: `coordMap` is `L` on the polynomials of degree `< N`, `N ≤ k+1`; one lemma for the injectivity (`coordMap_injective`, `N ≤ ∑m_a`) and one for the boundedness of the linear maps into `𝒫_k` (`exists_polyNorm_le`). The spaces are `Polynomial.degreeLT`, with the lemmas of Tau Ceti.
- Item 5: at the level `1` of `exists_isInterpolating_sum_mult_eq` the constant comes from `exists_interpolatesAt_of_sum_le` (no explicit orthonormal basis).
- Item 7: the first argument, in the space of the coefficients: the norm has a minimum on the compact set of the solutions of norm `≤ (M_X+1)‖v‖`.
