# D. `Local`: Lemmas 11, 12
By `localNormSq_eq_sum`, with `x_j = |⟨p,T_ae_{k,j}⟩|²` (`j ≤ k`): `localNormSq k p a R = ∑_{j≤k}x_j incBeta j (k-j) (R²)`; and `localCoeffSq k p a m = ∑_{j<m}x_j`.
1. **Lemma 11.** Lemma 9(a) with `a = 2b`: `ε`, `δ`, `m₀` (also `m₀ ≥ 1`, `δ ≤ 1`). `m-2b√m ≤ (√m-b)²`, so `incBeta j (k-j) ((√m-b)²/k) ≥ ε` for `j < m` (monotone). Hence `ε∑_{j<m}x_j ≤ localNormSq`. `0 ≤ √m-b` since `(2b)² ≤ m`.
2. **`lemma11_zero`**: the same with `exists_le_incBeta`.
3. **`localNormSq_le_add`.** Lemma 9(b) with `ε = η`; `b = a`. `(√m-b)² ≤ m-b√m` for `b ≤ √m`. So `localNormSq(…) ≤ ∑_{j<m}x_j·1 + η∑_{m≤j≤k}x_j incBeta j (k-j) (m/k)` (`incBeta ≤ 1`). This is for `b² ≤ m ≤ k`. If `√m < b` the disc is empty; if `m > k`, `localCoeffSq = ‖p‖²` (`localCoeffSq_eq_polyNorm_sq`) and `localNormSq_le` is enough.
4. **Lemma 12**: 3 with `η/2`. This form (3) without normalization is what Theorem 6 needs: the PDF applies Lemma 12 there in a form that does not follow from it.

## Implementation notes
- `lemma11` and `lemma11_zero` take `min δ 1` for the `δ` of `Appendix` (so that `m ≤ k`) and share the lemma
  `mul_localCoeffSq_le`: if `incBeta j (k-j) (R²) ≥ ε` for `j < m`, then `ε·localCoeffSq ≤ localNormSq` in `D(a,R)`.
- `localNormSq_le_add` is proved first for `b² ≤ m ≤ k` (`localNormSq_le_add_of_le`).
