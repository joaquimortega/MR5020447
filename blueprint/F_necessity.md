# F. `Necessity`: Theorem 3(a)
Put `D = |M|²+(|M|+1)²` and `η = 1/(8D)`. `localNormSq_le_add` with this `η`: `b`. `c = b+1`. For `k ≥ k₀`: interpolation with constant `M` holds, `1 ≤ k`.
Suppose `a ≠ b₁` in `Λ_k`, `√m > c`, `√m' > c`, and `w` in both closed discs (`-c`). By the triangle inequality `D(w,1/√k) ⊂ D(a,(√m-b)/√k) ∩ D(b₁,(√m'-b)/√k)` (open balls).
Values: `v a j = 0`, `v b₁ j = ⟨T_w1,T_{b₁}e_j⟩`, `v = 0` at the other points. `‖v‖² = localCoeffSq k (T_w1) b₁ m' ≤ ‖T_w1‖² = 1`. So there is `p ∈ 𝒫_k` with these values and `‖p‖ ≤ |M|`. Then `localCoeffSq k p a m = 0` and `localCoeffSq k (T_w1-p) b₁ m' = 0`.
`I := localNormSq k (T_w1) w (1/√k) = 1-(1-1/k)^{k+1} ≥ 1-e^{-1} > 1/2` (`localNormSq_translate_one`; `(1-1/k)^{k+1} ≤ e^{-(k+1)/k}`).
`I ≤ 2 localNormSq k p w (1/√k) + 2 localNormSq k (T_w1-p) w (1/√k)` (`|x|² ≤ 2|x-y|²+2|y|²`; the factor `2` is missing in the PDF) `≤ 2η‖p‖²+2η‖T_w1-p‖² ≤ 2ηD = 1/4 < 1/2`, by monotonicity of `localNormSq` in the disc, `localNormSq_le_add` at `a` and at `b₁`, and `localNormSq ≤ ‖·‖²`. Contradiction.

## Implementation notes

- Condition (7) and `m_a < k` are not needed: `‖v‖² ≤ ‖T_w 1‖²` holds for every `m` (`localCoeffSq_le`). So `theorem3_a` has no hypothesis on the multiplicities.
- The construction of `p` is `InterpolatesAt.exists_localCoeffSq_eq_zero`, for any `t ∈ 𝒫_k` in the place of `T_w 1`, with
  `‖p‖ ≤ |M| ‖t‖`. The estimate of `p` at `a` and the one of `T_w 1 - p` at `b₁` are the same lemma,
  `localNormSq_le_of_localCoeffSq_eq_zero`.
