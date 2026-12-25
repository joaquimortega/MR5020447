# E. `Sampling`: Proposition 13, Theorems 4 and 6
0. `exists_forall_le`: `m_a ≤ sup ≤ δk` for `k` large. `openDisc k m c a = chordalBall a ((√m+c)/√k)` for `k ≥ 1`.
   In 2 the `δ` of `lemma17` is replaced by `min δ (1/2)`, so that `m < k` and `(m/k)/(1-m/k)` is not a junk value.
1. `sum_mult_div_le`: `ν(D_{a,m}) = m/k` (`chordalMeasure_chordalBall`, `√(m/k) ≤ 1`), `∑ν(D_a) = ∫∑χ_{D_a}dν ≤ S`. `sum_localNormSq_le`: the same with the density `(k+1)u_p`.
2. **Prop. 13, ⇐.** `C`, `k₀`. Take `p = T_z1`, `‖p‖ = 1`. `⟨p,T_ae_j⟩ = conj ⟨T_ae_j,T_z1⟩ = conj ⟨T_zT_ae_j,1⟩ = conj((T_zT_ae_j)(0))`; simpler in Lean: `T_z1 = K_z/(1+|z|²)^{k/2}`, so `|⟨T_z1,T_ae_j⟩|² = |(T_ae_j)(z)|²/(1+|z|²)^k = density k (T_ae_j) z`. For `z ∈ D_{a,m}`, `z` is not the pole, and it equals `density k e_j (φ_a z) = C(k,j)x^j/(1+x)^k`, `x = |φ_a(z)|²`. Sum over `j < m`: `binomSum k m x`. By (9) `d(z,a)² < m/k` gives `x < (m/k)/(1-m/k)`. Lemma 17: `≥ c`. So `C ≥ c·overlap X k z` for `k ≥ k₁`. For `1 ≤ k < k₁`: `overlap ≤ |Λ_k|`; take the maximum.
   **⇒.** `lemma11_zero` for all `a ∈ Λ_k`, `k` large, and 1.
3. **Theorem 4(a)**: Prop. 13. The upper inequality is in `SamplesAt`.
4. **Theorem 4(b).** `S` from (a), `C₁` from `lemma11_zero`, `C` the sampling constant. If `w ∉ ⋃openDisc k m_a c a`, then for `a ∈ Λ_k`, `ζ ∈ D_{a,m_a}`: `√k d(w,ζ) ≥ √k d(w,a)-√k d(ζ,a) ≥ c`. With `p = T_w1`: `C⁻¹ ≤ sampleSum ≤ C₁∑_a localNormSq k p a (√m_a/√k)`, and `∑_a localNormSq … ≤ S(k+1)∫_{d(w,ζ)≥c/√k}(1-d(w,ζ)²)^kdν(ζ) = S(1-c²/k)^{k+1} ≤ S e^{-c²}` if `c² ≤ k` (by `localNormSq_translate_one`: the total is `1`), and `= 0` if `c² > k`. Choose `c` with `C C₁ S e^{-c²} < 1`: contradiction. So the constant `c` works for all large `k`. (The PDF loses the factor `k+1` of the norm in Lemma 11, and then `(1-c_n²/k_n)^{k_n} → 0` is not enough; the exact integral repairs it.)
   In Lean: `∑_a χ_{D_a}(ζ) ≤ S·χ_{d(w,ζ)≥c/√k}(ζ)`.
5. **Theorem 6.** `S` given. `localNormSq_le_add` with `η = 1/(4(S+1))`: `b`. Put `c = b+1`. For `a` with `√m_a > c`: `closedDisc k m_a (-c) a ⊆ chordalBall a ((√m_a-b)/√k)`. For `k ≥ k₀` (`m_a < k` for all `a`, `(k+1)ν(𝒰_k(-c)ᶜ) ≤ 1/4`):
   `‖p‖² ≤ ∑_{√m_a>c} localNormSq k p a ((√m_a-b)/√k) + (k+1)∫_{𝒰ᶜ}u_p ≤ sampleSum + ηS‖p‖² + (k+1)ν(𝒰ᶜ)‖p‖²` (Lemma 10), hence `‖p‖² ≤ 2 sampleSum`. The upper inequality is Prop. 13. Choose the maximum of the constants.
   This is the proof of the PDF by contradiction, made direct; the PDF asks `ε < 1/(2S_X)`.

## Implementation notes

- The argument is the one of the text. The sum `∑_a ∫_{D_a} f ≤ S ∫ f` is one private lemma for `f ≥ 0`
  integrable; in Theorem 4(b) it is applied to `f = χ_E u_p`, `E` the complement of `D(w, c/√k)`.
- 4: `c = C C₁ S + 1` and `exp(c²) ≥ 1 + c²` give `C C₁ S e^{-c²} < 1`. The case `c² > k` is avoided by
  taking `k₀ ≥ c²`.
- 5: the lower inequality is proved directly (no lower bound `m_a` is needed beyond `√m_a > c`, and
  `m_a < k` is not used); `k ν(𝒰ᶜ) ≤ 1/8` gives `(k+1) ν(𝒰ᶜ) ≤ 1/4`.
