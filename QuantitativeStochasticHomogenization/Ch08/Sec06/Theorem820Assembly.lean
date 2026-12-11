import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820SecondTerm

/-!
# Section 8.6, Theorem 8.20, Step 2: `|P − P̄|` of (8.70) by the fill (c) of erratum 8.20-x

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 2 (AKM.txt 21228–21265).

ROUTE DEVIATION (erratum 8.20-x, gap; ruled fill (c), coord-check 8.20-s-x): (8.91) at the times
`(τ, T)`, `τ = t^{1−2η}`, `T = t − τ`, with the pairing swapped:
`P(t, x, y) − P̄(t, x − y) = ∫ P(τ, x, z)(P − P̄)(T, z, y) dz`
`+ ∫ (P(τ, x, z) − P̄(τ, x − z)) P̄(T, z − y) dz` (the semigroup property of `P` and of `P̄`).
Term 1 is `theorem_8_20_first_term_of_scale`, term 2
is `theorem_8_20_second_term`. The result is `|P − P̄| ⩽ C t^{−η} gaussianDecay α t (x − y)`,
`η = κ/(2(d + 2))`, `κ = θ/(2(d + 2))` (`theorem_8_20_abs_sub_le_of_scale`). The value of `η`
balances the two terms (the ruling's `η = κ'/(d/2 + 1)` with `κ' = κ/4`, the exponent of (8.90) at
the corrector exponent `θ/2`): term 1 is `τ^{−d/4} T^{−d/4−κ/4} ≈ t^{−d/2−η}` exactly when
`η(d + 2)/2 = κ/4`, and term 2 is `(τ/T)^{1/2} ≈ t^{−η}`.

Filled gaps:
* term 1 is applied with the corrector exponent `θ/2` (the hypotheses (3.94), (3.85) and the flux
  bounds are monotone in `θ` above the scale `X ⩾ 1`, `CorrectorOscillationAbove.mono` and its
  companions), so that `X² ⩽ t^{1−κ}` gives `X² ⩽ T^{1−κ/2}` for `T ⩾ t/2` and `t^{κ/2} ⩾ 2`;
* the times below a threshold `t₀(d, Λ, θ, α)` by (8.47) and the Gaussian bound of `P̄`;
* `|H − P̄|` at every point (`theorem_8_20_H_sub_le`): (8.82) of Lemma 8.23 at the time `t` holds
  almost everywhere, and at every point for continuous correctors.

(8.70) is `theorem_8_20_pointwise_of_scale`: `|H − P| ⩽ |H − P̄| + |P − P̄|`, with the rate
`t^{−κ/(2(d + 2))}` (`t^{−θ/2} ⩽ t^{−κ/(2(d + 2))}` for `t ⩾ 1`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Monotonicity of the corrector hypotheses in `θ` -/

private theorem mul_rpow_le_max_mul_rpow {K r θ θ' : ℝ} (hr : 1 ≤ r) (hθ : θ' ≤ θ) :
    K * r ^ (1 - θ) ≤ max K 0 * r ^ (1 - θ') := by
  have h0 : 0 ≤ r ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
  have h1 : r ^ (1 - θ) ≤ r ^ (1 - θ') := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc K * r ^ (1 - θ) ≤ max K 0 * r ^ (1 - θ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max K 0 * r ^ (1 - θ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- (3.94) above `X ⩾ 1` with the exponent `θ` gives it with `θ' ⩽ θ` (and `K ∨ 0`). -/
theorem CorrectorOscillationAbove.mono {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ θ' K : ℝ}
    (h : CorrectorOscillationAbove φ y X θ K) (hX : 1 ≤ X) (hθ : θ' ≤ θ) :
    CorrectorOscillationAbove φ y X θ' (max K 0) := by
  intro r hr k
  obtain ⟨hi, hb⟩ := h r hr k
  refine ⟨hi, ?_⟩
  filter_upwards [hb] with z hz
  exact hz.trans (mul_rpow_le_max_mul_rpow (hX.trans hr) hθ)

/-- (3.85) above `X ⩾ 1` with the exponent `θ` gives it with `θ' ⩽ θ` (and `K ∨ 0`). -/
theorem CorrectorL2Above.mono {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ θ' K : ℝ}
    (h : CorrectorL2Above φ y X θ K) (hX : 1 ≤ X) (hθ : θ' ≤ θ) :
    CorrectorL2Above φ y X θ' (max K 0) := by
  intro r hr k
  obtain ⟨hi, hb⟩ := h r hr k
  exact ⟨hi, hb.trans (mul_rpow_le_max_mul_rpow (hX.trans hr) hθ)⟩

/-- The flux corrector bounds above `X ⩾ 1` with the exponent `θ` give them with `θ' ⩽ θ`. -/
theorem FluxCorrectorL2Above.mono {S : Vec d → Vec d → Mat d} {y : Vec d} {X θ θ' K : ℝ}
    (h : FluxCorrectorL2Above S y X θ K) (hX : 1 ≤ X) (hθ : θ' ≤ θ) :
    FluxCorrectorL2Above S y X θ' (max K 0) := by
  intro r hr k i j
  obtain ⟨hi, hb⟩ := h r hr k i j
  exact ⟨hi, hb.trans (mul_rpow_le_max_mul_rpow (hX.trans hr) hθ)⟩

/-! ## Elementary bounds -/

/-- `gaussianDecay` is antitone in the exponent. -/
theorem gaussianDecay_anti {α β t : ℝ} (hαβ : α ≤ β) (ht : 0 < t) (v : Vec d) :
    gaussianDecay β t v ≤ gaussianDecay α t v := by
  have hS : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  unfold gaussianDecay
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right hαβ hS
  linarith

/-- `gaussianDecay α T ⩽ (1/2)^{−d/2} gaussianDecay α t` for `t/2 ⩽ T ⩽ t`, `α ⩾ 0`. -/
theorem gaussianDecay_le_of_half_le {α t T : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (hT1 : t / 2 ≤ T)
    (hT2 : T ≤ t) (v : Vec d) :
    gaussianDecay α T v ≤ (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * gaussianDecay α t v := by
  have hS : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hT : 0 < T := by linarith
  have hd0 : -(d : ℝ) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h1 : T ^ (-(d : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < t / 2) hT1 hd0
    rw [show t / 2 = (1 / 2 : ℝ) * t by ring, Real.mul_rpow (by norm_num) ht.le] at this
    exact this
  have h2 : Real.exp (-(α * euclideanSq v) / (4 * T)) ≤
      Real.exp (-(α * euclideanSq v) / (4 * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg hα hS) (by positivity) (by linarith)
  unfold gaussianDecay
  calc T ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq v) / (4 * T))
      ≤ ((1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(α * euclideanSq v) / (4 * t)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `t^{−a} ⩽ c` for `t ⩾ c^{−1/a}`, `a, c > 0`. -/
theorem rpow_neg_le_of_le {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : c ^ (-1 / a) ≤ t) :
    t ^ (-a) ≤ c := by
  have h0 : 0 < c ^ (-1 / a) := Real.rpow_pos_of_pos hc _
  have h := Real.rpow_le_rpow_of_nonpos h0 ht (by linarith : -a ≤ 0)
  rwa [← Real.rpow_mul hc.le, show -1 / a * -a = 1 by field_simp, Real.rpow_one] at h

/-- `t^b ⩾ 2` for `t ⩾ 2^{1/b}`, `b > 0`. -/
theorem two_le_rpow_of_le {b t : ℝ} (hb : 0 < b) (ht : (2 : ℝ) ^ (1 / b) ≤ t) : 2 ≤ t ^ b := by
  have h0 : 0 ≤ (2 : ℝ) ^ (1 / b) := Real.rpow_nonneg (by norm_num) _
  have h := Real.rpow_le_rpow h0 ht hb.le
  rwa [← Real.rpow_mul (by norm_num), show 1 / b * b = 1 by field_simp, Real.rpow_one] at h

/-! ## The rate of term 1 -/

/-- **The exponents of term 1**: for `t ⩾ 1`, `τ = t · t^{−2η}`, `t/2 ⩽ T`, `η(d + 2) = κ/2`,
`κ' = κ/2`,
`τ^{−d/4} T^{−d/4−κ'/2} ⩽ (1/2)^{−d/4−κ'/2} t^{−η} t^{−d/2}`. -/
theorem rpow_mul_rpow_le_term1 {κ κ' η t T : ℝ} (hd : 2 ≤ (d : ℝ)) (hκ : 0 < κ)
    (hκ' : κ' = κ / 2) (hηd : η * ((d : ℝ) + 2) = κ / 2) (ht : 1 ≤ t) (hT : t / 2 ≤ T) :
    (t * t ^ (-2 * η)) ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ' / 2) ≤
      (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) * t ^ (-η) * t ^ (-(d : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  have he : -(d : ℝ) / 4 - κ' / 2 ≤ 0 := by rw [hκ']; linarith
  have hT' : T ^ (-(d : ℝ) / 4 - κ' / 2) ≤
      (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) * t ^ (-(d : ℝ) / 4 - κ' / 2) := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < t / 2) hT he
    rw [show t / 2 = (1 / 2 : ℝ) * t by ring, Real.mul_rpow (by norm_num) ht0.le] at this
    exact this
  have hτ : (t * t ^ (-2 * η)) ^ (-(d : ℝ) / 4) = t ^ (-(d : ℝ) / 4 + η * d / 2) := by
    rw [Real.mul_rpow ht0.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0]
    congr 1
    ring
  rw [hτ]
  have hexp : (-(d : ℝ) / 4 + η * d / 2) + (-(d : ℝ) / 4 - κ' / 2) ≤ -η + -(d : ℝ) / 2 := by
    rw [mul_add] at hηd
    rw [hκ']
    linarith
  have hc0 : 0 ≤ (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) := Real.rpow_nonneg (by norm_num) _
  calc t ^ (-(d : ℝ) / 4 + η * d / 2) * T ^ (-(d : ℝ) / 4 - κ' / 2)
      ≤ t ^ (-(d : ℝ) / 4 + η * d / 2) *
          ((1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) * t ^ (-(d : ℝ) / 4 - κ' / 2)) :=
        mul_le_mul_of_nonneg_left hT' (Real.rpow_nonneg ht0.le _)
    _ = (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) *
          t ^ ((-(d : ℝ) / 4 + η * d / 2) + (-(d : ℝ) / 4 - κ' / 2)) := by
        rw [Real.rpow_add ht0 (-(d : ℝ) / 4 + η * d / 2) (-(d : ℝ) / 4 - κ' / 2)]
        ring
    _ ≤ (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) * t ^ (-η + -(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hexp) hc0
    _ = _ := by
        rw [Real.rpow_add ht0 (-η) (-(d : ℝ) / 2)]
        ring

/-! ## `|P − P̄|` -/

/-- **(8.70), the bound of `|P − P̄|`** (Theorem 8.20, Step 2, erratum 8.20-x, fill (c)),
deterministic form: under the hypotheses of `theorem_8_20_L2_of_scale`, for `X² ⩽ t^{1−κ}`,
`κ = θ/(2(d + 2))`, and every `x`,
`|P(t, x, y) − P̄(t, x − y)| ⩽ C t^{−κ/(2(d + 2))} t^{−d/2} exp(−α|x − y|²/(4t))`. -/
theorem theorem_8_20_abs_sub_le_of_scale (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (θ : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹) (CA CG CE : ℝ → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      HomogenizedMatrixBounds aBar Λ →
      ∀ (cd : CorrectorData a aBar) (P : ℝ → Vec d → Vec d → ℝ)
        (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      HasGreenSemigroupProperty P → IsNashAronsonBounded Λ P CA →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ Xf : Vec d → ℝ, (∀ z w : Vec d, Xf z ≤ Xf w + euclideanNorm (z - w)) →
      GreenGradientDecayAbove Λ DP Xf CG →
      ∀ (y : Vec d) (X : ℝ), 1 ≤ X → 0 ≤ Xf y → Xf y ≤ X →
      CorrectorOscillationAbove cd.φ y X θ K → CorrectorL2Above cd.φ y X θ K →
      FluxCorrectorL2Above cd.S y X θ K →
      ∀ t : ℝ, 0 < t → X ^ 2 ≤ t ^ (1 - theorem820SplitExponent d θ) → ∀ x : Vec d,
        |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
          C * t ^ (-(theorem820SplitExponent d θ / (2 * ((d : ℝ) + 2)))) *
            gaussianDecay α t (x - y) := by
  set κ := theorem820SplitExponent d θ with hκ
  set κ' := theorem820SplitExponent d (θ / 2) with hκ'
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hκ0 : 0 < κ := div_pos hθ (by linarith)
  have hκκ' : κ' = κ / 2 := by
    rw [hκ', hκ, theorem820SplitExponent, theorem820SplitExponent]
    ring
  have hκ1 : κ ≤ 1 := by
    rw [hκ, theorem820SplitExponent, div_le_one (by linarith)]
    linarith
  set η := κ / (2 * ((d : ℝ) + 2)) with hη
  have hη0 : 0 < η := div_pos hκ0 (by linarith)
  have hηd : η * ((d : ℝ) + 2) = κ / 2 := by
    rw [hη, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  -- the constants
  set a₀ := (α + Λ⁻¹) / 2 with ha₀
  have hαa : α < a₀ := by linarith
  have ha₀Λ : a₀ < Λ⁻¹ := by linarith
  have ha₀ : 0 < a₀ := by linarith
  obtain ⟨Cb, hCb, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ)
    ⟨ha₀, ha₀Λ⟩
  obtain ⟨C₁, hC₁, h1⟩ := theorem_8_20_first_term_of_scale h822 h825 d Λ hd (θ / 2)
    (by linarith) (by linarith) α hα hαΛ CA CG CE (max K 0)
  obtain ⟨C₂, ρ₀, hC₂, hρ₀, h2⟩ := theorem_8_20_second_term d Λ α hα hαΛ CA
  set m := min (1 / 2 : ℝ) (ρ₀ / 2) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  set t₀ := max 1 (max (m ^ (-1 / (2 * η))) ((2 : ℝ) ^ (1 / (κ / 2)))) with ht₀
  have ht₀1 : 1 ≤ t₀ := le_max_left _ _
  set Ck := max (CA a₀) 0 + Cb with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set c₁ := (1 / 2 : ℝ) ^ (-(d : ℝ) / 4 - κ' / 2) with hc₁
  set c₂ := (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) with hc₂
  have hc₁0 : 0 ≤ c₁ := Real.rpow_nonneg (by norm_num) _
  have hc₂0 : 0 ≤ c₂ := Real.rpow_nonneg (by norm_num) _
  set Cs := Ck * t₀ ^ η with hCs
  have hCs0 : 0 ≤ Cs := mul_nonneg hCk0 (Real.rpow_nonneg (by linarith) _)
  refine ⟨Cs + (C₁ * c₁ + C₂ * Real.sqrt 2 * c₂) + 1, by positivity, ?_⟩
  intro a aBar hsymm hbd cd P DP DyP hP hgrad hsemi hNA hGE Xf hXf hGD y X hX hXf0 hXfX hosc hL2
    hflux t ht hXt x
  have hg := gaussianDecay_nonneg (α := α) ht (x - y)
  have htη : 0 ≤ t ^ (-η) := Real.rpow_nonneg ht.le _
  -- the crude bound `|P − P̄| ⩽ Ck gaussianDecay α t`
  have hcrude : ∀ s : ℝ, 0 < s → ∀ u v : Vec d,
      |P s u v - homogenizedHeatKernel aBar s (u - v)| ≤ Ck * gaussianDecay α s (u - v) := by
    intro s hs u v
    have hNA' := hNA a₀ ha₀ ha₀Λ s hs u v
    have hb' := hb aBar hsymm hbd s hs (u - v)
    have hga := gaussianDecay_nonneg (α := a₀) hs (u - v)
    have hanti := gaussianDecay_anti (d := d) hαa.le hs (u - v)
    calc |P s u v - homogenizedHeatKernel aBar s (u - v)|
        ≤ |P s u v| + |homogenizedHeatKernel aBar s (u - v)| := abs_sub _ _
      _ ≤ max (CA a₀) 0 * gaussianDecay a₀ s (u - v) + Cb * gaussianDecay a₀ s (u - v) := by
          rw [abs_of_nonneg hb'.1]
          exact add_le_add (hNA'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hga)) hb'.2
      _ = Ck * gaussianDecay a₀ s (u - v) := by rw [hCk]; ring
      _ ≤ Ck * gaussianDecay α s (u - v) := mul_le_mul_of_nonneg_left hanti hCk0
  have hfinal : ∀ B : ℝ, 0 ≤ B → B ≤ Cs + (C₁ * c₁ + C₂ * Real.sqrt 2 * c₂) + 1 →
      B * t ^ (-η) * gaussianDecay α t (x - y) ≤
        (Cs + (C₁ * c₁ + C₂ * Real.sqrt 2 * c₂) + 1) * t ^ (-η) * gaussianDecay α t (x - y) :=
    fun B _ hB => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB htη) hg
  rcases lt_or_ge t t₀ with hsmall | hlarge
  · -- small times
    have h1t : 1 ≤ t₀ ^ η * t ^ (-η) := by
      have h := Real.rpow_le_rpow_of_nonpos ht hsmall.le (by linarith : -η ≤ 0)
      have he : t₀ ^ η * t₀ ^ (-η) = 1 := by
        rw [Real.rpow_neg (by linarith), mul_inv_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne']
      calc (1 : ℝ) = t₀ ^ η * t₀ ^ (-η) := he.symm
        _ ≤ t₀ ^ η * t ^ (-η) :=
            mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by linarith) _)
    refine (hcrude t ht x y).trans ?_
    have hmid : 0 ≤ C₁ * c₁ + C₂ * Real.sqrt 2 * c₂ := by positivity
    refine le_trans ?_ (hfinal Cs hCs0 (by linarith))
    calc Ck * gaussianDecay α t (x - y) = Ck * 1 * gaussianDecay α t (x - y) := by ring
      _ ≤ Ck * (t₀ ^ η * t ^ (-η)) * gaussianDecay α t (x - y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1t hCk0) hg
      _ = Cs * t ^ (-η) * gaussianDecay α t (x - y) := by rw [hCs]; ring
  -- large times: the split at `τ = t · t^{−2η}`
  have ht1 : 1 ≤ t := ht₀1.trans hlarge
  have hneg : t ^ (-(2 * η)) ≤ m :=
    rpow_neg_le_of_le (by linarith) hm0 ((le_max_left _ _).trans ((le_max_right _ _).trans hlarge))
  have hκ2 : 2 ≤ t ^ (κ / 2) :=
    two_le_rpow_of_le (by linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  rw [show -(2 * η) = -2 * η by ring] at hneg
  set τ := t * t ^ (-2 * η) with hτ
  set T := t - τ with hT
  have hpow0 : 0 < t ^ (-2 * η) := Real.rpow_pos_of_pos ht _
  have hτ0 : 0 < τ := mul_pos ht hpow0
  have hτ2 : τ ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_left (hneg.trans (min_le_left _ _)) ht.le
    rw [hτ]
    linarith
  have hT2 : t / 2 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hτT : τ ≤ T := by linarith
  have hτρ : τ ≤ ρ₀ * T := by
    have := mul_le_mul_of_nonneg_left (hneg.trans (min_le_right _ _)) ht.le
    have h' : ρ₀ * (t / 2) ≤ ρ₀ * T := mul_le_mul_of_nonneg_left hT2 hρ₀.le
    rw [hτ]
    linarith
  have htT : τ + T = t := by rw [hT]; ring
  -- the scale at the time `T`
  have hXT : X ^ 2 ≤ T ^ (1 - κ') := by
    have hκ'1 : 0 ≤ 1 - κ' := by rw [hκκ']; linarith
    have hA : (t / 2) ^ (1 - κ') ≤ T ^ (1 - κ') :=
      Real.rpow_le_rpow (by positivity) hT2 hκ'1
    have hB : t ^ (1 - κ) ≤ (t / 2) ^ (1 - κ') := by
      rw [show t / 2 = (1 / 2 : ℝ) * t by ring, Real.mul_rpow (by norm_num) ht.le]
      have hh : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - κ') := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (by linarith : 1 - κ' ≤ 1)
        rwa [Real.rpow_one] at this
      have hsplit : t ^ (1 - κ') = t ^ (1 - κ) * t ^ (κ / 2) := by
        rw [← Real.rpow_add ht, hκκ']
        congr 1
        ring
      rw [hsplit]
      have h0 : 0 ≤ t ^ (1 - κ) := Real.rpow_nonneg ht.le _
      have hpB : 1 ≤ (1 / 2 : ℝ) ^ (1 - κ') * t ^ (κ / 2) := by
        have := mul_le_mul hh hκ2 (by norm_num) (le_trans (by norm_num) hh)
        linarith
      have := mul_le_mul_of_nonneg_left hpB h0
      calc t ^ (1 - κ) = t ^ (1 - κ) * 1 := (mul_one _).symm
        _ ≤ t ^ (1 - κ) * ((1 / 2 : ℝ) ^ (1 - κ') * t ^ (κ / 2)) := this
        _ = (1 / 2 : ℝ) ^ (1 - κ') * (t ^ (1 - κ) * t ^ (κ / 2)) := by ring
    linarith
  -- the semigroup identities
  obtain ⟨hint1, hsg⟩ := hsemi τ T hτ0 hT0 x y
  have hPbar := integral_homogenizedHeatKernel_mul hsymm hbd hτ0 hT0 x y
  rw [htT] at hsg hPbar
  have hPc : Continuous fun z => P τ x z := by
    exact hP.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z : Vec d =>
        (⟨hτ0, mem_univ _⟩ : (τ, x, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d × Vec d))))
  have hPi : Integrable fun z => P τ x z := by
    refine (((integrable_gaussianDecay_g9 ha₀ hτ0).comp_sub_right x).const_mul
      (max (CA a₀) 0)).mono' hPc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h1' := hNA a₀ ha₀ ha₀Λ τ hτ0 x z
    have hsq : euclideanSq (x - z) = euclideanSq (z - x) := by
      unfold euclideanSq dot
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      ring
    have hsym : gaussianDecay a₀ τ (x - z) = gaussianDecay a₀ τ (z - x) := by
      unfold gaussianDecay
      rw [hsq]
    rw [Real.norm_eq_abs, ← hsym]
    exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianDecay_nonneg hτ0 _))
  have hbound : ∀ z, ‖homogenizedHeatKernel aBar T (z - y)‖ ≤ Cb * T ^ (-(d : ℝ) / 2) := by
    intro z
    have hb' := hb aBar hsymm hbd T hT0 (z - y)
    rw [Real.norm_eq_abs, abs_of_nonneg hb'.1]
    refine hb'.2.trans (mul_le_mul_of_nonneg_left ?_ hCb)
    unfold gaussianDecay
    refine mul_le_of_le_one_right (Real.rpow_nonneg hT0.le _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ euclideanSq (z - y) := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have : 0 ≤ a₀ * euclideanSq (z - y) := mul_nonneg ha₀.le this
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg this (by positivity))
  have hgc : Continuous fun z => homogenizedHeatKernel aBar T (z - y) :=
    (continuous_homogenizedHeatKernel_g9 aBar T).comp (continuous_id.sub continuous_const)
  have hint2 : Integrable fun z => P τ x z * homogenizedHeatKernel aBar T (z - y) :=
    hPi.mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hbound)
  have hint3 : Integrable fun z =>
      homogenizedHeatKernel aBar τ (x - z) * homogenizedHeatKernel aBar T (z - y) :=
    ((integrable_homogenizedHeatKernel hsymm hbd hτ0).comp_sub_left x).mul_bdd
      hgc.aestronglyMeasurable (Eventually.of_forall hbound)
  have hsplit : P t x y - homogenizedHeatKernel aBar t (x - y) =
      (∫ z, (P T z y - homogenizedHeatKernel aBar T (z - y)) * P τ x z) +
        ∫ z, (P τ x z - homogenizedHeatKernel aBar τ (x - z)) *
          homogenizedHeatKernel aBar T (z - y) := by
    rw [hsg, ← hPbar]
    have e1 : (fun z => (P T z y - homogenizedHeatKernel aBar T (z - y)) * P τ x z) =
        fun z => P τ x z * P T z y - P τ x z * homogenizedHeatKernel aBar T (z - y) := by
      funext z
      ring
    have e2 : (fun z => (P τ x z - homogenizedHeatKernel aBar τ (x - z)) *
        homogenizedHeatKernel aBar T (z - y)) = fun z =>
          P τ x z * homogenizedHeatKernel aBar T (z - y) -
            homogenizedHeatKernel aBar τ (x - z) * homogenizedHeatKernel aBar T (z - y) := by
      funext z
      ring
    rw [e1, e2, integral_sub hint1 hint2, integral_sub hint2 hint3]
    ring
  -- the two terms
  have hI1 := h1 a aBar hsymm hbd cd P DP DyP hP hgrad hsemi hNA hGE Xf hXf hGD y X hX hXf0 hXfX
    (hosc.mono hX (by linarith)) (hL2.mono hX (by linarith)) (hflux.mono hX (by linarith))
    τ T hτ0 hτT hXT x
  rw [htT] at hI1
  have hI2 := h2 a aBar hsymm hbd P DP DyP hP hNA τ T hτ0 hT0 hτρ x y
  -- the rates
  have hr1 : C₁ * τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ' / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) ≤
        C₁ * c₁ * t ^ (-η) * gaussianDecay α t (x - y) := by
    have hr := rpow_mul_rpow_le_term1 (d := d) hd2 hκ0 hκκ' hηd ht1 hT2
    have hE := (Real.exp_pos (-(α * euclideanSq (x - y)) / (4 * t))).le
    calc C₁ * τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ' / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * t))
        = C₁ * (τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ' / 2)) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := by ring
      _ ≤ C₁ * (c₁ * t ^ (-η) * t ^ (-(d : ℝ) / 2)) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := by
          gcongr
      _ = C₁ * c₁ * t ^ (-η) * gaussianDecay α t (x - y) := by
          unfold gaussianDecay
          ring
  have hr2 : C₂ * (Real.sqrt τ / Real.sqrt T) * gaussianDecay α T (x - y) ≤
      C₂ * Real.sqrt 2 * c₂ * t ^ (-η) * gaussianDecay α t (x - y) := by
    have hq : Real.sqrt τ / Real.sqrt T ≤ Real.sqrt 2 * t ^ (-η) := by
      have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
      rw [div_le_iff₀ hsT]
      have hsq : Real.sqrt (t ^ (-2 * η)) = t ^ (-η) := by
        rw [show -2 * η = -η * 2 by ring, Real.rpow_mul ht.le, Real.rpow_two,
          Real.sqrt_sq (Real.rpow_nonneg ht.le _)]
      have hle : τ ≤ 2 * t ^ (-2 * η) * T := by
        have := mul_le_mul_of_nonneg_left hT2 hpow0.le
        rw [hτ]
        linarith
      calc Real.sqrt τ ≤ Real.sqrt (2 * t ^ (-2 * η) * T) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 2 * t ^ (-η) * Real.sqrt T := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * t ^ (-2 * η)) T,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (t ^ (-2 * η)), hsq]
    have hgT := gaussianDecay_le_of_half_le (d := d) hα.le ht hT2 (by linarith) (x - y)
    have hq0 : 0 ≤ Real.sqrt τ / Real.sqrt T := by positivity
    have hgT0 := gaussianDecay_nonneg (α := α) hT0 (x - y)
    calc C₂ * (Real.sqrt τ / Real.sqrt T) * gaussianDecay α T (x - y)
        ≤ C₂ * (Real.sqrt 2 * t ^ (-η)) * (c₂ * gaussianDecay α t (x - y)) := by
          gcongr
      _ = C₂ * Real.sqrt 2 * c₂ * t ^ (-η) * gaussianDecay α t (x - y) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine le_trans ?_ (hfinal (C₁ * c₁ + C₂ * Real.sqrt 2 * c₂) (by positivity) (by linarith))
  calc |∫ z, (P T z y - homogenizedHeatKernel aBar T (z - y)) * P τ x z| +
        |∫ z, (P τ x z - homogenizedHeatKernel aBar τ (x - z)) *
          homogenizedHeatKernel aBar T (z - y)|
      ≤ C₁ * c₁ * t ^ (-η) * gaussianDecay α t (x - y) +
          C₂ * Real.sqrt 2 * c₂ * t ^ (-η) * gaussianDecay α t (x - y) :=
        add_le_add (hI1.trans hr1) (hI2.trans hr2)
    _ = (C₁ * c₁ + C₂ * Real.sqrt 2 * c₂) * t ^ (-η) * gaussianDecay α t (x - y) := by ring

/-! ## `|H − P̄|` at every point -/

/-- An almost everywhere inequality between continuous functions holds everywhere (Lebesgue
measure charges every nonempty open set). -/
theorem le_of_ae_le_of_continuous {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ z, f z ≤ g z) (z : Vec d) : f z ≤ g z := by
  by_contra hz
  rw [not_le] at hz
  have hU : IsOpen {w | g w < f w} := isOpen_lt hg hf
  have h0 : volume {w | g w < f w} = 0 := by
    rw [ae_iff] at h
    simpa only [not_le] using h
  have hE := (hU.measure_eq_zero_iff volume).1 h0
  have hz' : z ∈ {w | g w < f w} := hz
  rw [hE] at hz'
  exact hz'

private theorem continuous_euclideanNorm_asm : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm
  exact Real.continuous_sqrt.comp continuous_euclideanSq_g9

/-- **`|H − P̄|` at every point** (Theorem 8.20, Step 2, the first term of (8.70) from `|P − P̄|`;
(8.82) of Lemma 8.23 at the time `t`): for `d ≥ 2`, `θ ∈ [0, 1]`, `α ∈ (0, Λ⁻¹)` and `K` of
(3.94) there is `C` such that, for `aBar` and correctors `φ_{e_k}` continuous and satisfying (3.94)
at `y` above the scale `X`, and `t > 0` with `X ⩽ √t`, the heat averages of the correctors at
`(t, y)` exist and, for every `x`,
`|H(t, x, y) − P̄(t, x − y)| ⩽ C t^{−θ/2} t^{−d/2} exp(−α|x − y|²/(4t))`.
Filled gap: the almost everywhere bound (8.82) holds at every point for continuous correctors
(`le_of_ae_le_of_continuous`). -/
theorem theorem_8_20_H_sub_le (d : ℕ) (Λ : ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (α : ℝ) (hα : 0 < α)
    (hαΛ : α < Λ⁻¹) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (aBar : Mat d), aBar.transpose = aBar → HomogenizedMatrixBounds aBar Λ →
      ∀ (φ : Vec d → Vec d → ℝ), (∀ k : Fin d, Continuous (φ (unitVector k))) →
      ∀ (y : Vec d) (X : ℝ), CorrectorOscillationAbove φ y X θ K →
      ∀ t : ℝ, 0 < t → X ≤ Real.sqrt t →
        (∀ k : Fin d, HasHeatAverage (φ (unitVector k)) t y) ∧
        ∀ x : Vec d, |greenTwoScaleExpansion aBar φ t x y - homogenizedHeatKernel aBar t (x - y)| ≤
          C * t ^ (-θ / 2) * gaussianDecay α t (x - y) := by
  set α₂ := (α + Λ⁻¹) / 2 with hα₂
  have hα₂Λ : α₂ < Λ⁻¹ := by linarith
  have hα₂ : 0 < α₂ := by linarith
  obtain ⟨CD, hCD, hD⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) ⟨hα₂, hα₂Λ⟩
  set ε := (α₂ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set A₀ := 2 * |K| * (1 + correctorHeatAverageConst d) with hA₀
  have hA₀0 : 0 ≤ A₀ := by
    have := correctorHeatAverageConst_nonneg (d := d)
    positivity
  set C := (d : ℝ) * (A₀ * CD * (1 + 1 / (4 * ε))) + 1 with hC
  refine ⟨C, by positivity, ?_⟩
  intro aBar hsymm hbd φ hφc y X hosc t ht hXt
  have hk := fun k => hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ hosc ht hXt k
  refine ⟨fun k => (hk k).1, fun x => ?_⟩
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  -- (8.82) at every point
  have hx : ∀ k : Fin d, |φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y| ≤
      A₀ * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) := by
    intro k
    refine le_of_ae_le_of_continuous (f := fun z =>
      |φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y|)
      (g := fun z => A₀ * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (z - y) / Real.sqrt t))
      ((hφc k).sub continuous_const).abs ?_ (hk k).2 x
    exact continuous_const.mul (continuous_const.add
      ((continuous_euclideanNorm_asm.comp (continuous_id.sub continuous_const)).div_const _))
  have hrθ : Real.sqrt t ^ (-θ) = t ^ (-θ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hr1 : Real.sqrt t ^ (1 - θ) = Real.sqrt t * Real.sqrt t ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  have habs := one_add_mul_gaussianDecay_le (d := d) (β := α₂) hε0 ht (x - y)
  rw [show α₂ - 4 * ε = α by rw [hε]; ring] at habs
  have hterm : ∀ k : Fin d, |(φ (unitVector k) x -
      heatKernelConvolution t (φ (unitVector k)) y) *
        coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| ≤
      A₀ * CD * (1 + 1 / (4 * ε)) * t ^ (-θ / 2) * gaussianDecay α t (x - y) := by
    intro k
    have hDk := hD aBar hsymm hbd t ht (x - y) k
    have hu : 0 ≤ 1 + euclideanNorm (x - y) / Real.sqrt t := by
      have : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
      positivity
    have hrθ0 : 0 ≤ Real.sqrt t ^ (-θ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hg2 := gaussianDecay_nonneg (α := α₂) ht (x - y)
    rw [abs_mul]
    calc |φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y| *
          |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|
        ≤ (A₀ * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (x - y) / Real.sqrt t)) *
          |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| :=
          mul_le_mul_of_nonneg_right (hx k) (abs_nonneg _)
      _ = A₀ * Real.sqrt t ^ (-θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) *
          (Real.sqrt t * |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|) := by
          rw [hr1]; ring
      _ ≤ A₀ * Real.sqrt t ^ (-θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) *
          (CD * gaussianDecay α₂ t (x - y)) := by gcongr
      _ = A₀ * CD * Real.sqrt t ^ (-θ) *
          ((1 + euclideanNorm (x - y) / Real.sqrt t) * gaussianDecay α₂ t (x - y)) := by ring
      _ ≤ A₀ * CD * Real.sqrt t ^ (-θ) * ((1 + 1 / (4 * ε)) * gaussianDecay α t (x - y)) := by
          gcongr
      _ = A₀ * CD * (1 + 1 / (4 * ε)) * t ^ (-θ / 2) * gaussianDecay α t (x - y) := by
          rw [hrθ]; ring
  have hHP : greenTwoScaleExpansion aBar φ t x y - homogenizedHeatKernel aBar t (x - y) =
      ∑ k : Fin d, (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
        coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) := by
    unfold greenTwoScaleExpansion
    ring
  rw [hHP]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg := gaussianDecay_nonneg (α := α) ht (x - y)
  have htθ : 0 ≤ t ^ (-θ / 2) := Real.rpow_nonneg ht.le _
  have hK0 : 0 ≤ A₀ * CD * (1 + 1 / (4 * ε)) := by positivity
  calc (d : ℝ) * (A₀ * CD * (1 + 1 / (4 * ε)) * t ^ (-θ / 2) * gaussianDecay α t (x - y))
      = ((d : ℝ) * (A₀ * CD * (1 + 1 / (4 * ε)))) * t ^ (-θ / 2) * gaussianDecay α t (x - y) := by
        ring
    _ ≤ C * t ^ (-θ / 2) * gaussianDecay α t (x - y) := by
        gcongr
        rw [hC]
        linarith

/-! ## (8.70) -/

/-- **(8.70) of Theorem 8.20, deterministic form** (Steps 1-2, erratum 8.20-x, fill (c)): under
the hypotheses of `theorem_8_20_L2_of_scale` and continuous correctors, for `X² ⩽ t^{1−κ}`,
`κ = θ/(2(d + 2))`, the heat averages of the correctors at `(t, y)` exist and, for every `x`,
`|H(t, x, y) − P(t, x, y)| + |P(t, x, y) − P̄(t, x − y)| ⩽ C t^{−κ/(2(d + 2))} t^{−d/2}
exp(−α|x − y|²/(4t))`; `|H − P| ⩽ |H − P̄| + |P − P̄|` (AKM 21262-21265). -/
theorem theorem_8_20_pointwise_of_scale (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (θ : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹) (CA CG CE : ℝ → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      HomogenizedMatrixBounds aBar Λ →
      ∀ (cd : CorrectorData a aBar) (P : ℝ → Vec d → Vec d → ℝ)
        (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      HasGreenSemigroupProperty P → IsNashAronsonBounded Λ P CA →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ Xf : Vec d → ℝ, (∀ z w : Vec d, Xf z ≤ Xf w + euclideanNorm (z - w)) →
      GreenGradientDecayAbove Λ DP Xf CG →
      (∀ k : Fin d, Continuous (cd.φ (unitVector k))) →
      ∀ (y : Vec d) (X : ℝ), 1 ≤ X → 0 ≤ Xf y → Xf y ≤ X →
      CorrectorOscillationAbove cd.φ y X θ K → CorrectorL2Above cd.φ y X θ K →
      FluxCorrectorL2Above cd.S y X θ K →
      ∀ t : ℝ, 0 < t → X ^ 2 ≤ t ^ (1 - theorem820SplitExponent d θ) →
        (∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y) ∧
        ∀ x : Vec d,
          |greenTwoScaleExpansion aBar cd.φ t x y - P t x y| +
            |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
          C * t ^ (-(theorem820SplitExponent d θ / (2 * ((d : ℝ) + 2)))) *
            gaussianDecay α t (x - y) := by
  set κ := theorem820SplitExponent d θ with hκ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκθ : κ / (2 * ((d : ℝ) + 2)) ≤ θ / 2 := by
    rw [hκ, theorem820SplitExponent, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (2 : ℝ) ≤ 2 * ((d : ℝ) + 2) * (2 * ((d : ℝ) + 2)) := by nlinarith
    exact mul_le_mul_of_nonneg_left h2 hθ.le
  have hκ1 : κ < 1 := by
    rw [hκ, theorem820SplitExponent, div_lt_one (by linarith)]
    linarith
  have hκ0 : 0 < κ := div_pos hθ (by linarith)
  obtain ⟨C₁, hC₁, hPP⟩ := theorem_8_20_abs_sub_le_of_scale h822 h825 d Λ hd θ hθ hθ1 α hα hαΛ
    CA CG CE K
  obtain ⟨C₂, hC₂, hH⟩ := theorem_8_20_H_sub_le d Λ θ hθ.le α hα hαΛ K
  refine ⟨2 * C₁ + C₂, by positivity, ?_⟩
  intro a aBar hsymm hbd cd P DP DyP hP hgrad hsemi hNA hGE Xf hXf hGD hφc y X hX hXf0 hXfX hosc
    hL2 hflux t ht hXt
  -- `t ⩾ 1` and `X ⩽ √t`
  have ht1 : 1 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ (1 - κ) < 1 := Real.rpow_lt_one ht.le h (by linarith)
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    linarith
  have hXs : X ≤ Real.sqrt t := by
    have h1 : t ^ (1 - κ) ≤ t := by
      have := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : 1 - κ ≤ 1)
      rwa [Real.rpow_one] at this
    rw [← Real.sqrt_sq (by linarith : 0 ≤ X)]
    exact Real.sqrt_le_sqrt (hXt.trans h1)
  obtain ⟨hHA, hHb⟩ := hH aBar hsymm hbd cd.φ hφc y X hosc t ht hXs
  refine ⟨hHA, fun x => ?_⟩
  have h1 := hPP a aBar hsymm hbd cd P DP DyP hP hgrad hsemi hNA hGE Xf hXf hGD y X hX hXf0 hXfX
    hosc hL2 hflux t ht hXt x
  have h2 := hHb x
  have hg := gaussianDecay_nonneg (α := α) ht (x - y)
  have hrate : t ^ (-θ / 2) ≤ t ^ (-(κ / (2 * ((d : ℝ) + 2)))) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hHP : |greenTwoScaleExpansion aBar cd.φ t x y - P t x y| ≤
      |greenTwoScaleExpansion aBar cd.φ t x y - homogenizedHeatKernel aBar t (x - y)| +
        |P t x y - homogenizedHeatKernel aBar t (x - y)| := by
    have := abs_sub_le (greenTwoScaleExpansion aBar cd.φ t x y)
      (homogenizedHeatKernel aBar t (x - y)) (P t x y)
    rwa [abs_sub_comm (homogenizedHeatKernel aBar t (x - y)) (P t x y)] at this
  have h2' : C₂ * t ^ (-θ / 2) * gaussianDecay α t (x - y) ≤
      C₂ * t ^ (-(κ / (2 * ((d : ℝ) + 2)))) * gaussianDecay α t (x - y) := by gcongr
  calc |greenTwoScaleExpansion aBar cd.φ t x y - P t x y| +
        |P t x y - homogenizedHeatKernel aBar t (x - y)|
      ≤ C₂ * t ^ (-(κ / (2 * ((d : ℝ) + 2)))) * gaussianDecay α t (x - y) +
          2 * (C₁ * t ^ (-(κ / (2 * ((d : ℝ) + 2)))) * gaussianDecay α t (x - y)) := by linarith
    _ = (2 * C₁ + C₂) * t ^ (-(κ / (2 * ((d : ℝ) + 2)))) * gaussianDecay α t (x - y) := by ring

end QSH
