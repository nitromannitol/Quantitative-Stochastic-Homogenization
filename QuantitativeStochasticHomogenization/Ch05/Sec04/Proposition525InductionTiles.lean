import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionStepOne
import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionTiling

/-!
# Proposition 5.25: one tile of the decompositions (5.111) and (5.116)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Steps 2 and 3. A cube `□_R` of the larger scale is cut into tiles
`□_ρ(z)` with `r₀ ≤ ρ` close to `r₀`; on each tile, the trimmed integral at the heat scale `t` of
the larger cube is compared with the block `r₀^{-d/2} ∫_{□_{r₀}(z)} J̄₁^{(δ)}(·, r₀^{η₁})` of the
smaller scale:

`ρ^{-d/2} ∫_{□̃_ρ(z)} J̄₁(t) - r₀^{-d/2} ∫_{□_{r₀}(z)} J̄₁(r₀^{η₁})
  = ρ^{-d/2} ∫_{□_ρ(z) \ □_{r₀}(z)} J̄₁(t) - ρ^{-d/2} ∫_{□_ρ(z) \ □̃_ρ(z)} J̄₁(t)
    - (1 - (r₀/ρ)^{d/2}) r₀^{-d/2} ∫_{□_{r₀}(z)} J̄₁(t)
    + r₀^{-d/2} (∫_{□_{r₀}(z)} J̄₁(t) - ∫_{□_{r₀}(z)} J̄₁(r₀^{η₁}))`.

The two frames are small by Lemma 5.29 (ii) ((5.113)), the third term by Lemma 5.29 (i) and the
closeness of `ρ` to `r₀`, and the last by Lemma 5.29 (iii) (the change of the heat scale).

* `exists_osBound_abs_comboIntegral_cube`: Lemma 5.29 (i) for the combination;
* `exists_osBound_abs_comboIntegral_change`: Lemma 5.29 (iii) for the combination;
* `exists_smallCentered_tile`: the comparison on one tile.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

section Basic

variable (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
  (W : LocalizedFamily d Λ δ γ α σ θ C₀)
include hΛ hσ hθ hC₀

private theorem integrable_comboIntegral (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {S : Set (Vec d)}
    (hSm : MeasurableSet S) (hS : volume S < ⊤) :
    Integrable (comboIntegral P W t c p q S) P := by
  unfold comboIntegral
  exact integrable_finsetSum _ fun k _ =>
    (integrable_setIntegral_centeredJ1 hΛ hσ hθ hC₀ W P t (p k) (q k) hSm hS).const_mul _

theorem measurable_comboBlock (P : Measure (CoefficientField d Λ)) [SFinite P] (η : ℝ) {n : ℕ}
    (c : Fin n → ℝ) (p q : Fin n → Vec d) (r : ℝ) (z : Vec d) :
    Measurable (comboBlock P W η c p q r z) :=
  (measurable_comboIntegral hΛ hσ hθ hC₀ W P (r ^ η) c p q (measurableSet_cube z r)).const_mul _

private theorem integrable_comboBlock (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (η : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (r : ℝ) (z : Vec d) :
    Integrable (comboBlock P W η c p q r z) P :=
  (integrable_comboIntegral hΛ hσ hθ hC₀ W P (r ^ η) c p q (measurableSet_cube z r)
    (volume_cube_lt_top z r)).const_mul _

/-- The blocks are centered. -/
private theorem integral_comboBlock (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (η : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (r : ℝ) (z : Vec d) :
    ∫ a, comboBlock P W η c p q r z a ∂P = 0 := by
  unfold comboBlock
  rw [integral_const_mul, integral_comboIntegral hΛ hσ hθ hC₀ W P (r ^ η) c p q
    (measurableSet_cube z r) (volume_cube_lt_top z r), mul_zero]

end Basic

/-- `∫_{□_R(z)} J̄₁^{(δ)} = R^d` times the block of (5.90) with the weight `1`. -/
private theorem setIntegral_cube_eq_centeredBlock (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ)
    (z : Vec d) {R : ℝ} (hR : 0 < R) :
    ∫ x in cube z R, centeredJ1 P W t p q a x =
      R ^ (d : ℝ) * centeredBlock P (familyJ1 W) a z R t (fun _ => 1) p q := by
  unfold centeredBlock
  rw [← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
  simp only [centeredJ1, one_mul]

/-- The normalized integral of the combination over a cube in terms of the blocks of (5.90). -/
private theorem rpow_neg_half_mul_comboIntegral_cube (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d)
    (a : CoefficientField d Λ) (z : Vec d) {R : ℝ} (hR : 0 < R) :
    R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R) a =
      ∑ k, c k * (R ^ ((d : ℝ) / 2) *
        centeredBlock P (familyJ1 W) a z R t (fun _ => 1) (p k) (q k)) := by
  unfold comboIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_cube_eq_centeredBlock P W t (p k) (q k) a z hR]
  have e : R ^ (-(d : ℝ) / 2) * R ^ (d : ℝ) = R ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [← e]
  ring

/-- `R^{d/2} (C R^{-d/2}) = C`. -/
private lemma rpow_half_mul_rpow_neg_half' {R : ℝ} (hR : 0 < R) (C : ℝ) :
    R ^ ((d : ℝ) / 2) * (C * R ^ (-(d : ℝ) / 2)) = C := by
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hR.le, mul_left_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', mul_one]

/-- `R^{d/2} (C R^{-d/2 - ε}) = C R^{-ε}`. -/
private lemma rpow_half_mul_rpow_sub {R : ℝ} (hR : 0 < R) (C x : ℝ) :
    R ^ ((d : ℝ) / 2) * (C * R ^ (-(d : ℝ) / 2 - x)) = C * R ^ (-x) := by
  rw [show -(d : ℝ) / 2 - x = -((d : ℝ) / 2) + -x by ring, Real.rpow_add hR,
    Real.rpow_neg hR.le ((d : ℝ) / 2), mul_left_comm,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']

/-- **Lemma 5.29 (i) for the combination**: for `R^{η} ≤ t ≤ R`,
`|R^{-d/2} ∫_{□_R(z)} ∑ₖ cₖ J̄₁^{(δ)}(·, t, pₖ, qₖ)| ≤ O_s((n + 1) C)`. -/
theorem exists_osBound_abs_comboIntegral_cube {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ R t : ℝ, 1 ≤ R → 2 ≤ t → R ^ η ≤ t → t ≤ R → ∀ z : Vec d,
      OsBound P (fun a => |R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R) a|) s
        ((n + 1) * C) := by
  obtain ⟨C, hC, hB⟩ := blockCLT_holds d hd Λ s δ γ η hΛ hw α σ θ C₀ C' hc
  refine ⟨C, hC, fun P hP W hW n c p q hc1 hp hq R t hR ht ht1 ht2 z => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hs1 : 1 < s := hw.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hR0 : 0 < R := by linarith
  have hpos := Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2)
  have hk : ∀ k, OsBound P (fun a => |R ^ ((d : ℝ) / 2) *
      centeredBlock P (familyJ1 W) a z R t (fun _ => 1) (p k) (q k)|) s C := by
    intro k
    have h := (hB P hP W hW R t hR ht ht1 ht2 z (p k) (q k) (hp k) (hq k) (fun _ => 1)
      measurable_const (fun _ => by norm_num)).const_mul hpos
    rw [rpow_half_mul_rpow_neg_half' hR0] at h
    simpa only [abs_mul, abs_of_pos hpos] using h
  have hXm : Measurable fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R) a :=
    (measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q (measurableSet_cube z R)).const_mul _
  exact osBound_abs_sum_mul (P := P) hs1.le hC hc1 hk hXm
    (fun a => rpow_neg_half_mul_comboIntegral_cube P W t c p q a z hR0)

/-- **Lemma 5.29 (iii) for the combination**: for `η ≤ b < 1` and `R^{η} ≤ t ≤ R^{b}`, changing the
heat scale of the block from `R^{η}` to `t` costs `O_s((n + 1) C R^{-ε})`. -/
theorem exists_osBound_abs_comboIntegral_change {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {b : ℝ} (hb : η ≤ b) (hb1 : b < 1) {C' : ℝ}
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ R t : ℝ, 1 ≤ R → 2 ≤ R ^ η → R ^ η ≤ t → t ≤ R ^ b → ∀ z : Vec d,
      OsBound P (fun a => |R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R) a -
        comboBlock P W η c p q R z a|) s ((n + 1) * (C * R ^ (-ε))) := by
  obtain ⟨ε, hε, hch⟩ := blockChange_holds d hd s δ γ η hw b hb hb1
  obtain ⟨C, hC, hB⟩ := hch Λ hΛ α σ θ C₀ C' hc
  refine ⟨C, ε, hC, hε, fun P hP W hW n c p q hc1 hp hq R t hR hR2 ht1 ht2 z => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hs1 : 1 < s := hw.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hR0 : 0 < R := by linarith
  have hpos := Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2)
  have hk : ∀ k, OsBound P (fun a => |R ^ ((d : ℝ) / 2) *
      (centeredBlock P (familyJ1 W) a z R t (fun _ => 1) (p k) (q k) -
        centeredBlock P (familyJ1 W) a z R (R ^ η) (fun _ => 1) (p k) (q k))|) s
      (C * R ^ (-ε)) := by
    intro k
    have h := (hB P hP W hW R t hR hR2 ht1 ht2 z (p k) (q k) (hp k) (hq k)).const_mul hpos
    rw [rpow_half_mul_rpow_sub hR0] at h
    simpa only [abs_mul, abs_of_pos hpos] using h
  have hXm : Measurable fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R) a -
      comboBlock P W η c p q R z a :=
    ((measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q
      (measurableSet_cube z R)).const_mul _).sub
      (measurable_comboBlock hΛ0 hσ' hθ' hC₀' W P η c p q R z)
  refine osBound_abs_sum_mul (P := P) hs1.le (by positivity) hc1 hk hXm fun a => ?_
  simp only [comboBlock]
  rw [rpow_neg_half_mul_comboIntegral_cube P W t c p q a z hR0,
    rpow_neg_half_mul_comboIntegral_cube P W (R ^ η) c p q a z hR0, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The negative of a small centered error.** -/
theorem SmallCentered.neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : SmallCentered P X s θ) : SmallCentered P (fun ω => -X ω) s θ :=
  ⟨h.2.1, by simpa only [neg_neg] using h.1, by rw [integral_neg, h.2.2, neg_zero]⟩

/-- `1 - (r₀/ρ)^{d/2} ≤ d (ρ - r₀)/r₀` for `0 < r₀ ≤ ρ`, by Bernoulli's inequality. -/
private theorem one_sub_div_rpow_le (hd : 2 ≤ d) {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ ≤ ρ) :
    0 ≤ 1 - (r₀ / ρ) ^ ((d : ℝ) / 2) ∧ 1 - (r₀ / ρ) ^ ((d : ℝ) / 2) ≤ d * ((ρ - r₀) / r₀) := by
  have hρ0 : 0 < ρ := hr₀.trans_le hρ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : 0 < r₀ / ρ := div_pos hr₀ hρ0
  have hx1 : r₀ / ρ ≤ 1 := (div_le_one hρ0).mpr hρ
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one hx0.le hx1 (by positivity)), ?_⟩
  have hb := one_add_mul_self_le_rpow_one_add (s := r₀ / ρ - 1) (by linarith)
    (p := (d : ℝ) / 2) (by linarith)
  rw [show 1 + (r₀ / ρ - 1) = r₀ / ρ by ring] at hb
  have e : 1 - r₀ / ρ = (ρ - r₀) / ρ := by rw [sub_div, div_self hρ0.ne']
  have h1 : (ρ - r₀) / ρ ≤ (ρ - r₀) / r₀ :=
    div_le_div_of_nonneg_left (by linarith) hr₀ hρ
  have h2 : 0 ≤ (ρ - r₀) / r₀ := div_nonneg (by linarith) hr₀.le
  rw [← e] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
  have h4 := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h2
  linarith

/-- `ρ^{-d/2} = (r₀/ρ)^{d/2} r₀^{-d/2}`. -/
private lemma rpow_neg_half_eq {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) :
    ρ ^ (-(d : ℝ) / 2) = (r₀ / ρ) ^ ((d : ℝ) / 2) * r₀ ^ (-(d : ℝ) / 2) := by
  have h1 := (Real.rpow_pos_of_pos hr₀ ((d : ℝ) / 2)).ne'
  have h2 := (Real.rpow_pos_of_pos hρ ((d : ℝ) / 2)).ne'
  rw [Real.div_rpow hr₀.le hρ.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hρ.le, Real.rpow_neg hr₀.le]
  field_simp

/-- **One tile of (5.111) and (5.116)**: for a tile `□_ρ(z)` with `r₀ ≤ ρ`, heat scale
`r₀^{η} ≤ t ≤ r₀^{b}` (`η ≤ b < 1`), trimming `2 trimWidth δ t ≤ ρ^{β_A}` and
`ρ - r₀ ≤ ρ^{β_B}`, the normalized trimmed integral at the heat scale `t` differs from the block
`r₀^{-d/2} ∫_{□_{r₀}(z)} J̄₁(r₀^{η})` by a small centered error. -/
theorem exists_smallCentered_tile {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {βA βB b : ℝ} (hβA0 : 0 ≤ βA) (hβA1 : βA ≤ 1) (hβB0 : 0 ≤ βB)
    (hβB1 : βB ≤ 1) (hb : η ≤ b) (hb1 : b < 1) {C' : ℝ}
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ r₀ ρ t : ℝ, 1 ≤ r₀ → 2 ≤ r₀ ^ η → r₀ ^ η ≤ t → t ≤ r₀ ^ b → r₀ ≤ ρ →
      ρ ^ (βA * η) ≤ t → t ≤ ρ ^ (βA / (1 + δ)) → 2 * trimWidth δ t ≤ ρ ^ βA →
      ρ ^ (βB * η) ≤ t → t ≤ ρ ^ (βB / (1 + δ)) → ρ - r₀ ≤ ρ ^ βB → ∀ z : Vec d,
      SmallCentered P (fun a => ρ ^ (-(d : ℝ) / 2) *
          comboIntegral P W t c p q (trimmedCube z ρ (trimWidth δ t)) a -
          comboBlock P W η c p q r₀ z a) s
        ((n + 1) * K * (ρ ^ (-((1 - βA) / 2)) + ρ ^ (-((1 - βB) / 2)) + r₀ ^ (-ε) +
          (ρ - r₀) / r₀)) := by
  obtain ⟨CA, hCA, hA⟩ := exists_smallCentered_comboIntegral_frame hd hΛ hw hβA0 hβA1 hc
  obtain ⟨CB, hCB, hB⟩ := exists_smallCentered_comboIntegral_frame hd hΛ hw hβB0 hβB1 hc
  obtain ⟨CL, hCL, hL⟩ := exists_osBound_abs_comboIntegral_cube hd hΛ hw hc
  obtain ⟨CG, ε, hCG, hε, hG⟩ := exists_osBound_abs_comboIntegral_change hd hΛ hw hb hb1 hc
  refine ⟨CA + CB + d * CL + CL + CG, ε, by positivity, hε, fun P hP W hW n c p q hc1 hp hq r₀ ρ
    t hr₀ hr₀2 ht1 ht2 hρ hA1 hA2 hA3 hB1 hB2 hB3 z => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hs1 : 1 < s := hw.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr₀0 : 0 < r₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  have ht : 2 ≤ t := hr₀2.trans ht1
  have htr : t ≤ r₀ := ht2.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hr₀ hb1.le)
  obtain ⟨w, hwdef⟩ : ∃ w, w = trimWidth δ t := ⟨_, rfl⟩
  rw [← hwdef] at hA3 ⊢
  have hw0 : 0 ≤ w := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (1 + δ)
    simp only [hwdef, trimWidth, localizationOuterRadius]
    linarith
  -- the sets
  have hTm : MeasurableSet (trimmedCube z ρ w) := measurableSet_trimmedCube z ρ w
  have hTsub : trimmedCube z ρ w ⊆ cube z ρ := trimmedCube_subset_cube z hw0
  have hTA : cube z (ρ - ρ ^ βA) ⊆ trimmedCube z ρ w :=
    cube_subset_cube_of_le z (by linarith)
  have hRsub : cube z r₀ ⊆ cube z ρ := cube_subset_cube_of_le z hρ
  have hRB : cube z (ρ - ρ ^ βB) ⊆ cube z r₀ := cube_subset_cube_of_le z (by linarith)
  have hCm : ∀ L, MeasurableSet (cube z L) := measurableSet_cube z
  have hCI : ∀ S, MeasurableSet S → Measurable (comboIntegral P W t c p q S) :=
    fun S hS => measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q hS
  -- the two frames
  have hAc := hA P hP W hW c p q hc1 hp hq ρ t hρ1 ht hA1 hA2 z (trimmedCube z ρ w) hTm hTA
  have hBc := hB P hP W hW c p q hc1 hp hq ρ t hρ1 ht hB1 hB2 z (cube z r₀) (hCm r₀) hRB
  -- the change of the cube size
  obtain ⟨hf0, hf1⟩ := one_sub_div_rpow_le hd hr₀0 hρ
  obtain ⟨f, hfdef⟩ : ∃ f, f = 1 - (r₀ / ρ) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hfdef] at hf0 hf1
  have hu : 0 ≤ (ρ - r₀) / r₀ := div_nonneg (by linarith) hr₀0.le
  have hv : 0 < r₀ ^ (-ε) := Real.rpow_pos_of_pos hr₀0 _
  have hZ := hL P hP W hW c p q hc1 hp hq r₀ t hr₀ ht ht1 htr z
  have hFm : Measurable fun a => f * (r₀ ^ (-(d : ℝ) / 2) *
      comboIntegral P W t c p q (cube z r₀) a) :=
    ((hCI _ (hCm r₀)).const_mul _).const_mul _
  have hFc : SmallCentered P (fun a => f * (r₀ ^ (-(d : ℝ) / 2) *
      comboIntegral P W t c p q (cube z r₀) a)) s
      ((d * ((ρ - r₀) / r₀) + r₀ ^ (-ε)) * ((n + 1) * CL)) := by
    refine SmallCentered.of_abs ((hZ.const_mul (c := d * ((ρ - r₀) / r₀) + r₀ ^ (-ε))
      (by positivity)).of_le (continuous_abs.measurable.comp hFm) fun a => ?_) hFm ?_
    · rw [abs_mul, abs_of_nonneg hf0]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [integral_const_mul, integral_const_mul, integral_comboIntegral hΛ0 hσ' hθ' hC₀' W P t
        c p q (hCm r₀) (volume_cube_lt_top z r₀), mul_zero, mul_zero]
  -- the change of the heat scale
  have hGm : Measurable fun a => r₀ ^ (-(d : ℝ) / 2) *
      comboIntegral P W t c p q (cube z r₀) a - comboBlock P W η c p q r₀ z a :=
    ((hCI _ (hCm r₀)).const_mul _).sub (measurable_comboBlock hΛ0 hσ' hθ' hC₀' W P η c p q r₀ z)
  have hGc : SmallCentered P (fun a => r₀ ^ (-(d : ℝ) / 2) *
      comboIntegral P W t c p q (cube z r₀) a - comboBlock P W η c p q r₀ z a) s
      ((n + 1) * (CG * r₀ ^ (-ε))) := by
    refine SmallCentered.of_abs (hG P hP W hW c p q hc1 hp hq r₀ t hr₀ hr₀2 ht1 ht2 z) hGm ?_
    rw [integral_sub ((integrable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q (hCm r₀)
      (volume_cube_lt_top z r₀)).const_mul _)
      (integrable_comboBlock hΛ0 hσ' hθ' hC₀' W P η c p q r₀ z), integral_const_mul,
      integral_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q (hCm r₀) (volume_cube_lt_top z r₀),
      integral_comboBlock hΛ0 hσ' hθ' hC₀' W P η c p q r₀ z]
    simp
  -- the combination
  have hX := ((hBc.sub hs1.le hAc).sub hs1.le hFc).sub hs1.le hGc.neg
  have e3 := rpow_neg_half_eq (d := d) hr₀0 hρ0
  have hsum : ∀ a, ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (trimmedCube z ρ w) a -
      comboBlock P W η c p q r₀ z a =
      ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z ρ \ cube z r₀) a -
        ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z ρ \ trimmedCube z ρ w) a -
        f * (r₀ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z r₀) a) -
        -(r₀ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z r₀) a -
          comboBlock P W η c p q r₀ z a) := by
    intro a
    have e1 := comboIntegral_eq_add_diff hΛ0 hσ' hθ' hC₀' W P t c p q (hCm ρ) hTm hTsub
      (volume_cube_lt_top z ρ) a
    have e2 := comboIntegral_eq_add_diff hΛ0 hσ' hθ' hC₀' W P t c p q (hCm ρ) (hCm r₀) hRsub
      (volume_cube_lt_top z ρ) a
    rw [hfdef]
    linear_combination (-(ρ ^ (-(d : ℝ) / 2))) * e1 + ρ ^ (-(d : ℝ) / 2) * e2 +
      comboIntegral P W t c p q (cube z r₀) a * e3
  have e : (fun a => ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (trimmedCube z ρ w) a -
      comboBlock P W η c p q r₀ z a) = fun a =>
      ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z ρ \ cube z r₀) a -
        ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z ρ \ trimmedCube z ρ w) a -
        f * (r₀ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z r₀) a) -
        -(r₀ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z r₀) a -
          comboBlock P W η c p q r₀ z a) := funext hsum
  rw [e]
  refine hX.mono ?_
  -- the scales
  have hx := Real.rpow_nonneg hρ0.le (-((1 - βA) / 2))
  have hy := Real.rpow_nonneg hρ0.le (-((1 - βB) / 2))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  set x := ρ ^ (-((1 - βA) / 2))
  set y := ρ ^ (-((1 - βB) / 2))
  set u := (ρ - r₀) / r₀
  set v := r₀ ^ (-ε)
  have hrest : 0 ≤ (n + 1) * (CA * (y + v + u) + CB * (x + v + u) + d * CL * (x + y + v) +
      CL * (x + y + u) + CG * (x + y + u)) := by positivity
  have eq : (n + 1) * (CA + CB + d * CL + CL + CG) * (x + y + v + u) =
      (n + 1) * CB * y + (n + 1) * CA * x + (d * u + v) * ((n + 1) * CL) +
        (n + 1) * (CG * v) + (n + 1) * (CA * (y + v + u) + CB * (x + v + u) +
          d * CL * (x + y + v) + CL * (x + y + u) + CG * (x + y + u)) := by ring
  linarith

end QSH
