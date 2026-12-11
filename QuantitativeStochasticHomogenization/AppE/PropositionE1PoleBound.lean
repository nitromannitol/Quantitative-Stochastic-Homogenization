import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleRegion
import QuantitativeStochasticHomogenization.AppE.PropositionE1Gradient

/-!
# Proposition E.1, (E.9) by the printed route

AKM.txt 30800-30810: "For the mixed derivatives we first observe that `wᵢ := ∂_{yᵢ}P(·, ·, y)`
still solves `(∂t − ∇ · a∇)wᵢ = 0`. Therefore, Lemma E.4 yields, for `r ∈ (0, ½√t]`,
`‖∇x∇yP(·, ·, y)‖_{L²(Q_r(t,x))} ⩽ Cr⁻¹‖∇yP(·, ·, y)‖_{L²(Q_{3r/2}(t,x))}`. On the other hand,
by (E.3), `∇yP(t, x, y) = ∇xP(t, y, x)`. Thus, applying E.4 once more, after integrating in y,
gives (E.9)." Here `P(s, z, x) = u_x(z, s)` (`green`), so the print's `wᵢ` is the pole derivative
`∂_{xᵢ}u_x` as a function of `(z, s)`, and `∇_y∇ₓP = gradYX u`.

Filled gap (c60fix-F1): the print differentiates the equation in the pole without argument
(AKM 30801-30802); here Lemma E.4 is applied to the difference quotients `wᵢʰ` (`poleQuot`), which
solve exactly, on the printed cylinders, and the inequality (integrated over the pole) passes to
the limit `h → 0` by weak compactness and lower semicontinuity (`exists_poleLimit`); the
inequality is obtained integrated over the pole, the form used for (E.9). The print leaves the
final use of (E.7) implicit.

Step 4 with the radius bookkeeping of coord-check-E1-E9, for `r ≤ √t/2`
(`gradYX_cylinder_le`):

* Lemma E.4 in `(y, s)` for the quotients (`lintegral_gradYX_le`, `ε = σ' = 2/3`, `R = 3r/2`):
  the cylinder `B_r(y) × (t - r², t)` inside `B_{3r/2}(y) × (t - 3r²/2, t)`, the pole in
  `B_r(x)` inside `B_{3r/2}(x)`;
* Lemma E.4 in `(x, s)` for `∇_y P` (`lintegral_gradX_le_E4`, `ε = 1/2`, `σ' = 3/4`, `R = 2r`):
  `B_{3r/2}(x) × (t - 3r²/2, t)` inside `B_{2r}(x) × (t - 2r², t)`, admissible since `2r² < t`;
* (E.7) at `α' = (α + Λ⁻¹)/2` for `s ∈ (t/2, t)`, with the shift of the Gaussian centre
  `|x - y|² ≤ (α'/α)|x' - z|² + κ/α |(x - x') + (z - y)|²`, `κ = αα'/(α' - α)`
  (`green_sq_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ} {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- **The first application of Lemma E.4** (AKM.txt 30801-30803; Filled gap, see
`exists_poleLimit`): the bound of Lemma E.4 for the pole difference quotients passes to
`∇_y∇ₓP`, integrated over the pole. -/
theorem lintegral_gradYX_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    {x y : Vec d} {r δ ε σ' R T K ρz t₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R)
    (hε : 0 < ε) (hσ' : 0 < σ') (hσ'1 : σ' < 1) (hT : ε * R ^ 2 < T) (hρz : σ' * R = ρz)
    (ht₀ : T - ε * σ' * R ^ 2 = t₀)
    (hK : ∀ h : ℝ, |h| ≤ δ →
      ∫⁻ x' in ball x r, ∫⁻ z in ball y (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
          ENNReal.ofReal (euclideanSq (poleQuotGrad u i h x' z)) ≤
        ENNReal.ofReal (K / R ^ 2) *
          ∫⁻ z in ball y R ×ˢ Ioo (T - ε * R ^ 2) T,
            ∫⁻ x' in ball x (r + δ), ENNReal.ofReal (gradX u z.2 x' z.1 i ^ 2)) :
    ∫⁻ p in (ball x r ×ˢ ball y ρz) ×ˢ Ioo t₀ T,
        ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i)) ≤
      ENNReal.ofReal (K / R ^ 2) *
        ∫⁻ z in ball y R ×ˢ Ioo (T - ε * R ^ 2) T,
          ∫⁻ x' in ball x (r + δ), ENNReal.ofReal (gradX u z.2 x' z.1 i ^ 2) := by
  obtain ⟨G, hGm, hGb, hGs⟩ := exists_poleLimit hE i hr hδ hR hε hσ' hσ'1 hT hK
  subst hρz ht₀
  have hρz0 : 0 < σ' * R := mul_pos hσ' hR
  have ht₀ : 0 < T - ε * σ' * R ^ 2 := by
    have h1 : 0 < ε * R ^ 2 := by positivity
    have h2 : ε * σ' * R ^ 2 < ε * R ^ 2 := by nlinarith
    linarith
  have hk : ∀ k : ℕ, ∀ᵐ q : Vec d × ℝ, q ∈ ball x r ×ˢ Ioo (T - ε * σ' * R ^ 2) T →
      HasWeakGradient (ball y (σ' * R * (1 - ((k : ℝ) + 2)⁻¹)))
        (fun z => gradX u q.2 q.1 z i) (fun z => G ((q.1, z), q.2)) := fun k =>
    hGs _ (by
      have : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
      nlinarith)
  have hae : ∀ᵐ q : Vec d × ℝ, q ∈ ball x r ×ˢ Ioo (T - ε * σ' * R ^ 2) T →
      ∀ᵐ z, z ∈ ball y (σ' * R) → gradYX u q.2 q.1 z i = G ((q.1, z), q.2) := by
    filter_upwards [ae_hasWeakGradient_gradYX hE, ae_all_iff.2 hk] with q hq hqk hqU
    have hpos : 0 < q.2 := ht₀.trans hqU.2.1
    have hz := fun k : ℕ => ae_eq_of_hasWeakGradient (isOpen_ball y _)
      ((hq hpos i).mono (subset_univ _)) (hqk k hqU)
    filter_upwards [ae_all_iff.2 hz] with z hz' hzB
    have hzB' : euclideanNorm (z - y) < σ' * R := hzB
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show 0 < (σ' * R - euclideanNorm (z - y)) / (σ' * R) from div_pos (by linarith) hρz0)
    refine hz' n ?_
    show euclideanNorm (z - y) < σ' * R * (1 - ((n : ℝ) + 2)⁻¹)
    have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : ((n : ℝ) + 2)⁻¹ < (σ' * R - euclideanNorm (z - y)) / (σ' * R) := h1.trans_lt hn
    rw [lt_div_iff₀ hρz0] at h2
    nlinarith
  have hm1 : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i))) := by
    refine ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp ?_)
    exact measurable_pi_iff.2 fun j => (measurable_gradYX hE i j).comp
      (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1, p.1.2)) (by fun_prop)
  have hm2 : Measurable (fun p : (Vec d × Vec d) × ℝ => ENNReal.ofReal (euclideanSq (G p))) :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hGm)
  calc _ = ∫⁻ q in ball x r ×ˢ Ioo (T - ε * σ' * R ^ 2) T, ∫⁻ z in ball y (σ' * R),
        ENNReal.ofReal (euclideanSq (gradYX u q.2 q.1 z i)) := lintegral_xzs_eq_slices hm1 _ _ _
    _ = ∫⁻ q in ball x r ×ˢ Ioo (T - ε * σ' * R ^ 2) T, ∫⁻ z in ball y (σ' * R),
        ENNReal.ofReal (euclideanSq (G ((q.1, z), q.2))) := by
          refine setLIntegral_congr_fun_ae ((measurableSet_ball x r).prod measurableSet_Ioo) ?_
          filter_upwards [hae] with q hq hqU
          refine setLIntegral_congr_fun_ae (measurableSet_ball y _) ?_
          filter_upwards [hq hqU] with z hz hzB
          rw [hz hzB]
    _ = _ := (lintegral_xzs_eq_slices hm2 _ _ _).symm
    _ ≤ _ := hGb

/-- `|a + b|² ≤ 2|a|² + 2|b|²`. -/
theorem euclideanSq_add_le_two (a b : Vec d) :
    euclideanSq (a + b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

/-- `|-a|² = |a|²`. -/
theorem euclideanSq_neg (a : Vec d) : euclideanSq (-a) = euclideanSq a := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **(E.7) on the cylinder of the second application of Lemma E.4**, with the shift of the
Gaussian centre: for `x' ∈ B_{2r}(x)`, `z ∈ B_{3r/2}(y)`, `s ∈ (t - 2r², t)`, `r² ≤ t/4`,
`P(s, x', z)² ≤ (C(α') (t/2)^{-d/2} e^{25κ/32} e^{-α|x - y|²/(4t)})²`,
`κ = αα'/(α' - α)`. -/
theorem green_sq_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {α α' : ℝ} (hα : 0 < α)
    (hαα' : α < α') (hα' : α' ∈ Ioo (0 : ℝ) Λ⁻¹) {t r : ℝ} (ht : 0 < t)
    (hrt : r ^ 2 ≤ t / 4) {x y x' z : Vec d} (hx' : x' ∈ ball x (2 * r))
    (hz : z ∈ ball y (3 / 2 * r)) {s : ℝ} (hs : s ∈ Ioo (t - 1 / 2 * (2 * r) ^ 2) t) :
    green u s x' z ^ 2 ≤ (C α' * (t / 2) ^ (-(d : ℝ) / 2) *
      Real.exp (25 * (α' * α / (α' - α)) / 32) *
      Real.exp (-α * euclideanSq (x - y) / (4 * t))) ^ 2 := by
  have hst : t / 2 ≤ s := by nlinarith [hs.1]
  have hs0 : 0 < s := by linarith
  have hC := (hE z).C_nonneg hα'
  have hα0 : α ≠ 0 := hα.ne'
  have hne : α' - α ≠ 0 := by linarith
  have hκ0 : 0 ≤ α' * α / (α' - α) :=
    div_nonneg (mul_pos (hα.trans hαα') hα).le (by linarith)
  have hX'0 : 0 ≤ euclideanSq (x' - z) := zero_le_euclideanSq _
  -- the shift of the Gaussian centre
  have hD : euclideanSq (-(x' - x) + (z - y)) ≤ 25 / 2 * r ^ 2 := by
    have h1 := euclideanSq_add_le_two (-(x' - x)) (z - y)
    rw [euclideanSq_neg] at h1
    have h2 : euclideanSq (x' - x) ≤ (2 * r) ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (zero_le_euclideanNorm _) (le_of_lt hx') 2
    have h3 : euclideanSq (z - y) ≤ (3 / 2 * r) ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (zero_le_euclideanNorm _) (le_of_lt hz) 2
    nlinarith
  have hη : 0 < (α' - α) / α := div_pos (by linarith) hα
  have hsplit := euclideanSq_add_le_weighted hη (x' - z) (-(x' - x) + (z - y))
  rw [show x' - z + (-(x' - x) + (z - y)) = x - y by abel] at hsplit
  have e1 : α * (1 + (α' - α) / α) = α' := by field_simp; ring
  have e2 : α * (1 + ((α' - α) / α)⁻¹) = α' * α / (α' - α) := by
    rw [inv_div]; field_simp; ring
  have hkey : α * euclideanSq (x - y) ≤
      α' * euclideanSq (x' - z) + α' * α / (α' - α) * (25 * t / 8) := by
    have h1 := mul_le_mul_of_nonneg_left hsplit hα.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2] at h1
    have h2 : α' * α / (α' - α) * euclideanSq (-(x' - x) + (z - y)) ≤
        α' * α / (α' - α) * (25 * t / 8) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hκ0
    linarith
  have hexp : Real.exp (-α' * euclideanSq (x' - z) / (4 * s)) ≤
      Real.exp (25 * (α' * α / (α' - α)) / 32) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : -α' * euclideanSq (x' - z) / (4 * s) ≤ -α' * euclideanSq (x' - z) / (4 * t) := by
      rw [neg_mul, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hα'.1.le hX'0) (by positivity)
        (by linarith [hs.2]))
    have h2 : 25 * (α' * α / (α' - α)) / 32 + -α * euclideanSq (x - y) / (4 * t) -
        -α' * euclideanSq (x' - z) / (4 * t) =
        (α' * euclideanSq (x' - z) + α' * α / (α' - α) * (25 * t / 8) -
          α * euclideanSq (x - y)) / (4 * t) := by
      field_simp; ring
    have h3 : 0 ≤ (α' * euclideanSq (x' - z) + α' * α / (α' - α) * (25 * t / 8) -
        α * euclideanSq (x - y)) / (4 * t) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hpow : s ^ (-(d : ℝ) / 2) ≤ (t / 2) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hst
      (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hg := abs_green_le hE hα' hs0 x' z
  have hb : |green u s x' z| ≤ C α' * (t / 2) ^ (-(d : ℝ) / 2) *
      Real.exp (25 * (α' * α / (α' - α)) / 32) *
      Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
    refine hg.trans ?_
    calc C α' * s ^ (-(d : ℝ) / 2) * Real.exp (-α' * euclideanSq (x' - z) / (4 * s))
        = C α' * (s ^ (-(d : ℝ) / 2) * Real.exp (-α' * euclideanSq (x' - z) / (4 * s))) := by
          ring
      _ ≤ C α' * ((t / 2) ^ (-(d : ℝ) / 2) * (Real.exp (25 * (α' * α / (α' - α)) / 32) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)) hC
      _ = _ := by ring
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- The constant of (E.9) by the printed route: `√(2·3^d K/9) C(α') 2^{d/2} e^{25κ/32}`,
`κ = α' α₀/(α' - α₀)`, `K` the product of the two constants of Lemma E.4. -/
def CE9E4 (d : ℕ) (K α₀ α Cα : ℝ) : ℝ :=
  Real.sqrt (2 * 3 ^ d * K / 9) * (Cα * (1 / 2 : ℝ) ^ (-(d : ℝ) / 2)) *
    Real.exp (25 * (α * α₀ / (α - α₀)) / 32)

/-- **(E.9)** by the printed route (AKM.txt 30800-30810: Lemma E.4 for `wᵢ`, then "by (E.3) ...
applying E.4 once more, after integrating in y, gives (E.9)", then (E.7)):
`r² ‖∇_y∇ₓP‖_{L̲²((B_r(x) × B_r(y)) × (t - r², t))} ≤ CE9E4 t^{-d/2} e^{-α|x - y|²/(4t)}` for
`r ≤ √t/2`, `α < α' < Λ⁻¹`. `hK₁` and `hK₂` are the two applications of Lemma E.4
(`lintegral_poleQuotGrad_le`, `lintegral_gradX_le_E4`); the cylinders are those of the module
docstring (coord-check-E1-E9 radius bookkeeping).

Filled gap: the print differentiates the equation in the pole without argument
(AKM 30801-30802); here Lemma E.4 is applied to the difference quotients `wᵢʰ`, which solve
exactly, on the printed cylinders, and the inequality (integrated over the pole) passes to the
limit `h → 0` by weak compactness and lower semicontinuity; the inequality is obtained integrated
over the pole, the form used for (E.9). -/
theorem gradYX_cylinder_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {K₁ K₂ : ℝ}
    (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ (i : Fin d) (x₀ c : Vec d) (ρ δ T R h : ℝ), 0 < R → 2 / 3 * R ^ 2 < T → |h| ≤ δ →
      ∫⁻ x in ball x₀ ρ, ∫⁻ z in ball c (2 / 3 * R) ×ˢ Ioo (T - 2 / 3 * (2 / 3) * R ^ 2) T,
          ENNReal.ofReal (euclideanSq (poleQuotGrad u i h x z)) ≤
        ENNReal.ofReal (K₁ / R ^ 2) *
          ∫⁻ z in ball c R ×ˢ Ioo (T - 2 / 3 * R ^ 2) T,
            ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u z.2 x z.1 i ^ 2))
    (hK₂ : ∀ (z c : Vec d) (T R : ℝ), 0 < R → 1 / 2 * R ^ 2 < T →
      ∫⁻ q in ball c (3 / 4 * R) ×ˢ Ioo (T - 1 / 2 * (3 / 4) * R ^ 2) T,
          ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) ≤
        ENNReal.ofReal (K₂ / R ^ 2) *
          ∫⁻ q in ball c R ×ˢ Ioo (T - 1 / 2 * R ^ 2) T, ENNReal.ofReal (green u q.2 q.1 z ^ 2))
    {α α' : ℝ} (hα : 0 < α) (hαα' : α < α') (hα' : α' ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (x y : Vec d) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ENNReal.ofReal (r ^ 2) *
        eLpNorm (fun p : (Vec d × Vec d) × ℝ =>
            Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)) 2
          ((volume ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t))⁻¹ •
            volume.restrict ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t)) ≤
      ENNReal.ofReal (CE9E4 d (K₁ * K₂) α α' (C α') * t ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  have hr0 : 0 < r := hr.1
  have hr2 : r ^ 2 ≤ t / 4 := by
    have h := pow_le_pow_left₀ hr0.le hr.2 2
    rwa [div_pow, Real.sq_sqrt ht.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hC := (hE x).C_nonneg hα'
  set B : ℝ := C α' * (t / 2) ^ (-(d : ℝ) / 2) * Real.exp (25 * (α' * α / (α' - α)) / 32) *
    Real.exp (-α * euclideanSq (x - y) / (4 * t)) with hB
  have hB0 : 0 ≤ B := by positivity
  set V0 := volume (ball (0 : Vec d) r) with hV0
  have hV00 : V0 ≠ 0 := volume_ball_ne_zero' 0 hr0
  have hV0t : V0 ≠ ⊤ := volume_ball_ne_top' 0 r
  set S := (ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t with hS
  set J₁ := Ioo (t - 2 / 3 * (3 / 2 * r) ^ 2) t with hJ₁
  -- the measurable functions
  have hYX : ∀ i j : Fin d, Measurable (fun p : (Vec d × Vec d) × ℝ =>
      gradYX u p.2 p.1.1 p.1.2 i j) := fun i j => (measurable_gradYX hE i j).comp
    (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1, p.1.2)) (by fun_prop)
  have hgX := measurable_gradX_xzs hE
  -- Step A: Lemma E.4 for the pole difference quotients, each row `i`
  have hA : ∀ i : Fin d, ∫⁻ p in S, ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i)) ≤
      ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2) *
        ∫⁻ p in (ball x (r + r / 2) ×ˢ ball y (3 / 2 * r)) ×ˢ J₁,
          ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2) := by
    intro i
    have h := lintegral_gradYX_le hE i (x := x) (y := y) (r := r) (δ := r / 2) (ε := 2 / 3)
      (σ' := 2 / 3) (R := 3 / 2 * r) (T := t) (K := K₁) (ρz := r) (t₀ := t - r ^ 2) hr0
      (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by ring) (by ring)
      (fun h hh => hK₁ i x y r (r / 2) t (3 / 2 * r) h (by positivity) (by nlinarith) hh)
    refine h.trans (le_of_eq ?_)
    congr 1
    exact (lintegral_xzs_eq_pole_inner (f := fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2))
      (ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hgX).pow_const 2)) _ _ _).symm
  -- the rows together
  have hrows : ∫⁻ p in S, ENNReal.ofReal
      (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2) =
      ∑ i : Fin d, ∫⁻ p in S, ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i)) := by
    rw [← lintegral_finsetSum _ fun i _ => (show Measurable (fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i))) from
      ENNReal.measurable_ofReal.comp
        (continuous_euclideanSq.measurable.comp (measurable_pi_iff.2 fun j => hYX i j)))]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin d => ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)
      fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun j _ => sq _
  have hcols : ∑ i : Fin d, ∫⁻ p in (ball x (r + r / 2) ×ˢ ball y (3 / 2 * r)) ×ˢ J₁,
      ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2) =
      ∫⁻ z in ball y (3 / 2 * r), ∫⁻ q in ball x (r + r / 2) ×ˢ J₁,
        ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) := by
    rw [← lintegral_finsetSum _ fun i _ => (show Measurable (fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2)) from
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hgX).pow_const 2))]
    rw [← lintegral_xzs_eq_point (f := fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (euclideanSq (gradX u p.2 p.1.1 p.1.2)))
      (ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hgX))]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    congr 1
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun j _ => sq _
  -- Step B: Lemma E.4 for `(x, s) ↦ P(s, x, z)`, then (E.7)
  have hJ₂ : volume (ball x (2 * r) ×ˢ Ioo (t - 1 / 2 * (2 * r) ^ 2) t) =
      ENNReal.ofReal (2 ^ d) * V0 * ENNReal.ofReal (2 * r ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, volume_ball_eq x (2 * r),
      volume_ball_zero_mul two_pos r]
    congr 2
    ring
  have hstepB : ∀ z ∈ ball y (3 / 2 * r), ∫⁻ q in ball x (r + r / 2) ×ˢ J₁,
      ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) ≤
      ENNReal.ofReal (K₂ / (2 * r) ^ 2) *
        (ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ d) * V0 * ENNReal.ofReal (2 * r ^ 2))) := by
    intro z hz
    have h := hK₂ z x t (2 * r) (by positivity) (by nlinarith)
    rw [show (3 : ℝ) / 4 * (2 * r) = r + r / 2 by ring,
      show t - 1 / 2 * (3 / 4) * (2 * r) ^ 2 = t - 2 / 3 * (3 / 2 * r) ^ 2 by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [← hJ₂, ← setLIntegral_const]
    refine setLIntegral_mono' ((measurableSet_ball x _).prod measurableSet_Ioo) fun q hq => ?_
    exact ENNReal.ofReal_le_ofReal (green_sq_le hE hα hαα' hα' ht hr2 hq.1 hz hq.2)
  -- the cylinder
  have hvolS : volume S = V0 ^ 2 * ENNReal.ofReal (r ^ 2) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, show t - (t - r ^ 2) = r ^ 2 by ring,
      volume_ball_eq x r, volume_ball_eq y r]
    ring
  set Q : ℝ := Real.sqrt (2 * 3 ^ d * (K₁ * K₂) / 9) with hQ
  have hQ2 : Q ^ 2 = 2 * 3 ^ d * (K₁ * K₂) / 9 := Real.sq_sqrt (by positivity)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  set M : ℝ := Q * B / r ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hcyl : ∫⁻ p in S, ENNReal.ofReal
      (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2) ≤
      ENNReal.ofReal (M ^ 2) * volume S := by
    rw [hrows]
    calc ∑ i : Fin d, ∫⁻ p in S, ENNReal.ofReal (euclideanSq (gradYX u p.2 p.1.1 p.1.2 i))
        ≤ ∑ i : Fin d, ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2) *
            ∫⁻ p in (ball x (r + r / 2) ×ˢ ball y (3 / 2 * r)) ×ˢ J₁,
              ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2) :=
          Finset.sum_le_sum fun i _ => hA i
      _ = ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2) *
            ∫⁻ z in ball y (3 / 2 * r), ∫⁻ q in ball x (r + r / 2) ×ˢ J₁,
              ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) := by
          rw [← Finset.mul_sum, hcols]
      _ ≤ ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2) *
            ∫⁻ z in ball y (3 / 2 * r), ENNReal.ofReal (K₂ / (2 * r) ^ 2) *
              (ENNReal.ofReal (B ^ 2) *
                (ENNReal.ofReal (2 ^ d) * V0 * ENNReal.ofReal (2 * r ^ 2))) :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' (measurableSet_ball y _) hstepB) zero_le
      _ = ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2) * (ENNReal.ofReal (K₂ / (2 * r) ^ 2) *
              (ENNReal.ofReal (B ^ 2) *
                (ENNReal.ofReal (2 ^ d) * V0 * ENNReal.ofReal (2 * r ^ 2))) *
            (ENNReal.ofReal ((3 / 2) ^ d) * V0)) := by
          rw [setLIntegral_const, volume_ball_eq y, volume_ball_zero_mul (by norm_num) r]
      _ = ENNReal.ofReal (K₁ / (3 / 2 * r) ^ 2 * (K₂ / (2 * r) ^ 2) * B ^ 2 * 2 ^ d *
            (2 * r ^ 2) * (3 / 2) ^ d) * V0 ^ 2 := by
          have h1 : 0 ≤ K₁ / (3 / 2 * r) ^ 2 := by positivity
          have h2 : 0 ≤ K₁ / (3 / 2 * r) ^ 2 * (K₂ / (2 * r) ^ 2) := by positivity
          have h3 : 0 ≤ K₁ / (3 / 2 * r) ^ 2 * (K₂ / (2 * r) ^ 2) * B ^ 2 := by positivity
          have h4 : 0 ≤ K₁ / (3 / 2 * r) ^ 2 * (K₂ / (2 * r) ^ 2) * B ^ 2 * 2 ^ d := by
            positivity
          have h5 : 0 ≤ K₁ / (3 / 2 * r) ^ 2 * (K₂ / (2 * r) ^ 2) * B ^ 2 * 2 ^ d *
              (2 * r ^ 2) := by positivity
          rw [ENNReal.ofReal_mul h5, ENNReal.ofReal_mul h4, ENNReal.ofReal_mul h3,
            ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1]
          ring
      _ = ENNReal.ofReal (M ^ 2) * volume S := by
          rw [hvolS, show ENNReal.ofReal (M ^ 2) * (V0 ^ 2 * ENNReal.ofReal (r ^ 2)) =
            ENNReal.ofReal (M ^ 2 * r ^ 2) * V0 ^ 2 by
              rw [ENNReal.ofReal_mul (sq_nonneg M)]; ring]
          congr 2
          have hr' : r ≠ 0 := hr0.ne'
          have hQB : (Q * B / r ^ 2) ^ 2 * r ^ 2 = 2 * 3 ^ d * (K₁ * K₂) / 9 * B ^ 2 / r ^ 2 := by
            rw [← hQ2]; field_simp
          rw [hM, hQB, show (3 / 2 : ℝ) ^ d = 3 ^ d / 2 ^ d by rw [div_pow]]
          field_simp
          ring
  have hS0 : volume S ≠ 0 := by
    rw [hvolS]
    exact mul_ne_zero (pow_ne_zero _ hV00) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hSt : volume S ≠ ⊤ := by
    rw [hvolS]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hV0t) ENNReal.ofReal_ne_top
  have hmean : (volume S)⁻¹ * ∫⁻ p in S, ENNReal.ofReal
      (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    calc _ ≤ (volume S)⁻¹ * (ENNReal.ofReal (M ^ 2) * volume S) := by gcongr
      _ = _ := by rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hS0 hSt,
          one_mul]
  have hnorm : eLpNorm (fun p : (Vec d × Vec d) × ℝ =>
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)) 2
      ((volume S)⁻¹ • volume.restrict S) ≤ ENNReal.ofReal M := by
    have hmeas : Measurable (fun p : (Vec d × Vec d) × ℝ =>
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)) :=
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (hYX i j).pow_const 2).sqrt
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hmeas.aestronglyMeasurable, lintegral_smul_measure]
    have hpw : ∀ p : (Vec d × Vec d) × ℝ,
        ‖Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)‖ₑ ^
          (2 : ℝ) = ENNReal.ofReal
            (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2) := fun p => by
      have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
        Real.sq_sqrt h0]
    simp only [smul_eq_mul, ENNReal.toReal_ofNat, hpw]
    calc ((volume S)⁻¹ * ∫⁻ p in S, ENNReal.ofReal
          (∑ i : Fin d, ∑ j : Fin d, (gradYX u p.2 p.1.1 p.1.2 i j) ^ 2)) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (M ^ 2) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hmean (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hM0]
  calc _ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal M := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hM, hB, CE9E4, ← hQ, show t / 2 = 1 / 2 * t by ring,
          Real.mul_rpow (by norm_num) ht.le]
        have hr' : r ≠ 0 := hr0.ne'
        field_simp

end PropositionE1

end QSH
