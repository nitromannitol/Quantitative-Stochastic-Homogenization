import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleQuotient
import QuantitativeStochasticHomogenization.AppB.DifferenceQuotientH1

/-!
# Proposition E.1, (E.9): Lemma E.4 for the pole difference quotients

Step 2 of the proof of Proposition E.1 (AKM.txt 30800-30803): "`wᵢ := ∂_{x_i}P(·, x, ·)` still
solves `(∂ₜ - ∇·a∇)wᵢ = 0`. Therefore, Lemma E.4 yields ...". With the pole at `x`
(coord-check-E1-E9; `(s, z) ↦ P(s, x, z) = u_x(z, s)` is the column of pole `x`), the print
differentiates the equation in the pole without argument. Here the difference quotients
`wᵢʰ(z, s) = (P(s, x + h eᵢ, z) - P(s, x, z))/h` solve exactly
(`isHalfSpaceParabolicSolution_poleQuot`), Lemma E.4 is applied to them on the cylinders of
`lintegral_grad_le_E4`, and the inequality is integrated over the pole `x ∈ B_ρ(x₀)`; the
difference quotients in `x` are bounded by `∂_{x_i}P` (`eLpNorm_differenceQuotient_le`):
`lintegral_poleQuotGrad_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-- `∫⁻ (g)² = ‖g‖²_{L²}` for a real function. -/
theorem lintegral_ofReal_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have e : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ (2 : ℝ) := fun a => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
      ENNReal.rpow_two]
  simp_rw [e]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ}
  {Du : Vec d → Vec d × ℝ → Vec d}

/-- The pole difference quotient `wᵢʰ(z, s) = (u_{x + h eᵢ}(z, s) - u_x(z, s))/h`; for `s > 0`
it is `(P(s, x + h eᵢ, z) - P(s, x, z))/h`. -/
def poleQuot (u : Vec d → Vec d × ℝ → ℝ) (i : Fin d) (h : ℝ) (x : Vec d) (z : Vec d × ℝ) : ℝ :=
  h⁻¹ * (u (x + h • unitVector i) z - u x z)

/-- The spatial gradient `∇_z wᵢʰ(z, s) = (∇_yP(s, x + h eᵢ, z) - ∇_yP(s, x, z))/h`. -/
def poleQuotGrad (u : Vec d → Vec d × ℝ → ℝ) (i : Fin d) (h : ℝ) (x : Vec d)
    (z : Vec d × ℝ) : Vec d :=
  h⁻¹ • (gradY u z.2 (x + h • unitVector i) z.1 - gradY u z.2 x z.1)

/-- `(s, z) ↦ P(s, x, z)` is the column of pole `x`: `u_x(z, s) = P(s, z, x)`. -/
theorem poleQuot_eq (i : Fin d) (h : ℝ) (x : Vec d) {z : Vec d × ℝ} (hz : 0 < z.2) :
    poleQuot u i h x z = differenceQuotient i h (fun w => green u z.2 z.1 w) x := by
  rw [poleQuot, differenceQuotient, green_of_pos hz, green_of_pos hz, div_eq_inv_mul]

/-- `∇_z wᵢʰ` is measurable in `(z, s)`. -/
theorem measurable_poleQuotGrad (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d) (h : ℝ)
    (x : Vec d) : Measurable (poleQuotGrad u i h x) := by
  have h1 := measurable_gradY_comp hE
    (f := fun z : Vec d × ℝ => (z.2, x + h • unitVector i, z.1)) (by fun_prop)
  have h2 := measurable_gradY_comp hE (f := fun z : Vec d × ℝ => (z.2, x, z.1)) (by fun_prop)
  exact (h1.sub h2).const_smul (h⁻¹ : ℝ)

/-- **`wᵢʰ` solves** `(∂ₜ - ∇·a∇)wᵢʰ = 0` in `(0, ∞) × ℝ^d`, with gradient `∇_z wᵢʰ`: a combination
of the columns of poles `x + h eᵢ` and `x`. -/
theorem isHalfSpaceParabolicSolution_poleQuot (hE : ∀ y, E8Column β C a y (u y) (Du y))
    (i : Fin d) (h : ℝ) (x : Vec d) :
    IsHalfSpaceParabolicSolution a (poleQuot u i h x) (poleQuotGrad u i h x) := by
  have hs := isHalfSpaceParabolicSolution_smul_sub (hE (x + h • unitVector i)).solves
    (hE x).solves h⁻¹
  refine isHalfSpaceParabolicSolution_congr hs (fun z _ => rfl)
    (measurable_poleQuotGrad hE i h x) fun t ht => ?_
  filter_upwards [gradY_ae_eq hE ht (x + h • unitVector i), gradY_ae_eq hE ht x] with w h1 h2
  simp only [poleQuotGrad, h1, h2]

/-- The bound `|P(s, x, y)| ≤ C' s^{-d/2}` with one constant. -/
theorem exists_green_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (s : ℝ), 0 < s → ∀ x y : Vec d,
      |green u s x y| ≤ C' * s ^ (-(d : ℝ) / 2) := by
  obtain ⟨C', α, hC, hα, hG⟩ := exists_gauss hE
  refine ⟨C', hC, fun s hs x y => ?_⟩
  rw [green_of_pos hs, abs_of_nonneg ((hE y).nonneg _ hs)]
  refine (hG y x s hs).trans ?_
  have h1 : Real.exp (-α * euclideanSq (x - y) / (4 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]
    have := zero_le_euclideanSq (x - y)
    positivity
  have h2 : 0 ≤ C' * s ^ (-(d : ℝ) / 2) := by positivity
  nlinarith

/-- `P` is jointly measurable. -/
theorem measurable_green' (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    Measurable (fun p : ℝ × Vec d × Vec d => green u p.1 p.2.1 p.2.2) := by
  obtain ⟨C', α, hC, hα, hG⟩ := exists_gauss hE
  exact measurable_green (fun y => (hE y).isGreenColumn) hC hα hG

/-- **The difference quotient in the pole is bounded by `∂_{x_i}P`** (AKM.txt 30801-30803, the
difference quotients `wᵢʰ`): for `s > 0`, `z ∈ ℝ^d`, `|h| ≤ δ`,
`∫_{B_ρ(x₀)} |wᵢʰ(z, s)|² dx ≤ ∫_{B_{ρ+δ}(x₀)} |∂_{x_i}P(s, x, z)|² dx`. -/
theorem lintegral_differenceQuotient_green_le (hE : ∀ y, E8Column β C a y (u y) (Du y))
    (i : Fin d) {s : ℝ} (hs : 0 < s) (z x₀ : Vec d) {ρ δ h : ℝ} (hh : |h| ≤ δ) :
    ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (differenceQuotient i h (fun w => green u s z w) x ^ 2) ≤
      ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u s x z i ^ 2) := by
  set U := ball x₀ (ρ + δ)
  have hUo : IsOpen U := isOpen_ball x₀ _
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' x₀ _)
  have hPm : Measurable (fun w => green u s z w) :=
    (measurable_green' hE).comp (f := fun w : Vec d => (s, z, w)) (by fun_prop)
  have hgm : Measurable (fun w => gradX u s w z i) :=
    (measurable_pi_apply i).comp (measurable_gradY_comp hE
      (f := fun w : Vec d => (s, z, w)) (by fun_prop))
  have hDm : Measurable (differenceQuotient i h (fun w => green u s z w)) := by
    unfold differenceQuotient
    exact ((hPm.comp (measurable_id.add_const _)).sub hPm).div_const _
  rw [lintegral_ofReal_sq_eq hDm.aestronglyMeasurable,
    lintegral_ofReal_sq_eq hgm.aestronglyMeasurable]
  by_cases hfin : eLpNorm (fun w => gradX u s w z i) 2 (volume.restrict U) = ⊤
  · rw [hfin]
    simp
  refine pow_le_pow_left₀ zero_le ?_ 2
  obtain ⟨C', -, hC'⟩ := exists_green_le hE
  refine eLpNorm_differenceQuotient_le hUo
    (((hasWeakGradient_gradY hE hs z).mono (subset_univ U)) i)
    (MemLp.of_bound hPm.aestronglyMeasurable (C' * s ^ (-(d : ℝ) / 2))
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC' s hs z w))
    (lt_top_iff_ne_top.2 hfin) fun t ht w hw => ?_
  show euclideanNorm (w + t • unitVector i - x₀) < ρ + δ
  have hw' : euclideanNorm (w - x₀) < ρ := hw
  have e : w + t • unitVector i - x₀ = (w - x₀) + t • unitVector i := by abel
  rw [e]
  refine (euclideanNorm_add_le_add _ _).trans_lt ?_
  have hn : euclideanNorm (t • unitVector i) = |t| := by
    rw [euclideanNorm_eq_euclideanSpace_norm]
    simp [unitVector, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hn]
  linarith

/-- **Lemma E.4 for the difference quotients, integrated over the pole** (AKM.txt 30801-30803,
Filled gap: the print differentiates the equation in the pole without argument; here Lemma E.4 is
applied to the difference quotients `wᵢʰ`, which solve exactly, and the inequality is obtained
integrated over the pole, the form used for (E.9)): for `ε > 0`, `σ' ∈ (0, 1)` there is `K` with,
for `|h| ≤ δ`, `εR² < T`,
`∫_{B_ρ(x₀)} ∫_{B_{σ'R}(c) × (T - εσ'R², T)} |∇_z wᵢʰ|² ≤
  K R⁻² ∫_{B_R(c) × (T - εR², T)} ∫_{B_{ρ+δ}(x₀)} |∂_{x_i}P(s, x, z)|² dx dz ds`. -/
theorem lintegral_poleQuotGrad_le (Λ : ℝ) {ε σ' : ℝ} (hε : 0 < ε) (hσ' : 0 < σ')
    (hσ'1 : σ' < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {β : ℝ} {C : ℝ → ℝ} (a : CoefficientField d Λ)
      (u : Vec d → Vec d × ℝ → ℝ) (Du : Vec d → Vec d × ℝ → Vec d),
      (∀ y, E8Column β C a y (u y) (Du y)) → ∀ (i : Fin d) (x₀ c : Vec d) (ρ δ T R h : ℝ),
        0 < R → ε * R ^ 2 < T → |h| ≤ δ →
        ∫⁻ x in ball x₀ ρ, ∫⁻ z in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
            ENNReal.ofReal (euclideanSq (poleQuotGrad u i h x z)) ≤
          ENNReal.ofReal (K / R ^ 2) *
            ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T,
              ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u z.2 x z.1 i ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := lintegral_grad_le_E4 (d := d) Λ hε hσ' hσ'1
  refine ⟨K, hK0, fun a u Du hE i x₀ c ρ δ T R h hR hT hh => ?_⟩
  set O : Set (Vec d × ℝ) := ball c R ×ˢ Ioo (T - ε * R ^ 2) T with hO
  have hOm : MeasurableSet O := measurableSet_cylinder c T R _
  have hOpos : ∀ z ∈ O, 0 < z.2 := fun z hz => by
    have := hz.2.1
    linarith
  -- the integrand of the outer cylinder, as a function of the pole
  set F : Vec d → Vec d × ℝ → ℝ≥0∞ := fun x z =>
    ENNReal.ofReal (differenceQuotient i h (fun w => green u z.2 z.1 w) x ^ 2) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have hP := measurable_green' hE
    have h1 : Measurable (fun q : Vec d × (Vec d × ℝ) =>
        green u q.2.2 q.2.1 (q.1 + h • unitVector i)) :=
      hP.comp (f := fun q : Vec d × (Vec d × ℝ) => (q.2.2, q.2.1, q.1 + h • unitVector i))
        (by fun_prop)
    have h2 : Measurable (fun q : Vec d × (Vec d × ℝ) => green u q.2.2 q.2.1 q.1) :=
      hP.comp (f := fun q : Vec d × (Vec d × ℝ) => (q.2.2, q.2.1, q.1)) (by fun_prop)
    exact ENNReal.measurable_ofReal.comp (((h1.sub h2).div_const h).pow_const 2)
  -- Lemma E.4 for each pole
  have hpole : ∀ x, ∫⁻ z in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
      ENNReal.ofReal (euclideanSq (poleQuotGrad u i h x z)) ≤
        ENNReal.ofReal (K / R ^ 2) * ∫⁻ z in O, F x z := by
    intro x
    refine (hK a _ _ (isHalfSpaceParabolicSolution_poleQuot hE i h x) c T R hR hT).trans
      (le_of_eq ?_)
    congr 1
    exact setLIntegral_congr_fun hOm fun z hz => by rw [poleQuot_eq i h x (hOpos z hz)]
  calc _ ≤ ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (K / R ^ 2) * ∫⁻ z in O, F x z :=
        lintegral_mono fun x => hpole x
    _ = ENNReal.ofReal (K / R ^ 2) * ∫⁻ x in ball x₀ ρ, ∫⁻ z in O, F x z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (K / R ^ 2) * ∫⁻ z in O, ∫⁻ x in ball x₀ ρ, F x z := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ _ := mul_le_mul_of_nonneg_left (setLIntegral_mono' hOm fun z hz =>
        lintegral_differenceQuotient_green_le hE i (hOpos z hz) z.1 x₀ hh) zero_le

end PropositionE1

end QSH
