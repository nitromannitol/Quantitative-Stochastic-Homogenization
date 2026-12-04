import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalPoleFubini

/-!
# Convergence of the tested terminal caloric pole

The finite-cutoff pole term, tested against a spatial function, converges to the
terminal trace when the spacetime cutoff is stationary near the terminal time.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

/-- The full pole integral reduces to the transition slab when the cutoffs agree there. -/
theorem integral_parH1_terminal_pole_eq_slab
    {d : ℕ} {r t₀ τ ε η : ℝ} (hε : 0 < ε) (hεt : ε < τ - t₀)
    (hεη : ε ≤ η)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (χ : Vec d × ℝ → ℝ) (χ₀ : Vec d → ℝ)
    (hχ : ∀ y s, s ∈ Icc (τ - η) τ → χ (y, s) = χ₀ y) (x : Vec d) :
    (∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
      (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =
    ∫ z in ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2),
      (χ₀ z.1 * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) := by
  let S : Set (Vec d × ℝ) := ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)
  let D : Set (Vec d × ℝ) := ball (0 : Vec d) r ×ˢ Ioc t₀ τ
  let f : Vec d × ℝ → ℝ := fun z => (χ z * w.toFun z) *
    (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)
  have hS : MeasurableSet S := (isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Icc
  have hsub : S ⊆ D := by
    intro z hz
    exact ⟨hz.1, by simp only [mem_Icc, mem_Ioc] at *; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hind : ∀ z ∈ D, S.indicator f z = f z := by
    intro z hzD
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz]
    · have hw : backwardKernelTimeWeight τ ε z.2 = 0 := by
        apply backwardKernelTimeWeight_eq_zero τ ε z.2 hε
        intro ht
        exact hz ⟨hzD.1, ht⟩
      simp only [indicator_of_notMem hz, f, hw, zero_mul, mul_zero]
  calc
    (∫ z in D, f z) = ∫ z in D, S.indicator f z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Ioc)] with z hz
      exact (hind z hz).symm
    _ = ∫ z in S, f z := by rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]
    _ = _ := by
      apply setIntegral_congr_fun hS
      intro z hz
      have ht : z.2 ∈ Icc (τ - η) τ := by
        simp only [mem_Icc] at *
        constructor <;> linarith [hz.2.1, hz.2.2]
      dsimp [f]
      rw [show χ z = χ₀ z.1 from by simpa only [Prod.mk.eta] using hχ z.1 z.2 ht]

/-- The tested positive pole term converges to the terminal spatial trace. -/
theorem tendsto_integral_parH1_terminal_pole_test
    {d : ℕ} {r t₀ τ : ℝ} (ht : t₀ < τ)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (χ : Vec d × ℝ → ℝ) {χ₀ ψ : Vec d → ℝ}
    (hχ₀ : IsSmoothCompact χ₀) (hχU : tsupport χ₀ ⊆ ball (0 : Vec d) r)
    (hχb : ∀ y, |χ₀ y| ≤ 1) (hψ : IsSmoothCompact ψ)
    (hχ : ∃ η > 0, ∀ y s, s ∈ Icc (τ - η) τ → χ (y, s) = χ₀ y) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (fun x : Vec d => ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z))) ∧
    Tendsto (fun ε : ℝ => ∫ x : Vec d, ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z))
      (𝓝[>] 0) (𝓝 (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * χ₀ y * ψ y)) := by
  obtain ⟨η, hη, hχ⟩ := hχ
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < τ - t₀ ∧ ε ≤ η := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht) hη)] with ε hε
    exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _),
      le_of_lt (lt_of_lt_of_le hε.2 (min_le_right _ _))⟩
  constructor
  · filter_upwards [hevent] with ε hε
    have hi := (integral_parH1_terminal_pole_test hε.1 hε.2.1 w hχ₀ hψ).1
    apply hi.congr
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [integral_parH1_terminal_pole_eq_slab hε.1 hε.2.1 hε.2.2 w χ χ₀ hχ x])
  · rw [show (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * χ₀ y * ψ y) =
        (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * (χ₀ y * ψ y)) from by
      simp only [mul_assoc]]
    apply (tendsto_integral_parH1_backwardKernelTimeWeight_heatConv ht w hχ₀ hχU hχb hψ).congr'
    filter_upwards [hevent] with ε hε
    rw [← (integral_parH1_terminal_pole_test hε.1 hε.2.1 w hχ₀ hψ).2.2]
    congr 1
    funext x
    rw [integral_parH1_terminal_pole_eq_slab hε.1 hε.2.1 hε.2.2 w χ χ₀ hχ x]

end QSH
