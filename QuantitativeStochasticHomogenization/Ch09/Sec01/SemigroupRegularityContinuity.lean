import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityIdentity

/-!
# Continuity of the solution (9.2)

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), third
piece. The solution `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy` of (9.1) is continuous in `(t, x)` on
`(0, ∞) × ℝ^d` (`continuousOn_kernelSolution`): near `(t₀, x₀)` it is
`u(t, x) = ∫ P(t - s, x, z) u(s, z) dz`, `s = t₀/2` (`kernelSolution_semigroup`), with `u(s, ·)`
bounded (`abs_kernelSolution_le`), `P` continuous, and the bound (E.7) dominates the integrand by a
Gaussian centered at `x₀`. It is also jointly measurable (`measurable_kernelSolution`). For the
random field: `continuous_semigroupSolution`, `continuousOn_semigroupSolution`, with the constants
of Proposition E.1 (`exists_greenBounds_of_decayData`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

private theorem euclideanSq_nonneg'' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanSq_sub_le_two (a b : Vec d) :
    euclideanSq (a - b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (a i + b i)]

/-- **The solution is jointly measurable** in `(t, x)`. -/
theorem measurable_kernelSolution {DyG : ℝ → Vec d → Vec d → Vec d}
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2)) {g : Vec d → Vec d}
    (hg : Measurable g) : Measurable (fun p : ℝ × Vec d => kernelSolution g DyG p.1 p.2) := by
  have hdotm : Measurable (fun q : (ℝ × Vec d) × Vec d => dot (g q.2) (DyG q.1.1 q.1.2 q.2)) :=
    Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hg.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp
          (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))
  exact (hdotm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}

/-- **Continuity of the solution in `(t, x)` at positive times.** Near `(t₀, x₀)`,
`u(t, x) = ∫ P(t - s, x, z) u(s, z) dz` with `s = t₀/2`; for `t ∈ (3t₀/4, 2t₀)` and `|x - x₀| < 1`
the integrand is bounded by `C (t₀/4)^{-d/2} e^{α/(6t₀)} e^{-α|z - x₀|²/(12t₀)} M(s)`
((E.7) and `abs_kernelSolution_le`), and dominated convergence applies. -/
theorem continuousOn_kernelSolution (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound DyG C α) (hC : 0 ≤ C)
    (hα : 0 < α) {g : Vec d → Vec d} (hg : Measurable g)
    (hg1 : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (g y) ≤ 1) :
    ContinuousOn (fun p : ℝ × Vec d => kernelSolution g DyG p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have ht₀ : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  set s : ℝ := t₀ / 2 with hsdef
  have hs : 0 < s := by positivity
  set M : ℝ := gradYBound d C α s with hMdef
  have hM : 0 ≤ M := gradYBound_nonneg hC hα hs
  set U : Set (ℝ × Vec d) := Ioo (3 * t₀ / 4) (2 * t₀) ×ˢ {x | euclideanNorm (x - x₀) < 1}
    with hUdef
  have hUo : IsOpen U := isOpen_Ioo.prod (isOpen_lt
    (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hx₀ : euclideanNorm (x₀ - x₀) < 1 := by
    rw [sub_self]
    simp [euclideanNorm, euclideanSq, dot]
  have hU : U ∈ 𝓝 (t₀, x₀) := hUo.mem_nhds ⟨⟨by linarith, by linarith⟩, hx₀⟩
  set u : Vec d → ℝ := kernelSolution g DyG s with hudef
  have hum : Measurable u :=
    (measurable_kernelSolution hm hg).comp (measurable_const.prodMk measurable_id)
  have hub : ∀ z, |u z| ≤ M := fun z => abs_kernelSolution_le hG hY hm hGa hB hC hα hg1 hs z
  set F : ℝ × Vec d → Vec d → ℝ := fun p z => G (p.1 - s) p.2 z * u z with hFdef
  have heq : (fun p : ℝ × Vec d => ∫ z, F p z) =ᶠ[𝓝 (t₀, x₀)]
      fun p => kernelSolution g DyG p.1 p.2 := by
    filter_upwards [hU] with p hp
    have hsp : s < p.1 := by have := hp.1.1; rw [hsdef]; linarith
    exact (kernelSolution_semigroup hG hY hm hGa hB hC hα hg hg1 hs hsp p.2).symm
  refine ContinuousAt.congr ?_ heq
  set b : ℝ := α / (12 * t₀) with hbdef
  have hb : 0 < b := by positivity
  set K₀ : ℝ := C * (t₀ / 4) ^ (-(d : ℝ) / 2) * Real.exp (α / (6 * t₀)) * M with hK₀def
  set bound : Vec d → ℝ := fun z => K₀ * Real.exp (-b * euclideanSq (z - x₀)) with hbounddef
  have hbound_int : Integrable bound :=
    ((integrable_exp_neg_mul_euclideanSq hb).comp_sub_right x₀).const_mul K₀
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hU] with p hp
    have hps : 0 < p.1 - s := by have := hp.1.1; rw [hsdef]; linarith
    exact (continuous_green_snd hG hps p.2).aestronglyMeasurable.mul hum.aestronglyMeasurable
  · filter_upwards [hU] with p hp
    refine Eventually.of_forall fun z => ?_
    have h1 := hp.1.1
    have h2 := hp.1.2
    have hx : euclideanNorm (p.2 - x₀) < 1 := hp.2
    have hps : 0 < p.1 - s := by rw [hsdef]; linarith
    have hq := euclideanSq_nonneg'' (p.2 - z)
    have hx2 : euclideanSq (p.2 - x₀) < 1 := by
      have e : euclideanSq (p.2 - x₀) = euclideanNorm (p.2 - x₀) ^ 2 :=
        (Real.sq_sqrt (euclideanSq_nonneg'' _)).symm
      have hn : 0 ≤ euclideanNorm (p.2 - x₀) := Real.sqrt_nonneg _
      rw [e]
      nlinarith
    have htri : euclideanSq (z - x₀) ≤ 2 * euclideanSq (p.2 - z) + 2 * euclideanSq (p.2 - x₀) := by
      have h := euclideanSq_sub_le_two (z - p.2) (x₀ - p.2)
      rw [show z - p.2 - (x₀ - p.2) = z - x₀ by abel, euclideanSq_sub_comm z p.2,
        euclideanSq_sub_comm x₀ p.2] at h
      exact h
    have hexp : Real.exp (-α * euclideanSq (p.2 - z) / (4 * (p.1 - s))) ≤
        Real.exp (α / (6 * t₀)) * Real.exp (-b * euclideanSq (z - x₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : -α * euclideanSq (p.2 - z) / (4 * (p.1 - s)) ≤
          -α * euclideanSq (p.2 - z) / (6 * t₀) := by
        rw [neg_mul, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by rw [hsdef]; linarith))
      have key : α / (6 * t₀) + -b * euclideanSq (z - x₀) -
          (-α * euclideanSq (p.2 - z) / (6 * t₀)) =
          α * (2 * euclideanSq (p.2 - z) + 2 - euclideanSq (z - x₀)) / (12 * t₀) := by
        rw [hbdef]
        ring
      have hk : 0 ≤ α * (2 * euclideanSq (p.2 - z) + 2 - euclideanSq (z - x₀)) / (12 * t₀) :=
        div_nonneg (mul_nonneg hα.le (by linarith)) (by positivity)
      linarith
    have hpow : (p.1 - s) ^ (-(d : ℝ) / 2) ≤ (t₀ / 4) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hsdef]; linarith)
        (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |G (p.1 - s) p.2 z| * |u z|
        ≤ C * (p.1 - s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (p.2 - z) / (4 * (p.1 - s))) * M :=
          mul_le_mul (hGa _ hps _ _) (hub z) (abs_nonneg _) (by positivity)
      _ ≤ C * (t₀ / 4) ^ (-(d : ℝ) / 2) *
            (Real.exp (α / (6 * t₀)) * Real.exp (-b * euclideanSq (z - x₀))) * M := by
          gcongr
      _ = bound z := by
          simp only [hbounddef, hK₀def]
          ring
  · refine Eventually.of_forall fun z => ?_
    have h1 : ContinuousAt (fun q : ℝ × Vec d × Vec d => G q.1 q.2.1 q.2.2) (t₀ - s, x₀, z) :=
      hG.continuousOn.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨show (0 : ℝ) < t₀ - s by rw [hsdef]; linarith, mem_univ _⟩)
    have h2 : ContinuousAt (fun p : ℝ × Vec d => (p.1 - s, p.2, z)) (t₀, x₀) := by fun_prop
    exact (h1.comp_of_eq h2 rfl).mul continuousAt_const

/-- **`u(t, ·)` is continuous** for every `t > 0`. -/
theorem continuous_kernelSolution (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound DyG C α) (hC : 0 ≤ C)
    (hα : 0 < α) {g : Vec d → Vec d} (hg : Measurable g)
    (hg1 : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (g y) ≤ 1) {t : ℝ} (ht : 0 < t) :
    Continuous (kernelSolution g DyG t) := by
  have h := continuousOn_kernelSolution hG hY hm hGa hB hC hα hg hg1
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hat : ContinuousAt (fun p : ℝ × Vec d => kernelSolution g DyG p.1 p.2) (t, x) :=
    h.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  exact hat.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl

end Green

/-! ## The random field -/

/-- **The constants of Proposition E.1 for the semigroup data**: one pair `C ≥ 0`, `α > 0` with
the bounds (E.7) and (E.8) for the Green function of every coefficient field
(`greenBounds_of_propositionE1`, `α = (2Λ)⁻¹`). -/
theorem exists_greenBounds_of_decayData {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    (hd : 0 < d) {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ a, HasGaussianBound (G a) C α ∧ HasGradYCylinderBound (DyG a) C α := by
  by_cases hne : Nonempty (CoefficientField d Λ)
  swap
  · exact ⟨0, 1, le_rfl, one_pos, fun a => (hne ⟨a⟩).elim⟩
  obtain ⟨a₀⟩ := hne
  have hΛ := one_le_of_coefficientField hd a₀
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [hαdef]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  have hbd : ∀ a, HasGaussianBound (G a) (Cf α) α ∧ HasGradYCylinderBound (DyG a) (Cf α) α :=
    fun a => by
      have hb := hCf a (G a) (DxG a) (DyG a) (hD.green a) α hα
      exact ⟨fun t ht x y => (hb t ht x y).1, fun t ht x y r hr =>
        le_trans (by gcongr; exact le_add_self) ((hb t ht x y).2 r hr)⟩
  have hC : 0 ≤ Cf α := by
    have h := (hbd a₀).1 1 one_pos 0 0
    simp only [sub_self, Real.one_rpow, mul_one] at h
    have e : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [e, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  exact ⟨Cf α, α, hC, hα.1, hbd⟩

/-- **Continuity of the solution (9.2) in `(t, x)` at positive times**, from Proposition E.1. -/
theorem continuousOn_semigroupSolution {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) :
    ContinuousOn (fun p : ℝ × Vec d => semigroupSolution g DyG a p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e : (fun p : ℝ × Vec 0 => semigroupSolution g DyG a p.1 p.2) = fun _ => 0 := by
      funext p
      simp [semigroupSolution, dot]
    rw [e]
    exact continuousOn_const
  obtain ⟨C, α, hC, hα, hbd⟩ := exists_greenBounds_of_decayData hE1 hd hD
  exact continuousOn_kernelSolution (hD.green a) (hD.sliceGradY a)
    (hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)) (hbd a).1 (hbd a).2 hC hα
    (hD.stationary.1.comp (measurable_const.prodMk measurable_id)) (hD.bounded a)

/-- **`u(t, ·)` is continuous for every `t > 0`** (the third conclusion of
`semigroupSolution_regular_statement`), from Proposition E.1. -/
theorem continuous_semigroupSolution {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) :
    Continuous (semigroupSolution g DyG a t) := by
  have h := continuousOn_semigroupSolution hE1 hD a
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hat : ContinuousAt (fun p : ℝ × Vec d => semigroupSolution g DyG a p.1 p.2) (t, x) :=
    h.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  exact hat.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl

/-- **The solution (9.2) is jointly measurable** in `(t, x)`, for each coefficient field. -/
theorem measurable_semigroupSolution {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) :
    Measurable (fun p : ℝ × Vec d => semigroupSolution g DyG a p.1 p.2) :=
  measurable_kernelSolution (hD.measurable_gradY.comp (measurable_const.prodMk measurable_id))
    (hD.stationary.1.comp (measurable_const.prodMk measurable_id))

end SemigroupRegularity

end QSH
