import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersGehring
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Section 8.2: the global Meyers estimate (8.17)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19157), in the form
`meyers_8_17_statement` used by the proofs of Lemmas 8.4-8.6 and Theorem 8.3.

Filled gap: the book cites [7, Proposition B.2] for (8.17) and gives no proof (AKM 19159-19162).
No printed step is replaced. For `u ∈ f + H¹_par,⊔(I × U)` with `∂ₜu = ∇·ā∇u` and `∂ₜf = ∇·G`, the
difference `v = u - f ∈ H¹_par,⊔(I × U)` solves `∂ₜv = ∇·(ā∇v + F)` with `F = ā∇f - G`
(`isParabolicFluxSolution_subParH1`). The global Gehring step (`globalParabolicGehring`, with the
exterior density of the bounded Lipschitz domain `U`, `exists_exterior_density_of_not_subset`)
gives `‖∇v‖_{L̲^{2+δ}} ≤ C^{1/(2+δ)} ‖F‖_{L̲^{2+δ}}`; then `|∇u| ≤ |∇v| + |∇f|` and
`|F| ≤ (|Λ| + 1)(|∇f| + |G|)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `‖h‖_{L̲^s(V)} = (|V|⁻¹ ∫_V |h|^s)^{1/s}` for `h` a.e. strongly measurable on `V`. -/
theorem spaceTimeMeanLpNorm_eq_lintegral_of_aesm {V : Set (Vec d × ℝ)} {s : ℝ} (hs : 0 < s)
    {h : Vec d × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict V)) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h =
      ((volume V)⁻¹ * ∫⁻ x in V, ‖h x‖ₑ ^ s) ^ (1 / s) := by
  rw [spaceTimeMeanLpNorm, eLpNorm_eq_eLpNorm' (by simpa using hs) ENNReal.ofReal_ne_top
    (hh.smul_measure _),
    eLpNorm', lintegral_smul_measure, ENNReal.toReal_ofReal hs.le, smul_eq_mul]

/-- `|x - y| ≤ |x| + |y|` for the Euclidean norm. -/
theorem euclideanNorm_sub_le_add_gme (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x (-y)
  have hn : euclideanNorm (-y) = euclideanNorm y := by
    rw [← neg_one_smul ℝ y, euclideanNorm_smul_abs, abs_neg, abs_one, one_mul]
  rwa [← sub_eq_add_neg, hn] at h

/-- **The global Meyers estimate (8.17)**: for `d ≥ 2`, a Lipschitz domain `U ⊆ □₀`, and
`δ ∈ (0, δ₀]`, `‖∇u‖_{L̲^{2+δ}(I × U)} ≤ C ‖f‖_{W̲^{1,2+δ}_par(I × U)}` for the solution
`u ∈ f + H¹_par,⊔(I × U)` of `∂ₜu - ∇·ā∇u = 0`.

Filled gap (AKM 19150-19162, cited from [7, Proposition B.2]; the route of Theorem C.7): Gehring's
lemma on the reverse Hölder inequality for the zero extension of `∇(u - f)`
(`globalParabolicGehring`), then the triangle inequality. -/
theorem meyers_8_17 : meyers_8_17_statement := by
  intro d Λ hd U hUL hUsub
  have hd0 : 0 < d := by omega
  have hU : IsOpen U := hUL.1
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨a, ha, hden⟩ := exists_exterior_density_of_not_subset hd0 hUL hUb
  obtain ⟨δ₀, CG, hδ₀, hCG, hG⟩ := globalParabolicGehring hd Λ ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ _ ht _ => ?_⟩
  set s : ℝ := 2 + δ with hsdef
  have hs : 0 < s := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set K₁ := CG ^ (1 / s) * (|Λ| + 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ + 1, by positivity, ?_⟩
  intro aBar hsym hā f G hW u hDir hu
  set Ω := U ×ˢ Ioo t₀ t₁ with hΩdef
  have hΩt : volume Ω ≠ ⊤ := by
    rw [hΩdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
  obtain ⟨-, hfg, hGp, hfsol⟩ := hW
  have hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict Ω) := fun i =>
    (hGp i).mono_exponent (by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  -- `v = u - f` and `F = ā∇f - G`
  set v := subParH1 hU.measurableSet u f with hvdef
  set F : Vec d × ℝ → Vec d := fun z => aBar.mulVec (f.grad z) - G z with hFdef
  have hmulVec : ∀ i, MemLp (fun z => aBar.mulVec (f.grad z) i) 2 (volume.restrict Ω) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum (f := fun j p => aBar i j * f.grad p j) Finset.univ
      fun j _ => (f.gradMemL2 j).const_mul (aBar i j)
  have hF2 : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict Ω) := fun i =>
    (hmulVec i).sub (hG2 i)
  have hvsol : IsParabolicFluxSolution U (Ioo t₀ t₁) v
      (fun z => aBar.mulVec (v.grad z) + F z) := by
    have h := isParabolicFluxSolution_subParH1 hU.measurableSet hu hfsol
    have e : (fun z => aBar.mulVec (u.grad z) - G z) =
        fun z => aBar.mulVec (v.grad z) + F z := by
      funext z
      show aBar.mulVec (u.grad z) - G z =
        aBar.mulVec (u.grad z - f.grad z) + (aBar.mulVec (f.grad z) - G z)
      rw [Matrix.mulVec_sub]
      abel
    rw [e] at h
    exact h
  have hgehr := hG U hU hUt hden t₀ t₁ ht aBar hsym hā v F hF2 hDir hvsol δ hδ hδδ₀
  -- the normalized norms
  set μ := (volume Ω)⁻¹ • volume.restrict Ω with hμ
  have hNv : AEStronglyMeasurable (fun z => euclideanNorm (v.grad z)) (volume.restrict Ω) :=
    (memLp_euclideanNorm_of_coord_any v.gradMemL2).aestronglyMeasurable
  have hNu : AEStronglyMeasurable (fun z => euclideanNorm (u.grad z)) (volume.restrict Ω) :=
    (memLp_euclideanNorm_of_coord_any u.gradMemL2).aestronglyMeasurable
  have hNF : AEStronglyMeasurable (fun z => euclideanNorm (F z)) (volume.restrict Ω) :=
    (memLp_euclideanNorm_of_coord_any hF2).aestronglyMeasurable
  -- `‖∇v‖ ≤ C^{1/s} ‖F‖`
  have hstep_v : spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (v.grad z)) ≤
      ENNReal.ofReal (CG ^ (1 / s)) *
        spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (F z)) := by
    rw [spaceTimeMeanLpNorm_eq_lintegral_of_aesm hs hNv,
      spaceTimeMeanLpNorm_eq_lintegral_of_aesm hs hNF,
      ← ENNReal.ofReal_rpow_of_nonneg hCG.le (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc (volume Ω)⁻¹ * ∫⁻ x in Ω, ‖euclideanNorm (v.grad x)‖ₑ ^ s
        ≤ (volume Ω)⁻¹ * (ENNReal.ofReal CG * ∫⁻ x in Ω, ‖euclideanNorm (F x)‖ₑ ^ s) := by
          gcongr
      _ = ENNReal.ofReal CG * ((volume Ω)⁻¹ * ∫⁻ x in Ω, ‖euclideanNorm (F x)‖ₑ ^ s) := by
          ring
  -- `‖F‖ ≤ (|Λ| + 1)(‖∇f‖ + ‖G‖)`
  have hstep_F : spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (F z)) ≤
      ENNReal.ofReal (|Λ| + 1) *
        (spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (f.grad z)) +
          spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (G z))) := by
    unfold spaceTimeMeanLpNorm
    rw [← hμ]
    set A : Vec d × ℝ → ℝ := fun z => euclideanNorm (f.grad z) with hA
    set B : Vec d × ℝ → ℝ := fun z => euclideanNorm (G z) with hB
    have hsm : eLpNorm (fun z => (|Λ| + 1) * (A + B) z) (ENNReal.ofReal s) μ =
        ‖|Λ| + 1‖ₑ * eLpNorm (A + B) (ENNReal.ofReal s) μ :=
      eLpNorm_const_smul (|Λ| + 1) (A + B) (ENNReal.ofReal s) μ
    calc eLpNorm (fun z => euclideanNorm (F z)) (ENNReal.ofReal s) μ
        ≤ eLpNorm (fun z => (|Λ| + 1) * (A + B) z) (ENNReal.ofReal s) μ := by
          refine eLpNorm_mono_real (hNF.smul_measure _) fun z => ?_
          rw [Real.norm_of_nonneg (euclideanNorm_nonneg_rh _)]
          have h1 := euclideanNorm_sub_le_add_gme (aBar.mulVec (f.grad z)) (G z)
          have h2 := euclideanNorm_mulVec_le_brh hsym hā (f.grad z)
          have hA0 : 0 ≤ A z := euclideanNorm_nonneg_rh _
          have hB0 : 0 ≤ B z := euclideanNorm_nonneg_rh _
          have hΛ : 0 ≤ |Λ| := abs_nonneg Λ
          show euclideanNorm (aBar.mulVec (f.grad z) - G z) ≤ (|Λ| + 1) * (A z + B z)
          nlinarith
      _ = ENNReal.ofReal (|Λ| + 1) * eLpNorm (A + B) (ENNReal.ofReal s) μ := by
          rw [hsm, Real.enorm_eq_ofReal (by positivity)]
      _ ≤ ENNReal.ofReal (|Λ| + 1) *
            (eLpNorm A (ENNReal.ofReal s) μ + eLpNorm B (ENNReal.ofReal s) μ) := by
          gcongr
          exact eLpNorm_add_le hq1
  -- `‖∇u‖ ≤ ‖∇v‖ + ‖∇f‖`
  have hstep_u : spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (u.grad z)) ≤
      spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (v.grad z)) +
        spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (f.grad z)) := by
    unfold spaceTimeMeanLpNorm
    rw [← hμ]
    set A : Vec d × ℝ → ℝ := fun z => euclideanNorm (v.grad z) with hA
    set B : Vec d × ℝ → ℝ := fun z => euclideanNorm (f.grad z) with hB
    calc eLpNorm (fun z => euclideanNorm (u.grad z)) (ENNReal.ofReal s) μ
        ≤ eLpNorm (A + B) (ENNReal.ofReal s) μ := by
          refine eLpNorm_mono_real (hNu.smul_measure _) fun z => ?_
          rw [Real.norm_of_nonneg (euclideanNorm_nonneg_rh _)]
          have e : u.grad z = v.grad z + f.grad z := by
            show u.grad z = (u.grad z - f.grad z) + f.grad z
            abel
          rw [e]
          exact euclideanNorm_add_le _ _
      _ ≤ _ := eLpNorm_add_le hq1
  -- assembly
  set Nf := spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) f.toFun
  set Na := spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (f.grad z))
  set Nb := spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (G z))
  have hfin : ENNReal.ofReal (CG ^ (1 / s)) * (ENNReal.ofReal (|Λ| + 1) * (Na + Nb)) + Na ≤
      ENNReal.ofReal (K₁ + 1) * (Nf + Na + Nb) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hK₁,
      ENNReal.ofReal_add hK₁0 zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_assoc]
      exact le_add_self
    · calc Na ≤ Nf + Na := le_add_self
        _ ≤ Nf + Na + Nb := le_self_add
  calc spaceTimeMeanLpNorm Ω (ENNReal.ofReal s) (fun z => euclideanNorm (u.grad z))
      ≤ ENNReal.ofReal (CG ^ (1 / s)) * (ENNReal.ofReal (|Λ| + 1) * (Na + Nb)) + Na :=
        hstep_u.trans (add_le_add_left
          (hstep_v.trans (mul_le_mul_of_nonneg_left hstep_F (by positivity))) _)
    _ ≤ _ := hfin

end QSH
