import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaDivergence

/-!
# The weak Poisson equation for the heat-selected flux gradient

The ordering of the heat formula determines the sign of the curl in the weak equation.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A finite heat window transfers a tested mixed derivative to the trace of the Hessian. -/
theorem integral_heatHessianWindow_coordinateDerivative {f ψ : Vec d → ℝ}
    (hf : Measurable f) (hmom : HasGaussianMoments f) (hψ : IsSmoothCompact ψ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Fin d) :
    (∑ k, ∫ x, heatHessianWindow a b i k f x * coordinateDerivative k ψ x) =
      ∫ y, f y * (heatConv b (coordinateDerivative i ψ) y -
        heatConv a (coordinateDerivative i ψ) y) := by
  have hcomm (k : Fin d) :
      heatHessianWindow a b i k (coordinateDerivative k ψ) =
        heatHessianWindow a b k k (coordinateDerivative i ψ) := by
    rw [heatHessianWindow_eq_kconv ha i k (hψ.coordinateDerivative k),
      heatHessianWindow_eq_kconv ha k k (hψ.coordinateDerivative i)]
    congr 1
    rw [coordinateDerivative_comm_top hψ.1 i k]
  calc
    _ = ∑ k, ∫ x, f x * heatHessianWindow a b k k (coordinateDerivative i ψ) x := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show (∫ x, heatHessianWindow a b i k f x * coordinateDerivative k ψ x) =
          ∫ x, coordinateDerivative k ψ x * heatHessianWindow a b i k f x by
            simp_rw [mul_comm]]
      rw [integral_mul_heatHessianWindow_comm hf hmom (hψ.coordinateDerivative k) ha hab,
        hcomm k]
    _ = ∑ k, ∫ x, coordinateDerivative i ψ x * heatHessianWindow a b k k f x := by
      apply Finset.sum_congr rfl
      intro k _
      exact (integral_mul_heatHessianWindow_comm hf hmom (hψ.coordinateDerivative i) ha hab k k).symm
    _ = ∫ x, coordinateDerivative i ψ x * ∑ k, heatHessianWindow a b k k f x := by
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun k _ =>
        (heatHessianWindow_duality hf hmom (hψ.coordinateDerivative i) ha hab k k).1]
    _ = _ := integral_mul_sum_heatHessianWindow hf hmom (hψ.coordinateDerivative i) ha hab


private theorem memLp_ball_of_nat {u : Vec d → ℝ}
    (h : ∀ N : ℕ, MemLp u 2 (volume.restrict (ball 0 ((N : ℝ) + 1))))
    (R : ℝ) : MemLp u 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  apply (h N).mono_measure
  apply Measure.restrict_mono _ le_rfl
  intro x hx
  simp only [ball, mem_ofPred_eq] at hx ⊢
  linarith

private theorem tendsto_heatSelectedGradient_test {g : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (hG : IsHeatSelectedFluxGradient g G)
    (i j k : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Tendsto (fun n : ℕ => ∫ x, iteratedHeatGradientTruncation g n n i j k x *
        coordinateDerivative k ψ x) atTop
      (𝓝 (∫ x, G i j x k * coordinateDerivative k ψ x)) := by
  have htest := hψ.coordinateDerivative k
  obtain ⟨ρ, _, hρ⟩ := htest.exists_support_ball
  obtain ⟨R, hR⟩ := exists_nat_gt ρ
  have hcl : IsClosed {x : Vec d | euclideanNorm x ≤ ρ} :=
    isClosed_le (by unfold euclideanNorm euclideanSq dot; fun_prop) continuous_const
  have hs : tsupport (coordinateDerivative k ψ) ⊆ ball 0 ((R : ℝ) + 1) := by
    refine (closure_minimal (fun x hx => hρ x hx) hcl).trans fun x hx => ?_
    have hx' : euclideanNorm x ≤ ρ := hx
    show euclideanNorm (x - 0) < (R : ℝ) + 1
    rw [sub_zero]
    linarith
  have hu : ∀ r : ℝ, MemLp (fun x => G i j x k) 2 (volume.restrict (ball 0 r)) := by
    intro r
    apply memLp_ball_of_nat (u := fun x => G i j x k) _ r
    intro N
    exact (hG i j k N).2.2.1
  have hun : ∀ n r, MemLp (fun x => iteratedHeatGradientTruncation g n n i j k x) 2
      (volume.restrict (ball 0 r)) := by
    intro n r
    apply memLp_ball_of_nat (u := fun x => iteratedHeatGradientTruncation g n n i j k x) _ r
    intro N
    exact (hG i j k N).2.1 n n
  have hlim := (hG i j k R).2.2.2.comp tendsto_atTop_diagonal
  exact tendsto_integral_mul_of_eLpNorm
    (u := fun x => G i j x k)
    (un := fun n x => iteratedHeatGradientTruncation g n n i j k x)
    (φ := coordinateDerivative k ψ) (ρ := (R : ℝ) + 1)
    hu hun htest.1.continuous htest.2 hs hlim

private theorem integral_coordinateDerivative_eq_zero {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) (i : Fin d) : ∫ x, coordinateDerivative i ψ x = 0 := by
  have hdint : Integrable (coordinateDerivative i ψ) :=
    (hψ.coordinateDerivative i).1.continuous.integrable_of_hasCompactSupport
      (hψ.coordinateDerivative i).2
  have hψint : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := fun _ : Vec d => (1 : ℝ)) (g := ψ)
    (v := unitVector i) (by simp) (by simp only [one_mul]; exact hdint)
    (by simp only [one_mul]; exact hψint)
    (fun x _ => differentiableAt_const _) (fun x _ => hψ.1.differentiable (by simp) x)
  simpa [coordinateDerivative] using h

private theorem integrable_mul_heatConv_of_moments {f ψ : Vec d → ℝ}
    (hf : Measurable f) (hmom : HasGaussianMoments f) (hψ : IsSmoothCompact ψ)
    {t : ℝ} (ht : 0 < t) : Integrable fun y => f y * heatConv t ψ y := by
  refine (integrable_abs_mul_heatSmoothing hf hmom hψ ht).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · have hjoint : StronglyMeasurable fun p : Vec d × Vec d =>
        euclideanHeatKernel t (p.1 - p.2) * ψ p.2 :=
      (((measurable_euclideanHeatKernel_joint (d := d)).comp (measurable_const.prodMk
        (measurable_fst.sub measurable_snd))).mul
        (hψ.1.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact hf.aestronglyMeasurable.mul hjoint.integral_prod_right'.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold heatConv
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1
    funext x
    rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]

private theorem tendsto_heatHessian_trace_test {f ψ : Vec d → ℝ}
    (hf : Measurable f) (hmom : HasGaussianMoments f) (hψ : IsSmoothCompact ψ)
    {c R₀ A κ : ℝ} (hpair : HasScalePairingBound (fun y => f y - c) R₀ A κ)
    (hR₀ : 0 < R₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hmomc : HasGaussianMoments fun y => f y - c) (i : Fin d) :
    Tendsto (fun n : ℕ => ∫ y, f y *
      (heatConv ((n + 1 : ℕ) : ℝ) (coordinateDerivative i ψ) y -
       heatConv (((n + 1 : ℕ) : ℝ)⁻¹) (coordinateDerivative i ψ) y)) atTop
      (𝓝 (-(∫ y, f y * coordinateDerivative i ψ y))) := by
  have hu := tendsto_integral_mul_heatConv_atTop hf hmom (hψ.coordinateDerivative i)
    hpair hR₀ hA hκ hmomc
  have hl := tendsto_integral_mul_heatConv_zero hf hmom (hψ.coordinateDerivative i)
  have H := hu.sub hl
  simp only [integral_coordinateDerivative_eq_zero hψ i, mul_zero, zero_sub] at H
  apply H.congr
  intro n
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_heatConv_of_moments hf hmom (hψ.coordinateDerivative i)
    (by positivity)) (integrable_mul_heatConv_of_moments hf hmom (hψ.coordinateDerivative i)
    (natCast_succ_inv_pos n))]


private theorem integral_heatGradientTruncation_gradient {g : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) (n : ℕ) (i j : Fin d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∑ k, ∫ x, iteratedHeatGradientTruncation g n n i j k x * coordinateDerivative k ψ x) =
      (∫ y, g y j * (heatConv ((n + 1 : ℕ) : ℝ) (coordinateDerivative i ψ) y -
        heatConv (((n + 1 : ℕ) : ℝ)⁻¹) (coordinateDerivative i ψ) y)) -
      ∫ y, g y i * (heatConv ((n + 1 : ℕ) : ℝ) (coordinateDerivative j ψ) y -
        heatConv (((n + 1 : ℕ) : ℝ)⁻¹) (coordinateDerivative j ψ) y) := by
  have ha := natCast_succ_inv_pos n
  have hab := natCast_succ_inv_le_natCast_succ n n
  have hsplit (k : Fin d) :
      (∫ x, iteratedHeatGradientTruncation g n n i j k x * coordinateDerivative k ψ x) =
        (∫ x, heatHessianTruncation n n i k (fun y => g y j) x * coordinateDerivative k ψ x) -
        ∫ x, heatHessianTruncation n n j k (fun y => g y i) x * coordinateDerivative k ψ x := by
    have hj := (heatHessianWindow_duality (hg.measurable j) (hg.moments j)
      (hψ.coordinateDerivative k) ha hab i k).1
    have hi := (heatHessianWindow_duality (hg.measurable i) (hg.moments i)
      (hψ.coordinateDerivative k) ha hab j k).1
    have hj' : Integrable (fun x => heatHessianTruncation n n i k (fun y => g y j) x *
        coordinateDerivative k ψ x) := by
      apply hj.congr
      exact Eventually.of_forall fun x => mul_comm _ _
    have hi' : Integrable (fun x => heatHessianTruncation n n j k (fun y => g y i) x *
        coordinateDerivative k ψ x) := by
      apply hi.congr
      exact Eventually.of_forall fun x => mul_comm _ _
    simp_rw [hg.truncation_eq, sub_mul]
    exact integral_sub hj' hi'
  simp_rw [hsplit, Finset.sum_sub_distrib]
  change (∑ k, ∫ x, heatHessianWindow (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ)
      i k (fun y => g y j) x * coordinateDerivative k ψ x) -
    (∑ k, ∫ x, heatHessianWindow (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ)
      j k (fun y => g y i) x * coordinateDerivative k ψ x) = _
  rw [integral_heatHessianWindow_coordinateDerivative (hg.measurable j) (hg.moments j) hψ ha hab,
    integral_heatHessianWindow_coordinateDerivative (hg.measurable i) (hg.moments i) hψ ha hab]

/-- The deterministic weak Poisson identity for the gradient selected by the heat formula. -/
theorem integral_heatSelectedGradient_gradient {g : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) {G : Fin d → Fin d → Vec d → Vec d}
    (hG : IsHeatSelectedFluxGradient g G) {c : Vec d} {R₀ A κ : ℝ}
    (hpair : ∀ j, HasScalePairingBound (fun y => g y j - c j) R₀ A κ)
    (hR₀ : 0 < R₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hmomc : ∀ j, HasGaussianMoments fun y => g y j - c j)
    (i j : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∑ k, ∫ x, G i j x k * coordinateDerivative k ψ x) =
      (∫ x, g x i * coordinateDerivative j ψ x) -
        ∫ x, g x j * coordinateDerivative i ψ x := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d))
    (fun k _ => tendsto_heatSelectedGradient_test hG i j k hψ)
  have hj := tendsto_heatHessian_trace_test (hg.measurable j) (hg.moments j) hψ
    (hpair j) hR₀ hA hκ (hmomc j) i
  have hi := tendsto_heatHessian_trace_test (hg.measurable i) (hg.moments i) hψ
    (hpair i) hR₀ hA hκ (hmomc i) j
  have h := hj.sub hi
  have heq := tendsto_nhds_unique hsum
    (h.congr fun n => (integral_heatGradientTruncation_gradient hg n i j hψ).symm)
  linarith


/-- The weak Poisson identity in dot-product form. -/
theorem integral_dot_heatSelectedGradient_gradient {g : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) {G : Fin d → Fin d → Vec d → Vec d}
    (hG : IsHeatSelectedFluxGradient g G) {c : Vec d} {R₀ A κ : ℝ}
    (hpair : ∀ j, HasScalePairingBound (fun y => g y j - c j) R₀ A κ)
    (hR₀ : 0 < R₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hmomc : ∀ j, HasGaussianMoments fun y => g y j - c j)
    (i j : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, dot (G i j x) (gradient ψ x)) =
      (∫ x, g x i * coordinateDerivative j ψ x) -
        ∫ x, g x j * coordinateDerivative i ψ x := by
  have hint (k : Fin d) : Integrable (fun x => G i j x k * coordinateDerivative k ψ x) := by
    have hu : ∀ r : ℝ, MemLp (fun x => G i j x k) 2 (volume.restrict (ball 0 r)) := by
      intro r
      apply memLp_ball_of_nat (u := fun x => G i j x k) _ r
      intro N
      exact (hG i j k N).2.2.1
    simpa only [smul_eq_mul] using
      (locallyIntegrable_of_memLp_ball hu).integrable_smul_right_of_hasCompactSupport
        (hψ.coordinateDerivative k).1.continuous (hψ.coordinateDerivative k).2
  unfold dot gradient
  rw [integral_finsetSum _ fun k _ => hint k]
  exact integral_heatSelectedGradient_gradient hg hG hpair hR₀ hA hκ hmomc i j hψ

end QSH
