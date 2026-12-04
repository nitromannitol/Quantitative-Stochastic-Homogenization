import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic
import QuantitativeStochasticHomogenization.Ch11.Sec01.MonotoneFluxCaccioppoli

/-!
# Lemma 11.1: Caccioppoli inequality for the nonlinear equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.1, Lemma 11.1 and (11.14): for `u, v ∈ L(B_r)` (weak solutions in `B_r` of
`-∇·D_pL(∇·, x) = 0`), `‖∇u - ∇v‖_{L̲²(B_{r/2})} ≤ (C/r) ‖u - v - (u - v)_{B_r}‖_{L̲²(B_r)}`
with `C(d, Λ) < ∞`.

The proof applies the abstract Caccioppoli inequality for a monotone flux
(`caccioppoli_of_monotoneFlux`) to `w = u - v`, `h = ∇u - ∇v` and the flux difference
`F = D_pL(∇u, ·) - D_pL(∇v, ·)`, which satisfies (11.6) and (11.7) pointwise and is weakly
divergence free; the statement is then converted from root mean squares to normalized
`L²` norms in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The weak divergence of a difference of two weakly divergence-free fields. -/
private theorem hasWeakDivergence_sub_zero {U : Set (Vec d)} {F₁ F₂ : Vec d → Vec d}
    (H₁ : HasWeakDivergence U F₁ (fun _ => 0)) (H₂ : HasWeakDivergence U F₂ (fun _ => 0)) :
    HasWeakDivergence U (fun x => F₁ x - F₂ x) (fun _ => 0) := by
  have hint : ∀ {F : Vec d → Vec d}, (∀ i, LocallyIntegrableOn (fun x => F x i) U volume) →
      ∀ {ψ : Vec d → ℝ}, IsSpatialTest U ψ →
      IntegrableOn (fun x => dot (F x) (gradient ψ x)) U volume := by
    intro F hF ψ hψ
    unfold dot
    exact integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (hF i) (isSpatialTest_coordinateDerivative hψ i)
  refine ⟨fun i => (H₁.1 i).sub (H₂.1 i), H₁.2.1, fun ψ hψ => ?_⟩
  have e1 : (fun x => dot (F₁ x - F₂ x) (gradient ψ x)) =
      fun x => dot (F₁ x) (gradient ψ x) - dot (F₂ x) (gradient ψ x) := by
    funext x
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [e1, integral_sub (hint H₁.1 hψ) (hint H₂.1 hψ), H₁.2.2 ψ hψ, H₂.2.2 ψ hψ]
  simp

/-- The Euclidean norm of a vector field with square integrable coordinates is square
integrable. -/
private theorem memLp_euclideanNorm_of_coord {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 μ) : MemLp (fun x => euclideanNorm (G x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hG i).aestronglyMeasurable.mul (hG i).aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hpt : (fun x => euclideanNorm (G x) ^ 2) = fun x => ∑ i, (G x i) ^ 2 := by
    funext x
    have h0 : 0 ≤ euclideanSq (G x) := PDE.vecNormSq_nonneg _
    rw [euclideanNorm, Real.sq_sqrt h0]
    simp only [euclideanSq, dot, sq]
  rw [hpt]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

/-- On a set of finite positive volume, the normalized `L²` norm of an `L²` function is the
root mean square. -/
private theorem volume_inv_rpow_mul_eLpNorm_two {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    (volume U)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm f 2 (volume.restrict U) =
      ENNReal.ofReal (scalarRms volume U f) := by
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have e : (volume U)⁻¹ = ENNReal.ofReal ((volume U).toReal⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hUt]
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, e,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hpos.le) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hint : ∫ x in U, ‖f x‖ ^ (ENNReal.toReal 2) = ∫ x in U, f x ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖f x‖ ^ (2 : ℝ) = f x ^ 2
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ ∫ x in U, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [hint, scalarRms, setAverage_eq, smul_eq_mul, measureReal_def, Real.sqrt_eq_rpow,
    Real.mul_rpow (inv_nonneg.mpr hpos.le) hnn, ENNReal.toReal_ofNat]
  simp only [one_div]

/-- The volume of a ball is positive and finite. -/
private theorem volume_ball_pos_ne_top {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : Vec d) r) ≠ 0 ∧ volume (ball (0 : Vec d) r) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) hr]
  have := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) hr
  exact ⟨(ENNReal.toReal_pos_iff.mp this).1.ne', (ENNReal.toReal_pos_iff.mp this).2.ne⟩

/-- A function that is square integrable on every compact subset of the ball `B_r` is square
integrable on every smaller ball `B_ρ`, `ρ < r`. -/
private theorem memLp_ball_of_forall_compact {r : ℝ} (hr : 0 < r) {β : Type*}
    [NormedAddCommGroup β]
    {f : Vec d → β}
    (hf : ∀ V : Set (Vec d), IsCompact V → V ⊆ ball 0 r → MemLp f 2 (volume.restrict V))
    {ρ : ℝ} (hρ : ρ < r) : MemLp f 2 (volume.restrict (ball 0 ρ)) := by
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · have : ball (0 : Vec d) ρ = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hx' : euclideanNorm (x - 0) < ρ := hx
      exact absurd hx' (not_lt.mpr (hρ0.trans (Real.sqrt_nonneg _)))
    rw [this, Measure.restrict_empty]
    exact memLp_measure_zero
  · have hsub : PDE.euclideanClosedBall (0 : Vec d) ρ ⊆ ball 0 r := by
      rw [ball_eq_euclideanBall (0 : Vec d) hr]
      exact euclideanClosedBall_subset_euclideanBall hρ0.le hρ
    refine (hf _ (PDE.isCompact_euclideanClosedBall 0 hρ0.le) hsub).mono_measure
      (Measure.restrict_mono ?_ le_rfl)
    rw [ball_eq_euclideanBall (0 : Vec d) hρ0]
    exact PDE.euclideanBall_subset_euclideanClosedBall 0 ρ

/-- The root mean square of the Euclidean norm of a vector field is its vector root mean
square. -/
private theorem scalarRms_euclideanNorm {U : Set (Vec d)} (G : Vec d → Vec d) :
    scalarRms volume U (fun x => euclideanNorm (G x)) = vectorRms volume U G := by
  have hfun : ∀ x, euclideanNorm (G x) ^ 2 = euclideanSq (G x) := fun x => by
    have h0 : 0 ≤ euclideanSq (G x) := PDE.vecNormSq_nonneg _
    exact Real.sq_sqrt h0
  simp only [scalarRms, vectorRms, hfun]

/-- **Lemma 11.1 (Caccioppoli inequality).** There is `C(d, Λ) < ∞` such that, for every
`r > 0` and `u, v ∈ L(B_r)`,
`‖∇u - ∇v‖_{L̲²(B_{r/2})} ≤ (C/r) ‖u - v - (u - v)_{B_r}‖_{L̲²(B_r)}`, see (11.14). -/
theorem lemma_11_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (L : Lagrangian d Λ K) (r : ℝ), 0 < r →
      ∀ (u v : Vec d → ℝ) (gu gv : Vec d → Vec d),
      L.IsSolution (ball 0 r) u gu → L.IsSolution (ball 0 r) v gv →
      (volume (ball (0 : Vec d) (r / 2)))⁻¹ ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => euclideanNorm (gu x - gv x)) 2 (volume.restrict (ball 0 (r / 2))) ≤
        ENNReal.ofReal (C / r) * ((volume (ball (0 : Vec d) r))⁻¹ ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => u x - v x - ⨍ y in ball 0 r, (u y - v y) ∂volume) 2
            (volume.restrict (ball 0 r))) := by
  obtain ⟨C, hC, hcac⟩ := caccioppoli_of_monotoneFlux (d := d) hΛ
  refine ⟨C, hC, ?_⟩
  intro K L r hr u v gu gv hu hv
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨hr0, hrt⟩ := volume_ball_pos_ne_top (d := d) hr
  obtain ⟨hr20, hr2t⟩ := volume_ball_pos_ne_top (d := d) hr2
  by_cases htop : eLpNorm (fun x => u x - v x - ⨍ y in ball 0 r, (u y - v y) ∂volume) 2
      (volume.restrict (ball 0 r)) = ⊤
  · have hne : (volume (ball (0 : Vec d) r))⁻¹ ^ (1 / 2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.inv_pos.mpr hrt) (ENNReal.inv_ne_top.mpr hr0)).ne'
    have hne' : ENNReal.ofReal (C / r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [htop, ENNReal.mul_top hne, ENNReal.mul_top hne']
    exact le_top
  have hmemc : MemLp (fun x => u x - v x - ⨍ y in ball 0 r, (u y - v y) ∂volume) 2
      (volume.restrict (ball (0 : Vec d) r)) := lt_top_iff_ne_top.mpr htop
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr hrt
  have hw : MemLp (fun x => u x - v x) 2 (volume.restrict (ball (0 : Vec d) r)) := by
    have e : (fun x => u x - v x) = (fun x => u x - v x - ⨍ y in ball (0 : Vec d) r,
        (u y - v y) ∂volume) + fun _ => ⨍ y in ball (0 : Vec d) r, (u y - v y) ∂volume := by
      funext x
      simp
    rw [e]
    exact hmemc.add (memLp_const _)
  have hh : ∀ ρ : ℝ, ρ < r →
      MemLp (fun x => gu x - gv x) 2 (volume.restrict (ball (0 : Vec d) ρ)) := fun ρ hρ =>
    (memLp_ball_of_forall_compact hr (fun V hV hVs => (hu.1.2 V hV hVs).2) hρ).sub
      (memLp_ball_of_forall_compact hr (fun V hV hVs => (hv.1.2 V hV hVs).2) hρ)
  have hineq := hcac r hr (fun x => u x - v x) (fun x => gu x - gv x)
    (fun x => L.flux (gu x) x - L.flux (gv x) x) hw hh (hasWeakGradient_sub hu.1.1 hv.1.1)
    (hasWeakDivergence_sub_zero hu.2 hv.2)
    (Filter.Eventually.of_forall fun x => L.euclideanSq_le_dot_flux_sub (gu x) (gv x) x)
    (Filter.Eventually.of_forall fun x => L.euclideanNorm_flux_sub_le (gu x) (gv x) x)
  have hhalf : ∀ i, MemLp (fun x => (gu x - gv x) i) 2
      (volume.restrict (ball (0 : Vec d) (r / 2))) := fun i =>
    (hh (r / 2) (by linarith)).eval i
  rw [volume_inv_rpow_mul_eLpNorm_two hr20 hr2t (memLp_euclideanNorm_of_coord hhalf),
    volume_inv_rpow_mul_eLpNorm_two hr0 hrt hmemc, scalarRms_euclideanNorm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hineq

end QSH
