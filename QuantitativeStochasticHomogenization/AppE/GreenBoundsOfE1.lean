import QuantitativeStochasticHomogenization.AppE.GreenUniqueness
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# The bounds of Proposition E.1 for every parabolic Green function

`propositionE1_statement` gives, for each coefficient field, one parabolic Green function `P`
with the bounds (E.7)-(E.9). By the uniqueness of the parabolic Green function
(`parabolicGreenFunction_unique`) any other parabolic Green function `G` of the same field agrees
with `P` at every `t > 0`. Its spatial gradients agree with those of `P` almost everywhere on every
bounded cylinder `B_R × [ε, T]`, `ε > 0`, because weak gradients are unique
(`ae_eq_grad_of_isHalfSpaceParabolicSolution`). So `G` inherits (E.7) and (E.8)
(`greenBounds_of_propositionE1`). This is a LIBRARY theorem: it adds no Book statement.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem norm_apply_le_euclideanNorm_bounds (v : Vec d) (j : Fin d) :
    ‖v j‖ ≤ euclideanNorm v := by
  have h : v j ^ 2 ≤ ∑ i, v i * v i := by
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ j)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private theorem volume_ball_lt_top_bounds (z : Vec d) (R : ℝ) : volume (ball z R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (measure_closedBall_lt_top (x := z)
    (r := max R 0))
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun k => ?_
  exact ((norm_apply_le_euclideanNorm_bounds (y - z) k).trans
    (show euclideanNorm (y - z) < R from hy).le).trans (le_max_left _ _)

/-- If `f(·, y)` and `g(·, y)` agree `μ`-a.e. for `ν`-a.e. `y`, and both are a.e. strongly
measurable for `μ.prod ν`, then `f = g` almost everywhere for `μ.prod ν`. -/
theorem ae_eq_of_ae_ae_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f g : α × β → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = g (x, y)) : f =ᵐ[μ.prod ν] g := by
  have hsw : ∀ {F F' : α × β → ℝ}, F =ᵐ[μ.prod ν] F' → ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) = F' (x, y) :=
    fun {F F'} hF => Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hF)
  have hS : MeasurableSet {z : α × β | hf.mk f z = hg.mk g z} :=
    measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have h' : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x, y) = hg.mk g (x, y) := by
    filter_upwards [h, hsw hf.ae_eq_mk, hsw hg.ae_eq_mk] with y h1 h2 h3
    filter_upwards [h1, h2, h3] with x e1 e2 e3
    rw [← e2, ← e3, e1]
  have h'' := (Measure.ae_ae_comm (p := fun x y => hf.mk f (x, y) = hg.mk g (x, y)) hS).2 h'
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g := (Measure.ae_prod_iff_ae_ae hS).2 h''
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

/-- **Uniqueness of the gradient of a solution in `(0, ∞) × ℝ^d`**: two pairs `(v, Dv)`,
`(v', Dv')` of `IsHalfSpaceParabolicSolution` with `v = v'` at positive times have `Dv = Dv'`
almost everywhere on every cylinder `B_R × [ε, T]`, `0 < ε < T`: for almost every `t` the slices of
`Dv` and `Dv'` are locally integrable weak gradients of the same slice (`PDE.ae_eq`), and Fubini. -/
theorem ae_eq_grad_of_isHalfSpaceParabolicSolution {Λ : ℝ} {a : CoefficientField d Λ}
    {v v' : Vec d × ℝ → ℝ} {Dv Dv' : Vec d × ℝ → Vec d}
    (hv : IsHalfSpaceParabolicSolution a v Dv) (hv' : IsHalfSpaceParabolicSolution a v' Dv')
    (heq : ∀ z : Vec d × ℝ, 0 < z.2 → v z = v' z) {R ε T : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεT : ε < T) :
    Dv =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)] Dv' := by
  obtain ⟨w, hw, -⟩ := hv R hR ε T hε hεT
  obtain ⟨w', hw', -⟩ := hv' R hR ε T hε hεT
  have hBm : MeasurableSet (ball (0 : Vec d) R) := measurableSet_ball 0 R
  have hSm : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc ε T) := hBm.prod measurableSet_Icc
  have hprod : volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T) = (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc ε T)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_ball_lt_top_bounds 0 R⟩
  have : IsFiniteMeasure (volume.restrict (Icc ε T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  -- the pieces agree with `(v, Dv)` and `(v', Dv')` on the cylinder
  have hfun : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc ε T, w.toFun z = w'.toFun z := fun z hz => by
    rw [(hw z hz).1, (hw' z hz).1]
    exact heq z (hε.trans_le hz.2.1)
  suffices hgr : w.grad =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)] w'.grad by
    filter_upwards [hgr, ae_restrict_mem hSm] with z hz hzS
    rw [← (hw z hzS).2, ← (hw' z hzS).2, hz]
  have hcomp : ∀ i : Fin d,
      (fun z => w.grad z i) =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)] fun z => w'.grad z i := by
    intro i
    have hL : Integrable (fun z => w.grad z i) (volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)) := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)) := by
        rw [hprod]; infer_instance
      exact (w.gradMemL2 i).integrable one_le_two
    have hL' : Integrable (fun z => w'.grad z i) (volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)) := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc ε T)) := by
        rw [hprod]; infer_instance
      exact (w'.gradMemL2 i).integrable one_le_two
    rw [hprod] at hL hL' ⊢
    refine ae_eq_of_ae_ae_swap hL.aestronglyMeasurable hL'.aestronglyMeasurable ?_
    filter_upwards [hL.prod_left_ae, hL'.prod_left_ae, w.sliceWeakGradient,
      w'.sliceWeakGradient, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4 htI
    have h4' : PDE.HasWeakPartialDerivOn (ball (0 : Vec d) R) i (PDE.parSlice w.toFun t)
        (fun x => PDE.parSlice w'.grad t x i) := by
      intro φ hφ hφc hφs
      have e : ∫ x in ball (0 : Vec d) R, PDE.parSlice w.toFun t x * (fderiv ℝ φ x) (PDE.basisVec i) =
          ∫ x in ball (0 : Vec d) R, PDE.parSlice w'.toFun t x * (fderiv ℝ φ x) (PDE.basisVec i) :=
        setIntegral_congr_fun hBm fun x hx => by
          simp only [PDE.parSlice, hfun (x, t) ⟨hx, htI⟩]
      rw [e]
      exact h4 i φ hφ hφc hφs
    exact PDE.HasWeakPartialDerivOn.ae_eq (isOpen_ball 0 R) (show IntegrableOn _ (ball (0 : Vec d) R) volume from h1).locallyIntegrableOn
      (show IntegrableOn _ (ball (0 : Vec d) R) volume from h2).locallyIntegrableOn (h3 i) h4'
  filter_upwards [ae_all_iff.2 hcomp] with z hz
  funext i
  exact hz i

/-- The mean `L²` norm on a backward cylinder `Q_r(t, x₀)`, `r ≤ √t / 2`, of the gradient of a
solution in `(0, ∞) × ℝ^d` depends only on the solution at positive times. -/
theorem spaceTimeMeanLpNorm_backwardCylinder_congr {Λ : ℝ} {a : CoefficientField d Λ}
    {v v' : Vec d × ℝ → ℝ} {F F' : Vec d × ℝ → Vec d}
    (hv : IsHalfSpaceParabolicSolution a v F) (hv' : IsHalfSpaceParabolicSolution a v' F')
    (heq : ∀ z : Vec d × ℝ, 0 < z.2 → v z = v' z) {x₀ : Vec d} {t r : ℝ} (ht : 0 < t)
    (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    spaceTimeMeanLpNorm (backwardCylinder x₀ t r) 2 (fun z => euclideanNorm (F z)) =
      spaceTimeMeanLpNorm (backwardCylinder x₀ t r) 2 (fun z => euclideanNorm (F' z)) := by
  obtain ⟨hr0, hrt⟩ := hr
  have hr2 : r ^ 2 < t := by
    have h1 := Real.sq_sqrt ht.le
    have h2 := Real.sqrt_nonneg t
    have h3 : r ^ 2 ≤ (Real.sqrt t / 2) ^ 2 := pow_le_pow_left₀ hr0.le hrt 2
    have h4 : (Real.sqrt t / 2) ^ 2 = t / 4 := by rw [div_pow, h1]; ring
    linarith
  have hR : 0 < r + euclideanNorm x₀ := by
    have := Real.sqrt_nonneg (euclideanSq x₀)
    unfold euclideanNorm; positivity
  have hae := ae_eq_grad_of_isHalfSpaceParabolicSolution hv hv' heq hR (sub_pos.2 hr2)
    (by have := pow_pos hr0 2; linarith : t - r ^ 2 < t)
  have hsub : backwardCylinder x₀ t r ⊆ ball (0 : Vec d) (r + euclideanNorm x₀) ×ˢ Icc (t - r ^ 2) t :=
    Set.prod_mono (fun y (hy : euclideanNorm (y - x₀) < r) => show euclideanNorm (y - 0) < _ by
      have := euclideanNorm_add_le (y - x₀) x₀
      rw [sub_add_cancel] at this
      rw [sub_zero]; linarith) Ioo_subset_Icc_self
  unfold spaceTimeMeanLpNorm
  refine eLpNorm_congr_ae (Measure.ae_smul_measure ?_ _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with z hz
  rw [hz]

/-- **The bounds (E.7) and (E.8) of Proposition E.1 for every parabolic Green function**: from
`propositionE1_statement` and the uniqueness of the parabolic Green function, with the constant
`C(α)` of E.1. (E.9) is not transferred: it is a statement about a weak `y`-gradient of
`∇ₓG(t, x, ·)` for almost every `(x, t)`, and `IsParabolicGreenFunction` carries no joint
measurability of `∇ₓG` in `(t, x, y)` with which the agreement of `∇ₓG(·, ·, y)` and `∇ₓP(·, ·, y)`
for each `y` could be turned into an agreement for almost every `(x, t)` as functions of `y`. -/
theorem greenBounds_of_propositionE1 {Λ : ℝ} (hE1 : propositionE1_statement d Λ) :
    ∃ C : ℝ → ℝ, ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        -- (E.7)
        |G t x y| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) ∧
        -- (E.8)
        (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
          ENNReal.ofReal r *
              (spaceTimeMeanLpNorm (backwardCylinder x t r) 2
                  (fun z => euclideanNorm (DxG z.2 z.1 y)) +
                spaceTimeMeanLpNorm (backwardCylinder y t r) 2
                  (fun z => euclideanNorm (DyG z.2 x z.1))) ≤
            ENNReal.ofReal
              (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))) := by
  obtain ⟨C, hC⟩ := hE1
  refine ⟨C, fun a G DxG DyG hG α hα t ht x y => ?_⟩
  obtain ⟨P, DxP, DyP, hP, ⟨D2, -, hb⟩, -⟩ := hC a
  obtain ⟨h7, h8, -⟩ := hb α hα t ht x y
  have hGP : ∀ s : ℝ, 0 < s → ∀ x' y' : Vec d, G s x' y' = P s x' y' := fun s hs x' y' =>
    parabolicGreenFunction_unique d Λ a G P DxG DyG DxP DyP hG hP s hs x' y'
  refine ⟨by rw [hGP t ht]; exact h7, fun r hr => ?_⟩
  rw [spaceTimeMeanLpNorm_backwardCylinder_congr (hG.solves_fst y) (hP.solves_fst y)
      (fun z hz => hGP z.2 hz z.1 y) ht hr,
    spaceTimeMeanLpNorm_backwardCylinder_congr (hG.solves_snd x) (hP.solves_snd x)
      (fun z hz => hGP z.2 hz x z.1) ht hr]
  exact h8 r hr

end QSH
