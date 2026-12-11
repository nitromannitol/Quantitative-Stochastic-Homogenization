import QuantitativeStochasticHomogenization.AppE.PropositionE1Columns
import QuantitativeStochasticHomogenization.Ch03.Sec04.MeasurableRepresentative

/-!
# Proposition E.1 from Lemma E.8: `P` is the parabolic Green function

Third piece of the proof of Proposition E.1 from Lemma E.8 (AKM.txt 30754-30790): with
`P(t, x, y) := u_y(x, t)` (`PropositionE1.green`), "(E.2) is valid, and (E.3), (E.4) follow by
Lemma E.8".

* `repGrad`: a gradient representative chosen by mollification, `limsup_n ∫ f(w) ∂ᵢρₙ(y - w) dw`.
  For a family `f_q` jointly measurable in `(q, y)` it is jointly measurable
  (`measurable_repGrad`), and it is the weak gradient almost everywhere (`repGrad_ae_eq`,
  Lebesgue differentiation). The gradients of the columns of Lemma E.8 are chosen separately for
  each pole, so they need not be measurable in the pole; (E.9) needs `∇ₓP(t, x, y)` as a function
  of `y`.
* `isHalfSpaceParabolicSolution_congr`: a half-space solution keeps solving after changing the
  function at nonpositive times and the gradient on a null set of each slice.
* `isParabolicGreenFunction_green`: (E.1)-(E.4), with `∇_yP(t, x, ·) := repGrad P(t, x, ·)` and
  `∇ₓP(t, x, y) := ∇_yP(t, y, x)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-! ## A measurable gradient representative -/

/-- The `n`-th mollifier `ρₙ`. -/
def moll (d n : ℕ) : Vec d → ℝ := (representativeBump d n).normed volume

/-- The `n`-th mollified derivative `∫ f(w) ∂ᵢρₙ(y - w) dw` (`= (ρₙ ⋆ ∂ᵢf)(y)` weakly). -/
def gradObs (n : ℕ) (f : Vec d → ℝ) (y : Vec d) (i : Fin d) : ℝ :=
  ∫ w, f w * coordinateDerivative i (moll d n) (y - w)

/-- **The mollified gradient representative** `limsup_n (ρₙ ⋆ ∇f)(y)`. -/
def repGrad (f : Vec d → ℝ) (y : Vec d) : Vec d :=
  fun i => limsup (fun n => gradObs n f y i) atTop

/-- The mollifiers are smooth. -/
theorem contDiff_moll (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (moll d n) :=
  (representativeBump d n).contDiff_normed

/-- The derivative of the reflected translate `w ↦ ρₙ(y - w)`. -/
theorem coordinateDerivative_moll_sub (n : ℕ) (y : Vec d) (i : Fin d) (w : Vec d) :
    coordinateDerivative i (fun w => moll d n (y - w)) w =
      -coordinateDerivative i (moll d n) (y - w) := by
  have h1 : HasFDerivAt (moll d n) (fderiv ℝ (moll d n) (y - w)) (y - w) :=
    (((contDiff_moll n).differentiable (by simp)) (y - w)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Vec d => y - w) (-ContinuousLinearMap.id ℝ (Vec d)) w :=
    (hasFDerivAt_id w).const_sub y
  have h3 : HasFDerivAt (fun w => moll d n (y - w))
      ((fderiv ℝ (moll d n) (y - w)).comp (-ContinuousLinearMap.id ℝ (Vec d))) w :=
    h1.comp w h2
  simp only [coordinateDerivative]
  rw [h3.fderiv]
  simp

/-- The mollified derivative of a function with a weak gradient is the mollified weak gradient. -/
theorem gradObs_eq {f : Vec d → ℝ} {g : Vec d → Vec d} (hfg : HasWeakGradient univ f g) (n : ℕ)
    (y : Vec d) (i : Fin d) : gradObs n f y i = ∫ w, moll d n (y - w) * g w i := by
  have hφ : IsSpatialTest univ (fun w => moll d n (y - w)) :=
    ⟨(contDiff_moll n).comp (contDiff_const.sub contDiff_id),
      (representativeBump d n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft y),
      subset_univ _⟩
  have key := (hfg i).2.2 _ hφ
  simp only [Measure.restrict_univ, coordinateDerivative_moll_sub, mul_neg, integral_neg,
    neg_inj] at key
  rw [gradObs, key]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)

/-- **Lebesgue differentiation**: the mollified derivatives converge almost everywhere to the
weak gradient. -/
theorem ae_tendsto_gradObs {f : Vec d → ℝ} {g : Vec d → Vec d} (hfg : HasWeakGradient univ f g) :
    ∀ᵐ y, ∀ i, Tendsto (fun n => gradObs n f y i) atTop (𝓝 (g y i)) := by
  refine ae_all_iff.2 fun i => ?_
  have hratio : ∀ᶠ n : ℕ in atTop,
      (representativeBump d n).rOut ≤ (2 : ℝ) * (representativeBump d n).rIn := by
    filter_upwards with n
    dsimp only [representativeBump]
    linarith
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Vec d))) (φ := representativeBump d)
    tendsto_one_div_add_atTop_nhds_zero_nat hratio (locallyIntegrableOn_univ.1 (hfg i).2.1)
  filter_upwards [h] with y hy
  refine hy.congr fun n => ?_
  rw [gradObs_eq hfg n y i, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, moll]

/-- **The representative is the weak gradient almost everywhere.** -/
theorem repGrad_ae_eq {f : Vec d → ℝ} {g : Vec d → Vec d} (hfg : HasWeakGradient univ f g) :
    ∀ᵐ y, repGrad f y = g y := by
  filter_upwards [ae_tendsto_gradObs hfg] with y hy
  funext i
  exact (hy i).limsup_eq

/-- **Joint measurability of the representative** for a jointly measurable family `F` and a
measurable point `g`. -/
theorem measurable_repGrad {X : Type*} [MeasurableSpace X] {F : X → Vec d → ℝ} {g : X → Vec d}
    (hF : Measurable (fun q : X × Vec d => F q.1 q.2)) (hg : Measurable g) :
    Measurable (fun x => repGrad (F x) (g x)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Measurable.limsup fun n => ?_
  have hc : Continuous (fun v : Vec d => coordinateDerivative i (moll d n) v) :=
    continuous_coordinateDerivative ((contDiff_moll n).of_le (by simp)) i
  have hm : Measurable (fun p : X × Vec d =>
      F p.1 p.2 * coordinateDerivative i (moll d n) (g p.1 - p.2)) :=
    hF.mul (hc.measurable.comp ((hg.comp measurable_fst).sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-! ## Changing a half-space solution on null sets -/

/-- **A half-space solution keeps solving** after changing the function at nonpositive times and
the gradient, by a measurable one, on a null set of each slice `t > 0`. -/
theorem isHalfSpaceParabolicSolution_congr {a : CoefficientField d Λ} {v v' : Vec d × ℝ → ℝ}
    {Dv Dv' : Vec d × ℝ → Vec d} (h : IsHalfSpaceParabolicSolution a v Dv)
    (hv : ∀ z : Vec d × ℝ, 0 < z.2 → v' z = v z) (hm : Measurable Dv')
    (hD : ∀ t : ℝ, 0 < t → ∀ᵐ x : Vec d, Dv' (x, t) = Dv (x, t)) :
    IsHalfSpaceParabolicSolution a v' Dv' := by
  intro R hR t₀ t₁ ht₀ ht₀₁
  obtain ⟨u, hag, hsol⟩ := h R hR t₀ t₁ ht₀ ht₀₁
  have hBm : MeasurableSet (ball (0 : Vec d) R) := measurableSet_ball' 0 R
  have hμ : volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  -- the new gradient agrees with the old one almost everywhere on the cylinder
  have hae : ∀ i, (fun z => Dv' z i) =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
      (fun z => u.grad z i) := by
    intro i
    have hgm : AEStronglyMeasurable (fun z => u.grad z i)
        ((volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁))) := by
      rw [← hμ]; exact (u.gradMemL2 i).aestronglyMeasurable
    have hg := hgm.ae_eq_mk
    rw [hμ]
    refine EventuallyEq.trans ?_ hg.symm
    have hmeas : MeasurableSet {z : Vec d × ℝ | Dv' z i = hgm.mk _ z} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp hm) hgm.stronglyMeasurable_mk.measurable
    have hswap := (Measure.measurePreserving_swap (μ := volume.restrict (Icc t₀ t₁))
      (ν := volume.restrict (ball (0 : Vec d) R))).quasiMeasurePreserving.ae_eq_comp hg
    have htx := Measure.ae_ae_of_ae_prod hswap
    show ∀ᵐ z ∂_, Dv' z i = hgm.mk _ z
    rw [Measure.ae_prod_iff_ae_ae (p := fun z => Dv' z i = hgm.mk _ z) hmeas,
      Measure.ae_ae_comm (p := fun x t => Dv' (x, t) i =
      hgm.mk _ (x, t)) hmeas]
    filter_upwards [htx, ae_restrict_mem measurableSet_Icc] with t ht htI
    filter_upwards [ht, ae_restrict_of_ae (hD t (ht₀.trans_le htI.1)), ae_restrict_mem hBm]
      with x hx1 hx2 hxB
    simp only [Function.comp, Prod.swap_prod_mk] at hx1
    rw [← hx1, hx2, (hag (x, t) ⟨hxB, htI⟩).2]
  have haeV : Dv' =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] u.grad := by
    filter_upwards [ae_all_iff.2 hae] with z hz
    funext i
    exact hz i
  have hslice : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      PDE.HasWeakGradientOn (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice Dv' t) := by
    filter_upwards [u.sliceWeakGradient, ae_restrict_mem measurableSet_Icc] with t ht htI
    intro i φ hφ hφc hφU
    refine (ht i φ hφ hφc hφU).trans ?_
    congr 1
    refine setIntegral_congr_ae hBm ?_
    filter_upwards [hD t (ht₀.trans_le htI.1)] with x hx hxB
    simp only [PDE.parSlice]
    rw [(hag (x, t) ⟨hxB, htI⟩).2, hx]
  let u' : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁) :=
    { toFun := u.toFun
      grad := Dv'
      memL2 := u.memL2
      gradMemL2 := fun i => (u.gradMemL2 i).ae_eq (hae i).symm
      sliceWeakGradient := hslice
      sliceL2loc := u.sliceL2loc
      weakCont := u.weakCont }
  refine ⟨u', fun z hz => ⟨((hag z hz).1).trans (hv z (ht₀.trans_le hz.2.1)).symm, rfl⟩, ?_⟩
  · intro φ
    obtain ⟨hI, h0⟩ := hsol φ
    have hint : (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
          dot ((a z.1).mulVec (Dv' z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z))
        =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
          (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
          dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
            (PDE.parSpaceGrad φ.toFun z)) := by
      filter_upwards [haeV] with z hz
      rw [hz]
    exact ⟨hI.congr hint.symm, (integral_congr_ae hint).trans h0⟩

/-! ## `P` is the parabolic Green function -/

section Green

variable {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ}
  {Du : Vec d → Vec d × ℝ → Vec d}

/-- A Gaussian bound (E.30) for all the columns with one constant `C ≥ 0` and one `α > 0`
(`α = (2Λ)⁻¹`; in dimension `0` the columns are `1`). -/
theorem exists_gauss (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    ∃ C' α : ℝ, 0 ≤ C' ∧ 0 < α ∧ ∀ (y x : Vec d) (t : ℝ), 0 < t →
      u y (x, t) ≤ C' * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 1, zero_le_one, one_pos, fun y x t ht => ?_⟩
    have h1 := eq_one_of_dim_zero (f := fun x => u y (x, t)) ((hE y).lintegral_eq_one ht) x
    have hs : euclideanSq (x - y) = 0 := by simp [euclideanSq, dot]
    rw [h1, hs]
    simp
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_of_coefficientField' hd a)
  refine ⟨|C (2 * Λ)⁻¹|, (2 * Λ)⁻¹, abs_nonneg _, by positivity, fun y x t ht => ?_⟩
  calc u y (x, t) ≤ |u y (x, t)| := le_abs_self _
    _ ≤ _ := (hE y).gauss ht (half_inv_mem hΛ) x
    _ ≤ _ := by gcongr; exact le_abs_self _

/-- The gradient `∇_yP(t, x, y)`: the representative of the gradient of `P(t, x, ·)`. -/
def gradY (u : Vec d → Vec d × ℝ → ℝ) (t : ℝ) (x y : Vec d) : Vec d :=
  repGrad (fun w => green u t x w) y

/-- The gradient `∇ₓP(t, x, y) = ∇_yP(t, y, x)`. -/
def gradX (u : Vec d → Vec d × ℝ → ℝ) (t : ℝ) (x y : Vec d) : Vec d := gradY u t y x

/-- `∇_yP` is jointly measurable (composed with a measurable map). -/
theorem measurable_gradY_comp (hE : ∀ y, E8Column β C a y (u y) (Du y)) {X : Type*}
    [MeasurableSpace X] {f : X → ℝ × Vec d × Vec d} (hf : Measurable f) :
    Measurable (fun z => gradY u (f z).1 (f z).2.1 (f z).2.2) := by
  obtain ⟨C', α, hC, hα, hG⟩ := exists_gauss hE
  have hP := measurable_green (fun y => (hE y).isGreenColumn) hC hα hG
  have hF : Measurable (fun q : X × Vec d => green u (f q.1).1 (f q.1).2.1 q.2) :=
    hP.comp (f := fun q : X × Vec d => ((f q.1).1, (f q.1).2.1, q.2)) (by fun_prop)
  exact measurable_repGrad (F := fun z => fun w => green u (f z).1 (f z).2.1 w)
    (g := fun z => (f z).2.2) hF (by fun_prop)

/-- `∇_yP` is jointly measurable. -/
theorem measurable_gradY (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    Measurable (fun p : ℝ × Vec d × Vec d => gradY u p.1 p.2.1 p.2.2) :=
  measurable_gradY_comp hE measurable_id

/-- `P(t, x, ·)` is the slice of the column with pole `x`. -/
theorem green_eq_column (hE : ∀ y, E8Column β C a y (u y) (Du y)) {t : ℝ} (ht : 0 < t)
    (x : Vec d) : (fun y => green u t x y) = PDE.parSlice (u x) t := by
  funext y
  rw [green_symm (fun y => (hE y).isGreenColumn) ht, green_of_pos ht]
  rfl

/-- `∇_yP(t, x, ·)` is the gradient of the column with pole `x`, almost everywhere. -/
theorem gradY_ae_eq (hE : ∀ y, E8Column β C a y (u y) (Du y)) {t : ℝ} (ht : 0 < t)
    (x : Vec d) : ∀ᵐ y, gradY u t x y = Du x (y, t) := by
  have h := repGrad_ae_eq ((hE x).weakGrad ht)
  simp only [gradY, green_eq_column hE ht x]
  exact h

/-- `P(t, x, ·)` has the weak gradient `∇_yP(t, x, ·)` for every `t > 0`. -/
theorem hasWeakGradient_gradY (hE : ∀ y, E8Column β C a y (u y) (Du y)) {t : ℝ} (ht : 0 < t)
    (x : Vec d) : HasWeakGradient univ (fun y => green u t x y) (gradY u t x) := by
  rw [green_eq_column hE ht x]
  have h := (hE x).weakGrad ht
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  have hae : (fun y => gradY u t x y i) =ᵐ[volume] (fun y => PDE.parSlice (Du x) t y i) := by
    filter_upwards [gradY_ae_eq hE ht x] with y hy
    rw [hy]; rfl
  refine ⟨h1, LocallyIntegrableOn.congr (by rw [Measure.restrict_univ]; exact hae.symm) h2,
    fun φ hφ => ?_⟩
  rw [h3 φ hφ]
  congr 1
  refine integral_congr_ae ?_
  rw [Measure.restrict_univ]
  filter_upwards [hae] with y hy
  rw [hy]

/-- **(E.1)-(E.4)**: `P` (`green u`), with `∇ₓP = gradX u` and `∇_yP = gradY u`, is a parabolic
Green function (AKM.txt 30754-30790: "(E.2) is valid, and (E.3), (E.4) follow by Lemma E.8"). -/
theorem isParabolicGreenFunction_green (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    IsParabolicGreenFunction a (green u) (gradX u) (gradY u) := by
  have hcol : ∀ y, IsGreenColumn a (u y) (Du y) y := fun y => (hE y).isGreenColumn
  obtain ⟨C', α, hC, hα, hG⟩ := exists_gauss hE
  have hmY : ∀ x, Measurable (fun z : Vec d × ℝ => gradY u z.2 x z.1) := fun x =>
    measurable_gradY_comp hE (f := fun z : Vec d × ℝ => (z.2, x, z.1)) (by fun_prop)
  have hmX : ∀ y, Measurable (fun z : Vec d × ℝ => gradX u z.2 z.1 y) := fun y =>
    measurable_gradY_comp hE (f := fun z : Vec d × ℝ => (z.2, y, z.1)) (by fun_prop)
  refine ⟨continuousOn_green hcol hC hα hG, fun t _ x y => green_nonneg hcol t x y,
    fun y => ?_, fun y => ?_, fun x => ?_, fun x => ?_, fun t ht x y => green_symm hcol ht x y,
    fun t ht y => ?_, fun t ht x => ?_⟩
  · exact isHalfSpaceParabolicSolution_congr (hE y).solves
      (fun z hz => green_of_pos hz z.1 y) (hmX y) fun t ht => gradY_ae_eq hE ht y
  · intro φ hφ hφc
    refine ((hE y).initial φ hφ hφc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [green_of_pos ht]
  · refine isHalfSpaceParabolicSolution_congr (hE x).solves (fun z hz => ?_) (hmY x)
      fun t ht => gradY_ae_eq hE ht x
    rw [green_symm hcol hz, green_of_pos hz]
  · intro φ hφ hφc
    refine ((hE x).initial φ hφ hφc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [green_symm hcol ht, green_of_pos ht]
  · simp only [green_of_pos ht]
    exact (hE y).mass ht
  · rw [← (hE x).mass ht]
    refine lintegral_congr fun y => ?_
    rw [green_symm hcol ht, green_of_pos ht]

/-- **(E.7)** = (E.30) (AKM.txt 30791: "(E.7), (E.8), (E.11) are all consequences of
Lemma E.8"). -/
theorem abs_green_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {α : ℝ} (hα : α ∈ Ioo 0 Λ⁻¹)
    {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    |green u t x y| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
  rw [green_of_pos ht]
  exact (hE y).gauss ht hα x

end Green

/-! ## (E.11) -/

section Lebesgue

variable {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ}
  {Du : Vec d → Vec d × ℝ → Vec d}

private theorem euclideanSq_nonneg_g (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `B_r(y)` lies in the closed sup-norm ball of radius `r`. -/
theorem ball_subset_metric_closedBall (y : Vec d) (r : ℝ) :
    ball y r ⊆ Metric.closedBall y r := fun x (hx : euclideanNorm (x - y) < r) => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact ((norm_le_euclideanNorm _).trans_lt hx).le

/-- The centre lies in its ball of positive radius. -/
theorem mem_ball_self' (y : Vec d) {r : ℝ} (hr : 0 < r) : y ∈ ball y r := by
  show euclideanNorm (y - y) < r
  rw [sub_self]
  simpa [euclideanNorm, euclideanSq, dot] using hr

/-- `t^{-d/2} e^{-c/t} → 0` as `t ↓ 0`. -/
theorem tendsto_rpow_mul_exp_neg_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ (-(d : ℝ) / 2) * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) c hc).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp]
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div, div_eq_mul_inv (-c) t, neg_mul]

/-- **(E.11)** from (E.33) and (E.30) (AKM.txt 30791): for `f ∈ L¹_loc` with
`∫ |f| e^{-k|x - y|²} < ∞` and a Lebesgue point `y`, `∫ P(t, x, y) f(x) dx → f(y)`. (E.33) is
for `f ∈ L¹`: it is applied to `f 1_{B_1(y)}`; on `ℝ^d \ B_1(y)` the bound (E.30) gives
`P(t, x, y) ≤ C t^{-d/2} e^{-α/(8t)} e^{-k|x - y|²}` for small `t`. -/
theorem tendsto_integral_green_mul (hE : ∀ y, E8Column β C a y (u y) (Du y)) {f : Vec d → ℝ}
    {y : Vec d} {k : ℝ} (hk : 0 ≤ k) (hf : LocallyIntegrable f volume)
    (hfk : Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - y))) volume)
    (hy : Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ x, green u t x y * f x) (𝓝[>] 0) (𝓝 (f y)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hvol : (volume : Measure (Vec 0)) univ = 1 := by
      rw [volume_pi, Measure.pi_of_empty]; simp
    have h1 : ∀ x : Vec 0, green u t x y * f x = f y := fun x => by
      rw [green_of_pos ht, eq_one_of_dim_zero (f := fun x => u y (x, t))
        ((hE y).lintegral_eq_one ht), one_mul,
        Subsingleton.elim x y]
    simp_rw [h1]
    rw [integral_const, smul_eq_mul, measureReal_def, hvol, ENNReal.toReal_one, one_mul]
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_of_coefficientField' hd a)
  have hα := half_inv_mem hΛ
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα0 : 0 < α := hα.1
  set K : ℝ := |C α| with hKdef
  have hK : 0 ≤ K := abs_nonneg _
  have hBm : MeasurableSet (ball y 1) := measurableSet_ball' y 1
  set f₁ : Vec d → ℝ := (ball y 1).indicator f with hf₁
  set f₂ : Vec d → ℝ := (ball y 1)ᶜ.indicator f with hf₂
  have hcont : Continuous (fun x : Vec d => euclideanSq (x - y)) := by
    unfold euclideanSq dot; fun_prop
  -- the part near `y`: (E.33)
  have hf1 : Integrable f₁ :=
    (integrable_indicator_iff hBm).2
      ((hf.integrableOn_isCompact (isCompact_closedBall y 1)).mono_set
        (ball_subset_metric_closedBall y 1))
  have hf1k : Integrable (fun x => |f₁ x| * Real.exp (-1 * euclideanSq (x - y))) :=
    hf1.abs.mul_bdd (Real.continuous_exp.comp (continuous_const.mul hcont)).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [euclideanSq_nonneg_g (x - y)])
  have hfy : f₁ y = f y := indicator_of_mem (mem_ball_self' y one_pos) f
  have hy1 : Tendsto (fun h => ⨍ x in ball y h, |f₁ x - f₁ y|) (𝓝[>] 0) (𝓝 0) := by
    refine hy.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
    rw [setAverage_eq, setAverage_eq, hfy]
    congr 1
    refine setIntegral_congr_fun (measurableSet_ball' y h) fun x hx => ?_
    have hx1 : x ∈ ball y 1 := lt_trans (show euclideanNorm (x - y) < h from hx) hh.2
    simp only [hf₁, indicator_of_mem hx1]
  have ha := (hE y).lebesgue one_pos hf1 hf1k hy1
  rw [hfy] at ha
  -- the tail: (E.30)
  set ε : ℝ → ℝ := fun t => K * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) / t)) with hεdef
  have hε : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_div (d := d) (by positivity : 0 < α / 8)).const_mul K
  set G : Vec d → ℝ := fun x => |f x| * Real.exp (-k * euclideanSq (x - y)) with hGdef
  set tst : ℝ := α / (8 * (k + 1)) with htst
  have htst0 : 0 < tst := by positivity
  have hbd : ∀ t ∈ Ioo 0 tst, ∀ x, |u y (x, t) * f₂ x| ≤ ε t * G x := by
    rintro t ⟨ht, htt⟩ x
    by_cases hx : x ∈ ball y 1
    · have : f₂ x = 0 := indicator_of_notMem (Set.notMem_compl_iff.2 hx) f
      rw [this, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hK (mul_nonneg (Real.rpow_nonneg ht.le _)
        (Real.exp_pos _).le)) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hfx : f₂ x = f x := indicator_of_mem hx f
    set r2 := euclideanSq (x - y) with hr2
    have hr1 : 1 ≤ r2 := by
      have h1 : 1 ≤ euclideanNorm (x - y) := not_lt.1 hx
      have h2 : euclideanNorm (x - y) ^ 2 = r2 := Real.sq_sqrt (euclideanSq_nonneg_g _)
      nlinarith
    have hA : k ≤ α / (8 * t) := by
      have h1 : 8 * t * k ≤ α := by
        have : t * (8 * (k + 1)) < α := by
          rw [htst] at htt; rwa [lt_div_iff₀ (by positivity)] at htt
        nlinarith
      rw [le_div_iff₀ (by positivity)]; linarith
    have hexp : Real.exp (-α * r2 / (4 * t)) ≤
        Real.exp (-(α / 8) / t) * Real.exp (-k * r2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : -α * r2 / (4 * t) = -(2 * (α / (8 * t)) * r2) := by field_simp; ring
      have e2 : -(α / 8) / t = -(α / (8 * t)) := by field_simp
      rw [e1, e2]
      have : 0 ≤ α / (8 * t) := by positivity
      nlinarith
    have hu : |u y (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α * r2 / (4 * t)) :=
      ((hE y).gauss ht hα x).trans (by gcongr; exact le_abs_self _)
    rw [abs_mul, hfx]
    calc |u y (x, t)| * |f x|
        ≤ K * t ^ (-(d : ℝ) / 2) * (Real.exp (-(α / 8) / t) * Real.exp (-k * r2)) * |f x| := by
          refine mul_le_mul_of_nonneg_right (hu.trans ?_) (abs_nonneg _)
          gcongr
      _ = ε t * G x := by simp only [hεdef, hGdef, hr2]; ring
  have hmeas : ∀ t, 0 < t → AEStronglyMeasurable (fun x => u y (x, t) * f₂ x) volume :=
    fun t ht => ((hE y).isGreenColumn.continuous_slice ht).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.indicator hBm.compl)
  have hint2 : ∀ t ∈ Ioo 0 tst, Integrable (fun x => u y (x, t) * f₂ x) :=
    fun t ht => (hfk.const_mul (ε t)).mono' (hmeas t ht.1)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd t ht x)
  have htail : Tendsto (fun t => ∫ x, u y (x, t) * f₂ x) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun t => ε t * ∫ x, G x) (𝓝[>] 0) (𝓝 0) := by
      simpa using hε.mul_const (∫ x, G x)
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [Ioo_mem_nhdsGT htst0] with t ht
    calc ‖∫ x, u y (x, t) * f₂ x‖ ≤ ∫ x, ‖u y (x, t) * f₂ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ε t * G x := integral_mono_of_nonneg
          (Eventually.of_forall fun x => norm_nonneg _) (hfk.const_mul (ε t))
          (Eventually.of_forall fun x => by
            show ‖u y (x, t) * f₂ x‖ ≤ ε t * G x
            rw [Real.norm_eq_abs]; exact hbd t ht x)
      _ = ε t * ∫ x, G x := integral_const_mul _ _
  have hsum := ha.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT htst0] with t ht
  have hb : ∀ x, |u y (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) := fun x => by
    refine ((hE y).gauss ht.1 hα x).trans ?_
    calc C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))
        ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg ht.1.le _)) (Real.exp_pos _).le
          exact le_abs_self (C α)
      _ ≤ K * t ^ (-(d : ℝ) / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (Real.rpow_nonneg ht.1.le _))
          rw [Real.exp_le_one_iff]
          have : 0 ≤ α * euclideanSq (x - y) / (4 * t) :=
            div_nonneg (mul_nonneg hα0.le (euclideanSq_nonneg_g _)) (by linarith [ht.1])
          rw [neg_mul, neg_div]; linarith
      _ = K * t ^ (-(d : ℝ) / 2) := mul_one _
  have hint1 : Integrable (fun x => u y (x, t) * f₁ x) :=
    (hf1.mul_bdd ((hE y).isGreenColumn.continuous_slice ht.1).aestronglyMeasurable
      (c := K * t ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hb x)).congr (Eventually.of_forall fun x => mul_comm _ _)
  rw [← integral_add hint1 (hint2 t ht)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [green_of_pos ht.1]
  rw [← mul_add, hf₁, hf₂, indicator_self_add_compl_apply]

end Lebesgue

end PropositionE1

end QSH
