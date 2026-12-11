import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820C11Centre
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820StepThreeHolds
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Expansion
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergy
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricScaleReduction
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Theorem 8.20: the `C^{1,1}` estimate of Step 3 from Theorem 8.12 and the assembly

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM 21290-21300, (8.93)): "by Theorem 8.12
(applied with `k = 1`) ... there exist `ξ ∈ ℝ^d` and `c ∈ ℝ` such that, for every
`r ∈ [X(x), √t/2]`, `‖P(·, ·, y) - (c + ℓ_ξ + φ_ξ)‖_{L̲²(Q_r(t,x))} ≤ ...`". The element of
`A_1(Q_∞)` given by Theorem 8.12 `(iii)_1` is written `c + ℓ_ξ + φ_ξ`: this uses the description
`A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}` of the time-independent elements (AKM 19811-19813, "the same as
Theorem 3.8"), which is the named input `CaloricA1Classification` here (ruling (c) of the card,
in the form of the ruling (A) for plan row N13; plan rows N12/N13 discharge it).

* `CaloricA1Classification`: almost surely every `φ ∈ A_1(Q_∞)` equals `c + ℓ_ξ + φ_ξ` almost
  everywhere on `Q_∞ = ℝ^d × (-∞, 0]`;
* `correctedAffineParH1`: `c + ℓ_ξ + φ_ξ` as an element of `H¹_par(B_R(x) × (t₀ - R², t₀])`;
* `ae_eq_grad_of_ae_eq_toFun`: two elements of `H¹_par(U × I)` which agree almost everywhere have
  the same gradient almost everywhere (uniqueness of weak gradients on the slices, and Fubini);
* `isParabolicSolution_of_ae_eq`: the equation passes to an almost everywhere equal element;
* `caloricC11At_of_approx`: `CaloricC11At` from `(iii)_1` at a centre and the classification: the
  element of `A_1(Q_∞)`, shifted to the final time `t₀`, agrees with `c + ℓ_ξ + φ_ξ`; the latter
  solves the equation in the cylinder because the shifted witness of `A(Q_ρ)` does;
* `ae_caloricC11At_of_8_3`: `CaloricC11At` at every centre above `latticeSupScale Y x` for every
  lattice family `Y ≥ Z`, `Z(z) = X₀(a(z + ·)) ≤ O_s(C_Z)` (`caloric_iii_one_above_lattice_of_8_3`);
* `theorem_8_20_of_scaleInputs_8_3`: Theorem 8.20 from `Theorem820ScaleInputs`, Theorem 8.3
  (random form) and `CaloricA1Classification`, through `theorem_8_20_of_envelope_inputs_above`
  with this `Z`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open Lemma415Energy

variable {d : ℕ}

/-! ## The named input: the time-independent description of `A_1(Q_∞)` -/

/-- **`A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}`** (AKM 19811-19813, the parabolic counterpart of the
description of `A_1` in Theorem 3.8, used in (8.93) at AKM 21294-21300): for `d ≥ 2`, `Λ > 1`,
every law satisfying the standing assumptions and every homogenization data `S`, almost surely
every element `φ` of `A_1(Q_∞)` is, almost everywhere on `Q_∞ = ℝ^d × (-∞, 0]`, of the form
`c + ℓ_ξ + φ_ξ` (`correctedAffine`) for some `ξ ∈ ℝ^d` and `c ∈ ℝ`. Only the inclusion
`A_1(Q_∞) ⊆ {c + ℓ_ξ + φ_ξ}` is stated; the printed equality follows with (8.39). A named input
(card ruling (c)); proved from Theorem 8.3 (random form) in
`caloricA1Classification_of_8_3` (`CaloricDimensionRandom.lean`, plan row N12). -/
def CaloricA1Classification : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ S : HomogenizationData Pr, ∀ᵐ a ∂Pr, ∀ φ ∈ caloricGrowthSpace a 1,
    ∃ (ξ : Vec d) (c : ℝ), ∀ᵐ z ∂(volume.restrict (univ ×ˢ Iic (0 : ℝ))),
      φ z = c + correctedAffine S a ξ z.1

/-! ## `c + ℓ_ξ + φ_ξ` as an element of `H¹_par` -/

section CorrectedAffine

variable {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}

/-- `c + ℓ_ξ + φ_ξ` and the components of its gradient are square integrable on every ball. -/
theorem memLp_correctedAffine_ball (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (ξ : Vec d) (c : ℝ) (x : Vec d) (R : ℝ) :
    MemLp (fun y => c + correctedAffine S a ξ y) 2 (volume.restrict (ball x R)) ∧
      ∀ i : Fin d, MemLp (fun y => correctedAffineGrad S a ξ y i) 2
        (volume.restrict (ball x R)) := by
  set R₁ := euclideanNorm x + max R 1 with hR₁
  have hx0 := zero_le_euclideanNorm x
  have hR₁0 : 0 < R₁ := by
    have := le_max_right R 1
    linarith
  have hsub : ball x R ⊆ ball 0 R₁ :=
    ball_subset_ball_of_add_le (by rw [sub_zero]; linarith [le_max_left R 1])
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R₁)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 R₁)
  have hmono : volume.restrict (ball x R) ≤ volume.restrict (ball (0 : Vec d) R₁) :=
    Measure.restrict_mono hsub le_rfl
  have hdot : MemLp (fun y : Vec d => dot ξ y) 2 (volume.restrict (ball (0 : Vec d) R₁)) :=
    memLp_ball_of_continuous (by
      unfold dot
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) R₁
  have hsum : MemLp (fun y => ∑ i, ξ i * (S.corrector (unitVector i)).potential a y) 2
      (volume.restrict (ball (0 : Vec d) R₁)) :=
    memLp_finsetSum _ fun i _ => ((hloc i R₁ hR₁0).1.const_mul (ξ i))
  refine ⟨?_, fun i => ?_⟩
  · have h : MemLp (fun y => c + (dot ξ y + ∑ i, ξ i * (S.corrector (unitVector i)).potential a y))
        2 (volume.restrict (ball (0 : Vec d) R₁)) := (memLp_const c).add (hdot.add hsum)
    exact h.mono_measure hmono
  · have hg : ∀ k : Fin d, MemLp (fun y => (S.corrector (unitVector k)).grad a y i) 2
        (volume.restrict (ball (0 : Vec d) R₁)) := fun k => by
      have h := (hloc k R₁ hR₁0).2
      exact h.of_le ((continuous_apply i).comp_aestronglyMeasurable h.aestronglyMeasurable)
        (ae_of_all _ fun z => norm_le_pi_norm _ i)
    have e : (fun y => correctedAffineGrad S a ξ y i) =
        fun y => ξ i + ∑ k, ξ k * (S.corrector (unitVector k)).grad a y i := by
      funext y
      simp [correctedAffineGrad, Finset.sum_apply, smul_eq_mul]
    rw [e]
    refine MemLp.mono_measure hmono ?_
    exact (memLp_const (ξ i)).add (memLp_finsetSum _ fun k _ => (hg k).const_mul (ξ k))

/-- **`c + ℓ_ξ + φ_ξ` as an element of `H¹_par(B_R(x) × (t₀ - R², t₀])`**, time independent,
with the gradient `ξ + ∇φ_ξ` (`correctedAffineGrad`): the function and its gradient are square
integrable (`memLp_correctedAffine_ball`), every time slice has the weak gradient
(`hasWeakGradient_const_add_correctedAffine`), and the pairings with `L²_c` functions do not
depend on time. -/
def correctedAffineParH1 (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (ξ : Vec d) (c : ℝ) (x : Vec d) (t₀ R : ℝ) :
    PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀) where
  toFun z := c + correctedAffine S a ξ z.1
  grad z := correctedAffineGrad S a ξ z.1
  memL2 := memLp_comp_fst_pdz (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (memLp_correctedAffine_ball S a hloc ξ c x R).1
  gradMemL2 i := memLp_comp_fst_pdz (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    ((memLp_correctedAffine_ball S a hloc ξ c x R).2 i)
  sliceWeakGradient := ae_of_all _ fun _ =>
    pde_hasWeakGradientOn_of_hasWeakGradient
      (hasWeakGradient_const_add_correctedAffine S a hφg ξ c).mono_univ
  sliceL2loc _ _ _ _ hKU := (memLp_correctedAffine_ball S a hloc ξ c x R).1.mono_measure
    (Measure.restrict_mono hKU le_rfl)
  weakCont ψ _ := (continuousOn_const (c := ∫ y in ball x R,
    (c + correctedAffine S a ξ y) * ψ y)).congr fun _ _ => rfl

end CorrectedAffine

/-! ## Uniqueness of the gradient and the equation for almost everywhere equal functions -/

/-- **Two elements of `H¹_par(U × I)` which agree almost everywhere have the same gradient almost
everywhere** (`U` open of finite measure, `|I| < ∞`): for almost every `t` the slices agree almost
everywhere on `U`, so the slices of both gradients are weak gradients of the same function
(`PDE.HasWeakPartialDerivOn.ae_eq`), and Fubini (`ae_eq_of_ae_ae_swap`). -/
theorem ae_eq_grad_of_ae_eq_toFun {U : Set (Vec d)} (hU : IsOpen U) (hUf : volume U ≠ ⊤)
    {I : Set ℝ} (hIf : volume I ≠ ⊤) {w w' : PDE.ParH1Function U I}
    (h : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), w.toFun z = w'.toFun z) :
    ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), w.grad z = w'.grad z := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hprod : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIf
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d × ℝ)).restrict (U ×ˢ I)) := by
    rw [hprod]
    infer_instance
  have h' : w.toFun =ᵐ[(volume.restrict U).prod (volume.restrict I)] w'.toFun := by
    rw [← hprod]
    exact h
  have hsl : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U),
      w.toFun (x, t) = w'.toFun (x, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae_eq_comp h')
  have hcomp : ∀ i : Fin d, (fun z => w.grad z i) =ᵐ[(volume.restrict U).prod
      (volume.restrict I)] fun z => w'.grad z i := by
    intro i
    have hL : Integrable (fun z => w.grad z i) ((volume.restrict U).prod (volume.restrict I)) := by
      rw [← hprod]
      exact (w.gradMemL2 i).integrable one_le_two
    have hL' : Integrable (fun z => w'.grad z i)
        ((volume.restrict U).prod (volume.restrict I)) := by
      rw [← hprod]
      exact (w'.gradMemL2 i).integrable one_le_two
    refine ae_eq_of_ae_ae_swap hL.aestronglyMeasurable hL'.aestronglyMeasurable ?_
    filter_upwards [hL.prod_left_ae, hL'.prod_left_ae, w.sliceWeakGradient,
      w'.sliceWeakGradient, hsl] with t h1 h2 h3 h4 h5
    have h4' : PDE.HasWeakPartialDerivOn U i (PDE.parSlice w.toFun t)
        (fun x => PDE.parSlice w'.grad t x i) := by
      intro φ hφ hφc hφs
      have e : ∫ x in U, PDE.parSlice w.toFun t x * (fderiv ℝ φ x) (PDE.basisVec i) =
          ∫ x in U, PDE.parSlice w'.toFun t x * (fderiv ℝ φ x) (PDE.basisVec i) := by
        refine setIntegral_congr_ae hUm ?_
        filter_upwards [(ae_restrict_iff' hUm).1 h5] with x hx hxU
        simp only [PDE.parSlice]
        rw [hx hxU]
      rw [e]
      exact h4 i φ hφ hφc hφs
    exact PDE.HasWeakPartialDerivOn.ae_eq hU
      (show IntegrableOn _ U volume from h1).locallyIntegrableOn
      (show IntegrableOn _ U volume from h2).locallyIntegrableOn (h3 i) h4'
  rw [hprod]
  filter_upwards [ae_all_iff.2 hcomp] with z hz
  funext i
  exact hz i

/-- **The equation passes to an almost everywhere equal element of `H¹_par`**: the integrands of
the weak formulation agree almost everywhere. -/
theorem isParabolicSolution_of_ae_eq {Λ : ℝ} {a : CoefficientField d Λ} {U : Set (Vec d)}
    {I : Set ℝ} {w w' : PDE.ParH1Function U I}
    (hw : IsParabolicSolution a U I w (fun _ => 0))
    (hf : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), w.toFun z = w'.toFun z)
    (hg : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), w.grad z = w'.grad z) :
    IsParabolicSolution a U I w' (fun _ => 0) := by
  intro φ
  obtain ⟨hi, he⟩ := hw φ
  refine ⟨hi.congr_fun_ae ?_, Eq.trans (integral_congr_ae ?_) he⟩
  · filter_upwards [hf, hg] with z h1 h2
    simp only [h1, h2]
  · filter_upwards [hf, hg] with z h1 h2
    simp only [h1, h2]

/-! ## The shift to the final time `t₀` -/

/-- `a(0 + ·) = a`. -/
theorem translate_zero_coefficientField {Λ : ℝ} (a : CoefficientField d Λ) :
    translate 0 a = a := by
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, zero_add]

/-- A solution on `B_R(x) × (-R², 0]` shifts in time to a solution on `B_R(x) × (t₀ - R², t₀]`
(the coefficients do not depend on time). -/
theorem exists_timeShift_solution {Λ : ℝ} (a : CoefficientField d Λ) (x : Vec d) (t₀ R : ℝ)
    (w : PDE.ParH1Function (ball x R) (Ioc (-R ^ 2) 0))
    (hw : IsParabolicSolution a (ball x R) (Ioc (-R ^ 2) 0) w (fun _ => 0)) :
    ∃ W : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀),
      (∀ z, W.toFun z = w.toFun (spaceTimeShift 0 (-t₀) z)) ∧
      IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) W (fun _ => 0) := by
  have e1 : ((0 : Vec d) + ·) ⁻¹' ball x R = ball x R := by
    ext y
    simp only [mem_preimage, zero_add]
  have e2 : (· + -t₀) ⁻¹' Ioc (-R ^ 2) 0 = Ioc (t₀ - R ^ 2) t₀ := by
    ext s
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h := isParabolicSolution_translate (F := fun _ => 0) a 0 (-t₀) (measurableSet_ball' x R)
    measurableSet_Ioc hw
  rw [translate_zero_coefficientField] at h
  have key : ∀ (U' : Set (Vec d)) (I' : Set ℝ), ((0 : Vec d) + ·) ⁻¹' ball x R = U' →
      (· + -t₀) ⁻¹' Ioc (-R ^ 2) 0 = I' → ∃ W : PDE.ParH1Function U' I',
        (∀ z, W.toFun z = w.toFun (spaceTimeShift 0 (-t₀) z)) ∧
        IsParabolicSolution a U' I' W (fun _ => 0) := by
    rintro _ _ rfl rfl
    exact ⟨parH1Translate 0 (-t₀) (measurableSet_ball' x R) measurableSet_Ioc w, fun _ => rfl, h⟩
  exact key _ _ e1 e2

/-! ## The `C^{1,1}` hypothesis at a centre -/

/-- **`CaloricC11At` from `(iii)_1` at the centre `(t₀, x)` and the description of `A_1(Q_∞)`**
(AKM 21290-21300, (8.93)). Let the corrector potentials have the weak gradients of the data and
be locally square integrable, let every element of `A_1(Q_∞)` be `c + ℓ_ξ + φ_ξ` almost everywhere
on `Q_∞`, and let `(iii)_1` hold at `(t₀, x)` above `X > 0`: every solution `u` in
`B_R(x) × (t₀ - R², t₀]`, `R ≥ X`, is approximated by `ψ(·, · - t₀)` for some `ψ ∈ A_1(Q_∞)`.
Then `CaloricC11At S a X C x`. With `ψ = c + ℓ_ξ + φ_ξ` almost everywhere on `Q_∞`, the shifted
`ψ` agrees with `c + ℓ_ξ + φ_ξ` on `Q_r(t₀, x)`; `c + ℓ_ξ + φ_ξ` (`correctedAffineParH1`) solves
the equation in `B_R(x) × (t₀ - R², t₀]` because the shifted witness of `ψ ∈ A(Q_{|x|+R})` does and
agrees with it almost everywhere (`ae_eq_grad_of_ae_eq_toFun`, `isParabolicSolution_of_ae_eq`). -/
theorem caloricC11At_of_approx {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (hcl : ∀ φ ∈ caloricGrowthSpace a 1, ∃ (ξ : Vec d) (c : ℝ),
      ∀ᵐ z ∂(volume.restrict (univ ×ˢ Iic (0 : ℝ))), φ z = c + correctedAffine S a ξ z.1)
    {X C : ℝ} {x : Vec d} (hX : 0 < X)
    (happ : ∀ (t₀ R : ℝ), X ≤ R → ∀ u : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀),
      IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) u (fun _ => 0) →
      ∃ ψ ∈ caloricGrowthSpace a 1, ∀ r : ℝ, X ≤ r → r ≤ R →
        scalarRms volume (backwardCylinder x t₀ r) (fun w => u.toFun w - ψ (w.1, w.2 - t₀)) ≤
          C * (r / R) ^ 2 * scalarRms volume (backwardCylinder x t₀ R) u.toFun) :
    CaloricC11At S a X C x := by
  intro t₀ R hXR u hu
  have hR0 : 0 < R := hX.trans_le hXR
  obtain ⟨ψ₀, hψ₀, hbd⟩ := happ t₀ R hXR u hu
  obtain ⟨ξ, c, hcl'⟩ := hcl ψ₀ hψ₀
  set ψ := correctedAffineParH1 S a hloc hφg ξ c x t₀ R with hψdef
  -- `ψ₀(·, · - t₀) = c + ℓ_ξ + φ_ξ` almost everywhere before the time `t₀`
  have hT : ∀ {S' : Set (Vec d × ℝ)}, S' ⊆ spaceTimeShift 0 (-t₀) ⁻¹' (univ ×ˢ Iic 0) →
      ∀ᵐ z ∂(volume.restrict S'), ψ₀ (z.1, z.2 - t₀) = c + correctedAffine S a ξ z.1 := by
    intro S' hS'
    have h := ae_comp_spaceTimeShift 0 (-t₀) hcl'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS' h] with z hz
    simpa only [spaceTimeShift, zero_add, sub_eq_add_neg] using hz
  refine ⟨ξ, c, ψ, ?_, fun z _ => ⟨rfl, rfl⟩, fun r hr hrR => ?_⟩
  · -- the equation for `ψ`, from the shifted witness of `ψ₀ ∈ A(Q_{|x|+R})`
    have hx0 := zero_le_euclideanNorm x
    set R'' := euclideanNorm x + R with hR''
    have hR''0 : 0 < R'' := by linarith
    have hsq : R ^ 2 ≤ R'' ^ 2 := pow_le_pow_left₀ hR0.le (by linarith) 2
    obtain ⟨w, hwpar, hwψ⟩ := hψ₀.1 R'' hR''0
    have hVU : ball x R ⊆ ball (0 : Vec d) R'' :=
      ball_subset_ball_of_add_le (by rw [sub_zero])
    have hJI : Ioc (-R ^ 2) 0 ⊆ Ioc (-R'' ^ 2) 0 := Ioc_subset_Ioc_left (by linarith)
    have hw1 := isParabolicSolution_restrict a hVU hJI hwpar
    obtain ⟨W, hWf, hWpar⟩ := exists_timeShift_solution a x t₀ R
      (PDE.Parabolic.NashLower.restrictParH1 hVU hJI w) hw1
    have hsub : ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀ ⊆
        spaceTimeShift 0 (-t₀) ⁻¹' parabolicCylinder d R'' := by
      rintro z ⟨hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · show euclideanNorm (0 + z.1 - 0) < R''
        have h1 := euclideanNorm_add_le_add (z.1 - x) x
        rw [sub_add_cancel] at h1
        have h3 : euclideanNorm (z.1 - x) < R := hz1
        rw [zero_add, sub_zero]
        linarith
      · show z.2 + -t₀ ∈ Ioc (-R'' ^ 2) 0
        exact ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (ae_comp_spaceTimeShift 0 (-t₀) hwψ)
    have h2 := hT (S' := ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀) fun z hz =>
      ⟨mem_univ _, show z.2 + -t₀ ≤ 0 by linarith [hz.2.2]⟩
    have hfun : ∀ᵐ z ∂(volume.restrict (ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀)),
        W.toFun z = ψ.toFun z := by
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hWf z, PDE.Parabolic.NashLower.restrictParH1_toFun, hz1]
      have e : spaceTimeShift 0 (-t₀) z = (z.1, z.2 - t₀) :=
        Prod.ext (by simp [spaceTimeShift]) (by simp [spaceTimeShift, sub_eq_add_neg])
      rw [e, hz2]
      rfl
    have hgrad := ae_eq_grad_of_ae_eq_toFun (isOpen_ball x R) (volume_ball_ne_top' x R)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hfun
    exact isParabolicSolution_of_ae_eq hWpar hfun hgrad
  · -- the estimate: `ψ = ψ₀(·, · - t₀)` almost everywhere on `Q_r(t₀, x)`
    have h2 := hT (S' := backwardCylinder x t₀ r) fun z hz =>
      ⟨mem_univ _, show z.2 + -t₀ ≤ 0 by linarith [hz.2.2]⟩
    have e : scalarRms volume (backwardCylinder x t₀ r) (fun w => u.toFun w - ψ.toFun w) =
        scalarRms volume (backwardCylinder x t₀ r) (fun w => u.toFun w - ψ₀ (w.1, w.2 - t₀)) := by
      refine scalarRms_congr_ae_prod ?_
      filter_upwards [h2] with z hz
      show u.toFun z - (c + correctedAffine S a ξ z.1) = u.toFun z - ψ₀ (z.1, z.2 - t₀)
      rw [hz]
    rw [e]
    exact hbd r hr hrR

/-- **`CaloricC11At` above the lattice scale, from Theorem 8.3 (random form) and
`CaloricA1Classification`** (AKM 21290-21300, (8.93)): for `s ∈ (0, d)` there are `C` and
`C_Z > 0` such that for every law there is a lattice family `Z ≥ 1`, `Z(z) = X₀(a(z + ·)) ≤
O_s(C_Z)` (`caloric_iii_one_above_lattice_of_8_3` and stationarity), such that for every
homogenization data `S`, almost surely, for every lattice family `Y ≥ Z` whose Remark 8.14
supremum is finite, `CaloricC11At S a (latticeSupScale Y x) C x` at every `x`. -/
theorem ae_caloricC11At_of_8_3 (h83 : theorem_8_3_random_statement)
    (hA1 : CaloricA1Classification) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ C CZ : ℝ, 0 ≤ C ∧ 0 < CZ ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
    ∃ Z : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Z a z) ∧
      (∀ z, OsBound Pr (fun a => Z a z) s CZ) ∧ ∀ S : HomogenizationData Pr, ∀ᵐ a ∂Pr,
      ∀ Y : LatticeIndex d → ℝ, (∀ z, Z a z ≤ Y z) →
      BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)) →
      ∀ x, CaloricC11At S a (latticeSupScale Y x) C x := by
  obtain ⟨C, CZ, hC, hCZ, hmain⟩ := caloric_iii_one_above_lattice_of_8_3 h83 hd hΛ hs hsd
  refine ⟨C, CZ, hC, hCZ, fun Pr hP => ?_⟩
  obtain ⟨X₀, hX₀, hX₀2, hae⟩ := hmain Pr hP
  have hTmp : ∀ m : LatticeIndex d, MeasurePreserving (translate (latticeShift m)) Pr Pr :=
    fun m => ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  refine ⟨fun a z => X₀ (translate (latticeShift z) a),
    fun a z => by linarith [hX₀2 (translate (latticeShift z) a)],
    fun z => hX₀.comp_measurePreserving (hTmp z), fun S => ?_⟩
  have hw := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).weak_gradient
  have hl := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).locally_square_integrable
  filter_upwards [hae, hA1 d Λ hd hΛ Pr hP S, hw, hl] with a ha hcl hwa hla Y hY hb x
  have hY1 : ∀ z, 1 ≤ Y z := fun z => by
    linarith [hY z, hX₀2 (translate (latticeShift z) a)]
  exact caloricC11At_of_approx S a hwa hla hcl
    (lt_of_lt_of_le one_pos (one_le_latticeSupScale (by omega) hb hY1 x))
    (fun t₀ R hR u hu => ha Y hY hb x t₀ R hR u hu)

/-! ## Theorem 8.20 -/

/-- **Theorem 8.20 from `Theorem820ScaleInputs`, Theorem 8.3 (random form) and
`CaloricA1Classification`** (AKM 21119-21432; the route and the errata 8.20-large, 8.20-E1,
8.20-s of `theorem_8_20_of_envelope_inputs_above`). The Step 3 inputs: Lemmas 8.1 and 8.2 at a
centre (`lemma_8_1_at`, `lemma_8_2_at`); the lower lattice family `Z(z) = X₀(a(z + ·))` of the
scales of Theorem 8.12 `(i)_1`, `(iii)_1` at the lattice points, with `C_Z` chosen after `s`; the
`C^{1,1}` estimate above `latticeSupScale Yl x` for `Yl ≥ Z` (`ae_caloricC11At_of_8_3`); the
corrector gradients and weak gradients (`ae_theorem820StepThree_corrector`). Lemmas 8.22 and 8.25
are `lemma_8_22`, `lemma_8_25`. -/
theorem theorem_8_20_of_scaleInputs_8_3 (hS : Theorem820ScaleInputs)
    (h83 : theorem_8_3_random_statement) (hA1 : CaloricA1Classification) :
    theorem_8_20_statement := by
  refine theorem_8_20_of_envelope_inputs_above lemma_8_22 lemma_8_25 hS fun d Λ hd hΛ => ?_
  have hd0 : 0 < d := by omega
  obtain ⟨C81, hC81, h81⟩ := lemma_8_1_at (d := d) hΛ.le hd0
  obtain ⟨C82, hC82, h82⟩ := lemma_8_2_at d Λ
  refine ⟨C81, C82, hC81.le, hC82.le, h81, h82, fun s hs hsd => ?_⟩
  obtain ⟨C, CZ, hC, hCZ, hmain⟩ := ae_caloricC11At_of_8_3 h83 hA1 hd hΛ hs hsd
  refine ⟨CZ, hCZ, fun θ K CG CE hθ => ⟨C, 1 + caccioppoliRmsConstant d Λ * (2 + max K 0 * 2),
    hC, add_nonneg zero_le_one (mul_nonneg (caccioppoliRmsConstant_nonneg d Λ)
      (add_nonneg zero_le_two (mul_nonneg (le_max_right K 0) zero_le_two))),
    fun Pr hLaw => ?_⟩⟩
  obtain ⟨Z, hZ1, hZos, hZ⟩ := hmain Pr hLaw
  refine ⟨Z, hZ1, hZos, fun S DPg DyPg Yl hY1 => ?_⟩
  filter_upwards [hZ S, ae_theorem820StepThree_corrector (by omega) hΛ.le S DPg DyPg Yl hY1
    hθ.le] with a h1 h2 hZY hb hsc
  obtain ⟨h3, h4⟩ := h2 hb hsc
  exact ⟨h1 (Yl a) hZY hb, h3, h4⟩

end QSH
