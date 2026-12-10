import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicTaylorBall
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomials
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicExpansionBall
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearChangeOfVariables
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614StepTwo
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2
import QuantitativeStochasticHomogenization.Ch04.Sec04.HighContrastBallExcess

/-!
# The interior gradient bound for constant coefficients, (7.17)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, proof of Proposition 7.3, the estimate (7.17): for a constant symmetric matrix `a₀` with
`(1/2)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + 1/2)|ξ|²` and `v ∈ H¹(B_{2r}(x))` with `∇·(a₀∇v) = 0` in `B_{2r}(x)`,
`‖∇v‖_{L^∞(B_r(x))} ≤ C(d, Λ) ‖∇v‖_{L̲²(B_{2r}(x))}`.

The proof is the book's: the estimate follows from the pointwise bound (3.7) for harmonic functions
after a change of variables. The change of variables is `y ↦ M y + c` with `M Mᵀ = a₀` (the
library's change of variables on ellipsoids); the pointwise bound is the one for the smooth
representative of a weakly harmonic function, with the oscillation of the function replaced by the
`L̲²` norm of its gradient through the Poincaré inequality on balls.

* `harmonic_gradient_ae_le`: for `w ∈ H¹(B_t)` weakly harmonic, `|∇w| ≤ C ‖∇w‖_{L̲²(B_t)}`
  almost everywhere in `B_{t/2}`.
* `constantCoefficient_gradient_ae_le_centered`: the estimate on a centred ball, in the ellipsoid
  `M B_{s/(2√L)}`, `M Mᵀ = B`.
* `constantCoefficient_gradient_ae_le`: the estimate `|g| ≤ C ‖g‖_{L̲²(B_{2r}(x))}` almost
  everywhere in `B_r(x)`, by a finite covering of `B_r(x)` with translated ellipsoids.
* `constantCoefficient_gradient_bound`: (7.17) in the convention `|ξ|² ≤ ξ·Bξ ≤ L|ξ|²` of
  `CoefficientField`.
* `constantCoefficient_gradient_bound_half`: (7.17) in the convention of the book,
  `(1/2)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + 1/2)|ξ|²`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The pointwise gradient bound for weakly harmonic functions on balls**, (3.7) with `k = 1`:
for `w ∈ H¹(B_t)` weakly harmonic, `|∇w| ≤ C(d) ‖∇w‖_{L̲²(B_t)}` almost everywhere in `B_{t/2}`. -/
theorem harmonic_gradient_ae_le (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (w : Vec d → ℝ) (gh : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball 0 t)) →
      (∀ i, MemLp (fun x => gh x i) 2 (volume.restrict (ball 0 t))) →
      HasWeakGradient (ball 0 t) w gh →
      HasWeakDivergence (ball 0 t) (fun x => (1 : Mat d).mulVec (gh x)) (fun _ => 0) →
      ∀ᵐ y ∂(volume.restrict (ball (0 : Vec d) (t / 2))),
        euclideanNorm (gh y) ≤ C * vectorRms volume (ball 0 t) gh := by
  have hCW := PDE.harmonicPointwiseConst_pos hd
  refine ⟨4 * PDE.harmonicPointwiseConst d * Real.sqrt (2 ^ d) * 2 ^ d, by positivity,
    fun t ht w gh hw hg hgrad hdiv => ?_⟩
  have hsol := isWeakDivergenceFormSolutionOn_toH1Function ht hw hg hgrad hdiv
  obtain ⟨v, hvs, hvh, hvae, -⟩ :=
    PDE.exists_harmonicWeylRepresentative hd ht (toH1Function ht hw hg hgrad) hsol
  have hvae' : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) t)), v x = w x := by
    rw [ball_zero_eq_pdeEuclideanBall ht]; exact hvae
  obtain ⟨ρ', v', hρ1, hρ2, hv', heq⟩ :=
    TaylorHarmonic.exists_contDiff_top_localization hvs (half_pos ht) (half_lt_self ht)
  have hρ'0 : 0 < ρ' := lt_trans (half_pos ht) hρ1
  have hsub1 : ball (0 : Vec d) ρ' ⊆ ball 0 t := ball_zero_subset_ball_zero hρ2.le
  have hsub2 : ball (0 : Vec d) (t / 2) ⊆ ball 0 ρ' := ball_zero_subset_ball_zero hρ1.le
  have hvv' : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ')), v' x = v x := by
    refine (ae_restrict_iff' (measurableSet_ball' 0 _)).2 (Eventually.of_forall fun x hx => ?_)
    rw [ball_zero_eq_pdeEuclideanBall hρ'0] at hx
    exact heq hx
  have hwv' : w =ᵐ[volume.restrict (ball (0 : Vec d) ρ')] v' := by
    have h := ae_restrict_of_ae_restrict_of_subset hsub1 hvae'
    filter_upwards [h, hvv'] with x h1 h2
    rw [← h1, h2]
  have hgw : HasWeakGradient (ball 0 ρ') v' gh :=
    hasWeakGradient_congr_ae (isOpen_ball 0 ρ') (hasWeakGradient_mono hsub1 hgrad) hwv'
      Filter.EventuallyEq.rfl
  have hae : gh =ᵐ[volume.restrict (ball (0 : Vec d) ρ')] gradient v' :=
    hasWeakGradient_ae_eq_of_isOpen (isOpen_ball 0 ρ') hgw
      (hasWeakGradient_gradient_of_contDiff hv' _)
  -- Poincaré
  have hpoin : scalarRms volume (ball 0 t) (fun x => w x - ⨍ y in ball 0 t, w y) ≤
      2 ^ d * (2 * t) * vectorRms volume (ball 0 t) gh := by
    refine Lemma415Energy.scalarRms_le_of_sqrt_integral_le ?_
    have hp := PDE.centeredPoincare_sq_on_boundedConvexDomain
      (PDE.isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) ht)
      (PDE.hasEuclideanDiameterLE_euclideanBall (0 : Vec d) ht)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le)
      ⟨0, PDE.center_mem_euclideanBall 0 ht⟩ (toH1Function ht hw hg hgrad)
    have hs := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d) (mul_nonneg (by norm_num) ht.le))] at hs
    rw [ball_zero_eq_pdeEuclideanBall ht]
    simpa only [toH1Function, PDE.integralAverage, PDE.vecNormSq, PDE.vecDot, euclideanSq, dot,
      sq_abs, mul_assoc, setAverage_eq, measureReal_def, smul_eq_mul] using hs
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 hae,
    ae_restrict_mem (measurableSet_ball' (0 : Vec d) (t / 2))] with y hy hym
  have hyn : euclideanNorm y ≤ t / 2 := (mem_ball_zero_iff'.1 hym).le
  have hev : v' =ᶠ[𝓝 y] v := by
    refine Filter.eventuallyEq_of_mem ((PDE.isOpen_euclideanBall 0 ρ').mem_nhds ?_) heq
    rw [← ball_zero_eq_pdeEuclideanBall hρ'0]
    exact hsub2 hym
  have hfd : fderiv ℝ v' y = fderiv ℝ v y := hev.fderiv_eq
  have hgrad_eq : gradient v' y = fun i => fderiv ℝ v y (Pi.single i 1) := by
    funext i
    simp only [gradient, coordinateDerivative, unitVector, hfd]
  have hfrob := TaylorHarmonic.frob_iteratedFDeriv_le ht hd ⟨hw, gh, hg, hgrad, hdiv⟩ hvs hvh
    hvae' hyn 1 le_rfl
  have hlhs : Real.sqrt (∑ ι : Fin 1 → Fin d,
      (iteratedFDeriv ℝ 1 v y (fun l => Pi.single (ι l) 1)) ^ 2) = euclideanNorm (gradient v' y) := by
    rw [hgrad_eq, euclideanNorm, euclideanSq, dot]
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun ι => ?_
    simp only [iteratedFDeriv_one_apply, Equiv.funUnique_apply, Fin.default_eq_zero, sq]
  rw [hlhs] at hfrob
  rw [hy]
  have hosc0 := scalarRms_nonneg (ball (0 : Vec d) t) (fun x => w x - ⨍ y in ball 0 t, w y)
  have hvr0 : 0 ≤ vectorRms volume (ball (0 : Vec d) t) gh := Real.sqrt_nonneg _
  refine hfrob.trans ?_
  have hK : (PDE.harmonicPointwiseConst d * ((1 : ℕ) : ℝ) / (t / 2)) ^ 1 *
      (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 t) (fun x => w x - ⨍ y in ball 0 t, w y)) ≤
      (PDE.harmonicPointwiseConst d * ((1 : ℕ) : ℝ) / (t / 2)) ^ 1 *
        (Real.sqrt (2 ^ d) * (2 ^ d * (2 * t) * vectorRms volume (ball 0 t) gh)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoin (Real.sqrt_nonneg _))
      (by positivity)
  refine hK.trans (le_of_eq ?_)
  push_cast
  field_simp
  ring


/-! ## The change of variables `y ↦ M y` with `M Mᵀ = B` -/

private theorem dot_mulVec_eq_dot_transpose_mulVec_aux (M : Mat d) (x y : Vec d) :
    dot (M.mulVec x) y = dot x (M.transpose.mulVec y) := by
  change dotProduct (M.mulVec x) y = dotProduct x (M.transpose.mulVec y)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- `|Mᵀ x|² = x · B x` for `B = M Mᵀ`. -/
private theorem euclideanSq_transpose_mulVec_eq_aux {M B : Mat d} (hA : M * M.transpose = B)
    (x : Vec d) : euclideanSq (M.transpose.mulVec x) = dot x (B.mulVec x) := by
  unfold euclideanSq
  rw [dot_mulVec_eq_dot_transpose_mulVec_aux M.transpose x (M.transpose.mulVec x),
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, hA]

/-- `|M y|² ≤ L |y|²` when `M Mᵀ ≤ L`. -/
private theorem euclideanSq_mulVec_le_aux {M B : Mat d} {L : ℝ} (hL : 0 ≤ L)
    (hA : M * M.transpose = B)
    (hb : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ)
    (y : Vec d) : euclideanSq (M.mulVec y) ≤ L * euclideanSq y := by
  set x := M.mulVec y with hx
  have h1 : euclideanSq (M.transpose.mulVec x) ≤ L * euclideanSq x := by
    rw [euclideanSq_transpose_mulVec_eq_aux hA]; exact (hb x).2
  have h2 : euclideanSq x = dot y (M.transpose.mulVec x) := by
    unfold euclideanSq
    rw [hx, dot_mulVec_eq_dot_transpose_mulVec_aux]
  have h3 := dot_sq_le_euclideanSq_mul y (M.transpose.mulVec x)
  have hs : 0 ≤ euclideanSq x := euclideanSq_nonneg x
  have hq : 0 ≤ euclideanSq y := euclideanSq_nonneg y
  have h4 : euclideanSq x * euclideanSq x ≤ (L * euclideanSq y) * euclideanSq x := by
    calc euclideanSq x * euclideanSq x = dot y (M.transpose.mulVec x) ^ 2 := by rw [← h2]; ring
      _ ≤ euclideanSq y * euclideanSq (M.transpose.mulVec x) := h3
      _ ≤ euclideanSq y * (L * euclideanSq x) := mul_le_mul_of_nonneg_left h1 hq
      _ = (L * euclideanSq y) * euclideanSq x := by ring
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h4 hpos

/-- `|y|² ≤ |M y|²` when `M Mᵀ ≥ 1`. -/
private theorem euclideanSq_le_mulVec_aux {M B : Mat d} {L : ℝ} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = B)
    (hb : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ)
    (y : Vec d) : euclideanSq y ≤ euclideanSq (M.mulVec y) := by
  have hdetT : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdet
  set z := M.transpose⁻¹.mulVec y with hz
  have hzy : M.transpose.mulVec z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have h1 : euclideanSq z ≤ euclideanSq y := by
    calc euclideanSq z ≤ dot z (B.mulVec z) := (hb z).1
      _ = euclideanSq (M.transpose.mulVec z) := (euclideanSq_transpose_mulVec_eq_aux hA z).symm
      _ = euclideanSq y := by rw [hzy]
  have h2 : euclideanSq y = dot z (M.mulVec y) := by
    have := dot_mulVec_eq_dot_transpose_mulVec_aux M.transpose z y
    rw [Matrix.transpose_transpose, hzy] at this
    exact this
  have h3 := dot_sq_le_euclideanSq_mul z (M.mulVec y)
  have hs : 0 ≤ euclideanSq (M.mulVec y) := euclideanSq_nonneg _
  have hq : 0 ≤ euclideanSq y := euclideanSq_nonneg y
  have h4 : euclideanSq y * euclideanSq y ≤ euclideanSq y * euclideanSq (M.mulVec y) := by
    calc euclideanSq y * euclideanSq y = dot z (M.mulVec y) ^ 2 := by rw [← h2]; ring
      _ ≤ euclideanSq z * euclideanSq (M.mulVec y) := h3
      _ ≤ euclideanSq y * euclideanSq (M.mulVec y) := mul_le_mul_of_nonneg_right h1 hs
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hs
  · exact le_of_mul_le_mul_left h4 hpos

/-- `1 ≤ |det M|` when `M Mᵀ ≥ 1`. -/
private theorem one_le_abs_det_aux {M B : Mat d} {L : ℝ} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = B)
    (hb : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ) :
    1 ≤ |M.det| := by
  have hinv : ∀ x : Vec d, M.mulVec (M⁻¹.mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hsub : ball (0 : Vec d) 1 ⊆ matrixEllipsoid M 1 := by
    intro x hx
    refine ⟨M⁻¹.mulVec x, ?_, ?_⟩
    · have h := euclideanSq_le_mulVec_aux hdet hA hb (M⁻¹.mulVec x)
      rw [hinv] at h
      have hx' := mem_ball_zero_iff'.1 hx
      show euclideanNorm (M⁻¹.mulVec x - 0) < 1
      rw [sub_zero]
      exact lt_of_le_of_lt (Real.sqrt_le_sqrt h) hx'
    · rw [Matrix.toLin'_apply, hinv]
  have h1 := measure_mono (μ := (volume : Measure (Vec d))) hsub
  rw [volume_matrixEllipsoid] at h1
  have hp : 0 < volume.real (ball (0 : Vec d) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  have hp' := hp
  rw [measureReal_def, ENNReal.toReal_pos_iff] at hp'
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp'.2.ne) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [← measureReal_def] at h2
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- **(7.17) on a centred ball, after the change of variables `y ↦ M y`, `M Mᵀ = B`.**
For `B` with `|ξ|² ≤ ξ·Bξ ≤ L|ξ|²`, `v ∈ H¹(B_s)` with `∇·(B∇v) = 0` weakly in `B_s` and weak
gradient `g`, `|g| ≤ C ‖g‖_{L̲²(B_s)}` almost everywhere in the ellipsoid `M B_{s/(2√L)}`. -/
theorem constantCoefficient_gradient_ae_le_centered (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B M : Mat d), M.det ≠ 0 → M * M.transpose = B →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
        dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ) →
      ∀ (s : ℝ), 0 < s → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp v 2 (volume.restrict (ball 0 s)) →
        (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball 0 s))) →
        HasWeakGradient (ball 0 s) v g →
        HasWeakDivergence (ball 0 s) (fun y => B.mulVec (g y)) (fun _ => 0) →
        ∀ᵐ y ∂(volume.restrict (matrixEllipsoid M (s / (2 * Real.sqrt L)))),
          euclideanNorm (g y) ≤ C * vectorRms volume (ball 0 s) g := by
  obtain ⟨CH, hCH, hH⟩ := harmonic_gradient_ae_le hd
  have hκ : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL
  have hκ0 : 0 < Real.sqrt L := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨CH * Real.sqrt (L * Real.sqrt L ^ d), by positivity,
    fun B M hdet hMM hb s hs v g hv hg hgrad hdiv => ?_⟩
  set κ := Real.sqrt L with hκdef
  set t := s / κ with htdef
  have ht : 0 < t := div_pos hs hκ0
  have hts : κ * t = s := by rw [htdef]; field_simp
  have hsq1 := euclideanSq_mulVec_le_aux hL0.le hMM hb
  have hnorm1 : ∀ y, euclideanNorm (M.mulVec y) ≤ κ * euclideanNorm y := fun y => by
    unfold euclideanNorm
    rw [hκdef, ← Real.sqrt_mul hL0.le]
    exact Real.sqrt_le_sqrt (hsq1 y)
  have hEsub : matrixEllipsoid M t ⊆ ball 0 s := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : euclideanNorm (y - 0) < t := hy
    rw [sub_zero] at hy'
    rw [mem_ball_zero_iff', Matrix.toLin'_apply]
    calc euclideanNorm (M.mulVec y) ≤ κ * euclideanNorm y := hnorm1 y
      _ < κ * t := mul_lt_mul_of_pos_left hy' hκ0
      _ = s := hts
  have hgE : HasWeakGradient (matrixEllipsoid M t) v g := hasWeakGradient_mono hEsub hgrad
  subst hMM
  have hdivE : HasWeakDivergence (matrixEllipsoid M t)
      (fun x => (M * M.transpose).mulVec (g x)) (fun _ => 0) := hdiv.mono' hEsub
  have hGgrad := hgE.comp_matrixEllipsoid hdet
  have hGdiv := HasWeakDivergence.comp_matrixEllipsoid hdet (fun k => (hgE k).2.1) hdivE
  have hvE : MemLp v 2 (volume.restrict (matrixMeasurableEquiv M hdet '' ball 0 t)) := by
    rw [← matrixEllipsoid_eq_image hdet]
    exact hv.mono_measure (Measure.restrict_mono hEsub le_rfl)
  have hgEi : ∀ k, MemLp (fun y => g y k) 2
      (volume.restrict (matrixMeasurableEquiv M hdet '' ball 0 t)) := fun k => by
    rw [← matrixEllipsoid_eq_image hdet]
    exact (hg k).mono_measure (Measure.restrict_mono hEsub le_rfl)
  have hw := MemLp.comp_matrixEllipsoid hdet hvE
  have hGi : ∀ i, MemLp (fun y => (M.transpose.mulVec (g (M.mulVec y))) i) 2
      (volume.restrict (ball 0 t)) := fun i => by
    have h : MemLp (fun y => ∑ k, M k i * g (M.mulVec y) k) 2 (volume.restrict (ball (0 : Vec d) t)) :=
      memLp_finsetSum _ fun k _ => (MemLp.comp_matrixEllipsoid hdet (hgEi k)).const_mul (M k i)
    refine h.ae_eq (Eventually.of_forall fun y => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hmain := hH t ht _ _ hw hGi hGgrad hGdiv
  -- the bound for the rescaled gradient
  have hdet1 := one_le_abs_det_aux hdet rfl hb
  have hvr : vectorRms volume (ball 0 t) (fun y => M.transpose.mulVec (g (M.mulVec y))) ≤
      Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g := by
    have hA : 0 ≤ vectorRms volume (ball 0 t) (fun y => M.transpose.mulVec (g (M.mulVec y))) :=
      Real.sqrt_nonneg _
    have hB : 0 ≤ Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (pow_le_pow_iff_left₀ hA hB two_ne_zero).1 ?_
    rw [Lemma415Energy.vectorRms_sq_eq, mul_pow,
      Real.sq_sqrt (mul_nonneg hL0.le (pow_nonneg hκ0.le _)), Lemma415Energy.vectorRms_sq_eq]
    have hVs : volume.real (ball (0 : Vec d) s) = κ ^ d * volume.real (ball (0 : Vec d) t) := by
      rw [volume_real_ball_eq_mul 0 hs, volume_real_ball_eq_mul 0 ht, ← hts, mul_pow]; ring
    have hVt := Lemma415Energy.volume_real_ball_pos' (0 : Vec d) ht
    have hgi_s : IntegrableOn (fun y => euclideanSq (g y)) (ball 0 s) :=
      integrableOn_euclideanSq_of_memLp hg
    have hgi_E : IntegrableOn (fun y => euclideanSq (g y))
        (matrixMeasurableEquiv M hdet '' ball 0 t) := by
      rw [← matrixEllipsoid_eq_image hdet]; exact hgi_s.mono_set hEsub
    have hI2 : IntegrableOn (fun y => euclideanSq (g (M.mulVec y))) (ball 0 t) :=
      IntegrableOn.comp_matrixEllipsoid hdet (h := fun x => euclideanSq (g x)) hgi_E
    have hI1 : IntegrableOn (fun y => euclideanSq (M.transpose.mulVec (g (M.mulVec y))))
        (ball 0 t) :=
      integrableOn_euclideanSq_of_memLp (F := fun y => M.transpose.mulVec (g (M.mulVec y))) hGi
    have hcv := setIntegral_matrixEllipsoid hdet t (fun x => euclideanSq (g x))
    have hmono1 : ∫ y in ball 0 t, euclideanSq (M.transpose.mulVec (g (M.mulVec y))) ≤
        L * ∫ y in ball 0 t, euclideanSq (g (M.mulVec y)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hI1 (hI2.const_mul L) (measurableSet_ball' 0 t) (fun y _ => ?_)
      rw [euclideanSq_transpose_mulVec_eq_aux rfl]
      exact (hb _).2
    have hI0 : 0 ≤ ∫ y in ball 0 t, euclideanSq (g (M.mulVec y)) :=
      integral_nonneg fun y => euclideanSq_nonneg _
    have hIcv : ∫ y in ball 0 t, euclideanSq (g (M.mulVec y)) ≤
        ∫ x in matrixEllipsoid M t, euclideanSq (g x) := by
      rw [hcv]
      calc ∫ y in ball 0 t, euclideanSq (g (M.mulVec y))
          = 1 * ∫ y in ball 0 t, euclideanSq (g (M.mulVec y)) := (one_mul _).symm
        _ ≤ |M.det| * ∫ y in ball 0 t, euclideanSq (g (M.mulVec y)) :=
          mul_le_mul_of_nonneg_right hdet1 hI0
    have hmono2 : ∫ x in matrixEllipsoid M t, euclideanSq (g x) ≤
        ∫ x in ball 0 s, euclideanSq (g x) :=
      setIntegral_mono_set hgi_s (Eventually.of_forall fun y => euclideanSq_nonneg _)
        hEsub.eventuallyLE
    rw [hVs]
    have e : L * κ ^ d * ((κ ^ d * volume.real (ball (0 : Vec d) t))⁻¹ *
        ∫ y in ball 0 s, euclideanSq (g y)) =
        (volume.real (ball (0 : Vec d) t))⁻¹ * (L * ∫ y in ball 0 s, euclideanSq (g y)) := by
      have : κ ^ d ≠ 0 := by positivity
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmono1.trans (mul_le_mul_of_nonneg_left
      (hIcv.trans hmono2) hL0.le)) (inv_nonneg.2 hVt.le)
  have hpt : ∀ᵐ y ∂(volume.restrict (ball (0 : Vec d) (t / 2))),
      euclideanNorm (g (M.mulVec y)) ≤
        CH * Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g := by
    filter_upwards [hmain] with y hy
    have h1 : euclideanNorm (g (M.mulVec y)) ≤
        euclideanNorm (M.transpose.mulVec (g (M.mulVec y))) := by
      unfold euclideanNorm
      refine Real.sqrt_le_sqrt ?_
      rw [euclideanSq_transpose_mulVec_eq_aux rfl]
      exact (hb _).1
    calc euclideanNorm (g (M.mulVec y))
        ≤ euclideanNorm (M.transpose.mulVec (g (M.mulVec y))) := h1
      _ ≤ CH * vectorRms volume (ball 0 t) (fun y => M.transpose.mulVec (g (M.mulVec y))) := hy
      _ ≤ CH * (Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g) :=
        mul_le_mul_of_nonneg_left hvr hCH
      _ = CH * Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g := by ring
  have hae1 : ∀ᵐ x ∂(Measure.map (matrixMeasurableEquiv M hdet)
      (volume.restrict (ball (0 : Vec d) (t / 2)))),
      euclideanNorm (g x) ≤ CH * Real.sqrt (L * κ ^ d) * vectorRms volume (ball 0 s) g :=
    (matrixMeasurableEquiv M hdet).measurableEmbedding.ae_map_iff.2 hpt
  rw [map_restrict_matrixMeasurableEquiv hdet,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'] at hae1
  rw [show s / (2 * Real.sqrt L) = t / 2 by rw [htdef, hκdef]; field_simp,
    matrixEllipsoid_eq_image hdet]
  exact hae1

/-! ## The estimate on a ball with any centre, and the covering -/

/-- (7.17) on `B_s(c)`, in the translated ellipsoid `c + M B_{s/(2√L)}`. -/
private theorem constantCoefficient_gradient_ae_le_translated (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B M : Mat d), M.det ≠ 0 → M * M.transpose = B →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
        dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ) →
      ∀ (c : Vec d) (s : ℝ), 0 < s → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp v 2 (volume.restrict (ball c s)) →
        (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball c s))) →
        HasWeakGradient (ball c s) v g →
        HasWeakDivergence (ball c s) (fun y => B.mulVec (g y)) (fun _ => 0) →
        ∀ᵐ z ∂(volume.restrict ((fun y => c + y) '' matrixEllipsoid M (s / (2 * Real.sqrt L)))),
          euclideanNorm (g z) ≤ C * vectorRms volume (ball c s) g := by
  obtain ⟨C, hC, hmain⟩ := constantCoefficient_gradient_ae_le_centered hd hL
  refine ⟨C, hC, fun B M hdet hMM hb c s hs v g hv hg hgrad hdiv => ?_⟩
  have hshift : ∀ x ∈ ball (0 : Vec d) s, x + c ∈ ball c s := fun x hx => by
    have : euclideanNorm (x - 0) < s := hx
    show euclideanNorm (x + c - c) < s
    rwa [add_sub_cancel_right, ← sub_zero x]
  have e1 : (fun x => v (x + c)) = fun x => v (c + x) := funext fun x => by rw [add_comm]
  have e2 : (fun x => g (x + c)) = fun x => g (c + x) := funext fun x => by rw [add_comm]
  have hv' : MemLp (fun y => v (c + y)) 2 (volume.restrict (ball 0 s)) :=
    MemLp.ball_add (c := c) (z := c) (z' := 0) (by simp) hv
  have hg' : ∀ i, MemLp (fun y => g (c + y) i) 2 (volume.restrict (ball 0 s)) := fun i =>
    MemLp.ball_add (c := c) (z := c) (z' := 0) (by simp) (hg i)
  have hgrad' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali c s)
    (isOpen_ball_vitali 0 s) hshift hgrad
  have hdiv' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali c s)
    (isOpen_ball_vitali 0 s) hshift hdiv
  rw [e1, e2] at hgrad'
  have e3 : (fun x => B.mulVec (g (x + c))) = fun x => B.mulVec (g (c + x)) :=
    funext fun x => by rw [add_comm]
  simp only [e3] at hdiv'
  have h := hmain B M hdet hMM hb s hs _ _ hv' hg' hgrad' hdiv'
  have hr : vectorRms volume (ball 0 s) (fun y => g (c + y)) = vectorRms volume (ball c s) g :=
    vectorRms_shift (c := c) (z := c) (z' := 0) (T := s) (by simp) g
  rw [hr] at h
  have hmp := (measurePreserving_add_left (volume : Measure (Vec d)) c).restrict_image_emb
    (measurableEmbedding_addLeft c) (matrixEllipsoid M (s / (2 * Real.sqrt L)))
  rw [← hmp.map_eq]
  exact (measurableEmbedding_addLeft c).ae_map_iff.2 h

/-- Monotonicity of the normalized `L²` norm of a vector field from `B_r(c)` to
`B_{2r}(x) ⊇ B_r(c)`: the constant is `2^{d/2}`. -/
private theorem vectorRms_ball_le_of_subset {c x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball x (2 * r)) {g : Vec d → Vec d}
    (hg : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x (2 * r)))) :
    vectorRms volume (ball c r) g ≤
      Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g := by
  have hA : 0 ≤ vectorRms volume (ball c r) g := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ hA hB two_ne_zero).1 ?_
  rw [Lemma415Energy.vectorRms_sq_eq, mul_pow, Real.sq_sqrt (by positivity),
    Lemma415Energy.vectorRms_sq_eq]
  have hV : volume.real (ball x (2 * r)) = 2 ^ d * volume.real (ball c r) := by
    rw [volume_real_ball_eq_mul x (by positivity : 0 < 2 * r), volume_real_ball_eq_mul c hr,
      mul_pow]
    ring
  have hVc := Lemma415Energy.volume_real_ball_pos' c hr
  have hmono : ∫ y in ball c r, euclideanSq (g y) ≤ ∫ y in ball x (2 * r), euclideanSq (g y) :=
    setIntegral_mono_set (integrableOn_euclideanSq_of_memLp hg)
      (Eventually.of_forall fun y => euclideanSq_nonneg _) hsub.eventuallyLE
  rw [hV]
  have e : (2 : ℝ) ^ d * ((2 ^ d * volume.real (ball c r))⁻¹ *
      ∫ y in ball x (2 * r), euclideanSq (g y)) =
      (volume.real (ball c r))⁻¹ * ∫ y in ball x (2 * r), euclideanSq (g y) := by
    have : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hVc.le)

/-- **(7.17), almost everywhere form.** For `L ≥ 1` there is `C(d, L)` such that, for every
symmetric `B` with `|ξ|² ≤ ξ·Bξ ≤ L|ξ|²`, `x ∈ ℝ^d`, `r > 0` and every `v ∈ H¹(B_{2r}(x))` with
`∇·(B∇v) = 0` weakly in `B_{2r}(x)`, with weak gradient `g`,
`|g| ≤ C ‖g‖_{L̲²(B_{2r}(x))}` almost everywhere in `B_r(x)`. -/
theorem constantCoefficient_gradient_ae_le (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Mat d, B.transpose = B →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
        dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ) →
      ∀ (x : Vec d) (r : ℝ), 0 < r → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp v 2 (volume.restrict (ball x (2 * r))) →
        (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x (2 * r)))) →
        HasWeakGradient (ball x (2 * r)) v g →
        HasWeakDivergence (ball x (2 * r)) (fun y => B.mulVec (g y)) (fun _ => 0) →
        ∀ᵐ z ∂(volume.restrict (ball x r)),
          euclideanNorm (g z) ≤ C * vectorRms volume (ball x (2 * r)) g := by
  obtain ⟨C₀, hC₀, hmain⟩ := constantCoefficient_gradient_ae_le_translated hd hL
  refine ⟨C₀ * Real.sqrt (2 ^ d), by positivity,
    fun B hsymm hb x r hr v g hv hg hgrad hdiv => ?_⟩
  obtain ⟨M, hdet, hMM⟩ := exists_mul_transpose_eq hsymm (Λ := L) hb
  have hL0 : 0 < L := by linarith
  have hκ0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  set E := matrixEllipsoid M (r / (2 * Real.sqrt L)) with hE
  set K : Set (Vec d) := {c | euclideanNorm (c - x) ≤ r} with hK
  have hcont : Continuous fun y : Vec d => euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hKc : IsCompact K := by
    refine (isCompact_closedBall x r).of_isClosed_subset (isClosed_le hcont continuous_const) ?_
    intro c hc
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm'' (c - x) i).trans hc
  have hEo : IsOpen E := by
    have : IsOpen (matrixCLE M hdet '' ball 0 (r / (2 * Real.sqrt L))) :=
      (matrixCLE M hdet).isOpenMap _ (isOpen_ball_vitali 0 _)
    exact this
  have hE0 : (0 : Vec d) ∈ E := by
    refine ⟨0, ?_, by simp⟩
    show euclideanNorm (0 - 0) < r / (2 * Real.sqrt L)
    rw [sub_zero]
    simpa [euclideanNorm, euclideanSq, dot] using div_pos hr (by positivity : 0 < 2 * Real.sqrt L)
  have hWo : ∀ c : Vec d, IsOpen ((fun y => c + y) '' E) := fun c =>
    (Homeomorph.addLeft c).isOpenMap _ hEo
  have hWc : ∀ c : Vec d, c ∈ (fun y => c + y) '' E := fun c => ⟨0, hE0, by simp⟩
  obtain ⟨T, hTK, hTfin, hTcov⟩ := hKc.elim_finite_subcover_image (b := K)
    (c := fun c => (fun y => c + y) '' E) (fun c _ => hWo c)
    (fun c hc => Set.mem_biUnion hc (hWc c))
  have hloc : ∀ c ∈ K, ∀ᵐ z ∂(volume.restrict ((fun y => c + y) '' E)),
      euclideanNorm (g z) ≤ C₀ * Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g := by
    intro c hc
    have hsub : ball c r ⊆ ball x (2 * r) := fun z hz => by
      have h1 : euclideanNorm (z - c) < r := hz
      have h2 : euclideanNorm (c - x) ≤ r := hc
      show euclideanNorm (z - x) < 2 * r
      have := euclideanNorm_add_le' (z - c) (c - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h := hmain B M hdet hMM hb c r hr v g (hv.mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun i => (hg i).mono_measure (Measure.restrict_mono hsub le_rfl))
      (hasWeakGradient_mono hsub hgrad) (hdiv.mono' hsub)
    have hrms := vectorRms_ball_le_of_subset hr hsub hg
    filter_upwards [h] with z hz
    calc euclideanNorm (g z) ≤ C₀ * vectorRms volume (ball c r) g := hz
      _ ≤ C₀ * (Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g) :=
        mul_le_mul_of_nonneg_left hrms hC₀
      _ = C₀ * Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g := by ring
  have hcov : ∀ᵐ z ∂(volume.restrict (⋃ c ∈ T, (fun y => c + y) '' E)),
      euclideanNorm (g z) ≤ C₀ * Real.sqrt (2 ^ d) * vectorRms volume (ball x (2 * r)) g :=
    (ae_restrict_biUnion_iff _ hTfin.countable _).2 fun c hc => hloc c (hTK hc)
  have hball : ball x r ⊆ K := fun z hz => by
    have : euclideanNorm (z - x) < r := hz
    exact this.le
  exact ae_restrict_of_ae_restrict_of_subset (hball.trans hTcov) hcov

/-- **(7.17) for the weak gradient, in the convention of `CoefficientField`.** For `L ≥ 1` there is
`C(d, L)` such that, for every symmetric `B` with `|ξ|² ≤ ξ·Bξ ≤ L|ξ|²`, `x ∈ ℝ^d`, `r > 0` and
every `v ∈ H¹(B_{2r}(x))` with `∇·(B∇v) = 0` weakly in `B_{2r}(x)`, with weak gradient `g`,
`‖|g|‖_{L^∞(B_r(x))} ≤ C ‖|g|‖_{L̲²(B_{2r}(x))}`. -/
theorem constantCoefficient_gradient_bound (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Mat d, B.transpose = B →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
        dot ξ (B.mulVec ξ) ≤ L * euclideanSq ξ) →
      ∀ (x : Vec d) (r : ℝ), 0 < r → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp v 2 (volume.restrict (ball x (2 * r))) →
        (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x (2 * r)))) →
        HasWeakGradient (ball x (2 * r)) v g →
        HasWeakDivergence (ball x (2 * r)) (fun y => B.mulVec (g y)) (fun _ => 0) →
        MemLp (fun y => euclideanNorm (g y)) ⊤ (volume.restrict (ball x r)) ∧
          PDE.eLpMeanNormOn (ball x r) ⊤ (fun y => euclideanNorm (g y)) ≤
            ENNReal.ofReal C *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y)) := by
  obtain ⟨C, hC, hmain⟩ := constantCoefficient_gradient_ae_le hd hL
  refine ⟨C, hC, fun B hsymm hB x r hr v g hv hg hw hdiv => ?_⟩
  have hae' := hmain B hsymm hB x r hr v g hv hg hw hdiv
  have hR : 0 < 2 * r := by linarith
  have hsub : ball x r ⊆ ball x (2 * r) := by
    intro y hy
    have : euclideanNorm (y - x) < r := hy
    show euclideanNorm (y - x) < 2 * r
    linarith
  have hnormae : ∀ᵐ y ∂volume.restrict (ball x r),
      ‖euclideanNorm (g y)‖ ≤ C * vectorRms volume (ball x (2 * r)) g := by
    filter_upwards [hae'] with y hy
    have h0 : 0 ≤ euclideanNorm (g y) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg h0]
    exact hy
  have hfin : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_lt_top x r).ne
  have hmeas : AEStronglyMeasurable (fun y => euclideanNorm (g y))
      (volume.restrict (ball x r)) :=
    (memLp_euclideanNorm_of_coord hg).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hsub le_rfl)
  refine ⟨memLp_top_of_bound hmeas _ hnormae, ?_⟩
  have hpos : 0 < volume (ball x r) := pos_iff_ne_zero.mpr (volume_ball_ne_zero' x hr)
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball x r)) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos (volume_ball_lt_top x r)
  have hnorm' : ∀ᵐ y ∂PDE.normalizedVolumeOn (ball x r),
      ‖euclideanNorm (g y)‖ ≤ C * vectorRms volume (ball x (2 * r)) g :=
    Measure.ae_smul_measure hnormae _
  rw [eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' x hR) hg,
    ← ENNReal.ofReal_mul hC]
  have hmeasN : AEStronglyMeasurable (fun y => euclideanNorm (g y))
      (PDE.normalizedVolumeOn (ball x r)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hmeas.smul_measure _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_exponent_top hmeasN]
  exact eLpNormEssSup_le_of_ae_bound hnorm'

/-- **(7.17) in the convention of the book.** For `Λ ≥ 0` there is `C(d, Λ)` such that, for every
symmetric `a₀` with `(1/2)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + 1/2)|ξ|²`, `x ∈ ℝ^d`, `r > 0` and every
`v ∈ H¹(B_{2r}(x))` with `∇·(a₀∇v) = 0` weakly in `B_{2r}(x)` and weak gradient `g`,
`‖|g|‖_{L^∞(B_r(x))} ≤ C ‖|g|‖_{L̲²(B_{2r}(x))}`. -/
theorem constantCoefficient_gradient_bound_half (hd : 0 < d) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a₀ : Mat d, a₀.transpose = a₀ →
      (∀ ξ : Vec d, 1 / 2 * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
        dot ξ (a₀.mulVec ξ) ≤ (Λ + 1 / 2) * euclideanSq ξ) →
      ∀ (x : Vec d) (r : ℝ), 0 < r → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp v 2 (volume.restrict (ball x (2 * r))) →
        (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x (2 * r)))) →
        HasWeakGradient (ball x (2 * r)) v g →
        HasWeakDivergence (ball x (2 * r)) (fun y => a₀.mulVec (g y)) (fun _ => 0) →
        MemLp (fun y => euclideanNorm (g y)) ⊤ (volume.restrict (ball x r)) ∧
          PDE.eLpMeanNormOn (ball x r) ⊤ (fun y => euclideanNorm (g y)) ≤
            ENNReal.ofReal C *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y)) := by
  obtain ⟨C, hC, hmain⟩ := constantCoefficient_gradient_bound hd (L := 2 * Λ + 1) (by linarith)
  refine ⟨C, hC, fun a₀ hsymm ha x r hr v g hv hg hw hdiv => ?_⟩
  refine hmain ((2 : ℝ) • a₀) (by rw [Matrix.transpose_smul, hsymm]) (fun ξ => ?_) x r hr v g hv hg
    hw ?_
  · have h := ha ξ
    have e : dot ξ (((2 : ℝ) • a₀).mulVec ξ) = 2 * dot ξ (a₀.mulVec ξ) := by
      rw [Matrix.smul_mulVec]
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    constructor <;> nlinarith [h.1, h.2]
  · have h := hdiv.const_smul' (2 : ℝ)
    simpa only [Matrix.smul_mulVec] using h

end QSH
