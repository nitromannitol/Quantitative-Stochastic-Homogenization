import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824HeatAverage
import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.C11Flattening

/-!
# Lemma 8.24, (8.83): the equation of the two-scale expansion `H`

Armstrong–Kuusi–Mourrat, Section 8.6, Lemma 8.24 (AKM.txt 20885-20921):

"By a computation very similar to the one in the proof of Lemma 6.7, we obtain the identity
(8.83) with `F_i = ∑_{j,k} ∂_j∂_kP̄(t, x - y)(S̃_{e_k,ij} - a_ij φ̃_{e_k})` and
`f = ∂ₜ(∑_k φ̃_{e_k} ∂_kP̄(t, x - y))`."

The computation, at a fixed time `t`, with `g_k = ∂_kP̄(t, · - y)` and `σ_k = S̃_{e_k}`:

* pointwise, `a∇H + F = ∑_k (g_k ā e_k + g_k (a(e_k + ∇φ_{e_k}) - ā e_k) + σ_k ∇g_k)`
  (`greenFieldSum_eq`): the terms `φ̃_{e_k} a∇g_k` of `a∇H` and of `F` cancel;
* the field `g_k (a(e_k + ∇φ_{e_k}) - ā e_k) + σ_k ∇g_k` is the row-wise divergence of the skew
  matrix field `g_k σ_k` (the equation (6.6) of the flux correctors, as in Lemma 6.7), hence has
  weak divergence `0`; the remaining field `∑_k g_k ā e_k = ā∇P̄` has divergence
  `∑_{ij} ā_ij ∂_i∂_jP̄ = ∂ₜP̄` (`hasWeakDivergence_greenFieldSum`).

In time, `∂ₜH = ∂ₜP̄ + f` (the definition of `f`). The weak form of (8.83) on `ℝ^d × (1, ∞)` is
then the slice identity in space (`HasWeakDivergence.integral_of_contDiff_one`) and an integration
by parts in time at every `x`, combined by Fubini's theorem.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Notation at a fixed time -/

private theorem mulVec_unitVector_l824 (A : Mat d) (i k : Fin d) :
    (A.mulVec (unitVector k)) i = A i k := by
  simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]

private theorem euclideanNorm_unitVector_l824 (k : Fin d) : euclideanNorm (unitVector k) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- `g_k(x) = ∂_kP̄(t, x - y)`. -/
def greenSlope (aBar : Mat d) (t : ℝ) (y : Vec d) (k : Fin d) (x : Vec d) : ℝ :=
  coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)

/-- `S̃_{e_k}(x) = S_{e_k}(x) - (S_{e_k})_{B_{√t}(y)}`. -/
def greenFluxShift (S : Vec d → Vec d → Mat d) (t : ℝ) (y : Vec d) (k : Fin d) (x : Vec d) :
    Mat d :=
  fun i j => S (unitVector k) x i j - ⨍ w in ball y (Real.sqrt t), S (unitVector k) w i j

theorem contDiff_greenSlope (aBar : Mat d) (t : ℝ) (y : Vec d) (k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (greenSlope aBar t y k) :=
  (contDiff_coordinateDerivative_top ((contDiff_homogenizedHeatKernel aBar t).of_le le_top) k).comp
    (contDiff_id.sub contDiff_const)

theorem coordinateDerivative_greenSlope (aBar : Mat d) (t : ℝ) (y : Vec d) (k j : Fin d)
    (x : Vec d) :
    coordinateDerivative j (greenSlope aBar t y k) x =
      coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y) := by
  show fderiv ℝ (fun x => coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)) x
      (unitVector j) = fderiv ℝ (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y)
      (unitVector j)
  rw [fderiv_comp_sub]

theorem greenFluxShift_skew {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (cd : CorrectorData a aBar) (t : ℝ) (y : Vec d) (k : Fin d) (x : Vec d) (i j : Fin d) :
    greenFluxShift cd.S t y k x i j = -greenFluxShift cd.S t y k x j i := by
  have hs := cd.flux_skew (unitVector k) (euclideanNorm_unitVector_l824 k)
  unfold greenFluxShift
  have h1 : ∀ w, cd.S (unitVector k) w j i = -cd.S (unitVector k) w i j := fun w => hs w i j
  simp only [setAverage_eq, h1, integral_neg, smul_neg]
  ring

/-- The field `X_k = a(e_k + ∇φ_{e_k})`. -/
def greenCorrectorFlux {Λ : ℝ} (a : CoefficientField d Λ) (Dφ : Vec d → Vec d → Vec d) (k : Fin d)
    (x : Vec d) : Vec d :=
  (a x).mulVec (unitVector k + Dφ (unitVector k) x)

/-- The field `∑_k (g_k ā e_k + g_k (X_k - ā e_k) + σ_k ∇g_k)` of the computation. -/
def greenFieldSum {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (Dφ : Vec d → Vec d → Vec d)
    (S : Vec d → Vec d → Mat d) (t : ℝ) (y : Vec d) (x : Vec d) : Vec d :=
  ∑ k : Fin d, (greenSlope aBar t y k x • aBar.mulVec (unitVector k) +
    fun i => greenSlope aBar t y k x *
        (greenCorrectorFlux a Dφ k x i - aBar.mulVec (unitVector k) i) +
      ∑ j : Fin d, greenFluxShift S t y k x i j * coordinateDerivative j (greenSlope aBar t y k) x)

/-! ## The weak divergence at a fixed time -/

/-- **The computation of Lemma 6.7 at a fixed time**: the field `greenFieldSum` has weak
divergence `∑_k ā e_k · ∇g_k`. The rows of the skew matrix field `g_k σ_k` have the weak
divergences `g_k (X_k - ā e_k) + σ_k ∇g_k` by the product rule and (6.6); a field whose entries
are the divergences of the rows of a skew field is divergence free. -/
theorem hasWeakDivergence_greenFieldSum {a : CoefficientField d Λ} {aBar : Mat d}
    (cd : CorrectorData a aBar) (t : ℝ) (y : Vec d) :
    HasWeakDivergence univ (greenFieldSum a aBar cd.Dφ cd.S t y)
      (fun x => ∑ k : Fin d, dot (aBar.mulVec (unitVector k)) (gradient (greenSlope aBar t y k) x))
    := by
  have hk : ∀ k : Fin d, HasWeakDivergence univ
      (fun x => greenSlope aBar t y k x • aBar.mulVec (unitVector k) +
        fun i => greenSlope aBar t y k x *
            (greenCorrectorFlux a cd.Dφ k x i - aBar.mulVec (unitVector k) i) +
          ∑ j : Fin d, greenFluxShift cd.S t y k x i j *
            coordinateDerivative j (greenSlope aBar t y k) x)
      (fun x => dot (aBar.mulVec (unitVector k)) (gradient (greenSlope aBar t y k) x)) := by
    intro k
    have hg := contDiff_greenSlope aBar t y k
    have he := euclideanNorm_unitVector_l824 k
    -- the constant field `ā e_k` times `g_k`
    have h1 := (hasWeakDivergence_const_field (aBar.mulVec (unitVector k))).smul_smooth hg
    -- the rows of `g_k σ_k`
    have hrow : ∀ i, HasWeakDivergence univ
        (fun x m => greenSlope aBar t y k x * greenFluxShift cd.S t y k x i m)
        (fun x => greenSlope aBar t y k x *
            (greenCorrectorFlux a cd.Dφ k x i - aBar.mulVec (unitVector k) i) +
          ∑ j : Fin d, greenFluxShift cd.S t y k x i j *
            coordinateDerivative j (greenSlope aBar t y k) x) := by
      intro i
      have hS := cd.flux_divergence (unitVector k) he i
      have hS' := hS.sub (hasWeakDivergence_const_field
        (fun m => ⨍ w in ball y (Real.sqrt t), cd.S (unitVector k) w i m))
      have h := hS'.smul_smooth hg
      convert h using 1
      · funext x m
        simp [greenFluxShift, smul_eq_mul]
      · funext x
        simp only [sub_zero, greenCorrectorFlux, dot, gradient, greenFluxShift]
        rfl
    have h2 := hasWeakDivergence_zero_of_skew_rows
      (M := fun x i m => greenSlope aBar t y k x * greenFluxShift cd.S t y k x i m)
      (fun x i j => by rw [greenFluxShift_skew cd t y k x i j]; ring) hrow
    have h3 := hasWeakDivergence_add h1 h2
    convert h3 using 1
    funext x
    simp only [mul_zero, zero_add, add_zero]
  exact hasWeakDivergence_finset_sum_of Finset.univ fun k _ => hk k

/-- The algebra of the pointwise identity, for a fixed row `i`: `A = a_{i·}`, `Ab k = ā_{ik}`,
`P k = ∂_kP̄`, `D k l = (∇φ_{e_k})_l`, `ph k = φ̃_{e_k}`, `Q k j = ∂_j∂_kP̄`,
`σ k j = S̃_{e_k,ij}`. -/
theorem greenField_algebra (A Ab P ph : Fin d → ℝ) (D Q σ : Fin d → Fin d → ℝ) :
    (∑ l, A l * (P l + ∑ k, (P k * D k l + ph k * Q k l))) +
        ∑ j, ∑ k, Q k j * (σ k j - A j * ph k) =
      ∑ k, (P k * Ab k + (P k * ((A k + ∑ l, A l * D k l) - Ab k) + ∑ j, σ k j * Q k j)) := by
  have c1 : ∑ l, ∑ k, A l * (P k * D k l) = ∑ k, ∑ l, P k * (A l * D k l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have c2 : ∑ j, ∑ k, Q k j * σ k j = ∑ k, ∑ j, σ k j * Q k j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have c3 : ∑ l, ∑ k, A l * (ph k * Q k l) = ∑ j, ∑ k, Q k j * (A j * ph k) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have c4 : ∑ l, A l * P l = ∑ k, P k * A k := Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- **The pointwise identity** `a∇H + F = greenFieldSum`: the terms `φ̃_{e_k} a∇∂_kP̄` of `a∇H`
and of `F` cancel. -/
theorem greenFieldSum_eq {a : CoefficientField d Λ} {aBar : Mat d} (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) (t : ℝ) (x y : Vec d) :
    (a x).mulVec (greenTwoScaleExpansionGrad aBar φ Dφ t x y) +
        greenExpansionFlux a aBar φ S t x y =
      greenFieldSum a aBar Dφ S t y x := by
  funext i
  have h := greenField_algebra (fun l => a x i l) (fun k => aBar i k)
    (fun k => coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y))
    (fun k => φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y)
    (fun k l => Dφ (unitVector k) x l)
    (fun k j => coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t))
      (x - y))
    (fun k j => greenFluxShift S t y k x i j)
  convert h using 1
  · simp only [greenTwoScaleExpansionGrad, greenExpansionFlux, greenFluxShift, Matrix.mulVec,
      dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gradient]
  · simp only [greenFieldSum, greenCorrectorFlux, greenSlope, coordinateDerivative_greenSlope,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_unitVector_l824,
      Matrix.mulVec_add]
    simp only [Matrix.mulVec, dotProduct]

/-! ## The time derivative of `H` -/

/-- The corrector part `∑_k φ̃_{e_k}(t, x) ∂_kP̄(t, x - y)` of `H`; `f` is its time derivative. -/
def greenCorrectorPart (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  ∑ k : Fin d, (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
    coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)

/-- `∂ₜ∂_kP̄(t, w)`, as in `hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time`. -/
def homogenizedSlopeTimeDeriv (A : Mat d) (t : ℝ) (w : Vec d) (k : Fin d) : ℝ :=
  homogenizedHeatKernel A t w * (-(d : ℝ) / (2 * t) + dot w (A⁻¹.mulVec w) / (4 * t ^ 2)) *
      (-((A⁻¹.mulVec w) k) / (2 * t)) +
    homogenizedHeatKernel A t w * ((A⁻¹.mulVec w) k / (2 * t ^ 2))

/-- The source `f` written out: `∑_k (-∂ₜ(φ_{e_k} ∗ Φ(t, ·))(y) ∂_kP̄ + φ̃_{e_k} ∂ₜ∂_kP̄)`. -/
def greenSourceExplicit (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  ∑ k : Fin d, (-heatAverageTimeDeriv (φ (unitVector k)) t y *
      coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) +
    (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
      homogenizedSlopeTimeDeriv aBar t (x - y) k)

theorem hasDerivAt_greenCorrectorPart {aBar : Mat d} (hsymm : aBar.transpose = aBar)
    {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y) {t : ℝ}
    (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun τ => greenCorrectorPart aBar φ τ x y) (greenSourceExplicit aBar φ t x y) t := by
  unfold greenCorrectorPart greenSourceExplicit
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := (hasDerivAt_heatKernelConvolution_of_hasHeatAverage (hφ k) ht).const_sub
    (φ (unitVector k) x)
  have h2 := hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time hsymm ht (x - y) k
  convert h1.mul h2 using 1
  simp only [homogenizedSlopeTimeDeriv]

/-- `f = greenSourceExplicit` for `t > 0`. -/
theorem greenExpansionSource_eq {aBar : Mat d} (hsymm : aBar.transpose = aBar)
    {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y) {t : ℝ}
    (ht : 0 < t) (x : Vec d) :
    greenExpansionSource aBar φ t x y = greenSourceExplicit aBar φ t x y :=
  (hasDerivAt_greenCorrectorPart hsymm hφ ht x).deriv

/-- `∑_{ij} ā_ij ∂_i∂_jP̄(t, w)`, which is `∂ₜP̄(t, w)` (8.46). -/
def greenHeatSource (aBar : Mat d) (t : ℝ) (w : Vec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, aBar i j *
    coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel aBar t)) w

/-- `∂ₜH = ∂ₜP̄ + f` at `t > 0`, with `∂ₜP̄ = ∑_{ij} ā_ij ∂_i∂_jP̄` (8.46). -/
theorem hasDerivAt_greenTwoScaleExpansion {aBar : Mat d} (hsymm : aBar.transpose = aBar)
    (hdet : IsUnit aBar.det) {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y) {t : ℝ}
    (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun τ => greenTwoScaleExpansion aBar φ τ x y)
      (greenHeatSource aBar t (x - y) + greenSourceExplicit aBar φ t x y) t :=
  (hasDerivAt_homogenizedHeatKernel_heat hsymm hdet ht (x - y)).add
    (hasDerivAt_greenCorrectorPart hsymm hφ ht x)

/-! ## Space-time continuity and integrability -/

/-- The open half space `{t > 0}` of space-time. -/
def posTime (d : ℕ) : Set (Vec d × ℝ) := {z | 0 < z.2}

theorem isOpen_posTime : IsOpen (posTime d) :=
  isOpen_lt continuous_const continuous_snd

/-- `P̄(t, x - y)` is jointly continuous for `t > 0`. -/
theorem continuousOn_homogenizedHeatKernel_joint (A : Mat d) (y : Vec d) :
    ContinuousOn (fun z : Vec d × ℝ => homogenizedHeatKernel A z.2 (z.1 - y)) (posTime d) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hz' : (0 : ℝ) < z.2 := hz
  unfold homogenizedHeatKernel
  have h1 : ContinuousAt (fun z : Vec d × ℝ => (4 * Real.pi * z.2) ^ (-(d : ℝ) / 2)) z :=
    (Real.continuousAt_rpow_const (4 * Real.pi * z.2) _ (Or.inl (by positivity))).comp
      (f := fun z : Vec d × ℝ => 4 * Real.pi * z.2) (by fun_prop)
  have h2 : Continuous (fun z : Vec d × ℝ => dot (z.1 - y) (A⁻¹.mulVec (z.1 - y))) := by
    simp only [dot, Matrix.mulVec, dotProduct]
    fun_prop
  have h3 : ContinuousAt (fun z : Vec d × ℝ =>
      -(dot (z.1 - y) (A⁻¹.mulVec (z.1 - y))) / (4 * z.2)) z :=
    h2.neg.continuousAt.div (by fun_prop) (by positivity)
  exact (h1.mul continuousAt_const).mul h3.rexp

theorem continuous_inv_mulVec_sub_apply (A : Mat d) (y : Vec d) (i : Fin d) :
    Continuous fun z : Vec d × ℝ => (A⁻¹.mulVec (z.1 - y)) i :=
  (continuous_inv_mulVec_apply A i).comp (continuous_fst.sub continuous_const)

/-- `∂_kP̄(t, x - y)` is jointly continuous for `t > 0`. -/
theorem continuousOn_greenSlope_joint {A : Mat d} (hsymm : A.transpose = A) (y : Vec d)
    (k : Fin d) :
    ContinuousOn (fun z : Vec d × ℝ => greenSlope A z.2 y k z.1) (posTime d) := by
  have he : (fun z : Vec d × ℝ => greenSlope A z.2 y k z.1) = fun z =>
      homogenizedHeatKernel A z.2 (z.1 - y) * (-((A⁻¹.mulVec (z.1 - y)) k) / (2 * z.2)) :=
    funext fun z => coordinateDerivative_homogenizedHeatKernel hsymm _ _ k
  rw [he]
  refine (continuousOn_homogenizedHeatKernel_joint A y).mul ?_
  refine ((continuous_inv_mulVec_sub_apply A y k).neg.continuousOn).div (by fun_prop) ?_
  intro z hz
  have : (0 : ℝ) < z.2 := hz
  positivity

/-- `∂_i∂_kP̄(t, x - y)` is jointly continuous for `t > 0`. -/
theorem continuousOn_greenSlope_deriv_joint {A : Mat d} (hsymm : A.transpose = A) (y : Vec d)
    (i k : Fin d) :
    ContinuousOn (fun z : Vec d × ℝ =>
      coordinateDerivative i (coordinateDerivative k (homogenizedHeatKernel A z.2)) (z.1 - y))
      (posTime d) := by
  have he : (fun z : Vec d × ℝ =>
      coordinateDerivative i (coordinateDerivative k (homogenizedHeatKernel A z.2)) (z.1 - y)) =
      fun z => homogenizedHeatKernel A z.2 (z.1 - y) *
        ((A⁻¹.mulVec (z.1 - y)) i * (A⁻¹.mulVec (z.1 - y)) k / (4 * z.2 ^ 2) -
          A⁻¹ i k / (2 * z.2)) :=
    funext fun z => coordinateDerivative_two_homogenizedHeatKernel hsymm _ _ i k
  rw [he]
  refine (continuousOn_homogenizedHeatKernel_joint A y).mul ?_
  have hc1 := continuous_inv_mulVec_sub_apply A y i
  have hc2 := continuous_inv_mulVec_sub_apply A y k
  refine ContinuousOn.sub ((hc1.mul hc2).continuousOn.div (by fun_prop) ?_)
    (continuousOn_const.div (by fun_prop) ?_) <;>
  · intro z hz
    have : (0 : ℝ) < z.2 := hz
    positivity

/-- `∂ₜ∂_kP̄(t, x - y)` is jointly continuous for `t > 0`. -/
theorem continuousOn_homogenizedSlopeTimeDeriv_joint (A : Mat d) (y : Vec d) (k : Fin d) :
    ContinuousOn (fun z : Vec d × ℝ => homogenizedSlopeTimeDeriv A z.2 (z.1 - y) k)
      (posTime d) := by
  have hP := continuousOn_homogenizedHeatKernel_joint A y
  have hc := (continuous_inv_mulVec_sub_apply A y k).continuousOn (s := posTime d)
  have hq : ContinuousOn (fun z : Vec d × ℝ => dot (z.1 - y) (A⁻¹.mulVec (z.1 - y)))
      (posTime d) := by
    refine Continuous.continuousOn ?_
    simp only [dot, Matrix.mulVec, dotProduct]
    fun_prop
  have hne : ∀ z ∈ posTime d, (2 : ℝ) * z.2 ≠ 0 := fun z hz => by
    have : (0 : ℝ) < z.2 := hz
    positivity
  have hne2 : ∀ z ∈ posTime d, (4 : ℝ) * z.2 ^ 2 ≠ 0 := fun z hz => by
    have : (0 : ℝ) < z.2 := hz
    positivity
  have hne3 : ∀ z ∈ posTime d, (2 : ℝ) * z.2 ^ 2 ≠ 0 := fun z hz => by
    have : (0 : ℝ) < z.2 := hz
    positivity
  unfold homogenizedSlopeTimeDeriv
  refine ContinuousOn.add (ContinuousOn.mul (hP.mul ?_) (hc.neg.div (by fun_prop) hne))
    (hP.mul (hc.div (by fun_prop) hne3))
  exact (continuousOn_const.div (by fun_prop) hne).add (hq.div (by fun_prop) hne2)

/-- A function continuous on an open set times a continuous function supported in it is
continuous. -/
theorem continuous_mul_of_continuousOn_l824 {E : Type*} [TopologicalSpace E]
    {O : Set E} (hO : IsOpen O) {g h : E → ℝ} (hg : ContinuousOn g O)
    (hh : Continuous h) (hs : tsupport h ⊆ O) : Continuous (fun z => g z * h z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ O
  · exact (hg.continuousAt (hO.mem_nhds hz)).mul hh.continuousAt
  · have hz' : z ∉ tsupport h := fun h' => hz (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hz'
    have hev : (fun y => g y * h y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := hz'.mono fun y hy => by
      simp only [Pi.zero_apply] at hy
      simp [hy]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm

/-- `f(x) c(x, t)` is integrable for `f ∈ L¹_loc(ℝ^d)` and `c` continuous with compact
support. -/
theorem integrable_fst_mul_continuous_l824 {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f univ volume) {c : Vec d × ℝ → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Integrable (fun z => f z.1 * c z) volume := by
  rw [locallyIntegrableOn_univ] at hf
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  set K := tsupport c
  have hK : IsCompact K := hcs
  set K₁ := Prod.fst '' K
  set K₂ := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  have hi₁ : Integrable (K₁.indicator fun x => |f x|) volume :=
    (show IntegrableOn (fun x => |f x|) K₁ volume from
      (hf.integrableOn_isCompact hK₁).abs).integrable_indicator hK₁.measurableSet
  have hi₂ : Integrable (K₂.indicator fun _ => (1 : ℝ)) volume :=
    (integrableOn_const (hK₂.measure_lt_top.ne)).integrable_indicator hK₂.measurableSet
  have hprod : Integrable (fun z : Vec d × ℝ =>
      M * (K₁.indicator (fun x => |f x|) z.1 * K₂.indicator (fun _ => (1 : ℝ)) z.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (hi₁.mul_prod hi₂).const_mul M
  refine hprod.mono' ((hf.aestronglyMeasurable.comp_fst).mul hc.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hz : z ∈ K
  · have h1 : z.1 ∈ K₁ := ⟨z, hz, rfl⟩
    have h2 : z.2 ∈ K₂ := ⟨z, hz, rfl⟩
    rw [indicator_of_mem h1, indicator_of_mem h2, mul_one, mul_comm M]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM z) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero]
    have : 0 ≤ K₁.indicator (fun x => |f x|) z.1 := indicator_nonneg (fun _ _ => abs_nonneg _) _
    have : 0 ≤ K₂.indicator (fun _ => (1 : ℝ)) z.2 := indicator_nonneg (fun _ _ => zero_le_one) _
    have : 0 ≤ M := (norm_nonneg _).trans (hM z)
    positivity

/-- The building block of the integrability: `f(x) g(x, t) h(x, t)` for `f ∈ L¹_loc`, `g`
continuous on `{t > 0}` and `h` continuous with compact support in `{t > 0}`. -/
theorem integrable_fst_mul_posTime {f : Vec d → ℝ} (hf : LocallyIntegrableOn f univ volume)
    {g h : Vec d × ℝ → ℝ} (hg : ContinuousOn g (posTime d)) (hh : Continuous h)
    (hhs : HasCompactSupport h) (hsub : tsupport h ⊆ posTime d) :
    Integrable (fun z => f z.1 * (g z * h z)) volume :=
  integrable_fst_mul_continuous_l824 hf
    (continuous_mul_of_continuousOn_l824 isOpen_posTime hg hh hsub) (hhs.mul_left)

theorem locallyIntegrableOn_one_l824 : LocallyIntegrableOn (fun _ : Vec d => (1 : ℝ)) univ volume :=
  (locallyIntegrable_const 1).locallyIntegrableOn _

/-! ## The test function -/

section TestFunction

variable (ψ : PDE.ParTestFunction (univ : Set (Vec d)) (Ioi (1 : ℝ)))

theorem tsupport_parTest_subset_posTime : tsupport ψ.toFun ⊆ posTime d := fun z hz => by
  have h := (ψ.tsupport_subset hz).2
  show (0 : ℝ) < z.2
  have : (1 : ℝ) < z.2 := h
  linarith

theorem continuous_parTimeDeriv_l824 : Continuous (PDE.parTimeDeriv ψ.toFun) :=
  (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_parSpaceGrad_l824 (i : Fin d) :
    Continuous fun z => PDE.parSpaceGrad ψ.toFun z i :=
  (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem tsupport_parTimeDeriv_l824 : tsupport (PDE.parTimeDeriv ψ.toFun) ⊆ posTime d :=
  (tsupport_fderiv_apply_subset ℝ ((0 : Vec d), (1 : ℝ))).trans
    (tsupport_parTest_subset_posTime ψ)

theorem tsupport_parSpaceGrad_l824 (i : Fin d) :
    tsupport (fun z => PDE.parSpaceGrad ψ.toFun z i) ⊆ posTime d :=
  (tsupport_fderiv_apply_subset ℝ ((PDE.basisVec i : Vec d), (0 : ℝ))).trans
    (tsupport_parTest_subset_posTime ψ)

theorem hasCompactSupport_parTimeDeriv_l824 : HasCompactSupport (PDE.parTimeDeriv ψ.toFun) :=
  ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) ((0 : Vec d), (1 : ℝ))

theorem hasCompactSupport_parSpaceGrad_l824 (i : Fin d) :
    HasCompactSupport fun z => PDE.parSpaceGrad ψ.toFun z i :=
  ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) ((PDE.basisVec i : Vec d), (0 : ℝ))

end TestFunction

/-- `f(x) g(x, t) h(x, t)` as above, with `f = 1`. -/
theorem integrable_posTime {g h : Vec d × ℝ → ℝ} (hg : ContinuousOn g (posTime d))
    (hh : Continuous h) (hhs : HasCompactSupport h) (hsub : tsupport h ⊆ posTime d) :
    Integrable (fun z => g z * h z) volume := by
  simpa using integrable_fst_mul_posTime locallyIntegrableOn_one_l824 hg hh hhs hsub

/-- A function of `t` continuous on `(0, ∞)` is continuous on `{t > 0}`. -/
theorem continuousOn_posTime_of_snd {c : ℝ → ℝ} (hc : ∀ t : ℝ, 0 < t → ContinuousAt c t) :
    ContinuousOn (fun z : Vec d × ℝ => c z.2) (posTime d) := fun z hz =>
  ((hc z.2 hz).comp continuous_snd.continuousAt).continuousWithinAt

/-- **Integrability of `H ∂ₜψ`.** -/
theorem integrable_greenTwoScaleExpansion_mul {aBar : Mat d} (hsymm : aBar.transpose = aBar)
    {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y)
    (hφl : ∀ k : Fin d, LocallyIntegrableOn (φ (unitVector k)) univ volume)
    {h : Vec d × ℝ → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h)
    (hsub : tsupport h ⊆ posTime d) :
    Integrable (fun z : Vec d × ℝ => greenTwoScaleExpansion aBar φ z.2 z.1 y * h z) volume := by
  have he : (fun z : Vec d × ℝ => greenTwoScaleExpansion aBar φ z.2 z.1 y * h z) = fun z =>
      homogenizedHeatKernel aBar z.2 (z.1 - y) * h z + ∑ k : Fin d,
        (φ (unitVector k) z.1 * (greenSlope aBar z.2 y k z.1 * h z) -
          (heatKernelConvolution z.2 (φ (unitVector k)) y * greenSlope aBar z.2 y k z.1) *
            h z) := by
    funext z
    simp only [greenTwoScaleExpansion, greenSlope, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  refine (integrable_posTime (continuousOn_homogenizedHeatKernel_joint aBar y) hh hhs hsub).add
    (integrable_finsetSum _ fun k _ => ?_)
  refine (integrable_fst_mul_posTime (hφl k) (continuousOn_greenSlope_joint hsymm y k) hh hhs
    hsub).sub (integrable_posTime ?_ hh hhs hsub)
  exact (continuousOn_posTime_of_snd fun t ht =>
    continuousAt_heatKernelConvolution_of_hasHeatAverage (hφ k) ht).mul
      (continuousOn_greenSlope_joint hsymm y k)

/-- **Integrability of `f ψ`**, with `f` written out (`greenSourceExplicit`). -/
theorem integrable_greenSourceExplicit_mul {aBar : Mat d} (hsymm : aBar.transpose = aBar)
    {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y)
    (hφl : ∀ k : Fin d, LocallyIntegrableOn (φ (unitVector k)) univ volume)
    {h : Vec d × ℝ → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h)
    (hsub : tsupport h ⊆ posTime d) :
    Integrable (fun z : Vec d × ℝ => greenSourceExplicit aBar φ z.2 z.1 y * h z) volume := by
  have he : (fun z : Vec d × ℝ => greenSourceExplicit aBar φ z.2 z.1 y * h z) = fun z =>
      ∑ k : Fin d, (-(heatAverageTimeDeriv (φ (unitVector k)) z.2 y *
          greenSlope aBar z.2 y k z.1) * h z +
        (φ (unitVector k) z.1 * (homogenizedSlopeTimeDeriv aBar z.2 (z.1 - y) k * h z) -
          (heatKernelConvolution z.2 (φ (unitVector k)) y *
            homogenizedSlopeTimeDeriv aBar z.2 (z.1 - y) k) * h z)) := by
    funext z
    simp only [greenSourceExplicit, greenSlope, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  refine integrable_finsetSum _ fun k _ => ?_
  have hc := continuousOn_posTime_of_snd (d := d) fun t ht =>
    continuousAt_heatKernelConvolution_of_hasHeatAverage (hφ k) ht
  have hc' := continuousOn_posTime_of_snd (d := d) fun t ht =>
    continuousAt_heatAverageTimeDeriv (hφ k) ht
  have hT := continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k
  refine (integrable_posTime ((hc'.mul (continuousOn_greenSlope_joint hsymm y k)).neg) hh hhs
    hsub).add ((integrable_fst_mul_posTime (hφl k) hT hh hhs hsub).sub
      (integrable_posTime (hc.mul hT) hh hhs hsub))

/-- **Integrability of a component of `greenFieldSum` against `h`.** -/
theorem integrable_greenFieldSum_mul {a : CoefficientField d Λ} {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar) (y : Vec d) (i : Fin d)
    {h : Vec d × ℝ → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h)
    (hsub : tsupport h ⊆ posTime d) :
    Integrable (fun z : Vec d × ℝ => greenFieldSum a aBar cd.Dφ cd.S z.2 y z.1 i * h z)
      volume := by
  have hX : ∀ k : Fin d, LocallyIntegrableOn (fun x => greenCorrectorFlux a cd.Dφ k x i) univ
      volume := fun k => (cd.corrector_divergence _ (euclideanNorm_unitVector_l824 k)).1 i
  have hS : ∀ k j : Fin d, LocallyIntegrableOn (fun x => cd.S (unitVector k) x i j) univ
      volume := fun k j => (cd.flux_divergence _ (euclideanNorm_unitVector_l824 k) i).1 j
  have he : (fun z : Vec d × ℝ => greenFieldSum a aBar cd.Dφ cd.S z.2 y z.1 i * h z) =
      fun z => ∑ k : Fin d, (greenCorrectorFlux a cd.Dφ k z.1 i *
          (greenSlope aBar z.2 y k z.1 * h z) +
        ∑ j : Fin d, (cd.S (unitVector k) z.1 i j *
          (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar z.2))
            (z.1 - y) * h z) -
          ((⨍ w in ball y (Real.sqrt z.2), cd.S (unitVector k) w i j) *
            coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar z.2))
              (z.1 - y)) * h z)) := by
    funext z
    simp only [greenFieldSum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      coordinateDerivative_greenSlope, greenFluxShift, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [add_mul, Finset.sum_mul]
    rw [← add_assoc]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine integrable_finsetSum _ fun k _ => ?_
  refine (integrable_fst_mul_posTime (hX k) (continuousOn_greenSlope_joint hsymm y k) hh hhs
    hsub).add (integrable_finsetSum _ fun j _ => ?_)
  have hQ := continuousOn_greenSlope_deriv_joint hsymm y j k
  have hm := continuousOn_posTime_of_snd (d := d) fun t ht =>
    continuousAt_ballMean_sqrt ((locallyIntegrableOn_univ).1 (hS k j)) y ht
  exact (integrable_fst_mul_posTime (hS k j) hQ hh hhs hsub).sub
    (integrable_posTime (hm.mul hQ) hh hhs hsub)

/-! ## The slices of the test function -/

/-- The coordinate derivative of a slice is the spatial derivative. -/
private theorem coordinateDerivative_slice_l824 {Ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x, t)) (i : Fin d) :
    coordinateDerivative i (fun y => Ψ (y, t)) x = PDE.parSpaceGrad Ψ (x, t) i := by
  have hc : HasFDerivAt (fun y : Vec d => Ψ (y, t))
      ((fderiv ℝ Ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
    hΨ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  simp only [coordinateDerivative, PDE.parSpaceGrad, hc.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  rfl

/-- The time derivative of a slice. -/
private theorem hasDerivAt_slice_time_l824 {Ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x, t)) :
    HasDerivAt (fun s => Ψ (x, s)) (PDE.parTimeDeriv Ψ (x, t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Vec d), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hΨ.hasFDerivAt.comp_hasDerivAt t h1

/-! ## The identity (8.83) -/

/-- `∑_{ij} ā_ij ∂_i∂_jP̄(t, x - y)` is continuous on `{t > 0}`. -/
theorem continuousOn_greenHeatSource_joint {A : Mat d} (hsymm : A.transpose = A) (y : Vec d) :
    ContinuousOn (fun z : Vec d × ℝ => greenHeatSource A z.2 (z.1 - y)) (posTime d) := by
  unfold greenHeatSource
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (continuousOn_greenSlope_deriv_joint hsymm y i j)

/-- **The spatial part at a fixed time**: `∫ G(t, ·) · ∇ψ(·, t) = -∫ (∑ ā_ij ∂_i∂_jP̄) ψ(·, t)`,
by the weak divergence of `G = greenFieldSum` (Lemma 6.7 with `ε = 1`). -/
theorem integral_greenFieldSum_dot_slice {a : CoefficientField d Λ} {aBar : Mat d}
    (cd : CorrectorData a aBar) (y : Vec d)
    (ψ : PDE.ParTestFunction (univ : Set (Vec d)) (Ioi (1 : ℝ))) (t : ℝ) :
    ∫ x, dot (greenFieldSum a aBar cd.Dφ cd.S t y x) (PDE.parSpaceGrad ψ.toFun (x, t)) =
      -∫ x, greenHeatSource aBar t (x - y) * ψ.toFun (x, t) := by
  have hsl : ContDiff ℝ 1 (fun x => ψ.toFun (x, t)) :=
    ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hslc : HasCompactSupport (fun x => ψ.toFun (x, t)) := by
    refine HasCompactSupport.intro (ψ.hasCompactSupport.isCompact.image continuous_fst)
      fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, t), h, rfl⟩
  have h := (hasWeakDivergence_greenFieldSum cd t y).integral_of_contDiff_one isOpen_univ hsl
    hslc (subset_univ _)
  simp only [Measure.restrict_univ] at h
  have e1 : (fun x => dot (greenFieldSum a aBar cd.Dφ cd.S t y x)
      (PDE.parSpaceGrad ψ.toFun (x, t))) = fun x => dot (greenFieldSum a aBar cd.Dφ cd.S t y x)
      (gradient (fun x => ψ.toFun (x, t)) x) := by
    funext x
    congr 1
    funext i
    exact (coordinateDerivative_slice_l824 (ψ.contDiff.differentiable one_ne_zero _) i).symm
  have e2 : (fun x => greenHeatSource aBar t (x - y) * ψ.toFun (x, t)) = fun x =>
      (∑ k : Fin d, dot (aBar.mulVec (unitVector k)) (gradient (greenSlope aBar t y k) x)) *
        ψ.toFun (x, t) := by
    funext x
    congr 1
    simp only [greenHeatSource, dot, gradient, mulVec_unitVector_l824,
      coordinateDerivative_greenSlope]
    rw [Finset.sum_comm]
  rw [e1, e2, h]

/-- **The identity (8.83)**: for every `C¹` test function `ψ` compactly supported in
`ℝ^d × (1, ∞)`, the integrand of the weak form of `(∂ₜ - ∇·a∇)H = f + ∇·F` is integrable and has
integral zero. -/
theorem lemma824_weak_identity {a : CoefficientField d Λ} {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (hdet : IsUnit aBar.det) (cd : CorrectorData a aBar)
    (y : Vec d) (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    (ψ : PDE.ParTestFunction (univ : Set (Vec d)) (Ioi (1 : ℝ))) :
    Integrable (fun z : Vec d × ℝ => -(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
        PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
        greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad ψ.toFun z) -
      greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z) ∧
    ∫ z : Vec d × ℝ, (-(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
        PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
        greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad ψ.toFun z) -
      greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z) = 0 := by
  have hφ' : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (cd.φ (unitVector k)) s y :=
    fun k s hs => hφ s hs k
  have hφl : ∀ k : Fin d, LocallyIntegrableOn (cd.φ (unitVector k)) univ volume := fun k =>
    (cd.corrector_h1 _ (euclideanNorm_unitVector_l824 k)).locallyIntegrableOn
  have hsub := tsupport_parTest_subset_posTime ψ
  have hψc : Continuous ψ.toFun := ψ.contDiff.continuous
  -- the pieces
  set A1 : Vec d × ℝ → ℝ := fun z =>
    greenTwoScaleExpansion aBar cd.φ z.2 z.1 y * PDE.parTimeDeriv ψ.toFun z with hA1def
  set A2 : Vec d × ℝ → ℝ := fun z => greenSourceExplicit aBar cd.φ z.2 z.1 y * ψ.toFun z
    with hA2def
  set Q : Vec d × ℝ → ℝ := fun z => greenHeatSource aBar z.2 (z.1 - y) * ψ.toFun z with hQdef
  set B : Vec d × ℝ → ℝ := fun z =>
    dot (greenFieldSum a aBar cd.Dφ cd.S z.2 y z.1) (PDE.parSpaceGrad ψ.toFun z) with hBdef
  have hA1 : Integrable A1 volume :=
    integrable_greenTwoScaleExpansion_mul hsymm hφ' hφl (continuous_parTimeDeriv_l824 ψ)
      (hasCompactSupport_parTimeDeriv_l824 ψ) (tsupport_parTimeDeriv_l824 ψ)
  have hA2 : Integrable A2 volume :=
    integrable_greenSourceExplicit_mul hsymm hφ' hφl hψc ψ.hasCompactSupport hsub
  have hQ : Integrable Q volume :=
    integrable_posTime (continuousOn_greenHeatSource_joint hsymm y) hψc ψ.hasCompactSupport hsub
  have hB : Integrable B volume := by
    simp only [hBdef, dot]
    exact integrable_finsetSum _ fun i _ => integrable_greenFieldSum_mul hsymm cd y i
      (continuous_parSpaceGrad_l824 ψ i) (hasCompactSupport_parSpaceGrad_l824 ψ i)
      (tsupport_parSpaceGrad_l824 ψ i)
  have hHψ : Integrable (fun z : Vec d × ℝ =>
      greenTwoScaleExpansion aBar cd.φ z.2 z.1 y * ψ.toFun z) volume :=
    integrable_greenTwoScaleExpansion_mul hsymm hφ' hφl hψc ψ.hasCompactSupport hsub
  -- the integrand
  have hI : (fun z : Vec d × ℝ => -(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
        PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
        greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad ψ.toFun z) -
      greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z) = fun z => B z - (A1 z + A2 z) := by
    funext z
    have hf : greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z = A2 z := by
      by_cases hz : ψ.toFun z = 0
      · simp [hA2def, hz]
      · have h0 : 0 < z.2 := hsub (subset_tsupport _ hz)
        simp only [hA2def, greenExpansionSource_eq hsymm hφ' h0 z.1]
    rw [hf, greenFieldSum_eq]
    ring
  rw [hI]
  refine ⟨hB.sub (hA1.add hA2), ?_⟩
  have hA12 : Integrable (fun z => A1 z + A2 z) volume := hA1.add hA2
  rw [integral_sub hB hA12]
  -- the spatial part
  have hBQ : ∫ z, B z = -∫ z, Q z := by
    have hi := hB
    have hq := hQ
    rw [Measure.volume_eq_prod] at hi hq ⊢
    rw [integral_prod_symm _ hi, integral_prod_symm _ hq, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t =>
      integral_greenFieldSum_dot_slice cd y ψ t)
  -- the time part
  have hderiv : ∀ x : Vec d, ∀ t : ℝ, HasDerivAt
      (fun s => greenTwoScaleExpansion aBar cd.φ s x y * ψ.toFun (x, s))
      (A1 (x, t) + A2 (x, t) + Q (x, t)) t := by
    intro x t
    by_cases hz : (x, t) ∈ tsupport ψ.toFun
    · have h0 : 0 < t := hsub hz
      have h1 := hasDerivAt_greenTwoScaleExpansion hsymm hdet hφ' h0 x
      have h2 := hasDerivAt_slice_time_l824 (x := x) (t := t)
        (ψ.contDiff.differentiable one_ne_zero (x, t))
      convert h1.mul h2 using 1
      simp only [hA1def, hA2def, hQdef]
      ring
    · have hev := (notMem_tsupport_iff_eventuallyEq.1 hz)
      have hev' : (fun s => greenTwoScaleExpansion aBar cd.φ s x y * ψ.toFun (x, s)) =ᶠ[𝓝 t]
          fun _ => 0 := by
        have hc : Tendsto (fun s : ℝ => (x, s)) (𝓝 t) (𝓝 (x, t)) :=
          (continuous_const.prodMk continuous_id).tendsto t
        exact (hc.eventually hev).mono fun s hs => by simp only [Pi.zero_apply] at hs; simp [hs]
      have hψ0 : ψ.toFun (x, t) = 0 := image_eq_zero_of_notMem_tsupport hz
      have hψt : PDE.parTimeDeriv ψ.toFun (x, t) = 0 := by
        simp [PDE.parTimeDeriv, fderiv_of_notMem_tsupport ℝ hz]
      have hval : A1 (x, t) + A2 (x, t) + Q (x, t) = 0 := by
        simp only [hA1def, hA2def, hQdef, hψ0, hψt, mul_zero, add_zero]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev'
  have hAQ : ∫ z, (A1 z + A2 z + Q z) = 0 := by
    have hi : Integrable (fun z => A1 z + A2 z + Q z) volume := hA12.add hQ
    have hh := hHψ
    rw [Measure.volume_eq_prod] at hi hh ⊢
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi.prod_right_ae, hh.prod_right_ae] with x hx1 hx2
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hderiv x) hx1 hx2
  rw [integral_add hA12 hQ] at hAQ
  rw [hBQ]
  linarith

end QSH
