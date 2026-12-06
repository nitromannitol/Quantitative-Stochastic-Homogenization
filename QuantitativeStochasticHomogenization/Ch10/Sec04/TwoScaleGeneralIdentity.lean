import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleBound
import QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients

/-!
# The two-scale identity and bound for a general (nonsymmetric) field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, Step 1 of the proof of Theorem 1.17, which makes no use of the symmetry of the
coefficient field; Section 10.4 needs it for `a : GeneralCoefficientField d Λ`
(`|ξ|² ≤ ξ·a(x)ξ`, `|a(x)ξ| ≤ Λ|ξ|`).

* `rescaledGeneralCoefficientField a ε`: the field `x ↦ a(x/ε)` as a `GeneralCoefficientField`.
* `memLp_generalCoefficient_mulVec_apply`: the flux `a h` of an `L²` field `h` is in `L²`, directly
  from `|a(x)ξ| ≤ Λ|ξ|`.
* `integral_twoScaleGrad_general_eq`: the equation of the two-scale expansion
  (`integral_twoScaleGrad_eq`) for `b : GeneralCoefficientField d Λ`.
* `abs_integral_twoScaleGrad_general_le`: the bound (1.64) (`abs_integral_twoScaleGrad_le`) for
  `b : GeneralCoefficientField d Λ`.

The correctors enter only through their `L²` memberships and the divergence-free fluxes
`b(e_j + DΦ_j)`, as in the two originals. The definition `twoScaleGrad`, the vector identity
`mulVec_twoScaleGrad_eq` and the lemmas on `l2` and the multiplier estimate do not mention the
field type and are reused.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The rescaled field `x ↦ a(x/ε)` of a general coefficient field. -/
def rescaledGeneralCoefficientField (a : GeneralCoefficientField d Λ) {ε : ℝ} (hε : ε ≠ 0) :
    GeneralCoefficientField d Λ where
  field := fun x => a (ε⁻¹ • x)
  aestronglyMeasurable := fun i j => by
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_ne_zero hε)
    exact (a.aestronglyMeasurable i j).comp_quasiMeasurePreserving hq
  elliptic := fun x => a.elliptic _

theorem rescaledGeneralCoefficientField_apply (a : GeneralCoefficientField d Λ) {ε : ℝ}
    (hε : ε ≠ 0) (x : Vec d) : rescaledGeneralCoefficientField a hε x = a (ε⁻¹ • x) := rfl

/-- **The flux of an `L²` field is in `L²`**, for a general coefficient field. -/
theorem memLp_generalCoefficient_mulVec_apply (a : GeneralCoefficientField d Λ)
    {U : Set (Vec d)} {h : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U)) (i : Fin d) :
    MemLp (fun x => (a x).mulVec (h x) i) 2 (volume.restrict U) := by
  have hmeas : AEStronglyMeasurable (fun x => (a x).mulVec (h x) i) (volume.restrict U) := by
    have e : (fun x => (a x).mulVec (h x) i) = fun x => ∑ j, a x i j * h x j := by
      funext x
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      ((a.aestronglyMeasurable i j).restrict).mul (hh.eval j).aestronglyMeasurable
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖h x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hh.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖h x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((a x).mulVec (h x)) i
  have e2 : euclideanNorm ((a x).mulVec (h x)) ≤ |Λ| * euclideanNorm (h x) :=
    ((a.elliptic x (h x)).2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (Real.sqrt_nonneg _))
  have e3 := euclideanNorm_le_sum_abs_apply (h x)
  simp only [Real.norm_eq_abs]
  calc |(a x).mulVec (h x) i| ≤ euclideanNorm ((a x).mulVec (h x)) := e1
    _ ≤ |Λ| * euclideanNorm (h x) := e2
    _ ≤ |Λ| * ∑ j, |h x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

namespace TwoScale

variable {U : Set (Vec d)} {b : GeneralCoefficientField d Λ} {A : Mat d} {η : Vec d → ℝ}
  {g : Vec d → Vec d} {G Φ : Fin d → Vec d → ℝ} {DΦ : Fin d → Vec d → Vec d}

/-! ## The identity -/

/-- **The equation of the two-scale expansion** (Step 1 of the proof of Theorem 1.17) for a general
coefficient field. -/
theorem integral_twoScaleGrad_general_eq (hUt : volume U ≠ ⊤)
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hu : HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0))
    (hη : Continuous η)
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) (hGc : ∀ j, HasCompactSupport (G j))
    (hGη : ∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x)
    (hΦ : ∀ j, MemLp (Φ j) 2 (volume.restrict U))
    (hDΦ : ∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U))
    (hflux : ∀ j, HasWeakDivergence U (fun x => (b x).mulVec (unitVector j + DΦ j x))
      (fun _ => 0))
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    ∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x) =
      (∫ x in U, dot ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) (gradient ψ x)) -
        ∑ j, (∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
          (ψ x • gradient (G j) x)) +
        ∑ j, ∫ x in U, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hGd : ∀ j, Differentiable ℝ (G j) := fun j => (hG j).differentiable (by simp)
  -- the tests `G_j ψ` and their gradients
  have hGψ : ∀ j, IsSpatialTest U (fun x => G j x * ψ x) := fun j =>
    ⟨(hG j).mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right).trans hψ.2.2⟩
  have hgradGψ : ∀ j x, gradient (fun y => G j y * ψ y) x =
      ψ x • gradient (G j) x + G j x • gradient ψ x := fun j x =>
    gradient_mul_of_differentiable (hGd j) hψd x
  -- `L²` memberships
  have hψg : ∀ i, MemLp (fun x => gradient ψ x i) 2 (volume.restrict U) := fun i =>
    memLp_two_of_continuous_hasCompactSupport (continuous_gradient_apply hψ.1 i)
      (hasCompactSupport_gradient_apply hψ.2.1 i)
  have hGψg : ∀ j i, MemLp (fun x => gradient (fun y => G j y * ψ y) x i) 2
      (volume.restrict U) := fun j i =>
    memLp_two_of_continuous_hasCompactSupport (continuous_gradient_apply (hGψ j).1 i)
      (hasCompactSupport_gradient_apply (hGψ j).2.1 i)
  have hψGg : ∀ j i, MemLp (fun x => (ψ x • gradient (G j) x) i) 2 (volume.restrict U) :=
    fun j i => memLp_two_of_continuous_hasCompactSupport
      (hψ.1.continuous.mul (continuous_gradient_apply (hG j) i))
      ((hasCompactSupport_gradient_apply (hGc j) i).mul_left)
  have hηψg : ∀ i, MemLp (fun x => ((1 - η x) • gradient ψ x) i) 2 (volume.restrict U) :=
    fun i => memLp_two_of_continuous_hasCompactSupport
      ((continuous_const.sub hη).mul (continuous_gradient_apply hψ.1 i))
      ((hasCompactSupport_gradient_apply hψ.2.1 i).mul_left)
  have hbM : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      ∀ i, MemLp (fun x => (b x).mulVec (Q x) i) 2 (volume.restrict U) := fun hQ i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hQ) i
  have hDe : ∀ j i, MemLp (fun x => (unitVector j + DΦ j x) i) 2 (volume.restrict U) :=
    fun j i => (memLp_const (unitVector (d := d) j i)).add (hDΦ j i)
  have hΦG : ∀ j i, MemLp (fun x => (Φ j x • gradient (G j) x) i) 2 (volume.restrict U) :=
    fun j i => by
      have h := memLp_continuous_mul (continuous_gradient_apply (hG j) i)
        (hasCompactSupport_gradient_apply (hGc j) i) (hΦ j)
      refine h.ae_eq (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hF : ∀ j i, MemLp (fun x => ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) i) 2 (volume.restrict U) := fun j i =>
    (hbM (hDe j) i).sub (memLp_const _)
  have hgA : ∀ i, MemLp (fun x => ((b x).mulVec (g x) - A.mulVec (g x)) i) 2
      (volume.restrict U) := fun i => (hbM hg i).sub (memLp_const_mulVec A hg i)
  -- the pointwise identity
  have hpt : ∀ᵐ x ∂(volume.restrict U),
      dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x) =
        dot ((b x).mulVec (g x) - A.mulVec (g x)) ((1 - η x) • gradient ψ x) +
          dot (A.mulVec (g x)) (gradient ψ x) +
          ∑ j, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x) +
          ∑ j, (dot ((b x).mulVec (unitVector j + DΦ j x))
              (gradient (fun y => G j y * ψ y) x) -
            dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
            dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
              (ψ x • gradient (G j) x)) := by
    filter_upwards [hGη] with x hx
    have key := mulVec_twoScaleGrad_eq (b x) A (g x) (η x) (fun j => G j x) (fun j => Φ j x)
      (fun j => DΦ j x) (fun j => gradient (G j) x) hx
    have hj : ∀ j, dot ((b x).mulVec (unitVector j + DΦ j x))
          (gradient (fun y => G j y * ψ y) x) -
        dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
        dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
          (ψ x • gradient (G j) x) =
        dot (G j x • ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)))
          (gradient ψ x) := by
      intro j
      rw [hgradGψ]
      simp only [dot_add_right', dot_smul_right', dot_smul_left', dot_sub_left']
      ring
    simp only [hj]
    rw [twoScaleGrad, key]
    simp only [dot_add_left', dot_sum_left', dot_smul_left', dot_smul_right']
  rw [integral_congr_ae hpt]
  -- integrability of the pieces
  have i1 : Integrable (fun x => dot ((b x).mulVec (g x) - A.mulVec (g x))
      ((1 - η x) • gradient ψ x)) (volume.restrict U) := integrable_dot_of_memLp hgA hηψg
  have i2 : Integrable (fun x => dot (A.mulVec (g x)) (gradient ψ x)) (volume.restrict U) :=
    integrable_dot_of_memLp (memLp_const_mulVec A hg) hψg
  have i3 : ∀ j, Integrable (fun x => dot ((b x).mulVec (Φ j x • gradient (G j) x))
      (gradient ψ x)) (volume.restrict U) := fun j =>
    integrable_dot_of_memLp (hbM (hΦG j)) hψg
  have i4 : ∀ j, Integrable (fun x => dot ((b x).mulVec (unitVector j + DΦ j x))
      (gradient (fun y => G j y * ψ y) x)) (volume.restrict U) := fun j =>
    integrable_dot_of_memLp (hbM (hDe j)) (hGψg j)
  have i5 : ∀ j, Integrable (fun x => dot (A.mulVec (unitVector j))
      (gradient (fun y => G j y * ψ y) x)) (volume.restrict U) := fun j =>
    integrable_dot_of_memLp (fun i => memLp_const _) (hGψg j)
  have i6 : ∀ j, Integrable (fun x => dot ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) (ψ x • gradient (G j) x)) (volume.restrict U) := fun j =>
    integrable_dot_of_memLp (hF j) (hψGg j)
  -- the vanishing integrals
  have z2 : ∫ x in U, dot (A.mulVec (g x)) (gradient ψ x) = 0 := by
    have h := hu.2.2 ψ hψ
    simpa using h
  have z4 : ∀ j, ∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x))
      (gradient (fun y => G j y * ψ y) x) = 0 := fun j => by
    have h := (hflux j).2.2 _ (hGψ j)
    simpa using h
  have z5 : ∀ j, ∫ x in U, dot (A.mulVec (unitVector j))
      (gradient (fun y => G j y * ψ y) x) = 0 := fun j =>
    setIntegral_dot_const_gradient_eq_zero _ (hGψ j)
  have e1 : ∫ x in U, dot ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) (gradient ψ x) =
      ∫ x in U, dot ((b x).mulVec (g x) - A.mulVec (g x)) ((1 - η x) • gradient ψ x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot_smul_left', dot_smul_right']
  have e2 : ∀ j, ∫ x in U, (dot ((b x).mulVec (unitVector j + DΦ j x))
        (gradient (fun y => G j y * ψ y) x) -
      dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
      dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
        (ψ x • gradient (G j) x)) =
      -∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
        (ψ x • gradient (G j) x) := fun j => by
    have h1 : ∫ x in U, (dot ((b x).mulVec (unitVector j + DΦ j x))
          (gradient (fun y => G j y * ψ y) x) -
        dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
        dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
          (ψ x • gradient (G j) x)) =
        (∫ x in U, (dot ((b x).mulVec (unitVector j + DΦ j x))
          (gradient (fun y => G j y * ψ y) x) -
        dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x))) -
        ∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
          (ψ x • gradient (G j) x) := integral_sub ((i4 j).sub (i5 j)) (i6 j)
    have h2 : ∫ x in U, (dot ((b x).mulVec (unitVector j + DΦ j x))
          (gradient (fun y => G j y * ψ y) x) -
        dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x)) =
        (∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x))
          (gradient (fun y => G j y * ψ y) x)) -
        ∫ x in U, dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) :=
      integral_sub (i4 j) (i5 j)
    rw [h1, h2, z4 j, z5 j]
    ring
  have hsplit : ∫ x in U, (dot ((b x).mulVec (g x) - A.mulVec (g x)) ((1 - η x) • gradient ψ x) +
          dot (A.mulVec (g x)) (gradient ψ x) +
          ∑ j, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x) +
          ∑ j, (dot ((b x).mulVec (unitVector j + DΦ j x))
              (gradient (fun y => G j y * ψ y) x) -
            dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
            dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
              (ψ x • gradient (G j) x))) =
      (∫ x in U, dot ((b x).mulVec (g x) - A.mulVec (g x)) ((1 - η x) • gradient ψ x)) +
        (∫ x in U, dot (A.mulVec (g x)) (gradient ψ x)) +
        ∑ j, (∫ x in U, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x)) +
        ∑ j, ∫ x in U, (dot ((b x).mulVec (unitVector j + DΦ j x))
              (gradient (fun y => G j y * ψ y) x) -
            dot (A.mulVec (unitVector j)) (gradient (fun y => G j y * ψ y) x) -
            dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
              (ψ x • gradient (G j) x)) := by
    have s3 := integral_finsetSum (μ := volume.restrict U) Finset.univ fun j _ => i3 j
    have s4 := integral_finsetSum (μ := volume.restrict U) Finset.univ
      fun j _ => ((i4 j).sub (i5 j)).sub (i6 j)
    have a1 := integral_add (μ := volume.restrict U)
      ((i1.add i2).add (integrable_finsetSum Finset.univ fun j _ => i3 j))
      (integrable_finsetSum Finset.univ fun j _ => ((i4 j).sub (i5 j)).sub (i6 j))
    have a2 := integral_add (μ := volume.restrict U) (i1.add i2)
      (integrable_finsetSum Finset.univ fun j _ => i3 j)
    have a3 := integral_add (μ := volume.restrict U) i1 i2
    simp only [Pi.add_apply, Pi.sub_apply] at a1 a2 a3 s3 s4
    rw [a1, a2, a3, s3, s4]
  rw [hsplit, e1, z2]
  simp only [e2, Finset.sum_neg_distrib]
  ring

/-! ## The bound -/

/-- **The bound (1.64) of Step 1** for a general coefficient field, with unnormalized `L²(U)`
norms. -/
theorem abs_integral_twoScaleGrad_general_le (hUt : volume U ≠ ⊤) {V : Set (Vec d)} (hUV : U ⊆ V)
    (hV1 : 1 ≤ (volume V).toReal) (hVt : volume V ≠ ⊤)
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hu : HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0))
    (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) (hGc : ∀ j, HasCompactSupport (G j))
    (hGη : ∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x)
    (hΦ : ∀ j, MemLp (Φ j) 2 (volume.restrict U))
    (hDΦ : ∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U))
    (hflux : ∀ j, HasWeakDivergence U (fun x => (b x).mulVec (unitVector j + DΦ j x))
      (fun _ => 0))
    {M : ℝ} (hM : 0 ≤ M) (hM1 : ∀ j i x, |coordinateDerivative i (G j) x| ≤ M)
    (hM2 : ∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤ M)
    {N : Fin d → Fin d → ℝ} (hN0 : ∀ j i, 0 ≤ N j i)
    (hN : ∀ j i, negativeSobolevOneNorm 2 V
      (fun x => ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) i) 0 ≤
        ENNReal.ofReal (N j i))
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    |∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x)| ≤
      (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) +
        (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i) *
      (l2 U ψ + ∑ k, l2 U (coordinateDerivative k ψ)) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  rw [integral_twoScaleGrad_general_eq hUt hg hu hη hG hGc hGη hΦ hDΦ hflux hψ]
  -- `L²` memberships
  have hψm : MemLp ψ 2 (volume.restrict U) :=
    memLp_two_of_continuous_hasCompactSupport hψ.1.continuous hψ.2.1
  have hψg : ∀ k, MemLp (fun x => gradient ψ x k) 2 (volume.restrict U) := fun k =>
    memLp_two_of_continuous_hasCompactSupport (continuous_gradient_apply hψ.1 k)
      (hasCompactSupport_gradient_apply hψ.2.1 k)
  have hbM : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      ∀ i, MemLp (fun x => (b x).mulVec (Q x) i) 2 (volume.restrict U) := fun hQ i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hQ) i
  have hDe : ∀ j i, MemLp (fun x => (unitVector j + DΦ j x) i) 2 (volume.restrict U) :=
    fun j i => (memLp_const (unitVector (d := d) j i)).add (hDΦ j i)
  have hΦG : ∀ j i, MemLp (fun x => (Φ j x • gradient (G j) x) i) 2 (volume.restrict U) :=
    fun j i => by
      have h := memLp_continuous_mul (continuous_gradient_apply (hG j) i)
        (hasCompactSupport_gradient_apply (hGc j) i) (hΦ j)
      refine h.ae_eq (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hF : ∀ j i, MemLp (fun x => ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) i) 2 (volume.restrict U) := fun j i =>
    (hbM (hDe j) i).sub (memLp_const _)
  have hΨ1 : ∀ k, MemLp (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) 2
      (volume.restrict U) := fun k => by
    have h1 : MemLp (fun x => 1 - η x) ⊤ (volume.restrict U) :=
      memLp_top_of_bound (continuous_const.sub hη).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hη01 x])
    have h2 := MemLp.mul (r := 2) h1 ((hbM hg k).sub (memLp_const_mulVec A hg k))
    refine h2.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  set P := l2 U ψ + ∑ k, l2 U (coordinateDerivative k ψ) with hP
  have hPg : ∑ k, l2 U (fun x => gradient ψ x k) ≤ P := by
    rw [hP]
    have : ∑ k, l2 U (fun x => gradient ψ x k) = ∑ k, l2 U (coordinateDerivative k ψ) := rfl
    linarith [l2_nonneg U ψ]
  -- `T₂`
  have hT2 : |∫ x in U, dot ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) (gradient ψ x)|
      ≤ (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k)) * P :=
    (abs_setIntegral_dot_le hΨ1 hψg).trans (mul_le_mul_of_nonneg_left hPg
      (Finset.sum_nonneg fun _ _ => l2_nonneg _ _))
  -- `T₃`
  have hT3 : ∀ j, |∫ x in U, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x)| ≤
      (∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)) * P := fun j =>
    (abs_setIntegral_dot_le (hbM (hΦG j)) hψg).trans (mul_le_mul_of_nonneg_left hPg
      (Finset.sum_nonneg fun _ _ => l2_nonneg _ _))
  -- `T₁`
  have hT1 : ∀ j, |∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) -
      A.mulVec (unitVector j)) (ψ x • gradient (G j) x)| ≤
      ∑ i, (volume V).toReal ^ (1 / 2 : ℝ) * N j i * ((1 + d) * M * P) := by
    intro j
    have hχ : ∀ i, IsSpatialTest U (fun x => ψ x * coordinateDerivative i (G j) x) := fun i =>
      ⟨hψ.1.mul (contDiff_coordinateDerivative_top (hG j) i), hψ.2.1.mul_right,
        (tsupport_mul_subset_left).trans hψ.2.2⟩
    have hχm : ∀ i, MemLp (fun x => ψ x * coordinateDerivative i (G j) x) 2
        (volume.restrict U) := fun i =>
      memLp_two_of_continuous_hasCompactSupport (hχ i).1.continuous (hχ i).2.1
    have e : ∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
        (ψ x • gradient (G j) x) =
        ∑ i, ∫ x in U, ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) i *
          (ψ x * coordinateDerivative i (G j) x) := by
      rw [← integral_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hF j i) (hχm i)]
      rfl
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_setIntegral_mul_le_of_negativeSobolevOneNorm hUV hV1 hVt (hN0 j i) (hN j i)
      (hχ i)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hN0 j i))
    -- the norms of the test `ψ ∂_i G_j`
    have h1 : l2 U (fun x => ψ x * coordinateDerivative i (G j) x) ≤ M * l2 U ψ :=
      l2_le_mul (hχ i).1.continuous.aestronglyMeasurable hψm hM fun x => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM1 j i x) (abs_nonneg _)
    have h2 : ∀ k, l2 U (coordinateDerivative k (fun x => ψ x * coordinateDerivative i (G j) x))
        ≤ M * l2 U (coordinateDerivative k ψ) + M * l2 U ψ := by
      intro k
      have hGi := contDiff_coordinateDerivative_top (hG j) i
      have e2 : coordinateDerivative k (fun x => ψ x * coordinateDerivative i (G j) x) =
          fun x => coordinateDerivative k ψ x * coordinateDerivative i (G j) x +
            ψ x * coordinateDerivative k (coordinateDerivative i (G j)) x := by
        funext x
        exact coordinateDerivative_mul_of_contDiff hψ.1 hGi k x
      have hdk : MemLp (coordinateDerivative k ψ) 2 (volume.restrict U) := hψg k
      have m1 : MemLp (fun x => coordinateDerivative k ψ x * coordinateDerivative i (G j) x) 2
          (volume.restrict U) :=
        memLp_two_of_continuous_hasCompactSupport
          ((continuous_coordinateDerivative (hψ.1.of_le (by simp)) k).mul hGi.continuous)
          ((hasCompactSupport_gradient_apply hψ.2.1 k).mul_right)
      have m2 : MemLp (fun x => ψ x * coordinateDerivative k (coordinateDerivative i (G j)) x) 2
          (volume.restrict U) :=
        memLp_two_of_continuous_hasCompactSupport
          (hψ.1.continuous.mul (continuous_coordinateDerivative (hGi.of_le (by simp)) k))
          hψ.2.1.mul_right
      rw [e2]
      refine (l2_add_le m1 m2).trans (add_le_add ?_ ?_)
      · exact l2_le_mul m1.aestronglyMeasurable hdk hM fun x => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM1 j i x) (abs_nonneg _)
      · exact l2_le_mul m2.aestronglyMeasurable hψm hM fun x => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM2 j i k x) (abs_nonneg _)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hl := l2_nonneg U ψ
    have hs : 0 ≤ ∑ k, l2 U (coordinateDerivative k ψ) :=
      Finset.sum_nonneg fun _ _ => l2_nonneg _ _
    rw [hP]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM) hs, h1, hsum]
  -- conclusion
  have hT1s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hT1 j
  have hT3s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hT3 j
  have habs : |(∫ x in U, dot ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x)))
        (gradient ψ x)) -
      ∑ j, (∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
        (ψ x • gradient (G j) x)) +
      ∑ j, ∫ x in U, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x)| ≤
      |∫ x in U, dot ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) (gradient ψ x)| +
      ∑ j, |∫ x in U, dot ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j))
        (ψ x • gradient (G j) x)| +
      ∑ j, |∫ x in U, dot ((b x).mulVec (Φ j x • gradient (G j) x)) (gradient ψ x)| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl
      (Finset.abs_sum_le_sum_abs _ _))) (Finset.abs_sum_le_sum_abs _ _))
  refine habs.trans ?_
  have e3 : ∑ j, ∑ i, (volume V).toReal ^ (1 / 2 : ℝ) * N j i * ((1 + d) * M * P) =
      (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * (∑ j, ∑ i, N j i) * P := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e3] at hT1s
  rw [← Finset.sum_mul] at hT3s
  nlinarith

end TwoScale

end QSH
