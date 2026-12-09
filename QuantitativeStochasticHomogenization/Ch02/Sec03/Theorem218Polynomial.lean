import QuantitativeStochasticHomogenization.Ch02.Sec03.LipschitzTheorem218

/-!
# Theorem 2.18 with a smooth homogenized solution

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.3, Theorem 2.18 in the form used by the proof of Lemma 3.9 ("a version of Theorem 2.18
with (smooth) right-hand sides"). This is a library form, not a numbered result of the book.

The homogenized solution is a given smooth function `u` (in Lemma 3.9 a polynomial `p`, whose
right side is `-∇·(ā∇p)`), and `u^ε ∈ u + H¹₀(U)` solves `-∇·(a(·/ε)∇u^ε) = -∇·(ā∇u)` in `U`.
With `M` a bound of the first three derivatives of `u` on `U`, (2.72) reads
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
≤ C M² (ε^{β(d-s)} + X_s ε^s)` (`theorem_2_18_smooth_source`).

The proof is the book's proof of Theorems 1.17 and 2.18 with this right side. In Step 1 the
two-scale expansion `w^ε = u + ε η_r ∑_j ∂_j u φ_{e_j}(·/ε)` gives
`∫_U (a(·/ε)∇w^ε - ā∇u) · ∇ψ = T₂ - T₁ + T₃` with the three terms of the book, and Steps 2–4 use
only `-∇·(a(·/ε)∇u^ε - ā∇u) = 0`. Since `∇u` is bounded, the boundary layer term (1.63) is at most
`C M r^{1/2}` without the Meyers estimate, and the multipliers `η_r ∂_j u` are bounded by
`C M r^{-2}` directly, without the interior estimates (1.61). Chapter 2 then gives the random
scale exactly as for `theorem_2_18` (`exists_random_rate`).

Route. The book leaves this version to the reader ("the required modifications are
straightforward"); the steps here are those of the printed proofs of Theorem 1.17 (Steps 1–4,
`exists_twoScale_steps`) and Theorem 2.18 ((2.73), (2.74), `exists_random_rate`), in that order.
Two steps of Theorem 1.17 take a different form because `u` is not `ā`-harmonic (differences
of form):
* (1.61) for `ā`-harmonic `u` does not apply (`u` has the source `-∇·ā∇u`); its only use, the
  bound of `∇^k u` in (1.65), is the hypothesis `M`;
* (1.63) is the printed Hölder step with exponent `∞` (`∇u` bounded), in place of Meyers (1.62).

Departures from the book: the energy densities are not estimated (Lemma 3.9 uses only the
`L²` term); the datum norm `‖∇f‖_{L̲^{2+δ}(U)}` is replaced by `M`; `β > 0` depends on `U`, `d`
and `Λ`; `U ⊆ □_0` is a Lipschitz domain and `Λ > 1`, as in `theorem_2_18_of_isLipschitzDomain`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

section Identity

variable {U : Set (Vec d)} {b : CoefficientField d Λ} {A : Mat d} {η : Vec d → ℝ}
  {g : Vec d → Vec d} {G Φ : Fin d → Vec d → ℝ} {DΦ : Fin d → Vec d → Vec d}

/-- **The equation of the two-scale expansion with a right side** (Step 1 of the proof of
Theorem 1.17): `integral_twoScaleGrad_eq` without `-∇·(ā∇u) = 0`, the term `∫ ā∇u · ∇ψ` kept. -/
private theorem integral_twoScaleGrad_sub_eq (hUt : volume U ≠ ⊤)
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hη : Continuous η)
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) (hGc : ∀ j, HasCompactSupport (G j))
    (hGη : ∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x)
    (hΦ : ∀ j, MemLp (Φ j) 2 (volume.restrict U))
    (hDΦ : ∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U))
    (hflux : ∀ j, HasWeakDivergence U (fun x => (b x).mulVec (unitVector j + DΦ j x))
      (fun _ => 0))
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    (∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x)) -
        ∫ x in U, dot (A.mulVec (g x)) (gradient ψ x) =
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
    memLp_coefficient_mulVec_apply b (memLp_pi_iff.2 hQ) i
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
  rw [hsplit, e1]
  simp only [e2, Finset.sum_neg_distrib]
  ring

/-- **The bound (1.64) of Step 1 with a right side**, with unnormalized `L²(U)` norms. -/
private theorem abs_integral_twoScaleGrad_sub_le (hUt : volume U ≠ ⊤) {V : Set (Vec d)}
    (hUV : U ⊆ V)
    (hV1 : 1 ≤ (volume V).toReal) (hVt : volume V ≠ ⊤)
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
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
    |(∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x)) (gradient ψ x)) -
        ∫ x in U, dot (A.mulVec (g x)) (gradient ψ x)| ≤
      (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) +
        (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i) *
      (l2 U ψ + ∑ k, l2 U (coordinateDerivative k ψ)) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  rw [integral_twoScaleGrad_sub_eq hUt hg hη hG hGc hGη hΦ hDΦ hflux hψ]
  -- `L²` memberships
  have hψm : MemLp ψ 2 (volume.restrict U) :=
    memLp_two_of_continuous_hasCompactSupport hψ.1.continuous hψ.2.1
  have hψg : ∀ k, MemLp (fun x => gradient ψ x k) 2 (volume.restrict U) := fun k =>
    memLp_two_of_continuous_hasCompactSupport (continuous_gradient_apply hψ.1 k)
      (hasCompactSupport_gradient_apply hψ.2.1 k)
  have hbM : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      ∀ i, MemLp (fun x => (b x).mulVec (Q x) i) 2 (volume.restrict U) := fun hQ i =>
    memLp_coefficient_mulVec_apply b (memLp_pi_iff.2 hQ) i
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

end Identity

section Steps

variable {U : Set (Vec d)}


/-- **Steps 2–4 of the proof of Theorem 1.17 with a right side** for fixed data:
`exists_twoScale_steps` with `-∇·(b∇u^ε) = -∇·(A∇u)` in place of the two homogeneous equations. -/
private theorem exists_twoScale_steps_sub [NeZero d] (hΛ : 1 ≤ Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (hUcube : U ⊆ cube 0 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (V : Set (Vec d)), U ⊆ V → 1 ≤ (volume V).toReal → volume V ≠ ⊤ →
      ∀ (b : CoefficientField d Λ) (A : Mat d),
      ∀ (u uε η : Vec d → ℝ) (g gε : Vec d → Vec d) (G Φ : Fin d → Vec d → ℝ)
        (DΦ : Fin d → Vec d → Vec d) (M : ℝ) (N : Fin d → Fin d → ℝ),
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) →
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) →
      HasWeakDivergence U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) (fun _ => 0) →
      Continuous η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) → (∀ j, HasCompactSupport (G j)) →
      (∀ j, tsupport (G j) ⊆ U) →
      (∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x) →
      (∀ j, MemLp (Φ j) 2 (volume.restrict U)) →
      (∀ j i, MemLp (fun x => DΦ j x i) 2 (volume.restrict U)) →
      (∀ j, HasWeakGradient U (Φ j) (DΦ j)) →
      (∀ j, HasWeakDivergence U (fun x => (b x).mulVec (unitVector j + DΦ j x))
        (fun _ => 0)) →
      0 ≤ M → (∀ j x, |G j x| ≤ M) → (∀ j i x, |coordinateDerivative i (G j) x| ≤ M) →
      (∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤ M) →
      (∀ j i, 0 ≤ N j i) →
      (∀ j i, negativeSobolevOneNorm 2 V
        (fun x => ((b x).mulVec (unitVector j + DΦ j x) - A.mulVec (unitVector j)) i) 0 ≤
          ENNReal.ofReal (N j i)) →
      scalarRms volume U (fun x => uε x - u x) ≤
          c * (stepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j)) ∧
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ≤
          ENNReal.ofReal (c * (stepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j))) ∧
        vectorHatNegativeSobolevNorm U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ≤
          ENNReal.ofReal (c * (stepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j))) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨C8, hC8, h8⟩ := lemma_C_8_energy hΛ hUo hUb hU0
  set CP := testPoincareConstant d with hCP
  have hCP0 : 0 ≤ CP := testPoincareConstant_nonneg d
  set R := (volume U).toReal ^ ((1 : ℝ) / d) with hR
  set s := (volume U).toReal ^ (1 / 2 : ℝ) with hs
  have hR0 : 0 ≤ R := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs0 : 0 ≤ s⁻¹ := inv_nonneg.2 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hΛ0 : 0 ≤ Λ := by linarith
  set cU := s⁻¹ * (R + 1) with hcU
  have hcU0 : 0 ≤ cU := mul_nonneg hs0 (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have q0 : 0 ≤ Real.sqrt CP * (C8 * cU) := by positivity
  have q3 : 0 ≤ d * (R * (C8 * cU)) := by positivity
  have q4 : 0 ≤ (d : ℝ) * s⁻¹ := by positivity
  have q5 : 0 ≤ d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d) := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt CP * (C8 * cU) + s⁻¹ + (d * (R * (C8 * cU)) + d * s⁻¹) +
      (d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have c1 : Real.sqrt CP * (C8 * cU) ≤ c := by rw [hc]; linarith
  have c2 : s⁻¹ ≤ c := by rw [hc]; linarith
  have c3 : d * (R * (C8 * cU)) ≤ c := by rw [hc]; linarith
  have c4 : d * s⁻¹ ≤ c := by rw [hc]; linarith
  have c5 : d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d) ≤ c := by
    rw [hc]; linarith
  clear hc
  refine ⟨c, hc0, fun V hUV hV1 hVt b A u uε η g gε G Φ DΦ M N hg hε hdivε hη hη01
    hG hGc hGU hGη hΦ hDΦ hΦw hflux hM hM0 hM1 hM2 hN0 hN => ?_⟩
  set K1 := stepOneConstant U V b A η g G Φ M N with hK1def
  have hK1 : 0 ≤ K1 := stepOneConstant_nonneg U V b A η g G Φ hM hN0
  -- the corrector part of the expansion
  have hW : H01 U (fun x => ∑ j, G j x * Φ j x)
      (fun x => ∑ j, (G j x • DΦ j x + Φ j x • gradient (G j) x)) :=
    H01.finsetSum _ fun j _ =>
      h01_cutoff_mul_of_isOpen hUo (hΦ j) (hDΦ j) (hΦw j) (hG j) (hGc j) (hGU j)
  -- Step 2
  have hv := hε.sub hW
  set h : Vec d → Vec d := fun x => gε x - g x - ∑ j, (G j x • DΦ j x + Φ j x • gradient (G j) x)
    with hh
  have hhw : ∀ x, h x = gε x - twoScaleGrad g G Φ DΦ x := fun x => by
    simp only [hh, twoScaleGrad, sub_sub]
  have hhm : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict U) := fun i => hv.2.1.eval i
  have hwg : ∀ i, MemLp (fun x => twoScaleGrad g G Φ DΦ x i) 2 (volume.restrict U) := fun i =>
    ((hg i).add (hW.2.1.eval i)).ae_eq (Eventually.of_forall fun x => by
      simp [twoScaleGrad])
  have hbw : ∀ i, MemLp (fun x => (b x).mulVec (twoScaleGrad g G Φ DΦ x) i) 2
      (volume.restrict U) := fun i => memLp_coefficient_mulVec_apply b (memLp_pi_iff.2 hwg) i
  have hAg : ∀ i, MemLp (fun x => A.mulVec (g x) i) 2 (volume.restrict U) :=
    memLp_const_mulVec A hg
  -- Step 1 in normalized form
  have hS1 : ∀ ψ, IsSpatialTest U ψ →
      |∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x) - A.mulVec (g x)) (gradient ψ x)| ≤
        K1 * (l2 U ψ + ∑ k, l2 U (coordinateDerivative k ψ)) := fun ψ hψ => by
    have hψg : ∀ k, MemLp (fun x => gradient ψ x k) 2 (volume.restrict U) := fun k =>
      memLp_two_of_continuous_hasCompactSupport (continuous_gradient_apply hψ.1 k)
        (hasCompactSupport_gradient_apply hψ.2.1 k)
    have e : ∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x) - A.mulVec (g x))
        (gradient ψ x) = (∫ x in U, dot ((b x).mulVec (twoScaleGrad g G Φ DΦ x))
          (gradient ψ x)) - ∫ x in U, dot (A.mulVec (g x)) (gradient ψ x) := by
      rw [← integral_sub (integrable_dot_of_memLp hbw hψg) (integrable_dot_of_memLp hAg hψg)]
      exact integral_congr_ae (Eventually.of_forall fun x => dot_sub_left' _ _ _)
    rw [e]
    exact abs_integral_twoScaleGrad_sub_le hUt hUV hV1 hVt hg hη hη01 hG hGc hGη hΦ hDΦ hflux hM
      hM1 hM2 hN0 hN hψ
  have hneg := negativeSobolevOneNorm_le_of_abs_setIntegral_le hU0 hUt hK1 hS1
  have hdiv8 : HasWeakDivergence U
      (fun x => (b x).mulVec (h x) +
        ((b x).mulVec (twoScaleGrad g G Φ DΦ x) - A.mulVec (g x)))
      (fun x => -(fun _ => (0 : ℝ)) x) := by
    have e : (fun x => (b x).mulVec (h x) +
        ((b x).mulVec (twoScaleGrad g G Φ DΦ x) - A.mulVec (g x))) =
        fun x => (b x).mulVec (gε x) - A.mulVec (g x) := funext fun x => by
      rw [hhw x, Matrix.mulVec_sub, ← add_sub_assoc, sub_add_cancel]
    rw [e]
    simpa using hdivε
  have h8' := h8 b _ h (fun _ => 0)
    (fun x => (b x).mulVec (twoScaleGrad g G Φ DΦ x) - A.mulVec (g x)) hv
    (memLp_const 0) (fun i => (hbw i).sub (hAg i)) hdiv8
  have hY : vectorRms volume U h ≤ C8 * (cU * K1) := by
    have h1 : ENNReal.ofReal (vectorRms volume U h) ≤
        ENNReal.ofReal C8 * ENNReal.ofReal (cU * K1) :=
      h8'.trans (mul_le_mul' le_rfl (by rw [hcU, mul_assoc]; exact hneg))
    rw [← ENNReal.ofReal_mul hC8.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hY0 : 0 ≤ C8 * (cU * K1) := by positivity
  -- Poincaré for `u^ε - w^ε`
  have hP := setIntegral_sq_le_of_H01 (0 : Vec d) one_pos hUcube hv
  rw [one_pow, mul_one] at hP
  have hvr := scalarRms_le_of_setIntegral_sq_le hCP0 hP
  -- the corrector part
  have hWl : l2 U (fun x => ∑ j, G j x * Φ j x) ≤ M * ∑ j, l2 U (Φ j) := by
    have hGΦ : ∀ j, MemLp (fun x => G j x * Φ j x) 2 (volume.restrict U) := fun j =>
      memLp_continuous_mul (hG j).continuous (hGc j) (hΦ j)
    refine (l2_sum_le _ fun j _ => hGΦ j).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => l2_le_mul (hGΦ j).aestronglyMeasurable (hΦ j) hM
      fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0 j x) (abs_nonneg _)
  have hWr : scalarRms volume U (fun x => ∑ j, G j x * Φ j x) ≤ s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
    rw [scalarRms_eq_inv_mul_l2 hUt hU0 hW.1]
    exact mul_le_mul_of_nonneg_left hWl hs0
  have hMS : 0 ≤ M * ∑ j, l2 U (Φ j) := mul_nonneg hM (Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- the `L²` bound
    have e : (fun x => uε x - u x) = fun x => (uε x - u x - ∑ j, G j x * Φ j x) +
        ∑ j, G j x * Φ j x := funext fun x => by ring
    have hm : MemLp (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x) 2
        (volume.restrict U) := hv.1.add hW.1
    rw [e, scalarRms_eq_inv_mul_l2 hUt hU0 hm]
    have h1 := l2_add_le hv.1 hW.1
    rw [l2_eq_sqrt_mul_scalarRms hUt hv.1] at h1
    have hsp : 0 < s := Real.rpow_pos_of_pos (ENNReal.toReal_pos hU0 hUt) _
    have h2 : s⁻¹ * l2 U (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x) ≤
        Real.sqrt CP * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
      calc s⁻¹ * l2 U (fun x => (uε x - u x - ∑ j, G j x * Φ j x) + ∑ j, G j x * Φ j x)
          ≤ s⁻¹ * (s * scalarRms volume U (fun x => uε x - u x - ∑ j, G j x * Φ j x) +
            M * ∑ j, l2 U (Φ j)) :=
            mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hWl)) hs0
        _ = scalarRms volume U (fun x => uε x - u x - ∑ j, G j x * Φ j x) +
            s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul]
        _ ≤ _ := add_le_add (hvr.trans (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))) le_rfl
    refine h2.trans ?_
    calc Real.sqrt CP * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j))
        = (Real.sqrt CP * (C8 * cU)) * K1 + s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by ring
      _ ≤ c * K1 + c * (M * ∑ j, l2 U (Φ j)) :=
          add_le_add (mul_le_mul_of_nonneg_right c1 hK1) (mul_le_mul_of_nonneg_right c2 hMS)
      _ = c * (K1 + M * ∑ j, l2 U (Φ j)) := by ring
  · -- the gradient bound
    refine (vectorHat_grad_le hU0 hUt hW hhm (fun x => by simp only [hh]; abel)
      (hY.trans le_rfl) hWr).trans (ENNReal.ofReal_le_ofReal ?_)
    calc d * (R * (C8 * (cU * K1)) + s⁻¹ * (M * ∑ j, l2 U (Φ j)))
        = d * (R * (C8 * cU)) * K1 + d * s⁻¹ * (M * ∑ j, l2 U (Φ j)) := by ring
      _ ≤ c * K1 + c * (M * ∑ j, l2 U (Φ j)) :=
          add_le_add (mul_le_mul_of_nonneg_right c3 hK1) (mul_le_mul_of_nonneg_right c4 hMS)
      _ = c * (K1 + M * ∑ j, l2 U (Φ j)) := by ring
  · -- the flux bound
    refine (vectorHat_flux_le hΛ hUo hUb hU0 hUV hV1 hVt hg hhm hη hη01 hG hGc hGU hGη hΦ hDΦ hhw hM
      hM0 hM1 hN0 hN hY).trans (ENNReal.ofReal_le_ofReal ?_)
    have hV0 : 0 ≤ (volume V).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hNs : 0 ≤ ∑ j, ∑ i, N j i :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hN0 j i
    have hpart : ∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
        ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) ≤ K1 := by
      rw [hK1def, stepOneConstant]
      have := mul_nonneg (mul_nonneg hV0 (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + d) hM)) hNs
      linarith
    have hpart2 : (volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i) ≤ K1 := by
      rw [hK1def, stepOneConstant]
      have h1 : 0 ≤ ∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
          ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _ _)
      have h2 : (volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i) ≤
          (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i := by
        have := mul_nonneg (mul_nonneg hV0 (mul_nonneg hd0 hM)) hNs
        nlinarith
      linarith
    have q1 := mul_le_mul_of_nonneg_left hpart (mul_nonneg hR0 hs0)
    have q2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpart2 hs0)
      (by positivity : (0 : ℝ) ≤ (1 + d) * R + d)
    have e1 : d * R * (Λ * (C8 * (cU * K1))) = (d * R * (Λ * (C8 * cU))) * K1 := by ring
    have e2 : s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i)) *
        ((1 + d) * R + d) ≤ s⁻¹ * K1 * ((1 + d) * R + d) := q2
    calc d * R * (Λ * (C8 * (cU * K1))) + R * s⁻¹ *
          (∑ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) +
            ∑ j, ∑ k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k)) +
          s⁻¹ * ((volume V).toReal ^ (1 / 2 : ℝ) * (M * ∑ j, ∑ i, N j i)) * ((1 + d) * R + d)
        ≤ (d * R * (Λ * (C8 * cU))) * K1 + R * s⁻¹ * K1 + s⁻¹ * K1 * ((1 + d) * R + d) := by
          rw [e1]; linarith [q1, e2]
      _ = (d * R * (Λ * (C8 * cU)) + R * s⁻¹ + s⁻¹ * ((1 + d) * R + d)) * K1 := by ring
      _ ≤ c * K1 := mul_le_mul_of_nonneg_right c5 hK1
      _ ≤ c * (K1 + M * ∑ j, l2 U (Φ j)) := mul_le_mul_of_nonneg_left (by linarith) hc0

end Steps

section Estimate

/-- The multipliers `G_j = η ∂_j u` of a smooth `u` with first three derivatives at most `M` on
`U`, for a cutoff `η` supported in `U` with `|∇η| ≤ Cη / r` and `|∇²η| ≤ Cη / r²`: `G_j` and
its first two derivatives are at most `(1 + 3 Cη) M r⁻²`. -/
private theorem smooth_multiplier_bounds {U : Set (Vec d)} {η u : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hηU : tsupport η ⊆ U)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {Cη r M : ℝ} (hCη : 0 ≤ Cη) (hr : 0 < r) (hr1 : r < 1)
    (hM : 0 ≤ M) (h1 : ∀ i x, |coordinateDerivative i η x| ≤ Cη / r)
    (h2 : ∀ i j x, |coordinateDerivative j (coordinateDerivative i η) x| ≤ Cη / r ^ 2)
    (hu1 : ∀ x ∈ U, ∀ i, |coordinateDerivative i u x| ≤ M)
    (hu2 : ∀ x ∈ U, ∀ i j, |coordinateDerivative j (coordinateDerivative i u) x| ≤ M)
    (hu3 : ∀ x ∈ U, ∀ i j k, |coordinateDerivative k
      (coordinateDerivative j (coordinateDerivative i u)) x| ≤ M) (j : Fin d) :
    (∀ x, |η x * coordinateDerivative j u x| ≤ (1 + 3 * Cη) * M * r⁻¹ ^ 2) ∧
    (∀ i x, |coordinateDerivative i (fun y => η y * coordinateDerivative j u y) x| ≤
      (1 + 3 * Cη) * M * r⁻¹ ^ 2) ∧
    (∀ i k x, |coordinateDerivative k
      (coordinateDerivative i (fun y => η y * coordinateDerivative j u y)) x| ≤
      (1 + 3 * Cη) * M * r⁻¹ ^ 2) := by
  have hDu : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i u) := fun i =>
    contDiff_coordinateDerivative_top hu i
  have hDη : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i η) := fun i =>
    contDiff_coordinateDerivative_top hη i
  have hri : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.2 hr1.le
  have hr2 : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ hri
  have hr12 : r⁻¹ ≤ r⁻¹ ^ 2 := by nlinarith
  have hC1 : Cη / r ≤ Cη * r⁻¹ ^ 2 := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr12 hCη
  have hC2 : Cη / r ^ 2 = Cη * r⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
  have hB0 : 0 ≤ (1 + 3 * Cη) * M * r⁻¹ ^ 2 := by positivity
  -- the derivatives of `G_j`
  have e1 : ∀ i, coordinateDerivative i (fun y => η y * coordinateDerivative j u y) =
      fun y => coordinateDerivative i η y * coordinateDerivative j u y +
        η y * coordinateDerivative i (coordinateDerivative j u) y := fun i => funext fun y =>
    coordinateDerivative_mul_of_contDiff hη (hDu j) i y
  have e2 : ∀ i k x, coordinateDerivative k
      (coordinateDerivative i (fun y => η y * coordinateDerivative j u y)) x =
      (coordinateDerivative k (coordinateDerivative i η) x * coordinateDerivative j u x +
        coordinateDerivative i η x * coordinateDerivative k (coordinateDerivative j u) x) +
      (coordinateDerivative k η x * coordinateDerivative i (coordinateDerivative j u) x +
        η x * coordinateDerivative k (coordinateDerivative i (coordinateDerivative j u)) x) := by
    intro i k x
    rw [e1 i, coordinateDerivative_add_of_contDiff ((hDη i).mul (hDu j))
      (hη.mul (contDiff_coordinateDerivative_top (hDu j) i)),
      coordinateDerivative_mul_of_contDiff (hDη i) (hDu j),
      coordinateDerivative_mul_of_contDiff hη (contDiff_coordinateDerivative_top (hDu j) i)]
  refine ⟨fun x => ?_, fun i x => ?_, fun i k x => ?_⟩
  · by_cases hxs : x ∈ tsupport η
    · have hxU := hηU hxs
      rw [abs_mul]
      calc |η x| * |coordinateDerivative j u x| ≤ 1 * M := by
            refine mul_le_mul ?_ (hu1 x hxU j) (abs_nonneg _) zero_le_one
            rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
        _ ≤ (1 + 3 * Cη) * M * r⁻¹ ^ 2 := by
            rw [one_mul]
            have e : (1 + 3 * Cη) * M * r⁻¹ ^ 2 = M * r⁻¹ ^ 2 + 3 * (Cη * M * r⁻¹ ^ 2) := by ring
            have := le_mul_of_one_le_right hM hr2
            have : 0 ≤ Cη * M * r⁻¹ ^ 2 := by positivity
            linarith
    · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul, abs_zero]; exact hB0
  · by_cases hxs : x ∈ tsupport η
    · have hxU := hηU hxs
      rw [e1 i]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := mul_le_mul (h1 i x) (hu1 x hxU j) (abs_nonneg _) (by positivity)
      have a2 : |η x| * |coordinateDerivative i (coordinateDerivative j u) x| ≤ 1 * M := by
        refine mul_le_mul ?_ (hu2 x hxU j i) (abs_nonneg _) zero_le_one
        rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
      have a3 := mul_le_mul_of_nonneg_right hC1 hM
      have hm := le_mul_of_one_le_right hM hr2
      have e : (1 + 3 * Cη) * M * r⁻¹ ^ 2 =
          Cη * r⁻¹ ^ 2 * M + M * r⁻¹ ^ 2 + 2 * (Cη * r⁻¹ ^ 2 * M) := by ring
      have : 0 ≤ Cη * r⁻¹ ^ 2 * M := by positivity
      linarith
    · have hxG : x ∉ tsupport (fun y => η y * coordinateDerivative j u y) :=
        fun h => hxs (tsupport_mul_subset_left h)
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hxG, abs_zero]; exact hB0
  · by_cases hxs : x ∈ tsupport η
    · have hxU := hηU hxs
      rw [e2 i k x]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have a1 := mul_le_mul (h2 i k x) (hu1 x hxU j) (abs_nonneg _) (by positivity)
      have a2 := mul_le_mul (h1 i x) (hu2 x hxU j k) (abs_nonneg _) (by positivity)
      have a3 := mul_le_mul (h1 k x) (hu2 x hxU j i) (abs_nonneg _) (by positivity)
      have a4 : |η x| * |coordinateDerivative k (coordinateDerivative i
          (coordinateDerivative j u)) x| ≤ 1 * M := by
        refine mul_le_mul ?_ (hu3 x hxU j i k) (abs_nonneg _) zero_le_one
        rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
      have b1 := mul_le_mul_of_nonneg_right hC1 hM
      rw [hC2] at a1
      nlinarith
    · have hxG : x ∉ tsupport (coordinateDerivative i
          (fun y => η y * coordinateDerivative j u y)) := fun h =>
        hxs (tsupport_mul_subset_left (tsupport_coordinateDerivative_subset _ i h))
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hxG, abs_zero]; exact hB0

/-- **The estimates of the proof of Theorem 1.17 with a smooth homogenized solution**, in real
form: with `M` a bound of the first three derivatives of `u` on `U`, `s = E'(ε)^{1/2}` and
`Y = M (r^{1/2} + r^{-2-d/2} s)`, the three terms of (1.59) are at most `C Y`. -/
private theorem exists_smooth_twoScale_estimate (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      (∀ ξ, 0 ≤ dot ξ (A.mulVec ξ)) → (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, IsDirichletMinimizer a (triadicCube d (triadicScale ε)) (unitVector k) (φ k) (Dφ k)) →
      ∀ (u : Vec d → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) u → 0 ≤ M →
      (∀ x ∈ U, ∀ i, |coordinateDerivative i u x| ≤ M) →
      (∀ x ∈ U, ∀ i j, |coordinateDerivative j (coordinateDerivative i u) x| ≤ M) →
      (∀ x ∈ U, ∀ i j k, |coordinateDerivative k
        (coordinateDerivative j (coordinateDerivative i u)) x| ≤ M) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - gradient u x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (gradient u x))
        (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      twoScaleDeviation a A ε φ Dφ ≠ ⊤ ∧
      scalarRms volume U (fun x => uε x - u x) ≤
        C * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) *
          (twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal)) ∧
      vectorHatNegativeSobolevNorm U (fun x => gε x - gradient u x) ≤
        ENNReal.ofReal (C * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) *
          (twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) ∧
      vectorHatNegativeSobolevNorm U
          (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (gradient u x)) ≤
        ENNReal.ofReal (C * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) *
          (twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have hUo : IsOpen U := hUL.1
  have hUne : U.Nonempty := hUL.2.1.nonempty
  have hUcube := subset_cube_of_subset_triadicCube_zero hU
  have hUb := isBounded_of_subset_ball (subset_ball_of_subset_triadicCube_zero hd0 hU)
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hUne).ne'
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨c, hc, hsteps⟩ := exists_twoScale_steps_sub hΛ hUo hUb hU0 hUcube
  obtain ⟨Cη, hCη, hcut⟩ := exists_boundaryCutoff d
  obtain ⟨CL, hCL, hlayer⟩ := exists_volume_boundaryLayer_le hUL hUb
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = d * d * (Λ * d) + (1 + d) * (d * d) + d := ⟨_, rfl⟩
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = d * (2 * Λ * d * (3 * CL) ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨KC, hKC⟩ : ∃ KC : ℝ, KC = (1 + 3 * Cη) * T * C2 := ⟨_, rfl⟩
  have hKC0 : 0 ≤ KC := by rw [hKC]; positivity
  refine ⟨c * (C1 + KC), mul_nonneg hc (add_nonneg hC10 hKC0),
    fun a A hAt hA0 hA1 ε hε hε1 φ Dφ hmin u M hu hM hu1 hu2 hu3 uε gε hdiff hdivε r hr0 hr1 => ?_⟩
  have hεne : ε ≠ 0 := hε.ne'
  set g : Vec d → Vec d := gradient u with hgdef
  -- the gradient of `u` is bounded on `U`
  have hgb : ∀ x ∈ U, euclideanNorm (g x) ≤ d * M := fun x hx => by
    refine (euclideanNorm_le_sum_abs_apply _).trans ?_
    calc ∑ i, |g x i| ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hu1 x hx i
      _ = d * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgae : ∀ᵐ x ∂(volume.restrict U), ‖euclideanNorm (g x)‖ ≤ d * M := by
    refine (ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
    exact hgb x hx
  have hgi : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i =>
    MemLp.of_bound (continuous_coordinateDerivative (hu.of_le (by simp)) i).aestronglyMeasurable
      (d * M) ((ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le_euclideanNorm _ i).trans (hgb x hx)))
  have hgtop : MemLp (fun x => euclideanNorm (g x)) ⊤ (volume.restrict U) :=
    MemLp.of_bound ((continuous_euclideanNorm.comp
      (continuous_pi fun i => continuous_coordinateDerivative (hu.of_le (by simp)) i)
        ).aestronglyMeasurable)
      (d * M) hgae
  -- the cutoff and the multipliers
  obtain ⟨η, hηs, hηc, hη01, hη1, hη2, hηd1, hηd2⟩ := hcut U hUb r hr0
  have hηU : tsupport η ⊆ U := fun x hx => by
    by_contra hxU
    have := hη2 x hx
    rw [Metric.infDist_zero_of_mem hxU] at this
    linarith
  have hηvol : volume.real {x ∈ U | η x ≠ 1} ≤ 3 * CL * r := by
    calc volume.real {x ∈ U | η x ≠ 1}
        ≤ volume.real {x ∈ U | Metric.infDist x Uᶜ ≤ 3 * r} := by
          refine measureReal_mono (fun x hx => ⟨hx.1, ?_⟩) (measure_ne_top_of_subset
            (fun x hx => hx.1) hUt)
          by_contra hlt
          exact hx.2 (hη1 x (not_le.1 hlt))
      _ ≤ CL * (3 * r) := hlayer _ (by positivity)
      _ = 3 * CL * r := by ring
  set G : Fin d → Vec d → ℝ := fun j y => η y * coordinateDerivative j u y with hGdef
  obtain ⟨MG, hMG⟩ : ∃ MG : ℝ, MG = (1 + 3 * Cη) * M * r⁻¹ ^ 2 := ⟨_, rfl⟩
  have hMG0 : 0 ≤ MG := by rw [hMG]; positivity
  have hmb := fun j => smooth_multiplier_bounds hηs hu hηU hη01 hCη.le hr0 hr1 hM hηd1 hηd2
    hu1 hu2 hu3 j
  have hGs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j) := fun j =>
    hηs.mul (contDiff_coordinateDerivative_top hu j)
  have hGc : ∀ j, HasCompactSupport (G j) := fun j => hηc.mul_right
  have hGU : ∀ j, tsupport (G j) ⊆ U := fun j => (tsupport_mul_subset_left).trans hηU
  have hGη : ∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x :=
    Eventually.of_forall fun x => funext fun j => by simp [hGdef, hgdef, gradient]
  have hG0 : ∀ j x, |G j x| ≤ MG := fun j x => by rw [hMG]; exact (hmb j).1 x
  have hG1 : ∀ j i x, |coordinateDerivative i (G j) x| ≤ MG := fun j i x => by
    rw [hMG]; exact (hmb j).2.1 i x
  have hG2 : ∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤ MG :=
    fun j i k x => by rw [hMG]; exact (hmb j).2.2 i k x
  -- the cube `V = ε □_m` and the rescaled correctors
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Vec d), V = ε • triadicCube d (triadicScale ε) := ⟨_, rfl⟩
  obtain ⟨hEne, hUV, hV1, hVt, htT, hΦU, hDΦU, hΦw, hflU, hne, hNs, hΦl2⟩ :=
    rescaledCorrector_facts a A hε hε1 hmin hU hVdef
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal :=
    ⟨_, rfl⟩
  rw [← hs] at hNs hΦl2
  rw [← hs]
  have hs0 : 0 ≤ s := by rw [hs]; exact ENNReal.toReal_nonneg
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (volume V).toReal ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at htT hΦl2
  rw [← hT] at htT
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  -- Steps 2–4
  have hdivε' : HasWeakDivergence U (fun x => (rescaledCoefficientField a hεne x).mulVec (gε x) -
      A.mulVec (g x)) (fun _ => 0) := by
    convert hdivε using 2; simp [rescaledCoefficientField_apply]
  have hS := hsteps V hUV hV1 hVt (rescaledCoefficientField a hεne) A u uε η g gε G
    (fun j x => ε * φ j (ε⁻¹ • x)) (fun j x => Dφ j (ε⁻¹ • x)) MG
    (fun j i => (negativeSobolevOneNorm 2 V (fun x => ((a (ε⁻¹ • x)).mulVec
      (unitVector j + Dφ j (ε⁻¹ • x)) - A.mulVec (unitVector j)) i) 0).toReal)
    hgi hdiff hdivε' hηs.continuous hη01 hGs hGc hGU hGη hΦU hDΦU hΦw hflU
    hMG0 hG0 hG1 hG2 (fun _ _ => ENNReal.toReal_nonneg)
    (fun j i => (ENNReal.ofReal_toReal (hne j i)).ge)
  -- the boundary layer term
  have hrh0 : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
  have hBL : ∀ k, l2 U (fun x => ((1 - η x) • ((rescaledCoefficientField a hεne x).mulVec (g x) -
      A.mulVec (g x))) k) ≤ 2 * Λ * (d * M) * ((3 * CL) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) :=
    fun k => by
    have h := l2_boundaryLayer_le hΛ hUt (rescaledCoefficientField a hεne) hAt hA0 hA1
      hηs.continuous hη01 hgi le_top hgtop k
    have hexp : (1 / 2 - 1 / (⊤ : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by simp
    rw [hexp] at h
    have hE' : eLpNorm (fun x => euclideanNorm (g x)) ⊤ (volume.restrict U) ≤
        ENNReal.ofReal (d * M) := by
      rw [eLpNorm_exponent_top hgtop.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hgae
    have hE : (eLpNorm (fun x => euclideanNorm (g x)) ⊤ (volume.restrict U)).toReal ≤ d * M :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hE'
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) ?_
      (Real.rpow_nonneg measureReal_nonneg _) (by positivity))
    rw [← Real.mul_rpow (by positivity) hr0.le]
    exact Real.rpow_le_rpow measureReal_nonneg hηvol (by norm_num)
  -- the corrector terms
  have hT2 : ∀ j k, l2 U (fun x => (rescaledCoefficientField a hεne x).mulVec
      ((ε * φ j (ε⁻¹ • x)) • gradient (G j) x) k) ≤ Λ * (d * MG) * (t * s) := fun j k => by
    have hΦG : ∀ i, MemLp (fun x => ((ε * φ j (ε⁻¹ • x)) • gradient (G j) x) i) 2
        (volume.restrict U) := fun i => by
      have h := memLp_continuous_mul (continuous_gradient_apply (hGs j) i)
        (hasCompactSupport_gradient_apply (hGc j) i) (hΦU j)
      refine h.ae_eq (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hΦG' : MemLp (fun x => (ε * φ j (ε⁻¹ • x)) • gradient (G j) x) 2 (volume.restrict U) :=
      memLp_pi_iff.2 hΦG
    have hm := (memLp_coefficient_mulVec_apply (rescaledCoefficientField a hεne) hΦG'
      k).aestronglyMeasurable
    have hpt : ∀ x, ‖(rescaledCoefficientField a hεne x).mulVec
        ((ε * φ j (ε⁻¹ • x)) • gradient (G j) x) k‖ ≤
          (Λ * (d * MG)) * ‖ε * φ j (ε⁻¹ • x)‖ := fun x => by
      have hE : euclideanNorm (gradient (G j) x) ≤ d * MG := by
        refine (euclideanNorm_le_sum_abs_apply _).trans ?_
        calc ∑ i, |gradient (G j) x i| ≤ ∑ _i : Fin d, MG :=
              Finset.sum_le_sum fun i _ => hG1 j i x
          _ = d * MG := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_coord_le_euclideanNorm _ k).trans
        ((euclideanNorm_coefficient_mulVec_le _ hΛ0 x _).trans ?_)
      calc Λ * euclideanNorm ((ε * φ j (ε⁻¹ • x)) • gradient (G j) x) =
            Λ * euclideanNorm (gradient (G j) x) * |ε * φ j (ε⁻¹ • x)| := by
            rw [euclideanNorm_smul]; ring
        _ ≤ Λ * (d * MG) * |ε * φ j (ε⁻¹ • x)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hΛ0) (abs_nonneg _)
    have hc0 : 0 ≤ Λ * (d * MG) := mul_nonneg hΛ0 (mul_nonneg (Nat.cast_nonneg d) hMG0)
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall hpt) 2
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hΦU j).eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (hΦl2 j) hc0)
  -- the constants
  have hR0 : 0 ≤ r ^ (-(2 + (d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
  have hrr : r⁻¹ ^ 2 ≤ r ^ (-(2 + (d : ℝ) / 2)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by push_cast; linarith)
  have hM' : MG * t * s * C2 ≤ KC * (M * (r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
    rw [hMG, hKC]
    have h1 : (1 + 3 * Cη) * M * r⁻¹ ^ 2 * t ≤ (1 + 3 * Cη) * M * r ^ (-(2 + (d : ℝ) / 2)) * T :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrr (by positivity)) htT ht0 (by positivity)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hs0) hC20
    nlinarith
  have hX : stepOneConstant U V (rescaledCoefficientField a hεne) A η g G
      (fun j x => ε * φ j (ε⁻¹ • x)) MG (fun j i => (negativeSobolevOneNorm 2 V
        (fun x => ((a (ε⁻¹ • x)).mulVec (unitVector j + Dφ j (ε⁻¹ • x)) -
          A.mulVec (unitVector j)) i) 0).toReal) +
        MG * ∑ j, l2 U ((fun j x => ε * φ j (ε⁻¹ • x)) j) ≤
      (C1 + KC) * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
    have e1 : d * (2 * Λ * (d * M) * ((3 * CL) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ))) +
        MG * t * s * (d * d * (Λ * d) + (1 + d) * (d * d) + d) =
          C1 * M * r ^ (1 / 2 : ℝ) + MG * t * s * C2 := by
      rw [hC1, hC2]; ring
    have h1 : 0 ≤ C1 * (M * (r ^ (-(2 + (d : ℝ) / 2)) * s)) := by positivity
    have h2 : 0 ≤ KC * (M * r ^ (1 / 2 : ℝ)) := by positivity
    calc _ ≤ _ := stepOneConstant_add_le (rescaledCoefficientField a hεne) A η g G
          (fun j x => ε * φ j (ε⁻¹ • x)) _ hMG0 ht0 ht hBL hT2 hNs hΦl2
      _ = C1 * M * r ^ (1 / 2 : ℝ) + MG * t * s * C2 := e1
      _ ≤ C1 * M * r ^ (1 / 2 : ℝ) + KC * (M * (r ^ (-(2 + (d : ℝ) / 2)) * s)) :=
          add_le_add le_rfl hM'
      _ ≤ (C1 + KC) * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
          nlinarith
  have hcX := (mul_le_mul_of_nonneg_left hX hc).trans_eq (mul_assoc c (C1 + KC) _).symm
  obtain ⟨hS1, hS2, hS3⟩ := hS
  refine ⟨hEne, hS1.trans hcX, hS2.trans (ENNReal.ofReal_le_ofReal hcX), ?_⟩
  have e : (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (gradient u x)) =
      fun x => (rescaledCoefficientField a hεne x).mulVec (gε x) - A.mulVec (g x) := by
    funext x; simp [rescaledCoefficientField_apply, hgdef]
  rw [e]
  exact hS3.trans (ENNReal.ofReal_le_ofReal hcX)

end Estimate

end TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 2.18 with a smooth homogenized solution** (the version with right sides used in
the proof of Lemma 3.9), for `d ≥ 2`, `Λ > 1` and a Lipschitz domain `U ⊆ □_0`: there is
`β > 0` (depending on `U`, `d` and `Λ`) such that for every `s ∈ (0, d)` there is `C < ∞` with,
for every law satisfying (0.10)–(0.11), a random variable `0 ≤ X ≤ O₁(C)` (so `X = O₁(C)`,
(2.70)) such that, for almost every coefficient field `a`, every `ε ∈ (0, 1]`, every smooth `u`
whose first three derivatives are at most `M` on `U` and every solution `u^ε ∈ u + H¹₀(U)` of
`-∇·(a(·/ε)∇u^ε) = -∇·(ā∇u)` in `U`,
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
≤ C M² (ε^{β(d-s)} + X ε^s)`. For a polynomial `u = p` the right side `-∇·(ā∇p)` is a
polynomial. -/
theorem theorem_2_18_smooth_source (hd : 2 ≤ d) (hΛ : 1 < Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) :
    ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (u : Vec d → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
        (∀ x ∈ U, ∀ i, |coordinateDerivative i u x| ≤ M) →
        (∀ x ∈ U, ∀ i j, |coordinateDerivative j (coordinateDerivative i u) x| ≤ M) →
        (∀ x ∈ U, ∀ i j k, |coordinateDerivative k
          (coordinateDerivative j (coordinateDerivative i u)) x| ≤ M) →
        ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
        H01 U (fun x => uε x - u x) (fun x => gε x - gradient u x) →
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) -
          (homogenizedMatrix P).mulVec (gradient u x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => gε x - gradient u x) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) -
              (homogenizedMatrix P).mulVec (gradient u x)) ^ 2 ≤
          ENNReal.ofReal (C * M ^ 2 * (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s)) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨C₁, hC₁, hest⟩ := TwoScale.exists_smooth_twoScale_estimate hd hΛ.le hUL hU
  obtain ⟨C₅₇, hC₅₇, h57⟩ := TwoScale.twoScaleDeviation_le (d := d) (Λ := Λ) hd0
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, Mx = Real.sqrt (1 + 9 / 4 * structuralMatrixConst d Λ) :=
    ⟨_, rfl⟩
  have hMx0 : 0 ≤ Mx := by rw [hMx]; exact Real.sqrt_nonneg _
  obtain ⟨β, hβ, hL3⟩ := exists_random_rate hd hΛ (β₁ := min (1 / 2 : ℝ) 1)
    (K₁ := 2 * C₁ ^ 2 + C₁) (K₂ := 2 * C₁ ^ 2 * C₅₇ * Mx + C₁ * Real.sqrt C₅₇)
    (lt_min (by norm_num) one_pos) (min_le_right _ _) (by positivity) (by positivity)
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  obtain ⟨C, hC, hCs⟩ := hL3 s hs hsd
  refine ⟨3 * C, by positivity, fun P hP => ?_⟩
  obtain ⟨X, hX, hX0, hae⟩ := hCs P hP
  refine ⟨X, hX.mono_scale (by linarith), hX0, ?_⟩
  filter_upwards [hae] with a ha
  intro ε hε hε1 u M hu hu1 hu2 hu3 uε gε hdiff hdiv
  obtain ⟨x₀, hx₀⟩ := hUL.2.1.nonempty
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu1 x₀ hx₀ ⟨0, hd0⟩)
  obtain ⟨r, hr0, hr1, hrb⟩ := ha (triadicScale ε)
  have hex : ∀ k : Fin d, ∃ (u' : Vec d → ℝ) (g' : Vec d → Vec d),
      IsDirichletMinimizer a (triadicCube d (triadicScale ε)) (unitVector k) u' g' := fun k =>
    exists_isDirichletMinimizer a (isBounded_triadicCube _) (volume_triadicCube_ne_zero d _) _
  choose φ Dφ hmin using hex
  obtain ⟨hEne, hS1, hS2, hS3⟩ := hest a (homogenizedMatrix P)
    (homogenizedMatrix_transpose hP hΛ0)
    (fun ξ => (euclideanSq_nonneg_of_vec ξ).trans (euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ))
    (fun ξ => (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2)
    ε hε hε1 φ Dφ hmin u M hu hM hu1 hu2 hu3 uε gε hdiff hdiv r hr0 hr1
  have hE := h57 P hP a ε hε hε1 φ Dφ hmin
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((3 : ℝ) ^ triadicScale ε)⁻¹ ^ 2 +
      coarseDeviation P (triadicScale ε) a := ⟨_, rfl⟩
  rw [← hx] at hE hrb
  have hE0 : 0 ≤ coarseDeviation P (triadicScale ε) a := sq_nonneg _
  have hq1 : ((3 : ℝ) ^ triadicScale ε)⁻¹ ^ 2 ≤ 1 := by
    have h : ((3 : ℝ) ^ triadicScale ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    nlinarith [inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (triadicScale ε))]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxM : Real.sqrt x ≤ Mx := by
    rw [hMx]
    refine Real.sqrt_le_sqrt ?_
    rw [hx]
    linarith [coarseDeviation_le_structural hP (triadicScale ε) a]
  have hCx : 0 ≤ C₅₇ * x := mul_nonneg hC₅₇ hx0
  -- `E'(ε)^{1/2} ≤ (C (3^{-2m} + E(m)))^{1/2}`
  set e := (TwoScale.twoScaleDeviation a (homogenizedMatrix P) ε φ Dφ ^ (1 / 2 : ℝ)).toReal
    with he
  have hes : e ≤ Real.sqrt (C₅₇ * x) := by
    have h1 := ENNReal.rpow_le_rpow hE (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg hCx (by norm_num), ← Real.sqrt_eq_rpow] at h1
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h1
  have hR0 : 0 ≤ r ^ (-(2 + (d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) * Real.sqrt (C₅₇ * x) :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYe : M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) * e) ≤ M * Y := by
    rw [hY]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hes hR0)) hM
  have hB : C₁ * (M * (r ^ (1 / 2 : ℝ) + r ^ (-(2 + (d : ℝ) / 2)) * e)) ≤ C₁ * (M * Y) :=
    mul_le_mul_of_nonneg_left hYe hC₁
  have hB0 : 0 ≤ C₁ * (M * Y) := by positivity
  have h1 : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ≤
      ENNReal.ofReal (C₁ * (M * Y)) := ENNReal.ofReal_le_ofReal (hS1.trans hB)
  have h2 := hS2.trans (ENNReal.ofReal_le_ofReal hB)
  have h3 := hS3.trans (ENNReal.ofReal_le_ofReal hB)
  -- the real bound
  have hreal : 3 * (C₁ * (M * Y)) ^ 2 ≤
      3 * C * M ^ 2 * (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s) := by
    have hdb := dirichlet_bound_real (d := d) hC₁ hC₅₇ hr0 hr1 (by norm_num : (0 : ℝ) ≤ 1 / 2) hxM
    rw [← hY] at hdb
    have hCY : 0 ≤ C₁ * Y := mul_nonneg hC₁ hY0
    have hds : 0 ≤ β * ((d : ℝ) - s) := mul_nonneg hβ.le (by linarith)
    have hb1 := three_rpow_neg_triadicScale_le hε hε1 hds
    have hb2 := three_rpow_neg_triadicScale_le hε hε1 hs.le
    have hrb' : C * ((3 : ℝ) ^ (-((triadicScale ε : ℝ) * (β * ((d : ℝ) - s)))) +
        (3 : ℝ) ^ (-((triadicScale ε : ℝ) * s)) * X a) ≤
        C * (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hb1 ?_) hC.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hb2 (hX0 a)
    have hfin := (hdb.trans hrb).trans hrb'
    have hsq : (C₁ * (M * Y)) ^ 2 = M ^ 2 * (C₁ ^ 2 * Y ^ 2) := by ring
    rw [hsq]
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith [mul_le_mul_of_nonneg_left hfin hM2, mul_nonneg hM2 hCY]
  calc _ ≤ ENNReal.ofReal (C₁ * (M * Y)) ^ 2 + ENNReal.ofReal (C₁ * (M * Y)) ^ 2 +
        ENNReal.ofReal (C₁ * (M * Y)) ^ 2 :=
        add_le_add (add_le_add (pow_le_pow_left₀ zero_le h1 2) (pow_le_pow_left₀ zero_le h2 2))
          (pow_le_pow_left₀ zero_le h3 2)
    _ = ENNReal.ofReal (3 * (C₁ * (M * Y)) ^ 2) := by
        rw [← ENNReal.ofReal_pow hB0, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end QSH
