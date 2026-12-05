import QuantitativeStochasticHomogenization.AppC.InteriorCaccioppoli
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import EllipticRegularity.DeGiorgi.DeGiorgiHolderProof
import EllipticRegularity.Holder.PlanarHolderProof
import EllipticRegularity.DeGiorgi.OneStep.Sob
import EllipticRegularity.DeGiorgi.Holder.Scaling

/-!
# The interior Hölder estimate on a ball

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of (11.75): the De Giorgi–Nash–Moser estimate on a ball `B_r(x₀)`.

If `u ∈ H¹(B_r(x₀))` solves `∇ · (a ∇u) = 0` in `B_r(x₀)` for a coefficient field `a` with
ellipticity contrast `Λ`, then `u` has a representative `v` on `B_{r/2}(x₀)` with
`|v| ≤ C ‖u‖_{L̲²(B_r(x₀))}` and
`|v(x) - v(y)| ≤ C (|x - y| / r)^β ‖u‖_{L̲²(B_r(x₀))}`, where `β ∈ (0, 1]` and `C` depend
only on `d` and `Λ`.

The estimate on the unit ball is the De Giorgi theorem for `d ≥ 3` and the planar Hölder
theorem for `d = 2`, both from the elliptic regularity library. The general ball is obtained by
the change of variables `y ↦ x₀ + r y`, which maps the weak equation on `B_r(x₀)` to the weak
equation for the coefficient field `a(x₀ + r ·)` on the unit ball.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Hölder estimate on the unit ball, in the form provided by the elliptic regularity library:
a representative `v` of a solution on `B_{1/2}` with `‖v‖_∞ ≤ M₀`, Hölder seminorm at most `M₁`
for the exponent `α`, and `M₀ + M₁ ≤ K ‖u‖_{L²(B₁)}`. -/
private def UnitBallHolder (d : ℕ) (Λ α K : ℝ) : Prop :=
  ∀ a : PDE.CoeffField d,
    (∀ i j : Fin d, AEMeasurable (fun x => a x i j)
      (PDE.volumeOn (PDE.euclideanBall (0 : Vec d) 1))) →
    (∀ x ∈ PDE.euclideanBall (0 : Vec d) 1, PDE.IsEllipticMatrix 1 Λ (a x)) →
    ∀ u : PDE.H1Function (PDE.euclideanBall (0 : Vec d) 1),
      PDE.IsWeakDivergenceFormSolutionOn a (PDE.euclideanBall (0 : Vec d) 1) u
        (0 : Vec d → ℝ) 0 →
      ∃ (v : Vec d → ℝ) (M₀ M₁ : ℝ),
        v =ᵐ[PDE.volumeOn (PDE.euclideanBall (0 : Vec d) (1 / 2))] u.toFun ∧
        0 ≤ M₀ ∧ 0 ≤ M₁ ∧ (∀ x ∈ PDE.euclideanBall (0 : Vec d) (1 / 2), |v x| ≤ M₀) ∧
        PDE.EuclideanHolderSeminormLE (PDE.euclideanBall (0 : Vec d) (1 / 2)) v α M₁ ∧
        M₀ + M₁ ≤ K * Real.sqrt (∫ x in PDE.euclideanBall (0 : Vec d) 1, u.toFun x ^ 2)

private theorem euclideanNorm_eq_vecEuclideanNorm' (x : Vec d) :
    euclideanNorm x = PDE.vecEuclideanNorm x :=
  rfl

/-- The `L²` norm of the rescaled function `y ↦ u (r y + x₀)` on the unit ball is
`√ω` times the normalized `L²` norm of `u` on `B_r(x₀)`, where `ω` is the volume of the unit
ball. -/
private theorem sqrt_setIntegral_comp_affine {r : ℝ} (hr : 0 < r) (x₀ : Vec d) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (PDE.euclideanBall x₀ r)))
    (hu' : MemLp (fun y => u (r • y + x₀)) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1))) :
    Real.sqrt (∫ y in PDE.euclideanBall (0 : Vec d) 1, u (r • y + x₀) ^ 2) =
      Real.sqrt (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal *
        scalarRms volume (PDE.euclideanBall x₀ r) u := by
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  rw [← hωdef]
  have hscale := PDE.DGNMHolder.eLpNorm_comp_affine_ball hr x₀ 1 u
    (by rw [mul_one]; exact hu.aestronglyMeasurable)
  rw [mul_one] at hscale
  have hE : eLpNorm u 2 (PDE.volumeOn (PDE.euclideanBall x₀ r)) ≠ ⊤ := hu.eLpNorm_ne_top
  have h1 := PDE.DGNMOneStep.eLpNorm_two_eq_ofReal_sqrt hu'
  have h2 := PDE.DGNMOneStep.eLpNorm_two_eq_ofReal_sqrt hu
  have hrd : 0 < (r ^ d)⁻¹ := inv_pos.2 (pow_pos hr d)
  rw [h1, h2, ENNReal.ofReal_rpow_of_nonneg hrd.le (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hrd.le _),
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hrd.le _) (Real.sqrt_nonneg _))] at hscale
  rw [hscale, scalarRms, setAverage_eq, measureReal_def,
    PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos x₀ hr, ← hωdef, smul_eq_mul,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hrd.le, ← Real.sqrt_mul hω.le]
  congr 1
  field_simp

/-- The Hölder estimate on a ball, from the Hölder estimate on the unit ball. -/
private theorem exists_ball_holder_of_unit {Λ α K : ℝ} (hΛ : 1 ≤ Λ) (hK : 0 < K)
    (hunit : UnitBallHolder d Λ α K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (r : ℝ), 0 < r →
    ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball x₀ r) u g →
      HasWeakDivergence (ball x₀ r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ (r / 2) → v x = u x) ∧
        (∀ x ∈ ball x₀ (r / 2), |v x| ≤ C * scalarRms volume (ball x₀ r) u) ∧
        ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
          |v x - v y| ≤ C * (euclideanNorm (x - y) / r) ^ α * scalarRms volume (ball x₀ r) u := by
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  refine ⟨K * Real.sqrt ω, by positivity, ?_⟩
  intro a x₀ r hr u g hH hdiv
  have hr2 : 0 < r / 2 := by linarith
  have hUe : ball x₀ r = PDE.euclideanBall x₀ r := ball_eq_euclideanBall x₀ hr
  have hUm : MeasurableSet (ball x₀ r) := measurableSet_ball x₀ r
  have hUo : IsOpen (ball x₀ r) := hUe ▸ PDE.isOpen_euclideanBall x₀ r
  have hball : PDE.euclideanBall x₀ r ⊆ ball x₀ r := hUe.ge
  have hdiv' : HasWeakDivergence (ball x₀ r)
      (fun x => (a x).mulVec (g x) + (0 : Vec d → Vec d) x) (fun x => -(0 : Vec d → ℝ) x) := by
    simpa using hdiv
  have hgi : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball x₀ r)) :=
    fun i => hH.2.1.eval i
  have hsol := isWeakDivergenceFormSolutionOn_toH1FunctionOn hΛ a hUm hH.1 hgi hH.2.2
    (f := 0) (F := 0) MemLp.zero (fun i => by simp) hdiv'
  have hsolB := PDE.DGNM.solutionOn_blowUp hUo hsol x₀ hr hball
  have hmeas : ∀ i j : Fin d, AEMeasurable
      (fun y => PDE.DGNM.blowUpCoeff (ellipticFieldOf a) x₀ r y i j)
      (PDE.volumeOn (PDE.euclideanBall (0 : Vec d) 1)) :=
    PDE.DGNM.blowUpCoeff_aemeasurable (U := ball x₀ r)
      (fun i j => (measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_ellipticFieldOf a) i)
        j).aemeasurable) x₀ hr hball
  have hell := PDE.DGNM.blowUpCoeff_elliptic (U := ball x₀ r)
    (fun x _ => isEllipticMatrix_ellipticFieldOf hΛ a x) x₀ hr hball
  obtain ⟨v', M₀, M₁, hae, hM₀, hM₁, hbd, hHold, hnorm⟩ := hunit _ hmeas hell _ hsolB
  have hu : MemLp u 2 (volume.restrict (PDE.euclideanBall x₀ r)) := hUe ▸ hH.1
  have hrms : scalarRms volume (ball x₀ r) u = scalarRms volume (PDE.euclideanBall x₀ r) u := by
    rw [hUe]
  have key := sqrt_setIntegral_comp_affine hr x₀ hu
    (PDE.DGNM.blowUp (toH1FunctionOn hH.1 hgi hH.2.2) x₀ hr hball).memL2
  rw [← hωdef] at key
  have hnorm' : M₀ + M₁ ≤ K * (Real.sqrt ω * scalarRms volume (ball x₀ r) u) := by
    refine hnorm.trans (le_of_eq ?_)
    rw [hrms]
    exact congrArg (K * ·) key
  set v : Vec d → ℝ := fun x => v' (r⁻¹ • (x - x₀)) with hv
  have hmem : ∀ x ∈ ball x₀ (r / 2),
      r⁻¹ • (x - x₀) ∈ PDE.euclideanBall (0 : Vec d) (1 / 2) := by
    intro x hx
    rw [ball_eq_euclideanBall x₀ hr2] at hx
    refine (PDE.DGNM.affineScale_mem_euclideanBall_iff x₀ hr (1 / 2) _).1 ?_
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel, show r * (1 / 2) = r / 2 by ring]
    exact hx
  refine ⟨v, ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ y ∂PDE.volumeOn (PDE.euclideanBall (0 : Vec d) (1 / 2)),
        v (r • y + x₀) = u (r • y + x₀) := by
      filter_upwards [hae] with y hy
      simp only [hv, add_sub_cancel_right, inv_smul_smul₀ hr.ne']
      exact hy
    have h2 := (PDE.DGNMHolder.ae_affine_ball_iff hr x₀ (1 / 2) (fun x => v x = u x)).1 h1
    rw [show r * (1 / 2) = r / 2 by ring] at h2
    rw [ball_eq_euclideanBall x₀ hr2]
    exact (ae_restrict_iff' (PDE.isOpen_euclideanBall x₀ (r / 2)).measurableSet).1 h2
  · intro x hx
    calc |v x| ≤ M₀ := hbd _ (hmem x hx)
      _ ≤ M₀ + M₁ := by linarith
      _ ≤ K * (Real.sqrt ω * scalarRms volume (ball x₀ r) u) := hnorm'
      _ = K * Real.sqrt ω * scalarRms volume (ball x₀ r) u := by ring
  · intro x hx y hy
    have h := hHold _ (hmem x hx) _ (hmem y hy)
    have hxy : r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀) = r⁻¹ • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hxy, ← euclideanNorm_eq_vecEuclideanNorm', euclideanNorm_smul_abs,
      abs_of_pos (inv_pos.2 hr), inv_mul_eq_div] at h
    have ht : 0 ≤ (euclideanNorm (x - y) / r) ^ α :=
      Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le) _
    calc |v x - v y| ≤ M₁ * (euclideanNorm (x - y) / r) ^ α := h
      _ ≤ (M₀ + M₁) * (euclideanNorm (x - y) / r) ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) ht
      _ ≤ K * (Real.sqrt ω * scalarRms volume (ball x₀ r) u) *
          (euclideanNorm (x - y) / r) ^ α := mul_le_mul_of_nonneg_right hnorm' ht
      _ = K * Real.sqrt ω * (euclideanNorm (x - y) / r) ^ α *
          scalarRms volume (ball x₀ r) u := by ring

private theorem mem_euclideanBall_iff_euclideanNorm_lt {z x : Vec d} {T : ℝ} (hT : 0 < T) :
    x ∈ PDE.euclideanBall z T ↔ euclideanNorm (x - z) < T := by
  rw [← ball_eq_euclideanBall z hT]
  rfl

/-- The unit ball estimate for `d ≥ 3`: the De Giorgi theorem. -/
private theorem exists_unitBallHolder_of_three_le (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < K ∧ UnitBallHolder d Λ α K := by
  obtain ⟨C₀, hC₀, h⟩ := PDE.DeGiorgiHolderProof.result d hd
  obtain ⟨α, hα, hα1, -, h'⟩ := h Λ hΛ
  have hK : 0 < C₀ * Λ ^ ((d : ℝ) / 4) :=
    mul_pos hC₀ (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨α, _, hα, hα1, hK, fun a hm he u hsol => ?_⟩
  obtain ⟨v, M₀, M₁, hae, h0, h1, hb, hH, hn⟩ := h' a hm he u hsol
  refine ⟨v, M₀, M₁, hae, h0, h1, hb, hH, ?_⟩
  rw [PDE.DGNMOneStep.eLpNorm_two_eq_ofReal_sqrt u.memL2, ← ENNReal.ofReal_mul hK.le] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (Real.sqrt_nonneg _))).1 hn

/-- The unit ball estimate for `d = 2`: the planar Hölder theorem, with the exponent lowered to
at most `1` on the half ball. -/
private theorem exists_unitBallHolder_two {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < K ∧ UnitBallHolder 2 Λ α K := by
  obtain ⟨C₀, hC₀, h⟩ := PDE.PlanarHolderProof.result
  have hΛ0 : 0 < Λ := by linarith
  have hα₂ : 0 < (C₀ * Λ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (mul_pos hC₀ hΛ0) _
  refine ⟨min ((C₀ * Λ) ^ (-(1 / 2 : ℝ))) 1, C₀ * Real.sqrt Λ, lt_min hα₂ one_pos,
    min_le_right _ _, mul_pos hC₀ (Real.sqrt_pos.2 hΛ0), fun a hm he u hsol => ?_⟩
  obtain ⟨v, hae, M, H, hM, hHold, hMH⟩ := h Λ a hm he u hsol
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h0mem : (0 : Vec 2) ∈ PDE.euclideanBall (0 : Vec 2) (1 / 2) := by
    rw [mem_euclideanBall_iff_euclideanNorm_lt hhalf]
    simp [euclideanNorm, euclideanSq, dot]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0mem)
  have hunit : euclideanNorm (unitVector (0 : Fin 2)) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  have hy : euclideanNorm ((1 / 4 : ℝ) • unitVector (0 : Fin 2)) = 1 / 4 := by
    rw [euclideanNorm_smul_abs, abs_of_pos (by norm_num), hunit, mul_one]
  have hymem : (1 / 4 : ℝ) • unitVector (0 : Fin 2) ∈ PDE.euclideanBall (0 : Vec 2) (1 / 2) := by
    rw [mem_euclideanBall_iff_euclideanNorm_lt hhalf, sub_zero, hy]
    norm_num
  have hH0 : 0 ≤ H := by
    by_contra hneg
    push Not at hneg
    have h1 := hHold 0 h0mem _ hymem
    have h2 : (0 : Vec 2) - (1 / 4 : ℝ) • unitVector (0 : Fin 2) =
        (-1 : ℝ) • ((1 / 4 : ℝ) • unitVector (0 : Fin 2)) := by
      rw [neg_one_smul, zero_sub]
    rw [← euclideanNorm_eq_vecEuclideanNorm', h2, euclideanNorm_smul_abs, hy, abs_neg,
      abs_one, one_mul] at h1
    have h3 : 0 < (1 / 4 : ℝ) ^ (C₀ * Λ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [abs_nonneg (v 0 - v ((1 / 4 : ℝ) • unitVector (0 : Fin 2))),
      mul_neg_of_neg_of_pos hneg h3]
  have hlt : ∀ x ∈ PDE.euclideanBall (0 : Vec 2) (1 / 2), euclideanNorm x < 1 / 2 := by
    intro x hx
    rw [mem_euclideanBall_iff_euclideanNorm_lt hhalf, sub_zero] at hx
    exact hx
  refine ⟨v, M, H, hae, hM0, hH0, hM, ?_, hMH⟩
  intro x hx y hy'
  have hxy : euclideanNorm (x - y) ≤ 1 := by
    have h1 := euclideanNorm_add_le x ((-1 : ℝ) • y)
    rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h1
    linarith [hlt x hx, hlt y hy']
  have ht0 : 0 ≤ PDE.vecEuclideanNorm (x - y) := Real.sqrt_nonneg _
  have ht1 : PDE.vecEuclideanNorm (x - y) ≤ 1 := hxy
  have hpow := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (le_min hα₂.le zero_le_one)
    (min_le_left ((C₀ * Λ) ^ (-(1 / 2 : ℝ))) 1)
  exact (hHold x hx y hy').trans (mul_le_mul_of_nonneg_left hpow hH0)

/-- **Interior Hölder estimate on a ball** (De Giorgi–Nash–Moser). A solution `u ∈ H¹(B_r(x₀))`
of `∇ · (a ∇u) = 0` has a representative `v` on `B_{r/2}(x₀)` with
`|v| ≤ C ‖u‖_{L̲²(B_r(x₀))}` and
`|v(x) - v(y)| ≤ C (|x - y| / r)^β ‖u‖_{L̲²(B_r(x₀))}`, where `β ∈ (0, 1]` and `C` depend only on
`d` and `Λ`. -/
theorem exists_ball_holder (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ β C : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < C ∧
    ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (r : ℝ), 0 < r →
    ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball x₀ r) u g →
      HasWeakDivergence (ball x₀ r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ (r / 2) → v x = u x) ∧
        (∀ x ∈ ball x₀ (r / 2), |v x| ≤ C * scalarRms volume (ball x₀ r) u) ∧
        ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
          |v x - v y| ≤ C * (euclideanNorm (x - y) / r) ^ β * scalarRms volume (ball x₀ r) u := by
  obtain ⟨α, K, hα, hα1, hK, hunit⟩ : ∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < K ∧
      UnitBallHolder d Λ α K := by
    rcases hd.eq_or_lt with rfl | h3
    · exact exists_unitBallHolder_two hΛ
    · exact exists_unitBallHolder_of_three_le h3 hΛ
  obtain ⟨C, hC, h⟩ := exists_ball_holder_of_unit hΛ hK hunit
  exact ⟨α, C, hα, hα1, hC, h⟩

end QSH
