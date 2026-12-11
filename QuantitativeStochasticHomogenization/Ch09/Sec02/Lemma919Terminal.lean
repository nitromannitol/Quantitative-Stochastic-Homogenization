import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Duhamel
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import EllipticRegularity.Parabolic.Energy.Slab

/-!
# Lemma 9.19, setup (seventh part): the flux of `K̄` against `∇P`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23716-23718: "Since K̄(·) is independent of
t′ and ∇z · a∇z K̄(z) = 0 by the equation for the first-order correctors, we have that ...". In the
weak form of `lemma_9_19_statement` the term of `K̄` in the integrand of (9.84) for `K̃` is
`(1 − τ(t′)) ∫ a(z)∇K̄(z) · ∇zP(t + s − t′, x, z) dz`, and the book's sentence says that it vanishes.

Filled gap (c95g): the corrector equation `∇ · a(e_k + ∇φ_{e_k}) = 0` (`Corrector.harmonic`) is
tested only against smooth compactly supported functions, and `P(r, x, ·)` is neither. The
identity `∫ a∇K̄ · ∇zP(r, x, z) dz = 0` is obtained here from the corrector equation tested against
the cut-offs `χ(·/R)P(r, x, ·)` and `R → ∞` (`integral_mul_dot_grad_eq_neg`), which needs
* `∇zP(r, x, ·) ∈ L²_loc`: this holds for almost every `r > 0`, from the `H¹_par` membership of
  `P(·, x, ·)` on cylinders (`IsParabolicGreenFunction.solves_snd`) and Fubini
  (`ae_memLp_greenGradY_slice`); so the identity is proved for almost every `t′`, which is all
  that the time integral of (9.84) sees;
* the integrability of `a∇K̄ · ∇zP(r, x, ·)` (the conclusion of b20 for the coefficients of `K̄`)
  and of `P(r, x, ·) a∇K̄` (the Gaussian bound (E.7) and the Gaussian integrability of the
  gradients of the correctors, `HeatCalculusData.integrable_grad`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **The slices of `∇_yP(·, x, ·)` are in `L²_loc`** for almost every time `r > 0`: Fubini on the
cylinders `B_{n+1} × [1/(m+2), m+2]`, where `P(·, x, ·)` is in `H¹_par` (E.2). -/
theorem ae_memLp_greenGradY_slice {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) (x : Vec d) :
    ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → ∀ n : ℕ, ∀ i : Fin d,
      MemLp (fun z => DyG r x z i) 2 (volume.restrict (ball (0 : Vec d) ((n : ℝ) + 1))) := by
  have key : ∀ n m : ℕ, ∀ i : Fin d, ∀ᵐ r ∂(volume : Measure ℝ),
      r ∈ Icc ((m : ℝ) + 2)⁻¹ ((m : ℝ) + 2) →
      MemLp (fun z => DyG r x z i) 2 (volume.restrict (ball (0 : Vec d) ((n : ℝ) + 1))) := by
    intro n m i
    have h0 : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
    have h01 : ((m : ℝ) + 2)⁻¹ < (m : ℝ) + 2 := by
      have h2 : (1 : ℝ) < (m : ℝ) + 2 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
      exact (inv_lt_one_of_one_lt₀ h2).trans h2
    obtain ⟨u, hu, -⟩ := hG.solves_snd x ((n : ℝ) + 1) (by positivity) ((m : ℝ) + 2)⁻¹
      ((m : ℝ) + 2) h0 h01
    have hbm : MeasurableSet (ball (0 : Vec d) ((n : ℝ) + 1)) := measurableSet_ball _ _
    have h := PDE.Parabolic.Energy.ae_slice_memLp hbm (u.gradMemL2 i)
    rw [ae_restrict_iff' measurableSet_Icc] at h
    filter_upwards [h] with r hr hrI
    have h1 := hr hrI
    have heq : (ball (0 : Vec d) ((n : ℝ) + 1)).indicator (fun y => u.grad (y, r) i) =
        (ball (0 : Vec d) ((n : ℝ) + 1)).indicator (fun y => DyG r x y i) := by
      refine indicator_congr fun y hy => ?_
      exact congrFun (hu (y, r) ⟨hy, hrI⟩).2 i
    rw [heq, memLp_indicator_iff_restrict hbm] at h1
    exact h1
  have hall := ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun i => key n m i
  filter_upwards [hall] with r hr hr0 n i
  obtain ⟨m, hm⟩ := exists_nat_ge (max r r⁻¹)
  refine hr n m i ⟨?_, ?_⟩
  · have h1 : r⁻¹ ≤ (m : ℝ) + 2 := by linarith [le_max_right r r⁻¹]
    calc ((m : ℝ) + 2)⁻¹ ≤ (r⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hr0) h1
      _ = r := inv_inv r
  · linarith [le_max_left r r⁻¹]

/-- **Filled gap (c95g): a divergence-free field against `∇_yP`**. Let `q` be weakly
divergence-free in `ℝ^d` and in `L²_loc` (the flux `a∇K̄` of `K̄`, by the equation for the
first-order correctors). For almost every `r > 0`: if `q · ∇_yP(r, x, ·)` and `P(r, x, ·) q` are
integrable, then `∫ q(z) · ∇_yP(r, x, z) dz = 0`. The corrector equation is tested against the
cut-offs `χ(·/R) P(r, x, ·)` (`integral_mul_dot_grad_eq_neg` with `Φ ≡ 1`); the slice
`∇_yP(r, x, ·)` is in `L²_loc` for almost every `r` (`ae_memLp_greenGradY_slice`). -/
theorem ae_integral_flux_greenGradY_eq_zero {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG)
    (hslice : ∀ r : ℝ, 0 < r → ∀ x : Vec d, HasWeakGradient univ (G r x) (DyG r x))
    (x : Vec d) {q : Vec d → Vec d} (hq : HasWeakDivergence univ q (fun _ => 0))
    (hqL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun z => q z i) 2 (volume.restrict (ball 0 R))) :
    ∀ᵐ r ∂(volume : Measure ℝ), 0 < r →
      Integrable (fun z => dot (q z) (DyG r x z)) →
      (∀ k, Integrable fun z => G r x z * q z k) →
      ∫ z, dot (q z) (DyG r x z) = 0 := by
  filter_upwards [ae_memLp_greenGradY_slice hG x] with r hr hr0 hA hF'
  have hgL : ∀ R : ℝ, 0 < R → ∀ i,
      MemLp (fun z => DyG r x z i) 2 (volume.restrict (ball 0 R)) := by
    intro R _ i
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hsub : ball (0 : Vec d) R ⊆ ball (0 : Vec d) ((n : ℝ) + 1) := fun z hz => by
      have hz' : euclideanNorm (z - 0) < R := hz
      show euclideanNorm (z - 0) < (n : ℝ) + 1
      linarith
    exact (hr hr0 n i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg0 : ∀ z, gradient (fun _ : Vec d => (1 : ℝ)) z = 0 := fun z => by
    funext i
    simp [gradient, coordinateDerivative]
  have h := integral_mul_dot_grad_eq_neg hq hqL (hslice r hr0 x)
    (fun R _ => memLp_ball_of_continuous (Lemma918Bridges.green_continuous_snd hG hr0 x) R) hgL
    (Φ := fun _ => (1 : ℝ)) contDiff_const (by simpa using hA)
    (by simp only [hg0]; simp [dot])
    (fun k => by simpa using hF' k)
  simpa [hg0, dot] using h

/-! ## The flux `a∇K̄` -/

section TerminalFlux

variable (Dφ : Fin d → Vec d → Vec d)

theorem sum_smul_unitVector_919 (v : Vec d) : ∑ i, v i • unitVector i = v := by
  funext j
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

/-- **`∇K̄ = ∑_k ∂_{x_k}Q(T, x, y)(e_k + ∇φ_{e_k})`**: the gradient of the two-scale function of the
coefficients of `K̄` (`terminalExpansion`). -/
theorem terminalGrad_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (T : ℝ) (x y : Vec d) (t' : ℝ) (z : Vec d) :
    twoScaleClassGrad (fun _ => terminalCoeffA A G φ T x y)
        (fun k _ => terminalCoeffB A G T x y k) φ Dφ t' z =
      ∑ k, terminalCoeffB A G T x y k x • (unitVector k + Dφ k z) := by
  have hA : gradient (terminalCoeffA A G φ T x y) z =
      gradient (fun x' => firstMomentHeatKernel A G T x' y) x := by
    exact gradient_affine (firstMomentHeatKernel A G T x y -
      ∑ k, correctorHeatAverage (φ k) T y * terminalCoeffB A G T x y k x) _ x z
  have hB : ∀ k, gradient (terminalCoeffB A G T x y k) z = 0 := fun k => by
    have e : terminalCoeffB A G T x y k = fun _ => terminalCoeffB A G T x y k x := rfl
    funext i
    rw [e]
    simp [gradient, coordinateDerivative]
  simp only [twoScaleClassGrad, hA, hB, smul_zero, zero_add, smul_add, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [← sum_smul_unitVector_919
    (gradient (fun x' => firstMomentHeatKernel A G T x' y) x)]
  rfl

/-- **`∇ · a∇K̄ = 0`**, AKM.txt 23717 ("by the equation for the first-order correctors"): the
flux `a(∑_k b_k(e_k + ∇φ_{e_k}))` is weakly divergence-free when each `a(e_k + ∇φ_{e_k})` is. -/
theorem hasWeakDivergence_terminalFlux {Λ : ℝ} (a : CoefficientField d Λ) (b : Fin d → ℝ)
    (hharm : ∀ k, HasWeakDivergence univ (fun z => (a z).mulVec (unitVector k + Dφ k z))
      (fun _ => 0)) :
    HasWeakDivergence univ (fun z => (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)))
      (fun _ => 0) := by
  have h := hasWeakDivergence_finset_sum Finset.univ
    (F := fun k z => b k • (a z).mulVec (unitVector k + Dφ k z))
    (fun k _ => by simpa using hasWeakDivergence_const_smul (hharm k) (b k))
  convert h using 1
  funext z
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

/-- The flux `a∇K̄` is in `L²_loc` when the gradients of the potentials are. -/
theorem memLp_terminalFlux {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) (b : Fin d → ℝ)
    (hDφ : ∀ k, ∀ R : ℝ, 0 < R → MemLp (Dφ k) 2 (volume.restrict (ball 0 R)))
    (R : ℝ) (hR : 0 < R) (i : Fin d) :
    MemLp (fun z => (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i) 2
      (volume.restrict (ball 0 R)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
  refine memLp_coefficient_mulVec (g := fun z => ∑ k, b k • (unitVector k + Dφ k z)) hΛ a
    (measurableSet_ball _ _) (fun j => ?_) i
  have hc : ∀ k, MemLp (fun z => Dφ k z j) 2 (volume.restrict (ball (0 : Vec d) R)) := fun k =>
    MemLp.of_le (hDφ k R hR)
      ((continuous_apply j).comp_aestronglyMeasurable (hDφ k R hR).aestronglyMeasurable)
      (Eventually.of_forall fun z => norm_le_pi_norm (Dφ k z) j)
  have h2 : ∀ k, MemLp (fun z => b k * (unitVector k j + Dφ k z j)) 2
      (volume.restrict (ball (0 : Vec d) R)) := fun k => by
    have h1 : MemLp (fun z => unitVector k j + Dφ k z j) 2
        (volume.restrict (ball (0 : Vec d) R)) := (memLp_const (unitVector k j)).add (hc k)
    exact h1.const_mul (b k)
  have h3 := memLp_finsetSum (μ := volume.restrict (ball (0 : Vec d) R)) (p := 2)
    Finset.univ fun k _ => h2 k
  refine h3.ae_eq (Eventually.of_forall fun z => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- **`P(r, x, ·) a∇K̄` is integrable** when `P(r, x, ·)` has a Gaussian bound and the gradients
of the potentials are integrable against Gaussians (`HeatCalculusData.integrable_grad`). -/
theorem integrable_green_mul_terminalFlux {Λ : ℝ} (a : CoefficientField d Λ) (b : Fin d → ℝ)
    {f : Fin d → Vec d → ℝ} (hH : ∀ k, HeatCalculusData (f k) (Dφ k)) (x : Vec d)
    {u : Vec d → ℝ} (hu : Continuous u) {K s : ℝ} (hs : 0 < s)
    (hb : ∀ z, |u z| ≤ K * euclideanHeatKernel s (x - z)) (i : Fin d) :
    Integrable fun z => u z * (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i := by
  set Φ : Vec d → ℝ := fun z => euclideanHeatKernel s (x - z) with hΦ
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z => by
    simp only [hΦ, euclideanHeatKernel]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hΦi : Integrable Φ := integrable_euclideanHeatKernel_sub hs x
  have hgi : ∀ k l, Integrable fun z => Φ z * |Dφ k z l| := fun k l =>
    (hH k).integrable_grad s hs x l
  set H : Vec d → ℝ := fun z => |K| * (Λ * ∑ l, ∑ k, |b k| * (Φ z + Φ z * |Dφ k z l|)) with hH'
  have hHi : Integrable H :=
    ((integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ =>
      (hΦi.add (hgi k l)).const_mul |b k|).const_mul Λ).const_mul |K|
  have hmeasD : ∀ k l, AEStronglyMeasurable (fun z => Dφ k z l) volume := fun k l =>
    (locallyIntegrableOn_univ.1 ((hH k).weak_gradient l).2.1).aestronglyMeasurable
  have hmeasA : ∀ i' l, AEStronglyMeasurable (fun z => a z i' l) volume := fun i' l =>
    (a.locally_integrable i' l).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z => u z * (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i) volume := by
    have e : (fun z => u z * (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i) =
        fun z => u z * ∑ l, a z i l * ∑ k, b k * ((unitVector k : Vec d) l + Dφ k z l) := by
      funext z
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_add]
    rw [e]
    refine hu.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      (hmeasA i l).mul (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add (hmeasD k l))))
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (abs_coefficient_entry_le a 0 i i)
  refine hHi.mono' hmeas (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hq : |(a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i| ≤
      Λ * ∑ l, ∑ k, |b k| * (1 + |Dφ k z l|) := by
    have e : (a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i =
        ∑ l, a z i l * ∑ k, b k * ((unitVector k : Vec d) l + Dφ k z l) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_add]
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (abs_coefficient_entry_le a z i l) ?_ (abs_nonneg _) hΛ0
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    have : |(unitVector k : Vec d) l| ≤ 1 := by
      simp only [unitVector, Pi.single_apply]
      split_ifs <;> simp
    linarith
  have hu' : |u z| ≤ |K| * Φ z := (hb z).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hΦ0 z))
  calc |u z| * |(a z).mulVec (∑ k, b k • (unitVector k + Dφ k z)) i|
      ≤ (|K| * Φ z) * (Λ * ∑ l, ∑ k, |b k| * (1 + |Dφ k z l|)) :=
        mul_le_mul hu' hq (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hΦ0 z))
    _ = H z := by
        simp only [hH', Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end TerminalFlux

end Lemma919

end QSH
