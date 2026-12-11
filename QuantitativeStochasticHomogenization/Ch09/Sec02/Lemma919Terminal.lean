import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Duhamel
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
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

end Lemma919

end QSH
