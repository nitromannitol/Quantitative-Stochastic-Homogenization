import QuantitativeStochasticHomogenization.AppB.DirichletGradient
import QuantitativeStochasticHomogenization.AppB.LipschitzDirichlet
import QuantitativeStochasticHomogenization.AppB.KadlecApproximationChart
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Uniqueness at and above exponent two

In a bounded set, convergence of supported tests in the W¹ᵖ norm
implies convergence in the W¹² norm for p ≥ 2. This allows the use
of the homogeneous Dirichlet uniqueness theorem.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {u v : Vec d → ℝ} {g G F : Vec d → Vec d} {p : ℝ}

theorem norm_lower_exponent {q s : ℝ≥0∞} (hs : s ≤ q)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hg : AEStronglyMeasurable g (volume.restrict U)) :
    w1pNorm U s u g ≤ w1pNorm U q u g * volume U ^ (1 / s.toReal - 1 / q.toReal) := by
  have h (f : Vec d → ℝ) (hf : AEStronglyMeasurable f (volume.restrict U)) :
      eLpNorm f s (volume.restrict U) ≤
      eLpNorm f q (volume.restrict U) * volume U ^ (1 / s.toReal - 1 / q.toReal) := by
    simpa only [Measure.restrict_apply_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs hf
  unfold w1pNorm
  rw [add_mul, Finset.sum_mul]
  exact add_le_add (h u hu)
    (Finset.sum_le_sum fun i _ => h _ ((continuous_apply i).comp_aestronglyMeasurable hg))

theorem down_two (ht : volume U ≠ ⊤) (hp : 2 ≤ p)
    (hu : IsW01p U (ENNReal.ofReal p) u g) : IsW01p U 2 u g := by
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using ht.lt_top⟩
  have h2 := two_le_exponent hp
  obtain ⟨φ,hφ,hlim⟩ := hu.2
  refine ⟨⟨hu.1.1.mono_exponent h2, hu.1.2.1.mono_exponent h2, hu.1.2.2⟩,φ,hφ,?_⟩
  have hn : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), ENNReal.toReal_ofNat]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp)
  have h := ENNReal.Tendsto.mul_const hlim (Or.inr (ENNReal.rpow_ne_top_of_nonneg hn ht))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => norm_lower_exponent h2 ?_ ?_
  · exact (hφ n).1.continuous.aestronglyMeasurable.sub hu.1.1.aestronglyMeasurable
  exact (continuous_gradient_of_contDiff ((hφ n).1.of_le (by exact_mod_cast le_top))).aestronglyMeasurable.sub
    hu.1.2.1.aestronglyMeasurable

theorem unique_two [NeZero d] (hb : Bornology.IsBounded U) (hv : H01 U v G) (hu : H01 U u g)
    (hv' : ∀ φ : PDE.WeakTestFunction U, (∫ x in U, dot (G x) (gradient φ.toFun x)) =
      ∫ x in U, dot (F x) (gradient φ.toFun x))
    (hu' : ∀ φ : PDE.WeakTestFunction U, (∫ x in U, dot (g x) (gradient φ.toFun x)) =
      ∫ x in U, dot (F x) (gradient φ.toFun x)) :
    v =ᵐ[volume.restrict U] u ∧ G =ᵐ[volume.restrict U] g := by
  have hI : IsSymmetricEllipticField 1 (fun _ : Vec d => (1 : Mat d)) := by
    refine ⟨fun _ _ => aestronglyMeasurable_const, fun _ => Matrix.transpose_one, ?_⟩
    intro x ξ
    rw [Matrix.one_mulVec, one_mul]
    exact ⟨le_rfl,le_rfl⟩
  have hw := hv.sub hu
  have hd : HasWeakDivergence U (fun x => (1 : Mat d).mulVec (G x - g x)) (fun _ => 0) := by
    simp only [Matrix.one_mulVec]
    refine ⟨fun i => (hw.2.2.1 i).2.1, (locallyIntegrable_const _).locallyIntegrableOn _, ?_⟩
    intro φ hφ
    let ψ : PDE.WeakTestFunction U := ⟨φ,hφ.1,hφ.2.1,hφ.2.2⟩
    have he : (∫ x in U, dot (G x) (gradient φ x)) =
        ∫ x in U, dot (g x) (gradient φ x) := (hv' ψ).trans (hu' ψ).symm
    have hs (x : Vec d) : dot (G x - g x) (gradient φ x) =
        dot (G x) (gradient φ x) - dot (g x) (gradient φ x) := by
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    simp_rw [hs]
    rw [integral_sub (integrable_dot_of_memLp_two hv.2.1 hφ.h01.2.1)
      (integrable_dot_of_memLp_two hu.2.1 hφ.h01.2.1), he]
    simp
  obtain ⟨hw0,hG0⟩ := LipschitzDirichlet.ae_eq_zero_of_H01_of_hasWeakDivergence hb hI hw hd
  exact ⟨hw0.mono fun _ hx => sub_eq_zero.mp hx, hG0.mono fun _ hx => sub_eq_zero.mp hx⟩

end QSH.Dirichlet
