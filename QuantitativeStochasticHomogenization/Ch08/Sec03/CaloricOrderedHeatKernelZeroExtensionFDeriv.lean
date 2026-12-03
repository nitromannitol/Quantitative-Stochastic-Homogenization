import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtension
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelFDeriv

/-!
# Derivative of the ordered heat kernel zero extension

The joint derivative of an ordered heat kernel derivative, extended by zero at
nonpositive times, has the expected time and spatial components away from the
space-time origin.
-/

open Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The joint derivative of the zero-extended ordered heat kernel derivative. -/
def heatKernelDerivZeroExtensionFDeriv (l : List (Fin d)) (p : ℝ × Vec d) :
    (ℝ × Vec d) →L[ℝ] ℝ :=
  (∑ i : Fin d, heatKernelDerivZeroExtension (l ++ [i, i]) p) •
      ContinuousLinearMap.fst ℝ ℝ (Vec d) +
    ∑ i : Fin d, heatKernelDerivZeroExtension (i :: l) p •
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec d))

/-- The derivative applied to a time and space direction. -/
theorem heatKernelDerivZeroExtensionFDeriv_apply (l : List (Fin d))
    (p q : ℝ × Vec d) :
    heatKernelDerivZeroExtensionFDeriv l p q =
      q.1 * (∑ i : Fin d, heatKernelDerivZeroExtension (l ++ [i, i]) p) +
        ∑ i : Fin d, q.2 i * heatKernelDerivZeroExtension (i :: l) p := by
  simp [heatKernelDerivZeroExtensionFDeriv, mul_comm]

private theorem heatKernelDerivZeroExtensionFDeriv_eq_zero (l : List (Fin d))
    (p : ℝ × Vec d) (hp : p.1 ≤ 0) :
    heatKernelDerivZeroExtensionFDeriv l p = 0 := by
  apply ContinuousLinearMap.ext
  intro q
  simp [heatKernelDerivZeroExtensionFDeriv_apply,
    heatKernelDerivZeroExtension_of_nonpos, hp]

/-- At positive times the joint derivative is determined by its coordinate derivatives. -/
theorem hasFDerivAt_heatKernelDerivZeroExtension_of_pos {t : ℝ} (ht : 0 < t)
    (l : List (Fin d)) (z : Vec d) :
    HasFDerivAt (heatKernelDerivZeroExtension l)
      (heatKernelDerivZeroExtensionFDeriv l (t, z)) (t, z) := by
  let L := fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z)
  have hL : L = heatKernelDerivZeroExtensionFDeriv l (t, z) := by
    apply ContinuousLinearMap.ext
    intro q
    have hq : q.2 = ∑ i : Fin d, q.2 i • unitVector i := by
      funext j
      simp [unitVector, Pi.single_apply]
    have hspace : L (0, q.2) = ∑ i : Fin d, q.2 i * L (0, unitVector i) := by
      have hsum : (0, q.2) = ∑ i : Fin d, q.2 i • ((0, unitVector i) : ℝ × Vec d) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simpa [Prod.snd_sum] using hq
      rw [hsum, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hpair : q = q.1 • ((1, 0) : ℝ × Vec d) + (0, q.2) := by
      apply Prod.ext <;> simp
    calc
      L q = q.1 * L (1, 0) + L (0, q.2) := by
        conv_lhs => rw [hpair]
        simp only [map_add, map_smul, smul_eq_mul]
      _ = q.1 * (∑ i : Fin d, heatKernelDeriv t (l ++ [i, i]) z) +
          ∑ i : Fin d, q.2 i * heatKernelDeriv t (i :: l) z := by
        rw [hspace]
        simp only [L, fderiv_heatKernelDeriv_time ht l z, fderiv_heatKernelDeriv_space ht l z]
      _ = heatKernelDerivZeroExtensionFDeriv l (t, z) q := by
        rw [heatKernelDerivZeroExtensionFDeriv_apply]
        simp only [heatKernelDerivZeroExtension, ht, ite_true]
  have hev : heatKernelDerivZeroExtension l =ᶠ[𝓝 (t, z)]
      (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) := by
    have hn : {p : ℝ × Vec d | 0 < p.1} ∈ 𝓝 (t, z) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    filter_upwards [hn] with p hp
    exact heatKernelDerivZeroExtension_of_pos l p hp
  rw [← hL]
  exact (hasFDerivAt_heatKernelDeriv ht l z).congr_of_eventuallyEq hev

/-- At negative times the ordered zero extension has zero derivative. -/
theorem hasFDerivAt_heatKernelDerivZeroExtension_of_neg {t : ℝ} (ht : t < 0)
    (l : List (Fin d)) (z : Vec d) :
    HasFDerivAt (heatKernelDerivZeroExtension l)
      (heatKernelDerivZeroExtensionFDeriv l (t, z)) (t, z) := by
  rw [heatKernelDerivZeroExtensionFDeriv_eq_zero l (t, z) (le_of_lt ht)]
  have hev : heatKernelDerivZeroExtension l =ᶠ[𝓝 (t, z)] (fun _ => 0) := by
    have hn : {p : ℝ × Vec d | p.1 < 0} ∈ 𝓝 (t, z) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    filter_upwards [hn] with p hp
    exact heatKernelDerivZeroExtension_of_nonpos l p (le_of_lt hp)
  exact (hasFDerivAt_const (0 : ℝ) (t, z)).congr_of_eventuallyEq hev

/-- The joint derivative formula holds away from the space-time origin. -/
theorem hasFDerivAt_heatKernelDerivZeroExtension (l : List (Fin d))
    (t : ℝ) (z : Vec d) (h : 0 < t ∨ t < 0 ∨ 0 < euclideanNorm z) :
    HasFDerivAt (heatKernelDerivZeroExtension l)
      (heatKernelDerivZeroExtensionFDeriv l (t, z)) (t, z) := by
  rcases h with ht | ht | hz
  · exact hasFDerivAt_heatKernelDerivZeroExtension_of_pos ht l z
  · exact hasFDerivAt_heatKernelDerivZeroExtension_of_neg ht l z
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · exact hasFDerivAt_heatKernelDerivZeroExtension_of_neg ht l z
    · subst t
      rw [heatKernelDerivZeroExtensionFDeriv_eq_zero l (0, z) (le_refl 0)]
      exact hasFDerivAt_heatKernelDerivZeroExtension_zero l hz
    · exact hasFDerivAt_heatKernelDerivZeroExtension_of_pos ht l z

end QSH
