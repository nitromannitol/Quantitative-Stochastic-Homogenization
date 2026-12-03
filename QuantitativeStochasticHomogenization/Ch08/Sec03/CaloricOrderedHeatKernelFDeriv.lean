import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricHeatKernelTimeDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelTime

/-!
# Joint derivatives of ordered heat kernel derivatives

At positive times, the joint derivative of an ordered spatial derivative has the
expected time and spatial components.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Ordered heat kernel derivatives have a joint Fréchet derivative at positive times. -/
theorem hasFDerivAt_heatKernelDeriv {t : ℝ} (ht : 0 < t)
    (l : List (Fin d)) (z : Vec d) :
    HasFDerivAt (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2)
      (fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z)) (t, z) := by
  have hopen : IsOpen {p : ℝ × Vec d | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h := (contDiffOn_heatKernelDeriv l).contDiffAt
    (hopen.mem_nhds (show (0 : ℝ) < (t, z).1 from ht))
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- The time component of the joint derivative is the sum of the second spatial derivatives. -/
theorem fderiv_heatKernelDeriv_time {t : ℝ} (ht : 0 < t)
    (l : List (Fin d)) (z : Vec d) :
    fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z) (1, 0) =
      ∑ i : Fin d, heatKernelDeriv t (l ++ [i, i]) z := by
  have hpair : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × Vec d)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have h := (hasFDerivAt_heatKernelDeriv ht l z).comp_hasDerivAt hpair
  have htime : HasDerivAt (fun s => heatKernelDeriv s l z)
      (fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z) (1, 0)) t := by
    simpa only [Function.comp_def] using h
  exact htime.unique (hasDerivAt_heatKernelDeriv_time ht l z)

/-- The spatial components of the joint derivative are the ordered coordinate derivatives. -/
theorem fderiv_heatKernelDeriv_space {t : ℝ} (ht : 0 < t)
    (l : List (Fin d)) (z : Vec d) (i : Fin d) :
    fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z)
        (0, unitVector i) = heatKernelDeriv t (i :: l) z := by
  have hpair : HasFDerivAt (fun x : Vec d => ((t, x) : ℝ × Vec d))
      ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have h := ((hasFDerivAt_heatKernelDeriv ht l z).comp z hpair).fderiv
  change fderiv ℝ (fun x => heatKernelDeriv t l x) z =
    (fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z)).comp
      ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))) at h
  change fderiv ℝ (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2) (t, z)
      (0, unitVector i) = fderiv ℝ (fun x => heatKernelDeriv t l x) z (unitVector i)
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]

end QSH
