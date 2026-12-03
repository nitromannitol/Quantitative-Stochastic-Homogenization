import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricHeatKernelOneDimensionalTime
import QuantitativeStochasticHomogenization.AppD.HeatEquation
import QuantitativeStochasticHomogenization.AppD.HeatGradientKernel

/-!
# Time derivatives of ordered heat kernel derivatives

At positive times, the time derivative of an ordered spatial derivative is the
sum of the derivatives obtained by appending two matching coordinates.
-/

open Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The positive-time product formula for ordered heat kernel derivatives. -/
theorem heatKernelDeriv_eq_prod {t : ℝ} (ht : 0 < t) (l : List (Fin d)) (z : Vec d) :
    heatKernelDeriv t l z = ∏ i, iteratedDeriv (l.count i) (heatKernel1 t) (z i) := by
  rw [heatKernelDeriv, euclideanHeatKernel_eq_prodFun ht,
    foldr_coordinateDerivative_prodFun (fun _ => contDiff_heatKernel1 t), prodFun]

/-- The time derivative of an ordered spatial derivative of the heat kernel. -/
theorem hasDerivAt_heatKernelDeriv_time {t : ℝ} (ht : 0 < t)
    (l : List (Fin d)) (z : Vec d) :
    HasDerivAt (fun s => heatKernelDeriv s l z)
      (∑ i : Fin d, heatKernelDeriv t (l ++ [i, i]) z) t := by
  classical
  have hev : (fun s => heatKernelDeriv s l z) =ᶠ[𝓝 t]
      (fun s => ∏ i, iteratedDeriv (l.count i) (heatKernel1 s) (z i)) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact heatKernelDeriv_eq_prod hs l z
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := t)
    (f := fun i s => iteratedDeriv (l.count i) (heatKernel1 s) (z i))
    (fun i _ => hasDerivAt_iteratedDeriv_heatKernel1_time ht (l.count i) (z i))
  refine hp.congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heatKernelDeriv_eq_prod ht, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [smul_eq_mul, List.count_append]
  have hcount : List.count i [i, i] = 2 := by simp
  rw [hcount]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, iteratedDeriv (l.count j + List.count j [i, i])
        (heatKernel1 t) (z j)) =
      ∏ j ∈ Finset.univ.erase i, iteratedDeriv (l.count j) (heatKernel1 t) (z j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [List.count_cons_of_ne (Ne.symm hji), List.count_nil, Nat.add_zero]
  rw [hrest, mul_comm]

end QSH
