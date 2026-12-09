import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier

/-!
# Section 4.6: Gaussian averages of a mollified field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.142). The Gaussian average of the mollified field `f_ε = g ∗ ζ_ε` is the
average over `ζ_ε` of the Gaussian averages of `g` at the shifted centres:
`(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (g ∗ Φ(t))(u - w) dw` (`heatAverage_mollifierConv`), so that
`|(f_ε ∗ Φ(t))(u)| ≤ ∫ ζ_ε(w) |(g ∗ Φ(t))(u - w)| dw` (`abs_heatAverage_mollifierConv_le`). With
(4.2) at each centre and Lemma A.4 in `w`, this is the book's derivation of (4.142).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫ ζ_ε(x - y) g(y) dy = ∫ ζ_ε(w) g(x - w) dw`. -/
private theorem mollifierConv_eq_integral_shift (ε : ℝ) (g : Vec d → ℝ) (x : Vec d) :
    mollifierConv ε g x = ∫ w, scaledMollifier ε w * g (x - w) := by
  unfold mollifierConv
  have h := integral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun w => scaledMollifier ε w * g (x - w)) x
  simp only [sub_sub_cancel] at h
  exact h

/-- `∫ g(x - w) Φ(t, x - u) dx = (g ∗ Φ(t))(u - w)`. -/
private theorem integral_shift_mul_euclideanHeatKernel (t : ℝ) (g : Vec d → ℝ) (u w : Vec d) :
    ∫ x, g (x - w) * euclideanHeatKernel t (x - u) = heatAverage t g (u - w) := by
  unfold heatAverage
  have h := integral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun y => g y * euclideanHeatKernel t (y - (u - w))) w
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  abel

/-- **The Gaussian average of a mollified field** (the identity behind (4.142)):
`(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (g ∗ Φ(t))(u - w) dw`, for `f_ε = g ∗ ζ_ε`, when
`(x, w) ↦ ζ_ε(w) g(x - w) Φ(t, x - u)` is integrable. -/
theorem heatAverage_mollifierConv {ε t : ℝ} {g : Vec d → ℝ} {u : Vec d}
    (hi : Integrable (Function.uncurry fun x w =>
      scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u))
      ((volume : Measure (Vec d)).prod volume)) :
    heatAverage t (mollifierConv ε g) u =
      ∫ w, scaledMollifier ε w * heatAverage t g (u - w) := by
  have e1 : heatAverage t (mollifierConv ε g) u =
      ∫ x, ∫ w, scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u) := by
    unfold heatAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [mollifierConv_eq_integral_shift, ← integral_mul_const]
  rw [e1, integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_shift_mul_euclideanHeatKernel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- `|(f_ε ∗ Φ(t))(u)| ≤ ∫ ζ_ε(w) |(g ∗ Φ(t))(u - w)| dw`, under the integrability of
`heatAverage_mollifierConv`. -/
theorem abs_heatAverage_mollifierConv_le {ε t : ℝ} (hε : 0 < ε) {g : Vec d → ℝ} {u : Vec d}
    (hi : Integrable (Function.uncurry fun x w =>
      scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u))
      ((volume : Measure (Vec d)).prod volume)) :
    |heatAverage t (mollifierConv ε g) u| ≤
      ∫ w, scaledMollifier ε w * |heatAverage t g (u - w)| := by
  rw [heatAverage_mollifierConv hi]
  refine (abs_integral_le_integral_abs).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε w)]

end QSH
