import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarCoefficientMaximum
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# Small times for the heat-Haar increments

Step 2b of the proof of Proposition 5.14. The heat-Haar increment `u_n(t)` is the heat
convolution of the level-`n` Haar field at every positive time. By the maximum principle for the
heat semigroup, `‖u_n(t)‖_∞` is at most `2^{nd/2}` times the number of nonzero masks times the
largest coefficient of the level (5.37). With (5.35), this is `2^{nd/2}(C n^{1/2} + O₂(C))`.
Integrating the weight `t^{α/2-1}` over `(0, 2^{-2n}]` gives (5.36).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- A Haar representative times a translated heat kernel is integrable at every positive time. -/
theorem integrable_dyadicHaar_mul_heatKernel_of_pos {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    Integrable (fun x => dyadicHaar n z m x * euclideanHeatKernel t (x - y)) volume := by
  obtain ⟨C, -, hC⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht []
  have hH : Integrable (fun x => dyadicHaar n z m x) volume := by
    simpa only [mul_one] using integrable_dyadicHaar_mul_lipschitz n z m 0 (fun _ => 1)
      (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 (fun _ : Vec d => (1 : ℝ)))
  exact hH.mul_bdd ((continuous_euclideanHeatKernel t).comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hC (x - y))

/-- The maximum principle for the heat semigroup: the heat convolution of a function bounded
almost everywhere by `M` is bounded by `M`. -/
theorem abs_heat_convolution_le_of_ae_bound {d : ℕ} {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ}
    {M : ℝ} (hf : ∀ᵐ x, |f x| ≤ M) (y : Vec d) :
    |∫ x, euclideanHeatKernel t (y - x) * f x| ≤ M := by
  have hK : Integrable (fun x => euclideanHeatKernel t (y - x)) volume :=
    (integrable_euclideanHeatKernel ht).comp_sub_left y
  calc
    |∫ x, euclideanHeatKernel t (y - x) * f x| ≤ ∫ x, euclideanHeatKernel t (y - x) * M := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hK.mul_const M) ?_
      filter_upwards [hf] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      exact mul_le_mul_of_nonneg_left hx (euclideanHeatKernel_nonneg ht.le _)
    _ = M := by
      rw [integral_mul_const,
        integral_sub_left_eq_self (fun z => euclideanHeatKernel t z) (μ := volume) y,
        integral_euclideanHeatKernel ht, one_mul]

/-- At every positive time the heat-Haar increment is the heat convolution of the finite Haar
field of its level. -/
theorem heat_convolution_unitCubeHaarInitial_of_pos {d n : ℕ} {t : ℝ} (ht : 0 < t)
    (y : Vec d) (ω : DyadicHaarGlobalIndex d → ℝ) :
    (∫ x, euclideanHeatKernel t (y - x) * unitCubeHaarInitial d n ω x) =
      unitCubeHeatHaarIncrement d n t y ω := by
  classical
  let F (z : Fin d → ℤ) (m : {m : Fin d → Fin 2 // m ≠ 0}) (x : Vec d) :=
    (dyadicHaar (n : ℤ) z m.1 x * euclideanHeatKernel t (x - y)) *
      ω (unitCubeHaarCoordinate d n (z, m))
  have hF (z : Fin d → ℤ) (m : {m : Fin d → Fin 2 // m ≠ 0}) : Integrable (F z m) :=
    (integrable_dyadicHaar_mul_heatKernel_of_pos (n : ℤ) z m.1 ht y).mul_const _
  calc
    _ = ∫ x, ∑ z ∈ unitCubeHaarPositions d n, ∑ m, F z m x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [unitCubeHaarInitial, Finset.mul_sum, F]
      rw [← neg_sub x y, euclideanHeatKernel_neg]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = ∑ z ∈ unitCubeHaarPositions d n, ∑ m, ∫ x, F z m x := by
      rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ (fun m _ => hF z m))]
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_finsetSum _ (fun m _ => hF z m)]
    _ = _ := by
      simp only [unitCubeHeatHaarIncrement, heatHaarIncrement, F, integral_mul_const]

/-- The reciprocal square root of the volume of a level-`n` cell is `2^{nd/2}`. -/
theorem inv_sqrt_volume_dyadicCell (d n : ℕ) :
    (Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ))))⁻¹ =
      (2 : ℝ) ^ ((n : ℝ) * d / 2) := by
  rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  push_cast
  ring

/-- There is a nonzero mask in every positive dimension. -/
theorem card_nonzeroMask_pos {d : ℕ} (hd : 0 < d) :
    0 < (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) := by
  have : Nonempty {m : Fin d → Fin 2 // m ≠ 0} :=
    ⟨⟨fun _ => 1, fun h => by simpa using congrFun h ⟨0, hd⟩⟩⟩
  exact_mod_cast Fintype.card_pos

/-- The bound of (5.37): `2^{nd/2}` times the number of nonzero masks times the largest
coefficient of the level. -/
def unitCubeHeatHaarSupBound (d n : ℕ) (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) * (2 : ℝ) ^ ((n : ℝ) * d / 2) *
    (unitCubeHaarCoefficientMax d n ω : ℝ)

/-- (5.37), pathwise: by the maximum principle, at every positive time the heat-Haar
increment is bounded by `2^{nd/2}` times the number of masks times the largest coefficient. -/
theorem abs_unitCubeHeatHaarIncrement_le_supBound {d n : ℕ} {t : ℝ} (ht : 0 < t) (y : Vec d)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    |unitCubeHeatHaarIncrement d n t y ω| ≤ unitCubeHeatHaarSupBound d n ω := by
  rw [← heat_convolution_unitCubeHaarInitial_of_pos ht y ω]
  apply abs_heat_convolution_le_of_ae_bound ht
  filter_upwards [abs_unitCubeHaarInitial_le_ae d n ω] with x hx
  refine hx.trans_eq ?_
  rw [unitCubeHeatHaarSupBound, ← inv_sqrt_volume_dyadicCell]
  ring

/-- (5.37) for the spatial essential supremum at every positive time. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_le_supBound {d n : ℕ} {t : ℝ} (ht : 0 < t)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
      ENNReal.ofReal (unitCubeHeatHaarSupBound d n ω) :=
  eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_unitCubeHeatHaarIncrement_le_supBound ht x ω)

/-- (5.37) with (5.35): the bound is `2^{nd/2}(C (n+1)^{1/2} + O₂(C))` with `C = C(d)`. -/
theorem osBound_unitCubeHeatHaarSupBound {d : ℕ} (hd : 0 < d) (n : ℕ) :
    OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => unitCubeHeatHaarSupBound d n ω -
        (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) * (2 : ℝ) ^ ((n : ℝ) * d / 2) *
          (Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) * Real.sqrt ((n : ℝ) + 1))) 2
      ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) * (2 : ℝ) ^ ((n : ℝ) * d / 2) *
        ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2)) := by
  have h := (osBound_unitCubeHaarCoefficientMax d n).const_mul
    (mul_pos (card_nonzeroMask_pos hd) (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * d / 2)))
  refine h.of_le (((measurable_unitCubeHaarCoefficientMax d n).const_mul _).sub
    measurable_const) fun ω => le_of_eq ?_
  rw [unitCubeHeatHaarSupBound]
  ring

/-- The weighted time integral `∫_a^b t^{α/2-1} dt = (b^{α/2} - a^{α/2})/(α/2)`. -/
theorem lintegral_Ioc_rpow_heatWeight {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (t ^ (α / 2 - 1)) =
      ENNReal.ofReal ((b ^ (α / 2) - a ^ (α / 2)) / (α / 2)) := by
  have hr : -1 < α / 2 - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (α / 2 - 1)) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (ha.trans ht.1.le) _)),
    ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl hr)]
  simp only [sub_add_cancel]

/-- The right side of (5.36): `(2/α) 2^{-n(α-d/2)}` times the number of nonzero masks times
the largest coefficient of the level. -/
def unitCubeHeatHaarSmallTimeMajorant (d n : ℕ) (α : ℝ) (ω : DyadicHaarGlobalIndex d → ℝ) :
    ℝ :=
  2 / α * (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) *
    ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) * (unitCubeHaarCoefficientMax d n ω : ℝ))

/-- The small-time majorant is measurable. -/
theorem measurable_unitCubeHeatHaarSmallTimeMajorant (d n : ℕ) (α : ℝ) :
    Measurable (unitCubeHeatHaarSmallTimeMajorant d n α) :=
  ((measurable_unitCubeHaarCoefficientMax d n).const_mul _).const_mul _

/-- The small-time majorant is nonnegative for `α > 0`. -/
theorem unitCubeHeatHaarSmallTimeMajorant_nonneg (d n : ℕ) {α : ℝ} (hα : 0 < α)
    (ω : DyadicHaarGlobalIndex d → ℝ) : 0 ≤ unitCubeHeatHaarSmallTimeMajorant d n α ω := by
  unfold unitCubeHeatHaarSmallTimeMajorant
  positivity

/-- (5.36), pathwise: `∫_0^{2^{-2n}} t^{α/2-1} ‖u_n(t)‖_∞ dt` is at most
`(2/α) 2^{-n(α-d/2)}` times the number of masks times the largest coefficient. -/
theorem lintegral_smallTime_unitCubeHeatHaarIncrement_le {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    ∫⁻ t in Set.Ioc 0 ((2 : ℝ) ^ (-(2 * (n : ℝ)))), ENNReal.ofReal (t ^ (α / 2 - 1)) *
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
      ENNReal.ofReal (unitCubeHeatHaarSmallTimeMajorant d n α ω) := by
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by positivity
  have h2 : ((2 : ℝ) ^ (-(2 * (n : ℝ)))) ^ (α / 2) * (2 : ℝ) ^ ((n : ℝ) * d / 2) =
      (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    ring_nf
  calc
    _ ≤ ∫⁻ t in Set.Ioc 0 ((2 : ℝ) ^ (-(2 * (n : ℝ)))), ENNReal.ofReal (t ^ (α / 2 - 1)) *
          ENNReal.ofReal (unitCubeHeatHaarSupBound d n ω) := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht => ?_))
      gcongr
      exact eLpNormEssSup_unitCubeHeatHaarIncrement_le_supBound ht.1 ω
    _ = ENNReal.ofReal (((2 : ℝ) ^ (-(2 * (n : ℝ)))) ^ (α / 2) / (α / 2)) *
          ENNReal.ofReal (unitCubeHeatHaarSupBound d n ω) := by
      have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (α / 2 - 1)) :=
        (measurable_id.pow_const (α / 2 - 1)).ennreal_ofReal
      rw [lintegral_mul_const _ hm,
        lintegral_Ioc_rpow_heatWeight hα le_rfl ha, Real.zero_rpow (by positivity), sub_zero]
    _ = ENNReal.ofReal (unitCubeHeatHaarSmallTimeMajorant d n α ω) := by
      rw [← ENNReal.ofReal_mul (by positivity), unitCubeHeatHaarSmallTimeMajorant,
        unitCubeHeatHaarSupBound, ← h2]
      congr 1
      field_simp

/-- (5.36) with (5.35): the small-time majorant is `2^{-n(α-d/2)}(C (n+1)^{1/2} + O₂(C))`
with `C = C(d, α)`. -/
theorem osBound_unitCubeHeatHaarSmallTimeMajorant {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    (n : ℕ) :
    OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => unitCubeHeatHaarSmallTimeMajorant d n α ω -
        2 / α * (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) *
          ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
            (Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) * Real.sqrt ((n : ℝ) + 1)))) 2
      (2 / α * (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) *
        ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) * ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2))) := by
  have hc : 0 < 2 / α * (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) *
      (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) :=
    mul_pos (by positivity) (card_nonzeroMask_pos hd)
  have h := (osBound_unitCubeHaarCoefficientMax d n).const_mul hc
  refine (h.mono_scale (le_of_eq (by ring))).of_le
    ((measurable_unitCubeHeatHaarSmallTimeMajorant d n α).sub measurable_const)
    fun ω => le_of_eq ?_
  rw [unitCubeHeatHaarSmallTimeMajorant]
  ring

end QSH.WhiteNoise
