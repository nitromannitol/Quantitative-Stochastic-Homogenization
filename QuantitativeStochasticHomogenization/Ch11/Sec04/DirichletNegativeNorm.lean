import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110

/-!
# The `L²` norm of an `H¹₀(U)` function from the `Ĥ⁻¹(U)` norm of its gradient

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, ingredient of Proposition 11.14: for an open `U ⊆ □₀` of positive measure and
`w ∈ H¹₀(U)` with weak gradient `g`, `‖w‖_{L̲²(U)} ≤ C ‖g‖_{Ĥ⁻¹(U)}`.

The extension by zero of `w` lies in `H¹₀(□₀)` (`H01.indicator_of_subset`), so Lemma 1.13 bounds
its `L̲²(□₀)` norm by the `Ĥ⁻¹(□₀)` norm of the extended gradient. Restricting a test function of
`H¹(□₀)` to `U` costs the factor `|U|^{-1/2 - 1/d}` in the normalized `H¹` norm, which gives the
comparison of the two `Ĥ⁻¹` norms.

* `hatNegativeSobolevNorm_indicator_le`: the `Ĥ⁻¹(□₀)` norm of a function extended by zero is
  at most `|U|^{1/2 - 1/d}` times its `Ĥ⁻¹(U)` norm.
* `exists_scalarRms_le_vectorHat_of_H01`: the estimate.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem setAverage_le_inv_mul {U : Set (Vec d)} (hU : U ⊆ triadicCube d 0)
    {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : IntegrableOn f (triadicCube d 0)) :
    ⨍ x in U, f x ≤ (volume.real U)⁻¹ * ⨍ x in triadicCube d 0, f x := by
  have hq : volume.real (triadicCube d 0) = 1 := by
    simpa using volumeReal_triadicCube (d := d) 0
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hq, inv_one, one_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hf (ae_of_all _ hf0) (ae_of_all _ hU))
    (inv_nonneg.mpr measureReal_nonneg)

private theorem scalarRms_le_inv_sqrt_mul {U : Set (Vec d)} (hU : U ⊆ triadicCube d 0)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (triadicCube d 0))) :
    scalarRms volume U u ≤
      (√(volume.real U))⁻¹ * scalarRms volume (triadicCube d 0) u := by
  unfold scalarRms
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr measureReal_nonneg)]
  exact Real.sqrt_le_sqrt (setAverage_le_inv_mul hU (fun x => sq_nonneg _) hu.integrable_sq)

private theorem vectorRms_le_inv_sqrt_mul {U : Set (Vec d)} (hU : U ⊆ triadicCube d 0)
    {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict (triadicCube d 0))) :
    vectorRms volume U g ≤
      (√(volume.real U))⁻¹ * vectorRms volume (triadicCube d 0) g := by
  unfold vectorRms
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr measureReal_nonneg)]
  exact Real.sqrt_le_sqrt (setAverage_le_inv_mul hU (fun x => euclideanSq_nonneg _)
    (integrable_euclideanSq_of_memLp hg))

/-- **Comparison of the `Ĥ⁻¹` norms of `□₀` and of `U ⊆ □₀`**: the `Ĥ⁻¹(□₀)` norm of the extension
by zero of `f` is at most `|U|^{1/2 - 1/d}` times its `Ĥ⁻¹(U)` norm. -/
theorem hatNegativeSobolevNorm_indicator_le {U : Set (Vec d)} (hUo : IsOpen U)
    (hU : U ⊆ triadicCube d 0) (hU0 : volume U ≠ 0) (f : Vec d → ℝ) :
    hatNegativeSobolevNorm (triadicCube d 0) (U.indicator f) ≤
      ENNReal.ofReal (√((volume U).toReal) * (volume U).toReal ^ ((-1 : ℝ) / d)) *
        hatNegativeSobolevNorm U f := by
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hU)
  have hm : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hq : (volume (triadicCube d 0)).toReal = 1 := by
    simpa [measureReal_def] using volumeReal_triadicCube (d := d) 0
  have hm1 : (volume U).toReal ≤ 1 :=
    hq ▸ ENNReal.toReal_mono (volume_triadicCube_ne_top d 0) (measure_mono hU)
  set m := (volume U).toReal with hmdef
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have ha : 1 ≤ m ^ ((-1 : ℝ) / d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm hm1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
  set a := m ^ ((-1 : ℝ) / d) with hadef
  have hT : 0 < (√m)⁻¹ * a := mul_pos (inv_pos.mpr hsm) (by linarith)
  have hK : m * ((√m)⁻¹ * a) = √m * a := by
    have : m = √m * √m := (Real.mul_self_sqrt hm.le).symm
    field_simp
    nlinarith [this]
  unfold hatNegativeSobolevNorm
  refine iSup_le fun v => ?_
  obtain ⟨⟨v0, dv⟩, hv, hn⟩ := v
  have hvU : H1 U v0 dv := H1.mono hU hv
  have hS := scalarRms_le_inv_sqrt_mul hU hv.1
  have hV := vectorRms_le_inv_sqrt_mul hU hv.2.1
  have hS0 := scalarRms_nonneg (triadicCube d 0) v0
  have hV0 : 0 ≤ vectorRms volume (triadicCube d 0) dv := Real.sqrt_nonneg _
  have hn' : scalarRms volume (triadicCube d 0) v0 + vectorRms volume (triadicCube d 0) dv ≤ 1 := by
    unfold h1Norm at hn
    rwa [hq, Real.one_rpow, one_mul] at hn
  have hh : h1Norm U v0 dv ≤ (√m)⁻¹ * a := by
    unfold h1Norm
    rw [← hmdef, ← hadef]
    have hs : (√(volume.real U))⁻¹ = (√m)⁻¹ := rfl
    rw [hs] at hS hV
    have hsi : 0 ≤ (√m)⁻¹ := (inv_pos.mpr hsm).le
    have h1 : a * scalarRms volume U v0 ≤ a * ((√m)⁻¹ * scalarRms volume (triadicCube d 0) v0) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    have h2 : (√m)⁻¹ * vectorRms volume (triadicCube d 0) dv ≤
        a * ((√m)⁻¹ * vectorRms volume (triadicCube d 0) dv) :=
      le_mul_of_one_le_left (mul_nonneg hsi hV0) ha
    nlinarith [mul_nonneg hsi hS0, mul_nonneg hsi hV0]
  have hp := ofReal_abs_setAverage_mul_le (f := f) hvU hT hh
  have hint : ⨍ x in triadicCube d 0, U.indicator f x * v0 x = m * ⨍ x in U, f x * v0 x := by
    have e : ∀ x, U.indicator f x * v0 x = U.indicator (fun x => f x * v0 x) x := fun x => by
      by_cases hx : x ∈ U <;> simp [hx]
    have hq' : volume.real (triadicCube d 0) = 1 := by
      simpa [measureReal_def] using hq
    simp_rw [e]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hq', inv_one, one_mul,
      setIntegral_indicator hUo.measurableSet, Set.inter_eq_right.mpr hU]
    have : volume.real U = m := rfl
    rw [this]
    field_simp
  rw [hint, abs_mul, abs_of_pos hm, ENNReal.ofReal_mul hm.le]
  calc ENNReal.ofReal m * ENNReal.ofReal |⨍ x in U, f x * v0 x|
      ≤ ENNReal.ofReal m * (hatNegativeSobolevNorm U f * ENNReal.ofReal ((√m)⁻¹ * a)) :=
        by gcongr
    _ = ENNReal.ofReal (m * ((√m)⁻¹ * a)) * hatNegativeSobolevNorm U f := by
        rw [ENNReal.ofReal_mul hm.le]
        ring
    _ = ENNReal.ofReal (√m * a) * hatNegativeSobolevNorm U f := by rw [hK]

/-- **`L²` from `Ĥ⁻¹` for `H¹₀` functions** (used in Proposition 11.14): for an open `U ⊆ □₀` of
positive measure there is `C` such that every `w ∈ H¹₀(U)` with weak gradient `g` satisfies
`‖w‖_{L̲²(U)} ≤ C ‖g‖_{Ĥ⁻¹(U)}`; extend `w` by zero to `□₀` and apply Lemma 1.13. -/
theorem exists_scalarRms_le_vectorHat_of_H01 [NeZero d] {U : Set (Vec d)} (hUo : IsOpen U)
    (hU : U ⊆ triadicCube d 0) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Vec d → ℝ) (g : Vec d → Vec d), H01 U w g →
      ENNReal.ofReal (scalarRms volume U w) ≤
        ENNReal.ofReal C * vectorHatNegativeSobolevNorm U g := by
  obtain ⟨C₁, hC₁, hC⟩ := lemma_1_13 (d := d)
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hU)
  have hm : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  set m := (volume U).toReal with hmdef
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  refine ⟨(√m)⁻¹ * C₁ * (√m * m ^ ((-1 : ℝ) / d)), by positivity, fun w g h => ?_⟩
  have hext := H01.indicator_of_subset hUo hU (volume_triadicCube_ne_top d 0) h
  have h1 := (hC 0 _ _).2 hext
  have hs := scalarRms_le_inv_sqrt_mul hU hext.1
  have hw : scalarRms volume U (U.indicator w) = scalarRms volume U w := by
    unfold scalarRms
    refine congrArg Real.sqrt (setAverage_congr_fun hUo.measurableSet (ae_of_all _ fun x hx => ?_))
    simp [hx]
  rw [hw] at hs
  have hs' : volume.real U = m := rfl
  rw [hs'] at hs
  have hv : vectorHatNegativeSobolevNorm (triadicCube d 0) (U.indicator g) ≤
      ENNReal.ofReal (√m * m ^ ((-1 : ℝ) / d)) * vectorHatNegativeSobolevNorm U g := by
    unfold vectorHatNegativeSobolevNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : (fun x => U.indicator g x j) = U.indicator (fun x => g x j) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [e]
    exact hatNegativeSobolevNorm_indicator_le hUo hU hU0 _
  calc ENNReal.ofReal (scalarRms volume U w)
      ≤ ENNReal.ofReal ((√m)⁻¹ * scalarRms volume (triadicCube d 0) (U.indicator w)) :=
        ENNReal.ofReal_le_ofReal hs
    _ = ENNReal.ofReal (√m)⁻¹ *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (U.indicator w)) :=
        ENNReal.ofReal_mul (inv_nonneg.mpr hsm.le)
    _ ≤ ENNReal.ofReal (√m)⁻¹ * (ENNReal.ofReal C₁ *
        (ENNReal.ofReal (√m * m ^ ((-1 : ℝ) / d)) * vectorHatNegativeSobolevNorm U g)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal ((√m)⁻¹ * C₁ * (√m * m ^ ((-1 : ℝ) / d))) *
        vectorHatNegativeSobolevNorm U g := by
        have e : ENNReal.ofReal ((√m)⁻¹ * C₁ * (√m * m ^ ((-1 : ℝ) / d))) =
            ENNReal.ofReal (√m)⁻¹ * (ENNReal.ofReal C₁ *
              ENNReal.ofReal (√m * m ^ ((-1 : ℝ) / d))) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (√m)⁻¹ * C₁),
            ENNReal.ofReal_mul (inv_nonneg.mpr hsm.le), mul_assoc]
        rw [e]
        ring

end QSH
