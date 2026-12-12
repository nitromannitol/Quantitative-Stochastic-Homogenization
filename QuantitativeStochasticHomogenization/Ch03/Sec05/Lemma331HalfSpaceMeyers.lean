import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331BoundaryMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331HalfSpaceExtension

/-!
# Lemma 3.31 at the half space: the boundary Meyers estimate, uniform in `e`

Filled gap (AKM 7679-7687: the two displays of the printed proof of Lemma 3.31, at `U = H_e`).
`halfSpaceMeyers`: there are `δ(d, Λ) > 0` and `C(d, Λ)` such that for every unit vector `e` there
is `T > 0` with: for `t ≤ T`, every solution `u ∈ H¹(B_t ∩ H_e)` of `-∇·(a(·/ε)∇u) = 0` with `u = g`
on `B_t ∩ ∂H_e` is in `W^{1,2+δ}(B_{7t/8} ∩ H_e)` and
`‖∇u‖_{L̲^{2+δ}(B_{7t/8} ∩ H_e)} ≤ C (t⁻¹ ‖u − g(0)‖_{L̲²(B_t ∩ H_e)} + ‖∇g‖_{L^∞(B_t ∩ ∂H_e)})`.

This is the library's proof of the boundary Meyers estimate (`boundaryMeyers_holds`,
Lemma331BoundaryMeyers.lean) at `U = H_e`, step by step, with one change: the chart extension
`g ∘ π` of the boundary data (`exists_chartExtension`, for bounded `U`, with a constant depending
on `U`) is `g ∘ π_e`, `π_e` the orthogonal projection onto `∂H_e` (`Lemma331HalfSpaceExtension`),
with the constant `1` at every scale. So the constant `C` does not depend on `e`; only `T` (from
Theorem C.7 on `B_t ∩ U`, the boundary density and the star-shapedness of `B_t ∩ U`, all
proved for `C^{1,γ}` domains at small scales) does, and `T` is removed later by scaling. The
proof is split into `meyersData` (the data bound for `u − g ∘ π`), `meyersConstants` (the
bookkeeping of constants), `meyersGradient` (`∇u = ∇(φ(u − g ∘ π)) + ∇(g ∘ π)` on
`B_{7t/8} ∩ U`) and `halfSpaceMeyers`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace HalfSpaceL331

open Lemma331BoundaryMeyers

variable {d : ℕ}

/-- The data part of the boundary Meyers estimate (from `boundaryMeyers_holds`): with
`|∇(g ∘ π)| ≤ C₁ s` on `B_{15t/16}`, the function `u − g ∘ π` on `D₁ = B_{15t/16} ∩ U` satisfies
`‖u − g ∘ π‖_{L̲²(D₁)} ≤ t ((128/15)^d t⁻¹‖u − g(0)‖_{L̲²(B_t ∩ U)} + d C₁ s)`, is in `L²(D₁)` with
weak gradient `G − ∇(g ∘ π)`, and `|g(π x) − g(0)| ≤ d C₁ s t` on `B_{15t/16}`. -/
theorem meyersData {U : Set (Vec d)} (hUo : IsOpen U) {π : Vec d → Vec d} (hπ0 : π 0 = 0)
    {t C₁ s : ℝ} (ht : 0 < t) (hC₁ : 0 < C₁) (hs0 : 0 ≤ s) {g u : Vec d → ℝ}
    {G : Vec d → Vec d} (hgπ₁ : ContDiffOn ℝ 1 (fun y => g (π y)) (ball 0 (15 / 16 * t)))
    (hGtb : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
      euclideanNorm (gradient (fun y => g (π y)) x) ≤ C₁ * s)
    (hu : H1 (ball 0 t ∩ U) u G)
    (hvanT' : VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g (π x))
      (fun x => G x - gradient (fun y => g (π y)) x))
    (hD₁0 : volume (ball (0 : Vec d) (15 / 16 * t) ∩ U) ≠ 0)
    (hD0 : volume (ball (0 : Vec d) t ∩ U) ≠ 0)
    (hvolD : volume (ball (0 : Vec d) t ∩ U) ≤
      ENNReal.ofReal ((128 / 15) ^ d) * volume (ball (0 : Vec d) (15 / 16 * t) ∩ U)) :
    PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => u x - g (π x)) ≤
        ENNReal.ofReal t * (ENNReal.ofReal ((128 / 15) ^ d) *
          ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
          ENNReal.ofReal (d * C₁) * ENNReal.ofReal s) ∧
      MemLp (fun x => u x - g (π x)) 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) ∧
      HasWeakGradient (ball 0 (15 / 16 * t) ∩ U) (fun x => u x - g (π x))
        (fun x => G x - gradient (fun y => g (π y)) x) ∧
      AEStronglyMeasurable (gradient (fun y => g (π y)))
        (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) ∧
      ∀ x ∈ ball (0 : Vec d) (15 / 16 * t), |g (π x) - g 0| ≤ d * (C₁ * s) * t := by
  have hball_m : ∀ r : ℝ, MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    fun r => ((isOpen_ball 0 r).inter hUo).measurableSet
  have hD₁D : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hD₁t : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t := hD₁D.trans inter_subset_left
  have hfin : ∀ r : ℝ, volume (ball (0 : Vec d) r ∩ U) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (15 / 16 * t) ∩ U)) :=
    isFiniteMeasure_restrict.mpr (hfin _)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t ∩ U)) :=
    isFiniteMeasure_restrict.mpr (hfin _)
  have hk₁1 : (1 : ℝ) ≤ (128 / 15) ^ d := one_le_pow₀ (by norm_num)
  have hM : 0 ≤ C₁ * s := mul_nonneg hC₁.le hs0
  have hmv : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t), |g (π x) - g 0| ≤ d * (C₁ * s) * t :=
    fun x hx => by
      have h1 := abs_sub_le_of_gradient_le hgπ₁ hGtb hx
      rw [hπ0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Nat.cast_nonneg _) hM))
  have hgπm : ∀ S ⊆ ball (0 : Vec d) (15 / 16 * t),
      AEStronglyMeasurable (fun y => g (π y)) (volume.restrict S) := fun S hS =>
    (hgπ₁.continuousOn.aestronglyMeasurable (isOpen_ball 0 _).measurableSet).mono_measure
      (Measure.restrict_mono hS le_rfl)
  have hu₁ := hu.mono hD₁D
  set X := ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) with hX
  set Ye := ENNReal.ofReal ((128 / 15) ^ d) * X + ENNReal.ofReal (d * C₁) * ENNReal.ofReal s
    with hYe
  have hYe_ne : Ye ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have heY : PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => u x - g (π x)) ≤
      ENNReal.ofReal t * Ye := by
    have hum : MemLp (fun x => u x - g 0) 2 (volume.restrict (ball 0 t ∩ U)) :=
      hu.1.sub (memLp_const _)
    calc PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => u x - g (π x))
        ≤ PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2
            (fun x => ‖u x - g 0‖ + d * (C₁ * s) * t) := by
          refine eLpMeanNormOn_le_of_le (hball_m _) 2
            (hu₁.1.aestronglyMeasurable.sub (hgπm _ inter_subset_left)) fun x hx => ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
            (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) ht.le))]
          have h1 := abs_sub_le (u x) (g 0) (g (π x))
          rw [abs_sub_comm (g 0)] at h1
          linarith [hmv x hx.1]
      _ ≤ PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => ‖u x - g 0‖) +
            ENNReal.ofReal (d * (C₁ * s) * t) :=
          eLpMeanNormOn_add_const_le (hball_m _) hD₁0 (hfin _) one_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) ht.le) _
      _ ≤ ENNReal.ofReal ((128 / 15) ^ d) * (ENNReal.ofReal t * X) +
            ENNReal.ofReal (d * (C₁ * s) * t) := by
          refine add_le_add ?_ le_rfl
          have h1 : PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => ‖u x - g 0‖) =
              PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) 2 (fun x => u x - g 0) :=
            eLpNorm_norm _ (aestronglyMeasurable_normalized
              (hu₁.1.aestronglyMeasurable.sub aestronglyMeasurable_const))
          rw [h1]
          refine (Lemma331BoundaryMeyers.eLpMeanNormOn_le_of_volume_le hD₁D hD₁0 (hfin _)
            (hs := one_le_two) (hK := hk₁1) (hv := hvolD) _).trans
            (mul_le_mul' le_rfl (le_of_eq ?_))
          rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hD0 hum, hX, ← ENNReal.ofReal_mul ht.le,
            mul_inv_cancel_left₀ ht.ne']
      _ = ENNReal.ofReal t * Ye := by
          rw [hYe, show (d : ℝ) * (C₁ * s) * t = t * (d * C₁ * s) by ring,
            ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hC₁.le)]
          ring
  have heL2 : MemLp (fun x => u x - g (π x)) 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) :=
    memLp_of_eLpMeanNormOn_ne_top hD₁0 (hfin _)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYe_ne) heY)
  have hwe : HasWeakGradient (ball 0 (15 / 16 * t) ∩ U) (fun x => u x - g (π x))
      (fun x => G x - gradient (fun y => g (π y)) x) :=
    (HasWeakGradient.mono hD₁t hvanT').congr_ae
      ((ae_restrict_iff' (hball_m _)).2 (Eventually.of_forall fun x hx =>
        indicator_of_mem hx.2 _))
      ((ae_restrict_iff' (hball_m _)).2 (Eventually.of_forall fun x hx =>
        indicator_of_mem hx.2 _))
  have hGtm : AEStronglyMeasurable (gradient (fun y => g (π y)))
      (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) :=
    ((continuousOn_gradient_of_contDiffOn (isOpen_ball 0 _) hgπ₁).aestronglyMeasurable
      (isOpen_ball 0 _).measurableSet).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  exact ⟨heY, heL2, hwe, hGtm, hmv⟩

private theorem le_add_ofReal' {a b P : ℝ≥0∞} {α β : ℝ} (ha : a ≤ ENNReal.ofReal α * P)
    (hb : b ≤ ENNReal.ofReal β * P) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a + b ≤ ENNReal.ofReal (α + β) * P := by
  rw [ENNReal.ofReal_add hα hβ, add_mul]
  exact add_le_add ha hb

private theorem le_mul_ofReal' {a P : ℝ≥0∞} {α γ : ℝ} (hγ : 0 ≤ γ)
    (ha : a ≤ ENNReal.ofReal α * P) : ENNReal.ofReal γ * a ≤ ENNReal.ofReal (γ * α) * P := by
  rw [ENNReal.ofReal_mul hγ, mul_assoc]
  exact mul_le_mul' le_rfl ha

/-- The constant `c₈` of the boundary Meyers estimate (`boundaryMeyers_holds`), as a function of
the constants `C₇` (Theorem C.7), `Cs`, `Cg` (the source bounds) and `C₁` (the extension). -/
def meyersC8 (d : ℕ) (Λ C₇ Cs Cg C₁ : ℝ) : ℝ :=
  C₇ * (Cs * Λ * 4096 * (cacConst d Λ ((1024 / 116) ^ d) *
      (64 * ((128 / 15) ^ d + d * C₁) + Λ * C₁) + C₁) +
    (Λ * C₁ + Λ * (Cg * 8192 * (4096 * ((128 / 15) ^ d + d * C₁) +
      cacConst d Λ ((1024 / 116) ^ d) * (64 * ((128 / 15) ^ d + d * C₁) + Λ * C₁)))))

theorem meyersC8_nonneg {Λ C₇ Cs Cg C₁ : ℝ} (hΛ0 : 0 ≤ Λ) (hC₇ : 0 ≤ C₇) (hCs : 0 ≤ Cs)
    (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁) : 0 ≤ meyersC8 d Λ C₇ Cs Cg C₁ := by
  have hcac0 : 0 ≤ cacConst d Λ ((1024 / 116) ^ d) := Real.sqrt_nonneg _
  unfold meyersC8
  positivity

/-- The bookkeeping of constants in `boundaryMeyers_holds`: the right side of `local_estimate`
with `Ye = (128/15)^d X + d C₁ s`, `M = C₁ s` and `κ = (1024/116)^d` is at most `c₈ (X + s)`. -/
theorem meyersConstants {Λ C₇ Cs Cg C₁ s : ℝ} (hΛ0 : 0 ≤ Λ) (hC₇ : 0 ≤ C₇) (hCs : 0 ≤ Cs)
    (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁) (X : ℝ≥0∞) :
    ENNReal.ofReal C₇ * (ENNReal.ofReal (Cs * Λ * 4096) *
        (ENNReal.ofReal (cacConst d Λ ((1024 / 116) ^ d)) *
          (ENNReal.ofReal 64 * (ENNReal.ofReal ((128 / 15) ^ d) * X +
            ENNReal.ofReal (d * C₁) * ENNReal.ofReal s) + ENNReal.ofReal (Λ * (C₁ * s))) +
          ENNReal.ofReal (C₁ * s)) +
      (ENNReal.ofReal (Λ * (C₁ * s)) + ENNReal.ofReal Λ * (ENNReal.ofReal (Cg * 8192) *
        (ENNReal.ofReal 4096 * (ENNReal.ofReal ((128 / 15) ^ d) * X +
            ENNReal.ofReal (d * C₁) * ENNReal.ofReal s) +
          ENNReal.ofReal (cacConst d Λ ((1024 / 116) ^ d)) *
            (ENNReal.ofReal 64 * (ENNReal.ofReal ((128 / 15) ^ d) * X +
              ENNReal.ofReal (d * C₁) * ENNReal.ofReal s) +
              ENNReal.ofReal (Λ * (C₁ * s))))))) ≤
      ENNReal.ofReal (meyersC8 d Λ C₇ Cs Cg C₁) * (X + ENNReal.ofReal s) := by
  have hk₁1 : (1 : ℝ) ≤ (128 / 15) ^ d := one_le_pow₀ (by norm_num)
  have hcac0 : 0 ≤ cacConst d Λ ((1024 / 116) ^ d) := Real.sqrt_nonneg _
  set y : ℝ := (128 / 15) ^ d + d * C₁ with hy
  set z : ℝ := cacConst d Λ ((1024 / 116) ^ d) * (64 * y + Λ * C₁) with hz
  have hy0 : 0 ≤ y := add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hC₁)
  have hz0 : 0 ≤ z := mul_nonneg hcac0 (add_nonneg (mul_nonneg (by norm_num) hy0)
    (mul_nonneg hΛ0 hC₁))
  have hn1 : 0 ≤ Cs * Λ * 4096 := mul_nonneg (mul_nonneg hCs hΛ0) (by norm_num)
  have hn2 : 0 ≤ Λ * C₁ := mul_nonneg hΛ0 hC₁
  have hn3 : 0 ≤ Cg * 8192 := mul_nonneg hCg (by norm_num)
  set P := X + ENNReal.ofReal s with hP
  have hYP : ENNReal.ofReal ((128 / 15) ^ d) * X + ENNReal.ofReal (d * C₁) * ENNReal.ofReal s ≤
      ENNReal.ofReal y * P := le_add_ofReal' (mul_le_mul' le_rfl le_self_add)
    (mul_le_mul' le_rfl le_add_self) (by linarith) (mul_nonneg (Nat.cast_nonneg _) hC₁)
  have hΛMP : ENNReal.ofReal (Λ * (C₁ * s)) ≤ ENNReal.ofReal (Λ * C₁) * P := by
    rw [show Λ * (C₁ * s) = Λ * C₁ * s by ring, ENNReal.ofReal_mul hn2]
    exact mul_le_mul' le_rfl le_add_self
  have hMP : ENNReal.ofReal (C₁ * s) ≤ ENNReal.ofReal C₁ * P := by
    rw [ENNReal.ofReal_mul hC₁]
    exact mul_le_mul' le_rfl le_add_self
  have hZP : ENNReal.ofReal (cacConst d Λ ((1024 / 116) ^ d)) *
      (ENNReal.ofReal 64 * (ENNReal.ofReal ((128 / 15) ^ d) * X +
        ENNReal.ofReal (d * C₁) * ENNReal.ofReal s) + ENNReal.ofReal (Λ * (C₁ * s))) ≤
      ENNReal.ofReal z * P :=
    le_mul_ofReal' hcac0 (le_add_ofReal' (le_mul_ofReal' (by norm_num) hYP) hΛMP
      (mul_nonneg (by norm_num) hy0) hn2)
  exact le_mul_ofReal' hC₇ (le_add_ofReal'
    (le_mul_ofReal' hn1 (le_add_ofReal' hZP hMP hz0 hC₁))
    (le_add_ofReal' hΛMP (le_mul_ofReal' hΛ0 (le_mul_ofReal' hn3
      (le_add_ofReal' (le_mul_ofReal' (by norm_num) hYP) hZP (mul_nonneg (by norm_num) hy0) hz0)))
      hn2 (mul_nonneg hΛ0 (mul_nonneg hn3 (add_nonneg (mul_nonneg (by norm_num) hy0) hz0))))
    (mul_nonneg hn1 (add_nonneg hz0 hC₁))
    (add_nonneg hn2 (mul_nonneg hΛ0 (mul_nonneg hn3 (add_nonneg (mul_nonneg (by norm_num) hy0)
      hz0)))))

/-- `G = ∇(φ(u − g ∘ π)) + ∇(g ∘ π)` on `B = B_{7t/8} ∩ U` (`φ = 1` on `B_{112t/128}`), so
`‖G‖_{L̲^p(B)} ≤ (64/7)^d ‖∇(φ(u − g ∘ π))‖_{L̲^p(D₁)} + C₁ s` (from `boundaryMeyers_holds`). -/
theorem meyersGradient {U : Set (Vec d)} (hUo : IsOpen U) {π : Vec d → Vec d} {t C₁ s : ℝ}
    (ht : 0 < t) (hM : 0 ≤ C₁ * s) {g u : Vec d → ℝ} {G : Vec d → Vec d}
    (hGtb : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
      euclideanNorm (gradient (fun y => g (π y)) x) ≤ C₁ * s)
    (hG : AEStronglyMeasurable G (volume.restrict (ball 0 t ∩ U)))
    {φ : Vec d → ℝ} (hφe : ∀ x ∈ ball (0 : Vec d) (112 / 128 * t), φ x = 1)
    (hB0 : volume (ball (0 : Vec d) (7 / 8 * t) ∩ U) ≠ 0)
    (hvolB : volume (ball (0 : Vec d) (15 / 16 * t) ∩ U) ≤
      ENNReal.ofReal ((64 / 7) ^ d) * volume (ball (0 : Vec d) (7 / 8 * t) ∩ U))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) p (fun x => euclideanNorm (G x)) ≤
      ENNReal.ofReal ((64 / 7) ^ d) * PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) p (fun x =>
          euclideanNorm (φ x • (G x - gradient (fun y => g (π y)) x) +
            (u x - g (π x)) • gradient φ x)) + ENNReal.ofReal (C₁ * s) := by
  have hball_m : ∀ r : ℝ, MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    fun r => ((isOpen_ball 0 r).inter hUo).measurableSet
  have hfin : ∀ r : ℝ, volume (ball (0 : Vec d) r ∩ U) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have hBD₁ : ball (0 : Vec d) (7 / 8 * t) ∩ U ⊆ ball 0 (15 / 16 * t) ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hBD : ball (0 : Vec d) (7 / 8 * t) ∩ U ⊆ ball 0 t ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hk₃1 : (1 : ℝ) ≤ (64 / 7) ^ d := one_le_pow₀ (by norm_num)
  have hBv : ∀ x ∈ ball (0 : Vec d) (7 / 8 * t) ∩ U, G x =
      (φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x) +
        gradient (fun y => g (π y)) x := fun x hx => by
    have h1 : φ x = 1 := hφe x (ball_mono (by linarith) hx.1)
    have h2 : gradient φ x = 0 := gradient_eq_zero_of_eq_one hφe (ball_mono (by linarith) hx.1)
    rw [h1, h2, one_smul, smul_zero, add_zero, sub_add_cancel]
  calc PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) p (fun x => euclideanNorm (G x))
      ≤ PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) p (fun x =>
          euclideanNorm (φ x • (G x - gradient (fun y => g (π y)) x) +
            (u x - g (π x)) • gradient φ x) + C₁ * s) := by
        refine eLpMeanNormOn_le_of_le (hball_m _) _
          (continuous_euclideanNorm'.comp_aestronglyMeasurable
            (hG.mono_measure (Measure.restrict_mono hBD le_rfl))) fun x hx => ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _),
          abs_of_nonneg (add_nonneg (euclideanNorm_nonneg _) hM)]
        calc euclideanNorm (G x) = euclideanNorm
              ((φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x) +
                gradient (fun y => g (π y)) x) := congrArg _ (hBv x hx)
          _ ≤ _ := euclideanNorm_add_le _ _
          _ ≤ _ := add_le_add le_rfl (hGtb x (ball_mono (by linarith) hx.1))
    _ ≤ _ := eLpMeanNormOn_add_const_le (hball_m _) hB0 (hfin _) hp1 hM _
    _ ≤ _ := add_le_add (Lemma331BoundaryMeyers.eLpMeanNormOn_le_of_volume_le hBD₁ hB0 (hfin _)
        (hs := hp1) (hK := hk₃1) (hv := hvolB) _) le_rfl

/-- `u ∈ W^{1,p}(B_{7t/8} ∩ U)`: on `B_{7t/8} ∩ U`, `u = φ(u − g ∘ π) + g ∘ π` with
`φ(u − g ∘ π) ∈ L^p` and `g ∘ π` bounded, and `‖G‖_{L̲^p} < ∞` (from `boundaryMeyers_holds`). -/
theorem meyersW1p {U : Set (Vec d)} (hUo : IsOpen U) {π : Vec d → Vec d} {t K : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} {g u : Vec d → ℝ} {G : Vec d → Vec d}
    (hgπ₁ : ContDiffOn ℝ 1 (fun y => g (π y)) (ball 0 (15 / 16 * t)))
    (hmv : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t), |g (π x) - g 0| ≤ K)
    (hu : H1 (ball 0 t ∩ U) u G) {φ : Vec d → ℝ}
    (hφe : ∀ x ∈ ball (0 : Vec d) (112 / 128 * t), φ x = 1)
    (hvLp : MemLp (fun x => φ x * (u x - g (π x))) p
      (volume.restrict (ball 0 (15 / 16 * t) ∩ U)))
    (hB0 : volume (ball (0 : Vec d) (7 / 8 * t) ∩ U) ≠ 0)
    (hGfin : PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) p (fun x => euclideanNorm (G x)) ≠ ⊤) :
    IsW1p (ball 0 (7 / 8 * t) ∩ U) p u G := by
  have hball_m : ∀ r : ℝ, MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    fun r => ((isOpen_ball 0 r).inter hUo).measurableSet
  have hfin : ∀ r : ℝ, volume (ball (0 : Vec d) r ∩ U) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (7 / 8 * t) ∩ U)) :=
    isFiniteMeasure_restrict.mpr (hfin _)
  have hBD₁ : ball (0 : Vec d) (7 / 8 * t) ∩ U ⊆ ball 0 (15 / 16 * t) ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hD₁D : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  refine ⟨?_, ?_, hu.2.2.mono (hBD₁.trans hD₁D)⟩
  · have hgB : MemLp (fun x => g (π x)) p (volume.restrict (ball 0 (7 / 8 * t) ∩ U)) :=
      MemLp.of_bound ((hgπ₁.continuousOn.aestronglyMeasurable
        (isOpen_ball 0 _).measurableSet).mono_measure
          (Measure.restrict_mono (inter_subset_left.trans (ball_mono (by linarith))) le_rfl))
        (|g 0| + K) ((ae_restrict_iff' (hball_m _)).2
          (Eventually.of_forall fun x hx => by
            rw [Real.norm_eq_abs]
            have h1 := hmv x (ball_mono (by linarith) hx.1)
            have h2 := abs_sub_abs_le_abs_sub (g (π x)) (g 0)
            linarith))
    refine ((hvLp.mono_measure (Measure.restrict_mono hBD₁ le_rfl)).add hgB).of_le
      (hu.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hBD₁.trans hD₁D) le_rfl))
      ((ae_restrict_iff' (hball_m _)).2 (Eventually.of_forall fun x hx => le_of_eq ?_))
    show ‖u x‖ = ‖φ x * (u x - g (π x)) + g (π x)‖
    rw [hφe x (ball_mono (by linarith) hx.1), one_mul, sub_add_cancel]
  · exact (memLp_of_eLpMeanNormOn_ne_top hB0 (hfin _) hGfin).of_le
      (hu.2.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hBD₁.trans hD₁D) le_rfl))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs (euclideanNorm _), abs_of_nonneg (euclideanNorm_nonneg _)]
        exact GraphCylinderGeometry.norm_le_euclideanNorm'' _)

/-- Filled gap (AKM 7679-7687 at `U = H_e`): **the boundary Meyers estimate in the half space**,
with `δ(d, Λ)` and `C(d, Λ)` chosen before the unit vector `e`; `T(e)` after it. The library's
`boundaryMeyers_holds` at `U = H_e` with the extension `g ∘ π_e` (constant `1`) in place of the
chart extension. -/
theorem halfSpaceMeyers (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ e : Vec d, euclideanNorm e = 1 →
    ∃ T : ℝ, 0 < T ∧ ∀ (a : CoefficientField d Λ) (ε t : ℝ), 0 < ε → 0 < t → t ≤ T →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 t ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 t ∩ halfSpace e) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
        (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 t) (halfSpace e) (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      IsW1p (ball 0 (7 / 8 * t) ∩ halfSpace e) (ENNReal.ofReal (2 + δ)) u G ∧
      PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ halfSpace e) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ halfSpace e)
              (fun x => u x - g 0)) +
            ⨆ x ∈ ball (0 : Vec d) t ∩ frontier (halfSpace e),
              ENNReal.ofReal (euclideanNorm (gradient g x))) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨δ₇, hδ₇, C₇, hC₇, h7⟩ := theorem_C_7_ball_inter_uniform hd hΛ1
  obtain ⟨δ, hδ0, hδ₇le, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₇ ∧ ((d : ℝ) - 2) * (2 + δ) ≤ 2 * d := by
    refine ⟨min δ₇ (2 / d), lt_min hδ₇ (by positivity), min_le_left _ _, ?_⟩
    have h2 : ((d : ℝ) - 2) * min δ₇ (2 / d) ≤ ((d : ℝ) - 2) * (2 / d) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h3 : ((d : ℝ) - 2) * (2 / d) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hdR]; linarith
    nlinarith
  have hp : 2 < 2 + δ := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmin : min (2 + δ₇) (2 + δ) = 2 + δ := min_eq_right (by linarith)
  obtain ⟨Cs, hCs, hS⟩ := Lemma331MeyersSource.negativeSobolevOneNorm_le_of_subset_ball hd hp hδd
  obtain ⟨Cg, hCg, hG3⟩ := Lemma331MeyersSource.eLpMeanNormOn_cutoff_source_le hd hp.le hδd
  obtain ⟨Cq, -, hSob⟩ := Lemma331MeyersSource.sobolev_h01_mean hd hp.le hδd
  set c₈ := meyersC8 d Λ C₇ Cs Cg 1 with hc₈
  have hc₈0 : 0 ≤ c₈ := meyersC8_nonneg hΛ0 hC₇ hCs.le hCg.le zero_le_one
  have hk₃c : 0 ≤ (64 / 7 : ℝ) ^ d * c₈ := by positivity
  refine ⟨δ, hδ0, (64 / 7) ^ d * c₈ + 1 + 1, by linarith, fun e he => ?_⟩
  set U := halfSpace e with hUdef
  have hU : IsCkAlphaDomain 1 1 U := isCkAlphaDomain_halfSpace hd0 he
  have h0 : (0 : Vec d) ∈ frontier U := zero_mem_frontier_halfSpace he
  have hUo : IsOpen U := hU.1
  obtain ⟨T₇, hT₇, h7U⟩ := h7 hU h0
  obtain ⟨TD, hTD, hdens⟩ := exists_hasBoundaryDensity_ball_inter hU h0
  obtain ⟨ρ₀, hρ₀, hstar⟩ := exists_starShaped_ball_inter hU h0
  refine ⟨min (min T₇ TD) ρ₀, lt_min (lt_min hT₇ hTD) hρ₀, ?_⟩
  intro a ε t hε ht htT g hg u G hu hdiv hvan
  have htT₇ : t ≤ T₇ := htT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htTD : t ≤ TD := htT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htρ : t ≤ ρ₀ := htT.trans (min_le_right _ _)
  set A := rescaledCoefficientField a hε.ne' with hA
  have hball_m : ∀ r : ℝ, MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    fun r => ((isOpen_ball 0 r).inter hUo).measurableSet
  have hD₁o : IsOpen (ball (0 : Vec d) (15 / 16 * t) ∩ U) := (isOpen_ball 0 _).inter hUo
  have hD₁D : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hD₁t : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t := hD₁D.trans inter_subset_left
  have hWD₁ : ball (0 : Vec d) (116 / 128 * t) ∩ U ⊆ ball 0 (15 / 16 * t) ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hfin : ∀ r : ℝ, volume (ball (0 : Vec d) r ∩ U) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 r) (measure_mono inter_subset_left)
  have hdD₁ := (hdens (15 / 16 * t) (by positivity) (by linarith)).2
  have hdW := (hdens (116 / 128 * t) (by positivity) (by linarith)).2
  have hdB := (hdens (7 / 8 * t) (by positivity) (by linarith)).2
  have hD₁0 := volume_ne_zero_of_density (by positivity) hdD₁
  have hW0 := volume_ne_zero_of_density (by positivity) hdW
  have hB0 := volume_ne_zero_of_density (by positivity) hdB
  have hD0 : volume (ball (0 : Vec d) t ∩ U) ≠ 0 := fun h => hD₁0 (measure_mono_null hD₁D h)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (15 / 16 * t) ∩ U)) :=
    isFiniteMeasure_restrict.mpr (hfin _)
  have hκ := measureReal_div_le_of_density (c := 1024 / 116) (R := t) (by norm_num)
    (by positivity) (by ring) hD₁t hdW (hfin _)
  have hvolD : volume (ball (0 : Vec d) t ∩ U) ≤
      ENNReal.ofReal ((128 / 15) ^ d) * volume (ball (0 : Vec d) (15 / 16 * t) ∩ U) :=
    (measure_mono inter_subset_left).trans (volume_ball_le_of_density
    (c := 128 / 15) (R := t) (by norm_num) (by positivity) (by ring) hdD₁ (hfin _))
  have hvolB : volume (ball (0 : Vec d) (15 / 16 * t) ∩ U) ≤
      ENNReal.ofReal ((64 / 7) ^ d) * volume (ball (0 : Vec d) (7 / 8 * t) ∩ U) :=
    (measure_mono hD₁t).trans (volume_ball_le_of_density
    (c := 64 / 7) (R := t) (by norm_num) (by positivity) (by ring) hdB (hfin _))
  -- the boundary data `g̃ = g ∘ π_e` (constant `C₁ = 1`)
  obtain ⟨s, hs0, hSs, hsb⟩ := exists_sup_gradient hg
    (K := ball (0 : Vec d) t ∩ frontier U) inter_subset_left
  have hgπ : ContDiff ℝ 1 (fun y => g (proj e y)) := hg.comp (contDiff_proj e)
  have hGtb : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
      euclideanNorm (gradient (fun y => g (proj e y)) x) ≤ 1 * s := fun x hx =>
    (euclideanNorm_gradient_comp_proj_le he hg x).trans
      (mul_le_mul_of_nonneg_left (hsb _ (proj_mem_ball_inter_frontier he ht hx)) zero_le_one)
  have hvanT' := vanishesOnFrontierWithin_comp_proj he hg hvan
  have hM : 0 ≤ 1 * s := by linarith
  obtain ⟨heY, heL2, hwe, hGtm, hmv⟩ := meyersData hUo (proj_zero e) ht one_pos hs0
    hgπ.contDiffOn hGtb hu hvanT' hD₁0 hD0 hvolD
  have hu₁ := hu.mono hD₁D
  obtain ⟨φ, hφs, hφc, hφsupp, hφ0, hφ1, hφe, hφg⟩ := exists_cutoff_128 (d := d) ht
    (k := 112) (by norm_num)
  obtain ⟨φ₂, hφ₂s, hφ₂c, hφ₂supp, hφ₂0, hφ₂1, hφ₂e, hφ₂g⟩ := exists_cutoff_128 (d := d) ht
    (k := 114) (by norm_num)
  obtain ⟨φ₃, hφ₃s, hφ₃c, hφ₃supp, hφ₃0, hφ₃1, hφ₃e, hφ₃g⟩ := exists_cutoff_128 (d := d) ht
    (k := 116) (by norm_num)
  obtain ⟨p₀, hpD, hseg⟩ := hstar (15 / 16 * t) (by positivity) (by linarith)
  have hcut : ∀ z : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) z → HasCompactSupport z →
      tsupport z ⊆ ball 0 (15 / 16 * t) →
      H01 (ball 0 (15 / 16 * t) ∩ U) (fun x => z x * (u x - g (proj e x)))
        (fun x => z x • (G x - gradient (fun y => g (proj e y)) x) +
          (u x - g (proj e x)) • gradient z x) :=
    fun z hzs hzc hzV => Lemma331DataExtension.H01_cutoff_sub_of_contDiffOn hUo
      (t := 15 / 16 * t) (s := t) (by linarith) (by positivity) hpD hseg
      hgπ.contDiffOn hu₁ (HasWeakGradient.mono (ball_mono (by linarith)) hvanT') hzs hzc hzV
  have hv₁ := hcut φ hφs hφc (hφsupp.trans (ball_mono (by linarith)))
  have hv₂ := hcut φ₂ hφ₂s hφ₂c (hφ₂supp.trans (ball_mono (by linarith)))
  have hv₃ := hcut (fun y => φ₃ y * φ₃ y) (hφ₃s.mul hφ₃s) hφ₃c.mul_left
    (tsupport_mul_subset_left.trans (hφ₃supp.trans (ball_mono (by linarith))))
  have hφgm : AEStronglyMeasurable (gradient φ) (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) :=
    (continuous_gradient_of_contDiff (hφs.of_le (by simp))).aestronglyMeasurable
  have hφW : ∀ x ∈ (ball (0 : Vec d) (15 / 16 * t) ∩ U) \ (ball 0 (116 / 128 * t) ∩ U),
      gradient φ x = 0 := fun x hx => gradient_eq_zero_of_notMem_tsupport fun hxs =>
    hx.2 ⟨ball_mono (by linarith) (hφsupp hxs), hx.1.2⟩
  have hg3 := hG3 _ hD₁o hD₁0 (hfin _) _ (hball_m _) hWD₁ (fun x => u x - g (proj e x))
    (fun x => G x - gradient (fun y => g (proj e y)) x) φ φ₂ (4096 / t) (4096 / t)
    (by positivity) (by positivity) heL2.aestronglyMeasurable hv₂
    (fun x _ hx => hφ₂e x (ball_mono (by linarith) (hφsupp (by
      by_contra h; exact hx (gradient_eq_zero_of_notMem_tsupport h)))))
    (fun x _ => abs_le.2 ⟨by linarith [hφ₂0 x], hφ₂1 x⟩)
    (fun x hx => eq_zero_of_notMem_tsupport fun hxs =>
      hx.2 ⟨ball_mono (by linarith) (hφ₂supp hxs), hx.1.2⟩)
    (fun x _ => hφg x) (fun x _ => hφ₂g x) hφgm
  have h7c : ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      MemLp f 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U))) →
      negativeSobolevOneNorm (2 + δ) (ball 0 (15 / 16 * t) ∩ U) f F ≠ ⊤ →
      HasWeakDivergence (ball 0 (15 / 16 * t) ∩ U) (fun x => (A x).mulVec
        (φ x • (G x - gradient (fun y => g (proj e y)) x) +
          (u x - g (proj e x)) • gradient φ x) + F x) (fun x => -f x) →
      PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun x =>
          euclideanNorm (φ x • (G x - gradient (fun y => g (proj e y)) x) +
            (u x - g (proj e x)) • gradient φ x)) ≤
        ENNReal.ofReal C₇ * negativeSobolevOneNorm (2 + δ) (ball 0 (15 / 16 * t) ∩ U) f F := by
    intro f F hf hF hne hdv
    have hW1 : IsW1p (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun _ => 0)
        (fun _ => 0) :=
      ⟨memLp_const 0, memLp_const 0, (hasWeakGradient_const 0).mono (subset_univ _)⟩
    have hH : H01 (ball 0 (15 / 16 * t) ∩ U) (fun x => φ x * (u x - g (proj e x)) - 0)
        (fun x => (φ x • (G x - gradient (fun y => g (proj e y)) x) +
          (u x - g (proj e x)) • gradient φ x) - 0) := by
      simp only [sub_zero]
      exact hv₁
    have h := h7U (15 / 16 * t) (by positivity) (by linarith) (2 + δ) hp A
      (fun x => φ x * (u x - g (proj e x))) (fun _ => 0)
      (fun x => φ x • (G x - gradient (fun y => g (proj e y)) x) +
        (u x - g (proj e x)) • gradient φ x) (fun _ => 0) f F hW1 hH hf hF hne hdv
    have hzero : PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ))
        (fun _ => euclideanNorm (0 : Vec d)) = 0 := by
      rw [show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
      simp [PDE.eLpMeanNormOn]
    rwa [hmin, hzero, zero_add] at h
  have hYe_ne : ENNReal.ofReal ((128 / 15) ^ d) *
      ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
      ENNReal.ofReal (d * 1) * ENNReal.ofReal s ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hcore := local_estimate hd hΛ1 A hp ht hD₁o hD₁t (hball_m _) hWD₁ hW0 hκ hu₁.2.1 heL2
    hwe hM hGtm (fun x hx => hGtb x hx.1) (hdiv.mono' hD₁D) hφs hφc hφ0 hφ1 hφg hφW hφ₃s hφ₃0
    hφ₃1 (fun x hx => hφ₃e x hx.1) hφ₃g hv₃ hYe_ne heY hCs.le
    (fun f hf => hS _ hD₁o hD₁0 0 t ht hD₁t f hf) hCg.le hg3 h7c
  set P := ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
    ENNReal.ofReal s with hP
  have hMP : ENNReal.ofReal (1 * s) ≤ ENNReal.ofReal 1 * P := by
    rw [ENNReal.ofReal_mul zero_le_one]
    exact mul_le_mul' le_rfl le_add_self
  have hfinal : PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G x)) ≤ ENNReal.ofReal ((64 / 7) ^ d * c₈ + 1 + 1) * P := by
    refine (meyersGradient hUo ht hM (u := u) hGtb hu.2.1.aestronglyMeasurable hφe hB0 hvolB
      hp1).trans ?_
    calc _ ≤ ENNReal.ofReal ((64 / 7) ^ d) * (ENNReal.ofReal c₈ * P) + ENNReal.ofReal 1 * P :=
          add_le_add (mul_le_mul' le_rfl (hcore.trans (meyersConstants hΛ0 hC₇ hCs.le hCg.le
            zero_le_one _))) hMP
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add hk₃c zero_le_one]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  have hPt : P ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hGfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPt) hfinal
  have hvn := eLpMeanNormOn_ne_top_of_memLp hD₁0 (hfin _) (memLp_euclideanNorm_of_coord
    (fun i => hv₁.2.1.eval i))
  have hvLp := memLp_of_eLpMeanNormOn_ne_top hD₁0 (hfin _) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin _))) hvn)
    (hSob _ hD₁o hD₁0 (hfin _) _ _ hv₁))
  refine ⟨meyersW1p hUo ht hgπ.contDiffOn hmv hu hφe hvLp hB0 hGfin, ?_⟩
  rw [hSs]
  exact hfinal

end HalfSpaceL331

end QSH
