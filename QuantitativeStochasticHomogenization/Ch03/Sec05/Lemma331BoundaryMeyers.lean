import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331BoundaryMeyersCore
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainDensity
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformCharts
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# Lemma 3.31: the boundary Meyers estimate, uniform in the scale

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (pp. 111–112): the
two displays of the printed proof (p. 112), `boundaryMeyers_holds : BoundaryMeyersStatement`.
For `t ≤ T(U)`, with `D₁ = B_{15t/16} ∩ U`:
* `g̃ = g ∘ π` (piece `g1`, `exists_chartExtension`) has `u = g̃` on `B_t ∩ ∂U` and
  `|∇g̃| ≤ C₁ sup_{B_t ∩ ∂U} |∇g|` on `B_{15t/16}`;
* `e = u - g̃` cut off by `φ`, `φ₂`, `φ₃²` (cut-offs between `B_{kt/128}` and `B_{(k+1)t/128}`,
  `k = 112, 114, 116`) is in `H¹₀(D₁)` (piece `g2`, `H01_cutoff_sub_of_contDiffOn`, on the
  star-shaped `D₁`);
* Theorem C.7 on `D₁` with constants uniform in `t` (piece `g4`,
  `theorem_C_7_ball_inter_uniform`), the source bounds of piece `g3` and the Caccioppoli
  inequality give `local_estimate`;
* `G = ∇(φ e) + ∇g̃` on `B_{7t/8} ∩ U` and the volume ratios of the density bound
  `|B_t ∩ U| ≥ |B_{t/8}|` (`exists_hasBoundaryDensity_ball_inter`) give the estimate.

`boundaryMeyers_uniform`: `δ` before `γ` and the chart numbers `(L, H, r)` at `0`, and `C`, `T`
from these numbers before `U` (the uniform forms of the density, chart extension and star-shape
lemmas, `Theorem326UniformCharts`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

open Lemma331BoundaryMeyers

variable {d : ℕ}

private theorem le_add_ofReal {a b P : ℝ≥0∞} {α β : ℝ} (ha : a ≤ ENNReal.ofReal α * P)
    (hb : b ≤ ENNReal.ofReal β * P) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a + b ≤ ENNReal.ofReal (α + β) * P := by
  rw [ENNReal.ofReal_add hα hβ, add_mul]
  exact add_le_add ha hb

private theorem le_mul_ofReal {a P : ℝ≥0∞} {α γ : ℝ} (hγ : 0 ≤ γ)
    (ha : a ≤ ENNReal.ofReal α * P) : ENNReal.ofReal γ * a ≤ ENNReal.ofReal (γ * α) * P := by
  rw [ENNReal.ofReal_mul hγ, mul_assoc]
  exact mul_le_mul' le_rfl ha

/-- Filled gap (L331-unif): **the boundary Meyers estimate of Lemma 3.31, uniform in the
scale** (the two displays of the printed proof, p. 112), from pieces `g1`-`g4`. Uniform
form: `C` and `T` are chosen from the numbers `(L, H, r)` of a `C^{1,γ}` chart at `0`, before `U`:
`T = min T_D (min T₁ ρ₀)` with the radii of `exists_hasBoundaryDensity_ball_inter_uniform`,
`exists_chartExtension_uniform` and `exists_starShaped_ball_inter_uniform`. -/
theorem boundaryMeyers_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {γ : ℝ≥0}, 0 < γ → ∀ {L H r : ℝ}, 0 ≤ L → 0 ≤ H → 0 < r →
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ U : Set (Vec d), IsCkAlphaDomain 1 γ U →
      (0 : Vec d) ∈ frontier U → C1HolderChartAt U γ L H r →
    ∀ (a : CoefficientField d Λ) (ε t : ℝ), 0 < ε → 0 < t → t ≤ T →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 t ∩ U) u G →
      HasWeakDivergence (ball 0 t ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      IsW1p (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ)) u G ∧
      PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
            ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U,
              ENNReal.ofReal (euclideanNorm (gradient g x))) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨δ₇, hδ₇, C₇, hC₇, h7⟩ := theorem_C_7_ball_inter_of_density hd hΛ1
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
  refine ⟨δ, hδ0, fun {γ} hγ {L H r} hL hH hr => ?_⟩
  obtain ⟨TD, hTD, hdens⟩ := exists_hasBoundaryDensity_ball_inter_uniform d hγ (L := L) hH hr
  obtain ⟨T₁, C₁, hT₁, hC₁, hext⟩ := exists_chartExtension_uniform d (by omega) hγ hL hH hr
  obtain ⟨ρ₀, hρ₀, hstar⟩ := exists_starShaped_ball_inter_uniform d hγ (L := L) hH hr
  -- the constants
  have hk₁1 : (1 : ℝ) ≤ (128 / 15) ^ d := one_le_pow₀ (by norm_num)
  have hk₃1 : (1 : ℝ) ≤ (64 / 7) ^ d := one_le_pow₀ (by norm_num)
  have hcac0 : 0 ≤ cacConst d Λ ((1024 / 116) ^ d) := Real.sqrt_nonneg _
  set y : ℝ := (128 / 15) ^ d + d * C₁ with hy
  set z : ℝ := cacConst d Λ ((1024 / 116) ^ d) * (64 * y + Λ * C₁) with hz
  have hy0 : 0 ≤ y := add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hC₁.le)
  have hz0 : 0 ≤ z := mul_nonneg hcac0 (add_nonneg (mul_nonneg (by norm_num) hy0)
    (mul_nonneg hΛ0 hC₁.le))
  have hn1 : 0 ≤ Cs * Λ * 4096 := mul_nonneg (mul_nonneg hCs.le hΛ0) (by norm_num)
  have hn2 : 0 ≤ Λ * C₁ := mul_nonneg hΛ0 hC₁.le
  have hn3 : 0 ≤ Cg * 8192 := mul_nonneg hCg.le (by norm_num)
  have hn4 : 0 ≤ 4096 * y + z := add_nonneg (mul_nonneg (by norm_num) hy0) hz0
  set c₈ : ℝ := C₇ * (Cs * Λ * 4096 * (z + C₁) + (Λ * C₁ + Λ * (Cg * 8192 * (4096 * y + z))))
    with hc₈
  have hc₈0 : 0 ≤ c₈ := mul_nonneg hC₇ (add_nonneg (mul_nonneg hn1 (add_nonneg hz0 hC₁.le))
    (add_nonneg hn2 (mul_nonneg hΛ0 (mul_nonneg hn3 hn4))))
  have hk₃c : 0 ≤ (64 / 7 : ℝ) ^ d * c₈ := mul_nonneg (by linarith) hc₈0
  refine ⟨(64 / 7) ^ d * c₈ + C₁ + 1, min TD (min T₁ ρ₀), by linarith,
    lt_min hTD (lt_min hT₁ hρ₀), fun U hU h0 hC1 => ?_⟩
  have hUo : IsOpen U := hU.1
  have hdens := hdens U hUo h0 hC1
  have h7U := h7 hUo hdens
  obtain ⟨π, hπ0, hπC, hext⟩ := hext U hU h0 hC1
  have hstar := hstar U hUo h0 hC1
  intro a ε t hε ht htT g hg u G hu hdiv hvan
  have htTD : t ≤ TD := htT.trans (min_le_left _ _)
  have htT₁ : t ≤ T₁ := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htρ : t ≤ ρ₀ := htT.trans ((min_le_right _ _).trans (min_le_right _ _))
  set A := rescaledCoefficientField a hε.ne' with hA
  -- the domains `D = B_t ∩ U ⊇ D₁ = B_{15t/16} ∩ U ⊇ W = B_{116t/128} ∩ U ⊇ B = B_{7t/8} ∩ U`
  have hball_m : ∀ r : ℝ, MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    fun r => ((isOpen_ball 0 r).inter hUo).measurableSet
  have hD₁o : IsOpen (ball (0 : Vec d) (15 / 16 * t) ∩ U) := (isOpen_ball 0 _).inter hUo
  have hD₁D : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hD₁t : ball (0 : Vec d) (15 / 16 * t) ∩ U ⊆ ball 0 t := hD₁D.trans inter_subset_left
  have hWD₁ : ball (0 : Vec d) (116 / 128 * t) ∩ U ⊆ ball 0 (15 / 16 * t) ∩ U :=
    inter_subset_inter_left _ (ball_mono (by linarith))
  have hBD₁ : ball (0 : Vec d) (7 / 8 * t) ∩ U ⊆ ball 0 (15 / 16 * t) ∩ U :=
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
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (7 / 8 * t) ∩ U)) :=
    isFiniteMeasure_restrict.mpr (hfin _)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t ∩ U)) :=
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
  -- the boundary data `g̃ = g ∘ π`
  obtain ⟨s, hs0, hSs, hsb⟩ := exists_sup_gradient hg
    (K := ball (0 : Vec d) t ∩ frontier U) inter_subset_left
  obtain ⟨hπD, hext'⟩ := hext t ht htT₁
  obtain ⟨hgb, hvanT⟩ := hext' g hg
  have hvanT' := hvanT u G hvan
  have hgπ : ContDiffOn ℝ 1 (fun y => g (π y)) (ball 0 (2 * T₁)) := hg.comp_contDiffOn hπC
  have hgπ₁ : ContDiffOn ℝ 1 (fun y => g (π y)) (ball 0 (15 / 16 * t)) :=
    hgπ.mono (ball_mono (by linarith))
  have hM : 0 ≤ C₁ * s := mul_nonneg hC₁.le hs0
  have hGtb : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
      euclideanNorm (gradient (fun y => g (π y)) x) ≤ C₁ * s :=
    fun x hx => (hgb x hx).trans (mul_le_mul_of_nonneg_left (hsb _ (hπD x hx)) hC₁.le)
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
  -- `e = u - g̃` on `D₁`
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
          refine (Lemma331BoundaryMeyers.eLpMeanNormOn_le_of_volume_le hD₁D hD₁0 (hfin _) (hs := one_le_two)
            (hK := hk₁1) (hv := hvolD) _).trans (mul_le_mul' le_rfl (le_of_eq ?_))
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
  -- the cut-offs and piece `g2`
  obtain ⟨φ, hφs, hφc, hφsupp, hφ0, hφ1, hφe, hφg⟩ := exists_cutoff_128 (d := d) ht
    (k := 112) (by norm_num)
  obtain ⟨φ₂, hφ₂s, hφ₂c, hφ₂supp, hφ₂0, hφ₂1, hφ₂e, hφ₂g⟩ := exists_cutoff_128 (d := d) ht
    (k := 114) (by norm_num)
  obtain ⟨φ₃, hφ₃s, hφ₃c, hφ₃supp, hφ₃0, hφ₃1, hφ₃e, hφ₃g⟩ := exists_cutoff_128 (d := d) ht
    (k := 116) (by norm_num)
  obtain ⟨p₀, hpD, hseg⟩ := hstar (15 / 16 * t) (by positivity) (by linarith)
  have hcut : ∀ z : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) z → HasCompactSupport z →
      tsupport z ⊆ ball 0 (15 / 16 * t) →
      H01 (ball 0 (15 / 16 * t) ∩ U) (fun x => z x * (u x - g (π x)))
        (fun x => z x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient z x) :=
    fun z hzs hzc hzV => Lemma331DataExtension.H01_cutoff_sub_of_contDiffOn hUo
      (t := 15 / 16 * t) (s := t) (by linarith) (by positivity) hpD hseg
      (hgπ.mono (ball_mono (by linarith))) hu₁ (HasWeakGradient.mono (ball_mono (by linarith))
        hvanT') hzs hzc hzV
  have hv₁ := hcut φ hφs hφc (hφsupp.trans (ball_mono (by linarith)))
  have hv₂ := hcut φ₂ hφ₂s hφ₂c (hφ₂supp.trans (ball_mono (by linarith)))
  have hv₃ := hcut (fun y => φ₃ y * φ₃ y) (hφ₃s.mul hφ₃s) hφ₃c.mul_left
    (tsupport_mul_subset_left.trans (hφ₃supp.trans (ball_mono (by linarith))))
  have hφgm : AEStronglyMeasurable (gradient φ) (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) :=
    (continuous_gradient_of_contDiff (hφs.of_le (by simp))).aestronglyMeasurable
  have hφW : ∀ x ∈ (ball (0 : Vec d) (15 / 16 * t) ∩ U) \ (ball 0 (116 / 128 * t) ∩ U),
      gradient φ x = 0 := fun x hx => gradient_eq_zero_of_notMem_tsupport fun hxs =>
    hx.2 ⟨ball_mono (by linarith) (hφsupp hxs), hx.1.2⟩
  have hg3 := hG3 _ hD₁o hD₁0 (hfin _) _ (hball_m _) hWD₁ (fun x => u x - g (π x))
    (fun x => G x - gradient (fun y => g (π y)) x) φ φ₂ (4096 / t) (4096 / t) (by positivity)
    (by positivity) heL2.aestronglyMeasurable hv₂
    (fun x _ hx => hφ₂e x (ball_mono (by linarith) (hφsupp (by
      by_contra h; exact hx (gradient_eq_zero_of_notMem_tsupport h)))))
    (fun x _ => abs_le.2 ⟨by linarith [hφ₂0 x], hφ₂1 x⟩)
    (fun x hx => eq_zero_of_notMem_tsupport fun hxs =>
      hx.2 ⟨ball_mono (by linarith) (hφ₂supp hxs), hx.1.2⟩)
    (fun x _ => hφg x) (fun x _ => hφ₂g x) hφgm
  -- Theorem C.7 on `D₁` for `v = φ e`, `w = 0`
  have hzero : PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ))
      (fun _ => euclideanNorm (0 : Vec d)) = 0 := by
    rw [show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    simp [PDE.eLpMeanNormOn]
  have h7c : ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      MemLp f 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U)) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball 0 (15 / 16 * t) ∩ U))) →
      negativeSobolevOneNorm (2 + δ) (ball 0 (15 / 16 * t) ∩ U) f F ≠ ⊤ →
      HasWeakDivergence (ball 0 (15 / 16 * t) ∩ U) (fun x => (A x).mulVec
        (φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x) + F x)
        (fun x => -f x) →
      PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun x =>
          euclideanNorm (φ x • (G x - gradient (fun y => g (π y)) x) +
            (u x - g (π x)) • gradient φ x)) ≤
        ENNReal.ofReal C₇ * negativeSobolevOneNorm (2 + δ) (ball 0 (15 / 16 * t) ∩ U) f F := by
    intro f F hf hF hne hdv
    have hW1 : IsW1p (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun _ => 0)
        (fun _ => 0) := ⟨memLp_const 0, memLp_const 0, (hasWeakGradient_const 0).mono (subset_univ _)⟩
    have hH : H01 (ball 0 (15 / 16 * t) ∩ U) (fun x => φ x * (u x - g (π x)) - 0)
        (fun x => (φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x)
          - 0) := by
      simp only [sub_zero]
      exact hv₁
    have h := h7U (15 / 16 * t) (by positivity) (by linarith) (2 + δ) hp A
      (fun x => φ x * (u x - g (π x))) (fun _ => 0)
      (fun x => φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x)
      (fun _ => 0) f F hW1 hH hf hF hne hdv
    rwa [hmin, hzero, zero_add] at h
  have hcore := local_estimate hd hΛ1 A hp ht hD₁o hD₁t (hball_m _) hWD₁ hW0 hκ hu₁.2.1 heL2
    hwe hM hGtm (fun x hx => hGtb x hx.1) (hdiv.mono' hD₁D) hφs hφc hφ0 hφ1 hφg hφW hφ₃s hφ₃0
    hφ₃1 (fun x hx => hφ₃e x hx.1) hφ₃g hv₃ hYe_ne heY hCs.le
    (fun f hf => hS _ hD₁o hD₁0 0 t ht hD₁t f hf) hCg.le hg3 h7c
  -- `G = ∇(φ e) + ∇g̃` on `B_{7t/8} ∩ U`
  have hBv : ∀ x ∈ ball (0 : Vec d) (7 / 8 * t) ∩ U, G x =
      (φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x) +
        gradient (fun y => g (π y)) x := fun x hx => by
    have h1 : φ x = 1 := hφe x (ball_mono (by linarith) hx.1)
    have h2 : gradient φ x = 0 := gradient_eq_zero_of_eq_one hφe (ball_mono (by linarith) hx.1)
    rw [h1, h2, one_smul, smul_zero, add_zero, sub_add_cancel]
  have hGB : PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G x)) ≤ ENNReal.ofReal ((64 / 7) ^ d) *
        PDE.eLpMeanNormOn (ball 0 (15 / 16 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun x =>
          euclideanNorm (φ x • (G x - gradient (fun y => g (π y)) x) +
            (u x - g (π x)) • gradient φ x)) + ENNReal.ofReal (C₁ * s) := by
    calc PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x))
        ≤ PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ)) (fun x =>
            euclideanNorm (φ x • (G x - gradient (fun y => g (π y)) x) +
              (u x - g (π x)) • gradient φ x) + C₁ * s) := by
          refine eLpMeanNormOn_le_of_le (hball_m _) _
            (continuous_euclideanNorm'.comp_aestronglyMeasurable
              (hu.2.1.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono (hBD₁.trans hD₁D) le_rfl))) fun x hx => ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _),
            abs_of_nonneg (add_nonneg (euclideanNorm_nonneg _) hM)]
          calc euclideanNorm (G x) = euclideanNorm
                ((φ x • (G x - gradient (fun y => g (π y)) x) + (u x - g (π x)) • gradient φ x) +
                  gradient (fun y => g (π y)) x) := congrArg _ (hBv x hx)
            _ ≤ _ := euclideanNorm_add_le _ _
            _ ≤ _ := add_le_add le_rfl (hGtb x (ball_mono (by linarith) hx.1))
      _ ≤ _ := eLpMeanNormOn_add_const_le (hball_m _) hB0 (hfin _) hp1 hM _
      _ ≤ _ := add_le_add (Lemma331BoundaryMeyers.eLpMeanNormOn_le_of_volume_le hBD₁ hB0 (hfin _) (hs := hp1)
          (hK := hk₃1) (hv := hvolB) _)
          le_rfl
  -- the constants
  set P := X + ENNReal.ofReal s with hP
  have hYP : Ye ≤ ENNReal.ofReal y * P := le_add_ofReal (mul_le_mul' le_rfl le_self_add)
    (mul_le_mul' le_rfl le_add_self) (by linarith) (mul_nonneg (Nat.cast_nonneg _) hC₁.le)
  have hΛMP : ENNReal.ofReal (Λ * (C₁ * s)) ≤ ENNReal.ofReal (Λ * C₁) * P := by
    rw [show Λ * (C₁ * s) = Λ * C₁ * s by ring, ENNReal.ofReal_mul hn2]
    exact mul_le_mul' le_rfl le_add_self
  have hMP : ENNReal.ofReal (C₁ * s) ≤ ENNReal.ofReal C₁ * P := by
    rw [ENNReal.ofReal_mul hC₁.le]
    exact mul_le_mul' le_rfl le_add_self
  have hZP : ENNReal.ofReal (cacConst d Λ ((1024 / 116) ^ d)) *
      (ENNReal.ofReal 64 * Ye + ENNReal.ofReal (Λ * (C₁ * s))) ≤ ENNReal.ofReal z * P :=
    le_mul_ofReal hcac0 (le_add_ofReal (le_mul_ofReal (by norm_num) hYP) hΛMP
      (mul_nonneg (by norm_num) hy0) hn2)
  have hcP := le_mul_ofReal hC₇ (le_add_ofReal
    (le_mul_ofReal hn1 (le_add_ofReal hZP hMP hz0 hC₁.le))
    (le_add_ofReal hΛMP (le_mul_ofReal hΛ0 (le_mul_ofReal hn3
      (le_add_ofReal (le_mul_ofReal (by norm_num) hYP) hZP (mul_nonneg (by norm_num) hy0) hz0)))
      hn2 (mul_nonneg hΛ0 (mul_nonneg hn3 hn4)))
    (mul_nonneg hn1 (add_nonneg hz0 hC₁.le)) (add_nonneg hn2 (mul_nonneg hΛ0 (mul_nonneg hn3 hn4))))
  have hfinal : PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G x)) ≤ ENNReal.ofReal ((64 / 7) ^ d * c₈ + C₁ + 1) * P := by
    refine hGB.trans ?_
    calc _ ≤ ENNReal.ofReal ((64 / 7) ^ d) * (ENNReal.ofReal c₈ * P) + ENNReal.ofReal C₁ * P :=
          add_le_add (mul_le_mul' le_rfl (hcore.trans hcP)) hMP
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← add_mul,
            ← ENNReal.ofReal_add hk₃c hC₁.le]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  have hPt : P ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hGfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPt) hfinal
  refine ⟨⟨?_, ?_, hu.2.2.mono (hBD₁.trans hD₁D)⟩, ?_⟩
  · -- `u = φ e + g̃` on `B_{7t/8} ∩ U`
    have hvn := eLpMeanNormOn_ne_top_of_memLp hD₁0 (hfin _) (memLp_euclideanNorm_of_coord
      (fun i => hv₁.2.1.eval i))
    have hvLp := memLp_of_eLpMeanNormOn_ne_top hD₁0 (hfin _) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin _))) hvn)
      (hSob _ hD₁o hD₁0 (hfin _) _ _ hv₁))
    have hgB : MemLp (fun x => g (π x)) (ENNReal.ofReal (2 + δ))
        (volume.restrict (ball 0 (7 / 8 * t) ∩ U)) :=
      MemLp.of_bound (hgπm _ (inter_subset_left.trans (ball_mono (by linarith))))
        (|g 0| + d * (C₁ * s) * t) ((ae_restrict_iff' (hball_m _)).2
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
  · rw [hSs]
    exact hfinal

/-- Filled gap (L331-unif): **the boundary Meyers estimate of Lemma 3.31, uniform in the
scale** (`boundaryMeyers_uniform` with the chart numbers of `U` at `0`). -/
theorem boundaryMeyers_holds : BoundaryMeyersStatement := by
  intro d Λ hd hΛ
  obtain ⟨δ, hδ, h⟩ := boundaryMeyers_uniform hd hΛ
  refine ⟨δ, hδ, fun γ U hγ _ hU h0 => ?_⟩
  obtain ⟨L, H, r, -, hL, hH, hr, -, hC1, -⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨C, T, hC, hT, hall⟩ := h hγ hL hH hr
  exact ⟨C, T, hC, hT, hall U hU h0 hC1⟩

end QSH
