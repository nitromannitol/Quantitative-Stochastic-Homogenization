import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.Ch07.Sec02.RelativeDoubling
import QuantitativeStochasticHomogenization.AppC.LipschitzCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Lemma 7.15, Step 2 on `U`: the function `f` and the pointwise bound (7.38)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 2, with `Ũ = U` and `u^ε_1 = u` (the global form of
Theorem 7.7, `theorem_7_7_global_statement`).

For a scale function `ρ` and a function `w ∈ L²(ℝ^d)` (in the application the zero extension
`1_U u` of `u ∈ H¹₀(U)`), the function of Step 2 is
`f(x) = sup_{r ≥ ρ(x)} r⁻¹ ‖w - (w)_{B_r(x)}‖_{L̲²(B_r(x))}` (`lemma715F`). All the radii
`r ≥ ρ(x)` enter, as in the print; the supremum is finite because
`r⁻¹ ‖w - (w)_{B_r(x)}‖_{L̲²(B_r(x))} ≤ ρ(x)⁻¹ |B_{ρ(x)}|^{-1/2} ‖w‖_{L²(ℝ^d)}`. The function is
stated for a general `w`, so that the same definition gives the functions `f_{x,r}` of Step 2
(with `w` the extension of the replacement `v_r`).

* `scaledOscillation_le_of_memLp`, `lemma715F_le_of_memLp`: the bound above;
* `measurable_lemma715F`: `f` is measurable (the supremum is a supremum over rational radii, by
  the continuity in `r`), and `memLp_lemma715F`: `f ∈ L²(U)` for bounded `U` and continuous
  positive `ρ`;
* `H01.h1_ball_indicator`: the zero extension of `u ∈ H¹₀(U)` is in `H¹` of every ball;
* `coarsenedMaximalFunction_le_lemma715F` (7.38): for `u ∈ H¹₀(U)` solving
  `-∇·(a∇u) = ∇·F` in `U` and `x ∈ U`,
  `M_ρ(1_U|∇u|²)(x) ≤ C f(x)² + C M_ρ(1_U|F|²)(x)` with `f = lemma715F ρ (1_U u)`. A radius `r`
  is treated by the interior Caccioppoli inequality if `B_{2r}(x) ⊆ U`, by the global
  Caccioppoli inequality (Lemma C.8) at a boundary point `z ∈ B_{2r}(x)` otherwise, and by the
  global energy estimate (the first part of Lemma C.8) if `B_r(x) ⊇ U`. The reabsorption is the
  printed one (`scalarRms_le_of_volume_inter_le`, `integral_sq_le_of_volume_diff_ge`): the triangle
  inequality `‖w‖_{L̲²(B)} ≤ ‖w - (w)_B‖_{L̲²(B)} + |(w)_B|`, Hölder's inequality on
  `{w ≠ 0} ⊆ B ∩ U` with `|B ∩ U| ≤ (1 - c)|B|`, where the exterior density of `U` gives
  `|B \ U| ≥ c |B|` (`exists_volume_real_ball_diff_ge_of_isLipschitzDomain`), and the reabsorption;
* `lemma715F_le_mul_lemma715F`: if `ρ(x) ≥ 4r`, then `f(y) ≤ C f(z)` for `y, z ∈ B_r(x)`, and
  `lemma715F_le_mul_scalarRms`: `f(y) ≤ C ‖f‖_{L̲²(S)}` for every `S ⊆ B_r(x)` of positive measure.
  These give (7.31)-(7.32) of Lemma 7.8 for the radii below the scale with `f_{x,r} = f` (a
  point the print does not spell out).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized norms and zero extensions -/

private theorem euclideanNorm_self_sub_gs (x : Vec d) : euclideanNorm (x - x) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem vectorRms_sq_gs (V : Set (Vec d)) (G : Vec d → Vec d) :
    vectorRms volume V G ^ 2 = (volume.real V)⁻¹ * ∫ y in V, euclideanSq (G y) := by
  unfold vectorRms
  rw [Real.sq_sqrt (by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => euclideanSq_nonneg' _)), setAverage_eq, smul_eq_mul]

private theorem scalarRms_sq_gs (V : Set (Vec d)) (h : Vec d → ℝ) :
    scalarRms volume V h ^ 2 = (volume.real V)⁻¹ * ∫ y in V, h y ^ 2 := by
  unfold scalarRms
  rw [Real.sq_sqrt (by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => sq_nonneg _)), setAverage_eq, smul_eq_mul]

private theorem measureReal_mul_vectorRms_sq_gs {V : Set (Vec d)} (hV : volume.real V ≠ 0)
    (G : Vec d → Vec d) :
    volume.real V * vectorRms volume V G ^ 2 = ∫ y in V, euclideanSq (G y) := by
  rw [vectorRms_sq_gs, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]

private theorem setIntegral_sq_indicator_gs {S : Set (Vec d)} (hS : MeasurableSet S)
    (V : Set (Vec d)) (u : Vec d → ℝ) :
    ∫ y in V, (S.indicator u y) ^ 2 = ∫ y in V ∩ S, u y ^ 2 := by
  have e : (fun y => (S.indicator u y) ^ 2) = S.indicator (fun y => u y ^ 2) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [e, integral_indicator hS, Measure.restrict_restrict hS, inter_comm]

/-- `|G|²` is integrable on `S` when the coordinates of `G` are in `L²(S)`. -/
theorem integrableOn_euclideanSq_of_coord {S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict S)) :
    IntegrableOn (fun y => euclideanSq (G y)) S := by
  have h := (memLp_euclideanNorm_of_coord hG).integrable_sq
  have e : (fun y => euclideanNorm (G y) ^ 2) = fun y => euclideanSq (G y) := by
    funext y
    unfold euclideanNorm
    exact Real.sq_sqrt (euclideanSq_nonneg' _)
  rwa [e] at h

/-- The zero extension of `u ∈ H¹₀(U)` (`U` open and bounded) is in `H¹(B_r(x))` for every ball,
with the zero extension of `∇u` as weak gradient. -/
theorem H01.h1_ball_indicator {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H01 U u g) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (x : Vec d) (r : ℝ) :
    H1 (ball x r) (U.indicator u) (U.indicator g) := by
  obtain ⟨R, hR, hUR⟩ := exists_ball_zero_subset_of_isBounded hUb
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hUV : U ⊆ ball (0 : Vec d) (R + euclideanNorm x + |r|) :=
    hUR.trans (ball_subset_ball_of_norm (by
      rw [euclideanNorm_self_sub_gs]
      linarith [abs_nonneg r]))
  have hxV : ball x r ⊆ ball (0 : Vec d) (R + euclideanNorm x + |r|) :=
    ball_subset_ball_of_norm (by
      rw [sub_zero]
      linarith [le_abs_self r])
  have h := hu.zero_extend hUo (isOpen_ball _ _) (isBounded_ball _ _) hUV
  have hmono : volume.restrict (ball x r) ≤
      volume.restrict (ball (0 : Vec d) (R + euclideanNorm x + |r|)) :=
    Measure.restrict_mono hxV le_rfl
  exact ⟨h.1.mono_measure hmono, h.2.1.mono_measure hmono, h.2.2.1.mono hxV⟩

/-! ## The function of Step 2 -/

/-- **The function `f` of Step 2 of the proof of Lemma 7.15**:
`f(x) = sup_{r ≥ ρ(x)} r⁻¹ ‖w - (w)_{B_r(x)}‖_{L̲²(B_r(x))}`. In the proof `w` is the zero
extension of the solution (for `f`) or of the replacement `v_r` (for `f_{x,r}`); it is meaningful
for `w ∈ L²(ℝ^d)` and `ρ(x) > 0`. -/
def lemma715F (ρ : Vec d → ℝ) (w : Vec d → ℝ) (x : Vec d) : ℝ :=
  ⨆ r : Set.Ici (ρ x), scaledOscillation w x r

/-- `r⁻¹ ‖w - (w)_{B_r(x)}‖_{L̲²(B_r(x))} ≤ s⁻¹ (|B_s|⁻¹ ∫ w²)^{1/2}` for `0 < s ≤ r`. -/
theorem scaledOscillation_le_of_memLp {w : Vec d → ℝ} (hw : MemLp w 2 volume) (x : Vec d)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    scaledOscillation w x r ≤ s⁻¹ * Real.sqrt
      ((s ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y, w y ^ 2) := by
  have hr : 0 < r := hs.trans_le hsr
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have h1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' x r)
    (hw.restrict (ball x r)) 0
  have h2 : scalarRms volume (ball x r) (fun y => w y - 0) ≤ Real.sqrt
      ((s ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y, w y ^ 2) := by
    unfold scalarRms
    refine Real.sqrt_le_sqrt ?_
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq_pow_mul x hr]
    simp only [sub_zero]
    have hI : ∫ y in ball x r, w y ^ 2 ≤ ∫ y, w y ^ 2 :=
      setIntegral_le_integral hw.integrable_sq (Filter.Eventually.of_forall fun y => sq_nonneg _)
    have hrs : s ^ d * volume.real (ball (0 : Vec d) 1) ≤
        r ^ d * volume.real (ball (0 : Vec d) 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr d) hV1.le
    calc (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y in ball x r, w y ^ 2
        ≤ (s ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y in ball x r, w y ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hrs)
            (integral_nonneg fun y => sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (by positivity)
  unfold scaledOscillation
  calc r⁻¹ * scalarRms volume (ball x r) (fun y => w y - ⨍ z in ball x r, w z)
      ≤ s⁻¹ * scalarRms volume (ball x r) (fun y => w y - 0) :=
        mul_le_mul (inv_anti₀ hs hsr) h1 (Real.sqrt_nonneg _) (inv_nonneg.2 hs.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs.le)

theorem bddAbove_scaledOscillation_Ici {w : Vec d → ℝ} (hw : MemLp w 2 volume) (x : Vec d)
    {a : ℝ} (ha : 0 < a) :
    BddAbove (Set.range fun r : Set.Ici a => scaledOscillation w x r) := by
  refine ⟨a⁻¹ * Real.sqrt ((a ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y, w y ^ 2), ?_⟩
  rintro _ ⟨⟨r, hr⟩, rfl⟩
  exact scaledOscillation_le_of_memLp hw x ha hr

theorem scaledOscillation_le_lemma715F {ρ : Vec d → ℝ} {w : Vec d → ℝ} (hw : MemLp w 2 volume)
    {x : Vec d} (hρ : 0 < ρ x) {r : ℝ} (hr : ρ x ≤ r) :
    scaledOscillation w x r ≤ lemma715F ρ w x :=
  le_ciSup (bddAbove_scaledOscillation_Ici hw x hρ) (⟨r, hr⟩ : Set.Ici (ρ x))

theorem lemma715F_le_of_forall {ρ : Vec d → ℝ} {w : Vec d → ℝ} {x : Vec d} {c : ℝ}
    (h : ∀ r : ℝ, ρ x ≤ r → scaledOscillation w x r ≤ c) : lemma715F ρ w x ≤ c := by
  have : Nonempty (Set.Ici (ρ x)) := ⟨⟨ρ x, Set.mem_Ici.2 le_rfl⟩⟩
  exact ciSup_le fun r : Set.Ici (ρ x) => h r.1 r.2

theorem lemma715F_nonneg {ρ : Vec d → ℝ} {w : Vec d → ℝ} (hw : MemLp w 2 volume) {x : Vec d}
    (hρ : 0 < ρ x) : 0 ≤ lemma715F ρ w x :=
  (scaledOscillation_nonneg w x hρ.le).trans (scaledOscillation_le_lemma715F hw hρ le_rfl)

/-- **The bound of `f` by the `L²` norm**: `f(x) ≤ s⁻¹ (|B_s|⁻¹ ∫ w²)^{1/2}` for `0 < s ≤ ρ(x)`. -/
theorem lemma715F_le_of_memLp {ρ : Vec d → ℝ} {w : Vec d → ℝ} (hw : MemLp w 2 volume)
    {x : Vec d} {s : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ x) :
    lemma715F ρ w x ≤ s⁻¹ * Real.sqrt
      ((s ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y, w y ^ 2) :=
  lemma715F_le_of_forall fun _ hr => scaledOscillation_le_of_memLp hw x hs (hsρ.trans hr)

/-- `f` depends only on the class of `w` in `L²`. -/
theorem lemma715F_congr_ae {ρ : Vec d → ℝ} {w w' : Vec d → ℝ} (h : w =ᵐ[volume] w') :
    lemma715F ρ w = lemma715F ρ w' := by
  funext x
  unfold lemma715F
  exact iSup_congr fun r => scaledOscillation_congr_ae (ae_restrict_of_ae h)

/-! ## Measurability of `f` and `f ∈ L²(U)` -/

/-- The supremum over `r ≥ ρ(x)` is the supremum over the rational radii `q ≥ ρ(x)`. -/
private theorem lemma715F_eq_iSup_rat_gs {ρ : Vec d → ℝ} {w : Vec d → ℝ}
    (hw : MemLp w 2 volume) {x : Vec d} (hρ : 0 < ρ x) :
    lemma715F ρ w x = ⨆ q : ℚ, if ρ x ≤ (q : ℝ) then scaledOscillation w x q else 0 := by
  obtain ⟨B, hB⟩ := bddAbove_scaledOscillation_Ici hw x hρ
  have hbq : BddAbove (Set.range fun q : ℚ =>
      if ρ x ≤ (q : ℝ) then scaledOscillation w x q else 0) := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨q, rfl⟩
    by_cases h : ρ x ≤ (q : ℝ)
    · simp only [h, ↓reduceIte]
      exact (hB ⟨⟨q, h⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte]
      exact le_max_right _ _
  apply le_antisymm
  · refine lemma715F_le_of_forall fun r hr => ?_
    have hr0 : 0 < r := hρ.trans_le hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ :=
      Metric.continuousAt_iff.1 (continuousAt_scaledOscillation hw x hr0) ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + δ by linarith)
    have hq : ρ x ≤ (q : ℝ) := hr.trans hq1.le
    have hd : dist (q : ℝ) r < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h1 := hδε hd
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : scaledOscillation w x q ≤
        ⨆ q : ℚ, (if ρ x ≤ (q : ℝ) then scaledOscillation w x q else 0) := by
      have := le_ciSup hbq q
      simp only [hq, ↓reduceIte] at this
      exact this
    linarith [h1.1]
  · refine ciSup_le fun q => ?_
    by_cases h : ρ x ≤ (q : ℝ)
    · simp only [h, ↓reduceIte]
      exact scaledOscillation_le_lemma715F hw hρ h
    · simp only [h, ↓reduceIte]
      exact lemma715F_nonneg hw hρ

/-- **Measurability of `f`**, for a measurable positive `ρ` and `w ∈ L²(ℝ^d)`. -/
theorem measurable_lemma715F {ρ : Vec d → ℝ} (hρm : Measurable ρ) (hρpos : ∀ x, 0 < ρ x)
    {w : Vec d → ℝ} (hw : MemLp w 2 volume) : Measurable (lemma715F ρ w) := by
  have hae := hw.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable (hw.aestronglyMeasurable.mk w) :=
    hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hL : MemLp (hw.aestronglyMeasurable.mk w) 2 volume := hw.ae_eq hae
  rw [lemma715F_congr_ae hae]
  have e : lemma715F ρ (hw.aestronglyMeasurable.mk w) = fun x =>
      ⨆ q : ℚ, if ρ x ≤ (q : ℝ) then scaledOscillation (hw.aestronglyMeasurable.mk w) x q
        else 0 :=
    funext fun x => lemma715F_eq_iSup_rat_gs hL (hρpos x)
  rw [e]
  exact Measurable.iSup fun q => Measurable.ite (measurableSet_le hρm measurable_const)
    (measurable_scaledOscillation hm _) measurable_const

/-- **`f ∈ L²(U)`** for bounded `U`, continuous positive `ρ` and `w ∈ L²(ℝ^d)`: `ρ` is bounded
below on the compact set `closure U`, and `f(x) ≤ s⁻¹ (|B_s|⁻¹ ∫ w²)^{1/2}` for `s ≤ ρ(x)`. -/
theorem memLp_lemma715F {ρ : Vec d → ℝ} (hρc : Continuous ρ) (hρpos : ∀ x, 0 < ρ x)
    {w : Vec d → ℝ} (hw : MemLp w 2 volume) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    MemLp (lemma715F ρ w) 2 (volume.restrict U) := by
  obtain ⟨K, hK⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    ((hρc.inv₀ fun x => (hρpos x).ne').continuousOn)
  have hK1 : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : 0 < (max K 1)⁻¹ := inv_pos.2 hK1
  have hmρ : ∀ x ∈ closure U, (max K 1)⁻¹ ≤ ρ x := by
    intro x hx
    have h1 := hK x hx
    rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.2 (hρpos x))] at h1
    calc (max K 1)⁻¹ ≤ ((ρ x)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.2 (hρpos x)) (h1.trans (le_max_left _ _))
      _ = ρ x := inv_inv _
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  refine MemLp.of_bound (measurable_lemma715F hρc.measurable hρpos hw).aestronglyMeasurable
    ((max K 1)⁻¹⁻¹ * Real.sqrt (((max K 1)⁻¹ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
      ∫ y, w y ^ 2)) ?_
  refine ae_restrict_of_ae_restrict_of_subset subset_closure
    ((ae_restrict_iff' isClosed_closure.measurableSet).2 (Filter.Eventually.of_forall
      fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (lemma715F_nonneg hw (hρpos x))]
  exact lemma715F_le_of_memLp hw hm (hmρ x hx)

/-! ## The reabsorption (E7) -/

/-- The factor `(1 - θ^{1/2})⁻¹` of the reabsorption in (7.38), for `|B ∩ U| ≤ θ |B|`. -/
def meanAbsorptionFactor (θ : ℝ) : ℝ := (1 - Real.sqrt θ)⁻¹

theorem meanAbsorptionFactor_pos {θ : ℝ} (hθ : θ < 1) : 0 < meanAbsorptionFactor θ := by
  unfold meanAbsorptionFactor
  have : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hθ
  exact inv_pos.2 (by linarith)

theorem one_le_meanAbsorptionFactor {θ : ℝ} (hθ : θ < 1) : 1 ≤ meanAbsorptionFactor θ := by
  unfold meanAbsorptionFactor
  have h1 : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hθ
  rw [one_le_inv₀ (by linarith)]
  linarith [Real.sqrt_nonneg θ]

/-- **The reabsorption of (7.38)**, as printed (AKM 18156-18186): if `w` vanishes outside `U` and
`|B ∩ U| ≤ θ |B|` with `θ < 1`, then `‖w‖_{L̲²(B)} ≤ (1 - θ^{1/2})⁻¹ ‖w - (w)_B‖_{L̲²(B)}`. The
triangle inequality gives `‖w‖_{L̲²(B)} ≤ ‖w - (w)_B‖_{L̲²(B)} + |(w)_B|`; Hölder's inequality on
`{w ≠ 0} ⊆ B ∩ U` gives `|(w)_B| ≤ (|B ∩ U|/|B|)^{1/2} ‖w‖_{L̲²(B)} ≤ θ^{1/2} ‖w‖_{L̲²(B)}`; the
last term is reabsorbed. -/
theorem scalarRms_le_of_volume_inter_le {B U : Set (Vec d)}
    (hUm : MeasurableSet U) (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) (hw0 : ∀ y, y ∉ U → w y = 0) {θ : ℝ} (hθ1 : θ < 1)
    (hθ : volume.real (B ∩ U) ≤ θ * volume.real B) :
    scalarRms volume B w ≤
      meanAbsorptionFactor θ * scalarRms volume B (fun x => w x - ⨍ y in B, w y) := by
  have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBt
  have hV : 0 < volume.real B := ENNReal.toReal_pos hB0 hBt
  set m : ℝ := ⨍ y in B, w y with hm
  set N := scalarRms volume B w with hN
  set D := scalarRms volume B (fun x => w x - m) with hD
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  -- the triangle inequality for the mean
  have hc : MemLp (fun _ : Vec d => m) 2 (volume.restrict B) := memLp_const m
  have hfm : MemLp (fun x => w x - m) 2 (volume.restrict B) := hw.sub hc
  have hconst : scalarRms volume B (fun _ => m) = |m| := by
    show Real.sqrt (⨍ _ in B, m ^ 2) = |m|
    rw [setAverage_const hB0 hBt, Real.sqrt_sq_eq_abs]
  have htri : N ≤ D + |m| := by
    have hadd := scalarRms_add_le hfm hc
    rw [hconst] at hadd
    have e : (fun x => (w x - m) + m) = w := funext fun x => by ring
    rw [e] at hadd
    exact hadd
  -- Hölder's inequality on `{w ≠ 0} ⊆ B ∩ U`
  have hwU : ∀ y, U.indicator w y = w y := fun y => by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hw0 y hy]
  have hI : ∫ y in B, w y = ∫ y in B ∩ U, w y := by
    rw [← setIntegral_indicator hUm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hwU y).symm)
  have hw2 : Integrable (fun y => w y ^ 2) (volume.restrict B) := hw.integrable_sq
  have hBUt : volume (B ∩ U) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hBt.lt_top).ne
  have hCS : (∫ y in B ∩ U, w y) ^ 2 ≤ volume.real (B ∩ U) * ∫ y in B, w y ^ 2 := by
    have hsub : ∫ y in B ∩ U, w y ^ 2 ≤ ∫ y in B, w y ^ 2 :=
      setIntegral_mono_set hw2 (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (Filter.Eventually.of_forall fun y hy => hy.1)
    by_cases hS0 : volume (B ∩ U) = 0
    · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure, sq, zero_mul]
      exact mul_nonneg measureReal_nonneg (integral_nonneg fun y => sq_nonneg _)
    · have hS : 0 < volume.real (B ∩ U) := ENNReal.toReal_pos hS0 hBUt
      have hJ := sq_setAverage_le hS0 hBUt
        ((show IntegrableOn w B volume from hw.integrable one_le_two).mono_set inter_subset_left)
        ((show IntegrableOn (fun y => w y ^ 2) B volume from hw2).mono_set inter_subset_left)
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at hJ
      have h1 : (∫ y in B ∩ U, w y) ^ 2 ≤ volume.real (B ∩ U) * ∫ y in B ∩ U, w y ^ 2 := by
        have e1 : (∫ y in B ∩ U, w y) ^ 2 = volume.real (B ∩ U) ^ 2 *
            ((volume.real (B ∩ U))⁻¹ * ∫ y in B ∩ U, w y) ^ 2 := by
          field_simp
        have e2 : volume.real (B ∩ U) * ∫ y in B ∩ U, w y ^ 2 = volume.real (B ∩ U) ^ 2 *
            ((volume.real (B ∩ U))⁻¹ * ∫ y in B ∩ U, w y ^ 2) := by
          field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left hsub hS.le)
  have hm2 : m ^ 2 ≤ θ * N ^ 2 := by
    have hN2 : N ^ 2 = (volume.real B)⁻¹ * ∫ y in B, w y ^ 2 := scalarRms_sq_gs B w
    have hmI : m = (volume.real B)⁻¹ * ∫ y in B ∩ U, w y := by
      rw [hm, setAverage_eq, smul_eq_mul, hI]
    rw [hN2, hmI, mul_pow]
    have hint0 : 0 ≤ ∫ y in B, w y ^ 2 := integral_nonneg fun y => sq_nonneg _
    calc (volume.real B)⁻¹ ^ 2 * (∫ y in B ∩ U, w y) ^ 2
        ≤ (volume.real B)⁻¹ ^ 2 * (volume.real (B ∩ U) * ∫ y in B, w y ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ ≤ (volume.real B)⁻¹ ^ 2 * (θ * volume.real B * ∫ y in B, w y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ hint0) (sq_nonneg _)
      _ = θ * ((volume.real B)⁻¹ * ∫ y in B, w y ^ 2) := by
          field_simp
  have hmN : |m| ≤ Real.sqrt θ * N := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hN0, ← Real.sqrt_mul' θ (sq_nonneg N)]
    exact Real.sqrt_le_sqrt hm2
  -- the reabsorption
  have hs1 : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hθ1
  have hpos : 0 < 1 - Real.sqrt θ := by linarith
  have key : (1 - Real.sqrt θ) * N ≤ D := by linarith
  unfold meanAbsorptionFactor
  rw [← div_eq_inv_mul, le_div_iff₀' hpos]
  exact key

/-- **The reabsorption of (7.38)** in squared form: if `w` vanishes outside `U` and
`|B \ U| ≥ c |B|`, then `|B ∩ U| ≤ (1 - c) |B|` and, by `scalarRms_le_of_volume_inter_le`,
`∫_B w² ≤ (1 - (1 - c)^{1/2})⁻² ∫_B |w - (w)_B|²`. -/
theorem integral_sq_le_of_volume_diff_ge {B U : Set (Vec d)}
    (hBt : volume B ≠ ⊤) (hUm : MeasurableSet U) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) (hw0 : ∀ y, y ∉ U → w y = 0) {c : ℝ} (hc : 0 < c)
    (hden : c * volume.real B ≤ volume.real (B \ U)) :
    ∫ y in B, w y ^ 2 ≤
      meanAbsorptionFactor (1 - c) ^ 2 * ∫ y in B, (w y - ⨍ z in B, w z) ^ 2 := by
  by_cases hB0 : volume B = 0
  · rw [Measure.restrict_eq_zero.2 hB0, integral_zero_measure, integral_zero_measure, mul_zero]
  have hV : 0 < volume.real B := ENNReal.toReal_pos hB0 hBt
  have hθ : volume.real (B ∩ U) ≤ (1 - c) * volume.real B := by
    have e := measureReal_inter_add_sdiff (μ := volume) (s := B) hUm hBt
    linarith
  have h := scalarRms_le_of_volume_inter_le hUm hB0 hBt hw hw0 (by linarith) hθ
  have h2 := pow_le_pow_left₀ (scalarRms_nonneg B w) h 2
  rw [mul_pow, scalarRms_sq_gs, scalarRms_sq_gs] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hV.le
  have e1 : volume.real B * ((volume.real B)⁻¹ * ∫ y in B, w y ^ 2) = ∫ y in B, w y ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have e2 : volume.real B * (meanAbsorptionFactor (1 - c) ^ 2 * ((volume.real B)⁻¹ *
      ∫ y in B, (w y - ⨍ z in B, w z) ^ 2)) =
      meanAbsorptionFactor (1 - c) ^ 2 * ∫ y in B, (w y - ⨍ z in B, w z) ^ 2 := by
    field_simp
  rw [e1, e2] at h3
  exact h3

/-! ## (7.38): the pointwise bound for the maximal function -/

/-- Radii `r` with `B_r(x) ⊇ U`: the global energy estimate `‖∇u‖_{L̲²(U)} ≤ C ‖F‖_{L̲²(U)}`. -/
private theorem large_radius_gs {U : Set (Vec d)} {g F : Vec d → Vec d} {Cg : ℝ} (hCg : 0 < Cg)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict U))
    (hglob : ENNReal.ofReal (vectorRms volume U g) ≤
      ENNReal.ofReal Cg * negativeSobolevOneNorm 2 U (fun _ => 0) F)
    {x : Vec d} {r : ℝ} (hUsub : U ⊆ ball x r) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      Cg ^ 2 * ((volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (F y)) := by
  have hneg := (negativeSobolevOneNorm_two_zero_le hU0 hF).trans
    (le_of_eq (eLpMeanNormOn_two_euclideanNorm_eq hU0 hF))
  have h1 : vectorRms volume U g ≤ Cg * vectorRms volume U F :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCg.le (vectorRms_nonneg _ _))).1 (by
      rw [ENNReal.ofReal_mul hCg.le]
      exact hglob.trans (mul_le_mul' le_rfl hneg))
  have h1sq : vectorRms volume U g ^ 2 ≤ Cg ^ 2 * vectorRms volume U F ^ 2 := by
    have := pow_le_pow_left₀ (vectorRms_nonneg _ _) h1 2
    rwa [mul_pow] at this
  have hUr : volume.real U ≠ 0 := (ENNReal.toReal_pos hU0 hUt).ne'
  rw [inter_eq_right.2 hUsub, ← measureReal_mul_vectorRms_sq_gs hUr g,
    ← measureReal_mul_vectorRms_sq_gs hUr F]
  calc (volume.real (ball x r))⁻¹ * (volume.real U * vectorRms volume U g ^ 2)
      ≤ (volume.real (ball x r))⁻¹ * (volume.real U * (Cg ^ 2 * vectorRms volume U F ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1sq measureReal_nonneg)
          (inv_nonneg.2 measureReal_nonneg)
    _ = Cg ^ 2 * ((volume.real (ball x r))⁻¹ * (volume.real U * vectorRms volume U F ^ 2)) := by
        ring

/-- Radii `r` with `B_{2r}(x) ⊆ U`: the interior Caccioppoli inequality on `B_{2r}(x)`. -/
private theorem interior_radius_gs {U : Set (Vec d)} {u : Vec d → ℝ} {g F : Vec d → Vec d}
    {Cc : ℝ} (hCc : 0 < Cc) {x : Vec d} {r : ℝ} (hr0 : 0 < r) (hsub2 : ball x (2 * r) ⊆ U)
    (hFc : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x (2 * r))))
    (h2 : ENNReal.ofReal (vectorRms volume (ball x r) g) ≤
      ENNReal.ofReal Cc * (ENNReal.ofReal ((2 * r)⁻¹ * scalarRms volume (ball x (2 * r))
        (fun y => u y - ⨍ z in ball x (2 * r), u z)) +
          negativeSobolevOneNorm 2 (ball x (2 * r)) (fun _ => 0) F)) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      2 * Cc ^ 2 * (scaledOscillation u x (2 * r) ^ 2 +
        (volume.real (ball x (2 * r)))⁻¹ * ∫ y in ball x (2 * r) ∩ U, euclideanSq (F y)) := by
  have h2r : 0 < 2 * r := by linarith
  have hsubr : ball x r ⊆ ball x (2 * r) :=
    ball_subset_ball_of_norm (by rw [euclideanNorm_self_sub_gs]; linarith)
  have hneg := (negativeSobolevOneNorm_two_zero_le (volume_ball_ne_zero' x h2r) hFc).trans
    (le_of_eq (eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' x h2r) hFc))
  have hosc0 : 0 ≤ scaledOscillation u x (2 * r) := scaledOscillation_nonneg u x h2r.le
  have hvF0 : 0 ≤ vectorRms volume (ball x (2 * r)) F := vectorRms_nonneg _ _
  have h3 : ENNReal.ofReal (vectorRms volume (ball x r) g) ≤
      ENNReal.ofReal (Cc * (scaledOscillation u x (2 * r) +
        vectorRms volume (ball x (2 * r)) F)) := by
    rw [ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_add hosc0 hvF0]
    exact h2.trans (mul_le_mul' le_rfl (add_le_add le_rfl hneg))
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [inter_eq_left.2 (hsubr.trans hsub2), inter_eq_left.2 hsub2, ← vectorRms_sq_gs,
    ← vectorRms_sq_gs]
  have h5 := pow_le_pow_left₀ (vectorRms_nonneg _ _) h4 2
  calc vectorRms volume (ball x r) g ^ 2
      ≤ (Cc * (scaledOscillation u x (2 * r) + vectorRms volume (ball x (2 * r)) F)) ^ 2 := h5
    _ = Cc ^ 2 * (scaledOscillation u x (2 * r) + vectorRms volume (ball x (2 * r)) F) ^ 2 := by
        ring
    _ ≤ Cc ^ 2 * (2 * (scaledOscillation u x (2 * r) ^ 2 +
          vectorRms volume (ball x (2 * r)) F ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (scaledOscillation u x (2 * r) -
          vectorRms volume (ball x (2 * r)) F)]) (sq_nonneg _)
    _ = _ := by ring

/-- `S⁻¹ ≤ κ B⁻¹` from `B ≤ κ S`. -/
private theorem inv_le_mul_inv_gs {S B κ : ℝ} (hκ0 : 0 < κ) (hB : 0 < B) (hκ : B ≤ κ * S) :
    S⁻¹ ≤ κ * B⁻¹ := by
  calc S⁻¹ = (κ * S)⁻¹ * κ := by
        rw [mul_inv, mul_comm κ⁻¹, mul_assoc, inv_mul_cancel₀ hκ0.ne', mul_one]
    _ ≤ B⁻¹ * κ := mul_le_mul_of_nonneg_right (inv_anti₀ hB hκ) hκ0.le
    _ = κ * B⁻¹ := mul_comm _ _

/-- Balls meeting `∂U`, the left side: `|B_r(x)|⁻¹ ∫_{B_r(x) ∩ U} |∇u|² ≤ 3^d ‖∇u‖²_{L̲²(B_{3r}(z) ∩ U)}`. -/
private theorem boundary_gterm_gs {U : Set (Vec d)} {g : Vec d → Vec d}
    (hgi : IntegrableOn (fun y => euclideanSq (g y)) U) {x z : Vec d} {r : ℝ} (hr0 : 0 < r)
    (hB13 : ball x r ⊆ ball z (3 * r)) (hS3pos : 0 < volume.real (ball z (3 * r) ∩ U)) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      3 ^ d * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := by
  have h3r : 0 < 3 * r := by linarith
  have hBr : 0 < volume.real (ball x r) := by
    rw [volume_real_ball_eq_pow_mul x hr0]
    exact mul_pos (pow_pos hr0 d)
      (ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _))
  have hgS3 : ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      ∫ y in ball z (3 * r) ∩ U, euclideanSq (g y) :=
    setIntegral_mono_set (hgi.mono_set inter_subset_right)
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)
      (inter_subset_inter_left U hB13).eventuallyLE
  have hS3le : volume.real (ball z (3 * r) ∩ U) ≤ 3 ^ d * volume.real (ball x r) := by
    calc volume.real (ball z (3 * r) ∩ U) ≤ volume.real (ball z (3 * r)) :=
          measureReal_mono inter_subset_left (volume_ball_ne_top' _ _)
      _ = 3 ^ d * volume.real (ball x r) := by
          rw [volume_real_ball_eq_pow_mul z h3r, volume_real_ball_eq_pow_mul x hr0, mul_pow]
          ring
  rw [← measureReal_mul_vectorRms_sq_gs hS3pos.ne' g] at hgS3
  calc (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y)
      ≤ (volume.real (ball x r))⁻¹ * (volume.real (ball z (3 * r) ∩ U) *
          vectorRms volume (ball z (3 * r) ∩ U) g ^ 2) :=
        mul_le_mul_of_nonneg_left hgS3 (inv_nonneg.2 hBr.le)
    _ ≤ (volume.real (ball x r))⁻¹ * (3 ^ d * volume.real (ball x r) *
          vectorRms volume (ball z (3 * r) ∩ U) g ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS3le (sq_nonneg _))
          (inv_nonneg.2 hBr.le)
    _ = 3 ^ d * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := by
        rw [mul_comm (3 ^ d) _, mul_assoc, ← mul_assoc _ (volume.real (ball x r)),
          inv_mul_cancel₀ hBr.ne', one_mul]

/-- Balls meeting `∂U`, the `F` term: `‖F‖²_{L̲²(B_{6r}(z) ∩ U)} ≤ κ |B_{8r}(x)|⁻¹ ∫_{B_{8r}(x) ∩ U} |F|²`. -/
private theorem boundary_Fterm_gs {U : Set (Vec d)} {F : Vec d → Vec d}
    (hFi : IntegrableOn (fun y => euclideanSq (F y)) U) {x z : Vec d} {r κ : ℝ}
    (hB68 : ball z (6 * r) ⊆ ball x (8 * r)) (hS6pos : 0 < volume.real (ball z (6 * r) ∩ U))
    (hinvκ : (volume.real (ball z (6 * r) ∩ U))⁻¹ ≤ κ * (volume.real (ball x (8 * r)))⁻¹) :
    vectorRms volume (ball z (6 * r) ∩ U) F ^ 2 ≤ κ * ((volume.real (ball x (8 * r)))⁻¹ *
      ∫ y in ball x (8 * r) ∩ U, euclideanSq (F y)) := by
  have hFS6 : ∫ y in ball z (6 * r) ∩ U, euclideanSq (F y) ≤
      ∫ y in ball x (8 * r) ∩ U, euclideanSq (F y) :=
    setIntegral_mono_set (hFi.mono_set inter_subset_right)
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)
      (inter_subset_inter_left U hB68).eventuallyLE
  rw [vectorRms_sq_gs]
  calc (volume.real (ball z (6 * r) ∩ U))⁻¹ * ∫ y in ball z (6 * r) ∩ U, euclideanSq (F y)
      ≤ (volume.real (ball z (6 * r) ∩ U))⁻¹ * ∫ y in ball x (8 * r) ∩ U, euclideanSq (F y) :=
        mul_le_mul_of_nonneg_left hFS6 (inv_nonneg.2 hS6pos.le)
    _ ≤ κ * (volume.real (ball x (8 * r)))⁻¹ * ∫ y in ball x (8 * r) ∩ U, euclideanSq (F y) :=
        mul_le_mul_of_nonneg_right hinvκ (integral_nonneg fun y => euclideanSq_nonneg' _)
    _ = _ := by rw [mul_assoc]

/-- Balls meeting `∂U`, the `u` term with the reabsorption (E7):
`((6r)⁻¹ ‖u‖_{L̲²(B_{6r}(z) ∩ U)})² ≤ (16/9) κ (1 - (1 - c)^{1/2})⁻² ((8r)⁻¹ ‖1_U u - (1_U u)_{B_{8r}(x)}‖_{L̲²(B_{8r}(x))})²`. -/
private theorem boundary_uterm_gs {U : Set (Vec d)} (hUm : MeasurableSet U) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) {x z : Vec d} {r κ c : ℝ} (hr0 : 0 < r) (hc : 0 < c)
    (hκ0 : 0 < κ) (hB68 : ball z (6 * r) ⊆ ball x (8 * r))
    (hS6pos : 0 < volume.real (ball z (6 * r) ∩ U))
    (hinvκ : (volume.real (ball z (6 * r) ∩ U))⁻¹ ≤ κ * (volume.real (ball x (8 * r)))⁻¹)
    (hext : c * volume.real (ball x (8 * r)) ≤ volume.real (ball x (8 * r) \ U)) :
    ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2 ≤
      16 / 9 * (κ * meanAbsorptionFactor (1 - c) ^ 2) * scaledOscillation (U.indicator u) x (8 * r) ^ 2 := by
  have h8r : 0 < 8 * r := by linarith
  have hwL : MemLp (U.indicator u) 2 volume := (memLp_indicator_iff_restrict hUm).2 hu
  have hui : IntegrableOn (fun y => u y ^ 2) U := hu.integrable_sq
  have huS6 : ∫ y in ball z (6 * r) ∩ U, u y ^ 2 ≤
      ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 := by
    rw [setIntegral_sq_indicator_gs hUm]
    exact setIntegral_mono_set (hui.mono_set inter_subset_right)
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (inter_subset_inter_left U hB68).eventuallyLE
  have hre := integral_sq_le_of_volume_diff_ge
    (volume_ball_ne_top' x _) hUm (hwL.restrict _) (fun y hy => indicator_of_notMem hy u) hc hext
  have hosc : (volume.real (ball x (8 * r)))⁻¹ * ∫ y in ball x (8 * r),
      (U.indicator u y - ⨍ z in ball x (8 * r), U.indicator u z) ^ 2 =
        (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2 := by
    rw [← scalarRms_sq_gs]
    unfold scaledOscillation
    rw [← mul_assoc, mul_inv_cancel₀ h8r.ne', one_mul]
  have hsR : scalarRms volume (ball z (6 * r) ∩ U) u ^ 2 ≤
      κ * meanAbsorptionFactor (1 - c) ^ 2 * (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2 := by
    rw [scalarRms_sq_gs, ← hosc]
    calc (volume.real (ball z (6 * r) ∩ U))⁻¹ * ∫ y in ball z (6 * r) ∩ U, u y ^ 2
        ≤ (volume.real (ball z (6 * r) ∩ U))⁻¹ *
            ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 :=
          mul_le_mul_of_nonneg_left huS6 (inv_nonneg.2 hS6pos.le)
      _ ≤ κ * (volume.real (ball x (8 * r)))⁻¹ *
            ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 :=
          mul_le_mul_of_nonneg_right hinvκ (integral_nonneg fun y => sq_nonneg _)
      _ ≤ κ * (volume.real (ball x (8 * r)))⁻¹ * (meanAbsorptionFactor (1 - c) ^ 2 * ∫ y in ball x (8 * r),
            (U.indicator u y - ⨍ z in ball x (8 * r), U.indicator u z) ^ 2) :=
          mul_le_mul_of_nonneg_left hre
            (mul_nonneg hκ0.le (inv_nonneg.2 measureReal_nonneg))
      _ = _ := by ring
  have hr' : r ≠ 0 := hr0.ne'
  calc ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2
      = (6 * r)⁻¹ ^ 2 * scalarRms volume (ball z (6 * r) ∩ U) u ^ 2 := mul_pow _ _ _
    _ ≤ (6 * r)⁻¹ ^ 2 * (κ * meanAbsorptionFactor (1 - c) ^ 2 *
          (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsR (sq_nonneg _)
    _ = 16 / 9 * (κ * meanAbsorptionFactor (1 - c) ^ 2) * scaledOscillation (U.indicator u) x (8 * r) ^ 2 := by
        field_simp
        ring

/-- The arithmetic of the boundary case. -/
private theorem boundary_combine_gs {L A P N osc J Cg κ c : ℝ} (hc : 0 < c) (hκ0 : 0 ≤ κ)
    (hA0 : 0 ≤ A) (hJ : 0 ≤ J) (hL : L ≤ 3 ^ d * A ^ 2)
    (hA : A ≤ Cg * (P + N)) (hP : P ^ 2 ≤ 16 / 9 * (κ * meanAbsorptionFactor (1 - c) ^ 2) * osc ^ 2)
    (hN : N ^ 2 ≤ κ * J) :
    L ≤ 3 ^ d * Cg ^ 2 * κ * (4 * meanAbsorptionFactor (1 - c) ^ 2) * (osc ^ 2 + J) := by
  have hc2 : 0 ≤ κ * meanAbsorptionFactor (1 - c) ^ 2 := by positivity
  have hP2 : P ^ 2 ≤ 2 * (κ * meanAbsorptionFactor (1 - c) ^ 2) * osc ^ 2 :=
    hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hc2)
      (sq_nonneg _))
  have hA2 : A ^ 2 ≤ 2 * Cg ^ 2 * (P ^ 2 + N ^ 2) := by
    calc A ^ 2 ≤ (Cg * (P + N)) ^ 2 := pow_le_pow_left₀ hA0 hA 2
      _ = Cg ^ 2 * (P + N) ^ 2 := by ring
      _ ≤ Cg ^ 2 * (2 * (P ^ 2 + N ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (P - N)]) (sq_nonneg _)
      _ = 2 * Cg ^ 2 * (P ^ 2 + N ^ 2) := by ring
  have h8c : (2 : ℝ) ≤ 4 * meanAbsorptionFactor (1 - c) ^ 2 := by
    have h1 := one_le_meanAbsorptionFactor (θ := 1 - c) (by linarith)
    nlinarith
  have hX : 0 ≤ 3 ^ d * Cg ^ 2 * κ := by positivity
  calc L ≤ 3 ^ d * A ^ 2 := hL
    _ ≤ 3 ^ d * (2 * Cg ^ 2 * (2 * (κ * meanAbsorptionFactor (1 - c) ^ 2) * osc ^ 2 + κ * J)) := by
        refine mul_le_mul_of_nonneg_left (hA2.trans (mul_le_mul_of_nonneg_left
          (add_le_add hP2 hN) (by positivity))) (by positivity)
    _ = 3 ^ d * Cg ^ 2 * κ * ((4 * meanAbsorptionFactor (1 - c) ^ 2) * osc ^ 2 + 2 * J) := by ring
    _ ≤ 3 ^ d * Cg ^ 2 * κ * ((4 * meanAbsorptionFactor (1 - c) ^ 2) * osc ^ 2 + (4 * meanAbsorptionFactor (1 - c) ^ 2) * J) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right h8c hJ)) hX
    _ = 3 ^ d * Cg ^ 2 * κ * (4 * meanAbsorptionFactor (1 - c) ^ 2) * (osc ^ 2 + J) := by ring

/-- Radii `r < D` with `B_{2r}(x) ⊄ U`: Lemma C.8 at a point `z ∈ ∂U ∩ B_{2r}(x)` on
`B_{6r}(z) ⊆ B_{8r}(x)`, the lower density of `U` at `z` and the reabsorption on `B_{8r}(x)`. -/
private theorem boundary_radius_gs {U : Set (Vec d)} (hUo : IsOpen U) {u : Vec d → ℝ}
    {g F : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict U))
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict U))
    (hgi : IntegrableOn (fun y => euclideanSq (g y)) U)
    (hFi : IntegrableOn (fun y => euclideanSq (F y)) U) {Cg c₁ c₂ D : ℝ} (hCg : 0 < Cg)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbd : ∀ z ∈ frontier U, ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (vectorRms volume (ball z (s / 2) ∩ U) g) ≤
        ENNReal.ofReal Cg * (ENNReal.ofReal (s⁻¹ * scalarRms volume (ball z s ∩ U) u) +
          negativeSobolevOneNorm 2 (ball z s ∩ U) (fun _ => 0) F))
    (hext : ∀ (x : Vec d) (r : ℝ), 0 < r → r ≤ 4 * D → (ball x r ∩ U).Nonempty →
      ¬ ball x r ⊆ U →
        c₁ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U) ∧
          c₁ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U))
    (hlow : ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      c₂ * volume.real (ball x (min r (6 * D))) ≤ volume.real (ball x r ∩ U))
    {x : Vec d} (hx : x ∈ U) {r : ℝ} (hr0 : 0 < r) (hrD : r < D)
    (hsub2 : ¬ ball x (2 * r) ⊆ U) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      3 ^ d * Cg ^ 2 * ((4 / 3) ^ d / c₂) * (4 * meanAbsorptionFactor (1 - c₁) ^ 2) *
        (scaledOscillation (U.indicator u) x (8 * r) ^ 2 +
          (volume.real (ball x (8 * r)))⁻¹ * ∫ y in ball x (8 * r) ∩ U, euclideanSq (F y)) := by
  have hUm : MeasurableSet U := hUo.measurableSet
  have h2r : 0 < 2 * r := by linarith
  obtain ⟨z, hz, hzx⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball x h2r)
    ⟨x, mem_ball_self x h2r, hx⟩ hsub2
  have hzx' : euclideanNorm (z - x) < 2 * r := hzx
  have hxz : euclideanNorm (x - z) < 2 * r := by
    have := euclideanNorm_sub_le_via x x z
    rw [euclideanNorm_self_sub_gs, zero_add] at this
    linarith
  have h3r : 0 < 3 * r := by linarith
  have h6r : 0 < 6 * r := by linarith
  have h8r : 0 < 8 * r := by linarith
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have hB13 : ball x r ⊆ ball z (3 * r) := ball_subset_ball_of_norm (by linarith)
  have hB68 : ball z (6 * r) ⊆ ball x (8 * r) := ball_subset_ball_of_norm (by linarith)
  have hzc : z ∈ closure U := frontier_subset_closure hz
  have hS3low := hlow z hzc (3 * r) h3r
  have hS6low := hlow z hzc (6 * r) h6r
  rw [min_eq_left (by linarith)] at hS3low hS6low
  have hS3pos : 0 < volume.real (ball z (3 * r) ∩ U) :=
    lt_of_lt_of_le (mul_pos hc₂ (by rw [volume_real_ball_eq_pow_mul z h3r]; positivity))
      hS3low
  have hS6pos : 0 < volume.real (ball z (6 * r) ∩ U) :=
    lt_of_lt_of_le (mul_pos hc₂ (by rw [volume_real_ball_eq_pow_mul z h6r]; positivity))
      hS6low
  have hS6ne : volume (ball z (6 * r) ∩ U) ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hS6pos
    exact lt_irrefl _ hS6pos
  have hB8pos : 0 < volume.real (ball x (8 * r)) := by
    rw [volume_real_ball_eq_pow_mul x h8r]; positivity
  have hκ0 : 0 < (4 / 3 : ℝ) ^ d / c₂ := by positivity
  have hκ : volume.real (ball x (8 * r)) ≤
      (4 / 3) ^ d / c₂ * volume.real (ball z (6 * r) ∩ U) := by
    have e : volume.real (ball x (8 * r)) = (4 / 3) ^ d * volume.real (ball z (6 * r)) := by
      rw [volume_real_ball_eq_pow_mul x h8r, volume_real_ball_eq_pow_mul z h6r, ← mul_assoc,
        ← mul_pow, show 4 / 3 * (6 * r) = 8 * r by ring]
    rw [e]
    calc (4 / 3) ^ d * volume.real (ball z (6 * r))
        = (4 / 3) ^ d / c₂ * (c₂ * volume.real (ball z (6 * r))) := by
          field_simp
      _ ≤ (4 / 3) ^ d / c₂ * volume.real (ball z (6 * r) ∩ U) :=
          mul_le_mul_of_nonneg_left hS6low hκ0.le
  have hinvκ := inv_le_mul_inv_gs hκ0 hB8pos hκ
  have hF6 : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball z (6 * r) ∩ U)) := fun i =>
    (hF i).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hbd' := hbd z hz (6 * r) h6r
  rw [show 6 * r / 2 = 3 * r by ring] at hbd'
  have hneg := (negativeSobolevOneNorm_two_zero_le hS6ne hF6).trans
    (le_of_eq (eLpMeanNormOn_two_euclideanNorm_eq hS6ne hF6))
  have hP0 : 0 ≤ (6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u :=
    mul_nonneg (inv_nonneg.2 h6r.le) (Real.sqrt_nonneg _)
  have hN0 : 0 ≤ vectorRms volume (ball z (6 * r) ∩ U) F := vectorRms_nonneg _ _
  have hA : vectorRms volume (ball z (3 * r) ∩ U) g ≤
      Cg * ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u +
        vectorRms volume (ball z (6 * r) ∩ U) F) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by
      rw [ENNReal.ofReal_mul hCg.le, ENNReal.ofReal_add hP0 hN0]
      exact hbd'.trans (mul_le_mul' le_rfl (add_le_add le_rfl hneg)))
  have hext8 := (hext x (4 * r) (by linarith) (by linarith)
    ⟨x, mem_ball_self x (by linarith), hx⟩ (fun h => hsub2 ((ball_subset_ball_of_norm
      (by rw [euclideanNorm_self_sub_gs]; linarith)).trans h))).2
  rw [show 2 * (4 * r) = 8 * r by ring] at hext8
  exact boundary_combine_gs hc₁ hκ0.le (vectorRms_nonneg _ _)
    (mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y => euclideanSq_nonneg' _))
    (boundary_gterm_gs hgi hr0 hB13 hS3pos) hA
    (boundary_uterm_gs hUm hu hr0 hc₁ hκ0 hB68 hS6pos hinvκ hext8)
    (boundary_Fterm_gs hFi hB68 hS6pos hinvκ)

/-- **(7.38)**: for a bounded Lipschitz domain `U`, `u ∈ H¹₀(U)` solving `-∇·(a∇u) = ∇·F` in
`U`, `x ∈ U` and `ρ(x) > 0`, `M_ρ(1_U|∇u|²)(x) ≤ C f(x)² + C M_ρ(1_U|F|²)(x)` with
`f = lemma715F ρ (1_U u)`; `C` depends on `d`, `Λ` and `U`. For a radius `r > ρ(x)`:
* if `B_r(x) ⊇ U`, the global estimate `‖∇u‖_{L²(U)} ≤ C ‖F‖_{L²(U)}` (Lemma C.8);
* if `B_{2r}(x) ⊆ U`, the interior Caccioppoli inequality on `B_{2r}(x)`;
* otherwise Lemma C.8 at a point `z ∈ ∂U ∩ B_{2r}(x)` on `B_{6r}(z) ⊆ B_{8r}(x)`, the lower
  density of `U` at `z`, and the reabsorption on `B_{8r}(x)` with the exterior density of `U`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `coarsenedMaximalFunction_le_lemma715F`. -/
theorem coarsenedMaximalFunction_le_lemma715F_of_isLipschitzOpenSet {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U) (hne : U.Nonempty) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ) (u : Vec d → ℝ)
      (g F : Vec d → Vec d), IsDivergenceFormSolution a.field U u g F → H01 U u g →
      ∀ x ∈ U, 0 < ρ x →
        coarsenedMaximalFunction ρ (indicatorSqNorm U g) x ≤
          ENNReal.ofReal C * (ENNReal.ofReal (lemma715F ρ (U.indicator u) x ^ 2) +
            coarsenedMaximalFunction ρ (indicatorSqNorm U F) x) := by
  obtain ⟨D, hD, hUD⟩ := exists_euclideanNorm_sub_lt_of_isBounded hUb
  obtain ⟨Cg, hCg, hC8⟩ := lemma_C_8_of_isLipschitzOpenSet hΛ hU hne hUb
  obtain ⟨Cc, hCc, hcacc⟩ := interiorCaccioppoli (d := d) hΛ
  obtain ⟨c₁, hc₁, -, hext⟩ := exists_volume_real_ball_diff_ge_of_isLipschitzOpenSet hU hUb (4 * D)
  obtain ⟨c₂, hc₂, -, hlow⟩ :=
    exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet hU hUb (R₀ := 6 * D) (by positivity)
  obtain ⟨KC, hKCdef⟩ : ∃ KC : ℝ, KC = 3 ^ d * Cg ^ 2 * ((4 / 3) ^ d / c₂) * (4 * meanAbsorptionFactor (1 - c₁) ^ 2) :=
    ⟨_, rfl⟩
  have hKf := meanAbsorptionFactor_pos (θ := 1 - c₁) (by linarith)
  have hKC0 : 0 < KC := by rw [hKCdef]; positivity
  refine ⟨Cg ^ 2 + 2 * Cc ^ 2 + KC, by positivity, ?_⟩
  intro a ρ u g F hsol hH0 x hx hρ
  obtain ⟨hH, hF, hdiv⟩ := hsol
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hU0 : volume U ≠ 0 := hUo.measure_ne_zero volume ⟨x, hx⟩
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  have hwL : MemLp (U.indicator u) 2 volume := (memLp_indicator_iff_restrict hUm).2 hH.1
  have hgc : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict U) := fun i =>
    hH.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hgi : IntegrableOn (fun y => euclideanSq (g y)) U := integrableOn_euclideanSq_of_coord hgc
  have hFi : IntegrableOn (fun y => euclideanSq (F y)) U := integrableOn_euclideanSq_of_coord hF
  have hdiv0 : HasWeakDivergence U (fun y => (a y).mulVec (g y) + F y) (fun y => -(0 : ℝ)) := by
    simpa using hdiv
  have hC8' := hC8 a u g (fun _ => 0) F hH0 (memLp_const 0) hF hdiv0
  -- the averages of `1_U |G|²` on balls
  have havg : ∀ G : Vec d → Vec d, IntegrableOn (fun y => euclideanSq (G y)) U →
      ∀ s : ℝ, 0 < s →
        (volume (ball x s))⁻¹ * ∫⁻ y in ball x s, ‖indicatorSqNorm U G y‖ₑ =
          ENNReal.ofReal ((volume.real (ball x s))⁻¹ *
            ∫ y in ball x s ∩ U, euclideanSq (G y)) := by
    intro G hG s hs
    rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' x hs) (volume_ball_ne_top' x s)
      (indicatorSqNorm_nonneg U G) ((integrable_indicator_iff hUm).2 hG).integrableOn,
      setAverage_eq, smul_eq_mul]
    unfold indicatorSqNorm
    rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_comm]
  have hMF : ∀ s : ℝ, 0 < s → ρ x < s →
      ENNReal.ofReal ((volume.real (ball x s))⁻¹ * ∫ y in ball x s ∩ U, euclideanSq (F y)) ≤
        coarsenedMaximalFunction ρ (indicatorSqNorm U F) x := by
    intro s hs hρs
    rw [← havg F hFi s hs]
    unfold coarsenedMaximalFunction
    exact le_iSup₂_of_le s ⟨hs, hρs⟩ le_rfl
  have hJ0 : ∀ s : ℝ, 0 ≤ (volume.real (ball x s))⁻¹ * ∫ y in ball x s ∩ U, euclideanSq (F y) :=
    fun s => mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => euclideanSq_nonneg' _)
  have hup : ∀ {L K₀ o J : ℝ}, L ≤ K₀ * (o ^ 2 + J) → 0 ≤ o →
      o ≤ lemma715F ρ (U.indicator u) x → 0 ≤ K₀ → K₀ ≤ Cg ^ 2 + 2 * Cc ^ 2 + KC → 0 ≤ J →
      L ≤ (Cg ^ 2 + 2 * Cc ^ 2 + KC) * (lemma715F ρ (U.indicator u) x ^ 2 + J) := by
    intro L K₀ o J hL ho hof hK0 hK hJ
    refine hL.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ ho hof 2) le_rfl) hK0).trans
      (mul_le_mul_of_nonneg_right hK (add_nonneg (sq_nonneg _) hJ)))
  -- the main estimate, radius by radius
  have hmain : ∀ r : ℝ, 0 < r → ρ x < r → ∃ s : ℝ, 0 < s ∧ ρ x < s ∧
      (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
        (Cg ^ 2 + 2 * Cc ^ 2 + KC) * (lemma715F ρ (U.indicator u) x ^ 2 +
          (volume.real (ball x s))⁻¹ * ∫ y in ball x s ∩ U, euclideanSq (F y)) := by
    intro r hr0 hρr
    by_cases hrD : D ≤ r
    · have hUsub : U ⊆ ball x r := fun y hy => (hUD y hy x hx).trans_le hrD
      refine ⟨r, hr0, hρr, ?_⟩
      have h := large_radius_gs hCg hU0 hUt hF hC8'.1 hUsub
      refine (h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right ?_
          (add_nonneg (sq_nonneg _) (hJ0 r)))
      have := sq_nonneg Cc
      linarith
    have hrD' : r < D := not_le.1 hrD
    have h2r : 0 < 2 * r := by linarith
    by_cases hsub2 : ball x (2 * r) ⊆ U
    · have hmono : volume.restrict (ball x (2 * r)) ≤ volume.restrict U :=
        Measure.restrict_mono hsub2 le_rfl
      have hFc : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x (2 * r))) := fun i =>
        (hF i).mono_measure hmono
      have h2 := hcacc x (2 * r) h2r a u g (fun _ => 0) F (hH.1.mono_measure hmono)
        (fun i => (hgc i).mono_measure hmono) (HasWeakGradient.mono hsub2 hH.2.2)
        (memLp_const 0) hFc (by simpa using TwoScale.hasWeakDivergence_mono hsub2 hdiv)
      rw [show 2 * r / 2 = r by ring] at h2
      have hoscf : scaledOscillation u x (2 * r) ≤ lemma715F ρ (U.indicator u) x := by
        rw [scaledOscillation_congr_ae (w := U.indicator u)
          ((ae_restrict_iff' (measurableSet_ball' x _)).2 (Filter.Eventually.of_forall
            fun y hy => (indicator_of_mem (hsub2 hy) u).symm))]
        exact scaledOscillation_le_lemma715F hwL hρ (by linarith)
      refine ⟨2 * r, h2r, by linarith, hup (interior_radius_gs hCc hr0 hsub2 hFc h2)
        (scaledOscillation_nonneg u x h2r.le) hoscf (by positivity) ?_ (hJ0 _)⟩
      have := sq_nonneg Cg
      linarith
    · refine ⟨8 * r, by linarith, by linarith, ?_⟩
      have h := boundary_radius_gs hUo hH.1 hF hgi hFi hCg hc₁ hc₂ hC8'.2 hext hlow hx hr0 hrD'
        hsub2
      rw [← hKCdef] at h
      exact hup h (scaledOscillation_nonneg _ x (by linarith))
        (scaledOscillation_le_lemma715F hwL hρ (by linarith)) hKC0.le
        (le_add_of_nonneg_left (by positivity)) (hJ0 _)
  -- the supremum over the radii
  show (⨆ r : ℝ, ⨆ (_ : 0 < r ∧ ρ x < r),
      (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖indicatorSqNorm U g y‖ₑ) ≤ _
  refine iSup₂_le fun r hr => ?_
  obtain ⟨s, hs, hρs, hle⟩ := hmain r hr.1 hr.2
  rw [havg g hgi r hr.1]
  calc ENNReal.ofReal ((volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y))
      ≤ ENNReal.ofReal ((Cg ^ 2 + 2 * Cc ^ 2 + KC) * (lemma715F ρ (U.indicator u) x ^ 2 +
          (volume.real (ball x s))⁻¹ * ∫ y in ball x s ∩ U, euclideanSq (F y))) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (Cg ^ 2 + 2 * Cc ^ 2 + KC) *
          (ENNReal.ofReal (lemma715F ρ (U.indicator u) x ^ 2) + ENNReal.ofReal
            ((volume.real (ball x s))⁻¹ * ∫ y in ball x s ∩ U, euclideanSq (F y))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (hJ0 s)]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl (hMF s hs hρs))

/-- `coarsenedMaximalFunction_le_lemma715F_of_isLipschitzOpenSet` for a Lipschitz domain
(Definition B.1). -/
theorem coarsenedMaximalFunction_le_lemma715F {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ) (u : Vec d → ℝ)
      (g F : Vec d → Vec d), IsDivergenceFormSolution a.field U u g F → H01 U u g →
      ∀ x ∈ U, 0 < ρ x →
        coarsenedMaximalFunction ρ (indicatorSqNorm U g) x ≤
          ENNReal.ofReal C * (ENNReal.ofReal (lemma715F ρ (U.indicator u) x ^ 2) +
            coarsenedMaximalFunction ρ (indicatorSqNorm U F) x) :=
  coarsenedMaximalFunction_le_lemma715F_of_isLipschitzOpenSet hΛ
    (IsCkAlphaDomain.isCkAlphaOpenSet hU) hU.2.1.nonempty hUb

/-! ## `f` is comparable on balls below the scale -/

/-- **`f` below the scale**: if `ρ(x) ≥ 4r` and `ρ` is positive and 2-Lipschitz, then
`f(y) ≤ C f(z)` for all `y, z ∈ B_r(x)`, with `C = 3 · 3^{d/2}`: for `t ≥ ρ(y)`,
`B_t(y) ⊆ B_{t + 4r}(z)`, `t + 4r ≥ ρ(z)` and `t + 4r ≤ 3t`. -/
theorem lemma715F_le_mul_lemma715F :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ w : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → MemLp w 2 volume →
      ∀ (x : Vec d) (r : ℝ), 0 < r → 4 * r ≤ ρ x →
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, lemma715F ρ w y ≤ C * lemma715F ρ w z := by
  refine ⟨3 * Real.sqrt (3 ^ d), by positivity, ?_⟩
  intro ρ w hρpos hρ hw x r hr h4r y hy z hz
  have hyx : euclideanNorm (y - x) < r := hy
  have hzx : euclideanNorm (z - x) < r := hz
  have hρyx := abs_le.1 (hρ y x)
  have hρzx := abs_le.1 (hρ z x)
  have hρy2 : 2 * r < ρ y := by nlinarith [hρyx.1]
  have hρzy : ρ z < ρ y + 4 * r := by nlinarith [hρyx.1, hρyx.2, hρzx.2]
  have hs3 : 0 ≤ Real.sqrt ((3 : ℝ) ^ d) := Real.sqrt_nonneg _
  refine lemma715F_le_of_forall fun t ht => ?_
  have ht0 : 0 < t := by linarith
  set t' := t + 4 * r with ht'
  have ht'0 : 0 < t' := by linarith
  have hosc := scaledOscillation_le_lemma715F hw (hρpos z) (show ρ z ≤ t' by linarith)
  have hsubB : ball y t ⊆ ball z t' := fun v hv => by
    have hv' : euclideanNorm (v - y) < t := hv
    show euclideanNorm (v - z) < t'
    have h1 : euclideanNorm (v - z) ≤ euclideanNorm (v - y) + euclideanNorm (y - z) := by
      calc euclideanNorm (v - z) = euclideanNorm ((v - y) + (y - z)) := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := euclideanNorm_add_le' _ _
    have h2 := euclideanNorm_sub_le_via x y z
    linarith
  have huz : MemLp w 2 (volume.restrict (ball z t')) := hw.restrict _
  have huy : MemLp w 2 (volume.restrict (ball y t)) := hw.restrict _
  have hκ : volume.real (ball z t') ≤ 3 ^ d * volume.real (ball y t) := by
    rw [volume_real_ball_eq_pow_mul z ht'0, volume_real_ball_eq_pow_mul y ht0, ← mul_assoc,
      ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'0.le (by linarith) d)
      measureReal_nonneg
  have step1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y t) huy
    (⨍ v in ball z t', w v)
  have step2 := scalarRms_le_sqrt_mul_of_subset hsubB (volume_ball_ne_zero' y ht0)
    (volume_ball_ne_top' z t') hκ (by positivity)
    (g := fun v => w v - ⨍ v' in ball z t', w v') (huz.sub (memLp_const _)).integrable_sq
  have hSz : scalarRms volume (ball z t') (fun v => w v - ⨍ v' in ball z t', w v') =
      t' * scaledOscillation w z t' := by
    unfold scaledOscillation
    rw [mul_inv_cancel_left₀ ht'0.ne']
  have hoz0 : 0 ≤ scaledOscillation w z t' := scaledOscillation_nonneg w z ht'0.le
  have hratio : t' / t ≤ 3 := by
    rw [div_le_iff₀ ht0]
    linarith
  calc scaledOscillation w y t
      = t⁻¹ * scalarRms volume (ball y t) (fun v => w v - ⨍ v' in ball y t, w v') := rfl
    _ ≤ t⁻¹ * (Real.sqrt (3 ^ d) * (t' * scaledOscillation w z t')) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht0.le)
        rw [← hSz]
        exact step1.trans step2
    _ = Real.sqrt (3 ^ d) * (t' / t) * scaledOscillation w z t' := by
        field_simp
    _ ≤ Real.sqrt (3 ^ d) * 3 * lemma715F ρ w z :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio hs3) hosc hoz0
          (mul_nonneg hs3 (by norm_num))
    _ = 3 * Real.sqrt (3 ^ d) * lemma715F ρ w z := by ring

/-- **`f` below the scale, `L̲²` form**: under the hypotheses of `lemma715F_le_mul_lemma715F`,
`f(y) ≤ C ‖f‖_{L̲²(S)}` for every `y ∈ B_r(x)` and every measurable `S ⊆ B_r(x)` of positive
measure (in Lemma 7.8, `S = B_r(x) ∩ U`). -/
theorem lemma715F_le_mul_scalarRms :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ w : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → MemLp w 2 volume →
      ∀ (x : Vec d) (r : ℝ), 0 < r → 4 * r ≤ ρ x → ∀ S : Set (Vec d), MeasurableSet S →
      S ⊆ ball x r → volume S ≠ 0 →
      ∀ y ∈ ball x r, lemma715F ρ w y ≤ C * scalarRms volume S (lemma715F ρ w) := by
  obtain ⟨C, hC, hmain⟩ := lemma715F_le_mul_lemma715F (d := d)
  refine ⟨C, hC, fun ρ w hρpos hρ hw x r hr h4r S hSm hSsub hS0 y hy => ?_⟩
  have hxm : x ∈ ball x r := by
    show euclideanNorm (x - x) < r
    rw [euclideanNorm_self_sub_gs]
    exact hr
  have hSt : volume S ≠ ⊤ := ne_top_of_le_ne_top (volume_ball_ne_top' x r) (measure_mono hSsub)
  set f := lemma715F ρ w with hfdef
  have hbd : ∀ z ∈ ball x r, f z ≤ C * f x := fun z hz =>
    hmain ρ w hρpos hρ hw x r hr h4r z hz x hxm
  have hf0 : ∀ z, 0 ≤ f z := fun z => lemma715F_nonneg hw (hρpos z)
  have hmeas : AEStronglyMeasurable f (volume.restrict S) :=
    (measurable_lemma715F (continuous_of_lipschitz_two hρ).measurable hρpos hw).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hint : IntegrableOn (fun z => f z ^ 2) S := by
    refine Integrable.mono' (integrable_const ((C * f x) ^ 2)) (hmeas.pow 2) ?_
    refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hf0 z) (hbd z (hSsub hz)) 2
  have hV : 0 < volume.real S := ENNReal.toReal_pos hS0 hSt
  have hlow : (f y / C) ^ 2 * volume.real S ≤ ∫ z in S, f z ^ 2 := by
    have h := setIntegral_mono_on (integrableOn_const (C := (f y / C) ^ 2) hSt) hint hSm
      (fun z hz => by
        have h1 := hmain ρ w hρpos hρ hw x r hr h4r y hy z (hSsub hz)
        have h2 : f y / C ≤ f z := by rw [div_le_iff₀ hC]; linarith
        exact pow_le_pow_left₀ (div_nonneg (hf0 y) hC.le) h2 2)
    rwa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at h
  have hsq : f y / C ≤ scalarRms volume S f := by
    unfold scalarRms
    rw [setAverage_eq, smul_eq_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← mul_le_mul_iff_of_pos_left hV, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    simpa [mul_comm] using hlow
  rw [div_le_iff₀ hC] at hsq
  linarith

end QSH
