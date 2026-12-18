import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolderDual
import QuantitativeStochasticHomogenization.AppC.LipschitzCaccioppoli
import QuantitativeStochasticHomogenization.AppC.LipschitzKappa
import QuantitativeStochasticHomogenization.AppC.VanishingSobolevPoincare

/-!
# Corollary C.9 at every scale: the step from `B_{ρ/8}(y)` to `B_ρ(y)` with `κ_U` and Lemma C.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, proof of Corollary C.9. On a bounded Lipschitz domain `U`, the step of the covering
argument of `reverseHolder_eighth_global_dual` holds for every `ρ > 0` with a constant `C(U, d, Λ)`:
at a boundary point it uses Lemma C.8 (`lemma_C_8`, every `z ∈ ∂U` and `r > 0`) and, for the
Sobolev–Poincaré inequality of functions vanishing on a set of positive measure, the exterior half
of `κ_U` of (C.13) (`|B_r(z) \ U| ≥ κ_U^{-1} |B_r|`); the volume comparisons use the interior half
of `κ_U` (`|B_r(z) ∩ U| ≤ κ_U |B_{r/2}(z) ∩ U|`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The interior half of (C.13): `|B_r(z) ∩ U| ≤ κ |B_{r/2}(z) ∩ U|` for `z ∈ U`, `r > 0`, with
`κ = κ_U + 1`. -/
theorem volume_real_ball_inter_le_kappa {U : Set (Vec d)} (hκ : kappaConstant U ≠ ⊤) {z : Vec d}
    (hz : z ∈ U) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r ∩ U) ≤
      ((kappaConstant U).toReal + 1) * volume.real (ball z (r / 2) ∩ U) := by
  have hle : volume (ball z r ∩ U) / volume (ball z (r / 2) ∩ U) ≤ kappaConstant U := by
    unfold kappaConstant
    refine le_trans ?_ le_self_add
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have hbt : volume (ball z (r / 2) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  have hat : volume (ball z r ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  rw [ENNReal.div_le_iff_le_mul (Or.inr hκ) (Or.inl hbt)] at hle
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ hbt) hle
  rw [ENNReal.toReal_mul] at h
  rw [measureReal_def, measureReal_def]
  nlinarith [ENNReal.toReal_nonneg (a := volume (ball z (r / 2) ∩ U))]

/-- The exterior half of (C.13): `|B_r| ≤ κ |B_r(z) \ U|` for `z ∈ ∂U`, `r > 0`, with
`κ = κ_U + 1`. -/
theorem volume_real_ball_le_kappa_diff {U : Set (Vec d)} (hκ : kappaConstant U ≠ ⊤) {z : Vec d}
    (hz : z ∈ frontier U) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) ≤ ((kappaConstant U).toReal + 1) * volume.real (ball z r \ U) := by
  have hle : volume (ball z r) / volume (ball z r \ U) ≤ kappaConstant U := by
    unfold kappaConstant
    refine le_trans ?_ le_add_self
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have hbt : volume (ball z r \ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono sdiff_subset)
  rw [ENNReal.div_le_iff_le_mul (Or.inr hκ) (Or.inl hbt)] at hle
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ hbt) hle
  rw [ENNReal.toReal_mul] at h
  rw [measureReal_def, measureReal_def]
  nlinarith [ENNReal.toReal_nonneg (a := volume (ball z r \ U))]

/-- The average over `B` of `1_U f` is `|B ∩ U| / |B|` times the average of `f` over `B ∩ U`. -/
private theorem setAverage_indicator_eq {B U : Set (Vec d)} (hU : MeasurableSet U)
    (hB : volume B ≠ ⊤) (f : Vec d → ℝ) :
    ⨍ x in B, U.indicator f x =
      volume.real (B ∩ U) / volume.real B * ⨍ x in B ∩ U, f x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, setIntegral_indicator hU]
  have hBUt : volume (B ∩ U) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  by_cases h0 : volume.real (B ∩ U) = 0
  · have hz : volume (B ∩ U) = 0 := (measureReal_eq_zero_iff hBUt).1 h0
    rw [Measure.restrict_eq_zero.2 hz]
    simp
  · field_simp

/-- `‖1_U v‖_{L̲²(B)} = (|B ∩ U| / |B|)^{1/2} ‖v‖_{L̲²(B ∩ U)}`. -/
theorem scalarRms_indicator_eq {B U : Set (Vec d)} (hU : MeasurableSet U) (hB : volume B ≠ ⊤)
    (v : Vec d → ℝ) :
    scalarRms volume B (U.indicator v) =
      Real.sqrt (volume.real (B ∩ U) / volume.real B) * scalarRms volume (B ∩ U) v := by
  unfold scalarRms
  have hsq : (fun x => (U.indicator v x) ^ 2) = U.indicator (fun x => v x ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hsq, setAverage_indicator_eq hU hB, Real.sqrt_mul (div_nonneg measureReal_nonneg
    measureReal_nonneg)]

/-- `‖1_U G‖_{L̲²(B)} = (|B ∩ U| / |B|)^{1/2} ‖G‖_{L̲²(B ∩ U)}`. -/
theorem vectorRms_indicator_eq {B U : Set (Vec d)} (hU : MeasurableSet U) (hB : volume B ≠ ⊤)
    (G : Vec d → Vec d) :
    vectorRms volume B (U.indicator G) =
      Real.sqrt (volume.real (B ∩ U) / volume.real B) * vectorRms volume (B ∩ U) G := by
  unfold vectorRms
  have hsq : (fun x => euclideanSq (U.indicator G x)) =
      U.indicator (fun x => euclideanSq (G x)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, euclideanSq, dot]
  rw [hsq, setAverage_indicator_eq hU hB, Real.sqrt_mul (div_nonneg measureReal_nonneg
    measureReal_nonneg)]

/-- Departure from the printed proof (erratum E-C.9): printed step AKM Appendix C, proof of Corollary C.9
(after (C.19)): "If `B_r(z) ⊄ U`, then we can find a point `z' ∈ ∂U ∩ B_r(z)`, which implies that
`B_r(z) ⊆ B_{2r}(z')`. We may then apply the result of Lemma C.8 in the ball `B_{4r}(z')` and
follow the rest of the proof" (there "of Corollary C.9" means Corollary C.3); this fails because
(C.18) on `B_{4r}(z')` bounds the left side by norms on `B_{4r}(z') ∩ U ⊆ B_{5r}(z) ∩ U`, not on
`B_r(z) ∩ U`, and no single application of Lemma C.8 at a boundary point `z' ≠ z` keeps both
sides inside `B_r(z)`; the replacement proves the step from `B_{ρ/8}(y)` to `B_ρ(y)` for every
`y` (Corollary C.3 if `B_{ρ/4}(y) ⊆ U`, else Lemma C.8 on `B_{3ρ/4}(z')`, `z' ∈ ∂U ∩ B_{ρ/4}(y)`,
and the Sobolev–Poincaré inequality for functions vanishing on a set of positive measure), then
covers `B_{r/2}(z)` by such balls (Vitali).

**Corollary C.9, from `B_{ρ/8}(y)` to `B_ρ(y)`, on a bounded Lipschitz domain, for every
`ρ > 0`.** There is `K(U, d, Λ)` such that for `u ∈ H¹₀(U)` solving `-∇·(a∇u) = ∇·H` in `U`,
every `y` and every `ρ > 0`, with `u` extended by zero,
`‖∇u‖_{L̲²(B_{ρ/8}(y))} ≤ K (‖∇u‖_{L̲^{2_*}(B_ρ(y))} + ‖H‖_{H̲^{-1}(B_ρ(y) ∩ U)})`. The constant
comes from Corollary C.3, Lemma C.8 (`lemma_C_8`), the Sobolev–Poincaré inequality for functions
vanishing on a set of positive measure and `κ_U` of (C.13). -/
theorem reverseHolder_eighth_lipschitz_dual (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g H : Vec d → Vec d),
      H01 U u g → (∀ i, MemLp (fun x => H x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + H x) (fun _ => 0) →
      ∀ (y : Vec d) (ρ : ℝ), 0 < ρ →
        PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 (fun x => euclideanNorm (U.indicator g x)) ≤
          ENNReal.ofReal K *
            (PDE.eLpMeanNormOn (ball y ρ) (ENNReal.ofReal (2 * d / (d + 2)))
                (fun x => euclideanNorm (U.indicator g x)) +
              negativeSobolevOneNorm 2 (ball y ρ ∩ U) (fun _ => 0) H) := by
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  obtain ⟨C₃, hC₃, h3⟩ := interiorReverseHolder hd hΛ
  obtain ⟨Cv, hCv, hSP⟩ := sobolevPoincare_of_vanishing hd
  obtain ⟨C8, hC8, hC8b⟩ := lemma_C_8 hΛ hU hUb
  have hκ : kappaConstant U ≠ ⊤ := (kappaConstant_lt_top_of_isLipschitzDomain hd0 hU hUb).ne
  set k := (kappaConstant U).toReal + 1 with hkdef
  have hk1 : 1 ≤ k := by rw [hkdef]; linarith [ENNReal.toReal_nonneg (a := kappaConstant U)]
  have hk0 : 0 < k := by linarith
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h4d : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hθm : 0 ≤ k⁻¹ ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (inv_nonneg.mpr hk0.le) _
  set Mu := 2 ^ d * ((1 + k⁻¹ ^ (-(1 : ℝ) / 2)) * Cv) * 2 ^ d with hMu
  set MH := k ^ 2 with hMH
  have hMu0 : 0 ≤ Mu := by positivity
  have hMH0 : 0 ≤ MH := by positivity
  set K₁ := C₃ * 4 ^ d with hK₁
  set K₂ := 3 ^ d * C8 * (Mu + MH) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, by positivity, fun a u g H hu hH hdiv y ρ hρ => ?_⟩
  set P := ENNReal.ofReal (2 * d / (d + 2)) with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  set F₁ := fun x => euclideanNorm (U.indicator g x) with hF₁
  set A := PDE.eLpMeanNormOn (ball y ρ) P F₁ with hAdef
  set Bn := negativeSobolevOneNorm 2 (ball y ρ ∩ U) (fun _ => 0) H with hBndef
  have hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => MemLp.eval hu.2.1 i
  have hdivf : HasWeakDivergence U (fun x => (a x).mulVec (g x) + H x)
      (fun x => -(fun _ : Vec d => (0 : ℝ)) x) := by simpa using hdiv
  have hρ8 : 0 < ρ / 8 := by linarith
  have hρ4 : 0 < ρ / 4 := by linarith
  have hdbl : ∀ (x : Vec d) (t : ℝ), 0 < t →
      volume.real (ball x t) = 2 ^ d * volume.real (ball x (t / 2)) := fun x t ht => by
    rw [volume_real_ball_eq_unit x ht, volume_real_ball_eq_unit x (by positivity), div_pow]
    field_simp
  have hyy : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have hKle : ∀ X Y : ℝ≥0∞, ENNReal.ofReal K₁ * (X + Y) ≤ ENNReal.ofReal (K₁ + K₂) * (X + Y) ∧
      ENNReal.ofReal K₂ * (X + Y) ≤ ENNReal.ofReal (K₁ + K₂) * (X + Y) := fun X Y =>
    ⟨by gcongr; linarith, by gcongr; linarith⟩
  by_cases h0 : volume (ball y (ρ / 8) ∩ U) = 0
  · -- `|∇u|` vanishes almost everywhere on `B_{ρ/8}(y)`
    have hz : PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 F₁ = 0 := by
      have hF1 : F₁ = U.indicator (fun x => euclideanNorm (g x)) := by
        funext x
        by_cases hx : x ∈ U
        · simp only [hF₁, indicator_of_mem hx]
        · show euclideanNorm (U.indicator g x) = U.indicator (fun x => euclideanNorm (g x)) x
          rw [euclideanNorm_indicator_of_notMem hx, indicator_of_notMem hx]
      rw [hF1, PDE.eLpMeanNormOn, eLpNorm_indicator_eq_eLpNorm_restrict hUm,
        PDE.normalizedVolumeOn, Measure.restrict_smul, Measure.restrict_restrict hUm,
        Measure.restrict_eq_zero.mpr (by rwa [inter_comm] at h0), smul_zero, eLpNorm_measure_zero]
    rw [hz]
    exact zero_le
  by_cases hI : ball y (ρ / 4) ⊆ U
  · -- interior balls: Corollary C.3
    have hB8U : ball y (ρ / 8) ⊆ U := (ball_subset_ball_of_norm (by linarith)).trans hI
    have hres : volume.restrict (ball y (ρ / 4)) ≤ volume.restrict U :=
      Measure.restrict_mono hI le_rfl
    have h := h3 y (ρ / 4) hρ4 a u g (fun _ => 0) H (hu.1.mono_measure hres)
      (fun i => (hg i).mono_measure hres) (hasWeakGradient_mono hI hu.2.2.1) MemLp.zero
      (fun i => (hH i).mono_measure hres) (hdivf.mono' hI)
    rw [show ρ / 4 / 2 = ρ / 8 by ring] at h
    have hB8m : MeasurableSet (ball y (ρ / 8)) := (isOpen_ball y _).measurableSet
    have hB4m : MeasurableSet (ball y (ρ / 4)) := (isOpen_ball y _).measurableSet
    have hlhs : PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 F₁ =
        ENNReal.ofReal (vectorRms volume (ball y (ρ / 8)) g) := by
      rw [hF₁, eLpMeanNormOn_indicator_eq hB8U hB8m g 2]
      exact eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' y hρ8)
        fun i => (hg i).mono_measure (Measure.restrict_mono hB8U le_rfl)
    have hv4 : volume (ball y ρ) ≤ ENNReal.ofReal (4 ^ d) * volume (ball y (ρ / 4)) := by
      have e := volume_ball_mul_eq y y hρ4 (by norm_num : (0 : ℝ) < 4)
      rw [show 4 * (ρ / 4) = ρ by ring] at e
      exact e.le
    have hsub4 : ball y (ρ / 4) ⊆ ball y ρ := ball_subset_ball_of_norm (by linarith)
    have hgP : PDE.eLpMeanNormOn (ball y (ρ / 4)) P (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (4 ^ d) * A := by
      rw [← eLpMeanNormOn_indicator_eq hI hB4m g P]
      exact eLpMeanNormOn_le_of_volume_le hsub4 (volume_ball_ne_zero' y hρ4)
        (volume_ball_ne_top' y ρ) h4d hv4 hP1 _
    have hHn : negativeSobolevOneNorm 2 (ball y (ρ / 4)) (fun _ => 0) H ≤
        ENNReal.ofReal (4 ^ d) * Bn := by
      refine negativeSobolevOneNorm_le_of_volume_le (subset_inter hsub4 hI) hB4m
        ((isOpen_ball y _).measurableSet.inter hUm) (volume_ball_ne_zero' y hρ4)
        (ne_top_of_le_ne_top (volume_ball_ne_top' y ρ) (measure_mono inter_subset_left))
        ?_ 2 _ _
      refine (measureReal_mono inter_subset_left (volume_ball_ne_top' y ρ)).trans (le_of_eq ?_)
      rw [volume_real_ball_eq_unit y hρ, volume_real_ball_eq_unit y hρ4, div_pow]
      field_simp
    rw [hlhs]
    refine h.trans ?_
    refine le_trans ?_ (hKle A Bn).1
    calc ENNReal.ofReal C₃ * (PDE.eLpMeanNormOn (ball y (ρ / 4)) P (fun x => euclideanNorm (g x)) +
          negativeSobolevOneNorm 2 (ball y (ρ / 4)) (fun _ => 0) H)
        ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal (4 ^ d) * A + ENNReal.ofReal (4 ^ d) * Bn) := by
          gcongr
      _ = ENNReal.ofReal K₁ * (A + Bn) := by
          rw [hK₁, ENNReal.ofReal_mul hC₃.le]
          ring
  · -- boundary balls: Lemma C.8 at a boundary point
    obtain ⟨j, hjB, hjU⟩ := nonempty_of_measure_ne_zero h0
    have hjy : euclideanNorm (j - y) < ρ / 8 := hjB
    have hne : (ball y (ρ / 4) ∩ U).Nonempty :=
      ⟨j, (ball_subset_ball_of_norm (by linarith) : ball y (ρ / 8) ⊆ ball y (ρ / 4)) hjB, hjU⟩
    obtain ⟨z', hz', hz'B⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball y hρ4)
      hne hI
    have hzy : euclideanNorm (z' - y) < ρ / 4 := hz'B
    have hyz : euclideanNorm (y - z') < ρ / 4 := by
      have := euclideanNorm_sub_comm' y z'
      linarith
    have hjz : euclideanNorm (j - z') < 3 * ρ / 8 := by
      have := euclideanNorm_sub_le_add j y z'
      linarith
    have hyj : euclideanNorm (y - j) < ρ / 8 := by
      have := euclideanNorm_sub_comm' y j
      linarith
    set r' := 3 * ρ / 4 with hr'def
    have hr' : 0 < r' := by positivity
    have hr2 : 0 < r' / 2 := by positivity
    set W := ball z' (r' / 2) ∩ U with hWdef
    set V := ball z' r' ∩ U with hVdef
    have hWm : MeasurableSet W := ((isOpen_ball z' _).inter hUo).measurableSet
    have hVm : MeasurableSet V := ((isOpen_ball z' _).inter hUo).measurableSet
    have hB1t := volume_ball_ne_top' z' (r' / 2)
    have hB2t := volume_ball_ne_top' z' r'
    have hjV : j ∈ V := ⟨by change euclideanNorm (j - z') < r'; linarith, hjU⟩
    have hV0 : volume V ≠ 0 :=
      (((isOpen_ball z' r').inter hUo).measure_pos volume ⟨j, hjV⟩).ne'
    have hVpos : 0 < volume.real V :=
      ENNReal.toReal_pos hV0 (ne_top_of_le_ne_top hB2t (measure_mono inter_subset_left))
    have hB1pos : 0 < volume.real (ball z' (r' / 2)) :=
      ENNReal.toReal_pos (volume_ball_ne_zero' z' hr2) hB1t
    have hB2eq : volume.real (ball z' r') = 2 ^ d * volume.real (ball z' (r' / 2)) :=
      hdbl z' r' hr'
    have hWV : volume.real W ≤ volume.real V :=
      measureReal_mono (inter_subset_inter_left U (ball_subset_ball_of_norm (by
        have : euclideanNorm (z' - z') = 0 := by simp [euclideanNorm, euclideanSq, dot]
        linarith))) (ne_top_of_le_ne_top hB2t (measure_mono inter_subset_left))
    have hWB1 : volume.real W ≤ volume.real (ball z' (r' / 2)) :=
      measureReal_mono inter_subset_left hB1t
    -- (a) the left-hand side, on the full ball `B_{r'/2}(z')`
    have hsub8 : ball y (ρ / 8) ⊆ ball z' (r' / 2) := ball_subset_ball_of_norm (by
      rw [hr'def]; linarith)
    have hv3 : volume (ball z' (r' / 2)) ≤ ENNReal.ofReal (3 ^ d) * volume (ball y (ρ / 8)) := by
      have e := volume_ball_mul_eq y z' hρ8 (by norm_num : (0 : ℝ) < 3)
      rw [show 3 * (ρ / 8) = r' / 2 by rw [hr'def]; ring] at e
      exact e.le
    have hgi : ∀ i, MemLp (fun x => U.indicator g x i) 2 volume := fun i => by
      have e : (fun x => U.indicator g x i) = U.indicator (fun x => g x i) := by
        funext x
        by_cases hx : x ∈ U <;> simp [hx]
      rw [e]
      exact (memLp_indicator_iff_restrict hUm).2 (hg i)
    have hlhs : PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 F₁ ≤ ENNReal.ofReal (3 ^ d) *
        ENNReal.ofReal (Real.sqrt (volume.real W / volume.real (ball z' (r' / 2))) *
          vectorRms volume W g) := by
      refine (eLpMeanNormOn_le_of_volume_le hsub8 (volume_ball_ne_zero' y hρ8) hB1t h3d hv3
        one_le_two F₁).trans (le_of_eq ?_)
      rw [hF₁, eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' z' hr2)
        (fun i => (hgi i).mono_measure Measure.restrict_le_self),
        vectorRms_indicator_eq hUm hB1t g]
    -- (b) Lemma C.8 on `B_{r'}(z')`
    have h8 := (hC8b a u g (fun _ => 0) H hu MemLp.zero hH hdivf).2 z' hz' r' hr'
    -- (c) the term of `u`: the factor `|W|^{1/2}` cancels the normalization by `|V|`
    have hS := scalarRms_indicator_eq hUm hB2t u
    rw [← hVdef] at hS
    set s := scalarRms volume V u with hsdef
    set S2 := scalarRms volume (ball z' r') (U.indicator u) with hS2def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : Real.sqrt (volume.real W / volume.real (ball z' (r' / 2))) * s ≤ 2 ^ d * S2 := by
      rw [hS, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hs0
      have hle : volume.real W / volume.real (ball z' (r' / 2)) ≤
          (2 ^ d) ^ 2 * (volume.real V / volume.real (ball z' r')) := by
        rw [hB2eq, div_le_iff₀ hB1pos]
        field_simp
        nlinarith [measureReal_nonneg (μ := volume) (s := V)]
      calc Real.sqrt (volume.real W / volume.real (ball z' (r' / 2)))
          ≤ Real.sqrt ((2 ^ d) ^ 2 * (volume.real V / volume.real (ball z' r'))) :=
            Real.sqrt_le_sqrt hle
        _ = 2 ^ d * Real.sqrt (volume.real V / volume.real (ball z' r')) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hdenE : k⁻¹ * volume.real (ball z' r') ≤ volume.real (ball z' r' \ U) := by
      have h := volume_real_ball_le_kappa_diff hκ hz' hr'
      rw [inv_mul_le_iff₀ hk0]
      exact h
    have hsp := hSP U hUo u g hu z' r' hr' k⁻¹ (inv_pos.mpr hk0) hdenE
    have hui : MemLp (U.indicator u) 2 (volume.restrict (ball z' r')) :=
      ((memLp_indicator_iff_restrict hUm).2 hu.1).mono_measure Measure.restrict_le_self
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' z' hr') hui] at hsp
    have hv2 : volume (ball y ρ) ≤ ENNReal.ofReal (2 ^ d) * volume (ball z' r') := by
      have e := volume_ball_mul_eq z' y hr' (by norm_num : (0 : ℝ) < 4 / 3)
      rw [show 4 / 3 * r' = ρ by rw [hr'def]; ring] at e
      rw [e]
      gcongr
      norm_num
    have hsubB : ball z' r' ⊆ ball y ρ := ball_subset_ball_of_norm (by rw [hr'def]; linarith)
    have h2 := eLpMeanNormOn_le_of_volume_le hsubB (volume_ball_ne_zero' z' hr')
      (volume_ball_ne_top' y ρ) h2d hv2 hP1 F₁
    have huterm : ENNReal.ofReal (r'⁻¹ * (Real.sqrt (volume.real W /
        volume.real (ball z' (r' / 2))) * s)) ≤ ENNReal.ofReal Mu * A := by
      calc ENNReal.ofReal (r'⁻¹ * (Real.sqrt (volume.real W /
            volume.real (ball z' (r' / 2))) * s))
          ≤ ENNReal.ofReal (r'⁻¹ * 2 ^ d) * ENNReal.ofReal S2 := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ ≤ ENNReal.ofReal (r'⁻¹ * 2 ^ d) * (ENNReal.ofReal
              ((1 + k⁻¹ ^ (-(1 : ℝ) / 2)) * Cv * r') * (ENNReal.ofReal (2 ^ d) * A)) := by
            gcongr
            exact hsp.trans (mul_le_mul_right h2 _)
        _ = ENNReal.ofReal Mu * A := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [hMu]
            field_simp
    -- (d) the term of `H`, by the interior half of `κ_U` at `j`
    have hvH : volume.real (ball y ρ ∩ U) ≤ MH * volume.real V := by
      have hk1' := volume_real_ball_inter_le_kappa hκ hjU (by positivity : (0 : ℝ) < 3 * ρ / 2)
      have hk2' := volume_real_ball_inter_le_kappa hκ hjU (by positivity : (0 : ℝ) < 3 * ρ / 4)
      rw [show 3 * ρ / 2 / 2 = 3 * ρ / 4 by ring] at hk1'
      rw [show 3 * ρ / 4 / 2 = 3 * ρ / 8 by ring] at hk2'
      have hm1 : volume.real (ball y ρ ∩ U) ≤ volume.real (ball j (3 * ρ / 2) ∩ U) :=
        measureReal_mono (inter_subset_inter_left U (ball_subset_ball_of_norm (by linarith)))
          (ne_top_of_le_ne_top (volume_ball_ne_top' j _) (measure_mono inter_subset_left))
      have hm2 : volume.real (ball j (3 * ρ / 8) ∩ U) ≤ volume.real V :=
        measureReal_mono (inter_subset_inter_left U (ball_subset_ball_of_norm (by
          rw [hr'def]; linarith)))
          (ne_top_of_le_ne_top hB2t (measure_mono inter_subset_left))
      calc volume.real (ball y ρ ∩ U) ≤ k * volume.real (ball j (3 * ρ / 4) ∩ U) := hm1.trans hk1'
        _ ≤ k * (k * volume.real V) :=
            mul_le_mul_of_nonneg_left (hk2'.trans (mul_le_mul_of_nonneg_left hm2 hk0.le)) hk0.le
        _ = MH * volume.real V := by rw [hMH]; ring
    have hHterm : negativeSobolevOneNorm 2 V (fun _ => 0) H ≤ ENNReal.ofReal MH * Bn :=
      negativeSobolevOneNorm_le_of_volume_le (inter_subset_inter_left U hsubB) hVm
        ((isOpen_ball y _).measurableSet.inter hUm) hV0
        (ne_top_of_le_ne_top (volume_ball_ne_top' y ρ) (measure_mono inter_subset_left))
        hvH 2 _ _
    -- assembly
    have ht1 : Real.sqrt (volume.real W / volume.real (ball z' (r' / 2))) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hB1pos).mpr hWB1)
    set q := Real.sqrt (volume.real W / volume.real (ball z' (r' / 2))) with hqdef
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    refine hlhs.trans ?_
    refine le_trans ?_ (hKle A Bn).2
    calc ENNReal.ofReal (3 ^ d) * ENNReal.ofReal (q * vectorRms volume W g)
        = ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal q * ENNReal.ofReal (vectorRms volume W g)) := by
          rw [ENNReal.ofReal_mul hq0]
      _ ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal q * (ENNReal.ofReal C8 *
            (ENNReal.ofReal (r'⁻¹ * s) + negativeSobolevOneNorm 2 V (fun _ => 0) H))) := by
          gcongr
      _ ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal C8 *
            (ENNReal.ofReal (r'⁻¹ * (q * s)) + negativeSobolevOneNorm 2 V (fun _ => 0) H)) := by
          gcongr ENNReal.ofReal (3 ^ d) * ?_
          have hN := ENNReal.ofReal_le_one.mpr ht1
          calc ENNReal.ofReal q * (ENNReal.ofReal C8 *
                (ENNReal.ofReal (r'⁻¹ * s) + negativeSobolevOneNorm 2 V (fun _ => 0) H))
              = ENNReal.ofReal C8 * (ENNReal.ofReal q * ENNReal.ofReal (r'⁻¹ * s) +
                  ENNReal.ofReal q * negativeSobolevOneNorm 2 V (fun _ => 0) H) := by ring
            _ ≤ ENNReal.ofReal C8 * (ENNReal.ofReal (r'⁻¹ * (q * s)) +
                  1 * negativeSobolevOneNorm 2 V (fun _ => 0) H) := by
                rw [← ENNReal.ofReal_mul hq0, show q * (r'⁻¹ * s) = r'⁻¹ * (q * s) by ring]
                gcongr
            _ = _ := by rw [one_mul]
      _ ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal C8 *
            (ENNReal.ofReal Mu * A + ENNReal.ofReal MH * Bn)) := by
          gcongr
      _ ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal C8 *
            (ENNReal.ofReal (Mu + MH) * (A + Bn))) := by
          gcongr
          rw [ENNReal.ofReal_add hMu0 hMH0, add_mul, mul_add, mul_add]
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = ENNReal.ofReal K₂ * (A + Bn) := by
          rw [hK₂, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring

end QSH
