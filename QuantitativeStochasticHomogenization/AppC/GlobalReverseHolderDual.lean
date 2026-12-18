import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolder
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevMono

/-!
# The global reverse Hölder inequality with the dual norm of `H`

The variant of `reverseHolder_eighth_global` whose right side carries the normalized dual norm
`‖H‖_{H̲^{-1}(B_ρ(y) ∩ U)}` in place of `‖H‖_{L̲²(B_ρ(y))}`. The set comparisons use
`negativeSobolevOneNorm_le_of_subset`: the dual norm on `B_{ρ/4}(y)` (interior case) or on
`B_{3ρ/4}(z') ∩ U` (boundary case) is at most a dimensional factor times that on `B_ρ(y) ∩ U`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Set monotonicity of the dual norm with an explicit bound `|B| ≤ M |A|` on the volumes. -/
theorem negativeSobolevOneNorm_le_of_volume_le {A B : Set (Vec d)} (hAB : A ⊆ B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA0 : volume A ≠ 0) (hBt : volume B ≠ ⊤)
    {M : ℝ} (hvol : volume.real B ≤ M * volume.real A) (p : ℝ)
    (f : Vec d → ℝ) (F : Vec d → Vec d) :
    negativeSobolevOneNorm p A f F ≤ ENNReal.ofReal M * negativeSobolevOneNorm p B f F := by
  have hApos : 0 < volume.real A :=
    ENNReal.toReal_pos hA0 (ne_top_of_le_ne_top hBt (measure_mono hAB))
  refine (negativeSobolevOneNorm_le_of_subset hAB hAm hBm hA0 hBt p f F).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hApos).mpr (by linarith))) le_rfl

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

**Corollary C.9, from `B_{ρ/8}(y)` to `B_ρ(y)`, with the dual norm of `H`.** Under the
hypotheses of `reverseHolder_eighth_global`, the term `‖H‖_{L̲²(B_ρ(y))}` is replaced by
`‖H‖_{H̲^{-1}(B_ρ(y) ∩ U)}`, the normalized dual norm of `H` (that is, of `h = ∇·H`) on
`B_ρ(y) ∩ U`. -/
theorem reverseHolder_eighth_global_dual (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) {c R₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hden : HasBoundaryDensity U c R₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g H : Vec d → Vec d),
      H01 U u g → (∀ i, MemLp (fun x => H x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + H x) (fun _ => 0) →
      ∀ (y : Vec d) (ρ : ℝ), 0 < ρ → ρ ≤ R₀ →
        PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 (fun x => euclideanNorm (U.indicator g x)) ≤
          ENNReal.ofReal K *
            (PDE.eLpMeanNormOn (ball y ρ) (ENNReal.ofReal (2 * d / (d + 2)))
                (fun x => euclideanNorm (U.indicator g x)) +
              negativeSobolevOneNorm 2 (ball y ρ ∩ U) (fun _ => 0) H) := by
  obtain ⟨C₃, hC₃, h3⟩ := interiorReverseHolder hd hΛ
  obtain ⟨Cv, hCv, hSP⟩ := sobolevPoincare_of_vanishing hd
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set Cb := boundaryCaccioppoliConstant d Λ c with hCbdef
  have hCb : 0 < Cb := boundaryCaccioppoliConstant_pos d hΛ hc
  have hcm : 0 ≤ c ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hc.le _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h4d : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hc1' : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  set Mu := 1 / c * ((1 + c ^ (-(1 : ℝ) / 2)) * Cv) * 2 ^ d with hMu
  set MH := 2 ^ d / c with hMH
  have hMu0 : 0 ≤ Mu := by positivity
  have hMH0 : 0 ≤ MH := by positivity
  set K₁ := C₃ * 4 ^ d with hK₁
  set K₂ := 3 ^ d * Cb * (Mu + MH) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, by positivity, fun a u g H hu hH hdiv y ρ hρ hρR => ?_⟩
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
      rw [hF1, PDE.eLpMeanNormOn, eLpNorm_indicator_eq_eLpNorm_restrict hUo.measurableSet,
        PDE.normalizedVolumeOn, Measure.restrict_smul, Measure.restrict_restrict hUo.measurableSet,
        Measure.restrict_eq_zero.mpr (by rwa [inter_comm] at h0), smul_zero, eLpNorm_measure_zero]
    rw [hz]
    exact zero_le
  by_cases hI : ball y (ρ / 4) ⊆ U
  · -- interior balls: Corollary C.3
    have hB8U : ball y (ρ / 8) ⊆ U := (ball_subset_ball_of_norm (by
      have : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      linarith)).trans hI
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
    have hsub4 : ball y (ρ / 4) ⊆ ball y ρ := ball_subset_ball_of_norm (by
      have : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      linarith)
    have hgP : PDE.eLpMeanNormOn (ball y (ρ / 4)) P (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (4 ^ d) * A := by
      rw [← eLpMeanNormOn_indicator_eq hI hB4m g P]
      exact eLpMeanNormOn_le_of_volume_le hsub4 (volume_ball_ne_zero' y hρ4)
        (volume_ball_ne_top' y ρ) h4d hv4 hP1 _
    have hHn : negativeSobolevOneNorm 2 (ball y (ρ / 4)) (fun _ => 0) H ≤
        ENNReal.ofReal (4 ^ d) * Bn := by
      refine negativeSobolevOneNorm_le_of_volume_le (subset_inter hsub4 hI) hB4m
        ((isOpen_ball y _).measurableSet.inter hUo.measurableSet) (volume_ball_ne_zero' y hρ4)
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
    have hne : (ball y (ρ / 4) ∩ U).Nonempty := by
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h0
      exact ⟨x, (ball_subset_ball_of_norm (by
        have : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
        linarith) : ball y (ρ / 8) ⊆ ball y (ρ / 4)) hx.1, hx.2⟩
    obtain ⟨z', hz', hz'B⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball y hρ4)
      hne hI
    have hzy : euclideanNorm (z' - y) < ρ / 4 := hz'B
    set r' := 3 * ρ / 4 with hr'def
    have hr' : 0 < r' := by positivity
    have hr'R : r' ≤ R₀ := by linarith
    have hr'2R : r' / 2 ≤ R₀ := by linarith
    obtain ⟨hcacc, hW0⟩ := boundaryCaccioppoli_of_density hd0 hΛ hUo a hu MemLp.zero hH hdivf
      hc hden hz' hr' hr'2R
    obtain ⟨hdenI, hdenE⟩ := hden z' hz' r' hr' hr'R
    have hVt : volume (ball z' r' ∩ U) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_ball_ne_top' z' r') (measure_mono inter_subset_left)
    have hBr'pos : 0 < volume.real (ball z' r') := by
      rw [volume_real_ball_eq_unit z' hr']
      exact mul_pos (pow_pos hr' d) (PDE.volume_euclideanBall_toReal_pos 0 one_pos)
    have hV0 : volume (ball z' r' ∩ U) ≠ 0 := by
      intro h0'
      have : volume.real (ball z' r' ∩ U) = 0 := by rw [measureReal_def, h0', ENNReal.toReal_zero]
      nlinarith
    have hVU : ball z' r' ∩ U ⊆ U := inter_subset_right
    have hVm : MeasurableSet (ball z' r' ∩ U) := ((isOpen_ball z' _).inter hUo).measurableSet
    have hres : volume.restrict (ball z' r' ∩ U) ≤ volume.restrict U :=
      Measure.restrict_mono hVU le_rfl
    -- the balls
    have hsubB : ball z' r' ⊆ ball y ρ := ball_subset_ball_of_norm (by linarith)
    have hsub8 : ball y (ρ / 8) ⊆ ball z' (3 * (ρ / 8)) := ball_subset_ball_of_norm (by
      have := euclideanNorm_sub_comm' y z'
      linarith)
    have hr'half : 3 * (ρ / 8) = r' / 2 := by rw [hr'def]; ring
    -- (a) the left-hand side
    have hW'm : MeasurableSet (ball z' (r' / 2) ∩ U) :=
      ((isOpen_ball z' _).inter hUo).measurableSet
    have hlhs : PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 F₁ ≤
        ENNReal.ofReal (3 ^ d) * ENNReal.ofReal (vectorRms volume (ball z' (r' / 2) ∩ U) g) := by
      have hv3 : volume (ball z' (3 * (ρ / 8))) ≤
          ENNReal.ofReal (3 ^ d) * volume (ball y (ρ / 8)) :=
        (volume_ball_mul_eq y z' hρ8 (by norm_num : (0 : ℝ) < 3)).le
      refine (eLpMeanNormOn_le_of_volume_le hsub8 (volume_ball_ne_zero' y hρ8)
        (volume_ball_ne_top' z' _) h3d hv3 one_le_two F₁).trans ?_
      gcongr
      rw [hr'half]
      refine (eLpMeanNormOn_le_of_eq_zero_off inter_subset_left hW'm
        (isOpen_ball z' _).measurableSet (volume_ball_ne_top' z' _)
        (fun x hx => ?_) 2).trans ?_
      · exact euclideanNorm_indicator_of_notMem fun hxU => hx.2 ⟨hx.1, hxU⟩
      · rw [hF₁, eLpMeanNormOn_indicator_eq inter_subset_right hW'm g 2]
        exact (eLpMeanNormOn_two_euclideanNorm_eq hW0 fun i => (hg i).mono_measure
          (Measure.restrict_mono inter_subset_right le_rfl)).le
    -- (b) the term of `H`
    have hvH : volume.real (ball y ρ ∩ U) ≤ MH * volume.real (ball z' r' ∩ U) := by
      refine (measureReal_mono inter_subset_left (volume_ball_ne_top' y ρ)).trans ?_
      rw [volume_real_ball_eq_unit y hρ]
      rw [volume_real_ball_eq_unit z' hr'] at hdenI
      have hω := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
      have hpow : ρ ^ d ≤ 2 ^ d * r' ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hρ.le (by rw [hr'def]; linarith) d
      rw [hMH, div_mul_eq_mul_div, le_div_iff₀ hc]
      calc ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * c
          ≤ 2 ^ d * r' ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * c := by
            gcongr
        _ = 2 ^ d * (c * (r' ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal)) := by
            ring
        _ ≤ 2 ^ d * volume.real (ball z' r' ∩ U) := by gcongr
    have hHterm : negativeSobolevOneNorm 2 (ball z' r' ∩ U) (fun _ => 0) H ≤
        ENNReal.ofReal MH * Bn :=
      negativeSobolevOneNorm_le_of_volume_le (inter_subset_inter_left U hsubB) hVm
        ((isOpen_ball y _).measurableSet.inter hUo.measurableSet) hV0
        (ne_top_of_le_ne_top (volume_ball_ne_top' y ρ) (measure_mono inter_subset_left))
        hvH 2 _ _
    -- (c) the term of `u`
    have hv1c : volume (ball z' r') ≤ ENNReal.ofReal (1 / c) * volume (ball z' r' ∩ U) := by
      refine volume_le_ofReal_mul_of_real (M := 1 / c) (volume_ball_ne_top' z' r') hVt
        (by positivity) ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
      exact hdenI
    have hv2 : volume (ball y ρ) ≤ ENNReal.ofReal (2 ^ d) * volume (ball z' r') := by
      have e := volume_ball_mul_eq z' y hr' (by norm_num : (0 : ℝ) < 4 / 3)
      rw [show 4 / 3 * r' = ρ by rw [hr'def]; ring] at e
      rw [e]
      gcongr
      norm_num
    have hsp := hSP U hUo u g hu z' r' hr' c hc hdenE
    have huterm : ENNReal.ofReal (r'⁻¹ * scalarRms volume (ball z' r' ∩ U) u) ≤
        ENNReal.ofReal Mu * A := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr'.le),
        ← eLpMeanNormOn_two_eq_ofReal_scalarRms hV0 (hu.1.mono_measure hres),
        ← eLpMeanNormOn_indicator_eq' hVU hVm u 2]
      have h1 := eLpMeanNormOn_le_of_volume_le inter_subset_left hV0 (volume_ball_ne_top' z' r')
        hc1' hv1c one_le_two (U.indicator u)
      have h2 := eLpMeanNormOn_le_of_volume_le hsubB (volume_ball_ne_zero' z' hr')
        (volume_ball_ne_top' y ρ) h2d hv2 hP1 F₁
      calc ENNReal.ofReal r'⁻¹ * PDE.eLpMeanNormOn (ball z' r' ∩ U) 2 (U.indicator u)
          ≤ ENNReal.ofReal r'⁻¹ * (ENNReal.ofReal (1 / c) * (ENNReal.ofReal
              ((1 + c ^ (-(1 : ℝ) / 2)) * Cv * r') * (ENNReal.ofReal (2 ^ d) * A))) := by
            exact mul_le_mul_right (h1.trans (mul_le_mul_right (hsp.trans
              (mul_le_mul_right h2 _)) _)) _
        _ = ENNReal.ofReal Mu * A := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hMu]
            congr 2
            field_simp
    -- assembly
    refine hlhs.trans ?_
    refine le_trans ?_ (hKle A Bn).2
    calc ENNReal.ofReal (3 ^ d) * ENNReal.ofReal (vectorRms volume (ball z' (r' / 2) ∩ U) g)
        ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal Cb *
            (ENNReal.ofReal Mu * A + ENNReal.ofReal MH * Bn)) := by
          gcongr
          exact hcacc.trans (by gcongr; exact hHterm)
      _ ≤ ENNReal.ofReal (3 ^ d) * (ENNReal.ofReal Cb *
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
