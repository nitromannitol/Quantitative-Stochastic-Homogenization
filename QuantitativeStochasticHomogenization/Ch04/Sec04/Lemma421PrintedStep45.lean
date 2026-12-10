import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Printed

/-!
# Lemma 4.21 by the printed route: Steps 4 and 5, (4.101) and (4.102)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21 (pp. 160-161), AKM 10378-10459.

Step 4 (AKM 10378-10400): "Applying statement (iii)₁ of Theorem 3.8 and using that `r ⩾ Y_γs`, we
deduce, for each `j`, the existence of `u_j ∈ A₁` satisfying, for every `ρ ∈ [r, S/2]`,
`‖w_j − u_j‖_{L̲²(B_{2ρ})} ⩽ C (ρ/S)² ‖w_j − v_j‖_{L̲²(B_S)}`. By the Caccioppoli inequality, this
yields `‖∇w_j − ∇u_j‖_{L̲²(B_ρ)} ⩽ C (ρ/S) (1/S) ‖w_j − v_j‖_{L̲²(B_S)}`. Applying (4.99) [...]
Taking the supremum over `ρ ∈ [r, S/2]`, we obtain (4.101)."

Step 5 (AKM 10401-10459): the layer-cake formula (4.90) for `‖∇w_j − ∇u_j‖²_{L²(Φ_r^δ)}`, with the
truncated heat kernel `Φ_r^δ = Φ_r 1_{B_T}` of (4.89), split at `rt = S/2`: below, (4.101); above,
"we just give up the volume factor", `‖∇w_j‖_{L̲²(B_T)}` and `‖∇u_j‖_{L̲²(B_T)}` bounded by `C`;
then Lemma A.4 and `(r/S)² S^{−2α} = r^{−2γ}`.

Contents (all deterministic; Steps 2-3 enter through the hypothesis (4.99) on
`‖w_j − v_j‖_{L̲²(B_S)}`, the form in which Step 3 states it, `∫_{B_S} (w − v)² ≤ S^d Z²`):

* `estimate_4_101_det`: Step 4 for one coefficient field `a` on the event, with the conclusion of
  Theorem 3.8 (iii)₁ at the origin as the hypothesis `hiii`: there is `u ∈ A₁` and a weak gradient
  `g` of `w − u` on `B_T` with `ρ⁻¹ ‖g‖_{L̲²(B_ρ)} ⩽ C S⁻² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [r, S/2]`.
* `estimate_4_101`: the same with `hiii` supplied by `theorem_3_8_iii_one_at` (almost surely, on
  `r ≥ X`).
* `scalarRms_le_of_lintegral_le`: (4.99) in Step 3's form gives
  `‖w − v‖_{L̲²(B_S)} ≤ |B₁|^{-1/2} Z`.
* `estimate_4_102_det`: Step 5 with (4.90) (`lintegral_heatKernel_mul_le_layerCake`), the split
  at `rt = S/2`.
* `scale_4_102`: `(r/S)² S^{−2α} ≤ r^{−2γ}` for `S = r^{1+δ−ε}`, `ε` as on p. 155.
* `tail_4_102`: the part above `S/2` is `≤ C r^{−2γ}` (the print's `≤ C S^{−100d}`).

Lemma A.4 is not needed: below `S/2` the bound is a deterministic multiple of the single random
variable `‖w_j − v_j‖_{L̲²(B_S)}` of (4.99).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step 4: (4.101) -/

/-- The constant of (4.101): `256 √Λ 2^{d/2} C₀`. -/
def constant4101 (d : ℕ) (Λ C₀ : ℝ) : ℝ := 256 * Real.sqrt Λ * Real.sqrt (2 ^ d) * C₀

theorem constant4101_nonneg {Λ C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ constant4101 d Λ C₀ := by
  unfold constant4101; positivity

/-- **Step 4 of the proof of Lemma 4.21, (4.101)**, for one coefficient field on the event
`r ≥ X`: `hiii` is the conclusion of Theorem 3.8 (iii)₁ at the origin. For `w ∈ A(B_T)`,
`v ∈ A₁` and `2r ≤ S ≤ T`, there are `u ∈ A₁` and a weak gradient `g = ∇w − ∇u` on `B_T` with
`ρ⁻¹ ‖g‖_{L̲²(B_ρ)} ≤ C S⁻² ‖w − v‖_{L̲²(B_S)}` for every `ρ ∈ [r, S/2]`, `C = C(d, Λ, C₀)`.

Proof as printed: (iii)₁ for the solution `w − v` in `B_S` gives `φ ∈ A₁` with
`‖w − v − φ‖_{L̲²(B_{2ρ})} ≤ C₀ (2ρ/S)² ‖w − v‖_{L̲²(B_S)}`; `u := v + φ`; the Caccioppoli
inequality on `B_ρ ⊆ B_{2ρ}` (`caccioppoli_ball`) gives the gradient. -/
theorem estimate_4_101_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {C₀ X : ℝ}
    (hiii : ∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBallAt a 0 R u →
      ∃ φ ∈ solutionGrowthSpace a 1, ∀ ρ : ℝ, X ≤ ρ → ρ ≤ R →
        scalarRms volume (ball 0 ρ) (fun y => u y - φ y) ≤
          C₀ * (ρ / R) ^ 2 * scalarRms volume (ball 0 R) u)
    {r S T : ℝ} (hr : 0 < r) (hXr : X ≤ r) (hrS : 2 * r ≤ S) (hST : S ≤ T) {w v : Vec d → ℝ}
    (hw : IsSolutionBall a T w) (hv : v ∈ solutionGrowthSpace a 1) :
    ∃ u ∈ solutionGrowthSpace a 1, ∃ g : Vec d → Vec d,
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 T))) ∧
      HasWeakGradient (ball 0 T) (fun x => w x - u x) g ∧
      ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
        ρ⁻¹ * vectorRms volume (ball 0 ρ) g ≤
          constant4101 d Λ C₀ * (S ^ 2)⁻¹ * scalarRms volume (ball 0 S) (fun x => w x - v x) := by
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hvT : IsSolutionBall a T v := isSolutionBall_of_mem_solutionGrowthSpace hv hT
  have hwv : IsSolutionBall a T (fun x => w x - v x) := hw.sub hvT
  obtain ⟨φ, hφ, hφest⟩ := hiii S (by linarith) _ (hwv.mono hST)
  refine ⟨fun x => v x + φ x, add_mem_solutionGrowthSpace hv hφ, ?_⟩
  have hsol : IsSolutionBall a T (fun x => (w x - v x) - φ x) :=
    hwv.sub (isSolutionBall_of_mem_solutionGrowthSpace hφ hT)
  have he : (fun x => w x - (v x + φ x)) = fun x => (w x - v x) - φ x := by
    funext x; ring
  rw [he]
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hsol
  refine ⟨g, hg, hgrad, fun ρ hrρ h2ρ => ?_⟩
  have hρ : 0 < ρ := hr.trans_le hrρ
  have h2ρT : 2 * ρ ≤ T := h2ρ.trans hST
  have hsub := ball_zero_subset_ball_zero (d := d) h2ρT
  have hle : volume.restrict (ball (0 : Vec d) (2 * ρ)) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono hsub le_rfl
  have hcacc := caccioppoli_ball hΛ a (z := 0) hρ (by linarith : ρ < 2 * ρ)
    (hL2.mono_measure hle) (fun i => (hg i).mono_measure hle) (hgrad.mono hsub)
    (hdiv.mono' hsub) 0
  simp only [sub_zero, show 2 * ρ - ρ = ρ by ring] at hcacc
  -- (iii)₁ at radius `2ρ`
  have hiii2 := hφest (2 * ρ) (by linarith) h2ρ
  set Z := scalarRms volume (ball (0 : Vec d) S) (fun x => w x - v x) with hZ
  set Q := scalarRms volume (ball (0 : Vec d) (2 * ρ)) (fun y => (w y - v y) - φ y) with hQ
  set A := vectorRms volume (ball (0 : Vec d) ρ) g with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hvρ : 0 < volume.real (ball (0 : Vec d) ρ) := volume_real_ball_pos 0 hρ
  have hv2 : volume.real (ball (0 : Vec d) (2 * ρ)) = 2 ^ d * volume.real (ball (0 : Vec d) ρ) :=
    volume_real_ball_mul two_pos ρ
  -- `A² ≤ 4Λ (32/ρ)² 2^d Q²`
  have hA2 : A ^ 2 ≤ 4 * Λ * (32 / ρ) ^ 2 * 2 ^ d * Q ^ 2 := by
    rw [hA, hQ, Lemma415Energy.vectorRms_sq_eq, Lemma415Energy.scalarRms_sq_eq, hv2]
    have h1 : (volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x) ≤
        (volume.real (ball (0 : Vec d) ρ))⁻¹ *
          (4 * Λ * (32 / ρ) ^ 2 * ∫ x in ball 0 (2 * ρ), (w x - v x - φ x) ^ 2) :=
      mul_le_mul_of_nonneg_left hcacc (inv_nonneg.2 hvρ.le)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hB0 : 0 ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by positivity
  have hAB : A ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by
    refine (pow_le_pow_iff_left₀ hA0 hB0 two_ne_zero).1 (hA2.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by positivity)]
    ring
  have hQZ : Q ≤ C₀ * (2 * ρ / S) ^ 2 * Z := hiii2
  have hc0 : 0 ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) := by positivity
  calc ρ⁻¹ * A ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q) :=
        mul_le_mul_of_nonneg_left hAB (inv_nonneg.2 hρ.le)
    _ ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * (C₀ * (2 * ρ / S) ^ 2 * Z)) := by
        gcongr
    _ = constant4101 d Λ C₀ * (S ^ 2)⁻¹ * Z := by
        unfold constant4101
        field_simp
        ring

/-- **(4.101) almost surely**: Theorem 3.8 (iii)₁ (`theorem_3_8_iii_one_at`) supplies the
hypothesis of `estimate_4_101_det` with a scale `X ≤ O_s(C_X)`: almost surely, for all
`X ≤ r`, `2r ≤ S ≤ T`, `w ∈ A(B_T)` and `v ∈ A₁`, there is `u ∈ A₁` with
`ρ⁻¹ ‖∇w − ∇u‖_{L̲²(B_ρ)} ≤ C S⁻² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [r, S/2]`. -/
theorem estimate_4_101 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, Measurable X ∧ OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧
        ∀ᵐ a ∂P, ∀ r S T : ℝ, X a ≤ r → 2 * r ≤ S → S ≤ T → ∀ w v : Vec d → ℝ,
          IsSolutionBall a T w → v ∈ solutionGrowthSpace a 1 →
          ∃ u ∈ solutionGrowthSpace a 1, ∃ g : Vec d → Vec d,
            (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 T))) ∧
            HasWeakGradient (ball 0 T) (fun x => w x - u x) g ∧
            ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
              ρ⁻¹ * vectorRms volume (ball 0 ρ) g ≤
                C * (S ^ 2)⁻¹ * scalarRms volume (ball 0 S) (fun x => w x - v x) := by
  obtain ⟨C₀, CX, hC₀, hCX, h⟩ := theorem_3_8_iii_one_at hd hΛ hs hsd
  refine ⟨constant4101 d Λ C₀, CX, constant4101_nonneg hC₀, hCX, fun P hP => ?_⟩
  obtain ⟨X, hXm, hXos, hX1, hae⟩ := h P hP
  refine ⟨fun a => X a 0, hXm.comp (measurable_id.prodMk measurable_const), hXos 0,
    fun a => hX1 a 0, ?_⟩
  filter_upwards [hae] with a ha
  intro r S T hXr hrS hST w v hw hv
  have hr : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (hX1 a 0)) hXr
  exact estimate_4_101_det hΛ.le a (fun R hR u hu => ha 0 R hR u hu) hr hXr hrS hST hw hv

/-- (4.99) in the form of Step 3, `∫_{B_S} f² ≤ S^d Z²`, gives `‖f‖_{L̲²(B_S)} ≤ |B₁|^{-1/2} Z`. -/
theorem scalarRms_le_of_lintegral_le {S Z : ℝ} (hS : 0 < S) (hZ : 0 ≤ Z) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 S)))
    (h : ∫⁻ x in ball 0 S, ENNReal.ofReal (f x ^ 2) ≤ ENNReal.ofReal (S ^ d * Z ^ 2)) :
    scalarRms volume (ball (0 : Vec d) S) f ≤
      (Real.sqrt (volume.real (ball (0 : Vec d) 1)))⁻¹ * Z := by
  have hv1 : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
  have hvS : volume.real (ball (0 : Vec d) S) = S ^ d * volume.real (ball (0 : Vec d) 1) := by
    simpa using volume_real_ball_mul (d := d) hS 1
  have hint : Integrable (fun x => f x ^ 2) (volume.restrict (ball 0 S)) :=
    hf.integrable_sq
  have hI : ∫ x in ball 0 S, f x ^ 2 ≤ S ^ d * Z ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      hint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hB0 : 0 ≤ (Real.sqrt (volume.real (ball (0 : Vec d) 1)))⁻¹ * Z := by positivity
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hB0 two_ne_zero).1 ?_
  show scalarRms volume (ball (0 : Vec d) S) f ^ 2 ≤ _
  rw [Lemma415Energy.scalarRms_sq_eq, hvS, mul_pow, inv_pow, Real.sq_sqrt hv1.le]
  calc (S ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ x in ball 0 S, f x ^ 2
      ≤ (S ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * (S ^ d * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (volume.real (ball (0 : Vec d) 1))⁻¹ * Z ^ 2 := by
        field_simp

/-! ## Step 5: (4.102) -/

/-- The Gaussian moment `∫_0^∞ t^q e^{-b t²} dt` as a lower integral. -/
private theorem lintegral_Ioi_rpow_mul_exp_eq {b q : ℝ} (hb : 0 < b) (hq : -1 < q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ q * Real.exp (-b * t ^ 2)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-b * t ^ 2)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_sq hb hq)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
      have ht0 : 0 < t := ht
      positivity))).symm

/-- Rearranging `ofReal a * (ofReal b * V * ofReal c)` into `V * ofReal (a b c)`. -/
private theorem ofReal_mul_mul_mul_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (V : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * V * ENNReal.ofReal c) =
      V * ENNReal.ofReal (a * b * c) := by
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
  ring

/-- The bound for one `t > 1` in Step 5, under the layer-cake weight `t^{d+1} e^{-t²/4} (tr)^{-d}`
of (4.90): below `rt = S/2` by (4.101) at `ρ = tr`; above, "we just give up the volume factor",
with `e^{-t²/4} ≤ e² e^{-S/(2r)} e^{-t²/8}` for `t > S/(2r)`. -/
private theorem step5_pointwise {r S T K M t : ℝ} (hr : 0 < r) (ht : 1 < t) (hT0 : 0 < T)
    {F : Vec d → ℝ≥0∞}
    (h4101 : ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
      ∫⁻ x in ball 0 ρ, F x ≤ volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ * K) ^ 2))
    (hT : ∫⁻ x in ball 0 T, F x ≤ volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ))) *
        ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((r * K) ^ 2 *
          (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2)) +
        Real.exp 2 * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2 *
          (t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2))) := by
  have ht0 : 0 < t := by linarith
  have htr : 0 < t * r := mul_pos ht0 hr
  have hw0 : 0 ≤ t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ)) := by positivity
  have hA : 0 ≤ (r * K) ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2)) := by positivity
  have hB : 0 ≤ Real.exp 2 * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2 *
      (t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2)) := by positivity
  have e1 : (t * r) ^ (-(d : ℝ)) * (t * r) ^ d = 1 := by
    rw [Real.rpow_neg htr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ htr.ne')]
  by_cases hts : 2 * (t * r) ≤ S
  · -- below `S/2`: (4.101) at `ρ = tr`
    have h1 : ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
        ENNReal.ofReal ((t * r) ^ d) * volume (ball (0 : Vec d) 1) *
          ENNReal.ofReal ((t * r * K) ^ 2) := by
      rw [← volume_ball_zero_mul htr 1, mul_one]
      exact (lintegral_mono fun x => indicator_le_self _ _ x).trans
        (h4101 (t * r) (le_mul_of_one_le_left hr.le ht.le) hts)
    have e2 : t ^ ((d : ℝ) + 3) = t ^ (d + 1) * t ^ 2 := by
      rw [show (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      ring
    have e3 : Real.exp (-t ^ 2 / 4) = Real.exp (-(1 / 4) * t ^ 2) := by congr 1; ring
    calc ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ))) *
          ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
        ≤ ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ))) *
            (ENNReal.ofReal ((t * r) ^ d) * volume (ball (0 : Vec d) 1) *
              ENNReal.ofReal ((t * r * K) ^ 2)) := by gcongr
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((r * K) ^ 2 *
            (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2))) := by
          have e : t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ)) * (t * r) ^ d *
              (t * r * K) ^ 2 =
                (r * K) ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2)) := by
            rw [e2, e3]
            linear_combination (t ^ (d + 1) * Real.exp (-(1 / 4) * t ^ 2) * t ^ 2 * r ^ 2 * K ^ 2) *
              e1
          rw [← e, ofReal_mul_mul_mul_eq hw0 (by positivity)]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB
  · -- above `S/2`: give up the volume factor
    have hts' : S / (2 * r) < t := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h1 : ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
        ENNReal.ofReal (T ^ d) * volume (ball (0 : Vec d) 1) * ENNReal.ofReal (M ^ 2) := by
      rw [← volume_ball_zero_mul hT0 1, mul_one]
      refine le_trans ?_ hT
      rw [lintegral_indicator (measurableSet_ball' 0 T),
        Measure.restrict_restrict (measurableSet_ball' 0 T)]
      exact lintegral_mono_set inter_subset_left
    have hvol : (t * r) ^ (-(d : ℝ)) * T ^ d ≤ (T / r) ^ d := by
      rw [Real.rpow_neg htr.le, Real.rpow_natCast, div_pow, inv_mul_eq_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [mul_pow]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht.le)
    have hexp : Real.exp (-t ^ 2 / 4) ≤
        Real.exp 2 * Real.exp (-(S / (2 * r))) * Real.exp (-(1 / 8) * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (t - 4)]
    have e4 : t ^ ((d : ℝ) + 1) = t ^ (d + 1) := by
      rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hreal : t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ)) * T ^ d * M ^ 2 ≤
        Real.exp 2 * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2 *
          (t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2)) := by
      rw [e4]
      have hp : 0 ≤ t ^ (d + 1) := by positivity
      have hM : 0 ≤ M ^ 2 := sq_nonneg M
      calc t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ)) * T ^ d * M ^ 2
          = t ^ (d + 1) * M ^ 2 * Real.exp (-t ^ 2 / 4) * ((t * r) ^ (-(d : ℝ)) * T ^ d) := by
            ring
        _ ≤ t ^ (d + 1) * M ^ 2 * (Real.exp 2 * Real.exp (-(S / (2 * r))) *
              Real.exp (-(1 / 8) * t ^ 2)) * (T / r) ^ d := by gcongr
        _ = _ := by ring
    calc ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ))) *
          ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
        ≤ ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ))) *
            (ENNReal.ofReal (T ^ d) * volume (ball (0 : Vec d) 1) * ENNReal.ofReal (M ^ 2)) := by
          gcongr
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal
            (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * r) ^ (-(d : ℝ)) * T ^ d * M ^ 2) := by
          rw [ofReal_mul_mul_mul_eq hw0 (by positivity)]
      _ ≤ _ := by
          gcongr
          exact hreal.trans (le_add_of_nonneg_left hA)

/-- **Step 5 of the proof of Lemma 4.21, (4.102)**, deterministic, as printed (AKM 10401-10459):
let `F = |∇w − ∇u|²` with (4.101) in the form `∫_{B_ρ} F ≤ |B_ρ| (ρK)²` for `ρ ∈ [r, S/2]`
(`K = C S^{−2} ‖w − v‖_{L̲²(B_S)}` from `estimate_4_101_det`) and the energy bound
`∫_{B_T} F ≤ |B_T| M²`. Then, with the truncated heat kernel `Φ_r^δ = Φ_r 1_{B_T}` of (4.89),
`‖(∇w − ∇u)‖²_{L²(Φ_r^δ)} ≤ C(d) |B₁| (G₁ (rK)² + G₂ e^{−S/(2r)} (T/r)^d M²)` with Gaussian
moments `G₁, G₂(d)`.

Proof as printed: the layer-cake formula (4.90) (`lintegral_heatKernel_mul_le_layerCake`), split
at `rt = S/2`; below, (4.101) at `ρ = rt`; above, "we just give up the volume factor"; the two
integrals in `t` are Gaussian moments (the tail one carrying `e^{−S/(2r)}`). -/
theorem estimate_4_102_det :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ ∀ {r S T K M : ℝ}, 0 < r → 2 * r ≤ S → S ≤ T →
      ∀ {F : Vec d → ℝ≥0∞}, AEMeasurable F volume →
      (∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
        ∫⁻ x in ball 0 ρ, F x ≤ volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ * K) ^ 2)) →
      (∫⁻ x in ball 0 T, F x ≤ volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2)) →
      ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x) * (ball (0 : Vec d) T).indicator F x ≤
        ENNReal.ofReal (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2)) * (volume (ball (0 : Vec d) 1) *
          ENNReal.ofReal (G₁ * (r * K) ^ 2 +
            G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq3 : (-1 : ℝ) < (d : ℝ) + 3 := by linarith
  have hq1 : (-1 : ℝ) < (d : ℝ) + 1 := by linarith
  set G₁ : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2) with hG₁
  set G₂ : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2) with hG₂
  have hG1 : 0 ≤ G₁ := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  have hG2 : 0 ≤ G₂ := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  refine ⟨G₁, Real.exp 2 * G₂, hG1, by positivity,
    fun {r S T K M} hr h2rS hST {F} hF h4101 hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlc := lintegral_heatKernel_mul_le_layerCake (d := d) hr 0
    (hF.indicator (measurableSet_ball' 0 T))
  refine hlc.trans (mul_le_mul_right ?_ _)
  set A : ℝ := (r * K) ^ 2 with hAdef
  set B : ℝ := Real.exp 2 * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2 with hBdef
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := by positivity
  have hm : ∀ {q b : ℝ}, Measurable fun t : ℝ => ENNReal.ofReal (t ^ q * Real.exp (-b * t ^ 2)) :=
    fun {q b} => ((measurable_id.pow_const q).mul (by fun_prop)).ennreal_ofReal
  calc ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) *
          (t * r) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
      ≤ ∫⁻ t in Ioi 1, volume (ball (0 : Vec d) 1) * ENNReal.ofReal
          (A * (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2)) +
            B * (t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2))) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht =>
          step5_pointwise hr (mem_Ioi.mp ht) hT0 h4101 hT
    _ ≤ ∫⁻ t in Ioi 0, volume (ball (0 : Vec d) 1) *
          (ENNReal.ofReal A * ENNReal.ofReal (t ^ ((d : ℝ) + 3) * Real.exp (-(1 / 4) * t ^ 2)) +
            ENNReal.ofReal B *
              ENNReal.ofReal (t ^ ((d : ℝ) + 1) * Real.exp (-(1 / 8) * t ^ 2))) := by
        refine (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)).trans
          (setLIntegral_mono' measurableSet_Ioi fun t ht => le_of_eq ?_)
        have ht0 : 0 < t := ht
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
          ENNReal.ofReal_mul hB]
    _ = volume (ball (0 : Vec d) 1) * (ENNReal.ofReal A * ENNReal.ofReal G₁ +
          ENNReal.ofReal B * ENNReal.ofReal G₂) := by
        rw [lintegral_const_mul' _ _ (volume_ball_ne_top' 0 1),
          lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow_mul_exp_eq
            (by norm_num) hq3, lintegral_Ioi_rpow_mul_exp_eq (by norm_num) hq1]
    _ = _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_add (mul_nonneg hA hG1) (mul_nonneg hB hG2)]
        congr 2
        rw [hAdef, hBdef]
        ring

/-- `r^q e^{−r^κ/2}` is bounded on `r ≥ 1`, by `2^n n!` with `n = ⌈q/κ⌉`. -/
private theorem rpow_mul_exp_neg_le {κ q : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → r ^ q * Real.exp (-(r ^ κ / 2)) ≤ C := by
  set n : ℕ := ⌈q / κ⌉₊
  refine ⟨2 ^ n * n.factorial, by positivity, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set x := r ^ κ with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hr hκ.le
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hrq : r ^ q = x ^ (q / κ) := by
    rw [hx, ← Real.rpow_mul hr0, mul_div_cancel₀ _ hκ.ne']
  have h1 : x ^ (q / κ) ≤ x ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
  have h2 : x ^ n ≤ 2 ^ n * n.factorial * Real.exp (x / 2) := by
    have h := Real.pow_div_factorial_le_exp (x / 2) (div_nonneg hx0 zero_le_two) n
    rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n.factorial), div_pow] at h
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc x ^ n = 2 ^ n * (x ^ n / 2 ^ n) := by field_simp
      _ ≤ 2 ^ n * (Real.exp (x / 2) * n.factorial) := by gcongr
      _ = 2 ^ n * n.factorial * Real.exp (x / 2) := by ring
  have he : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc r ^ q * Real.exp (-(x / 2)) ≤ 2 ^ n * n.factorial * Real.exp (x / 2) *
        Real.exp (-(x / 2)) := by
        rw [hrq]; gcongr; exact h1.trans h2
    _ = 2 ^ n * n.factorial := by rw [mul_assoc, he, mul_one]

/-- **The exponents of Step 5**: with `S = r^{1+δ−ε}` and `ε ≤ (α(1+δ) + δ − γ)/(1+α)` (the
definition of `ε`, AKM 10063-10066), `(r/S)² S^{−2α} ≤ r^{−2γ}` for `r ≥ 1` (the print writes `=`,
which holds when `ε` is the first term of the minimum). -/
theorem scale_4_102 {r α δ γ ε : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    (hε : ε ≤ (α * (1 + δ) + δ - γ) / (1 + α)) :
    (r / r ^ (1 + δ - ε)) ^ 2 * (r ^ (1 + δ - ε)) ^ (-2 * α) ≤ r ^ (-2 * γ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hε' : ε * (1 + α) ≤ α * (1 + δ) + δ - γ := (le_div_iff₀ (by linarith)).1 hε
  have e1 : r / r ^ (1 + δ - ε) = r ^ (1 - (1 + δ - ε)) := by
    rw [Real.rpow_sub hr0 1 (1 + δ - ε), Real.rpow_one]
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le,
    ← Real.rpow_add hr0]
  refine Real.rpow_le_rpow_of_exponent_le hr ?_
  push_cast
  nlinarith

/-- **The tail of Step 5**: with `S = r^{1+δ−ε}`, `T = r^{1+δ}` and `0 < ε < δ`,
`e^{−S/(2r)} (T/r)^d ≤ C r^{−2γ}` for `r ≥ 1` (the print: `≤ C S^{−100d}`). -/
theorem tail_4_102 {δ ε γ : ℝ} (hεδ : ε < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) * (r ^ (1 + δ) / r) ^ d ≤ C * r ^ (-2 * γ) := by
  obtain ⟨C, hC, h⟩ := rpow_mul_exp_neg_le (sub_pos.2 hεδ) (q := δ * d + 2 * γ)
  refine ⟨C, hC, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have e1 : r ^ (1 + δ - ε) / (2 * r) = r ^ (δ - ε) / 2 := by
    rw [show 1 + δ - ε = 1 + (δ - ε) by ring, Real.rpow_add hr0, Real.rpow_one]
    field_simp
  have e2 : (r ^ (1 + δ) / r) ^ d = r ^ (δ * d) := by
    rw [Real.rpow_add hr0, Real.rpow_one, mul_div_cancel_left₀ _ hr0.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hr0.le]
  have e3 : r ^ (δ * d) = r ^ (δ * d + 2 * γ) * r ^ (-2 * γ) := by
    rw [← Real.rpow_add hr0]; ring_nf
  rw [e1, e2, e3]
  have hpos : 0 ≤ r ^ (-2 * γ) := Real.rpow_nonneg hr0.le _
  calc Real.exp (-(r ^ (δ - ε) / 2)) * (r ^ (δ * d + 2 * γ) * r ^ (-2 * γ))
      = (r ^ (δ * d + 2 * γ) * Real.exp (-(r ^ (δ - ε) / 2))) * r ^ (-2 * γ) := by ring
    _ ≤ C * r ^ (-2 * γ) := mul_le_mul_of_nonneg_right (h r hr) hpos

/-- **The `O_s` bookkeeping of Step 5**: if `Y ≤ A Z² + B` with `Z ≥ 0`, `Z ≤ O_s(θ)` (this is
(4.99) through (4.101): `Z = ‖w_j − v_j‖_{L̲²(B_S)} ≤ O_s(C S^{1−α})`), then
`Y − B ≤ O_{s/2}(A θ²)`. -/
theorem osBound_4_102 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {s θ A B : ℝ} (hA : 0 < A) (hZ : OsBound P Z s θ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hY : Measurable Y) (hle : ∀ ω, Y ω ≤ A * Z ω ^ 2 + B) :
    OsBound P (fun ω => Y ω - B) (s / 2) (A * θ ^ 2) :=
  ((hZ.sq hZ0).const_mul hA).of_le (hY.sub_const B) fun ω => by linarith [hle ω]

end QSH
