import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg

/-!
# The mixed derivative `DDG = ∇_y ∇_x G` of the elliptic Green function (Theorem 8.16)

Armstrong–Kuusi–Mourrat, Section 8.5: the elliptic Green function is `G = ∫_0^∞ P dt`, (8.49), and
its derivatives are the time integrals of those of `P` (AKM.txt 20070, the pattern of (8.53),
AKM.txt 20134-20181). Plan task M10 (part b).

We set `DDG(x, y)_{ij} = ∫_0^∞ ∂_{y_j} ∂_{x_i} P(t, x, y) dt` and prove, at a pole `x`, the `DDG`
clause of `theorem_8_16_statement` from space-time bounds on the annuli `B_M(x) \ B_δ(x)` around
the pole. The gradient `DG(x, ·)` enters only through the identity
`DG(x, y)_i = ∫_0^∞ ∂_{x_i} P(t, x, y) dt` (part a).

Filled gap: the book takes these identifications for granted ("an integration in time"). The weak
gradient in `y` is proved by testing every time slice and exchanging the integrals (Fubini), with
integrability from the bounds
`∫_{B_M(x) \ B_δ(x)} (∫_0^∞ |∂_{x_i} P(t, x, w)| dt)² dw < ∞` and
`∫_{B_M(x) \ B_δ(x)} (∫_0^∞ |∂_{y_j} ∂_{x_i} P(t, x, w)| dt)² dw < ∞`, `δ > 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Annuli around the pole -/

private theorem continuous_euclideanNorm_gm : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem euclideanNorm_sub_le_gm (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have h := euclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

private theorem euclideanNorm_sub_comm_gm (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem euclideanNorm_sub_pos_gm {x y : Vec d} (h : x ≠ y) :
    0 < euclideanNorm (x - y) := by
  rcases (Real.sqrt_nonneg (euclideanSq (x - y))).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have h0 : euclideanSq (x - y) = 0 :=
      le_antisymm (Real.sqrt_eq_zero'.1 h'.symm) (euclideanSq_nonneg _)
    refine h (sub_eq_zero.1 (funext fun i => ?_))
    have hi : (x - y) i ^ 2 ≤ euclideanSq (x - y) := by
      simp only [euclideanSq, dot]
      have := Finset.single_le_sum (f := fun k => (x - y) k * (x - y) k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [sq] using this
    rw [h0] at hi
    show (x - y) i = 0
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hi (sq_nonneg _))

/-- The annulus `B_M(x) \ B_δ(x)` around the pole `x`. -/
def mixedAnnulus (x : Vec d) (δ M : ℝ) : Set (Vec d) := ball x M \ ball x δ

theorem measurableSet_mixedAnnulus (x : Vec d) (δ M : ℝ) :
    MeasurableSet (mixedAnnulus x δ M) :=
  (measurableSet_ball' x M).diff (measurableSet_ball' x δ)

theorem volume_mixedAnnulus_ne_top (x : Vec d) (δ M : ℝ) : volume (mixedAnnulus x δ M) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono sdiff_subset) (volume_ball_lt_top x M)).ne

/-- A ball avoiding the pole lies in an annulus around it. -/
theorem ball_subset_mixedAnnulus {x y : Vec d} {R : ℝ} :
    ball y R ⊆ mixedAnnulus x (euclideanNorm (y - x) - R) (euclideanNorm (y - x) + R) := by
  intro w hw
  have hw' : euclideanNorm (w - y) < R := hw
  have h1 := euclideanNorm_sub_le_gm y w x
  have h2 := euclideanNorm_sub_le_gm w y x
  rw [euclideanNorm_sub_comm_gm y w] at h1
  refine ⟨show euclideanNorm (w - x) < _ by linarith, fun h => ?_⟩
  have h' : euclideanNorm (w - x) < _ := h
  linarith

/-- A compact set avoiding the pole lies in an annulus around it with `δ > 0`. -/
theorem exists_mixedAnnulus_of_isCompact {T : Set (Vec d)} (hT : IsCompact T) {x : Vec d}
    (hx : x ∉ T) : ∃ δ M : ℝ, 0 < δ ∧ T ⊆ mixedAnnulus x δ M := by
  rcases T.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 0, one_pos, by simp [h]⟩
  have hc : Continuous fun w : Vec d => euclideanNorm (w - x) :=
    continuous_euclideanNorm_gm.comp (continuous_id.sub continuous_const)
  obtain ⟨w₀, hw₀, hmin⟩ := hT.exists_isMinOn hne hc.continuousOn
  obtain ⟨w₁, -, hmax⟩ := hT.exists_isMaxOn hne hc.continuousOn
  refine ⟨euclideanNorm (w₀ - x), euclideanNorm (w₁ - x) + 1,
    euclideanNorm_sub_pos_gm fun h => hx (h ▸ hw₀), fun w hw => ⟨?_, fun h => ?_⟩⟩
  · show euclideanNorm (w - x) < _
    have : euclideanNorm (w - x) ≤ euclideanNorm (w₁ - x) := hmax hw
    linarith
  · have h' : euclideanNorm (w - x) < euclideanNorm (w₀ - x) := h
    have : euclideanNorm (w₀ - x) ≤ euclideanNorm (w - x) := hmin hw
    linarith

/-- `ℝ^d \ {x}` has full measure (`d ≥ 1`). -/
theorem restrict_compl_singleton_gm (hd : 0 < d) (x : Vec d) :
    (volume : Measure (Vec d)).restrict {x}ᶜ = volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : NullSingletonClass (volume : Measure (Vec d)) := Measure.pi_nullSingletonClass'
  exact restrict_compl_singleton x

/-- A function integrable on every annulus around `x` is locally integrable on `ℝ^d \ {x}`. -/
theorem locallyIntegrableOn_compl_of_mixedAnnulus {f : Vec d → ℝ} {x : Vec d}
    (hf : ∀ δ M : ℝ, 0 < δ → IntegrableOn f (mixedAnnulus x δ M)) :
    LocallyIntegrableOn f {x}ᶜ := by
  intro w hw
  have hr : 0 < euclideanNorm (w - x) / 2 :=
    half_pos (euclideanNorm_sub_pos_gm (Set.mem_compl_singleton_iff.1 hw))
  refine ⟨ball w (euclideanNorm (w - x) / 2),
    mem_nhdsWithin_of_mem_nhds ((isOpen_ball w _).mem_nhds (mem_ball_self w hr)), ?_⟩
  exact (hf _ _ (by linarith)).mono_set ball_subset_mixedAnnulus

/-! ## Time integrals over `(0, ∞)` -/

/-- `∫⁻_S F < ∞` from `∫⁻_S F² < ∞` on a set of finite measure. -/
theorem lintegral_ne_top_of_sq_gm {S : Set (Vec d)} (hS : volume S ≠ ∞) {F : Vec d → ℝ≥0∞}
    (hF : ∫⁻ w in S, F w ^ 2 ≠ ∞) : ∫⁻ w in S, F w ≠ ∞ := by
  have hle : ∀ c : ℝ≥0∞, c ≤ 1 + c ^ 2 := fun c => by
    rcases le_total c 1 with h | h
    · exact h.trans le_self_add
    · calc c = c * 1 := (mul_one c).symm
        _ ≤ c * c := mul_le_mul' le_rfl h
        _ = c ^ 2 := (sq c).symm
        _ ≤ 1 + c ^ 2 := le_add_self
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun w => hle (F w))
  rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, one_mul]
  exact ENNReal.add_ne_top.2 ⟨hS, hF⟩

/-- The product measure `volume|_S ⊗ ν` is `(volume ⊗ ν)|_(S × ℝ)`. -/
theorem prod_restrict_left_gm (S : Set (Vec d)) (ν : Measure ℝ) [SFinite ν] :
    (volume.restrict S).prod ν = ((volume : Measure (Vec d)).prod ν).restrict (S ×ˢ univ) := by
  conv_lhs => rw [← Measure.restrict_univ (μ := ν)]
  exact Measure.prod_restrict S univ

variable {F : ℝ → Vec d → ℝ}

/-- The time integral `w ↦ ∫_0^∞ F(t, w) dt` is a.e.-strongly measurable on every `S`. -/
theorem aestronglyMeasurable_timeIntegral_gm
    (hF : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))) (S : Set (Vec d)) :
    AEStronglyMeasurable (fun w => ∫ t in Ioi (0 : ℝ), F t w) (volume.restrict S) := by
  have h : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [prod_restrict_left_gm]
    exact hF.restrict
  exact h.integral_prod_right'

/-- **`L²` of the time integral** on `S` from `∫_S (∫_0^∞ |F| dt)² < ∞`. -/
theorem memLp_timeIntegral_gm
    (hF : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))) {S : Set (Vec d)}
    (hT : ∫⁻ w in S, (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) ^ 2 ≠ ∞) :
    MemLp (fun w => ∫ t in Ioi (0 : ℝ), F t w) 2 (volume.restrict S) := by
  have hm := aestronglyMeasurable_timeIntegral_gm hF S
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  refine lt_of_le_of_lt ?_ hT.lt_top
  refine lintegral_mono fun w => ?_
  have h1 : ‖∫ t in Ioi (0 : ℝ), F t w‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ :=
    enorm_integral_le_lintegral_enorm _
  calc ‖(∫ t in Ioi (0 : ℝ), F t w) ^ 2‖ₑ = ‖∫ t in Ioi (0 : ℝ), F t w‖ₑ ^ 2 := by
        rw [enorm_pow]
    _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) ^ 2 := pow_le_pow_left' h1 2

/-- **Integrability of the time integral** on `S` from `∫_S ∫_0^∞ |F| dt < ∞`. -/
theorem integrableOn_timeIntegral_gm
    (hF : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))) {S : Set (Vec d)}
    (hT : ∫⁻ w in S, ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ ≠ ∞) :
    IntegrableOn (fun w => ∫ t in Ioi (0 : ℝ), F t w) S := by
  refine ⟨aestronglyMeasurable_timeIntegral_gm hF S, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hT.lt_top
  exact enorm_integral_le_lintegral_enorm _

/-- `F(t, w) ψ(w)` is integrable on `ℝ^d × (0, ∞)` when `ψ` is bounded and vanishes off `S`
and `∫_S ∫_0^∞ |F| dt < ∞`. -/
theorem integrable_prod_mul_gm
    (hF : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    {ψ : Vec d → ℝ} (hψ : Continuous ψ) {S : Set (Vec d)} (hS : MeasurableSet S) {B : ℝ}
    (hψ0 : ∀ w, w ∉ S → ψ w = 0) (hb : ∀ w, |ψ w| ≤ B)
    (hT : ∫⁻ w in S, ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ ≠ ∞) :
    Integrable (fun z : Vec d × ℝ => F z.2 z.1 * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1 * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hF.mul (hψ.comp continuous_fst).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  show ∫⁻ z, ‖F z.2 z.1 * ψ z.1‖ₑ
    ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) < ∞
  rw [lintegral_prod _ hmeas.enorm]
  have hpt : ∀ w, ∫⁻ t in Ioi (0 : ℝ), ‖F t w * ψ w‖ₑ ≤
      S.indicator (fun w => ENNReal.ofReal (max B 0) * ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      calc ∫⁻ t in Ioi (0 : ℝ), ‖F t w * ψ w‖ₑ
          = ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ * ‖ψ w‖ₑ := by simp only [enorm_mul]
        _ = (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) * ‖ψ w‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) * ENNReal.ofReal (max B 0) := by
            gcongr
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal ((hb w).trans (le_max_left _ _))
        _ = _ := mul_comm _ _
    · have h0 : (fun t => ‖F t w * ψ w‖ₑ) = fun _ => 0 := by
        funext t
        rw [hψ0 w hw, mul_zero, enorm_zero]
      rw [h0, lintegral_zero]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.lt_top

/-- A continuous function vanishing off a compact set is bounded. -/
theorem exists_abs_le_of_zero_off_compact_gm {ψ : Vec d → ℝ} (hψ : Continuous ψ)
    {T : Set (Vec d)} (hT : IsCompact T) (hψ0 : ∀ w, w ∉ T → ψ w = 0) :
    ∃ B : ℝ, ∀ w, |ψ w| ≤ B := by
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max C 0, fun w => ?_⟩
  by_cases hw : w ∈ T
  · exact le_max_of_le_left (by have := hC w hw; rwa [Real.norm_eq_abs] at this)
  · rw [hψ0 w hw, abs_zero]
    exact le_max_right _ _

/-! ## The weak gradient of a time integral -/

/-- **The weak gradient of `∫_0^∞ F(t, ·) dt` off the pole.** If every slice `F(t, ·)`, `t > 0`,
has the weak gradient `Φ(t, ·)` on `ℝ^d` and `F`, `Φ` are integrable on `A × (0, ∞)` for every
annulus `A` around `x`, then `∫_0^∞ Φ(t, ·) dt` is the weak gradient of `∫_0^∞ F(t, ·) dt` on
`ℝ^d \ {x}`. Filled gap (Fubini). -/
theorem hasWeakGradient_timeIntegral (hd : 0 < d) {Φ : ℝ → Vec d → Vec d} {x : Vec d}
    (hslice : ∀ t, 0 < t → HasWeakGradient univ (F t) (Φ t))
    (hFm : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hΦm : ∀ j : Fin d, AEStronglyMeasurable (fun z : Vec d × ℝ => Φ z.2 z.1 j)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hF1 : ∀ δ M : ℝ, 0 < δ →
      ∫⁻ w in mixedAnnulus x δ M, ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ ≠ ∞)
    (hΦ1 : ∀ δ M : ℝ, 0 < δ → ∀ j : Fin d,
      ∫⁻ w in mixedAnnulus x δ M, ∫⁻ t in Ioi (0 : ℝ), ‖Φ t w j‖ₑ ≠ ∞) :
    HasWeakGradient {x}ᶜ (fun w => ∫ t in Ioi (0 : ℝ), F t w)
      (fun w j => ∫ t in Ioi (0 : ℝ), Φ t w j) := by
  intro j
  refine ⟨locallyIntegrableOn_compl_of_mixedAnnulus fun δ M hδ =>
      integrableOn_timeIntegral_gm hFm (hF1 δ M hδ),
    locallyIntegrableOn_compl_of_mixedAnnulus fun δ M hδ =>
      integrableOn_timeIntegral_gm (hΦm j) (hΦ1 δ M hδ j), fun φ hφ => ?_⟩
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_mixedAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton x))
  have hAm : MeasurableSet (mixedAnnulus x δ M) := measurableSet_mixedAnnulus x δ M
  have hφc : Continuous φ := hφ.1.continuous
  have hφ'c : Continuous fun w => coordinateDerivative j φ w := by
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hφ'0 : ∀ w, w ∉ T → coordinateDerivative j φ w = 0 := by
    intro w hw
    have h0 : fderiv ℝ φ w = 0 := by
      by_contra h
      exact hw (support_fderiv_subset ℝ h)
    show fderiv ℝ φ w (unitVector j) = 0
    rw [h0]
    rfl
  have hφ0 : ∀ w, w ∉ T → φ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport hw
  obtain ⟨B₁, hB₁⟩ := exists_abs_le_of_zero_off_compact_gm hφ'c hTc hφ'0
  obtain ⟨B₂, hB₂⟩ := exists_abs_le_of_zero_off_compact_gm hφc hTc hφ0
  have hF1' : Integrable (fun z : Vec d × ℝ => F z.2 z.1 * coordinateDerivative j φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_prod_mul_gm hFm hφ'c hAm (fun w hw => hφ'0 w fun h => hw (hsub h)) hB₁
      (hF1 δ M hδ)
  have hF2' : Integrable (fun z : Vec d × ℝ => Φ z.2 z.1 j * φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_prod_mul_gm (hΦm j) hφc hAm (fun w hw => hφ0 w fun h => hw (hsub h)) hB₂
      (hΦ1 δ M hδ j)
  have hφU : IsSpatialTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hsl : ∀ t ∈ Ioi (0 : ℝ), ∫ w, F t w * coordinateDerivative j φ w =
      -(∫ w, Φ t w j * φ w) := by
    intro t ht
    have h := ((hslice t ht) j).2.2 φ hφU
    simpa only [Measure.restrict_univ] using h
  rw [restrict_compl_singleton_gm hd x]
  calc ∫ w, (∫ t in Ioi (0 : ℝ), F t w) * coordinateDerivative j φ w
      = ∫ w, ∫ t in Ioi (0 : ℝ), F t w * coordinateDerivative j φ w :=
        integral_congr_ae (ae_of_all _ fun w => (integral_mul_const _ _).symm)
    _ = ∫ t in Ioi (0 : ℝ), ∫ w, F t w * coordinateDerivative j φ w :=
        integral_integral_swap (f := fun w t => F t w * coordinateDerivative j φ w) hF1'
    _ = ∫ t in Ioi (0 : ℝ), -(∫ w, Φ t w j * φ w) :=
        setIntegral_congr_fun measurableSet_Ioi hsl
    _ = -(∫ t in Ioi (0 : ℝ), ∫ w, Φ t w j * φ w) := integral_neg _
    _ = -(∫ w, ∫ t in Ioi (0 : ℝ), Φ t w j * φ w) :=
        congrArg Neg.neg (integral_integral_swap (f := fun w t => Φ t w j * φ w) hF2').symm
    _ = -(∫ w, (∫ t in Ioi (0 : ℝ), Φ t w j) * φ w) :=
        congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun w => integral_mul_const _ _))

/-! ## The mixed derivative of the Green function -/

/-- `DDG(x, y)_{ij} = ∫_0^∞ ∂_{y_j} ∂_{x_i} P(t, x, y) dt`, the mixed derivative of `G`
(AKM.txt 20070, the pattern of (8.53)). -/
def greenMixedOf (DDP : ℝ → Vec d → Vec d → Mat d) (x y : Vec d) : Mat d :=
  fun i j => ∫ t in Ioi (0 : ℝ), DDP t x y i j

/-- The space-time bounds at the pole `x` on the annuli `B_M(x) \ B_δ(x)`, `δ > 0`:
`∫_A (∫_0^∞ |∂_{x_i} P(t, x, w)| dt)² dw < ∞` and
`∫_A (∫_0^∞ |∂_{y_j} ∂_{x_i} P(t, x, w)| dt)² dw < ∞`. -/
def MixedTimeSq (DxP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d)
    (x : Vec d) : Prop :=
  (∀ δ M : ℝ, 0 < δ → ∀ i : Fin d,
    ∫⁻ w in mixedAnnulus x δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DxP t x w i‖ₑ) ^ 2 ≠ ∞) ∧
  ∀ δ M : ℝ, 0 < δ → ∀ i j : Fin d,
    ∫⁻ w in mixedAnnulus x δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DDP t x w i j‖ₑ) ^ 2 ≠ ∞

/-- **`DDG(x, ·) ∈ L²` on balls avoiding the pole `x`.** -/
theorem memLp_greenMixedOf_ball {DxP : ℝ → Vec d → Vec d → Vec d}
    {DDP : ℝ → Vec d → Vec d → Mat d} {x : Vec d} (hT : MixedTimeSq DxP DDP x)
    (hm : ∀ i j : Fin d, AEStronglyMeasurable (fun z : Vec d × ℝ => DDP z.2 x z.1 i j)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    {y' : Vec d} {R : ℝ} (hR : R < euclideanNorm (y' - x)) (i j : Fin d) :
    MemLp (fun y => greenMixedOf DDP x y i j) 2 (volume.restrict (ball y' R)) :=
  (memLp_timeIntegral_gm (F := fun t y => DDP t x y i j) (hm i j)
    (hT.2 _ _ (by linarith) i j)).mono_measure
    (Measure.restrict_mono ball_subset_mixedAnnulus le_rfl)

/-- **The weak gradient of `DG(x, ·)_i` is `DDG(x, ·)_{i·}` on `ℝ^d \ {x}`**, from the weak
gradients of the slices `∂_{x_i} P(t, x, ·)` (`IsParabolicGreenRegular`). -/
theorem hasWeakGradient_greenMixedOf (hd : 0 < d) {DxP : ℝ → Vec d → Vec d → Vec d}
    {DDP : ℝ → Vec d → Vec d → Mat d} {DG : Vec d → Vec d → Vec d} {x : Vec d}
    (hDG : ∀ (y : Vec d) (i : Fin d), DG x y i = ∫ t in Ioi (0 : ℝ), DxP t x y i)
    (hslice : ∀ i : Fin d, ∀ t, 0 < t →
      HasWeakGradient univ (fun y => DxP t x y i) (fun y j => DDP t x y i j))
    (hm1 : ∀ i : Fin d, AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 x z.1 i)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hm2 : ∀ i j : Fin d, AEStronglyMeasurable (fun z : Vec d × ℝ => DDP z.2 x z.1 i j)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hT : MixedTimeSq DxP DDP x) (i : Fin d) :
    HasWeakGradient {x}ᶜ (fun y => DG x y i) (fun y j => greenMixedOf DDP x y i j) := by
  have hDG' : (fun y => DG x y i) = fun y => ∫ t in Ioi (0 : ℝ), DxP t x y i :=
    funext fun y => hDG y i
  rw [hDG']
  exact hasWeakGradient_timeIntegral (F := fun t y => DxP t x y i)
    (Φ := fun t y j => DDP t x y i j) hd (hslice i) (hm1 i) (fun j => hm2 i j)
    (fun δ M hδ => lintegral_ne_top_of_sq_gm (volume_mixedAnnulus_ne_top x δ M) (hT.1 δ M hδ i))
    (fun δ M hδ j =>
      lintegral_ne_top_of_sq_gm (volume_mixedAnnulus_ne_top x δ M) (hT.2 δ M hδ i j))

/-! ## Measurability -/

/-- `volume ⊗ volume|_(0,∞)` is `volume` restricted to `ℝ^d × (0, ∞)`. -/
theorem prod_restrict_Ioi_gm :
    (volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioi 0) := by
  have h := Measure.prod_restrict (μ := (volume : Measure (Vec d)))
    (ν := (volume : Measure ℝ)) univ (Ioi 0)
  rw [Measure.restrict_univ] at h
  rw [h, Measure.volume_eq_prod]

/-- A solution in the half space `ℝ^d × (0, ∞)` (with its gradient) is a.e.-strongly measurable
there: it agrees with an `H¹_par` function on each cylinder `B_{n+1} × [1/(n+1), n+2]`. -/
theorem aestronglyMeasurable_of_halfSpace {Λ : ℝ} {a : CoefficientField d Λ}
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} (h : IsHalfSpaceParabolicSolution a v Dv) :
    AEStronglyMeasurable v ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
      ∀ j : Fin d, AEStronglyMeasurable (fun z => Dv z j)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [prod_restrict_Ioi_gm]
  set S : ℕ → Set (Vec d × ℝ) := fun n =>
    ball (0 : Vec d) (n + 1) ×ˢ Icc (1 / ((n : ℝ) + 1)) (n + 2) with hS
  have hcov : univ ×ˢ Ioi (0 : ℝ) ⊆ ⋃ n, S n := by
    rintro ⟨w, τ⟩ ⟨-, hτ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (euclideanNorm w) (max τ τ⁻¹))
    have h1 : euclideanNorm w < n + 1 := by
      linarith [le_max_left (euclideanNorm w) (max τ τ⁻¹)]
    have h2 : τ ≤ n + 1 := by
      linarith [le_max_left τ τ⁻¹, le_max_right (euclideanNorm w) (max τ τ⁻¹)]
    have h3 : τ⁻¹ ≤ n + 1 := by
      linarith [le_max_right τ τ⁻¹, le_max_right (euclideanNorm w) (max τ τ⁻¹)]
    refine mem_iUnion.2 ⟨n, ?_, ?_, by linarith⟩
    · show euclideanNorm (w - 0) < n + 1
      rwa [sub_zero]
    · rw [one_div]
      exact (inv_le_comm₀ (a := (n : ℝ) + 1) (by positivity) (Set.mem_Ioi.1 hτ)).2 h3
  have hSn : ∀ n : ℕ, ∃ u : PDE.ParH1Function (ball (0 : Vec d) ((n : ℝ) + 1))
      (Icc (1 / ((n : ℝ) + 1)) (n + 2)), ∀ z ∈ S n, u.toFun z = v z ∧ u.grad z = Dv z := by
    intro n
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlt : 1 / ((n : ℝ) + 1) < n + 2 := by
      calc 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn1
        _ < n + 2 := by linarith
    obtain ⟨u, hu, -⟩ := h ((n : ℝ) + 1) (by positivity) _ _ (by positivity) hlt
    exact ⟨u, hu⟩
  have hm : ∀ n, MeasurableSet (S n) := fun n =>
    (measurableSet_ball' _ _).prod measurableSet_Icc
  refine ⟨?_, fun j => ?_⟩
  · have hS' : ∀ n, AEStronglyMeasurable v (volume.restrict (S n)) := by
      intro n
      obtain ⟨u, hu⟩ := hSn n
      refine u.memL2.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (hm n)] with z hz
      exact (hu z hz).1
    exact (aestronglyMeasurable_iUnion_iff.2 hS').mono_measure
      (Measure.restrict_mono hcov le_rfl)
  · have hS' : ∀ n, AEStronglyMeasurable (fun z => Dv z j) (volume.restrict (S n)) := by
      intro n
      obtain ⟨u, hu⟩ := hSn n
      refine (u.gradMemL2 j).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (hm n)] with z hz
      rw [(hu z hz).2]
    exact (aestronglyMeasurable_iUnion_iff.2 hS').mono_measure
      (Measure.restrict_mono hcov le_rfl)

/-- **The joint measurability of `DDG`** from that of `∇_y ∇_x P` in `(x, y, t)`. -/
theorem aestronglyMeasurable_greenMixedOf {DDP : ℝ → Vec d → Vec d → Mat d}
    (hm : ∀ i j : Fin d, AEStronglyMeasurable
      (fun p : (Vec d × Vec d) × ℝ => DDP p.2 p.1.1 p.1.2 i j)
      ((volume : Measure (Vec d × Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    AEStronglyMeasurable (fun q : Vec d × Vec d => greenMixedOf DDP q.1 q.2) volume := by
  have he : ∀ i j : Fin d, AEMeasurable (fun q : Vec d × Vec d => greenMixedOf DDP q.1 q.2 i j)
      volume := fun i j => (hm i j).integral_prod_right'.aemeasurable
  have h : AEMeasurable (fun q : Vec d × Vec d => fun i j => greenMixedOf DDP q.1 q.2 i j)
      volume := aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => he i j
  exact h.aestronglyMeasurable

/-! ## The weak gradient and `L²` part of the `DDG` clause -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **The weak gradient and the `L²` bound of the `DDG` clause of Theorem 8.16** for
`DDG = greenMixedOf DDP`: for a.e. pole `x`, `DDG(x, ·)_{i·}` is the weak gradient of `DG(x, ·)_i`
on `ℝ^d \ {x}`, and `DDG(x, ·) ∈ L²(B_R(y'))` for `R < |y' - x|`. -/
theorem greenMixedOf_gradient_clause (hd : 0 < d) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    {DG : Vec d → Vec d → Vec d}
    (hDG : ∀ (x y : Vec d) (i : Fin d), DG x y i = ∫ t in Ioi (0 : ℝ), DxP t x y i)
    (hT : ∀ᵐ x, MixedTimeSq DxP DDP x) :
    ∀ᵐ x, (∀ i : Fin d,
        HasWeakGradient {x}ᶜ (fun y => DG x y i) (fun y j => greenMixedOf DDP x y i j)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => greenMixedOf DDP x y i j) 2 (volume.restrict (ball y' R)) := by
  filter_upwards [hR.2.2, hT] with x hx hTx
  have hm := fun i => aestronglyMeasurable_of_halfSpace (hx i).2
  refine ⟨fun i => hasWeakGradient_greenMixedOf hd (hDG x) (fun i => (hx i).1)
      (fun i => (hm i).1) (fun i j => (hm i).2 j) hTx i,
    fun y' R hR' i j => memLp_greenMixedOf_ball hTx (fun i j => (hm i).2 j) hR' i j⟩

end Green

end QSH
