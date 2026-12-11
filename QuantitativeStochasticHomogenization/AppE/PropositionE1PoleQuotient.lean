import QuantitativeStochasticHomogenization.AppE.PropositionE1Green
import QuantitativeStochasticHomogenization.AppE.LemmaE5Steps
import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.LocalSliceEnergy
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools

/-!
# Proposition E.1, (E.9): Lemma E.4 on cylinders of `(0, ∞) × ℝ^d`

Tools for Step 2 of the proof of Proposition E.1 (AKM.txt 30800-30810), where Lemma E.4 is applied
twice: to `w_i = ∂_{x_i}P(·, x, ·)` (through its difference quotients in the pole `x`) and to
`P(·, ·, z)`.

* `isHalfSpaceParabolicSolution_smul_sub`: `c (v₁ - v₂)` solves when `v₁` and `v₂` do; this makes
  the difference quotients `(P(·, x + h eᵢ, ·) - P(·, x, ·))/h` solutions.
* `exists_translated_cylinder`: a solution in `(0, ∞) × ℝ^d` on the centred cylinder
  `B_R × (-τ, 0]` after the translation `(z, s) ↦ (c + z, T + s)`, `τ < T`.
* `lintegral_grad_le_E4`: **Lemma E.4** in the form used in the print, `‖∇v‖_{L²(inner)} ≤
  C R⁻¹ ‖v‖_{L²(outer)}`, for the cylinders `B_{σ'R}(c) × (T - εσ'R², T)` inside
  `B_R(c) × (T - εR², T)`, with `C(ε, σ', Λ)` (`E5.energy_E17`, i.e. Lemma E.4 with the cutoff
  of (E.17)).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-- **`c (v₁ - v₂)` solves** `(∂ₜ - ∇·a∇)w = 0` in `(0, ∞) × ℝ^d` when `v₁` and `v₂` do. -/
theorem isHalfSpaceParabolicSolution_smul_sub {a : CoefficientField d Λ}
    {v₁ v₂ : Vec d × ℝ → ℝ} {Dv₁ Dv₂ : Vec d × ℝ → Vec d}
    (h₁ : IsHalfSpaceParabolicSolution a v₁ Dv₁) (h₂ : IsHalfSpaceParabolicSolution a v₂ Dv₂)
    (c : ℝ) :
    IsHalfSpaceParabolicSolution a (fun z => c * (v₁ z - v₂ z)) (fun z => c • (Dv₁ z - Dv₂ z)) := by
  intro R hR t₀ t₁ ht₀ ht₀₁
  obtain ⟨u₁, hu₁, hs₁⟩ := h₁ R hR t₀ t₁ ht₀ ht₀₁
  obtain ⟨u₂, hu₂, hs₂⟩ := h₂ R hR t₀ t₁ ht₀ ht₀₁
  have hB : MeasurableSet (ball (0 : Vec d) R) := measurableSet_ball 0 R
  refine ⟨PDE.Parabolic.NashLower.smulParH1 c (subParH1Local hB u₁ u₂), fun z hz => ?_,
    isParabolicSolution_smulParH1 c
      (isParabolicSolution_subParH1 hB measurableSet_Icc (fun _ _ => rfl) hs₁ hs₂)⟩
  obtain ⟨e1, e2⟩ := hu₁ z hz
  obtain ⟨e3, e4⟩ := hu₂ z hz
  refine ⟨?_, ?_⟩
  · show c * (u₁.toFun z - u₂.toFun z) = _
    rw [e1, e3]
  · show c • (u₁.grad z - u₂.grad z) = _
    rw [e2, e4]

/-- **A solution in `(0, ∞) × ℝ^d` on a translated cylinder**: for `0 < τ < T` and `c ∈ ℝ^d`,
`(z, s) ↦ v(c + z, s + T)` with gradient `Dv(c + z, s + T)` is (the representative of) a weak
solution of the equation of the translated field `T_c a` in `B_R × (-τ, 0]`. -/
theorem exists_translated_cylinder (a : CoefficientField d Λ) {v : Vec d × ℝ → ℝ}
    {Dv : Vec d × ℝ → Vec d} (hv : IsHalfSpaceParabolicSolution a v Dv) (c : Vec d)
    {T R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hτT : τ < T) :
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-τ) 0),
      (∀ w ∈ ball (0 : Vec d) R ×ˢ Icc (-τ) 0,
        u.toFun w = v (c + w.1, w.2 + T) ∧ u.grad w = Dv (c + w.1, w.2 + T)) ∧
      IsParabolicSolution (translate c a) (ball 0 R) (Ioc (-τ) 0) u (fun _ => 0) := by
  have hv' := isHalfSpaceParabolicSolution_translate a c hv
  obtain ⟨u₁, hu₁, hs₁⟩ := hv' R hR (-τ + T) (0 + T) (by linarith) (by linarith)
  have hB : MeasurableSet (ball (0 : Vec d) R) := measurableSet_ball 0 R
  set u₂ := parH1TimeShiftOn hB T u₁
  have hs₂ := isParabolicSolution_parH1TimeShiftOn (translate c a) hB hs₁
  refine ⟨PDE.Parabolic.NashLower.restrictParH1 (subset_refl _) Ioc_subset_Icc_self u₂,
    fun w hw => ?_, E7.isParabolicSolution_restrict (subset_refl _) Ioc_subset_Icc_self hs₂⟩
  have hw' : (w.1, w.2 + T) ∈ ball (0 : Vec d) R ×ˢ Icc (-τ + T) (0 + T) :=
    ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  exact hu₁ _ hw'

/-- The translation `w ↦ w + p` of `ℝ^d × ℝ` preserves the Lebesgue measure: set integrals. -/
theorem setLIntegral_add_right (f : Vec d × ℝ → ℝ≥0∞) (p : Vec d × ℝ)
    (S : Set (Vec d × ℝ)) :
    ∫⁻ z in S, f z = ∫⁻ w in (fun w => w + p) ⁻¹' S, f (w + p) := by
  have hmp : MeasurePreserving (fun w : Vec d × ℝ => w + p) volume volume := by
    have h := (measurePreserving_add_right (volume : Measure (Vec d)) p.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) p.2)
    rw [← Measure.volume_eq_prod] at h
    exact h
  exact (hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight p).measurableEmbedding
    f S).symm

/-- The cylinder `B_ρ(c) × (T - τ, T)` pulled back by `w ↦ w + (c, T)`. -/
theorem preimage_add_cylinder (c : Vec d) (T ρ τ : ℝ) :
    (fun w : Vec d × ℝ => w + (c, T)) ⁻¹' (ball c ρ ×ˢ Ioo (T - τ) T) =
      ball (0 : Vec d) ρ ×ˢ Ioo (-τ) 0 := by
  ext w
  simp only [mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, mem_Ioo, ball, mem_ofPred_eq,
    add_sub_cancel_right, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- The cylinder `B_ρ(c) × (T - τ, T)` is measurable. -/
theorem measurableSet_cylinder (c : Vec d) (T ρ τ : ℝ) :
    MeasurableSet (ball c ρ ×ˢ Ioo (T - τ) T) :=
  (measurableSet_ball c ρ).prod measurableSet_Ioo

/-- **Lemma E.4 on a cylinder of `(0, ∞) × ℝ^d`** (AKM.txt 30295-30320, in the form
`‖∇u‖_{L²(inner)} ≤ C R⁻¹ ‖u‖_{L²(outer)}` used in Step 2 of the proof of Proposition E.1):
for `ε > 0` and `σ' ∈ (0, 1)` there is `K(ε, σ', Λ)` such that every solution `v` in
`(0, ∞) × ℝ^d` satisfies, when `εR² < T`,
`∫_{B_{σ'R}(c) × (T - εσ'R², T)} |∇v|² ≤ K R⁻² ∫_{B_R(c) × (T - εR², T)} v²`.
Proof: Lemma E.4 with the cutoff `η` of (E.17), which is `1` on the inner cylinder
(`E5.energy_E17` with `σ = 1`), after the translation `(z, s) ↦ (c + z, T + s)`. -/
theorem lintegral_grad_le_E4 (Λ : ℝ) {ε σ' : ℝ} (hε : 0 < ε) (hσ' : 0 < σ') (hσ'1 : σ' < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : CoefficientField d Λ) (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution a v Dv → ∀ (c : Vec d) (T R : ℝ), 0 < R → ε * R ^ 2 < T →
        ∫⁻ z in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
            ENNReal.ofReal (euclideanSq (Dv z)) ≤
          ENNReal.ofReal (K / R ^ 2) *
            ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T, ENNReal.ofReal (v z ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := E5.exists_abs_deriv_smoothTransition_le
  set K₀ : ℝ := 4 / 3 * |Λ| * 1024 + 2 * B with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨4 * (K₀ * (max 1 (1 / ε) / (1 - σ') ^ 2)), by positivity,
    fun a v Dv hv c T R hR hT => ?_⟩
  have hτ : 0 < ε * R ^ 2 := by positivity
  obtain ⟨u, hu, hsol⟩ := exists_translated_cylinder a hv c hR hτ hT
  obtain ⟨-, -, -, -, hG⟩ := E5.energy_E17 (d := d) hR hε hσ' hσ'1 le_rfl (translate c a) hB0 hB
    u hsol
  set η := E5.cylEta (d := d) R ε σ' 1 with hη
  have hM : E5.cylM R ε σ' 1 = max 1 (1 / ε) / (R ^ 2 * (1 - σ') ^ 2) := rfl
  have hKeq : 4 * (K₀ * E5.cylM R ε σ' 1) = 4 * (K₀ * (max 1 (1 / ε) / (1 - σ') ^ 2)) / R ^ 2 := by
    rw [hM]; field_simp
  rw [hKeq] at hG
  set p : Vec d × ℝ := (c, T) with hp
  set Uo : Set (Vec d × ℝ) := ball (0 : Vec d) R ×ˢ Ioo (-(ε * R ^ 2)) 0 with hUo
  have hUom : MeasurableSet Uo := (measurableSet_ball 0 R).prod measurableSet_Ioo
  -- the values of `u` on the open cylinder
  have huv : ∀ w ∈ Uo, u.toFun w = v (w + p) ∧ u.grad w = Dv (w + p) := by
    intro w hw
    have h := hu w ⟨hw.1, hw.2.1.le, hw.2.2.le⟩
    have e : (c + w.1, w.2 + T) = w + p := by
      rw [hp]; ext <;> simp [add_comm]
    rw [e] at h
    exact h
  -- the left side, translated
  have hL : ∫⁻ z in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
      ENNReal.ofReal (euclideanSq (Dv z)) ≤
      ∫⁻ w in Uo, ENNReal.ofReal (euclideanSq (u.grad w) * η w ^ 2) := by
    rw [setLIntegral_add_right _ p (ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T),
      show T - ε * σ' * R ^ 2 = T - (ε * σ' * R ^ 2) by ring, preimage_add_cylinder]
    have hsub : ball (0 : Vec d) (σ' * R) ×ˢ Ioo (-(ε * σ' * R ^ 2)) 0 ⊆ Uo := by
      refine prod_mono (fun x (hx : euclideanNorm (x - 0) < σ' * R) =>
        (show euclideanNorm (x - 0) < R from lt_of_lt_of_le hx (by nlinarith)))
        fun s hs => ⟨?_, hs.2⟩
      have : ε * σ' * R ^ 2 ≤ ε * R ^ 2 := by nlinarith
      linarith [hs.1]
    calc ∫⁻ w in ball (0 : Vec d) (σ' * R) ×ˢ Ioo (-(ε * σ' * R ^ 2)) 0,
          ENNReal.ofReal (euclideanSq (Dv (w + p)))
        = ∫⁻ w in ball (0 : Vec d) (σ' * R) ×ˢ Ioo (-(ε * σ' * R ^ 2)) 0,
            ENNReal.ofReal (euclideanSq (u.grad w) * η w ^ 2) := by
          refine setLIntegral_congr_fun ((measurableSet_ball 0 _).prod measurableSet_Ioo)
            fun w hw => ?_
          have h1 : η w = 1 := by
            have := E5.cylEta_eq_one (d := d) hR hε hσ' hσ'1 (x := w.1) hw.1 (t := w.2) hw.2.1.le
            simpa [hη] using this
          rw [h1, one_pow, mul_one, (huv w (hsub hw)).2]
      _ ≤ _ := lintegral_mono_set hsub
  -- the right side, translated
  have hR' : ∫⁻ w in E5.cylSet (d := d) R ε 1, ENNReal.ofReal (u.toFun w ^ 2) =
      ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T, ENNReal.ofReal (v z ^ 2) := by
    rw [setLIntegral_add_right (fun z => ENNReal.ofReal (v z ^ 2)) p
      (ball c R ×ˢ Ioo (T - ε * R ^ 2) T), preimage_add_cylinder]
    have e : E5.cylSet (d := d) R ε 1 = Uo := by
      simp only [E5.cylSet, one_mul, mul_one, hUo]
    rw [e]
    exact setLIntegral_congr_fun hUom fun w hw => by rw [(huv w hw).1]
  -- integrability
  have hη01 : ∀ w, 0 ≤ η w ∧ η w ≤ 1 := fun w => by
    have h0 := PDE.canonicalBallCutoff_nonneg (0 : Vec d) (σ' * R) (1 * R) w.1
    have h1 := PDE.canonicalBallCutoff_le_one (0 : Vec d) (σ' * R) (1 * R) w.1
    have b0 := Real.smoothTransition.nonneg
      ((w.2 - -(ε * 1 * R ^ 2) - ε * (1 - σ') * R ^ 2 / 2) / (ε * (1 - σ') * R ^ 2 / 2))
    have b1 := Real.smoothTransition.le_one
      ((w.2 - -(ε * 1 * R ^ 2) - ε * (1 - σ') * R ^ 2 / 2) / (ε * (1 - σ') * R ^ 2 / 2))
    simp only [hη, E5.cylEta, E5.prodCutoff, E5.timeRamp]
    exact ⟨mul_nonneg h0 b0, by nlinarith⟩
  have hIgrad : Integrable (fun w => euclideanSq (u.grad w) * η w ^ 2) (volume.restrict Uo) := by
    have h := (E5.integrable_euclideanSq_grad u).mono_measure
      (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Ioc_self) le_rfl)
    refine h.mul_bdd ?_ (c := 1) (Eventually.of_forall fun w => ?_)
    · have hc : Continuous η := by
        rw [hη]
        exact (E5.cylEta_contDiff (d := d) hR hσ' hσ'1).continuous
      exact (hc.pow 2).aestronglyMeasurable
    · obtain ⟨e0, e1⟩ := hη01 w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
  have hIu : Integrable (fun w => u.toFun w ^ 2) (volume.restrict (E5.cylSet (d := d) R ε 1)) := by
    have e : E5.cylSet (d := d) R ε 1 ⊆ ball (0 : Vec d) R ×ˢ Ioc (-(ε * R ^ 2)) 0 := by
      intro w hw
      simp only [E5.cylSet, one_mul, mul_one] at hw
      exact ⟨hw.1, hw.2.1, hw.2.2.le⟩
    exact (u.memL2.integrable_sq).mono_measure (Measure.restrict_mono e le_rfl)
  have hnn1 : 0 ≤ᵐ[volume.restrict Uo] fun w => euclideanSq (u.grad w) * η w ^ 2 :=
    Eventually.of_forall fun w => mul_nonneg (zero_le_euclideanSq _) (sq_nonneg _)
  calc _ ≤ ∫⁻ w in Uo, ENNReal.ofReal (euclideanSq (u.grad w) * η w ^ 2) := hL
    _ = ENNReal.ofReal (∫ w in Uo, euclideanSq (u.grad w) * η w ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hIgrad hnn1).symm
    _ ≤ ENNReal.ofReal (4 * (K₀ * (max 1 (1 / ε) / (1 - σ') ^ 2)) / R ^ 2 *
          ∫ w in E5.cylSet (d := d) R ε 1, u.toFun w ^ 2) := ENNReal.ofReal_le_ofReal hG
    _ = ENNReal.ofReal (4 * (K₀ * (max 1 (1 / ε) / (1 - σ') ^ 2)) / R ^ 2) *
          ∫⁻ w in E5.cylSet (d := d) R ε 1, ENNReal.ofReal (u.toFun w ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hIu
          (Eventually.of_forall fun w => sq_nonneg _)]
    _ = _ := by rw [hR']

end PropositionE1

end QSH
