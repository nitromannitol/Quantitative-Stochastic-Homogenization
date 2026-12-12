import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleGlue

/-!
# Proposition E.1, (E.9): the weak gradient `∇_y∇ₓP` on a cylinder and everywhere

`exists_poleLimit`: on `(B_ρ(x₀) × B_{σ'R}(c)) × (T - εσ'R², T)` the weak limit `G` of the pole
difference quotients `∇_z wᵢʰ` (Lemma E.4 integrated over the pole, then `h → 0`) satisfies the
bound of Lemma E.4 and is, for almost every `(x, s)`, the weak `z`-gradient of `∂_{x_i}P(s, x, ·)`.

`ae_hasWeakGradient_gradYX`: the `D2` clause of Proposition E.1 for `∇_y∇ₓP = gradYX u`
(cylinders covering `ℝ^d × (0, ∞)`, then `hasWeakGradient_univ_repGrad`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ}

/-! ### `(ℝ^d × ℝ^d) × ℝ` and `(ℝ^d × ℝ) × ℝ^d` -/

/-- The exchange `((x, s), z) ↦ ((x, z), s)`. -/
def tauE : (Vec d × ℝ) × Vec d ≃ᵐ (Vec d × Vec d) × ℝ :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d)) MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem tauE_apply (w : (Vec d × ℝ) × Vec d) : tauE w = ((w.1.1, w.2), w.1.2) := rfl

/-- `((x, s), z) ↦ ((x, z), s)` preserves the Lebesgue measure. -/
theorem measurePreserving_tauE : MeasurePreserving (tauE (d := d)) volume volume := by
  have h1 := measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure ℝ)
    (volume : Measure (Vec d))
  have h2 := (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d))))
  have h3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc (volume : Measure (Vec d))
    (volume : Measure (Vec d)) (volume : Measure ℝ))
  rw [Measure.volume_eq_prod (Vec d × ℝ) (Vec d), Measure.volume_eq_prod (Vec d) ℝ, volume_xzs]
  exact h3.comp (h2.comp h1)

/-- `∫ F((x, z), s)` in the two orders. -/
theorem integral_tauE (F : (Vec d × Vec d) × ℝ → ℝ) :
    ∫ w : (Vec d × ℝ) × Vec d, F ((w.1.1, w.2), w.1.2) = ∫ p, F p :=
  measurePreserving_tauE.integral_comp' F

/-- **Tonelli, the slices `(x, s)` outside**: `∫_{(A × B) × J} f = ∫_{A × J} ∫_B f`. -/
theorem lintegral_xzs_eq_slices {f : (Vec d × Vec d) × ℝ → ℝ≥0∞} (hf : Measurable f)
    (A B : Set (Vec d)) (J : Set ℝ) :
    ∫⁻ p in (A ×ˢ B) ×ˢ J, f p = ∫⁻ q in A ×ˢ J, ∫⁻ z in B, f ((q.1, z), q.2) := by
  rw [lintegral_xzs_eq_point hf]
  exact lintegral_lintegral_swap (hf.comp (by fun_prop :
    Measurable (fun r : Vec d × (Vec d × ℝ) => ((r.2.1, r.1), r.2.2)))).aemeasurable

/-- Integrability on `(A × B) × J` gives integrability on `(A × J) × B`. -/
theorem integrableOn_slices {f : (Vec d × Vec d) × ℝ → ℝ} (hf : Measurable f)
    {A B : Set (Vec d)} {J : Set ℝ} (hI : IntegrableOn f ((A ×ˢ B) ×ˢ J)) :
    IntegrableOn (fun w : (Vec d × ℝ) × Vec d => f ((w.1.1, w.2), w.1.2)) ((A ×ˢ J) ×ˢ B) := by
  have hm : Measurable (fun w : (Vec d × ℝ) × Vec d => f ((w.1.1, w.2), w.1.2)) :=
    hf.comp (by fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.enorm.aemeasurable,
    ← lintegral_xzs_eq_slices hf.enorm]
  exact hI.2

/-- A measurable function with finite `∫_S g²` (`μ S < ∞`) is integrable on `S`. -/
theorem integrableOn_of_lintegral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : AEStronglyMeasurable g μ) {S : Set X} (hSμ : μ S ≠ ⊤)
    (h2 : ∫⁻ x in S, ENNReal.ofReal (g x ^ 2) ∂μ ≠ ⊤) : IntegrableOn g S μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSμ
  have hL : MemLp g 2 (μ.restrict S) := by
    rw [lintegral_ofReal_sq_eq hg.restrict] at h2
    exact lt_top_iff_ne_top.2 fun h => h2 (by rw [h]; rfl)
  exact hL.integrable one_le_two

/-- Parameters of Lemma E.4 for a cylinder `B_ρ × (t₀, T)`, `0 < t₀ < T`: `σ'R = ρ`,
`T - εσ'R² = t₀`, `εR² < T`. -/
theorem exists_E4_params {ρ t₀ T : ℝ} (hρ : 0 < ρ) (ht₀ : 0 < t₀) (ht₀T : t₀ < T) :
    ∃ ε σ' R : ℝ, 0 < ε ∧ 0 < σ' ∧ σ' < 1 ∧ 0 < R ∧ σ' * R = ρ ∧
      T - ε * σ' * R ^ 2 = t₀ ∧ ε * R ^ 2 < T := by
  have hT : 0 < T := ht₀.trans ht₀T
  set σ' : ℝ := 1 - t₀ / (2 * T) with hσ'
  have hq : t₀ / (2 * T) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hq0 : 0 < t₀ / (2 * T) := by positivity
  have hσ'0 : 0 < σ' := by linarith
  set R : ℝ := ρ / σ' with hR
  have hR0 : 0 < R := div_pos hρ hσ'0
  set ε : ℝ := (T - t₀) / (σ' * R ^ 2) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεR : ε * R ^ 2 = (T - t₀) / σ' := by
    rw [hε]; field_simp
  refine ⟨ε, σ', R, hε0, hσ'0, by linarith, hR0, by rw [hR]; field_simp, ?_, ?_⟩
  · rw [show ε * σ' * R ^ 2 = σ' * (ε * R ^ 2) by ring, hεR]; field_simp; ring
  · rw [hεR, div_lt_iff₀ hσ'0, hσ']
    have : T * (t₀ / (2 * T)) = t₀ / 2 := by field_simp
    nlinarith

variable {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- **The limit of the pole difference quotients on a cylinder** (AKM.txt 30801-30803; Filled
gap: the print differentiates the equation in the pole without argument; here Lemma E.4 is applied
to the difference quotients `wᵢʰ`, which solve exactly, and the inequality, obtained integrated
over the pole, the form used for (E.9), passes to the limit `h → 0` by weak compactness and lower
semicontinuity). Given the inequality of Lemma E.4 for the quotients (`hK`, from
`lintegral_poleQuotGrad_le`), there is `G` with the same bound on
`(B_ρ(x₀) × B_{σ'R}(c)) × (T - εσ'R², T)` which is, for almost every `(x, s)`, the weak
`z`-gradient of `∂_{x_i}P(s, x, ·)` in every `B_{ρ'}(c)`, `ρ' < σ'R`. -/
theorem exists_poleLimit (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    {x₀ c : Vec d} {ρ δ ε σ' R T K : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 < R) (hε : 0 < ε)
    (hσ' : 0 < σ') (hσ'1 : σ' < 1) (hT : ε * R ^ 2 < T)
    (hK : ∀ h : ℝ, |h| ≤ δ →
      ∫⁻ x in ball x₀ ρ, ∫⁻ z in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
          ENNReal.ofReal (euclideanSq (poleQuotGrad u i h x z)) ≤
        ENNReal.ofReal (K / R ^ 2) *
          ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T,
            ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u z.2 x z.1 i ^ 2)) :
    ∃ G : (Vec d × Vec d) × ℝ → Vec d, Measurable G ∧
      ∫⁻ p in (ball x₀ ρ ×ˢ ball c (σ' * R)) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
          ENNReal.ofReal (euclideanSq (G p)) ≤
        ENNReal.ofReal (K / R ^ 2) *
          ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T,
            ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u z.2 x z.1 i ^ 2) ∧
      ∀ ρ' < σ' * R, ∀ᵐ q : Vec d × ℝ, q ∈ ball x₀ ρ ×ˢ Ioo (T - ε * σ' * R ^ 2) T →
        HasWeakGradient (ball c ρ') (fun z => gradX u q.2 q.1 z i)
          (fun z => G ((q.1, z), q.2)) := by
  set t₀ := T - ε * σ' * R ^ 2 with ht₀def
  set ρz := σ' * R with hρz
  have hεσ : ε * σ' * R ^ 2 < ε * R ^ 2 := by
    have : 0 < ε * R ^ 2 := by positivity
    nlinarith
  have ht₀ : 0 < t₀ := by rw [ht₀def]; linarith
  have ht₀T : t₀ < T := by
    have : 0 < ε * σ' * R ^ 2 := by positivity
    rw [ht₀def]; linarith
  have ht₁ : 0 < T - ε * R ^ 2 := by linarith
  have ht₁T : T - ε * R ^ 2 < T := by
    have : 0 < ε * R ^ 2 := by positivity
    linarith
  set M : ℝ≥0∞ := ENNReal.ofReal (K / R ^ 2) *
    ∫⁻ z in ball c R ×ˢ Ioo (T - ε * R ^ 2) T,
      ∫⁻ x in ball x₀ (ρ + δ), ENNReal.ofReal (gradX u z.2 x z.1 i ^ 2) with hMdef
  have hgXm : Measurable (fun p : (Vec d × Vec d) × ℝ => gradX u p.2 p.1.1 p.1.2) :=
    measurable_gradX_xzs hE
  -- finiteness of the right side
  have hfin : ∀ (A B : Set (Vec d)) (J : Set ℝ) (ρ₁ ρ₂ t₁ t₂ : ℝ), A = ball x₀ ρ₁ → B = ball c ρ₂ →
      J = Ioo t₁ t₂ → 0 < ρ₁ → 0 < t₁ → t₁ < t₂ →
      ∫⁻ p in (A ×ˢ B) ×ˢ J, ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2) ≠ ⊤ := by
    intro A B J ρ₁ ρ₂ t₁ t₂ hA hB hJ hρ₁ ht₁ ht₁₂
    refine ne_top_of_le_ne_top (lt_top_iff_ne_top.1 ?_) (lintegral_mono fun p =>
      ENNReal.ofReal_le_ofReal (sq_le_euclideanSq (gradX u p.2 p.1.1 p.1.2) i))
    rw [lintegral_xzs_eq_point
      (f := fun p : (Vec d × Vec d) × ℝ => ENNReal.ofReal (euclideanSq (gradX u p.2 p.1.1 p.1.2)))
      (ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hgXm)), hA, hB, hJ]
    exact lintegral_gradX_lt_top hE x₀ c ρ₂ hρ₁ ht₁ ht₁₂
  have hM : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have e := lintegral_xzs_eq_pole_inner
      (f := fun p : (Vec d × Vec d) × ℝ => ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2))
      (ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hgXm).pow_const 2))
      (ball x₀ (ρ + δ)) (ball c R) (Ioo (T - ε * R ^ 2) T)
    rw [← e]
    exact hfin _ _ _ (ρ + δ) R _ _ rfl rfl rfl (by linarith) ht₁ ht₁T
  have hB : ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
      ∫⁻ p in (ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T,
        ENNReal.ofReal (euclideanSq (poleQuotGrad u i h p.1.1 (p.1.2, p.2))) ≤ M := by
    intro h _ hh
    rw [lintegral_xzs_eq_pole (f := fun p : (Vec d × Vec d) × ℝ =>
      ENNReal.ofReal (euclideanSq (poleQuotGrad u i h p.1.1 (p.1.2, p.2))))
      (ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp
        (measurable_poleQuotGrad_xzs hE i h)))]
    exact hK h hh
  obtain ⟨G, hGm, hGb, hid⟩ := exists_weakLimit_poleQuotGrad hE i hρ hδ ht₀ ht₀T hM hB
  refine ⟨G, hGm, hGb, fun ρ' hρ' => ?_⟩
  -- the slices
  set S := (ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T with hS
  have hSf : volume S ≠ ⊤ := volume_xzs_ne_top x₀ c ρ ρz t₀ T
  have hf : IntegrableOn (fun p : (Vec d × Vec d) × ℝ => gradX u p.2 p.1.1 p.1.2 i) S :=
    integrableOn_of_lintegral_sq ((measurable_pi_apply i).comp hgXm).aestronglyMeasurable hSf
      (hfin _ _ _ ρ ρz t₀ T rfl rfl rfl hρ ht₀ ht₀T)
  have hG : ∀ j, IntegrableOn (fun p => G p j) S := fun j =>
    integrableOn_of_lintegral_sq ((measurable_pi_apply j).comp hGm).aestronglyMeasurable hSf
      (ne_top_of_le_ne_top (ne_top_of_le_ne_top hM hGb) (lintegral_mono fun p =>
        ENNReal.ofReal_le_ofReal (sq_le_euclideanSq (G p) j)))
  have hU : IsOpen (ball x₀ ρ ×ˢ Ioo t₀ T) := (isOpen_ball x₀ ρ).prod isOpen_Ioo
  refine ae_hasWeakGradient_of_forall_test (f := fun w : (Vec d × ℝ) × Vec d =>
      gradX u w.1.2 w.1.1 w.2 i) (G := fun w => G ((w.1.1, w.2), w.1.2)) hU hρ'
    (integrableOn_slices ((measurable_pi_apply i).comp hgXm) hf)
    (fun j => integrableOn_slices ((measurable_pi_apply j).comp hGm) (hG j))
    (fun φ hφ hφc hφU ψ hψ hψc hψU j => ?_)
  have h1 := integral_tauE (fun p : (Vec d × Vec d) × ℝ =>
    gradX u p.2 p.1.1 p.1.2 i * (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)))
  have h2 := integral_tauE (fun p : (Vec d × Vec d) × ℝ =>
    G p j * (φ p.1.2 * ψ (p.1.1, p.2)))
  have h3 := hid φ hφ hφc hφU ψ hψ hψc hψU j
  simp only at h1 h2
  rw [h1, h2, h3, neg_neg]

/-- **The `D2` clause of Proposition E.1** for `∇_y∇ₓP = gradYX u` (AKM.txt 30801-30803; Filled
gap, see `exists_poleLimit`): for almost every `(x, s)`, `s > 0`, `∇_y∇ₓP(s, x, ·)ᵢ` is the weak
gradient of `∂_{x_i}P(s, x, ·)` on `ℝ^d`. -/
theorem ae_hasWeakGradient_gradYX (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    ∀ᵐ z : Vec d × ℝ, 0 < z.2 → ∀ i : Fin d,
      HasWeakGradient univ (fun y => gradX u z.2 z.1 y i) (fun y => gradYX u z.2 z.1 y i) := by
  have hreg : ∀ (i : Fin d) (N n m : ℕ), ∀ᵐ q : Vec d × ℝ,
      q ∈ ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ Ioo (((m : ℝ) + 2)⁻¹) ((m : ℝ) + 2) →
        ∃ H : Vec d → Vec d,
          HasWeakGradient (ball (0 : Vec d) N) (fun y => gradX u q.2 q.1 y i) H := by
    intro i N n m
    have ht₀ : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
    have ht₀T : ((m : ℝ) + 2)⁻¹ < (m : ℝ) + 2 := by
      have h1 : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    obtain ⟨ε, σ', R, hε, hσ', hσ'1, hR, hσR, ht₀e, hT⟩ :=
      exists_E4_params (ρ := (N : ℝ) + 1) (by positivity) ht₀ ht₀T
    obtain ⟨K, -, hK⟩ := lintegral_poleQuotGrad_le (d := d) Λ hε hσ' hσ'1
    obtain ⟨G, -, -, hGs⟩ := exists_poleLimit hE i (x₀ := 0) (c := 0) (ρ := (n : ℝ) + 1)
      (δ := 1) (K := K) (by positivity) one_pos hR hε hσ' hσ'1 hT
      (fun h hh => hK a u Du hE i 0 0 ((n : ℝ) + 1) 1 _ R h hR hT hh)
    have h := hGs N (by rw [hσR]; linarith)
    rw [ht₀e] at h
    filter_upwards [h] with q hq hqU
    exact ⟨_, hq hqU⟩
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun N => ae_all_iff.2 fun n =>
    ae_all_iff.2 fun m => hreg i N n m] with q hq hq0 i
  refine hasWeakGradient_univ_repGrad fun N => ?_
  obtain ⟨n, hn⟩ := exists_nat_mem_ball q.1
  obtain ⟨m1, hm1⟩ := exists_nat_gt q.2
  obtain ⟨m2, hm2⟩ := exists_nat_gt q.2⁻¹
  have hm : (((m1 + m2 : ℕ) : ℝ) + 2)⁻¹ < q.2 ∧ q.2 < ((m1 + m2 : ℕ) : ℝ) + 2 := by
    have e1 : (0 : ℝ) ≤ m1 := Nat.cast_nonneg m1
    have e2 : (0 : ℝ) ≤ m2 := Nat.cast_nonneg m2
    push_cast
    refine ⟨inv_lt_of_inv_lt₀ hq0 (by linarith), by linarith⟩
  exact hq i N n (m1 + m2) ⟨ball_mono' 0 (by linarith) hn, hm⟩

end PropositionE1

end QSH
