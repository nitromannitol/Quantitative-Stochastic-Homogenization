import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationLattice

/-!
# The representation (9.3) of the corrector: the probability bound (library, piece E8b of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). By the route sketched in batches/b23r-chk2.md (c) (lc-team-c), items 1–3:
with `v_T = P(T)φ_e` and a unit-scale Gaussian weight `e^{-c|y − x|²}` (the decay of the flux
`F` of `P̄(s', ·) − P̄(s, ·)`),

`P{∫ e^{-c|y − x|²} |∇v_T(y)| dy ≥ δ} → 0` as `T → ∞`, for every `δ > 0`.

* Markov: `P{Q_T ≥ δ} ≤ E[min(1, Q_T/δ)]`, `Q_T = ∫ e^{-c|y − x|²}|∇v_T|`.
* Stationarity (E6) and the invariance of `P` under lattice shifts: `E[min(1, Q_T/δ)]` is the
  same for `Q_T ∘ τ_ζ`, and `Q_T(τ_ζ a) = ∫ e^{-c|y − ζ − x|²}|∇v_T(a)(y)| dy`.
* Averaging over the lattice weights `p_k` of E8a (`∑ p_k = 1`, `∑ p_k min(1, t_k) ≤
  min(1, ∑ p_k t_k)`): `E[min(1, Q_T/δ)] ≤ E[min(1, C R_T/δ)]` with
  `R_T = T^{-d/2} ∫ e^{-(c'/T)|y − x|²}|∇v_T|`, which is the summable lattice bound of the weight
  (ra-c80a N3) in the form used here.
* `R_T → 0` almost surely (E5, sublinearity of `φ_e`), and bounded convergence, with the
  measurability of E7 (on the measurable potential `gradPotential`, uniformly in `T`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- `∑ cᵢ ∫ hᵢ ≤ ∫ ∑ cᵢ hᵢ` for lower Lebesgue integrals, without measurability. -/
theorem sum_mul_lintegral_le_cr {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ≥0∞) (h : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, c i * ∫⁻ a, h i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, c i * h i a ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    calc c i * ∫⁻ a, h i a ∂μ + ∑ j ∈ s, c j * ∫⁻ a, h j a ∂μ
        ≤ ∫⁻ a, c i * h i a ∂μ + ∫⁻ a, ∑ j ∈ s, c j * h j a ∂μ :=
          add_le_add (lintegral_const_mul_le _ _) ih
      _ ≤ _ := le_lintegral_add _ _

/-- For weights of total mass one, `∑ pᵢ min(1, tᵢ) ≤ min(1, ∑ pᵢ tᵢ)`. -/
theorem sum_mul_min_le_cr {ι : Type*} (s : Finset ι) (p t : ι → ℝ≥0∞)
    (hp : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * min 1 (t i) ≤ min 1 (∑ i ∈ s, p i * t i) := by
  refine le_min ?_ (Finset.sum_le_sum fun i _ => by gcongr; exact min_le_right _ _)
  calc ∑ i ∈ s, p i * min 1 (t i) ≤ ∑ i ∈ s, p i * 1 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact min_le_left _ _
    _ = 1 := by simp [hp]

/-- **The shifted weighted norm** (item 2): almost surely,
`∫ w(y) |∇v_T(τ_z a)(y)| dy = ∫ w(y − z) |∇v_T(a)(y)| dy`. -/
theorem ae_lintegral_translate_cr (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) (hd : 0 < d)
    {P : Measure (CoefficientField d Λ)} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e)
    (z : LatticeIndex d) {T : ℝ} (hT : 0 < T) (w : Vec d → ℝ) :
    ∀ᵐ a ∂P, ∫⁻ y, ENNReal.ofReal (w y * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G (translate (latticeShift z) a)))
        (φ.potential (translate (latticeShift z) a)) T y)) =
      ∫⁻ y, ENNReal.ofReal (w (y - latticeShift z) * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)) := by
  filter_upwards [ae_gradSemigroup_translate hE1 hΛ hd hdata φ z hT] with a ha
  have h1 : (fun y => ENNReal.ofReal (w y * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G (translate (latticeShift z) a)))
        (φ.potential (translate (latticeShift z) a)) T y))) =ᵐ[volume]
      fun y => ENNReal.ofReal (w y * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T (latticeShift z + y))) := by
    filter_upwards [ha] with y hy
    rw [hy]
  rw [lintegral_congr_ae h1]
  have h := lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun u => ENNReal.ofReal (w (u - latticeShift z) * euclideanNorm (gradSemigroup
      (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T u))) (latticeShift z)
  simp only [add_sub_cancel_left] at h
  exact h

/-- The real inequality behind item 2: the lattice average of the shifted unit-scale weights
is bounded by the weight at scale `√T` (E8a). -/
theorem sum_latticeP_mul_le_cr {c C c' T : ℝ}
    (hlat : ∀ w : Vec d, ∑ k ∈ latticeIdx T, latticeP T k *
          Real.exp (-c * euclideanSq (w - latticeShift (latticeBoxPoint T k))) ≤
        C * T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq w))
    (x y : Vec d) {n : ℝ} (hn : 0 ≤ n) :
    ∑ k ∈ latticeIdx T, latticeP T k *
        (Real.exp (-c * euclideanSq (y - latticeShift (latticeBoxPoint T k) - x)) * n) ≤
      C * (T ^ (-(d : ℝ) / 2) * (Real.exp (-(c' / T) * euclideanSq (y - x)) * n)) := by
  have hs : ∑ k ∈ latticeIdx T, latticeP T k *
        (Real.exp (-c * euclideanSq (y - latticeShift (latticeBoxPoint T k) - x)) * n) =
      (∑ k ∈ latticeIdx T, latticeP T k *
        Real.exp (-c * euclideanSq (y - x - latticeShift (latticeBoxPoint T k)))) * n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_right_comm]
    ring
  rw [hs]
  calc _ ≤ (C * T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq (y - x))) * n :=
        mul_le_mul_of_nonneg_right (hlat (y - x)) hn
    _ = _ := by ring

/-- **The lattice average of the shifted weighted norms** (item 2): almost surely,
`∑_k p_k ∫ e^{-c|y − x|²}|∇v_T(τ_{ζ_k} a)| ≤ C T^{-d/2} ∫ e^{-(c'/T)|y − x|²}|∇v_T(a)|`. -/
theorem ae_sum_lintegral_translate_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e) (x : Vec d)
    {c C c' T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hlat : ∀ w : Vec d, ∑ k ∈ latticeIdx T, latticeP T k *
          Real.exp (-c * euclideanSq (w - latticeShift (latticeBoxPoint T k))) ≤
        C * T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq w)) :
    ∀ᵐ a ∂P, ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
          (GreenGradientVersion.gradYVersion (G (translate (latticeShift (latticeBoxPoint T k)) a)))
          (φ.potential (translate (latticeShift (latticeBoxPoint T k)) a)) T y)) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (T ^ (-(d : ℝ) / 2) *
        (Real.exp (-(c' / T) * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
          (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))) := by
  have hT0 : 0 < T := by linarith
  have hall := (eventually_all_finset (latticeIdx (d := d) T)).2 fun k _ =>
    ae_lintegral_translate_cr hE1 hΛ hd hdata φ (latticeBoxPoint T k) hT0
      (fun y => Real.exp (-c * euclideanSq (y - x)))
  filter_upwards [hall] with a ha
  have hs : ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
          (GreenGradientVersion.gradYVersion (G (translate (latticeShift (latticeBoxPoint T k)) a)))
          (φ.potential (translate (latticeShift (latticeBoxPoint T k)) a)) T y)) =
      ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
        ∫⁻ y, ENNReal.ofReal
          (Real.exp (-c * euclideanSq (y - latticeShift (latticeBoxPoint T k) - x))
          * euclideanNorm (gradSemigroup
            (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)) :=
    Finset.sum_congr rfl fun k hk => by rw [ha k hk]
  rw [hs]
  refine (sum_mul_lintegral_le_cr _ _ _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hn := zero_le_euclideanNorm (gradSemigroup
    (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)
  rw [← ENNReal.ofReal_mul hC, Finset.sum_congr rfl fun k _ =>
      (ENNReal.ofReal_mul (latticeP_nonneg hT k)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (latticeP_nonneg hT k) (mul_nonneg (Real.exp_pos _).le hn)]
  exact ENNReal.ofReal_le_ofReal (sum_latticeP_mul_le_cr hlat x y hn)

/-- **The probability bound** (b23r-chk2 (c), items 1–3): for every `x`, `c > 0` and `δ > 0`,
`P{∫ e^{-c|y − x|²} |∇v_T(y)| dy ≥ δ} → 0` as `T → ∞`, with `v_T = P(T)φ_e` and `∇_yP` in its
measurable version `gradYVersion`. -/
theorem tendsto_measure_lintegral_gradSemigroup (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e) (x : Vec d)
    {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => P {a | ENNReal.ofReal δ ≤ ∫⁻ y, ENNReal.ofReal
      (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))}) atTop (𝓝 0) := by
  have := hdata.law.1
  obtain ⟨C, c', hC, hc', hlat⟩ := exists_latticeAverage_gauss_le (d := d) hc
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  let W : ℝ → Vec d → ℝ≥0∞ := fun T y =>
    ENNReal.ofReal (T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq (y - x)))
  let R' : ℝ → CoefficientField d Λ → ℝ≥0∞ := fun T a => ∫⁻ y, W T y * ENNReal.ofReal
    (euclideanNorm (gradSemigroup (GreenGradientVersion.gradYVersion (G a))
      (gradPotential (φ.grad a)) T y))
  let g : ℝ → CoefficientField d Λ → ℝ≥0∞ := fun T a =>
    min 1 (ENNReal.ofReal C * R' T a * (ENNReal.ofReal δ)⁻¹)
  have hWm : ∀ T, Measurable (W T) := fun T =>
    (continuous_const.mul (continuous_gauss_sub (c' / T) x)).measurable.ennreal_ofReal
  have hgm : ∀ T, Measurable (g T) := fun T => measurable_const.min
    (((measurable_lintegral_gradSemigroup_gradPotential hdata φ T (hWm T)).const_mul _).mul_const _)
  have hRR : ∀ᵐ a ∂P, ∀ T : ℝ, 0 < T → R' T a = ∫⁻ y, ENNReal.ofReal (T ^ (-(d : ℝ) / 2) *
      (Real.exp (-(c' / T) * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))) := by
    filter_upwards [ae_forall_gradSemigroup_eq_gradPotential hE1 hΛ hd hdata φ] with a ha T hT
    refine lintegral_congr_ae ?_
    filter_upwards [ha T hT] with y hy
    rw [hy, ← mul_assoc, ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.exp_pos _).le)]
  -- bounded convergence
  have hB : Tendsto (fun T => ∫⁻ a, g T a ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop) (F := g)
      (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall hgm)
      (Eventually.of_forall fun T => Eventually.of_forall fun a => min_le_left _ _)
      (by simp) ?_
    · simpa only [lintegral_zero] using h
    filter_upwards [hRR, corrector_ae_expWeight hΛ φ, φ.locally_square_integrable,
      φ.sublinear] with a hRa hφ hloc hsub
    obtain ⟨hD, hDm, hDY⟩ := gradYVersion_data (hdata.family.green a) (hdata.family.sliceGradY a)
    have hR : Tendsto (fun T => R' T a) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases eq_or_ne ε ⊤ with rfl | hεt
      · exact Eventually.of_forall fun _ => le_top
      obtain ⟨S, hS, hb⟩ := exists_lintegral_gaussScale_gradSemigroup_le hE1 hΛ hc' hD hDm hDY
        hφ.1 (fun R hR => (hloc R hR).1) hsub x (ENNReal.toReal_pos hε.ne' hεt)
      filter_upwards [eventually_ge_atTop S] with T hT
      rw [hRa T (hS.trans_le hT)]
      exact (hb T hT).trans (ENNReal.ofReal_toReal hεt).le
    have hK := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hR
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))) (Or.inr (ENNReal.inv_ne_top.2 hδ0))
    simp only [mul_zero, zero_mul] at hK
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun T => bot_le)
      (fun T => min_le_right _ _)
  -- Markov, stationarity and the lattice average
  have hA : ∀ T : ℝ, 1 ≤ T → P {a | ENNReal.ofReal δ ≤ ∫⁻ y, ENNReal.ofReal
      (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))} ≤ ∫⁻ a, g T a ∂P := by
    intro T hT
    have hT0 : 0 < T := by linarith
    let Q : CoefficientField d Λ → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal
      (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (gradSemigroup
        (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))
    have hQm : AEMeasurable Q P := by
      refine (aemeasurable_lintegral_gradSemigroup hE1 hΛ hd hdata φ hT0
        (continuous_gauss_sub c x).measurable.ennreal_ofReal).congr
        (Eventually.of_forall fun a => lintegral_congr fun y => ?_)
      exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    let f : CoefficientField d Λ → ℝ≥0∞ := fun a => min 1 (Q a * (ENNReal.ofReal δ)⁻¹)
    have hfm : AEMeasurable f P := aemeasurable_const.min (hQm.mul_const _)
    have h1 : P {a | ENNReal.ofReal δ ≤ Q a} ≤ ∫⁻ a, f a ∂P := by
      refine (measure_mono fun a ha => ?_).trans
        (by simpa only [one_mul] using mul_meas_ge_le_lintegral₀ hfm 1)
      show 1 ≤ f a
      refine le_min le_rfl ?_
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl ENNReal.ofReal_ne_top),
        one_mul]
      exact ha
    have hsum : ∑ k ∈ latticeIdx (d := d) T, ENNReal.ofReal (latticeP T k) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => latticeP_nonneg hT k, sum_latticeP hT,
        ENNReal.ofReal_one]
    have hshift : ∀ k, ∫⁻ a, f (translate (latticeShift (latticeBoxPoint T k)) a) ∂P =
        ∫⁻ a, f a ∂P := fun k => by
      have hmap := hdata.law.2.1 (latticeBoxPoint T k)
      rw [← lintegral_map' (by rw [hmap]; exact hfm)
        (measurable_translateCoefficient _).aemeasurable, hmap]
    calc P {a | ENNReal.ofReal δ ≤ Q a} ≤ ∫⁻ a, f a ∂P := h1
      _ = ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
          ∫⁻ a, f (translate (latticeShift (latticeBoxPoint T k)) a) ∂P := by
        simp only [hshift]
        rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∫⁻ a, ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
          f (translate (latticeShift (latticeBoxPoint T k)) a) ∂P := sum_mul_lintegral_le_cr _ _ _
      _ ≤ ∫⁻ a, g T a ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_sum_lintegral_translate_le hE1 hΛ hd hdata φ x hC hT (hlat T hT),
          hRR] with a ha hRa
        refine (sum_mul_min_le_cr _ _
          (fun k => Q (translate (latticeShift (latticeBoxPoint T k)) a) * (ENNReal.ofReal δ)⁻¹)
          hsum).trans (min_le_min_left _ ?_)
        calc ∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
              (Q (translate (latticeShift (latticeBoxPoint T k)) a) * (ENNReal.ofReal δ)⁻¹)
            = (∑ k ∈ latticeIdx T, ENNReal.ofReal (latticeP T k) *
              Q (translate (latticeShift (latticeBoxPoint T k)) a)) * (ENNReal.ofReal δ)⁻¹ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
          _ ≤ ENNReal.ofReal C * R' T a * (ENNReal.ofReal δ)⁻¹ := by
              rw [hRa T hT0]
              gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact hA T hT

end CorrectorRepresentation

end QSH
