import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorExpectation
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorOscillationReduction
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorStep7
import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarRandomInputs

/-!
# Proposition 6.2 in two dimensions, equation (6.16)

p. 250 uses the proof of Proposition 4.27 for the off-diagonal flux
potential. The random commutator comes from (6.5)–(6.6), and its heat expectation
comes from (3.107). After the centred dyadic bound, stationarity and (6.9)
extend it to all centres and admissible radii.
-/

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- Step 7(b) for the flux corrector. The expectation of the sum of the Green
terms is bounded by the expectation of the heat potential pairing, the first
term at radius `2r`, and the tail in the adapted partition. -/
theorem p616_step7_expectation_Y {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (H.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
      ∀ (r R : ℝ) (n : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ (n + 1) → r * 2 ^ (n + 1) ≤ 2 * R →
        |∑ k ∈ Finset.range n, ∫ w, (∫ x, p427Cutoff (p427FrameRoot U lam)
            (fun v => p427PartProfile (v / (r * 2 ^ (2 + k)) ^ 2)) x *
          dot (H.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
            (S.grad w 0 1 x)) ∂P| ≤ C := by
  obtain ⟨hη, h0, h1, -, -, -, -⟩ := p427PartProfile_props
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨θ4, hθ4, h4⟩ := p616_step4_random hΛ le_rfl one_lt_two (4 * Λ)
  obtain ⟨θ2, hθ2, h2⟩ := p616_step2_term Λ hΛ 1 one_pos one_lt_two p427PartProfile (1 / 16) 1 ha hη h0 h1 (4 * Λ)
  obtain ⟨Cb, hCb, hb⟩ := p616_expectation_heatGrad_bound hΛ
  refine ⟨Cb + 2 * θ2 + 2 * θ4, by linarith, ?_⟩
  intro P hP H e he φ S U lam hU hlam hA r R n hr hrR hR1 hR2
  have := hP.1
  obtain ⟨hQu, hQd, hQK, hQiK, -⟩ := p427_frameRoot_bounds hΛ.le hU hlam
  set Yf : ℕ → CoefficientField 2 Λ → ℝ := fun j w => ∫ x, p427Cutoff (p427FrameRoot U lam)
      (fun v => p427PartProfile (v / (r * 2 ^ j) ^ 2)) x *
    dot (H.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
      (S.grad w 0 1 x)
  set Zf : CoefficientField 2 Λ → ℝ := fun w => ∫ x, dot (H.homogenized *ᵥ
      gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
        (S.grad w 0 1 x)
  -- the terms `Y_j` are integrable and `E|Y_j| ≤ 2θ₂`
  have hY : ∀ j : ℕ, Integrable (Yf j) P ∧ ∫ w, |Yf j w| ∂P ≤ 2 * θ2 := fun j => by
    have hρ : (1 : ℝ) ≤ r * 2 ^ j := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ one_le_two)
    obtain ⟨hi, hle⟩ := p427_aeOsBound_integrable_and_integral_le
      (h2 P hP H e he φ S _ hQu hQd hQK hQiK _ hρ) le_rfl
      (Filter.Eventually.of_forall fun w => abs_nonneg _)
    have hm : Measurable (Yf j) := p427_measurable_integral_dot_of_field (S.measurable_grad 0 1)
      (c := p427Cutoff _ _) (p427_measurable_cutoff _ (hη.comp (contDiff_id.div_const _)))
      (p427_measurable_mulVec_gradient _ _)
    exact ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hi), hle⟩
  obtain ⟨hZi, hEZ⟩ := hb P hP H e he φ S U hU lam hlam hA r R hr hrR
  -- the remainder of (4.159^ā)
  set D : CoefficientField 2 Λ → ℝ := fun w =>
    Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w
  have hD4 : AEOsBound P (fun w => |D w|) 1 θ4 :=
    h4 P hP H e he φ S U lam hU hlam hA _ rfl hQu hQd hQK hQiK r R (n + 1) hr hrR hR1 hR2
  obtain ⟨-, hDle⟩ := p427_aeOsBound_integrable_and_integral_le hD4 le_rfl
    (Filter.Eventually.of_forall fun w => abs_nonneg _)
  have hDi : Integrable D P := hZi.sub (integrable_finsetSum _ fun k _ => (hY (k + 1)).1)
  have hsum : ∀ w, ∑ k ∈ Finset.range n, Yf (2 + k) w = Zf w - Yf 1 w - D w := fun w => by
    have h := Finset.sum_range_succ' (fun k => Yf (k + 1) w) n
    have h' : ∑ k ∈ Finset.range n, Yf (k + 1 + 1) w = ∑ k ∈ Finset.range n, Yf (2 + k) w :=
      Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
    have hDw : D w = Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w := rfl
    simp only [zero_add] at h
    linarith
  show |∑ k ∈ Finset.range n, ∫ w, Yf (2 + k) w ∂P| ≤ Cb + 2 * θ2 + 2 * θ4
  rw [← integral_finsetSum _ fun k _ => (hY (2 + k)).1,
    integral_congr_ae (Filter.Eventually.of_forall hsum),
    integral_sub (f := fun w => Zf w - Yf 1 w) (hZi.sub (hY 1).1) hDi,
    integral_sub hZi (hY 1).1]
  have hY1 : |∫ w, Yf 1 w ∂P| ≤ 2 * θ2 := abs_integral_le_integral_abs.trans (hY 1).2
  have hD1 : |∫ w, D w ∂P| ≤ 2 * θ4 := abs_integral_le_integral_abs.trans hDle
  rw [abs_le] at hEZ hY1 hD1 ⊢
  constructor <;> linarith [hEZ.1, hEZ.2, hY1.1, hY1.2, hD1.1, hD1.2]

/-- The centred dyadic estimate of Proposition 4.27 for the entry `S_{e,12}`.
The partition, its first term and its remainder use the adapted frame of the
homogenized matrix. Starting the separated sum at index 2 permits the use of
the commutator estimate at time at least one throughout. -/
theorem fluxCorrectorEntryDyadic_holds (Λ : ℝ) (hΛ : 1 < Λ) :
    fluxCorrectorEntryDyadic_statement Λ := by
  intro s hs0 hs2
  -- the exponent `s' ∈ (1, 2)` and the partition (`a = 1/16`, `b = 1`, `m = 3`)
  set s' : ℝ := max s (3 / 2)
  have hs'1 : 1 < s' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs'2 : s' < 2 := max_lt hs2 (by norm_num)
  have hss' : s ≤ s' := le_max_left _ _
  obtain ⟨hη, h0, h1, -, -, ham, hbm⟩ := p427PartProfile_props
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  -- the constants, chosen before the law
  obtain ⟨C0, hC0, hW⟩ := p616_flux_step0 Λ s' hΛ (by linarith) hs'2
  obtain ⟨θ4, hθ4, h4⟩ := p616_step4_random hΛ hs'1.le hs'2 (4 * Λ)
  obtain ⟨θ2, hθ2, h2⟩ := p616_step2_term Λ hΛ s' (by linarith) hs'2 p427PartProfile (1 / 16) 1
      ha hη h0 h1 (4 * Λ)
  obtain ⟨δ, Ck, hδ, -, hCk, Jδ, hJ, hsk⟩ :=
    p616_step6_fluxSk_term Λ hΛ s' hs'1.le hs'2 p427PartProfile (1 / 16) 1 ha hη h0 h1 (4 * Λ) 3
  obtain ⟨C7, hC7, h7⟩ := p616_step7_sum_of_sk Λ s' hs'1 hs'2 p427PartProfile (1 / 16) 1 hη h0 h1 (4 * Λ) 3
    ham hbm δ Ck hδ hCk Jδ hJ hsk
  obtain ⟨CSY, hCSY, hSY⟩ := p616_step7_abs_sub_sum_of_sk Λ s' hs'1.le p427PartProfile (1 / 16) 1 hη h0 h1 (4 * Λ) 3 ham hbm
    δ Ck hδ hCk Jδ hJ hsk
  obtain ⟨CE, hCE, hE⟩ := p616_step7_expectation_sum_sub_of_sk Λ hΛ s' hs'1.le hs'2 p427PartProfile (1 / 16) 1
    ha hη h0 h1 (4 * Λ) 3 ham hbm δ Ck hδ hCk Jδ hJ hsk
  obtain ⟨CY, hCY, hEY⟩ := p616_step7_expectation_Y hΛ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set θc : ℝ := (CE + CY) / Real.log 2 ^ s'⁻¹
  have hθc0 : 0 < θc := div_pos (by linarith) (Real.rpow_pos_of_pos hl2 _)
  set Csum : ℝ := C7 * (θ2 + 1)
  have hCsum : 0 < Csum := mul_pos hC7 (by linarith)
  set Θ : ℝ := 2 * C0 + θ4 + θ2 + CSY + 2 * Csum + θc with hΘ
  have hexp : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hΘ0 : 0 < Θ := by rw [hΘ]; linarith
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * Θ / Real.sqrt (Real.log 2),
    div_pos (mul_pos (Real.rpow_pos_of_pos hexp _) hΘ0)
      (Real.sqrt_pos.mpr hl2), ?_⟩
  intro P hP e he φ S r R hr hrR
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hRr : r ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨H⟩ := homogenizationDataExists 2 le_rfl Λ hΛ P hP
  -- the frame of `ā` and `k* = n + 1`
  obtain ⟨U, lam, hU, hA, hlam⟩ :=
    exists_eigenframe H.symmetric (H.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ))
  obtain ⟨hQu, hQd, hQK, hQiK, hQi⟩ := p427_frameRoot_bounds hΛ.le hU hlam
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := R / r) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hr0]; linarith) one_lt_two
  have hn1' : (2 : ℝ) ^ n * r ≤ R := (le_div_iff₀ hr0).mp hn1
  have hn2' : R < 2 ^ (n + 1) * r := (div_lt_iff₀ hr0).mp hn2
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, zero_add, pow_one] at hn2'
      linarith
    · exact h
  have hRn : R ≤ r * 2 ^ (n + 1) := by linarith
  have hRn2 : r * 2 ^ (n + 1) ≤ 2 * R := by rw [pow_succ]; linarith
  have h2n : (2 : ℝ) ^ (n - 1) * r ≤ R :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)) hr0.le).trans hn1'
  have hk0 : (2 : ℝ) ^ 3 ≤ r * 2 ^ 2 := by norm_num; linarith
  -- the random terms
  set Yf : ℕ → CoefficientField 2 Λ → ℝ := fun j w => ∫ x, p427Cutoff (p427FrameRoot U lam)
      (fun v => p427PartProfile (v / (r * 2 ^ j) ^ 2)) x *
    dot (H.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
      (S.grad w 0 1 x)
  set Zf : CoefficientField 2 Λ → ℝ := fun w => ∫ x, dot (H.homogenized *ᵥ
      gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
        (S.grad w 0 1 x)
  set Sf : ℕ → CoefficientField 2 Λ → ℝ := fun k =>
    p616FluxStepS Jδ H.homogenized (p427FrameRoot U lam) p427PartProfile 1 δ 3 e r (2 + k)
  set ES : ℕ → ℝ := fun k => ∫ w, Sf k w ∂P
  set EY : ℕ → ℝ := fun k => ∫ w, Yf (2 + k) w ∂P
  set L : ℝ := Real.sqrt (Real.log (R / r) / Real.log 2) with hL
  have hlog : Real.log 2 ≤ Real.log (R / r) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hr0]; linarith)
  have hL1 : 1 ≤ L := by
    rw [hL, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ((one_le_div hl2).mpr hlog)
  obtain ⟨Xr, hXr, hWr⟩ := hW P hP e he φ S U lam hU hlam r hr1
  obtain ⟨XR, hXR, hWR⟩ := hW P hP e he φ S U lam hU hlam R (by linarith)
  have h7' := h7 P hP H e he φ S _ hQu hQd hQK hQiK hQi θ2 hθ2
    (fun ρ hρ => h2 P hP H e he φ S _ hQu hQd hQK hQiK ρ (by norm_num at hρ; linarith))
    r R 2 n hr1 hrR hk0 hn0 h2n
  have hA1 : AEOsBound P Xr s' C0 := hXr.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)
  have hA2 : AEOsBound P XR s' C0 := hXR.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)
  have hA3 : AEOsBound P (fun w => |Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w|) s' θ4 :=
    h4 P hP H e he φ S U lam hU hlam hA _ rfl hQu hQd hQK hQiK r R (n + 1) hr1 hRr hRn hRn2
  have hA4 : AEOsBound P (fun w => |Yf 1 w|) s' θ2 :=
    h2 P hP H e he φ S _ hQu hQd hQK hQiK (r * 2 ^ 1) (by norm_num; linarith)
  have hA5 : AEOsBound P (fun w => ∑ k ∈ Finset.range n, |Sf k w - Yf (2 + k) w|) s' CSY :=
    hSY P hP H e he φ S _ hQu hQd hQK hQiK hQi r 2 n hr1 hk0
  have hA6 : AEOsBound P (fun w => max (∑ k ∈ Finset.range n, (Sf k w - ES k)) 0) s'
      (Csum * L) :=
    ⟨(h7'.1.1.max measurable_const).aemeasurable, h7'.1.2.1, h7'.1.2.2.1,
      by simpa only [max_assoc, max_self] using h7'.1.2.2.2⟩
  have hA7 : AEOsBound P (fun w => max (-∑ k ∈ Finset.range n, (Sf k w - ES k)) 0) s'
      (Csum * L) :=
    ⟨(h7'.2.1.max measurable_const).aemeasurable, h7'.2.2.1, h7'.2.2.2.1,
      by simpa only [max_assoc, max_self] using h7'.2.2.2.2⟩
  have hA8 : AEOsBound P (fun _ => CE + CY) s' θc :=
    (osBound_of_le_const measurable_const (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
      (Filter.EventuallyEq.refl _ _)
  have h1s := hs'1.le
  have hT := ((((((hA1.add hA2 h1s).add hA3 h1s).add hA4 h1s).add hA5 h1s).add hA6 h1s).add
    hA7 h1s).add hA8 h1s
  -- almost surely, the decomposition
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel 0 r z * S.potential a z 0 1) -
      ∫ z, heatKernel 0 R z * S.potential a z 0 1| ≤
      Xr a + XR a + |Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a| + |Yf 1 a| +
        ∑ k ∈ Finset.range n, |Sf k a - Yf (2 + k) a| +
        max (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0 +
        max (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0 + (CE + CY) := by
    filter_upwards [hWr, hWR,
      p616_ae_formula_4_150 Λ hΛ.le P hP e he φ S U hU lam hlam H.homogenized hA]
      with a ha1 ha2 ha3
    have h150 := ha3 r R hr0 hRr
    change _ = Zf a at h150
    have e1 : ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a =
        Yf 1 a + ∑ k ∈ Finset.range n, Yf (2 + k) a := by
      have h' : ∑ k ∈ Finset.range n, Yf (k + 1 + 1) a = ∑ k ∈ Finset.range n, Yf (2 + k) a :=
        Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
      rw [Finset.sum_range_succ', h', zero_add]
      ring
    have e2 : ∑ k ∈ Finset.range n, Yf (2 + k) a =
        -∑ k ∈ Finset.range n, (Sf k a - Yf (2 + k) a) +
          ∑ k ∈ Finset.range n, (Sf k a - ES k) + ∑ k ∈ Finset.range n, (ES k - EY k) +
          ∑ k ∈ Finset.range n, EY k := by
      simp only [Finset.sum_sub_distrib]
      ring
    have hSY1 := Finset.abs_sum_le_sum_abs (fun k => Sf k a - Yf (2 + k) a) (Finset.range n)
    have hE1 : |∑ k ∈ Finset.range n, (ES k - EY k)| ≤ CE :=
      hE P hP H e he φ S _ hQu hQd hQK hQiK hQi r 2 n hr1 hk0
    have hEY1 : |∑ k ∈ Finset.range n, EY k| ≤ CY := hEY P hP H e he φ S U lam hU hlam hA r R n hr1
      hRr hRn hRn2
    rw [abs_le] at hE1 hEY1 hSY1 ha1 ha2 ⊢
    have := le_max_left (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_left (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_right (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_right (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_abs_self (Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a)
    have := neg_abs_le (Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a)
    have := le_abs_self (Yf 1 a)
    have := neg_abs_le (Yf 1 a)
    constructor <;> linarith [ha1.1, ha2.1, ha1.2.1, ha1.2.2, ha2.2.1, ha2.2.2, hSY1.1, hSY1.2,
      hE1.1, hE1.2, hEY1.1, hEY1.2]
  have hmeas : AEMeasurable (fun a => |(∫ z, heatKernel 0 r z * S.potential a z 0 1) -
      ∫ z, heatKernel 0 R z * S.potential a z 0 1|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_heatFamily_sub (F := fun a z => S.potential a z 0 1)
        (G := fun a => S.grad a 0 1) (S.measurable_grad 0 1)
        ((S.ae_heatCalculusData le_rfl hΛ.le hP he).mono fun a ha => ha 0 1) 0 0 hr0 hR0)
  have hfin := hT.of_le_ae hmeas hle
  -- the constants: `θ ≤ Θ L`, and the exponent `s ≤ s'`
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ c * L := fun c hc => le_mul_of_one_le_right hc hL1
  have hθT : C0 + C0 + θ4 + θ2 + CSY + Csum * L + Csum * L + θc ≤ Θ * L := by
    rw [hΘ, show (2 * C0 + θ4 + θ2 + CSY + 2 * Csum + θc) * L =
      2 * (C0 * L) + θ4 * L + θ2 * L + CSY * L + 2 * (Csum * L) + θc * L by ring]
    linarith [key C0 hC0.le, key θ4 hθ4.le, key θ2 hθ2.le, key CSY hCSY.le, key θc hθc0.le]
  obtain ⟨Y, hXY, hY⟩ := (hfin.mono_scale hθT).exists_osBound
  refine ((hY.mono_exponent hs0 hss').aeOsBound_of_ae_eq hXY).mono_scale (le_of_eq ?_)
  rw [hL, Real.sqrt_div (by linarith) (Real.log 2)]
  ring

/-- Proposition 6.2, equation (6.16), including the endpoint `Λ = 1`. -/
theorem proposition_6_2_oscillation_sqrtLog : proposition_6_2_oscillation_sqrtLog_statement :=
  proposition_6_2_oscillation_sqrtLog_of_entryDyadic fluxCorrectorEntryDyadic_holds

end QSH
