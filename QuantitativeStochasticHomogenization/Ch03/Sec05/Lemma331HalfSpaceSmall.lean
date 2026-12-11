import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Final
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331HalfSpaceMeyers

/-!
# Lemma 3.31 at the half space, at small scales

Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688) at `U = H_e`, for `εR ≤ T(e)`.
The printed proof is "almost the same as that of Proposition 3.2", with the global Meyers estimate
and the Caccioppoli estimate near the boundary. As in the library's proof of the frozen
`lemma_3_31_statement` (`lemma_3_31_of_class`, Lemma331.lean), at the scale `t = εR`:
* the boundary Meyers estimate on `B_{7t/8} ∩ H_e` (`halfSpaceMeyers`, constants uniform in `e`);
* Theorem 2.18 on the class `G_{1/20}` (`theorem218ClassStatement_holds`: `β(δ, d, Λ)` and the
  random variable chosen before the domain) applied on the sandwich domain
  `B_{t/2} ∩ H_e ⊆ 2t V ⊆ B_{7t/8} ∩ H_e` (`exists_graphCylinder_sandwich`, `H_e` a `C^{1,1}`
  domain), and the restriction to `B_{t/2} ∩ H_e` (`sandwich_restrict`).
`lemma331_at_scale` is the part of `lemma_3_31_of_class` after these inputs, for any `U`;
`lemma331HalfSpaceSmall` assembles it at `U = H_e`. The constants `α` (before `s`) and `C`
(before `e`) do not depend on `e`; the scale `T(e)` (from the charts of `H_e`) is removed in
`Lemma331HalfSpace.lean` by the scaling `x ↦ λx`.
-/

open MeasureTheory Filter Set
open scoped Matrix
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace QSH

namespace HalfSpaceL331

variable {d : ℕ}

/-- The estimate of `lemma_3_31_of_class` at one scale `t = εR`, from its two inputs: the
boundary Meyers estimate on `B_{7t/8} ∩ U` (constant `CM`) and Theorem 2.18 on a sandwich domain
`2t V` (constant `C₁`, exponent `β`, random variable `X ≤ R^s`). -/
theorem lemma331_at_scale {Λ : ℝ} (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (a : CoefficientField d Λ) {U : Set (Vec d)}
    {δ β s C₁ CM X ε R : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hs : 0 < s) (hsd : s < d) (hX : 0 ≤ X)
    (hε : 0 < ε) (hR1 : 1 ≤ R) (hXR : X ≤ R ^ s) (hCM : 0 < CM) (hC₁ : 0 < C₁)
    {V : Set (Vec d)} (hVo : IsOpen V) (hVb : V ⊆ ball 0 (7 / 16))
    (hSW : ball 0 (ε * R / 2) ∩ U ⊆ (2 * (ε * R)) • V)
    (hWB : (2 * (ε * R)) • V ⊆ ball 0 (7 / 8 * (ε * R)) ∩ U)
    (hvol : volume (ball (0 : Vec d) (ε * R / 16)) ≤ volume (ball 0 (ε * R / 2) ∩ U))
    (hb : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p V (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 V (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence V (fun x => (a (ε'⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 V (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence V (fun x => (homogenizedMatrix P).mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume V (fun x => uε x - u x)) ^ 2 ≤
          ENNReal.ofReal C₁ * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε' ^ (β * ((d : ℝ) - (s + d) / 2)) + X * ε' ^ ((s + d) / 2)))
    {g u : Vec d → ℝ} {G : Vec d → Vec d}
    (hdivu : HasWeakDivergence (ball 0 (ε * R) ∩ U)
      (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0))
    (hW1p : IsW1p (ball 0 (7 / 8 * (ε * R)) ∩ U) (ENNReal.ofReal (2 + δ)) u G)
    (hMb : PDE.eLpMeanNormOn (ball 0 (7 / 8 * (ε * R)) ∩ U) (ENNReal.ofReal (2 + δ))
        (fun x => euclideanNorm (G x)) ≤
      ENNReal.ofReal CM *
        (ENNReal.ofReal ((ε * R)⁻¹ * scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
          ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
            ENNReal.ofReal (euclideanNorm (gradient g x)))) :
    ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
      H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
      HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
        (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
        (fun x => Gbar x - G x) ∧
      ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U) (fun x => u x - ubar x)) ≤
        ENNReal.ofReal (4 ^ d * (Real.sqrt (2 * C₁) * (2 * 16 ^ d * CM)) *
            R ^ (-(min β 1 / 4 * ((d : ℝ) - s)))) *
          (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
            ENNReal.ofReal (ε * R) *
              ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                ENNReal.ofReal (euclideanNorm (gradient g x))) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hR0 : 0 < R := by linarith
  set K : ℝ := 4 ^ d * (Real.sqrt (2 * C₁) * (2 * 16 ^ d * CM)) with hK
  set t : ℝ := ε * R with ht
  have ht0 : 0 < t := mul_pos hε hR0
  -- the Meyers estimate and the sandwich domain at the scale `t`
  set c : ℝ := 2 * t with hc
  have hc0 : 0 < c := by positivity
  set W : Set (Vec d) := c • V with hWdef
  set S : Set (Vec d) := ball 0 (t / 2) ∩ U with hSdef
  set B : Set (Vec d) := ball 0 (7 / 8 * t) ∩ U with hBdef
  have hWo : IsOpen W := hVo.smul₀ hc0.ne'
  have hWBt : W ⊆ ball 0 t ∩ U := fun x hx => by
    obtain ⟨h1, h2⟩ := hWB hx
    exact ⟨mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 h1).trans (by linarith)), h2⟩
  have hWb : Bornology.IsBounded W :=
    (isBounded_ball (0 : Vec d) t).subset fun x hx => (hWBt hx).1
  have hWU : W ⊆ U := fun x hx => (hWB hx).2
  -- volumes
  have hS0 : volume S ≠ 0 := fun h => volume_ball_ne_zero' (0 : Vec d)
    (by positivity : 0 < t / 16) (le_antisymm (hvol.trans h.le) zero_le)
  have hW0 : volume W ≠ 0 := fun h => hS0 (measure_mono_null hSW h)
  have hWt : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have hBt : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  have hball16 : volume (ball (0 : Vec d) t) =
      ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := by
    have h := volume_ball_mul (0 : Vec d) (by norm_num : (0 : ℝ) < 16) (by positivity : 0 < t / 16)
    rwa [show 16 * (t / 16) = t by ring] at h
  have hvolB : volume B ≤ ENNReal.ofReal (16 ^ d) * volume W :=
    calc volume B ≤ volume (ball (0 : Vec d) t) :=
          measure_mono (inter_subset_left.trans fun x hx =>
            mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans (by linarith)))
      _ = ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := hball16
      _ ≤ ENNReal.ofReal (16 ^ d) * volume W := mul_le_mul_right (hvol.trans (measure_mono hSW)) _
  have hvolW : volume W ≤ ENNReal.ofReal (16 ^ d) * volume S :=
    calc volume W ≤ volume (ball (0 : Vec d) t) := measure_mono fun x hx => (hWBt hx).1
      _ = ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := hball16
      _ ≤ ENNReal.ofReal (16 ^ d) * volume S := by gcongr
  -- Theorem 2.18 on `V`
  have hWW : IsW1p W (ENNReal.ofReal (2 + δ)) u G :=
    ⟨hW1p.1.mono_measure (Measure.restrict_mono (fun x hx => hWB hx) le_rfl),
      hW1p.2.1.mono_measure (Measure.restrict_mono (fun x hx => hWB hx) le_rfl),
      hW1p.2.2.mono fun x hx => hWB hx⟩
  have hdivW : HasWeakDivergence W (fun x => (a (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) :=
    hdivu.mono' hWBt
  have hεc : ε ≤ c := by
    rw [hc, ht]; nlinarith
  obtain ⟨ub, gb, hH1b, hdivb, h0b, hest⟩ := harmonicApprox_dilated hΛ.le hδ a
    (homogenizedMatrix P) (homogenizedMatrix_transpose hP hΛ0)
    (euclideanSq_le_dot_homogenizedMatrix hP hΛ0)
    (fun ξ => (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2) hVo.measurableSet
    (ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono hVb)) hb hc0 hε hεc hWo hWb
    hWW hdivW
  obtain ⟨hc1, hc2, hc3⟩ := sandwich_restrict hWo hWb hSW hWU (homogenizedMatrix P) hH1b hdivb h0b
  have e2 : ε * R / 2 = t / 2 := rfl
  refine ⟨ub, gb, hc1, hc2, hc3, ?_⟩
  -- the estimate
  set ρ : ℝ := scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0) with hρ
  set Sg : ℝ≥0∞ := ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U,
    ENNReal.ofReal (euclideanNorm (gradient g x)) with hSg
  set Y : ℝ≥0∞ := ENNReal.ofReal ρ + ENNReal.ofReal t * Sg with hY
  set F : ℝ := R ^ (-(min β 1 / 4 * ((d : ℝ) - s))) with hF
  have hF0 : 0 ≤ F := Real.rpow_nonneg hR0.le _
  -- the gradient term
  have hMW : PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (G x)) ≤
      ENNReal.ofReal (16 ^ d) * PDE.eLpMeanNormOn B (ENNReal.ofReal (2 + δ))
        (fun x => euclideanNorm (G x)) :=
    eLpMeanNormOn_le_of_volume_le (fun x hx => hWB hx) hW0 hBt
      (one_le_pow₀ (by norm_num)) hvolB
      (by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal (by linarith)) _
  have hcM : ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G x)) ≤ ENNReal.ofReal (2 * 16 ^ d * CM) * Y := by
    refine (mul_le_mul_right (hMW.trans (mul_le_mul_right hMb _)) _).trans (le_of_eq ?_)
    have et : ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * ρ) = ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_mul ht0.le, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    have e1 : ENNReal.ofReal c = ENNReal.ofReal 2 * ENNReal.ofReal t := by
      rw [hc, ENNReal.ofReal_mul (by norm_num)]
    have e2 : ENNReal.ofReal (2 * 16 ^ d * CM) =
        ENNReal.ofReal 2 * ENNReal.ofReal (16 ^ d) * ENNReal.ofReal CM := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    rw [e1, e2, hY, ← et]
    ring
  -- the rate
  have hεcR : ε / c ≤ R⁻¹ := by
    rw [hc, ht, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hbE := lemma331_rate hβ hs hsd hR1 hXR (div_nonneg hε.le hc0.le) hεcR
  rw [← hF] at hbE
  have hE0 : 0 ≤ (ε / c) ^ (β * ((d : ℝ) - (s + d) / 2)) +
      X * (ε / c) ^ ((s + d) / 2) :=
    add_nonneg (Real.rpow_nonneg (div_nonneg hε.le hc0.le) _)
      (mul_nonneg (hX) (Real.rpow_nonneg (div_nonneg hε.le hc0.le) _))
  set K0 : ℝ := 2 * 16 ^ d * CM with hK0def
  have hK00 : 0 ≤ K0 := by positivity
  have hsq : ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) ^ 2 =
      ENNReal.ofReal C₁ * ENNReal.ofReal K0 ^ 2 * ENNReal.ofReal (2 * F ^ 2) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK00) hF0),
      ← ENNReal.ofReal_pow hK00, ← ENNReal.ofReal_mul hC₁.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC₁.le (sq_nonneg K0))]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hWsq : ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) ^ 2 := by
    refine hest.trans ?_
    calc ENNReal.ofReal C₁ * (ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (G x))) ^ 2 *
          ENNReal.ofReal ((ε / c) ^ (β * ((d : ℝ) - (s + d) / 2)) +
            X * (ε / c) ^ ((s + d) / 2))
        ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K0 * Y) ^ 2 * ENNReal.ofReal (2 * F ^ 2) := by
          gcongr
      _ = (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) ^ 2 := by
          rw [mul_pow, mul_pow, hsq]
          ring
  have hW' : ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) ≤
      ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hWsq
  -- from `W` to `B_{t/2} ∩ U`
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : IntegrableOn (fun x => (u x - ub x) ^ 2) W :=
    ((hWW.1.mono_exponent hp2).sub hH1b.1).integrable_sq
  have hratio := scalarRms_le_sqrt_volume_ratio_mul hSW hS0 hWt hint
  have hrat := sqrt_volume_ratio_le_four_pow hS0
    (ne_top_of_le_ne_top hWt (measure_mono hSW)) hvolW
  have hS : scalarRms volume S (fun x => u x - ub x) ≤
      4 ^ d * scalarRms volume W (fun x => u x - ub x) :=
    hratio.trans (mul_le_mul_of_nonneg_right hrat (Real.sqrt_nonneg _))
  calc ENNReal.ofReal (scalarRms volume S (fun x => u x - ub x))
      ≤ ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hS
    _ ≤ ENNReal.ofReal (4 ^ d) * (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) :=
        mul_le_mul_right hW' _
    _ = ENNReal.ofReal (K * F) * Y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hK, hK0def]
        congr 2
        ring

/-- **Lemma 3.31 at `U = H_e`, for `εR ≤ T(e)`** (`lemma_3_31_half_space_statement` with the
extra hypothesis `εR ≤ T`; `α(d, Λ)` before `s`, `C(s, d, Λ)` before `e`, `T` after `e`).
Filled gap: the route of `lemma_3_31_of_class` at `U = H_e`, with the half-space Meyers estimate
`halfSpaceMeyers` (constants uniform in `e`). -/
theorem lemma331HalfSpaceSmall (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ e : Vec d, euclideanNorm e = 1 → ∃ T : ℝ, 0 < T ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ halfSpace e)
          (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ halfSpace e) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ halfSpace e)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) (halfSpace e) (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal
              (scalarRms volume (ball 0 (ε * R / 2) ∩ halfSpace e) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal
                  (scalarRms volume (ball 0 (ε * R) ∩ halfSpace e) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier (halfSpace e),
                    ENNReal.ofReal (euclideanNorm (gradient g x))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨δ, hδ, CM, hCM, hMey⟩ := halfSpaceMeyers hd hΛ
  obtain ⟨β, hβ, h1⟩ := theorem218ClassStatement_holds d Λ (1 / 20) (3 / 10) δ hd hΛ
    (by norm_num) (by norm_num) (by norm_num) hδ
  refine ⟨min β 1 / 4, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₁, hC₁, h1s⟩ := h1 ((s + d) / 2) (by linarith) (by linarith)
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (1 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by rw [hCX]; positivity
  set K : ℝ := 4 ^ d * (Real.sqrt (2 * C₁) * (2 * 16 ^ d * CM)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨CX + K + 1, by linarith, fun e he => ?_⟩
  obtain ⟨TM, hTM, hMe⟩ := hMey e he
  obtain ⟨Tg, hTg, hgeo⟩ := exists_graphCylinder_sandwich (isCkAlphaDomain_halfSpace hd0 he)
    one_pos (zero_mem_frontier_halfSpace he)
  refine ⟨min TM Tg, lt_min hTM hTg, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1s P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 1, ?_, fun a => le_max_right _ _, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2).mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro ε hε hε1 R hR hT g hg u G hH1 hdivu hvan
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hXR : X₁ a ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  have ht0 : 0 < ε * R := mul_pos hε hR0
  obtain ⟨hW1p, hMb⟩ := hMe a ε (ε * R) hε ht0 (hT.trans (min_le_left _ _)) g hg u G hH1
    hdivu hvan
  obtain ⟨V, hVc, hVo, hVb, hSW, hWB, hvol⟩ := hgeo (ε * R) ht0 (hT.trans (min_le_right _ _))
  have hVcube : V ⊆ triadicCube d 0 := hVb.trans ball_seven_sixteenths_subset_triadicCube
  have hb := fun ε' hε' hε'1 f F hWf uε u' gε g' h₁ h₂ h₃ h₄ =>
    (le_self_add.trans (le_self_add.trans le_self_add)).trans
      (ha V hVc hVcube ε' hε' hε'1 f F hWf uε u' gε g' h₁ h₂ h₃ h₄)
  obtain ⟨ub, gb, h₁, h₂, h₃, h₄⟩ := lemma331_at_scale hΛ hP a hδ hβ hs hsd (hX₁0 a) hε hR1
    hXR hCM hC₁ hVo hVb hSW hWB hvol hb hdivu hW1p hMb
  refine ⟨ub, gb, h₁, h₂, h₃, h₄.trans ?_⟩
  have hF0 : 0 ≤ R ^ (-(min β 1 / 4 * ((d : ℝ) - s))) := Real.rpow_nonneg hR0.le _
  gcongr
  linarith

end HalfSpaceL331

end QSH
