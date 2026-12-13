import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913TwoConst

/-!
# Corollary 9.13 from Theorem 9.12, the case `d = 2`, and the case split

Armstrong–Kuusi–Mourrat, Corollary 9.13, AKM.txt 22937–22948, the case `d = 2` in the form of
erratum C913-d2 (`corollary_9_13_statement`: `G(x, y) − Ḡ(x − y) + c(y)`, `c = greenConstant2`).

Filled gap (Corollary 9.13, d = 2, in the form of erratum C913-d2; the book prints no proof, AKM
22937-22938: "In view of (8.49) and (8.50), Theorem 9.12 implies"; FILL ROUTE check lc-chk2 c913t).
With `h = P − P̄`, the integrands g and ḡ of (8.50) and `k = ((P − P̄)(t, ·, y) ∗ Φ(1, ·))(0)`, we
have `g − ḡ + k = h`. h and k are a.s. integrable on (0, ∞): for small times by the Gaussian bound
(E.7); for `t ⩾ 1` by Theorem 9.12 (9.51) and Lemma A.4. ḡ is integrable deterministically. Hence
a.s. `G(x, y) − Ḡ(x − y) + c(y) = ∫_0^∞ (P − P̄)(t, x, y) dt`, and (9.52) follows by integrating
(9.51) in t, with `log^{1/2}(1+t) ⩽ log^{1/2}(1+|x−y|²) + (t/|x−y|²)^{1/4}`. The convergence of
(8.50) is obtained here a.s. and does not use Nash's estimate (8.59).

(Route checked by lc-chk2, teams/C/batches/c913t-route.md, '## Verdict c913t'.)

Pieces: `Corollary913TwoTime` (the time integral with `log^{1/2}(1 + t)`), `Corollary913TwoBar`
(ḡ at the pole `y`), `Corollary913TwoConst` (k, and the identity). `corollary_9_13_of` gives
`corollary_9_13_statement` by the case split `2 < d` (`corollary_9_13_of_three_le`) / `d = 2`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- **The `d = 2` branch of Corollary 9.13** (9.52) in the form of erratum C913-d2, AKM.txt
22939–22948 (the branch `else` of `corollary_9_13_statement`, stated for `d = 2`). -/
def corollary_9_13_two_statement : Prop :=
  ∀ d : ℕ, d = 2 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x y : Vec d, 1 ≤ euclideanNorm (x - y) →
        AEOsBound P (fun a => |ellipticGreenOf (G a) x y -
            ellipticGreenOf (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y'))
              x y +
            greenConstant2 (G a)
              (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y')) y|) σ
          (C * euclideanNorm (x - y) ^ (-1 : ℝ) *
            Real.log (2 + euclideanNorm (x - y)) ^ (1 / 2 : ℝ))

open Corollary913

/-- **Corollary 9.13 for `d = 2`** (erratum C913-d2), from Theorem 9.12, Proposition E.1 and the
uniqueness of the parabolic Green function (filled gap, see the module docstring). -/
theorem corollary_9_13_two_of_unique (h912 : theorem_9_12_statement)
    (hE1 : ∀ d : ℕ, d = 2 → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (huniq : ∀ (d : ℕ) (Λ : ℝ), parabolicGreenFunction_unique_statement d Λ) :
    corollary_9_13_two_statement := by
  intro d hd Λ hΛ σ hσ
  have hnd : ¬ 2 < d := by omega
  have hdR : (d : ℝ) = 2 := by exact_mod_cast hd
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α ∈ Ioo (0 : ℝ) Λ⁻¹ := by
    refine ⟨1 / (2 * Λ), div_pos one_pos (by linarith), ?_⟩
    rw [one_div, inv_lt_inv₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨C912, hC912⟩ := h912 d (by omega) Λ hΛ σ hσ α hα
  obtain ⟨C₁, hC₁⟩ := exists_green_bound (hE1 d hd Λ hΛ) (huniq d Λ) hα
  set K0 := gaussTimeConst (3 / 2) α 2 with hK0
  have hK00 : 0 < K0 := gaussTimeConst_pos (by norm_num) (by norm_num) hα.1
  set K := logGaussTimeConst α with hK
  have hK0' : 0 < K := logGaussTimeConst_pos hα.1
  set C₂ := |C₁| + (4 * Real.pi) ^ (-(d : ℝ) / 2) with hC₂
  have hC₂0 : 0 ≤ C₂ := add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  set C9 := max C912 1 with hC9
  have hC9pos : 0 < C9 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hM
  refine ⟨quasiTriangleConst σ * ((C₂ * K0 + 1) / Real.log 2 ^ σ⁻¹ + lemmaA4Const σ * (C9 * K)),
    fun P G DxG DyG hdata _t _ht x y hxy => ?_⟩
  have := hdata.law.1
  set r := euclideanNorm (x - y) with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hxy
  have hSq : euclideanSq (x - y) = r ^ 2 := by
    rw [hr, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)]
  set ℓ := Real.log (2 + r) ^ (1 / 2 : ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_two_add_rpow hxy
  have hrpos : 0 < r ^ (-1 : ℝ) := Real.rpow_pos_of_pos hr0 _
  set A := homogenizedMatrix P with hAdef
  have hsymm : A.transpose = A := homogenizedMatrix_transpose hdata.law (by linarith)
  have hAb : HomogenizedMatrixBounds A Λ := homogenizedMatrixBounds_of_law hdata.law (by linarith)
  -- the deterministic Gaussian bounds of `P` and `P̄` at small times
  have hG : ∀ a, ∀ s : ℝ, 0 < s → |G a s x y| ≤ |C₁| * gaussTime ((d : ℝ) / 2) α r s := by
    intro a s hs
    refine (hC₁ G DxG DyG hdata.family a s hs x y).trans ?_
    unfold gaussTime
    rw [hSq, neg_div, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
  have hPb : ∀ s : ℝ, 0 < s → |homogenizedHeatKernel A s (x - y)| ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussTime ((d : ℝ) / 2) α r s := by
    intro s hs
    refine (homogenizedHeatKernel_bound hsymm hAb hα.2.le hs (x - y)).trans (le_of_eq ?_)
    unfold gaussTime
    rw [hSq, neg_div]
    ring
  have hsmall : ∀ a, ∀ s ∈ Ioc (0 : ℝ) 1,
      |G a s x y - homogenizedHeatKernel A s (x - y)| ≤ C₂ * gaussTime (3 / 2) α r s := by
    intro a s hs
    have hmono : gaussTime ((d : ℝ) / 2) α r s ≤ gaussTime (3 / 2) α r s := by
      unfold gaussTime
      refine mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by rw [hdR]; norm_num)) (Real.exp_pos _).le
    calc |G a s x y - homogenizedHeatKernel A s (x - y)|
        ≤ |G a s x y| + |homogenizedHeatKernel A s (x - y)| := by
          simpa using abs_sub_le (G a s x y) 0 (homogenizedHeatKernel A s (x - y))
      _ ≤ |C₁| * gaussTime ((d : ℝ) / 2) α r s +
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussTime ((d : ℝ) / 2) α r s :=
        add_le_add (hG a s hs.1) (hPb s hs.1)
      _ = C₂ * gaussTime ((d : ℝ) / 2) α r s := by rw [hC₂]; ring
      _ ≤ C₂ * gaussTime (3 / 2) α r s := mul_le_mul_of_nonneg_left hmono hC₂0
  obtain ⟨hg1i, hg1b⟩ := gaussTime_integral (m := 3 / 2) (α := α) (r := r) 2 (by norm_num)
    (by norm_num) hα.1 hr0
  rw [← hK0, show (2 : ℝ) - 2 * (3 / 2) = -1 by norm_num] at hg1b
  obtain ⟨hli, hlb⟩ := logGaussTime_integral hα.1 hxy
  rw [← hK] at hlb
  have hxy2 : Measurable fun _ : ℝ => (x, y) := measurable_const
  have hGm : ∀ a, Measurable fun s => G a s x y := fun a => by
    have ha : Measurable fun _ : ℝ => a := measurable_const
    exact hdata.family.measurable_green.comp (ha.prodMk (measurable_id.prodMk hxy2))
  have hPm : Measurable fun s => homogenizedHeatKernel A s (x - y) := by
    unfold homogenizedHeatKernel
    fun_prop
  -- Theorem 9.12 for `d = 2` in the form used below
  have h912' : ∀ s : ℝ, 1 ≤ s → ∀ z : Vec d,
      AEOsBound P (fun a => |G a s z y - homogenizedHeatKernel A s (z - y)|) σ
        (C9 * (Real.log (1 + s) ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) *
          Real.exp (-α * euclideanSq (z - y) / (4 * s)))) := by
    intro s hs z
    refine (hC912 P G DxG DyG hdata s hs z y).mono_scale ?_
    simp only [dimLog, hnd, ↓reduceIte]
    rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(3 / 2) by rw [hdR]; norm_num]
    have h0 : 0 ≤ Real.log (1 + s) ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) *
        Real.exp (-α * euclideanSq (z - y) / (4 * s)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
        (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
    nlinarith [le_max_left C912 1]
  -- large times for `h`: Lemma A.4 on `(1, ∞)` (`osBound_setIntegral_Ioi_one`)
  set f : ℝ → ℝ := fun s => Real.log (1 + s) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r s with hf
  set w : ℝ → ℝ := fun s => C9 * f s with hw
  have hfm : Measurable f := by
    rw [hf]
    unfold gaussTime
    fun_prop
  have hwm : Measurable w := measurable_const.mul hfm
  have hwi : IntegrableOn w (Ioi 1) :=
    (hli.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C9
  have hwpos : ∀ s : ℝ, 1 ≤ s → 0 < w s := fun s hs =>
    mul_pos hC9pos (mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
      (gaussTime_pos _ _ _ (by linarith)))
  have hHm : Measurable (Function.uncurry fun a s =>
      G a s x y - homogenizedHeatKernel A s (x - y)) := by
    have hc : Measurable fun _ : CoefficientField d Λ × ℝ => (x, y) := measurable_const
    exact (hdata.family.measurable_green.comp
      (measurable_fst.prodMk (measurable_snd.prodMk hc))).sub (hPm.comp measurable_snd)
  have hb : ∀ s : ℝ, 1 ≤ s → AEOsBound P
      (fun a => |G a s x y - homogenizedHeatKernel A s (x - y)|) σ (w s) := by
    intro s hs
    refine (h912' s hs x).mono_scale (le_of_eq ?_)
    simp only [hw, hf, gaussTime]
    rw [hSq]
    ring
  obtain ⟨hae, hY⟩ := osBound_setIntegral_Ioi_one (P := P) hHm hwm hwi hwpos hb
  have hθbound : ∫ s in Ioi 1, w s ≤ C9 * (K * r ^ (-1 : ℝ) * ℓ) := by
    show ∫ s in Ioi 1, C9 * f s ≤ _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC9pos.le
    have hsplit := setIntegral_Ioi_zero_split hli
    have h0 : 0 ≤ ∫ s in Ioc 0 1, f s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs =>
        mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [hs.1])) _)
          (gaussTime_nonneg _ _ _ hs.1.le)
    simp only [hf] at hsplit h0 ⊢
    linarith [hlb]
  -- the integrand of `c(y)` is a.s. integrable
  have hFm : Measurable (fun q : CoefficientField d Λ × ℝ × Vec d =>
      G q.1 q.2.1 q.2.2 y - homogenizedHeatKernel A q.2.1 (q.2.2 - y)) :=
    (hdata.family.measurable_green.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.prodMk measurable_const)))).sub
      ((measurable_homogenizedHeatKernel_pole A y).comp measurable_snd)
  have hk := ae_integrableOn_heatAverage_of_osBound (P := P)
    (F := fun a t z => G a t z y - homogenizedHeatKernel A t (z - y)) hFm (B := M + M) hC9pos
    (fun a t ht => by
      obtain ⟨h1i, h1⟩ := green_heatAverage_le (hdata.family.green a) ht.1 y
      obtain ⟨h2i, h2⟩ := homogenizedHeatKernel_heatAverage_pole_le hsymm hAb hα ht.1 y
      simp_rw [sub_mul]
      rw [integral_sub h1i h2i]
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (fun s hs z => (h912' s hs z).mono_scale (by
      have hl := Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + s)) (1 / 2 : ℝ)
      have hp := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ s) (-(3 / 2 : ℝ))
      have he : Real.exp (-α * euclideanSq (z - y) / (4 * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_div]
        have := euclideanSq_nonneg (z - y)
        exact neg_nonpos.mpr (div_nonneg (mul_nonneg hα.1.le this) (by linarith))
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hl hp) he)
        hC9pos.le))
  have hgb := integrableOn_homogenizedGreenIntegrand_pole (by omega) hsymm hAb hα (x := x) (y := y)
    hr0
  -- `h` is a.s. integrable on `(0, ∞)`
  have hsi : IntegrableOn (fun s => C₂ * gaussTime (3 / 2) α r s) (Ioc 0 1) :=
    IntegrableOn.mono_set (hg1i.const_mul C₂) Ioc_subset_Ioi_self
  have hh : ∀ᵐ a ∂P, IntegrableOn (fun s => G a s x y - homogenizedHeatKernel A s (x - y))
      (Ioi 0) := by
    filter_upwards [hae] with a ha
    have hm : Measurable fun s => G a s x y - homogenizedHeatKernel A s (x - y) := (hGm a).sub hPm
    have h1 : IntegrableOn (fun s => G a s x y - homogenizedHeatKernel A s (x - y)) (Ioc 0 1) :=
      Integrable.mono' hsi hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact hsmall a s hs))
    have h2 : IntegrableOn (fun s => G a s x y - homogenizedHeatKernel A s (x - y)) (Ioi 1) := ha
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  -- the identity `G − Ḡ + c = ∫_0^∞ h` a.s.
  have hid : ∀ᵐ a ∂P, ellipticGreenOf (G a) x y -
      ellipticGreenOf (fun s x' y' => homogenizedHeatKernel A s (x' - y')) x y +
      greenConstant2 (G a) (fun s x' y' => homogenizedHeatKernel A s (x' - y')) y =
        ∫ s in Ioi 0, (G a s x y - homogenizedHeatKernel A s (x - y)) := by
    filter_upwards [hh, hk] with a hha hka
    exact ellipticGreenOf_sub_add_greenConstant2 hnd
      (fun t ht => (green_heatAverage_le (hdata.family.green a) ht y).1)
      (fun t ht => (homogenizedHeatKernel_heatAverage_pole_le hsymm hAb hα ht y).1) hha hka hgb
  -- the pointwise bound `|∫_0^∞ h| ≤ c + ∫_1^∞ |h|`
  have hc0 : 0 < (C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ :=
    mul_pos (mul_pos (by nlinarith [mul_nonneg hC₂0 hK00.le]) hrpos) (by linarith)
  have hD : ∀ᵐ a ∂P, |ellipticGreenOf (G a) x y -
      ellipticGreenOf (fun s x' y' => homogenizedHeatKernel A s (x' - y')) x y +
      greenConstant2 (G a) (fun s x' y' => homogenizedHeatKernel A s (x' - y')) y| ≤
        (C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ +
          ∫ s in Ioi 1, |G a s x y - homogenizedHeatKernel A s (x - y)| := by
    filter_upwards [hh, hid] with a hha hida
    rw [hida]
    have hai := hha.abs
    refine (abs_integral_le_integral_abs).trans ?_
    rw [setIntegral_Ioi_zero_split hai]
    have hs1 : ∫ s in Ioc 0 1, |G a s x y - homogenizedHeatKernel A s (x - y)| ≤
        ∫ s in Ioc 0 1, C₂ * gaussTime (3 / 2) α r s :=
      setIntegral_mono_on (IntegrableOn.mono_set hai Ioc_subset_Ioi_self) hsi measurableSet_Ioc
        (hsmall a)
    have hs2 : ∫ s in Ioc 0 1, C₂ * gaussTime (3 / 2) α r s ≤ C₂ * K0 * r ^ (-1 : ℝ) := by
      rw [integral_const_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂0
      have hsplit := setIntegral_Ioi_zero_split hg1i
      have h0 : 0 ≤ ∫ s in Ioi 1, gaussTime (3 / 2) α r s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs => gaussTime_nonneg _ _ _
          (zero_le_one.trans (mem_Ioi.mp hs).le)
      linarith
    have hc1 : C₂ * K0 * r ^ (-1 : ℝ) ≤ (C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ := by
      have h1 : C₂ * K0 * r ^ (-1 : ℝ) ≤ (C₂ * K0 + 1) * r ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hrpos.le
      have h2 : (C₂ * K0 + 1) * r ^ (-1 : ℝ) ≤ (C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ :=
        le_mul_of_one_le_right (by nlinarith [mul_nonneg hC₂0 hK00.le]) hℓ1
      linarith
    linarith
  have hDm : AEMeasurable (fun a => |ellipticGreenOf (G a) x y -
      ellipticGreenOf (fun s x' y' => homogenizedHeatKernel A s (x' - y')) x y +
      greenConstant2 (G a) (fun s x' y' => homogenizedHeatKernel A s (x' - y')) y|) P := by
    have hm : Measurable fun a =>
        ∫ s in Ioi (0 : ℝ), (G a s x y - homogenizedHeatKernel A s (x - y)) :=
      (StronglyMeasurable.integral_prod_right hHm.stronglyMeasurable).measurable
    refine (continuous_abs.measurable.comp hm).aemeasurable.congr ?_
    filter_upwards [hid] with a ha
    simp only [Function.comp_apply, ha]
  -- assembly
  have hconst := osBound_of_le_const (P := P)
    (X := fun _ : CoefficientField d Λ => (C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ)
    measurable_const hσ.1 hc0 (Eventually.of_forall fun _ => le_rfl)
  have hsum := osBound_add_quasi hconst hY
  have hq : 0 ≤ quasiTriangleConst σ := by
    unfold quasiTriangleConst
    positivity
  have hA4 : 0 ≤ lemmaA4Const σ := zero_le_one.trans (one_le_lemmaA4Const hσ.1)
  refine AEOsBound.of_le_ae (AEOsBound.mono_scale
    (hsum.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)) ?_) hDm hD
  calc quasiTriangleConst σ * ((C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ / Real.log 2 ^ σ⁻¹ +
        lemmaA4Const σ * ∫ s in Ioi 1, w s)
      ≤ quasiTriangleConst σ * ((C₂ * K0 + 1) * r ^ (-1 : ℝ) * ℓ / Real.log 2 ^ σ⁻¹ +
        lemmaA4Const σ * (C9 * (K * r ^ (-1 : ℝ) * ℓ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hθbound hA4)) hq
    _ = _ := by ring

/-- **Corollary 9.13 for `d = 2` from Theorem 9.12** (and Proposition E.1, for the Gaussian bound
(E.7) at small times), erratum C913-d2; the uniqueness of the parabolic Green function is
`parabolicGreenFunction_unique`. -/
theorem corollary_9_13_of_two (h912 : theorem_9_12_statement)
    (hE1 : ∀ d : ℕ, d = 2 → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    corollary_9_13_two_statement :=
  corollary_9_13_two_of_unique h912 hE1 parabolicGreenFunction_unique

/-- **Corollary 9.13 from Theorem 9.12** (and Proposition E.1): the case split `2 < d`
(`corollary_9_13_of_three_le`) / `d = 2` (`corollary_9_13_of_two`) of `corollary_9_13_statement`. -/
theorem corollary_9_13_of (h912 : theorem_9_12_statement)
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    corollary_9_13_statement := by
  intro d hd Λ hΛ σ hσ
  by_cases h : 2 < d
  · obtain ⟨C, hC⟩ := corollary_9_13_of_three_le h912 (fun d hd Λ hΛ => hE1 d (by omega) Λ hΛ)
      d (by omega) Λ hΛ σ hσ
    exact ⟨C, fun P G DxG DyG hdata t ht x y hxy => by
      simp only [h, ↓reduceIte]
      exact hC P G DxG DyG hdata t ht x y hxy⟩
  · obtain ⟨C, hC⟩ := corollary_9_13_of_two h912 (fun d hd Λ hΛ => hE1 d (by omega) Λ hΛ)
      d (by omega) Λ hΛ σ hσ
    exact ⟨C, fun P G DxG DyG hdata t ht x y hxy => by
      simp only [h, ↓reduceIte]
      exact hC P G DxG DyG hdata t ht x y hxy⟩

end QSH
