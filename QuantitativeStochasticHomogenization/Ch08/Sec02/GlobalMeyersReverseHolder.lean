import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersLocal

/-!
# Section 8.2, (8.17): the interior reverse Hölder inequality

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19157).

Filled gap: the book cites [7, Proposition B.2] for (8.17) and gives no proof (AKM 19159-19162:
"quite close to that of the elliptic version presented in Appendix C (cf. Theorem C.7)"). No
printed step is replaced. This file proves the reverse Hölder inequality of the standard proof on
the cylinders `Q_r(x, t) = B_r(x) × (t - r², t]` with `Q_{4r}(x, t)` inside `U × (t₀, t₁)`
(`parabolicInteriorReverseHolder`): for every `θ > 0` there is `C_θ`, depending on `θ`, `Λ` and `d`,
with

`⨍_{Q_r} |∇v|² ≤ θ ⨍_{Q_{4r}} |∇v|² + C_θ ((⨍_{Q_{4r}} |∇v|^{2_*})^{2/2_*} + (⨍_{Q_{4r}} |G|)² +
⨍_{Q_{4r}} |F|²)`,

`G = ā∇v + F`, `2_* = lowerSobolevExponent d`. The steps:

* the Caccioppoli inequality with the energy term (`interiorCaccioppoli_energy`) at `r` and at `2r`,
  with the constant `c` of the slice Sobolev–Poincaré inequality on `Q_{4r}`
  (`exists_parabolicSobolevPoincare_slice`);
* the slice inequality written with real averages (`ae_slice_sobolevPoincare_real_rh`), and its
  integral over `Q_{4r}` (`setIntegral_sq_le_of_slice_rh`), which bounds
  `∫_{Q_{4r}} (v - c)²` by `r² (∫_{Q_{4r}} |∇v|² + |Q_{4r}| (⨍ |G|)²)`;
* the interpolation of Giaquinta and Struwe (`setAverage_sq_le_of_slice_bound`) on
  `(t - 4r², t]` (`setAverage_sq_le_of_slice_interp_rh`), with `a(τ) = ‖v(τ) - c‖_{L̲²(B_{2r})}`,
  `b(τ) = ‖∇v(τ)‖_{L̲^{2_*}(B_{4r})}` and the energy term of the Caccioppoli inequality at `2r` as
  the bound of `a(τ)²`.
-/

open MeasureTheory Filter Topology Set
open PDE.Parabolic.WeakSlice
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Slices of functions on `B × J` -/

/-- Fubini on `B × J`: `∫_{B × J} f = ∫_J ∫_B f(·, τ) dτ`. -/
theorem setIntegral_prod_slices_rh {B : Set (Vec d)} {J : Set ℝ} {f : Vec d × ℝ → ℝ}
    (hf : IntegrableOn f (B ×ˢ J)) :
    ∫ z in B ×ˢ J, f z = ∫ τ in J, ∫ y in B, f (y, τ) := by
  have h' : Integrable f ((volume.restrict B).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm f h'

/-- The slice integrals `τ ↦ ∫_B f(·, τ)` of an integrable function on `B × J` are integrable
on `J`. -/
theorem integrableOn_slice_integral_rh {B : Set (Vec d)} {J : Set ℝ} {f : Vec d × ℝ → ℝ}
    (hf : IntegrableOn f (B ×ˢ J)) :
    IntegrableOn (fun τ => ∫ y in B, f (y, τ)) J := by
  have h' : Integrable f ((volume.restrict B).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf
  exact h'.integral_prod_right

/-- Almost every slice of an integrable function on `B × J` is integrable on `B`. -/
theorem ae_integrableOn_slice_rh {B : Set (Vec d)} {J : Set ℝ} {f : Vec d × ℝ → ℝ}
    (hf : IntegrableOn f (B ×ˢ J)) :
    ∀ᵐ τ ∂(volume.restrict J), IntegrableOn (fun y => f (y, τ)) B := by
  have h' : Integrable f ((volume.restrict B).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf
  exact h'.prod_left_ae

/-- Almost every slice of `f` with `f, f² ∈ L¹(B × J)` is in `L²(B)`. -/
theorem ae_slice_memLp_two_rh {B : Set (Vec d)} {J : Set ℝ} {f : Vec d × ℝ → ℝ}
    (hf1 : IntegrableOn f (B ×ˢ J)) (hf2 : IntegrableOn (fun z => f z ^ 2) (B ×ˢ J)) :
    ∀ᵐ τ ∂(volume.restrict J), MemLp (fun y => f (y, τ)) 2 (volume.restrict B) := by
  filter_upwards [ae_integrableOn_slice_rh hf1, ae_integrableOn_slice_rh hf2] with τ h1 h2
  exact (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 h2

/-- `∫_s f = |s| ⨍_s f` for `|s| ≠ 0`. -/
theorem setIntegral_eq_measureReal_mul_setAverage_rh {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ.real s ≠ 0) (f : α → ℝ) :
    ∫ y in s, f y ∂μ = μ.real s * ⨍ y in s, f y ∂μ := by
  rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- `⨍` of a nonnegative function is nonnegative. -/
theorem setAverage_nonneg_rh {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ⨍ x in s, f x ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (setIntegral_nonneg hs hf)

/-! ## Normalized norms as real averages -/

/-- `‖w‖_{L̲^p(B)}^p = ⨍_B |w|^p` for `w ∈ L^p(B)`, `0 < |B|`, `p > 0`. -/
theorem toReal_eLpMeanNormOn_rpow_eq {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    {p : ℝ} (hp : 0 < p) {w : Vec d → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict B)) :
    (PDE.eLpMeanNormOn B (ENNReal.ofReal p) w).toReal ^ p = ⨍ y in B, |w y| ^ p := by
  have hμ : PDE.normalizedVolumeOn B = (volume B)⁻¹ • volume.restrict B := rfl
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hwμ : MemLp w (ENNReal.ofReal p) (PDE.normalizedVolumeOn B) := by
    rw [hμ]; exact hw.smul_measure (ENNReal.inv_ne_top.2 hB0)
  have hI : 0 ≤ ∫ y, ‖w y‖ ^ p ∂(PDE.normalizedVolumeOn B) :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  unfold PDE.eLpMeanNormOn
  rw [hwμ.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hp.ne', hμ,
    integral_smul_measure, setAverage_eq, measureReal_def, ENNReal.toReal_inv, smul_eq_mul,
    smul_eq_mul]
  simp only [Real.norm_eq_abs]

/-- `‖w‖_{L̲²(B)}² = ⨍_B w²` for `w ∈ L²(B)`, `0 < |B|`. -/
theorem toReal_eLpMeanNormOn_two_sq {B : Set (Vec d)} (hB0 : volume B ≠ 0) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) :
    (PDE.eLpMeanNormOn B 2 w).toReal ^ 2 = ⨍ y in B, w y ^ 2 := by
  have h := toReal_eLpMeanNormOn_rpow_eq hB0 (p := 2) two_pos (w := w)
    (by rw [ENNReal.ofReal_ofNat]; exact hw)
  rw [ENNReal.ofReal_ofNat] at h
  simp only [Real.rpow_two, sq_abs] at h
  exact h

/-! ## The slice Sobolev–Poincaré inequality in real form -/

/-- **The slice inequality with real averages.** Let `0 < |B| < ∞`, `1 ≤ p ≤ 2`, and `w, h` with
`w, w², h, h² ∈ L¹(B × J)`. If for almost every `τ ∈ J`
`‖w(τ)‖_{L̲²(B)} ≤ K ‖h(τ)‖_{L̲^p(B)} + K g`, then for almost every `τ ∈ J`, with
`b(τ) = ‖h(τ)‖_{L̲^p(B)}`: `w(τ)² ∈ L¹(B)`, `⨍_B w(τ)² ≤ (K (b(τ) + g))²`,
`b(τ)^p = ⨍_B |h(τ)|^p` and `b(τ)² ≤ ⨍_B h(τ)²`. -/
theorem ae_slice_sobolevPoincare_real_rh {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {J : Set ℝ} {w h : Vec d × ℝ → ℝ} {p K g : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hw1 : IntegrableOn w (B ×ˢ J)) (hw2 : IntegrableOn (fun z => w z ^ 2) (B ×ˢ J))
    (hh1 : IntegrableOn h (B ×ˢ J)) (hh2 : IntegrableOn (fun z => h z ^ 2) (B ×ˢ J))
    (hSP : ∀ᵐ τ ∂(volume.restrict J),
      PDE.eLpMeanNormOn B 2 (fun y => w (y, τ)) ≤
        ENNReal.ofReal K * PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ)) +
          ENNReal.ofReal (K * g)) :
    ∀ᵐ τ ∂(volume.restrict J),
      IntegrableOn (fun y => w (y, τ) ^ 2) B ∧
      ⨍ y in B, w (y, τ) ^ 2 ≤
        (K * ((PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal + g)) ^ 2 ∧
      (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal ^ p =
        ⨍ y in B, |h (y, τ)| ^ p ∧
      (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal ^ 2 ≤
        ⨍ y in B, h (y, τ) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn B) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hB0)
      (lt_top_iff_ne_top.2 hBt)
  have hμ : PDE.normalizedVolumeOn B = (volume B)⁻¹ • volume.restrict B := rfl
  have hpo : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2
  filter_upwards [hSP, ae_integrableOn_slice_rh hw2, ae_slice_memLp_two_rh hw1 hw2,
    ae_slice_memLp_two_rh hh1 hh2] with τ hτ hw2τ hwL2 hhL2
  set Ep := PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ)) with hEp
  have hhLp : MemLp (fun y => h (y, τ)) (ENNReal.ofReal p) (volume.restrict B) :=
    hhL2.mono_exponent hpo
  have hhL2' : MemLp (fun y => h (y, τ)) 2 (PDE.normalizedVolumeOn B) := by
    rw [hμ]; exact hhL2.smul_measure (ENNReal.inv_ne_top.2 hB0)
  have hpE : Ep ≤ PDE.eLpMeanNormOn B 2 (fun y => h (y, τ)) :=
    eLpNorm_le_eLpNorm_of_exponent_le hpo
  have hEpt : Ep ≠ ⊤ := (hpE.trans_lt hhL2'.eLpNorm_lt_top).ne
  have hb0 : 0 ≤ Ep.toReal := ENNReal.toReal_nonneg
  refine ⟨hw2τ, ?_, toReal_eLpMeanNormOn_rpow_eq hB0 (by linarith) hhLp, ?_⟩
  · have hτ' := hτ
    rw [← ENNReal.ofReal_toReal hEpt, ← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_add (mul_nonneg hK hb0) (mul_nonneg hK hg)] at hτ'
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ'
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hK hb0) (mul_nonneg hK hg))] at h1
    rw [← toReal_eLpMeanNormOn_two_sq hB0 hwL2]
    calc (PDE.eLpMeanNormOn B 2 (fun y => w (y, τ))).toReal ^ 2
        ≤ (K * Ep.toReal + K * g) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
      _ = (K * (Ep.toReal + g)) ^ 2 := by ring
  · rw [← toReal_eLpMeanNormOn_two_sq hB0 hhL2]
    exact pow_le_pow_left₀ hb0
      (ENNReal.toReal_mono (hhL2'.eLpNorm_lt_top).ne hpE) 2

/-- **The slice inequality integrated over `B × J`.** Under the hypotheses of
`ae_slice_sobolevPoincare_real_rh`, with `|J| < ∞`:
`∫_{B × J} w² ≤ 2 K² (∫_{B × J} h² + |B| |J| g²)`. -/
theorem setIntegral_sq_le_of_slice_rh {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {J : Set ℝ} (hJt : volume J ≠ ⊤) {w h : Vec d × ℝ → ℝ} {p K g : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hw1 : IntegrableOn w (B ×ˢ J)) (hw2 : IntegrableOn (fun z => w z ^ 2) (B ×ˢ J))
    (hh1 : IntegrableOn h (B ×ˢ J)) (hh2 : IntegrableOn (fun z => h z ^ 2) (B ×ˢ J))
    (hSP : ∀ᵐ τ ∂(volume.restrict J),
      PDE.eLpMeanNormOn B 2 (fun y => w (y, τ)) ≤
        ENNReal.ofReal K * PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ)) +
          ENNReal.ofReal (K * g)) :
    ∫ z in B ×ˢ J, w z ^ 2 ≤
      2 * K ^ 2 * ((∫ z in B ×ˢ J, h z ^ 2) + volume.real B * volume.real J * g ^ 2) := by
  have hBpos : 0 < volume.real B := ENNReal.toReal_pos hB0 hBt
  have hae := ae_slice_sobolevPoincare_real_rh hB0 hBt hp1 hp2 hK hg hw1 hw2 hh1 hh2 hSP
  have hI1 := integrableOn_slice_integral_rh hw2
  have hI2 := integrableOn_slice_integral_rh hh2
  have hc : IntegrableOn (fun _ : ℝ => volume.real B * g ^ 2) J := integrableOn_const hJt
  rw [setIntegral_prod_slices_rh hw2, setIntegral_prod_slices_rh hh2]
  calc ∫ τ in J, ∫ y in B, w (y, τ) ^ 2
      ≤ ∫ τ in J, 2 * K ^ 2 * ((∫ y in B, h (y, τ) ^ 2) + volume.real B * g ^ 2) := by
        refine integral_mono_ae hI1 ((hI2.add hc).const_mul _) ?_
        filter_upwards [hae] with τ ⟨_, hw, _, hb⟩
        set b := (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal
        have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
        rw [setIntegral_eq_measureReal_mul_setAverage_rh hBpos.ne' (fun y => w (y, τ) ^ 2),
          setIntegral_eq_measureReal_mul_setAverage_rh hBpos.ne' (fun y => h (y, τ) ^ 2)]
        have h1 : (K * (b + g)) ^ 2 ≤ 2 * K ^ 2 * (b ^ 2 + g ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (b - g))]
        have h2 : 2 * K ^ 2 * (b ^ 2 + g ^ 2) ≤
            2 * K ^ 2 * ((⨍ y in B, h (y, τ) ^ 2) + g ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (hw.trans (h1.trans h2)) hBpos.le
        calc volume.real B * ⨍ y in B, w (y, τ) ^ 2
            ≤ volume.real B * (2 * K ^ 2 * ((⨍ y in B, h (y, τ) ^ 2) + g ^ 2)) := h3
          _ = 2 * K ^ 2 * (volume.real B * (⨍ y in B, h (y, τ) ^ 2) +
                volume.real B * g ^ 2) := by ring
    _ = 2 * K ^ 2 * ((∫ τ in J, ∫ y in B, h (y, τ) ^ 2) +
          volume.real B * volume.real J * g ^ 2) := by
        rw [integral_const_mul, integral_add hI2 hc, setIntegral_const, smul_eq_mul]
        ring

/-- **The `p`-th powers of the slice norms.** For `h, h², |h|^p ∈ L¹(B × J)`, `0 < |B| < ∞`,
`1 ≤ p ≤ 2`, the function `b(τ)^p = ‖h(τ)‖_{L̲^p(B)}^p` is integrable on `J` and
`∫_J b^p = |B|⁻¹ ∫_{B × J} |h|^p`. -/
theorem setIntegral_rpow_slice_rh {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {J : Set ℝ} {h : Vec d × ℝ → ℝ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hh1 : IntegrableOn h (B ×ˢ J)) (hh2 : IntegrableOn (fun z => h z ^ 2) (B ×ˢ J))
    (hhp : IntegrableOn (fun z => |h z| ^ p) (B ×ˢ J)) :
    IntegrableOn
        (fun τ => (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal ^ p) J ∧
      ∫ τ in J, (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal ^ p =
        (volume.real B)⁻¹ * ∫ z in B ×ˢ J, |h z| ^ p := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
  have hpo : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2
  have hae : (fun τ => (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (fun y => h (y, τ))).toReal ^ p)
      =ᵐ[volume.restrict J] fun τ => (volume.real B)⁻¹ * ∫ y in B, |h (y, τ)| ^ p := by
    filter_upwards [ae_slice_memLp_two_rh hh1 hh2] with τ hτ
    rw [toReal_eLpMeanNormOn_rpow_eq hB0 (by linarith) (hτ.mono_exponent hpo), setAverage_eq,
      smul_eq_mul]
  have hint : IntegrableOn (fun τ => (volume.real B)⁻¹ * ∫ y in B, |h (y, τ)| ^ p) J :=
    (integrableOn_slice_integral_rh hhp).const_mul _
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, setIntegral_prod_slices_rh hhp]

/-! ## Volumes of balls and cylinders -/

/-- `|B_{2s}(x)| = 2^d |B_s(x)|`. -/
theorem measureReal_ball_two_mul_rh (x : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x (2 * s)) = 2 ^ d * volume.real (ball x s) := by
  rw [volume_real_ball_eq_pow_mul x (by linarith : (0 : ℝ) < 2 * s),
    volume_real_ball_eq_pow_mul x hs, mul_pow]
  ring

/-- `|Q_s(x, t)| = |B_s(x)| s²`. -/
theorem measureReal_parabolicCylinderAt_eq_rh (x : Vec d) (t s : ℝ) :
    volume.real (parabolicCylinderAt x t s) = volume.real (ball x s) * s ^ 2 := by
  rw [parabolicCylinderAt, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal (sq_nonneg s),
    measureReal_def]

theorem volume_parabolicCylinderAt_ne_top_rh (x : Vec d) (t s : ℝ) :
    volume (parabolicCylinderAt x t s) ≠ ⊤ := by
  rw [parabolicCylinderAt, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top (volume_ball_ne_top' x s) ENNReal.ofReal_ne_top

theorem measureReal_Ioc_sq_rh (t s : ℝ) : volume.real (Ioc (t - s ^ 2) t) = s ^ 2 := by
  rw [measureReal_def, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal (sq_nonneg s)]

/-! ## The interpolation on `Q_{2r}` -/

/-- **The interpolation on `Q_{2r} ⊆ Q_{4r}`.** Let `1 ≤ p < 2`, `θ' > 0`, `w, w², h, h², |h|^p`
integrable on `Q_{4r}(x, t)` and `w²` on `Q_{2r}(x, t)`. If for almost every `τ ∈ (t - 16r², t]`
`‖w(τ)‖_{L̲²(B_{4r})} ≤ K ‖h(τ)‖_{L̲^p(B_{4r})} + K g`, and `∫_{B_{2r}} w(τ)² ≤ E` for almost every
`τ ∈ (t - 4r², t]`, then
`⨍_{Q_{2r}} w² ≤ θ' |B_{2r}|⁻¹ E + 64 θ'^{-(2-p)/p} (2^d K)² (16 (⨍_{Q_{4r}} |h|^p)^{2/p} + g²)`.

Proof: the interpolation of Giaquinta and Struwe (`setAverage_sq_le_of_slice_bound`) on
`J = (t - 4r², t]` with `a(τ) = ‖w(τ)‖_{L̲²(B_{2r})} ≤ 2^d K (b(τ) + g)`,
`b(τ) = ‖h(τ)‖_{L̲^p(B_{4r})}`, `a(τ)² ≤ |B_{2r}|⁻¹ E`; `⨍_J b^p ≤ 4 ⨍_{Q_{4r}} |h|^p` and
`⨍_{Q_{2r}} w² = ⨍_J a²`. -/
theorem setAverage_sq_le_of_slice_interp_rh {x : Vec d} {t r : ℝ} (hr : 0 < r)
    {w h : Vec d × ℝ → ℝ} {p K g E θ' : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hg : 0 ≤ g) (hE : 0 ≤ E) (hθ' : 0 < θ')
    (hw1 : IntegrableOn w (parabolicCylinderAt x t (2 * (2 * r))))
    (hw2 : IntegrableOn (fun z => w z ^ 2) (parabolicCylinderAt x t (2 * (2 * r))))
    (hw2' : IntegrableOn (fun z => w z ^ 2) (parabolicCylinderAt x t (2 * r)))
    (hh1 : IntegrableOn h (parabolicCylinderAt x t (2 * (2 * r))))
    (hh2 : IntegrableOn (fun z => h z ^ 2) (parabolicCylinderAt x t (2 * (2 * r))))
    (hhp : IntegrableOn (fun z => |h z| ^ p) (parabolicCylinderAt x t (2 * (2 * r))))
    (hSP : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * (2 * r)) ^ 2) t)),
      PDE.eLpMeanNormOn (ball x (2 * (2 * r))) 2 (fun y => w (y, τ)) ≤
        ENNReal.ofReal K * PDE.eLpMeanNormOn (ball x (2 * (2 * r))) (ENNReal.ofReal p)
          (fun y => h (y, τ)) + ENNReal.ofReal (K * g))
    (hEτ : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * r) ^ 2) t)),
      ∫ y in ball x (2 * r), w (y, τ) ^ 2 ≤ E) :
    ⨍ z in parabolicCylinderAt x t (2 * r), w z ^ 2 ≤
      θ' * ((volume.real (ball x (2 * r)))⁻¹ * E) +
        64 * θ' ^ (-((2 - p) / p)) * (2 ^ d * K) ^ 2 *
          (16 * (⨍ z in parabolicCylinderAt x t (2 * (2 * r)), |h z| ^ p) ^ (2 / p) + g ^ 2) := by
  have hr2 : 0 < 2 * r := by linarith
  have hR : 0 < 2 * (2 * r) := by linarith
  have hp0 : 0 < p := by linarith
  have hrsq : 0 < r ^ 2 := by positivity
  have e16 : (2 * (2 * r)) ^ 2 = 16 * r ^ 2 := by ring
  have e4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hκ1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hB2pos : 0 < volume.real (ball x (2 * r)) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' x hr2) (volume_ball_ne_top' x _)
  have hB4pos : 0 < volume.real (ball x (2 * (2 * r))) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' x hR) (volume_ball_ne_top' x _)
  have hb₄ : volume.real (ball x (2 * (2 * r))) = 2 ^ d * volume.real (ball x (2 * r)) :=
    measureReal_ball_two_mul_rh x hr2
  have hB40 : volume (ball x (2 * (2 * r))) ≠ 0 := volume_ball_ne_zero' x hR
  have hB4t : volume (ball x (2 * (2 * r))) ≠ ⊤ := volume_ball_ne_top' x _
  have hJ0 : volume (Ioc (t - (2 * r) ^ 2) t) ≠ 0 := by
    rw [Real.volume_Ioc, sub_sub_cancel]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hJt : volume (Ioc (t - (2 * r) ^ 2) t) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hJsub : Ioc (t - (2 * r) ^ 2) t ⊆ Ioc (t - (2 * (2 * r)) ^ 2) t :=
    Ioc_subset_Ioc (by rw [e16, e4]; linarith) le_rfl
  have hball : ball x (2 * r) ⊆ ball x (2 * (2 * r)) := fun y hy =>
    show euclideanNorm (y - x) < _ from lt_of_lt_of_le hy (by linarith)
  -- the functions `a` and `b`
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun τ => √(⨍ y in ball x (2 * r), w (y, τ) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun τ => (PDE.eLpMeanNormOn (ball x (2 * (2 * r)))
      (ENNReal.ofReal p) (fun y => h (y, τ))).toReal := ⟨_, rfl⟩
  have ha0 : ∀ τ, 0 ≤ a τ := fun τ => by rw [ha]; exact Real.sqrt_nonneg _
  have ha2 : ∀ τ, a τ ^ 2 = ⨍ y in ball x (2 * r), w (y, τ) ^ 2 := fun τ => by
    rw [ha]
    exact Real.sq_sqrt (setAverage_nonneg_rh (measurableSet_ball' x _) fun y _ => sq_nonneg _)
  have hb0 : ∀ τ, 0 ≤ b τ := fun τ => by rw [hb]; exact ENNReal.toReal_nonneg
  have hbp0 : ∀ τ, 0 ≤ b τ ^ p := fun τ => Real.rpow_nonneg (hb0 τ) p
  -- `a(τ) ≤ 2^d K (b(τ) + g)` from the slice inequality on `B_{4r}`
  have hslice := ae_slice_sobolevPoincare_real_rh (B := ball x (2 * (2 * r)))
    (J := Ioc (t - (2 * (2 * r)) ^ 2) t) hB40 hB4t hp1 hp2.le hK hg hw1 hw2 hh1 hh2 hSP
  have haA : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * r) ^ 2) t)),
      a τ ≤ 2 ^ d * K * (b τ + g) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJsub hslice] with τ ⟨hwi, hw, _, _⟩
    have hw' : ⨍ y in ball x (2 * (2 * r)), w (y, τ) ^ 2 ≤ (K * (b τ + g)) ^ 2 := by
      rw [hb]; exact hw
    have hsub2 : ∫ y in ball x (2 * r), w (y, τ) ^ 2 ≤
        ∫ y in ball x (2 * (2 * r)), w (y, τ) ^ 2 :=
      setIntegral_mono_set hwi (Eventually.of_forall fun y => sq_nonneg _) hball.eventuallyLE
    rw [setIntegral_eq_measureReal_mul_setAverage_rh hB4pos.ne', hb₄] at hsub2
    have hbg : 0 ≤ 2 ^ d * K * (b τ + g) := by have := hb0 τ; positivity
    have hav : a τ ^ 2 ≤ (2 ^ d * K * (b τ + g)) ^ 2 := by
      rw [ha2, setAverage_eq, smul_eq_mul]
      calc (volume.real (ball x (2 * r)))⁻¹ * ∫ y in ball x (2 * r), w (y, τ) ^ 2
          ≤ (volume.real (ball x (2 * r)))⁻¹ * (volume.real (ball x (2 * r)) *
              (2 ^ d * ⨍ y in ball x (2 * (2 * r)), w (y, τ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hsub2.trans_eq (by ring)) (inv_nonneg.2 hB2pos.le)
        _ = 2 ^ d * ⨍ y in ball x (2 * (2 * r)), w (y, τ) ^ 2 :=
            inv_mul_cancel_left₀ hB2pos.ne' _
        _ ≤ 2 ^ d * (K * (b τ + g)) ^ 2 := mul_le_mul_of_nonneg_left hw' (by positivity)
        _ ≤ (2 ^ d) ^ 2 * (K * (b τ + g)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = (2 ^ d * K * (b τ + g)) ^ 2 := by ring
    calc a τ = √(a τ ^ 2) := (Real.sqrt_sq (ha0 τ)).symm
      _ ≤ √((2 ^ d * K * (b τ + g)) ^ 2) := Real.sqrt_le_sqrt hav
      _ = 2 ^ d * K * (b τ + g) := Real.sqrt_sq hbg
  have haS : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * r) ^ 2) t)),
      a τ ^ 2 ≤ (volume.real (ball x (2 * r)))⁻¹ * E := by
    filter_upwards [hEτ] with τ hτ
    rw [ha2, setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hτ (inv_nonneg.2 hB2pos.le)
  -- `⨍_J b^p ≤ 4 ⨍_{Q_{4r}} |h|^p`
  obtain ⟨hbint4, hbeq4⟩ := setIntegral_rpow_slice_rh (B := ball x (2 * (2 * r)))
    (J := Ioc (t - (2 * (2 * r)) ^ 2) t) hB40 hB4t hp1 hp2.le hh1 hh2 hhp
  have hb4i : IntegrableOn (fun τ => b τ ^ p) (Ioc (t - (2 * (2 * r)) ^ 2) t) := by
    rw [hb]; exact hbint4
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), |h z| ^ p :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact setAverage_nonneg_rh (measurableSet_parabolicCylinderAt x t _)
      fun z _ => Real.rpow_nonneg (abs_nonneg _) _
  have hV4 : volume.real (parabolicCylinderAt x t (2 * (2 * r))) =
      volume.real (ball x (2 * (2 * r))) * (16 * r ^ 2) := by
    rw [measureReal_parabolicCylinderAt_eq_rh, e16]
  have hV4ne : volume.real (parabolicCylinderAt x t (2 * (2 * r))) ≠ 0 := by
    rw [hV4]; positivity
  have hbJ4 : ∫ τ in Ioc (t - (2 * (2 * r)) ^ 2) t, b τ ^ p = 16 * r ^ 2 * P := by
    have h' : ∫ τ in Ioc (t - (2 * (2 * r)) ^ 2) t, b τ ^ p =
        (volume.real (ball x (2 * (2 * r))))⁻¹ *
          ∫ z in parabolicCylinderAt x t (2 * (2 * r)), |h z| ^ p := by
      rw [hb]; exact hbeq4
    rw [h', setIntegral_eq_measureReal_mul_setAverage_rh hV4ne, hV4, ← hPdef,
      mul_assoc (volume.real (ball x (2 * (2 * r)))), inv_mul_cancel_left₀ hB4pos.ne']
  have hbav : ⨍ τ in Ioc (t - (2 * r) ^ 2) t, b τ ^ p ≤ 4 * P := by
    have hmono := setIntegral_mono_set hb4i (Eventually.of_forall hbp0) hJsub.eventuallyLE
    rw [hbJ4, e4] at hmono
    rw [setAverage_eq, smul_eq_mul, measureReal_Ioc_sq_rh, e4]
    calc (4 * r ^ 2)⁻¹ * ∫ τ in Ioc (t - 4 * r ^ 2) t, b τ ^ p
        ≤ (4 * r ^ 2)⁻¹ * (16 * r ^ 2 * P) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 4 * P := by
          rw [show (16 : ℝ) * r ^ 2 * P = (4 * r ^ 2) * (4 * P) by ring,
            inv_mul_cancel_left₀ (by positivity)]
  have hq0 : 0 ≤ 2 / p := by positivity
  have hq2 : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have h4' : (4 : ℝ) ^ (2 / p) ≤ 16 := by
    calc (4 : ℝ) ^ (2 / p) ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2
      _ = 16 := by norm_num
  have hbav0 : 0 ≤ ⨍ τ in Ioc (t - (2 * r) ^ 2) t, b τ ^ p :=
    setAverage_nonneg_rh measurableSet_Ioc fun τ _ => hbp0 τ
  have hPb : (⨍ τ in Ioc (t - (2 * r) ^ 2) t, b τ ^ p) ^ (2 / p) ≤ 16 * P ^ (2 / p) := by
    calc (⨍ τ in Ioc (t - (2 * r) ^ 2) t, b τ ^ p) ^ (2 / p) ≤ (4 * P) ^ (2 / p) :=
          Real.rpow_le_rpow hbav0 hbav hq0
      _ = 4 ^ (2 / p) * P ^ (2 / p) := Real.mul_rpow (by norm_num) hP0
      _ ≤ 16 * P ^ (2 / p) := mul_le_mul_of_nonneg_right h4' (Real.rpow_nonneg hP0 _)
  -- the interpolation
  have hS0 : 0 ≤ (volume.real (ball x (2 * r)))⁻¹ * E := mul_nonneg (inv_nonneg.2 hB2pos.le) hE
  have hA0 : 0 ≤ 2 ^ d * K := by positivity
  have hinterp := setAverage_sq_le_of_slice_bound hp1 hp2 hθ' hJ0 hJt a b hA0 hg hS0
    (by
      filter_upwards [haA, haS] with τ hτ hτS
      exact ⟨ha0 τ, hτS, hb0 τ, hτ⟩)
    (by rw [hb]; exact hbint4.mono_set hJsub)
  -- `⨍_{Q_{2r}} w² = ⨍_J a²`
  have hQ2 : ⨍ z in parabolicCylinderAt x t (2 * r), w z ^ 2 =
      ⨍ τ in Ioc (t - (2 * r) ^ 2) t, a τ ^ 2 := by
    have h1 : ∫ z in parabolicCylinderAt x t (2 * r), w z ^ 2 =
        ∫ τ in Ioc (t - (2 * r) ^ 2) t, ∫ y in ball x (2 * r), w (y, τ) ^ 2 :=
      setIntegral_prod_slices_rh hw2'
    have h2 : ∀ τ, ∫ y in ball x (2 * r), w (y, τ) ^ 2 =
        volume.real (ball x (2 * r)) * a τ ^ 2 := fun τ => by
      rw [ha2]; exact setIntegral_eq_measureReal_mul_setAverage_rh hB2pos.ne' _
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, h1,
      measureReal_parabolicCylinderAt_eq_rh, measureReal_Ioc_sq_rh]
    simp only [h2]
    rw [integral_const_mul, mul_inv, mul_comm (volume.real (ball x (2 * r)))⁻¹, mul_assoc,
      inv_mul_cancel_left₀ hB2pos.ne']
  rw [hQ2, ← hPdef]
  refine hinterp.trans ?_
  gcongr

/-! ## The interior reverse Hölder inequality -/

/-- The constant `C_θ` of `interiorReverseHolder`, in terms of `κ = 2^d`, the Caccioppoli constant
`C₁`, the Sobolev–Poincaré constant `C_S`, `θ' = θ / (512 κ² C₁² C_S²)` and
`K_θ = 64 θ'^{-(2-2_*)/2_*}`. -/
def interiorReverseHolderConst (κ C₁ CS θ' Kθ : ℝ) : ℝ :=
  4 * κ * C₁ * (Kθ * (16 * κ ^ 2 * CS ^ 2) * 16) +
    4 * κ * C₁ * (θ' * (128 * C₁ * CS ^ 2 * κ) + Kθ * (16 * κ ^ 2 * CS ^ 2)) +
    (4 * κ * C₁ * (θ' * (16 * C₁ * κ)) + 16 * κ ^ 2 * C₁)

/-- The bound of the energy term: with `X₄ ≤ 2 (4 C_S r)² (I₄ + |Q_{4r}| g²)`, `I₄ = |Q_{4r}| D₄`,
`Y₄ = |Q_{4r}| Φ₄` and `|Q_{4r}| = 16 κ² β r²`, `|B_{2r}| = κ β`:
`|B_{2r}|⁻¹ (C₁ (2r)⁻² X₄ + C₁ Y₄) ≤ r² (128 C₁ C_S² κ (D₄ + g²) + 16 κ C₁ Φ₄)`. -/
theorem interiorReverseHolder_energy_le {C₁ CS κ β r X₄ Y₄ I₄ D₄ Φ₄ g : ℝ} (hC₁ : 0 < C₁)
    (hκ : 0 < κ) (hβ : 0 < β) (hr : 0 < r)
    (hX : X₄ ≤ 2 * (CS * (2 * (2 * r))) ^ 2 * (I₄ + κ ^ 2 * β * (16 * r ^ 2) * g ^ 2))
    (hI : I₄ = κ ^ 2 * β * (16 * r ^ 2) * D₄) (hY : Y₄ = κ ^ 2 * β * (16 * r ^ 2) * Φ₄) :
    (κ * β)⁻¹ * (C₁ / (2 * r) ^ 2 * X₄ + C₁ * Y₄) ≤
      r ^ 2 * (128 * C₁ * CS ^ 2 * κ * (D₄ + g ^ 2) + 16 * κ * C₁ * Φ₄) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  calc (κ * β)⁻¹ * (C₁ / (2 * r) ^ 2 * X₄ + C₁ * Y₄)
      ≤ (κ * β)⁻¹ * (C₁ / (2 * r) ^ 2 *
          (2 * (CS * (2 * (2 * r))) ^ 2 * (I₄ + κ ^ 2 * β * (16 * r ^ 2) * g ^ 2)) + C₁ * Y₄) := by
        gcongr
    _ = r ^ 2 * (128 * C₁ * CS ^ 2 * κ * (D₄ + g ^ 2) + 16 * κ * C₁ * Φ₄) := by
        rw [hI, hY]
        field_simp
        ring

/-- The arithmetic of the interior reverse Hölder inequality: from the Caccioppoli inequality
`I₁ ≤ C₁ r⁻² X₂ + C₁ Y₂`, `X₂ = |Q_{2r}| m`, the interpolation
`m ≤ θ' S + K_θ A² (16 P + g²)`, the energy bound `S ≤ r² (…)` and `Y₂ ≤ |Q_{4r}| Φ₄`, the
average `|Q_r|⁻¹ I₁` is at most `θ D₄ + C_θ (P + g² + Φ₄)`. -/
theorem interiorReverseHolder_arith {C₁ CS κ β r θ θ' Kθ I₁ X₂ Y₂ m S D₄ Φ₄ P g : ℝ}
    (hC₁ : 0 < C₁) (hκ : 0 < κ) (hβ : 0 < β) (hr : 0 < r) (hθ' : 0 ≤ θ') (hKθ : 0 ≤ Kθ)
    (hθθ' : θ' * (512 * κ ^ 2 * C₁ ^ 2 * CS ^ 2) = θ)
    (h1 : I₁ ≤ C₁ / r ^ 2 * X₂ + C₁ * Y₂) (h2 : X₂ = κ * β * (4 * r ^ 2) * m)
    (h3 : m ≤ θ' * S + Kθ * (16 * κ ^ 2 * CS ^ 2 * r ^ 2) * (16 * P + g ^ 2))
    (h4 : S ≤ r ^ 2 * (128 * C₁ * CS ^ 2 * κ * (D₄ + g ^ 2) + 16 * κ * C₁ * Φ₄))
    (h5 : Y₂ ≤ κ ^ 2 * β * (16 * r ^ 2) * Φ₄) (hP : 0 ≤ P) (hΦ : 0 ≤ Φ₄) :
    (β * r ^ 2)⁻¹ * I₁ ≤
      θ * D₄ + interiorReverseHolderConst κ C₁ CS θ' Kθ * (P + g ^ 2 + Φ₄) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hβr : 0 < β * r ^ 2 := by positivity
  have k1 : I₁ ≤ 4 * C₁ * κ * β * m + C₁ * (κ ^ 2 * β * (16 * r ^ 2) * Φ₄) := by
    have e : C₁ / r ^ 2 * X₂ = 4 * C₁ * κ * β * m := by
      rw [h2]
      field_simp
    have := mul_le_mul_of_nonneg_left h5 hC₁.le
    linarith
  have k2 : m ≤ θ' * (r ^ 2 * (128 * C₁ * CS ^ 2 * κ * (D₄ + g ^ 2) + 16 * κ * C₁ * Φ₄)) +
      Kθ * (16 * κ ^ 2 * CS ^ 2 * r ^ 2) * (16 * P + g ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left h4 hθ'
    linarith
  have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 4 * C₁ * κ * β)
  have key : I₁ ≤ β * r ^ 2 * (θ * D₄ +
      4 * κ * C₁ * (Kθ * (16 * κ ^ 2 * CS ^ 2) * 16) * P +
      4 * κ * C₁ * (θ' * (128 * C₁ * CS ^ 2 * κ) + Kθ * (16 * κ ^ 2 * CS ^ 2)) * g ^ 2 +
      (4 * κ * C₁ * (θ' * (16 * C₁ * κ)) + 16 * κ ^ 2 * C₁) * Φ₄) := by
    have e : β * r ^ 2 * (θ * D₄ +
        4 * κ * C₁ * (Kθ * (16 * κ ^ 2 * CS ^ 2) * 16) * P +
        4 * κ * C₁ * (θ' * (128 * C₁ * CS ^ 2 * κ) + Kθ * (16 * κ ^ 2 * CS ^ 2)) * g ^ 2 +
        (4 * κ * C₁ * (θ' * (16 * C₁ * κ)) + 16 * κ ^ 2 * C₁) * Φ₄) =
        4 * C₁ * κ * β * (θ' * (r ^ 2 * (128 * C₁ * CS ^ 2 * κ * (D₄ + g ^ 2) +
          16 * κ * C₁ * Φ₄)) + Kθ * (16 * κ ^ 2 * CS ^ 2 * r ^ 2) * (16 * P + g ^ 2)) +
        C₁ * (κ ^ 2 * β * (16 * r ^ 2) * Φ₄) := by
      rw [← hθθ']; ring
    linarith
  have hαP : 0 ≤ 4 * κ * C₁ * (Kθ * (16 * κ ^ 2 * CS ^ 2) * 16) := by positivity
  have hαg : 0 ≤ 4 * κ * C₁ * (θ' * (128 * C₁ * CS ^ 2 * κ) + Kθ * (16 * κ ^ 2 * CS ^ 2)) := by
    positivity
  have hαΦ : 0 ≤ 4 * κ * C₁ * (θ' * (16 * C₁ * κ)) + 16 * κ ^ 2 * C₁ := by positivity
  refine ((inv_mul_le_iff₀ hβr).2 key).trans ?_
  unfold interiorReverseHolderConst
  nlinarith [mul_nonneg hαP (add_nonneg (sq_nonneg g) hΦ), mul_nonneg hαg (add_nonneg hP hΦ),
    mul_nonneg hαΦ (add_nonneg hP (sq_nonneg g))]

/-- **The interior reverse Hölder inequality** for `∂ₜv = ∇·(ā∇v + F)`, `ā` constant symmetric with
`Id ≤ ā ≤ Λ Id`, `d ≥ 1`. For every `θ > 0` there is `C_θ` (depending on `θ`, `Λ`, `d`) such that
for every cylinder with `Q_{4r}(x, t) = B_{4r}(x) × (t - 16r², t]` inside `U × (t₀, t₁)`:
`⨍_{Q_r} |∇v|² ≤ θ ⨍_{Q_{4r}} |∇v|² + C_θ ((⨍_{Q_{4r}} |∇v|^{2_*})^{2/2_*} + (⨍_{Q_{4r}} |G|)² +
⨍_{Q_{4r}} |F|²)`, `G = ā∇v + F`.

Filled gap (AKM 19150-19162, (8.17) is cited from [7, Proposition B.2]): the reverse Hölder
inequality of the standard proof. With `c` the constant of the slice Sobolev–Poincaré inequality
on `Q_{4r}` (`exists_parabolicSobolevPoincare_slice`): the Caccioppoli inequality
(`interiorCaccioppoli_energy`) at `r` bounds `∫_{Q_r} |∇v|²` by `r⁻² ∫_{Q_{2r}} (v - c)²`; the
interpolation on `Q_{2r}` (`setAverage_sq_le_of_slice_interp_rh`) bounds `⨍_{Q_{2r}} (v - c)²` by
`θ'` times the energy term of the Caccioppoli inequality at `2r` plus `C_θ' r²` times the `2_*`
and `G` terms; the energy term is bounded through the integrated slice inequality
(`setIntegral_sq_le_of_slice_rh`). -/
theorem parabolicInteriorReverseHolder (hd : 1 ≤ d) (Λ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ⊤ → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r → ball x (4 * r) ⊆ U → t₀ < t - (4 * r) ^ 2 → t < t₁ →
      ⨍ z in parabolicCylinderAt x t r, euclideanSq (v.grad z) ≤
        θ * (⨍ z in parabolicCylinderAt x t (4 * r), euclideanSq (v.grad z)) +
        Cθ * ((⨍ z in parabolicCylinderAt x t (4 * r),
              euclideanNorm (v.grad z) ^ lowerSobolevExponent d) ^ (2 / lowerSobolevExponent d) +
          (⨍ z in parabolicCylinderAt x t (4 * r), ‖aBar.mulVec (v.grad z) + F z‖) ^ 2 +
          ⨍ z in parabolicCylinderAt x t (4 * r), euclideanSq (F z)) := by
  obtain ⟨C₁, hC₁, hCacc⟩ := interiorCaccioppoli_energy (d := d) Λ
  obtain ⟨CS, hCS, hSPc⟩ := exists_parabolicSobolevPoincare_slice (d := d) hd
  obtain ⟨p, hpdef⟩ : ∃ p, p = lowerSobolevExponent d := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hpdef]; exact one_le_lowerSobolevExponent d
  have hp2 : p < 2 := by rw [hpdef]; exact lowerSobolevExponent_lt_two d
  rw [← hpdef]
  have hp0 : 0 < p := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 ^ d := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = θ / (512 * κ ^ 2 * C₁ ^ 2 * CS ^ 2) := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ']; positivity
  have hθθ' : θ' * (512 * κ ^ 2 * C₁ ^ 2 * CS ^ 2) = θ := by
    rw [hθ']; exact div_mul_cancel₀ θ (by positivity)
  obtain ⟨Kθ, hKθ⟩ : ∃ Kθ : ℝ, Kθ = 64 * θ' ^ (-((2 - p) / p)) := ⟨_, rfl⟩
  have hKθ0 : 0 ≤ Kθ := by rw [hKθ]; positivity
  refine ⟨interiorReverseHolderConst κ C₁ CS θ' Kθ,
    by unfold interiorReverseHolderConst; positivity, ?_⟩
  intro U hU hUt t₀ t₁ ht aBar hsym hā v F hF hsol x t r hr hBU ht0 ht1
  have h4r : 4 * r = 2 * (2 * r) := by ring
  rw [h4r] at hBU ht0 ⊢
  have hr2 : 0 < 2 * r := by linarith
  have hR : 0 < 2 * (2 * r) := by linarith
  have e16 : (2 * (2 * r)) ^ 2 = 16 * r ^ 2 := by ring
  have e4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hrsq : 0 < r ^ 2 := by positivity
  have hB2U : ball x (2 * r) ⊆ U := fun y hy => hBU
    (show euclideanNorm (y - x) < _ from lt_of_lt_of_le hy (by linarith))
  have ht0' : t₀ ≤ t - 4 * (2 * r) ^ 2 := by rw [e16] at ht0; rw [e4]; linarith
  have ht0r : t₀ ≤ t - 4 * r ^ 2 := by rw [e16] at ht0; linarith
  have hJ4I : Ioc (t - (2 * (2 * r)) ^ 2) t ⊆ Ioo t₀ t₁ := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- the constant `c` of the slice Sobolev–Poincaré inequality on `Q_{4r}`
  have hG : ∀ i, MemLp (fun z => (aBar.mulVec (v.grad z) + F z) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro i
    refine MemLp.add ?_ (hF i)
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (v.gradMemL2 j).const_mul (aBar i j)
  obtain ⟨c, hc⟩ := hSPc hU ordConnected_Ioo v (G := fun z => aBar.mulVec (v.grad z) + F z)
    hG hsol hR hBU hJ4I
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ,
      g = ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), ‖aBar.mulVec (v.grad z) + F z‖ :=
    ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hgdef]
    exact setAverage_nonneg_rh (measurableSet_parabolicCylinderAt x t _) fun z _ => norm_nonneg _
  have hc' : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * (2 * r)) ^ 2) t)),
      PDE.eLpMeanNormOn (ball x (2 * (2 * r))) 2 (fun y => v.toFun (y, τ) - c) ≤
        ENNReal.ofReal (CS * (2 * (2 * r))) * PDE.eLpMeanNormOn (ball x (2 * (2 * r)))
          (ENNReal.ofReal p) (fun y => euclideanNorm (v.grad (y, τ))) +
        ENNReal.ofReal (CS * (2 * (2 * r)) * g) := by
    rw [hgdef, hpdef]; exact hc
  -- the Caccioppoli inequality at `r` and at `2r`
  obtain ⟨hX2i, -, -, -, hgrad⟩ :=
    hCacc U hU hUt t₀ t₁ ht aBar hsym hā v F hF hsol x t r c hr hB2U ht0r ht1
  obtain ⟨hX4i, hY4i, -, hsup, -⟩ :=
    hCacc U hU hUt t₀ t₁ ht aBar hsym hā v F hF hsol x t (2 * r) c hr2 hBU ht0' ht1
  -- integrability on `Q_{4r}`
  have hQ4sub : parabolicCylinderAt x t (2 * (2 * r)) ⊆ U ×ˢ Ioo t₀ t₁ := by
    rintro ⟨y, σ⟩ ⟨hy, hσ1, hσ2⟩
    exact ⟨hBU hy, by linarith, by linarith⟩
  have : IsFiniteMeasure (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
    isFiniteMeasure_restrict.mpr (volume_parabolicCylinderAt_ne_top_rh x t _)
  have hsqU : IntegrableOn (fun z => euclideanSq (v.grad z)) (U ×ˢ Ioo t₀ t₁) := by
    have hsqsum : ∀ g : Vec d, euclideanSq g = ∑ i, g i ^ 2 := fun g => by
      simp only [euclideanSq, dot, sq]
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (v.gradMemL2 i).integrable_sq
  have hsq4 := hsqU.mono_set hQ4sub
  have hnsq : ∀ z, euclideanNorm (v.grad z) ^ 2 = euclideanSq (v.grad z) := fun z =>
    Real.sq_sqrt (euclideanSq_nonneg_coords _)
  have hnm : AEStronglyMeasurable (fun z => euclideanNorm (v.grad z))
      (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hsq4.aestronglyMeasurable
  have hn2 : IntegrableOn (fun z => euclideanNorm (v.grad z) ^ 2)
      (parabolicCylinderAt x t (2 * (2 * r))) := by
    simp only [hnsq]; exact hsq4
  have hnL2 : MemLp (fun z => euclideanNorm (v.grad z)) 2
      (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
    (memLp_two_iff_integrable_sq hnm).2 hn2
  have hn1 : IntegrableOn (fun z => euclideanNorm (v.grad z))
      (parabolicCylinderAt x t (2 * (2 * r))) := hnL2.integrable one_le_two
  have hpo : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2.le
  have hnp : IntegrableOn (fun z => |euclideanNorm (v.grad z)| ^ p)
      (parabolicCylinderAt x t (2 * (2 * r))) := by
    have h := (hnL2.mono_exponent hpo).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at h
    exact h
  have hv4 : IntegrableOn (fun z => v.toFun z - c) (parabolicCylinderAt x t (2 * (2 * r))) := by
    have h1 : MemLp v.toFun 2 (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
      v.memL2.mono_measure (Measure.restrict_mono hQ4sub le_rfl)
    exact (h1.integrable one_le_two).sub (integrable_const c)
  -- volumes
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = volume.real (ball x r) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]; exact ENNReal.toReal_pos (volume_ball_ne_zero' x hr) (volume_ball_ne_top' x r)
  have hb₂ : volume.real (ball x (2 * r)) = κ * β := by
    rw [measureReal_ball_two_mul_rh x hr, hκ, hβ]
  have hb₄ : volume.real (ball x (2 * (2 * r))) = κ ^ 2 * β := by
    rw [measureReal_ball_two_mul_rh x hr2, hb₂, hκ]; ring
  have hV₄ : volume.real (parabolicCylinderAt x t (2 * (2 * r))) = κ ^ 2 * β * (16 * r ^ 2) := by
    rw [measureReal_parabolicCylinderAt_eq_rh, hb₄, e16]
  have hV₄ne : volume.real (parabolicCylinderAt x t (2 * (2 * r))) ≠ 0 := by
    rw [hV₄]; positivity
  have hB40 : volume (ball x (2 * (2 * r))) ≠ 0 := volume_ball_ne_zero' x hR
  have hB4t : volume (ball x (2 * (2 * r))) ≠ ⊤ := volume_ball_ne_top' x _
  have hJ4t : volume (Ioc (t - (2 * (2 * r)) ^ 2) t) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hK0 : 0 ≤ CS * (2 * (2 * r)) := by positivity
  -- the energy term `E` of the Caccioppoli inequality at `2r`, and its bound
  have hX4nn : 0 ≤ ∫ z in parabolicCylinderAt x t (2 * (2 * r)), (v.toFun z - c) ^ 2 :=
    setIntegral_nonneg (measurableSet_parabolicCylinderAt x t _) fun z _ => sq_nonneg _
  have hY4nn : 0 ≤ ∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) :=
    setIntegral_nonneg (measurableSet_parabolicCylinderAt x t _) fun z _ =>
      euclideanSq_nonneg_coords _
  have hE0 : 0 ≤ C₁ / (2 * r) ^ 2 *
      (∫ z in parabolicCylinderAt x t (2 * (2 * r)), (v.toFun z - c) ^ 2) +
      C₁ * ∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) :=
    add_nonneg (mul_nonneg (by positivity) hX4nn) (mul_nonneg hC₁.le hY4nn)
  have hX4' : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), (v.toFun z - c) ^ 2 ≤
      2 * (CS * (2 * (2 * r))) ^ 2 *
        ((∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (v.grad z)) +
          κ ^ 2 * β * (16 * r ^ 2) * g ^ 2) := by
    have h := setIntegral_sq_le_of_slice_rh (B := ball x (2 * (2 * r)))
      (J := Ioc (t - (2 * (2 * r)) ^ 2) t) hB40 hB4t hJ4t hp1 hp2.le hK0 hg0 hv4 hX4i hn1 hn2 hc'
    rw [hb₄, measureReal_Ioc_sq_rh] at h
    have h' : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), (v.toFun z - c) ^ 2 ≤
        2 * (CS * (2 * (2 * r))) ^ 2 *
          ((∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanNorm (v.grad z) ^ 2) +
            κ ^ 2 * β * (2 * (2 * r)) ^ 2 * g ^ 2) := h
    rw [e16] at h'
    simpa only [hnsq] using h'
  have hI4eq : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (v.grad z) =
      κ ^ 2 * β * (16 * r ^ 2) *
        ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (v.grad z) := by
    rw [← hV₄]; exact setIntegral_eq_measureReal_mul_setAverage_rh hV₄ne _
  have hY4eq : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) =
      κ ^ 2 * β * (16 * r ^ 2) *
        ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) := by
    rw [← hV₄]; exact setIntegral_eq_measureReal_mul_setAverage_rh hV₄ne _
  have hN4 := interiorReverseHolder_energy_le hC₁ hκ0 hβ0 hr hX4' hI4eq hY4eq
  -- the interpolation on `Q_{2r}`
  have hG4 := setAverage_sq_le_of_slice_interp_rh hr hp1 hp2 hK0 hg0 hE0 hθ'0 hv4 hX4i hX2i
    hn1 hn2 hnp hc'
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun τ hτ => (hsup τ hτ).2))
  have habs : (fun z => |euclideanNorm (v.grad z)| ^ p) =
      fun z => euclideanNorm (v.grad z) ^ p :=
    funext fun z => by rw [abs_of_nonneg (euclideanNorm_nonneg' _)]
  have eA : (2 ^ d * (CS * (2 * (2 * r)))) ^ 2 = 16 * κ ^ 2 * CS ^ 2 * r ^ 2 := by
    rw [hκ]; ring
  rw [habs, hb₂, ← hKθ, eA] at hG4
  -- the assembly
  have hX2eq : ∫ z in parabolicCylinderAt x t (2 * r), (v.toFun z - c) ^ 2 =
      κ * β * (4 * r ^ 2) * ⨍ z in parabolicCylinderAt x t (2 * r), (v.toFun z - c) ^ 2 := by
    have hV2 : volume.real (parabolicCylinderAt x t (2 * r)) = κ * β * (4 * r ^ 2) := by
      rw [measureReal_parabolicCylinderAt_eq_rh, hb₂, e4]
    rw [← hV2]; exact setIntegral_eq_measureReal_mul_setAverage_rh (by rw [hV2]; positivity) _
  have hY2' : ∫ z in parabolicCylinderAt x t (2 * r), euclideanSq (F z) ≤
      κ ^ 2 * β * (16 * r ^ 2) *
        ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) := by
    rw [← hY4eq]
    refine setIntegral_mono_set hY4i
      (Eventually.of_forall fun z => euclideanSq_nonneg_coords _) ?_
    refine Eventually.of_forall fun z hz => ?_
    obtain ⟨hy, hσ1, hσ2⟩ := hz
    refine ⟨show euclideanNorm (z.1 - x) < _ from lt_of_lt_of_le hy (by linarith), ?_, hσ2⟩
    rw [e16]; rw [e4] at hσ1; linarith
  have hP'0 : 0 ≤ (⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
      euclideanNorm (v.grad z) ^ p) ^ (2 / p) :=
    Real.rpow_nonneg (setAverage_nonneg_rh (measurableSet_parabolicCylinderAt x t _)
      fun z _ => Real.rpow_nonneg (euclideanNorm_nonneg' _) _) _
  have hΦ0 : 0 ≤ ⨍ z in parabolicCylinderAt x t (2 * (2 * r)), euclideanSq (F z) :=
    setAverage_nonneg_rh (measurableSet_parabolicCylinderAt x t _) fun z _ =>
      euclideanSq_nonneg_coords _
  have hD1 : ⨍ z in parabolicCylinderAt x t r, euclideanSq (v.grad z) =
      (β * r ^ 2)⁻¹ * ∫ z in parabolicCylinderAt x t r, euclideanSq (v.grad z) := by
    rw [setAverage_eq, smul_eq_mul, measureReal_parabolicCylinderAt_eq_rh, hβ]
  rw [hD1, ← hgdef]
  exact interiorReverseHolder_arith hC₁ hκ0 hβ0 hr hθ'0.le hKθ0 hθθ' hgrad hX2eq hG4 hN4 hY2'
    hP'0 hΦ0

end QSH
