import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersBackwardReverseHolder
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyers
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorReverseHolder

/-!
# Section 8.2, (8.17): the global Gehring step

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19157).

Filled gap: the book cites [7, Proposition B.2] for (8.17) and gives no proof (AKM 19159-19162:
"quite close to that of the elliptic version presented in Appendix C (cf. Theorem C.7)"). No
printed step is replaced. As in Theorem C.7, the reverse Hölder inequality for the zero extension
of `|∇v|` on every cylinder (`parabolicBackwardReverseHolder`) is fed to Gehring's lemma with an
absorbed term (`parabolicGehring_of_absorb`, with `L = 17` and `q = 2_*`).

* The backward cylinders `Q_ρ(x, s) = B_ρ(x) × (s - ρ², s]` of the reverse Hölder inequality need
  `s < t₁`. The zero extension is therefore first cut at a time `c < t₁`
  (`cutZeroExt U t₀ c`, the zero extension outside `U × (t₀, c]`), which agrees with the zero
  extension outside `U × (t₀, t₁)` on every backward cylinder with top `s ≤ c`.
* For a centered cylinder `C_r(x, t)` take `s = min (t + r²) c`. Either the cut extension vanishes
  on `C_r`, or `C_r ∩ {τ ≤ s} ⊆ Q_ρ(x, s)` and `Q_{4ρ}(x, s) ⊆ C_{17r}(x, t)` for the radius
  `ρ ∈ [2r, 4r]` of the reverse Hölder inequality; the volume ratios are at most
  `M = 2 · 17^{d+2}` (`cylinderComparisonConstant`).
* `globalParabolicGehring`: Gehring's lemma for the cut extensions, then `c ↑ t₁` by monotone
  convergence, give `∫_{U × I} |∇v|^{2+ε} ≤ C ∫_{U × I} |F|^{2+ε}` for `ε ∈ (0, δ]`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The zero extension cut at a time `c` -/

/-- The zero extension of `f` outside `U × (t₀, c]`. -/
def cutZeroExt (U : Set (Vec d)) (t₀ c : ℝ) (f : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  (U ×ˢ Ioc t₀ c).indicator f

/-- Below the time `c < t₁` the zero extensions outside `U × (t₀, t₁)` and outside
`U × (t₀, c]` agree. -/
theorem zeroExt_eq_cutZeroExt {U : Set (Vec d)} {t₀ t₁ c : ℝ} (hc : c < t₁)
    (f : Vec d × ℝ → ℝ) {z : Vec d × ℝ} (hz : z.2 ≤ c) :
    zeroExt U t₀ t₁ f z = cutZeroExt U t₀ c f z := by
  have hiff : z ∈ U ×ˢ Ioo t₀ t₁ ↔ z ∈ U ×ˢ Ioc t₀ c := by
    simp only [mem_prod, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2, hz⟩
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2, lt_of_le_of_lt hz hc⟩
  unfold zeroExt cutZeroExt
  by_cases h : z ∈ U ×ˢ Ioc t₀ c
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.1 h'))]

theorem setAverage_zeroExt_eq_cutZeroExt {U : Set (Vec d)} {t₀ t₁ c : ℝ} (hc : c < t₁)
    {Q : Set (Vec d × ℝ)} (hQ : MeasurableSet Q) (hQc : ∀ z ∈ Q, z.2 ≤ c)
    (f : Vec d × ℝ → ℝ) :
    ⨍ z in Q, zeroExt U t₀ t₁ f z = ⨍ z in Q, cutZeroExt U t₀ c f z := by
  rw [setAverage_eq, setAverage_eq,
    setIntegral_congr_fun hQ fun z hz => zeroExt_eq_cutZeroExt hc f (hQc z hz)]

theorem cutZeroExt_nonneg (U : Set (Vec d)) (t₀ c : ℝ) {f : Vec d × ℝ → ℝ}
    (hf : ∀ z, 0 ≤ f z) (z : Vec d × ℝ) : 0 ≤ cutZeroExt U t₀ c f z := by
  unfold cutZeroExt
  exact indicator_nonneg (fun w _ => hf w) z

theorem cutZeroExt_sq (U : Set (Vec d)) (t₀ c : ℝ) (f : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    cutZeroExt U t₀ c f z ^ 2 = cutZeroExt U t₀ c (fun w => f w ^ 2) z := by
  unfold cutZeroExt
  by_cases hz : z ∈ U ×ˢ Ioc t₀ c
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    ring

theorem abs_cutZeroExt_rpow (U : Set (Vec d)) (t₀ c : ℝ) {f : Vec d × ℝ → ℝ}
    (hf : ∀ z, 0 ≤ f z) {p : ℝ} (hp : p ≠ 0) (z : Vec d × ℝ) :
    |cutZeroExt U t₀ c f z| ^ p = cutZeroExt U t₀ c (fun w => f w ^ p) z := by
  unfold cutZeroExt
  by_cases hz : z ∈ U ×ˢ Ioc t₀ c
  · rw [indicator_of_mem hz, indicator_of_mem hz, abs_of_nonneg (hf z)]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, abs_zero, Real.zero_rpow hp]

theorem enorm_cutZeroExt_rpow (U : Set (Vec d)) (t₀ c : ℝ) (f : Vec d × ℝ → ℝ) {p : ℝ}
    (hp : 0 < p) :
    (fun z => ‖cutZeroExt U t₀ c f z‖ₑ ^ p) = (U ×ˢ Ioc t₀ c).indicator (fun z => ‖f z‖ₑ ^ p) := by
  funext z
  unfold cutZeroExt
  by_cases hz : z ∈ U ×ˢ Ioc t₀ c
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, enorm_zero, ENNReal.zero_rpow_of_pos hp]

/-! ## Normalized norms as averages -/

theorem spaceTimeMeanLpNorm_congr_ae_gmg {V : Set (Vec d × ℝ)} {p : ℝ≥0∞}
    {f g : Vec d × ℝ → ℝ} (h : f =ᵐ[volume] g) :
    spaceTimeMeanLpNorm V p f = spaceTimeMeanLpNorm V p g :=
  eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae h) _)

/-- `‖h‖_{L̲^s(V)} = (⨍_V H)^{1/s}` when `|h|^s = H`. -/
theorem spaceTimeMeanLpNorm_eq_ofReal_setAverage {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {s : ℝ} (hs : 0 < s) {h H : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict V)) (hH : ∀ z, |h z| ^ s = H z)
    (hint : IntegrableOn H V) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h = ENNReal.ofReal ((⨍ z in V, H z) ^ (1 / s)) := by
  have hint' : IntegrableOn (fun z => |h z| ^ s) V := by
    simp only [hH]
    exact hint
  rw [spaceTimeMeanLpNorm_eq_ofReal hV0 hVt hs hh hint']
  simp only [hH, setAverage_eq, smul_eq_mul]

/-- `‖h‖_{L̲²(V)} = (⨍_V H)^{1/2}` when `h² = H`. -/
theorem spaceTimeMeanLpNorm_two_eq_ofReal_setAverage {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {h H : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict V)) (hH : ∀ z, h z ^ 2 = H z)
    (hint : IntegrableOn H V) :
    spaceTimeMeanLpNorm V 2 h = ENNReal.ofReal ((⨍ z in V, H z) ^ (1 / (2 : ℝ))) := by
  rw [← ENNReal.ofReal_ofNat 2]
  exact spaceTimeMeanLpNorm_eq_ofReal_setAverage hV0 hVt two_pos hh
    (fun z => by rw [abs_rpow_two_eq, hH]) hint

/-- From `A ≤ θ' B + C' (P^{2/p} + Φ)` to the inequality of normalized norms
`A^{1/2} ≤ θ₀ B^{1/2} + K (P^{1/p} + Φ^{1/2})`, when `√θ' ≤ θ₀` and `√C' ≤ K`. -/
theorem ofReal_sqrt_le_of_le_reverseHolder {A B P Φ θ' C' θ₀ K p : ℝ} (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hΦ : 0 ≤ Φ) (hθ' : 0 ≤ θ') (hC' : 0 ≤ C')
    (hθ₀ : Real.sqrt θ' ≤ θ₀) (hK : Real.sqrt C' ≤ K)
    (h : A ≤ θ' * B + C' * (P ^ (2 / p) + Φ)) :
    ENNReal.ofReal (A ^ (1 / (2 : ℝ))) ≤
      ENNReal.ofReal θ₀ * ENNReal.ofReal (B ^ (1 / (2 : ℝ))) +
        ENNReal.ofReal K * (ENNReal.ofReal (P ^ (1 / p)) + ENNReal.ofReal (Φ ^ (1 / (2 : ℝ)))) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  set c := P ^ (1 / p) with hcdef
  have hc : 0 ≤ c := Real.rpow_nonneg hP _
  have hc2 : c ^ 2 = P ^ (2 / p) := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hP]
    congr 1
    push_cast
    ring
  have hθ₀0 : 0 ≤ θ₀ := (Real.sqrt_nonneg _).trans hθ₀
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK
  set α := Real.sqrt θ' * Real.sqrt B with hα
  set β := Real.sqrt C' * (c + Real.sqrt Φ) with hβ
  have hα0 : 0 ≤ α := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hβ0 : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hc (Real.sqrt_nonneg _))
  have hα2 : α ^ 2 = θ' * B := by
    rw [hα, mul_pow, Real.sq_sqrt hθ', Real.sq_sqrt hB]
  have hβ2 : β ^ 2 = C' * (c ^ 2 + 2 * (c * Real.sqrt Φ) + Φ) := by
    rw [hβ, mul_pow, Real.sq_sqrt hC', add_sq, Real.sq_sqrt hΦ]
    ring
  have hcΦ : 0 ≤ C' * (c * Real.sqrt Φ) := mul_nonneg hC' (mul_nonneg hc (Real.sqrt_nonneg _))
  have hsq : A ≤ (α + β) ^ 2 := by
    have e : (α + β) ^ 2 = α ^ 2 + 2 * (α * β) + β ^ 2 := by ring
    rw [e, hα2, hβ2]
    rw [← hc2] at h
    nlinarith [mul_nonneg hα0 hβ0]
  have hle : Real.sqrt A ≤ α + β := (Real.sqrt_le_left (add_nonneg hα0 hβ0)).2 hsq
  have hle' : α + β ≤ θ₀ * Real.sqrt B + K * (c + Real.sqrt Φ) := by
    rw [hα, hβ]
    gcongr
  calc ENNReal.ofReal (Real.sqrt A)
      ≤ ENNReal.ofReal (θ₀ * Real.sqrt B + K * (c + Real.sqrt Φ)) :=
        ENNReal.ofReal_le_ofReal (hle.trans hle')
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hθ₀0 (Real.sqrt_nonneg _))
            (mul_nonneg hK0 (add_nonneg hc (Real.sqrt_nonneg _))),
          ENNReal.ofReal_mul hθ₀0, ENNReal.ofReal_mul hK0,
          ENNReal.ofReal_add hc (Real.sqrt_nonneg _)]

/-! ## Backward and centered cylinders -/

/-- The volume ratio `M = 2 · 17^{d+2}` between the backward and the centered cylinders. -/
def cylinderComparisonConstant (d : ℕ) : ℝ := 2 * 17 ^ (d + 2)

theorem one_le_cylinderComparisonConstant (d : ℕ) : 1 ≤ cylinderComparisonConstant d := by
  unfold cylinderComparisonConstant
  have : (1 : ℝ) ≤ 17 ^ (d + 2) := one_le_pow₀ (by norm_num)
  linarith

/-- `C_r(z) ∩ {τ ≤ s} ⊆ Q_ρ(z₁, s)` for `ρ ≥ 2r` and `s ≤ z₂ + r²`. -/
theorem centeredCylinder_inter_subset_parabolicCylinderAt (z : Vec d × ℝ) {r ρ s : ℝ}
    (hr : 0 < r) (hρ : 2 * r ≤ ρ) (hs : s ≤ z.2 + r ^ 2) :
    centeredCylinder z r ∩ {w | w.2 ≤ s} ⊆ parabolicCylinderAt z.1 s ρ := by
  rintro w ⟨⟨hw1, hw2, _⟩, hw4⟩
  have hw4' : w.2 ≤ s := hw4
  have hw1' : euclideanNorm (w.1 - z.1) < r := hw1
  have hρ2 : 4 * r ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨show euclideanNorm (w.1 - z.1) < ρ by linarith, ?_, hw4'⟩
  show s - ρ ^ 2 < w.2
  linarith

/-- `Q_{4ρ}(z₁, s) ⊆ C_{17r}(z)` for `ρ ≤ 4r` and `z₂ - r² < s ≤ z₂ + r²`. -/
theorem parabolicCylinderAt_subset_centeredCylinder (z : Vec d × ℝ) {r ρ s : ℝ} (hr : 0 < r)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 4 * r) (hs1 : z.2 - r ^ 2 < s) (hs2 : s ≤ z.2 + r ^ 2) :
    parabolicCylinderAt z.1 s (4 * ρ) ⊆ centeredCylinder z (17 * r) := by
  rintro w ⟨hw1, hw2, hw3⟩
  have hw1' : euclideanNorm (w.1 - z.1) < 4 * ρ := hw1
  have hρ2 : (4 * ρ) ^ 2 ≤ 256 * r ^ 2 := by nlinarith
  have h17 : (17 * r) ^ 2 = 289 * r ^ 2 := by ring
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨show euclideanNorm (w.1 - z.1) < 17 * r by linarith, ?_, ?_⟩
  · show z.2 - (17 * r) ^ 2 < w.2
    rw [h17]
    linarith
  · show w.2 < z.2 + (17 * r) ^ 2
    rw [h17]
    linarith

/-- The average over `C_r(z)` of a nonnegative function vanishing on `C_r(z) ∩ {τ > s}` is at most
`M` times its average over `Q_ρ(z₁, s)`, `2r ≤ ρ ≤ 4r`. -/
theorem setAverage_centeredCylinder_le_parabolicCylinderAt {h : Vec d × ℝ → ℝ}
    (hh0 : ∀ w, 0 ≤ h w) (hint : Integrable h) (z : Vec d × ℝ) {r ρ s : ℝ} (hr : 0 < r)
    (hρ1 : 2 * r ≤ ρ) (hρ2 : ρ ≤ 4 * r) (hs : s ≤ z.2 + r ^ 2)
    (hzero : ∀ w ∈ centeredCylinder z r, s < w.2 → h w = 0) :
    ⨍ w in centeredCylinder z r, h w ≤
      cylinderComparisonConstant d * ⨍ w in parabolicCylinderAt z.1 s ρ, h w := by
  have hρ : 0 < ρ := by linarith
  have hCm := measurableSet_centeredCylinder z r
  have hQm := measurableSet_parabolicCylinderAt z.1 s ρ
  have hI : ∫ w in centeredCylinder z r, h w ≤ ∫ w in parabolicCylinderAt z.1 s ρ, h w := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := centeredCylinder z r ∩ {w | w.2 ≤ s})
      hCm inter_subset_left ?_]
    · exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun w => hh0 w)
        (Eventually.of_forall (centeredCylinder_inter_subset_parabolicCylinderAt z hr hρ1 hs))
    · rintro w ⟨hw1, hw2⟩
      exact hzero w hw1 (lt_of_not_ge fun h' => hw2 ⟨hw1, h'⟩)
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hC : volume.real (centeredCylinder z r) = r ^ d * ω * (2 * r ^ 2) :=
    volume_real_centeredCylinder z hr
  have hQ : volume.real (parabolicCylinderAt z.1 s ρ) = ρ ^ d * ω * ρ ^ 2 := by
    rw [measureReal_parabolicCylinderAt_eq_rh, volume_real_ball_eq_unit _ hρ]
  have hCpos : 0 < volume.real (centeredCylinder z r) := by rw [hC]; positivity
  have hQpos : 0 < volume.real (parabolicCylinderAt z.1 s ρ) := by rw [hQ]; positivity
  have hvol : volume.real (parabolicCylinderAt z.1 s ρ) ≤
      volume.real (centeredCylinder z r) * cylinderComparisonConstant d := by
    have hρd : ρ ^ d ≤ 17 ^ d * r ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hρ.le (by linarith) d
    have hρ2' : ρ ^ 2 ≤ 17 ^ 2 * r ^ 2 := by nlinarith
    have hm := mul_le_mul hρd hρ2' (by positivity) (by positivity)
    have hX : 0 ≤ 17 ^ d * r ^ d * (17 ^ 2 * r ^ 2) * ω := by positivity
    rw [hQ, hC]
    unfold cylinderComparisonConstant
    calc ρ ^ d * ω * ρ ^ 2 = ρ ^ d * ρ ^ 2 * ω := by ring
      _ ≤ 17 ^ d * r ^ d * (17 ^ 2 * r ^ 2) * ω := mul_le_mul_of_nonneg_right hm hω.le
      _ ≤ 4 * (17 ^ d * r ^ d * (17 ^ 2 * r ^ 2) * ω) := by linarith
      _ = r ^ d * ω * (2 * r ^ 2) * (2 * 17 ^ (d + 2)) := by ring
  have hY : 0 ≤ ∫ w in parabolicCylinderAt z.1 s ρ, h w := setIntegral_nonneg hQm fun w _ => hh0 w
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real (centeredCylinder z r))⁻¹ * ∫ w in centeredCylinder z r, h w
      ≤ (volume.real (centeredCylinder z r))⁻¹ * ∫ w in parabolicCylinderAt z.1 s ρ, h w :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hCpos.le)
    _ ≤ cylinderComparisonConstant d * (volume.real (parabolicCylinderAt z.1 s ρ))⁻¹ *
          ∫ w in parabolicCylinderAt z.1 s ρ, h w := by
        refine mul_le_mul_of_nonneg_right ?_ hY
        rw [← div_eq_mul_inv, le_div_iff₀ hQpos, inv_mul_le_iff₀ hCpos]
        exact hvol
    _ = _ := by ring

/-- The average over `Q_{4ρ}(z₁, s)` of a nonnegative function is at most `M` times its average
over `C_{17r}(z)`, `2r ≤ ρ ≤ 4r`, `z₂ - r² < s ≤ z₂ + r²`. -/
theorem setAverage_parabolicCylinderAt_le_centeredCylinder {h : Vec d × ℝ → ℝ}
    (hh0 : ∀ w, 0 ≤ h w) (hint : Integrable h) (z : Vec d × ℝ) {r ρ s : ℝ} (hr : 0 < r)
    (hρ1 : 2 * r ≤ ρ) (hρ2 : ρ ≤ 4 * r) (hs1 : z.2 - r ^ 2 < s) (hs2 : s ≤ z.2 + r ^ 2) :
    ⨍ w in parabolicCylinderAt z.1 s (4 * ρ), h w ≤
      cylinderComparisonConstant d * ⨍ w in centeredCylinder z (17 * r), h w := by
  have hρ : 0 < ρ := by linarith
  have hsub := parabolicCylinderAt_subset_centeredCylinder z hr hρ.le hρ2 hs1 hs2
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hQ : volume.real (parabolicCylinderAt z.1 s (4 * ρ)) = (4 * ρ) ^ d * ω * (4 * ρ) ^ 2 := by
    rw [measureReal_parabolicCylinderAt_eq_rh, volume_real_ball_eq_unit _ (by positivity)]
  have hQpos : 0 < volume.real (parabolicCylinderAt z.1 s (4 * ρ)) := by rw [hQ]; positivity
  have h := setAverage_le_mul_setAverage_of_subset_spaceTime hsub hQpos
    (volume_centeredCylinder_ne_top z (by positivity)) hh0 hint.integrableOn
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (setAverage_nonneg_brh hh0))
  rw [div_le_iff₀ hQpos, volume_real_centeredCylinder z (by positivity), hQ]
  have h1 : r ^ d ≤ (4 * ρ) ^ d := pow_le_pow_left₀ hr.le (by linarith) d
  have h2 : r ^ 2 ≤ (4 * ρ) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
  have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
  unfold cylinderComparisonConstant
  calc (17 * r) ^ d * ω * (2 * (17 * r) ^ 2)
      = 2 * (17 ^ d * 17 ^ 2) * ω * (r ^ d * r ^ 2) := by ring
    _ ≤ 2 * (17 ^ d * 17 ^ 2) * ω * ((4 * ρ) ^ d * (4 * ρ) ^ 2) := by gcongr
    _ = 2 * 17 ^ (d + 2) * ((4 * ρ) ^ d * ω * (4 * ρ) ^ 2) := by ring

/-- **The reverse Hölder inequality on centered cylinders** for the extensions cut at `c < t₁`,
from the reverse Hölder inequality on backward cylinders (in the form of
`parabolicBackwardReverseHolder`): with `M = cylinderComparisonConstant d`,
`⨍_{C_r} G_c ≤ M²θ ⨍_{C_{17r}} G_c + M³C_θ ((⨍_{C_{17r}} P_c)^{2/p} + ⨍_{C_{17r}} Φ_c)`.
Filled gap: a step of (8.17), which the book cites (AKM 19150-19162); route of Theorem C.7. -/
theorem centeredReverseHolder_of_backward {U : Set (Vec d)} {t₀ t₁ c θ Cθ p : ℝ} (hc : c < t₁)
    (hθ : 0 ≤ θ) (hCθ : 0 ≤ Cθ) (hp : 1 ≤ p) {G P Φ : Vec d × ℝ → ℝ} (hG0 : ∀ z, 0 ≤ G z)
    (hP0 : ∀ z, 0 ≤ P z) (hΦ0 : ∀ z, 0 ≤ Φ z) (hGi : Integrable (cutZeroExt U t₀ c G))
    (hPi : Integrable (cutZeroExt U t₀ c P)) (hΦi : Integrable (cutZeroExt U t₀ c Φ))
    (hRH : ∀ (x : Vec d) (s r : ℝ), 0 < r → s < t₁ → ∃ ρ : ℝ, 2 * r ≤ ρ ∧ ρ ≤ 4 * r ∧
      ⨍ z in parabolicCylinderAt x s ρ, zeroExt U t₀ t₁ G z ≤
        θ * (⨍ z in parabolicCylinderAt x s (4 * ρ), zeroExt U t₀ t₁ G z) +
        Cθ * ((⨍ z in parabolicCylinderAt x s (4 * ρ), zeroExt U t₀ t₁ P z) ^ (2 / p) +
          ⨍ z in parabolicCylinderAt x s (4 * ρ), zeroExt U t₀ t₁ Φ z))
    (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ w in centeredCylinder z r, cutZeroExt U t₀ c G w ≤
      cylinderComparisonConstant d ^ 2 * θ *
          (⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c G w) +
        cylinderComparisonConstant d ^ 3 * Cθ *
          ((⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c P w) ^ (2 / p) +
            ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c Φ w) := by
  set M := cylinderComparisonConstant d with hMdef
  have hM1 : 1 ≤ M := one_le_cylinderComparisonConstant d
  have hM0 : 0 ≤ M := by linarith
  have hcG := cutZeroExt_nonneg U t₀ c hG0
  have hcP := cutZeroExt_nonneg U t₀ c hP0
  have hcΦ := cutZeroExt_nonneg U t₀ c hΦ0
  have hA0 : 0 ≤ ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c G w :=
    setAverage_nonneg_brh hcG
  have hP'0 : 0 ≤ ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c P w :=
    setAverage_nonneg_brh hcP
  have hB0 : 0 ≤ ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c Φ w :=
    setAverage_nonneg_brh hcΦ
  have hRHS0 : 0 ≤ M ^ 2 * θ * (⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c G w) +
      M ^ 3 * Cθ * ((⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c P w) ^ (2 / p) +
        ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c Φ w) := by
    have := Real.rpow_nonneg hP'0 (2 / p)
    positivity
  set s := min (z.2 + r ^ 2) c with hsdef
  by_cases hs : s ≤ z.2 - r ^ 2
  · -- the cut extension vanishes on `C_r`
    have hcs : c ≤ z.2 - r ^ 2 := by
      have hr2 : 0 < r ^ 2 := by positivity
      rcases min_choice (z.2 + r ^ 2) c with h | h
      · rw [hsdef, h] at hs; linarith
      · rw [hsdef, h] at hs; exact hs
    have h0 : ⨍ w in centeredCylinder z r, cutZeroExt U t₀ c G w = 0 := by
      rw [setAverage_eq, setIntegral_congr_fun (measurableSet_centeredCylinder z r)
        (g := fun _ => (0 : ℝ)) ?_, integral_zero, smul_zero]
      intro w hw
      have hw2 : z.2 - r ^ 2 < w.2 := hw.2.1
      unfold cutZeroExt
      exact indicator_of_notMem (fun h' => by linarith [h'.2.2]) _
    rw [h0]
    exact hRHS0
  · replace hs : z.2 - r ^ 2 < s := lt_of_not_ge hs
    have hs1 : s ≤ z.2 + r ^ 2 := min_le_left _ _
    have hsc : s ≤ c := min_le_right _ _
    obtain ⟨ρ, hρ1, hρ2, hρ⟩ := hRH z.1 s r hr (lt_of_le_of_lt hsc hc)
    have hQc : ∀ R, ∀ w ∈ parabolicCylinderAt z.1 s R, w.2 ≤ c :=
      fun R w hw => hw.2.2.trans hsc
    rw [setAverage_zeroExt_eq_cutZeroExt hc (measurableSet_parabolicCylinderAt _ _ _) (hQc _),
      setAverage_zeroExt_eq_cutZeroExt hc (measurableSet_parabolicCylinderAt _ _ _) (hQc _),
      setAverage_zeroExt_eq_cutZeroExt hc (measurableSet_parabolicCylinderAt _ _ _) (hQc _),
      setAverage_zeroExt_eq_cutZeroExt hc (measurableSet_parabolicCylinderAt _ _ _) (hQc _)]
      at hρ
    have h1 := setAverage_centeredCylinder_le_parabolicCylinderAt hcG hGi z hr hρ1 hρ2 hs1
      (fun w hw hsw => by
        have hcw : c < w.2 := by
          have hw3 : w.2 < z.2 + r ^ 2 := hw.2.2
          rcases min_choice (z.2 + r ^ 2) c with h | h
          · rw [hsdef, h] at hsw; linarith
          · rw [hsdef, h] at hsw; exact hsw
        unfold cutZeroExt
        exact indicator_of_notMem (fun h' => by linarith [h'.2.2]) _)
    have h2G := setAverage_parabolicCylinderAt_le_centeredCylinder hcG hGi z hr hρ1 hρ2 hs hs1
    have h2P := setAverage_parabolicCylinderAt_le_centeredCylinder hcP hPi z hr hρ1 hρ2 hs hs1
    have h2Φ := setAverage_parabolicCylinderAt_le_centeredCylinder hcΦ hΦi z hr hρ1 hρ2 hs hs1
    set A' := ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c G w
    set P' := ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c P w
    set B' := ⨍ w in centeredCylinder z (17 * r), cutZeroExt U t₀ c Φ w
    have hp0 : 0 < p := by linarith
    have hP4 : 0 ≤ ⨍ w in parabolicCylinderAt z.1 s (4 * ρ), cutZeroExt U t₀ c P w :=
      setAverage_nonneg_brh hcP
    have h2P' : (⨍ w in parabolicCylinderAt z.1 s (4 * ρ), cutZeroExt U t₀ c P w) ^ (2 / p) ≤
        M ^ 2 * P' ^ (2 / p) := by
      calc (⨍ w in parabolicCylinderAt z.1 s (4 * ρ), cutZeroExt U t₀ c P w) ^ (2 / p)
          ≤ (M * P') ^ (2 / p) := Real.rpow_le_rpow hP4 h2P (by positivity)
        _ = M ^ (2 / p) * P' ^ (2 / p) := Real.mul_rpow hM0 hP'0
        _ ≤ M ^ 2 * P' ^ (2 / p) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP'0 _)
            have h2p : 2 / p ≤ 2 := by
              rw [div_le_iff₀ hp0]; linarith
            calc M ^ (2 / p) ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 h2p
              _ = M ^ 2 := Real.rpow_two M
    have hPp0 : 0 ≤ P' ^ (2 / p) := Real.rpow_nonneg hP'0 _
    have hstep : ⨍ w in centeredCylinder z r, cutZeroExt U t₀ c G w ≤
        M * (θ * (M * A') + Cθ * (M ^ 2 * P' ^ (2 / p) + M * B')) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (hρ.trans ?_) hM0)
      gcongr
    have hfin : M * (θ * (M * A') + Cθ * (M ^ 2 * P' ^ (2 / p) + M * B')) ≤
        M ^ 2 * θ * A' + M ^ 3 * Cθ * (P' ^ (2 / p) + B') := by
      have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
      have hX : M ^ 2 * (Cθ * B') ≤ M ^ 3 * (Cθ * B') :=
        mul_le_mul_of_nonneg_right hM23 (mul_nonneg hCθ hB0)
      have e : M * (θ * (M * A') + Cθ * (M ^ 2 * P' ^ (2 / p) + M * B')) =
          M ^ 2 * θ * A' + M ^ 3 * Cθ * P' ^ (2 / p) + M ^ 2 * (Cθ * B') := by ring
      rw [e]
      nlinarith
    exact hstep.trans hfin

/-! ## Gehring's lemma and the exhaustion in time -/

/-- **The global Gehring step** for (8.17) (`d ≥ 2`). Let `U` be open with `|U| < ∞` and exterior
density `a > 0` (`a |B_{2r}(x)| ≤ |B_{2r}(x) \ U|` whenever `B_r(x) ⊄ U`), `I = (t₀, t₁)`, `ā`
constant and symmetric with `Id ≤ ā ≤ Λ Id`, and `v ∈ H¹_par,⊔(I × U)` with
`∂ₜv = ∇·(ā∇v + F)`, `F ∈ L²`. There are `δ > 0` and `C > 0`, depending only on `d, Λ, a`, with
`∫_{U × I} |∇v|^{2+ε} ≤ C ∫_{U × I} |F|^{2+ε}` for every `ε ∈ (0, δ]`.

Filled gap (AKM 19150-19162; the route of Theorem C.7): the reverse Hölder inequality on every
backward cylinder (`parabolicBackwardReverseHolder`) gives it on every centered cylinder for the
extensions cut at `c < t₁` (`centeredReverseHolder_of_backward`), Gehring's lemma with an absorbed
term (`parabolicGehring_of_absorb`, `L = 17`, `q = 2_*`) gives the bound on `U × (t₀, c]`, and
`c ↑ t₁` by monotone convergence. -/
theorem globalParabolicGehring (hd : 2 ≤ d) (Λ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ⊤ →
    (∀ (x : Vec d) (r : ℝ), 0 < r → ¬ ball x r ⊆ U →
      a * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U)) →
    ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∫⁻ z in U ×ˢ Ioo t₀ t₁, ‖euclideanNorm (v.grad z)‖ₑ ^ (2 + ε) ≤
        ENNReal.ofReal C * ∫⁻ z in U ×ˢ Ioo t₀ t₁, ‖euclideanNorm (F z)‖ₑ ^ (2 + ε) := by
  set M := cylinderComparisonConstant d with hMdef
  have hM1 : 1 ≤ M := one_le_cylinderComparisonConstant d
  have hM0 : 0 < M := by linarith
  obtain ⟨θ₀, hθ₀, hGeh⟩ := parabolicGehring_of_absorb (d := d) (L := 17) (by norm_num)
  set θ := θ₀ ^ 2 / M ^ 2 with hθdef
  have hθ : 0 < θ := by positivity
  obtain ⟨Cθ, hCθ, hRH⟩ := parabolicBackwardReverseHolder hd Λ hθ ha
  set p := lowerSobolevExponent d with hpdef
  have hp1 : 1 ≤ p := one_le_lowerSobolevExponent d
  have hp2 : p < 2 := lowerSobolevExponent_lt_two d
  have hp0 : 0 < p := by linarith
  set K := max 1 (Real.sqrt (M ^ 3 * Cθ)) with hKdef
  obtain ⟨δ, C, hδ, -, hC, hG⟩ := hGeh (q := p) (K := K) hp1 hp2 (le_max_left _ _)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro U hU hUt hden t₀ t₁ ht aBar hsym hā v F hF hv hsol ε hε hεδ
  have hε2 : (0 : ℝ) < 2 + ε := by linarith
  set Ω := U ×ˢ Ioo t₀ t₁ with hΩdef
  have hΩt : volume Ω ≠ ⊤ := by
    rw [hΩdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have hgradΩ : MemLp (fun z => euclideanNorm (v.grad z)) 2 (volume.restrict Ω) :=
    memLp_euclideanNorm_of_coord_any v.gradMemL2
  have hFΩ : MemLp (fun z => euclideanNorm (F z)) 2 (volume.restrict Ω) :=
    memLp_euclideanNorm_of_coord_any hF
  have hGΩ : IntegrableOn (fun z => euclideanSq (v.grad z)) Ω :=
    integrableOn_euclideanSq_of_memLp_brh v.gradMemL2
  have hΦΩ : IntegrableOn (fun z => euclideanSq (F z)) Ω := integrableOn_euclideanSq_of_memLp_brh hF
  have hPΩ : IntegrableOn (fun z => euclideanNorm (v.grad z) ^ p) Ω := by
    have h := integrableOn_abs_rpow_of_memLp_two hΩt hgradΩ hp0 hp2.le
    simpa only [abs_euclideanNorm_rh] using h
  have hRHv := hRH U hU hUt hden t₀ t₁ ht aBar hsym hā v F hF hv hsol
  -- the bound on `U × (t₀, c]`
  have key : ∀ c : ℝ, c < t₁ →
      ∫⁻ z in U ×ˢ Ioc t₀ c, ‖euclideanNorm (v.grad z)‖ₑ ^ (2 + ε) ≤
        ENNReal.ofReal C * ∫⁻ z in Ω, ‖euclideanNorm (F z)‖ₑ ^ (2 + ε) := by
    intro c hc
    have hΩc : MeasurableSet (U ×ˢ Ioc t₀ c) := hU.measurableSet.prod measurableSet_Ioc
    have hΩcΩ : U ×ˢ Ioc t₀ c ⊆ Ω :=
      prod_mono subset_rfl fun t ht' => ⟨ht'.1, lt_of_le_of_lt ht'.2 hc⟩
    have hres : volume.restrict (U ×ˢ Ioc t₀ c) ≤ volume.restrict Ω :=
      Measure.restrict_mono hΩcΩ le_rfl
    set g := cutZeroExt U t₀ c (fun z => euclideanNorm (v.grad z)) with hgdef
    set f := cutZeroExt U t₀ c (fun z => euclideanNorm (F z)) with hfdef
    have hgL2 : MemLp g 2 volume :=
      (memLp_indicator_iff_restrict hΩc).2 (hgradΩ.mono_measure hres)
    have hfL2 : MemLp f 2 volume :=
      (memLp_indicator_iff_restrict hΩc).2 (hFΩ.mono_measure hres)
    have hGi : Integrable (cutZeroExt U t₀ c fun z => euclideanSq (v.grad z)) :=
      (integrable_indicator_iff hΩc).2 (hGΩ.mono_set hΩcΩ)
    have hPi : Integrable (cutZeroExt U t₀ c fun z => euclideanNorm (v.grad z) ^ p) :=
      (integrable_indicator_iff hΩc).2 (hPΩ.mono_set hΩcΩ)
    have hΦi : Integrable (cutZeroExt U t₀ c fun z => euclideanSq (F z)) :=
      (integrable_indicator_iff hΩc).2 (hΦΩ.mono_set hΩcΩ)
    have hgsq : ∀ z, g z ^ 2 = cutZeroExt U t₀ c (fun z => euclideanSq (v.grad z)) z := by
      intro z
      rw [hgdef, cutZeroExt_sq]
      congr 1
      funext w
      exact Real.sq_sqrt (euclideanSq_nonneg_coords _)
    have hfsq : ∀ z, f z ^ 2 = cutZeroExt U t₀ c (fun z => euclideanSq (F z)) z := by
      intro z
      rw [hfdef, cutZeroExt_sq]
      congr 1
      funext w
      exact Real.sq_sqrt (euclideanSq_nonneg_coords _)
    have hgp : ∀ z, |g z| ^ p = cutZeroExt U t₀ c (fun z => euclideanNorm (v.grad z) ^ p) z :=
      abs_cutZeroExt_rpow U t₀ c (fun z => euclideanNorm_nonneg_rh _) hp0.ne'
    -- the reverse Hölder inequality on every centered cylinder
    have hRHc : ∀ (z : Vec d × ℝ) (r : ℝ), 0 < r →
        spaceTimeMeanLpNorm (centeredCylinder z r) 2 g ≤
          ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (centeredCylinder z (17 * r)) 2 g +
          ENNReal.ofReal K *
            (spaceTimeMeanLpNorm (centeredCylinder z (17 * r)) (ENNReal.ofReal p) g +
              spaceTimeMeanLpNorm (centeredCylinder z (17 * r)) 2 f) := by
      intro z r hr
      have h17 : 0 < 17 * r := by positivity
      have hreal := centeredReverseHolder_of_backward hc hθ.le hCθ.le hp1
        (fun z => euclideanSq_nonneg_coords (v.grad z))
        (fun z => Real.rpow_nonneg (euclideanNorm_nonneg_rh _) _)
        (fun z => euclideanSq_nonneg_coords (F z)) hGi hPi hΦi hRHv z hr
      rw [spaceTimeMeanLpNorm_two_eq_ofReal_setAverage (volume_centeredCylinder_ne_zero z hr)
          (volume_centeredCylinder_ne_top z hr) hgL2.aestronglyMeasurable.restrict hgsq
          hGi.integrableOn,
        spaceTimeMeanLpNorm_two_eq_ofReal_setAverage (volume_centeredCylinder_ne_zero z h17)
          (volume_centeredCylinder_ne_top z h17) hgL2.aestronglyMeasurable.restrict hgsq
          hGi.integrableOn,
        spaceTimeMeanLpNorm_eq_ofReal_setAverage (volume_centeredCylinder_ne_zero z h17)
          (volume_centeredCylinder_ne_top z h17) hp0 hgL2.aestronglyMeasurable.restrict hgp
          hPi.integrableOn,
        spaceTimeMeanLpNorm_two_eq_ofReal_setAverage (volume_centeredCylinder_ne_zero z h17)
          (volume_centeredCylinder_ne_top z h17) hfL2.aestronglyMeasurable.restrict hfsq
          hΦi.integrableOn]
      have hθ₀' : Real.sqrt (M ^ 2 * θ) ≤ θ₀ := by
        have e : M ^ 2 * θ = θ₀ ^ 2 := by
          rw [hθdef]
          field_simp
        rw [e, Real.sqrt_sq hθ₀.le]
      exact ofReal_sqrt_le_of_le_reverseHolder
        (setAverage_nonneg_brh (cutZeroExt_nonneg U t₀ c fun z => euclideanSq_nonneg_coords _))
        (setAverage_nonneg_brh (cutZeroExt_nonneg U t₀ c
          fun z => Real.rpow_nonneg (euclideanNorm_nonneg_rh _) _))
        (setAverage_nonneg_brh (cutZeroExt_nonneg U t₀ c fun z => euclideanSq_nonneg_coords _))
        (by positivity) (by positivity) hθ₀' (le_max_right _ _) hreal
    -- measurable versions
    set g' := hgL2.aestronglyMeasurable.mk g with hg'def
    set f' := hfL2.aestronglyMeasurable.mk f with hf'def
    have hgg' : g =ᵐ[volume] g' := hgL2.aestronglyMeasurable.ae_eq_mk
    have hff' : f =ᵐ[volume] f' := hfL2.aestronglyMeasurable.ae_eq_mk
    have hg'm : Measurable g' := hgL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf'm : Measurable f' := hfL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgehr := hG f' g' hf'm hg'm (hgL2.ae_eq hgg') (fun z r hr => by
      rw [← spaceTimeMeanLpNorm_congr_ae_gmg hgg', ← spaceTimeMeanLpNorm_congr_ae_gmg hgg',
        ← spaceTimeMeanLpNorm_congr_ae_gmg hgg', ← spaceTimeMeanLpNorm_congr_ae_gmg hff']
      exact hRHc z r hr) ε hε hεδ
    have hgl : ∫⁻ x, ‖g' x‖ₑ ^ (2 + ε) = ∫⁻ x, ‖g x‖ₑ ^ (2 + ε) :=
      lintegral_congr_ae (hgg'.mono fun x hx => by dsimp only; rw [hx])
    have hfl : ∫⁻ x, ‖f' x‖ₑ ^ (2 + ε) = ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) :=
      lintegral_congr_ae (hff'.mono fun x hx => by dsimp only; rw [hx])
    rw [hgl, hfl, hgdef, hfdef, enorm_cutZeroExt_rpow U t₀ c _ hε2,
      enorm_cutZeroExt_rpow U t₀ c _ hε2, lintegral_indicator hΩc, lintegral_indicator hΩc]
      at hgehr
    exact hgehr.trans (mul_le_mul_of_nonneg_left (lintegral_mono_set hΩcΩ) (by positivity))
  -- the exhaustion `c ↑ t₁`
  set cn : ℕ → ℝ := fun n => t₁ - (t₁ - t₀) / ((n : ℝ) + 2) with hcndef
  have hcn_lt : ∀ n, cn n < t₁ := fun n => by
    have : 0 < (t₁ - t₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    simp only [hcndef]
    linarith
  have hmono : Monotone fun n : ℕ => U ×ˢ Ioc t₀ (cn n) := by
    intro m n hmn
    refine prod_mono subset_rfl (Ioc_subset_Ioc_right ?_)
    simp only [hcndef]
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have : (t₁ - t₀) / ((n : ℝ) + 2) ≤ (t₁ - t₀) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hmn'
    linarith
  have hunion : Ω = ⋃ n : ℕ, U ×ˢ Ioc t₀ (cn n) := by
    ext ⟨x, t⟩
    simp only [hΩdef, mem_iUnion, mem_prod, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨hx, h0, h1⟩
      obtain ⟨N, hN⟩ := exists_nat_gt ((t₁ - t₀) / (t₁ - t))
      refine ⟨N, hx, h0, ?_⟩
      simp only [hcndef]
      have hpos : 0 < t₁ - t := by linarith
      have hN2 : (t₁ - t₀) / (t₁ - t) < (N : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hpos] at hN2
      have : (t₁ - t₀) / ((N : ℝ) + 2) ≤ t₁ - t := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · rintro ⟨n, hx, h0, h1⟩
      exact ⟨hx, h0, lt_of_le_of_lt h1 (hcn_lt n)⟩
  calc ∫⁻ z in Ω, ‖euclideanNorm (v.grad z)‖ₑ ^ (2 + ε)
      = ∫⁻ z in ⋃ n : ℕ, U ×ˢ Ioc t₀ (cn n), ‖euclideanNorm (v.grad z)‖ₑ ^ (2 + ε) := by
        rw [← hunion]
    _ = ⨆ n : ℕ, ∫⁻ z in U ×ˢ Ioc t₀ (cn n), ‖euclideanNorm (v.grad z)‖ₑ ^ (2 + ε) :=
        setLIntegral_iUnion_of_directed _ hmono.directed_le
    _ ≤ _ := iSup_le fun n => key (cn n) (hcn_lt n)

end QSH
