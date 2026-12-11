import QuantitativeStochasticHomogenization.Ch08.Sec03.LocalParabolicGehringIntegration
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorReverseHolder
import QuantitativeStochasticHomogenization.Ch08.Sec03.ParabolicTimeShift
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicMeyers

/-!
# The interior parabolic Meyers estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3: `interior_parabolic_meyers_divergence_statement`, the parabolic form of Theorem C.1
used in the proof of Theorem 8.7 (see `InteriorParabolicMeyers.lean`).

The route is that of Theorem C.1: the reverse Hölder inequality with an absorbed term
(`parabolicInteriorReverseHolder_truncated`) and the Gehring lemma (`localParabolicGehring`,
Lemma C.4 with Lemma C.6 on cylinders), with `L = 5` and `q = lowerSobolevExponent d`.

Filled gap: the print applies the Gehring lemma on `Q_r` itself, whose top `t = 0` is open for a
solution on `(-r², 0)`. The reverse Hölder inequality near the top time needs the solution on a
time interval containing `0`. So the solution is translated in time by `h > 0`
(`parH1TimeShift`, `v(x, t) = u(x, t - h)` on `(-r² + h, h)`), the Gehring lemma is applied to `v`
on `Q_R`, `R² = r² - h`, and `h → 0` (monotone convergence on the cylinders
`B_{R/2} × (-r²/4, -h]`, which exhaust `Q_{r/2}` up to the null set `{t = 0}`). The constant is
`C₀ 2^{d+2}`, where `C₀` is the Gehring constant and `2^{d+2}` bounds `|Q_r| / |Q_R|` for `h ≤ r²/2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH.InteriorMeyers

variable {d : ℕ}

/-! ## Normalized norms -/

theorem isOpen_ball_im (z : Vec d) (T : ℝ) : IsOpen (ball z T) :=
  isOpen_lt (euclideanNorm_continuous.comp (continuous_id.sub continuous_const)) continuous_const

theorem meanNorm_eq_of_aesm {V : Set (Vec d × ℝ)} {s : ℝ} (hs : 0 < s) {h : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict V)) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h =
      ((volume V)⁻¹ * ∫⁻ x in V, ‖h x‖ₑ ^ s) ^ (1 / s) := by
  rw [spaceTimeMeanLpNorm, eLpNorm_eq_eLpNorm' (by simpa using hs) ENNReal.ofReal_ne_top
    (hh.smul_measure _), eLpNorm', lintegral_smul_measure, ENNReal.toReal_ofReal hs.le,
    smul_eq_mul]

theorem meanNorm_two_eq_of_aesm {V : Set (Vec d × ℝ)} {h : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict V)) :
    spaceTimeMeanLpNorm V 2 h = ((volume V)⁻¹ * ∫⁻ x in V, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [← meanNorm_eq_of_aesm two_pos hh, ENNReal.ofReal_ofNat]

theorem meanNorm_congr_of_subset {V S : Set (Vec d × ℝ)} (hVS : V ⊆ S) {p : ℝ≥0∞}
    {f g : Vec d × ℝ → ℝ} (h : f =ᵐ[volume.restrict S] g) :
    spaceTimeMeanLpNorm V p f = spaceTimeMeanLpNorm V p g := by
  unfold spaceTimeMeanLpNorm
  exact eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset hVS h) _)

/-- `(a X)^{1/s} ≤ a X^{1/s}` for `a ≥ 1`, `s ≥ 1`. -/
theorem rpow_ofReal_mul_le {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) (X : ℝ≥0∞) :
    (ENNReal.ofReal a * X) ^ (1 / s) ≤ ENNReal.ofReal a * X ^ (1 / s) := by
  have hs0 : 0 < s := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc a ^ (1 / s) ≤ a ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha (by rw [div_le_one hs0]; exact hs)
    _ = a := Real.rpow_one a

/-! ## The geometry of the truncated cylinders -/

theorem geom_of_truncated_subset {R ρ : ℝ} {z : Vec d × ℝ} (hρ : 0 < ρ) (hz : z.2 ≤ 0)
    (hsub : LocalGehring.truncatedCylinder z (5 * ρ) ⊆ parabolicCylinder d R) :
    ball z.1 (5 * ρ) ⊆ ball (0 : Vec d) R ∧
      Ioc (z.2 - (5 * ρ) ^ 2) (min (z.2 + (5 * ρ) ^ 2) 0) ⊆ Ioc (-R ^ 2) 0 := by
  have h5 : (0 : ℝ) < 5 * ρ := by positivity
  have hs : 0 < (5 * ρ) ^ 2 := by positivity
  have hzmem : z ∈ LocalGehring.truncatedCylinder z (5 * ρ) :=
    ⟨mem_centeredCylinder_self z h5, hz⟩
  refine ⟨fun y hy => ?_, fun t ht => ?_⟩
  · have hmem : (y, z.2) ∈ LocalGehring.truncatedCylinder z (5 * ρ) :=
      ⟨⟨hy, show z.2 - (5 * ρ) ^ 2 < z.2 by linarith,
        show z.2 < z.2 + (5 * ρ) ^ 2 by linarith⟩, hz⟩
    exact (hsub hmem).1
  · have ht0 : t ≤ 0 := ht.2.trans (min_le_right _ _)
    refine ⟨?_, ht0⟩
    by_cases htz : t ≤ z.2
    · have hmem : (z.1, t) ∈ LocalGehring.truncatedCylinder z (5 * ρ) :=
        ⟨⟨mem_ball_self_of_pos z.1 h5, show z.2 - (5 * ρ) ^ 2 < t from ht.1,
          show t < z.2 + (5 * ρ) ^ 2 by linarith⟩, ht0⟩
      exact (hsub hmem).2.1
    · have := (hsub hzmem).2.1
      have h' : -R ^ 2 < z.2 := this
      linarith

/-! ## The two inputs -/

/-- The reverse Hölder inequality with the absorbed term `θ₀` and the constant `K` on the
truncated cylinders (the conclusion of `parabolicInteriorReverseHolder_truncated`). -/
def RHInput (d : ℕ) (Λ θ₀ K : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ), IsOpen U → I.OrdConnected →
    ∀ (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I))) →
    IsParabolicSolution a U I u F →
    ∀ (z : Vec d × ℝ) (r : ℝ), 0 < r → z.2 ≤ 0 → ball z.1 (5 * r) ⊆ U →
    Ioc (z.2 - (5 * r) ^ 2) (min (z.2 + (5 * r) ^ 2) 0) ⊆ I →
    spaceTimeMeanLpNorm (centeredCylinder z r ∩ {w | w.2 ≤ 0}) 2
        (fun w => euclideanNorm (u.grad w)) ≤
      ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0}) 2
        (fun w => euclideanNorm (u.grad w)) +
      ENNReal.ofReal K *
        (spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0})
            (ENNReal.ofReal (lowerSobolevExponent d)) (fun w => euclideanNorm (u.grad w)) +
          spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0}) 2
            (fun w => euclideanNorm (F w)))

/-- The local Gehring lemma with `L = 5`, `q = lowerSobolevExponent d` and the constants
`θ₀, K, δ, C₀` (the conclusion of `localParabolicGehring`). -/
def GehringInput (d : ℕ) (θ₀ K δ C₀ : ℝ) : Prop :=
  ∀ (p R : ℝ), 2 < p → 0 < R →
    ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g → MemLp g 2 volume →
    MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder d R)) →
    LocalGehring.IsTruncatedReverseHolder R θ₀ (lowerSobolevExponent d) K 5 f g →
    spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (min (2 + δ) p)) g ≤
      ENNReal.ofReal C₀ * (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g +
        spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (min (2 + δ) p)) f)

/-! ## The Gehring lemma on `Q_R` for a solution on a larger cylinder -/

/-- **The Gehring step**: for a solution `v` of `∂ₜv - ∇·(a∇v) = ∇·G` in `U × J` with
`Q_R ⊆ U × J`, the reverse Hölder inequality gives the hypothesis of the local Gehring
lemma on the truncated cylinders inside `Q_R`, and the Gehring lemma gives the estimate on
`Q_{R/2}`. -/
theorem gehring_on_cylinder {Λ θ₀ K δ C₀ : ℝ}
    (hK : RHInput d Λ θ₀ K) (hG : GehringInput d θ₀ K δ C₀)
    (a : CoefficientField d Λ) {U : Set (Vec d)} {J : Set ℝ} (hU : IsOpen U)
    (hJ : J.OrdConnected) {p R : ℝ} (hp : 2 < p) (hR : 0 < R) (hRU : ball (0 : Vec d) R ⊆ U)
    (hRJ : Ioc (-R ^ 2) 0 ⊆ J) (v : PDE.ParH1Function U J) (G : Vec d × ℝ → Vec d)
    (hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ J)))
    (hGp : ∀ i, MemLp (fun z => G z i) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d R)))
    (hsol : IsParabolicSolution a U J v G) :
    spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (min (2 + δ) p))
        (fun z => euclideanNorm (v.grad z)) ≤
      ENNReal.ofReal C₀ *
        (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 (fun z => euclideanNorm (v.grad z)) +
          spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (min (2 + δ) p))
            (fun z => euclideanNorm (G z))) := by
  have hQm : MeasurableSet (parabolicCylinder d R) :=
    (isOpen_ball_im (0 : Vec d) R).measurableSet.prod measurableSet_Ioc
  have hsubQ : parabolicCylinder d R ⊆ U ×ˢ J := prod_mono hRU hRJ
  have hNg : MemLp (fun z => euclideanNorm (v.grad z)) 2
      (volume.restrict (parabolicCylinder d R)) :=
    memLp_euclideanNorm_of_coord_any fun i =>
      (v.gradMemL2 i).mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have hNf : MemLp (fun z => euclideanNorm (G z)) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d R)) :=
    PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord hGp
  have hgae : (parabolicCylinder d R).indicator (hNg.aestronglyMeasurable.mk _)
      =ᵐ[volume.restrict (parabolicCylinder d R)] fun z => euclideanNorm (v.grad z) :=
    (indicator_ae_eq_restrict hQm).trans hNg.aestronglyMeasurable.ae_eq_mk.symm
  have hfae : (parabolicCylinder d R).indicator (hNf.aestronglyMeasurable.mk _)
      =ᵐ[volume.restrict (parabolicCylinder d R)] fun z => euclideanNorm (G z) :=
    (indicator_ae_eq_restrict hQm).trans hNf.aestronglyMeasurable.ae_eq_mk.symm
  have hgm : Measurable ((parabolicCylinder d R).indicator (hNg.aestronglyMeasurable.mk _)) :=
    hNg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hQm
  have hfm : Measurable ((parabolicCylinder d R).indicator (hNf.aestronglyMeasurable.mk _)) :=
    hNf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hQm
  have hgL2 : MemLp ((parabolicCylinder d R).indicator (hNg.aestronglyMeasurable.mk _)) 2
      volume :=
    (memLp_indicator_iff_restrict hQm).2 (hNg.ae_eq hNg.aestronglyMeasurable.ae_eq_mk)
  have hfLp : MemLp ((parabolicCylinder d R).indicator (hNf.aestronglyMeasurable.mk _))
      (ENNReal.ofReal p) (volume.restrict (parabolicCylinder d R)) :=
    hNf.ae_eq hfae.symm
  have hRH : LocalGehring.IsTruncatedReverseHolder R θ₀ (lowerSobolevExponent d) K 5
      ((parabolicCylinder d R).indicator (hNf.aestronglyMeasurable.mk _))
      ((parabolicCylinder d R).indicator (hNg.aestronglyMeasurable.mk _)) := by
    intro z ρ hρ hz hsub
    obtain ⟨hball, htime⟩ := geom_of_truncated_subset hρ hz hsub
    have hsub1 : LocalGehring.truncatedCylinder z ρ ⊆ parabolicCylinder d R :=
      (LocalGehring.truncatedCylinder_mono z hρ.le (by linarith)).trans hsub
    rw [meanNorm_congr_of_subset hsub1 hgae, meanNorm_congr_of_subset hsub hgae,
      meanNorm_congr_of_subset hsub hgae, meanNorm_congr_of_subset hsub hfae]
    exact hK a U J hU hJ v G hG2 hsol z ρ hρ hz (hball.trans hRU) (htime.trans hRJ)
  have h := hG p R hp hR _ _ hfm hgm hgL2 hfLp hRH
  have hsub2 : parabolicCylinder d (R / 2) ⊆ parabolicCylinder d R :=
    LocalGehring.parabolicCylinder_mono (by positivity) (by linarith)
  rwa [meanNorm_congr_of_subset hsub2 hgae, meanNorm_congr_of_subset Subset.rfl hgae,
    meanNorm_congr_of_subset Subset.rfl hfae] at h

/-! ## One time shift -/

/-- **One time shift.** For `0 < h ≤ r²/2` and `R = √(r² - h)`, the Gehring step applied to
`v(x, t) = u(x, t - h)` on `Q_R` bounds the integral of `|∇u|^{(2+δ)∧p}` over
`B_{R/2} × (-r²/4, -h]`. -/
theorem meyers_shift_step {Λ θ₀ K δ C₀ : ℝ} (hK : RHInput d Λ θ₀ K)
    (hG : GehringInput d θ₀ K δ C₀) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) {p r h : ℝ} (hp : 2 < p)
    (hr : 0 < r) (hh0 : 0 < h) (hh : h ≤ r ^ 2 / 2) (a : CoefficientField d Λ)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo (-r ^ 2) 0)) (F : Vec d × ℝ → Vec d)
    (hF : ∀ i, MemLp (fun z => F z i) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d r)))
    (hsol : IsParabolicSolution a (ball 0 r) (Ioo (-r ^ 2) 0) u F) :
    (volume (parabolicCylinder d (r / 2)))⁻¹ *
        ∫⁻ x in ball (0 : Vec d) (Real.sqrt (r ^ 2 - h) / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-h),
          ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p ≤
      (ENNReal.ofReal (C₀ * 2 ^ (d + 2)) *
        (spaceTimeMeanLpNorm (parabolicCylinder d r) 2 (fun z => euclideanNorm (u.grad z)) +
          spaceTimeMeanLpNorm (parabolicCylinder d r) (ENNReal.ofReal (min (2 + δ) p))
            (fun z => euclideanNorm (F z)))) ^ min (2 + δ) p := by
  obtain ⟨e, he⟩ : ∃ x : ℝ, x = min (2 + δ) p := ⟨_, rfl⟩
  rw [← he]
  have he2 : 2 ≤ e := by rw [he]; exact le_min (by linarith) hp.le
  have he0 : 0 < e := by linarith
  have hrh : 0 < r ^ 2 - h := by nlinarith
  obtain ⟨R, hRdef⟩ : ∃ x : ℝ, x = Real.sqrt (r ^ 2 - h) := ⟨_, rfl⟩
  rw [← hRdef]
  have hR2 : R ^ 2 = r ^ 2 - h := by rw [hRdef]; exact Real.sq_sqrt hrh.le
  have hR0 : 0 < R := by rw [hRdef]; exact Real.sqrt_pos.2 hrh
  have hRr : R ≤ r := by nlinarith
  have hr2R : r ≤ 2 * R := by nlinarith
  -- the measures
  have hUo : IsOpen (ball (0 : Vec d) r) := isOpen_ball_im 0 r
  have hUm : MeasurableSet (ball (0 : Vec d) r) := hUo.measurableSet
  have hIm : MeasurableSet (Ioo (-r ^ 2) (0 : ℝ)) := measurableSet_Ioo
  have hQr : volume.restrict (parabolicCylinder d r) =
      volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0) :=
    (Measure.restrict_congr_set (Measure.set_prod_ae_eq EventuallyEq.rfl Ioo_ae_eq_Ioc)).symm
  have hB0 : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 := LocalGehring.volume_unitBall_ne_zero
  have hBt : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ := by
    have h1 := volume_ball_ne_top' (0 : Vec d) 1
    rwa [volume_ball_eq_unit (0 : Vec d) one_pos, one_pow, ENNReal.ofReal_one, one_mul] at h1
  obtain ⟨vB, hvBdef⟩ : ∃ x : ℝ, x = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal :=
    ⟨_, rfl⟩
  have hvB0 : 0 < vB := by rw [hvBdef]; exact ENNReal.toReal_pos hB0 hBt
  have hvB : ENNReal.ofReal vB = volume (PDE.euclideanBall (0 : Vec d) 1) := by
    rw [hvBdef, ENNReal.ofReal_toReal hBt]
  have hvol : ∀ ρ : ℝ, 0 < ρ →
      volume (parabolicCylinder d ρ) = ENNReal.ofReal (ρ ^ (d + 2) * vB) := fun ρ hρ => by
    rw [LocalGehring.volume_parabolicCylinder_eq hρ, ← hvB, ← ENNReal.ofReal_mul (by positivity)]
  have hfinr : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
    isFiniteMeasure_restrict.mpr (by rw [hvol r hr]; exact ENNReal.ofReal_ne_top)
  have hfinUI : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0)) :=
    hQr ▸ hfinr
  -- the translated solution
  have hJ : ((fun t : ℝ => t + -h) ⁻¹' Ioo (-r ^ 2) 0).OrdConnected := by
    refine ⟨fun x hx y hy t ht => ?_⟩
    simp only [mem_preimage, mem_Ioo, mem_Icc] at hx hy ht ⊢
    constructor <;> linarith [hx.1, hy.2, ht.1, ht.2]
  have hRJ : Ioc (-R ^ 2) 0 ⊆ (fun t : ℝ => t + -h) ⁻¹' Ioo (-r ^ 2) 0 := by
    intro t ht
    simp only [mem_preimage, mem_Ioo, mem_Ioc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hRU : ball (0 : Vec d) R ⊆ ball 0 r := fun y hy => lt_of_lt_of_le hy hRr
  have hFUI : ∀ i, MemLp (fun z => F z i) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0)) := fun i => by
    rw [← hQr]; exact hF i
  have hshift : ∀ (q : ℝ≥0∞) (i : Fin d), MemLp (fun z => F z i) q
      (volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0)) →
      MemLp (fun z => F (z.1, z.2 + -h) i) q (volume.restrict
        (ball (0 : Vec d) r ×ˢ ((fun t : ℝ => t + -h) ⁻¹' Ioo (-r ^ 2) 0))) := by
    intro q i hq
    have h2 := hq.comp_measurePreserving
      ((measurePreserving_timeShift' (d := d) (-h)).restrict_preimage (hUm.prod hIm))
    rw [preimage_timeShift_prod] at h2
    exact h2
  have hG2 : ∀ i, MemLp (fun z => F (z.1, z.2 + -h) i) 2 (volume.restrict
      (ball (0 : Vec d) r ×ˢ ((fun t : ℝ => t + -h) ⁻¹' Ioo (-r ^ 2) 0))) := fun i =>
    hshift 2 i ((hFUI i).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal hp.le))
  have hsubQR : parabolicCylinder d R ⊆
      ball (0 : Vec d) r ×ˢ ((fun t : ℝ => t + -h) ⁻¹' Ioo (-r ^ 2) 0) := prod_mono hRU hRJ
  have hGp : ∀ i, MemLp (fun z => F (z.1, z.2 + -h) i) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d R)) := fun i =>
    (hshift _ i (hFUI i)).mono_measure (Measure.restrict_mono hsubQR le_rfl)
  have hsolv := isParabolicSolution_timeShift a (-h) hUm hIm hsol
  have hA := gehring_on_cylinder hK hG a hUo hJ hp hR0 hRU hRJ (parH1TimeShift (-h) hUm hIm u)
    (fun z => F (z.1, z.2 + -h)) hG2 hGp hsolv
  rw [← he] at hA
  -- the normalized norms as integrals
  have hQ2R : parabolicCylinder d (R / 2) ⊆ parabolicCylinder d R :=
    LocalGehring.parabolicCylinder_mono (by positivity) (by linarith)
  have hNv : MemLp (fun z => euclideanNorm ((parH1TimeShift (-h) hUm hIm u).grad z)) 2
      (volume.restrict (parabolicCylinder d R)) :=
    memLp_euclideanNorm_of_coord_any fun i =>
      ((parH1TimeShift (-h) hUm hIm u).gradMemL2 i).mono_measure
        (Measure.restrict_mono hsubQR le_rfl)
  have hNG : MemLp (fun z => euclideanNorm (F (z.1, z.2 + -h))) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d R)) :=
    PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord hGp
  rw [meanNorm_eq_of_aesm he0
      (hNv.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ2R le_rfl)),
    meanNorm_two_eq_of_aesm hNv.aestronglyMeasurable,
    meanNorm_eq_of_aesm he0 hNG.aestronglyMeasurable] at hA
  have hNu : MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (parabolicCylinder d r)) := by
    rw [hQr]; exact memLp_euclideanNorm_of_coord_any u.gradMemL2
  have hNF : MemLp (fun z => euclideanNorm (F z)) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d r)) :=
    PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord hF
  rw [meanNorm_two_eq_of_aesm hNu.aestronglyMeasurable,
    meanNorm_eq_of_aesm he0 hNF.aestronglyMeasurable]
  -- the translation of the integrals
  have hpre : ∀ ρ : ℝ, (fun z : Vec d × ℝ => (z.1, z.2 + -h)) ⁻¹'
      (ball (0 : Vec d) ρ ×ˢ Ioc (-ρ ^ 2 + -h) (-h)) = parabolicCylinder d ρ := by
    intro ρ
    rw [preimage_timeShift_prod, parabolicCylinder]
    congr 1
    ext t
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  have hint : ∀ (ρ s : ℝ) (φ : Vec d × ℝ → ℝ),
      ∫⁻ x in parabolicCylinder d ρ, ‖φ (x.1, x.2 + -h)‖ₑ ^ s =
        ∫⁻ x in ball (0 : Vec d) ρ ×ˢ Ioc (-ρ ^ 2 + -h) (-h), ‖φ x‖ₑ ^ s := by
    intro ρ s φ
    rw [← hpre ρ]
    exact (measurePreserving_timeShift' (d := d) (-h)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_timeShift' (-h)) (fun x => ‖φ x‖ₑ ^ s) _
  have hI1 : ∫⁻ x in parabolicCylinder d (R / 2),
      ‖euclideanNorm ((parH1TimeShift (-h) hUm hIm u).grad x)‖ₑ ^ e =
      ∫⁻ x in ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(R / 2) ^ 2 + -h) (-h),
        ‖euclideanNorm (u.grad x)‖ₑ ^ e :=
    hint (R / 2) e fun w => euclideanNorm (u.grad w)
  have hI2 : ∫⁻ x in parabolicCylinder d R,
      ‖euclideanNorm ((parH1TimeShift (-h) hUm hIm u).grad x)‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2 + -h) (-h),
        ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ) :=
    hint R 2 fun w => euclideanNorm (u.grad w)
  have hI3 : ∫⁻ x in parabolicCylinder d R, ‖euclideanNorm (F (x.1, x.2 + -h))‖ₑ ^ e =
      ∫⁻ x in ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2 + -h) (-h), ‖euclideanNorm (F x)‖ₑ ^ e :=
    hint R e fun w => euclideanNorm (F w)
  rw [hI1, hI2, hI3] at hA
  -- the sets
  have hR4 : (R / 2) ^ 2 = (r ^ 2 - h) / 4 := by rw [div_pow, hR2]; norm_num
  have hTS : ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-h) ⊆
      ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(R / 2) ^ 2 + -h) (-h) :=
    prod_mono Subset.rfl (Ioc_subset_Ioc_left (by rw [hR4]; nlinarith))
  have hS2 : ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2 + -h) (-h) ⊆ parabolicCylinder d r :=
    prod_mono hRU (Ioc_subset_Ioc (by linarith) (by linarith))
  -- the volumes
  have hW : (volume (parabolicCylinder d (r / 2)))⁻¹ ≤ (volume (parabolicCylinder d (R / 2)))⁻¹ :=
    ENNReal.inv_le_inv.2 (measure_mono (LocalGehring.parabolicCylinder_mono (by positivity)
      (by linarith)))
  have hVR : (volume (parabolicCylinder d R))⁻¹ ≤
      ENNReal.ofReal (2 ^ (d + 2)) * (volume (parabolicCylinder d r))⁻¹ := by
    rw [hvol R hR0, hvol r hr, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : r ^ (d + 2) * vB ≤ 2 ^ (d + 2) * (R ^ (d + 2) * vB) := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr2R _) hvB0.le
    have heq : (2 : ℝ) ^ (d + 2) * (2 ^ (d + 2) * (R ^ (d + 2) * vB))⁻¹ =
        (R ^ (d + 2) * vB)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) (by positivity)
  have h2d : (1 : ℝ) ≤ 2 ^ (d + 2) := one_le_pow₀ (by norm_num)
  have hA2 : ((volume (parabolicCylinder d R))⁻¹ *
      ∫⁻ x in ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2 + -h) (-h),
        ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (2 ^ (d + 2)) * ((volume (parabolicCylinder d r))⁻¹ *
        ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) (rpow_ofReal_mul_le h2d one_le_two _)
    calc _ ≤ (ENNReal.ofReal (2 ^ (d + 2)) * (volume (parabolicCylinder d r))⁻¹) *
          ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' hVR (lintegral_mono_set hS2)
      _ = _ := by rw [mul_assoc]
  have hA3 : ((volume (parabolicCylinder d R))⁻¹ *
      ∫⁻ x in ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2 + -h) (-h), ‖euclideanNorm (F x)‖ₑ ^ e) ^
        (1 / e) ≤
      ENNReal.ofReal (2 ^ (d + 2)) * ((volume (parabolicCylinder d r))⁻¹ *
        ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (F x)‖ₑ ^ e) ^ (1 / e) := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity))
      (rpow_ofReal_mul_le h2d (by linarith) _)
    calc _ ≤ (ENNReal.ofReal (2 ^ (d + 2)) * (volume (parabolicCylinder d r))⁻¹) *
          ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (F x)‖ₑ ^ e :=
          mul_le_mul' hVR (lintegral_mono_set hS2)
      _ = _ := by rw [mul_assoc]
  have hfin : ((volume (parabolicCylinder d (r / 2)))⁻¹ *
      ∫⁻ x in ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-h),
        ‖euclideanNorm (u.grad x)‖ₑ ^ e) ^ (1 / e) ≤
      ENNReal.ofReal (C₀ * 2 ^ (d + 2)) *
        (((volume (parabolicCylinder d r))⁻¹ *
          ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
        ((volume (parabolicCylinder d r))⁻¹ *
          ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (F x)‖ₑ ^ e) ^ (1 / e)) := by
    refine le_trans (ENNReal.rpow_le_rpow (mul_le_mul' hW (lintegral_mono_set hTS))
      (by positivity)) (hA.trans ?_)
    calc _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (2 ^ (d + 2)) *
            ((volume (parabolicCylinder d r))⁻¹ *
              ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (u.grad x)‖ₑ ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) +
          ENNReal.ofReal (2 ^ (d + 2)) * ((volume (parabolicCylinder d r))⁻¹ *
            ∫⁻ x in parabolicCylinder d r, ‖euclideanNorm (F x)‖ₑ ^ e) ^ (1 / e)) :=
          mul_le_mul' le_rfl (add_le_add hA2 hA3)
      _ = _ := by rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC₀]
  calc (volume (parabolicCylinder d (r / 2)))⁻¹ *
        ∫⁻ x in ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-h),
          ‖euclideanNorm (u.grad x)‖ₑ ^ e
      = (((volume (parabolicCylinder d (r / 2)))⁻¹ *
          ∫⁻ x in ball (0 : Vec d) (R / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-h),
            ‖euclideanNorm (u.grad x)‖ₑ ^ e) ^ (1 / e)) ^ e := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel he0.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow hfin he0.le

/-! ## The limit `h → 0` -/

/-- **The estimate on `Q_{r/2}`**, from `meyers_shift_step` with `h = r²/(n + 2)` and monotone
convergence as `n → ∞`. -/
theorem meyers_limit {Λ θ₀ K δ C₀ : ℝ} (hK : RHInput d Λ θ₀ K) (hG : GehringInput d θ₀ K δ C₀)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (a : CoefficientField d Λ)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo (-r ^ 2) 0)) (F : Vec d × ℝ → Vec d)
    (hF : ∀ i, MemLp (fun z => F z i) (ENNReal.ofReal p)
      (volume.restrict (parabolicCylinder d r)))
    (hsol : IsParabolicSolution a (ball 0 r) (Ioo (-r ^ 2) 0) u F) :
    spaceTimeMeanLpNorm (parabolicCylinder d (r / 2)) (ENNReal.ofReal (min (2 + δ) p))
        (fun z => euclideanNorm (u.grad z)) ≤
      ENNReal.ofReal (C₀ * 2 ^ (d + 2)) *
        (spaceTimeMeanLpNorm (parabolicCylinder d r) 2 (fun z => euclideanNorm (u.grad z)) +
          spaceTimeMeanLpNorm (parabolicCylinder d r) (ENNReal.ofReal (min (2 + δ) p))
            (fun z => euclideanNorm (F z))) := by
  have he0 : 0 < min (2 + δ) p := lt_min (by linarith) (by linarith)
  set B := ENNReal.ofReal (C₀ * 2 ^ (d + 2)) *
    (spaceTimeMeanLpNorm (parabolicCylinder d r) 2 (fun z => euclideanNorm (u.grad z)) +
      spaceTimeMeanLpNorm (parabolicCylinder d r) (ENNReal.ofReal (min (2 + δ) p))
        (fun z => euclideanNorm (F z))) with hB
  set hn : ℕ → ℝ := fun n => r ^ 2 / ((n : ℝ) + 2) with hhn
  have hn0 : ∀ n, 0 < hn n := fun n => by simp only [hhn]; positivity
  have hn2 : ∀ n, hn n ≤ r ^ 2 / 2 := fun n => by
    simp only [hhn]
    exact div_le_div_of_nonneg_left (sq_nonneg r) two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hnanti : ∀ n m : ℕ, n ≤ m → hn m ≤ hn n := fun n m hnm => by
    simp only [hhn]
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
  set T : ℕ → Set (Vec d × ℝ) := fun n =>
      ball (0 : Vec d) (Real.sqrt (r ^ 2 - hn n) / 2) ×ˢ Ioc (-(r / 2) ^ 2) (-hn n) with hT
  have hstep : ∀ n, (volume (parabolicCylinder d (r / 2)))⁻¹ *
      ∫⁻ x in T n, ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p ≤ B ^ min (2 + δ) p := fun n => by
    simp only [hT]
    exact meyers_shift_step hK hG hC₀ hδ hp hr (hn0 n) (hn2 n) a u F hF hsol
  have hmono : Monotone T := by
    intro n m hnm
    simp only [hT]
    have h1 := hnanti n m hnm
    refine prod_mono (fun y (hy : euclideanNorm (y - 0) < _) =>
      show euclideanNorm (y - 0) < _ from lt_of_lt_of_le hy ?_) (Ioc_subset_Ioc le_rfl (by linarith))
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) two_pos.le
  -- the cylinders exhaust `Q_{r/2}` up to `{t = 0}`
  have hnull : volume ((univ : Set (Vec d)) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae0 : ∀ᵐ x : Vec d × ℝ, x.2 ≠ 0 :=
    ae_iff.2 (measure_mono_null (fun x (hx : ¬ x.2 ≠ 0) =>
      (show x ∈ (univ : Set (Vec d)) ×ˢ ({0} : Set ℝ) from ⟨mem_univ _, not_not.1 hx⟩)) hnull)
  have hcov : parabolicCylinder d (r / 2) ≤ᵐ[volume] ⋃ n, T n := by
    filter_upwards [hae0] with x hx0 hxQ
    obtain ⟨hx1, hx2⟩ := hxQ
    have hν : euclideanNorm (x.1 - 0) < r / 2 := hx1
    have hν0 : 0 ≤ euclideanNorm (x.1 - 0) := Real.sqrt_nonneg _
    have ht1 : -(r / 2) ^ 2 < x.2 := hx2.1
    have ht0 : x.2 < 0 := lt_of_le_of_ne hx2.2 hx0
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (-x.2) (r ^ 2 - 4 * euclideanNorm (x.1 - 0) ^ 2) :=
      ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hmdef]; exact lt_min (by linarith) (by nlinarith)
    obtain ⟨n, hnm⟩ := exists_nat_gt (r ^ 2 / m)
    have hlt : r ^ 2 < m * ((n : ℝ) + 2) := by
      have := (div_lt_iff₀ hm0).1 hnm
      nlinarith
    have hnn : hn n < m := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hlt
      simp only [hhn]
      exact this
    have hm1 : m ≤ -x.2 := by rw [hmdef]; exact min_le_left _ _
    have hm2 : m ≤ r ^ 2 - 4 * euclideanNorm (x.1 - 0) ^ 2 := by
      rw [hmdef]; exact min_le_right _ _
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [hT]
    refine ⟨?_, ht1, by linarith⟩
    show euclideanNorm (x.1 - 0) < Real.sqrt (r ^ 2 - hn n) / 2
    have hs : 2 * euclideanNorm (x.1 - 0) < Real.sqrt (r ^ 2 - hn n) :=
      (Real.lt_sqrt (by positivity)).2 (by nlinarith)
    linarith
  have hint_le : ∫⁻ x in parabolicCylinder d (r / 2), ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p ≤
      ⨆ n, ∫⁻ x in T n, ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p := by
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact lintegral_mono_set' hcov
  have hmain : (volume (parabolicCylinder d (r / 2)))⁻¹ *
      ∫⁻ x in parabolicCylinder d (r / 2), ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p ≤
      B ^ min (2 + δ) p := by
    calc _ ≤ (volume (parabolicCylinder d (r / 2)))⁻¹ *
          ⨆ n, ∫⁻ x in T n, ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p :=
          mul_le_mul' le_rfl hint_le
      _ = ⨆ n, (volume (parabolicCylinder d (r / 2)))⁻¹ *
          ∫⁻ x in T n, ‖euclideanNorm (u.grad x)‖ₑ ^ min (2 + δ) p := ENNReal.mul_iSup _ _
      _ ≤ _ := iSup_le hstep
  have hQr : volume.restrict (parabolicCylinder d r) =
      volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0) :=
    (Measure.restrict_congr_set (Measure.set_prod_ae_eq EventuallyEq.rfl Ioo_ae_eq_Ioc)).symm
  have hNu : MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (parabolicCylinder d r)) := by
    rw [hQr]; exact memLp_euclideanNorm_of_coord_any u.gradMemL2
  have hQ2 : parabolicCylinder d (r / 2) ⊆ parabolicCylinder d r :=
    LocalGehring.parabolicCylinder_mono (by positivity) (by linarith)
  rw [meanNorm_eq_of_aesm he0
    (hNu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ2 le_rfl))]
  calc _ ≤ (B ^ min (2 + δ) p) ^ (1 / min (2 + δ) p) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel he0.ne', ENNReal.rpow_one]

/-! ## The theorem -/

/-- **The interior parabolic Meyers estimate** (`interior_parabolic_meyers_divergence_statement`),
with `δ` the exponent of the local Gehring lemma for `L = 5`, `q = lowerSobolevExponent d`, and
`C = 2^{d+2} C₀`. -/
theorem interior_parabolic_meyers_divergence (d : ℕ) (Λ : ℝ) :
    interior_parabolic_meyers_divergence_statement d Λ := by
  intro hd hΛ
  obtain ⟨θ₀, hθ₀, hGeh⟩ := LocalGehring.localParabolicGehring (d := d) (L := 5) (by norm_num)
  obtain ⟨K, hK1, hK⟩ := parabolicInteriorReverseHolder_truncated (d := d) hΛ hd θ₀ hθ₀
  obtain ⟨δ, C₀, hδ0, hδ1, hC₀, hG⟩ := hGeh (lowerSobolevExponent d) K
    (one_le_lowerSobolevExponent d) (lowerSobolevExponent_lt_two d) hK1
  refine ⟨δ, C₀ * 2 ^ (d + 2), hδ0, hδ1, by positivity, ?_⟩
  intro p r hp hr a u F hF hsol
  exact meyers_limit hK hG hC₀ hδ0 hp hr a u F hF hsol

end QSH.InteriorMeyers
