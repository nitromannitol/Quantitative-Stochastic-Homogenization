import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812
import QuantitativeStochasticHomogenization.Ch08.Sec04.Base
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements

/-!
# Theorem 8.12: the case `k = 0` and the parabolic (3.50) above a random scale

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815: "With Lemma 8.11 in hand, we just needs to
replace balls by parabolic cylinders in the argument"). Two of the named inputs of
`theorem_8_12_per_k` (`Theorem812.lean`) are discharged here.

* `parabolicBase_of_theorem_8_7`: `ParabolicBase`, the case `k = 0` (AKM.txt 6015-6027, Theorem 3.3
  replaced by Theorem 8.7). Theorem 8.7 (`theorem_8_7_statement`) gives, almost surely, (8.24)
  above `X_s`, which is `ParabolicLipschitzEstimateFrom a (X_s a) C`; the deterministic base case
  `caloric_base_zero_above` (`Base.lean`) at `r₀ := X_s a` gives `(i)_0`, `(ii)_0` and `(iii')_0`.
* `parabolicEquation350_of_caloric_approximation`: `ParabolicEquation350`, the parabolic (3.50)
  (AKM.txt 6033-6041: "Proposition 3.2 and Lemma 3.6 yield the existence of `θ(s, k, d, Λ) ∈ (0, 1)`
  such that, for every `r ⩾ r₀`, `u ∈ A(B_r)`, `k ∈ ℕ`, (3.50)"). With cylinders, Proposition 3.2 is
  the caloric approximation (`section_8_3_caloric_approximation_statement`) and Lemma 3.6 is
  Lemma 8.11 (`lemma_8_11_unconditional`, with `α := δ`). For `v ∈ A(Q_r)` and every `r' ∈ [X_s, r]`
  the restriction of `v` to `B_{r'} × (-r'², 0)` is a weak solution, so the caloric approximation
  gives the hypothesis (8.34) of Lemma 8.11 with the exponent `α₀(d - s) ≥ δ`; Lemma 8.11 at `R = r`
  and `‖v - (v)_{Q_r}‖_{L̲²(Q_r)} ≤ ‖v‖_{L̲²(Q_r)}` give (3.50) in the form of the library's
  `equation_3_50` (flatness `E_k` times `r^k`, the factor `C r^{-δ} ‖v‖_{L̲²(Q_r)}`).

The caloric approximation and Theorem 8.7 are hypotheses here (the caloric approximation is proved
from Theorem 8.3, the interior parabolic Meyers estimate and existence for the Cauchy–Dirichlet
problem in `CaloricScaleReduction.lean`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The case `k = 0` -/

/-- **The case `k = 0` of Theorem 8.12 above a random scale** (AKM.txt 6015-6027, with Theorem 8.7
in place of Theorem 3.3): `(i)_0`, `(ii)_0` and `(iii')_0`, from Theorem 8.7 and the deterministic
base case `caloric_base_zero_above` at the radius `X_s(a)`. -/
theorem parabolicBase_of_theorem_8_7 (h87 : theorem_8_7_statement) {Λ s : ℝ} (hd : 2 ≤ d)
    (hΛ : 1 < Λ) (hs : 0 < s) (hsd : s < d) : ParabolicBase d Λ s := by
  obtain ⟨C, hC, hX⟩ := h87 d Λ hd hΛ s hs hsd
  have hC' : 0 ≤ C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) := by positivity
  refine ⟨⟨1 / 2, by norm_num, le_rfl, _, C, hC', hC, fun P _ => ?_⟩,
    ⟨1 / 2, by norm_num, le_rfl, _, C, hC', hC, fun P _ => ?_⟩,
    ⟨1 / 2, by norm_num, le_rfl, fun δ hδ _ => ⟨_, C, hC', hC, fun P _ => ?_⟩⟩⟩
  all_goals
    obtain ⟨X, hXO, hX1, hae⟩ := hX P ‹_›
    refine ⟨X, hXO, hX1, ?_⟩
    filter_upwards [hae] with a ha
  · exact (caloric_base_zero_above (lt_of_lt_of_le one_pos (hX1 a)) hC.le ha
      (homogenizedMatrix P) (δ := 1 / 2) (by norm_num)).1
  · exact (caloric_base_zero_above (lt_of_lt_of_le one_pos (hX1 a)) hC.le ha
      (homogenizedMatrix P) (δ := 1 / 2) (by norm_num)).2.1
  · exact (caloric_base_zero_above (lt_of_lt_of_le one_pos (hX1 a)) hC.le ha
      (homogenizedMatrix P) hδ.le).2.2

/-! ## The parabolic (3.50) -/

/-- The oscillation is at most the norm: `‖v - (v)_{Q_r}‖_{L̲²(Q_r)} ≤ ‖v‖_{L̲²(Q_r)}` (the mean
minimizes the normalized square deviation). -/
private theorem cylinderOscillation_le_scalarRms {r : ℝ} (hr : 0 < r) {v : Vec d × ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (parabolicCylinder d r))) :
    cylinderOscillation v r ≤ scalarRms volume (parabolicCylinder d r) v := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  have hU0 : volume (parabolicCylinder d r) ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hp
  have hU : volume (parabolicCylinder d r) ≠ ⊤ := (volume_ball_prod_Ioc_lt_top r (-r ^ 2) 0).ne
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
    isFiniteMeasure_restrict.mpr hU
  have hμ : (volume.restrict (parabolicCylinder d r)).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨hU0, hU⟩
  calc cylinderOscillation v r
      ≤ scalarRms volume (parabolicCylinder d r) (fun z => v z - 0) := by
        unfold cylinderOscillation scalarRms
        apply Real.sqrt_le_sqrt
        rw [average_sq_sub_const _ hμ hv, average_sq_sub_const _ hμ hv]
        nlinarith [sq_nonneg ((0 : ℝ) - ⨍ y in parabolicCylinder d r, v y)]
    _ = scalarRms volume (parabolicCylinder d r) v := by simp

theorem cylinderOscillation_nonneg (v : Vec d × ℝ → ℝ) (r : ℝ) : 0 ≤ cylinderOscillation v r := by
  unfold cylinderOscillation scalarRms
  exact Real.sqrt_nonneg _

/-- **The hypothesis (8.34) of Lemma 8.11 from the caloric approximation**: if the caloric
approximation holds above `X ≥ 1` with the exponent `γ` and the constant `C₀` (for the matrix `A`),
then every `v ∈ A(Q_R)` satisfies (8.34) on `[X, R]` with `K = C₀` and every `δ ≤ γ`: for
`r ∈ [X, R]` the restriction of `v` to `B_r × (-r², 0)` is a weak solution, and
`r^{-γ} ≤ r^{-δ}` for `r ≥ 1`. -/
theorem caloricApproximationHyp_of_approximation {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    {X C₀ γ δ R : ℝ} (hX : 1 ≤ X) (hC₀ : 0 ≤ C₀) (hδγ : δ ≤ γ)
    (happrox : ∀ r : ℝ, X ≤ r →
      ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo (-(r ^ 2)) 0),
        IsParabolicSolution a (ball 0 r) (Ioo (-(r ^ 2)) 0) u (fun _ => 0) →
        ∃ w : PDE.ParH1Function (ball (0 : Vec d) (r / 2)) (Ioc (-((r / 2) ^ 2)) 0),
          PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (r / 2))
            (Ioc (-((r / 2) ^ 2)) 0) w ∧
          scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u.toFun z - w.toFun z) ≤
            C₀ * r ^ (-γ) * scalarRms volume (parabolicCylinder d r)
              (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y))
    {v : Vec d × ℝ → ℝ} (hv : IsCaloricCylinder a R v) :
    CaloricApproximationHyp A v δ C₀ X R := by
  intro r hr hrR
  have hr1 : 1 ≤ r := hX.trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  obtain ⟨w, hw, hwv⟩ := hv.mono hr0.le hrR
  have hJ : Ioo (-(r ^ 2)) (0 : ℝ) ⊆ Ioc (-r ^ 2) 0 := Ioo_subset_Ioc_self
  have hw' := isParabolicSolution_restrict a (subset_refl (ball (0 : Vec d) r)) hJ hw
  obtain ⟨w₂, hw₂, hb⟩ := happrox r hr _ hw'
  refine ⟨w₂, hw₂, ?_⟩
  simp only [PDE.Parabolic.NashLower.restrictParH1_toFun] at hb
  have hhalf : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d (r / 2))), w.toFun z = v z :=
    ae_restrict_of_ae_restrict_of_subset (parabolicCylinder_subset (by positivity) (by linarith))
      hwv
  have hL : scalarRms volume (parabolicCylinder d (r / 2)) (fun z => w.toFun z - w₂.toFun z) =
      scalarRms volume (parabolicCylinder d (r / 2)) (fun z => v z - w₂.toFun z) :=
    scalarRms_congr_ae_spaceTime (by filter_upwards [hhalf] with z hz; rw [hz])
  have havg : (⨍ y in parabolicCylinder d r, w.toFun y) = ⨍ y in parabolicCylinder d r, v y :=
    average_congr hwv
  have hR : scalarRms volume (parabolicCylinder d r)
        (fun z => w.toFun z - ⨍ y in parabolicCylinder d r, w.toFun y) =
      cylinderOscillation v r := by
    unfold cylinderOscillation
    refine scalarRms_congr_ae_spaceTime ?_
    filter_upwards [hwv] with z hz
    rw [hz, havg]
  rw [hL, hR] at hb
  have hpow : r ^ (-γ) ≤ r ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  calc _ ≤ C₀ * r ^ (-γ) * cylinderOscillation v r := hb
    _ ≤ C₀ * r ^ (-δ) * cylinderOscillation v r := by
        gcongr
        exact cylinderOscillation_nonneg v r

/-- **The parabolic (3.50) above a random scale** (AKM.txt 6033-6041 with cylinders), from the
caloric approximation (the parabolic Proposition 3.2) and Lemma 8.11 (in place of Lemma 3.6), for
every `δ ≤ δ₀ := ½ ∧ α₀(d - s)`, `α₀` the exponent of the caloric approximation. -/
theorem parabolicEquation350_of_caloric_approximation
    (hCA : section_8_3_caloric_approximation_statement) {Λ s : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hs : 0 < s) (hsd : s < d) : ParabolicEquation350 d Λ s := by
  obtain ⟨α₀, hα₀, hCA'⟩ := hCA d Λ hd hΛ
  obtain ⟨C₀, hC₀, hX⟩ := hCA' s hs hsd
  have hds : 0 < α₀ * ((d : ℝ) - s) := mul_pos hα₀ (by linarith)
  refine ⟨min (1 / 2) (α₀ * ((d : ℝ) - s)), lt_min (by norm_num) hds, min_le_left _ _,
    fun δ hδ hδ₀ => ?_⟩
  have h811 := fun k : ℕ => lemma_8_11_unconditional (d := d) hΛ.le δ k hδ
  choose θ C hθ0 hθ1 hC0 hθC using h811
  refine ⟨θ, fun k => C k * C₀ + 1, C₀, hC₀,
    fun k => ⟨hθ0 k, hθ1 k, add_pos_of_nonneg_of_pos (mul_nonneg (hC0 k) hC₀.le) one_pos⟩,
    fun P hP => ?_⟩
  obtain ⟨hsym, hbd⟩ := homogenizedMatrix_symm_bounds (d := d) hΛ hP
  obtain ⟨X, hXO, hX1, hae⟩ := hX P hP
  refine ⟨X, hXO, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro k r hr v hv
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 a).trans hr)
  have hhyp : CaloricApproximationHyp (homogenizedMatrix P) v δ C₀ (X a) r :=
    caloricApproximationHyp_of_approximation (hX1 a) hC₀.le (hδ₀.trans (min_le_right _ _))
      (fun r' hr' u hu => ha r' hr' u hu) hv
  have key := hθC k (homogenizedMatrix P) hsym hbd C₀ (X a) r (hX1 a) v hv.memLp hhyp r hr le_rfl
  have hosc := cylinderOscillation_le_scalarRms hr0 hv.memLp
  have hnorm : 0 ≤ scalarRms volume (parabolicCylinder d r) v := by
    unfold scalarRms
    exact Real.sqrt_nonneg _
  have hp : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr0.le _
  have h1 : C k * C₀ * r ^ (-δ) * cylinderOscillation v r ≤
      (C k * C₀ + 1) * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v := by
    calc C k * C₀ * r ^ (-δ) * cylinderOscillation v r
        ≤ C k * C₀ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v :=
          mul_le_mul_of_nonneg_left hosc (mul_nonneg (mul_nonneg (hC0 k) hC₀.le) hp)
      _ ≤ (C k * C₀ + 1) * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v := by
          gcongr
          linarith
  linarith

end QSH
