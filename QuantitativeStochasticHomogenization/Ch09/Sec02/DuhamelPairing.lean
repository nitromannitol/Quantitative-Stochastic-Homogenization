import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationLimit
import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelWeights

/-!
# The Duhamel identity b20: the pairing with a fixed test function (piece D2 of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693), which the book states without proof ("by an integration by parts — passing the
parabolic operator from K̃ to P and using that P is a solution").

Step R1 of the plan (tasks/c80.report.md, 'c80p plan'): the equation of `P(·, x, ·)` tested against
a time-independent `ψ ∈ H¹_loc` with Gaussian-weighted `L²` bounds, for `0 < t₁ < t₂`,

`∫ P(t₂, x, ·)ψ - ∫ P(t₁, x, ·)ψ = -∫_{(t₁, t₂]} ∫ a∇_zP(t, x, z) · ∇ψ(z) dz dt`

(`green_pairing_sub_eq_general`). As in the b23 proof (`CorrectorRepresentation.
cutoff_identity_corrector`, `green_pairing_sub_eq`), first with the cutoff `χ_R`
(`cutoff_identity_general`, from `slice_sub_eq_of_H01`), then `R → ∞` by dominated convergence;
here the test function is general, the corrector equation is not used, and the weights are
Gaussian (`exists_lintegral_gaussWeight_gradY_le_Icc`), because `∇ψ` for `ψ = W(t′, ·)` contains
`B_k ∇φ_{e_k}`, which has only Gaussian-weighted `L²` bounds.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-! ## The identity at a fixed cutoff -/

/-- **The cutoff identity for a general test function**: for `ψ ∈ H¹_loc` with gradient `g` and
`0 < t₁ < t₂`, with `χ = χ_R`,
`∫ P(t₂, x, ·) χψ - ∫ P(t₁, x, ·) χψ = -∫_{(t₁, t₂]} ∫ a∇_zP · (χ g + ψ ∇χ)`. -/
theorem cutoff_identity_general (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ}
    {DxG D : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG D)
    {ψ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ ψ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp ψ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (x : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t => ∫ z, dot ((a z).mulVec (D t x z))
        (Lemma914.cutoff R hR z • g z + ψ z • gradient (Lemma914.cutoff R hR) z)) (Ioc t₁ t₂) ∧
    (∫ z, G t₂ x z * (Lemma914.cutoff R hR z * ψ z)) -
        (∫ z, G t₁ x z * (Lemma914.cutoff R hR z * ψ z)) =
      -∫ t in Ioc t₁ t₂, ∫ z, dot ((a z).mulVec (D t x z))
        (Lemma914.cutoff R hR z • g z + ψ z • gradient (Lemma914.cutoff R hR) z) := by
  set χ := Lemma914.cutoff (d := d) R hR with hχ
  set U := ball (0 : Vec d) (3 * R) with hU
  have hR3 : 0 < 3 * R := by positivity
  have hUo : IsOpen U := isOpen_ball 0 (3 * R)
  have hUm : MeasurableSet U := measurableSet_ball 0 (3 * R)
  have hχ0 : ∀ z, z ∉ U → χ z = 0 := fun z hz => cutoff_eq_zero_of_notMem hR hz
  have hdχ0 : ∀ z, z ∉ U → gradient χ z = 0 := fun z hz =>
    gradient_cutoff_eq_zero_of_notMem hR hz
  obtain ⟨hψU, hgU⟩ := hloc (3 * R) hR3
  obtain ⟨u, hu, hsol⟩ := hG.solves_snd x (3 * R) hR3 t₁ t₂ ht₁ h12
  have hψ := h01_cutoff_mul_cr hUo hψU hgU hw (cutoff_smooth R hR) (cutoff_hasCompactSupport R hR)
    (tsupport_cutoff_subset_ball R hR)
  have hslice : ∀ t ∈ Icc t₁ t₂, MemLp (fun z => u.toFun (z, t)) 2 (volume.restrict U) := by
    intro t ht
    refine (memLp_two_ball_of_continuous (continuous_green_slice_cr hG (ht₁.trans_le ht.1) x)
      (3 * R)).ae_eq ?_
    exact ae_restrict_of_forall_mem hUm fun z hz => ((hu (z, t) ⟨hz, ht⟩).1).symm
  have hA := slice_sub_eq_of_H01 a hUo h12 u hsol (hslice t₁ ⟨le_rfl, h12.le⟩)
    (hslice t₂ ⟨h12.le, le_rfl⟩) hψ
  have hpair : ∀ t ∈ Icc t₁ t₂, ∫ z in U, u.toFun (z, t) * (χ z * ψ z) =
      ∫ z, G t x z * (χ z * ψ z) := by
    intro t ht
    rw [setIntegral_congr_fun hUm (g := fun z => G t x z * (χ z * ψ z)) fun z hz => by
      simp only [(hu (z, t) ⟨hz, ht⟩).1]]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hχ0 z hz]; ring
  rw [hpair t₁ ⟨le_rfl, h12.le⟩, hpair t₂ ⟨h12.le, le_rfl⟩] at hA
  set h : Vec d → Vec d := fun z => χ z • g z + ψ z • gradient χ z with hh
  have hprod : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₁ t₂) =
      (volume.restrict U).prod (volume.restrict (Ioc t₁ t₂)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hEq : EqOn (fun z : Vec d × ℝ => dot ((a z.1).mulVec (u.grad z)) (h z.1))
      (fun z => dot ((a z.1).mulVec (D z.2 x z.1)) (h z.1)) (U ×ˢ Ioc t₁ t₂) := fun z hz => by
    simp only [(hu z ⟨hz.1, Ioc_subset_Icc_self hz.2⟩).2]
  have hint : Integrable (fun z : Vec d × ℝ => dot ((a z.1).mulVec (D z.2 x z.1)) (h z.1))
      ((volume.restrict U).prod (volume.restrict (Ioc t₁ t₂))) := by
    rw [← hprod]
    exact (integrable_flux_slab a u hψ.2.1).congr
      (ae_restrict_of_forall_mem (hUm.prod measurableSet_Ioc) hEq)
  have hΦ : ∀ t, (∫ z in U, dot ((a z).mulVec (D t x z)) (h z)) =
      ∫ z, dot ((a z).mulVec (D t x z)) (h z) := fun t =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp only [hh, hχ0 z hz, hdχ0 z hz, zero_smul, smul_zero, add_zero]
      simp [dot]
  refine ⟨?_, ?_⟩
  · exact hint.swap.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => hΦ t)
  · rw [hA, setIntegral_congr_fun (hUm.prod measurableSet_Ioc) hEq, hprod,
      integral_prod_symm _ hint]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hΦ t

/-! ## Gaussian-weighted products -/

/-- **`|u| |F|` through a weight**: for a continuous `w > 0`,
`|u||F| ≤ (w u² + w⁻¹|F|²)/2`. -/
theorem integrable_abs_mul_norm_of_weight {u : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : AEStronglyMeasurable u volume) (hF : AEStronglyMeasurable F volume)
    {w : Vec d → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 < w z) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ z, ENNReal.ofReal (w z * u z ^ 2) ≤ ENNReal.ofReal A)
    (hB : ∫⁻ z, ENNReal.ofReal ((w z)⁻¹ * euclideanSq (F z)) ≤ ENNReal.ofReal B) :
    Integrable (fun z => |u z| * euclideanNorm (F z)) ∧
      ∫ z, |u z| * euclideanNorm (F z) ≤ (A + B) / 2 := by
  have hc2 : Continuous (fun z => (w z)⁻¹) := hw.inv₀ fun z => (hw0 z).ne'
  have hm1 : AEStronglyMeasurable (fun z => w z * u z ^ 2) volume :=
    hw.aestronglyMeasurable.mul (hu.pow 2)
  have hm2 : AEStronglyMeasurable (fun z => (w z)⁻¹ * euclideanSq (F z)) volume :=
    hc2.aestronglyMeasurable.mul (continuous_euclideanSq.comp_aestronglyMeasurable hF)
  have h0₁ : ∀ z, 0 ≤ w z * u z ^ 2 := fun z => mul_nonneg (hw0 z).le (sq_nonneg _)
  have h0₂ : ∀ z, 0 ≤ (w z)⁻¹ * euclideanSq (F z) := fun z =>
    mul_nonneg (inv_nonneg.2 (hw0 z).le) (zero_le_euclideanSq _)
  have hI1 := integrable_of_lintegral_ofReal hm1 h0₁ (lt_of_le_of_lt hA ENNReal.ofReal_lt_top)
  have hI2 := integrable_of_lintegral_ofReal hm2 h0₂ (lt_of_le_of_lt hB ENNReal.ofReal_lt_top)
  have hpt : ∀ z, |u z| * euclideanNorm (F z) ≤
      (w z * u z ^ 2 + (w z)⁻¹ * euclideanSq (F z)) / 2 := by
    intro z
    have h := abs_mul_le_young (hw0 z) (|u z|) (euclideanNorm (F z))
    rw [abs_mul, abs_abs, abs_of_nonneg (zero_le_euclideanNorm _), sq_abs, sq_euclideanNorm] at h
    linarith
  have hmeas : AEStronglyMeasurable (fun z => |u z| * euclideanNorm (F z)) volume :=
    (continuous_abs.comp_aestronglyMeasurable hu).mul
      (euclideanNorm_continuous.comp_aestronglyMeasurable hF)
  have hint : Integrable (fun z => |u z| * euclideanNorm (F z)) :=
    ((hI1.add hI2).div_const 2).mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_euclideanNorm _))]
      exact hpt z)
  refine ⟨hint, ?_⟩
  have hA' : ∫ z, w z * u z ^ 2 ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₁) hm1]
    exact ENNReal.toReal_le_of_le_ofReal hA0 hA
  have hB' : ∫ z, (w z)⁻¹ * euclideanSq (F z) ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₂) hm2]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hB
  calc ∫ z, |u z| * euclideanNorm (F z)
      ≤ ∫ z, (w z * u z ^ 2 + (w z)⁻¹ * euclideanSq (F z)) / 2 :=
        integral_mono hint ((hI1.add hI2).div_const 2) hpt
    _ = ((∫ z, w z * u z ^ 2) + ∫ z, (w z)⁻¹ * euclideanSq (F z)) / 2 := by
        rw [integral_div, integral_add hI1 hI2]
    _ ≤ (A + B) / 2 := by linarith

/-- **`|u| |F|` through a Gaussian weight**: `integrable_abs_mul_norm_of_weight` with
`w = e^{-γ|z|²}`. -/
theorem integrable_abs_mul_norm_of_gauss {u : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : AEStronglyMeasurable u volume) (hF : AEStronglyMeasurable F volume) {γ A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ z, ENNReal.ofReal (Real.exp (-γ * euclideanSq z) * u z ^ 2) ≤ ENNReal.ofReal A)
    (hB : ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (F z)) ≤
      ENNReal.ofReal B) :
    Integrable (fun z => |u z| * euclideanNorm (F z)) ∧
      ∫ z, |u z| * euclideanNorm (F z) ≤ (A + B) / 2 :=
  integrable_abs_mul_norm_of_weight hu hF (w := fun z => Real.exp (-γ * euclideanSq z))
    (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanSq))
    (fun _ => Real.exp_pos _) hA0 hB0 hA (by simpa only [← Real.exp_neg, neg_mul, neg_neg] using hB)

/-! ## Removing the cutoff -/

/-- **`P(t, x, ·) ψ` is integrable** when `∫ e^{-γ|z|²} ψ² < ∞` for every `γ > 0`: with
`γ = α/(8t)`, `P² e^{γ|z|²} ≤ C² t^{-d} e^{2γ|x|²} e^{-α|x - z|²/(4t)}`. -/
theorem integrable_green_mul_of_gauss {G : ℝ → Vec d → Vec d → ℝ} {C α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G C α) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (x : Vec d)
    (hGc : Continuous (G t x)) {ψ : Vec d → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * ψ z ^ 2)) :
    Integrable (fun z => G t x z * ψ z) := by
  set γ : ℝ := α / (8 * t) with hγ
  have hγ0 : 0 < γ := by positivity
  set c : ℝ := α / (4 * t) with hc
  have hc0 : 0 < c := by positivity
  set B : ℝ := (C * t ^ (-(d : ℝ) / 2)) ^ 2 * Real.exp (2 * γ * euclideanSq x) with hB
  have h := integrable_mul_of_weight (u := ψ) (k := G t x)
    (w := fun z => Real.exp (-γ * euclideanSq z))
    (h := fun z => B * Real.exp (-c * euclideanSq (x - z))) hψm hGc.aestronglyMeasurable
    (fun z => Real.exp_pos _) (hψw γ hγ0)
    ((integrable_exp_neg_mul_euclideanSq_sub hc0 x).const_mul B) (fun z => ?_)
  · exact h.congr (Eventually.of_forall fun z => mul_comm _ _)
  have hb := hGa t ht x z
  have hb0 : 0 ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * t)) :=
    (abs_nonneg _).trans hb
  have hsq : G t x z ^ 2 ≤ (C * t ^ (-(d : ℝ) / 2)) ^ 2 *
      Real.exp (-α * euclideanSq (x - z) / (4 * t)) ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h1 := euclideanSq_sub_le_two_mul z x 0
  rw [sub_zero, sub_zero, euclideanSq_sub_comm z x] at h1
  have hS := zero_le_euclideanSq (x - z)
  have hE : Real.exp (-α * euclideanSq (x - z) / (4 * t)) ^ 2 / Real.exp (-γ * euclideanSq z) ≤
      Real.exp (2 * γ * euclideanSq x) * Real.exp (-c * euclideanSq (x - z)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : -α * euclideanSq (x - z) / (4 * t) + -α * euclideanSq (x - z) / (4 * t) -
        -γ * euclideanSq z = γ * euclideanSq z - 4 * γ * euclideanSq (x - z) := by
      rw [hγ]; field_simp; ring
    have e2 : 2 * γ * euclideanSq x + -c * euclideanSq (x - z) =
        2 * γ * euclideanSq x - 2 * γ * euclideanSq (x - z) := by
      rw [hc, hγ]; field_simp; ring
    rw [e1, e2]
    nlinarith
  calc G t x z ^ 2 / Real.exp (-γ * euclideanSq z)
      ≤ (C * t ^ (-(d : ℝ) / 2)) ^ 2 * Real.exp (-α * euclideanSq (x - z) / (4 * t)) ^ 2 /
          Real.exp (-γ * euclideanSq z) :=
        div_le_div_of_nonneg_right hsq (Real.exp_pos _).le
    _ = (C * t ^ (-(d : ℝ) / 2)) ^ 2 * (Real.exp (-α * euclideanSq (x - z) / (4 * t)) ^ 2 /
          Real.exp (-γ * euclideanSq z)) := by ring
    _ ≤ (C * t ^ (-(d : ℝ) / 2)) ^ 2 *
          (Real.exp (2 * γ * euclideanSq x) * Real.exp (-c * euclideanSq (x - z))) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ = B * Real.exp (-c * euclideanSq (x - z)) := by rw [hB]; ring

/-- `χ_n ψ → ψ` under `∫ P(t, x, ·)`, with `χ_n = χ_{n+1}`. -/
theorem tendsto_integral_green_mul_cutoff {G : ℝ → Vec d → Vec d → ℝ} {t : ℝ} {x : Vec d}
    (hGc : Continuous (G t x)) {ψ : Vec d → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hGψ : Integrable (fun z => G t x z * ψ z)) :
    Tendsto (fun n : ℕ => ∫ z, G t x z *
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z * ψ z)) atTop
      (𝓝 (∫ z, G t x z * ψ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => |G t x z * ψ z|)
    (fun n => hGc.aestronglyMeasurable.mul
      (((cutoff_smooth _ _).continuous.aestronglyMeasurable).mul hψm)) hGψ.abs
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg_cr _ _ z)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one_cr _ _ z)) (abs_nonneg _)
  · obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm z)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    show G t x z * ψ z =
      G t x z * (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z * ψ z)
    rw [cutoff_eq_one _ _ (by linarith), one_mul]

/-- **The flux at a fixed time** with `χ_n = χ_{n+1}`:
`∫ a D · (χ_n g + ψ ∇χ_n) → ∫ a D · g`, and `|∫ a D · (χ_n g + ψ ∇χ_n)| ≤ Λ(L_g + 32 L_ψ)` when
`∫ |g||D| ≤ L_g`, `∫ |ψ||D| ≤ L_ψ`. -/
theorem tendsto_flux_cutoff_general (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ)
    {ψ : Vec d → ℝ} {g Dt : Vec d → Vec d} (hψm : AEStronglyMeasurable ψ volume)
    (hgm : AEStronglyMeasurable g volume) (hDm : AEStronglyMeasurable Dt volume)
    (hgD : Integrable (fun z => |euclideanNorm (g z)| * euclideanNorm (Dt z)))
    (hψD : Integrable (fun z => |ψ z| * euclideanNorm (Dt z))) {Lg Lψ : ℝ}
    (hgDb : ∫ z, |euclideanNorm (g z)| * euclideanNorm (Dt z) ≤ Lg)
    (hψDb : ∫ z, |ψ z| * euclideanNorm (Dt z) ≤ Lψ) :
    Tendsto (fun n : ℕ => ∫ z, dot ((a z).mulVec (Dt z))
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
        ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z))
      atTop (𝓝 (∫ z, dot ((a z).mulVec (Dt z)) (g z))) ∧
    ∀ n : ℕ, |∫ z, dot ((a z).mulVec (Dt z))
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
        ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)| ≤
      Λ * (Lg + 32 * Lψ) := by
  set bound : Vec d → ℝ := fun z => Λ * (|euclideanNorm (g z)| * euclideanNorm (Dt z)) +
    32 * Λ * (|ψ z| * euclideanNorm (Dt z)) with hbound
  have hbi : Integrable bound := (hgD.const_mul Λ).add (hψD.const_mul (32 * Λ))
  have hpt : ∀ (n : ℕ) z, |dot ((a z).mulVec (Dt z))
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
        ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)| ≤
      Λ * (|euclideanNorm (g z)| * euclideanNorm (Dt z)) +
        Λ * (32 / ((n : ℝ) + 1)) * (|ψ z| * euclideanNorm (Dt z)) := by
    intro n z
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := Nat.cast_add_one_pos n
    rw [dot_smul_add_smul]
    have h1 := abs_dot_coeff_le hΛ0 a z (Dt z) (g z)
    have h2 := abs_dot_coeff_le hΛ0 a z (Dt z) (gradient (Lemma914.cutoff R hR) z)
    have h3 := euclideanNorm_gradient_cutoff_le R hR z
    have hc0 := cutoff_nonneg_cr R hR z
    have hc1 := cutoff_le_one_cr R hR z
    have hn1 := zero_le_euclideanNorm (Dt z)
    have hn2 := zero_le_euclideanNorm (g z)
    rw [abs_of_nonneg hn2]
    calc |Lemma914.cutoff R hR z * dot ((a z).mulVec (Dt z)) (g z) +
          ψ z * dot ((a z).mulVec (Dt z)) (gradient (Lemma914.cutoff R hR) z)|
        ≤ |Lemma914.cutoff R hR z| * |dot ((a z).mulVec (Dt z)) (g z)| +
          |ψ z| * |dot ((a z).mulVec (Dt z)) (gradient (Lemma914.cutoff R hR) z)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (Λ * (euclideanNorm (Dt z) * euclideanNorm (g z))) +
          |ψ z| * (Λ * (euclideanNorm (Dt z) * (32 / R))) := by
          rw [abs_of_nonneg hc0]
          have h4 : |dot ((a z).mulVec (Dt z)) (gradient (Lemma914.cutoff R hR) z)| ≤
              Λ * (euclideanNorm (Dt z) * (32 / R)) :=
            h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hn1) hΛ0)
          have h5 : |dot ((a z).mulVec (Dt z)) (g z)| ≤
              Λ * (euclideanNorm (Dt z) * euclideanNorm (g z)) := h1
          have h6 : 0 ≤ |dot ((a z).mulVec (Dt z)) (g z)| := abs_nonneg _
          have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (ψ z))
          nlinarith
      _ = _ := by ring
  have h32 : ∀ n : ℕ, 32 / ((n : ℝ) + 1) ≤ 32 := fun n =>
    div_le_self (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hbnd : ∀ (n : ℕ) z, |dot ((a z).mulVec (Dt z))
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
        ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)| ≤
      bound z := fun n z => (hpt n z).trans (by
    rw [hbound]
    have := mul_nonneg (abs_nonneg (ψ z)) (zero_le_euclideanNorm (Dt z))
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h32 n) hΛ0) this
    linarith)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun z => dot ((a z).mulVec (Dt z))
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
        ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)) volume :=
    fun n => aestronglyMeasurable_dot_coeff a hDm
      ((((cutoff_smooth _ _).continuous.aestronglyMeasurable).smul hgm).add
        (hψm.smul (continuous_gradient_cutoff _ _).aestronglyMeasurable))
  refine ⟨tendsto_integral_of_dominated_convergence bound hmeas hbi
    (fun n => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hbnd n z)
    (Eventually.of_forall fun z => ?_), fun n => ?_⟩
  · -- pointwise: the first term is eventually `dot (a D) g`, the second tends to `0`
    have hsplit : ∀ n : ℕ, dot ((a z).mulVec (Dt z))
        (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
          ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z) =
        Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z *
          dot ((a z).mulVec (Dt z)) (g z) +
        ψ z * dot ((a z).mulVec (Dt z))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z) :=
      fun n => dot_smul_add_smul _ _ _ _ _
    simp_rw [hsplit]
    have hA : Tendsto (fun n : ℕ => Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z *
        dot ((a z).mulVec (Dt z)) (g z)) atTop (𝓝 (dot ((a z).mulVec (Dt z)) (g z))) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm z)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      show dot ((a z).mulVec (Dt z)) (g z) =
        Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z * dot ((a z).mulVec (Dt z)) (g z)
      rw [cutoff_eq_one _ _ (by linarith), one_mul]
    have hB : Tendsto (fun n : ℕ => ψ z * dot ((a z).mulVec (Dt z))
        (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (tendsto_const_div_cast_add_one (Λ * (|ψ z| * euclideanNorm (Dt z))))
      rw [Real.norm_eq_abs, abs_mul]
      have h2 := abs_dot_coeff_le hΛ0 a z (Dt z)
        (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)
      have h3 := euclideanNorm_gradient_cutoff_le ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z
      have hn1 := zero_le_euclideanNorm (Dt z)
      calc |ψ z| * |dot ((a z).mulVec (Dt z))
            (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)|
          ≤ |ψ z| * (Λ * (euclideanNorm (Dt z) * (32 / ((n : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 hn1) hΛ0)) (abs_nonneg _)
        _ = Λ * (|ψ z| * euclideanNorm (Dt z)) * (32 / ((n : ℝ) + 1)) := by ring
    simpa using hA.add hB
  · calc |∫ z, dot ((a z).mulVec (Dt z))
          (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
            ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z)|
        ≤ ∫ z, bound z := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hbi
            (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hbnd n z)
      _ ≤ Λ * (Lg + 32 * Lψ) := by
          rw [hbound, integral_add (hgD.const_mul Λ) (hψD.const_mul (32 * Λ)),
            integral_const_mul, integral_const_mul]
          nlinarith

/-- `∫⁻ ofReal f ≤ ofReal (∫ f)` for an integrable nonnegative `f` (in fact an equality). -/
theorem lintegral_le_of_integrable {f : Vec d → ℝ} (hf : Integrable f) (h0 : ∀ z, 0 ≤ f z) :
    ∫⁻ z, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (∫ z, f z) :=
  le_of_eq (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)).symm

/-- **The pairing of `P(t, x, ·)` with a fixed test function across a time interval** (R1): for
`ψ ∈ H¹_loc` with gradient `g`, `∫ e^{-γ|z|²}(ψ² + |g|²) < ∞` for every `γ > 0`, and
`0 < t₁ < t₂`,
`∫ P(t₂, x, ·)ψ - ∫ P(t₁, x, ·)ψ = -∫_{(t₁, t₂]} ∫ a∇_zP(t, x, z) · g(z) dz dt`,
the time integrand being integrable on `(t₁, t₂]`. -/
theorem green_pairing_sub_eq_general (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {ψ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ ψ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp ψ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (hψm : AEStronglyMeasurable ψ volume) (hgm : AEStronglyMeasurable g volume)
    (hψw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * ψ z ^ 2))
    (hgw : ∀ γ : ℝ, 0 < γ →
      Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (g z)))
    (x : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    IntegrableOn (fun t => ∫ z, dot ((a z).mulVec (D t x z)) (g z)) (Ioc t₁ t₂) ∧
    (∫ z, G t₂ x z * ψ z) - (∫ z, G t₁ x z * ψ z) =
      -∫ t in Ioc t₁ t₂, ∫ z, dot ((a z).mulVec (D t x z)) (g z) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have ht₂ : 0 < t₂ := ht₁.trans h12
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨-, hGa, -⟩ := hbd a G DxG D hG hY
  obtain ⟨γ, hγ, M, hM⟩ :=
    exists_lintegral_gaussWeight_gradY_le_Icc hE1 hΛ a hG hm hY x ht₁ h12.le
  set M' := max M 0 with hM'def
  have hM' : ∀ t ∈ Icc t₁ t₂, ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) *
      euclideanSq (D t x z)) ≤ ENNReal.ofReal M' := fun t ht =>
    (hM t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set Iψ := ∫ z, Real.exp (-γ * euclideanSq z) * ψ z ^ 2 with hIψdef
  set Ig := ∫ z, Real.exp (-γ * euclideanSq z) * euclideanSq (g z) with hIgdef
  have hIψ0 : 0 ≤ Iψ := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hIg0 : 0 ≤ Ig :=
    integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (zero_le_euclideanSq _)
  have hIψ := lintegral_le_of_integrable (hψw γ hγ)
    (fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hIg : ∫⁻ z, ENNReal.ofReal (Real.exp (-γ * euclideanSq z) * euclideanNorm (g z) ^ 2) ≤
      ENNReal.ofReal Ig := by
    simp_rw [sq_euclideanNorm]
    exact lintegral_le_of_integrable (hgw γ hγ)
      (fun z => mul_nonneg (Real.exp_pos _).le (zero_le_euclideanSq _))
  have hDmeas : ∀ t, Measurable (D t x) := fun t =>
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hcut := fun n : ℕ => cutoff_identity_general a hG hw hloc x ht₁ h12
    (Nat.cast_add_one_pos n)
  have hslice : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => ∫ z, G t x z *
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z * ψ z)) atTop
      (𝓝 (∫ z, G t x z * ψ z)) := fun t ht =>
    tendsto_integral_green_mul_cutoff (continuous_green_slice_cr hG ht x) hψm
      (integrable_green_mul_of_gauss hGa hα ht x (continuous_green_slice_cr hG ht x) hψm hψw)
  have hL := (hslice t₂ ht₂).sub (hslice t₁ ht₁)
  set K : ℝ := Λ * ((Ig + M') / 2 + 32 * ((Iψ + M') / 2)) with hK
  have hflux : ∀ t ∈ Ioc t₁ t₂, _ := fun t ht => by
    obtain ⟨hgD, hgDb⟩ := integrable_abs_mul_norm_of_gauss
      (u := fun z => euclideanNorm (g z)) (F := D t x)
      (euclideanNorm_continuous.comp_aestronglyMeasurable hgm) (hDmeas t).aestronglyMeasurable
      hIg0 hM'0 hIg (hM' t ⟨ht.1.le, ht.2⟩)
    obtain ⟨hψD, hψDb⟩ := integrable_abs_mul_norm_of_gauss (F := D t x) hψm
      (hDmeas t).aestronglyMeasurable hIψ0 hM'0 hIψ (hM' t ⟨ht.1.le, ht.2⟩)
    exact tendsto_flux_cutoff_general hΛ0 a hψm hgm (hDmeas t).aestronglyMeasurable hgD hψD
      hgDb hψDb
  have : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioc t₁ t₂)), Tendsto (fun n : ℕ => ∫ z,
      dot ((a z).mulVec (D t x z))
        (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) z • g z +
          ψ z • gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) z))
      atTop (𝓝 (∫ z, dot ((a z).mulVec (D t x z)) (g z))) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hflux t ht).1
  have hR := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc t₁ t₂)) (fun _ => K)
    (fun n => (hcut n).1.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      rw [Real.norm_eq_abs]; exact (hflux t ht).2 n) hlim
  have hfm : AEStronglyMeasurable (fun t => ∫ z, dot ((a z).mulVec (D t x z)) (g z))
      (volume.restrict (Ioc t₁ t₂)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcut n).1.aestronglyMeasurable) hlim
  refine ⟨(integrable_const K).mono' hfm (ae_restrict_of_forall_mem measurableSet_Ioc
    fun t ht => ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    exact le_of_tendsto' (hflux t ht).1.abs fun n => (hflux t ht).2 n
  · exact tendsto_nhds_unique (hL.congr fun n => (hcut n).2) hR.neg

end Duhamel

end QSH
