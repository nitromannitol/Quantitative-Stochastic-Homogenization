import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationDual
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Moment
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage

/-!
# The representation (9.3) of the corrector: testing the equations (library, piece P2 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).
The book obtains (9.3) "formally" from the Duhamel formula; the identity behind it pairs the
equation of `P(·, y, ·)` with the corrector and the corrector equation with `P(t, y, ·)`. Neither
function is smooth, so the pairings are made through `H¹₀`:

* `slice_sub_eq_of_H01` (R3a): a weak solution `u` of `(∂ₜ - ∇·a∇)u = 0` on `U × [t₁, t₂]`
  whose end slices are in `L²(U)`, tested against a time-independent `ψ ∈ H¹₀(U)` with gradient
  `h`: `∫_U u(t₂)ψ - ∫_U u(t₁)ψ = -∫_{U × (t₁, t₂]} a∇u · h`. For the smooth approximants of `ψ`
  this is `PDE.Parabolic.weak_slice`; it passes to the limit by the bound
  `|∫ f g| ≤ (s/2)∫ f² + (1/(2s))∫ g²` (`tendsto_zero_of_young`).
* `setIntegral_flux_dot_eq_zero_of_H01` (R2): the corrector equation `∇·a(e + ∇φ_e) = 0` tested
  against `ψ ∈ H¹₀(U)`, `U` of finite measure: `∫_U a(e + ∇φ_e) · ∇ψ = 0`
  (`HasWeakDivergence.setIntegral_dot_eq_zero_of_H01`).
* `h01_cutoff_mul_cr`: `χ f ∈ H¹₀(U)` for `f ∈ H¹(U)` and a smooth `χ` with compact support in `U`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

/-! ## Pairings in `L²` -/

section Young

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `|ab| ≤ (s/2)a² + (1/(2s))b²`. -/
theorem abs_mul_le_young {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    |a * b| ≤ s / 2 * a ^ 2 + s⁻¹ / 2 * b ^ 2 := by
  have hs0 := hs.ne'
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  have key : s / 2 * |a| ^ 2 + s⁻¹ / 2 * |b| ^ 2 - |a| * |b| =
      s⁻¹ / 2 * (s * |a| - |b|) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg (inv_nonneg.2 hs.le) (sq_nonneg (s * |a| - |b|))]

/-- `|x · y| ≤ (s/2)|x|² + (1/(2s))|y|²`. -/
theorem abs_dot_le_young_cr {s : ℝ} (hs : 0 < s) (x y : Vec d) :
    |dot x y| ≤ s / 2 * euclideanSq x + s⁻¹ / 2 * euclideanSq y := by
  calc |dot x y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (s / 2 * x i ^ 2 + s⁻¹ / 2 * y i ^ 2) :=
        Finset.sum_le_sum fun i _ => abs_mul_le_young hs _ _
    _ = _ := by
        simp only [euclideanSq, dot, Finset.sum_add_distrib, Finset.mul_sum, sq]

/-- **A pairing below `(s/2)A + (1/(2s))B_n` for every `s > 0` tends to `0` when `B_n → 0`.** -/
theorem tendsto_zero_of_young {P B : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ s : ℝ, 0 < s → ∀ n, |P n| ≤ s / 2 * A + s⁻¹ / 2 * B n) :
    Tendsto P atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set s := ε / (A + 1) with hsdef
  have hs : 0 < s := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hB (s * ε) (mul_pos hs hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h s hs n
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have hBn : B n < s * ε := (le_abs_self _).trans_lt h2
  have hsA : s * A < ε := by
    rw [hsdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hsB : s⁻¹ * B n < ε := by
    rw [inv_mul_lt_iff₀ hs]
    linarith
  have e1 : s / 2 * A = s * A / 2 := by ring
  have e2 : s⁻¹ / 2 * B n = s⁻¹ * B n / 2 := by ring
  rw [e1, e2] at h1
  linarith

theorem integrable_mul_of_sq {f g : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) : Integrable (fun x => f x * g x) μ := by
  refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (Eventually.of_forall fun x => ?_)
  have h := abs_mul_le_young one_pos (f x) (g x)
  rw [inv_one] at h
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  linarith

theorem integrable_dot_of_sq {F G : X → Vec d} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (hF2 : Integrable (fun x => euclideanSq (F x)) μ)
    (hG2 : Integrable (fun x => euclideanSq (G x)) μ) :
    Integrable (fun x => dot (F x) (G x)) μ := by
  refine ((hF2.add hG2).div_const 2).mono'
    (continuous_dot_cr.comp_aestronglyMeasurable (hF.prodMk hG)) (Eventually.of_forall fun x => ?_)
  have h := abs_dot_le_young_cr one_pos (F x) (G x)
  rw [inv_one] at h
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  linarith

/-- **`L²` convergence passes to the pairing with an `L²` function** (scalar case). -/
theorem tendsto_integral_mul_of_sq {f ψ : X → ℝ} {v : ℕ → X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hψ2 : Integrable (fun x => ψ x ^ 2) μ) (hv2 : ∀ n, Integrable (fun x => (v n x - ψ x) ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ x, (v n x - ψ x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * v n x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  have hfψ := integrable_mul_of_sq hf hψ hf2 hψ2
  have hdiff : ∀ n, Integrable (fun x => f x * (v n x - ψ x)) μ := fun n =>
    integrable_mul_of_sq hf ((hv n).sub hψ) hf2 (hv2 n)
  have key : Tendsto (fun n => ∫ x, f x * (v n x - ψ x) ∂μ) atTop (𝓝 0) := by
    refine tendsto_zero_of_young (A := ∫ x, f x ^ 2 ∂μ) (integral_nonneg fun x => sq_nonneg _)
      hlim fun s hs n => ?_
    have hb := norm_integral_le_of_norm_le (g := fun x => s / 2 * f x ^ 2 + s⁻¹ / 2 *
      (v n x - ψ x) ^ 2) ((hf2.const_mul (s / 2)).add ((hv2 n).const_mul (s⁻¹ / 2)))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_mul_le_young hs _ _)
    rw [integral_add (hf2.const_mul _) ((hv2 n).const_mul _), integral_const_mul,
      integral_const_mul, Real.norm_eq_abs] at hb
    exact hb
  have h := (tendsto_const_nhds (x := ∫ x, f x * ψ x ∂μ)).add key
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← integral_add hfψ (hdiff n)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- **`L²` convergence passes to the pairing with an `L²` field** (vector case). -/
theorem tendsto_integral_dot_of_sq {F h : X → Vec d} {w : ℕ → X → Vec d}
    (hF : AEStronglyMeasurable F μ) (hh : AEStronglyMeasurable h μ)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hF2 : Integrable (fun x => euclideanSq (F x)) μ)
    (hh2 : Integrable (fun x => euclideanSq (h x)) μ)
    (hw2 : ∀ n, Integrable (fun x => euclideanSq (w n x - h x)) μ)
    (hlim : Tendsto (fun n => ∫ x, euclideanSq (w n x - h x) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, dot (F x) (w n x) ∂μ) atTop (𝓝 (∫ x, dot (F x) (h x) ∂μ)) := by
  have hFh := integrable_dot_of_sq hF hh hF2 hh2
  have hdiff : ∀ n, Integrable (fun x => dot (F x) (w n x - h x)) μ := fun n =>
    integrable_dot_of_sq hF ((hw n).sub hh) hF2 (hw2 n)
  have key : Tendsto (fun n => ∫ x, dot (F x) (w n x - h x) ∂μ) atTop (𝓝 0) := by
    refine tendsto_zero_of_young (A := ∫ x, euclideanSq (F x) ∂μ)
      (integral_nonneg fun x => zero_le_euclideanSq _) hlim fun s hs n => ?_
    have hb := norm_integral_le_of_norm_le (g := fun x => s / 2 * euclideanSq (F x) + s⁻¹ / 2 *
      euclideanSq (w n x - h x)) ((hF2.const_mul (s / 2)).add ((hw2 n).const_mul (s⁻¹ / 2)))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_dot_le_young_cr hs _ _)
    rw [integral_add (hF2.const_mul _) ((hw2 n).const_mul _), integral_const_mul,
      integral_const_mul, Real.norm_eq_abs] at hb
    exact hb
  have hl := (tendsto_const_nhds (x := ∫ x, dot (F x) (h x) ∂μ)).add key
  rw [add_zero] at hl
  refine hl.congr fun n => ?_
  rw [← integral_add hFh (hdiff n)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dot, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integrable_euclideanSq_of_memLp_cr {F : X → Vec d} (hF : MemLp F 2 μ) :
    Integrable (fun x => euclideanSq (F x)) μ := by
  unfold euclideanSq dot
  exact integrable_finsetSum _ fun i _ => (hF.eval i).integrable_mul (hF.eval i)

theorem integrable_euclideanSq_of_components {F : X → Vec d}
    (hF : ∀ i, MemLp (fun x => F x i) 2 μ) : Integrable (fun x => euclideanSq (F x)) μ := by
  unfold euclideanSq dot
  exact integrable_finsetSum _ fun i _ => (hF i).integrable_mul (hF i)

theorem aestronglyMeasurable_of_components {F : X → Vec d}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) : AEStronglyMeasurable F μ := by
  have h : AEMeasurable F μ := aemeasurable_pi_iff.2 fun i => (hF i).aemeasurable
  exact h.aestronglyMeasurable

end Young

/-! ## R3a: a parabolic solution tested against `H¹₀` -/

section Slice

variable {Λ : ℝ}

theorem gradient_continuous_of_isSpatialTest {U : Set (Vec d)} {v : Vec d → ℝ}
    (hv : IsSpatialTest U v) : Continuous (gradient v) :=
  continuous_pi fun i => (isSpatialTest_coordinateDerivative hv i).1.continuous

/-- **A parabolic solution tested against a time-independent `H¹₀` function** (R3a): for a weak
solution `u` of `(∂ₜ - ∇·a∇)u = 0` on `U × [t₁, t₂]` with `u(·, t₁), u(·, t₂) ∈ L²(U)` and
`ψ ∈ H¹₀(U)` with gradient `h`,
`∫_U u(t₂)ψ - ∫_U u(t₁)ψ = -∫_{U × (t₁, t₂]} a∇u · h`. -/
theorem slice_sub_eq_of_H01 (a : CoefficientField d Λ) {U : Set (Vec d)} (hU : IsOpen U)
    {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (u : PDE.ParH1Function U (Icc t₁ t₂))
    (hu : IsParabolicSolution a U (Icc t₁ t₂) u (fun _ => 0))
    (hu₁ : MemLp (fun x => u.toFun (x, t₁)) 2 (volume.restrict U))
    (hu₂ : MemLp (fun x => u.toFun (x, t₂)) 2 (volume.restrict U))
    {ψ : Vec d → ℝ} {h : Vec d → Vec d} (hψ : H01 U ψ h) :
    (∫ x in U, u.toFun (x, t₂) * ψ x) - (∫ x in U, u.toFun (x, t₁) * ψ x) =
      -∫ z in U ×ˢ Ioc t₁ t₂, dot ((a z.1).mulVec (u.grad z)) (h z.1) := by
  obtain ⟨hψ2, hh2, -, v, hv, hvL, hvg⟩ := hψ
  have hweak := isParabolicWeakSolution_of_isParabolicSolution a hu
  have hUm : MeasurableSet U := hU.measurableSet
  -- the identity for the smooth approximants
  have hid : ∀ n, (∫ x in U, u.toFun (x, t₂) * v n x) - (∫ x in U, u.toFun (x, t₁) * v n x) =
      -∫ z in U ×ˢ Ioc t₁ t₂, dot ((a z.1).mulVec (u.grad z)) (gradient (v n) z.1) := fun n =>
    (PDE.Parabolic.weak_slice d 1 (max Λ 1) U hU (Icc t₁ t₂) ordConnected_Icc
      (fun z : Vec d × ℝ => a z.1) (isParabolicCoeff_coefficientField a U (Icc t₁ t₂)) u hweak
      (v n) ((hv n).1.of_le (by exact_mod_cast le_top)) (hv n).2.1 (hv n).2.2 t₁ t₂
      ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12).2
  -- the slices
  have hvm : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1
  have hslice : ∀ {f : Vec d → ℝ}, MemLp f 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, f x * v n x) atTop (𝓝 (∫ x in U, f x * ψ x)) := by
    intro f hf
    refine tendsto_integral_mul_of_sq hf.aestronglyMeasurable hψ2.aestronglyMeasurable
      (fun n => (hvm n).aestronglyMeasurable) hf.integrable_sq hψ2.integrable_sq
      (fun n => ((hvm n).sub hψ2).integrable_sq) ?_
    exact hvL
  have hL := (hslice hu₂).sub (hslice hu₁)
  -- the flux
  set μ2 : Measure (Vec d × ℝ) := volume.restrict (U ×ˢ Ioc t₁ t₂) with hμ2
  have hprod : μ2 = (volume.restrict U).prod (volume.restrict (Ioc t₁ t₂)) := by
    rw [hμ2, Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hle : μ2 ≤ volume.restrict (U ×ˢ Icc t₁ t₂) :=
    Measure.restrict_mono (prod_mono subset_rfl Ioc_subset_Icc_self) le_rfl
  have hgrad : ∀ i, MemLp (fun z => u.grad z i) 2 μ2 := fun i => (u.gradMemL2 i).mono_measure hle
  have hcoef : ∀ i j, AEStronglyMeasurable (fun z : Vec d × ℝ => a z.1 i j) μ2 := fun i j =>
    Lemma914.aestronglyMeasurable_coeff a i j μ2 Measure.restrict_le_self
  have hFm : AEStronglyMeasurable (fun z : Vec d × ℝ => (a z.1).mulVec (u.grad z)) μ2 := by
    refine aestronglyMeasurable_of_components fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (hcoef i j).mul (hgrad j).aestronglyMeasurable
  have hF2 : Integrable (fun z : Vec d × ℝ => euclideanSq ((a z.1).mulVec (u.grad z))) μ2 := by
    refine ((integrable_euclideanSq_of_components hgrad).const_mul (Λ ^ 2)).mono'
      (continuous_dot_cr.comp_aestronglyMeasurable (hFm.prodMk hFm))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_euclideanSq _)]
    exact euclideanSq_coefficient_mulVec_le_sq a z.1 (u.grad z)
  have hhm : AEStronglyMeasurable (fun z : Vec d × ℝ => h z.1) μ2 := by
    rw [hprod]
    exact hh2.aestronglyMeasurable.comp_fst
  have hh2' : Integrable (fun x => euclideanSq (h x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp_cr hh2
  have hhsq : Integrable (fun z : Vec d × ℝ => euclideanSq (h z.1)) μ2 := by
    rw [hprod]
    exact hh2'.comp_fst _
  have hgm : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict U) := fun n =>
    memLp_pi_iff.mpr fun i =>
      (isSpatialTest_coordinateDerivative (hv n) i).1.continuous.memLp_of_hasCompactSupport
        (isSpatialTest_coordinateDerivative (hv n) i).2.1
  have hdsq : ∀ n, Integrable (fun x => euclideanSq (gradient (v n) x - h x))
      (volume.restrict U) := fun n => integrable_euclideanSq_of_memLp_cr ((hgm n).sub hh2)
  have hvol : (volume.restrict (Ioc t₁ t₂)).real univ = t₂ - t₁ := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 h12.le)]
  have hF := tendsto_integral_dot_of_sq (μ := μ2) (F := fun z => (a z.1).mulVec (u.grad z))
    (h := fun z => h z.1) (w := fun n z => gradient (v n) z.1) hFm hhm
    (fun n => (gradient_continuous_of_isSpatialTest (hv n)).comp continuous_fst
      |>.aestronglyMeasurable) hF2 hhsq
    (fun n => by rw [hprod]; exact (hdsq n).comp_fst _) (by
      have e : ∀ n, ∫ z, euclideanSq (gradient (v n) z.1 - h z.1) ∂μ2 =
          (t₂ - t₁) * ∫ x in U, euclideanSq (gradient (v n) x - h x) := fun n => by
        rw [hprod, integral_fun_fst (f := fun x => euclideanSq (gradient (v n) x - h x)), hvol,
          smul_eq_mul]
      simp_rw [e]
      have := hvg.const_mul (t₂ - t₁)
      rw [mul_zero] at this
      exact this)
  have hR := hF.neg
  have hEq : ∀ n, (∫ x in U, u.toFun (x, t₂) * v n x) - (∫ x in U, u.toFun (x, t₁) * v n x) =
      -∫ z, dot ((a z.1).mulVec (u.grad z)) (gradient (v n) z.1) ∂μ2 := hid
  exact tendsto_nhds_unique (hL.congr hEq) hR

end Slice

/-! ## R2: the corrector equation tested against `H¹₀` -/

section Flux

variable {Λ : ℝ}

/-- **The corrector equation tested against `H¹₀`** (R2): if `∇·a(e + g) = 0` weakly in `ℝ^d`,
`g ∈ L²(U)` and `U` has finite measure, then `∫_U a(e + g) · h = 0` for every `ψ ∈ H¹₀(U)` with
gradient `h`. -/
theorem setIntegral_flux_dot_eq_zero_of_H01 (a : CoefficientField d Λ) (e : Vec d)
    {g : Vec d → Vec d}
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    {U : Set (Vec d)} (hUf : volume U ≠ ⊤) (hg : MemLp g 2 (volume.restrict U))
    {ψ : Vec d → ℝ} {h : Vec d → Vec d} (hψ : H01 U ψ h) :
    ∫ x in U, dot ((a x).mulVec (e + g x)) (h x) = 0 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf
  have heg : MemLp (fun x => e + g x) 2 (volume.restrict U) := (memLp_const e).add hg
  have hF : MemLp (fun x => (a x).mulVec (e + g x)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply a heg i
  exact HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hF hdiv.mono_univ hψ

/-- **Cutoff of a slice**: for `f ∈ L²(U)` with weak gradient `g ∈ L²(U)` in `ℝ^d` and a smooth
`χ` with compact support in the open set `U`, `χ f ∈ H¹₀(U)` with gradient `χ g + f ∇χ`. -/
theorem h01_cutoff_mul_cr {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hw : HasWeakGradient univ f g) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    H01 U (fun x => χ x * f x) (fun x => χ x • g x + f x • gradient χ x) :=
  h01_cutoff_mul_of_isOpen hU hf (fun i => hg.eval i) hw.mono_univ hχ hχc hχU

end Flux

end CorrectorRepresentation

end QSH
