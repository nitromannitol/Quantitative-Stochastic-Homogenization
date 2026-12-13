import QuantitativeStochasticHomogenization.AppD.PropositionD1Integer
import PDEFoundation.Analysis.NativeLpInjectedDuality

/-!
# Appendix D: the duality `(L^q)^* = L^p` on `ℝ^d` through a Gaussian weight

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proof of Proposition D.1 for `α ∈ ℕ`, Step 1 (AKM.txt 29765-29793), which uses
Remark B.6 (AKM.txt 28349-28356) for `W^{-α,p}(ℝ^d)`. This file is part of the fill F1, whose
statement is `remark_B_6_integer_euclidean` (AppD/RemarkB6Euclidean.lean): here the Hahn–Banach
theorem and the duality `(L^q)^* = L^p` on `ℝ^d` (`exists_lpDensity_euclidean`).

The duality of the elliptic regularity library (`PDE.exists_nativeLp_density_through_injective`) is
for finite measures. On `ℝ^d` it is applied to the probability measure `μ = Φ(1, ·) dx`
(`dualMeasure`): `f ↦ Φ(1, ·)^{-1/q} f` is an isometry `L^q(dx) → L^q(μ)`
(`eLpNorm_dualMeasure_eq`), and a density `G ∈ L^p(μ)` comes back as `Φ(1, ·)^{1/p} G ∈ L^p(dx)`
with the same norm.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The weight `w = Φ(1, ·)`. -/
def dualWeight (x : Vec d) : ℝ := euclideanHeatKernel 1 x

theorem dualWeight_pos (x : Vec d) : 0 < dualWeight x := by
  unfold dualWeight euclideanHeatKernel
  positivity

theorem continuous_dualWeight : Continuous (dualWeight (d := d)) := by
  unfold dualWeight euclideanHeatKernel euclideanSq dot
  fun_prop

theorem measurable_dualWeight : Measurable (dualWeight (d := d)) :=
  continuous_dualWeight.measurable

/-- The probability measure `μ = Φ(1, ·) dx`. -/
def dualMeasure : Measure (Vec d) :=
  volume.withDensity fun x => ENNReal.ofReal (dualWeight x)

instance : IsProbabilityMeasure (dualMeasure (d := d)) := by
  constructor
  rw [dualMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_ofReal_euclideanHeatKernel_appD (d := d) one_pos

theorem dualMeasure_ac : (dualMeasure : Measure (Vec d)) ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem volume_ac_dualMeasure : (volume : Measure (Vec d)) ≪ dualMeasure := by
  intro s hs
  rw [dualMeasure, withDensity_apply_eq_zero'
    (measurable_dualWeight.ennreal_ofReal).aemeasurable] at hs
  have h : {x : Vec d | ENNReal.ofReal (dualWeight x) ≠ 0} = univ := by
    ext x
    simp [dualWeight_pos x]
  rwa [h, univ_inter] at hs

/-- `w ⋅ (w^{-1/r} |φ|)^r = |φ|^r`. -/
theorem ofReal_dualWeight_mul_enorm_rpow {r : ℝ} (hr : 0 < r) (x : Vec d) (a : ℝ) :
    ENNReal.ofReal (dualWeight x) * ‖dualWeight x ^ (-1 / r) * a‖ₑ ^ r = ‖a‖ₑ ^ r := by
  have hw := dualWeight_pos x
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← mul_assoc,
    Real.enorm_of_nonneg (Real.rpow_nonneg hw.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw.le _) hr.le, ← Real.rpow_mul hw.le,
    div_mul_cancel₀ _ hr.ne', ← ENNReal.ofReal_mul hw.le, Real.rpow_neg_one,
    mul_inv_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]

/-- The isometry `L^r(dx) → L^r(μ)`, `φ ↦ w^{-1/r} φ`, on the level of the integrals. -/
theorem lintegral_dualMeasure_eq {r : ℝ} (hr : 0 < r) {φ : Vec d → ℝ}
    (hφ : AEMeasurable φ volume) :
    ∫⁻ x, ‖dualWeight x ^ (-1 / r) * φ x‖ₑ ^ r ∂dualMeasure = ∫⁻ x, ‖φ x‖ₑ ^ r := by
  have hm : AEMeasurable (fun x => ‖dualWeight x ^ (-1 / r) * φ x‖ₑ ^ r) volume :=
    ((measurable_dualWeight.pow_const _).aemeasurable.mul hφ).enorm.pow_const _
  rw [dualMeasure, lintegral_withDensity_eq_lintegral_mul₀
    measurable_dualWeight.ennreal_ofReal.aemeasurable hm]
  exact lintegral_congr fun x => ofReal_dualWeight_mul_enorm_rpow hr x (φ x)

/-- The isometry `L^r(dx) → L^r(μ)`, `φ ↦ w^{-1/r} φ`. -/
theorem eLpNorm_dualMeasure_eq {r : ℝ} (hr : 0 < r) {φ : Vec d → ℝ}
    (hφ : AEStronglyMeasurable φ volume) :
    eLpNorm (fun x => dualWeight x ^ (-1 / r) * φ x) (ENNReal.ofReal r) dualMeasure =
      eLpNorm φ (ENNReal.ofReal r) volume := by
  have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hm : AEStronglyMeasurable (fun x => dualWeight x ^ (-1 / r) * φ x) dualMeasure :=
    ((measurable_dualWeight.pow_const _).aestronglyMeasurable.mono_ac dualMeasure_ac).mul
      (hφ.mono_ac dualMeasure_ac)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hφ,
    ENNReal.toReal_ofReal hr.le, lintegral_dualMeasure_eq hr hφ.aemeasurable]

theorem memLp_dualMeasure_of_memLp {r : ℝ} (hr : 0 < r) {φ : Vec d → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal r) volume) :
    MemLp (fun x => dualWeight x ^ (-1 / r) * φ x) (ENNReal.ofReal r) dualMeasure := by
  have h1 : AEStronglyMeasurable (fun x => dualWeight x ^ (-1 / r) * φ x) dualMeasure :=
    ((measurable_dualWeight.pow_const _).aestronglyMeasurable.mono_ac dualMeasure_ac).mul
      (hφ.aestronglyMeasurable.mono_ac dualMeasure_ac)
  have h2 : eLpNorm (fun x => dualWeight x ^ (-1 / r) * φ x) (ENNReal.ofReal r) dualMeasure <
      ⊤ := by
    rw [eLpNorm_dualMeasure_eq hr hφ.aestronglyMeasurable]
    exact hφ
  exact h2

/-- The way back: `‖w^{1/r} G‖_{L^r(dx)} = ‖G‖_{L^r(μ)}`. -/
theorem eLpNorm_dualWeight_mul_eq {r : ℝ} (hr : 0 < r) {G : Vec d → ℝ}
    (hG : AEStronglyMeasurable G dualMeasure) :
    eLpNorm (fun x => dualWeight x ^ (1 / r) * G x) (ENNReal.ofReal r) volume =
      eLpNorm G (ENNReal.ofReal r) dualMeasure := by
  have hGv : AEStronglyMeasurable G volume := hG.mono_ac volume_ac_dualMeasure
  rw [← eLpNorm_dualMeasure_eq hr (φ := fun x => dualWeight x ^ (1 / r) * G x)
    ((measurable_dualWeight.pow_const _).aestronglyMeasurable.mul hGv)]
  congr 1
  funext x
  have hw := dualWeight_pos x
  rw [← mul_assoc, ← Real.rpow_add hw, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Hahn–Banach and `(L^q)^* = L^p` on `ℝ^d`** (part of the fill F1 of Step 1 of the proof of
Proposition D.1 for `α ∈ ℕ`, AKM.txt 29766-29775; the statement of F1 is
`remark_B_6_integer_euclidean`). Let `D : E → (L^q(ℝ^d))^N` be linear and injective up to null
sets, with `q = p/(p-1)`, and let `L` be a linear functional on `E` with
`|L e| ≤ M Σ_i ‖D_i e‖_{L^q}`. Then `L e = Σ_i ∫ F_i D_i e` for some `F_i ∈ L^p(ℝ^d)` with
`‖F_i‖_{L^p} ≤ N M`. The duality is taken on the probability measure `Φ(1, ·) dx`. -/
theorem exists_lpDensity_euclidean {N : ℕ} {p : ℝ} (hp : 1 < p) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (D : E →ₗ[ℝ] (Fin N → Vec d → ℝ))
    (hD : ∀ e i, MemLp (D e i) (ENNReal.ofReal (p / (p - 1))) volume)
    (hinj : ∀ e, (∀ i, D e i =ᵐ[volume] 0) → e = 0)
    (L : E →ₗ[ℝ] ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hL : ∀ e, |L e| ≤
      M * ∑ i, (eLpNorm (D e i) (ENNReal.ofReal (p / (p - 1))) volume).toReal) :
    ∃ F : Fin N → Vec d → ℝ, (∀ i, MemLp (F i) (ENNReal.ofReal p) volume) ∧
      (∀ e, L e = ∑ i, ∫ x, F i x * D e i x) ∧
      ∀ i, eLpNorm (F i) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N * M) := by
  set q := p / (p - 1) with hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := (one_lt_div hp1).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq1.le⟩
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  set μ : Measure (Vec d) := dualMeasure with hμ
  set V : E → Vec d → Vec N := fun e x i => dualWeight x ^ (-1 / q) * D e i x with hV
  have hVi : ∀ e i, MemLp (fun x => V e x i) (ENNReal.ofReal q) μ := fun e i =>
    memLp_dualMeasure_of_memLp hq0 (hD e i)
  have hVmem : ∀ e, MemLp (fun x => PDE.Vec.toHilbertVec (V e x)) (ENNReal.ofReal q) μ := fun e =>
    memLp_piLp_iff.mpr fun i => hVi e i
  let A : E →ₗ[ℝ] Lp (PDE.HilbertVec N) (ENNReal.ofReal q) μ :=
    { toFun := fun e => (hVmem e).toLp _
      map_add' := fun e e' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        ext i
        simp [hV, map_add, mul_add, PDE.Vec.toHilbertVec]
      map_smul' := fun a e => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        ext i
        simp [hV, map_smul, PDE.Vec.toHilbertVec]
        ring }
  have hAe : ∀ e, A e = (hVmem e).toLp _ := fun e => rfl
  have hcoord : ∀ e i, eLpNorm (D e i) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ‖A e‖ := by
    intro e i
    rw [← eLpNorm_dualMeasure_eq hq0 (hD e i).aestronglyMeasurable, hAe, Lp.norm_toLp,
      ENNReal.ofReal_toReal (hVmem e).eLpNorm_ne_top]
    refine eLpNorm_mono (hVi e i).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs, PDE.HilbertVec.norm_eq_vecEuclideanNorm,
      PDE.HilbertVec.toVec_toHilbertVec]
    exact PDE.abs_apply_le_vecEuclideanNorm (V e x) i
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun e he => hinj e fun i => ?_
    have h := hcoord e i
    rw [he, norm_zero, ENNReal.ofReal_zero] at h
    exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp
      (le_antisymm h zero_le)
  let : NormedAddCommGroup E :=
    NormedAddCommGroup.induced E (Lp (PDE.HilbertVec N) (ENNReal.ofReal q) μ) A hA
  let : NormedSpace ℝ E := NormedSpace.induced ℝ E (Lp (PDE.HilbertVec N) (ENNReal.ofReal q) μ) A
  have hbound : ∀ e : E, ‖L e‖ ≤ N * M * ‖e‖ := by
    intro e
    change |L e| ≤ N * M * ‖A e‖
    calc |L e| ≤ M * ∑ i, (eLpNorm (D e i) (ENNReal.ofReal q) volume).toReal := hL e
      _ ≤ M * ∑ _i : Fin N, ‖A e‖ := by
          gcongr with i
          exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (hcoord e i)
      _ = N * M * ‖A e‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let Lc : E →L[ℝ] ℝ := L.mkContinuous (N * M) hbound
  have hLnorm : ‖Lc‖ ≤ N * M := LinearMap.mkContinuous_norm_le L (by positivity) hbound
  obtain ⟨G, hGm, hGLp, hrep, hGnorm⟩ :=
    PDE.exists_nativeLp_density_through_injective (μ := μ) (d := N) (p := p) hp A hA Lc
  set F : Fin N → Vec d → ℝ := fun i x => -(dualWeight x ^ (1 / p) * G x i) with hF
  -- each coordinate of `G` is in `L^p(μ)`, with norm at most `‖Lc‖`
  have hGi : ∀ i, eLpNorm (fun x => G x i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (N * M) := by
    intro i
    calc eLpNorm (fun x => G x i) (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p) μ := by
          refine eLpNorm_mono_real (hGm i) fun x => ?_
          rw [Real.norm_eq_abs]
          exact PDE.abs_apply_le_vecEuclideanNorm (G x) i
      _ = ENNReal.ofReal ‖Lc‖ := by
          rw [← hGnorm, ENNReal.ofReal_toReal hGLp.eLpNorm_ne_top]
      _ ≤ ENNReal.ofReal (N * M) := ENNReal.ofReal_le_ofReal hLnorm
  have hFnorm : ∀ i, eLpNorm (F i) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N * M) := by
    intro i
    have h : eLpNorm (F i) (ENNReal.ofReal p) volume =
        eLpNorm (fun x => G x i) (ENNReal.ofReal p) μ := by
      rw [hF]
      simp only
      rw [show (fun x => -(dualWeight x ^ (1 / p) * G x i)) =
        -(fun x => dualWeight x ^ (1 / p) * G x i) from rfl, eLpNorm_neg]
      exact eLpNorm_dualWeight_mul_eq hp0 (hGm i)
    rw [h]
    exact hGi i
  have hFmem : ∀ i, MemLp (F i) (ENNReal.ofReal p) volume := by
    intro i
    exact (hFnorm i).trans_lt ENNReal.ofReal_lt_top
  refine ⟨F, hFmem, fun e => ?_, hFnorm⟩
  -- the representation
  have h1 : Lc e = L e := rfl
  have h2 : ∫ x, PDE.vecDot (G x) ((A e x).toVec) ∂μ = ∫ x, PDE.vecDot (G x) (V e x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hVmem e)] with x hx
    rw [hAe, hx]
    rfl
  have h3 : ∫ x, PDE.vecDot (G x) (V e x) ∂μ =
      ∫ x, ∑ i, dualWeight x ^ (1 / p) * G x i * D e i x := by
    rw [hμ, dualMeasure]
    rw [show (fun x => ENNReal.ofReal (dualWeight x)) =
      fun x => ((dualWeight x).toNNReal : ℝ≥0∞) from rfl]
    rw [integral_withDensity_eq_integral_smul measurable_dualWeight.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hw := dualWeight_pos x
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hw.le, PDE.vecDot, hV,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : dualWeight x * dualWeight x ^ (-1 / q) = dualWeight x ^ (1 / p) := by
      have he : (1 / p : ℝ) = 1 + -1 / q := by
        rw [hq]
        field_simp
        ring
      rw [he, Real.rpow_add hw, Real.rpow_one]
    calc dualWeight x * (G x i * (dualWeight x ^ (-1 / q) * D e i x))
        = (dualWeight x * dualWeight x ^ (-1 / q)) * G x i * D e i x := by ring
      _ = _ := by rw [hexp]
  have hint : ∀ i, Integrable (fun x => dualWeight x ^ (1 / p) * G x i * D e i x) volume := by
    intro i
    have h := (hFmem i).integrable_mul (hD e i)
    have h' := h.neg
    refine h'.congr (Eventually.of_forall fun x => ?_)
    simp [hF]
  rw [← h1, hrep e, h2, h3, integral_finsetSum _ fun i _ => hint i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [hF]

end QSH
