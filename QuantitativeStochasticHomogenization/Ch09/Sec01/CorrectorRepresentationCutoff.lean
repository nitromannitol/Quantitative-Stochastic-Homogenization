import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationTail
import QuantitativeStochasticHomogenization.Ch01.Sec03.DirichletEnergyCorrectorBounds

/-!
# The representation (9.3) of the corrector: the cutoff identity (library, piece P3 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).
b23 in its restated form (b23r, RULING b23-R4): the limit `T → ∞` in probability
(`TendstoInMeasure`) for every `x, s, s'`; the integrability conjuncts almost surely, as before.
With `χ = χ_R` the cutoff of the elliptic regularity library (`Lemma914.cutoff`), the equation of
`P(·, y, ·)` tested against `χ φ_e` (R3a, `slice_sub_eq_of_H01`) and the corrector equation tested
against `χ P(t, y, ·)` (R2, `setIntegral_flux_dot_eq_zero_of_H01`) combine, with the symmetry of
`a`, into

`∫ P(t₂, y, ·) χ φ - ∫ P(t₁, y, ·) χ φ =
  ∫_{t₁}^{t₂} ∫ (χ a e · ∇P + P a(e + ∇φ) · ∇χ - φ a∇P · ∇χ)`

(`cutoff_identity_corrector`). This file collects the ingredients: `L²` slices of `P` and `∇P`,
the properties of `χ_R`, and the integrability of the flux on the slab.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

/-! ## Slices -/

/-- A continuous function is in `L²` of every ball. -/
theorem memLp_ball_of_continuous {f : Vec d → ℝ} (hf : Continuous f) (r : ℝ) :
    MemLp f 2 (volume.restrict (ball (0 : Vec d) r)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) r).exists_bound_of_continuousOn
    hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 r)
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_ball 0 r) fun x hx =>
      hC x (ball_subset_metric_closedBall 0 r hx))

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d}

/-- The slices `P(t, y, ·)`, `t > 0`, are continuous. -/
theorem continuous_green_slice (hG : IsParabolicGreenFunction a G DxG D) {t : ℝ} (ht : 0 < t)
    (y : Vec d) : Continuous (G t y) :=
  hG.continuousOn.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    fun _ => ⟨ht, mem_univ _⟩

/-- `|v_i|² ≤ |v|²`. -/
theorem sq_apply_le_euclideanSq (v : Vec d) (i : Fin d) : v i ^ 2 ≤ euclideanSq v := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **`∇_zP(t, y, ·) ∈ L²(ℝ^d)`** for every `t > 0` (from `exists_lintegral_expWeight_gradY_le`). -/
theorem memLp_gradY (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (y : Vec d) {t : ℝ} (ht : 0 < t) : MemLp (D t y) 2 volume := by
  obtain ⟨M, hM⟩ := exists_lintegral_expWeight_gradY_le hE1 hΛ a hG hm hY y (t₂ := t) ht
  have hb := hM t ⟨le_rfl, le_rfl⟩
  have hDm : Measurable (D t y) := hm.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))
  have hsq : Integrable (fun z => euclideanSq (D t y z)) := by
    refine ⟨(continuous_euclideanSq.measurable.comp hDm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => euclideanSq_nonneg_cr _)]
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) hb)
      ENNReal.ofReal_lt_top
    have h1 : 1 ≤ Real.exp (euclideanNorm z) := Real.one_le_exp (euclideanNorm_nonneg_cr z)
    have h0 := euclideanSq_nonneg_cr (D t y z)
    nlinarith
  refine memLp_pi_iff.2 fun i => ?_
  have hi : AEStronglyMeasurable (fun z => D t y z i) volume :=
    ((measurable_pi_apply i).comp hDm).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hi).2
    (hsq.mono' (hi.pow 2) (Eventually.of_forall fun z => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_apply_le_euclideanSq _ i

end Green

/-! ## The cutoff `χ_R` -/

section Cutoff

theorem cutoff_smooth (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (Lemma914.cutoff (d := d) R hR) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).smooth

theorem cutoff_hasCompactSupport (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (Lemma914.cutoff (d := d) R hR) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).hasCompactSupport

theorem cutoff_nonneg (R : ℝ) (hR : 0 < R) (x : Vec d) : 0 ≤ Lemma914.cutoff R hR x :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).nonneg x

theorem cutoff_le_one (R : ℝ) (hR : 0 < R) (x : Vec d) : Lemma914.cutoff R hR x ≤ 1 :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).le_one x

theorem cutoff_eq_one (R : ℝ) (hR : 0 < R) {x : Vec d} (hx : euclideanNorm x < R) :
    Lemma914.cutoff R hR x = 1 :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).eq_one_on_inner x
    (Lemma914.mem_euclideanBall_of_norm_lt hx)

theorem euclideanNorm_gradient_cutoff_le (R : ℝ) (hR : 0 < R) (x : Vec d) :
    euclideanNorm (gradient (Lemma914.cutoff R hR) x) ≤ 32 / R :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).gradient_bound x

theorem tsupport_cutoff_subset_ball (R : ℝ) (hR : 0 < R) :
    tsupport (Lemma914.cutoff (d := d) R hR) ⊆ ball (0 : Vec d) (3 * R) := by
  refine (Lemma914.tsupport_cutoff_subset R hR).trans fun x hx => ?_
  have h := Lemma914.norm_lt_of_mem_euclideanBall hx (by positivity)
  show euclideanNorm (x - 0) < 3 * R
  rw [sub_zero]
  linarith

theorem cutoff_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∉ ball (0 : Vec d) (3 * R)) : Lemma914.cutoff R hR x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_cutoff_subset_ball R hR h)

theorem gradient_cutoff_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∉ ball (0 : Vec d) (3 * R)) : gradient (Lemma914.cutoff R hR) x = 0 :=
  Lemma914.spaceGradC1_eq_zero_of_notMem fun h => hx (tsupport_cutoff_subset_ball R hR h)

theorem continuous_gradient_cutoff (R : ℝ) (hR : 0 < R) :
    Continuous (gradient (Lemma914.cutoff (d := d) R hR)) :=
  gradient_continuous_of_isSpatialTest (U := univ)
    ⟨cutoff_smooth R hR, cutoff_hasCompactSupport R hR, subset_univ _⟩

end Cutoff

/-! ## The flux on the slab -/

section Flux

variable {Λ : ℝ}

/-- **The flux of a parabolic `H¹` function against a time-independent `L²` field is integrable on
`U × (t₁, t₂]`.** -/
theorem integrable_flux_slab (a : CoefficientField d Λ) {U : Set (Vec d)} {t₁ t₂ : ℝ}
    (u : PDE.ParH1Function U (Icc t₁ t₂)) {h : Vec d → Vec d}
    (hh2 : MemLp h 2 (volume.restrict U)) :
    Integrable (fun z : Vec d × ℝ => dot ((a z.1).mulVec (u.grad z)) (h z.1))
      (volume.restrict (U ×ˢ Ioc t₁ t₂)) := by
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
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanSq_nonneg_cr _)]
    exact euclideanSq_coefficient_mulVec_le_sq a z.1 (u.grad z)
  have hhm : AEStronglyMeasurable (fun z : Vec d × ℝ => h z.1) μ2 := by
    rw [hprod]
    exact hh2.aestronglyMeasurable.comp_fst
  have hhsq : Integrable (fun z : Vec d × ℝ => euclideanSq (h z.1)) μ2 := by
    rw [hprod]
    exact (integrable_euclideanSq_of_memLp hh2).comp_fst _
  exact integrable_dot_of_sq hFm hhm hF2 hhsq

end Flux

/-! ## The identity at a fixed cutoff -/

section Identity

variable {Λ : ℝ}

theorem dot_comm_cr (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot_smul_add_smul (u v w : Vec d) (c c' : ℝ) :
    dot u (c • v + c' • w) = c * dot u v + c' * dot u w := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem dot_mulVec_add_left (A : Mat d) (e g v : Vec d) :
    dot (A.mulVec (e + g)) v = dot (A.mulVec e) v + dot (A.mulVec g) v := by
  rw [Matrix.mulVec_add]
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply]
    ring

/-- The pointwise algebra of the combination (symmetry of `a`). -/
theorem combination_eq (a : CoefficientField d Λ) (x e gx Dx vx : Vec d) (c G φ : ℝ) :
    c * dot ((a x).mulVec e) Dx + G * dot ((a x).mulVec (e + gx)) vx -
        φ * dot ((a x).mulVec Dx) vx =
      dot ((a x).mulVec (e + gx)) (c • Dx + G • vx) - dot ((a x).mulVec Dx) (c • gx + φ • vx) := by
  have hs : dot ((a x).mulVec Dx) gx = dot ((a x).mulVec gx) Dx := by
    rw [dot_comm_cr, dot_mulVec_comm_of_symm (a.symmetric x), dot_comm_cr]
  rw [dot_smul_add_smul, dot_smul_add_smul, dot_mulVec_add_left (a x) e gx Dx, hs]
  ring

/-- **The cutoff identity** (R3b at a fixed cutoff `χ = χ_R`): for a weak solution `φ` of the
corrector equation `∇·a(e + ∇φ) = 0` with `φ, ∇φ ∈ L²_loc`, and `0 < t₁ < t₂`,
`∫ P(t₂, y, ·) χ φ - ∫ P(t₁, y, ·) χ φ =
  ∫_{(t₁, t₂]} ∫ (χ a e · ∇P + P a(e + ∇φ) · ∇χ - φ a∇P · ∇χ)`. -/
theorem cutoff_identity_corrector (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (e : Vec d) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ φ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (y : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t => ∫ x, (Lemma914.cutoff R hR x * dot ((a x).mulVec e) (D t y x) +
        G t y x * dot ((a x).mulVec (e + g x)) (gradient (Lemma914.cutoff R hR) x) -
        φ x * dot ((a x).mulVec (D t y x)) (gradient (Lemma914.cutoff R hR) x))) (Ioc t₁ t₂) ∧
    (∫ x, G t₂ y x * (Lemma914.cutoff R hR x * φ x)) -
        (∫ x, G t₁ y x * (Lemma914.cutoff R hR x * φ x)) =
      ∫ t in Ioc t₁ t₂, ∫ x, (Lemma914.cutoff R hR x * dot ((a x).mulVec e) (D t y x) +
        G t y x * dot ((a x).mulVec (e + g x)) (gradient (Lemma914.cutoff R hR) x) -
        φ x * dot ((a x).mulVec (D t y x)) (gradient (Lemma914.cutoff R hR) x)) := by
  set χ := Lemma914.cutoff (d := d) R hR with hχ
  set U := ball (0 : Vec d) (3 * R) with hU
  have hR3 : 0 < 3 * R := by positivity
  have hUo : IsOpen U := isOpen_ball 0 (3 * R)
  have hUm : MeasurableSet U := measurableSet_ball 0 (3 * R)
  have hUf : volume U ≠ ⊤ := volume_ball_ne_top' 0 (3 * R)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf
  have hχ0 : ∀ x, x ∉ U → χ x = 0 := fun x hx => cutoff_eq_zero_of_notMem hR hx
  have hdχ0 : ∀ x, x ∉ U → gradient χ x = 0 := fun x hx =>
    gradient_cutoff_eq_zero_of_notMem hR hx
  obtain ⟨hφU, hgU⟩ := hloc (3 * R) hR3
  obtain ⟨u, hu, hsol⟩ := hG.solves_snd y (3 * R) hR3 t₁ t₂ ht₁ h12
  -- R3a with `ψ = χ φ`
  have hψ := h01_cutoff_mul hUo hφU hgU hw (cutoff_smooth R hR) (cutoff_hasCompactSupport R hR)
    (tsupport_cutoff_subset_ball R hR)
  have hslice : ∀ t ∈ Icc t₁ t₂, MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict U) := by
    intro t ht
    refine (memLp_ball_of_continuous (continuous_green_slice hG (ht₁.trans_le ht.1) y)
      (3 * R)).ae_eq ?_
    exact ae_restrict_of_forall_mem hUm fun x hx => ((hu (x, t) ⟨hx, ht⟩).1).symm
  have hA := slice_sub_eq_of_H01 a hUo h12 u hsol (hslice t₁ ⟨le_rfl, h12.le⟩)
    (hslice t₂ ⟨h12.le, le_rfl⟩) hψ
  have hpair : ∀ t ∈ Icc t₁ t₂, ∫ x in U, u.toFun (x, t) * (χ x * φ x) =
      ∫ x, G t y x * (χ x * φ x) := by
    intro t ht
    rw [setIntegral_congr_fun hUm (g := fun x => G t y x * (χ x * φ x)) fun x hx => by
      simp only [(hu (x, t) ⟨hx, ht⟩).1]]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hχ0 x hx]; ring
  rw [hpair t₁ ⟨le_rfl, h12.le⟩, hpair t₂ ⟨h12.le, le_rfl⟩] at hA
  -- the flux in iterated form
  set h : Vec d → Vec d := fun x => χ x • g x + φ x • gradient χ x with hh
  have hprod : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₁ t₂) =
      (volume.restrict U).prod (volume.restrict (Ioc t₁ t₂)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hEq : EqOn (fun z : Vec d × ℝ => dot ((a z.1).mulVec (u.grad z)) (h z.1))
      (fun z => dot ((a z.1).mulVec (D z.2 y z.1)) (h z.1)) (U ×ˢ Ioc t₁ t₂) := fun z hz => by
    simp only [(hu z ⟨hz.1, Ioc_subset_Icc_self hz.2⟩).2]
  have hint : Integrable (fun z : Vec d × ℝ => dot ((a z.1).mulVec (D z.2 y z.1)) (h z.1))
      ((volume.restrict U).prod (volume.restrict (Ioc t₁ t₂))) := by
    rw [← hprod]
    exact (integrable_flux_slab a u hψ.2.1).congr
      (ae_restrict_of_forall_mem (hUm.prod measurableSet_Ioc) hEq)
  have hΦ : ∀ t ∈ Ioc t₁ t₂, (∫ x, (χ x * dot ((a x).mulVec e) (D t y x) +
      G t y x * dot ((a x).mulVec (e + g x)) (gradient χ x) -
      φ x * dot ((a x).mulVec (D t y x)) (gradient χ x))) =
      -∫ x in U, dot ((a x).mulVec (D t y x)) (h x) := by
    intro t ht
    have ht0 : 0 < t := ht₁.trans ht.1
    -- R2 with `ψ = χ P(t, y, ·)`
    have hDt : MemLp (D t y) 2 (volume.restrict U) :=
      (memLp_gradY hE1 hΛ hG hm hY y ht0).restrict U
    have hGt : MemLp (G t y) 2 (volume.restrict U) :=
      memLp_ball_of_continuous (continuous_green_slice hG ht0 y) (3 * R)
    have hψt := h01_cutoff_mul hUo hGt hDt (hY t ht0 y) (cutoff_smooth R hR)
      (cutoff_hasCompactSupport R hR) (tsupport_cutoff_subset_ball R hR)
    have hR2 := setIntegral_flux_dot_eq_zero_of_H01 a e hdiv hUf hgU hψt
    have heg : MemLp (fun x => e + g x) 2 (volume.restrict U) := (memLp_const e).add hgU
    have hQ : Integrable (fun x => dot ((a x).mulVec (e + g x))
        (χ x • D t y x + G t y x • gradient χ x)) (volume.restrict U) :=
      integrable_dot_of_memLp_two
        (memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply a heg i)
        hψt.2.1
    have hP : Integrable (fun x => dot ((a x).mulVec (D t y x)) (h x)) (volume.restrict U) :=
      integrable_dot_of_memLp_two
        (memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply a hDt i)
        hψ.2.1
    have hT : ∫ x in U, (χ x * dot ((a x).mulVec e) (D t y x) +
        G t y x * dot ((a x).mulVec (e + g x)) (gradient χ x) -
        φ x * dot ((a x).mulVec (D t y x)) (gradient χ x)) =
        -∫ x in U, dot ((a x).mulVec (D t y x)) (h x) := by
      rw [integral_congr_ae (g := fun x => dot ((a x).mulVec (e + g x))
        (χ x • D t y x + G t y x • gradient χ x) - dot ((a x).mulVec (D t y x)) (h x))
        (Eventually.of_forall fun x => combination_eq a x e (g x) (D t y x) (gradient χ x)
          (χ x) (G t y x) (φ x)), integral_sub hQ hP, hR2, zero_sub]
    have hTT : ∫ x in U, (χ x * dot ((a x).mulVec e) (D t y x) +
        G t y x * dot ((a x).mulVec (e + g x)) (gradient χ x) -
        φ x * dot ((a x).mulVec (D t y x)) (gradient χ x)) =
        ∫ x, (χ x * dot ((a x).mulVec e) (D t y x) +
        G t y x * dot ((a x).mulVec (e + g x)) (gradient χ x) -
        φ x * dot ((a x).mulVec (D t y x)) (gradient χ x)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hχ0 x hx, hdχ0 x hx]
        simp [dot]
    rw [← hTT, hT]
  refine ⟨?_, ?_⟩
  · have hI := hint.swap.integral_prod_left.neg
    refine hI.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    exact (hΦ t ht).symm
  · rw [hA, setIntegral_congr_fun (hUm.prod measurableSet_Ioc) hEq, hprod,
      integral_prod_symm _ hint, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (hΦ t ht).symm

end Identity

end CorrectorRepresentation

end QSH
