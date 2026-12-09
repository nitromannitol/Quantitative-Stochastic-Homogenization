import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityBounds
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers

/-!
# The spatial gradient of the solution (9.2)

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), piece P4.
For the solution `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy` of (9.1) (`semigroupSolution`):

* `semigroupGradient`: `Du(t, x) := ∫ u(t/2, z) ∇_yP(t/2, z, x) dz`, the gradient in `x` of the
  semigroup identity `u(t, x) = ∫ P(t/2, x, z) u(t/2, z) dz` (the first equality of (9.29),
  AKM.txt 22050–22060), with `P(t/2, x, z) = P(t/2, z, x)` by (E.3);
* `isSolutionGradient_semigroupGradient`: `Du` is the spatial gradient of `u` in the sense of
  `IsSolutionGradient` (weak gradient of `u(a, t, ·)` at every `t > 0`, measurability in
  `(a, t, x)`), from Proposition E.1 and the semigroup identity, which is the hypothesis `hsg`
  (piece P2, `semigroupSolution_semigroup`).

Library pieces: `hasWeakGradient_superposition_local` (weak gradient of a superposition, with
integrability on compact sets only; Fubini against each test function),
`lintegral_gradY_fst_lt_top` (from (E.8): `∫_z ∫_{x ∈ S} |∇_yP(s, z, x)| dx dz < ∞` for compact
`S`), `hasWeakGradient_green_superposition`, `measurable_semigroupSolution_joint` (joint
measurability of `u` in `(a, t, x)`; `g` is jointly measurable in `(a, y)` as a stationary
random field).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

/-! ## Superpositions with integrability on compact sets -/

section Superposition

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]

omit [SFinite ρ] in
private theorem integrable_kernel_mul_restrict {K : Ω → ℝ} {F : Ω → Vec d → ℝ}
    (hK : Measurable K) (hF : Measurable (fun q : Ω × Vec d => F q.1 q.2)) {S : Set (Vec d)}
    (hfin : ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y in S, ‖F ω y‖ₑ) ∂ρ < ⊤) :
    Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) (ρ.prod (volume.restrict S)) := by
  have hm : Measurable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) := (hK.comp measurable_fst).mul hF
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have e : ∫⁻ q, ‖K q.1 * F q.1 q.2‖ₑ ∂(ρ.prod (volume.restrict S)) =
      ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y in S, ‖F ω y‖ₑ) ∂ρ := by
    rw [lintegral_prod _ hm.enorm.aemeasurable]
    refine lintegral_congr fun ω => ?_
    simp only [enorm_mul]
    exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id)).enorm
  show ∫⁻ q, ‖K q.1 * F q.1 q.2‖ₑ ∂(ρ.prod (volume.restrict S)) < ⊤
  rw [e]
  exact hfin

private theorem locallyIntegrableOn_univ_of_compact {f : Vec d → ℝ}
    (h : ∀ S : Set (Vec d), IsCompact S → IntegrableOn f S) :
    LocallyIntegrableOn f univ volume := by
  intro x _
  rw [nhdsWithin_univ]
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    h _ (isCompact_closedBall x 1)⟩

/-- **Weak gradient of a superposition, local form**: if `DF(ω, ·)` is the weak gradient of
`F(ω, ·)` in `ℝ^d` for `ρ`-a.e. `ω`, and `∫ |K| ∫_S |F|`, `∫ |K| ∫_S |DF|` are finite for every
compact `S`, then `∫ K(ω) DF(ω, ·) dρ(ω)` is the weak gradient of `∫ K(ω) F(ω, ·) dρ(ω)` (Fubini
on `ρ × (volume on supp φ)` against each test function `φ`). -/
theorem hasWeakGradient_superposition_local {K : Ω → ℝ} {F : Ω → Vec d → ℝ}
    {DF : Ω → Vec d → Vec d} (hK : Measurable K)
    (hF : Measurable (fun q : Ω × Vec d => F q.1 q.2))
    (hDF : Measurable (fun q : Ω × Vec d => DF q.1 q.2))
    (hKF : ∀ S : Set (Vec d), IsCompact S → ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y in S, ‖F ω y‖ₑ) ∂ρ < ⊤)
    (hKDF : ∀ S : Set (Vec d), IsCompact S →
      ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y in S, ENNReal.ofReal (euclideanNorm (DF ω y))) ∂ρ < ⊤)
    (hgrad : ∀ᵐ ω ∂ρ, HasWeakGradient univ (F ω) (DF ω)) :
    HasWeakGradient univ (fun y => ∫ ω, K ω * F ω y ∂ρ)
      (fun y i => ∫ ω, K ω * DF ω y i ∂ρ) := by
  intro i
  have hI : ∀ S : Set (Vec d), IsCompact S →
      Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) (ρ.prod (volume.restrict S)) :=
    fun S hS => integrable_kernel_mul_restrict hK hF (hKF S hS)
  have hDi : Measurable (fun q : Ω × Vec d => DF q.1 q.2 i) := (measurable_pi_apply i).comp hDF
  have hJ : ∀ S : Set (Vec d), IsCompact S →
      Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i) (ρ.prod (volume.restrict S)) := by
    intro S hS
    refine integrable_kernel_mul_restrict (F := fun ω y => DF ω y i) hK hDi
      (lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hKDF S hS))
    gcongr with y
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_apply_le_euclideanNorm'' _ _)
  refine ⟨locallyIntegrableOn_univ_of_compact fun S hS => (hI S hS).integral_prod_right,
    locallyIntegrableOn_univ_of_compact fun S hS => (hJ S hS).integral_prod_right,
    fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, -⟩ := hφ
  set S := tsupport φ with hSdef
  have hS : IsCompact S := hφc
  set ψ := fun x => coordinateDerivative i φ x with hψdef
  have hψc : Continuous ψ := continuous_coordinateDerivative (hφs.of_le (by simp)) i
  obtain ⟨Cψ, hCψ⟩ := hψc.bounded_above_of_compact_support
    (hasCompactSupport_coordinateDerivative hφc i)
  obtain ⟨Cφ, hCφ⟩ := hφs.continuous.bounded_above_of_compact_support hφc
  have hψ0 : ∀ x, x ∉ S → ψ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx i
  have hφ0 : ∀ x, x ∉ S → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  rw [Measure.restrict_univ]
  have h1 : Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2 * ψ q.2)
      (ρ.prod (volume.restrict S)) :=
    (hI S hS).mul_bdd (hψc.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCψ q.2)
  have h2 : Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i * φ q.2)
      (ρ.prod (volume.restrict S)) :=
    (hJ S hS).mul_bdd (hφs.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCφ q.2)
  calc ∫ y, (∫ ω, K ω * F ω y ∂ρ) * ψ y
      = ∫ y in S, (∫ ω, K ω * F ω y ∂ρ) * ψ y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [hψ0 y hy, mul_zero]).symm
    _ = ∫ y in S, ∫ ω, K ω * F ω y * ψ y ∂ρ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ ω, (∫ y in S, K ω * F ω y * ψ y) ∂ρ :=
        (integral_integral_swap (f := fun ω y => K ω * F ω y * ψ y) h1).symm
    _ = ∫ ω, (-∫ y in S, K ω * DF ω y i * φ y) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad] with ω hω
        have e := (hω i).2.2 φ ⟨hφs, hφc, subset_univ _⟩
        rw [Measure.restrict_univ] at e
        have eF : ∫ y in S, F ω y * ψ y = ∫ y, F ω y * coordinateDerivative i φ y :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
            show F ω y * ψ y = 0
            rw [hψ0 y hy, mul_zero]
        have eD : ∫ y in S, DF ω y i * φ y = ∫ y, DF ω y i * φ y :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
            rw [hφ0 y hy, mul_zero]
        calc ∫ y in S, K ω * F ω y * ψ y
            = K ω * ∫ y in S, F ω y * ψ y := by
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only
              ring
          _ = -∫ y in S, K ω * DF ω y i * φ y := by
              rw [eF, e, ← eD, mul_neg, ← integral_const_mul]
              congr 1
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only
              ring
    _ = -∫ ω, (∫ y in S, K ω * DF ω y i * φ y) ∂ρ := integral_neg _
    _ = -∫ y in S, (∫ ω, K ω * DF ω y i ∂ρ) * φ y := by
        rw [integral_integral_swap (f := fun ω y => K ω * DF ω y i * φ y) h2]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact integral_mul_const _ _
    _ = -∫ y, (∫ ω, K ω * DF ω y i ∂ρ) * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [hφ0 y hy, mul_zero]]

end Superposition

/-! ## The Green function as a kernel in its first variable -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : ℝ → Vec d → Vec d → Vec d}

/-- **(E.8) integrated in the first variable on compact sets**: for `s > 0` and compact `S`,
`∫_z ∫_{x ∈ S} |∇_yP(s, z, x)| dx dz < ∞`. On each ball `B_r(y)`, `r = √s/4`, Cauchy–Schwarz and the
ball bound `exists_greenGradient_ball_bound` give `≤ |B_r| K s^{-d/2-1/2} e^{-|z-y|²/(8Λs)}`,
integrable in `z`; `S` is covered by finitely many such balls. -/
theorem lintegral_gradY_fst_lt_top (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG DyG)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    {s : ℝ} (hs : 0 < s) {S : Set (Vec d)} (hS : IsCompact S) :
    ∫⁻ z, ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x)) < ⊤ := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set β := (2 * Λ)⁻¹ with hβ
  have hβ0 : 0 < β := by positivity
  set r := Real.sqrt s / 4 with hrdef
  have hr : 0 < r := by positivity
  set V := volume.real (ball (0 : Vec d) r) with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hr) (volume_ball_ne_top' 0 r)
  set c0 := K * s ^ (-(d : ℝ) / 2) / Real.sqrt s with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set E : Vec d → Vec d → ℝ := fun z y => Real.exp (-β * euclideanSq (z - y) / (4 * s)) with hE
  have hVr : volume (ball (0 : Vec d) r) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 r)]
  -- one ball
  have hball : ∀ z y : Vec d, ∫⁻ x in ball y r, ENNReal.ofReal (euclideanNorm (DyG s z x)) ≤
      ENNReal.ofReal (V * c0 * E z y) := by
    intro z y
    set f : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (euclideanNorm (DyG s z x)) with hf
    have hsl : Measurable fun x => DyG s z x :=
      hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hfm : Measurable f :=
      ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp hsl)
    have hf2 : ∀ x, f x ^ (2 : ℝ) = ENNReal.ofReal (euclideanSq (DyG s z x)) := fun x => by
      show ENNReal.ofReal (euclideanNorm (DyG s z x)) ^ (2 : ℝ) = _
      have h0 : 0 ≤ euclideanNorm (DyG s z x) := Real.sqrt_nonneg _
      rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), Real.rpow_two,
        ← euclideanSq_eq_euclideanNorm_sq]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball y r))
      Real.HolderConjugate.two_two hfm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] at hcs
    rw [volume_ball_eq_of_radius y 0 hr, hVr] at hcs
    refine hcs.trans ?_
    simp_rw [hf2]
    have hb' := hb a G DxG DyG hG hm hY s hs z y
    rw [← hV] at hb'
    calc (∫⁻ x in ball y r, ENNReal.ofReal (euclideanSq (DyG s z x))) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal V ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (V * (K * s ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (z - y) / (4 * s)) / Real.sqrt s) ^ 2) ^
              (1 / 2 : ℝ) * ENNReal.ofReal V ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal (V * c0 * E z y) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hV0.le (by norm_num), ← ENNReal.ofReal_mul
              (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (by positivity), show V * (K * s ^ (-(d : ℝ) / 2) *
              Real.exp (-(2 * Λ)⁻¹ * euclideanSq (z - y) / (4 * s)) / Real.sqrt s) ^ 2 * V =
              (V * c0 * E z y) ^ 2 by rw [hc0, hE]; ring,
            Real.sqrt_sq (by positivity)]
  -- a finite cover of `S`
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun y : Vec d => ball y r) (fun y => isOpen_ball y r)
    fun x _ => mem_iUnion.2 ⟨x, show euclideanNorm (x - x) < r by
      rw [sub_self]; simpa [euclideanNorm, euclideanSq, dot] using hr⟩
  have hcover : ∀ z, ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x)) ≤
      ∑ y ∈ t, ENNReal.ofReal (V * c0 * E z y) := by
    intro z
    calc ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x))
        ≤ ∫⁻ x in ⋃ y : t, ball (y : Vec d) r, ENNReal.ofReal (euclideanNorm (DyG s z x)) := by
          refine lintegral_mono_set fun x hx => ?_
          obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
          exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
      _ ≤ ∑' y : t, ∫⁻ x in ball (y : Vec d) r, ENNReal.ofReal (euclideanNorm (DyG s z x)) :=
          lintegral_iUnion_le _ _
      _ = ∑ y : t, ∫⁻ x in ball (y : Vec d) r, ENNReal.ofReal (euclideanNorm (DyG s z x)) :=
          tsum_fintype _
      _ ≤ ∑ y : t, ENNReal.ofReal (V * c0 * E z y) := Finset.sum_le_sum fun y _ => hball z y
      _ = ∑ y ∈ t, ENNReal.ofReal (V * c0 * E z y) :=
          Finset.sum_coe_sort t (fun y => ENNReal.ofReal (V * c0 * E z y))
  have hEm : ∀ y, Measurable fun z => ENNReal.ofReal (V * c0 * E z y) := fun y =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((continuous_euclideanSq.comp
        (continuous_id.sub continuous_const)).measurable)).div_const _)))
  refine lt_of_le_of_lt (lintegral_mono hcover) ?_
  rw [lintegral_finsetSum _ fun y _ => hEm y]
  refine ENNReal.sum_lt_top.2 fun y _ => ?_
  have e : ∫⁻ z, ENNReal.ofReal (V * c0 * E z y) =
      ENNReal.ofReal (V * c0) * ENNReal.ofReal ((4 * Real.pi * s / β) ^ ((d : ℝ) / 2)) := by
    have hm1 : Measurable fun z => ENNReal.ofReal (E z y) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((continuous_euclideanSq.comp
          (continuous_id.sub continuous_const)).measurable)).div_const _))
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ V * c0)]
    rw [lintegral_const_mul _ hm1]
    congr 1
    exact lintegral_exp_neg_euclideanSq_sub hβ0 hs y
  rw [e]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Weak gradient of `x ↦ ∫ v(z) P(s, z, x) dz`** for a bounded measurable `v`: it is
`x ↦ ∫ v(z) ∇_yP(s, z, x) dz` (`hasWeakGradient_superposition_local` with the kernel `P(s, z, ·)`
of mass `1` (E.4) and its weak gradient `∇_yP(s, z, ·)`). -/
theorem hasWeakGradient_green_superposition (hG : IsParabolicGreenFunction a G DxG DyG)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    {s : ℝ} (hs : 0 < s)
    (hloc : ∀ S : Set (Vec d), IsCompact S →
      ∫⁻ z, ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x)) < ⊤)
    {v : Vec d → ℝ} (hv : Measurable v) {M : ℝ} (hM : ∀ z, |v z| ≤ M) :
    HasWeakGradient univ (fun x => ∫ z, v z * G s z x) (fun x i => ∫ z, v z * DyG s z x i) := by
  have hGc : Continuous (fun q : Vec d × Vec d => G s q.1 q.2) :=
    hG.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨hs, mem_univ _⟩
  have hDm : Measurable (fun q : Vec d × Vec d => DyG s q.1 q.2) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hvM : ∀ z, ‖v z‖ₑ ≤ ENNReal.ofReal M := fun z => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM z)
  refine hasWeakGradient_superposition_local (K := v) (F := fun z x => G s z x)
    (DF := fun z x => DyG s z x) hv hGc.measurable hDm (fun S hS => ?_) (fun S hS => ?_)
    (Eventually.of_forall fun z => hY s hs z)
  · have hGm : Measurable (fun q : Vec d × Vec d => ENNReal.ofReal |G s q.1 q.2|) :=
      ENNReal.measurable_ofReal.comp (hGc.measurable.abs)
    calc ∫⁻ z, ‖v z‖ₑ * ∫⁻ x in S, ‖G s z x‖ₑ
        ≤ ∫⁻ z, ENNReal.ofReal M * ∫⁻ x in S, ENNReal.ofReal |G s z x| := by
          refine lintegral_mono fun z => ?_
          simp_rw [Real.enorm_eq_ofReal_abs]
          gcongr
          exact hM z
      _ = ENNReal.ofReal M * ∫⁻ x in S, ∫⁻ z, ENNReal.ofReal |G s z x| := by
          rw [lintegral_const_mul _ (hGm.lintegral_prod_right'), lintegral_lintegral_swap
            hGm.aemeasurable]
      _ = ENNReal.ofReal M * volume S := by
          rw [setLIntegral_congr_fun_ae (g := fun _ => (1 : ℝ≥0∞))
            hS.isClosed.measurableSet (Eventually.of_forall fun x _ => hG.mass_fst s hs x),
            setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top
  · calc ∫⁻ z, ‖v z‖ₑ * ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x))
        ≤ ∫⁻ z, ENNReal.ofReal M * ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x)) :=
          lintegral_mono fun z => by gcongr; exact hvM z
      _ = ENNReal.ofReal M * ∫⁻ z, ∫⁻ x in S, ENNReal.ofReal (euclideanNorm (DyG s z x)) :=
          lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp
            (continuous_euclideanNorm_vec.measurable.comp hDm)).lintegral_prod_right')
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc S hS)

end Green

/-! ## The solution (9.2) and its gradient -/

section Solution

variable {Λ : ℝ}

/-- **The spatial gradient of the solution (9.2)**: `Du(t, x) := ∫ u(t/2, z) ∇_yP(t/2, z, x) dz`,
the gradient of `u(t, x) = ∫ P(t/2, x, z) u(t/2, z) dz` with `P(t/2, x, z) = P(t/2, z, x)`. -/
def semigroupGradient (g : CoefficientField d Λ → Vec d → Vec d)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (a : CoefficientField d Λ) (t : ℝ)
    (x : Vec d) : Vec d :=
  fun i => ∫ z, semigroupSolution g DyG a (t / 2) z * DyG a (t / 2) z x i

private theorem measurable_dot {X : Type*} [MeasurableSpace X] {f h : X → Vec d}
    (hf : Measurable f) (hh : Measurable h) : Measurable (fun p => dot (f p) (h p)) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hh)

/-- **`u` is measurable in `(a, t, x)`**: `g` is jointly measurable in `(a, y)` (a stationary
random field) and `∇_yP` in `(a, t, x, y)`. -/
theorem measurable_semigroupSolution_joint {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d =>
      semigroupSolution g DyG p.1 p.2.1 p.2.2) := by
  have hg : Measurable (fun q : (CoefficientField d Λ × ℝ × Vec d) × Vec d => g q.1.1 q.2) :=
    hD.stationary.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDy : Measurable (fun q : (CoefficientField d Λ × ℝ × Vec d) × Vec d =>
      DyG q.1.1 q.1.2.1 q.1.2.2 q.2) :=
    hD.measurable_gradY.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  have hi := (measurable_dot hg hDy).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))
  exact hi.measurable.neg

/-- **`Du` is measurable in `(a, t, x)`.** -/
theorem measurable_semigroupGradient {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d =>
      semigroupGradient g DyG p.1 p.2.1 p.2.2) := by
  have hu := measurable_semigroupSolution_joint hD
  refine measurable_pi_iff.2 fun i => ?_
  have hU : Measurable (fun q : (CoefficientField d Λ × ℝ × Vec d) × Vec d =>
      semigroupSolution g DyG q.1.1 (q.1.2.1 / 2) q.2) :=
    hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.div_const 2 |>.prodMk
      measurable_snd))
  have hDy : Measurable (fun q : (CoefficientField d Λ × ℝ × Vec d) × Vec d =>
      DyG q.1.1 (q.1.2.1 / 2) q.2 q.1.2.2 i) :=
    (measurable_pi_apply i).comp (hD.measurable_gradY.comp (measurable_fst.fst.prodMk
      ((measurable_fst.snd.fst.div_const 2).prodMk (measurable_snd.prodMk measurable_fst.snd.snd))))
  exact ((hU.mul hDy).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

private theorem one_le_of_coefficientField_pos {Λ : ℝ} (hd : 0 < d) (a : CoefficientField d Λ) :
    1 ≤ Λ := by
  have h := (a.elliptic 0 (fun _ => 1)).1.trans (a.elliptic 0 (fun _ => 1)).2
  have e : euclideanSq (fun _ : Fin d => (1 : ℝ)) = d := by simp [euclideanSq, dot]
  rw [e] at h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  nlinarith

/-- **`Du` is the spatial gradient of `u`** (`IsSolutionGradient`), from Proposition E.1 and the
semigroup identity `u(t, x) = ∫ P(t − s, x, z) u(s, z) dz` for `0 < s < t` (hypothesis `hsg`, the
form of `semigroupSolution_semigroup`, piece P2). -/
theorem isSolutionGradient_semigroupGradient (hE1 : propositionE1_statement d Λ)
    {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG)
    (hsg : ∀ (a : CoefficientField d Λ) (s t : ℝ), 0 < s → s < t → ∀ x : Vec d,
      semigroupSolution g DyG a t x = ∫ z, G a (t - s) x z * semigroupSolution g DyG a s z) :
    IsSolutionGradient (semigroupSolution g DyG) (semigroupGradient g DyG) := by
  have hDm := measurable_semigroupGradient hD
  have hum := measurable_semigroupSolution_joint hD
  refine ⟨fun a => ⟨hDm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)),
    fun t ht => ?_⟩, hDm⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact fun i => i.elim0
  have hΛ := one_le_of_coefficientField_pos hd a
  have hs : 0 < t / 2 := half_pos ht
  obtain ⟨C, -, hC⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (semigroupSolution g DyG a (t / 2)) :=
    hum.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hgr := hasWeakGradient_green_superposition (hD.green a) hm (hD.sliceGradY a) hs
    (fun S hS => lintegral_gradY_fst_lt_top hE1 hΛ (hD.green a) hm (hD.sliceGradY a) hs hS) hv
    (M := C / Real.sqrt (t / 2)) (fun z => hC P g G DxG DyG hD a (t / 2) hs z)
  have he : semigroupSolution g DyG a t =
      fun x => ∫ z, semigroupSolution g DyG a (t / 2) z * G a (t / 2) z x := by
    funext x
    rw [hsg a (t / 2) t hs (by linarith) x, show t - t / 2 = t / 2 by ring]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [(hD.green a).symm (t / 2) hs x z, mul_comm]
  rw [he]
  exact hgr

end Solution

end SemigroupRegularity

end QSH
