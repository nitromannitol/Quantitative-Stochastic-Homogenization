import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Embedding
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Law
import QuantitativeStochasticHomogenization.Ch05.Sec02.HelmholtzL2

/-!
# Theorem 5.32: versions of the rescaled corrector field, measurability of every version

Clause 1 of `Theorem532HMinusLocAt` for the rescaled correctors, and the measurability of every
version of the two random fields (used by the convergence in law, clause 2).

* `aemeasurable_of_forall_aemeasurable_apply`: a map into `H^{-γ}_loc` whose pairings are all
  a.e.-measurable is a.e.-measurable;
* `IsRescaledCorrectorField.aemeasurable`, `IsCorrectorGFFField.aemeasurable`: every version of
  `r^{d/2}(∇φ_e)(r·)` and of `∇Ψ_e` is a.e.-measurable (the pairings are a.s. measurable random
  variables);
* `eLpNorm_le_sobolevTestNormOn_two`, `negativeSobolevNormOnFun_le_eLpNorm`:
  `‖g‖_{L²(U)} ≤ ‖g‖_{W^{γ,2}(U)}` and `‖f‖_{H^{-γ}(U)} ≤ ‖f‖_{L²(U)}`, for every `γ`;
  `memLp_comp_smul_ball`: `x ↦ g(r x)` is in `L²(B_R)` when `g ∈ L²_loc`, for every `r ∈ ℝ`;
* `exists_ball_eq_zero_outside`, `integrable_dot_of_memLp_ball`, `l2locPairing`, `l2locField`,
  `l2locField_apply`: a field `g ∈ L²_loc` as the element `G ↦ ∫ G·g` of `H^{-γ}_loc`;
* `exists_rescaledCorrectorField_version`: for every `e` and every `r ∈ ℝ` (`d ≥ 1`, `γ ≥ 0`) a
  version `X` of `r^{d/2}(∇φ_e)(r·)` in `H^{-γ}_loc`, a.e.-measurable. It uses only
  `∇φ_e ∈ L²_loc` almost surely (Lemma 3.16) and Cauchy–Schwarz: on the almost sure event where
  `∇φ_e ∈ L²(B_R)` for every `R`, the functional `G ↦ r^{d/2} ∫ G(x)·∇φ_e(rx) dx` has every
  `H^{-γ}(B_R)` norm at most the `L²(B_R)` norm of `r^{d/2}(∇φ_e)(r·)`. For `r < 0` the factor
  `r^{d/2}` is Lean's real power of a negative base, a finite constant.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Distributions

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The measurable embedding and the measurability of every version -/

/-- A map into `H^{-γ}_loc` all of whose pairings are a.e.-measurable is a.e.-measurable. -/
theorem aemeasurable_of_forall_aemeasurable_apply (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → HMinusLoc γ d}
    (hZ : ∀ G : TestVecField d, AEMeasurable (fun o => (Z o).1 G) μ) : AEMeasurable Z μ := by
  obtain ⟨G, hG⟩ := exists_hMinusLoc_measurableEmbedding hd hγ
  exact hG.aemeasurable_comp_iff.1 (aemeasurable_pi_iff.2 fun k => hZ (G k))

/-- **Every version of `r^{d/2}(∇φ_e)(r·)` is a.e.-measurable.** -/
theorem IsRescaledCorrectorField.aemeasurable (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P} {e : Vec d} {r : ℝ}
    {X : CoefficientField d Λ → HMinusLoc γ d} (hX : IsRescaledCorrectorField S γ e r X) :
    AEMeasurable X P :=
  aemeasurable_of_forall_aemeasurable_apply hd hγ fun G =>
    (measurable_correctorFluctuation S e r G.continuous).aemeasurable.congr
      (hX.mono fun _ ha => (ha G).symm)

/-- `P_ā F` as an element of `L²(ℝ^d; ℝ^d)`, for a test field `F`. -/
theorem exists_lp_isHelmholtzProjection {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) (F : TestVecField d) :
    ∃ H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      WhiteNoise.IsHelmholtzProjection a (F : Vec d → Vec d) (fun x => (H x).ofLp) := by
  have hF : MemLp (F : Vec d → Vec d) 2 volume :=
    F.contDiff.continuous.memLp_of_hasCompactSupport F.hasCompactSupport
  obtain ⟨G, hG, -⟩ := WhiteNoise.exists_isHelmholtzProjection_of_memLp hd hsym ha hF
  obtain ⟨_, _, hGm, _⟩ := id hG
  have hGL : MemLp (fun x => (WithLp.toLp 2 (G x) : EuclideanSpace ℝ (Fin d))) 2 volume :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp_memLp' hGm
  refine ⟨hGL.toLp _, isHelmholtzProjection_congr_ae hG ?_⟩
  filter_upwards [hGL.coeFn_toLp] with x hx
  rw [hx]

/-- **Every version of `∇Ψ_e` is a.e.-measurable** (`ā = S.homogenized` coercive; it is symmetric
by `S.symmetric`): its pairing with a test field `G` is a.s. `-W(L_e H)` for the Helmholtz
projection `H` of `G`, a measurable random variable. -/
theorem IsCorrectorGFFField.aemeasurable (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ))
    {Ω : Type*} [MeasurableSpace Ω] {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) {e : Vec d} {Y : Ω → HMinusLoc γ d}
    (hY : IsCorrectorGFFField S γ Pw W e Y) : AEMeasurable Y Pw := by
  refine aemeasurable_of_forall_aemeasurable_apply hd hγ fun G => ?_
  obtain ⟨H, hH⟩ := exists_lp_isHelmholtzProjection hd S.symmetric ha G
  exact (hW.1 _).neg.aemeasurable.congr ((hY G H hH).mono fun _ h => h.symm)

/-! ## `L²` bounds for the `H^{-γ}(B_R)` norm -/

/-- `‖g‖_{L²(U)} ≤ ‖g‖_{W^{γ,2}(U)}` (the `L²` term of (B.3)), for every `γ`. -/
theorem eLpNorm_le_sobolevTestNormOn_two (γ : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ) :
    eLpNorm g 2 (volume.restrict U) ≤ sobolevTestNormOn γ 2 U g := by
  have h := eLpNorm_listDerivative_le_wkpNorm (m := ⌊γ⌋₊) U g [] (Nat.zero_le _)
  unfold sobolevTestNormOn
  split_ifs
  · exact h
  · rw [fractionalSobolevNormOn]
    exact h.trans le_self_add

/-- **`‖f‖_{H^{-γ}(U)} ≤ ‖f‖_{L²(U)}`** for every `γ` (Cauchy–Schwarz). -/
theorem negativeSobolevNormOnFun_le_eLpNorm (γ : ℝ) (U : Set (Vec d)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    negativeSobolevNormOnFun γ 2 U f ≤ eLpNorm f 2 (volume.restrict U) := by
  refine iSup_le fun ⟨g, hgs, hgn⟩ => ?_
  rw [conjExponent_two_eq_two] at hgn
  have hg1 := (eLpNorm_le_sobolevTestNormOn_two γ U g).trans hgn
  have hgm : AEStronglyMeasurable g (volume.restrict U) := hgs.1.continuous.aestronglyMeasurable
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  calc ENNReal.ofReal |∫ x in U, f x * g x| = ‖∫ x in U, f x * g x‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ x in U, ‖f x * g x‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (g • f) 1 (volume.restrict U) := by
        rw [eLpNorm_one_eq_lintegral_enorm (hgm.smul hf)]
        exact lintegral_congr fun x => by simp [mul_comm]
    _ ≤ eLpNorm g 2 (volume.restrict U) * eLpNorm f 2 (volume.restrict U) :=
        eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hgm hf
    _ ≤ eLpNorm f 2 (volume.restrict U) := by
        simpa using mul_le_mul_of_nonneg_right hg1 zero_le

/-! ## Fields in `L²_loc` as elements of `H^{-γ}_loc` -/

/-- **`x ↦ g(r x)` is in `L²(B_R)`** when `g ∈ L²(B_ρ)` for every `ρ`, for every `r ∈ ℝ`: for
`r ≠ 0` the image of Lebesgue measure on `B_R` under `x ↦ r x` is at most `|r|^{-d}` times Lebesgue
measure on a larger ball. -/
theorem memLp_comp_smul_ball {g : Vec d → Vec d} (hg : Measurable g)
    (hloc : ∀ ρ : ℝ, 0 < ρ → MemLp g 2 (volume.restrict (QSH.ball 0 ρ))) (r R : ℝ) :
    MemLp (fun x => g (r • x)) 2 (volume.restrict (QSH.ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (QSH.ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top R).ne
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using memLp_const (μ := volume.restrict (QSH.ball (0 : Vec d) R)) (p := 2) (g 0)
  set M := |r| * |R| + 1
  have hM : 0 < M := by positivity
  have hsm : Measurable fun x : Vec d => r • x := measurable_id.const_smul r
  have hsub : QSH.ball (0 : Vec d) R ⊆ (fun x => r • x) ⁻¹' QSH.ball 0 M := by
    intro x (hx : euclideanNorm (x - 0) < R)
    show euclideanNorm (r • x - 0) < M
    rw [sub_zero] at hx ⊢
    rw [euclideanNorm_smul_abs]
    have : euclideanNorm x < |R| := hx.trans_le (le_abs_self R)
    nlinarith [abs_nonneg r]
  have hmap : Measure.map (fun x => r • x) (volume.restrict (QSH.ball (0 : Vec d) R)) ≤
      ENNReal.ofReal |(r ^ d)⁻¹| • volume.restrict (QSH.ball 0 M) := by
    calc _ ≤ Measure.map (fun x => r • x)
          (volume.restrict ((fun x => r • x) ⁻¹' QSH.ball (0 : Vec d) M)) :=
          Measure.map_mono (Measure.restrict_mono hsub le_rfl) hsm
      _ = (Measure.map (fun x => r • x) volume).restrict (QSH.ball 0 M) :=
          (Measure.restrict_map hsm (measurableSet_ball_zero M)).symm
      _ = _ := by
          rw [Measure.map_addHaar_smul volume hr, Module.finrank_fin_fun, Measure.restrict_smul]
  have h1 : MemLp g 2 (Measure.map (fun x => r • x) (volume.restrict (QSH.ball (0 : Vec d) R))) :=
    ((hloc M hM).smul_measure ENNReal.ofReal_ne_top).mono_measure hmap
  exact (memLp_map_measure_iff hg.aestronglyMeasurable hsm.aemeasurable).1 h1

/-- A test field vanishes outside some ball `B_R`, `R > 0`. -/
theorem exists_ball_eq_zero_outside (G : TestVecField d) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ QSH.ball (0 : Vec d) R → G x = 0 := by
  obtain ⟨B, hB⟩ := (G.hasCompactSupport.isCompact.image euclideanNorm_continuous).bddAbove
  refine ⟨max B 0 + 1, by positivity, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hxt => hx ?_
  show euclideanNorm (x - 0) < max B 0 + 1
  rw [sub_zero]
  exact (hB ⟨x, hxt, rfl⟩).trans_lt (by linarith [le_max_left B 0])

/-- `x ↦ G(x)·g(x)` is integrable for a test field `G` and `g ∈ L²_loc`. -/
theorem integrable_dot_of_memLp_ball {g : Vec d → Vec d}
    (hloc : ∀ ρ : ℝ, 0 < ρ → MemLp g 2 (volume.restrict (QSH.ball 0 ρ))) (G : TestVecField d) :
    Integrable fun x => dot (G x) (g x) := by
  obtain ⟨R, hR, hGR⟩ := exists_ball_eq_zero_outside G
  have : IsFiniteMeasure (volume.restrict (QSH.ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top R).ne
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := QSH.ball 0 R) ?_ fun x hx => ?_
  · simp only [dot]
    refine integrable_finsetSum _ fun k _ => ?_
    have hgk : Integrable (fun x => g x k) (volume.restrict (QSH.ball 0 R)) :=
      ((memLp_pi_iff.1 (hloc R hR) k).integrable one_le_two)
    obtain ⟨C, hC⟩ := ((continuous_apply k).comp G.continuous).bounded_above_of_compact_support
      (G.hasCompactSupport.comp_left (g := fun v : Vec d => v k) rfl)
    exact hgk.bdd_mul ((continuous_apply k).comp G.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => hC x)
  · simp [dot, hGR x hx]

/-- `G ↦ ∫ G(x)·g(x) dx` for `g ∈ L²_loc`, as a linear functional on test fields. -/
def l2locPairing {g : Vec d → Vec d}
    (hloc : ∀ ρ : ℝ, 0 < ρ → MemLp g 2 (volume.restrict (QSH.ball 0 ρ))) :
    TestVecField d →ₗ[ℝ] ℝ where
  toFun G := ∫ x, dot (G x) (g x)
  map_add' G G' := by
    rw [← integral_add (integrable_dot_of_memLp_ball hloc G)
      (integrable_dot_of_memLp_ball hloc G')]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [dot, add_mul, Finset.sum_add_distrib])
  map_smul' c G := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [dot, Finset.mul_sum, mul_assoc])

/-- **A field in `L²_loc` defines an element of `H^{-γ}_loc`**: every `H^{-γ}(B_R)` norm is at most
the sum of the `L²(B_R)` norms of the components. -/
def l2locField (γ : ℝ) {g : Vec d → Vec d} (hg : Measurable g)
    (hloc : ∀ ρ : ℝ, 0 < ρ → MemLp g 2 (volume.restrict (QSH.ball 0 ρ))) : HMinusLoc γ d :=
  ⟨l2locPairing hloc, fun n => by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set μ := volume.restrict (QSH.ball (0 : Vec d) ((n : ℝ) + 1))
    rw [negSobolevBallNorm_eq_fun γ _ g _ fun G => rfl]
    refine ne_top_of_le_ne_top (b := ∑ i : Fin d, eLpNorm (fun x => g x i) 2 μ)
      (ENNReal.sum_ne_top.2 fun i _ => (memLp_pi_iff.1 (hloc _ hR) i).eLpNorm_ne_top)
      (iSup_le fun i => ?_)
    exact (negativeSobolevNormOnFun_le_eLpNorm γ _
      ((measurable_pi_apply i).comp hg).aestronglyMeasurable).trans
      (Finset.single_le_sum (f := fun i => eLpNorm (fun x => g x i) 2 μ) (fun _ _ => zero_le)
        (Finset.mem_univ i))⟩

theorem l2locField_apply (γ : ℝ) {g : Vec d → Vec d} (hg : Measurable g)
    (hloc : ∀ ρ : ℝ, 0 < ρ → MemLp g 2 (volume.restrict (QSH.ball 0 ρ))) (G : TestVecField d) :
    (l2locField γ hg hloc).1 G = ∫ x, dot (G x) (g x) := rfl

/-! ## Versions of the rescaled corrector field -/

/-- **Clause 1 of Theorem 5.32 for `r^{d/2}(∇φ_e)(r·)`**: for every `e` and every `r ∈ ℝ`
(`d ≥ 1`, `γ ≥ 0`) there is an a.e.-measurable version in `H^{-γ}_loc`. On the almost sure event
where `∇φ_e ∈ L²(B_R)` for every `R` (Lemma 3.16), it is `l2locField` of
`x ↦ r^{d/2} ∇φ_e(rx)`. -/
theorem exists_rescaledCorrectorField_version (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (e : Vec d) (r : ℝ) :
    ∃ X : CoefficientField d Λ → HMinusLoc γ d,
      IsRescaledCorrectorField S γ e r X ∧ AEMeasurable X P := by
  classical
  set φ := S.corrector e
  have hgrad : ∀ a, Measurable (φ.grad a) := fun a =>
    φ.measurable_grad.comp (measurable_const.prodMk measurable_id)
  set g : CoefficientField d Λ → Vec d → Vec d := fun a x => r ^ ((d : ℝ) / 2) • φ.grad a (r • x)
  have hgeq : ∀ a, g a = r ^ ((d : ℝ) / 2) • fun x => φ.grad a (r • x) := fun _ => rfl
  have hgm : ∀ a, Measurable (g a) := fun a => by
    have := hgrad a
    rw [hgeq]
    fun_prop
  set E := {a | ∀ ρ : ℝ, 0 < ρ → MemLp (φ.grad a) 2 (volume.restrict (QSH.ball 0 ρ))}
  have hE : ∀ᵐ a ∂P, a ∈ E := φ.locally_square_integrable.mono fun a h ρ hρ => (h ρ hρ).2
  have hloc : ∀ a ∈ E, ∀ ρ : ℝ, 0 < ρ → MemLp (g a) 2 (volume.restrict (QSH.ball 0 ρ)) :=
    fun a ha ρ _ => hgeq a ▸ (memLp_comp_smul_ball (hgrad a) ha r ρ).const_smul _
  set X : CoefficientField d Λ → HMinusLoc γ d := fun a =>
    if ha : a ∈ E then l2locField γ (hgm a) (hloc a ha)
    else ⟨0, fun n => by rw [negSobolevBallNorm_zero]; exact ENNReal.zero_ne_top⟩
  have hX : IsRescaledCorrectorField S γ e r X := by
    filter_upwards [hE] with a ha G
    have hXa : X a = l2locField γ (hgm a) (hloc a ha) := dite_eq_left_of_eq_true (eq_true ha)
    rw [hXa, l2locField_apply, correctorFluctuation, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [hgeq, φ, dot, Finset.mul_sum, mul_left_comm])
  exact ⟨X, hX, hX.aemeasurable hd hγ⟩

end QSH
