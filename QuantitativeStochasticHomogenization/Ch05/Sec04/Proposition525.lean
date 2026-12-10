import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Lemma425
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedCommutatorDecay

/-!
# Proposition 5.25

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 5.25, (5.71)-(5.72), and its proof.

* (5.72) (`tendstoInDistribution_j1CubeFluctuation`): by (5.85) and Lemma 5.29 (iii), the left
  side of (5.72) at the points `(v, v') = fᵢ ± fⱼ ∈ B₁ × B₁` of (5.103) is, up to errors tending
  to zero in probability, the vector of blocks `r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^{η₁}, v, v')`
  (both used at `(v/3, v'/3)` in the unit ball, by the fill `J₁^{(δ)}(·, v, v') =
  9 J₁^{(δ)}(·, v/3, v'/3)`); these converge jointly in law by (5.106), Lemma 5.2 and Remark 5.3
  (`exists_tendstoInDistribution_polarBlocks`), and the bilinear form
  `¼ [J₁(p + p', q + q') - J₁(p - p', q - q')]` at `p, q, p', q' ∈ B₀` of the quadratic form
  `(p, q) ↦ J₁(Φ_{x,t}, p, q)` gives (5.72) for every finite family of `(p, q)`, with `Q` the image
  of the limit by `polarMatrix`;
* `Q` is a Gaussian quadratic form (`isGaussianQuadraticForm_map_polarMatrix`);
* (5.71) (`negligible_j1CubeFluctuation_homogenized`): as in the book, by Lemma 4.17 and (4.14),
  `J₁(Φ_{x,t}, p, āp) ≤ O_{1/2}(C t^{-d})` (`exists_aeOsBound_J1Heat_homogenized`: the slope of
  Lemma 4.17 at `q = āp` is zero), so, by Lemma A.4 for the average over `□_r(z)` and `η₁ > 1/2`,
  the left side of (5.72) at `(p, āp)` tends to zero in probability; (5.71) follows from (5.72).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- Two representations of the same limit law. -/
private theorem tendstoInDistribution_of_map_eq {Ω Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {X : ℝ → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E}
    (h : TendstoInDistribution X l Z₁ (fun _ => μ) μ₁) (hZ₂ : AEMeasurable Z₂ μ₂)
    (heq : μ₁.map Z₁ = μ₂.map Z₂) : TendstoInDistribution X l Z₂ (fun _ => μ) μ₂ := by
  refine ⟨h.forall_aemeasurable, hZ₂, ?_⟩
  have e : (⟨μ₂.map Z₂, inferInstance⟩ : ProbabilityMeasure E) = ⟨μ₁.map Z₁, inferInstance⟩ :=
    Subtype.ext heq.symm
  rw [e]
  exact h.tendsto

private theorem continuous_quadFormValue {n : ℕ} (p q : Fin n → Vec d) :
    Continuous fun (M : Fin (d + d) → Fin (d + d) → ℝ) (k : Fin n) =>
      quadFormValue M (p k) (q k) :=
  continuous_pi fun k => by
    unfold quadFormValue
    fun_prop

/-! ## (5.72) -/

section Limit

variable {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ} {s δ γ α σ θ C₀ C' : ℝ}

/-- **(5.72) jointly over finitely many `(p, q)`**, for a version `V` of `J₁` as in
`exists_quadratic_heatVersion` and a law `ρ` of the limit of the polarization blocks at the heat
scale `r^{η₁}` and the center `z`. -/
theorem tendstoInDistribution_j1CubeFluctuation (hd : 2 ≤ d) (hΛ : 1 < Λ) {η₁ η : ℝ}
    (hw : BlockWindow d s δ γ η₁) (hη₁ : η₁ ≤ η) (hη : η < 1)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    (ρ : ProbabilityMeasure (Fin (2 * ((d + d) * (d + d))) → ℝ)) (z : Vec d)
    (hρ : TendstoInDistribution (fun r a => polarBlocks P W η₁ r z a) atTop id (fun _ => P)
      (ρ : Measure (Fin (2 * ((d + d) * (d + d))) → ℝ)))
    (n : ℕ) (p q : Fin n → Vec d) :
    TendstoInDistribution
      (fun (r : ℝ) (a : CoefficientField d Λ) (k : Fin n) =>
        j1CubeFluctuation P η r z (p k) (q k) a)
      atTop (fun M k => quadFormValue M (p k) (q k)) (fun _ => P)
      ((ρ.map polarMatrix : ProbabilityMeasure _) : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  obtain ⟨hs1, -, hδ, hγ, -, hη12, hηγ, -⟩ := id hw
  obtain ⟨-, -, -, hσ, -, hθ, -, hC₀, hC'⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (mul_nonneg (by positivity) (by linarith)) hγ
  have hη0 : 0 < η := by linarith
  have hηγ' : (d : ℝ) / 2 < η * γ :=
    lt_of_lt_of_le hηγ (mul_le_mul_of_nonneg_right hη₁ hγ0.le)
  have hsq : ∀ v : Vec d, euclideanNorm v < 1 → euclideanSq v ≤ 1 := fun v hv => by
    unfold euclideanNorm at hv
    have h0 := euclideanSq_nonneg v
    have := Real.sqrt_lt' one_pos |>.mp hv
    linarith
  have hVk : ∀ a x t, 0 < t → ∀ k,
      |V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))| ≤ 4 * Λ + 4 := by
    intro a x t ht k
    obtain ⟨h0, h1⟩ := hVb a x t ht (pairFst (polarPoint k)) (pairSnd (polarPoint k))
    have := euclideanSq_pairFst_polarPoint_le k
    have := euclideanSq_pairSnd_polarPoint_le k
    rw [abs_of_nonneg h0]
    nlinarith
  have hVk3 : ∀ a x t, 0 < t → ∀ k, |V a (x, t, (3 : ℝ)⁻¹ • pairFst (polarPoint k),
      (3 : ℝ)⁻¹ • pairSnd (polarPoint k))| ≤ Λ + 1 := by
    intro a x t ht k
    obtain ⟨h0, h1⟩ := hVb a x t ht ((3 : ℝ)⁻¹ • pairFst (polarPoint k))
      ((3 : ℝ)⁻¹ • pairSnd (polarPoint k))
    have := hsq _ (norm_pairFst_polarPoint_lt k)
    have := hsq _ (norm_pairSnd_polarPoint_lt k)
    rw [abs_of_nonneg h0]
    nlinarith
  -- the errors at the polarization points `(v, v') ∈ B₁ × B₁`: (5.85) and Lemma 5.29 (iii) at
  -- `(v/3, v'/3)`, by the fill `J₁(·, v, v') = 9 J₁(·, v/3, v'/3)` for `V` and for `J₁^{(δ)}`
  have hE : ∀ l, Negligible P fun r a =>
      versionFluctuation P V η r z (pairFst (polarPoint l)) (pairSnd (polarPoint l)) a -
        polarBlocks P W η₁ r z a l := by
    intro l
    refine (((negligible_versionFluctuation_sub hs1.le hΛ0 hσ hθ hC₀ hC' W hW hVm hV
      (norm_pairFst_polarPoint_lt l) (norm_pairSnd_polarPoint_lt l)
      (fun a x t ht => hVk3 a x t ht l) hη0 hηγ' z).add
      (negligible_centeredJ1_change hd hΛ hw hη₁ hη hc hP W hW z (norm_pairFst_polarPoint_lt l)
        (norm_pairSnd_polarPoint_lt l))).const_mul 9).of_le ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine Eventually.of_forall fun a => le_of_eq ?_
    have hV9 : ∀ a x, V a (x, r ^ η, pairFst (polarPoint l), pairSnd (polarPoint l)) =
        9 * V a (x, r ^ η, (3 : ℝ)⁻¹ • pairFst (polarPoint l),
          (3 : ℝ)⁻¹ • pairSnd (polarPoint l)) := fun a x => by
      have ht := Real.rpow_pos_of_pos hr η
      rw [hVq a x _ ht, hVq a x _ ht ((3 : ℝ)⁻¹ • _), quadFormValue_eq_nine_mul]
    rw [versionFluctuation_eq_nine_mul hV9, polarBlocks_eq_nine_mul, ← mul_sub,
      sub_add_sub_cancel]
  have hE' : ∀ l, Negligible P fun r a =>
      |versionFluctuation P V η r z (pairFst (polarPoint l)) (pairSnd (polarPoint l)) a -
        polarBlocks P W η₁ r z a l| := fun l =>
    (hE l).of_le (Eventually.of_forall fun r => Eventually.of_forall fun a => by rw [abs_abs])
  -- the limit of the polarized blocks
  let G : (Fin (2 * ((d + d) * (d + d))) → ℝ) → Fin n → ℝ := fun v k =>
    quadFormValue (polarMatrix v) (p k) (q k)
  have hG : Continuous G := (continuous_quadFormValue p q).comp continuous_polarMatrix
  have hA : TendstoInDistribution (fun r a => G (polarBlocks P W η₁ r z a)) atTop
      (fun M k => quadFormValue M (p k) (q k)) (fun _ => P)
      ((ρ.map polarMatrix : ProbabilityMeasure _) : Measure (Fin (d + d) → Fin (d + d) → ℝ)) :=
    tendstoInDistribution_of_map_eq (hρ.continuous_comp hG)
      (continuous_quadFormValue p q).aemeasurable (by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
        (continuous_quadFormValue p q).measurable continuous_polarMatrix.measurable]
      rfl)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hA ?_ fun r => ?_
  · refine tendstoInMeasure_of_negligible fun k => ?_
    refine ((negligible_finset_sum Finset.univ fun l _ => hE' l).const_mul
      ‖polarFormCLM (p k) (q k)‖).of_le ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    filter_upwards [ae_j1CubeFluctuation_eq_versionFluctuation hV] with a ha
    simp only [Pi.sub_apply]
    rw [ha, versionFluctuation_eq_quadFormValue hVm (by linarith) hVk hVq η hr z (p k) (q k) a,
      ← polarFormCLM_apply, show G (polarBlocks P W η₁ r z a) k =
        polarFormCLM (p k) (q k) (polarBlocks P W η₁ r z a) from rfl, ← map_sub]
    refine ((polarFormCLM (p k) (q k)).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (le_abs_self _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact Finset.single_le_sum (f := fun l => |versionFluctuation P V η r z (pairFst (polarPoint l))
      (pairSnd (polarPoint l)) a - polarBlocks P W η₁ r z a l|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ l)
  · refine (Measurable.of_eval fun k =>
      measurable_versionFluctuation (P := P) hVm η r z (p k) (q k)).aemeasurable.congr ?_
    filter_upwards [ae_j1CubeFluctuation_eq_versionFluctuation hV] with a ha
    funext k
    exact (ha η r z (p k) (q k)).symm

end Limit

/-! ## (5.71) -/

section Homogenized

variable {P : Measure (CoefficientField d Λ)}
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}

/-- **The slope of Lemma 4.17 at `q = āp` is zero**: `ξ* = -p + ā⁻¹āp = 0`, so the corrected
field `G_{ξ*} = ξ* + ∇φ_{ξ*}` of `lemma_4_17` vanishes (uniqueness of corrector gradients). -/
theorem ae_lemma425Field_homogenized_eq_zero (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (p : Vec d) :
    ∀ᵐ a ∂P, lemma425Field S p (S.homogenized.mulVec p) a =ᵐ[volume] 0 := by
  have := hP.1
  have hdet : IsUnit S.homogenized.det :=
    isUnit_det_of_coercive fun ξ => (S.homogenizedMatrixBounds (by linarith) ξ).1
  have h0 : homogenizedSlope S.homogenized p (S.homogenized.mulVec p) = 0 := by
    rw [homogenizedSlope, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, sub_self]
  set e := homogenizedSlope S.homogenized p (S.homogenized.mulVec p)
  let ψ : Corrector P e := (Corrector.linearCombination (ι := Unit) (fun _ => S.corrector e)
    (fun _ => (0 : ℝ))).ofEq (by simp [h0])
  have hψ : ∀ a y, ψ.grad a y = 0 := fun a y => by
    simp [ψ, Corrector.ofEq, Corrector.linearCombination]
  filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) ψ] with a ha
  filter_upwards [ha] with y hy
  show e + (S.corrector e).grad a y = 0
  rw [hy, hψ, h0, add_zero]

/-- **Proof of Proposition 5.25, first paragraph: Lemma 4.17 and (4.14)**. There is
`C(d, Λ) < ∞` such that `J₁(Φ_{x,t}, p, āp) ≤ O_{1/2}(C t^{-d})` for every law, `x`, `t ≥ 1` and
`p, āp ∈ B₁`. The slope `ξ*` of Lemma 4.17 at `q = āp` is zero, so Lemma 4.17 at `α = d/2` and
`s = 1` (with `Fluc(1, d/2)` from Theorem 4.6, `lemma_4_25_maximizer_distance`) gives
`‖∇v‖_{L²(Φ_{x,t})} ≤ O_1(C t^{-d/2})`, and by (4.14), `J₁ = ½ ∫ Φ ∇v·a∇v ≤ (Λ/2) ‖∇v‖²`. -/
theorem exists_aeOsBound_J1Heat_homogenized (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (x : Vec d) (t : ℝ), 1 ≤ t → ∀ p : Vec d,
        euclideanNorm p < 1 → euclideanNorm (S.homogenized.mulVec p) < 1 →
        AEOsBound P (fun a => J1Heat a x t p (S.homogenized.mulVec p)) (1 / 2)
          (C * t ^ (-(d : ℝ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_4_25_maximizer_distance hd hΛ one_pos one_lt_two
  have hΛ2 : 0 < Λ / 2 := by linarith
  refine ⟨Λ / 2 * C₁ ^ 2, by positivity, fun P hP S x t ht p hp hq => ?_⟩
  have := hP.1
  have ht0 : 0 < t := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set q := S.homogenized.mulVec p
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x ht0 p q
  have hY := ((h1 P hP S x t ht p q hp hq v hv).sq
    (Eventually.of_forall fun a => Real.sqrt_nonneg _)).const_mul hΛ2
  refine (hY.of_le_ae (aestronglyMeasurable_J1Heat hΛ0 P x t ht0 p q).aemeasurable ?_).mono_scale
    (le_of_eq ?_)
  · filter_upwards [hv, ae_lemma425Field_homogenized_eq_zero hd hΛ hP S p,
      ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S] with a hva hGa hS hM
    -- (4.14): `J₁ = ½ ∫ Φ ∇v·a∇v`
    obtain ⟨hi, hJ⟩ := hva.J1_eq_integral hS (hM x t ht0)
    obtain ⟨hi2, -, -⟩ := hva.bounds hS (hM x t ht0)
    -- `G_{ξ*} = 0`
    have hsq : ∫ y, heatKernel x t y * euclideanNorm ((v a).grad y - lemma425Field S p q a y) ^ 2
        = ∫ y, heatKernel x t y * euclideanSq ((v a).grad y) := by
      refine integral_congr_ae ?_
      filter_upwards [hGa] with y hy
      rw [hy, Pi.zero_apply, sub_zero, euclideanNorm_sq]
    rw [Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x t y)
      (sq_nonneg _)), hsq]
    have hle : ∀ y, heatKernel x t y * dot ((v a).grad y) ((a y).mulVec ((v a).grad y)) ≤
        Λ * (heatKernel x t y * euclideanSq ((v a).grad y)) := fun y => by
      have := mul_le_mul_of_nonneg_left (a.elliptic y ((v a).grad y)).2 (heatKernel_nonneg x t y)
      linarith
    have hI := integral_mono hi (hi2.const_mul Λ) hle
    rw [integral_const_mul] at hI
    show J1 a (heatKernel x t) p q ≤ _
    rw [hJ]
    linarith
  · have e : (t ^ (-((d : ℝ) / 2))) ^ 2 = t ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
    ring

/-- **The left side of (5.72) at `(p, āp)` tends to zero in probability**, as in the book: by
Lemma 4.17 and (4.14), `J₁(Φ_{x,t}, p, āp) ≤ O_{1/2}(C t^{-d})`
(`exists_aeOsBound_J1Heat_homogenized`). At `t = r^η`, the average over `□_r(z)` is
`O_{1/2}(C r^{-ηd})` by Lemma A.4, and its mean is at most `C r^{-ηd}`; as `J₁ ≥ 0`,
`|r^{d/2} ⨍ (J₁ - E J₁)| ≤ r^{d/2} ⨍ J₁ + r^{d/2} E J₁ ≤ O_{1/2}(C r^{d/2 - ηd}) + C r^{d/2 - ηd}`,
and `η > 1/2`. -/
theorem negligible_j1CubeFluctuation_homogenized (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (S : HomogenizationData P) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    {η : ℝ} (hη : 1 / 2 < η) (z : Vec d) {p : Vec d} (hp : euclideanNorm p < 1)
    (hq : euclideanNorm (S.homogenized.mulVec p) < 1) :
    Negligible P fun r a => j1CubeFluctuation P η r z p (S.homogenized.mulVec p) a := by
  have := hP.1
  obtain ⟨C, hC, hJ⟩ := exists_aeOsBound_J1Heat_homogenized hd hΛ
  set q := S.homogenized.mulVec p
  set K := Λ * euclideanSq p + euclideanSq q
  set M : ℝ := 1 + 2 * ((⌈(1 / 2 : ℝ)⁻¹⌉₊).factorial : ℝ)
  set A : ℝ := lemmaA4Const (1 / 2)
  have hA : 0 < A := lt_of_lt_of_le one_pos (one_le_lemmaA4Const one_half_pos)
  have hM : 0 < M := by positivity
  have hη0 : 0 < η := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hexp : (0 : ℝ) < (d : ℝ) * η - (d : ℝ) / 2 := by
    rw [show (d : ℝ) * η - (d : ℝ) / 2 = d * (η - 1 / 2) by ring]
    exact mul_pos hd0 (by linarith)
  have hlim : Tendsto (fun r : ℝ => r ^ (-((d : ℝ) * η - (d : ℝ) / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp
  -- the rate `r^{d/2} t^{-d} = r^{d/2 - ηd}` at `t = r^η`
  have hrate : ∀ r : ℝ, 0 < r → r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-(d : ℝ)) =
      r ^ (-((d : ℝ) * η - (d : ℝ) / 2)) := fun r hr => by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have hVm' : ∀ x t, Measurable fun a => V a (x, t, p, q) := fun x t =>
    (measurable_heatVersion hVm t p q).comp (measurable_id.prodMk measurable_const)
  -- the book's bound for the version `V` of `J₁`
  have hVx : ∀ x t, 1 ≤ t → OsBound P (fun a => V a (x, t, p, q)) (1 / 2) (C * t ^ (-(d : ℝ))) :=
    fun x t ht => by
      have h := (hJ P hP S x t ht p hp hq).of_le_ae (hVm' x t).aemeasurable
        (hV.mono fun a ha => (ha (x, t, p, q)).le)
      exact ⟨hVm' x t, h.2.1, h.2.2.1, h.2.2.2⟩
  -- the average of `J₁` over the cube, by Lemma A.4
  let Y : ℝ → CoefficientField d Λ → ℝ := fun r a =>
    r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ * ∫ x in cube z r, V a (x, r ^ η, p, q))
  have hY : Negligible P Y := by
    refine negligible_of_aeOsBound one_half_pos
      (θ := fun r => A * C * r ^ (-((d : ℝ) * η - (d : ℝ) / 2)))
      (by simpa using hlim.const_mul (A * C)) ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop hη0).eventually_ge_atTop 1]
      with r hr ht
    have := isFiniteMeasure_volume_restrict_cube z r
    have ht0 : 0 < r ^ η := by linarith
    have hvol : (volume : Measure (Vec d)).real (cube z r) = r ^ d :=
      toReal_volume_cube z hr.le
    have hrd : 0 < r ^ d := pow_pos hr d
    have hθ0 : 0 < C * (r ^ η) ^ (-(d : ℝ)) := mul_pos hC (Real.rpow_pos_of_pos ht0 _)
    have hθI : ∫ _x in cube z r, C * (r ^ η) ^ (-(d : ℝ)) = r ^ d * (C * (r ^ η) ^ (-(d : ℝ))) := by
      rw [integral_const, measureReal_restrict_apply_univ, hvol, smul_eq_mul]
    have h4 := (osBound_integral_lemmaA4 (P := P) (μ := (volume : Measure (Vec d)).restrict
      (cube z r)) (X := fun x a => V a (x, r ^ η, p, q))
      (θ := fun _ => C * (r ^ η) ^ (-(d : ℝ)))
      ((measurable_heatVersion hVm _ p q).comp measurable_swap)
      (fun x a => (hVb a x _ ht0 p q).1) measurable_const (integrable_const _)
      (by rw [hθI]; positivity) (fun x => hVx x _ ht)).2
    rw [hθI] at h4
    have hc : 0 < r ^ ((d : ℝ) / 2) * (r ^ d)⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos hr _) (inv_pos.mpr hrd)
    refine ((h4.const_mul hc).aeOsBound_of_ae_eq (Eventually.of_forall fun a => ?_)).mono_scale
      (le_of_eq ?_)
    · have hI0 : 0 ≤ ∫ x in cube z r, V a (x, r ^ η, p, q) :=
        integral_nonneg fun x => (hVb a x _ ht0 p q).1
      simp only [Y]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr _).le
        (mul_nonneg (inv_pos.mpr hrd).le hI0))]
      ring
    · calc r ^ ((d : ℝ) / 2) * (r ^ d)⁻¹ * (A * (r ^ d * (C * (r ^ η) ^ (-(d : ℝ)))))
          = A * C * (r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-(d : ℝ))) * ((r ^ d)⁻¹ * r ^ d) := by ring
        _ = A * C * r ^ (-((d : ℝ) * η - (d : ℝ) / 2)) := by
          rw [inv_mul_cancel₀ hrd.ne', mul_one, hrate r hr]
  -- the mean of `J₁`
  have hD : Negligible P fun r (_ : CoefficientField d Λ) =>
      M * C * r ^ (-((d : ℝ) * η - (d : ℝ) / 2)) :=
    negligible_of_abs_le (by simpa using hlim.const_mul (M * C))
      ((eventually_gt_atTop 0).mono fun r hr => Eventually.of_forall fun _ =>
        (abs_of_nonneg (mul_nonneg (mul_nonneg hM.le hC.le)
          (Real.rpow_pos_of_pos hr _).le)).le)
  refine (hY.add hD).of_le ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop hη0).eventually_ge_atTop 1]
    with r hr ht
  filter_upwards [ae_j1CubeFluctuation_eq_versionFluctuation hV] with a ha
  rw [ha η r z p q]
  have := isFiniteMeasure_volume_restrict_cube z r
  have ht0 : 0 < r ^ η := by linarith
  have hvol : (volume : Measure (Vec d)).real (cube z r) = r ^ d := toReal_volume_cube z hr.le
  have hrd : 0 < r ^ d := pow_pos hr d
  have hEV0 : ∀ x, 0 ≤ ∫ a', V a' (x, r ^ η, p, q) ∂P := fun x =>
    integral_nonneg fun a => (hVb a x _ ht0 p q).1
  have hVi : ∀ x, Integrable (fun a => V a (x, r ^ η, p, q)) P := fun x =>
    Integrable.of_bound (hVm' x _).aestronglyMeasurable K
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hVb a x _ ht0 p q).1]
        exact (hVb a x _ ht0 p q).2)
  have hEVK : ∀ x, ∫ a', V a' (x, r ^ η, p, q) ∂P ≤ K := fun x =>
    (integral_mono (hVi x) (integrable_const K) fun a => (hVb a x _ ht0 p q).2).trans
      (by simp)
  -- the mean of `J₁` is at most `M C t^{-d}` (the moment bound of `O_{1/2}`)
  have hEV : ∀ x, ∫ a', V a' (x, r ^ η, p, q) ∂P ≤ M * C * (r ^ η) ^ (-(d : ℝ)) := fun x => by
    have h := (hVx x _ ht).integral_le_of_nonneg fun a => (hVb a x _ ht0 p q).1
    exact h.trans_eq (by simp only [M]; ring)
  have hf1 : IntegrableOn (fun x => V a (x, r ^ η, p, q)) (cube z r) :=
    Integrable.of_bound ((measurable_heatVersion hVm _ p q).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hVb a x _ ht0 p q).1]
        exact (hVb a x _ ht0 p q).2)
  have hf2 : IntegrableOn (fun x => ∫ a', V a' (x, r ^ η, p, q) ∂P) (cube z r) :=
    Integrable.of_bound (measurable_integral_heatVersion hVm _ p q).aestronglyMeasurable K
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hEV0 x)]
        exact hEVK x)
  have hI : |∫ x in cube z r, (V a (x, r ^ η, p, q) - ∫ a', V a' (x, r ^ η, p, q) ∂P)| ≤
      (∫ x in cube z r, V a (x, r ^ η, p, q)) + r ^ d * (M * C * (r ^ η) ^ (-(d : ℝ))) := by
    rw [integral_sub hf1 hf2]
    have h2 : ∫ x in cube z r, ∫ a', V a' (x, r ^ η, p, q) ∂P ≤
        r ^ d * (M * C * (r ^ η) ^ (-(d : ℝ))) := by
      refine (integral_mono hf2 (integrable_const _) hEV).trans_eq ?_
      rw [integral_const, measureReal_restrict_apply_univ, hvol, smul_eq_mul]
    have h0 : 0 ≤ ∫ x in cube z r, ∫ a', V a' (x, r ^ η, p, q) ∂P := integral_nonneg hEV0
    have h1 : 0 ≤ ∫ x in cube z r, V a (x, r ^ η, p, q) :=
      integral_nonneg fun x => (hVb a x _ ht0 p q).1
    rw [abs_le]
    constructor <;> linarith
  have hY0 : 0 ≤ Y r a := mul_nonneg (Real.rpow_pos_of_pos hr _).le
    (mul_nonneg (inv_pos.mpr hrd).le (integral_nonneg fun x => (hVb a x _ ht0 p q).1))
  have hD0 : 0 ≤ M * C * r ^ (-((d : ℝ) * η - (d : ℝ) / 2)) :=
    mul_nonneg (mul_nonneg hM.le hC.le) (Real.rpow_pos_of_pos hr _).le
  rw [abs_of_nonneg (add_nonneg hY0 hD0)]
  simp only [versionFluctuation, Y]
  rw [setAverage_eq, hvol, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    abs_of_pos (inv_pos.mpr hrd)]
  calc r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        |∫ x in cube z r, (V a (x, r ^ η, p, q) - ∫ a', V a' (x, r ^ η, p, q) ∂P)|)
      ≤ r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        ((∫ x in cube z r, V a (x, r ^ η, p, q)) + r ^ d * (M * C * (r ^ η) ^ (-(d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (inv_pos.mpr hrd).le)
          (Real.rpow_pos_of_pos hr _).le
    _ = r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ * ∫ x in cube z r, V a (x, r ^ η, p, q)) +
        M * C * (r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-(d : ℝ))) * ((r ^ d)⁻¹ * r ^ d) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hrd.ne', mul_one, hrate r hr]

end Homogenized

/-! ## Proposition 5.25 -/

/-- **Proposition 5.25, (5.71)-(5.72)**: there is `η₁(d) ∈ (1/2, 1)` such that, for every `Λ > 1`,
every law satisfying the assumptions and every homogenization datum `S` (its `ā`), there is a
Gaussian quadratic form `Q` (of law `μ`) with `Q(p, āp) = 0` almost surely for every `p` (5.71), and
for every `η ∈ [η₁, 1)` and `z`, (5.72) holds jointly over finitely many `(p, q) ∈ ℝ^d × ℝ^d`.

Dependence: `η₁` depends on `d` only (book: (5.82)-(5.83) with `s ∈ (1, 2)` and `δ` fixed: any
`η₁ ∈ (1/2, 1)` with `η₁α > d/2` and `η₁(1 + δ) < 1`); `Q`, i.e. its law `μ`, depends on the law `P`
(it is unique, being a limit in law) and not on `η`, `z`. Proof route: (5.71) from Lemma 4.17 at
`α = d/2` and (4.14); (5.72) from the localization (5.85), the induction (5.106)-(5.115) on the
trimmed blocks (trimmed by `2ρ + 2` per side, ruling R3, item 2) with Lemmas 5.27-5.30, quadratic
scaling (`J1Structure.J1_smul_smul`) from `p, q ∈ B₁`, and polarization over `B₁`; the `x`-integrals
use `HasJointHeatVersion`. -/
theorem proposition_5_25 (hd : 2 ≤ d) :
    ∃ η₁ : ℝ, 1 / 2 < η₁ ∧ η₁ < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∃ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ ∧
          (∀ p : Vec d, ∀ᵐ M ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)),
            quadFormValue M p (S.homogenized.mulVec p) = 0) ∧
          IsJ1QuadraticLimit P η₁ μ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- the window `s = 3/2`, `δ = 1/8`, `γ = (9d + 1)/16`, `η₁ = (8/9)(18d + 1)/(18d + 2)`
  have hA : (0 : ℝ) < 162 * d + 18 := by linarith
  have hA' : (162 * d + 18 : ℝ) ≠ 0 := hA.ne'
  have hηγ : (144 * d + 8) / (162 * d + 18) * ((9 * d + 1) / 16) = (18 * (d : ℝ) + 1) / 36 := by
    field_simp
    ring
  have h98 : (1 + 1 / 8 : ℝ)⁻¹ = 8 / 9 := by norm_num
  have hw : BlockWindow d (3 / 2) (1 / 8) ((9 * d + 1) / 16) ((144 * d + 8) / (162 * d + 18)) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by linarith, lt_min ?_ (by linarith), ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith
    · rw [lt_div_iff₀ hA]
      linarith
    · rw [gt_iff_lt, hηγ]
      linarith
    · rw [h98, div_lt_iff₀ hA]
      linarith
  have hη1 : (144 * d + 8) / (162 * d + 18) < (1 : ℝ) := by
    rw [div_lt_one hA]
    linarith
  refine ⟨(144 * d + 8) / (162 * d + 18), hw.2.2.2.2.2.1, hη1, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  obtain ⟨α, σ, θ, C₀, C', hc, hloc⟩ := localizedEnergy_holds d hd Λ (3 / 2) (1 / 8)
    ((9 * d + 1) / 16) hΛ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
  obtain ⟨W, hW⟩ := hloc P hP
  -- (5.72): the joint limit of the polarized blocks and its image by `polarMatrix`
  obtain ⟨ρ, hρ, hproj⟩ := exists_tendstoInDistribution_polarBlocks hd hΛ hw hc hP W hW
  obtain ⟨V, hVm, hV, hVb, hVq⟩ := exists_quadratic_heatVersion hd hΛ hP S
  have hlim : IsJ1QuadraticLimit P ((144 * d + 8) / (162 * d + 18)) (ρ.map polarMatrix) :=
    fun η hη₁ hη z n p q => tendstoInDistribution_j1CubeFluctuation hd hΛ hw hη₁ hη hc hP W hW
      hVm hV hVb hVq ρ z (hρ z) n p q
  refine ⟨ρ.map polarMatrix, isGaussianQuadraticForm_map_polarMatrix ρ hproj, fun p => ?_, hlim⟩
  -- (5.71): scale `p` into `B₁`, and compare the limit with the limit `0` in probability
  have hn : ∀ v : Vec d, 0 ≤ euclideanNorm v := fun v => Real.sqrt_nonneg _
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = 1 + euclideanNorm p + euclideanNorm (S.homogenized.mulVec p) := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hDdef]
    linarith [hn p, hn (S.homogenized.mulVec p)]
  have hε : 0 < D⁻¹ := inv_pos.mpr hD
  have hsm : ∀ v : Vec d, euclideanNorm v ≤ D - 1 → euclideanNorm (D⁻¹ • v) < 1 :=
    fun v hv => by
      rw [euclideanNorm_smul_abs, abs_of_pos hε, ← div_eq_inv_mul, div_lt_one hD]
      linarith
  have hp' := hsm p (by rw [hDdef]; linarith [hn (S.homogenized.mulVec p)])
  have hq' : euclideanNorm (S.homogenized.mulVec (D⁻¹ • p)) < 1 := by
    rw [Matrix.mulVec_smul]
    exact hsm _ (by rw [hDdef]; linarith [hn p])
  have hneg := negligible_j1CubeFluctuation_homogenized hd hΛ hP S hVm hV hVb hw.2.2.2.2.2.1 0
    hp' hq'
  have h1 := hlim _ le_rfl hη1 0 1 (fun _ => D⁻¹ • p) fun _ => S.homogenized.mulVec (D⁻¹ • p)
  have hm : TendstoInMeasure P (fun (r : ℝ) (a : CoefficientField d Λ) (_ : Fin 1) =>
      j1CubeFluctuation P ((144 * d + 8) / (162 * d + 18)) r 0 (D⁻¹ • p)
        (S.homogenized.mulVec (D⁻¹ • p)) a) atTop 0 :=
    tendstoInMeasure_of_negligible fun _ => hneg
  have h2 := hm.tendstoInDistribution_of_aemeasurable h1.forall_aemeasurable
    measurable_zero.aemeasurable
  have heq := tendstoInDistribution_unique _ h1 h2
  have hG : Measurable fun (M : Fin (d + d) → Fin (d + d) → ℝ) (_ : Fin 1) =>
      quadFormValue M (D⁻¹ • p) (S.homogenized.mulVec (D⁻¹ • p)) :=
    (continuous_quadFormValue (n := 1) (fun _ => D⁻¹ • p)
      fun _ => S.homogenized.mulVec (D⁻¹ • p)).measurable
  have h0 : ∀ᵐ y ∂P.map (0 : CoefficientField d Λ → Fin 1 → ℝ), y = 0 :=
    (ae_map_iff measurable_zero.aemeasurable (measurableSet_singleton _)).mpr
      (Eventually.of_forall fun _ => rfl)
  rw [← heq] at h0
  filter_upwards [ae_of_ae_map hG.aemeasurable h0] with M hM
  have hM0 := congrFun hM 0
  simp only [Pi.zero_apply] at hM0
  rw [Matrix.mulVec_smul, quadFormValue_smul] at hM0
  exact (mul_eq_zero.mp hM0).resolve_left (pow_ne_zero 2 hε.ne')

end QSH
