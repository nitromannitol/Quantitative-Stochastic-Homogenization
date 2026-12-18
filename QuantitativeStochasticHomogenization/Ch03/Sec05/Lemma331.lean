import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Sandwich
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Chart
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformCharts
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Hypotheses
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletBoundaryScaling

/-!
# Lemma 3.31: boundary harmonic approximation, from Theorem 2.18 on the class `G_η`

Armstrong–Kuusi–Mourrat, Section 3.5, Lemma 3.31 (pp. 111–112). The printed proof is "almost the
same as that of Proposition 3.2", with the global Meyers estimate (Theorem C.7) and the Caccioppoli
estimate near the boundary. As in `Proposition32.lean` (`harmonicApprox_of_bound`), the scale
`t = εR` is rescaled to a fixed size and Theorem 2.18 is applied with `ε' = ε/(2t)`.

Filled gap: the rescaled domain changes with `t`, so Theorem 2.18 is needed with
constants uniform over a class of domains. It is applied on a sandwich domain `W_t`,
`B_{t/2} ∩ U ⊆ W_t ⊆ B_{7t/8} ∩ U`, with `(2t)⁻¹ W_t` in the class `G_{1/20}` of side `3/10`
(`exists_graphCylinder_sandwich`). The Dirichlet solution on `W_t` restricts to `B_{t/2} ∩ U`
(`sandwich_restrict`, `scalarRms_le_sqrt_volume_ratio_mul`).

Two inputs are taken as named hypotheses (`Lemma331Hypotheses.lean`):
* `Theorem218ClassStatement`: Theorem 2.18 on the class `G_η` with `β(δ, d, Λ)` and `X` chosen
  before the domain (with the rotated charts in the class);
* `BoundaryMeyersStatement`: the two displayed estimates of the printed proof combined, the
  boundary Meyers estimate (Theorem C.7) and the Caccioppoli estimate with data `g`, with the
  exponent `δ(d, Λ)` and constants uniform in the scale `t ≤ T(U)`.

Departure from the printed proof (erratum E-3.31-bc): the hypothesis `u = g on B_{εR} ∩ ∂U` is added to the print.
Departure from the printed proof (erratum E3-31-large): the conclusion is stated for `εR ≤ T(U)`.

`lemma_3_31_of_class_uniform`: `α` before `s`, `γ` and the numbers, and `C`, `T` from the chart
numbers `(L, H, r)` at `0` and the constants `(C_M, T_M)` of the Meyers estimate, before `U`.
-/

open MeasureTheory Filter Set
open scoped Matrix
open scoped ENNReal NNReal Pointwise
open QSH.BoundaryChartNormal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The harmonic approximation on a dilated domain** `W = cV`, from the estimate of Theorem 2.18
on `V` for one coefficient field: for `u ∈ W^{1,2+δ}(W)` solving `-∇·(a(·/ε)∇u) = 0` in `W`, the
`A`-harmonic `ū ∈ u + H¹₀(W)` satisfies
`‖u - ū‖²_{L̲²(W)} ≤ C₁ (c ‖∇u‖_{L̲^{2+δ}(W)})² ((ε/c)^{β(d-s')} + X (ε/c)^{s'})`. -/
theorem harmonicApprox_dilated (hΛ : 1 ≤ Λ) {δ C₁ β s' X : ℝ} (hδ : 0 < δ)
    (a : CoefficientField d Λ)
    (A : Mat d) (hAt : A.transpose = A) (hA1 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA2 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    {V : Set (Vec d)} (hVm : MeasurableSet V) (hVt : volume V ≠ ⊤)
    (h218 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p V (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 V (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence V (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 V (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence V (fun x => A.mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume V (fun x => uε x - u x)) ^ 2 ≤
          ENNReal.ofReal C₁ * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s')) + X * ε ^ s'))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hεc : ε ≤ c) (hWo : IsOpen (c • V))
    (hWb : Bornology.IsBounded (c • V))
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hW : IsW1p (c • V) (ENNReal.ofReal (2 + δ)) u G)
    (hdiv : HasWeakDivergence (c • V) (fun x => (a (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0)) :
    ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d), H1 (c • V) ubar Gbar ∧
      HasWeakDivergence (c • V) (fun x => A.mulVec (Gbar x)) (fun _ => 0) ∧
      H01 (c • V) (fun x => ubar x - u x) (fun x => Gbar x - G x) ∧
      ENNReal.ofReal (scalarRms volume (c • V) (fun x => u x - ubar x)) ^ 2 ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal c * PDE.eLpMeanNormOn (c • V)
            (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (G x))) ^ 2 *
          ENNReal.ofReal ((ε / c) ^ (β * ((d : ℝ) - s')) + X * (ε / c) ^ s') := by
  set W : Set (Vec d) := c • V with hWdef
  have hWm : MeasurableSet W := hWo.measurableSet
  have hWt : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVt
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hH1 : H1 W u G := ⟨hW.1.mono_exponent hp2, hW.2.1.mono_exponent hp2, hW.2.2⟩
  -- the `A`-harmonic Dirichlet solution on `W`
  obtain ⟨ub, gb, h0, hH1b, hdivb⟩ := exists_boundaryLayerSolution hΛ
    (constantCoefficientField (Λ := Λ) A hAt hA1 hA2) one_pos hWo hWb hH1
  have hdivb' : HasWeakDivergence W (fun x => A.mulVec (gb x)) (fun _ => 0) := hdivb
  -- rescaling to `V`
  have hmapV : ∀ y ∈ V, c • y ∈ W := fun y hy => Set.smul_mem_smul_set hy
  have hmap0 : ∀ y ∈ V, c • y + 0 ∈ W := fun y hy => by rw [add_zero]; exact hmapV y hy
  have hGc : ∀ i, MemLp (fun x => G (c • x) i) 2 (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => G x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hH1.2.1 i)
    simpa only [add_zero] using h
  set a' : CoefficientField d Λ := rescaledCoefficientField a hε.ne' with ha'
  have hloc1 : ∀ i, LocallyIntegrableOn
      (fun x => ((fun y => a (ε⁻¹ • y)) (c • x)).mulVec (G (c • x)) i) V volume := fun i => by
    have h := memLp_coefficient_mulVec_apply (rescaledCoefficientField a' (inv_ne_zero hc.ne'))
      (memLp_pi_iff.2 hGc) i
    simp only [rescaledCoefficientField_apply, inv_inv, ha'] at h
    exact IntegrableOn.locallyIntegrableOn (h.integrable one_le_two)
  obtain ⟨hf2, hF2, hfF, hdivF⟩ := rescale_h1_div hWm hVm hVt hc hmapV (fun y => a (ε⁻¹ • y))
    hH1.1 (fun i => MemLp.eval hH1.2.1 i) hH1.2.2 hdiv hloc1
  have e : ∀ x : Vec d, ε⁻¹ • c • x = (ε / c)⁻¹ • x := fun x => by
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_comm]
  have hdivF' : HasWeakDivergence V (fun x => (a ((ε / c)⁻¹ • x)).mulVec (c • G (c • x)))
      (fun _ => 0) := by
    simp only [e] at hdivF
    exact hdivF
  have hgbc : ∀ i, MemLp (fun x => gb (c • x) i) 2 (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => gb x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hH1b.2.1 i)
    simpa only [add_zero] using h
  have hloc2 : ∀ i, LocallyIntegrableOn
      (fun x => ((fun _ => A) (c • x)).mulVec (gb (c • x)) i) V volume := fun i =>
    IntegrableOn.locallyIntegrableOn ((TwoScale.memLp_const_mulVec A hgbc i).integrable one_le_two)
  obtain ⟨-, -, -, hdivu⟩ := rescale_h1_div hWm hVm hVt hc hmapV (fun _ => A)
    hH1b.1 (fun i => MemLp.eval hH1b.2.1 i) hH1b.2.2 hdivb' hloc2
  -- the data on `V` in `W^{1,2+δ}`
  have hfp : MemLp (fun x => u (c • x)) (ENNReal.ofReal (2 + δ)) (volume.restrict V) := by
    have h := MemLp.comp_smul_add_restrict hWm hVm hc.ne' 0 hmap0 hW.1
    simpa only [add_zero] using h
  have hFp : ∀ i, MemLp (fun x => (c • G (c • x)) i) (ENNReal.ofReal (2 + δ))
      (volume.restrict V) := fun i => by
    have h := MemLp.comp_smul_add_restrict (f := fun x => G x i) hWm hVm hc.ne' 0 hmap0
      (MemLp.eval hW.2.1 i)
    simp only [add_zero] at h
    exact h.const_mul c
  have hWV : IsW1p V (ENNReal.ofReal (2 + δ)) (fun x => u (c • x)) (fun x => c • G (c • x)) :=
    ⟨hfp, memLp_pi_iff.2 hFp, hfF⟩
  -- the boundary conditions on `V`
  have hHf : H01 V (fun x => u (c • x) - u (c • x)) (fun x => c • G (c • x) - c • G (c • x)) :=
    (H01_zero V).congr (fun x => (sub_self _).symm) (fun x => (sub_self _).symm)
  have hb0 := H01.comp_smul_inv hVm hVt hc h0
  have hH0 : H01 V (fun x => ub (c • x) - u (c • x)) (fun x => c • gb (c • x) - c • G (c • x)) :=
    ((H01_zero V).add_smul hb0 c).congr (fun x => by field_simp; try simp only [zero_add])
      (fun x => by
      simp only [zero_add, smul_sub])
  have hb := h218 (ε / c) (div_pos hε hc) ((div_le_one hc).2 hεc) _ _ hWV
    (fun x => u (c • x)) (fun x => ub (c • x)) (fun x => c • G (c • x))
    (fun x => c • gb (c • x)) hHf hdivF' hH0 hdivu
  have hrms : scalarRms volume V (fun x => u (c • x) - ub (c • x)) =
      scalarRms volume W (fun x => u x - ub x) :=
    TwoScale.scalarRms_comp_smul hc V (fun x => u x - ub x)
  have hFn : PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (c • G (c • x))) =
        ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x)) := by
    have e1 : (fun x => euclideanNorm (c • G (c • x))) =
        c • fun x => euclideanNorm (G (c • x)) := by
      funext x; rw [euclideanNorm_smul, abs_of_pos hc]; rfl
    have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (G x))
        (PDE.normalizedVolumeOn (c • V)) :=
      aestronglyMeasurable_euclideanNorm_normalizedVolumeOn le_rfl
        (fun i => MemLp.eval hH1.2.1 i)
    rw [e1, PDE.eLpMeanNormOn, eLpNorm_const_smul, Real.enorm_of_nonneg hc.le]
    change ENNReal.ofReal c * PDE.eLpMeanNormOn V (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G (c • x))) = _
    rw [eLpMeanNormOn_comp_smul hc V _ hmeas]
  beta_reduce at hb
  rw [hrms, hFn] at hb
  exact ⟨ub, gb, hH1b, hdivb', h0, hb⟩

/-- `B_{7/16} ⊆ □_0`. -/
theorem ball_seven_sixteenths_subset_triadicCube :
    ball (0 : Vec d) (7 / 16) ⊆ triadicCube d 0 := fun x hx => by
  have h := mem_ball_zero_iff''.1 hx
  refine Set.mem_pi.2 fun i _ => ?_
  have hi := (abs_apply_le' x i).trans_lt h
  rw [abs_lt] at hi
  simp only [pow_zero, Set.mem_Ioo]
  constructor <;> linarith [hi.1, hi.2]

/-- The rate of Lemma 3.31: for `ε/c ≤ R⁻¹`, `X ≤ R^s`, `s' = (s+d)/2`,
`(ε/c)^{β(d-s')} + X (ε/c)^{s'} ≤ 2 (R^{-α(d-s)})²` with `α = min β 1 / 4`. -/
theorem lemma331_rate {β s X R r : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsd : s < d) (hR1 : 1 ≤ R)
    (hXR : X ≤ R ^ s) (hr0 : 0 ≤ r) (hrR : r ≤ R⁻¹) :
    r ^ (β * ((d : ℝ) - (s + d) / 2)) + X * r ^ ((s + d) / 2) ≤
      2 * (R ^ (-(min β 1 / 4 * ((d : ℝ) - s)))) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  have hx1 : 0 ≤ β * ((d : ℝ) - (s + d) / 2) := mul_nonneg hβ.le (by linarith)
  have hFsq : (R ^ (-(min β 1 / 4 * ((d : ℝ) - s)))) ^ 2 =
      R ^ (-(min β 1 * ((d : ℝ) - s) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 1; push_cast; ring
  have hb1 : r ^ (β * ((d : ℝ) - (s + d) / 2)) ≤ R ^ (-(min β 1 * ((d : ℝ) - s) / 2)) := by
    refine (Real.rpow_le_rpow hr0 hrR hx1).trans ?_
    refine inv_rpow_le_rpow_neg hR1 ?_
    have : min β 1 * ((d : ℝ) - s) ≤ β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hds.le
    linarith
  have hb2 : X * r ^ ((s + d) / 2) ≤ R ^ (-(min β 1 * ((d : ℝ) - s) / 2)) := by
    calc X * r ^ ((s + d) / 2) ≤ R ^ s * R ^ (-((s + d) / 2)) :=
          mul_le_mul hXR ((Real.rpow_le_rpow hr0 hrR (by linarith)).trans
            (inv_rpow_le_rpow_neg hR1 le_rfl))
            (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-(((d : ℝ) - s) / 2)) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
          have : min β 1 * ((d : ℝ) - s) ≤ 1 * ((d : ℝ) - s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hds.le
          linarith
  rw [hFsq]
  linarith

/-- `|W| ≤ 16^d |S|` gives `(|W|/|S|)^{1/2} ≤ 4^d`. -/
theorem sqrt_volume_ratio_le_four_pow {W S : Set (Vec d)} (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) (hvolW : volume W ≤ ENNReal.ofReal (16 ^ d) * volume S) :
    Real.sqrt (volume.real W / volume.real S) ≤ 4 ^ d := by
  have hSr : 0 < volume.real S := ENNReal.toReal_pos hS0 hSt
  have h1 : volume.real W ≤ 16 ^ d * volume.real S := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) hvolW
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have h2 : volume.real W / volume.real S ≤ (4 ^ d) ^ 2 := by
    rw [div_le_iff₀ hSr, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num
    exact h1
  calc Real.sqrt (volume.real W / volume.real S) ≤ Real.sqrt ((4 ^ d) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = 4 ^ d := Real.sqrt_sq (by positivity)

/-- **Lemma 3.31** (3.134)-(3.136), from Theorem 2.18 on the class `G_η`
(`Theorem218ClassStatement`) and the uniform boundary Meyers–Caccioppoli estimate
on `U` (its conclusion, as a hypothesis).

Filled gap: Theorem 2.18 is applied on the sandwich domain `W_t = 2t V_t`,
`V_t ∈ G_{1/20}` of side `3/10` (`exists_graphCylinder_sandwich`), and the Dirichlet solution on
`W_t` is restricted to `B_{t/2} ∩ U` (`sandwich_restrict`), `t = εR`.

Departure from the printed proof (erratum E-3.31-bc): the hypothesis `u = g on B_{εR} ∩ ∂U` is added.
Departure from the printed proof (erratum E3-31-large): the conclusion is stated for `εR ≤ T(U)`.

Uniform form: `C` and `T = min T_M T_g` are chosen from the chart numbers `(L, H, r)` at `0` and the
constants `(C_M, T_M)` of the boundary Meyers estimate on `U` (given as a hypothesis), before `U`;
`T_g` is the scale of `exists_graphCylinder_sandwich_uniform`. -/
theorem lemma_3_31_of_class_uniform (h218 : Theorem218ClassStatement) (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ {s : ℝ} {γ : ℝ≥0}, 0 < s → s < d → 0 < γ →
    ∀ {L H r CM TM : ℝ}, 0 ≤ L → 0 ≤ H → 0 < r → 0 < CM → 0 < TM →
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ U : Set (Vec d), IsOpen U → (0 : Vec d) ∈ frontier U →
      C1HolderChartAt U γ L H r →
      (∀ (a : CoefficientField d Λ) (ε t : ℝ), 0 < ε → 0 < t → t ≤ TM →
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
        ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
          H1 (ball 0 t ∩ U) u G →
          HasWeakDivergence (ball 0 t ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
            (fun _ => 0) →
          VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x)
            (fun x => G x - gradient g x) →
          IsW1p (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ)) u G ∧
          PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
              (fun x => euclideanNorm (G x)) ≤
            ENNReal.ofReal CM *
              (ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
                ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x)))) →
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
          ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
          ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
          ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
            H1 (ball 0 (ε * R) ∩ U) u G →
            HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
              (fun _ => 0) →
            VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
              (fun x => G x - gradient g x) →
            ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
              H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
              HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
                (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
              VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
                (fun x => Gbar x - G x) ∧
              ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U)
                  (fun x => u x - ubar x)) ≤
                ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
                  (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                    ENNReal.ofReal (ε * R) *
                      ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                        ENNReal.ofReal (euclideanNorm (gradient g x))) := by
  have hd0 : 0 < d := by omega
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨β, hβ, h1⟩ := h218 d Λ (1 / 20) (3 / 10) δ hd hΛ (by norm_num) (by norm_num)
    (by norm_num) hδ
  refine ⟨min β 1 / 4, by positivity, fun {s γ} hs hsd hγ {L H r CM TM} hL hH hr hCM hTM => ?_⟩
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨Tg, hTg, hgeo⟩ := exists_graphCylinder_sandwich_uniform d hγ hL hH hr
  obtain ⟨C₁, hC₁, h1s⟩ := h1 ((s + d) / 2) (by linarith) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (1 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by rw [hCX]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = 4 ^ d * (Real.sqrt (2 * C₁) * (2 * 16 ^ d * CM)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨CX + K + 1, min TM Tg, by linarith, lt_min hTM hTg, fun U hUo h0 hC1 hMe P hP => ?_⟩
  have hgeo := hgeo U hUo h0 hC1
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1s P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 1, ?_, fun a => le_max_right _ _, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2).mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro ε hε hε1 R hR hT g hg u G hH1 hdivu hvan
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hXR : X₁ a ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  set t : ℝ := ε * R with ht
  have ht0 : 0 < t := mul_pos hε hR0
  -- the Meyers estimate and the sandwich domain at the scale `t`
  obtain ⟨hW1p, hMb⟩ := hMe a ε t hε ht0 (hT.trans (min_le_left _ _)) g hg u G hH1 hdivu hvan
  obtain ⟨V, hVc, hVo, hVb, hSW, hWB, hvol⟩ := hgeo t ht0 (hT.trans (min_le_right _ _))
  set c : ℝ := 2 * t with hc
  have hc0 : 0 < c := by positivity
  set W : Set (Vec d) := c • V with hWdef
  set S : Set (Vec d) := ball 0 (t / 2) ∩ U with hSdef
  set B : Set (Vec d) := ball 0 (7 / 8 * t) ∩ U with hBdef
  have hWo : IsOpen W := hVo.smul₀ hc0.ne'
  have hWBt : W ⊆ ball 0 t ∩ U := fun x hx => by
    obtain ⟨h1, h2⟩ := hWB hx
    exact ⟨mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 h1).trans (by linarith)), h2⟩
  have hWb : Bornology.IsBounded W :=
    (isBounded_ball (0 : Vec d) t).subset fun x hx => (hWBt hx).1
  have hWU : W ⊆ U := fun x hx => (hWB hx).2
  -- volumes
  have hS0 : volume S ≠ 0 := fun h => volume_ball_ne_zero' (0 : Vec d)
    (by positivity : 0 < t / 16) (le_antisymm (hvol.trans h.le) zero_le)
  have hW0 : volume W ≠ 0 := fun h => hS0 (measure_mono_null hSW h)
  have hWt : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have hBt : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  have hball16 : volume (ball (0 : Vec d) t) =
      ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := by
    have h := volume_ball_mul (0 : Vec d) (by norm_num : (0 : ℝ) < 16) (by positivity : 0 < t / 16)
    rwa [show 16 * (t / 16) = t by ring] at h
  have hvolB : volume B ≤ ENNReal.ofReal (16 ^ d) * volume W :=
    calc volume B ≤ volume (ball (0 : Vec d) t) :=
          measure_mono (inter_subset_left.trans fun x hx =>
            mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans (by linarith)))
      _ = ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := hball16
      _ ≤ ENNReal.ofReal (16 ^ d) * volume W := mul_le_mul_right (hvol.trans (measure_mono hSW)) _
  have hvolW : volume W ≤ ENNReal.ofReal (16 ^ d) * volume S :=
    calc volume W ≤ volume (ball (0 : Vec d) t) := measure_mono fun x hx => (hWBt hx).1
      _ = ENNReal.ofReal (16 ^ d) * volume (ball (0 : Vec d) (t / 16)) := hball16
      _ ≤ ENNReal.ofReal (16 ^ d) * volume S := by gcongr
  -- Theorem 2.18 on `V`
  have hVcube : V ⊆ triadicCube d 0 := hVb.trans ball_seven_sixteenths_subset_triadicCube
  have hb := fun ε' hε' hε'1 f F hWf uε u' gε g' h₁ h₂ h₃ h₄ =>
    (le_self_add.trans (le_self_add.trans le_self_add)).trans
      (ha V hVc hVcube ε' hε' hε'1 f F hWf uε u' gε g' h₁ h₂ h₃ h₄)
  have hWW : IsW1p W (ENNReal.ofReal (2 + δ)) u G :=
    ⟨hW1p.1.mono_measure (Measure.restrict_mono (fun x hx => hWB hx) le_rfl),
      hW1p.2.1.mono_measure (Measure.restrict_mono (fun x hx => hWB hx) le_rfl),
      hW1p.2.2.mono fun x hx => hWB hx⟩
  have hdivW : HasWeakDivergence W (fun x => (a (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) :=
    hdivu.mono' hWBt
  have hεc : ε ≤ c := by
    rw [hc, ht]; nlinarith
  obtain ⟨ub, gb, hH1b, hdivb, h0b, hest⟩ := harmonicApprox_dilated hΛ.le hδ a
    (homogenizedMatrix P) (homogenizedMatrix_transpose hP hΛ0)
    (euclideanSq_le_dot_homogenizedMatrix hP hΛ0)
    (fun ξ => (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2) hVo.measurableSet
    (ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono hVb)) hb hc0 hε hεc hWo hWb
    hWW hdivW
  obtain ⟨hc1, hc2, hc3⟩ := sandwich_restrict hWo hWb hSW hWU (homogenizedMatrix P) hH1b hdivb h0b
  have e2 : ε * R / 2 = t / 2 := rfl
  refine ⟨ub, gb, hc1, hc2, hc3, ?_⟩
  -- the estimate
  set ρ : ℝ := scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0) with hρ
  set Sg : ℝ≥0∞ := ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U,
    ENNReal.ofReal (euclideanNorm (gradient g x)) with hSg
  set Y : ℝ≥0∞ := ENNReal.ofReal ρ + ENNReal.ofReal t * Sg with hY
  set F : ℝ := R ^ (-(min β 1 / 4 * ((d : ℝ) - s))) with hF
  have hF0 : 0 ≤ F := Real.rpow_nonneg hR0.le _
  -- the gradient term
  have hMW : PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (G x)) ≤
      ENNReal.ofReal (16 ^ d) * PDE.eLpMeanNormOn B (ENNReal.ofReal (2 + δ))
        (fun x => euclideanNorm (G x)) :=
    eLpMeanNormOn_le_of_volume_le (fun x hx => hWB hx) hW0 hBt
      (one_le_pow₀ (by norm_num)) hvolB
      (by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal (by linarith)) _
  have hcM : ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (G x)) ≤ ENNReal.ofReal (2 * 16 ^ d * CM) * Y := by
    refine (mul_le_mul_right (hMW.trans (mul_le_mul_right hMb _)) _).trans (le_of_eq ?_)
    have et : ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * ρ) = ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_mul ht0.le, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    have e1 : ENNReal.ofReal c = ENNReal.ofReal 2 * ENNReal.ofReal t := by
      rw [hc, ENNReal.ofReal_mul (by norm_num)]
    have e2 : ENNReal.ofReal (2 * 16 ^ d * CM) =
        ENNReal.ofReal 2 * ENNReal.ofReal (16 ^ d) * ENNReal.ofReal CM := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    rw [e1, e2, hY, ← et]
    ring
  -- the rate
  have hεcR : ε / c ≤ R⁻¹ := by
    rw [hc, ht, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hbE := lemma331_rate hβ hs hsd hR1 hXR (div_nonneg hε.le hc0.le) hεcR
  rw [← hF] at hbE
  have hE0 : 0 ≤ (ε / c) ^ (β * ((d : ℝ) - (s + d) / 2)) +
      X₁ a * (ε / c) ^ ((s + d) / 2) :=
    add_nonneg (Real.rpow_nonneg (div_nonneg hε.le hc0.le) _)
      (mul_nonneg (hX₁0 a) (Real.rpow_nonneg (div_nonneg hε.le hc0.le) _))
  set K0 : ℝ := 2 * 16 ^ d * CM with hK0def
  have hK00 : 0 ≤ K0 := by positivity
  have hsq : ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) ^ 2 =
      ENNReal.ofReal C₁ * ENNReal.ofReal K0 ^ 2 * ENNReal.ofReal (2 * F ^ 2) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK00) hF0),
      ← ENNReal.ofReal_pow hK00, ← ENNReal.ofReal_mul hC₁.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC₁.le (sq_nonneg K0))]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hWsq : ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) ^ 2 := by
    refine hest.trans ?_
    calc ENNReal.ofReal C₁ * (ENNReal.ofReal c * PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (G x))) ^ 2 *
          ENNReal.ofReal ((ε / c) ^ (β * ((d : ℝ) - (s + d) / 2)) +
            X₁ a * (ε / c) ^ ((s + d) / 2))
        ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K0 * Y) ^ 2 * ENNReal.ofReal (2 * F ^ 2) := by
          gcongr
      _ = (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) ^ 2 := by
          rw [mul_pow, mul_pow, hsq]
          ring
  have hW' : ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) ≤
      ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hWsq
  -- from `W` to `B_{t/2} ∩ U`
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : IntegrableOn (fun x => (u x - ub x) ^ 2) W :=
    ((hWW.1.mono_exponent hp2).sub hH1b.1).integrable_sq
  have hratio := scalarRms_le_sqrt_volume_ratio_mul hSW hS0 hWt hint
  have hrat := sqrt_volume_ratio_le_four_pow hS0
    (ne_top_of_le_ne_top hWt (measure_mono hSW)) hvolW
  have hS : scalarRms volume S (fun x => u x - ub x) ≤
      4 ^ d * scalarRms volume W (fun x => u x - ub x) :=
    hratio.trans (mul_le_mul_of_nonneg_right hrat (Real.sqrt_nonneg _))
  calc ENNReal.ofReal (scalarRms volume S (fun x => u x - ub x))
      ≤ ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (scalarRms volume W (fun x => u x - ub x)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hS
    _ ≤ ENNReal.ofReal (4 ^ d) * (ENNReal.ofReal (Real.sqrt (2 * C₁) * K0 * F) * Y) :=
        mul_le_mul_right hW' _
    _ = ENNReal.ofReal (K * F) * Y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hK, hK0def]
        congr 2
        ring
    _ ≤ ENNReal.ofReal ((CX + K + 1) * F) * Y := by
        gcongr
        linarith

/-- **Lemma 3.31** (3.134)-(3.136), from Theorem 2.18 on the class `G_η`
(`Theorem218ClassStatement`) and the uniform boundary Meyers–Caccioppoli estimate
(`BoundaryMeyersStatement`): `lemma_3_31_of_class_uniform` with the chart numbers of `U` at `0`.

Departure from the printed proof (erratum E-3.31-bc): the hypothesis `u = g on B_{εR} ∩ ∂U` is added.
Departure from the printed proof (erratum E3-31-large): the conclusion is stated for `εR ≤ T(U)`. -/
theorem lemma_3_31_of_class (h218 : Theorem218ClassStatement) (hM : BoundaryMeyersStatement) :
    lemma_3_31_statement := by
  intro d Λ hd hΛ
  obtain ⟨δ, hδ, hMey⟩ := hM d Λ hd hΛ
  obtain ⟨α, hα, h⟩ := lemma_3_31_of_class_uniform h218 hd hΛ hδ
  refine ⟨α, hα, fun s γ U hs hsd hγ hγ1 hU h0 => ?_⟩
  obtain ⟨CM, TM, hCM, hTM, hMe⟩ := hMey γ U hγ hγ1 hU h0
  obtain ⟨L, H, r, -, hL, hH, hr, -, hC1, -⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨C, T, hC, hT, hall⟩ := h hs hsd hγ hL hH hr hCM hTM
  exact ⟨C, T, hC, hT, hall U hU.1 h0 hC1 hMe⟩

end QSH
