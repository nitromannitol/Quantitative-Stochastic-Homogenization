import QuantitativeStochasticHomogenization.Ch03.Sec05.StarShapedH01
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation
import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition619
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound

/-!
# The boundary Caccioppoli inequality with Dirichlet data `g` (Remark 3.27)

This is the standard fill behind (3.115)/(3.136) of Theorem 3.26: Remark 3.27 (AKM 7383-7392)
"test the weak formulation of `u` with `(u - g)φ²`, where `φ` is a cut-off function in `B_{2r}`".
For a solution `u ∈ H¹(B_R ∩ U)` of `-∇·(a∇u) = 0` with `u = g` on `B_R ∩ ∂U`
(`VanishesOnFrontierWithin`), and a radius `ρ ≤ R` at which `B_ρ ∩ U` is star-shaped with respect
to a ball (`exists_starShaped_ball_inter`, for `ρ ≤ ρ₀(U)`), every `r` with `2r < ρ` satisfies
`‖∇(u - g)‖_{L̲²(B_r ∩ U)} ≤ C (r⁻¹ ‖u - g‖_{L̲²(B_{2r} ∩ U)} + ‖a∇g‖_{L̲²(B_{2r} ∩ U)})`
(`boundaryCaccioppoli_data`), the volume ratio `|B_{2r} ∩ U| / |B_r ∩ U|` in `C` as in
`boundaryCaccioppoli`.

The test `(u - g)φ²` is in `H¹₀`: the cut-off `ζ(u - g)` is in `H¹₀(B_ρ ∩ U)` by
`StarShapedH01.H01_of_starShaped` (dilation about the centre of the ball), and Lemma C.8
(`boundaryCaccioppoli`) is applied to it on `B_ρ ∩ U`.

Radii above `ρ₀(U)`: the constant of Theorem 3.26 is `C(s, γ, U, d, Λ)`, chosen after `U`
(`theorem_3_26_statement` quantifies `U` before `C`), so radii `R ≥ ρ₀(U)` are absorbed into the
constant; no chart cover of `∂U` is used.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal Matrix

noncomputable section

namespace QSH

namespace BoundaryCaccioppoliData

variable {d : ℕ}

/-- A weak gradient in an open set `V` of a function vanishing, with its gradient, off a compact
`K ⊆ V` is a weak gradient in `ℝ^d`. -/
theorem hasWeakGradient_univ_of_compact {V K : Set (Vec d)} (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) {f : Vec d → ℝ} {g : Vec d → Vec d} (hf : LocallyIntegrable f volume)
    (hg : ∀ i, LocallyIntegrable (fun x => g x i) volume) (hw : HasWeakGradient V f g)
    (h0 : ∀ x ∉ K, f x = 0 ∧ g x = 0) : HasWeakGradient Set.univ f g := by
  obtain ⟨χ, hχ, hχc, hχV, -, hχ1⟩ := exists_cutoff_of_isCompact hV hK hKV
  intro i
  refine ⟨hf.locallyIntegrableOn _, (hg i).locallyIntegrableOn _, fun ψ hψ => ?_⟩
  have htest : IsSpatialTest V (fun x => χ x * ψ x) :=
    ⟨hχ.mul hψ.1, hχc.mul_right, (tsupport_mul_subset_left).trans hχV⟩
  have key := (hw i).2.2 _ htest
  beta_reduce at key ⊢
  have e1 : ∀ x, f x * coordinateDerivative i (fun y => χ y * ψ y) x =
      f x * coordinateDerivative i ψ x := fun x => by
    by_cases hx : x ∈ K
    · have hev : (fun y => χ y * ψ y) =ᶠ[𝓝 x] ψ :=
        (hχ1 x hx).mono fun y hy => by simp only [hy, one_mul]
      unfold coordinateDerivative
      rw [hev.fderiv_eq]
    · rw [(h0 x hx).1, zero_mul, zero_mul]
  have e2 : ∀ x, g x i * (χ x * ψ x) = g x i * ψ x := fun x => by
    by_cases hx : x ∈ K
    · have := (hχ1 x hx).self_of_nhds
      simp only at this
      rw [this, one_mul]
    · rw [(h0 x hx).2, Pi.zero_apply, zero_mul, zero_mul]
  simp only [e1, e2] at key
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [(h0 x fun h => hx (hKV h)).1, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [(h0 x fun h => hx (hKV h)).2, Pi.zero_apply, zero_mul])] at key
  simpa only [Measure.restrict_univ] using key

/-- `W^{-1,2}` norms only see `f` and `F` on the set. -/
theorem negativeSobolevOneNorm_congr {U : Set (Vec d)} (hU : MeasurableSet U) {s : ℝ}
    {f f' : Vec d → ℝ} {F F' : Vec d → Vec d} (hf : ∀ x ∈ U, f x = f' x)
    (hF : ∀ x ∈ U, F x = F' x) :
    negativeSobolevOneNorm s U f F = negativeSobolevOneNorm s U f' F' := by
  unfold negativeSobolevOneNorm distributionPairing
  refine iSup_congr fun ψ => ?_
  congr 2
  exact setAverage_congr_fun hU (Eventually.of_forall fun x hx => by rw [hf x hx, hF x hx])

/-- A bounded measurable factor keeps `L²(S)`. -/
theorem memLp_mul_of_bound {S : Set (Vec d)} (hS : MeasurableSet S) {f c : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hc : AEStronglyMeasurable c (volume.restrict S))
    {M : ℝ} (hM : ∀ x ∈ S, |c x| ≤ M) : MemLp (fun x => c x * f x) 2 (volume.restrict S) :=
  hf.of_le_mul (hc.mul hf.aestronglyMeasurable) ((ae_restrict_iff' hS).2
    (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)))

/-- A bounded measurable function is in `L²(S)` for `|S| < ∞`. -/
theorem memLp_of_bound {S : Set (Vec d)} (hS : MeasurableSet S) (hSt : volume S ≠ ⊤)
    {c : Vec d → ℝ} (hc : AEStronglyMeasurable c (volume.restrict S)) {M : ℝ}
    (hM : ∀ x ∈ S, |c x| ≤ M) : MemLp c 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSt
  have h := memLp_mul_of_bound hS (memLp_const (1 : ℝ)) hc hM
  simpa only [mul_one] using h

theorem mem_closedBall_of_mem_ball {R : ℝ} {x : Vec d} (hx : x ∈ ball (0 : Vec d) R) :
    x ∈ Metric.closedBall (0 : Vec d) R := by
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans hx'.le
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (coordinate_abs_le_euclideanNorm x i).trans hx'.le

/-- A continuous function is bounded on `B_R`. -/
theorem exists_bound_ball {c : Vec d → ℝ} (hc : Continuous c) (R : ℝ) :
    ∃ M, ∀ x ∈ ball (0 : Vec d) R, |c x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨M, fun x hx => by
    have := hM x (mem_closedBall_of_mem_ball hx)
    rwa [Real.norm_eq_abs] at this⟩

/-- A bounded vector field stays bounded under a coefficient field: if every `|v(x)_j| ≤ M_j`,
then `|(a(x) v(x))_i| ≤ M` for some `M`. -/
theorem exists_bound_mulVec {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {v : Vec d → Vec d}
    (hv : ∀ j, ∃ M, ∀ x, |v x j| ≤ M) (i : Fin d) :
    ∃ M, ∀ x, |(a x).mulVec (v x) i| ≤ M := by
  choose M hM using hv
  refine ⟨∑ j, Λ * M j, fun x => ?_⟩
  calc |(a x).mulVec (v x) i| = |∑ j, a x i j * v x j| := rfl
    _ ≤ ∑ j, |a x i j * v x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Λ * M j := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (a.abs_apply_le x i j) (hM j x) (abs_nonneg _) (by linarith)

/-- **The test function `ζ(u − g)` of Remark 3.27 is in `H¹₀(B_ρ ∩ U)`** (proof of
`boundaryCaccioppoli_data`): for a smooth cut-off `ζ` supported in `B_ρ`, `ρ ≤ R`, `u − g`
vanishing on `∂U` within `B_R`, and `B_ρ ∩ U` star-shaped with respect to `B_{ρ'}(p)`. -/
theorem h01_cutoff_sub {U : Set (Vec d)} (hUo : IsOpen U) {R ρ : ℝ} (hρR : ρ ≤ R)
    {p : Vec d} {ρ' : ℝ} (hρ' : 0 < ρ') (hpV : ball p ρ' ⊆ ball 0 ρ ∩ U)
    (hstar : ∀ y ∈ ball 0 ρ ∩ U, ∀ w ∈ ball p ρ', segment ℝ w y ⊆ ball 0 ρ ∩ U)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hbc : VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
      (fun x => G x - gradient g x))
    {z : Vec d → ℝ} (hzs : ContDiff ℝ (⊤ : ℕ∞) z) (hzc : HasCompactSupport z)
    (hzsupp : tsupport z ⊆ ball (0 : Vec d) ρ) :
    H01 (ball 0 ρ ∩ U) (fun x => z x * (u x - g x))
      (fun x => z x • (G x - gradient g x) + (u x - g x) • gradient z x) := by
  set S := ball (0 : Vec d) R ∩ U with hSdef
  set V := ball (0 : Vec d) ρ ∩ U with hVdef
  have hSm : MeasurableSet S := ((isOpen_ball_vitali 0 R).inter hUo).measurableSet
  have hVo : IsOpen V := (isOpen_ball_vitali 0 ρ).inter hUo
  have hVm : MeasurableSet V := hVo.measurableSet
  have hρRsub : ball (0 : Vec d) ρ ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm (x - 0) < ρ := hx
    show euclideanNorm (x - 0) < R
    linarith
  have hVb : Bornology.IsBounded V :=
    (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := ρ)).subset
      fun x hx => mem_closedBall_of_mem_ball hx.1
  have hSt : volume S ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (volume_ball_ne_top' 0 R).lt_top).ne
  have hzout : ∀ x ∉ tsupport z, z x = 0 ∧ gradient z x = 0 := fun x hx => by
    refine ⟨image_eq_zero_of_notMem_tsupport hx, ?_⟩
    have hev : z =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    funext i
    unfold gradient coordinateDerivative
    rw [hev.fderiv_eq]
    simp
  have hdg : ∀ i, Continuous fun x => gradient g x i := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨Mg, hMg⟩ := exists_bound_ball hg.continuous R
  have hdgb : ∀ i, ∃ M, ∀ x ∈ ball (0 : Vec d) R, |gradient g x i| ≤ M := fun i =>
    exists_bound_ball (hdg i) R
  -- `e = u - g` and `E = G - ∇g` on `S`
  have hgS : MemLp g 2 (volume.restrict S) :=
    memLp_of_bound hSm hSt hg.continuous.aestronglyMeasurable fun x hx => hMg x hx.1
  have hdgS : ∀ i, MemLp (fun x => gradient g x i) 2 (volume.restrict S) := fun i => by
    obtain ⟨M, hM⟩ := hdgb i
    exact memLp_of_bound hSm hSt (hdg i).aestronglyMeasurable fun x hx => hM x hx.1
  have heS : MemLp (fun x => u x - g x) 2 (volume.restrict S) := hu.1.sub hgS
  have hES : ∀ i, MemLp (fun x => (G x - gradient g x) i) 2 (volume.restrict S) := fun i =>
    (hu.2.1.eval i).sub (hdgS i)
  -- the zero extension of `u - g` times `z`, in `ℝ^d`
  set W : Vec d → ℝ := fun x => z x * U.indicator (fun x => u x - g x) x with hWdef
  set DW : Vec d → Vec d := fun x => z x • U.indicator (fun x => G x - gradient g x) x +
    U.indicator (fun x => u x - g x) x • gradient z x with hDWdef
  have hind : MemLp (U.indicator fun x => u x - g x) 2 (volume.restrict (ball 0 R)) := by
    rw [memLp_indicator_iff_restrict hUo.measurableSet, Measure.restrict_restrict hUo.measurableSet,
      inter_comm]
    exact heS
  have hindE : ∀ i, MemLp (fun x => (U.indicator (fun x => G x - gradient g x) x) i) 2
      (volume.restrict (ball 0 R)) := fun i => by
    have : (fun x => (U.indicator (fun x => G x - gradient g x) x) i) =
        U.indicator (fun x => (G x - gradient g x) i) := by
      funext x
      by_cases hx : x ∈ U
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    rw [this, memLp_indicator_iff_restrict hUo.measurableSet,
      Measure.restrict_restrict hUo.measurableSet, inter_comm]
    exact hES i
  have hRsupp : tsupport z ⊆ ball (0 : Vec d) R := hzsupp.trans hρRsub
  have hH0R := h01_cutoff_mul_of_isOpen (isOpen_ball_vitali 0 R) hind hindE hbc hzs hzc hRsupp
  have hW0R : ∀ x ∉ ball (0 : Vec d) R, W x = 0 ∧ DW x = 0 := fun x hx => by
    have h := hzout x fun h => hx (hRsupp h)
    simp only [hWdef, hDWdef, h.1, h.2, zero_mul, zero_smul, smul_zero, add_zero, and_self]
  have hext : ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict (ball 0 R)) →
      (∀ x ∉ ball (0 : Vec d) R, h x = 0) → MemLp h 2 volume := fun h hh h0 => by
    have h1 := (memLp_indicator_iff_restrict
      (isOpen_ball_vitali (0 : Vec d) R).measurableSet).2 hh
    have heq : (ball (0 : Vec d) R).indicator h = h := by
      funext x
      by_cases hx : x ∈ ball (0 : Vec d) R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h0 x hx]
    rwa [heq] at h1
  have hWL : MemLp W 2 volume := hext W hH0R.1 fun x hx => (hW0R x hx).1
  have hDWL : ∀ i, MemLp (fun x => DW x i) 2 volume := fun i =>
    hext _ (hH0R.2.1.eval i) fun x hx => by rw [(hW0R x hx).2, Pi.zero_apply]
  have hWuniv : HasWeakGradient Set.univ W DW :=
    hasWeakGradient_univ_of_compact (isOpen_ball_vitali 0 R) hzc hRsupp
      (hWL.locallyIntegrable one_le_two) (fun i => (hDWL i).locallyIntegrable one_le_two)
      hH0R.2.2.1 fun x hx => by
        have h := hzout x hx
        simp only [hWdef, hDWdef, h.1, h.2, zero_mul, zero_smul, smul_zero, add_zero, and_self]
  have h0V : ∀ x ∉ V, W x = 0 ∧ DW x = 0 := fun x hx => by
    by_cases hxU : x ∈ U
    · have hxs : x ∉ tsupport z := fun h => hx ⟨hzsupp h, hxU⟩
      have h := hzout x hxs
      simp only [hWdef, hDWdef, h.1, h.2, zero_mul, zero_smul, smul_zero, add_zero, and_self]
    · simp only [hWdef, hDWdef, indicator_of_notMem hxU, mul_zero, smul_zero, zero_smul,
        add_zero, and_self]
  have hH0V := StarShapedH01.H01_of_starShaped hVo hVb hρ' hpV hstar hWL hDWL hWuniv h0V
  -- the test `z (u - g)` in `H¹₀(B_ρ ∩ U)`
  set w : Vec d → ℝ := fun x => z x * (u x - g x) with hwdef
  set Dw : Vec d → Vec d := fun x => z x • (G x - gradient g x) + (u x - g x) • gradient z x
    with hDwdef
  have hH0w : H01 V w Dw := by
    refine hH0V.congr_ae hVo ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun x hx => ?_))
      ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun x hx => ?_))
    · simp only [hWdef, hwdef, indicator_of_mem hx.2]
    · simp only [hDWdef, hDwdef, indicator_of_mem hx.2]
  exact hH0w

end BoundaryCaccioppoliData

open BoundaryCaccioppoliData

variable {d : ℕ}

/-- **The boundary Caccioppoli inequality with Dirichlet data `g`** (Remark 3.27, the standard
fill behind (3.115)/(3.136)): the test `(u - g)φ²` of the print, through Lemma C.8 on
`B_ρ ∩ U`, star-shaped with respect to `B_{ρ'}(p)`. -/
theorem boundaryCaccioppoli_data (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (a : CoefficientField d Λ) {R ρ : ℝ} (hρR : ρ ≤ R)
    {p : Vec d} {ρ' : ℝ} (hρ' : 0 < ρ') (hpV : ball p ρ' ⊆ ball 0 ρ ∩ U)
    (hstar : ∀ y ∈ ball 0 ρ ∩ U, ∀ w ∈ ball p ρ', segment ℝ w y ⊆ ball 0 ρ ∩ U)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G)
    (hdiv : HasWeakDivergence (ball 0 R ∩ U) (fun x => (a x).mulVec (G x)) (fun _ => 0))
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hbc : VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
      (fun x => G x - gradient g x))
    {r : ℝ} (hr : 0 < r) (h2r : 2 * r < ρ) (hW0 : volume (ball 0 r ∩ U) ≠ 0) :
    ENNReal.ofReal (vectorRms volume (ball 0 r ∩ U) (fun x => G x - gradient g x)) ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball 0 (2 * r) ∩ U) / volume.real (ball 0 r ∩ U) *
        (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
          16384 * Λ)))) *
        (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball 0 (2 * r) ∩ U) (fun x => u x - g x)) +
          PDE.eLpMeanNormOn (ball 0 (2 * r) ∩ U) 2
            (fun x => euclideanNorm ((a x).mulVec (gradient g x)))) := by
  have h2r0 : 0 < 2 * r := by positivity
  have hρ : 0 < ρ := h2r0.trans h2r
  set S := ball (0 : Vec d) R ∩ U with hSdef
  set V := ball (0 : Vec d) ρ ∩ U with hVdef
  have hSm : MeasurableSet S := ((isOpen_ball_vitali 0 R).inter hUo).measurableSet
  have hVo : IsOpen V := (isOpen_ball_vitali 0 ρ).inter hUo
  have hVm : MeasurableSet V := hVo.measurableSet
  have hρRsub : ball (0 : Vec d) ρ ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm (x - 0) < ρ := hx
    show euclideanNorm (x - 0) < R
    linarith
  have hVS : V ⊆ S := inter_subset_inter_left U hρRsub
  have hSt : volume S ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (volume_ball_ne_top' 0 R).lt_top).ne
  have hVt : volume V ≠ ⊤ := ((measure_mono hVS).trans_lt hSt.lt_top).ne
  -- the cut-off: `ζ = 1` on `B_{2r}`, supported in `B_ρ`
  let ζc := PDE.quantitativeBallCutoff (0 : Vec d) h2r0.le h2r
  set z : Vec d → ℝ := ζc.toFun with hzdef
  have hzs : ContDiff ℝ (⊤ : ℕ∞) z := ζc.smooth
  have hzc : HasCompactSupport z := ζc.hasCompactSupport
  have hzsupp : tsupport z ⊆ ball (0 : Vec d) ρ := by
    rw [ball_eq_euclideanBall 0 hρ]
    exact ζc.tsupport_subset
  have hz01 : ∀ x, |z x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (ζc.nonneg x)]
    exact ζc.le_one x
  have hz1 : ∀ x ∈ ball (0 : Vec d) (2 * r), ∀ᶠ y in 𝓝 x, z y = 1 := fun x hx =>
    Filter.eventually_of_mem ((isOpen_ball_vitali 0 _).mem_nhds hx) fun y hy => by
      apply ζc.eq_one_on_inner
      rw [← ball_eq_euclideanBall 0 h2r0]
      exact hy
  have hzg1 : ∀ x ∈ ball (0 : Vec d) (2 * r), gradient z x = 0 := fun x hx => by
    have hev : z =ᶠ[𝓝 x] fun _ => 1 := hz1 x hx
    funext i
    unfold gradient coordinateDerivative
    rw [hev.fderiv_eq]
    simp
  -- bounds for `∇z`, `g` and `∇g`
  have hdz : ∀ i, Continuous fun x => gradient z x i := fun i =>
    (contDiff_top_coordinateDerivative hzs i).continuous
  have hdzb : ∀ i, ∃ M, ∀ x, |gradient z x i| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hdz i).bounded_above_of_compact_support
      (HasCompactSupport.coordinateDerivative hzc i)
    exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
  have hdg : ∀ i, Continuous fun x => gradient g x i := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨Mg, hMg⟩ := exists_bound_ball hg.continuous R
  have hdgb : ∀ i, ∃ M, ∀ x ∈ ball (0 : Vec d) R, |gradient g x i| ≤ M := fun i =>
    exists_bound_ball (hdg i) R
  -- `e = u - g` and `E = G - ∇g` on `S`
  have hgS : MemLp g 2 (volume.restrict S) :=
    memLp_of_bound hSm hSt hg.continuous.aestronglyMeasurable fun x hx => hMg x hx.1
  have hdgS : ∀ i, MemLp (fun x => gradient g x i) 2 (volume.restrict S) := fun i => by
    obtain ⟨M, hM⟩ := hdgb i
    exact memLp_of_bound hSm hSt (hdg i).aestronglyMeasurable fun x hx => hM x hx.1
  have heS : MemLp (fun x => u x - g x) 2 (volume.restrict S) := hu.1.sub hgS
  -- the test `z (u - g)` in `H¹₀(B_ρ ∩ U)`
  set w : Vec d → ℝ := fun x => z x * (u x - g x) with hwdef
  set Dw : Vec d → Vec d := fun x => z x • (G x - gradient g x) + (u x - g x) • gradient z x
    with hDwdef
  have hH0w : H01 V w Dw := h01_cutoff_sub hUo hρR hρ' hpV hstar hu hg hbc hzs hzc hzsupp
  -- its equation in `B_ρ ∩ U`
  set F : Vec d → Vec d := fun x => z x • (a x).mulVec (gradient g x) -
    (u x - g x) • (a x).mulVec (gradient z x) with hFdef
  set f : Vec d → ℝ := fun x => -dot ((a x).mulVec (G x)) (gradient z x) with hfdef
  have hdivV : HasWeakDivergence V (fun x => (a x).mulVec (Dw x) + F x) (fun x => -f x) := by
    have hs := (TwoScale.hasWeakDivergence_mono hVS hdiv).smooth_smul hzs hzc
    have e1 : (fun x => (a x).mulVec (Dw x) + F x) = fun x => z x • (a x).mulVec (G x) := by
      funext x
      simp only [hDwdef, hFdef, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        smul_sub]
      abel
    have e2 : (fun x => -f x) = fun x => z x * 0 + dot ((a x).mulVec (G x)) (gradient z x) := by
      funext x
      simp only [hfdef, neg_neg, mul_zero, zero_add]
    rw [e1, e2]
    exact hs
  have hGV : MemLp G 2 (volume.restrict V) := hu.2.1.mono_measure (Measure.restrict_mono hVS le_rfl)
  have hdzV : MemLp (gradient z) 2 (volume.restrict V) := MemLp.of_eval fun i => by
    obtain ⟨M, hM⟩ := hdzb i
    exact memLp_of_bound hVm hVt (hdz i).aestronglyMeasurable fun x _ => hM x
  have hdgV : MemLp (gradient g) 2 (volume.restrict V) := MemLp.of_eval fun i =>
    (hdgS i).mono_measure (Measure.restrict_mono hVS le_rfl)
  have heV : MemLp (fun x => u x - g x) 2 (volume.restrict V) :=
    heS.mono_measure (Measure.restrict_mono hVS le_rfl)
  have hfV : MemLp f 2 (volume.restrict V) := by
    have h : ∀ j, MemLp (fun x => gradient z x j * (a x).mulVec (G x) j) 2 (volume.restrict V) :=
      fun j => by
        obtain ⟨M, hM⟩ := hdzb j
        exact memLp_mul_of_bound hVm (memLp_coefficient_mulVec_apply a hGV j)
          (hdz j).aestronglyMeasurable fun x _ => hM x
    have hsum := memLp_finsetSum' Finset.univ fun j _ => h j
    have heq : f = -∑ j, fun x => gradient z x j * (a x).mulVec (G x) j := by
      funext x
      simp only [hfdef, dot, Pi.neg_apply, Finset.sum_apply, mul_comm]
    rw [heq]
    exact hsum.neg
  have hFV : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict V) := fun i => by
    have h1 : MemLp (fun x => z x * (a x).mulVec (gradient g x) i) 2 (volume.restrict V) :=
      memLp_mul_of_bound hVm (memLp_coefficient_mulVec_apply a hdgV i)
        hzs.continuous.aestronglyMeasurable fun x _ => hz01 x
    obtain ⟨M, hM⟩ := exists_bound_mulVec hΛ a hdzb i
    have h2 : MemLp (fun x => (a x).mulVec (gradient z x) i * (u x - g x)) 2
        (volume.restrict V) :=
      memLp_mul_of_bound hVm heV (memLp_coefficient_mulVec_apply a hdzV i).aestronglyMeasurable
        fun x _ => hM x
    have heq : (fun x => F x i) = fun x => z x * (a x).mulVec (gradient g x) i -
        (a x).mulVec (gradient z x) i * (u x - g x) := by
      funext x
      simp only [hFdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact h1.sub h2
  -- Lemma C.8 on `B_ρ ∩ U`, at the centre `0` and radius `2r`
  have hsetV : ∀ t, t ≤ ρ → ball (0 : Vec d) t ∩ V = ball 0 t ∩ U := fun t ht => by
    have hsub : ball (0 : Vec d) t ⊆ ball 0 ρ := fun x hx => by
      have h : euclideanNorm (x - 0) < t := hx
      show euclideanNorm (x - 0) < ρ
      linarith
    rw [hVdef, ← inter_assoc, inter_eq_left.2 hsub]
  have hr2 : 2 * r / 2 = r := by ring
  have hrρ : r ≤ ρ := by linarith
  have hW0' : volume (ball (0 : Vec d) (2 * r / 2) ∩ V) ≠ 0 := by
    rw [hr2, hsetV r hrρ]
    exact hW0
  have hC := boundaryCaccioppoli hd hΛ hVo a hH0w hfV hFV hdivV 0 h2r0 hW0'
  rw [hr2, hsetV r hrρ, hsetV (2 * r) h2r.le] at hC
  -- on `B_{2r}`: `z = 1`, `∇z = 0`
  have hBm : ∀ t, MeasurableSet (ball (0 : Vec d) t ∩ U) := fun t =>
    ((isOpen_ball_vitali 0 t).inter hUo).measurableSet
  have hr2r : ∀ x ∈ ball (0 : Vec d) r, x ∈ ball (0 : Vec d) (2 * r) := fun x hx => by
    have h : euclideanNorm (x - 0) < r := hx
    show euclideanNorm (x - 0) < 2 * r
    linarith
  have hzx : ∀ x ∈ ball (0 : Vec d) (2 * r), z x = 1 := fun x hx => (hz1 x hx).self_of_nhds
  have hL : vectorRms volume (ball 0 r ∩ U) Dw =
      vectorRms volume (ball 0 r ∩ U) (fun x => G x - gradient g x) := by
    unfold vectorRms
    congr 1
    refine setAverage_congr_fun (hBm r) (Eventually.of_forall fun x hx => ?_)
    simp only [hDwdef, hzx x (hr2r x hx.1), hzg1 x (hr2r x hx.1), one_smul, smul_zero, add_zero]
  have hM : scalarRms volume (ball 0 (2 * r) ∩ U) w =
      scalarRms volume (ball 0 (2 * r) ∩ U) (fun x => u x - g x) := by
    unfold scalarRms
    congr 1
    refine setAverage_congr_fun (hBm (2 * r)) (Eventually.of_forall fun x hx => ?_)
    simp only [hwdef, hzx x hx.1, one_mul]
  have hN : negativeSobolevOneNorm 2 (ball 0 (2 * r) ∩ U) f F =
      negativeSobolevOneNorm 2 (ball 0 (2 * r) ∩ U) (fun _ => 0)
        (fun x => (a x).mulVec (gradient g x)) :=
    negativeSobolevOneNorm_congr (hBm (2 * r))
      (fun x hx => by simp only [hfdef, hzg1 x hx.1, dot, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, neg_zero])
      (fun x hx => by simp only [hFdef, hzx x hx.1, hzg1 x hx.1, one_smul, Matrix.mulVec_zero,
        smul_zero, sub_zero])
  have hB0 : volume (ball (0 : Vec d) (2 * r) ∩ U) ≠ 0 := fun h0 => hW0 (measure_mono_null
    (inter_subset_inter_left U fun x hx => hr2r x hx) h0)
  have hBt : volume (ball (0 : Vec d) (2 * r) ∩ U) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (volume_ball_ne_top' 0 (2 * r)).lt_top).ne
  have hag : ∀ i, MemLp (fun x => (a x).mulVec (gradient g x) i) (ENNReal.ofReal 2)
      (volume.restrict (ball 0 (2 * r) ∩ U)) := fun i => by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    refine memLp_coefficient_mulVec_apply a (MemLp.of_eval fun j => ?_) i
    exact (hdgS j).mono_measure (Measure.restrict_mono
      (inter_subset_inter_left U fun x hx => hρRsub (by
        have h : euclideanNorm (x - 0) < 2 * r := hx
        show euclideanNorm (x - 0) < ρ
        linarith)) le_rfl)
  have hNle := negativeSobolevOneNorm_zero_le hB0 one_lt_two hag
  rw [show ENNReal.ofReal 2 = 2 by simp] at hNle
  rw [hL, hM, hN] at hC
  have hinv : (2 * r)⁻¹ ≤ r⁻¹ := inv_anti₀ hr (by linarith)
  refine hC.trans (mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal ?_) hNle))
  exact mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)

end QSH
