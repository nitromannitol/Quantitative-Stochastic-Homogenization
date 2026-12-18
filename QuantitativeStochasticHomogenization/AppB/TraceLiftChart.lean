import QuantitativeStochasticHomogenization.AppB.TraceLiftModel
import QuantitativeStochasticHomogenization.AppB.TraceLiftBoundaryData
import QuantitativeStochasticHomogenization.AppB.LipschitzShear
import QuantitativeStochasticHomogenization.AppB.FractionalChangeOfVariables
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppB.TraceUpperDensity
import PDEFoundation.Sobolev.Trace.Extension.FlatGagliardo

/-!
# Transport of the first-order trace lift through a Lipschitz chart

The flat convolution lift has a first-order weak gradient. The shear and
orthogonal transformation transport that gradient with their weak chain
rules. Localizing with an ambient smooth cutoff produces a Sobolev function
on the original domain, since the chart agrees with the domain throughout
the cutoff's support.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix Topology
noncomputable section
namespace QSH
open PDE.TraceLane

variable {d n : ℕ}

/-- First-order integrability under an invertible matrix, for arbitrary
Lebesgue exponent. The original square-integrable interface is retained. -/
private theorem memLp_comp_matrixImage_trace {p : ℝ≥0∞} {M : Mat d}
    (hdet : M.det ≠ 0) {S : Set (Vec d)} {u : Vec d → ℝ}
    (hu : MemLp u p (volume.restrict (Matrix.toLin' M '' S))) :
    MemLp (fun x => u (M *ᵥ x)) p (volume.restrict S) := by
  let e := matrixMeasurableEquiv M hdet
  have hmap : MemLp u p (Measure.map e (volume.restrict S)) := by
    rw [map_restrict_matrixMeasurableEquiv hdet, ← TwoScale.linearImage_eq_image hdet]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact e.measurableEmbedding.memLp_map_measure_iff.1 hmap

theorem IsW1p.comp_linearImage_all {p : ℝ≥0∞} {M : Mat d}
    (hdet : M.det ≠ 0) {S : Set (Vec d)} (hS : IsOpen S)
    {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : IsW1p (Matrix.toLin' M '' S) p u g) :
    IsW1p S p (fun x => u (M *ᵥ x)) (fun x => Mᵀ *ᵥ g (M *ᵥ x)) := by
  refine ⟨memLp_comp_matrixImage_trace hdet hu.1, memLp_pi_iff.2 fun i => ?_,
    TwoScale.HasWeakGradient.comp_linearImage hdet hS hu.2.2⟩
  have hi : MemLp (fun x => ∑ j, Mᵀ i j * g (M *ᵥ x) j) p (volume.restrict S) :=
    memLp_finsetSum _ fun j _ => (memLp_comp_matrixImage_trace hdet (hu.2.1.eval j)).const_mul _
  simpa [Matrix.mulVec, dotProduct] using hi

/-- The chart lifts the half-space function by inverse shear and rotation. -/
def traceChartLift (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) (w : Vec n → ℝ) (x : Vec (n+1)) : ℝ :=
  traceFlatModel i w (chartFlatten Q i γ x)

def traceChartLiftGrad (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) (w : Vec n → ℝ) (x : Vec (n+1)) : Vec (n+1) :=
  Qᵀ *ᵥ ((shearMatrix i (fun y => -γ y) (Q *ᵥ x))ᵀ *ᵥ
    gradient (traceFlatModel i w) (chartFlatten Q i γ x))

/-- The open epigraph is the preimage of the flat upper half-space. -/
theorem chartFlatten_preimage_traceFlatHalf (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) :
    chartFlatten Q i γ ⁻¹' traceFlatHalf i = chartRegion Q i γ := by
  ext x
  simp only [mem_preimage, traceFlatHalf, mem_ofPred_eq, chartRegion, chartFlatten, chartShear,
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

/-- The coordinate chart has the exact normal-zero map, expressed in the
horizontal coordinates used by the flat model. -/
theorem traceFlatModel_chartFlatten_levelGraph {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (v : Vec n) :
    traceSplit i (chartFlatten Q i γ (levelGraph Q i γ 0 v)) = (v,0) := by
  rw [chartFlatten, mulVec_levelGraph hQ, chartLevel_zero hQ hγ,
    traceSplit_apply, chartShear, coordsExcept_insertNth]
  apply Prod.ext
  · funext j
    simp [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  · simp [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_same]

/-- Pull back an arbitrary Sobolev function on the half-space through a
Lipschitz graph chart, with the weak-gradient chain rule. -/
theorem IsW1p.comp_chartFlatten_all {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {p : ℝ≥0∞}
    {f : Vec (n+1) → ℝ} {g : Vec (n+1) → Vec (n+1)}
    (hflat : IsW1p (traceFlatHalf i) p f g) :
    IsW1p (chartRegion Q i γ) p (f ∘ chartFlatten Q i γ)
      (fun x => Qᵀ *ᵥ ((shearMatrix i (fun y => -γ y) (Q *ᵥ x))ᵀ *ᵥ
        g (chartFlatten Q i γ x))) := by
  have hγneg : LipschitzWith L (fun y => -γ y) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_neg_neg] using hγ.dist_le_mul x y
  have hshear := hflat.comp_chartShear hγneg (isOpen_traceFlatHalf i)
  have hR : Matrix.toLin' Q '' chartRegion Q i γ = chartShear i (fun y => -γ y) ⁻¹' traceFlatHalf i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ chartFlatten Q i γ ⁻¹' traceFlatHalf i := by rwa [chartFlatten_preimage_traceFlatHalf]
      exact hx'
    · intro hy
      refine ⟨Qᵀ *ᵥ y, ?_, ?_⟩
      · rw [← chartFlatten_preimage_traceFlatHalf]
        change chartShear i (fun y => -γ y) (Q *ᵥ (Qᵀ *ᵥ y)) ∈ traceFlatHalf i
        rw [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
        exact hy
      · exact mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ y
  rw [← hR] at hshear
  exact hshear.comp_linearImage_all (det_ne_zero_of_mem_orthogonalGroup hQ)
    (isOpen_chartRegion hγ.continuous)

/-- Lipschitz-chart transfer of the native flat model. -/
theorem isW1p_traceChartLift {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {p : ℝ} (hp : 1 < p)
    {w : Vec n → ℝ} (hw : MemLp w (ENNReal.ofReal p) volume)
    (hfin : flatGagliardo n ((n : ℝ)+p-1) p w ≠ ⊤) :
    IsW1p (chartRegion Q i γ) (ENNReal.ofReal p) (traceChartLift Q i γ w)
      (traceChartLiftGrad Q i γ w) := by
  obtain ⟨_, hmodel⟩ := exists_traceFlatModel_energy_le n hp
  exact (hmodel i w hw hfin).1.comp_chartFlatten_all hQ hγ

/-- Local extension through an open chart where the two domains agree. The
function and its gradient have support inside the chart. -/
theorem IsW1p.extend_from_open_chart {U V N : Set (Vec d)} (hU : IsOpen U)
    (_hV : IsOpen V) (hN : IsOpen N) (hUV : U ∩ N = V ∩ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : IsW1p V p u g) {K : Set (Vec d)} (hK : IsCompact K) (hKN : K ⊆ N)
    (hu0 : ∀ x ∉ K, u x = 0) (hg0 : ∀ x ∉ K, g x = 0) :
    IsW1p U p u g := by
  have hV' := hu.mono (show V ∩ N ⊆ V from inter_subset_left)
  rw [← hUV] at hV'
  have hm_u : MemLp u p (volume.restrict U) := by
    have h := (memLp_indicator_iff_restrict hN.measurableSet
      (μ := volume.restrict U)).2 (by simpa [Measure.restrict_restrict hN.measurableSet, inter_comm] using hV'.1)
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ N
    · simp [hx]
    · simp [hx, hu0 x (fun hxK => hx (hKN hxK))]
  have hm_g : MemLp g p (volume.restrict U) := by
    have h := (memLp_indicator_iff_restrict hN.measurableSet
      (μ := volume.restrict U)).2 (by simpa [Measure.restrict_restrict hN.measurableSet, inter_comm] using hV'.2.1)
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ N
    · simp [hx]
    · simp [hx, hg0 x (fun hxK => hx (hKN hxK))]
  refine ⟨hm_u, hm_g, fun j => ⟨
    locallyIntegrableOn_of_locallyIntegrable_restrict (hm_u.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hm_g.eval j).locallyIntegrable hp),
    fun φ hφ => ?_⟩⟩
  obtain ⟨ζ, hζ, hζc, hζN, -, hζ1⟩ := exists_cutoff_of_isCompact hN hK hKN
  have htest : IsSpatialTest (U ∩ N) (fun x => ζ x * φ x) :=
    ⟨hζ.mul hφ.1, hφ.2.1.mul_left,
      subset_inter (tsupport_mul_subset_right.trans hφ.2.2) (tsupport_mul_subset_left.trans hζN)⟩
  have he (x : Vec d) : u x * coordinateDerivative j φ x =
      u x * coordinateDerivative j (fun y => ζ y * φ y) x := by
    by_cases hx : x ∈ K
    · have heq : (fun y => ζ y * φ y) =ᶠ[𝓝 x] φ :=
        (hζ1 x hx).mono fun y hy => by simp [hy]
      rw [coordinateDerivative, coordinateDerivative, heq.fderiv_eq]
    · simp [hu0 x hx]
  have he' (x : Vec d) : g x j * φ x = g x j * (ζ x * φ x) := by
    by_cases hx : x ∈ K
    · rw [(hζ1 x hx).self_of_nhds, one_mul]
    · simp [hg0 x hx]
  have h1 : ∫ x in U, u x * coordinateDerivative j φ x =
      ∫ x in U ∩ N, u x * coordinateDerivative j φ x := by
    rw [← integral_indicator hU.measurableSet, ← integral_indicator (hU.inter hN).measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · by_cases hxN : x ∈ N
      · simp [hx,hxN]
      · simp [hx,hxN, hu0 x (fun hxK => hxN (hKN hxK))]
    · simp [hx]
  have h2 : ∫ x in U, g x j * φ x = ∫ x in U ∩ N, g x j * φ x := by
    rw [← integral_indicator hU.measurableSet, ← integral_indicator (hU.inter hN).measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · by_cases hxN : x ∈ N
      · simp [hx,hxN]
      · simp [hx,hxN, hg0 x (fun hxK => hxN (hKN hxK))]
    · simp [hx]
  rw [h1,h2,integral_congr_ae (Eventually.of_forall he), integral_congr_ae (Eventually.of_forall he')]
  exact (hV'.2.2 j).2.2 _ htest


/-- The boundary graph is bi-Lipschitz in the Euclidean norm, including the
orthogonal change of coordinates. -/
theorem traceLevelGraph_distance {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (x y : Vec n) :
    PDE.vecEuclideanNorm (x-y) ≤ PDE.vecEuclideanNorm (levelGraph Q i γ 0 x-levelGraph Q i γ 0 y) ∧
      PDE.vecEuclideanNorm (levelGraph Q i γ 0 x-levelGraph Q i γ 0 y) ≤
        Real.sqrt (1 + (L : ℝ)^2) * PDE.vecEuclideanNorm (x-y) := by
  let G := fun v : Vec n => γ (coordsFin i v)
  have hG (x y : Vec n) : |G x-G y| ≤ L * PDE.vecEuclideanNorm (x-y) := by
    calc |G x-G y| = dist (γ (coordsFin i x)) (γ (coordsFin i y)) := (Real.dist_eq _ _).symm
      _ ≤ L * dist (coordsFin i x) (coordsFin i y) := hγ.dist_le_mul _ _
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_left (dist_coordsFin_le i _ _) L.2
      _ ≤ _ := by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (PDE.norm_le_vecEuclideanNorm _) L.2
  have hmap (v : Vec n) : Q *ᵥ levelGraph Q i γ 0 v =
      graphMap i G 1 (v,0) := by
    rw [mulVec_levelGraph hQ, chartLevel_zero hQ hγ]
    simp [graphMap, G]
  have hn : PDE.vecEuclideanNorm (levelGraph Q i γ 0 x-levelGraph Q i γ 0 y) =
      PDE.vecEuclideanNorm (graphMap i G 1 (x,0)-graphMap i G 1 (y,0)) := by
    rw [← hmap x, ← hmap y, ← Matrix.mulVec_sub]
    simpa only [euclideanNorm_eq_vecEuclideanNorm] using
      (LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQ
        (levelGraph Q i γ 0 x-levelGraph Q i γ 0 y)).symm
  rw [hn]
  exact ⟨vecEuclideanNorm_sub_le_graphMap (x,0) (y,0),
    vecEuclideanNorm_graphMap_zero_sub_le hG x y⟩

/-- The graph points within the open chart are exactly on the boundary. -/
theorem levelGraph_mem_frontier_of_mem_chart {U N : Set (Vec (n+1))} (hU : IsOpen U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ)
    (hUN : U ∩ N = chartRegion Q i γ ∩ N) {v : Vec n}
    (hv : levelGraph Q i γ 0 v ∈ N) : levelGraph Q i γ 0 v ∈ frontier U := by
  have hUN' : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := by
    rw [hUN]
    ext y
    exact and_comm
  have he := frontier_inter_eq_graph_of_continuousOn hU hN hQ
    (W := univ) hγ.continuous.continuousOn (mapsTo_univ _ _) hUN'
  have hh : levelGraph Q i γ 0 v ∈ frontier U ∩ N := by
    rw [he]
    refine ⟨hv, ?_⟩
    rw [mulVec_levelGraph hQ, chartLevel_zero hQ hγ, coordsExcept_insertNth, Fin.insertNth_apply_same]
  exact hh.1

/-- The scalar Lp norm of the cutoff boundary datum is finite under the
pushforward domination of its graph. -/
theorem localizedTracePullback_memLp {Φ : Vec n → Vec (n+1)} (hΦ : Measurable Φ)
    {A : Set (Vec n)} (hA : MeasurableSet A) {σ : Measure (Vec (n+1))}
    {K : ℝ≥0} (hμ : Measure.map Φ (volume.restrict A) ≤ (K : ℝ≥0∞) • σ)
    {p : ℝ≥0∞} {χ : Vec n → ℝ} (hχm : Measurable χ) {M : ℝ}
    (hχ : ∀ x, |χ x| ≤ M) {g : Vec (n+1) → ℝ} (hg : MemLp g p σ) :
    MemLp (localizedTracePullback Φ A χ g) p volume := by
  let μ := Measure.map Φ (volume.restrict A)
  have hgμ := (hg.smul_measure (show (K : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)).mono_measure hμ
  have hmp : MeasurePreserving Φ (volume.restrict A) μ := ⟨hΦ, rfl⟩
  have hgA : MemLp (g ∘ Φ) p (volume.restrict A) := hgμ.comp_measurePreserving hmp
  have hgi : MemLp (A.indicator (g ∘ Φ)) p volume := (memLp_indicator_iff_restrict hA).2 hgA
  refine hgi.of_le_mul (c := M) (hχm.aestronglyMeasurable.mul hgi.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [localizedTracePullback, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hχ x) (abs_nonneg _)


/-- A boundary cutoff localized in one Lipschitz chart has a flat Besov
pullback with both required energy bounds. -/
theorem exists_flatBoundaryData_of_lipschitzChart
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ)
    (hUN : U ∩ N = chartRegion Q i γ ∩ N) {ζ : Vec (n+1) → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζK : HasCompactSupport ζ) (hζN : tsupport ζ ⊆ N)
    {p : ℝ} (hp : 1 < p) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    let χ := ζ ∘ Φ
    let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
    ∃ D : ℝ≥0, ∀ g : Vec (n+1) → ℝ, Measurable g → MemLp g (ENNReal.ofReal p) σ →
      MemLp (localizedTracePullback Φ A χ g) (ENNReal.ofReal p) volume ∧
      flatGagliardo n ((n : ℝ)+p-1) p (localizedTracePullback Φ A χ g) ≤
        D * ((∫⁻ X, ENNReal.ofReal (|g X|^p) ∂σ) +
          ∫⁻ X, ∫⁻ Y, flatKerF p ((n : ℝ)+p-1) g X Y ∂σ ∂σ) := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let χ := ζ ∘ Φ
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  have hσ : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    dsimp [σ]
    rw [Measure.restrict_apply_univ]
    have h := hausdorff_frontier_lt_top hU hUb
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
  let K : ℝ≥0 := (projConst n)^n
  have hΦ : Measurable Φ := measurable_levelGraph hQ hγ le_rfl
  have hAm : MeasurableSet A := hΦ (isClosed_frontier.measurableSet.inter hN.measurableSet)
  have hμ : Measure.map Φ (volume.restrict A) ≤ (K : ℝ≥0∞) • σ := by
    have h := map_levelGraph_restrict_le_hausdorff hQ hγ (frontier U ∩ N)
    rw [ENNReal.rpow_natCast] at h
    refine h.trans ?_
    change (↑(projConst n)^n : ℝ≥0∞) • (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U ∩ N) ≤
      (↑((projConst n)^n) : ℝ≥0∞) • (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
    rw [ENNReal.coe_pow]
    intro S
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.restrict_mono inter_subset_left le_rfl S)
  have hχm : Measurable χ := hζ.continuous.measurable.comp hΦ
  obtain ⟨M,hM,hζbound⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζK
  obtain ⟨B,hB,hζLip⟩ := exists_lipschitz_of_contDiff hζ hζK
  let C := Real.sqrt (1+(L : ℝ)^2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hχbound (x : Vec n) : |χ x| ≤ M := hζbound _
  have hDist (x y : Vec n) := traceLevelGraph_distance hQ hγ x y
  have hχLip (x y : Vec n) : |χ x-χ y| ≤ (B*C)*PDE.vecEuclideanNorm (x-y) := by
    calc |χ x-χ y| ≤ B * PDE.vecEuclideanNorm (Φ x-Φ y) := hζLip _ _
      _ ≤ B * (C * PDE.vecEuclideanNorm (x-y)) := mul_le_mul_of_nonneg_left (hDist x y).2 hB
      _ = _ := by ring
  have hzero (x : Vec n) (hx : x ∉ A) : χ x = 0 := by
    have hxN : Φ x ∉ N := by
      intro hm
      exact hx ⟨levelGraph_mem_frontier_of_mem_chart hU.1 hN hQ hγ hUN hm, hm⟩
    change ζ (Φ x) = 0
    exact image_eq_zero_of_notMem_tsupport (fun ht => hxN (hζN ht))
  by_cases hn : n = 0
  · subst n
    refine ⟨0, fun g hg hgm => ⟨localizedTracePullback_memLp hΦ hAm hμ hχm hχbound hgm, ?_⟩⟩
    rw [flat_flatGagliardo_zero _ (by linarith : 0 < p)]
    exact bot_le
  · have : NeZero n := ⟨hn⟩
    obtain ⟨D,hD⟩ := flatGagliardo_localizedTracePullback_le hΦ hAm hμ hp hM hχbound
      (mul_nonneg hB hC) hC hzero hχLip hDist
    exact ⟨D, fun g hg hgm => ⟨localizedTracePullback_memLp hΦ hAm hμ hχm hχbound hgm,
      hD g hg⟩⟩

end QSH
