import QuantitativeStochasticHomogenization.AppB.LipschitzShear
import QuantitativeStochasticHomogenization.AppB.RemarkB12One
import QuantitativeStochasticHomogenization.AppB.SobolevPoincareGluing
import QuantitativeStochasticHomogenization.AppB.PropositionB11Statement
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearChangeOfVariables
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Proposition B.11 (i): graph slabs, the cover and the gluing

No printed proof (citation [96], not available); standard argument, reconstructed, not compared
with [96].

* `HasSobolevPoincare p V`: `‖u − (u)_V‖_{L^{p*}(V)} ≤ C ‖∇u‖_{L^p(V)}` on `W^{1,p}(V)`,
  `p* = dp/(d − p)`.
* Bounded open convex sets have it (`exists_convexSobolevPoincare_explicit`); it is transported
  by measure-preserving maps carrying `W^{1,p}` (`HasSobolevPoincare.of_comp`), in particular by
  a Lipschitz shear (`LipschitzShear.lean`) and by an orthogonal map.
* **Graph slabs** (`hasSobolevPoincare_graphSlab`): for a chart `(Q, i, γ)` with `γ` Lipschitz,
  the slab `P = {x : |(Qx)_j − c_j| < s/2 (j ≠ i), |(Qx)_i − γ((Qx)') − c_i| < s/2}` is the
  preimage under `x ↦ Qx` of the shear of the cube `cube c s`, so it has the inequality (the cover
  uses `c_i = s/2`, i.e. `0 < (Qx)_i − γ((Qx)') < s`).
* **The cover** (`exists_finite_graphSlab_cover`): near a boundary point `U` coincides with a
  graph slab (`exists_graphSlab_nhds_of_mem_frontier`), near an interior point with a cube; by
  compactness of `Ū` finitely many pieces cover `U`, chained by the connectedness of `U`.
* **Gluing** (`proposition_B_11_one`): `exists_eLpNorm_sub_integralAverage_le_of_chain` at the
  exponent `p*` gives (i) of Proposition B.11.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `V` carries the Sobolev–Poincaré inequality `‖u − (u)_V‖_{L^{p*}(V)} ≤ C ‖∇u‖_{L^p(V)}`,
`p* = dp/(d − p)`, for every `u ∈ W^{1,p}(V)`. -/
def HasSobolevPoincare (p : ℝ) (V : Set (Vec d)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), IsW1p V (ENNReal.ofReal p) u g →
    eLpNorm (fun x => u x - ⨍ y in V, u y) (ENNReal.ofReal (d * p / (d - p)))
        (volume.restrict V) ≤
      ENNReal.ofReal C *
        eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V)

private theorem isBounded_cube_of_pos (c : Vec d) {s : ℝ} (hs : 0 < s) :
    Bornology.IsBounded (cube c s) := by
  refine (Metric.isBounded_closedBall (x := c) (r := s)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hs.le).2 fun j => ?_
  have := hy j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  linarith

/-- Bounded open convex nonempty sets: the convex Sobolev–Poincaré inequality. -/
theorem hasSobolevPoincare_of_convex (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {V : Set (Vec d)} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVc : Convex ℝ V)
    (hVne : V.Nonempty) : HasSobolevPoincare p V := by
  obtain ⟨C₁, -, hP⟩ := exists_convexSobolevPoincare_explicit hd
  obtain ⟨D, hD, hDV⟩ := exists_hasEuclideanDiameterLE hVb
  refine ⟨max (C₁ * (p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * D *
    (volume V).toReal ^ (-(1 / (d : ℝ)))) 0, le_max_right _ _, fun u g hu => ?_⟩
  exact (hP p hp hpd V D hVo hVb hVc hVne hDV hD.le u g hu).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)

/-- **Transport by a measure-preserving map.** If `Ψ` preserves Lebesgue measure and carries
`W^{1,p}(V)` into `W^{1,p}(Ψ⁻¹V)` with `‖∇(u ∘ Ψ)‖_{L^p} ≤ K ‖∇u‖_{L^p}`, the inequality on
`Ψ⁻¹V` gives the inequality on `V` (averages and oscillations are transported exactly). -/
theorem HasSobolevPoincare.of_comp {Ψ : Vec d → Vec d} (hmp : MeasurePreserving Ψ volume volume)
    (he : MeasurableEmbedding Ψ) {p K : ℝ} (hK : 0 ≤ K) {V : Set (Vec d)}
    (hT : ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), IsW1p V (ENNReal.ofReal p) u g →
      ∃ G : Vec d → Vec d, IsW1p (Ψ ⁻¹' V) (ENNReal.ofReal p) (fun y => u (Ψ y)) G ∧
        eLpNorm (fun y => euclideanNorm (G y)) (ENNReal.ofReal p) (volume.restrict (Ψ ⁻¹' V)) ≤
          ENNReal.ofReal K *
            eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V))
    (h : HasSobolevPoincare p (Ψ ⁻¹' V)) : HasSobolevPoincare p V := by
  obtain ⟨C, hC, hP⟩ := h
  refine ⟨C * K, mul_nonneg hC hK, fun u g hu => ?_⟩
  obtain ⟨G, hG, hGb⟩ := hT u g hu
  have havg : ⨍ z in Ψ ⁻¹' V, u (Ψ z) = ⨍ z in V, u z := by
    rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
      hmp.measure_preimage_emb he V, hmp.setIntegral_preimage_emb he u V]
  have hm : AEStronglyMeasurable (fun x => u x - ⨍ y in V, u y) (volume.restrict V) :=
    hu.1.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [← eLpNorm_comp_measurePreserving hm (hmp.restrict_preimage_emb he V), ENNReal.ofReal_mul hC,
    mul_assoc]
  calc _ = eLpNorm (fun y => u (Ψ y) - ⨍ z in Ψ ⁻¹' V, u (Ψ z))
        (ENNReal.ofReal (d * p / (d - p))) (volume.restrict (Ψ ⁻¹' V)) := by
        rw [havg]; rfl
    _ ≤ _ := (hP _ G hG).trans (by gcongr)

/-- The Lipschitz shear step: the inequality on `S⁻¹A` gives it on the open set `A`. -/
theorem HasSobolevPoincare.of_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {p : ℝ} {A : Set (Vec d)} (hA : IsOpen A)
    (h : HasSobolevPoincare p (chartShear i γ ⁻¹' A)) : HasSobolevPoincare p A :=
  HasSobolevPoincare.of_comp (measurePreserving_chartShear hγ.continuous.measurable)
    (measurableEmbedding_chartShear hγ.continuous) (Real.sqrt_nonneg _)
    (fun _ _ hu => ⟨_, hu.comp_chartShear hγ hA,
      eLpNorm_shearGradient_le hγ A _ hu.2.1.aestronglyMeasurable⟩) h

/-- The orthogonal step: for `Q` orthogonal, the inequality on the open set `A` gives it on
`{x : Q x ∈ A}`. -/
theorem HasSobolevPoincare.of_orthogonal {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {p : ℝ} {A : Set (Vec d)} (hA : IsOpen A) (h : HasSobolevPoincare p A) :
    HasSobolevPoincare p ((fun x => Q *ᵥ x) ⁻¹' A) := by
  have hdet : Qᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact det_ne_zero_of_mem_orthogonalGroup hQ
  set e := matrixMeasurableEquiv Qᵀ hdet with hedef
  set P := (fun x => Q *ᵥ x) ⁻¹' A with hPdef
  have hcoe : (⇑e : Vec d → Vec d) = fun y => Qᵀ *ᵥ y := funext (matrixMeasurableEquiv_apply hdet)
  have hmp : MeasurePreserving (fun y : Vec d => Qᵀ *ᵥ y) volume volume := by
    refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
    have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    rw [Matrix.det_transpose, abs_inv, abs_det_of_mem_orthogonalGroup hQ, inv_one,
      ENNReal.ofReal_one, one_smul] at h1
    rw [← h1]
    congr 1
  have he : MeasurableEmbedding (fun y : Vec d => Qᵀ *ᵥ y) := by
    rw [← hcoe]; exact e.measurableEmbedding
  have hPA : (fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' P = A := by
    ext y
    show Q *ᵥ (Qᵀ *ᵥ y) ∈ A ↔ y ∈ A
    rw [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
  have hnorm : ∀ w : Vec d, euclideanNorm (Qᵀᵀ *ᵥ w) = euclideanNorm w := fun w => by
    rw [Matrix.transpose_transpose]
    unfold euclideanNorm euclideanSq
    rw [ConvexChart.dot_mulVec_self hQQ]
  have hcn : Continuous fun x : Vec d => euclideanNorm x := by
    unfold euclideanNorm euclideanSq dot; fun_prop
  refine HasSobolevPoincare.of_comp hmp he zero_le_one (fun u g hu => ?_) (by rw [hPA]; exact h)
  have hmpP := hmp.restrict_preimage_emb he P
  have himg : Matrix.toLin' Qᵀ '' ((fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' P) = P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Matrix.toLin'_apply]; exact hy
    · intro hx
      refine ⟨Q *ᵥ x, ?_, ?_⟩
      · show Qᵀ *ᵥ (Q *ᵥ x) ∈ P
        rwa [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hw : HasWeakGradient (Matrix.toLin' Qᵀ '' ((fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' P)) u g := by
    rw [himg]; exact hu.2.2
  have hgm : MemLp (fun y => Qᵀᵀ *ᵥ g (Qᵀ *ᵥ y)) (ENNReal.ofReal p)
      (volume.restrict ((fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' P)) :=
    MemLp.ae_eq (Eventually.of_forall fun y => by simp [Matrix.toLin'_apply])
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' Qᵀᵀ)).lipschitzWith.comp_memLp (map_zero _)
        (hu.2.1.comp_measurePreserving hmpP))
  refine ⟨fun y => Qᵀᵀ *ᵥ g (Qᵀ *ᵥ y), ⟨hu.1.comp_measurePreserving hmpP, hgm,
    TwoScale.HasWeakGradient.comp_linearImage hdet (by rw [hPA]; exact hA) hw⟩, ?_⟩
  have e1 : (fun y => euclideanNorm (Qᵀᵀ *ᵥ g (Qᵀ *ᵥ y))) =
      (fun x => euclideanNorm (g x)) ∘ fun y => Qᵀ *ᵥ y :=
    funext fun y => hnorm _
  rw [ENNReal.ofReal_one, one_mul, e1, eLpNorm_comp_measurePreserving
    (hcn.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable) hmpP]

/-- **Piece 3: graph slabs.** For `Q` orthogonal, `γ` Lipschitz, `c ∈ ℝ^d` and `s > 0`, the graph
slab `{x : Q x − γ((Qx)') e_i ∈ c + s□₀}`, i.e. `|(Qx)_j − c_j| < s/2` (`j ≠ i`) and
`|(Qx)_i − γ((Qx)') − c_i| < s/2`, carries the Sobolev–Poincaré inequality: it is the preimage
under `x ↦ Qx` of the image of the cube under the shear `y ↦ y + γ(y') e_i`. -/
theorem hasSobolevPoincare_graphSlab (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0} (hγ : LipschitzWith L γ) (c : Vec d)
    {s : ℝ} (hs : 0 < s) :
    HasSobolevPoincare p
      ((fun x => Q *ᵥ x) ⁻¹' (chartShear i (fun z => -γ z) ⁻¹' cube c s)) := by
  have hA : IsOpen (chartShear i (fun z => -γ z) ⁻¹' cube c s) :=
    (isOpen_cube_eq c s).preimage (continuous_chartShear hγ.continuous.neg)
  refine HasSobolevPoincare.of_orthogonal hQ hA (HasSobolevPoincare.of_chartShear hγ hA ?_)
  have e : chartShear i γ ⁻¹' (chartShear i (fun z => -γ z) ⁻¹' cube c s) = cube c s := by
    ext y; simp only [mem_preimage, chartShear_neg_chartShear]
  rw [e]
  exact hasSobolevPoincare_of_convex hd hp hpd (isOpen_cube_eq c s) (isBounded_cube_of_pos c hs)
    (convex_cube_eq c s) ⟨c, fun j => by simp [hs]⟩

/-- **Graph slabs at the boundary.** Every boundary point `z` of a Lipschitz domain `U` has an
open neighbourhood `O` and an open graph slab `P ⊆ U` with `U ∩ O ⊆ P` (the Poincaré inequality on graph slabs applies to `P`,
with `γ` replaced by a Lipschitz extension of the chart function). -/
theorem exists_graphSlab_nhds_of_mem_frontier (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) {z : Vec d} (hz : z ∈ frontier U) :
    ∃ O P : Set (Vec d), IsOpen O ∧ z ∈ O ∧ IsOpen P ∧ P ⊆ U ∧ U ∩ O ⊆ P ∧
      HasSobolevPoincare p P := by
  obtain ⟨N, hNo, hzN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 z hz
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  obtain ⟨γ', hγ', hγγ'⟩ := hL.extend_real
  have hzg : z ∈ frontier U ∩ N := ⟨hz, hzN⟩
  rw [frontier_inter_eq_graph_of_continuousOn hU.1 hNo hQ hγ.1.continuousOn hNW hUN] at hzg
  set q : Vec d := Q *ᵥ z with hqdef
  have hq : γ' (coordsExcept i q) = q i := by rw [← hγγ' (hNW hzN)]; exact hzg.2.symm
  have hQtQ : ∀ v, Qᵀ *ᵥ (Q *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ,
      Matrix.one_mulVec]
  have hQc : Continuous fun x : Vec d => Q *ᵥ x := continuous_const.matrix_mulVec continuous_id
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hNo.preimage
    (continuous_const.matrix_mulVec continuous_id : Continuous fun y : Vec d => Qᵀ *ᵥ y)) q
    (show Qᵀ *ᵥ q ∈ N by rw [hqdef, hQtQ]; exact hzN)
  have hN : ∀ x, ‖Q *ᵥ x - q‖ < δ → x ∈ N := fun x hx => by
    have h := hball (by rwa [Metric.mem_ball, dist_eq_norm] : Q *ᵥ x ∈ Metric.ball q δ)
    rwa [mem_preimage, hQtQ] at h
  have hLip : ∀ y : Vec d, |γ' (coordsExcept i y) - q i| ≤
      L * ‖coordsExcept i y - coordsExcept i q‖ := fun y => by
    have h := hγ'.dist_le_mul (coordsExcept i y) (coordsExcept i q)
    rwa [Real.dist_eq, dist_eq_norm, hq] at h
  have hL0 : (0 : ℝ) ≤ L := L.2
  set s : ℝ := δ / (L + 1) with hsdef
  set η : ℝ := s / (2 * (L + 1)) with hηdef
  have hs : 0 < s := by positivity
  have hη : 0 < η := by positivity
  have hs1 : s * (L + 1) = δ := by rw [hsdef]; field_simp
  have hη1 : η * (L + 1) = s / 2 := by rw [hηdef]; field_simp
  set c : Vec d := fun j => if j = i then s / 2 else q j with hcdef
  set P := (fun x => Q *ᵥ x) ⁻¹' (chartShear i (fun z => -γ' z) ⁻¹' cube c s) with hPdef
  have hmemP : ∀ x, x ∈ P ↔ (∀ j ≠ i, |(Q *ᵥ x) j - q j| < s / 2) ∧
      0 < (Q *ᵥ x) i - γ' (coordsExcept i (Q *ᵥ x)) ∧
      (Q *ᵥ x) i - γ' (coordsExcept i (Q *ᵥ x)) < s := fun x => by
    simp only [hPdef, mem_preimage, cube, mem_ofPred_eq, chartShear, hcdef, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    constructor
    · intro h
      have hi := h i
      simp only [ite_true, mul_one, ← sub_eq_add_neg, abs_lt] at hi
      exact ⟨fun j hj => by simpa [hj] using h j, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩ j
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, mul_one, ← sub_eq_add_neg, abs_lt]
        constructor <;> linarith
      · simpa [hj] using h1 j hj
  have hce : ∀ y : Vec d, ‖coordsExcept i y - coordsExcept i q‖ ≤ ‖y - q‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (y - q) j.1
  refine ⟨(fun x => Q *ᵥ x) ⁻¹' Metric.ball q η, P, Metric.isOpen_ball.preimage hQc,
    by show Q *ᵥ z ∈ Metric.ball q η; rw [← hqdef]; exact Metric.mem_ball_self hη,
    ((isOpen_cube_eq c s).preimage (continuous_chartShear
      hγ'.continuous.neg)).preimage hQc, fun x hx => ?_, fun x hx => ?_,
    hasSobolevPoincare_graphSlab hd hp hpd hQ hγ' c hs⟩
  · -- `P ⊆ U`: `P` lies in the chart and above the graph
    obtain ⟨h1, h2, h3⟩ := (hmemP x).1 hx
    have hcq : ‖coordsExcept i (Q *ᵥ x) - coordsExcept i q‖ ≤ s / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        rw [Pi.sub_apply, Real.norm_eq_abs]; exact (h1 j.1 j.2).le
    have hxN : x ∈ N := hN x <| (pi_norm_lt_iff hδ).2 fun j => by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hj : j = i
      · subst hj
        have := hLip (Q *ᵥ x)
        rw [abs_lt]
        constructor <;> nlinarith [abs_le.1 this, mul_le_mul_of_nonneg_left hcq hL0]
      · nlinarith [h1 j hj, mul_nonneg hs.le hL0]
    have hxU : x ∈ U ∩ N := by
      rw [hUN]
      exact ⟨hxN, by rw [hγγ' (hNW hxN)]; linarith⟩
    exact hxU.1
  · -- `U ∩ O ⊆ P`: near `z`, `U` lies below the top of the slab
    obtain ⟨hxU, hxO⟩ := hx
    have hxq : ‖Q *ᵥ x - q‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hxO
    have hxN : x ∈ N := hN x (hxq.trans (by nlinarith))
    have hxγ : γ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i := by
      have h : x ∈ U ∩ N := ⟨hxU, hxN⟩
      rw [hUN] at h
      exact h.2
    rw [hγγ' (hNW hxN)] at hxγ
    have hxi : |(Q *ᵥ x) i - q i| < η := by
      have := norm_le_pi_norm (Q *ᵥ x - q) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have hl := hLip (Q *ᵥ x)
    have hcq := (hce (Q *ᵥ x)).trans hxq.le
    refine (hmemP x).2 ⟨fun j _ => ?_, by linarith, ?_⟩
    · have := norm_le_pi_norm (Q *ᵥ x - q) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      nlinarith
    · nlinarith [abs_lt.1 hxi, abs_le.1 hl, mul_le_mul_of_nonneg_left hcq hL0]

/-- **Piece 4: the cover.** A bounded Lipschitz domain `U` is the union of finitely many open
pieces `V j ⊆ U` carrying the Sobolev–Poincaré inequality (graph slabs at the boundary, cubes
inside), any two joined by a chain of pieces with consecutive pieces intersecting. -/
theorem exists_finite_graphSlab_cover (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set (Vec d)),
      (∀ j, IsOpen (V j) ∧ V j ⊆ U ∧ HasSobolevPoincare p (V j)) ∧ ⋃ j, V j = U ∧
      ∀ j k, Relation.ReflTransGen (fun a b => (V a ∩ V b).Nonempty) j k := by
  have hlocal : ∀ z ∈ closure U, ∃ O V : Set (Vec d), IsOpen O ∧ z ∈ O ∧ IsOpen V ∧ V ⊆ U ∧
      U ∩ O ⊆ V ∧ HasSobolevPoincare p V := fun z hz => by
    by_cases hzU : z ∈ U
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU.1 z hzU
      have hcU : cube z ε ⊆ U := fun x hx => hεU <| by
        rw [Metric.mem_ball, dist_eq_norm]
        refine (pi_norm_lt_iff hε).2 fun j => ?_
        have := hx j
        rw [Pi.sub_apply, Real.norm_eq_abs]
        linarith [abs_nonneg (x j - z j)]
      exact ⟨cube z ε, cube z ε, isOpen_cube_eq z ε, fun j => by simp [hε],
        isOpen_cube_eq z ε, hcU, fun x hx => hx.2, hasSobolevPoincare_of_convex hd hp hpd
          (isOpen_cube_eq z ε) (isBounded_cube_of_pos z hε) (convex_cube_eq z ε)
          ⟨z, fun j => by simp [hε]⟩⟩
    · exact exists_graphSlab_nhds_of_mem_frontier hd hp hpd hU
        (by rw [hU.1.frontier_eq]; exact ⟨hz, hzU⟩)
  choose! O V hOo hzO hVo hVU hUOV hVP using hlocal
  obtain ⟨t, htK, hcov⟩ := hUb.isCompact_closure.elim_nhds_subcover O fun z hz =>
    (hOo z hz).mem_nhds (hzO z hz)
  have hcover : ∀ x ∈ U, ∃ j : t, x ∈ V j.1 := fun x hx => by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    exact ⟨⟨z, hzt⟩, hUOV z (htK z hzt) ⟨hx, hxz⟩⟩
  have hne : ∀ j : t, (V j.1).Nonempty := fun j => by
    obtain ⟨x, hxO, hxU⟩ := mem_closure_iff.1 (htK j.1 j.2) _ (hOo _ (htK _ j.2))
      (hzO _ (htK _ j.2))
    exact ⟨x, hUOV _ (htK _ j.2) ⟨hxU, hxO⟩⟩
  refine ⟨t, inferInstance, fun j => V j.1,
    fun j => ⟨hVo _ (htK _ j.2), hVU _ (htK _ j.2), hVP _ (htK _ j.2)⟩, ?_, ?_⟩
  · refine subset_antisymm (iUnion_subset fun j => hVU _ (htK _ j.2)) fun x hx => ?_
    obtain ⟨j, hj⟩ := hcover x hx
    exact mem_iUnion.2 ⟨j, hj⟩
  · intro j0 k0
    set R : t → t → Prop := fun a b => (V a.1 ∩ V b.1).Nonempty with hR
    set A : Set (Vec d) := ⋃ k ∈ {k | Relation.ReflTransGen R j0 k}, V k.1 with hA
    set B : Set (Vec d) := ⋃ k ∈ {k | ¬ Relation.ReflTransGen R j0 k}, V k.1 with hB
    have hAo : IsOpen A := isOpen_biUnion fun k _ => hVo _ (htK _ k.2)
    have hBo : IsOpen B := isOpen_biUnion fun k _ => hVo _ (htK _ k.2)
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxA
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxB
      exact hl (hk.tail ⟨x, hxk, hxl⟩)
    have hUAB : U ⊆ A ∪ B := fun x hx => by
      obtain ⟨j, hj⟩ := hcover x hx
      by_cases hjc : Relation.ReflTransGen R j0 j
      · exact Or.inl (mem_iUnion₂.2 ⟨j, hjc, hj⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hjc, hj⟩)
    rcases hU.2.1.isPreconnected.subset_or_subset hAo hBo hAB hUAB with hUA | hUB
    · by_contra hk0
      obtain ⟨x, hx⟩ := hne k0
      exact Set.disjoint_left.1 hAB (hUA (hVU _ (htK _ k0.2) hx)) (mem_iUnion₂.2 ⟨k0, hk0, hx⟩)
    · obtain ⟨x, hx⟩ := hne j0
      exact (Set.disjoint_left.1 hAB (mem_iUnion₂.2 ⟨j0, Relation.ReflTransGen.refl, hx⟩)
        (hUB (hVU _ (htK _ j0.2) hx))).elim

/-- **Proposition B.11 (i)**: for a bounded Lipschitz domain `U ⊆ ℝ^d` and `p ∈ [1, d)`,
`‖u − (u)_U‖_{L^{dp/(d−p)}(U)} ≤ C(p, U, d) ‖∇u‖_{L^p(U)}` for every `u ∈ W^{1,p}(U)`: the local
inequalities on the pieces of `exists_finite_graphSlab_cover`, glued along the chain at the
exponent `p*`. -/
theorem proposition_B_11_one : proposition_B_11_one_statement := by
  intro d U hUb hU p hp hpd
  have hd : 2 ≤ d := by
    have h1 : (1 : ℝ) < d := by linarith
    have : 1 < d := by exact_mod_cast h1
    omega
  obtain ⟨ι, _, V, hV, hcov, hchain⟩ := exists_finite_graphSlab_cover hd hp hpd hU hUb
  have hq : 1 ≤ ENNReal.ofReal (d * p / (d - p)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; nlinarith)
  obtain ⟨C5, hC5⟩ := exists_eLpNorm_sub_integralAverage_le_of_chain hUb (fun j => (hV j).1)
    (fun j => (hV j).2.1) hcov hchain hq
  choose C hC0 hC using fun j => (hV j).2.2
  refine ⟨C5 * ∑ j, C j + 1, add_pos_of_nonneg_of_pos
    (mul_nonneg C5.2 (Finset.sum_nonneg fun k _ => hC0 k)) one_pos, fun u Du hu => ?_⟩
  have havg : PDE.integralAverage U u = ⨍ y in U, u y := by
    rw [PDE.integralAverage, setAverage_eq, smul_eq_mul, measureReal_def]
  have hpiece : ∀ j, eLpNorm (fun x => u x - ⨍ y in V j, u y) (ENNReal.ofReal (d * p / (d - p)))
      (volume.restrict (V j)) ≤ ENNReal.ofReal (∑ k, C k) *
        eLpNorm (fun x => euclideanNorm (Du x)) (ENNReal.ofReal p) (volume.restrict U) :=
    fun j => (hC j u Du (IsW1p.mono (hV j).2.1 hu)).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ j)))
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hV j).2.1 le_rfl)))
  have h5 := hC5 u (fun j => ⨍ y in V j, u y) _ hu.1.aestronglyMeasurable hpiece
  rw [havg] at h5
  refine h5.trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C5)]
  gcongr
  linarith

end QSH
