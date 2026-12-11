import QuantitativeStochasticHomogenization.Ch07.Sec02.PushIn

/-!
# The domain `Ũ` of Lemma 7.15: components and the existence lemma

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the domain `Ũ` (AKM.txt 18109–18113): "we select `Ũ` to be a
`C^{1,γ}` domain satisfying `B_{3/4} ∩ U ⊆ Ũ ⊆ B_1 ∩ U` and `B_{3/4} ∩ ∂Ũ = B_{3/4} ∩ ∂U`".

Filled gap (AKM.txt 18109–18113): the print gives no construction of `Ũ`.

Ruling Q1: `Ũ` is a bounded open set with `C^{1,γ}` boundary, a finite disjoint union of `C^{1,γ}`
domains. A connected `Ũ` need not exist. In the horseshoe of CORRESPONDENCE (E4), `B_1 ∩ U` has two
components that both meet `B_{3/4}`. The rest of the proof of Lemma 7.15 does not use the
connectedness of `Ũ`.

Contents (route §2.5 (v) and §2.6):
* `IsC1GammaChartOn γ Ω N`: a one-sided orthogonal `C^{1,γ}` chart of `Ω` on `N`, as in
  Definition B.1. `IsC1GammaOpenSet γ Ω`: Definition B.1 without connectedness.
* `exists_preconnected_piece`, `exists_connected_chart`: a chart can be shrunk to a cylinder
  in which the part of `Ω` is preconnected. It is the region above a graph, joined to a convex slab
  by vertical segments.
* Components of `Ω` (`connectedComponentIn Ω y`), when `Ω` is bounded with `C^{1,γ}` boundary:
  * each is a `C^{1,γ}` domain (`isCkAlphaDomain_component`);
  * there are finitely many (`finite_components`): each contains the piece of a chart of a finite
    cover of the compact `∂Ω`;
  * their closures are disjoint (`eq_of_mem_closure_inter`), and they are a positive Euclidean
    distance apart (`exists_gap`).
* `isUtildeDomain_of_level`: the assembly. For `Ũ = {H < 0}`, the conclusions about `Ũ` follow from
  the properties that route §2.5 states for the smooth maximum `H`:
  * `{H < 0} ⊆ U ∩ B_{7/8}`;
  * `{H < 0} = U` on `B_{25/32}`;
  * charts at the boundary points.

  These properties come from the modules U5-U7. Here they are explicit hypotheses.
-/

open Set Filter
open scoped NNReal Matrix Topology

noncomputable section

namespace QSH

namespace UtildeDomain

variable {d : ℕ}

/-! ## Charts -/

/-- A one-sided orthogonal `C^{1,γ}` chart of `Ω` on the open set `N` (Definition B.1). -/
def IsC1GammaChartOn (γ : ℝ≥0) (Ω N : Set (Vec d)) : Prop :=
  IsOpen N ∧ ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
    (g : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (W : Set ({k : Fin d // k ≠ i} → ℝ)),
    IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧ IsCkAlphaOn 1 γ g W ∧
    Ω ∩ N = {y ∈ N | g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- **An open set with `C^{1,γ}` boundary**: Definition B.1 without connectedness. -/
def IsC1GammaOpenSet (γ : ℝ≥0) (Ω : Set (Vec d)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω, ∃ N : Set (Vec d), x ∈ N ∧ IsC1GammaChartOn γ Ω N

/-- A chart restricts to a smaller open set. -/
theorem IsC1GammaChartOn.mono {γ : ℝ≥0} {Ω N Z : Set (Vec d)} (h : IsC1GammaChartOn γ Ω N)
    (hZo : IsOpen Z) (hZN : Z ⊆ N) : IsC1GammaChartOn γ Ω Z := by
  obtain ⟨-, Q, hQ, i, g, W, hWo, hNW, hg, hΩN⟩ := h
  refine ⟨hZo, Q, hQ, i, g, W, hWo, hNW.mono_left hZN, hg, ?_⟩
  ext y
  constructor
  · rintro ⟨hyΩ, hyZ⟩
    have : y ∈ Ω ∩ N := ⟨hyΩ, hZN hyZ⟩
    rw [hΩN] at this
    exact ⟨hyZ, this.2⟩
  · rintro ⟨hyZ, hy⟩
    have : y ∈ {y ∈ N | g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := ⟨hZN hyZ, hy⟩
    rw [← hΩN] at this
    exact ⟨this.1, hyZ⟩

theorem transpose_mulVec_mulVec {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) : Qᵀ *ᵥ (Q *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.one_mulVec]

/-! ## Connected chart pieces -/

/-- The cylinder `{y : y' ∈ B_δ(p'), lo < y_i < hi}` in the coordinates `Q y`. -/
def cyl (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (p' : {k : Fin d // k ≠ i} → ℝ) (δ lo hi : ℝ) :
    Set (Vec d) :=
  {y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball p' δ ∧ lo < (Q *ᵥ y) i ∧ (Q *ᵥ y) i < hi}

/-- The region `{y : y' ∈ B_δ(p'), g(y') < y_i < hi}` above the graph of `g` in a cylinder. -/
def above (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (g : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
    (p' : {k : Fin d // k ≠ i} → ℝ) (δ hi : ℝ) : Set (Vec d) :=
  {y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball p' δ ∧ g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i ∧
    (Q *ᵥ y) i < hi}

theorem convex_cyl (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (p' : {k : Fin d // k ≠ i} → ℝ)
    (δ lo hi : ℝ) : Convex ℝ (cyl Q i p' δ lo hi) := by
  have h := ((convex_ball p' δ).prod (convex_Ioo lo hi)).linear_preimage
    ((DefiningFunction.chartCoords Q i).prod (DefiningFunction.chartHeight Q i)).toLinearMap
  exact h

/-- **The region above a graph in a cylinder is preconnected**, when the graph stays below
`mid < hi` on the cylinder: every point is joined by a vertical segment to the convex slab
`{mid < y_i < hi}`, which lies in the region. -/
theorem isPreconnected_above {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {g : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {p' : {k : Fin d // k ≠ i} → ℝ} {δ mid hi : ℝ}
    (hδ : 0 < δ) (hmid : mid < hi) (hg : ∀ q ∈ Metric.ball p' δ, g q < mid) {x : Vec d}
    (hxp : coordsExcept i (Q *ᵥ x) = p') :
    IsPreconnected (above Q i g p' δ hi) := by
  set ν : Vec d := Qᵀ *ᵥ Pi.single i 1
  have hQν : Q *ᵥ ν = Pi.single i 1 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
  have hmove : ∀ (y : Vec d) (s : ℝ), Q *ᵥ (y + s • ν) = Q *ᵥ y + s • Pi.single i 1 :=
    fun y s => by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQν]
  have hcm : ∀ (y : Vec d) (s : ℝ),
      coordsExcept i (Q *ᵥ (y + s • ν)) = coordsExcept i (Q *ᵥ y) := fun y s => by
    rw [hmove]
    exact coordsExcept_add_smul_single i _ s
  have hhm : ∀ (y : Vec d) (s : ℝ), (Q *ᵥ (y + s • ν)) i = (Q *ᵥ y) i + s := fun y s => by
    rw [hmove]
    simp
  set m : ℝ := (mid + hi) / 2 with hm
  have hm1 : mid < m := by rw [hm]; linarith
  have hm2 : m < hi := by rw [hm]; linarith
  -- the slab and its inclusion in the region
  have hS : IsPreconnected (cyl Q i p' δ mid hi) := (convex_cyl Q i p' δ mid hi).isPreconnected
  have hSR : cyl Q i p' δ mid hi ⊆ above Q i g p' δ hi := fun z hz =>
    ⟨hz.1, (hg _ hz.1).trans hz.2.1, hz.2.2⟩
  -- the base point
  set x₀ : Vec d := x + (m - (Q *ᵥ x) i) • ν with hx₀
  have hx₀S : x₀ ∈ cyl Q i p' δ mid hi := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hx₀, hcm, hxp]
      exact Metric.mem_ball_self hδ
    · rw [hx₀, hhm]
      linarith
    · rw [hx₀, hhm]
      linarith
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  obtain ⟨hy1, hy2, hy3⟩ := hy
  set s₀ : ℝ := m - (Q *ᵥ y) i with hs₀
  set P : Set (Vec d) := (fun θ : ℝ => y + (θ * s₀) • ν) '' Icc 0 1
  have hPc : IsPreconnected P := isPreconnected_Icc.image _
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
  have hyP : y ∈ P := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hendP : y + s₀ • ν ∈ P := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hendS : y + s₀ • ν ∈ cyl Q i p' δ mid hi := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hcm]
      exact hy1
    · rw [hhm, hs₀]
      linarith
    · rw [hhm, hs₀]
      linarith
  have hPR : P ⊆ above Q i g p' δ hi := by
    rintro z ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hgy := hg _ hy1
    refine ⟨by rw [hcm]; exact hy1, ?_, ?_⟩
    · rw [hcm, hhm]
      rcases le_total 0 s₀ with hs | hs
      · nlinarith [mul_nonneg hθ0 hs]
      · nlinarith [mul_nonneg hθ0 (neg_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hθ1)
          (neg_nonneg.2 hs)]
    · rw [hhm]
      rcases le_total 0 s₀ with hs | hs
      · nlinarith [mul_nonneg (sub_nonneg.2 hθ1) hs]
      · nlinarith [mul_nonneg hθ0 (neg_nonneg.2 hs)]
  exact ⟨cyl Q i p' δ mid hi ∪ P, union_subset hSR hPR, Or.inl hx₀S, Or.inr hyP,
    hS.union _ hendS hendP hPc⟩

/-- **A chart can be shrunk so that its piece of `Ω` is preconnected**: at a boundary point `x`,
the cylinder `{y' ∈ B_δ(x'), |y_i - x_i| < η/2}` with `|g - x_i| < η/4` on `B_δ(x')`. -/
theorem exists_preconnected_piece {Ω N : Set (Vec d)} (hΩo : IsOpen Ω) (hNo : IsOpen N)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {g : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {W : Set ({k : Fin d // k ≠ i} → ℝ)}
    (hWo : IsOpen W) (hg : ContinuousOn g W)
    (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W)
    (hΩN : Ω ∩ N = {y ∈ N | g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {x : Vec d} (hx : x ∈ frontier Ω) (hxN : x ∈ N) :
    ∃ Z : Set (Vec d), IsOpen Z ∧ x ∈ Z ∧ Z ⊆ N ∧ IsPreconnected (Ω ∩ Z) := by
  obtain ⟨p', hp'⟩ : ∃ p', p' = coordsExcept i (Q *ᵥ x) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (Q *ᵥ x) i := ⟨_, rfl⟩
  have hga : g p' = a := by
    have hxf : x ∈ frontier Ω ∩ N := ⟨hx, hxN⟩
    rw [frontier_inter_eq_graph_of_continuousOn hΩo hNo hQ hg hNW hΩN] at hxf
    rw [hp', ha]
    exact hxf.2.symm
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hΦc : Continuous fun v : Vec d => Qᵀ *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have hΦx : Q *ᵥ x ∈ (fun v : Vec d => Qᵀ *ᵥ v) ⁻¹' N := by
    show Qᵀ *ᵥ (Q *ᵥ x) ∈ N
    rw [transpose_mulVec_mulVec hQ]
    exact hxN
  obtain ⟨η, hη, hηN⟩ := Metric.isOpen_iff.1 (hNo.preimage hΦc) _ hΦx
  have hp'W : p' ∈ W := by rw [hp']; exact hNW hxN
  have hgc : ContinuousAt g p' := hg.continuousAt (hWo.mem_nhds hp'W)
  obtain ⟨δ₀, hδ₀, hδ₀g⟩ := Metric.continuousAt_iff.1 hgc (η / 4) (by positivity)
  obtain ⟨δ, hδ, hδ0, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ η / 2 :=
    ⟨min δ₀ (η / 2), lt_min hδ₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hgclose : ∀ q ∈ Metric.ball p' δ, |g q - a| < η / 4 := fun q hq => by
    have h := hδ₀g (lt_of_lt_of_le (Metric.mem_ball.1 hq) hδ0)
    rwa [Real.dist_eq, hga] at h
  -- the cylinder lies in `N`
  have hZN : cyl Q i p' δ (a - η / 2) (a + η / 2) ⊆ N := by
    rintro y ⟨hy1, hy2, hy3⟩
    have hv : Q *ᵥ y ∈ Metric.ball (Q *ᵥ x) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      refine (pi_norm_lt_iff hη).2 fun j => ?_
      by_cases hj : j = i
      · rw [hj]
        show ‖(Q *ᵥ y) i - (Q *ᵥ x) i‖ < η
        rw [Real.norm_eq_abs, abs_sub_lt_iff, ← ha]
        constructor <;> linarith
      · have hcomp : (Q *ᵥ y - Q *ᵥ x) j = (coordsExcept i (Q *ᵥ y) - p') ⟨j, hj⟩ := by
          rw [hp']
          rfl
        rw [hcomp]
        refine (norm_le_pi_norm _ _).trans_lt ?_
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le (Metric.mem_ball.1 hy1) (by linarith)
    have := hηN hv
    simpa [transpose_mulVec_mulVec hQ] using this
  -- the piece of `Ω` is the region above the graph
  have hpiece : Ω ∩ cyl Q i p' δ (a - η / 2) (a + η / 2) = above Q i g p' δ (a + η / 2) := by
    ext y
    constructor
    · rintro ⟨hyΩ, hyZ⟩
      have hyN : y ∈ Ω ∩ N := ⟨hyΩ, hZN hyZ⟩
      rw [hΩN] at hyN
      exact ⟨hyZ.1, hyN.2, hyZ.2.2⟩
    · rintro ⟨hy1, hy2, hy3⟩
      have hgq := (abs_lt.1 (hgclose _ hy1)).1
      have hyZ : y ∈ cyl Q i p' δ (a - η / 2) (a + η / 2) := ⟨hy1, by linarith, hy3⟩
      have hyN : y ∈ {y ∈ N | g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := ⟨hZN hyZ, hy2⟩
      rw [← hΩN] at hyN
      exact ⟨hyN.1, hyZ⟩
  refine ⟨cyl Q i p' δ (a - η / 2) (a + η / 2), ?_, ?_, hZN, ?_⟩
  · have hc : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
      (continuous_coordsExcept i).comp hQc
    have hh : Continuous fun y : Vec d => (Q *ᵥ y) i := (continuous_apply i).comp hQc
    exact (Metric.isOpen_ball.preimage hc).inter
      ((isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const))
  · refine ⟨?_, ?_, ?_⟩
    · rw [← hp']
      exact Metric.mem_ball_self hδ
    · rw [← ha]
      linarith
    · rw [← ha]
      linarith
  · rw [hpiece]
    refine isPreconnected_above hQ hδ (mid := a + η / 4) (by linarith) (fun q hq => ?_) hp'.symm
    linarith [(abs_lt.1 (hgclose q hq)).2]

/-- **Connected chart pieces**: every boundary point of an open set with `C^{1,γ}` boundary has a
chart whose piece of the set is preconnected. -/
theorem exists_connected_chart {γ : ℝ≥0} {Ω : Set (Vec d)} (hΩ : IsC1GammaOpenSet γ Ω)
    {x : Vec d} (hx : x ∈ frontier Ω) :
    ∃ N : Set (Vec d), x ∈ N ∧ IsC1GammaChartOn γ Ω N ∧ IsPreconnected (Ω ∩ N) := by
  obtain ⟨N, hxN, hch⟩ := hΩ.2 x hx
  obtain ⟨hNo, Q, hQ, i, g, W, hWo, hNW, hg, hΩN⟩ := id hch
  obtain ⟨Z, hZo, hxZ, hZN, hZP⟩ := exists_preconnected_piece hΩ.1 hNo hQ hWo
    hg.1.continuousOn hNW hΩN hx hxN
  exact ⟨Z, hxZ, hch.mono hZo hZN, hZP⟩

/-! ## Components -/

/-- The connected components of `Ω`. -/
def components (Ω : Set (Vec d)) : Set (Set (Vec d)) :=
  {V | ∃ y ∈ Ω, V = connectedComponentIn Ω y}

/-- The boundary of a component of an open set lies in the boundary of the set. -/
theorem frontier_component_subset {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (y : Vec d) :
    frontier (connectedComponentIn Ω y) ⊆ frontier Ω := by
  intro x hx
  have hVo : IsOpen (connectedComponentIn Ω y) := hΩo.connectedComponentIn
  rw [hVo.frontier_eq] at hx
  rw [hΩo.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset Ω y) hx.1, fun hxΩ => hx.2 ?_⟩
  have hWo : IsOpen (connectedComponentIn Ω x) := hΩo.connectedComponentIn
  obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.1 hx.1 _ hWo (mem_connectedComponentIn hxΩ)
  rw [connectedComponentIn_eq hzV, ← connectedComponentIn_eq hzW]
  exact mem_connectedComponentIn hxΩ

/-- A preconnected piece `Ω ∩ N` of a chart at a point of the closure of a component lies in the
component. -/
theorem piece_subset_component {Ω N : Set (Vec d)} {x y : Vec d} (hNo : IsOpen N) (hxN : x ∈ N)
    (hP : IsPreconnected (Ω ∩ N)) (hx : x ∈ closure (connectedComponentIn Ω y)) :
    Ω ∩ N ⊆ connectedComponentIn Ω y := by
  obtain ⟨z, hzN, hzV⟩ := mem_closure_iff.1 hx N hNo hxN
  have hzΩ := connectedComponentIn_subset Ω y hzV
  rw [connectedComponentIn_eq hzV]
  exact hP.subset_connectedComponentIn ⟨hzΩ, hzN⟩ inter_subset_left

/-- **Each component is a `C^{1,γ}` domain**: the chart of `Ω` at a boundary point of the
component `V` has `V ∩ N = Ω ∩ N`, since `Ω ∩ N` is connected and meets `V`. -/
theorem isCkAlphaDomain_component {γ : ℝ≥0} {Ω : Set (Vec d)} (hΩ : IsC1GammaOpenSet γ Ω)
    {y : Vec d} (hy : y ∈ Ω) : IsCkAlphaDomain 1 γ (connectedComponentIn Ω y) := by
  refine ⟨hΩ.1.connectedComponentIn,
    ⟨⟨y, mem_connectedComponentIn hy⟩, isPreconnected_connectedComponentIn⟩, fun x hx => ?_⟩
  obtain ⟨N, hxN, ⟨hNo, Q, hQ, i, g, W, hWo, hNW, hg, hΩN⟩, hP⟩ :=
    exists_connected_chart hΩ (frontier_component_subset hΩ.1 y hx)
  have hsub := piece_subset_component hNo hxN hP (frontier_subset_closure hx)
  refine ⟨N, hNo, hxN, Q, hQ, i, g, W, hWo, hNW, hg, ?_⟩
  rw [← hΩN]
  exact subset_antisymm (inter_subset_inter_left N (connectedComponentIn_subset Ω y))
    fun z hz => ⟨hsub hz, hz.2⟩

/-- The space `ℝ^d` is preconnected. -/
theorem preconnectedSpace_vec : PreconnectedSpace (Vec d) :=
  ⟨convex_univ.isPreconnected⟩

/-- **Finitely many components.** Cover the compact `∂Ω` by finitely many charts with preconnected
pieces; every component has a boundary point, hence contains one of the pieces. -/
theorem finite_components {γ : ℝ≥0} {Ω : Set (Vec d)} (hΩ : IsC1GammaOpenSet γ Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω ≠ univ) : (components Ω).Finite := by
  have := preconnectedSpace_vec (d := d)
  have hK : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hb.closure.subset frontier_subset_closure)
  choose N hxN hch hP using fun (x : Vec d) (hx : x ∈ frontier Ω) => exists_connected_chart hΩ hx
  have hpt : ∀ (x : Vec d) (hx : x ∈ frontier Ω), (Ω ∩ N x hx).Nonempty := fun x hx => by
    obtain ⟨z, hzN, hzΩ⟩ := mem_closure_iff.1 (frontier_subset_closure hx) (N x hx) (hch x hx).1
      (hxN x hx)
    exact ⟨z, hzΩ, hzN⟩
  choose pt hptm using hpt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : frontier Ω => N x.1 x.2)
    (fun x => (hch x.1 x.2).1) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxN x hx⟩
  refine ((t.finite_toSet).image fun x : frontier Ω => connectedComponentIn Ω (pt x.1 x.2)).subset
    ?_
  rintro V ⟨y, hy, rfl⟩
  have hVne : (connectedComponentIn Ω y).Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have hVu : connectedComponentIn Ω y ≠ univ := fun h =>
    hne (eq_univ_of_univ_subset (by rw [← h]; exact connectedComponentIn_subset Ω y))
  obtain ⟨x₀, hx₀⟩ := nonempty_frontier_iff.2 ⟨hVne, hVu⟩
  have hx₀Ω := frontier_component_subset hΩ.1 y hx₀
  obtain ⟨x, hxt, hx₀N⟩ := mem_iUnion₂.1 (ht hx₀Ω)
  have hsub := piece_subset_component (hch x.1 x.2).1 hx₀N (hP x.1 x.2)
    (frontier_subset_closure hx₀)
  refine ⟨x, hxt, ?_⟩
  exact (connectedComponentIn_eq (hsub (hptm x.1 x.2))).symm

/-- **The closures of two components are disjoint unless the components agree.** -/
theorem eq_of_mem_closure_inter {γ : ℝ≥0} {Ω : Set (Vec d)} (hΩ : IsC1GammaOpenSet γ Ω)
    {y₁ y₂ : Vec d} (x : Vec d) (h1 : x ∈ closure (connectedComponentIn Ω y₁))
    (h2 : x ∈ closure (connectedComponentIn Ω y₂)) :
    connectedComponentIn Ω y₁ = connectedComponentIn Ω y₂ := by
  by_cases hxΩ : x ∈ Ω
  · have hWo : IsOpen (connectedComponentIn Ω x) := hΩ.1.connectedComponentIn
    have hW := mem_connectedComponentIn hxΩ
    obtain ⟨z₁, hz₁W, hz₁⟩ := mem_closure_iff.1 h1 _ hWo hW
    obtain ⟨z₂, hz₂W, hz₂⟩ := mem_closure_iff.1 h2 _ hWo hW
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂,
      ← connectedComponentIn_eq hz₁W, ← connectedComponentIn_eq hz₂W]
  · have hxf : x ∈ frontier Ω := by
      rw [hΩ.1.frontier_eq]
      exact ⟨closure_mono (connectedComponentIn_subset Ω y₁) h1, hxΩ⟩
    obtain ⟨N, hxN, hch, hP⟩ := exists_connected_chart hΩ hxf
    have s1 := piece_subset_component hch.1 hxN hP h1
    have s2 := piece_subset_component hch.1 hxN hP h2
    obtain ⟨z, hzN, hzΩ⟩ := mem_closure_iff.1 (frontier_subset_closure hxf) N hch.1 hxN
    rw [connectedComponentIn_eq (s1 ⟨hzΩ, hzN⟩), connectedComponentIn_eq (s2 ⟨hzΩ, hzN⟩)]

/-- **Distinct components are a positive Euclidean distance apart.** -/
theorem exists_gap {γ : ℝ≥0} {Ω : Set (Vec d)} (hΩ : IsC1GammaOpenSet γ Ω)
    (hb : Bornology.IsBounded Ω) {y₁ y₂ : Vec d}
    (hne : connectedComponentIn Ω y₁ ≠ connectedComponentIn Ω y₂) :
    ∃ δ > 0, ∀ a ∈ closure (connectedComponentIn Ω y₁),
      ∀ b ∈ closure (connectedComponentIn Ω y₂), δ ≤ euclideanNorm (a - b) := by
  have hK : IsCompact (closure (connectedComponentIn Ω y₁) ×ˢ
      closure (connectedComponentIn Ω y₂)) :=
    (hb.subset (connectedComponentIn_subset Ω y₁)).isCompact_closure.prod
      (hb.subset (connectedComponentIn_subset Ω y₂)).isCompact_closure
  rcases (closure (connectedComponentIn Ω y₁) ×ˢ
      closure (connectedComponentIn Ω y₂)).eq_empty_or_nonempty with he | hKne
  · refine ⟨1, one_pos, fun a ha b hb' => ?_⟩
    have : (a, b) ∈ closure (connectedComponentIn Ω y₁) ×ˢ
        closure (connectedComponentIn Ω y₂) := ⟨ha, hb'⟩
    rw [he] at this
    simp at this
  · have hc : ContinuousOn (fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2))
        (closure (connectedComponentIn Ω y₁) ×ˢ closure (connectedComponentIn Ω y₂)) :=
      (C1GammaBall.continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)).continuousOn
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKne hc
    refine ⟨euclideanNorm (p.1 - p.2), ?_, fun a ha b hb' => isMinOn_iff.1 hmin (a, b) ⟨ha, hb'⟩⟩
    have hne2 : p.1 - p.2 ≠ 0 := fun h0 => hne (eq_of_mem_closure_inter hΩ p.1 hp.1
      (by rw [sub_eq_zero.1 h0]; exact hp.2))
    exact (norm_pos_iff.2 hne2).trans_le (C1GammaBall.norm_le_euclideanNorm _)

/-! ## The domain `Ũ` -/

/-- Boundaries are local: if `A` and `B` agree on an open `O`, their boundaries agree on `O`. -/
theorem frontier_inter_subset_of_inter_eq {X : Type*} [TopologicalSpace X] {A B O : Set X}
    (hO : IsOpen O) (h : A ∩ O = B ∩ O) : frontier A ∩ O ⊆ frontier B := by
  rintro x ⟨hx, hxO⟩
  have hx' : x ∈ closure A ∧ x ∉ interior A := hx
  show x ∈ closure B ∧ x ∉ interior B
  refine ⟨mem_closure_iff.2 fun o ho hxo => ?_, fun hxi => hx'.2 ?_⟩
  · obtain ⟨z, ⟨hzo, hzO⟩, hzA⟩ := mem_closure_iff.1 hx'.1 (o ∩ O) (ho.inter hO) ⟨hxo, hxO⟩
    have hz : z ∈ B ∩ O := h ▸ (⟨hzA, hzO⟩ : z ∈ A ∩ O)
    exact ⟨z, hzo, hz.1⟩
  · refine interior_maximal (t := interior B ∩ O) (fun z hz => ?_) (isOpen_interior.inter hO)
      ⟨hxi, hxO⟩
    have hz' : z ∈ A ∩ O := h.symm ▸ (⟨interior_subset hz.1, hz.2⟩ : z ∈ B ∩ O)
    exact hz'.1

/-- **The properties of `Ũ`** (union form, ruling Q1):
* `Ũ` is a bounded open set with `C^{1,γ}` boundary;
* `B_{3/4} ∩ U ⊆ Ũ ⊆ B_{7/8} ∩ U` and `B_{3/4} ∩ ∂Ũ = B_{3/4} ∩ ∂U`;
* `Ũ` has finitely many components, each a `C^{1,γ}` domain, and distinct components are a
  positive Euclidean distance apart. -/
def IsUtildeDomain (γ : ℝ≥0) (U Ũ : Set (Vec d)) : Prop :=
  IsC1GammaOpenSet γ Ũ ∧ Bornology.IsBounded Ũ ∧ originBall d (3 / 4) ∩ U ⊆ Ũ ∧
    Ũ ⊆ originBall d (7 / 8) ∩ U ∧
    originBall d (3 / 4) ∩ frontier Ũ = originBall d (3 / 4) ∩ frontier U ∧
    (components Ũ).Finite ∧ (∀ y ∈ Ũ, IsCkAlphaDomain 1 γ (connectedComponentIn Ũ y)) ∧
    ∀ y₁ ∈ Ũ, ∀ y₂ ∈ Ũ, connectedComponentIn Ũ y₁ ≠ connectedComponentIn Ũ y₂ →
      ∃ δ > 0, ∀ a ∈ closure (connectedComponentIn Ũ y₁),
        ∀ b ∈ closure (connectedComponentIn Ũ y₂), δ ≤ euclideanNorm (a - b)

theorem isOpen_originBall (R : ℝ) : IsOpen (originBall d R) :=
  isOpen_lt C1GammaBall.continuous_euclideanNorm continuous_const

/-- **Assembly** (route §2.5 (i), (ii), (v) and §2.6). For a continuous `H` with
* `{H < 0} ⊆ U` (route (f)) and `{H < 0} ⊆ B_{7/8}` (route (i)),
* `H < 0 ⟺ x ∈ U` on `B_{25/32}` (route (ii)),
* a `C^{1,γ}` chart of `{H < 0}` at every boundary point (route (iv), (v)),

the set `Ũ = {H < 0}` has the properties of `IsUtildeDomain`. In the construction, `H` is the
smooth maximum of U6, and the charts come from U7. -/
theorem isUtildeDomain_of_level (hd : 1 ≤ d) {γ : ℝ≥0} {U : Set (Vec d)} {H : Vec d → ℝ}
    (hHc : Continuous H) (hHU : ∀ x, H x < 0 → x ∈ U)
    (hH78 : ∀ x, H x < 0 → euclideanNorm x < 7 / 8)
    (hH34 : ∀ x, euclideanNorm x < 25 / 32 → (H x < 0 ↔ x ∈ U))
    (hchart : ∀ x ∈ frontier {y | H y < 0},
      ∃ N : Set (Vec d), x ∈ N ∧ IsC1GammaChartOn γ {y | H y < 0} N) :
    IsUtildeDomain γ U {y | H y < 0} := by
  have hΩ : IsC1GammaOpenSet γ {y | H y < 0} := ⟨isOpen_lt hHc continuous_const, hchart⟩
  have hb : Bornology.IsBounded {y | H y < 0} :=
    (Metric.isBounded_ball (x := (0 : Vec d)) (r := 7 / 8)).subset fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]
      exact (C1GammaBall.norm_le_euclideanNorm x).trans_lt (hH78 x hx)
  have hne : {y | H y < 0} ≠ univ := by
    intro h
    have h1 : (fun _ : Fin d => (1 : ℝ)) ∈ {y | H y < 0} := by
      rw [h]
      exact mem_univ _
    have h2 := hH78 _ h1
    have hsq : euclideanSq (fun _ : Fin d => (1 : ℝ)) = d := by simp [euclideanSq, dot]
    have h3 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ d by exact_mod_cast hd)
    rw [Real.sqrt_one] at h3
    have h4 : euclideanNorm (fun _ : Fin d => (1 : ℝ)) = Real.sqrt d := by
      rw [euclideanNorm, hsq]
    linarith
  have hO := isOpen_originBall (d := d) (25 / 32)
  have hAO : {y | H y < 0} ∩ originBall d (25 / 32) = U ∩ originBall d (25 / 32) := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      exact ⟨(hH34 x hxO).1 hx, hxO⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨(hH34 x hxO).2 hx, hxO⟩
  have hsub34 : originBall d (3 / 4) ⊆ originBall d (25 / 32) := fun x hx => by
    have hx' : euclideanNorm x < 3 / 4 := hx
    show euclideanNorm x < 25 / 32
    linarith
  refine ⟨hΩ, hb, fun x hx => (hH34 x (hsub34 hx.1)).2 hx.2, fun x hx => ⟨hH78 x hx, hHU x hx⟩,
    ?_, finite_components hΩ hb hne, fun y hy => isCkAlphaDomain_component hΩ hy,
    fun y₁ _ y₂ _ h => exists_gap hΩ hb h⟩
  ext x
  constructor
  · rintro ⟨hx34, hxf⟩
    exact ⟨hx34, frontier_inter_subset_of_inter_eq hO hAO ⟨hxf, hsub34 hx34⟩⟩
  · rintro ⟨hx34, hxf⟩
    exact ⟨hx34, frontier_inter_subset_of_inter_eq hO hAO.symm ⟨hxf, hsub34 hx34⟩⟩

end UtildeDomain

end QSH
