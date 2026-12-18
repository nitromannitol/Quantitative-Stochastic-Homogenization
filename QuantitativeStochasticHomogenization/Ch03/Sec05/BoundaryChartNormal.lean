import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryChart
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz

/-!
# The boundary chart with a horizontal tangent (proof of Lemma 3.29, Step 1)

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Step 1 (pp. 109–110): "Without loss of
generality we may assume that the normal vector to `∂U` at the origin is `e_d`. By the
assumption that `U` is a `C^{1,γ}`-domain, we can find `r_0` small enough so that the boundary of
`U` is the graph `x_d = ψ(x')` ... Clearly `Φ` is invertible, since `∇_T ψ(0) = 0`".

Filled gap: the printed WLOG (p. 109). A chart of Definition B.1 at `0 ∈ ∂U` is a graph
`w_i = γ(w')` in rotated coordinates `w = Qy`, with `∇γ(0) = ℓ` arbitrary. The rotation `R`
taking the normal `m = e_i − ℓ` to `|m| e_i` (a Householder reflection) and the implicit function
theorem in the normal direction give a new chart `(RQ, i, ψ)` with `ψ` of class `C^{1,γ}`,
`ψ(0) = 0` and `∇ψ(0) = 0`:

* `BoundaryChartNormal.exists_implicitGraph`, `BoundaryChartNormal.isCkAlphaOn_graph`: the
  implicit graph `t = ψ(z)` of a function `G(z, t)` with `∂_t G ≥ c > 0` and a Hölder derivative
  on a cylinder (unique zero in `t`, intermediate value theorem; derivative by the implicit
  function theorem
  `HasStrictFDerivAt.implicitFunctionOfProdDomain` at every point and uniqueness);
* `exists_c1HolderChartBall_fderiv_eq_zero`: a `C^{1,γ}` chart ball at `0 ∈ ∂U` whose graph
  function has `∇ψ(0) = 0`;
* `exists_boundaryChart_flatten`: (3.124) and (3.125) for that chart, without the hypothesis
  `∇ψ(0) = 0` of `IsC1HolderChartBall.euclideanNorm_chartFlatten_sub_le` and
  `IsC1HolderChartBall.abs_shearMatrix_sub_one_le`.
-/

open Set Filter Topology
open scoped Matrix NNReal

noncomputable section

namespace QSH

namespace BoundaryChartNormal

/-! ## The implicit graph of a function increasing in the last variable -/

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cylinder `B_κ × (−δ, δ)`. -/
def cyl (κ δ : ℝ) : Set (E × ℝ) := Metric.ball (0 : E) κ ×ˢ Ioo (-δ) δ

variable {G : E × ℝ → ℝ} {DG : E × ℝ → (E × ℝ →L[ℝ] ℝ)} {κ δ c M : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem mem_cyl {z : E} {t : ℝ} : (z, t) ∈ cyl κ δ ↔ z ∈ Metric.ball (0 : E) κ ∧ t ∈ Ioo (-δ) δ :=
  Iff.rfl

omit [CompleteSpace E] in
theorem hasDerivAt_slice (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p) {z : E}
    (hz : z ∈ Metric.ball (0 : E) κ) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => G (z, s)) (DG (z, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (z, s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
  exact (hD (z, t) ⟨hz, ht⟩).comp_hasDerivAt t h1

omit [CompleteSpace E] in
/-- `G` increases at rate at least `c` in the last variable. -/
theorem mul_sub_le_sub (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p)
    (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1)) {z : E} (hz : z ∈ Metric.ball (0 : E) κ) {s t : ℝ}
    (hs : s ∈ Ioo (-δ) δ) (ht : t ∈ Ioo (-δ) δ) (hst : s ≤ t) :
    c * (t - s) ≤ G (z, t) - G (z, s) := by
  have hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun s => G (z, s)) (DG (z, x) (0, 1)) x :=
    fun x hx => hasDerivAt_slice hD hz hx
  refine (convex_Ioo (-δ) δ).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_ s hs t ht hst
  · rw [interior_Ioo]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hd x hx).deriv]
    exact ha _ ⟨hz, hx⟩

omit [CompleteSpace E] in
/-- `G` is `M`-Lipschitz in the first variable. -/
theorem abs_sub_le_of_slice (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p)
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) {t : ℝ}
    (ht : t ∈ Ioo (-δ) δ) {z w : E} (hz : z ∈ Metric.ball (0 : E) κ)
    (hw : w ∈ Metric.ball (0 : E) κ) :
    |G (w, t) - G (z, t)| ≤ M * ‖w - z‖ := by
  have hd : ∀ x ∈ Metric.ball (0 : E) κ, HasFDerivWithinAt (fun x => G (x, t))
      ((DG (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (Metric.ball (0 : E) κ) x :=
    fun x hx => ((hD (x, t) ⟨hx, ht⟩).comp x (hasFDerivAt_prodMk_left x t)).hasFDerivWithinAt
  have := (convex_ball (0 : E) κ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun x hx => hB (x, t) ⟨hx, ht⟩) hz hw
  rwa [Real.norm_eq_abs] at this

omit [CompleteSpace E] in
/-- **The implicit graph, with its radius.** If `G(0, 0) = 0`, `∂_t G ≥ c > 0` and `|∂_z G| ≤ M`
on the cylinder `B_κ × (−δ, δ)`, then on the ball `B_κ'`, `κ' = min κ (c (δ/2) / (M + 1))`, the
zero set of `G` in the cylinder is a graph `t = ψ(z)` and `G > 0` exactly above it. -/
theorem exists_implicitGraph_min (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 < c) (hM : 0 ≤ M)
    (hG0 : G (0, 0) = 0)
    (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p) (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) :
    ∃ ψ : E → ℝ, ∀ z ∈ Metric.ball (0 : E) (min κ (c * (δ / 2) / (M + 1))),
      |ψ z| < δ ∧ G (z, ψ z) = 0 ∧ ∀ t ∈ Ioo (-δ) δ, (0 < G (z, t) ↔ ψ z < t) := by
  set δ₁ := δ / 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁δ : δ₁ < δ := by linarith
  have hmem : ∀ t, |t| ≤ δ₁ → t ∈ Ioo (-δ) δ := fun t ht => by
    rw [abs_le] at ht
    exact ⟨by linarith, by linarith⟩
  classical
  refine ⟨fun z => if h : ∃ t ∈ Icc (-δ₁) δ₁, G (z, t) = 0 then h.choose else 0, ?_⟩
  intro z hz
  have hzκ : z ∈ Metric.ball (0 : E) κ := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz0 : (0 : E) ∈ Metric.ball (0 : E) κ := Metric.mem_ball_self hκ
  have hnz : ‖z‖ < c * δ₁ / (M + 1) := by
    have := (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
    exact this
  have hMz : M * ‖z‖ < c * δ₁ := by
    have h1 : M * ‖z‖ ≤ (M + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
    have h2 : (M + 1) * ‖z‖ < c * δ₁ := by
      rw [lt_div_iff₀ (by linarith)] at hnz
      linarith
    linarith
  have hGz : |G (z, 0) - G (0, 0)| ≤ M * ‖z - 0‖ :=
    abs_sub_le_of_slice hD hB (hmem 0 (by simp [hδ₁0.le])) hz0 hzκ
  rw [hG0, sub_zero, sub_zero] at hGz
  have hm1 := mul_sub_le_sub hD ha hzκ (hmem 0 (by simp [hδ₁0.le])) (hmem δ₁ (by
    rw [abs_of_pos hδ₁0])) hδ₁0.le
  have hm2 := mul_sub_le_sub hD ha hzκ (hmem (-δ₁) (by rw [abs_neg, abs_of_pos hδ₁0]))
    (hmem 0 (by simp [hδ₁0.le])) (by linarith)
  have hpos : 0 < G (z, δ₁) := by
    have := (abs_le.1 hGz).1
    nlinarith
  have hneg : G (z, -δ₁) < 0 := by
    have := (abs_le.1 hGz).2
    nlinarith
  have hcont : ContinuousOn (fun s => G (z, s)) (Icc (-δ₁) δ₁) := fun x hx =>
    (hasDerivAt_slice hD hzκ (hmem x (abs_le.2 hx))).continuousAt.continuousWithinAt
  have hex : ∃ t ∈ Icc (-δ₁) δ₁, G (z, t) = 0 := by
    obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (by linarith : -δ₁ ≤ δ₁) hcont
      ⟨hneg.le, hpos.le⟩
    exact ⟨t, ht, hGt⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨hψI, hψ0⟩ := hex.choose_spec
  set ψz := hex.choose
  have hψmem : ψz ∈ Ioo (-δ) δ := hmem ψz (abs_le.2 hψI)
  refine ⟨(abs_le.2 hψI).trans_lt hδ₁δ, hψ0, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_or_gt t ψz with hle | hlt
    · have := mul_sub_le_sub hD ha hzκ ht hψmem hle
      nlinarith
    · exact hlt
  · have := mul_sub_le_sub hD ha hzκ hψmem ht h.le
    nlinarith

omit [CompleteSpace E] in
/-- **The implicit graph.** If `G(0, 0) = 0`, `∂_t G ≥ c > 0` and `|∂_z G| ≤ M` on the cylinder,
then on a smaller ball `B_κ'` the zero set of `G` in the cylinder is a graph `t = ψ(z)` and
`G > 0` exactly above it. -/
theorem exists_implicitGraph (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 < c) (hM : 0 ≤ M)
    (hG0 : G (0, 0) = 0)
    (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p) (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ κ ∧ ∃ ψ : E → ℝ, ∀ z ∈ Metric.ball (0 : E) κ',
      |ψ z| < δ ∧ G (z, ψ z) = 0 ∧ ∀ t ∈ Ioo (-δ) δ, (0 < G (z, t) ↔ ψ z < t) :=
  ⟨_, lt_min hκ (by positivity), min_le_left _ _, exists_implicitGraph_min hκ hδ hc hM hG0 hD ha hB⟩

omit [CompleteSpace E] in
/-- The graph function is Lipschitz: `|ψ(w) − ψ(z)| ≤ (M / c) |w − z|`. -/
theorem abs_graph_sub_le (hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p)
    (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) (hc : 0 < c)
    {κ' : ℝ} (hκ' : κ' ≤ κ) {ψ : E → ℝ}
    (hψ : ∀ z ∈ Metric.ball (0 : E) κ', |ψ z| < δ ∧ G (z, ψ z) = 0) {z w : E}
    (hz : z ∈ Metric.ball (0 : E) κ') (hw : w ∈ Metric.ball (0 : E) κ') :
    |ψ w - ψ z| ≤ M / c * ‖w - z‖ := by
  have hzκ : z ∈ Metric.ball (0 : E) κ := Metric.ball_subset_ball hκ' hz
  have hwκ : w ∈ Metric.ball (0 : E) κ := Metric.ball_subset_ball hκ' hw
  have hzI : ψ z ∈ Ioo (-δ) δ := abs_lt.1 (hψ z hz).1
  have hwI : ψ w ∈ Ioo (-δ) δ := abs_lt.1 (hψ w hw).1
  have hL := abs_sub_le_of_slice hD hB hzI hzκ hwκ
  rw [(hψ z hz).2] at hL
  have key : c * |ψ w - ψ z| ≤ M * ‖w - z‖ := by
    rcases le_total (ψ z) (ψ w) with h | h
    · have hm := mul_sub_le_sub hD ha hwκ hzI hwI h
      rw [(hψ w hw).2] at hm
      rw [abs_of_nonneg (by linarith)]
      have := (abs_le.1 hL).1
      linarith
    · have hm := mul_sub_le_sub hD ha hwκ hwI hzI h
      rw [(hψ w hw).2] at hm
      rw [abs_of_nonpos (by linarith)]
      have := (abs_le.1 hL).2
      linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- The derivative of the implicit graph: `∇ψ(z) = −(∂_t G)⁻¹ ∂_z G` at `(z, ψ(z))`. -/
def graphDeriv (DG : E × ℝ → (E × ℝ →L[ℝ] ℝ)) (ψ : E → ℝ) (z : E) : E →L[ℝ] ℝ :=
  -(DG (z, ψ z) (0, 1))⁻¹ • (DG (z, ψ z)).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- **The implicit function theorem** at every point of the graph: `ψ` is strictly differentiable
with derivative `graphDeriv`. -/
theorem hasStrictFDerivAt_graph (hDs : ∀ p ∈ cyl κ δ, HasStrictFDerivAt G (DG p) p)
    (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) (hc : 0 < c)
    (hM : 0 ≤ M) {κ' : ℝ} (hκ' : κ' ≤ κ) {ψ : E → ℝ}
    (hψ : ∀ z ∈ Metric.ball (0 : E) κ', |ψ z| < δ ∧ G (z, ψ z) = 0) {z : E}
    (hz : z ∈ Metric.ball (0 : E) κ') :
    HasStrictFDerivAt ψ (graphDeriv DG ψ z) z := by
  have hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p := fun p hp => (hDs p hp).hasFDerivAt
  set p : E × ℝ := (z, ψ z) with hpdef
  have hp : p ∈ cyl κ δ := ⟨Metric.ball_subset_ball hκ' hz, abs_lt.1 (hψ z hz).1⟩
  set a := DG p (0, 1) with hadef
  have ha0 : 0 < a := hc.trans_le (ha p hp)
  set L : ℝ →L[ℝ] ℝ := (DG p).comp (ContinuousLinearMap.inr ℝ E ℝ) with hLdef
  have hLx : ∀ x : ℝ, L x = x * a := fun x => by
    have h := L.map_smul x 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h]
    rfl
  have hinv : L.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse
    (g := a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.ext_ring (by simp [hLx, ha0.ne']))
    (ContinuousLinearMap.ext_ring (by simp [hLx, ha0.ne']))
  have hinvv : ∀ y, L.inverse y = a⁻¹ * y := fun y =>
    hinv.inverse_apply_eq.2 (by rw [hLx]; field_simp)
  have hS := hDs p hp
  have hφ := hS.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hiff := hS.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hlip : LipschitzOnWith (Real.toNNReal (M / c)) ψ (Metric.ball (0 : E) κ') :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hM hc.le)]
      exact abs_graph_sub_le hD ha hB hc hκ' hψ hy hx
  have hcont : ContinuousAt ψ z := hlip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
  have htend : Tendsto (fun w => (w, ψ w)) (𝓝 z) (𝓝 p) :=
    (continuousAt_id.prodMk hcont).tendsto
  have hev : hS.implicitFunctionOfProdDomain hinv =ᶠ[𝓝 z] ψ := by
    filter_upwards [htend.eventually hiff, Metric.isOpen_ball.mem_nhds hz] with w hw hwb
    have hGp : G p = 0 := (hψ z hz).2
    have hGw : G (w, ψ w) = 0 := (hψ w hwb).2
    exact hw.1 (by rw [hGw, hGp])
  have hD' := hφ.congr_of_eventuallyEq hev
  convert hD' using 1
  ext v
  change -(a⁻¹) * DG p (v, 0) = -(L.inverse (DG p (v, 0)))
  rw [hinvv]
  ring

omit [CompleteSpace E] in
/-- **The Hölder bound of the derivative of the graph** from the Hölder bound of `DG`. -/
theorem norm_graphDeriv_sub_le (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) (hc : 0 < c)
    (hM : 0 ≤ M) {K : ℝ} (hK : 0 ≤ K) {α : ℝ≥0}
    (hH : ∀ p ∈ cyl κ δ, ∀ q ∈ cyl κ δ, ‖DG p - DG q‖ ≤ K * ‖p - q‖ ^ (α : ℝ))
    {κ' : ℝ} (hκ' : κ' ≤ κ) {ψ : E → ℝ} (hψ : ∀ z ∈ Metric.ball (0 : E) κ', |ψ z| < δ)
    (hL : ∀ z ∈ Metric.ball (0 : E) κ', ∀ w ∈ Metric.ball (0 : E) κ',
      |ψ w - ψ z| ≤ M / c * ‖w - z‖)
    {z w : E} (hz : z ∈ Metric.ball (0 : E) κ') (hw : w ∈ Metric.ball (0 : E) κ') :
    ‖graphDeriv DG ψ z - graphDeriv DG ψ w‖ ≤
      (c⁻¹ + M / c ^ 2) * (K * (1 + M / c) ^ (α : ℝ)) * ‖z - w‖ ^ (α : ℝ) := by
  set p : E × ℝ := (z, ψ z) with hpdef
  set q : E × ℝ := (w, ψ w) with hqdef
  have hp : p ∈ cyl κ δ := ⟨Metric.ball_subset_ball hκ' hz, abs_lt.1 (hψ z hz)⟩
  have hq : q ∈ cyl κ δ := ⟨Metric.ball_subset_ball hκ' hw, abs_lt.1 (hψ w hw)⟩
  set A := DG p
  set B := DG q
  set a := A (0, 1) with hadef
  set b := B (0, 1) with hbdef
  have ha0 : c ≤ a := ha p hp
  have hb0 : c ≤ b := ha q hq
  have hapos : 0 < a := hc.trans_le ha0
  have hbpos : 0 < b := hc.trans_le hb0
  set Δ := ‖A - B‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hMc : 0 ≤ M / c := div_nonneg hM hc.le
  -- the distance of the graph points
  have hpq : ‖p - q‖ ≤ (1 + M / c) * ‖z - w‖ := by
    rw [norm_prod_le_iff]
    constructor
    · change ‖z - w‖ ≤ _
      nlinarith [norm_nonneg (z - w)]
    · change ‖ψ z - ψ w‖ ≤ _
      rw [Real.norm_eq_abs]
      have := hL w hw z hz
      nlinarith [norm_nonneg (z - w)]
  have hΔle : Δ ≤ K * (1 + M / c) ^ (α : ℝ) * ‖z - w‖ ^ (α : ℝ) := by
    refine (hH p hp q hq).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hpq α.2) hK
  -- the two pieces
  have h01 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hab : |a - b| ≤ Δ := by
    have h := (A - B).le_opNorm ((0 : E), (1 : ℝ))
    rw [h01, mul_one, sub_apply, Real.norm_eq_abs] at h
    exact h
  have hAB : ‖A.comp (ContinuousLinearMap.inl ℝ E ℝ) - B.comp (ContinuousLinearMap.inl ℝ E ℝ)‖
      ≤ Δ := by
    rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ) hΔ0).trans
      (by rw [mul_one])
  have hBn : ‖B.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M := hB q hq
  have hinvab : |a⁻¹ - b⁻¹| ≤ Δ / c ^ 2 := by
    rw [inv_sub_inv hapos.ne' hbpos.ne', abs_div, abs_of_pos (mul_pos hapos hbpos)]
    rw [abs_sub_comm] at hab
    calc |b - a| / (a * b) ≤ Δ / (a * b) :=
          div_le_div_of_nonneg_right hab (mul_pos hapos hbpos).le
      _ ≤ Δ / c ^ 2 := by
          refine div_le_div_of_nonneg_left hΔ0 (by positivity) ?_
          rw [sq]
          exact mul_le_mul ha0 hb0 hc.le hapos.le
  have e : graphDeriv DG ψ z - graphDeriv DG ψ w =
      -(a⁻¹ • (A.comp (ContinuousLinearMap.inl ℝ E ℝ) - B.comp (ContinuousLinearMap.inl ℝ E ℝ)) +
        (a⁻¹ - b⁻¹) • B.comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
    ext v
    simp [graphDeriv]
    ring
  rw [e, norm_neg]
  calc _ ≤ ‖a⁻¹ • (A.comp (ContinuousLinearMap.inl ℝ E ℝ) -
          B.comp (ContinuousLinearMap.inl ℝ E ℝ))‖ +
        ‖(a⁻¹ - b⁻¹) • B.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ := norm_add_le _ _
    _ ≤ c⁻¹ * Δ + Δ / c ^ 2 * M := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hapos)]
        gcongr
    _ = (c⁻¹ + M / c ^ 2) * Δ := by ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hΔle
          (add_nonneg (inv_nonneg.2 hc.le) (div_nonneg hM (sq_nonneg _)))

omit [CompleteSpace E] in
/-- A real `C^{0,α}` bound of `∇ψ` is the Hölder condition of `IsCkAlphaOn 1 α`. -/
theorem holderOnWith_iteratedFDeriv_one {ψ : E → ℝ} {s : Set E} {K : ℝ} (hK : 0 ≤ K) {α : ℝ≥0}
    (h : ∀ z ∈ s, ∀ w ∈ s, ‖fderiv ℝ ψ z - fderiv ℝ ψ w‖ ≤ K * ‖z - w‖ ^ (α : ℝ)) :
    HolderOnWith K.toNNReal α (iteratedFDeriv ℝ 1 ψ) s := by
  intro x hx y hy
  have e : ‖iteratedFDeriv ℝ 1 ψ x - iteratedFDeriv ℝ 1 ψ y‖ =
      ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ := by
    have : iteratedFDeriv ℝ 1 ψ x - iteratedFDeriv ℝ 1 ψ y =
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ ψ x - fderiv ℝ ψ y) := by
      ext m
      simp [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
    rw [this, LinearIsometryEquiv.norm_map]
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, e]
  calc ENNReal.ofReal ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ ENNReal.ofReal (K * ‖x - y‖ ^ (α : ℝ)) :=
        ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = _ := by
        rw [ENNReal.ofReal_mul hK]
        congr 1
        exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.2).symm

/-- **The implicit graph is `C^{1,α}`**, with `∇ψ = graphDeriv` and an explicit Hölder
constant. -/
theorem isCkAlphaOn_graph (hDs : ∀ p ∈ cyl κ δ, HasStrictFDerivAt G (DG p) p)
    (hDc : ContinuousOn DG (cyl κ δ)) (ha : ∀ p ∈ cyl κ δ, c ≤ DG p (0, 1))
    (hB : ∀ p ∈ cyl κ δ, ‖(DG p).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M) (hc : 0 < c)
    (hM : 0 ≤ M) {K : ℝ} (hK : 0 ≤ K) {α : ℝ≥0}
    (hH : ∀ p ∈ cyl κ δ, ∀ q ∈ cyl κ δ, ‖DG p - DG q‖ ≤ K * ‖p - q‖ ^ (α : ℝ))
    {κ' : ℝ} (hκ' : κ' ≤ κ) {ψ : E → ℝ}
    (hψ : ∀ z ∈ Metric.ball (0 : E) κ', |ψ z| < δ ∧ G (z, ψ z) = 0) :
    (∀ z ∈ Metric.ball (0 : E) κ', fderiv ℝ ψ z = graphDeriv DG ψ z) ∧
    (∀ z ∈ Metric.ball (0 : E) κ', ∀ w ∈ Metric.ball (0 : E) κ',
      ‖fderiv ℝ ψ z - fderiv ℝ ψ w‖ ≤
        (c⁻¹ + M / c ^ 2) * (K * (1 + M / c) ^ (α : ℝ)) * ‖z - w‖ ^ (α : ℝ)) ∧
    IsCkAlphaOn 1 α ψ (Metric.ball (0 : E) κ') := by
  have hD : ∀ p ∈ cyl κ δ, HasFDerivAt G (DG p) p := fun p hp => (hDs p hp).hasFDerivAt
  have hψ' : ∀ z ∈ Metric.ball (0 : E) κ', |ψ z| < δ ∧ G (z, ψ z) = 0 := hψ
  have hder : ∀ z ∈ Metric.ball (0 : E) κ', HasStrictFDerivAt ψ (graphDeriv DG ψ z) z :=
    fun z hz => hasStrictFDerivAt_graph hDs ha hB hc hM hκ' hψ' hz
  have hfd : ∀ z ∈ Metric.ball (0 : E) κ', fderiv ℝ ψ z = graphDeriv DG ψ z :=
    fun z hz => (hder z hz).hasFDerivAt.fderiv
  have hL : ∀ z ∈ Metric.ball (0 : E) κ', ∀ w ∈ Metric.ball (0 : E) κ',
      |ψ w - ψ z| ≤ M / c * ‖w - z‖ := fun z hz w hw =>
    abs_graph_sub_le hD ha hB hc hκ' hψ' hz hw
  have hHol : ∀ z ∈ Metric.ball (0 : E) κ', ∀ w ∈ Metric.ball (0 : E) κ',
      ‖fderiv ℝ ψ z - fderiv ℝ ψ w‖ ≤
        (c⁻¹ + M / c ^ 2) * (K * (1 + M / c) ^ (α : ℝ)) * ‖z - w‖ ^ (α : ℝ) :=
    fun z hz w hw => by
      rw [hfd z hz, hfd w hw]
      exact norm_graphDeriv_sub_le ha hB hc hM hK hH hκ' (fun z hz => (hψ z hz).1) hL hz hw
  refine ⟨hfd, hHol, ?_, ?_⟩
  · -- `C¹`: differentiable with continuous derivative
    have hψc : ContinuousOn ψ (Metric.ball (0 : E) κ') := fun z hz =>
      (hder z hz).hasFDerivAt.continuousAt.continuousWithinAt
    have hmaps : MapsTo (fun z => (z, ψ z)) (Metric.ball (0 : E) κ') (cyl κ δ) := fun z hz =>
      ⟨Metric.ball_subset_ball hκ' hz, abs_lt.1 (hψ z hz).1⟩
    have hDGc : ContinuousOn (fun z => DG (z, ψ z)) (Metric.ball (0 : E) κ') :=
      hDc.comp (continuousOn_id.prodMk hψc) hmaps
    have hac : ContinuousOn (fun z => DG (z, ψ z) (0, 1)) (Metric.ball (0 : E) κ') :=
      hDGc.clm_apply continuousOn_const
    have hgc : ContinuousOn (graphDeriv DG ψ) (Metric.ball (0 : E) κ') := by
      refine ((hac.inv₀ fun z hz => (hc.trans_le (ha _ (hmaps hz))).ne').neg.smul ?_)
      exact hDGc.clm_comp continuousOn_const
    have hfc : ContinuousOn (fderiv ℝ ψ) (Metric.ball (0 : E) κ') :=
      hgc.congr fun z hz => hfd z hz
    have := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := ψ)
      Metric.isOpen_ball).2
        ⟨fun z hz => (hder z hz).hasFDerivAt.differentiableAt.differentiableWithinAt,
          by simp, contDiffOn_zero.2 hfc⟩
    simpa using this
  · exact ⟨_, holderOnWith_iteratedFDeriv_one (mul_nonneg
      (add_nonneg (inv_nonneg.2 hc.le) (div_nonneg hM (sq_nonneg _)))
      (mul_nonneg hK (Real.rpow_nonneg (by linarith [div_nonneg hM hc.le]) _))) hHol⟩

end Graph


/-! ## Linear algebra of the normal direction -/

section Normal

variable {d : ℕ}

open ConvexChart

theorem abs_apply_le' (v : Vec d) (j : Fin d) : |v j| ≤ euclideanNorm v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
    (Finset.mem_univ j)

theorem norm_coordsExcept_le (i : Fin d) (v : Vec d) : ‖coordsExcept i v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]; exact abs_apply_le' v j.1

theorem euclideanNorm_mulVec {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (v : Vec d) : euclideanNorm (Q *ᵥ v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq
  rw [dot_mulVec_self ((Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hQ)]

/-- `|v| ≤ d X` when every coordinate of `v` is at most `X`. -/
theorem euclideanNorm_le_card_mul_of_abs_le {v : Vec d} {X : ℝ} (hX : 0 ≤ X) (hv : ∀ j, |v j| ≤ X) :
    euclideanNorm v ≤ d * X := by
  unfold euclideanNorm euclideanSq
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) d
  rw [Real.sqrt_le_left (by positivity)]
  calc dot v v ≤ d * X ^ 2 := dot_le_of_abs_le v hv
    _ ≤ (d * X) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hdd (sq_nonneg X)

theorem abs_embed_le (i : Fin d) (z : {j : Fin d // j ≠ i} → ℝ) (t : ℝ) (j : Fin d) :
    |embed i z t j| ≤ max ‖z‖ |t| := by
  by_cases h : j = i
  · subst h
    rw [embed_apply_self]
    exact le_max_right _ _
  · rw [embed_apply_of_ne _ _ _ h]
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z ⟨j, h⟩ : |z ⟨j, h⟩| ≤ ‖z‖).trans
      (le_max_left _ _)

theorem dot_transpose_mulVec (M : Mat d) (u x : Vec d) : dot u (Mᵀ *ᵥ x) = dot (M *ᵥ u) x := by
  change u ⬝ᵥ (Mᵀ *ᵥ x) = (M *ᵥ u) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **The normal vector** `m = e_i − ℓ` of the graph `w_i = γ(w')` with `∇γ(0) = ℓ`:
`v_i − ℓ(v') = m · v`, and `m_i = 1`. -/
theorem exists_normal (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) :
    ∃ m : Vec d, m i = 1 ∧ ∀ v : Vec d, v i - ℓ (coordsExcept i v) = dot m v := by
  classical
  set φ : Vec d →L[ℝ] ℝ := ℓ.comp (coordsExceptCLM i) with hφ
  set l : Vec d := fun j => φ (fun k => if j = k then 1 else 0) with hl
  have hli : l i = 0 := by
    have : coordsExcept i (fun k : Fin d => if i = k then (1 : ℝ) else 0) = 0 := by
      funext k
      have hk : ¬ (i = k.1) := fun h => k.2 h.symm
      simp [coordsExcept, hk]
    simp only [hl, hφ, ContinuousLinearMap.comp_apply, coordsExceptCLM_apply, this, map_zero]
  refine ⟨Pi.single i 1 - l, by simp [hli], fun v => ?_⟩
  have hsum : ℓ (coordsExcept i v) = ∑ j, v j * l j := by
    have h := LinearMap.pi_apply_eq_sum_univ (φ : Vec d →ₗ[ℝ] ℝ) v
    simpa only [hl, hφ, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      coordsExceptCLM_apply, smul_eq_mul] using h
  rw [hsum]
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The rotation taking the normal to `e_i`**: for `m` with `m_i = 1` there are an orthogonal
`R` and `s ≥ 1` (`s = |m|`) with `R m = s e_i` and `Rᵀ e_i = m / s`. -/
theorem exists_rotation (i : Fin d) {m : Vec d} (hm : m i = 1) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ s : ℝ, 1 ≤ s ∧
      R *ᵥ m = s • (Pi.single i 1 : Vec d) ∧ Rᵀ *ᵥ (Pi.single i 1 : Vec d) = s⁻¹ • m := by
  set s := Real.sqrt (dot m m) with hs
  have hmm : 1 ≤ dot m m := by
    have := Finset.single_le_sum (f := fun k => m k * m k) (fun k _ => mul_self_nonneg (m k))
      (Finset.mem_univ i)
    simp only [hm, mul_one] at this
    exact this
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; exact hmm
  have hs0 : 0 < s := by linarith
  set n : Vec d := s⁻¹ • m with hn
  have hnn : dot (-n) (-n) = 1 := by
    have e : dot (-n) (-n) = s⁻¹ ^ 2 * dot m m := by
      simp only [hn, dot, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, inv_pow, hs, Real.sq_sqrt (by linarith)]
    field_simp
  set R := BallChart.householder (-n + unitVector i)
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := householder_mem_orthogonalGroup _
  have hRn : R *ᵥ n = Pi.single i 1 := by
    have h := BallChart.householder_mulVec_unit i hnn
    rw [Matrix.mulVec_neg, neg_inj] at h
    exact h
  refine ⟨R, hR, s, hs1, ?_, ?_⟩
  · have : m = s • n := by rw [hn, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    rw [this, Matrix.mulVec_smul, hRn]
  · rw [← hRn]
    have h := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hR
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The embedding `(z, t) ↦ (z, t)` of `ℝ^{d−1} × ℝ` into `ℝ^d` (the `i`-th coordinate is `t`),
as a continuous linear map. -/
def embedCLM (i : Fin d) : (({j : Fin d // j ≠ i} → ℝ) × ℝ) →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => embed i p.1 p.2
      map_add' := fun p q => by
        ext j
        by_cases h : j = i
        · subst h; simp [embed_apply_self]
        · simp [embed_apply_of_ne _ _ _ h]
      map_smul' := fun r p => by
        ext j
        by_cases h : j = i
        · subst h; simp [embed_apply_self]
        · simp [embed_apply_of_ne _ _ _ h] }

@[simp] theorem embedCLM_apply (i : Fin d) (p : ({j : Fin d // j ≠ i} → ℝ) × ℝ) :
    embedCLM i p = embed i p.1 p.2 := rfl

theorem embed_zero_one (i : Fin d) : embed i 0 1 = (Pi.single i 1 : Vec d) := by
  ext j
  by_cases h : j = i
  · subst h; simp [embed_apply_self]
  · simp [embed_apply_of_ne _ _ _ h, h]

end Normal

end BoundaryChartNormal

/-- **A radius on which `∇γ` stays within `c` of `∇γ(0)`**, from the continuity of `∇γ`, for a
chart ball at `0`; also `ε > 0`. -/
theorem IsC1HolderChartBall.exists_slope_radius {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    {H ρ ε : ℝ} {Q : Mat d} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U α H 0 ρ Q i γ ε) {c : ℝ} (hc : 0 < c) :
    0 < ε ∧ ∃ η : ℝ, 0 < η ∧ ∀ w ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
      ‖fderiv ℝ γ w - fderiv ℝ γ 0‖ < c := by
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hε : 0 < ε := by
    have h := hch.2.2.1 (show (0 : Vec d) ∈ ball 0 ρ by
      show euclideanNorm (0 - 0) < ρ
      simpa [euclideanNorm, euclideanSq, dot] using hch.1)
    rw [hz0] at h
    exact Metric.pos_of_mem_ball h
  have hγc := hch.2.2.2.1.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  rw [hz0] at hγc
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1
    (hγc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) c hc
  refine ⟨hε, η, hη, fun w hw => ?_⟩
  have h := hηc (Metric.mem_ball.1 hw)
  rwa [dist_eq_norm] at h

/-- **The same radius from the Hölder bound** (uniform form): for `α > 0`, `∇γ` stays within `c`
of `∇γ(0)` on the ball of radius `min ε (c / (H + 1))^{1/α}`, which depends only on `ε`, `H`,
`α` and `c`. -/
theorem IsC1HolderChartBall.slope_lt_of_holder {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    {H ρ ε : ℝ} {Q : Mat d} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U α H 0 ρ Q i γ ε) (hα : 0 < α) (hH0 : 0 ≤ H) {c : ℝ}
    (hc : 0 < c) :
    ∀ w ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) (min ε ((c / (H + 1)) ^ (1 / (α : ℝ)))),
      ‖fderiv ℝ γ w - fderiv ℝ γ 0‖ < c := by
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hHol := hch.2.2.2.2.1
  rw [hz0] at hHol
  intro w hw
  have hwε : w ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε :=
    Metric.ball_subset_ball (min_le_left _ _) hw
  have h0ε : (0 : {k : Fin d // k ≠ i} → ℝ) ∈ Metric.ball 0 ε :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hwε)
  have hw' : ‖w‖ < (c / (H + 1)) ^ (1 / (α : ℝ)) :=
    (mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _)
  have hα' : (0 : ℝ) < α := hα
  have hpow : ‖w‖ ^ (α : ℝ) < c / (H + 1) := by
    have h := Real.rpow_lt_rpow (norm_nonneg w) hw' hα'
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα'.ne', Real.rpow_one] at h
  have h1 := hHol w hwε 0 h0ε
  rw [sub_zero] at h1
  refine h1.trans_lt ?_
  have hH1 : 0 < H + 1 := by linarith
  calc H * ‖w‖ ^ (α : ℝ) ≤ (H + 1) * ‖w‖ ^ (α : ℝ) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg w) (α : ℝ)]
    _ < (H + 1) * (c / (H + 1)) := mul_lt_mul_of_pos_left hpow hH1
    _ = c := by field_simp

open BoundaryChartNormal ConvexChart in
/-- **The chart function in the normal coordinates, with its numbers** (proof of
`exists_c1HolderChartBall_fderiv_eq_zero`). For a chart ball `(Q, i, γ)` at `0 ∈ ∂U` with
`γ(0) = 0`, `|∇γ(0)| ≤ L` and `|∇γ − ∇γ(0)| < 1/2` on `B_η`, the rotation `R` taking the normal
`e_i − ∇γ(0)` to a multiple of `e_i` and the function `G(z', t) = (Rᵀ(z', t))_i − γ((Rᵀ(z', t))')`
satisfy on the cylinder `B_r × (−r, r)`, `r = min ε η / (d + 1)`, the hypotheses of
`BoundaryChartNormal.exists_implicitGraph` and `BoundaryChartNormal.isCkAlphaOn_graph`, with
`∂_t G ≥ 1/2`, `|∂_{z'} G| ≤ Mb = d + (L + 1) d`, `[DG]_{C^{0,α}} ≤ K = H d d^α`, `G(0, 0) = 0`,
`∂_{z'} G(0, 0) = 0`, and `G((RQy)', (RQy)_i) = (Qy)_i − γ((Qy)')`. -/
theorem exists_chartFunction_of_slope {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)} {H ρ ε : ℝ} {Q : Mat d}
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U α H 0 ρ Q i γ ε) (hH0 : 0 ≤ H) (hγ0 : γ 0 = 0) {L η : ℝ}
    (hℓL : ‖fderiv ℝ γ 0‖ ≤ L) (hη : 0 < η)
    (hηc : ∀ w ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
      ‖fderiv ℝ γ w - fderiv ℝ γ 0‖ < 1 / 2) :
    ∃ (R : Mat d) (r Mb K : ℝ) (G : ({k : Fin d // k ≠ i} → ℝ) × ℝ → ℝ)
      (DG : ({k : Fin d // k ≠ i} → ℝ) × ℝ → ((({k : Fin d // k ≠ i} → ℝ) × ℝ) →L[ℝ] ℝ)),
      R ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ 0 < r ∧ 0 ≤ Mb ∧ 0 ≤ K ∧
      (∀ p ∈ cyl r r, HasStrictFDerivAt G (DG p) p) ∧ ContinuousOn DG (cyl r r) ∧
      (∀ p ∈ cyl r r, 1 / 2 ≤ DG p (0, 1)) ∧
      (∀ p ∈ cyl r r,
        ‖(DG p).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ)‖ ≤ Mb) ∧
      (∀ p ∈ cyl r r, ∀ q ∈ cyl r r, ‖DG p - DG q‖ ≤ K * ‖p - q‖ ^ (α : ℝ)) ∧
      G (0, 0) = 0 ∧
      (DG (0, 0)).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ) = 0 ∧
      (∀ y : Vec d, G (coordsExcept i ((R * Q) *ᵥ y), ((R * Q) *ᵥ y) i) =
        (Q *ᵥ y) i - γ (coordsExcept i (Q *ᵥ y))) ∧
      r = min ε η / (d + 1) ∧ Mb = d + (L + 1) * d ∧ K = H * d * (d : ℝ) ^ (α : ℝ) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hℓL
  have hz0 : ∀ M : Mat d, coordsExcept i (M *ᵥ (0 : Vec d)) = 0 := fun M => by
    rw [Matrix.mulVec_zero]; rfl
  obtain ⟨hρ, -, hmapsQ, hγ, hHolγ, -⟩ := hch
  rw [hz0] at hmapsQ hγ hHolγ
  have h0ρ : (0 : Vec d) ∈ ball 0 ρ := by
    show euclideanNorm (0 - 0) < ρ
    simpa [euclideanNorm, euclideanSq, dot] using hρ
  have hε : 0 < ε := by
    have h : coordsExcept i (Q *ᵥ 0) ∈ Metric.ball 0 ε := hmapsQ h0ρ
    rw [hz0] at h
    exact Metric.pos_of_mem_ball h
  set ℓ := fderiv ℝ γ 0 with hℓ
  obtain ⟨m, hmi, hm⟩ := exists_normal i ℓ
  obtain ⟨R, hR, s, hs1, hRm, hRe⟩ := exists_rotation i hmi
  have hRR : ∀ v, Rᵀ *ᵥ (R *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hR,
      Matrix.one_mulVec]
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).1 hR
  -- continuity of `∇γ` at `0`
  have hγc : ContinuousOn (fderiv ℝ γ) (Metric.ball 0 ε) :=
    hγ.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  set r := min ε η / (d + 1) with hrdef
  have hmin : 0 < min ε η := lt_min hε hη
  have hr : 0 < r := by positivity
  have hdr : (d : ℝ) * r < min ε η := by
    rw [hrdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  -- the linear maps
  obtain ⟨A, hA⟩ : ∃ A : (({k : Fin d // k ≠ i} → ℝ) × ℝ) →L[ℝ] Vec d,
      ∀ p, A p = Rᵀ *ᵥ embed i p.1 p.2 :=
    ⟨(LinearMap.toContinuousLinearMap (Matrix.toLin' Rᵀ)).comp (embedCLM i), fun p => by
      simp [Matrix.toLin'_apply]⟩
  obtain ⟨π', hπ'⟩ : ∃ π' : (({k : Fin d // k ≠ i} → ℝ) × ℝ) →L[ℝ]
      ({k : Fin d // k ≠ i} → ℝ), ∀ p, π' p = coordsExcept i (A p) :=
    ⟨(coordsExceptCLM i).comp A, fun p => by simp [coordsExceptCLM_apply]⟩
  have hAn : ∀ p ∈ cyl r r, ‖π' p‖ < min ε η := fun p hp => by
    rw [hπ']
    refine (norm_coordsExcept_le i _).trans_lt ?_
    rw [hA, euclideanNorm_mulVec hRt]
    have h1 : ‖p.1‖ < r := mem_ball_zero_iff.1 hp.1
    have h2 : |p.2| < r := abs_lt.2 hp.2
    have hmax : max ‖p.1‖ |p.2| ≤ r := max_le h1.le h2.le
    refine (euclideanNorm_le_card_mul_of_abs_le (le_max_of_le_right (abs_nonneg _))
      (abs_embed_le i p.1 p.2)).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg d)).trans_lt hdr
  have hwball : ∀ p ∈ cyl r r, π' p ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε :=
    fun p hp => mem_ball_zero_iff.2 ((hAn p hp).trans_le (min_le_left _ _))
  have hwη : ∀ p ∈ cyl r r, ‖fderiv ℝ γ (π' p) - ℓ‖ < 1 / 2 := fun p hp =>
    hηc (π' p) (mem_ball_zero_iff.2 ((hAn p hp).trans_le (min_le_right _ _)))
  -- the norms of the linear maps
  have hAp : ∀ p : ({k : Fin d // k ≠ i} → ℝ) × ℝ, euclideanNorm (A p) ≤ d * ‖p‖ := fun p => by
    rw [hA, euclideanNorm_mulVec hRt]
    refine euclideanNorm_le_card_mul_of_abs_le (norm_nonneg p)
      fun j => (abs_embed_le i p.1 p.2 j).trans ?_
    exact max_le (norm_fst_le p) (by rw [← Real.norm_eq_abs]; exact norm_snd_le p)
  have hπ'n : ‖π'‖ ≤ d := π'.opNorm_le_bound (Nat.cast_nonneg d) fun p => by
    rw [hπ']; exact (norm_coordsExcept_le i _).trans (hAp p)
  have hAin : ‖(ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp A‖ ≤ d :=
    ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun p => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Real.norm_eq_abs]
      exact (abs_apply_le' _ i).trans (hAp p)
  -- the function `G` and its derivative
  obtain ⟨G, hG⟩ : ∃ G : ({k : Fin d // k ≠ i} → ℝ) × ℝ → ℝ, ∀ p, G p = A p i - γ (π' p) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ DG : ({k : Fin d // k ≠ i} → ℝ) × ℝ →
      ((({k : Fin d // k ≠ i} → ℝ) × ℝ) →L[ℝ] ℝ),
      ∀ p, DG p = (ContinuousLinearMap.proj i).comp A - (fderiv ℝ γ (π' p)).comp π' :=
    ⟨_, fun _ => rfl⟩
  have hDGv : ∀ p v, DG p v = A v i - fderiv ℝ γ (π' p) (π' v) := fun p v => by
    rw [hDG]; rfl
  have hDs : ∀ p ∈ cyl r r, HasStrictFDerivAt G (DG p) p := fun p hp => by
    have hγs : HasStrictFDerivAt γ (fderiv ℝ γ (π' p)) (π' p) :=
      (hγ.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hwball p hp))).hasStrictFDerivAt one_ne_zero
    have h1 := ((ContinuousLinearMap.proj i).comp A).hasStrictFDerivAt (x := p)
    have h2 := hγs.comp p π'.hasStrictFDerivAt
    have hGe : G = fun q => ((ContinuousLinearMap.proj i).comp A) q - (γ ∘ π') q :=
      funext fun q => by rw [hG]; rfl
    rw [hGe, hDG]
    exact h1.sub h2
  -- `∂_t G ≥ 1/2`
  have hA01 : A (0, 1) = s⁻¹ • m := by rw [hA, embed_zero_one, hRe]
  have hdotmn : dot m (s⁻¹ • m) = s := by
    rw [← hRe, dot_transpose_mulVec, hRm]
    simp [dot, Pi.single_apply]
  have hn1 : ‖π' (0, 1)‖ ≤ 1 := by
    rw [hπ']
    refine (norm_coordsExcept_le i _).trans (le_of_eq ?_)
    rw [hA, euclideanNorm_mulVec hRt, embed_zero_one]
    simp [euclideanNorm, euclideanSq, dot, Pi.single_apply]
  have ha : ∀ p ∈ cyl r r, 1 / 2 ≤ DG p (0, 1) := fun p hp => by
    rw [hDGv]
    have e : A (0, 1) i - fderiv ℝ γ (π' p) (π' (0, 1)) =
        (A (0, 1) i - ℓ (coordsExcept i (A (0, 1)))) - (fderiv ℝ γ (π' p) - ℓ) (π' (0, 1)) := by
      rw [sub_apply, hπ' (0, 1)]
      ring
    rw [e, hm, hA01, hdotmn]
    have hb : |(fderiv ℝ γ (π' p) - ℓ) (π' (0, 1))| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ γ (π' p) - ℓ).le_opNorm _).trans ?_
      calc ‖fderiv ℝ γ (π' p) - ℓ‖ * ‖π' (0, 1)‖ ≤ 1 / 2 * 1 :=
            mul_le_mul (hwη p hp).le hn1 (norm_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
    have := (abs_le.1 hb).2
    linarith
  -- `|∂_z G| ≤ M`
  set Mb := (d : ℝ) + (L + 1) * d with hMb
  have hMb0 : 0 ≤ Mb := add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hB : ∀ p ∈ cyl r r,
      ‖(DG p).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ)‖ ≤ Mb :=
    fun p hp => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
        (norm_nonneg _)).trans ?_
      rw [mul_one, hDG]
      refine (norm_sub_le _ _).trans (add_le_add hAin ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ?_ hπ'n (norm_nonneg _) (by linarith))
      have h := norm_le_norm_add_norm_sub' (fderiv ℝ γ (π' p)) ℓ
      linarith [hwη p hp]
  -- Hölder bound of `DG`
  set K := H * d * (d : ℝ) ^ (α : ℝ) with hKdef
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg hH0 (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hH : ∀ p ∈ cyl r r, ∀ q ∈ cyl r r, ‖DG p - DG q‖ ≤ K * ‖p - q‖ ^ (α : ℝ) :=
    fun p hp q hq => by
      have e : DG p - DG q = (fderiv ℝ γ (π' q) - fderiv ℝ γ (π' p)).comp π' := by
        rw [hDG, hDG, ContinuousLinearMap.sub_comp]
        abel
      rw [e]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hHolγ _ (hwball q hq) _ (hwball p hp)
      have h2 : ‖π' q - π' p‖ ≤ ‖π'‖ * ‖p - q‖ := by
        rw [← map_sub, ← neg_sub p q, map_neg, norm_neg]
        exact π'.le_opNorm _
      calc ‖fderiv ℝ γ (π' q) - fderiv ℝ γ (π' p)‖ * ‖π'‖
          ≤ H * (‖π'‖ * ‖p - q‖) ^ (α : ℝ) * ‖π'‖ := by
            refine mul_le_mul_of_nonneg_right (h1.trans ?_) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) h2 α.2) hH0
        _ ≤ H * ((d : ℝ) * ‖p - q‖) ^ (α : ℝ) * d :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right hπ'n (norm_nonneg _)) α.2) hH0) hπ'n (norm_nonneg _)
              (mul_nonneg hH0 (Real.rpow_nonneg (by positivity) _))
        _ = K * ‖p - q‖ ^ (α : ℝ) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _), hKdef]
            ring
  -- continuity of `DG`
  have hDc : ContinuousOn DG (cyl r r) := by
    have hfc : ContinuousOn (fun p => fderiv ℝ γ (π' p)) (cyl r r) :=
      hγc.comp π'.continuous.continuousOn fun p hp => hwball p hp
    have : DG = fun p => (ContinuousLinearMap.proj i).comp A - (fderiv ℝ γ (π' p)).comp π' :=
      funext hDG
    rw [this]
    exact continuousOn_const.sub (hfc.clm_comp continuousOn_const)
  have hG0 : G (0, 0) = 0 := by
    rw [hG, hπ', Prod.mk_zero_zero, map_zero]
    rw [show coordsExcept i (0 : Vec d) = 0 from rfl, hγ0, Pi.zero_apply, sub_zero]
  have hDG00 : (DG (0, 0)).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ) = 0 := by
    ext v
    have hp0 : π' (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hDGv, hp0, ← hℓ,
      hπ' (v, 0), hm, hA, dot_transpose_mulVec, hRm]
    simp [dot, Pi.single_apply, embed_apply_self]
  have hGy : ∀ y : Vec d, G (coordsExcept i ((R * Q) *ᵥ y), ((R * Q) *ᵥ y) i) =
      (Q *ᵥ y) i - γ (coordsExcept i (Q *ᵥ y)) := fun y => by
    have hAz : A (coordsExcept i ((R * Q) *ᵥ y), ((R * Q) *ᵥ y) i) = Q *ᵥ y := by
      rw [hA]
      simp only
      rw [embed_coordsExcept, ← Matrix.mulVec_mulVec, hRR]
    rw [hG, hπ', hAz]
  exact ⟨R, r, Mb, K, G, DG, hR, hr, hMb0, hK0, hDs, hDc, ha, hB, hH, hG0, hDG00, hGy, rfl, rfl,
    rfl⟩

open BoundaryChartNormal ConvexChart in
/-- **The chart function in the normal coordinates** (proof of
`exists_c1HolderChartBall_fderiv_eq_zero`). For a chart ball `(Q, i, γ)` at `0 ∈ ∂U` with
`γ(0) = 0`, the rotation `R` taking the normal `e_i − ∇γ(0)` to a multiple of `e_i` and the
function `G(z', t) = (Rᵀ(z', t))_i − γ((Rᵀ(z', t))')` satisfy on a cylinder `B_r × (−r, r)` the
hypotheses of `BoundaryChartNormal.exists_implicitGraph` and
`BoundaryChartNormal.isCkAlphaOn_graph`, with
`∂_t G ≥ 1/2`, `G(0, 0) = 0`, `∂_{z'} G(0, 0) = 0`, and `G((RQy)', (RQy)_i) = (Qy)_i − γ((Qy)')`. -/
theorem exists_chartFunction {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)} {H ρ ε : ℝ} {Q : Mat d}
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U α H 0 ρ Q i γ ε) (hH0 : 0 ≤ H) (hγ0 : γ 0 = 0) :
    ∃ (R : Mat d) (r Mb K : ℝ) (G : ({k : Fin d // k ≠ i} → ℝ) × ℝ → ℝ)
      (DG : ({k : Fin d // k ≠ i} → ℝ) × ℝ → ((({k : Fin d // k ≠ i} → ℝ) × ℝ) →L[ℝ] ℝ)),
      R ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ 0 < r ∧ 0 ≤ Mb ∧ 0 ≤ K ∧
      (∀ p ∈ cyl r r, HasStrictFDerivAt G (DG p) p) ∧ ContinuousOn DG (cyl r r) ∧
      (∀ p ∈ cyl r r, 1 / 2 ≤ DG p (0, 1)) ∧
      (∀ p ∈ cyl r r,
        ‖(DG p).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ)‖ ≤ Mb) ∧
      (∀ p ∈ cyl r r, ∀ q ∈ cyl r r, ‖DG p - DG q‖ ≤ K * ‖p - q‖ ^ (α : ℝ)) ∧
      G (0, 0) = 0 ∧
      (DG (0, 0)).comp (ContinuousLinearMap.inl ℝ ({k : Fin d // k ≠ i} → ℝ) ℝ) = 0 ∧
      ∀ y : Vec d, G (coordsExcept i ((R * Q) *ᵥ y), ((R * Q) *ᵥ y) i) =
        (Q *ᵥ y) i - γ (coordsExcept i (Q *ᵥ y)) := by
  obtain ⟨-, η, hη, hηc⟩ := hch.exists_slope_radius (c := 1 / 2) (by norm_num)
  obtain ⟨R, r, Mb, K, G, DG, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    exists_chartFunction_of_slope hch hH0 hγ0 le_rfl hη hηc
  exact ⟨R, r, Mb, K, G, DG, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

open BoundaryChartNormal ConvexChart in
/-- **The boundary chart with a horizontal tangent, with its numbers** (uniform form of
`exists_c1HolderChartBall_fderiv_eq_zero`). For numbers `L, H ≥ 0`, `ε, η > 0` there are
`H' ≥ 0` and `κ > 0` such that every chart ball `(Q, i, γ)` at `0 ∈ ∂U` with these `H, ε`,
`|∇γ(0)| ≤ L` and `|∇γ − ∇γ(0)| < 1/2` on `B_η` gives a chart ball `(Q', i, ψ)` with Hölder
constant `H'`, radius `min ρ κ`, horizontal radius `κ` and `∇ψ(0) = 0`. The construction is that
of `exists_c1HolderChartBall_fderiv_eq_zero`; its radii are `r = min ε η / (d + 1)` (the cylinder
of `exists_chartFunction_of_slope`) and `κ = min r (r / 4 / (Mb + 1))` (the graph of
`BoundaryChartNormal.exists_implicitGraph_min`). -/
theorem exists_c1HolderChartBall_fderiv_eq_zero_of_slope (d : ℕ) (α : ℝ≥0) {L H ε η : ℝ}
    (hL : 0 ≤ L) (hH0 : 0 ≤ H) (hε : 0 < ε) (hη : 0 < η) :
    ∃ H' κ : ℝ, 0 ≤ H' ∧ 0 < κ ∧ ∀ {U : Set (Vec d)} {ρ : ℝ} {Q : Mat d} {i : Fin d}
      {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}, IsOpen U → (0 : Vec d) ∈ frontier U →
      IsC1HolderChartBall U α H 0 ρ Q i γ ε → ‖fderiv ℝ γ 0‖ ≤ L →
      (∀ w ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
        ‖fderiv ℝ γ w - fderiv ℝ γ 0‖ < 1 / 2) →
      ∃ (Q' : Mat d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
        IsC1HolderChartBall U α H' 0 (min ρ κ) Q' i ψ κ ∧ fderiv ℝ ψ 0 = 0 := by
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min ε η / (d + 1) := ⟨_, rfl⟩
  obtain ⟨Mb, hMbdef⟩ : ∃ Mb : ℝ, Mb = d + (L + 1) * d := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = H * d * (d : ℝ) ^ (α : ℝ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact div_pos (lt_min hε hη) (by positivity)
  have hMb0 : 0 ≤ Mb := by
    rw [hMbdef]; exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (mul_nonneg hH0 (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hκ0 : 0 < 1 / 2 * (r / 2) / (Mb + 1) :=
    div_pos (mul_pos (by norm_num) (half_pos hr)) (by linarith)
  refine ⟨((1 / 2 : ℝ)⁻¹ + Mb / (1 / 2) ^ 2) * (K * (1 + Mb / (1 / 2)) ^ (α : ℝ)),
    min r (1 / 2 * (r / 2) / (Mb + 1)), ?_, lt_min hr hκ0, ?_⟩
  · exact mul_nonneg (add_nonneg (inv_nonneg.2 (by norm_num)) (div_nonneg hMb0 (sq_nonneg _)))
      (mul_nonneg hK0 (Real.rpow_nonneg (by linarith [div_nonneg hMb0 (by norm_num :
        (0 : ℝ) ≤ 1 / 2)]) _))
  intro U ρ Q i γ hUo h0 hch hℓL hηc
  have hz0 : ∀ M : Mat d, coordsExcept i (M *ᵥ (0 : Vec d)) = 0 := fun M => by
    rw [Matrix.mulVec_zero]; rfl
  have hγ0 : γ 0 = 0 := by
    have h := hch.apply_eq hUo h0
    rwa [hz0, Matrix.mulVec_zero, Pi.zero_apply] at h
  obtain ⟨R, r', Mb', K', G, DG, hR, -, -, -, hDs, hDc, ha, hB, hH, hG0, hDG00, hGy, e1, e2, e3⟩ :=
    exists_chartFunction_of_slope hch hH0 hγ0 hℓL hη hηc
  rw [← hrdef] at e1
  rw [← hMbdef] at e2
  rw [← hKdef] at e3
  subst r' Mb' K'
  obtain ⟨hρ, hQ, -, -, -, hset⟩ := hch
  -- the graph
  obtain ⟨ψ, hψ⟩ := exists_implicitGraph_min hr hr (by norm_num : (0 : ℝ) < 1 / 2) hMb0 hG0
    (fun p hp => (hDs p hp).hasFDerivAt) ha hB
  set κ' := min r (1 / 2 * (r / 2) / (Mb + 1)) with hκ'def
  have hκ' : 0 < κ' := lt_min hr hκ0
  have hκ'r : κ' ≤ r := min_le_left _ _
  obtain ⟨hfd, hHolψ, hCk⟩ := isCkAlphaOn_graph hDs hDc ha hB (by norm_num) hMb0 hK0 hH hκ'r
    (fun z hz => ⟨(hψ z hz).1, (hψ z hz).2.1⟩)
  have h0κ : (0 : {k : Fin d // k ≠ i} → ℝ) ∈ Metric.ball 0 κ' := Metric.mem_ball_self hκ'
  have hψ00 : ψ 0 = 0 := by
    obtain ⟨hψa, hψG, hψiff⟩ := hψ 0 h0κ
    have hI : ψ 0 ∈ Ioo (-r) r := abs_lt.1 hψa
    have h0I : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
    rcases lt_trichotomy (ψ 0) 0 with h | h | h
    · exact absurd ((hψiff 0 h0I).2 h) (by rw [hG0]; exact lt_irrefl 0)
    · exact h
    · have := mul_sub_le_sub (fun p hp => (hDs p hp).hasFDerivAt) ha (Metric.mem_ball_self hr)
        h0I hI h.le
      rw [hψG, hG0] at this
      nlinarith
  have hd0 : fderiv ℝ ψ 0 = 0 := by
    rw [hfd 0 h0κ, graphDeriv, hψ00]
    rw [hDG00, smul_zero]
  -- the chart ball
  have hz0' := hz0 (R * Q)
  have hball' : ∀ y ∈ ball (0 : Vec d) (min ρ κ'), euclideanNorm ((R * Q) *ᵥ y) < κ' :=
    fun y hy => by
      rw [euclideanNorm_mulVec (mul_mem hR hQ)]
      have : euclideanNorm (y - 0) < min ρ κ' := hy
      rw [sub_zero] at this
      exact this.trans_le (min_le_right _ _)
  have key : ∀ y ∈ ball (0 : Vec d) (min ρ κ'),
      (y ∈ U ↔ ψ (coordsExcept i ((R * Q) *ᵥ y)) < ((R * Q) *ᵥ y) i) := fun y hy => by
    have hyρ : y ∈ ball (0 : Vec d) ρ := by
      have : euclideanNorm (y - 0) < min ρ κ' := hy
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hz' : coordsExcept i ((R * Q) *ᵥ y) ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) κ' :=
      mem_ball_zero_iff.2 ((norm_coordsExcept_le i _).trans_lt (hball' y hy))
    have hzi : ((R * Q) *ᵥ y) i ∈ Ioo (-r) r := by
      have h := (abs_apply_le' ((R * Q) *ᵥ y) i).trans_lt ((hball' y hy).trans_le hκ'r)
      exact abs_lt.1 h
    have hUy := Set.ext_iff.1 hset y
    simp only [mem_inter_iff] at hUy
    rw [← (hψ _ hz').2.2 _ hzi, hGy y, sub_pos]
    constructor
    · intro hyU
      exact (hUy.1 ⟨hyU, hyρ⟩).2
    · intro hlt
      exact (hUy.2 ⟨hyρ, hlt⟩).1
  refine ⟨R * Q, ψ, ⟨lt_min hρ hκ', mul_mem hR hQ, ?_, ?_, ?_, ?_⟩, hd0⟩
  · rw [hz0']
    intro y hy
    exact mem_ball_zero_iff.2 ((norm_coordsExcept_le i _).trans_lt (hball' y hy))
  · rw [hz0']; exact hCk
  · rw [hz0']; exact hHolψ
  · ext y
    constructor
    · rintro ⟨hyU, hyb⟩
      exact ⟨hyb, (key y hyb).1 hyU⟩
    · rintro ⟨hyb, hlt⟩
      exact ⟨(key y hyb).2 hlt, hyb⟩


open BoundaryChartNormal ConvexChart in
/-- **The boundary chart with a horizontal tangent** (proof of Lemma 3.29, Step 1). At a boundary
point `0` of a `C^{1,α}` domain there is a `C^{1,α}` chart ball `(Q, i, ψ)` whose graph function
has `∇ψ(0) = 0`, i.e. the normal to `∂U` at `0` is the `i`-th direction of the chart
coordinates.

Filled gap: the printed WLOG (p. 109). Starting from any chart `(Q, i, γ)` of
Definition B.1 with `∇γ(0) = ℓ`, the Householder rotation `R` with `R(e_i − ℓ) = |e_i − ℓ| e_i`
gives the coordinates `z = RQy`; in them `U = {G(z', z_i) > 0}` with
`G(z', t) = (Rᵀ(z', t))_i − γ((Rᵀ(z', t))')`, `∂_t G(0) = |e_i − ℓ| ≥ 1` and `∂_{z'} G(0) = 0`,
and the implicit function theorem gives `ψ` with `G(z', ψ(z')) = 0`. -/
theorem exists_c1HolderChartBall_fderiv_eq_zero {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 α U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ (H ρ ε : ℝ) (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
      0 ≤ H ∧ IsC1HolderChartBall U α H 0 ρ Q i ψ ε ∧ fderiv ℝ ψ 0 = 0 := by
  obtain ⟨H, ρ, ε, Q, i, γ, hH0, hch⟩ := exists_c1HolderChartBall hU h0
  obtain ⟨hε, η, hη, hηc⟩ := hch.exists_slope_radius (c := 1 / 2) (by norm_num)
  obtain ⟨H', κ, hH', -, hall⟩ := exists_c1HolderChartBall_fderiv_eq_zero_of_slope d α
    (norm_nonneg (fderiv ℝ γ 0)) hH0 hε hη
  obtain ⟨Q', ψ, hch', hD⟩ := hall hU.1 h0 hch le_rfl hηc
  exact ⟨H', min ρ κ, κ, Q', i, ψ, hH', hch', hD⟩

/-- **(3.124) and (3.125) at a boundary point** of a `C^{1,α}` domain, for the chart with a
horizontal tangent: for `r ≤ ρ` and `y ∈ B_r`, `|Φ(y) − Qy| ≤ H r^{1+α}` and every entry of
`S(Qy) − Id` is at most `H r^α`, where `Φ = chartFlatten Q i ψ` and `DΦ(y) = S(Qy) Q`. -/
theorem exists_boundaryChart_flatten {d : ℕ} {α : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 α U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ (H ρ ε : ℝ) (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
      0 ≤ H ∧ IsC1HolderChartBall U α H 0 ρ Q i ψ ε ∧ fderiv ℝ ψ 0 = 0 ∧
      (∀ r ≤ ρ, ∀ y ∈ ball (0 : Vec d) r,
        euclideanNorm (chartFlatten Q i ψ y - Q *ᵥ y) ≤ H * r ^ (1 + (α : ℝ))) ∧
      (∀ r ≤ ρ, ∀ y ∈ ball (0 : Vec d) r, ∀ a b,
        |shearMatrix i (fun z => -ψ z) (Q *ᵥ y) a b - (1 : Mat d) a b| ≤ H * r ^ (α : ℝ)) := by
  obtain ⟨H, ρ, ε, Q, i, ψ, hH0, hch, hD⟩ := exists_c1HolderChartBall_fderiv_eq_zero hU h0
  exact ⟨H, ρ, ε, Q, i, ψ, hH0, hch, hD,
    fun r hr y hy => hch.euclideanNorm_chartFlatten_sub_le hH0 hU.1 h0 hD hr hy,
    fun r hr y hy a b => hch.abs_shearMatrix_sub_one_le hH0 hD hr hy a b⟩

end QSH
