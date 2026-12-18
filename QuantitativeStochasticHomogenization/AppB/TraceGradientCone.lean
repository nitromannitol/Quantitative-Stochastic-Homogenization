import QuantitativeStochasticHomogenization.AppB.TraceConeCubes
import QuantitativeStochasticHomogenization.AppB.PolynomialCorrection
import QuantitativeStochasticHomogenization.AppB.LipschitzParallelSets
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# The Poincaré inequality on convex sets in the cones of the Lipschitz charts

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.15 at `α = 1` (no printed proof; the argument
is the reconstruction described in `AppB/TraceConeCubes.lean`). Averages of `f` over two sets
`A, B` in one cone over a boundary point are compared through the Poincaré inequality on the
convex hull of `A ∪ B`.

* `eLpNorm_sub_setAverage_le_gradient_of_convex`: on a bounded open convex `Ω` of Euclidean
  diameter at most `D`, `‖g - (g)_Ω‖_{L^p(Ω)} ≤ 2^d D ‖∇g‖_{L^p(Ω)}` (the library inequality
  `PDE.meanZeroPoincare_on_boundedConvexDomain_unnormalized`);
* `enorm_setAverage_sub_le_gradient_of_convex`:
  `|(f)_E - (f)_Ω| ≤ |E|^{-1/p} 2^d D ‖∇f‖_{L^p(Ω)}` for `E ⊆ Ω ⊆ U`, and `enorm_setAverage_sub_setAverage_le_of_convex` for two sets `A, B ⊆ Ω`;
* `chartConeAt`: the cone `{w : L |(Q(w - x))'| < (Q(w - x))_i}` over `x`; it is convex
  (`convex_chartConeAt`) and, for `x` on the graph, its part in the chart ball lies in `U`
  (`chartCone_inter_subset`);
* `cube_subset_chartCone`, `coneCube_subset_chartCone`: cubes high enough above `x` lie in the cone;
* `convexHull_union_subset`, `hasEuclideanDiameterLE_of_subset_cube`,
  `cube_subset_of_mem_convexHull`, `le_infDist_frontier_of_cube_subset`: the convex hull of two
  such sets lies in `U`, has diameter at most `√d s` in a cube of side `s`, and keeps the distance
  of its generators from `∂U`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Poincaré inequality on a convex set -/

/-- **The Poincaré inequality on a bounded open convex set**, `1 ≤ p < ∞`: if `Ω` has Euclidean
diameter at most `D`, then `‖g - (g)_Ω‖_{L^p(Ω)} ≤ 2^d D ‖∇g‖_{L^p(Ω)}`. -/
theorem eLpNorm_sub_setAverage_le_gradient_of_convex {Ω : Set (Vec d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) {D : ℝ} (hD : 0 < D)
    (hΩD : PDE.HasEuclideanDiameterLE Ω D) (hΩ0 : volume Ω ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {g : Vec d → ℝ} {Dg : Vec d → Vec d} (hg : MemLp g p (volume.restrict Ω))
    (hDg : HasWeakGradient Ω g Dg) :
    eLpNorm (fun x => g x - ⨍ y in Ω, g y) p (volume.restrict Ω) ≤
      ENNReal.ofReal (2 ^ d * D) *
        eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict Ω) := by
  have hΩt : volume Ω < ⊤ := hΩb.measure_lt_top
  by_cases hlt : eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict Ω) < ⊤
  · obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 1 ≤ q ∧ p = ENNReal.ofReal q :=
      ⟨p.toReal, by simpa using ENNReal.toReal_mono hpt hp, (ENNReal.ofReal_toReal hpt).symm⟩
    have hW := isW1p_of_eLpNorm_lt_top hg hDg hlt
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩt⟩
    set c : ℝ := ⨍ y in Ω, g y
    have hW' : IsW1p Ω (ENNReal.ofReal q) (fun x => g x - c) Dg :=
      ⟨hW.1.sub (memLp_const c), hW.2.1, hasWeakGradient_sub_const_on hW.2.2 c⟩
    have hmean : PDE.MeanZeroOn Ω (fun x => g x - c) := integral_sub_average (volume.restrict Ω) g
    have hdom : PDE.IsOpenBoundedConvexDomain Ω :=
      ⟨hΩo, PDE.Bornology.IsBounded.isBoundedDomain hΩb, hΩc⟩
    -- the norms agree with `eLpNorm … (volume.restrict Ω)` by definition, as at FracPoincare:379
    exact PDE.meanZeroPoincare_on_boundedConvexDomain_unnormalized (p := q) hq hdom hΩD hD.le
      (pos_iff_ne_zero.2 hΩ0) hΩt hW'.toW1pFunction hmean
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos (by positivity) hD)).ne']
    exact le_top

/-- **One step of Poincaré**: for `E ⊆ Ω ⊆ U`, `Ω` bounded open convex of Euclidean diameter at
most `D`, `f` continuous with weak gradient `Df` in `U`:
`|(f)_E - (f)_Ω| ≤ |E|^{-1/p} 2^d D ‖∇f‖_{L^p(Ω)}`. -/
theorem enorm_setAverage_sub_le_gradient_of_convex {U Ω E : Set (Vec d)} (hΩU : Ω ⊆ U)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) {D : ℝ} (hD : 0 < D)
    (hΩD : PDE.HasEuclideanDiameterLE Ω D) (hEΩ : E ⊆ Ω) (hE0 : volume E ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : Continuous f)
    (hDf : HasWeakGradient U f Df) :
    ‖(⨍ y in E, f y) - ⨍ y in Ω, f y‖ₑ ≤ (volume E)⁻¹ ^ (1 / p.toReal) *
      (ENNReal.ofReal (2 ^ d * D) *
        eLpNorm (fun x => euclideanNorm (Df x)) p (volume.restrict Ω)) := by
  have hEt : volume E ≠ ⊤ := ((measure_mono hEΩ).trans_lt hΩb.measure_lt_top).ne
  have hP := eLpNorm_sub_setAverage_le_gradient_of_convex hΩo hΩb hΩc hD hΩD
    (fun h => hE0 (measure_mono_null hEΩ h)) hp hpt
    (memLp_restrict_of_continuous_of_isBounded hf hΩb p) (hDf.mono hΩU)
  have hint : IntegrableOn f E :=
    (hf.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set
      (hEΩ.trans subset_closure)
  have h0 := enorm_sub_setAverage_le hE0 hEt hp hint (⨍ y in Ω, f y)
  rw [enorm_sub_rev]
  refine h0.trans ?_
  gcongr
  have e : (fun y => (⨍ y in Ω, f y) - f y) = -(fun x => f x - ⨍ y in Ω, f y) := by
    funext y
    simp
  rw [e, eLpNorm_neg]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hEΩ le_rfl)).trans hP

/-- **Two sets in one convex set**: for `A, B ⊆ Ω ⊆ U` as in
`enorm_setAverage_sub_le_gradient_of_convex`,
`|(f)_A - (f)_B| ≤ (|A|^{-1/p} + |B|^{-1/p}) 2^d D ‖∇f‖_{L^p(Ω)}`. -/
theorem enorm_setAverage_sub_setAverage_le_of_convex {U Ω A B : Set (Vec d)} (hΩU : Ω ⊆ U)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) {D : ℝ} (hD : 0 < D)
    (hΩD : PDE.HasEuclideanDiameterLE Ω D) (hA : A ⊆ Ω) (hA0 : volume A ≠ 0) (hB : B ⊆ Ω)
    (hB0 : volume B ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (hf : Continuous f) (hDf : HasWeakGradient U f Df) :
    ‖(⨍ y in A, f y) - ⨍ y in B, f y‖ₑ ≤
      ((volume A)⁻¹ ^ (1 / p.toReal) + (volume B)⁻¹ ^ (1 / p.toReal)) *
        (ENNReal.ofReal (2 ^ d * D) *
          eLpNorm (fun x => euclideanNorm (Df x)) p (volume.restrict Ω)) := by
  have h1 := enorm_setAverage_sub_le_gradient_of_convex hΩU hΩo hΩb hΩc hD hΩD hA hA0 hp hpt
    hf hDf
  have h2 := enorm_setAverage_sub_le_gradient_of_convex hΩU hΩo hΩb hΩc hD hΩD hB hB0 hp hpt
    hf hDf
  calc ‖(⨍ y in A, f y) - ⨍ y in B, f y‖ₑ
      = ‖((⨍ y in A, f y) - ⨍ y in Ω, f y) - ((⨍ y in B, f y) - ⨍ y in Ω, f y)‖ₑ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ ‖(⨍ y in A, f y) - ⨍ y in Ω, f y‖ₑ + ‖(⨍ y in B, f y) - ⨍ y in Ω, f y‖ₑ :=
        enorm_sub_le
    _ ≤ _ := (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm

/-! ## The cone over a point of the graph -/

/-- The cone over `x` in the chart `(Q, i)` with slope `L`:
`{w : L |(Q(w - x))'| < (Q(w - x))_i}`, `v' = coordsExcept i v` with its supremum norm. -/
def chartConeAt (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (x : Vec d) : Set (Vec d) :=
  {w | w - x ∈ chartCone Q i L}

/-- **The cone is convex.** -/
theorem convex_chartConeAt (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (x : Vec d) :
    Convex ℝ (chartConeAt Q i L x) := by
  refine convex_iff_forall_pos.2 fun w₁ h₁ w₂ h₂ a b ha hb hab => ?_
  have hw : a • w₁ + b • w₂ - x = a • (w₁ - x) + b • (w₂ - x) := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show b = 1 - a by linarith]
    ring
  set u := Q *ᵥ (w₁ - x)
  set v := Q *ᵥ (w₂ - x)
  have e : Q *ᵥ (a • w₁ + b • w₂ - x) = a • u + b • v := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hc : coordsExcept i (a • u + b • v) = a • coordsExcept i u + b • coordsExcept i v := rfl
  have hn : ‖a • coordsExcept i u + b • coordsExcept i v‖ ≤
      a * ‖coordsExcept i u‖ + b * ‖coordsExcept i v‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have h1 : (L : ℝ) * ‖coordsExcept i u‖ < u i := h₁
  have h2 : (L : ℝ) * ‖coordsExcept i v‖ < v i := h₂
  show (L : ℝ) * ‖coordsExcept i (Q *ᵥ (a • w₁ + b • w₂ - x))‖ < (Q *ᵥ (a • w₁ + b • w₂ - x)) i
  rw [e, hc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hn L.coe_nonneg, mul_lt_mul_of_pos_left h1 ha,
    mul_lt_mul_of_pos_left h2 hb]

/-- **The cone over a point of the graph lies above the graph.** In a chart
`U ∩ B = {y ∈ B : γ(y') < (Q y)_i}` with an `L`-Lipschitz `γ`, if `(Q x)_i = γ((Q x)')`, then
`chartConeAt Q i L x ∩ B ⊆ U`. -/
theorem chartCone_inter_subset {U B : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hUB : U ∩ B = {y ∈ B | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) {x : Vec d}
    (hx : (Q *ᵥ x) i = γ (coordsExcept i (Q *ᵥ x))) : chartConeAt Q i L x ∩ B ⊆ U := by
  rintro w ⟨hw, hwB⟩
  have hlin : Q *ᵥ w = Q *ᵥ x + Q *ᵥ (w - x) := by rw [← Matrix.mulVec_add, add_sub_cancel]
  have hc : coordsExcept i (Q *ᵥ w) =
      coordsExcept i (Q *ᵥ x) + coordsExcept i (Q *ᵥ (w - x)) := by
    rw [hlin]
    rfl
  have hd : dist (coordsExcept i (Q *ᵥ w)) (coordsExcept i (Q *ᵥ x)) =
      ‖coordsExcept i (Q *ᵥ (w - x))‖ := by
    rw [dist_eq_norm, hc, add_sub_cancel_left]
  have hγle := hγ.dist_le_mul (coordsExcept i (Q *ᵥ w)) (coordsExcept i (Q *ᵥ x))
  rw [Real.dist_eq, hd] at hγle
  have hwi : (Q *ᵥ w) i = (Q *ᵥ x) i + (Q *ᵥ (w - x)) i := by
    rw [hlin]
    rfl
  have hw' : (L : ℝ) * ‖coordsExcept i (Q *ᵥ (w - x))‖ < (Q *ᵥ (w - x)) i := hw
  have hmem : w ∈ U ∩ B := by
    rw [hUB]
    refine ⟨hwB, ?_⟩
    rw [hwi]
    linarith [le_abs_self (γ (coordsExcept i (Q *ᵥ w)) - γ (coordsExcept i (Q *ᵥ x)))]
  exact hmem.1

/-- **Cubes in the cone.** If `c = y + h Qᵀ e_i + u` with `|u_l| ≤ a` for every `l`, and
`d (1 + L) (a + R/2) < h`, then the cube of side `R` centred at `c` lies in the cone over `y`. -/
theorem cube_subset_chartCone {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0} {y u c : Vec d}
    {h a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hu : ∀ l, |u l| ≤ a)
    (hc : c = y + h • coneDirection Q i + u) (hh : d * (1 + (L : ℝ)) * (a + R / 2) < h) :
    cube c R ⊆ chartConeAt Q i L y := by
  intro w hw
  set v : Vec d := u + (w - c) with hv
  have hvl : ∀ l, |v l| ≤ a + R / 2 := fun l => by
    have e : v l = u l + (w l - c l) := rfl
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hu l) (hw l).le)
  have hQv : ∀ m, |(Q *ᵥ v) m| ≤ d * (a + R / 2) := abs_mulVec_apply_le_of_orthogonal hQ hvl
  have hwy : Q *ᵥ (w - y) = Q *ᵥ v + h • Pi.single i 1 := by
    have e : w - y = v + h • coneDirection Q i := by rw [hv, hc]; abel
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_coneDirection hQ]
  have hi : (Q *ᵥ (w - y)) i = (Q *ᵥ v) i + h := by
    rw [hwy]
    simp
  have hce : coordsExcept i (Q *ᵥ (w - y)) = coordsExcept i (Q *ᵥ v) := by
    rw [hwy, coordsExcept_add_smul_single]
  have hn : ‖coordsExcept i (Q *ᵥ v)‖ ≤ d * (a + R / 2) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith))).2 fun k => by
      rw [Real.norm_eq_abs]
      simpa [coordsExcept] using hQv k.1
  have hvi := (abs_le.1 (hQv i)).1
  show (L : ℝ) * ‖coordsExcept i (Q *ᵥ (w - y))‖ < (Q *ᵥ (w - y)) i
  rw [hce, hi]
  nlinarith [mul_le_mul_of_nonneg_left hn L.coe_nonneg]

/-- **The cone cube lies in the cone**: `Q_t⁺(y) ⊆ chartConeAt Q i L y` for `t > 0`. -/
theorem coneCube_subset_chartCone {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (y : Vec d) {t : ℝ}
    (ht : 0 < t) : coneCube Q i L y t ⊆ chartConeAt Q i L y := by
  have hκ := coneRatio_pos d L
  refine cube_subset_chartCone hQ (a := 0) (h := t) (u := 0) le_rfl (mul_pos hκ ht).le
    (fun l => by simp) (by simp [coneCubeCenter]) ?_
  have e : d * (1 + (L : ℝ)) * (0 + coneRatio d L * t / 2) = (d / (8 * (d + 1))) * t := by
    unfold coneRatio
    field_simp
    ring
  rw [e]
  have : (d : ℝ) / (8 * (d + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  nlinarith

/-! ## Convex hulls in the cone -/

/-- A cube of side `R₂` centred in a cube of side `R₁` lies in the concentric cube of side
`R₁ + R₂`. -/
theorem cube_subset_cube_of_mem {a c : Vec d} {R₁ R₂ : ℝ} (ha : a ∈ cube c R₁) :
    cube a R₂ ⊆ cube c (R₁ + R₂) := fun w hw l => by
  have e : w l - c l = (w l - a l) + (a l - c l) := by ring
  rw [e]
  have := (abs_add_le (w l - a l) (a l - c l)).trans_lt (add_lt_add (hw l) (ha l))
  linarith

/-- **The hull of two sets in the cone lies in `U`.** For `x` on the graph of the chart
`U ∩ B = {γ(y') < (Q y)_i}` with `B` convex, and `A, B' ⊆ chartConeAt Q i L x ∩ B`, the convex hull
of `A ∪ B'` lies in `U`. -/
theorem convexHull_union_subset {U B A B' : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    {i : Fin d} {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hUB : U ∩ B = {y ∈ B | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) (hBc : Convex ℝ B)
    {x : Vec d} (hx : (Q *ᵥ x) i = γ (coordsExcept i (Q *ᵥ x)))
    (hA : A ⊆ chartConeAt Q i L x ∩ B) (hB' : B' ⊆ chartConeAt Q i L x ∩ B) :
    convexHull ℝ (A ∪ B') ⊆ U :=
  (convexHull_min (union_subset hA hB') ((convex_chartConeAt Q i L x).inter hBc)).trans
    (chartCone_inter_subset hγ hUB hx)

/-- A set in a cube of side `s > 0` has Euclidean diameter at most `√d s`. -/
theorem hasEuclideanDiameterLE_of_subset_cube {Ω : Set (Vec d)} {z : Vec d} {s : ℝ}
    (hs : 0 < s) (h : Ω ⊆ cube z s) : PDE.HasEuclideanDiameterLE Ω (Real.sqrt d * s) :=
  fun _ hx _ hy => euclideanNorm_sub_le_of_mem_cube hs (h hx) (h hy)

/-- A set in a cube is bounded. -/
theorem isBounded_of_subset_cube {Ω : Set (Vec d)} {z : Vec d} {s : ℝ} (h : Ω ⊆ cube z s) :
    Bornology.IsBounded Ω :=
  (Metric.isBounded_closedBall (x := z) (r := |s|)).subset fun x hx => by
    rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg s)]
    intro l
    rw [Real.dist_eq]
    have := h hx l
    linarith [le_abs_self s, abs_nonneg s]

/-- **The hull keeps the room around its generators.** If `K` is convex and `cube a r ⊆ K` for
every `a ∈ S`, then `cube z r ⊆ K` for every `z` in the convex hull of `S`. -/
theorem cube_subset_of_mem_convexHull {K S : Set (Vec d)} (hK : Convex ℝ K) {r : ℝ}
    (hS : ∀ a ∈ S, cube a r ⊆ K) {z : Vec d} (hz : z ∈ convexHull ℝ S) : cube z r ⊆ K := by
  intro w hw
  have hconv : Convex ℝ ((fun y => y + (w - z)) ⁻¹' K) := hK.translate_preimage_left (w - z)
  have hsub : S ⊆ (fun y => y + (w - z)) ⁻¹' K := by
    intro a ha
    have hmem : a + (w - z) ∈ cube a r := fun l => by
      have := hw l
      simp only [Pi.add_apply, Pi.sub_apply]
      rwa [add_sub_cancel_left]
    exact hS a ha hmem
  have h := convexHull_min hsub hconv hz
  simpa using h

/-- **Distance from the boundary.** If `cube z (2R) ⊆ U`, `U` open, `R > 0`, and `∂U ≠ ∅`, then
`z` is at distance at least `R/2` from `∂U`. -/
theorem le_infDist_frontier_of_cube_subset {U : Set (Vec d)} (hUo : IsOpen U) {z : Vec d} {R : ℝ}
    (hR : 0 < R) (hsub : cube z (2 * R) ⊆ U) (hne : (frontier U).Nonempty) :
    R / 2 ≤ Metric.infDist z (frontier U) :=
  (Metric.le_infDist hne).2 fun _ hb =>
    le_dist_of_mem_cube_of_double_subset hUo hsub (fun l => by
      rw [sub_self, abs_zero]
      linarith) hb

/-- If the enlarged cubes lie in a convex part of the domain, their hull keeps a uniform
distance to the boundary. A boundary point at the centre of the containing cube gives the
upper bound for the distance. -/
theorem convexHull_cubes_subset_distanceStrip {U K : Set (Vec d)} (hUo : IsOpen U)
    (hK : Convex ℝ K) (hKU : K ⊆ U) {z a b : Vec d} (hz : z ∈ frontier U) {R S r D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (ha : cube a R ⊆ cube z (2 * D)) (hb : cube b S ⊆ cube z (2 * D))
    (haK : cube a (R + r) ⊆ K) (hbK : cube b (S + r) ⊆ K) :
    convexHull ℝ (cube a R ∪ cube b S) ⊆
      cube z (2 * D) ∩ {x | r / 4 ≤ Metric.infDist x (frontier U) ∧
        Metric.infDist x (frontier U) ≤ D} := by
  intro x hx
  have hxc : x ∈ cube z (2 * D) :=
    convexHull_min (union_subset ha hb) (convex_cube_eq z _) hx
  have hroom : cube x r ⊆ K :=
    cube_subset_of_mem_convexHull hK (fun y hy => hy.elim
      (fun hy => (cube_subset_cube_of_mem hy).trans haK)
      (fun hy => (cube_subset_cube_of_mem hy).trans hbK)) hx
  refine ⟨hxc, ?_, ?_⟩
  · have hm := le_infDist_frontier_of_cube_subset hUo (z := x)
      (R := r / 2) (by positivity)
      (by rw [show 2 * (r / 2) = r by ring]; exact hroom.trans hKU) ⟨z, hz⟩
    linarith
  · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    exact (dist_pi_le_iff hD).2 fun j => by
      rw [Real.dist_eq]
      linarith [hxc j]

/-- The difference of two cube averages is controlled by the gradient on any measurable region
containing their hull, when the hull is in the domain. The region can be intersected with a
distance strip before integrating over the boundary points. -/
theorem enorm_cubeAverage_sub_rpow_le_gradient {U V : Set (Vec d)} {a b z : Vec d}
    {R S D : ℝ} (hR : 0 < R) (hS : 0 < S) (hD : 0 < D) (hd : 0 < d)
    (hVU : V ⊆ U) (hHullV : convexHull ℝ (cube a R ∪ cube b S) ⊆ V)
    (hHullC : convexHull ℝ (cube a R ∪ cube b S) ⊆ cube z D)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : Continuous f)
    (hDf : HasWeakGradient U f Df) :
    ‖(⨍ x in cube a R, f x) - ⨍ y in cube b S, f y‖ₑ ^ q ≤
      (((volume (cube a R))⁻¹ ^ (1 / q) + (volume (cube b S))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * D))) ^ q *
          ∫⁻ x in V, ‖euclideanNorm (Df x)‖ₑ ^ q := by
  let Ω := convexHull ℝ (cube a R ∪ cube b S)
  have hA : cube a R ⊆ Ω := subset_union_left.trans (subset_convexHull ℝ _)
  have hB : cube b S ⊆ Ω := subset_union_right.trans (subset_convexHull ℝ _)
  have hΩo : IsOpen Ω := ((isOpen_cube a R).union (isOpen_cube b S)).convexHull
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have hdiam : 0 < Real.sqrt (d : ℝ) * D :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hD
  have h := enorm_setAverage_sub_setAverage_le_of_convex (hHullV.trans hVU) hΩo
    (isBounded_of_subset_cube hHullC) (convex_convexHull ℝ _) hdiam
    (hasEuclideanDiameterLE_of_subset_cube hD hHullC) hA (volume_cube_ne_zero _ hR)
    hB (volume_cube_ne_zero _ hS) hp ENNReal.ofReal_ne_top hf hDf
  simp only [ENNReal.toReal_ofReal hq0.le, ← mul_assoc] at h
  rw [show (2 : ℝ) ^ d * Real.sqrt d * D = (2 : ℝ) ^ d * (Real.sqrt d * D) by ring] at h
  refine (ENNReal.rpow_le_rpow h hq0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  apply mul_le_mul' le_rfl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  · exact lintegral_mono_set hHullV
  · exact aestronglyMeasurable_euclideanNorm_of_hasWeakGradient
      (hDf.mono (hHullV.trans hVU))

end QSH
