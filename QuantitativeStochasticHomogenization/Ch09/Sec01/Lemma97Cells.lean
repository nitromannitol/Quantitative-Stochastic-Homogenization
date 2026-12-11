import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Steps
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Lemma 9.7, Steps 2-3: the cell decomposition (9.35)

Armstrong–Kuusi–Mourrat, Lemma 9.7, Step 2, AKM.txt 22234-22339. For a kernel `D(y, z)` (the
book's `∇_z P_r(t, y, z)`, or a difference of two of them in Step 3) supported in `|y - z| < ρ`,
with `∫ |D(y, ·)| ≤ M` and `∫ D(·, z) = 0`, the pairing
`V = ∫ (∫ g(z)·D(y, z) dz) K(y) dy` (with `K = P̄(s, x - ·)`) is split over the cells
`z ∈ L j + [-L/2, L/2)^d`, `L = 4ρ`:

* the cell pieces `X_j = ∫ (∫_{cell j} g·D(y, ·)) (K(y) - (K)_{Q_j}) dy` (the constant may be
  subtracted since `∫ D(·, z) = 0`, AKM.txt 22258-22264), supported in `y ∈ L j + (-L/2 - ρ,
  L/2 + ρ)^d`;
* `|X_j| ≤ M ∫_{Q_j} |K - (K)_{Q_j}|` (from (9.36)), with `Q_j` the cube of side `2L` around `L j`,
  and by the Poincaré inequality (1.43) and Cauchy–Schwarz `∑ |X_j|² ≤ C M² L^{d+2} ∫ |∇K|²`
  (the book's Poincaré and Hölder steps, AKM.txt 22299-22339);
* `X_j` is almost surely equal to an `F(Q_j)`-measurable random variable ("the measurability
  follows from (9.10) and the definition of w", AKM.txt 22296-22298): for every `(y, z)` the
  integrand is `F(B₁(z) ∪ B_ρ(y))`-measurable, and an integral of such integrands is almost surely
  equal to an `F(Q_j)`-measurable variable (`exists_stronglyMeasurable_ae_eq_integral`, a filled
  gap: the field `g` is local at each point, which does not make it jointly local);
* Lemma A.12 on the centered pieces (the colour classes are those of
  `centeredOsBound_sum_of_localSigma_cube`, in place of the book's `3^d` sublattices), and the sum
  over all of `ℤ^d` by `osBound_abs_of_tendsto_lattice_sum`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Almost sure locality of integrals -/

section CondExp

/-- **An integral of almost surely `m`-measurable integrands is almost surely `m`-measurable**:
if `φ` is jointly measurable, `ω ↦ φ(ω, e)` is almost surely equal to an `m`-measurable function for
`μ`-almost every `e`, and `∫ |φ(ω, ·)| dμ ≤ B` for every `ω`, then `ω ↦ ∫ φ(ω, e) dμ(e)` is almost
surely equal to an `m`-measurable function. Proof: with `X = ∫ φ(·, e) dμ` and `Y = E[X | m]`,
`E[X²] = ∫ E[φ(·, e) X] dμ = ∫ E[φ(·, e) Y] dμ = E[XY]` (Fubini and the pull-out property) and
`E[Y²] = E[YX]`, so `E[(X - Y)²] = 0`. -/
theorem exists_stronglyMeasurable_ae_eq_integral {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {φ : Ω → E → ℝ} (hφ : Measurable (Function.uncurry φ))
    (hφm : ∀ᵐ e ∂μ, AEStronglyMeasurable[m] (fun ω => φ ω e) P) {B : ℝ}
    (hB : ∀ ω, ∫⁻ e, ENNReal.ofReal |φ ω e| ∂μ ≤ ENNReal.ofReal B) :
    ∃ Y : Ω → ℝ, StronglyMeasurable[m] Y ∧ (fun ω => ∫ e, φ ω e ∂μ) =ᵐ[P] Y := by
  set B' := max B 0 with hB'def
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBB : ∀ ω, ∫⁻ e, ENNReal.ofReal |φ ω e| ∂μ ≤ ENNReal.ofReal B' := fun ω =>
    (hB ω).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set X : Ω → ℝ := fun ω => ∫ e, φ ω e ∂μ with hXdef
  have hXm : Measurable X := hφ.stronglyMeasurable.integral_prod_right'.measurable
  have hXb : ∀ ω, |X ω| ≤ B' := fun ω => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hB'0 ?_)
    simpa only [Real.norm_eq_abs] using hBB ω
  have hXi : Integrable X P :=
    (integrable_const B').mono' hXm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hXb ω)
  -- integrability on the product
  have hφi : Integrable (Function.uncurry φ) (P.prod μ) := by
    refine ⟨hφ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hφ.enorm.aemeasurable]
    calc ∫⁻ ω, ∫⁻ e, ‖Function.uncurry φ (ω, e)‖ₑ ∂μ ∂P ≤ ∫⁻ _ω, ENNReal.ofReal B' ∂P :=
          lintegral_mono fun ω => by
            simpa only [Function.uncurry_apply_pair, Real.enorm_eq_ofReal_abs] using hBB ω
      _ < ⊤ := by simp
  have hint_e : ∀ᵐ e ∂μ, Integrable (fun ω => φ ω e) P := hφi.prod_left_ae
  -- the conditional expectation, clamped at `B'`
  set Z := P[X | m] with hZdef
  have hZb : ∀ᵐ ω ∂P, |Z ω| ≤ B' :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hXb)
  set c : ℝ → ℝ := fun v => max (min v B') (-B') with hcdef
  have hc : Continuous c := by fun_prop
  set Y : Ω → ℝ := fun ω => c (Z ω) with hYdef
  have hYm : StronglyMeasurable[m] Y :=
    (hc.measurable.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have hYm' : Measurable Y := (hYm.mono hm).measurable
  have hZY : Z =ᵐ[P] Y := hZb.mono fun ω h => by
    rw [abs_le] at h
    simp only [hYdef, hcdef, min_eq_left h.2, max_eq_left h.1]
  have hYb : ∀ ω, |Y ω| ≤ B' := fun ω => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hYi : Integrable Y P :=
    (integrable_const B').mono' hYm'.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hYb ω)
  -- the pull-out property against `X`
  have pull : ∀ W : Ω → ℝ, AEStronglyMeasurable[m] W P →
      Integrable (fun ω => W ω * X ω) P → ∫ ω, W ω * X ω ∂P = ∫ ω, W ω * Y ω ∂P := by
    intro W hW hWX
    have h1 := condExp_mul_of_aestronglyMeasurable_left (m := m) hW hWX hXi
    calc ∫ ω, W ω * X ω ∂P = ∫ ω, (P[W * X | m]) ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, W ω * Y ω ∂P := integral_congr_ae (h1.trans (hZY.mono fun ω h => by
          simp only [Pi.mul_apply, ← hZdef, h]))
  -- products with bounded functions, and Fubini
  have hbdd : ∀ W : Ω → ℝ, Measurable W → (∀ ω, |W ω| ≤ B') →
      Integrable (Function.uncurry fun ω e => φ ω e * W ω) (P.prod μ) := by
    intro W hW hWb
    refine (hφi.norm.const_mul B').mono'
      ((hφ.mul (hW.comp measurable_fst)).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
    show ‖φ q.1 q.2 * W q.1‖ ≤ B' * ‖φ q.1 q.2‖
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm B']
    exact mul_le_mul_of_nonneg_left (hWb q.1) (abs_nonneg _)
  have hfub : ∀ W : Ω → ℝ, Measurable W → (∀ ω, |W ω| ≤ B') →
      ∫ ω, X ω * W ω ∂P = ∫ e, ∫ ω, φ ω e * W ω ∂P ∂μ := by
    intro W hW hWb
    calc ∫ ω, X ω * W ω ∂P = ∫ ω, ∫ e, φ ω e * W ω ∂μ ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => (integral_mul_const _ _).symm)
      _ = ∫ e, ∫ ω, φ ω e * W ω ∂P ∂μ := integral_integral_swap (hbdd W hW hWb)
  have hXX : ∫ ω, X ω * X ω ∂P = ∫ ω, X ω * Y ω ∂P := by
    rw [hfub X hXm hXb, hfub Y hYm' hYb]
    refine integral_congr_ae ?_
    filter_upwards [hφm, hint_e] with e he hie
    refine pull _ he ?_
    refine (hie.norm.const_mul B').mono' (hie.1.mul hXm.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    rw [mul_comm B']
    exact mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg _)
  have hYY : ∫ ω, Y ω * X ω ∂P = ∫ ω, Y ω * Y ω ∂P := by
    refine pull Y hYm.aestronglyMeasurable ?_
    refine (hXi.norm.const_mul B').mono' (hYm'.mul hXm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hYb ω) (abs_nonneg _)
  -- `E[(X - Y)²] = 0`
  have hXYi : Integrable (fun ω => X ω * Y ω) P :=
    (hYi.norm.const_mul B').mono' (hXm.mul hYm').aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hXb ω) (abs_nonneg _))
  have hXXi : Integrable (fun ω => X ω * X ω) P :=
    (hXi.norm.const_mul B').mono' (hXm.mul hXm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hXb ω) (abs_nonneg _))
  have hYYi : Integrable (fun ω => Y ω * Y ω) P :=
    (hYi.norm.const_mul B').mono' (hYm'.mul hYm').aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hYb ω) (abs_nonneg _))
  have e2 : (fun ω => (X ω - Y ω) ^ 2) =
      fun ω => X ω * X ω - 2 * (X ω * Y ω) + Y ω * Y ω := by
    funext ω; ring
  have hsq : ∫ ω, (X ω - Y ω) ^ 2 ∂P = 0 := by
    have hA : Integrable (fun ω => X ω * X ω - 2 * (X ω * Y ω)) P :=
      hXXi.sub (hXYi.const_mul 2)
    rw [e2, integral_add hA hYYi, integral_sub hXXi (hXYi.const_mul 2), integral_const_mul,
      hXX, ← hYY]
    have : ∫ ω, Y ω * X ω ∂P = ∫ ω, X ω * Y ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    rw [this]
    ring
  have hsqi : Integrable (fun ω => (X ω - Y ω) ^ 2) P := by
    rw [e2]
    exact (hXXi.sub (hXYi.const_mul 2)).add hYYi
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω - Y ω)) hsqi).1 hsq
  refine ⟨Y, hYm, h0.mono fun ω h => ?_⟩
  have : (X ω - Y ω) ^ 2 = 0 := h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end CondExp

/-! ## The cells of `L ℤ^d` and the cubes around them -/

section Cells

theorem pairwise_disjoint_latticeCell {L : ℝ} (hL : 0 < L) :
    Pairwise (Function.onFun Disjoint fun n : LatticeIndex d => latticeCell L n) := by
  intro n m hnm
  refine Set.disjoint_left.mpr fun x hn hm => hnm ?_
  rw [mem_latticeCell_iff hL] at hn hm
  rw [← hn, ← hm]

theorem iUnion_latticeCell {L : ℝ} (hL : 0 < L) :
    ⋃ n : LatticeIndex d, latticeCell L n = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨cellIndex L x, (mem_latticeCell_iff hL).mpr rfl⟩

/-- `∫⁻ f = ∑_j ∫⁻_{cell j} f` over the cells of `L ℤ^d`. -/
theorem tsum_setLIntegral_latticeCell {L : ℝ} (hL : 0 < L) (f : Vec d → ℝ≥0∞) :
    ∑' n : LatticeIndex d, ∫⁻ x in latticeCell L n, f x = ∫⁻ x, f x := by
  rw [← lintegral_iUnion (fun n => measurableSet_latticeCell L n)
    (pairwise_disjoint_latticeCell hL), iUnion_latticeCell hL, setLIntegral_univ]

/-- `∫ f = ∑_j ∫_{cell j} f` over the cells of `L ℤ^d`, for an integrable `f`. -/
theorem hasSum_setIntegral_latticeCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : Vec d → E} (hf : Integrable f) :
    HasSum (fun n : LatticeIndex d => ∫ x in latticeCell L n, f x) (∫ x, f x) := by
  have h := hasSum_integral_iUnion (fun n => measurableSet_latticeCell L n)
    (pairwise_disjoint_latticeCell hL) (f := f) (μ := volume)
    (by rw [iUnion_latticeCell hL]; exact hf.integrableOn)
  rwa [iUnion_latticeCell hL, Measure.restrict_univ] at h

theorem card_latticeBox_one : (latticeBox d 1).card = 3 ^ d := by
  rw [latticeBox, Fintype.card_piFinset]
  simp

/-- A point of the cube of side `2L` around `L j` lies in a cell `L(j + e)` with `|e_i| ≤ 1`. -/
theorem cellIndex_sub_mem_latticeBox {L : ℝ} (hL : 0 < L) (j : LatticeIndex d) {y : Vec d}
    (hy : y ∈ cube (L • latticeShift j) (2 * L)) : cellIndex L y - j ∈ latticeBox d 1 := by
  rw [mem_latticeBox]
  intro i
  have h := hy i
  simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at h
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := ((mem_latticeCell_iff hL (x := y) (k := cellIndex L y)).2 rfl) i
  set k := cellIndex L y i with hk
  have hlo : L * ((j i : ℝ) - 3 / 2) < L * k := by rw [mul_sub]; linarith
  have hhi : L * (k : ℝ) < L * ((j i : ℝ) + 3 / 2) := by rw [mul_add]; linarith
  have hlo' := lt_of_mul_lt_mul_left hlo hL.le
  have hhi' := lt_of_mul_lt_mul_left hhi hL.le
  have h3 : j i - 1 ≤ k := by
    by_contra hc
    have : (k : ℝ) ≤ (j i : ℝ) - 2 := by exact_mod_cast (show k ≤ j i - 2 by omega)
    linarith
  have h4 : k ≤ j i + 1 := by
    by_contra hc
    have : (j i : ℝ) + 2 ≤ k := by exact_mod_cast (show j i + 2 ≤ k by omega)
    linarith
  simp only [Pi.sub_apply, ← hk]
  rw [abs_le]
  constructor <;> push_cast <;> omega

/-- **Overlap of the cubes `Q_j`**: `∑_j ∫⁻_{Q_j} f ≤ 3^d ∫⁻ f` for the cubes `Q_j` of side `2L`
around `L j`. -/
theorem tsum_setLIntegral_cube_le {L : ℝ} (hL : 0 < L) (f : Vec d → ℝ≥0∞) :
    ∑' j : LatticeIndex d, ∫⁻ y in cube (L • latticeShift j) (2 * L), f y ≤
      3 ^ d * ∫⁻ y, f y := by
  have hpt : ∀ j : LatticeIndex d, ∫⁻ y in cube (L • latticeShift j) (2 * L), f y ≤
      ∑ e ∈ latticeBox d 1, ∫⁻ y in latticeCell L (j + e), f y := by
    intro j
    rw [← lintegral_biUnion_finset (t := fun e => latticeCell L (j + e))
      (fun e _ e' _ hee' => pairwise_disjoint_latticeCell hL (fun h => hee' (add_left_cancel h)))
      (fun e _ => measurableSet_latticeCell L _)]
    refine lintegral_mono_set fun y hy => ?_
    refine mem_iUnion₂.2 ⟨cellIndex L y - j, cellIndex_sub_mem_latticeBox hL j hy, ?_⟩
    rw [add_sub_cancel, mem_latticeCell_iff hL]
  calc ∑' j : LatticeIndex d, ∫⁻ y in cube (L • latticeShift j) (2 * L), f y
      ≤ ∑' j : LatticeIndex d, ∑ e ∈ latticeBox d 1, ∫⁻ y in latticeCell L (j + e), f y :=
        ENNReal.tsum_le_tsum hpt
    _ = ∑ e ∈ latticeBox d 1, ∑' j : LatticeIndex d, ∫⁻ y in latticeCell L (j + e), f y :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = ∑ _e ∈ latticeBox d 1, ∫⁻ y, f y := Finset.sum_congr rfl fun e _ => by
        rw [← tsum_setLIntegral_latticeCell hL f]
        exact (Equiv.addRight e).tsum_eq (fun j => ∫⁻ y in latticeCell L j, f y)
    _ = 3 ^ d * ∫⁻ y, f y := by
        rw [Finset.sum_const, card_latticeBox_one, nsmul_eq_mul]
        norm_cast

end Cells


/-! ## The cell pieces for a fixed coefficient field -/

section Deterministic

private theorem measurable_dot_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {f k : Ω → Vec d}
    (hf : Measurable f) (hk : Measurable k) : Measurable fun ω => dot (f ω) (k ω) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hk)

private theorem measurable_euclideanNorm_c {Ω : Type*} {_ : MeasurableSpace Ω} {f : Ω → Vec d}
    (hf : Measurable f) : Measurable fun ω => euclideanNorm (f ω) := by
  unfold euclideanNorm euclideanSq dot
  exact (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hf)).sqrt

private theorem abs_apply_le_euclideanNorm_c (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem abs_dot_le_of_le_one {u v : Vec d} (hu : euclideanNorm u ≤ 1) :
    |dot u v| ≤ euclideanNorm v :=
  (abs_dot_le_euclideanNorm_mul_euclideanNorm u v).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu)

private theorem isOpen_ball_c (c : Vec d) (r : ℝ) : IsOpen (ball c r) := by
  have h : Continuous fun y : Vec d => euclideanNorm (y - c) := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp (by fun_prop)
  exact isOpen_lt h continuous_const

/-- **The hypotheses on the kernel of Steps 2-3, for one coefficient field**: `h = g(a, ·)` with
`|h| ≤ 1`, and `Dk(y, z)` (the book's `∇_z P_r(t, y, z)`) measurable in `(y, z)`, with
`∫ |Dk(y, ·)| ≤ M` ((9.36)), `Dk(y, z) = 0` for `|z - y| ≥ ρ` ((9.11)), and
`∫ Dk(·, z) = 0` ((9.12), in the localized form of `ae_integral_gradY_localized_eq_zero`). -/
structure IsCellKernel (ρ M : ℝ) (h : Vec d → Vec d) (Dk : Vec d → Vec d → Vec d) : Prop where
  measurable_h : Measurable h
  norm_h : ∀ᵐ z, euclideanNorm (h z) ≤ 1
  measurable : Measurable fun q : Vec d × Vec d => Dk q.1 q.2
  lintegral_le : ∀ y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (Dk y z)) ≤ ENNReal.ofReal M
  support : ∀ y, ∀ᵐ z, z ∉ ball y ρ → Dk y z = 0
  integral_eq_zero : ∀ R : ℝ, 0 < R → ∀ᵐ z, z ∈ ball (0 : Vec d) R → ∀ i,
    ∫ y, (ball (0 : Vec d) (R + ρ)).indicator (fun y => Dk y z) y i = 0

/-- The flux of `h · Dk(y, ·)` through the cell `L j + [-L/2, L/2)^d`: the book's
`∫_{z + r□₀} w(r, t, y, z) dz` (AKM.txt 22243-22252). -/
def cellFlux (h : Vec d → Vec d) (Dk : Vec d → Vec d → Vec d) (L : ℝ) (j : LatticeIndex d)
    (y : Vec d) : ℝ :=
  ∫ z in latticeCell L j, dot (h z) (Dk y z)

variable {ρ M : ℝ} {h : Vec d → Vec d} {Dk : Vec d → Vec d → Vec d}

theorem IsCellKernel.measurable_slice (hk : IsCellKernel ρ M h Dk) (y : Vec d) :
    Measurable (Dk y) :=
  hk.measurable.comp measurable_prodMk_left

theorem IsCellKernel.integrable_dot (hk : IsCellKernel ρ M h Dk) (y : Vec d) :
    Integrable fun z => dot (h z) (Dk y z) := by
  have hN : Integrable fun z => euclideanNorm (Dk y z) :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp
        (measurable_euclideanNorm_c (hk.measurable_slice y))).aemeasurable
      ((hk.lintegral_le y).trans_lt ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ => ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  exact hN.mono' (measurable_dot_c hk.measurable_h (hk.measurable_slice y)).aestronglyMeasurable
    (hk.norm_h.mono fun z hz => by rw [Real.norm_eq_abs]; exact abs_dot_le_of_le_one hz)

theorem measurable_cellFlux (hk : IsCellKernel ρ M h Dk) (L : ℝ) (j : LatticeIndex d) :
    Measurable (cellFlux h Dk L j) := by
  have hm : Measurable fun q : Vec d × Vec d =>
      (latticeCell L j).indicator (fun z => dot (h z) (Dk q.1 z)) q.2 :=
    (measurable_dot_c (hk.measurable_h.comp measurable_snd) hk.measurable).indicator
      ((measurableSet_latticeCell L j).preimage measurable_snd)
  have e : cellFlux h Dk L j = fun y =>
      ∫ z, (latticeCell L j).indicator (fun z => dot (h z) (Dk y z)) z := funext fun y => by
    rw [cellFlux, integral_indicator (measurableSet_latticeCell L j)]
  rw [e]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- `|∫_{cell j} h · Dk(y, ·)| ≤ ∫_{cell j} |Dk(y, ·)|`. -/
theorem enorm_cellFlux_le (hk : IsCellKernel ρ M h Dk) (L : ℝ) (j : LatticeIndex d)
    (y : Vec d) :
    ENNReal.ofReal |cellFlux h Dk L j y| ≤
      ∫⁻ z in latticeCell L j, ENNReal.ofReal (euclideanNorm (Dk y z)) := by
  have hfin : ∫⁻ z in latticeCell L j, ENNReal.ofReal (euclideanNorm (Dk y z)) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans (hk.lintegral_le y)).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.norm_eq_abs, cellFlux]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hfin ?_)
  refine lintegral_mono_ae ((ae_restrict_of_ae hk.norm_h).mono fun z hz => ?_)
  rw [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (abs_dot_le_of_le_one hz)

theorem abs_cellFlux_le (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M) (L : ℝ)
    (j : LatticeIndex d) (y : Vec d) : |cellFlux h Dk L j y| ≤ M := by
  have h1 := ((enorm_cellFlux_le hk L j y).trans (setLIntegral_le_lintegral _ _)).trans
    (hk.lintegral_le y)
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h1

/-- **Support in `y`** (from (9.11)): the flux through the cell `L j + [-L/2, L/2)^d` vanishes for
`y` outside the cube of side `L + 2ρ` around `L j`. -/
theorem cellFlux_eq_zero_of_notMem (hk : IsCellKernel ρ M h Dk) {L : ℝ} (j : LatticeIndex d)
    {y : Vec d} (hy : y ∉ cube (L • latticeShift j) (L + 2 * ρ)) :
    cellFlux h Dk L j y = 0 := by
  simp only [cube, mem_ofPred_eq, not_forall, not_lt] at hy
  obtain ⟨i, hi⟩ := hy
  simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at hi
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_latticeCell L j),
    ae_restrict_of_ae (hk.support y)] with z hz hs
  have hzy : z ∉ ball y ρ := fun hb => by
    have h1 : euclideanNorm (z - y) < ρ := hb
    have h2 := abs_apply_le_euclideanNorm_c (z - y) i
    obtain ⟨h3, h4⟩ := hz i
    simp only [Pi.sub_apply] at h2
    have h5 := abs_lt.1 (h2.trans_lt h1)
    have h6 : |y i - L * (j i : ℝ)| < (L + 2 * ρ) / 2 := by
      rw [abs_lt]
      constructor <;> linarith [h5.1, h5.2]
    exact absurd hi (not_le.2 h6)
  rw [hs hzy, Pi.zero_apply]
  simp [dot]

/-- **`∫ cellFlux(y) dy = 0`** (AKM.txt 22258-22264, the second equality of (9.35)): Fubini on
`B × cell` and `∫ Dk(·, z) = 0`. -/
theorem integral_cellFlux_eq_zero (hk : IsCellKernel ρ M h Dk) {L : ℝ} (hL : 0 < L)
    (hρ : 0 < ρ) (j : LatticeIndex d) : ∫ y, cellFlux h Dk L j y = 0 := by
  set c : Vec d := L • latticeShift j with hc
  set N := cube c (L + 2 * ρ) with hN
  set R₀ : ℝ := euclideanNorm c + d * (L + 2 * ρ) + 1 with hR₀
  have hR₀pos : 0 < R₀ := by
    have := euclideanNorm_nonneg c
    positivity
  set B := ball (0 : Vec d) (R₀ + ρ) with hB
  set C := latticeCell L j with hC
  have hNball : ∀ x ∈ N, x ∈ ball (0 : Vec d) R₀ := by
    intro x hx
    show euclideanNorm (x - 0) < R₀
    rw [sub_zero]
    have h1 : euclideanNorm x ≤ euclideanNorm c + euclideanNorm (x - c) := by
      have := euclideanNorm_add_le' c (x - c)
      rwa [add_sub_cancel] at this
    have h3 : ∑ i, |(x - c) i| ≤ ∑ _i : Fin d, (L + 2 * ρ) := Finset.sum_le_sum fun i _ => by
      have := hx i
      simp only [Pi.sub_apply]
      linarith
    have h2 := euclideanNorm_le_sum_abs (x - c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    linarith
  have hNB : ∀ x ∈ N, x ∈ B := fun x hx => by
    have : euclideanNorm (x - 0) < R₀ := hNball x hx
    show euclideanNorm (x - 0) < R₀ + ρ
    linarith
  have hCN : C ⊆ N := fun x hx i => by
    obtain ⟨h1, h2⟩ := hx i
    simp only [hc, Pi.smul_apply, latticeShift, smul_eq_mul]
    rw [abs_lt]
    constructor <;> linarith
  have hBm : MeasurableSet B := (isOpen_ball_c 0 _).measurableSet
  have hCm : MeasurableSet C := measurableSet_latticeCell L j
  have hBfin : volume B < ⊤ := (volume_ball_ne_top' 0 _).lt_top
  -- the integrands on `B × C`
  set F : Vec d × Vec d → ℝ :=
    fun q => (B ×ˢ C).indicator (fun q => dot (h q.2) (Dk q.1 q.2)) q with hFdef
  set G : Fin d → Vec d × Vec d → ℝ :=
    fun i q => (B ×ˢ C).indicator (fun q => Dk q.1 q.2 i) q with hGdef
  have hFm : Measurable F :=
    (measurable_dot_c (hk.measurable_h.comp measurable_snd) hk.measurable).indicator
      (hBm.prod hCm)
  have hGm : ∀ i, Measurable (G i) := fun i =>
    ((measurable_pi_apply i).comp hk.measurable).indicator (hBm.prod hCm)
  have hfinite : ∀ (f : Vec d × Vec d → ℝ), Measurable f →
      (∀ y z, f (y, z) ≠ 0 → y ∈ B) →
      (∀ y, ∀ᵐ z, |f (y, z)| ≤ euclideanNorm (Dk y z)) → Integrable f (volume.prod volume) := by
    intro f hf hsupp hle
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hf.enorm.aemeasurable]
    calc ∫⁻ y, ∫⁻ z, ‖f (y, z)‖ₑ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal M) y :=
          lintegral_mono fun y => by
            by_cases hy : y ∈ B
            · rw [Set.indicator_of_mem hy]
              refine le_trans (lintegral_mono_ae ((hle y).mono fun z hz => ?_)) (hk.lintegral_le y)
              rw [Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hz
            · rw [Set.indicator_of_notMem hy]
              have : ∀ z, f (y, z) = 0 := fun z => by
                by_contra hne
                exact hy (hsupp y z hne)
              simp [this]
      _ = ENNReal.ofReal M * volume B := lintegral_indicator_const hBm _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have hFi : Integrable F (volume.prod volume) := by
    refine hfinite F hFm (fun y z hne => ?_) (fun y => hk.norm_h.mono fun z hz => ?_)
    · by_contra hy
      exact hne (Set.indicator_of_notMem (fun hq => hy hq.1) _)
    · show |(B ×ˢ C).indicator (fun q => dot (h q.2) (Dk q.1 q.2)) (y, z)| ≤ _
      by_cases hq : (y, z) ∈ B ×ˢ C
      · rw [Set.indicator_of_mem hq]
        exact abs_dot_le_of_le_one hz
      · rw [Set.indicator_of_notMem hq, abs_zero]
        exact euclideanNorm_nonneg _
  have hGi : ∀ i, Integrable (G i) (volume.prod volume) := fun i => by
    refine hfinite (G i) (hGm i) (fun y z hne => ?_) (fun y => Eventually.of_forall fun z => ?_)
    · by_contra hy
      exact hne (Set.indicator_of_notMem (fun hq => hy hq.1) _)
    · show |(B ×ˢ C).indicator (fun q => Dk q.1 q.2 i) (y, z)| ≤ _
      by_cases hq : (y, z) ∈ B ×ˢ C
      · rw [Set.indicator_of_mem hq]
        exact abs_apply_le_euclideanNorm_c _ _
      · rw [Set.indicator_of_notMem hq, abs_zero]
        exact euclideanNorm_nonneg _
  -- `∫ cellFlux = ∫∫ F`
  have hstep1 : ∫ y, cellFlux h Dk L j y = ∫ y, ∫ z, F (y, z) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ B
    · have e : (fun z => F (y, z)) = C.indicator (fun z => dot (h z) (Dk y z)) :=
        funext fun z => by
          by_cases hz : z ∈ C <;> simp [hFdef, hy, hz]
      simp only
      rw [e, integral_indicator hCm]
      rfl
    · have hyN : y ∉ N := fun h' => hy (hNB y h')
      have e : (fun z => F (y, z)) = fun _ => 0 := funext fun z => by
        simp [hFdef, hy]
      simp only
      rw [cellFlux_eq_zero_of_notMem hk j hyN, e, integral_zero]
  -- exchange, and `∫ F(·, z) = Σ hᵢ(z) ∫ 1_B Dkᵢ(·, z) = 0`
  have hswap : ∫ y, ∫ z, F (y, z) = ∫ z, ∫ y, F (y, z) :=
    integral_integral_swap (f := fun y z => F (y, z)) hFi
  have hGae : ∀ᵐ z, ∀ i, Integrable (fun y => G i (y, z)) :=
    ae_all_iff.2 fun i => (hGi i).prod_left_ae
  have hzero : ∀ᵐ z, ∫ y, F (y, z) = 0 := by
    filter_upwards [hGae, hk.integral_eq_zero R₀ hR₀pos] with z hGz hz0
    by_cases hzC : z ∈ C
    · have hsum : (fun y => F (y, z)) = fun y => ∑ i, h z i * G i (y, z) := funext fun y => by
        by_cases hy : y ∈ B
        · simp [hFdef, hGdef, hy, hzC, dot]
        · simp [hFdef, hGdef, hy]
      rw [hsum, integral_finsetSum _ fun i _ => (hGz i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have e : (fun y => G i (y, z)) = fun y => B.indicator (fun y => Dk y z) y i :=
        funext fun y => by
          by_cases hy : y ∈ B <;> simp [hGdef, hy, hzC]
      rw [e, hz0 (hNball z (hCN hzC)) i, mul_zero]
    · have e : (fun y => F (y, z)) = fun _ => 0 := funext fun y => by
        simp [hFdef, hzC]
      rw [e, integral_zero]
  rw [hstep1, hswap, integral_congr_ae hzero, integral_zero]

/-- **The cells split the flux** (the first equality of (9.35)). -/
theorem hasSum_cellFlux (hk : IsCellKernel ρ M h Dk) {L : ℝ} (hL : 0 < L) (y : Vec d) :
    HasSum (fun j => cellFlux h Dk L j y) (∫ z, dot (h z) (Dk y z)) :=
  hasSum_setIntegral_latticeCell hL (hk.integrable_dot y)

/-- **The cell pieces sum to the pairing**:
`∑_j ∫ cellFlux_j K = ∫ (∫ h · Dk(y, ·)) K(y) dy` for an integrable `K`. -/
theorem hasSum_integral_cellFlux_mul (hk : IsCellKernel ρ M h Dk) {L : ℝ} (hL : 0 < L)
    {K : Vec d → ℝ} (hK : Integrable K) :
    HasSum (fun j => ∫ y, cellFlux h Dk L j y * K y)
      (∫ y, (∫ z, dot (h z) (Dk y z)) * K y) := by
  set f : LatticeIndex d → Vec d → ℝ := fun j y => cellFlux h Dk L j y * K y with hfdef
  have hfm : ∀ j, AEStronglyMeasurable (f j) := fun j =>
    (measurable_cellFlux hk L j).aestronglyMeasurable.mul hK.1
  have hpt : ∀ y, ∑' j, ‖f j y‖ₑ ≤ ENNReal.ofReal M * ‖K y‖ₑ := fun y => by
    simp only [hfdef, enorm_mul]
    rw [ENNReal.tsum_mul_right]
    gcongr ?_ * _
    calc ∑' j, ‖cellFlux h Dk L j y‖ₑ
        ≤ ∑' j, ∫⁻ z in latticeCell L j, ENNReal.ofReal (euclideanNorm (Dk y z)) :=
          ENNReal.tsum_le_tsum fun j => by
            rw [Real.enorm_eq_ofReal_abs]
            exact enorm_cellFlux_le hk L j y
      _ = ∫⁻ z, ENNReal.ofReal (euclideanNorm (Dk y z)) := tsum_setLIntegral_latticeCell hL _
      _ ≤ ENNReal.ofReal M := hk.lintegral_le y
  have hf' : ∑' j, ∫⁻ y, ‖f j y‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun j => (hfm j).enorm]
    refine ((lintegral_mono hpt).trans_lt ?_).ne
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.2
  have hint := integral_tsum hfm hf'
  have hsum : Summable fun j => ∫ y, f j y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hf') fun j => ?_
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    exact lintegral_congr fun y => ofReal_norm _
  have e : (fun y => ∑' j, f j y) = fun y => (∫ z, dot (h z) (Dk y z)) * K y := funext fun y => by
    simp only [hfdef]
    rw [tsum_mul_right, (hasSum_cellFlux hk hL y).tsum_eq]
  rw [e] at hint
  rw [hint]
  exact hsum.hasSum

theorem integrable_cellFlux (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M) (L : ℝ)
    (j : LatticeIndex d) : Integrable (cellFlux h Dk L j) := by
  set N := cube (L • latticeShift j) (L + 2 * ρ)
  have hNm : MeasurableSet N := measurableSet_cube _ _
  have hNfin : volume N ≠ ⊤ := by
    rw [volume_cube_eq_ofReal_pow]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hon : IntegrableOn (cellFlux h Dk L j) N :=
    (integrableOn_const (C := M) hNfin).mono' (measurable_cellFlux hk L j).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_cellFlux_le hk hM L j y)
  refine ((integrable_indicator_iff hNm).2 hon).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ N
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, cellFlux_eq_zero_of_notMem hk j hy]

/-- Subtracting a constant from `K` does not change the cell piece (`∫ cellFlux = 0`). -/
theorem integral_cellFlux_mul_sub (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M) {L : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) {K : Vec d → ℝ} (hK : Integrable K) (j : LatticeIndex d)
    (c : ℝ) :
    ∫ y, cellFlux h Dk L j y * (K y - c) = ∫ y, cellFlux h Dk L j y * K y := by
  have hi := integrable_cellFlux hk hM L j
  have hiK : Integrable fun y => cellFlux h Dk L j y * K y :=
    hK.bdd_mul (measurable_cellFlux hk L j).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_cellFlux_le hk hM L j y)
  simp_rw [mul_sub]
  rw [integral_sub hiK (hi.mul_const c), integral_mul_const,
    integral_cellFlux_eq_zero hk hL hρ j, zero_mul, sub_zero]

/-- **The bound of a cell piece** (from (9.36)): `|∫ cellFlux_j (K - c)| ≤ M ∫_{Q_j} |K - c|`, with
`Q_j` the cube of side `2L` around `L j`, for `2ρ ≤ L`. -/
theorem abs_integral_cellFlux_mul_sub_le (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M) {L : ℝ}
    (hρL : 2 * ρ ≤ L) {K : Vec d → ℝ} (hK : Integrable K) (j : LatticeIndex d) (c : ℝ) :
    |∫ y, cellFlux h Dk L j y * (K y - c)| ≤
      M * ∫ y in cube (L • latticeShift j) (2 * L), |K y - c| := by
  set N := cube (L • latticeShift j) (L + 2 * ρ)
  set Q := cube (L • latticeShift j) (2 * L)
  have hNm : MeasurableSet N := measurableSet_cube _ _
  have hNQ : N ⊆ Q := fun y hy i => (hy i).trans_le (by linarith)
  have hQfin : volume Q ≠ ⊤ := by
    rw [volume_cube_eq_ofReal_pow]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hKc : IntegrableOn (fun y => |K y - c|) Q :=
    (hK.integrableOn.sub (integrableOn_const hQfin)).abs
  have hfi : IntegrableOn (fun y => |cellFlux h Dk L j y| * |K y - c|) N :=
    (hKc.mono_set hNQ).bdd_mul
      ((measurable_cellFlux hk L j).abs.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_cellFlux_le hk hM L j y)
  calc |∫ y, cellFlux h Dk L j y * (K y - c)|
      ≤ ∫ y, |cellFlux h Dk L j y| * |K y - c| := by
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        simp_rw [abs_mul]
    _ = ∫ y in N, |cellFlux h Dk L j y| * |K y - c| := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
        rw [cellFlux_eq_zero_of_notMem hk j hy, abs_zero, zero_mul]
    _ ≤ ∫ y in N, M * |K y - c| :=
        setIntegral_mono_on hfi ((hKc.mono_set hNQ).const_mul M) hNm
          fun y _ => mul_le_mul_of_nonneg_right (abs_cellFlux_le hk hM L j y) (abs_nonneg _)
    _ ≤ ∫ y in Q, M * |K y - c| :=
        setIntegral_mono_set (hKc.const_mul M)
          (Eventually.of_forall fun y => mul_nonneg hM (abs_nonneg _))
          (Eventually.of_forall hNQ)
    _ = M * ∫ y in Q, |K y - c| := integral_const_mul _ _

end Deterministic

end QSH
