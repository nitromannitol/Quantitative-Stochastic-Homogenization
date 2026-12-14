import QuantitativeStochasticHomogenization.AppB.W2p
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.AppB.InteriorH2
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch03.Sec03.SkewHessian
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct

/-!
# Lemma B.17 (interior `H²` estimate)

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.17 (AKM.txt 28560-28571), statement
`lemma_B_17_statement` (statement approved by lc-coord2 2026-12-13 on lc-chk's MATCH, qa-b17,
NOTE 1 (a)), proof `lemma_B_17`.

The printed proof: "Since `∂_j u` satisfies the equation `-Δ∂_j u = ∂_j f`, the Caccioppoli estimate
(Lemma C.2) gives the result." It is followed step by step:

* `hasWeakDivergence_coord_of_laplacian`: the differentiated equation. If `∂_j u` has a weak
  gradient `G` in `V`, then `∇·(G + f e_j) = 0` weakly in `V`, i.e. `-Δ∂_j u = ∂_j f` with the
  right side `∂_j f = ∇·(f e_j) ∈ H^{-1}`, the form taken by `interiorCaccioppoli`
  (`h = f + ∇·F`), with `‖∇·(f e_j)‖_{H̲^{-1}} ≤ ‖f‖_{L̲²}` (Remark B.6,
  `negativeSobolevOneNorm_zero_le`).
* Filled gap (Lemma B.17): the print presupposes `∂_j u ∈ H¹_loc(B_1)`. It is supplied by the
  interior `H²` lemma `exists_isW2p_of_hasWeakDivergence_of_isCompact_closure` (`B = I`, on every
  `V ⋐ B_1`); this is also the conclusion `u ∈ H²_loc(B_1)`. Its own bound is not used.
* Filled gap (Lemma B.17): Lemma C.2 bounds `∇v` on `B_{r/2}` by `v` on `B_r`; to reach `B_{1/2}`
  with `∂_j u ∈ H¹` only on `B_{3/4}`, it is applied on the balls `B_{1/4}(z) ⊆ B_{3/4}` of a finite
  cover of `B_{1/2}` by balls `B_{1/8}(z)` (`b17_hess_bound`).
* Filled gap (Lemma B.17): the right side of (B.12) has `‖u‖_{L²(B_1)}`, while Lemma C.2 for `∂_j u`
  gives `‖∂_j u‖_{L²(B_{3/4})}`; this is bounded by Lemma C.2 for `u` itself (right side `f`) on a
  finite cover of `B_{3/4}` by balls `B_{1/8}(z)` with `B_{1/4}(z) ⊆ B_1` (`b17_grad_bound`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Lemma B.17 (interior `H²` estimate)**, (B.12). For `d ≥ 2` there is `C(d)` such that if
`f ∈ L²(B_1)` and `u ∈ H¹(B_1)` (weak gradient `Du`) solve `-Δu = f` weakly in `B_1`, then
`u ∈ H²_loc(B_1)` (`u ∈ H²(V)` for every `V` with `closure V ⊆ B_1`) and
`‖u‖_{H²(B_{1/2})} ≤ C (‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)})`.

AKM.txt 28560-28569: "There exists C(d) < ∞ such that if f ∈ L²(B_1) and u ∈ H¹(B_1) satisfy the
Poisson equation −Δu = f in B_1, then u ∈ H²_loc(B_1) and
‖u‖_{H²(B_{1/2})} ⩽ C (‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)})."

Reading: `-Δu = f` is weak, `∇·∇u = -f` against `C^∞_c(B_1)` tests; `u ∈ H²_loc(B_1)` is
`u ∈ H²(V)` for every `V` with `closure V ⊆ B_1` (second derivatives per `V`, unique a.e. on `V`);
the `H²` norm is `w2pNorm` (within a factor `2` of (B.1)); `C` is chosen before `f`, `u`, `Du`.

`2 ≤ d`: the printed Lemma B.17 carries no hypothesis on d (it also holds for d = 1); `2 ≤ d` is
the library's standing convention, as in `proposition_B_18_statement` (lc-chk qa-b17 NOTE 1,
option (a)). -/
def lemma_B_17_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f u : Vec d → ℝ) (Du : Vec d → Vec d), MemLp f 2 (volume.restrict (ball 0 1)) →
      H1 (ball 0 1) u Du → HasWeakDivergence (ball 0 1) Du (fun x => -f x) →
      (∀ V : Set (Vec d), closure V ⊆ ball 0 1 →
        ∃ D2u : Fin d → Vec d → Vec d, IsW2p V 2 u Du D2u) ∧
      ∃ D2u : Fin d → Vec d → Vec d, IsW2p (ball 0 (1 / 2)) 2 u Du D2u ∧
        w2pNorm (ball 0 (1 / 2)) 2 u Du D2u ≤
          ENNReal.ofReal C * (eLpNorm u 2 (volume.restrict (ball 0 1)) +
            eLpNorm f 2 (volume.restrict (ball 0 1)))

/-! ### The differentiated equation -/

/-- **The differentiated equation** (AKM 28570): if `∇·∇u = -f` weakly in `V` and `∂_j u` has the
weak gradient `G` in `V`, then `-Δ(∂_j u) = ∂_j f`, i.e. `∇·(G + f e_j) = 0` weakly in `V`. -/
theorem hasWeakDivergence_coord_of_laplacian {V : Set (Vec d)} {u f : Vec d → ℝ}
    {Du G : Vec d → Vec d} {j : Fin d} (hu : HasWeakGradient V u Du)
    (hG : HasWeakGradient V (fun x => Du x j) G)
    (heq : HasWeakDivergence V Du (fun x => -f x)) :
    HasWeakDivergence V (fun x => G x + f x • unitVector j) (fun _ => 0) := by
  have hf : LocallyIntegrableOn f V volume := by
    convert heq.2.1.neg using 1
    funext x
    simp
  refine ⟨fun i => ?_, (locallyIntegrable_const 0).locallyIntegrableOn V, fun φ hφ => ?_⟩
  · have e : (fun x => (G x + f x • unitVector j) i) = fun x => G x i + unitVector j i • f x :=
      funext fun x => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact (hG i).2.1.add (hf.smul (unitVector j i))
  have hφj := isSpatialTest_coordinateDerivative hφ j
  have h2 : ContDiff ℝ 2 φ := hφ.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hjk : ∀ k, coordinateDerivative j (coordinateDerivative k φ) =
      coordinateDerivative k (coordinateDerivative j φ) := fun k =>
    funext fun y => coordinateDerivative_comm_of_contDiff_two h2 j k y
  have hk : ∀ k, ∫ x in V, G x k * coordinateDerivative k φ x =
      -∫ x in V, Du x k * coordinateDerivative k (coordinateDerivative j φ) x := by
    intro k
    have hφk := isSpatialTest_coordinateDerivative hφ k
    have hφkk := isSpatialTest_coordinateDerivative hφk k
    have hφkj := isSpatialTest_coordinateDerivative hφj k
    have a := (hG k).2.2 _ hφk
    have b := (hu j).2.2 _ hφkk
    have c := (hu k).2.2 _ hφkj
    have e : coordinateDerivative j (coordinateDerivative k (coordinateDerivative k φ)) =
        coordinateDerivative k (coordinateDerivative k (coordinateDerivative j φ)) := by
      funext x
      rw [coordinateDerivative_comm_of_contDiff_two
        (hφk.1.of_le (WithTop.coe_le_coe.2 le_top)) j k x,
        hjk k]
    rw [e] at b
    simp only at a b c
    linarith
  have hint1 : ∀ k, IntegrableOn
      (fun x => Du x k * coordinateDerivative k (coordinateDerivative j φ) x) V := fun k =>
    integrableOn_mul_spatialTest (hu k).2.1 (isSpatialTest_coordinateDerivative hφj k)
  have hint2 : ∀ k, IntegrableOn (fun x => G x k * coordinateDerivative k φ x) V := fun k =>
    integrableOn_mul_spatialTest (hG k).2.1 (isSpatialTest_coordinateDerivative hφ k)
  have hint3 : IntegrableOn (fun x => f x * coordinateDerivative j φ x) V :=
    integrableOn_mul_spatialTest hf hφj
  have e1 : ∫ x in V, dot (Du x) (gradient (coordinateDerivative j φ) x) =
      ∑ k, ∫ x in V, Du x k * coordinateDerivative k (coordinateDerivative j φ) x := by
    unfold dot gradient
    exact integral_finsetSum _ fun k _ => hint1 k
  have e2 : ∫ x in V, dot (G x + f x • unitVector j) (gradient φ x) =
      (∑ k, ∫ x in V, G x k * coordinateDerivative k φ x) +
        ∫ x in V, f x * coordinateDerivative j φ x := by
    rw [← integral_finsetSum _ fun k _ => hint2 k,
      ← integral_add (integrable_finsetSum _ fun k _ => hint2 k) hint3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [dot, gradient, unitVector, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have heqj := heq.2.2 _ hφj
  have hneg : ∫ x in V, -f x * coordinateDerivative j φ x =
      -∫ x in V, f x * coordinateDerivative j φ x := by
    rw [← integral_neg]
    simp only [neg_mul]
  rw [e1, hneg] at heqj
  rw [e2, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib, heqj]
  simp

/-! ### Lemma C.2 on small balls, unnormalized -/

/-- The identity coefficient field `a = I` (the Laplacian). -/
private def b17IdField (d : ℕ) : CoefficientField d 1 where
  field := fun _ => 1
  locally_integrable := fun i j => locallyIntegrable_const _
  symmetric := fun _ => Matrix.transpose_one
  elliptic := fun _ ξ => by simp [Matrix.one_mulVec, euclideanSq]

/-- The mean minimizes the `L²` distance to constants: `‖v - (v)_U‖_{L̲²(U)} ≤ ‖v‖_{L̲²(U)}`. -/
private theorem b17_scalarRms_sub_average_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : μ S ≠ ⊤) {f : X → ℝ} (hf : MemLp f 2 (μ.restrict S)) :
    scalarRms μ S (fun z => f z - ⨍ w in S, f w ∂μ) ≤ scalarRms μ S f := by
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  by_cases h0 : μ S = 0
  · have hz : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr h0
    simp only [hz, average_zero_measure, le_refl]
  have hfin : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS
  have hA : 0 < μ.real S := ENNReal.toReal_pos h0 hS
  set c := ⨍ w in S, f w ∂μ with hc
  have hi1 : Integrable f (μ.restrict S) := hf.integrable one_le_two
  have hi2 : Integrable (fun z => f z ^ 2) (μ.restrict S) := hf.integrable_sq
  have hcI : ∫ z in S, f z ∂μ = c * μ.real S := by
    rw [hc, setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_mul_cancel₀ _ hA.ne']
  have hexp : ∫ z in S, (f z - c) ^ 2 ∂μ =
      ∫ z in S, f z ^ 2 ∂μ - 2 * c * ∫ z in S, f z ∂μ + c ^ 2 * μ.real S := by
    have e : (fun z => (f z - c) ^ 2) = fun z => (f z ^ 2 - 2 * c * f z) + c ^ 2 := by
      funext z
      ring
    have hi3 : Integrable (fun z => f z ^ 2 - 2 * c * f z) (μ.restrict S) :=
      hi2.sub (hi1.const_mul (2 * c))
    rw [e, integral_add hi3 (integrable_const (c ^ 2)),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hA.le)
  rw [hexp, hcI]
  nlinarith [sq_nonneg c, hA]

/-- The volume of `B_r(z)` does not depend on `z`. -/
private theorem b17_volume_ball (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (volume (ball z r)).toReal = (volume (ball (0 : Vec d) r)).toReal := by
  rw [ball_eq_euclideanBall z hr, ball_eq_euclideanBall 0 hr,
    PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos z hr,
    PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr]

/-- `x_i² ≤ |x|²`. -/
private theorem b17_sq_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  rw [← sq_euclideanNorm, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_euclideanNorm x i) 2

private theorem b17_integrable_euclideanSq {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 μ) : Integrable (fun x => euclideanSq (G x)) μ := by
  unfold euclideanSq dot
  exact integrable_finsetSum _ fun i _ => by simpa [sq] using (hG.eval i).integrable_sq

private theorem b17_eLpNorm_two {μ : Measure (Vec d)} {f : Vec d → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

/-- `∫_U G_i² ≤ ∫_W |G|²` for `U ⊆ W`. -/
private theorem b17_setIntegral_coord_le {U W : Set (Vec d)} (hUW : U ⊆ W) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict W)) (i : Fin d) :
    ∫ x in U, G x i ^ 2 ≤ ∫ x in W, euclideanSq (G x) := by
  have hI := b17_integrable_euclideanSq hG
  calc ∫ x in U, G x i ^ 2 ≤ ∫ x in U, euclideanSq (G x) :=
        integral_mono ((hG.eval i).integrable_sq.mono_measure (Measure.restrict_mono hUW le_rfl))
          (hI.mono_measure (Measure.restrict_mono hUW le_rfl)) fun x => b17_sq_le_euclideanSq _ i
    _ ≤ _ := setIntegral_mono_set hI (Eventually.of_forall fun x => zero_le_euclideanSq _)
        hUW.eventuallyLE

/-- `∫_U g² ≤ ∫_W g²` for `U ⊆ W`. -/
private theorem b17_setIntegral_sq_mono {U W : Set (Vec d)} (hUW : U ⊆ W) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict W)) : ∫ x in U, g x ^ 2 ≤ ∫ x in W, g x ^ 2 :=
  setIntegral_mono_set hg.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    hUW.eventuallyLE

/-- The closed ball `{|x| ≤ r}` is compact. -/
private theorem b17_isCompact_cball (r : ℝ) : IsCompact {x : Vec d | euclideanNorm x ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le euclideanNorm_continuous continuous_const) ?_
  refine (isBounded_ball (0 : Vec d) (r + 1)).subset fun x hx => ?_
  show euclideanNorm (x - 0) < r + 1
  rw [sub_zero]
  exact lt_of_le_of_lt hx (by linarith)

private theorem b17_ball_subset_cball (r : ℝ) :
    ball (0 : Vec d) r ⊆ {x : Vec d | euclideanNorm x ≤ r} := fun x hx => by
  have h : euclideanNorm (x - 0) < r := hx
  rw [sub_zero] at h
  exact h.le

private theorem b17_isCompact_closure {V : Set (Vec d)} {r : ℝ} (hV : closure V ⊆ ball 0 r) :
    IsCompact (closure V) :=
  (b17_isCompact_cball r).of_isClosed_subset isClosed_closure (hV.trans (b17_ball_subset_cball r))

private theorem b17_closure_ball_subset {r s : ℝ} (hrs : r < s) :
    closure (ball (0 : Vec d) r) ⊆ ball 0 s := by
  refine (closure_minimal (b17_ball_subset_cball r)
    (isClosed_le euclideanNorm_continuous continuous_const)).trans fun x hx => ?_
  show euclideanNorm (x - 0) < s
  rw [sub_zero]
  exact lt_of_le_of_lt hx hrs

private theorem b17_ball_mono {r s : ℝ} (hrs : r ≤ s) : ball (0 : Vec d) r ⊆ ball 0 s :=
  fun _ hx => lt_of_lt_of_le hx hrs

/-- `B_r(z) ⊆ B_{ρ + r}` for `|z| ≤ ρ`. -/
private theorem b17_ball_subset {z : Vec d} {ρ r : ℝ} (hz : euclideanNorm z ≤ ρ) :
    ball z r ⊆ ball 0 (ρ + r) := fun x hx => by
  have h1 : euclideanNorm (x - z) < r := hx
  show euclideanNorm (x - 0) < ρ + r
  have h2 := euclideanNorm_add_le_add (x - z) z
  rw [sub_add_cancel] at h2
  rw [sub_zero]
  linarith

/-- A finite cover of `B_ρ` by balls `B_{1/8}(z)` with `|z| ≤ ρ`. -/
private theorem b17_exists_cover (ρ : ℝ) : ∃ t : Finset (Vec d), (∀ z ∈ t, euclideanNorm z ≤ ρ) ∧
    ∀ x ∈ ball (0 : Vec d) ρ, ∃ z ∈ t, x ∈ ball z (1 / 8) := by
  obtain ⟨t, ht, hcov⟩ := (b17_isCompact_cball (d := d) ρ).elim_nhds_subcover
    (fun z => ball z (1 / 8)) fun z _ => (isOpen_ball z _).mem_nhds (mem_ball_self z (by norm_num))
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov (b17_ball_subset_cball ρ hx))
  exact ⟨z, hz, hxz⟩

/-- The integral of a nonnegative function over a covered set is at most the sum over the
cover. -/
private theorem b17_setIntegral_le_sum_of_cover (F : Finset (Vec d)) {T S : Set (Vec d)}
    (C : Vec d → Set (Vec d)) {f : Vec d → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfT : IntegrableOn f T)
    (hS : MeasurableSet S) (hST : S ⊆ T) (hC : ∀ p ∈ F, MeasurableSet (C p))
    (hCT : ∀ p ∈ F, C p ⊆ T) (hcov : ∀ z ∈ S, ∃ p ∈ F, z ∈ C p) :
    ∫ z in S, f z ≤ ∑ p ∈ F, ∫ z in C p, f z := by
  have hint : ∀ p ∈ F, Integrable ((C p).indicator f) volume := fun p hp =>
    (integrable_indicator_iff (hC p hp)).2 (hfT.mono_set (hCT p hp))
  have hsum : ∑ p ∈ F, ∫ z in C p, f z = ∫ z, ∑ p ∈ F, (C p).indicator f z := by
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun p hp => (integral_indicator (hC p hp)).symm
  rw [hsum, ← integral_indicator hS]
  refine integral_mono ((integrable_indicator_iff hS).2 (hfT.mono_set hST))
    (integrable_finsetSum _ hint) fun z => ?_
  by_cases hz : z ∈ S
  · obtain ⟨p, hp, hzp⟩ := hcov z hz
    rw [indicator_of_mem hz]
    calc f z = (C p).indicator f z := (indicator_of_mem hzp f).symm
      _ ≤ ∑ q ∈ F, (C q).indicator f z :=
          Finset.single_le_sum (f := fun q => (C q).indicator f z)
            (fun q _ => indicator_nonneg (fun z _ => hf0 z) z) hp
  · rw [indicator_of_notMem hz]
    exact Finset.sum_nonneg fun q _ => indicator_nonneg (fun z _ => hf0 z) z

/-- `‖v‖²_{L̲²(B_r(z))} = ‖v‖²_{L²(B_r(z))} / |B_r|`. -/
private theorem b17_setAverage_sq (z : Vec d) {r : ℝ} (hr : 0 < r) (v : Vec d → ℝ) :
    ⨍ x in ball z r, v x ^ 2 =
      (∫ x in ball z r, v x ^ 2) / (volume (ball (0 : Vec d) r)).toReal := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def, b17_volume_ball z hr, inv_mul_eq_div]

/-- **Lemma C.2 for `-Δ` on `B_{1/4}(z)`, unnormalized**: for `v ∈ H¹(B_{1/4}(z))` with
`∇·(∇v + F) = -h` and `‖h + ∇·F‖_{H̲^{-1}(B_{1/4}(z))} ≤ N`,
`‖∇v‖²_{L²(B_{1/8}(z))} ≤ K (‖v‖²_{L²(B_{1/4}(z))} + N²)`, `K(d)` (`interiorCaccioppoli`). -/
private theorem b17_caccioppoli : ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Vec d) (v : Vec d → ℝ)
    (g : Vec d → Vec d) (h : Vec d → ℝ) (F : Vec d → Vec d) (N : ℝ), 0 ≤ N →
    MemLp v 2 (volume.restrict (ball z (1 / 4))) →
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball z (1 / 4)))) →
    HasWeakGradient (ball z (1 / 4)) v g → MemLp h 2 (volume.restrict (ball z (1 / 4))) →
    (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball z (1 / 4)))) →
    HasWeakDivergence (ball z (1 / 4)) (fun x => g x + F x) (fun x => -h x) →
    negativeSobolevOneNorm 2 (ball z (1 / 4)) h F ≤ ENNReal.ofReal N →
    ∫ x in ball z (1 / 8), euclideanSq (g x) ≤
      K * ((∫ x in ball z (1 / 4), v x ^ 2) + N ^ 2) := by
  obtain ⟨C, hC, hCacc⟩ := interiorCaccioppoli (d := d) (Λ := 1) le_rfl
  set V4 := (volume (ball (0 : Vec d) (1 / 4))).toReal with hV4
  set V8 := (volume (ball (0 : Vec d) (1 / 8))).toReal with hV8
  have hV4p : 0 < V4 := ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by norm_num))
    (volume_ball_ne_top' 0 _)
  have hV8p : 0 < V8 := ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by norm_num))
    (volume_ball_ne_top' 0 _)
  refine ⟨2 * C ^ 2 * V8 * (16 / V4 + 1), by positivity,
    fun z v g h F N hN hv hg hw hh hF hdiv hneg => ?_⟩
  have hdiv' : HasWeakDivergence (ball z (1 / 4))
      (fun x => ((b17IdField d) x).mulVec (g x) + F x) (fun x => -h x) := by
    have e : (fun x => ((b17IdField d) x).mulVec (g x) + F x) = fun x => g x + F x :=
      funext fun x => by
        change (1 : Mat d).mulVec (g x) + F x = g x + F x
        rw [Matrix.one_mulVec]
    rw [e]
    exact hdiv
  have hc := hCacc z (1 / 4) (by norm_num) (b17IdField d) v g h F hv hg hw hh hF hdiv'
  rw [show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num, show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at hc
  set X := vectorRms volume (ball z (1 / 8)) g with hX
  set Y := scalarRms volume (ball z (1 / 4)) (fun x => v x - ⨍ y in ball z (1 / 4), v y)
    with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hXY : X ≤ C * (4 * Y + N) := by
    have h1 := hc.trans (mul_le_mul' le_rfl (add_le_add le_rfl hneg))
    rw [← ENNReal.ofReal_add (by positivity) hN, ← ENNReal.ofReal_mul hC.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  set I := ∫ x in ball z (1 / 4), v x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hYv : Y ^ 2 ≤ I / V4 := by
    have h1 := b17_scalarRms_sub_average_le (volume_ball_ne_top' z (1 / 4)) hv
    have h2 : scalarRms volume (ball z (1 / 4)) v ^ 2 = I / V4 := by
      unfold scalarRms
      rw [b17_setAverage_sq z (by norm_num), ← hV4, ← hI, Real.sq_sqrt (by positivity)]
    rw [← h2]
    exact pow_le_pow_left₀ hY0 h1 2
  have hXs : ∫ x in ball z (1 / 8), euclideanSq (g x) = V8 * X ^ 2 := by
    have e : X ^ 2 = (∫ x in ball z (1 / 8), euclideanSq (g x)) / V8 := by
      rw [hX, vectorRms, setAverage_eq, smul_eq_mul, measureReal_def,
        b17_volume_ball z (by norm_num), ← hV8, inv_mul_eq_div, Real.sq_sqrt]
      exact div_nonneg (integral_nonneg fun _ => zero_le_euclideanSq _) hV8p.le
    rw [e]
    field_simp
  rw [hXs]
  have hX2 : X ^ 2 ≤ (C * (4 * Y + N)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hXY 2
  have hYN : (4 * Y + N) ^ 2 ≤ 2 * (16 * Y ^ 2 + N ^ 2) := by nlinarith [sq_nonneg (4 * Y - N)]
  have h16 : 16 * Y ^ 2 ≤ 16 * (I / V4) := by linarith
  have hfin : 16 * (I / V4) + N ^ 2 ≤ (16 / V4 + 1) * (I + N ^ 2) := by
    have : 16 * (I / V4) = 16 / V4 * I := by ring
    rw [this]
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hV4p.le, sq_nonneg N]
  calc V8 * X ^ 2 ≤ V8 * (C ^ 2 * (2 * (16 * Y ^ 2 + N ^ 2))) := by
        gcongr
        rw [mul_pow] at hX2
        exact hX2.trans (mul_le_mul_of_nonneg_left hYN (sq_nonneg C))
    _ ≤ V8 * (C ^ 2 * (2 * ((16 / V4 + 1) * (I + N ^ 2)))) := by gcongr; linarith
    _ = 2 * C ^ 2 * V8 * (16 / V4 + 1) * (I + N ^ 2) := by ring

/-! ### The two Caccioppoli steps -/

/-- **`‖∇u‖_{L²(B_{3/4})}` by Lemma C.2 for `u`** (filled gap (Lemma B.17)): Lemma C.2 for `-Δu = f`
on the balls `B_{1/4}(z) ⊆ B_1` of a finite cover of `B_{3/4}` by balls `B_{1/8}(z)`, with
`‖f‖_{H̲^{-1}(B_{1/4}(z))} ≤ |B_{1/4}|^{1/d} ‖f‖_{L̲²(B_{1/4}(z))}`. -/
private theorem b17_grad_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f u : Vec d → ℝ) (Du : Vec d → Vec d),
    MemLp f 2 (volume.restrict (ball 0 1)) → H1 (ball 0 1) u Du →
    HasWeakDivergence (ball 0 1) Du (fun x => -f x) →
    ∫ x in ball 0 (3 / 4), euclideanSq (Du x) ≤
      K * ((∫ x in ball 0 1, u x ^ 2) + ∫ x in ball 0 1, f x ^ 2) := by
  obtain ⟨Kc, hKc, hcac⟩ := b17_caccioppoli (d := d)
  obtain ⟨t, ht, hcov⟩ := b17_exists_cover (d := d) (3 / 4)
  set V4 := (volume (ball (0 : Vec d) (1 / 4))).toReal with hV4
  have hV4p : 0 < V4 := ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by norm_num))
    (volume_ball_ne_top' 0 _)
  set c4 := V4 ^ ((1 : ℝ) / d) with hc4
  refine ⟨t.card * (Kc * (1 + c4 ^ 2 / V4)), by positivity, fun f u Du hf hu heq => ?_⟩
  set A := ∫ x in ball 0 1, u x ^ 2 with hA
  set Fq := ∫ x in ball 0 1, f x ^ 2 with hFq
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hFq0 : 0 ≤ Fq := integral_nonneg fun _ => sq_nonneg _
  have hball : ∀ z ∈ t, ∫ x in ball z (1 / 8), euclideanSq (Du x) ≤
      Kc * (1 + c4 ^ 2 / V4) * (A + Fq) := by
    intro z hz
    have hs : ball z (1 / 4) ⊆ ball (0 : Vec d) 1 := fun x hx => by
      have := b17_ball_subset (r := 1 / 4) (ht z hz) hx
      norm_num at this
      exact this
    have hU0 : volume (ball z (1 / 4)) ≠ 0 := volume_ball_ne_zero' z (by norm_num)
    have hfU : MemLp f 2 (volume.restrict (ball z (1 / 4))) :=
      hf.mono_measure (Measure.restrict_mono hs le_rfl)
    have huU := hu.mono hs
    have hN := negativeSobolevOneNorm_two_le hU0 (volume_ball_ne_top' z _) hfU
    rw [b17_volume_ball z (by norm_num), ← hV4, eLpMeanNormOn_two_eq_ofReal_sqrt hU0 hfU,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← hc4] at hN
    have h := hcac z u Du f 0 _ (by positivity) huU.1 (fun i => huU.2.1.eval i) huU.2.2 hfU
      (fun i => by simp) (by simpa using TwoScale.hasWeakDivergence_mono hs heq) hN
    have hN2 : (c4 * √(⨍ x in ball z (1 / 4), f x ^ 2)) ^ 2 ≤ c4 ^ 2 / V4 * Fq := by
      rw [mul_pow, b17_setAverage_sq z (by norm_num), ← hV4,
        Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hV4p.le),
        mul_div_assoc', div_mul_eq_mul_div]
      gcongr
      exact b17_setIntegral_sq_mono hs hf
    have hu4 := b17_setIntegral_sq_mono hs hu.1
    calc _ ≤ Kc * ((∫ x in ball z (1 / 4), u x ^ 2) +
          (c4 * √(⨍ x in ball z (1 / 4), f x ^ 2)) ^ 2) := h
      _ ≤ Kc * (A + c4 ^ 2 / V4 * Fq) := by gcongr
      _ ≤ Kc * (1 + c4 ^ 2 / V4) * (A + Fq) := by
          have : 0 ≤ c4 ^ 2 / V4 := by positivity
          nlinarith [mul_nonneg hKc this, mul_nonneg (mul_nonneg hKc this) hA0, mul_nonneg hKc hFq0]
  have hsub : ball (0 : Vec d) (3 / 4) ⊆ ball 0 1 := b17_ball_mono (by norm_num)
  calc ∫ x in ball 0 (3 / 4), euclideanSq (Du x)
      ≤ ∑ z ∈ t, ∫ x in ball z (1 / 8), euclideanSq (Du x) :=
        b17_setIntegral_le_sum_of_cover t (T := ball 0 1) (fun z => ball z (1 / 8))
          (fun x => zero_le_euclideanSq _) (b17_integrable_euclideanSq hu.2.1)
          (measurableSet_ball 0 _) hsub (fun z _ => measurableSet_ball z _)
          (fun z hz x hx => by
            have := b17_ball_subset (r := 1 / 8) (ht z hz) hx
            exact b17_ball_mono (by norm_num) this) hcov
    _ ≤ ∑ _z ∈ t, Kc * (1 + c4 ^ 2 / V4) * (A + Fq) := Finset.sum_le_sum hball
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The identity field is elliptic with constants `[1, 1]` and Lipschitz with constant `0`. -/
private theorem b17_id_hyps (W : Set (Vec d)) :
    (∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ ((fun _ => (1 : Mat d)) x *ᵥ ξ)) ∧
    (∀ x ∈ W, ∀ ξ, euclideanNorm ((fun _ => (1 : Mat d)) x *ᵥ ξ) ≤ 1 * euclideanNorm ξ) ∧
    (∀ x ∈ W, ∀ y ∈ W, ∀ ξ, euclideanNorm (((fun _ => (1 : Mat d)) x - (fun _ => 1) y) *ᵥ ξ) ≤
      0 * euclideanNorm (x - y) * euclideanNorm ξ) :=
  ⟨fun _ _ ξ => by simp [euclideanSq], fun _ _ ξ => by simp,
    fun _ _ _ _ ξ => by simp [euclideanNorm, euclideanSq, dot]⟩

/-- **The printed step: Lemma C.2 for `∂_j u`** (AKM 28570-28571). With `∂_j u ∈ H¹(B_{3/4})` from
the interior `H²` lemma (filled gap (Lemma B.17): the print presupposes it), `-Δ∂_j u = ∂_j f`
(`hasWeakDivergence_coord_of_laplacian`) and Lemma C.2 with the right side `∂_j f = ∇·(f e_j)`,
`‖∇·(f e_j)‖_{H̲^{-1}} ≤ ‖f‖_{L̲²}` (Remark B.6), on the balls `B_{1/4}(z) ⊆ B_{3/4}` of a finite
cover of `B_{1/2}` by balls `B_{1/8}(z)`:
`‖∇∂_j u‖²_{L²(B_{1/2})} ≤ K (‖∇u‖²_{L²(B_{3/4})} + ‖f‖²_{L²(B_1)})`. -/
private theorem b17_hess_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f u : Vec d → ℝ) (Du : Vec d → Vec d),
    MemLp f 2 (volume.restrict (ball 0 1)) → H1 (ball 0 1) u Du →
    HasWeakDivergence (ball 0 1) Du (fun x => -f x) →
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p (ball 0 (3 / 4)) 2 u Du D2u ∧ ∀ j,
      ∫ x in ball 0 (1 / 2), euclideanSq (D2u j x) ≤
        K * ((∫ x in ball 0 (3 / 4), euclideanSq (Du x)) + ∫ x in ball 0 1, f x ^ 2) := by
  obtain ⟨Kc, hKc, hcac⟩ := b17_caccioppoli (d := d)
  obtain ⟨t, ht, hcov⟩ := b17_exists_cover (d := d) (1 / 2)
  have h34 : closure (ball (0 : Vec d) (3 / 4)) ⊆ ball 0 1 := b17_closure_ball_subset (by norm_num)
  obtain ⟨C₁, -, hH2⟩ := exists_isW2p_of_hasWeakDivergence_of_isCompact_closure (isOpen_ball 0 1)
    (b17_isCompact_closure h34) h34 1 0
  set V4 := (volume (ball (0 : Vec d) (1 / 4))).toReal with hV4
  have hV4p : 0 < V4 := ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by norm_num))
    (volume_ball_ne_top' 0 _)
  refine ⟨t.card * (Kc * (1 + 1 / V4)), by positivity, fun f u Du hf hu heq => ?_⟩
  obtain ⟨hc, hb, hl⟩ := b17_id_hyps (d := d) (ball 0 1)
  obtain ⟨D2u, hD, -⟩ := hH2 (fun _ => 1) u Du f hc hb hl hu hf (by simpa using heq)
  refine ⟨D2u, hD, fun j => ?_⟩
  set G := ∫ x in ball 0 (3 / 4), euclideanSq (Du x) with hG
  set Fq := ∫ x in ball 0 1, f x ^ 2 with hFq
  have hG0 : 0 ≤ G := integral_nonneg fun _ => zero_le_euclideanSq _
  have hFq0 : 0 ≤ Fq := integral_nonneg fun _ => sq_nonneg _
  have h341 : ball (0 : Vec d) (3 / 4) ⊆ ball 0 1 := b17_ball_mono (by norm_num)
  have hball : ∀ z ∈ t, ∫ x in ball z (1 / 8), euclideanSq (D2u j x) ≤
      Kc * (1 + 1 / V4) * (G + Fq) := by
    intro z hz
    have hs : ball z (1 / 4) ⊆ ball (0 : Vec d) (3 / 4) := fun x hx => by
      have := b17_ball_subset (r := 1 / 4) (ht z hz) hx
      norm_num at this
      exact this
    have hs1 := hs.trans h341
    have hU0 : volume (ball z (1 / 4)) ≠ 0 := volume_ball_ne_zero' z (by norm_num)
    have hfU : MemLp f 2 (volume.restrict (ball z (1 / 4))) :=
      hf.mono_measure (Measure.restrict_mono hs1 le_rfl)
    have hFU : ∀ i, MemLp (fun x => (f x • unitVector j) i) 2
        (volume.restrict (ball z (1 / 4))) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hfU.mul_const _
    have hN := negativeSobolevOneNorm_zero_le hU0 one_lt_two (H := fun x => f x • unitVector j)
      (by rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hFU)
    have hnorm : (fun x => euclideanNorm (f x • unitVector j)) = fun x => |f x| :=
      funext fun x => by
        rw [← Real.sqrt_sq_eq_abs]
        unfold euclideanNorm
        congr 1
        simp [euclideanSq, dot, unitVector, Pi.single_apply, sq]
    have hfa : MemLp (fun x => |f x|) 2 (volume.restrict (ball z (1 / 4))) := by
      simpa [Real.norm_eq_abs] using hfU.norm
    rw [hnorm, show ENNReal.ofReal 2 = 2 by norm_num,
      eLpMeanNormOn_two_eq_ofReal_sqrt hU0 hfa] at hN
    simp only [sq_abs] at hN
    have hdiv := hasWeakDivergence_coord_of_laplacian (V := ball z (1 / 4)) (hu.2.2.mono hs1)
      ((hD.2 j).2.2.mono hs) (TwoScale.hasWeakDivergence_mono hs1 heq)
    have h := hcac z (fun x => Du x j) (D2u j) (fun _ => 0) (fun x => f x • unitVector j) _
      (Real.sqrt_nonneg _) ((hu.2.1.eval j).mono_measure (Measure.restrict_mono hs1 le_rfl))
      (fun i => ((hD.2 j).2.1.eval i).mono_measure (Measure.restrict_mono hs le_rfl))
      ((hD.2 j).2.2.mono hs) (by simp) hFU (by simpa using hdiv) hN
    have hN2 : √(⨍ x in ball z (1 / 4), f x ^ 2) ^ 2 ≤ 1 / V4 * Fq := by
      rw [b17_setAverage_sq z (by norm_num), ← hV4,
        Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hV4p.le),
        one_div_mul_eq_div]
      gcongr
      exact b17_setIntegral_sq_mono hs1 hf
    have hu4 := b17_setIntegral_coord_le hs (hu.2.1.mono_measure
      (Measure.restrict_mono h341 le_rfl)) j
    calc _ ≤ Kc * ((∫ x in ball z (1 / 4), Du x j ^ 2) +
          √(⨍ x in ball z (1 / 4), f x ^ 2) ^ 2) := h
      _ ≤ Kc * (G + 1 / V4 * Fq) := by gcongr
      _ ≤ Kc * (1 + 1 / V4) * (G + Fq) := by
          have : 0 ≤ 1 / V4 := by positivity
          nlinarith [mul_nonneg hKc this, mul_nonneg (mul_nonneg hKc this) hG0, mul_nonneg hKc hFq0]
  calc ∫ x in ball 0 (1 / 2), euclideanSq (D2u j x)
      ≤ ∑ z ∈ t, ∫ x in ball z (1 / 8), euclideanSq (D2u j x) :=
        b17_setIntegral_le_sum_of_cover t (T := ball 0 (3 / 4)) (fun z => ball z (1 / 8))
          (fun x => zero_le_euclideanSq _) (b17_integrable_euclideanSq (hD.2 j).2.1)
          (measurableSet_ball 0 _) (b17_ball_mono (by norm_num)) (fun z _ => measurableSet_ball z _)
          (fun z hz x hx => by
            have := b17_ball_subset (r := 1 / 8) (ht z hz) hx
            exact b17_ball_mono (by norm_num) this) hcov
    _ ≤ ∑ _z ∈ t, Kc * (1 + 1 / V4) * (G + Fq) := Finset.sum_le_sum hball
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Lemma B.17 -/

/-- `‖g‖_{L²(U)} ≤ √M (‖u‖_{L²(W)} + ‖f‖_{L²(W)})` when `‖g‖²_{L²(U)} ≤ M (‖u‖² + ‖f‖²)`. -/
private theorem b17_eLpNorm_le {U W : Set (Vec d)} {g u f : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : MemLp g 2 (volume.restrict U)) (hu : MemLp u 2 (volume.restrict W))
    (hf : MemLp f 2 (volume.restrict W))
    (h : ∫ x in U, g x ^ 2 ≤ M * ((∫ x in W, u x ^ 2) + ∫ x in W, f x ^ 2)) :
    eLpNorm g 2 (volume.restrict U) ≤
      ENNReal.ofReal √M * (eLpNorm u 2 (volume.restrict W) + eLpNorm f 2 (volume.restrict W)) := by
  rw [b17_eLpNorm_two hg, b17_eLpNorm_two hu, b17_eLpNorm_two hf,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set A := ∫ x in W, u x ^ 2
  set F := ∫ x in W, f x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hAF : A + F ≤ (√A + √F) ^ 2 := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hF,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg F)]
  calc √(∫ x in U, g x ^ 2) ≤ √(M * (A + F)) := Real.sqrt_le_sqrt h
    _ = √M * √(A + F) := Real.sqrt_mul hM _
    _ ≤ √M * (√A + √F) := by
        gcongr
        calc √(A + F) ≤ √((√A + √F) ^ 2) := Real.sqrt_le_sqrt hAF
          _ = √A + √F := Real.sqrt_sq (by positivity)

/-- **Lemma B.17 (interior `H²` estimate)**, (B.12), by the printed proof (AKM 28570-28571):
`-Δ∂_j u = ∂_j f` and Lemma C.2 for `∂_j u` bound the second derivatives on `B_{1/2}`
(`b17_hess_bound`), and Lemma C.2 for `u` bounds `‖∇u‖_{L²(B_{3/4})}` (`b17_grad_bound`, filled
gap). `u ∈ H²(V)` for `V ⋐ B_1` is the interior `H²` lemma
`exists_isW2p_of_hasWeakDivergence_of_isCompact_closure` with `B = I` (filled gap). -/
theorem lemma_B_17 : lemma_B_17_statement := by
  intro d _
  obtain ⟨K₁, hK₁, hgrad⟩ := b17_grad_bound (d := d)
  obtain ⟨K₂, hK₂, hhess⟩ := b17_hess_bound (d := d)
  set M := 1 + K₁ + K₂ * (K₁ + 1) with hMdef
  have hM : 0 ≤ M := by positivity
  refine ⟨(1 + d + d * d) * √M, by positivity, fun f u Du hf hu heq => ⟨fun V hV => ?_, ?_⟩⟩
  · obtain ⟨C₁, -, hH2⟩ := exists_isW2p_of_hasWeakDivergence_of_isCompact_closure
      (isOpen_ball 0 1) (b17_isCompact_closure hV) hV 1 0
    obtain ⟨hc, hb, hl⟩ := b17_id_hyps (d := d) (ball 0 1)
    obtain ⟨D2u, hD, -⟩ := hH2 (fun _ => 1) u Du f hc hb hl hu hf (by simpa using heq)
    exact ⟨D2u, hD⟩
  obtain ⟨D2u, hD, hb⟩ := hhess f u Du hf hu heq
  have hG := hgrad f u Du hf hu heq
  have h12 : ball (0 : Vec d) (1 / 2) ⊆ ball 0 (3 / 4) := b17_ball_mono (by norm_num)
  have h121 : ball (0 : Vec d) (1 / 2) ⊆ ball 0 1 := b17_ball_mono (by norm_num)
  refine ⟨D2u, ⟨hD.1.mono h12, fun k => (hD.2 k).mono h12⟩, ?_⟩
  set A := ∫ x in ball 0 1, u x ^ 2 with hA
  set Fq := ∫ x in ball 0 1, f x ^ 2 with hFq
  set G := ∫ x in ball 0 (3 / 4), euclideanSq (Du x) with hGdef
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hFq0 : 0 ≤ Fq := integral_nonneg fun _ => sq_nonneg _
  have hAF : 0 ≤ A + Fq := add_nonneg hA0 hFq0
  have key : ∀ g : Vec d → ℝ, MemLp g 2 (volume.restrict (ball 0 (1 / 2))) →
      ∫ x in ball 0 (1 / 2), g x ^ 2 ≤ M * (A + Fq) →
      eLpNorm g 2 (volume.restrict (ball 0 (1 / 2))) ≤ ENNReal.ofReal √M *
        (eLpNorm u 2 (volume.restrict (ball 0 1)) + eLpNorm f 2 (volume.restrict (ball 0 1))) :=
    fun g hg h => b17_eLpNorm_le hM hg hu.1 hf h
  have hu12 : ∫ x in ball 0 (1 / 2), u x ^ 2 ≤ M * (A + Fq) := by
    have := b17_setIntegral_sq_mono h121 hu.1
    nlinarith [mul_nonneg hK₁ hAF, mul_nonneg (mul_nonneg hK₂ (by linarith : 0 ≤ K₁ + 1)) hAF]
  have hDu12 : ∀ k, ∫ x in ball 0 (1 / 2), Du x k ^ 2 ≤ M * (A + Fq) := fun k => by
    have := b17_setIntegral_coord_le h12 (hu.2.1.mono_measure
      (Measure.restrict_mono (b17_ball_mono (by norm_num)) le_rfl)) k
    nlinarith [mul_nonneg (mul_nonneg hK₂ (by linarith : 0 ≤ K₁ + 1)) hAF]
  have hD2 : ∀ k j, ∫ x in ball 0 (1 / 2), D2u k x j ^ 2 ≤ M * (A + Fq) := fun k j => by
    have h1 := b17_setIntegral_coord_le le_rfl ((hD.2 k).2.1.mono_measure
      (Measure.restrict_mono h12 le_rfl)) j
    have h2 := hb k
    have h3 : K₂ * (G + Fq) ≤ K₂ * ((K₁ + 1) * (A + Fq)) := by
      gcongr
      nlinarith
    nlinarith [mul_nonneg hK₁ hAF]
  set E := eLpNorm u 2 (volume.restrict (ball 0 1)) + eLpNorm f 2 (volume.restrict (ball 0 1))
  unfold w2pNorm
  calc _ ≤ ENNReal.ofReal √M * E + ∑ _k : Fin d, ENNReal.ofReal √M * E +
        ∑ _k : Fin d, ∑ _j : Fin d, ENNReal.ofReal √M * E := by
        refine add_le_add (add_le_add
          (key u (hu.1.mono_measure (Measure.restrict_mono h121 le_rfl)) hu12)
          (Finset.sum_le_sum fun k _ => key _ ((hu.2.1.eval k).mono_measure
            (Measure.restrict_mono h121 le_rfl)) (hDu12 k)))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => key _
            (((hD.2 k).2.1.eval j).mono_measure (Measure.restrict_mono h12 le_rfl)) (hD2 k j))
    _ = ENNReal.ofReal ((1 + d + d * d) * √M) * E := by
        have e : ENNReal.ofReal (1 + d + d * d) = 1 + d + d * d := by
          rw [show (1 + d + d * d : ℝ) = ((1 + d + d * d : ℕ) : ℝ) by push_cast; ring,
            ENNReal.ofReal_natCast]
          push_cast
          ring
        rw [ENNReal.ofReal_mul (by positivity), e]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end QSH
