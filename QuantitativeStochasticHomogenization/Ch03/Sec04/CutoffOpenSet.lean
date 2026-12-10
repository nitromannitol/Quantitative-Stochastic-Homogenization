import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import PDEFoundation.Sobolev.Ch4.Local
import QuantitativeStochasticHomogenization.Ch01.Sec03.MinimizerOscillation

/-!
# Smooth cutoffs of `H¹` functions on arbitrary open sets

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.4: if `u ∈ H¹(U)` on an open set `U` and `η` is smooth with compact support in `U`, then
`η u ∈ H¹₀(U)` with gradient `η ∇u + u ∇η`.

The case of a bounded convex `U` is `h01_cutoff_mul`. For general open `U`, the compact set
`tsupport η` is covered by finitely many balls with closure in `U`, a smooth partition of unity
`(θₙ)` on `tsupport η` subordinate to these balls splits `η = Σₙ θₙ η`, and each `θₙ η u` is
a convex-domain cutoff of `u` on a ball, which is then transferred to `U` because it vanishes
outside a compact subset of the ball and of `U`.

* `H01.of_forall_notMem_eq_zero`: an `H¹₀(Q)` function and gradient vanishing outside a compact
  subset of `Q ∩ V` lie in `H¹₀(V)`, for open `Q` and `V`.
* `exists_cutoff_of_isCompact`: a smooth cutoff equal to one near a compact subset of an open set.
* `h01_cutoff_mul_of_isOpen`: the cutoff `η u` of an `H¹(U)` function lies in `H¹₀(U)`.
-/

open MeasureTheory Filter Set
open Metric hiding ball
open scoped Topology Manifold ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Auxiliary facts -/

private theorem euclideanSq_nonneg_aux (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem gradient_eq_zero_of_notMem_tsupport_aux {φ : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport φ) : gradient φ x = 0 := by
  funext l
  simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]

namespace TwoScale

/-- **Product rule for the gradient** of a product of differentiable functions. -/
theorem gradient_mul_of_differentiable {f h : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) (x : Vec d) :
    gradient (fun y => f y * h y) x = h x • gradient f x + f x • gradient h x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul (hf x) (hh x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **A finite sum of `H¹₀(U)` functions** is in `H¹₀(U)`, with the sum of the gradients. -/
theorem H01.finsetSum {U : Set (Vec d)} {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    {F : ι → Vec d → Vec d} (h : ∀ j ∈ s, H01 U (f j) (F j)) :
    H01 U (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H01_zero U
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine (h1.linearCombination h2 1 1).congr (fun x => ?_) (fun x => ?_)
    · rw [Finset.sum_insert ha]; ring
    · rw [Finset.sum_insert ha, one_smul, one_smul]

end TwoScale

/-- **Cutoff equal to one near a compact set.** For `W` open and `K ⊆ W` compact there is a smooth
compactly supported `χ` with values in `[0, 1]`, `tsupport χ ⊆ W`, and `χ = 1` in a neighbourhood
of every point of `K`. -/
theorem exists_cutoff_of_isCompact {W K : Set (Vec d)} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  have h1 : IsOpen (thickening δ K) := isOpen_thickening
  have h2 : IsClosed (cthickening (δ / 2) K) := isClosed_cthickening
  have h3 : cthickening (δ / 2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (half_lt_self hδ) K
  obtain ⟨χ, hχ, hrange, hsupp, h1'⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) h1 h2 h3
  have hts : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨χ, hχ, (hK.cthickening).of_isClosed_subset (isClosed_tsupport χ) hts,
    hts.trans hδW, fun x => hrange (mem_range_self x), fun x hx => ?_⟩
  refine Filter.eventuallyEq_of_mem (isOpen_thickening.mem_nhds (self_subset_thickening
    (half_pos hδ) K hx)) fun y hy => ?_
  exact (h1' y).1 (thickening_subset_cthickening _ _ hy)

private theorem memLp_of_forall_notMem_eq_zero_aux {E : Type*} [NormedAddCommGroup E]
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) {f : Vec d → E} {p : ENNReal}
    (h : MemLp f p (volume.restrict Q)) (h0 : ∀ x, x ∉ Q → f x = 0) : MemLp f p volume := by
  have e : f = Q.indicator f := by
    funext x
    by_cases hx : x ∈ Q
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, h0 x hx]
  rw [e]
  exact (memLp_indicator_iff_restrict hQ).2 h

private theorem setIntegral_eq_of_forall_notMem_eq_zero_aux {K Q V : Set (Vec d)} (hKQ : K ⊆ Q)
    (hKV : K ⊆ V) {h : Vec d → ℝ} (h0 : ∀ x, x ∉ K → h x = 0) :
    ∫ x in V, h x = ∫ x in Q, h x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hxK => hx (hKV hxK),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hxK => hx (hKQ hxK)]

private theorem euclideanSq_add_le_aux (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x l - y l)]

private theorem euclideanSq_smul_aux (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_euclideanSq_aux : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ => by fun_prop

/-! ## Transfer of `H¹₀` along a compact support -/

/-- **`H¹₀` data vanishing outside a compact set.** If `Q` and `V` are open, `f ∈ H¹₀(Q)` has
weak gradient `G`, and `f` and `G` vanish outside a compact `K ⊆ Q ∩ V`, then `f ∈ H¹₀(V)` with
weak gradient `G`. -/
theorem H01.of_forall_notMem_eq_zero {Q V K : Set (Vec d)} (hQ : IsOpen Q) (hV : IsOpen V)
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hKV : K ⊆ V) {f : Vec d → ℝ} {G : Vec d → Vec d}
    (hf0 : ∀ x, x ∉ K → f x = 0) (hG0 : ∀ x, x ∉ K → G x = 0) (h : H01 Q f G) :
    H01 V f G := by
  obtain ⟨hf2, hG2, hw, v, hv, hvf, hvG⟩ := h
  obtain ⟨χ, hχ, hχc, hχW, hχr, hχ1⟩ :=
    exists_cutoff_of_isCompact (hQ.inter hV) hK (subset_inter hKQ hKV)
  have hχQ : tsupport χ ⊆ Q := hχW.trans inter_subset_left
  have hχV : tsupport χ ⊆ V := hχW.trans inter_subset_right
  have hχt : IsSpatialTest univ χ := ⟨hχ, hχc, subset_univ _⟩
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχ0 : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => (hχ1 x hx).self_of_nhds
  have hdχK : ∀ x ∈ K, gradient χ x = 0 := fun x hx => by
    funext i
    simp only [gradient, coordinateDerivative]
    rw [(hχ1 x hx).fderiv_eq]
    simp
  have hχf : ∀ x, χ x * f x = f x := fun x => by
    by_cases hx : x ∈ K
    · rw [hχK x hx, one_mul]
    · rw [hf0 x hx, mul_zero]
  have hχG : ∀ x, χ x • G x = G x := fun x => by
    by_cases hx : x ∈ K
    · rw [hχK x hx, one_smul]
    · rw [hG0 x hx, smul_zero]
  have hfdχ : ∀ x, f x • gradient χ x = 0 := fun x => by
    by_cases hx : x ∈ K
    · rw [hdχK x hx, smul_zero]
    · rw [hf0 x hx, zero_smul]
  have hQm := hQ.measurableSet
  have hfV : MemLp f 2 (volume : Measure (Vec d)) :=
    memLp_of_forall_notMem_eq_zero_aux hQm hf2 fun x hx => hf0 x fun hxK => hx (hKQ hxK)
  have hGV : MemLp G 2 (volume : Measure (Vec d)) :=
    memLp_of_forall_notMem_eq_zero_aux hQm hG2 fun x hx => hG0 x fun hxK => hx (hKQ hxK)
  have hv' : ∀ n, IsSpatialTest V (fun x => χ x * v n x) := fun n =>
    ⟨hχ.mul (hv n).1, (hv n).2.1.mul_left, tsupport_mul_subset_left.trans hχV⟩
  have hgrad : ∀ n x, gradient (fun y => χ y * v n y) x =
      v n x • gradient χ x + χ x • gradient (v n) x := fun n x =>
    TwoScale.gradient_mul_of_differentiable hχd (hv n).differentiable x
  have hvL2 : ∀ n, MemLp (fun x => v n x - f x) 2 (volume.restrict Q) := fun n =>
    ((hv n).memLp_two _).sub hf2
  have hgL2 : ∀ n, MemLp (fun x => gradient (v n) x - G x) 2 (volume.restrict Q) := fun n =>
    ((hv n).memLp_gradient _).sub hG2
  refine ⟨hfV.restrict V, hGV.restrict V, fun i => ⟨?_, ?_, fun ψ hψ => ?_⟩,
    fun n x => χ x * v n x, hv', ?_, ?_⟩
  · exact (hfV.locallyIntegrable one_le_two).locallyIntegrableOn V
  · exact ((MemLp.eval hGV i).locallyIntegrable one_le_two).locallyIntegrableOn V
  · have hψχ : IsSpatialTest Q (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, tsupport_mul_subset_left.trans hχQ⟩
    have hw' := (hw i).2.2 _ hψχ
    have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have e1 : ∀ x, f x * coordinateDerivative i (fun y => χ y * ψ y) x =
        f x * coordinateDerivative i ψ x := fun x => by
      have h1 := TwoScale.gradient_mul_of_differentiable hχd hψd x
      have h2 := congrFun (hfdχ x) i
      have h3 : coordinateDerivative i (fun y => χ y * ψ y) x =
          ψ x * coordinateDerivative i χ x + χ x * coordinateDerivative i ψ x := by
        have := congrFun h1 i
        simpa [gradient] using this
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      have h4 : f x * (χ x * coordinateDerivative i ψ x) = f x * coordinateDerivative i ψ x := by
        rw [← mul_assoc, mul_comm (f x), hχf x]
      rw [h3, mul_add, show f x * (ψ x * coordinateDerivative i χ x) =
        ψ x * (f x * coordinateDerivative i χ x) by ring]
      have h5 : f x * coordinateDerivative i χ x = 0 := h2
      rw [h5, mul_zero, zero_add, h4]
    have e2 : ∀ x, G x i * (χ x * ψ x) = G x i * ψ x := fun x => by
      have := congrFun (hχG x) i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [← mul_assoc, mul_comm (G x i), this]
    simp only [e1, e2] at hw'
    rw [setIntegral_eq_of_forall_notMem_eq_zero_aux hKQ hKV
      (h := fun x => f x * coordinateDerivative i ψ x) fun x hx => by rw [hf0 x hx, zero_mul],
      setIntegral_eq_of_forall_notMem_eq_zero_aux hKQ hKV
      (h := fun x => G x i * ψ x) fun x hx => by rw [hG0 x hx]; simp]
    exact hw'
  · have key : ∀ n, ∫ x in V, (χ x * v n x - f x) ^ 2 ≤ ∫ x in Q, (v n x - f x) ^ 2 := fun n => by
      have e : ∀ x, (χ x * v n x - f x) ^ 2 = (χ x * (v n x - f x)) ^ 2 := fun x => by
        rw [mul_sub, hχf x]
      simp only [e]
      rw [setIntegral_eq_of_forall_notMem_eq_zero_aux hχQ hχV
        (h := fun x => (χ x * (v n x - f x)) ^ 2) fun x hx => by rw [hχ0 x hx]; ring]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (hvL2 n).integrable_sq (ae_of_all _ fun x => ?_)
      show (χ x * (v n x - f x)) ^ 2 ≤ (v n x - f x) ^ 2
      rw [mul_pow]
      have h1 : χ x ^ 2 ≤ 1 := by nlinarith [hχr x]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (v n x - f x))]
    exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) key hvf
  · obtain ⟨B, hB⟩ : ∃ B, ∀ x, euclideanSq (gradient χ x) ≤ B := by
      have hc : Continuous (fun x => euclideanSq (gradient χ x)) :=
        continuous_euclideanSq_aux.comp hχt.continuous_gradient
      have hcs : HasCompactSupport (fun x => euclideanSq (gradient χ x)) :=
        hχt.hasCompactSupport_gradient.comp_left (g := euclideanSq) (by simp [euclideanSq, dot])
      obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
      exact ⟨B, fun x => by
        have := hB x
        rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this⟩
    have hKt : K ⊆ tsupport χ := fun x hx =>
      subset_tsupport χ (Function.mem_support.2 (by rw [hχK x hx]; exact one_ne_zero))
    have hpt : ∀ n x, euclideanSq (gradient (fun y => χ y * v n y) x - G x) ≤
        2 * euclideanSq (gradient (v n) x - G x) + 2 * B * (v n x - f x) ^ 2 := fun n x => by
      have e : gradient (fun y => χ y * v n y) x - G x =
          χ x • (gradient (v n) x - G x) + (v n x - f x) • gradient χ x := by
        rw [hgrad]
        funext i
        have a := congrFun (hχG x) i
        have b := congrFun (hfdχ x) i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at a b ⊢
        linear_combination a + b
      rw [e]
      refine (euclideanSq_add_le_aux _ _).trans ?_
      rw [euclideanSq_smul_aux, euclideanSq_smul_aux]
      have h1 : χ x ^ 2 ≤ 1 := by nlinarith [hχr x]
      have h2 := euclideanSq_nonneg_aux (gradient (v n) x - G x)
      have h3 := hB x
      have h4 := sq_nonneg (v n x - f x)
      nlinarith [mul_le_mul_of_nonneg_right h1 h2, mul_le_mul_of_nonneg_left h3 h4]
    have hint : ∀ n,
        Integrable (fun x => 2 * euclideanSq (gradient (v n) x - G x)) (volume.restrict Q) :=
      fun n => (integrable_euclideanSq_of_memLp (hgL2 n)).const_mul 2
    have hint' : ∀ n, Integrable (fun x => 2 * B * (v n x - f x) ^ 2) (volume.restrict Q) :=
      fun n => (hvL2 n).integrable_sq.const_mul _
    have key : ∀ n, ∫ x in V, euclideanSq (gradient (fun y => χ y * v n y) x - G x) ≤
        2 * (∫ x in Q, euclideanSq (gradient (v n) x - G x)) +
          2 * B * (∫ x in Q, (v n x - f x) ^ 2) := fun n => by
      rw [setIntegral_eq_of_forall_notMem_eq_zero_aux hχQ hχV
        (h := fun x => euclideanSq (gradient (fun y => χ y * v n y) x - G x)) fun x hx => by
          rw [gradient_eq_zero_of_notMem_tsupport_aux (fun h' => hx (tsupport_mul_subset_left h')),
            hG0 x fun h' => hx (hKt h')]
          simp [euclideanSq, dot]]
      calc _ ≤ ∫ x in Q, (2 * euclideanSq (gradient (v n) x - G x) + 2 * B * (v n x - f x) ^ 2) :=
            integral_mono_of_nonneg (ae_of_all _ fun x => euclideanSq_nonneg_aux _)
              ((hint n).add (hint' n)) (ae_of_all _ fun x => hpt n x)
        _ = _ := by rw [integral_add (hint n) (hint' n), integral_const_mul, integral_const_mul]
    have hlim : Tendsto (fun n => 2 * (∫ x in Q, euclideanSq (gradient (v n) x - G x)) +
        2 * B * (∫ x in Q, (v n x - f x) ^ 2)) atTop (𝓝 0) := by
      simpa using (hvG.const_mul 2).add (hvf.const_mul (2 * B))
    exact squeeze_zero (fun n => integral_nonneg fun x => euclideanSq_nonneg_aux _) key hlim

private theorem norm_le_euclideanNorm_aux (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc v i ^ 2 = v i * v i := sq _
    _ ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

private theorem exists_ball_subset {U : Set (Vec d)} (hU : IsOpen U) {x : Vec d} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨ε, hε, fun y hy => hεU ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt (norm_le_euclideanNorm_aux _) hy

private theorem mem_ball_self_aux {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ ball x r := by
  show euclideanNorm (x - x) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

private theorem gradient_sum_aux {ι : Type*} (S : Finset ι) {θ : ι → Vec d → ℝ}
    (hθ : ∀ n ∈ S, Differentiable ℝ (θ n)) (x : Vec d) :
    gradient (fun y => ∑ n ∈ S, θ n y) x = ∑ n ∈ S, gradient (θ n) x := by
  funext i
  simp only [gradient, coordinateDerivative, Finset.sum_apply]
  rw [fderiv_fun_sum (fun n hn => hθ n hn x)]
  simp

/-- **Cutoff of an `H¹` function on an open set.** If `u ∈ H¹(U)` for an open set `U` and `η` is
smooth with compact support in `U`, then `η u ∈ H¹₀(U)` with gradient `η ∇u + u ∇η`. -/
theorem h01_cutoff_mul_of_isOpen {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    {η : Vec d → ℝ} (hU : IsOpen U) (hu : MemLp u 2 (volume.restrict U))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) (hw : HasWeakGradient U u g)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    H01 U (fun x => η x * u x) (fun x => η x • g x + u x • gradient η x) := by
  classical
  have hr : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U := fun x hx => exists_ball_subset hU hx
  choose! r hr0 hrU using hr
  obtain ⟨t, f, hf⟩ := PDE.Ch4Infra.exists_finite_partition hηc hηU (fun x => ball x (r x))
    (fun x hx => (isOpenBoundedConvexDomain_ball x (hr0 x hx)).1) fun x hx =>
      mem_ball_self_aux (hr0 x hx)
  have hfs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) := fun j => by
    have := (f j).contMDiff
    rw [contMDiff_iff_contDiff] at this
    exact this
  set θ : t → Vec d → ℝ := fun j x => η x * f j x with hθdef
  have hθs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (θ j) := fun j => hη.mul (hfs j)
  have hθc : ∀ j, HasCompactSupport (θ j) := fun j => hηc.mul_right
  have hθQ : ∀ j, tsupport (θ j) ⊆ ball (j.1 : Vec d) (r j.1) := fun j =>
    (tsupport_mul_subset_right (f := η) (g := f j)).trans (hf j)
  have hθη : ∀ j, tsupport (θ j) ⊆ tsupport η := fun j => tsupport_mul_subset_left
  have hQU : ∀ j : t, ball (j.1 : Vec d) (r j.1) ⊆ U := fun j => hrU _ (hηU j.1.2)
  have hsum : ∀ x, ∑ j, θ j x = η x := fun x => by
    by_cases hx : x ∈ tsupport η
    · have h1 := f.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [hθdef, ← Finset.mul_sum, h1, mul_one]
    · simp [hθdef, image_eq_zero_of_notMem_tsupport hx]
  have hterm : ∀ j ∈ (Finset.univ : Finset t), H01 U (fun x => θ j x * u x)
      (fun x => θ j x • g x + u x • gradient (θ j) x) := by
    intro j _
    have hQ := isOpenBoundedConvexDomain_ball (j.1 : Vec d) (hr0 _ (hηU j.1.2))
    have h : H1 U u g := ⟨hu, memLp_pi_iff.mpr hg, hw⟩
    have h' := h.mono (hQU j)
    have hc := h01_cutoff_mul hQ h'.1 (fun i => MemLp.eval h'.2.1 i) h'.2.2 (hθs j) (hθc j)
      (hθQ j)
    refine H01.of_forall_notMem_eq_zero hQ.1 hU (hθc j).isCompact (hθQ j)
      ((hθη j).trans hηU) (fun x hx => ?_) (fun x hx => ?_) hc
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
    · rw [image_eq_zero_of_notMem_tsupport hx, gradient_eq_zero_of_notMem_tsupport_aux hx]
      simp
  refine (TwoScale.H01.finsetSum Finset.univ hterm).congr (fun x => ?_) (fun x => ?_)
  · rw [← Finset.sum_mul, hsum]
  · have hgrad : ∑ j, gradient (θ j) x = gradient η x := by
      rw [← gradient_sum_aux Finset.univ (fun j _ => (hθs j).differentiable (by simp)) x]
      have : (fun y => ∑ j, θ j y) = η := funext hsum
      rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum, ← Finset.smul_sum, hgrad]

end QSH
