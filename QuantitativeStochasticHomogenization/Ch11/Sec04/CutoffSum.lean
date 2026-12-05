import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSteps
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy

/-!
# Finite sums of cutoff products in `H¹₀`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Theorem 11.10, Step 4: the two-scale expansion `w = u + Σₙ θₙ φₙ`, with `θₙ` smooth
cutoffs with compact support in `Qₙ ∩ V` and `φₙ ∈ H¹(Qₙ)` for bounded open convex `Qₙ`, lies in
`H¹(V)` with the product-rule gradient, and `w - u ∈ H¹₀(V)`.

* `H01.of_forall_notMem_eq_zero`: an `H¹₀(Q)` function and gradient vanishing outside a compact
  subset of `Q ∩ V` lie in `H¹₀(V)`, for open `Q` and `V`.
* `H01.finsetSum_cutoff_mul`: the finite sum of the cutoff products is in `H¹₀(V)`.
* `H1.add_finsetSum_cutoff_mul`: the two-scale expansion is in `H¹(V)` and differs from `u` by
  an element of `H¹₀(V)`.
-/

open MeasureTheory Filter Set Metric
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Cutoffs and vanishing functions -/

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

private theorem memLp_of_forall_notMem_eq_zero {E : Type*} [NormedAddCommGroup E]
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) {f : Vec d → E} {p : ENNReal}
    (h : MemLp f p (volume.restrict Q)) (h0 : ∀ x, x ∉ Q → f x = 0) : MemLp f p volume := by
  have e : f = Q.indicator f := by
    funext x
    by_cases hx : x ∈ Q
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, h0 x hx]
  rw [e]
  exact (memLp_indicator_iff_restrict hQ).2 h

private theorem setIntegral_eq_of_forall_notMem_eq_zero' {K Q V : Set (Vec d)} (hKQ : K ⊆ Q)
    (hKV : K ⊆ V) {h : Vec d → ℝ} (h0 : ∀ x, x ∉ K → h x = 0) :
    ∫ x in V, h x = ∫ x in Q, h x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hxK => hx (hKV hxK),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hxK => hx (hKQ hxK)]

private theorem euclideanSq_add_le' (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x l - y l)]

private theorem euclideanSq_smul' (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_euclideanSq' : Continuous (euclideanSq : Vec d → ℝ) := by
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
    memLp_of_forall_notMem_eq_zero hQm hf2 fun x hx => hf0 x fun hxK => hx (hKQ hxK)
  have hGV : MemLp G 2 (volume : Measure (Vec d)) :=
    memLp_of_forall_notMem_eq_zero hQm hG2 fun x hx => hG0 x fun hxK => hx (hKQ hxK)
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
    rw [setIntegral_eq_of_forall_notMem_eq_zero' hKQ hKV
      (h := fun x => f x * coordinateDerivative i ψ x) fun x hx => by rw [hf0 x hx, zero_mul],
      setIntegral_eq_of_forall_notMem_eq_zero' hKQ hKV
      (h := fun x => G x i * ψ x) fun x hx => by rw [hG0 x hx]; simp]
    exact hw'
  · have key : ∀ n, ∫ x in V, (χ x * v n x - f x) ^ 2 ≤ ∫ x in Q, (v n x - f x) ^ 2 := fun n => by
      have e : ∀ x, (χ x * v n x - f x) ^ 2 = (χ x * (v n x - f x)) ^ 2 := fun x => by
        rw [mul_sub, hχf x]
      simp only [e]
      rw [setIntegral_eq_of_forall_notMem_eq_zero' hχQ hχV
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
        continuous_euclideanSq'.comp hχt.continuous_gradient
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
      refine (euclideanSq_add_le' _ _).trans ?_
      rw [euclideanSq_smul', euclideanSq_smul']
      have h1 : χ x ^ 2 ≤ 1 := by nlinarith [hχr x]
      have h2 := euclideanSq_nonneg' (gradient (v n) x - G x)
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
      rw [setIntegral_eq_of_forall_notMem_eq_zero' hχQ hχV
        (h := fun x => euclideanSq (gradient (fun y => χ y * v n y) x - G x)) fun x hx => by
          rw [gradient_eq_zero_of_notMem_tsupport' (fun h' => hx (tsupport_mul_subset_left h')),
            hG0 x fun h' => hx (hKt h')]
          simp [euclideanSq, dot]]
      calc _ ≤ ∫ x in Q, (2 * euclideanSq (gradient (v n) x - G x) + 2 * B * (v n x - f x) ^ 2) :=
            integral_mono_of_nonneg (ae_of_all _ fun x => euclideanSq_nonneg' _)
              ((hint n).add (hint' n)) (ae_of_all _ fun x => hpt n x)
        _ = _ := by rw [integral_add (hint n) (hint' n), integral_const_mul, integral_const_mul]
    have hlim : Tendsto (fun n => 2 * (∫ x in Q, euclideanSq (gradient (v n) x - G x)) +
        2 * B * (∫ x in Q, (v n x - f x) ^ 2)) atTop (𝓝 0) := by
      simpa using (hvG.const_mul 2).add (hvf.const_mul (2 * B))
    exact squeeze_zero (fun n => integral_nonneg fun x => euclideanSq_nonneg' _) key hlim

/-! ## The two-scale expansion -/

/-- A finite sum of products `θₙ φₙ` of smooth cutoffs with compact support in `Qₙ ∩ V` and
`φₙ ∈ H¹(Qₙ)`, `Qₙ` bounded open convex, lies in `H¹₀(V)` with the product-rule gradient. -/
theorem H01.finsetSum_cutoff_mul {V : Set (Vec d)} (hV : IsOpen V) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n))
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ V)
    {φ : ι → Vec d → ℝ} {Dφ : ι → Vec d → Vec d} (hφ : ∀ n ∈ S, H1 (Q n) (φ n) (Dφ n)) :
    H01 V (fun x => ∑ n ∈ S, θ n x * φ n x)
      (fun x => ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) := by
  refine TwoScale.H01.finsetSum S fun n hn => ?_
  have h := h01_cutoff_mul (hQ n hn) (hφ n hn).1 (fun i => MemLp.eval (hφ n hn).2.1 i)
    (hφ n hn).2.2 (hθ n hn) (hθc n hn) ((hθQ n hn).trans inter_subset_left)
  refine H01.of_forall_notMem_eq_zero (hQ n hn).1 hV (hθc n hn).isCompact
    ((hθQ n hn).trans inter_subset_left) ((hθQ n hn).trans inter_subset_right) (fun x hx => ?_)
    (fun x hx => ?_) h
  · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  · rw [image_eq_zero_of_notMem_tsupport hx, gradient_eq_zero_of_notMem_tsupport' hx]
    simp

/-- **The two-scale expansion is in `H¹`**: `w = u + Σₙ θₙ φₙ` lies in `H¹(V)` with the
product-rule gradient, and `w - u ∈ H¹₀(V)`. -/
theorem H1.add_finsetSum_cutoff_mul {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 V u g) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n))
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ V)
    {φ : ι → Vec d → ℝ} {Dφ : ι → Vec d → Vec d} (hφ : ∀ n ∈ S, H1 (Q n) (φ n) (Dφ n)) :
    H1 V (fun x => u x + ∑ n ∈ S, θ n x * φ n x)
      (fun x => g x + ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) ∧
    H01 V (fun x => (u x + ∑ n ∈ S, θ n x * φ n x) - u x)
      (fun x => (g x + ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) - g x) := by
  have hs := H01.finsetSum_cutoff_mul hV S hQ hθ hθc hθQ hφ
  exact ⟨hu.add hs.h1, hs.congr (fun x => by ring) (fun x => by abel)⟩

end QSH
