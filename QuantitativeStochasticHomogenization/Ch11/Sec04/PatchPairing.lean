import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchFluxIdentity
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec04.HatPairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap

/-!
# The pairing of cut-off patch fluxes with an `H¹₀` function

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 7, (11.95).

For minimizers `(vₙ, gₙ)` on the patches `Qₙ`, smooth cutoffs `θₙ` with compact support in
`Qₙ ∩ U`, constant vectors `cₙ` and `h` the gradient of a function `χ ∈ H¹₀(U)`, the pairing
`∫_U (Σₙ θₙ (D_pL(gₙ, ·) - cₙ)) · h` is controlled by the `Ĥ⁻¹(Qₙ)` norms of the fluxes
`D_pL(gₙ, ·) - cₙ` on the patches: the derivative is moved onto the cutoffs, and the
resulting products `χ ∇θₙ` are bounded in `H¹(Qₙ)`.

* `Lagrangian.IsMinimizer.abs_setIntegral_finsetSum_cutoff_flux_dot_le`: the resulting bound.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Cutoffs equal to one near a compact set -/

private theorem exists_cutoff_eventuallyEq_one {W K : Set (Vec d)} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W ∧
      ∀ x ∈ K, ψ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  have h1 : IsOpen (thickening δ K) := isOpen_thickening
  have h2 : IsClosed (cthickening (δ / 2) K) := isClosed_cthickening
  have h3 : cthickening (δ / 2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (half_lt_self hδ) K
  obtain ⟨ψ, hψ, -, hsupp, h1'⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) h1 h2 h3
  have hts : tsupport ψ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨ψ, hψ, (hK.cthickening).of_isClosed_subset (isClosed_tsupport ψ) hts,
    hts.trans hδW, fun x hx => ?_⟩
  refine Filter.eventuallyEq_of_mem (isOpen_thickening.mem_nhds (self_subset_thickening
    (half_pos hδ) K hx)) fun y hy => ?_
  exact (h1' y).1 (thickening_subset_cthickening _ _ hy)

private theorem coordinateDerivative_eq_zero_of_eventuallyEq_const {f : Vec d → ℝ} {x : Vec d}
    {a : ℝ} (h : f =ᶠ[𝓝 x] fun _ => a) (i : Fin d) : coordinateDerivative i f x = 0 := by
  simp [coordinateDerivative, h.fderiv_eq]

private theorem contDiff_coordinateDerivative_aux {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i f) :=
  ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

/-! ## The set where a cutoff or its derivatives of order at most two are nonzero -/

/-- The set where a function or one of its derivatives of order one or two does not vanish. -/
private def derivSupport (θ : Vec d → ℝ) : Set (Vec d) :=
  Function.support θ ∪ ⋃ i, (Function.support (coordinateDerivative i θ) ∪
    ⋃ j, Function.support (coordinateDerivative j (coordinateDerivative i θ)))

private theorem mem_derivSupport {θ : Vec d → ℝ} {x : Vec d} :
    x ∈ derivSupport θ ↔ θ x ≠ 0 ∨ ∃ i, coordinateDerivative i θ x ≠ 0 ∨
      ∃ j, coordinateDerivative j (coordinateDerivative i θ) x ≠ 0 := by
  simp only [derivSupport, mem_union, mem_iUnion, Function.mem_support]

private theorem isOpen_derivSupport {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    IsOpen (derivSupport θ) := by
  refine hθ.continuous.isOpen_support.union (isOpen_iUnion fun i => ?_)
  have h1 := contDiff_coordinateDerivative_aux hθ i
  exact h1.continuous.isOpen_support.union (isOpen_iUnion fun j =>
    (contDiff_coordinateDerivative_aux h1 j).continuous.isOpen_support)

private theorem eq_zero_of_notMem_derivSupport {θ : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ derivSupport θ) :
    θ x = 0 ∧ gradient θ x = 0 ∧ ∀ i, gradient (coordinateDerivative i θ) x = 0 := by
  rw [mem_derivSupport] at hx
  push Not at hx
  obtain ⟨h0, h1⟩ := hx
  refine ⟨h0, funext fun i => (h1 i).1, fun i => funext fun j => (h1 i).2 j⟩

private theorem exists_mem_support_of_subset_derivSupport {θ : Vec d → ℝ} {W : Set (Vec d)}
    (hW : IsOpen W) (hne : W.Nonempty) (hWD : W ⊆ derivSupport θ) : ∃ y ∈ W, θ y ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := hne
  have hev : ∀ z ∈ W, θ =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    Filter.eventuallyEq_of_mem (hW.mem_nhds hz) fun w hw => hcon w hw
  have hd1 : ∀ z ∈ W, ∀ i, coordinateDerivative i θ z = 0 := fun z hz i =>
    coordinateDerivative_eq_zero_of_eventuallyEq_const (hev z hz) i
  have hd2 : ∀ z ∈ W, ∀ i j, coordinateDerivative j (coordinateDerivative i θ) z = 0 :=
    fun z hz i j => coordinateDerivative_eq_zero_of_eventuallyEq_const
      (Filter.eventuallyEq_of_mem (hW.mem_nhds hz) fun w hw => hd1 w hw i) j
  have := hWD hy
  rw [mem_derivSupport] at this
  rcases this with h | ⟨i, h | ⟨j, h⟩⟩
  · exact h (hcon y hy)
  · exact h (hd1 y hy i)
  · exact h (hd2 y hy i j)

open Classical in
/-- At most `N` of the sets `derivSupport (θₙ)` contain a given point if at most `N` of the
`θₙ` are nonzero at every point. -/
private theorem card_filter_mem_derivSupport_le {ι : Type*} (S : Finset ι) {θ : ι → Vec d → ℝ}
    (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n)) {N : ℕ}
    (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N) (x : Vec d) :
    (S.filter (fun n => x ∈ derivSupport (θ n))).card ≤ N := by
  set T := S.filter (fun n => x ∈ derivSupport (θ n)) with hT
  have key : ∀ T' : Finset ι, T' ⊆ S → ∀ W : Set (Vec d), IsOpen W → W.Nonempty →
      (∀ n ∈ T', W ⊆ derivSupport (θ n)) → ∃ y ∈ W, ∀ n ∈ T', θ n y ≠ 0 := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _ W _ hne _
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, by simp⟩
    | insert a T' ha ih =>
      intro hsub W hW hne hWD
      have haS : a ∈ S := hsub (Finset.mem_insert_self _ _)
      obtain ⟨y, hyW, hya⟩ := exists_mem_support_of_subset_derivSupport hW hne
        (hWD a (Finset.mem_insert_self _ _))
      have hW' : IsOpen (W ∩ Function.support (θ a)) :=
        hW.inter (hθ a haS).continuous.isOpen_support
      obtain ⟨z, ⟨hzW, hza⟩, hz⟩ := ih ((Finset.subset_insert _ _).trans hsub) _ hW'
        ⟨y, hyW, hya⟩ fun n hn => inter_subset_left.trans (hWD n (Finset.mem_insert_of_mem hn))
      refine ⟨z, hzW, fun n hn => ?_⟩
      rcases Finset.mem_insert.1 hn with rfl | hn
      · exact hza
      · exact hz n hn
  have hV : IsOpen (⋂ n ∈ T, derivSupport (θ n)) :=
    isOpen_biInter_finset fun n hn => isOpen_derivSupport (hθ n (Finset.mem_filter.1 hn).1)
  have hxV : x ∈ ⋂ n ∈ T, derivSupport (θ n) :=
    mem_iInter₂.2 fun n hn => (Finset.mem_filter.1 hn).2
  obtain ⟨y, -, hy⟩ := key T (Finset.filter_subset _ _) _ hV ⟨x, hxV⟩
    fun n hn => iInter₂_subset n hn
  refine le_trans (Finset.card_le_card fun n hn => ?_) (hN y)
  exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1, hy n hn⟩

open Classical in
private theorem sum_indicator_derivSupport_le {ι : Type*} (S : Finset ι) {θ : ι → Vec d → ℝ}
    (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n)) {N : ℕ}
    (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N) {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Vec d) : ∑ n ∈ S, (derivSupport (θ n)).indicator f x ≤ N * f x := by
  have h : ∑ n ∈ S, (derivSupport (θ n)).indicator f x =
      ∑ n ∈ S.filter (fun n => x ∈ derivSupport (θ n)), f x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by
      by_cases h : x ∈ derivSupport (θ n) <;> simp [h]
  rw [h, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_filter_mem_derivSupport_le S hθ hN x) (hf x)

/-! ## The `H¹(Q)` norm of a cutoff product -/

private theorem euclideanSq_gradient_le_mul {θ : Vec d → ℝ} {B : ℝ} (x : Vec d)
    (h : ∀ i, |coordinateDerivative i θ x| ≤ B) : euclideanSq (gradient θ x) ≤ d * B ^ 2 := by
  calc euclideanSq (gradient θ x) = ∑ i, (coordinateDerivative i θ x) ^ 2 := by
        simp [euclideanSq, dot, gradient, sq]
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 := h i
        have h2 := abs_nonneg (coordinateDerivative i θ x)
        nlinarith [sq_abs (coordinateDerivative i θ x)]
    _ = d * B ^ 2 := by simp

/-- **Minkowski inequality** for vector fields in `L²` with the squared Euclidean norm. -/
private theorem sqrt_integral_euclideanSq_add_le_add {μ : Measure (Vec d)} {a b : Vec d → Vec d}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Real.sqrt (∫ x, euclideanSq (a x + b x) ∂μ) ≤
      Real.sqrt (∫ x, euclideanSq (a x) ∂μ) + Real.sqrt (∫ x, euclideanSq (b x) ∂μ) := by
  have hai : ∀ i, MemLp (fun x => a x i) 2 μ := fun i => MemLp.eval ha i
  have hbi : ∀ i, MemLp (fun x => b x i) 2 μ := fun i => MemLp.eval hb i
  have hab : Integrable (fun x => ∑ i, a x i * b x i) μ :=
    integrable_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hai i) (hbi i)
  have e : ∀ x, euclideanSq (a x + b x) =
      euclideanSq (a x) + 2 * (∑ i, a x i * b x i) + euclideanSq (b x) := by
    intro x
    simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA := integrable_euclideanSq_of_memLp ha
  have hB := integrable_euclideanSq_of_memLp hb
  have hint : ∫ x, euclideanSq (a x + b x) ∂μ = ∫ x, euclideanSq (a x) ∂μ +
      2 * ∫ x, (∑ i, a x i * b x i) ∂μ + ∫ x, euclideanSq (b x) ∂μ := by
    simp_rw [e]
    have hAB : Integrable (fun x => euclideanSq (a x) + 2 * ∑ i, a x i * b x i) μ :=
      hA.add (hab.const_mul 2)
    rw [integral_add hAB hB, integral_add hA (hab.const_mul 2), integral_const_mul]
  have hSA : ∫ x, euclideanSq (a x) ∂μ = ∑ i, ∫ x, a x i ^ 2 ∂μ := by
    simp only [euclideanSq, dot, ← sq]
    exact integral_finsetSum _ fun i _ => (hai i).integrable_sq
  have hSB : ∫ x, euclideanSq (b x) ∂μ = ∑ i, ∫ x, b x i ^ 2 ∂μ := by
    simp only [euclideanSq, dot, ← sq]
    exact integral_finsetSum _ fun i _ => (hbi i).integrable_sq
  have hcs : ∫ x, (∑ i, a x i * b x i) ∂μ ≤
      Real.sqrt (∫ x, euclideanSq (a x) ∂μ) * Real.sqrt (∫ x, euclideanSq (b x) ∂μ) := by
    rw [integral_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hai i) (hbi i)]
    calc ∑ i, ∫ x, a x i * b x i ∂μ
        ≤ ∑ i, Real.sqrt (∫ x, a x i ^ 2 ∂μ) * Real.sqrt (∫ x, b x i ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i _ =>
            (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (hai i) (hbi i))
      _ ≤ Real.sqrt (∑ i, Real.sqrt (∫ x, a x i ^ 2 ∂μ) ^ 2) *
          Real.sqrt (∑ i, Real.sqrt (∫ x, b x i ^ 2 ∂μ) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
          rw [hSA, hSB]
          congr 2
          · exact Finset.sum_congr rfl fun i _ =>
              Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
          · exact Finset.sum_congr rfl fun i _ =>
              Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hA0 : 0 ≤ ∫ x, euclideanSq (a x) ∂μ := integral_nonneg fun x => euclideanSq_nonneg _
  have hB0 : 0 ≤ ∫ x, euclideanSq (b x) ∂μ := integral_nonneg fun x => euclideanSq_nonneg _
  rw [hint]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0]

/-- The normalized `H¹(Q)` norm of the product of `v` with a smooth cutoff `φ` with compact support
in `Q ∩ U` is controlled by the `L²(U)` norms of `v` and its gradient `g` on a set `D` outside of
which `φ` and `∇φ` vanish. -/
private theorem h1Norm_cutoff_mul_le_of_bound {U Q : Set (Vec d)} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv2 : MemLp v 2 (volume.restrict U))
    (hg2 : MemLp g 2 (volume.restrict U)) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ Q ∩ U) {D : Set (Vec d)}
    (hD : MeasurableSet D) (hφD : ∀ x, x ∉ D → φ x = 0 ∧ gradient φ x = 0) {M B₁ B : ℝ}
    (hM : 0 ≤ M) (hB₁ : 0 ≤ B₁) (hB : 0 ≤ B) (hφ0 : ∀ x, |φ x| ≤ M)
    (hφ1 : ∀ i x, |coordinateDerivative i φ x| ≤ B₁)
    (hQB : (volume Q).toReal ^ ((-1 : ℝ) / d) ≤ B) :
    h1Norm Q (fun x => φ x * v x) (fun x => φ x • g x + v x • gradient φ x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * ((B * M + Real.sqrt d * B₁) *
        Real.sqrt (∫ x in U, D.indicator (fun y => v y ^ 2) x) +
        M * Real.sqrt (∫ x in U, D.indicator (fun y => euclideanSq (g y)) x)) := by
  have hQU : tsupport φ ⊆ U := hφQ.trans inter_subset_right
  have hQQ : tsupport φ ⊆ Q := hφQ.trans inter_subset_left
  have hφ0' : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφ0 : ∀ x, x ∉ tsupport φ → gradient φ x = 0 := fun x hx =>
    gradient_eq_zero_of_notMem_tsupport' hx
  have hia : Integrable (D.indicator fun y => v y ^ 2) (volume.restrict U) :=
    hv2.integrable_sq.indicator hD
  have hig : Integrable (D.indicator fun y => euclideanSq (g y)) (volume.restrict U) :=
    (integrable_euclideanSq_of_memLp hg2).indicator hD
  set aU := ∫ x in U, D.indicator (fun y => v y ^ 2) x with haU
  set gU := ∫ x in U, D.indicator (fun y => euclideanSq (g y)) x with hgU
  have haU0 : 0 ≤ aU := integral_nonneg fun x => Set.indicator_nonneg (fun y _ => sq_nonneg _) x
  have hgU0 : 0 ≤ gU :=
    integral_nonneg fun x => Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) x
  have hm0 : 0 ≤ (volume Q).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hφsq : ∀ x, φ x ^ 2 ≤ M ^ 2 := fun x => by
    have := pow_le_pow_left₀ (abs_nonneg (φ x)) (hφ0 x) 2
    rwa [sq_abs] at this
  have hMa : M * Real.sqrt aU = Real.sqrt (M ^ 2 * aU) := by
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  have hMg : M * Real.sqrt gU = Real.sqrt (M ^ 2 * gU) := by
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  -- the scalar part
  have hpt1 : ∀ x, (φ x * v x) ^ 2 ≤ M ^ 2 * D.indicator (fun y => v y ^ 2) x := by
    intro x
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h, mul_pow]
      exact mul_le_mul_of_nonneg_right (hφsq x) (sq_nonneg _)
    · rw [Set.indicator_of_notMem h, (hφD x h).1]
      simp
  have hX : ∫ x in Q, (φ x * v x) ^ 2 ≤ M ^ 2 * aU := by
    have e1 : ∫ x in Q, (φ x * v x) ^ 2 = ∫ x in U, (φ x * v x) ^ 2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · intro x hx
        rw [hφ0' x fun h => hx (hQU h)]
        simp
      · intro x hx
        rw [hφ0' x fun h => hx (hQQ h)]
        simp
    rw [e1]
    have := integral_mono_of_nonneg (μ := volume.restrict U)
      (ae_of_all _ fun x => sq_nonneg (φ x * v x)) (hia.const_mul (M ^ 2)) (ae_of_all _ hpt1)
    rwa [integral_const_mul] at this
  have hsc : scalarRms volume Q (fun x => φ x * v x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * (M * Real.sqrt aU) := by
    unfold scalarRms
    rw [hMa, setAverage_eq, smul_eq_mul, measureReal_def, ← Real.sqrt_mul hm0]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX hm0)
  -- the gradient part
  have hamem : MemLp (fun x => φ x • g x) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => by
      simpa using TwoScale.memLp_continuous_mul hφ.continuous hφc (MemLp.eval hg2 i)
  have hbmem : MemLp (fun x => v x • gradient φ x) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => by
      have h2 := TwoScale.memLp_continuous_mul (TwoScale.continuous_gradient_apply hφ i)
        (TwoScale.hasCompactSupport_gradient_apply hφc i) hv2
      simp only [Pi.smul_apply, smul_eq_mul]
      exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => mul_comm _ _) h2
  have hpa : ∀ x, euclideanSq (φ x • g x) ≤
      M ^ 2 * D.indicator (fun y => euclideanSq (g y)) x := by
    intro x
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h, euclideanSq_smul_eq_sq_mul]
      exact mul_le_mul_of_nonneg_right (hφsq x) (euclideanSq_nonneg _)
    · rw [Set.indicator_of_notMem h, (hφD x h).1]
      simp [euclideanSq, dot]
  have hpb : ∀ x, euclideanSq (v x • gradient φ x) ≤
      d * B₁ ^ 2 * D.indicator (fun y => v y ^ 2) x := by
    intro x
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h, euclideanSq_smul_eq_sq_mul]
      have h1 := euclideanSq_gradient_le_mul (θ := φ) (B := B₁) x fun i => hφ1 i x
      calc v x ^ 2 * euclideanSq (gradient φ x) ≤ v x ^ 2 * (d * B₁ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h, (hφD x h).2]
      simp [euclideanSq, dot]
  have hga : ∫ x in U, euclideanSq (φ x • g x) ≤ M ^ 2 * gU := by
    have := integral_mono_of_nonneg (μ := volume.restrict U)
      (ae_of_all _ fun x => euclideanSq_nonneg (φ x • g x)) (hig.const_mul (M ^ 2))
      (ae_of_all _ hpa)
    rwa [integral_const_mul] at this
  have hgb : ∫ x in U, euclideanSq (v x • gradient φ x) ≤ d * B₁ ^ 2 * aU := by
    have := integral_mono_of_nonneg (μ := volume.restrict U)
      (ae_of_all _ fun x => euclideanSq_nonneg (v x • gradient φ x))
      (hia.const_mul (d * B₁ ^ 2)) (ae_of_all _ hpb)
    rwa [integral_const_mul] at this
  have hmink : Real.sqrt (∫ x in U, euclideanSq (φ x • g x + v x • gradient φ x)) ≤
      M * Real.sqrt gU + Real.sqrt d * B₁ * Real.sqrt aU := by
    refine (sqrt_integral_euclideanSq_add_le_add hamem hbmem).trans (add_le_add ?_ ?_)
    · rw [hMg]
      exact Real.sqrt_le_sqrt hga
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt haU0]
      exact hgb
  have hvec : vectorRms volume Q (fun x => φ x • g x + v x • gradient φ x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * (M * Real.sqrt gU + Real.sqrt d * B₁ * Real.sqrt aU) := by
    have e2 : ∫ x in Q, euclideanSq (φ x • g x + v x • gradient φ x) =
        ∫ x in U, euclideanSq (φ x • g x + v x • gradient φ x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · intro x hx
        have hx' : x ∉ tsupport φ := fun h => hx (hQU h)
        simp [hφ0' x hx', hdφ0 x hx', euclideanSq, dot]
      · intro x hx
        have hx' : x ∉ tsupport φ := fun h => hx (hQQ h)
        simp [hφ0' x hx', hdφ0 x hx', euclideanSq, dot]
    unfold vectorRms
    rw [setAverage_eq, smul_eq_mul, measureReal_def, e2, Real.sqrt_mul hm0]
    exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
  unfold h1Norm
  calc (volume Q).toReal ^ ((-1 : ℝ) / d) * scalarRms volume Q (fun x => φ x * v x) +
      vectorRms volume Q (fun x => φ x • g x + v x • gradient φ x)
      ≤ B * (Real.sqrt (volume Q).toReal⁻¹ * (M * Real.sqrt aU)) +
        Real.sqrt (volume Q).toReal⁻¹ * (M * Real.sqrt gU + Real.sqrt d * B₁ * Real.sqrt aU) :=
        add_le_add (mul_le_mul hQB hsc (scalarRms_nonneg _ _) hB) hvec
    _ = Real.sqrt (volume Q).toReal⁻¹ *
        ((B * M + Real.sqrt d * B₁) * Real.sqrt aU + M * Real.sqrt gU) := by ring

/-! ## The pairing on one patch -/

private theorem mul_mul_inv_sqrt_aux (m c X : ℝ) (hm : 0 < m) :
    m * (c * ((Real.sqrt m)⁻¹ * X)) = Real.sqrt m * c * X := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  calc m * (c * ((Real.sqrt m)⁻¹ * X))
      = (Real.sqrt m * Real.sqrt m) * (c * ((Real.sqrt m)⁻¹ * X)) := by
        rw [Real.mul_self_sqrt hm.le]
    _ = Real.sqrt m * c * X := by field_simp

private theorem memLp_flux_sub_of_isMinimizer {Λ K : ℝ} {L : Lagrangian d Λ K} {Q : Set (Vec d)}
    (hQ : PDE.IsOpenBoundedConvexDomain Q) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer Q p v g) (c : Vec d) :
    MemLp (fun x => L.flux (g x) x - c) 2 (volume.restrict Q) := by
  have hQt : volume Q ≠ ⊤ := (volume_lt_top_of_isBoundedDomain hQ.2.1).ne
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQt
  have hg : MemLp g 2 (volume.restrict Q) := by
    have e : g = (fun x => g x - p) + fun _ => p := by funext x; simp
    rw [e]
    exact hv.1.2.1.add (memLp_const p)
  exact (L.memLp_flux_comp hQt hg).sub (memLp_const c)

/-- The pairing of a cut-off flux with the gradient of an `H¹(U)` function on one patch. -/
private theorem abs_setIntegral_cutoff_flux_dot_le {Λ K : ℝ} {L : Lagrangian d Λ K}
    {U Q : Set (Vec d)} (hU : IsOpen U) (hQ : PDE.IsOpenBoundedConvexDomain Q) {p : Vec d}
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : L.IsMinimizer Q p v g) (c : Vec d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθQ : tsupport θ ⊆ Q ∩ U)
    {B : ℝ} (hB : 0 ≤ B) (hθ1 : ∀ i x, |coordinateDerivative i θ x| ≤ B)
    (hθ2 : ∀ i j x, |coordinateDerivative j (coordinateDerivative i θ) x| ≤ B ^ 2)
    (hQB : (volume Q).toReal ^ ((-1 : ℝ) / d) ≤ B) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : vectorHatNegativeSobolevNorm Q (fun x => L.flux (g x) x - c) ≤ ENNReal.ofReal b)
    {χ : Vec d → ℝ} {h : Vec d → Vec d} (hχ : H1 U χ h) :
    |∫ x in U, θ x * dot (L.flux (g x) x - c) (h x)| ≤
      Real.sqrt (volume Q).toReal * b * B *
        ((1 + Real.sqrt d) * B *
            Real.sqrt (∫ x in U, (derivSupport θ).indicator (fun y => χ y ^ 2) x) +
          Real.sqrt (∫ x in U, (derivSupport θ).indicator (fun y => euclideanSq (h y)) x)) := by
  have hQo : IsOpen Q := hQ.1
  have hQt : volume Q ≠ ⊤ := (volume_lt_top_of_isBoundedDomain hQ.2.1).ne
  have hQQ : tsupport θ ⊆ Q := hθQ.trans inter_subset_left
  have hQU : tsupport θ ⊆ U := hθQ.trans inter_subset_right
  have hθ0 : ∀ x, x ∉ tsupport θ → θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have heq : ∫ x in U, θ x * dot (L.flux (g x) x - c) (h x) =
      ∫ x in Q, θ x * dot (L.flux (g x) x - c) (h x) := by
    have hvan : ∀ x, x ∉ tsupport θ → θ x * dot (L.flux (g x) x - c) (h x) = 0 := fun x hx => by
      rw [hθ0 x hx, zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)]
    all_goals
      intro x hx
      apply hvan
      intro h'
      first | exact hx (hQU h') | exact hx (hQQ h')
  by_cases hQ0 : volume Q = 0
  · rw [heq, Measure.restrict_eq_zero.mpr hQ0]
    simp only [integral_zero_measure, abs_zero]
    positivity
  have hmQ : 0 < (volume Q).toReal := ENNReal.toReal_pos hQ0 hQt
  have hW := memLp_flux_sub_of_isMinimizer hQ hv c
  -- a cutoff equal to one near the support of `θ`
  obtain ⟨ψ, hψ, hψc, hψW, hψ1⟩ := exists_cutoff_eventuallyEq_one (hQo.inter hU) hθc hθQ
  have hψK : ∀ x ∈ tsupport θ, ψ x = 1 ∧ gradient ψ x = 0 := fun x hx =>
    ⟨(hψ1 x hx).eq_of_nhds, funext fun i =>
      coordinateDerivative_eq_zero_of_eventuallyEq_const (hψ1 x hx) i⟩
  have hH : H1 Q (fun x => ψ x * χ x) (fun x => ψ x • h x + χ x • gradient ψ x) :=
    H1.cutoff_mul_of_tsupport_subset hU hχ hψ hψc (hψW.trans inter_subset_right)
  have hid : ∫ x in Q, θ x * dot (L.flux (g x) x - c) (ψ x • h x + χ x • gradient ψ x) =
      -∫ x in Q, ψ x * χ x * dot (L.flux (g x) x - c) (gradient θ x) :=
    hv.integral_cutoff_mul_flux_sub_dot_eq hQ hθ hθc hQQ hH c
  have hi1 : ∀ x, θ x * dot (L.flux (g x) x - c) (ψ x • h x + χ x • gradient ψ x) =
      θ x * dot (L.flux (g x) x - c) (h x) := fun x => by
    by_cases hx : x ∈ tsupport θ
    · obtain ⟨h1', h2'⟩ := hψK x hx
      rw [h1', h2']
      simp
    · rw [hθ0 x hx]
      simp
  have hi2 : ∀ x, ψ x * χ x * dot (L.flux (g x) x - c) (gradient θ x) =
      χ x * dot (L.flux (g x) x - c) (gradient θ x) := fun x => by
    by_cases hx : x ∈ tsupport θ
    · rw [(hψK x hx).1, one_mul]
    · rw [gradient_eq_zero_of_notMem_tsupport' hx]
      simp [dot]
  simp only [hi1, hi2] at hid
  -- the vector field `χ ∇θ`
  have hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i θ) := fun i =>
    contDiff_coordinateDerivative_aux hθ i
  have hφc : ∀ i, HasCompactSupport (coordinateDerivative i θ) := fun i =>
    hθc.fderiv_apply (𝕜 := ℝ) (unitVector i)
  have hφQ : ∀ i, tsupport (coordinateDerivative i θ) ⊆ Q ∩ U := fun i =>
    (tsupport_coordinateDerivative_subset θ i).trans hθQ
  have hΦ : ∀ i, H1 Q (fun x => coordinateDerivative i θ x * χ x)
      (fun x => coordinateDerivative i θ x • h x +
        χ x • gradient (coordinateDerivative i θ) x) := fun i =>
    H1.cutoff_mul_of_tsupport_subset hU hχ (hφ i) (hφc i) ((hφQ i).trans inter_subset_right)
  have hDm : MeasurableSet (derivSupport θ) := (isOpen_derivSupport hθ).measurableSet
  set Xn := Real.sqrt (∫ x in U, (derivSupport θ).indicator (fun y => χ y ^ 2) x) with hXn
  set Yn := Real.sqrt (∫ x in U, (derivSupport θ).indicator (fun y => euclideanSq (h y)) x)
    with hYn
  set Bn := Real.sqrt (volume Q).toReal⁻¹ * ((B * B + Real.sqrt d * B ^ 2) * Xn + B * Yn)
    with hBn
  have hBn0 : 0 ≤ Bn := by positivity
  have hBi : ∀ i, h1Norm Q (fun x => coordinateDerivative i θ x * χ x)
      (fun x => coordinateDerivative i θ x • h x +
        χ x • gradient (coordinateDerivative i θ) x) ≤ Bn := fun i =>
    h1Norm_cutoff_mul_le_of_bound hχ.1 hχ.2.1 (hφ i) (hφc i) (hφQ i) hDm
      (fun x hx => ⟨congrFun (eq_zero_of_notMem_derivSupport hx).2.1 i,
        (eq_zero_of_notMem_derivSupport hx).2.2 i⟩)
      hB (by positivity) hB (hθ1 i) (fun j x => hθ2 i j x) hQB
  have hint : ∀ i, IntegrableOn (fun x => (L.flux (g x) x - c) i *
      (coordinateDerivative i θ x * χ x)) Q := fun i =>
    integrable_mul_of_memLp_two (hW.eval i) (hΦ i).1
  have hpair := ofReal_abs_setAverage_dot_le (U := Q) hQ0 hQt
    (F := fun x => L.flux (g x) x - c) (Φ := fun x i => coordinateDerivative i θ x * χ x)
    (DΦ := fun i x => coordinateDerivative i θ x • h x +
      χ x • gradient (coordinateDerivative i θ) x) hΦ hint hBi
  have hpair2 : ENNReal.ofReal |⨍ x in Q, dot (L.flux (g x) x - c)
      (fun i => coordinateDerivative i θ x * χ x)| ≤ ENNReal.ofReal (b * Bn) := by
    rw [ENNReal.ofReal_mul hb0]
    exact hpair.trans (mul_le_mul' hb le_rfl)
  have hpair3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb0 hBn0)).1 hpair2
  have hdot : ∀ x, χ x * dot (L.flux (g x) x - c) (gradient θ x) =
      dot (L.flux (g x) x - c) (fun i => coordinateDerivative i θ x * χ x) := fun x => by
    simp only [dot, Finset.mul_sum, gradient]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint2 : ∫ x in Q, dot (L.flux (g x) x - c) (fun i => coordinateDerivative i θ x * χ x) =
      (volume Q).toReal * ⨍ x in Q, dot (L.flux (g x) x - c)
        (fun i => coordinateDerivative i θ x * χ x) := by
    rw [setAverage_eq, smul_eq_mul, measureReal_def]
    exact (mul_inv_cancel_left₀ hmQ.ne' _).symm
  rw [heq]
  calc |∫ x in Q, θ x * dot (L.flux (g x) x - c) (h x)|
      = |∫ x in Q, dot (L.flux (g x) x - c) (fun i => coordinateDerivative i θ x * χ x)| := by
        rw [hid, abs_neg]
        simp_rw [hdot]
    _ = (volume Q).toReal * |⨍ x in Q, dot (L.flux (g x) x - c)
          (fun i => coordinateDerivative i θ x * χ x)| := by
        rw [hint2, abs_mul, abs_of_pos hmQ]
    _ ≤ (volume Q).toReal * (b * Bn) := mul_le_mul_of_nonneg_left hpair3 hmQ.le
    _ = _ := by
        rw [hBn, Real.sqrt_inv, mul_mul_inv_sqrt_aux _ _ _ hmQ]
        ring

/-! ## The pairing of the sum -/

private theorem sum_mul_add_le_aux {ι : Type*} (S : Finset ι) (r c a g : ι → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : ∑ n ∈ S, r n * c n * (α * a n + g n) ≤
      Real.sqrt (∑ n ∈ S, (r n * c n) ^ 2) *
        (α * Real.sqrt (∑ n ∈ S, a n ^ 2) + Real.sqrt (∑ n ∈ S, g n ^ 2)) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => r n * c n) a
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => r n * c n) g
  have e : ∑ n ∈ S, r n * c n * (α * a n + g n) =
      α * ∑ n ∈ S, r n * c n * a n + ∑ n ∈ S, r n * c n * g n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hα]

namespace Lagrangian

/-- **The pairing of cut-off patch fluxes with an `H¹₀(U)` function**, (11.95): for minimizers
`(vₙ, gₙ)` on convex patches `Qₙ`, smooth cutoffs `θₙ` with compact support in `Qₙ ∩ U`,
`|∇θₙ| ≲ A/ρ`, `|∇²θₙ| ≲ (A/ρ)²`, `|Qₙ|^{-1/d} ≤ A/ρ`, at most `N` of the `θₙ` nonzero at
each point, and `‖D_pL(gₙ, ·) - cₙ‖_{Ĥ⁻¹(Qₙ)} ≤ bₙ`, the derivative of `χ ∈ H¹₀(U)` can be
moved onto the cutoffs, which bounds `∫_U (Σₙ θₙ (D_pL(gₙ, ·) - cₙ)) · ∇χ`. -/
theorem IsMinimizer.abs_setIntegral_finsetSum_cutoff_flux_dot_le {Λ K : ℝ} {L : Lagrangian d Λ K}
    {U : Set (Vec d)} (hU : IsOpen U) {ι : Type*} (S : Finset ι) {Q : ι → Set (Vec d)}
    (hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n)) {p : ι → Vec d} {v : ι → Vec d → ℝ}
    {g : ι → Vec d → Vec d} (hv : ∀ n ∈ S, L.IsMinimizer (Q n) (p n) (v n) (g n))
    (c : ι → Vec d) {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ U)
    {A ρ : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hθ1 : ∀ n ∈ S, ∀ i x, |coordinateDerivative i (θ n) x| ≤ A / ρ)
    (hθ2 : ∀ n ∈ S, ∀ i j x,
      |coordinateDerivative j (coordinateDerivative i (θ n)) x| ≤ (A / ρ) ^ 2)
    (hQρ : ∀ n ∈ S, (volume (Q n)).toReal ^ ((-1 : ℝ) / d) ≤ A / ρ)
    {N : ℕ} (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N)
    {b : ι → ℝ} (hb0 : ∀ n ∈ S, 0 ≤ b n)
    (hb : ∀ n ∈ S, vectorHatNegativeSobolevNorm (Q n) (fun x => L.flux (g n x) x - c n) ≤
      ENNReal.ofReal (b n))
    {χ : Vec d → ℝ} {h : Vec d → Vec d} (hχ : H01 U χ h) :
    |∫ x in U, dot (∑ n ∈ S, θ n x • (L.flux (g n x) x - c n)) (h x)| ≤
      Real.sqrt (2 * N) * (A / ρ) * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) *
        ((1 + Real.sqrt d) * (A / ρ) * Real.sqrt (∫ x in U, χ x ^ 2) +
          Real.sqrt (∫ x in U, euclideanSq (h x))) := by
  classical
  have hB : 0 ≤ A / ρ := div_nonneg hA hρ.le
  have hα0 : 0 ≤ (1 + Real.sqrt d) * (A / ρ) := by positivity
  have hχ2 : MemLp χ 2 (volume.restrict U) := hχ.h1.1
  have hh2 : MemLp h 2 (volume.restrict U) := hχ.h1.2.1
  have hD : ∀ n ∈ S, MeasurableSet (derivSupport (θ n)) := fun n hn =>
    (isOpen_derivSupport (hθ n hn)).measurableSet
  have hia : ∀ n ∈ S, Integrable ((derivSupport (θ n)).indicator fun y => χ y ^ 2)
      (volume.restrict U) := fun n hn => hχ2.integrable_sq.indicator (hD n hn)
  have hig : ∀ n ∈ S, Integrable ((derivSupport (θ n)).indicator fun y => euclideanSq (h y))
      (volume.restrict U) := fun n hn =>
    (integrable_euclideanSq_of_memLp hh2).indicator (hD n hn)
  have hint : ∀ n ∈ S, Integrable (fun x => θ n x * dot (L.flux (g n x) x - c n) (h x))
      (volume.restrict U) := by
    intro n hn
    have hW := memLp_flux_sub_of_isMinimizer (hQ n hn) (hv n hn) (c n)
    have hW' : MemLp (fun x => L.flux (g n x) x - c n) 2 (volume.restrict (Q n ∩ U)) :=
      hW.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hh' : MemLp h 2 (volume.restrict (Q n ∩ U)) :=
      hh2.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    obtain ⟨C, hC⟩ := (hθc n hn).exists_bound_of_continuous (hθ n hn).continuous
    have h1 : Integrable (fun x => θ n x * dot (L.flux (g n x) x - c n) (h x))
        (volume.restrict (Q n ∩ U)) :=
      (integrable_dot_of_memLp_two hW' hh').bdd_mul (hθ n hn).continuous.aestronglyMeasurable
        (Eventually.of_forall hC)
    have h2 : Integrable (fun x => θ n x * dot (L.flux (g n x) x - c n) (h x)) volume := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Q n ∩ U) ?_).1 h1
      intro x hx
      have hθx : θ n x ≠ 0 := fun h0 => hx (by simp [h0])
      exact hθQ n hn (subset_tsupport _ hθx)
    exact h2.integrableOn
  set X : ι → ℝ := fun n =>
    Real.sqrt (∫ x in U, (derivSupport (θ n)).indicator (fun y => χ y ^ 2) x) with hXdef
  set Y : ι → ℝ := fun n =>
    Real.sqrt (∫ x in U, (derivSupport (θ n)).indicator (fun y => euclideanSq (h y)) x)
    with hYdef
  have hterm : ∀ n ∈ S, |∫ x in U, θ n x * dot (L.flux (g n x) x - c n) (h x)| ≤
      Real.sqrt (volume (Q n)).toReal * b n * (A / ρ) *
        ((1 + Real.sqrt d) * (A / ρ) * X n + Y n) := fun n hn =>
    abs_setIntegral_cutoff_flux_dot_le hU (hQ n hn) (hv n hn) (c n) (hθ n hn) (hθc n hn)
      (hθQ n hn) hB (hθ1 n hn) (hθ2 n hn) (hQρ n hn) (hb0 n hn) (hb n hn) hχ.h1
  have hXsq : ∑ n ∈ S, X n ^ 2 ≤ N * ∫ x in U, χ x ^ 2 := by
    calc ∑ n ∈ S, X n ^ 2
        = ∑ n ∈ S, ∫ x in U, (derivSupport (θ n)).indicator (fun y => χ y ^ 2) x :=
          Finset.sum_congr rfl fun n _ =>
            Real.sq_sqrt (integral_nonneg fun x => Set.indicator_nonneg (fun y _ => sq_nonneg _) x)
      _ = ∫ x in U, ∑ n ∈ S, (derivSupport (θ n)).indicator (fun y => χ y ^ 2) x :=
          (integral_finsetSum _ hia).symm
      _ ≤ ∫ x in U, (N : ℝ) * χ x ^ 2 :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x => Finset.sum_nonneg fun n _ =>
              Set.indicator_nonneg (fun y _ => sq_nonneg _) x)
            (hχ2.integrable_sq.const_mul _)
            (ae_of_all _ fun x =>
              sum_indicator_derivSupport_le S hθ hN (fun y => sq_nonneg (χ y)) x)
      _ = _ := integral_const_mul _ _
  have hYsq : ∑ n ∈ S, Y n ^ 2 ≤ N * ∫ x in U, euclideanSq (h x) := by
    calc ∑ n ∈ S, Y n ^ 2
        = ∑ n ∈ S, ∫ x in U, (derivSupport (θ n)).indicator (fun y => euclideanSq (h y)) x :=
          Finset.sum_congr rfl fun n _ =>
            Real.sq_sqrt (integral_nonneg fun x =>
              Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) x)
      _ = ∫ x in U, ∑ n ∈ S, (derivSupport (θ n)).indicator (fun y => euclideanSq (h y)) x :=
          (integral_finsetSum _ hig).symm
      _ ≤ ∫ x in U, (N : ℝ) * euclideanSq (h x) :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x => Finset.sum_nonneg fun n _ =>
              Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) x)
            ((integrable_euclideanSq_of_memLp hh2).const_mul _)
            (ae_of_all _ fun x =>
              sum_indicator_derivSupport_le S hθ hN (fun y => euclideanSq_nonneg (h y)) x)
      _ = _ := integral_const_mul _ _
  have hCS := sum_mul_add_le_aux S (fun n => Real.sqrt (volume (Q n)).toReal) b X Y hα0
  have hR : ∑ n ∈ S, (Real.sqrt (volume (Q n)).toReal * b n) ^ 2 =
      ∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  beta_reduce at hCS
  rw [hR] at hCS
  have e : ∀ x, dot (∑ n ∈ S, θ n x • (L.flux (g n x) x - c n)) (h x) =
      ∑ n ∈ S, θ n x * dot (L.flux (g n x) x - c n) (h x) := fun x => by
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring
  have hsplit : ∫ x in U, dot (∑ n ∈ S, θ n x • (L.flux (g n x) x - c n)) (h x) =
      ∑ n ∈ S, ∫ x in U, θ n x * dot (L.flux (g n x) x - c n) (h x) := by
    rw [← integral_finsetSum S hint]
    exact integral_congr_ae (Eventually.of_forall e)
  rw [hsplit]
  calc |∑ n ∈ S, ∫ x in U, θ n x * dot (L.flux (g n x) x - c n) (h x)|
      ≤ ∑ n ∈ S, |∫ x in U, θ n x * dot (L.flux (g n x) x - c n) (h x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, Real.sqrt (volume (Q n)).toReal * b n * (A / ρ) *
          ((1 + Real.sqrt d) * (A / ρ) * X n + Y n) := Finset.sum_le_sum hterm
    _ = (A / ρ) * ∑ n ∈ S, Real.sqrt (volume (Q n)).toReal * b n *
          ((1 + Real.sqrt d) * (A / ρ) * X n + Y n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ (A / ρ) * (Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) *
          ((1 + Real.sqrt d) * (A / ρ) * (Real.sqrt N * Real.sqrt (∫ x in U, χ x ^ 2)) +
            Real.sqrt N * Real.sqrt (∫ x in U, euclideanSq (h x)))) := by
        refine mul_le_mul_of_nonneg_left (hCS.trans ?_) hB
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hα0) ?_
        · rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
          exact Real.sqrt_le_sqrt hXsq
        · rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
          exact Real.sqrt_le_sqrt hYsq
    _ = Real.sqrt N * (A / ρ) * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) *
          ((1 + Real.sqrt d) * (A / ρ) * Real.sqrt (∫ x in U, χ x ^ 2) +
            Real.sqrt (∫ x in U, euclideanSq (h x))) := by ring
    _ ≤ _ := by
        have hsq : Real.sqrt N ≤ Real.sqrt (2 * N) :=
          Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
        have hT : 0 ≤ (1 + Real.sqrt d) * (A / ρ) * Real.sqrt (∫ x in U, χ x ^ 2) +
            Real.sqrt (∫ x in U, euclideanSq (h x)) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq hB) (Real.sqrt_nonneg _)) hT

end Lagrangian

end QSH
