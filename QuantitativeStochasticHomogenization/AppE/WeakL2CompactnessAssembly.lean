import QuantitativeStochasticHomogenization.AppE.WeakL2CompactnessSlices

/-!
# The limit of solutions in `ℝ^d × (0, ∞)` (part 4 of the proof of `weakL2Compactness_statement`)

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30672–30676: "u_δ → u weakly in H¹par((ε², ∞) × Rd), and hence u ... is a continuous weak
solution").

With the glued gradient `Du` of `WeakL2Glue.exists_glued_gradient` and its slices
(`WeakL2Slices.ae_hasWeakGradient_slice`):

* on every cylinder `C = B_R × [t₀, t₁]`, `0 < t₀ < t₁`, the pair `(u, Du)` is a function of
  `H¹_par(C)` (`WeakL2Assembly.cylH1`: `u` is continuous on the compact closure of `C`);
* it solves the equation there (`WeakL2Assembly.flux_limit`): `∫ w_k ∂ₜφ → ∫ u ∂ₜφ` by the
  uniform convergence on `tsupport φ`, and `∫ a∇w_k · ∇φ = ∫ ∇w_k · a∇φ → ∫ Du · a∇φ` by the
  symmetry of `a` and the weak convergence, `a∇φ` being bounded (`|a_ij| ≤ Λ` by ellipticity);
* the energy on `U × [t₀, t₁]` is at most the `liminf` (`WeakL2Assembly.lintegral_le_liminf`):
  along a subsequence realizing a value below the `liminf`, `|∇w_k|² ≥ 2 ∇w_k · Du - |Du|²` and
  the weak convergence give the bound.

`weakL2Compactness` proves `weakL2Compactness_statement` (AppE/LemmaE8Interfaces.lean).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace WeakL2Assembly

open WeakL2Interface WeakGradientLimit WeakL2Glue WeakL2Slices

variable {d : ℕ} {Λ : ℝ}

/-! ### Scalar products and the coefficient field -/

/-- `(x + y) · z = x · z + y · z`. -/
theorem dot_add_l (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `x · (y + z) = x · y + x · z`. -/
theorem dot_add_r (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `(x - y) · z = x · z - y · z`. -/
theorem dot_sub_l (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `x · (y - z) = x · y - x · z`. -/
theorem dot_sub_r (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `2 x · y - |y|² ≤ |x|²`. -/
theorem two_dot_sub_le (x y : Vec d) : 2 * dot x y - euclideanSq y ≤ euclideanSq x := by
  have h0 : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∑ i, (x i - y i) ^ 2 = euclideanSq x - 2 * dot x y + euclideanSq y := by
    simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- For a symmetric `A`, `(A y) · z = y · (A z)`. -/
theorem dot_mulVec_comm (A : Mat d) (hA : ∀ i j, A j i = A i j) (y z : Vec d) :
    dot (A.mulVec y) z = dot y (A.mulVec z) := by
  show ∑ i, (∑ j, A i j * y j) * z i = ∑ j, y j * ∑ i, A j i * z i
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hA i j]
  ring

/-- The entries of a symmetric matrix with `|ξ|² ≤ ξ · Aξ ≤ Λ|ξ|²` are bounded by `Λ`
(polarization with `eᵢ ± eⱼ`). -/
theorem abs_le_of_elliptic (A : Mat d) (hA : ∀ i j, A j i = A i j)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧
      dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (i j : Fin d) : |A i j| ≤ max Λ 0 := by
  have hB : ∀ k l : Fin d, dot (Pi.single k 1 : Vec d) (A.mulVec (Pi.single l 1)) = A k l := by
    intro k l
    show ∑ m, (Pi.single k 1 : Vec d) m * ∑ n, A m n * (Pi.single l 1 : Vec d) n = A k l
    simp [Pi.single_apply]
  have hS : ∀ k l : Fin d,
      dot (Pi.single k 1 : Vec d) (Pi.single l 1) = if l = k then 1 else 0 := by
    intro k l
    show ∑ m, (Pi.single k 1 : Vec d) m * (Pi.single l 1 : Vec d) m = _
    simp [Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    have h := hell (Pi.single i 1)
    have he : euclideanSq (Pi.single i 1 : Vec d) = 1 := by
      show dot _ _ = _
      rw [hS]
      simp
    rw [hB, he] at h
    rw [abs_of_nonneg (by linarith [h.1])]
    linarith [h.2, le_max_left Λ 0]
  · have hp := hell (Pi.single i 1 + Pi.single j 1)
    have hm := hell (Pi.single i 1 - Pi.single j 1)
    have qp : dot (Pi.single i 1 + Pi.single j 1 : Vec d)
        (A.mulVec (Pi.single i 1 + Pi.single j 1)) = A i i + A i j + A j i + A j j := by
      rw [Matrix.mulVec_add, dot_add_l, dot_add_r, dot_add_r, hB, hB, hB, hB]
      ring
    have qm : dot (Pi.single i 1 - Pi.single j 1 : Vec d)
        (A.mulVec (Pi.single i 1 - Pi.single j 1)) = A i i - A i j - A j i + A j j := by
      rw [Matrix.mulVec_sub, dot_sub_l, dot_sub_r, dot_sub_r, hB, hB, hB, hB]
      ring
    have sp : euclideanSq (Pi.single i 1 + Pi.single j 1 : Vec d) = 2 := by
      show dot _ _ = _
      rw [dot_add_l, dot_add_r, dot_add_r, hS, hS, hS, hS]
      norm_num [hij, Ne.symm hij]
    have sm : euclideanSq (Pi.single i 1 - Pi.single j 1 : Vec d) = 2 := by
      show dot _ _ = _
      rw [dot_sub_l, dot_sub_r, dot_sub_r, hS, hS, hS, hS]
      norm_num [hij, Ne.symm hij]
    rw [qp, sp] at hp
    rw [qm, sm] at hm
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2, hA i j, le_max_left Λ 0]

/-- The entries of `a(x)` are bounded by `Λ`. -/
theorem abs_entry_le (a : CoefficientField d Λ) (x : Vec d) (i j : Fin d) :
    |a.field x i j| ≤ max Λ 0 :=
  abs_le_of_elliptic (a.field x)
    (fun i j => by
      have h := congrFun (congrFun (a.symmetric x) i) j
      rwa [Matrix.transpose_apply] at h)
    (a.elliptic x) i j

/-- `(a(x) y) · z = y · (a(x) z)`. -/
theorem dot_field_comm (a : CoefficientField d Λ) (x : Vec d) (y z : Vec d) :
    dot ((a x).mulVec y) z = dot y ((a x).mulVec z) :=
  dot_mulVec_comm (a.field x)
    (fun i j => by
      have h := congrFun (congrFun (a.symmetric x) i) j
      rwa [Matrix.transpose_apply] at h) y z

/-- The entries `a_kj(x)` are measurable as functions of `(x, t)`. -/
theorem aestronglyMeasurable_entry (a : CoefficientField d Λ) (k j : Fin d)
    (S : Set (Vec d × ℝ)) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => a.field z.1 k j) (volume.restrict S) := by
  have h : AEStronglyMeasurable (fun z : Vec d × ℝ => a.field z.1 k j)
      ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) :=
    (a.locally_integrable k j).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  rw [← Measure.volume_eq_prod] at h
  exact h.restrict

/-- `a(x) g(x, t)` is in `L²` of a set of finite measure for `g` continuous and bounded. -/
theorem memLp_mulVec (a : CoefficientField d Λ) {S : Set (Vec d × ℝ)}
    [IsFiniteMeasure (volume.restrict S)] {g : Vec d × ℝ → Vec d} (hg : Continuous g) {Cg : ℝ}
    (hCg : ∀ z j, |g z j| ≤ Cg) :
    MemLp (fun z => (a z.1).mulVec (g z)) 2 (volume.restrict S) := by
  refine MemLp.of_eval fun k => ?_
  have e : (fun z : Vec d × ℝ => (a z.1).mulVec (g z) k) =
      ∑ j, fun z => a.field z.1 k j * g z j := by
    funext z
    rw [Finset.sum_apply]
    rfl
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => (a z.1).mulVec (g z) k)
      (volume.restrict S) := by
    rw [e]
    refine Finset.sum_induction _ (fun f => AEStronglyMeasurable f (volume.restrict S))
      (fun f1 f2 h1 h2 => h1.add h2) aestronglyMeasurable_const fun j _ => ?_
    exact (aestronglyMeasurable_entry a k j S).mul
      ((continuous_apply j).comp hg).aestronglyMeasurable
  refine MemLp.of_bound hmeas ((d : ℝ) * (max Λ 0 * Cg)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  show |∑ j, a.field z.1 k j * g z j| ≤ _
  calc |∑ j, a.field z.1 k j * g z j| ≤ ∑ j, |a.field z.1 k j * g z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, max Λ 0 * Cg := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_entry_le a _ k j) (hCg z j) (abs_nonneg _) (le_max_right _ _)
    _ = (d : ℝ) * (max Λ 0 * Cg) := by simp

/-! ### Products of `L²` functions -/

/-- The product of two `L²` functions is integrable. -/
theorem integrable_mul_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  refine Integrable.mono' (hf.integrable_sq.add hg.integrable_sq)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  show ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (f x), sq_abs (g x), sq_nonneg (|f x| - |g x|), abs_nonneg (f x),
    abs_nonneg (g x)]

/-- The scalar product of two `L²` fields is integrable. -/
theorem integrable_dot {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : X → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    integrable_mul_of_memLp_two (memLp_pi_iff.1 hF i) (memLp_pi_iff.1 hG i)

/-! ### `(u, Du)` is in `H¹_par` of every cylinder -/

/-- `u`, continuous on `ℝ^d × (0, ∞)`, is bounded on `B_R × [t₀, t₁]` for `0 < t₀`. -/
theorem exists_bound_cyl {u : Vec d × ℝ → ℝ} (hu : ContinuousOn u (univ ×ˢ Ioi 0)) (R : ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) : ∃ M, ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, |u z| ≤ M := by
  have hK : IsCompact (Metric.closedBall (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : Metric.closedBall (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆ univ ×ˢ Ioi (0 : ℝ) :=
    fun z hz => ⟨mem_univ _, lt_of_lt_of_le ht₀ hz.2.1⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKsub)
  refine ⟨M, fun z hz => ?_⟩
  have h := hM z ⟨WeakL2Interface.ball_subset_closedBall R hz.1, hz.2⟩
  rwa [Real.norm_eq_abs] at h

/-- `u ∈ L²(B_R × [t₀, t₁])`. -/
theorem memLp_cyl_of_continuousOn {u : Vec d × ℝ → ℝ} (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    MemLp u 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := by
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  obtain ⟨M, hM⟩ := exists_bound_cyl hu R (t₁ := t₁) ht₀
  have hsub : ball (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆ univ ×ˢ Ioi (0 : ℝ) :=
    fun z hz => ⟨mem_univ _, lt_of_lt_of_le ht₀ hz.2.1⟩
  refine MemLp.of_bound ((hu.mono hsub).aestronglyMeasurable (measurableSet_cyl R t₀ t₁)) M ?_
  filter_upwards [ae_restrict_mem (measurableSet_cyl (d := d) R t₀ t₁)] with z hz
  rw [Real.norm_eq_abs]
  exact hM z hz

/-- A weak gradient on `ℝ^d` is a weak gradient on every `U` in the sense of the parabolic
library. -/
theorem hasWeakGradientOn_of_hasWeakGradient {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HasWeakGradient univ f g) (U : Set (Vec d)) : PDE.HasWeakGradientOn U f g := by
  intro i φ hφ hc hU
  have hw := (h i).2.2 φ ⟨hφ, hc, subset_univ _⟩
  rw [setIntegral_univ, setIntegral_univ] at hw
  have z1 : ∀ x ∉ U, f x * fderiv ℝ φ x (PDE.basisVec i) = 0 := fun x hx => by
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => hx (hU (tsupport_fderiv_subset ℝ h'))
    simp [h0]
  have z2 : ∀ x ∉ U, g x i * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hU h')), mul_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero z1).trans
    (hw.trans (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero z2).symm))

/-- The slice weak gradients for a.e. `t ∈ [t₀, t₁]`, `0 < t₀`. -/
theorem ae_hasWeakGradientOn_Icc {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (U : Set (Vec d)) :
    ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      PDE.HasWeakGradientOn U (PDE.parSlice u t) (PDE.parSlice Du t) :=
  (ae_restrict_of_ae_restrict_of_subset (fun _ ht => lt_of_lt_of_le ht₀ ht.1) h).mono
    fun _ ht => hasWeakGradientOn_of_hasWeakGradient ht U

/-- Every slice `u(·, t)`, `t ∈ [t₀, t₁]`, is in `L²` of every compact set. -/
theorem sliceL2loc_of_continuousOn {u : Vec d × ℝ → ℝ} (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ∀ t ∈ Icc t₀ t₁, ∀ K : Set (Vec d), IsCompact K → K ⊆ ball (0 : Vec d) R →
      MemLp (PDE.parSlice u t) 2 (volume.restrict K) := by
  intro t ht K hK _
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have hc : Continuous fun x : Vec d => u (x, t) :=
    hu.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, ht0⟩
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hM x hx

/-- `t ↦ ∫_{B_R} u(x, t) ψ(x) dx` is continuous on `[t₀, t₁]` for `ψ ∈ L²_c(B_R)`. -/
theorem weakCont_of_continuousOn {u : Vec d × ℝ → ℝ} (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ψ : Vec d → ℝ) (hψ : PDE.IsL2c (ball (0 : Vec d) R) ψ) :
    ContinuousOn (fun t => ∫ x in ball (0 : Vec d) R, u (x, t) * ψ x) (Icc t₀ t₁) := by
  have hfin := isFiniteMeasure_ball (d := d) R
  have hψ2 : MemLp ψ 2 (volume.restrict (ball (0 : Vec d) R)) := hψ.1
  obtain ⟨M, hM⟩ := exists_bound_cyl hu R (t₁ := t₁) ht₀
  refine continuousOn_of_dominated (bound := fun x => M * ‖ψ x‖) ?_ ?_ ?_ ?_
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht.1
    have hc : Continuous fun x : Vec d => u (x, t) :=
      hu.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, ht0⟩
    exact hc.aestronglyMeasurable.mul hψ2.aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem (WeakL2Interface.isOpen_ball (0 : Vec d) R).measurableSet]
      with x hx
    show ‖u (x, t) * ψ x‖ ≤ M * ‖ψ x‖
    rw [norm_mul, Real.norm_eq_abs (u (x, t))]
    exact mul_le_mul_of_nonneg_right (hM (x, t) ⟨hx, ht⟩) (norm_nonneg _)
  · exact (hψ2.integrable one_le_two).norm.const_mul M
  · refine Eventually.of_forall fun x => ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨mem_univ _, lt_of_lt_of_le ht₀ ht.1⟩

/-- The function `(u, Du)` of `H¹_par(B_R × [t₀, t₁])`. -/
def cylH1 (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) (R t₀ t₁ : ℝ)
    (h1 : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (h2 : ∀ i : Fin d,
      MemLp (fun z => Du z i) 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (h3 : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      PDE.HasWeakGradientOn (ball (0 : Vec d) R) (PDE.parSlice u t) (PDE.parSlice Du t))
    (h4 : ∀ t ∈ Icc t₀ t₁, ∀ K : Set (Vec d), IsCompact K → K ⊆ ball (0 : Vec d) R →
      MemLp (PDE.parSlice u t) 2 (volume.restrict K))
    (h5 : ∀ ψ : Vec d → ℝ, PDE.IsL2c (ball (0 : Vec d) R) ψ →
      ContinuousOn (fun t => ∫ x in ball (0 : Vec d) R, u (x, t) * ψ x) (Icc t₀ t₁)) :
    PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁) :=
  ⟨u, Du, h1, h2, h3, h4, h5⟩

/-! ### The equation in the limit -/

/-- `∫ w_k g → ∫ u g` for `g` continuous with compact support in `ℝ^d × (0, ∞)`, by the uniform
convergence on the support. -/
theorem tendsto_integral_mul_of_unif {w : ℕ → Vec d × ℝ → ℝ} {u : Vec d × ℝ → ℝ}
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hunif : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K)
    {μ : Measure (Vec d × ℝ)} [IsFiniteMeasure μ] {g : Vec d × ℝ → ℝ} (hg : Continuous g)
    {K : Set (Vec d × ℝ)} (hK : IsCompact K) (hKsub : K ⊆ univ ×ˢ Ioi 0)
    (hg0 : ∀ z ∉ K, g z = 0) (hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (w k) μ) :
    Tendsto (fun k => ∫ z, w k z * g z ∂μ) atTop (𝓝 (∫ z, u z * g z ∂μ)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_le_of_isCompact hg hK hg0
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn (hu.mono hKsub)
  have hunifK : ∀ᶠ k in atTop, ∀ z ∈ K, dist (u z) (w k z) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 (hunif K hKsub hK) 1 one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (max Mu 0 + 1) * Cg)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hmeas] with k hk
    exact hk.mul hg.aestronglyMeasurable
  · filter_upwards [hunifK] with k hk
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hz : z ∈ K
    · have h1 : |w k z| ≤ max Mu 0 + 1 := by
        have hd := hk z hz
        rw [Real.dist_eq] at hd
        have hu' : |u z| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu z hz
        have := abs_sub_abs_le_abs_sub (w k z) (u z)
        rw [abs_sub_comm] at this
        linarith [le_max_left Mu 0]
      exact mul_le_mul h1 (hCg z) (abs_nonneg _) (by positivity)
    · rw [hg0 z hz, abs_zero, mul_zero]
      positivity
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ K
    · exact ((hunif K hKsub hK).tendsto_at hz).mul_const _
    · simp only [hg0 z hz, mul_zero]
      exact tendsto_const_nhds

/-- **The equation passes to the limit.** Filled gap for AKM.txt 30672–30676: on a cylinder
`C = B_R × [t₀, t₁]` (`0 < t₀`), if for `k` large `w k` agrees a.e. on `C` with a solution whose
gradient is `Dw k`, `w k → u` locally uniformly and `Dw (s k) ⇀ Du` weakly in `L²(C)`, then
`∫_C (-u ∂ₜφ + a Du · ∇φ) = 0` for every `C¹` test `φ` (and the integrand is integrable). -/
theorem flux_limit (a : CoefficientField d Λ) {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    {w : ℕ → Vec d × ℝ → ℝ} {Dw : ℕ → Vec d × ℝ → Vec d} {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d}
    (hsol : ∀ᶠ k in atTop, ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
      v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
      (∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z) ∧
      IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) v (fun _ => 0))
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hunif : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (hlim : WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))
      (fun k => Dw (s k)) Du)
    (hDu : MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (huL : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (φ : PDE.ParTestFunction (ball (0 : Vec d) R) (interior (Icc t₀ t₁))) :
    IntegrableOn (fun z => -(u z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (Du z) + 0) (PDE.parSpaceGrad φ.toFun z))
      (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) ∧
    ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, (-(u z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (Du z) + 0) (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  have hCm := measurableSet_cyl (d := d) R t₀ t₁
  set μ : Measure (Vec d × ℝ) := volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) with hμ
  have hK : IsCompact (tsupport φ.toFun) := φ.hasCompactSupport.isCompact
  have hKO : tsupport φ.toFun ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_Icc.subset)
  have hKpos : tsupport φ.toFun ⊆ univ ×ˢ Ioi (0 : ℝ) := fun z hz =>
    ⟨mem_univ _, ht₀.trans (hKO hz).2.1⟩
  have hfd : Continuous (fderiv ℝ φ.toFun) := φ.contDiff.continuous_fderiv (by simp)
  have hfd0 : ∀ z ∉ tsupport φ.toFun, fderiv ℝ φ.toFun z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
  -- the time derivative
  have htc : Continuous fun z => PDE.parTimeDeriv φ.toFun z := by
    simp only [PDE.parTimeDeriv]
    exact hfd.clm_apply continuous_const
  have ht0 : ∀ z ∉ tsupport φ.toFun, PDE.parTimeDeriv φ.toFun z = 0 := fun z hz => by
    simp [PDE.parTimeDeriv, hfd0 z hz]
  obtain ⟨Ct, -, hCt⟩ := exists_abs_le_of_isCompact htc hK ht0
  -- the spatial gradient and `ψ = a ∇φ`
  have hgc : Continuous fun z => PDE.parSpaceGrad φ.toFun z :=
    continuous_pi fun j => by
      simp only [PDE.parSpaceGrad]
      exact hfd.clm_apply continuous_const
  have hg0 : ∀ z ∉ tsupport φ.toFun, PDE.parSpaceGrad φ.toFun z = 0 := fun z hz => by
    funext j
    simp [PDE.parSpaceGrad, hfd0 z hz]
  obtain ⟨Cv, hCv⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
  have hCg : ∀ z j, |PDE.parSpaceGrad φ.toFun z j| ≤ max Cv 0 := by
    intro z j
    by_cases hz : z ∈ tsupport φ.toFun
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans ((hCv z hz).trans (le_max_left _ _))
    · rw [hg0 z hz]
      simp only [Pi.zero_apply, abs_zero]
      exact le_max_right _ _
  have hψ : MemLp (fun z => (a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) 2 μ :=
    memLp_mulVec a hgc hCg
  have hsymm : ∀ (y : Vec d) (z : Vec d × ℝ),
      dot ((a z.1).mulVec y + 0) (PDE.parSpaceGrad φ.toFun z) =
        dot y ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) := fun y z => by
    rw [add_zero, dot_field_comm]
  -- the identity for `k` large
  have hstep : ∀ᶠ k in atTop, -(∫ z, w k z * PDE.parTimeDeriv φ.toFun z ∂μ) +
      ∫ z, dot (Dw k z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) ∂μ = 0 := by
    filter_upwards [hsol] with k hk
    obtain ⟨v, hv, hvg, hveq⟩ := hk
    obtain ⟨-, hzero⟩ := hveq φ
    have i1 : Integrable (fun z => w k z * PDE.parTimeDeriv φ.toFun z) μ :=
      integrable_mul_of_memLp (v.memL2.ae_eq hv) htc.aestronglyMeasurable hCt
    have i2 : Integrable (fun z => dot (Dw k z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)))
        μ := integrable_dot (memLp_of_grad_eq v hvg) hψ
    have e1 : ∫ z, (-(w k z * PDE.parTimeDeriv φ.toFun z) +
        dot (Dw k z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z))) ∂μ =
        -(∫ z, w k z * PDE.parTimeDeriv φ.toFun z ∂μ) +
          ∫ z, dot (Dw k z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) ∂μ := by
      rw [integral_add i1.fun_neg i2, integral_neg]
    rw [← e1]
    refine (integral_congr_ae ?_).trans hzero
    filter_upwards [hv, ae_restrict_mem hCm] with z hz hzC
    show -(w k z * PDE.parTimeDeriv φ.toFun z) +
        dot (Dw k z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) =
      -(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (v.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)
    rw [hsymm, hz, hvg z hzC]
  -- the limit
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (w k) μ := hsol.mono fun k hk => by
    obtain ⟨v, hv, -, -⟩ := hk
    exact v.memL2.aestronglyMeasurable.congr hv
  have T1 := (tendsto_integral_mul_of_unif hu hunif htc hK hKpos ht0 hmeas).comp
    hs.tendsto_atTop
  have T2 := hlim _ hψ
  have T := T1.neg.add T2
  have hT0 : Tendsto (fun k => -(∫ z, w (s k) z * PDE.parTimeDeriv φ.toFun z ∂μ) +
      ∫ z, dot (Dw (s k) z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hs.tendsto_atTop.eventually hstep).mono fun k hk => hk.symm)
  have hlim0 := tendsto_nhds_unique T hT0
  have i1 : Integrable (fun z => u z * PDE.parTimeDeriv φ.toFun z) μ :=
    integrable_mul_of_memLp huL htc.aestronglyMeasurable hCt
  have i2 : Integrable (fun z => dot (Du z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z))) μ :=
    integrable_dot hDu hψ
  have e : (fun z => -(u z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (Du z) + 0) (PDE.parSpaceGrad φ.toFun z)) =
      fun z => -(u z * PDE.parTimeDeriv φ.toFun z) +
        dot (Du z) ((a z.1).mulVec (PDE.parSpaceGrad φ.toFun z)) := by
    funext z
    rw [hsymm]
  refine ⟨?_, ?_⟩
  · show Integrable _ μ
    rw [e]
    exact i1.fun_neg.add i2
  · show ∫ z, _ ∂μ = 0
    rw [e, integral_add i1.fun_neg i2, integral_neg]
    exact hlim0

/-! ### The energy -/

/-- **Lower semicontinuity of the energy.** Filled gap for AKM.txt 30672–30676: for `U` open and
bounded and `0 < t₀`, `∫_{U × [t₀, t₁]} |Du|² ≤ liminf ∫_{U × [t₀, t₁]} |Dw k|²`. Proof: if the
`liminf` were below a value `b < ∫ |Du|²`, a subsequence with energies below `b` has a further
subsequence with `Dw ⇀ Du` in `L²`; testing with `Du 1_{U × [t₀, t₁]}` and
`|∇w|² ≥ 2 ∇w · Du - |Du|²` gives `∫ |Du|² ≤ b`. -/
theorem lintegral_le_liminf {w : ℕ → Vec d × ℝ → ℝ} {Dw : ℕ → Vec d × ℝ → Vec d}
    {Du : Vec d × ℝ → Vec d}
    (hsol : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∀ᶠ k in atTop,
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
        v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
        ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z)
    (hDu : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ s : ℕ → ℕ, StrictMono s ∧
        WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))
          (fun k => Dw (σ (s k))) Du)
    (U : Set (Vec d)) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (t₀ t₁ : ℝ)
    (ht₀ : 0 < t₀) :
    ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
      liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Dw k z))) atTop := by
  by_cases ht₁ : t₀ < t₁
  swap
  · have hnull : volume (U ×ˢ Icc t₀ t₁) = 0 := by
      refine measure_mono_null (t := (univ : Set (Vec d)) ×ˢ ({t₀} : Set ℝ))
        (prod_mono (subset_univ U) fun t ht =>
          mem_singleton_iff.2 (le_antisymm (ht.2.trans (not_lt.1 ht₁)) ht.1)) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    rw [Measure.restrict_eq_zero.2 hnull, lintegral_zero_measure]
    exact zero_le
  -- a ball containing `U`
  obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_euclideanNorm (d := d)).continuousOn
  have hR : 0 < max C 0 + 1 := by
    have := le_max_right C 0
    linarith
  have hUR : U ⊆ ball (0 : Vec d) (max C 0 + 1) := fun x hx => by
    rw [mem_ball_zero]
    have h := hC x (subset_closure hx)
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (euclideanNorm x), le_max_left C 0]
  set R : ℝ := max C 0 + 1 with hRdef
  have hSm : MeasurableSet (U ×ˢ Icc t₀ t₁) := hU.measurableSet.prod measurableSet_Icc
  have hSC : U ×ˢ Icc t₀ t₁ ⊆ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ := prod_mono hUR subset_rfl
  obtain ⟨hDuC, hsub⟩ := hDu R hR t₀ t₁ ht₀ ht₁
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  have hDuS : MemLp Du 2 (volume.restrict (U ×ˢ Icc t₀ t₁)) :=
    hDuC.mono_measure (Measure.restrict_mono hSC le_rfl)
  have hXi := integrable_euclideanSq hDuS
  set X : ℝ := ∫ z in U ×ˢ Icc t₀ t₁, euclideanSq (Du z) with hXdef
  have hXeq : ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) = ENNReal.ofReal X :=
    (ofReal_integral_eq_lintegral_ofReal hXi
      (Eventually.of_forall fun z => zero_le_euclideanSq _)).symm
  rw [hXeq]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hbtop : b ≠ ⊤ := ne_top_of_lt hb2
  obtain ⟨σ, hσ, hσb⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hb1))
  obtain ⟨s, hs, hlim⟩ := hsub σ hσ
  have hστ : StrictMono fun k => σ (s k) := hσ.comp hs
  have hev : ∀ᶠ k in atTop, MemLp (Dw (σ (s k))) 2 (volume.restrict (U ×ˢ Icc t₀ t₁)) := by
    filter_upwards [hστ.tendsto_atTop.eventually (hsol R hR t₀ t₁ ht₀ ht₁)] with k hk
    obtain ⟨v, -, hv⟩ := hk
    exact (memLp_of_grad_eq v hv).mono_measure (Measure.restrict_mono hSC le_rfl)
  -- the test `Du 1_{U × [t₀, t₁]}`
  have hψ : MemLp ((U ×ˢ Icc t₀ t₁).indicator Du) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := hDuC.indicator hSm
  have hind : ∀ F : Vec d × ℝ → Vec d,
      ∫ z, dot (F z) ((U ×ˢ Icc t₀ t₁).indicator Du z)
        ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) =
      ∫ z in U ×ˢ Icc t₀ t₁, dot (F z) (Du z) := by
    intro F
    have e : (fun z => dot (F z) ((U ×ˢ Icc t₀ t₁).indicator Du z)) =
        (U ×ˢ Icc t₀ t₁).indicator (fun z => dot (F z) (Du z)) := by
      funext z
      by_cases hz : z ∈ U ×ˢ Icc t₀ t₁
      · simp [hz]
      · simp [hz, dot]
    rw [e, integral_indicator hSm, Measure.restrict_restrict hSm, inter_eq_left.2 hSC]
  have hT := hlim _ hψ
  simp only [hind] at hT
  have h2 : 2 * (∫ z in U ×ˢ Icc t₀ t₁, dot (Du z) (Du z)) - X = X := by
    rw [show (∫ z in U ×ˢ Icc t₀ t₁, dot (Du z) (Du z)) = X from rfl]
    ring
  have hlim2 : Tendsto (fun k => 2 * (∫ z in U ×ˢ Icc t₀ t₁, dot (Dw (σ (s k)) z) (Du z)) - X)
      atTop (𝓝 X) := by
    have := (hT.const_mul 2).sub_const X
    rwa [h2] at this
  have hle : ∀ᶠ k in atTop,
      2 * (∫ z in U ×ˢ Icc t₀ t₁, dot (Dw (σ (s k)) z) (Du z)) - X ≤ b.toReal := by
    filter_upwards [hev] with k hk
    have i1 := integrable_dot hk hDuS
    have i2 := integrable_euclideanSq hk
    have hmono : 2 * (∫ z in U ×ˢ Icc t₀ t₁, dot (Dw (σ (s k)) z) (Du z)) - X ≤
        ∫ z in U ×ˢ Icc t₀ t₁, euclideanSq (Dw (σ (s k)) z) := by
      rw [hXdef, ← integral_const_mul, ← integral_sub (i1.const_mul 2) hXi]
      exact integral_mono ((i1.const_mul 2).sub hXi) i2 fun z => two_dot_sub_le _ _
    have hE := hσb (s k)
    rw [← ofReal_integral_eq_lintegral_ofReal i2
      (Eventually.of_forall fun z => zero_le_euclideanSq _)] at hE
    have hE' := (ENNReal.ofReal_lt_iff_lt_toReal
      (integral_nonneg fun z => zero_le_euclideanSq _) hbtop).1 hE
    linarith
  have hXb : X ≤ b.toReal := le_of_tendsto hlim2 hle
  have hXb' : ENNReal.ofReal X ≤ b := by
    rw [← ENNReal.ofReal_toReal hbtop]
    exact ENNReal.ofReal_le_ofReal hXb
  exact absurd hb2 (not_lt.2 hXb')

end WeakL2Assembly

/-- **The limit of solutions in `ℝ^d × (0, ∞)`.** Library FILL for AKM.txt 30672–30676 (the limit
`δ → 0` in the proof of Lemma E.8): proof of `weakL2Compactness_statement`. The gradient `Du` is
the glued weak `L²` limit of `WeakL2Glue.exists_glued_gradient`; its slices are weak gradients
by `WeakL2Slices.ae_hasWeakGradient_slice`; the equation and the energy bound are
`WeakL2Assembly.flux_limit` and `WeakL2Assembly.lintegral_le_liminf`. -/
theorem weakL2Compactness (d : ℕ) (Λ : ℝ) : weakL2Compactness_statement d Λ := by
  intro a w Dw u hsol hE hu hunif
  have hsol' : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∀ᶠ k in atTop,
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
        v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
        ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z :=
    fun R hR t₀ t₁ h0 h1 => (hsol R hR t₀ t₁ h0 h1).mono fun k hk => by
      obtain ⟨v, hv1, hv2, -⟩ := hk
      exact ⟨v, hv1, hv2⟩
  obtain ⟨Du, hDu⟩ := WeakL2Glue.exists_glued_gradient hsol' hE hu hunif
  have hslice := WeakL2Slices.ae_hasWeakGradient_slice hu fun R hR t₀ t₁ h0 h1 =>
    ⟨(hDu R hR t₀ t₁ h0 h1).1, (hDu R hR t₀ t₁ h0 h1).2.1⟩
  refine ⟨Du, fun R hR t₀ t₁ ht₀ ht₁ => ?_, hslice, fun U hU hUb t₀ t₁ ht₀ => ?_⟩
  · obtain ⟨hDuC, -, hsub⟩ := hDu R hR t₀ t₁ ht₀ ht₁
    obtain ⟨s, hs, hlim⟩ := hsub id strictMono_id
    have huC := WeakL2Assembly.memLp_cyl_of_continuousOn hu (R := R) (t₁ := t₁) ht₀
    refine ⟨WeakL2Assembly.cylH1 u Du R t₀ t₁ huC (fun i => memLp_pi_iff.1 hDuC i)
      (WeakL2Assembly.ae_hasWeakGradientOn_Icc hslice ht₀ _)
      (WeakL2Assembly.sliceL2loc_of_continuousOn hu ht₀)
      (fun ψ hψ => WeakL2Assembly.weakCont_of_continuousOn hu ht₀ ψ hψ),
      fun z _ => ⟨rfl, rfl⟩, ?_⟩
    intro φ
    exact WeakL2Assembly.flux_limit a ht₀ (hsol R hR t₀ t₁ ht₀ ht₁) hu hunif hs hlim hDuC huC φ
  · exact WeakL2Assembly.lintegral_le_liminf hsol'
      (fun R hR t₀ t₁ h0 h1 => ⟨(hDu R hR t₀ t₁ h0 h1).1, (hDu R hR t₀ t₁ h0 h1).2.2⟩)
      U hU hUb t₀ t₁ ht₀

/-- The statement, as used by the assembly of Lemma E.8. -/
example (d : ℕ) (Λ : ℝ) : weakL2Compactness_statement d Λ := weakL2Compactness d Λ

end QSH
