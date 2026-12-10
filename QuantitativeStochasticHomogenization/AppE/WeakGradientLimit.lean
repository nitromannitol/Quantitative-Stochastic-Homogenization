import QuantitativeStochasticHomogenization.AppE.WeakL2CompactnessInterface

/-!
# Weak gradients pass to the limit under a local `L²` bound

Library FILL (no book statement), behind the step "a.e. `t` → every `t > 0`" of the assembly of
Lemma E.8 (AKM.txt 30671–30676): `weakGradient_limit` proves `weakGradient_limit_statement`
(AppE/LemmaE8Interfaces.lean).

Route: on each ball `B_R` the gradients `G n` are bounded in `L²(B_R; ℝ^d)`, so a subsequence
converges weakly (`exists_subseq_weakly_tendsto_L2`) to some `H_R` with `∫_{B_R} |H_R|² ≤ M R`;
the identity `∫ f n ∂ᵢφ = -∫ (G n)ᵢ φ` passes to the limit (`L¹` convergence on the left, weak
convergence on the right), so `H_R` is a weak gradient of `g` in `B_R`. Weak gradients are unique
a.e. (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), so the `H_{m+1}` glue to one `Dg`
on `ℝ^d` which agrees a.e. on `B_R` with `H_R` for every `R > 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace QSH

namespace WeakGradientLimit

open WeakL2Interface

variable {d : ℕ}

/-! ### Euclidean balls and squared norms -/

/-- `x ∈ B_r` means `|x| < r`. -/
theorem mem_ball_zero {x : Vec d} {r : ℝ} : x ∈ ball (0 : Vec d) r ↔ euclideanNorm x < r := by
  show euclideanNorm (x - 0) < r ↔ _
  rw [sub_zero]

/-- The balls `B_r` increase with `r`. -/
theorem ball_mono {r s : ℝ} (h : r ≤ s) : ball (0 : Vec d) r ⊆ ball (0 : Vec d) s :=
  fun _ hx => lt_of_lt_of_le hx h

/-- The ball `B_R` has finite Lebesgue measure. -/
theorem isFiniteMeasure_ball (R : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  exact (measure_mono (WeakL2Interface.ball_subset_closedBall R)).trans_lt
    (isCompact_closedBall _ _).measure_lt_top

/-- The Euclidean norm is continuous. -/
theorem continuous_euclideanNorm : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- `|x|² ≥ 0`. -/
theorem zero_le_euclideanSq (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

/-- `xᵢ² ≤ |x|²`. -/
theorem sq_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-! ### Integrability -/

/-- The product of an integrable function and a bounded measurable function is integrable. -/
theorem integrable_mul_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => f x * g x) μ := by
  refine Integrable.mono' (hf.norm.mul_const C) (hf.aestronglyMeasurable.mul hg)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- A locally integrable function is integrable on every ball. -/
theorem integrableOn_ball {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) (R : ℝ) :
    IntegrableOn f (ball (0 : Vec d) R) volume :=
  (hf.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
    (WeakL2Interface.ball_subset_closedBall R)

/-- A field with `∫_{B_R} |F|² ≤ B` (as a lower integral) and measurable components is in
`L²(B_R; ℝ^d)`. -/
theorem memLp_of_lintegral_le {R : ℝ} {F : Vec d → Vec d}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) (volume.restrict (ball (0 : Vec d) R)))
    {B : ℝ} (hB : ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (F x)) ≤
      ENNReal.ofReal B) :
    MemLp F 2 (volume.restrict (ball (0 : Vec d) R)) := by
  refine MemLp.of_eval fun i => ?_
  refine (memLp_two_iff_integrable_sq (hF i)).2 ⟨(hF i).pow 2, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hB.trans_lt ENNReal.ofReal_lt_top)
  rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sq_le_euclideanSq _ i)

/-- `|F|²` is integrable for `F ∈ L²`. -/
theorem integrable_euclideanSq {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → Vec d}
    (hF : MemLp F 2 μ) : Integrable (fun x => euclideanSq (F x)) μ := by
  unfold euclideanSq dot
  refine integrable_finsetSum _ fun i _ => ?_
  simpa only [sq] using (memLp_pi_iff.1 hF i).integrable_sq

/-- A lower integral bound by `B` gives a Bochner integral bound by `max B 0`. -/
theorem integral_le_of_lintegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hm : AEStronglyMeasurable h μ) {B : ℝ}
    (hB : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal B) : ∫ x, h x ∂μ ≤ max B 0 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm, ← ENNReal.toReal_ofReal']
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB

/-! ### Test functions -/

/-- The coordinate derivative of a smooth function is continuous. -/
theorem continuous_coordinateDerivative {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i : Fin d) : Continuous (coordinateDerivative i φ) := by
  unfold coordinateDerivative
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The coordinate derivative of `φ` vanishes outside `tsupport φ`. -/
theorem coordinateDerivative_eq_zero {φ : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport φ)
    (i : Fin d) : coordinateDerivative i φ x = 0 := by
  have h : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  simp [coordinateDerivative, h]

/-! ### The limit on one ball -/

/-- **A weak limit of the gradients on `B_R` is a weak gradient of the limit in `B_R`.** Filled
gap for AKM.txt 30671–30676: under the hypotheses of `weakGradient_limit_statement` on one ball
`B_R`, a subsequence of `G n` converges weakly in `L²(B_R; ℝ^d)` to some `H` with
`∫_{B_R} |H|² ≤ max B 0`, and `∫ g ∂ᵢφ = -∫ Hᵢ φ` for every test `φ` in `B_R`. -/
theorem exists_limit_on_ball (f : ℕ → Vec d → ℝ) (G : ℕ → Vec d → Vec d) (g : Vec d → ℝ)
    {R B : ℝ} (hW : ∀ n, HasWeakGradient univ (f n) (G n))
    (hB : ∀ n, ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (G n x)) ≤
      ENNReal.ofReal B)
    (hg : LocallyIntegrable g volume)
    (hL : Tendsto (fun n => ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal |f n x - g x|) atTop
      (𝓝 0)) :
    ∃ H : Vec d → Vec d, MemLp H 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      ∫ x in ball (0 : Vec d) R, euclideanSq (H x) ≤ max B 0 ∧
      ∀ (i : Fin d) (φ : Vec d → ℝ), IsSpatialTest (ball (0 : Vec d) R) φ →
        ∫ x, g x * coordinateDerivative i φ x = -∫ x, H x i * φ x := by
  have hfin := isFiniteMeasure_ball (d := d) R
  set μ : Measure (Vec d) := volume.restrict (ball (0 : Vec d) R) with hμ
  have hGm : ∀ n i, AEStronglyMeasurable (fun x => G n x i) μ := fun n i =>
    ((locallyIntegrableOn_univ.1 (hW n i).2.1).aestronglyMeasurable).restrict
  have hGL : ∀ n, MemLp (G n) 2 μ := fun n => memLp_of_lintegral_le (hGm n) (hB n)
  have hGb : ∀ n, ∫ x, ‖(WithLp.toLp 2 (G n x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ ≤
      max B 0 := by
    intro n
    simp only [← euclideanSq_eq_norm_sq]
    exact integral_le_of_lintegral_le (fun x => zero_le_euclideanSq _)
      (integrable_euclideanSq (hGL n)).aestronglyMeasurable (hB n)
  obtain ⟨s, h, hs, hmem, hint, hlim, -⟩ := exists_subseq_weakly_tendsto_L2
    (fun n x => (WithLp.toLp 2 (G n x) : EuclideanSpace ℝ (Fin d)))
    (fun n => memLp_toLp (hGL n)) (M := max B 0) hGb
  refine ⟨fun x => (h x).ofLp, memLp_ofLp hmem, ?_, fun i φ hφ => ?_⟩
  · have e : ∀ x, euclideanSq (h x).ofLp = ‖h x‖ ^ 2 := fun x => by
      rw [euclideanSq_eq_norm_sq, WithLp.toLp_ofLp]
    simp only [e]
    exact hint
  show ∫ x, g x * coordinateDerivative i φ x = -∫ x, (h x).ofLp i * φ x
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  have hcd := continuous_coordinateDerivative hφs i
  have hcd0 : ∀ x ∉ tsupport φ, coordinateDerivative i φ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero hx i
  have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Cd, -, hCd⟩ := exists_abs_le_of_isCompact hcd hφc.isCompact hcd0
  obtain ⟨Cφ, -, hCφ⟩ := exists_abs_le_of_isCompact hφs.continuous hφc.isCompact hφ0
  -- integrals over `ℝ^d` of functions vanishing off `tsupport φ` are integrals over `B_R`
  have hout : ∀ F : Vec d → ℝ, (∀ x ∉ tsupport φ, F x = 0) → ∫ x, F x = ∫ x, F x ∂μ := by
    intro F hF
    rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => hF x fun h => hx (hφU h)]
  have hfi : ∀ n, Integrable (f n) μ := fun n =>
    integrableOn_ball (locallyIntegrableOn_univ.1 (hW n i).1) R
  have hgi : Integrable g μ := integrableOn_ball hg R
  -- the left side: `L¹` convergence on `B_R`
  have hA : Tendsto (fun k => ∫ x, f (s k) x * coordinateDerivative i φ x ∂μ) atTop
      (𝓝 (∫ x, g x * coordinateDerivative i φ x ∂μ)) := by
    refine tendsto_integral_of_L1 (fun x => g x * coordinateDerivative i φ x)
      (integrable_mul_bdd hgi hcd.aestronglyMeasurable hCd).aestronglyMeasurable
      (F := fun k x => f (s k) x * coordinateDerivative i φ x)
      (Eventually.of_forall fun k =>
        integrable_mul_bdd (hfi (s k)) hcd.aestronglyMeasurable hCd) ?_
    have hL' := ENNReal.Tendsto.const_mul (hL.comp hs.tendsto_atTop)
      (a := ENNReal.ofReal Cd) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hL'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL'
      (fun _ => zero_le) fun k => ?_
    simp only [Function.comp_apply]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← sub_mul, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      mul_comm (ENNReal.ofReal |f (s k) x - g x|)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hCd x)) zero_le
  -- the right side: weak convergence tested with `φ eᵢ`
  have hφL : MemLp φ 2 μ := MemLp.of_bound hφs.continuous.aestronglyMeasurable Cφ
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCφ x)
  have hsing : MemLp (fun x => (Pi.single i (φ x) : Vec d)) 2 μ := by
    refine MemLp.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hφL
    · simp [hj]
  have hB' := hlim _ (memLp_toLp hsing)
  simp only [inner_toLp_eq_dot, dot_single] at hB'
  -- the two sides agree along the sequence
  have hAB : ∀ k, ∫ x, f (s k) x * coordinateDerivative i φ x ∂μ =
      -∫ x, G (s k) x i * φ x ∂μ := by
    intro k
    have hw := (hW (s k) i).2.2 φ ⟨hφs, hφc, subset_univ _⟩
    simp only [Measure.restrict_univ] at hw
    have e1 : ∫ x, f (s k) x * coordinateDerivative i φ x =
        ∫ x, f (s k) x * coordinateDerivative i φ x ∂μ :=
      hout _ fun x hx => by rw [hcd0 x hx, mul_zero]
    have e2 : ∫ x, G (s k) x i * φ x = ∫ x, G (s k) x i * φ x ∂μ :=
      hout _ fun x hx => by rw [hφ0 x hx, mul_zero]
    rw [← e1, ← e2]
    exact hw
  have e3 : ∫ x, g x * coordinateDerivative i φ x =
      ∫ x, g x * coordinateDerivative i φ x ∂μ :=
    hout _ fun x hx => by rw [hcd0 x hx, mul_zero]
  have e4 : ∫ x, (h x).ofLp i * φ x = ∫ x, (h x).ofLp i * φ x ∂μ :=
    hout _ fun x hx => by rw [hφ0 x hx, mul_zero]
  rw [e3, e4]
  exact tendsto_nhds_unique (hA.congr hAB) hB'.neg

/-! ### Uniqueness of the weak gradient in a ball -/

/-- **Uniqueness of the weak gradient.** Filled gap for AKM.txt 30671–30676: two fields `H`,
`H'`, integrable on `B_r`, with `∫ Hᵢ φ = ∫ H'ᵢ φ` for every test `φ` in `B_r`, agree a.e. in
`B_r`. -/
theorem ae_eq_of_integral_mul_eq {r : ℝ} {H H' : Vec d → Vec d}
    (hH : ∀ i, IntegrableOn (fun x => H x i) (ball (0 : Vec d) r))
    (hH' : ∀ i, IntegrableOn (fun x => H' x i) (ball (0 : Vec d) r))
    (h : ∀ (i : Fin d) (φ : Vec d → ℝ), IsSpatialTest (ball (0 : Vec d) r) φ →
      ∫ x, H x i * φ x = ∫ x, H' x i * φ x) :
    ∀ᵐ x, x ∈ ball (0 : Vec d) r → H x = H' x := by
  have hcomp : ∀ i : Fin d, ∀ᵐ x, x ∈ ball (0 : Vec d) r → H x i - H' x i = 0 := by
    intro i
    refine (isOpen_ball 0 r).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hH i).sub (hH' i)).locallyIntegrableOn) fun φ hφ hφc hφU => ?_
    obtain ⟨C, -, hC⟩ := exists_abs_le_of_isCompact hφ.continuous hφc.isCompact
      fun z hz => image_eq_zero_of_notMem_tsupport hz
    have hφ0 : ∀ x ∉ ball (0 : Vec d) r, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφU h)
    have hzero : ∀ x ∉ ball (0 : Vec d) r, φ x • (H x i - H' x i) = 0 := by
      intro x hx
      simp [hφ0 x hx]
    have hz1 : ∀ x ∉ ball (0 : Vec d) r, H x i * φ x = 0 := fun x hx => by
      rw [hφ0 x hx, mul_zero]
    have hz2 : ∀ x ∉ ball (0 : Vec d) r, H' x i * φ x = 0 := fun x hx => by
      rw [hφ0 x hx, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have i1 := integrable_mul_bdd (hH i) hφ.continuous.aestronglyMeasurable hC
    have i2 := integrable_mul_bdd (hH' i) hφ.continuous.aestronglyMeasurable hC
    have e : ∫ x in ball (0 : Vec d) r, φ x • (H x i - H' x i) =
        (∫ x in ball (0 : Vec d) r, H x i * φ x) - ∫ x in ball (0 : Vec d) r, H' x i * φ x := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2, h i φ ⟨hφ, hφc, hφU⟩, sub_self]
  filter_upwards [ae_all_iff.2 hcomp] with x hx hxU
  funext i
  exact sub_eq_zero.1 (hx i hxU)

end WeakGradientLimit

open WeakGradientLimit WeakL2Interface

/-- **Weak gradients pass to the limit under a local `L²` bound.** Library FILL for AKM.txt
30671–30676 (the assembly of Lemma E.8): proof of `weakGradient_limit_statement`. On each ball
`B_R`, a weak `L²` limit `H_R` of a subsequence of the gradients is a weak gradient of `g` in
`B_R` with `∫_{B_R} |H_R|² ≤ M R` (`exists_limit_on_ball`); the limits on the balls `B_{m+1}`
agree a.e. on their overlaps (`ae_eq_of_integral_mul_eq`), and `Dg(x) = H_{m+1}(x)` with
`m = ⌈|x|⌉` is the weak gradient of `g` on `ℝ^d`. -/
theorem weakGradient_limit (d : ℕ) : weakGradient_limit_statement d := by
  intro f G g M hW hB hg hL
  have hex : ∀ R : ℝ, 0 < R → ∃ H : Vec d → Vec d,
      MemLp H 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      ∫ x in ball (0 : Vec d) R, euclideanSq (H x) ≤ max (M R) 0 ∧
      ∀ (i : Fin d) (φ : Vec d → ℝ), IsSpatialTest (ball (0 : Vec d) R) φ →
        ∫ x, g x * coordinateDerivative i φ x = -∫ x, H x i * φ x := fun R hR =>
    exists_limit_on_ball f G g hW (hB R hR) hg (hL R hR)
  choose H hHmem hHint hHid using hex
  have hpos : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  obtain ⟨Dg, hDg⟩ : ∃ Dg : Vec d → Vec d,
      ∀ x, Dg x = H ((⌈euclideanNorm x⌉₊ : ℝ) + 1) (hpos _) x := ⟨_, fun _ => rfl⟩
  have hcomp : ∀ (R : ℝ) (hR : 0 < R) (i : Fin d) (r : ℝ), r ≤ R →
      IntegrableOn (fun x => H R hR x i) (ball (0 : Vec d) r) := by
    intro R hR i r hr
    have := isFiniteMeasure_ball (d := d) r
    exact ((memLp_pi_iff.1 (hHmem R hR) i).mono_measure
      (Measure.restrict_mono (ball_mono hr) le_rfl)).integrable one_le_two
  have hglue : ∀ (R : ℝ) (hR : 0 < R) (R' : ℝ) (hR' : 0 < R'),
      ∀ᵐ x, x ∈ ball (0 : Vec d) (min R R') → H R hR x = H R' hR' x := by
    intro R hR R' hR'
    refine ae_eq_of_integral_mul_eq (fun i => hcomp R hR i _ (min_le_left _ _))
      (fun i => hcomp R' hR' i _ (min_le_right _ _)) fun i φ hφ => ?_
    have h1 := hHid R hR i φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans (ball_mono (min_le_left _ _))⟩
    have h2 := hHid R' hR' i φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans (ball_mono (min_le_right _ _))⟩
    linarith
  have hDgR : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ x, x ∈ ball (0 : Vec d) R → Dg x = H R hR x := by
    intro R hR
    have hall : ∀ᵐ x, ∀ m : ℕ, x ∈ ball (0 : Vec d) (min ((m : ℝ) + 1) R) →
        H ((m : ℝ) + 1) (hpos m) x = H R hR x :=
      ae_all_iff.2 fun m => hglue _ (hpos m) R hR
    filter_upwards [hall] with x hx hxR
    rw [hDg]
    refine hx ⌈euclideanNorm x⌉₊ ?_
    rw [mem_ball_zero] at hxR ⊢
    exact lt_min ((Nat.le_ceil _).trans_lt (lt_add_one _)) hxR
  refine ⟨Dg, fun i => ⟨hg.locallyIntegrableOn _, ?_, fun φ hφ => ?_⟩, fun R hR => ?_⟩
  · -- the components of `Dg` are locally integrable
    refine locallyIntegrableOn_univ.2 fun x => ?_
    have hr : 0 < euclideanNorm x + 1 := by
      unfold euclideanNorm
      positivity
    refine ⟨ball (0 : Vec d) (euclideanNorm x + 1),
      (isOpen_ball 0 _).mem_nhds (mem_ball_zero.2 (lt_add_one _)), ?_⟩
    refine (hcomp _ hr i _ le_rfl).congr_fun_ae ?_
    filter_upwards [(ae_restrict_iff' (isOpen_ball 0 _).measurableSet).2 (hDgR _ hr)]
      with y hy
    rw [hy]
  · -- the identity of the weak derivative, on a ball containing `tsupport φ`
    obtain ⟨hφs, hφc, -⟩ := hφ
    obtain ⟨C, hC⟩ := hφc.isCompact.exists_bound_of_continuousOn
      (continuous_euclideanNorm (d := d)).continuousOn
    have hR : 0 < max C 0 + 1 := by
      have := le_max_right C 0
      linarith
    have hsub : tsupport φ ⊆ ball (0 : Vec d) (max C 0 + 1) := fun x hx => by
      rw [mem_ball_zero]
      have := hC x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (euclideanNorm x), le_max_left C 0]
    have hid := hHid _ hR i φ ⟨hφs, hφc, hsub⟩
    simp only [Measure.restrict_univ]
    rw [hid]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hDgR _ hR] with x hx
    by_cases hxb : x ∈ ball (0 : Vec d) (max C 0 + 1)
    · rw [hx hxb]
    · rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h => hxb (hsub h),
        mul_zero, mul_zero]
  · -- the bound, from the bound of `H_R`
    have hint := integrable_euclideanSq (hHmem R hR)
    calc ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Dg x))
        = ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (H R hR x)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' (isOpen_ball 0 R).measurableSet).2 (hDgR R hR)]
            with x hx
          rw [hx]
      _ = ENNReal.ofReal (∫ x in ball (0 : Vec d) R, euclideanSq (H R hR x)) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => zero_le_euclideanSq _)).symm
      _ ≤ ENNReal.ofReal (max (M R) 0) := ENNReal.ofReal_le_ofReal (hHint R hR)
      _ = ENNReal.ofReal (M R) := by
          rcases le_total 0 (M R) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- The approved statement holds (check). -/
example (d : ℕ) : weakGradient_limit_statement d := weakGradient_limit d

end QSH
