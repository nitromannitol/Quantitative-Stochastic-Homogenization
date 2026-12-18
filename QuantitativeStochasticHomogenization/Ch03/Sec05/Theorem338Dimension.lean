import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338UniformScale
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338StepFour

/-!
# Theorem 3.38, (3.150): the quotient step `A_{k+1}(H_e)/A_k(H_e) ≅ Ā_{k+1}/Ā_k`

Armstrong–Kuusi–Mourrat, (3.150) of Theorem 3.38 (p. 117), whose proof "follows closely
that of Theorem 3.8" (p. 117): the proof of (3.42) (p. 94), "(i)_k and (ii)_k give
us a canonical isomorphism between the spaces `A_k/A_{k−1}` and `Ā_k/Ā_{k−1}`", on the half balls
`E_r = B_r ∩ H_e`, step by step as the model `Ch03/Sec03/Theorem38DimensionInduction.lean`.

The dimensions are those of the classes of `1_{H_e} u` modulo almost-everywhere equality, as in
the frozen `Theorem338Statement`. The isomorphism is `u ↦ p_k`, the degree-`k` part of the
polynomial `p` of `(i)_k`:
* `DegreeRelHalf a A e k u q`: `u ∈ A_k(H_e)`, `q = P_k` for some `P ∈ Ā_k` with
  `r^{−k} ‖u − P‖_{L̲²(E_r)} → 0`;
* uniqueness (`DegreeRelHalf.unique`): `P_k` is determined by the class of `u` on `H_e`, by the
  half-ball (3.27), the homogeneity of `P_k` and unique continuation
  (`mvPolynomial_eq_zero_of_ae_restrict`);
* existence (`exists_degreeRelHalf_of_sih`): from the per-field `(i)_k` (`SIh`) and (3.143)
  (`exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace`);
* surjectivity (`exists_degreeRelHalf_of_siih`): from the per-field `(ii)_k` (`SIIh`);
* the kernel of `u ↦ p_{k+1}` is `A_k(H_e)` (`degreeRelHalf_zero_iff`): `p_{k+1} = 0` gives
  `‖u‖_{L̲²(E_R)} ⩽ M R^k`; that `u` then lies in `A_k(H_e)` needs, besides the growth, the trace
  of `u` on `∂H_e` to have degree at most `k`. This is a filled gap (the trace of the Step 4
  polynomial, `eval_homogeneousComponent_trace_eq` at `q = 0`), stated here as the hypothesis
  `hT` of the quotient step and proved from `HalfSpaceApprox` in
  `mem_halfSpaceGrowthSpace_of_growth`.
* `finrank_classSpan_halfSpaceGrowthSpace_succ`: `dim A_{k+1}(H_e) = dim A_k(H_e) +
  dim (Ā_{k+1}/Ā_k)`, the last space realized as the degree-`(k+1)` parts of `Ā_{k+1}`; with
  `finrank_harmonicPolySpace_succ`, `dim(A_{k+1}(H_e)/A_k(H_e)) = dim(Ā_{k+1}/Ā_k)`
  (`finrank_classSpan_halfSpaceGrowthSpace_succ_add`).
-/

open MeasureTheory Filter Set Topology Module MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace350

variable {n : ℕ} {Λ : ℝ}

/-! ## `A_k(H_e)` as a subspace, modulo almost-everywhere equality on `H_e` -/

/-- `A_k(H_e)` as a subspace of the functions on `ℝ^d`. -/
def halfSpaceGrowthSubmodule (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1)) (k : ℕ) :
    Submodule ℝ (Vec (n + 1) → ℝ) where
  carrier := halfSpaceGrowthSpace a e k
  add_mem' hu hv := add_mem_halfSpaceGrowthSpace hu hv
  zero_mem' := zero_mem_halfSpaceGrowthSpace a e k
  smul_mem' c _ hu := const_mul_mem_halfSpaceGrowthSpace hu c

/-- The multiplication by `1_S`, as a linear map. -/
private def halfIndicatorₗ (S : Set (Vec (n + 1))) :
    (Vec (n + 1) → ℝ) →ₗ[ℝ] (Vec (n + 1) → ℝ) where
  toFun f := S.indicator f
  map_add' f g := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]

theorem mem_classSpan_halfSpaceGrowthSpace {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {k : ℕ} {x : (Vec (n + 1) → ℝ) ⧸ aeNullSubmodule (n + 1)} :
    x ∈ classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k) ↔
      ∃ u ∈ halfSpaceGrowthSpace a e k,
        (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator u) = x := by
  have h1 : (halfSpace e).indicator '' halfSpaceGrowthSpace a e k =
      (halfIndicatorₗ (halfSpace e)) '' (halfSpaceGrowthSubmodule a e k : Set _) := rfl
  rw [classSpan, h1, Submodule.span_image, Submodule.span_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
    exact ⟨u, hu, hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨_, ⟨u, hu, rfl⟩, hx⟩

/-- Equal classes of `1_{H_e} u` and `1_{H_e} v` mean `u = v` almost everywhere on `H_e`. -/
theorem ae_restrict_of_mkQ_indicator {e : Vec (n + 1)} {u v : Vec (n + 1) → ℝ}
    (h : (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator u) =
      (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator v)) :
    u =ᵐ[volume.restrict (halfSpace e)] v := by
  refine (ae_restrict_iff' (halfSpace_measurableSet e)).2 ?_
  filter_upwards [mkQ_eq_iff.1 h] with x hx hxH
  simpa [indicator_of_mem hxH] using hx

/-! ## The degree-`k` part is determined, on half balls -/

/-- Unique continuation: a polynomial with `‖Q‖_{L̲²(E_1)} = 0` is zero. -/
private theorem eq_zero_of_scalarRms_halfBall_eq_zero {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (h0 : scalarRms volume (ball 0 1 ∩ halfSpace e) (fun x => eval x Q) = 0) : Q = 0 := by
  have hEm : MeasurableSet (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) :=
    (isOpen_ball 0 1).measurableSet.inter (halfSpace_measurableSet e)
  have hv : 0 < volume.real (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) :=
    measureReal_halfBall_dir_pos he one_pos
  unfold scalarRms at h0
  rw [Real.sqrt_eq_zero', setAverage_eq, smul_eq_mul] at h0
  have hI0 : 0 ≤ ∫ x in ball (0 : Vec (n + 1)) 1 ∩ halfSpace e, eval x Q ^ 2 :=
    setIntegral_nonneg hEm fun x _ => sq_nonneg _
  have hI : ∫ x in ball (0 : Vec (n + 1)) 1 ∩ halfSpace e, eval x Q ^ 2 = 0 := by
    refine le_antisymm ?_ hI0
    have h1 : (volume.real (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e))⁻¹ *
        ∫ x in ball (0 : Vec (n + 1)) 1 ∩ halfSpace e, eval x Q ^ 2 ≤
        (volume.real (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e))⁻¹ * 0 := by
      rw [mul_zero]; exact h0
    exact le_of_mul_le_mul_left h1 (inv_pos.2 hv)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (eval x Q))
    (memLp_eval_halfBall Q e 1).1.integrable_sq).1 hI
  refine mvPolynomial_eq_zero_of_ae_restrict ((isOpen_ball 0 1).inter (halfSpace_isOpen e))
    ⟨_, smul_mem_ball_halfSpace he one_pos⟩ ?_
  filter_upwards [h2] with x hx
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx

/-- **The degree-`k` part is determined by the growth on half balls**: a polynomial `Q` of degree
at most `k` with `r^{−k} ‖Q‖_{L̲²(E_r)} → 0` has `Q_k = 0`, by the half-ball (3.27)
(`scalarRms_homogeneousComponents_halfBall`), `‖Q_k‖_{L̲²(E_r)} = r^k ‖Q_k‖_{L̲²(E_1)}` and
`eq_zero_of_scalarRms_halfBall_eq_zero`. -/
theorem homogeneousComponent_eq_zero_of_tendsto_halfBall {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {k : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (hQ : Q.totalDegree ≤ k)
    (h : Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => eval x Q)) atTop (𝓝 0)) :
    homogeneousComponent k Q = 0 := by
  obtain ⟨C, -, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) k
  have key : ∀ r : ℝ, 0 < r → scalarRms volume (ball 0 1 ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent k Q)) ≤
      C * ((r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q)) := by
    intro r hr
    have h1 := scalarRms_halfBall_homogeneousComponent he k Q hr 1
    rw [mul_one] at h1
    have h2 : scalarRms volume (ball 0 r ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent k Q)) ≤
        C * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q) :=
      (Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 r ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent m Q)))
        (fun _ _ => scalarRms_nonneg _ _) (Finset.self_mem_range_succ k)).trans
        (h27 e he Q hQ r hr).2
    rw [h1] at h2
    have hrk : 0 < r ^ k := pow_pos hr k
    rw [← mul_assoc, mul_comm C, mul_assoc, le_inv_mul_iff₀ hrk]
    exact h2
  have h0 : scalarRms volume (ball 0 1 ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent k Q)) = 0 := by
    refine le_antisymm ?_ (scalarRms_nonneg _ _)
    have := ge_of_tendsto (h.const_mul C) ((eventually_gt_atTop 0).mono key)
    rwa [mul_zero] at this
  exact eq_zero_of_scalarRms_halfBall_eq_zero he h0

/-! ## The relation `u ↦ p_k` on `A_k(H_e)` -/

/-- `u ∈ A_k(H_e)` and `q = P_k` for a polynomial `P ∈ Ā_k` with
`r^{−k} ‖u − P‖_{L̲²(E_r)} → 0`. -/
def DegreeRelHalf (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1)) (e : Vec (n + 1)) (k : ℕ)
    (u : Vec (n + 1) → ℝ) (q : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  u ∈ halfSpaceGrowthSpace a e k ∧ ∃ P ∈ harmonicPolySpace A k,
    homogeneousComponent k P = q ∧
    Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => u x - eval x P)) atTop (𝓝 0)

private theorem tendsto_zero_of_le_add {f g h : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hf0 : ∀ᶠ r in atTop, 0 ≤ f r)
    (hle : ∀ᶠ r in atTop, f r ≤ g r + h r) : Tendsto f atTop (𝓝 0) := by
  have := hg.add hh
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this hf0 hle

private theorem eventually_rms_nonneg (k : ℕ) (e : Vec (n + 1)) (f : Vec (n + 1) → ℝ) :
    ∀ᶠ r : ℝ in atTop, 0 ≤ (r ^ k)⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) f :=
  (eventually_gt_atTop 0).mono fun _ hr =>
    mul_nonneg (inv_nonneg.2 (pow_pos hr k).le) (scalarRms_nonneg _ _)

private theorem memLp_sub_eval {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ}
    {u : Vec (n + 1) → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k)
    (P : MvPolynomial (Fin (n + 1)) ℝ) {r : ℝ} (hr : 0 < r) :
    MemLp (fun x => u x - eval x P) 2
      (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) := by
  obtain ⟨G, hG, -⟩ := hu.1.choose_spec.2 r hr
  exact hG.1.sub (memLp_eval_halfBall P e r).1

/-- **The degree-`k` part is well defined** modulo almost-everywhere equality on `H_e`. -/
theorem DegreeRelHalf.unique {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ} {u v : Vec (n + 1) → ℝ}
    {q q' : MvPolynomial (Fin (n + 1)) ℝ} (hu : DegreeRelHalf a A e k u q)
    (hv : DegreeRelHalf a A e k v q') (huv : u =ᵐ[volume.restrict (halfSpace e)] v) :
    q = q' := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  rw [← sub_eq_zero, ← map_sub]
  refine homogeneousComponent_eq_zero_of_tendsto_halfBall he
    (totalDegree_le_of_mem_harmonicPolySpace (sub_mem hP hP')) ?_
  refine tendsto_zero_of_le_add hPt hP't (eventually_rms_nonneg _ _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
  have he' : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)),
      eval x (P - P') = (v x - eval x P') - (u x - eval x P) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right huv] with x hx
    rw [hx, map_sub]; ring
  rw [scalarRms_congr_ae he']
  exact (scalarRms_sub_le (memLp_sub_eval hv P' hr) (memLp_sub_eval hu P hr)).trans_eq
    (add_comm _ _)

theorem DegreeRelHalf.add {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)} {e : Vec (n + 1)}
    {k : ℕ} {u v : Vec (n + 1) → ℝ} {q q' : MvPolynomial (Fin (n + 1)) ℝ}
    (hu : DegreeRelHalf a A e k u q) (hv : DegreeRelHalf a A e k v q') :
    DegreeRelHalf a A e k (u + v) (q + q') := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  refine ⟨add_mem_halfSpaceGrowthSpace hu hv, P + P', add_mem hP hP', map_add _ _ _, ?_⟩
  refine tendsto_zero_of_le_add hPt hP't (eventually_rms_nonneg _ _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
  have he : (fun x => (u + v) x - eval x (P + P')) =
      fun x => (u x - eval x P) + (v x - eval x P') := by
    funext x; simp only [Pi.add_apply, map_add]; ring
  rw [he]
  exact scalarRms_add_le (memLp_sub_eval hu P hr) (memLp_sub_eval hv P' hr)

theorem DegreeRelHalf.smul {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)} {e : Vec (n + 1)}
    {k : ℕ} {u : Vec (n + 1) → ℝ} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hu : DegreeRelHalf a A e k u q) (c : ℝ) : DegreeRelHalf a A e k (c • u) (c • q) := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  refine ⟨const_mul_mem_halfSpaceGrowthSpace hu c, c • P, Submodule.smul_mem _ c hP,
    map_smul _ _ _, ?_⟩
  have h := hPt.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  have he : (fun x => (c • u) x - eval x (c • P)) = fun x => c * (u x - eval x P) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, smul_eval]; ring
  rw [he, scalarRms_const_mul]; ring

theorem DegreeRelHalf.zero_of_mem {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} {k : ℕ} {u : Vec (n + 1) → ℝ} (hk : u ∈ halfSpaceGrowthSpace a e k) :
    DegreeRelHalf a A e (k + 1) u 0 :=
  ⟨halfSpaceGrowthSpace_succ hk, 0, Submodule.zero_mem _, map_zero _, by simpa using hk.2⟩

/-- `R^{−k} f(R) → 0` when `f(R) ⩽ C R^{−δ} ‖P‖_{L̲²(E_R)}` above `X`, `deg P ⩽ k`, by the
half-ball growth of polynomials (`scalarRms_poly_growth_halfBall`). -/
private theorem tendsto_of_rpow_bound_halfBall {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {f : ℝ → ℝ} {X C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hf : ∀ R, X ≤ R → f R ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e)
      (fun x => eval x P)) (hf0 : ∀ R, 0 ≤ f R) :
    Tendsto (fun R : ℝ => (R ^ k)⁻¹ * f R) atTop (𝓝 0) := by
  obtain ⟨Cg, hCg, hg⟩ := scalarRms_poly_growth_halfBall (n := n) k
  set M := C * (Cg * scalarRms volume (ball 0 1 ∩ halfSpace e) (fun x => eval x P))
  have hlim : Tendsto (fun R : ℝ => M * R ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (inv_nonneg.2 (pow_pos hR k).le) (hf0 R)
  · filter_upwards [eventually_ge_atTop (max X 1)] with R hR
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have hgr := hg e he P hP R 1 one_pos hR1
    rw [mul_one] at hgr
    have hrk : 0 < R ^ k := pow_pos hR0 k
    calc (R ^ k)⁻¹ * f R ≤ (R ^ k)⁻¹ * (C * R ^ (-δ) *
          (Cg * R ^ k * scalarRms volume (ball 0 1 ∩ halfSpace e) (fun x => eval x P))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hrk.le)
          exact (hf R ((le_max_left _ _).trans hR)).trans
            (mul_le_mul_of_nonneg_left hgr (mul_nonneg hC (Real.rpow_nonneg hR0.le _)))
      _ = M * R ^ (-δ) * ((R ^ k)⁻¹ * R ^ k) := by simp only [M]; ring
      _ = M * R ^ (-δ) := by rw [inv_mul_cancel₀ hrk.ne', mul_one]

/-- **Existence** from the per-field `(i)_k` (`SIh`) and (3.143): the polynomial `p ∈ Ā_k(H_e)` of
`(i)_k` agrees on `H_e` with some `P ∈ Ā_k`, which satisfies the bound of `(i)_k` and gives
`DegreeRelHalf u P_k`. -/
theorem exists_degreeRelHalf_of_sih (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {a : CoefficientField (n + 1) Λ} {k : ℕ} {r₀ C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hI : SIh a A e k r₀ C δ) {u : Vec (n + 1) → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k) :
    ∃ P ∈ harmonicPolySpace A k, DegreeRelHalf a A e k u (homogeneousComponent k P) ∧
      ∀ R : ℝ, r₀ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - eval x P) ≤
        C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x P) := by
  obtain ⟨p, hp, hb⟩ := hI u hu
  obtain ⟨q, hq, hpq, -⟩ :=
    exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hp
  obtain ⟨Q, hQ, hqQ⟩ := hq.1
  have hqe : q = fun x => eval x Q := funext hqQ
  subst hqe
  have hQs : Q ∈ harmonicPolySpace A k := (mem_harmonicPolys_iff _ hQ).mp hq
  have hb' : ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - eval x Q) ≤
        C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x Q) := by
    intro R hR
    have h1 : (fun x => u x - p x) =ᵐ[volume.restrict (halfSpace e)]
        fun x => u x - eval x Q := by
      filter_upwards [hpq] with x hx
      rw [hx]
    rw [← scalarRms_halfBall_congr h1 R, ← scalarRms_halfBall_congr hpq R]
    exact hb R hR
  exact ⟨Q, hQs, ⟨hu, Q, hQs, rfl, tendsto_of_rpow_bound_halfBall he hQ hC hδ hb'
    fun R => scalarRms_nonneg _ _⟩, hb'⟩

/-- **Surjectivity** from the per-field `(ii)_k` (`SIIh`): every degree-`k` part `P_k`,
`P ∈ Ā_k`, is reached. -/
theorem exists_degreeRelHalf_of_siih {A : Mat (n + 1)} {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ} {k : ℕ} {r₀ C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hII : SIIh a A e k r₀ C δ) {P : MvPolynomial (Fin (n + 1)) ℝ}
    (hP : P ∈ harmonicPolySpace A k) :
    ∃ u, DegreeRelHalf a A e k u (homogeneousComponent k P) := by
  have hPk := totalDegree_le_of_mem_harmonicPolySpace hP
  obtain ⟨u, hu, -, hb⟩ := hII _ (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he
    ((mem_harmonicPolys_iff _ hPk).mpr hP))
  exact ⟨u, hu, P, hP, rfl, tendsto_of_rpow_bound_halfBall he hPk hC hδ (fun R hR => hb R hR)
    fun R => scalarRms_nonneg _ _⟩

/-! ## The kernel of `u ↦ p_{k+1}` -/

/-- **The trace step of the kernel** (filled gap, trace of the Step 4 polynomial, at `q = 0`):
`u ∈ A_{k+1}(H_e)` with `‖u‖_{L̲²(E_R)} ⩽ M R^k` for `R ⩾ r₁` lies in `A_k(H_e)`. The degree-
`(k+1)` part of its trace `Q` vanishes on `∂H_e` (`eval_homogeneousComponent_trace_eq` with
`q = 0`, `θ = 1/2`, `δ = 1`), so `u` has the trace `Q − Q_{k+1}` of degree at most `k`, and the
growth gives `r^{−(k+1)} ‖u‖_{L̲²(E_r)} → 0`. -/
theorem mem_halfSpaceGrowthSpace_of_growth (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField (n + 1) Λ)}
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {α s Ca Xa : ℝ}
    (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s)) {a : CoefficientField (n + 1) Λ}
    (ha : HalfSpaceApprox P e α s Ca Xa a) {k : ℕ} {u : Vec (n + 1) → ℝ}
    (hu : u ∈ halfSpaceGrowthSpace a e (k + 1)) {M r₁ : ℝ} (hr₁ : 0 < r₁)
    (hM : ∀ R : ℝ, r₁ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) :
    u ∈ halfSpaceGrowthSpace a e k := by
  obtain ⟨⟨Q, hQ, hQR⟩, -⟩ := hu
  have h0h : (fun x => eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)) ∈
      harmonicPolys (homogenizedMatrix P) (k + 1) :=
    (mem_harmonicPolys_iff _ (by rw [totalDegree_zero]; exact Nat.zero_le _)).mpr
      (Submodule.zero_mem _)
  have hgrowth : ∀ j : ℕ, scalarRms volume (ball 0 (r₁ / (1 / 2 : ℝ) ^ j) ∩ halfSpace e)
      (fun x => u x - eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)) ≤
      max M 0 * (r₁ / (1 / 2 : ℝ) ^ j) ^ ((((k + 1 : ℕ) : ℝ)) - 1) := by
    intro j
    have hj : r₁ ≤ r₁ / (1 / 2 : ℝ) ^ j :=
      le_div_self hr₁.le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hexp : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    simp only [map_zero, sub_zero]
    exact (hM _ hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have htr : ∀ x : Vec (n + 1), dot x e = 0 →
      eval x (homogeneousComponent (k + 1) Q) = 0 := by
    intro x hx
    have h := eval_homogeneousComponent_trace_eq hd hΛ hA he hβ ha (k := k + 1) (by omega) hQ hQR
      (Submodule.zero_mem _) h0h (by norm_num) (by norm_num) hr₁ (le_max_right _ _) one_pos
      hgrowth hx
    simpa using h
  have hQ' : (Q - homogeneousComponent (k + 1) Q).totalDegree ≤ k := by
    refine totalDegree_le_of_homogeneousComponent_eq_zero
      ((totalDegree_sub _ _).trans (max_le hQ
        (homogeneousComponent_isHomogeneous (k + 1) Q).totalDegree_le)) ?_
    rw [map_sub, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous (k + 1) Q),
      sub_self]
  refine mem_halfSpaceGrowthSpace_iff.2 ⟨⟨_, hQ', fun R hR =>
    isSolutionHalfBall_of_eqOn_hyperplane he (fun x hx => ?_) (hQR R hR)⟩, ?_⟩
  · rw [map_sub, htr x hx, sub_zero]
  · have hlim : Tendsto (fun r : ℝ => M * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (inv_nonneg.2 (pow_pos hr _).le) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_ge_atTop r₁, eventually_gt_atTop 0] with r hr hr0
      have hrk : 0 < r ^ k := pow_pos hr0 k
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) u
          ≤ (r ^ (k + 1))⁻¹ * (M * r ^ k) :=
            mul_le_mul_of_nonneg_left (hM r hr) (inv_nonneg.2 (pow_pos hr0 _).le)
        _ = M * r⁻¹ * ((r ^ k)⁻¹ * r ^ k) := by rw [pow_succ, mul_inv]; ring
        _ = M * r⁻¹ := by rw [inv_mul_cancel₀ hrk.ne', mul_one]

/-- **The kernel of `u ↦ p_{k+1}` is `A_k(H_e)`**, from the per-field `(i)_{k+1}` and the trace
step `hT` (`mem_halfSpaceGrowthSpace_of_growth`): if `p_{k+1} = 0`, the polynomial `P` of
`(i)_{k+1}` has degree at most `k` (uniqueness), so
`‖u‖_{L̲²(E_R)} ⩽ (C + 1) ‖P‖_{L̲²(E_R)} ⩽ M R^k` for `R ⩾ max(r₀, 1)`. -/
theorem degreeRelHalf_zero_iff (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {a : CoefficientField (n + 1) Λ} {k : ℕ} {r₀ C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hI : SIh a A e (k + 1) r₀ C δ)
    (hT : ∀ u ∈ halfSpaceGrowthSpace a e (k + 1), ∀ M r₁ : ℝ, 0 < r₁ →
      (∀ R : ℝ, r₁ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) →
      u ∈ halfSpaceGrowthSpace a e k)
    {u : Vec (n + 1) → ℝ} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hu : DegreeRelHalf a A e (k + 1) u q) :
    q = 0 ↔ u ∈ halfSpaceGrowthSpace a e k := by
  constructor
  · rintro rfl
    obtain ⟨P, hP, hPu, hb⟩ := exists_degreeRelHalf_of_sih hd hΛ hA he hC hδ hI hu.1
    have hP0 : homogeneousComponent (k + 1) P = 0 := hPu.unique he hu EventuallyEq.rfl
    have hPd := totalDegree_le_of_homogeneousComponent_eq_zero
      (totalDegree_le_of_mem_harmonicPolySpace hP) hP0
    obtain ⟨Cg, -, hg⟩ := scalarRms_poly_growth_halfBall (n := n) k
    refine hT u hu.1 ((C + 1) * (Cg * scalarRms volume (ball 0 1 ∩ halfSpace e)
      (fun x => eval x P))) (max r₀ 1) (lt_max_of_lt_right one_pos) fun R hR => ?_
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have hgr := hg e he P hPd R 1 one_pos hR1
    rw [mul_one] at hgr
    have hδR : R ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have hS := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) (fun x => eval x P)
    have hu' : u = fun x => (u x - eval x P) + eval x P := by funext x; ring
    have htri : scalarRms volume (ball 0 R ∩ halfSpace e) u ≤
        scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - eval x P) +
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x P) := by
      conv_lhs => rw [hu']
      exact scalarRms_add_le (memLp_sub_eval hu.1 P hR0) (memLp_eval_halfBall P e R).1
    have hCδ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hδR) hS
    calc scalarRms volume (ball 0 R ∩ halfSpace e) u
        ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x P) +
            scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x P) :=
          htri.trans (by have := hb R ((le_max_left _ _).trans hR); linarith)
      _ ≤ (C + 1) * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => eval x P) := by
          linarith
      _ ≤ (C + 1) * (Cg * R ^ k *
            scalarRms volume (ball 0 1 ∩ halfSpace e) (fun x => eval x P)) :=
          mul_le_mul_of_nonneg_left hgr (by linarith)
      _ = _ := by ring
  · intro hk
    exact hu.unique he (DegreeRelHalf.zero_of_mem hk) EventuallyEq.rfl

/-! ## The isomorphism `A_{k+1}(H_e)/A_k(H_e) ≅ Ā_{k+1}/Ā_k` -/

/-- **`u ↦ p_k` is a linear map** on the classes of `1_{H_e} u`, `u ∈ A_k(H_e)`. -/
theorem exists_degreeMapHalf {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    (hI : ∀ u ∈ halfSpaceGrowthSpace a e k, ∃ q, DegreeRelHalf a A e k u q) :
    ∃ T : classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k) →ₗ[ℝ]
        MvPolynomial (Fin (n + 1)) ℝ,
      ∀ x : classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k), ∃ u,
        (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator u) =
          (x : (Vec (n + 1) → ℝ) ⧸ aeNullSubmodule (n + 1)) ∧
        DegreeRelHalf a A e k u (T x) := by
  have hex : ∀ x : classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k), ∃ q, ∃ u,
      (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator u) =
        (x : (Vec (n + 1) → ℝ) ⧸ aeNullSubmodule (n + 1)) ∧
      DegreeRelHalf a A e k u q := by
    intro x
    obtain ⟨u, hu, hux⟩ := mem_classSpan_halfSpaceGrowthSpace.mp x.2
    obtain ⟨q, hq⟩ := hI u hu
    exact ⟨q, u, hux, hq⟩
  choose T hT using hex
  refine ⟨{ toFun := T, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, hT⟩
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨v, hv, hvy⟩ := hT y
    obtain ⟨w, hw, hwxy⟩ := hT (x + y)
    refine hwxy.unique he (hux.add hvy) (ae_restrict_of_mkQ_indicator ?_)
    have hind : (halfSpace e).indicator (u + v) =
        (halfSpace e).indicator u + (halfSpace e).indicator v :=
      (halfIndicatorₗ (halfSpace e)).map_add u v
    rw [hw, hind, map_add, hu, hv]; rfl
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨w, hw, hwx⟩ := hT (c • x)
    refine hwx.unique he (hux.smul c) (ae_restrict_of_mkQ_indicator ?_)
    have hind : (halfSpace e).indicator (c • u) = c • (halfSpace e).indicator u :=
      (halfIndicatorₗ (halfSpace e)).map_smul c u
    rw [hw, hind, map_smul, hu]; rfl

/-- **The quotient step** (proof of (3.42), p. 94, on `H_e`): the per-field `(i)_{k+1}`
and `(ii)_{k+1}`, with the trace step `hT` of the kernel, give
`dim A_{k+1}(H_e) = dim A_k(H_e) + dim (Ā_{k+1}/Ā_k)`, the last space realized as the
degree-`(k+1)` parts of `Ā_{k+1}`. -/
theorem finrank_classSpan_halfSpaceGrowthSpace_succ (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ} {k : ℕ}
    {r₁ r₂ C₁ C₂ δ₁ δ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hI : SIh a A e (k + 1) r₁ C₁ δ₁) (hII : SIIh a A e (k + 1) r₂ C₂ δ₂)
    (hT : ∀ u ∈ halfSpaceGrowthSpace a e (k + 1), ∀ M r : ℝ, 0 < r →
      (∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) →
      u ∈ halfSpaceGrowthSpace a e k)
    [FiniteDimensional ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k))] :
    FiniteDimensional ℝ
        (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e (k + 1))) ∧
      finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e (k + 1))) =
        finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) +
          finrank ℝ ((harmonicPolySpace A (k + 1)).map (homogeneousComponent (k + 1))) := by
  set V := classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e (k + 1))
  set V' := classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)
  set H := (harmonicPolySpace A (k + 1)).map (homogeneousComponent (k + 1))
  obtain ⟨T, hT'⟩ := exists_degreeMapHalf (A := A) he fun u hu =>
    let ⟨P, _, hP, _⟩ := exists_degreeRelHalf_of_sih hd hΛ hA he hC₁ hδ₁ hI hu
    ⟨_, hP⟩
  have hle : V' ≤ V := classSpan_mono (image_mono fun u hu => halfSpaceGrowthSpace_succ hu)
  have hker : LinearMap.ker T = V'.comap V.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    obtain ⟨u, hu, hux⟩ := hT' x
    constructor
    · intro h0
      rw [← hu]
      exact mem_classSpan_halfSpaceGrowthSpace.mpr
        ⟨u, (degreeRelHalf_zero_iff hd hΛ hA he hC₁ hδ₁ hI hT hux).mp h0, rfl⟩
    · intro h
      obtain ⟨v, hv, hvx⟩ := mem_classSpan_halfSpaceGrowthSpace.mp h
      exact hux.unique he (DegreeRelHalf.zero_of_mem hv)
        (ae_restrict_of_mkQ_indicator (hu.trans hvx.symm))
  have hrange : LinearMap.range T = H := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, -, -, P, hP, hPq, -⟩ := hT' x
      exact ⟨P, hP, hPq⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨u, hu⟩ := exists_degreeRelHalf_of_siih he hC₂ hδ₂ hII hP
      obtain ⟨w, hw, hwx⟩ :=
        hT' ⟨_, mem_classSpan_halfSpaceGrowthSpace.mpr ⟨u, hu.1, rfl⟩⟩
      exact ⟨_, hwx.unique he hu (ae_restrict_of_mkQ_indicator hw)⟩
  have hkerV : LinearMap.ker T ≃ₗ[ℝ] V' :=
    (LinearEquiv.ofEq _ _ hker).trans (Submodule.comapSubtypeEquivOfLe hle)
  have : FiniteDimensional ℝ (harmonicPolySpace A (k + 1)) :=
    finiteDimensional_harmonicPolySpace A (k + 1)
  have hH : FiniteDimensional ℝ (LinearMap.range T) := hrange ▸ inferInstance
  have hK : FiniteDimensional ℝ (LinearMap.ker T) := LinearEquiv.finiteDimensional hkerV.symm
  have hfin : FiniteDimensional ℝ V := by
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [← LinearMap.rank_range_add_rank_ker T]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ _) (Module.rank_lt_aleph0 ℝ _)
  refine ⟨hfin, ?_⟩
  rw [← LinearMap.finrank_range_add_finrank_ker T, hkerV.finrank_eq,
    (LinearEquiv.ofEq _ _ hrange).finrank_eq, add_comm]

/-- **`dim(A_{k+1}(H_e)/A_k(H_e)) = dim(Ā_{k+1}/Ā_k)`** (p. 94 on `H_e`), in additive
form: `finrank_classSpan_halfSpaceGrowthSpace_succ` and `finrank_harmonicPolySpace_succ`. -/
theorem finrank_classSpan_halfSpaceGrowthSpace_succ_add (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ} {k : ℕ}
    {r₁ r₂ C₁ C₂ δ₁ δ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hI : SIh a A e (k + 1) r₁ C₁ δ₁) (hII : SIIh a A e (k + 1) r₂ C₂ δ₂)
    (hT : ∀ u ∈ halfSpaceGrowthSpace a e (k + 1), ∀ M r : ℝ, 0 < r →
      (∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) →
      u ∈ halfSpaceGrowthSpace a e k)
    [FiniteDimensional ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k))] :
    FiniteDimensional ℝ
        (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e (k + 1))) ∧
      finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e (k + 1))) +
          finrank ℝ (harmonicPolySpace A k) =
        finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) +
          finrank ℝ (harmonicPolySpace A (k + 1)) := by
  obtain ⟨hfin, h⟩ := finrank_classSpan_halfSpaceGrowthSpace_succ hd hΛ hA he hC₁ hC₂ hδ₁ hδ₂
    hI hII hT
  refine ⟨hfin, ?_⟩
  rw [h, finrank_harmonicPolySpace_succ]
  ring

end HalfSpace358

end QSH
