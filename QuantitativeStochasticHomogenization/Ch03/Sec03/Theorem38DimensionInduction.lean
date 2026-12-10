import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension

/-!
# Theorem 3.8, (3.76) and (3.42): `dim A_k = dim Ā_k`

Armstrong–Kuusi–Mourrat, proof of (3.42), AKM 6682-6703: "(i)_k and (ii)_k give us a canonical
isomorphism between the spaces `A_k/A_{k−1}` and `Ā_k/Ā_{k−1}`. Thus, for every `k ≥ 1`,
`dim(A_k/A_{k−1}) = dim(Ā_k/Ā_{k−1})`. We now easily obtain (3.76) by induction on `k`", the case
`k = 0` being `A_0 = Ā_0`, the constants.

The dimensions are taken modulo almost-everywhere equality (`classSpan`). The isomorphism is
`u ↦ p_k`, the degree-`k` part of the polynomial `p` of `(i)_k`:
* `p_k` is determined by `u` (`homogeneousComponent_eq_zero_of_tendsto`, by (3.27) and the
  homogeneity of `p_k`), and `u ↦ p_k` is linear (`exists_degreeMap`);
* `p_k = 0` exactly when `u ∈ A_{k−1}` (`degreeRel_zero_iff`);
* every `q_k`, `q ∈ Ā_k`, is reached, by `(ii)_k`.
On the side of `Ā_k`, `p ↦ p_k` has kernel `Ā_{k−1}` (`finrank_harmonicPolySpace_succ`).
-/

open MeasureTheory Filter Set Topology Module

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Dimension modulo almost-everywhere equality -/

/-- The functions on `ℝ^d` vanishing almost everywhere. -/
def aeNullSubmodule (d : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {f | f =ᵐ[volume] 0}
  add_mem' := fun {f g} (hf : f =ᵐ[volume] 0) (hg : g =ᵐ[volume] 0) => by
    show f + g =ᵐ[volume] 0
    filter_upwards [hf, hg] with x hx hy
    simp [hx, hy]
  zero_mem' := show (0 : Vec d → ℝ) =ᵐ[volume] 0 from Filter.EventuallyEq.rfl
  smul_mem' := fun c f (hf : f =ᵐ[volume] 0) => by
    show c • f =ᵐ[volume] 0
    filter_upwards [hf] with x hx
    simp [hx]

/-- The span of a set of functions, modulo almost-everywhere equality. -/
def classSpan (S : Set (Vec d → ℝ)) : Submodule ℝ ((Vec d → ℝ) ⧸ aeNullSubmodule d) :=
  (Submodule.span ℝ S).map (aeNullSubmodule d).mkQ

theorem mkQ_eq_iff {u v : Vec d → ℝ} :
    (aeNullSubmodule d).mkQ u = (aeNullSubmodule d).mkQ v ↔ u =ᵐ[volume] v := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (u - v =ᵐ[volume] 0) ↔ _
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · simpa [sub_eq_zero] using hx
  · simp [hx]

/-! ## `A_k` as a subspace -/

theorem smul_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} (c : ℝ)
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a k) : c • u ∈ solutionGrowthSpace a k := by
  refine ⟨fun R hR => IsSolutionBall.const_mul (hu.1 R hR) c, ?_⟩
  have h := hu.2.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  change |c| * _ = _ * scalarRms volume (ball 0 r) (fun x => c * u x)
  rw [scalarRms_const_mul]; ring

/-- `A_k` as a subspace of the functions on `ℝ^d`. -/
def solutionGrowthSubmodule (a : CoefficientField d Λ) (k : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := solutionGrowthSpace a k
  add_mem' hu hv := add_mem_solutionGrowthSpace hu hv
  zero_mem' := zero_mem_solutionGrowthSpace a k
  smul_mem' c _ hu := smul_mem_solutionGrowthSpace c hu

theorem mem_classSpan_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {x : (Vec d → ℝ) ⧸ aeNullSubmodule d} :
    x ∈ classSpan (solutionGrowthSpace a k) ↔
      ∃ u ∈ solutionGrowthSpace a k, (aeNullSubmodule d).mkQ u = x := by
  have : Submodule.span ℝ (solutionGrowthSpace a k) = solutionGrowthSubmodule a k :=
    Submodule.span_eq (solutionGrowthSubmodule a k)
  rw [classSpan, this, Submodule.mem_map]
  rfl

theorem classSpan_mono {S T : Set (Vec d → ℝ)} (h : S ⊆ T) : classSpan S ≤ classSpan T :=
  Submodule.map_mono (Submodule.span_mono h)

/-! ## The degree-`k` part is determined -/

/-- **The degree-`k` part is determined by the growth**: a polynomial `Q` of degree at most `k` with
`r^{-k} ‖Q‖_{L̲²(B_r)} → 0` has `Q_k = 0`, by (3.27) and
`‖Q_k‖_{L̲²(B_r)} = r^k ‖Q_k‖_{L̲²(B_1)}`. -/
theorem homogeneousComponent_eq_zero_of_tendsto {k : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : Q.totalDegree ≤ k)
    (h : Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (ball 0 r)
      (fun x => MvPolynomial.eval x Q)) atTop (𝓝 0)) :
    MvPolynomial.homogeneousComponent k Q = 0 := by
  obtain ⟨C, -, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  set q := MvPolynomial.homogeneousComponent k Q
  have key : ∀ r : ℝ, 0 < r → scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x q) ≤
      C * ((r ^ k)⁻¹ * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q)) := by
    intro r hr
    have h1 := scalarRms_ball_homogeneousComponent k Q hr
    have h2 : scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x q) ≤
        C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) :=
      (Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)))
        (fun _ _ => scalarRms_nonneg _ _) (Finset.self_mem_range_succ k)).trans (h27 Q hQ r hr).2
    rw [h1] at h2
    have hrk : 0 < r ^ k := pow_pos hr k
    rw [← mul_assoc, mul_comm C, mul_assoc, le_inv_mul_iff₀ hrk]
    exact h2
  have h0 : scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x q) = 0 := by
    refine le_antisymm ?_ (scalarRms_nonneg _ _)
    have := ge_of_tendsto (h.const_mul C) ((eventually_gt_atTop 0).mono key)
    rwa [mul_zero] at this
  refine eq_zero_of_eval_ae_eq_zero ?_
  have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball (0 : Vec d) ((n : ℝ) + 1) →
      MvPolynomial.eval x q = 0 := by
    intro n
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have h := ae_eq_zero_of_scalarRms_eq_zero hn0 (memLp_eval_ball q _)
      (by rw [scalarRms_ball_homogeneousComponent k Q hn0, h0, mul_zero])
    rw [ae_restrict_iff' (isOpen_ball_zero _).measurableSet] at h
    exact h
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_gt (euclideanNorm x)
  refine hx n ?_
  show euclideanNorm (x - 0) < (n : ℝ) + 1
  rw [sub_zero]
  linarith

/-! ## The relation `u ↦ p_k` -/

/-- `u ∈ A_k` and `q = p_k` for a polynomial `p ∈ Ā_k` with `r^{-k} ‖u - p‖_{L̲²(B_r)} → 0`. -/
def DegreeRel (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (u : Vec d → ℝ)
    (q : MvPolynomial (Fin d) ℝ) : Prop :=
  u ∈ solutionGrowthSpace a k ∧ ∃ P ∈ harmonicPolySpace A k,
    MvPolynomial.homogeneousComponent k P = q ∧
    Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (ball 0 r)
      (fun x => u x - MvPolynomial.eval x P)) atTop (𝓝 0)

theorem totalDegree_le_of_mem_harmonicPolySpace {A : Mat d} {k : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ harmonicPolySpace A k) : P.totalDegree ≤ k :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP.1

private theorem tendsto_zero_of_le_add {f g h : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hf0 : ∀ᶠ r in atTop, 0 ≤ f r)
    (hle : ∀ᶠ r in atTop, f r ≤ g r + h r) : Tendsto f atTop (𝓝 0) := by
  have := hg.add hh
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this hf0 hle

private theorem eventually_rms_nonneg (k : ℕ) (f : Vec d → ℝ) :
    ∀ᶠ r : ℝ in atTop, 0 ≤ (r ^ k)⁻¹ * scalarRms volume (ball 0 r) f :=
  (eventually_gt_atTop 0).mono fun _ hr =>
    mul_nonneg (inv_nonneg.2 (pow_pos hr k).le) (scalarRms_nonneg _ _)

private theorem memLp_sub_eval {a : CoefficientField d Λ} {k : ℕ} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a k) (P : MvPolynomial (Fin d) ℝ) (r : ℝ) :
    MemLp (fun x => u x - MvPolynomial.eval x P) 2 (volume.restrict (ball (0 : Vec d) r)) := by
  have h1 : MemLp u 2 (volume.restrict (ball (0 : Vec d) (max r 1))) :=
    (hu.1 (max r 1) (lt_max_of_lt_right one_pos)).1
  have h2 : MemLp u 2 (volume.restrict (ball (0 : Vec d) r)) :=
    h1.mono_measure (Measure.restrict_mono (fun y (hy : euclideanNorm (y - 0) < r) =>
      (show euclideanNorm (y - 0) < max r 1 from hy.trans_le (le_max_left r 1))) le_rfl)
  exact h2.sub (memLp_eval_ball P r)

/-- **The degree-`k` part is well defined** modulo almost-everywhere equality. -/
theorem DegreeRel.unique {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {u v : Vec d → ℝ}
    {q q' : MvPolynomial (Fin d) ℝ} (hu : DegreeRel a A k u q) (hv : DegreeRel a A k v q')
    (huv : u =ᵐ[volume] v) : q = q' := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  rw [← sub_eq_zero, ← map_sub]
  refine homogeneousComponent_eq_zero_of_tendsto
    (totalDegree_le_of_mem_harmonicPolySpace (sub_mem hP hP')) ?_
  refine tendsto_zero_of_le_add hPt hP't (eventually_rms_nonneg _ _) ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
    have he : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)), MvPolynomial.eval x (P - P') =
        (v x - MvPolynomial.eval x P') - (u x - MvPolynomial.eval x P) := by
      filter_upwards [ae_restrict_of_ae huv] with x hx
      rw [hx, map_sub]; ring
    rw [scalarRms_congr_ae he, add_comm]
    exact scalarRms_sub_le (memLp_sub_eval hv P' r) (memLp_sub_eval hu P r)

theorem DegreeRel.add {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {u v : Vec d → ℝ}
    {q q' : MvPolynomial (Fin d) ℝ} (hu : DegreeRel a A k u q) (hv : DegreeRel a A k v q') :
    DegreeRel a A k (u + v) (q + q') := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  refine ⟨add_mem_solutionGrowthSpace hu hv, P + P', add_mem hP hP', map_add _ _ _, ?_⟩
  refine tendsto_zero_of_le_add hPt hP't (eventually_rms_nonneg _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
  have he : (fun x => (u + v) x - MvPolynomial.eval x (P + P')) =
      fun x => (u x - MvPolynomial.eval x P) + (v x - MvPolynomial.eval x P') := by
    funext x; simp only [Pi.add_apply, map_add]; ring
  rw [he]
  exact scalarRms_add_le (memLp_sub_eval hu P r) (memLp_sub_eval hv P' r)

theorem DegreeRel.smul {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {u : Vec d → ℝ}
    {q : MvPolynomial (Fin d) ℝ} (hu : DegreeRel a A k u q) (c : ℝ) :
    DegreeRel a A k (c • u) (c • q) := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  refine ⟨smul_mem_solutionGrowthSpace c hu, c • P, Submodule.smul_mem _ c hP, map_smul _ _ _, ?_⟩
  have h := hPt.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  have he : (fun x => (c • u) x - MvPolynomial.eval x (c • P)) =
      fun x => c * (u x - MvPolynomial.eval x P) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eval]; ring
  rw [he, scalarRms_const_mul]; ring

/-- A polynomial of degree at most `k + 1` without degree-`(k + 1)` part has degree at most `k`. -/
theorem totalDegree_le_of_homogeneousComponent_eq_zero {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ k + 1) (h : MvPolynomial.homogeneousComponent (k + 1) P = 0) :
    P.totalDegree ≤ k := by
  refine Finset.sup_le fun m hm => ?_
  have hle : (m.sum fun _ e => e) ≤ k + 1 := (MvPolynomial.le_totalDegree hm).trans hP
  by_contra hlt
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at hle hlt
  have hdeg : m.degree = k + 1 := by
    rw [Finsupp.degree_eq_sum]; omega
  have hc := congrArg (fun p : MvPolynomial (Fin d) ℝ => p.coeff m) h
  simp only [MvPolynomial.coeff_homogeneousComponent, hdeg, ite_true] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)

theorem DegreeRel.zero_of_mem {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {u : Vec d → ℝ}
    (hk : u ∈ solutionGrowthSpace a k) : DegreeRel a A (k + 1) u 0 :=
  ⟨solutionGrowthSpace_mono (Nat.le_succ k) hk, 0, Submodule.zero_mem _, map_zero _,
    by simpa using hk.2⟩

/-- **The kernel of `u ↦ p_{k+1}` is `A_k`.** -/
theorem degreeRel_zero_iff {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {u : Vec d → ℝ}
    {q : MvPolynomial (Fin d) ℝ} (hu : DegreeRel a A (k + 1) u q) :
    q = 0 ↔ u ∈ solutionGrowthSpace a k := by
  constructor
  · rintro rfl
    obtain ⟨hu, P, hP, hPk, hPt⟩ := hu
    have hPd := totalDegree_le_of_homogeneousComponent_eq_zero
      (totalDegree_le_of_mem_harmonicPolySpace hP) hPk
    obtain ⟨Cg, hCg, hg⟩ := scalarRms_poly_growth (d := d) k
    refine ⟨hu.1, ?_⟩
    have hP0 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval x P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => Cg * scalarRms volume (ball 0 1)
          (fun x => MvPolynomial.eval x P) * r⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul
          (Cg * scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x P))
      refine tendsto_zero_of_le_add h1 tendsto_const_nhds
        (eventually_rms_nonneg _ _) ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have h := hg P hPd 1 r one_pos hr
      rw [div_one] at h
      have hr0 : 0 < r := one_pos.trans_le hr
      rw [add_zero, pow_succ, mul_inv, mul_comm (r ^ k)⁻¹, mul_assoc]
      calc r⁻¹ * ((r ^ k)⁻¹ * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x P))
          ≤ r⁻¹ * ((r ^ k)⁻¹ * (Cg * r ^ k *
              scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x P))) := by
            gcongr
        _ = _ := by field_simp
    refine tendsto_zero_of_le_add hPt hP0 (eventually_rms_nonneg _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
    have he : u = fun x => (u x - MvPolynomial.eval x P) + MvPolynomial.eval x P := by
      funext x; ring
    conv_lhs => rw [he]
    exact scalarRms_add_le (memLp_sub_eval hu P r) (memLp_eval_ball P r)
  · intro hk
    exact hu.unique (DegreeRel.zero_of_mem hk) Filter.EventuallyEq.rfl

/-! ## The isomorphism `A_{k+1}/A_k ≅ Ā_{k+1}/Ā_k` -/

/-- **`u ↦ p_k` is a linear map** on `A_k` modulo almost-everywhere equality. -/
theorem exists_degreeMap {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    (hI : ∀ u ∈ solutionGrowthSpace a k, ∃ q, DegreeRel a A k u q) :
    ∃ T : classSpan (solutionGrowthSpace a k) →ₗ[ℝ] MvPolynomial (Fin d) ℝ,
      ∀ x : classSpan (solutionGrowthSpace a k), ∃ u,
        (aeNullSubmodule d).mkQ u = (x : (Vec d → ℝ) ⧸ aeNullSubmodule d) ∧
          DegreeRel a A k u (T x) := by
  have hex : ∀ x : classSpan (solutionGrowthSpace a k), ∃ q, ∃ u,
      (aeNullSubmodule d).mkQ u = (x : (Vec d → ℝ) ⧸ aeNullSubmodule d) ∧
        DegreeRel a A k u q := by
    intro x
    obtain ⟨u, hu, hux⟩ := mem_classSpan_solutionGrowthSpace.mp x.2
    obtain ⟨q, hq⟩ := hI u hu
    exact ⟨q, u, hux, hq⟩
  choose T hT using hex
  refine ⟨{ toFun := T, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, hT⟩
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨v, hv, hvy⟩ := hT y
    obtain ⟨w, hw, hwxy⟩ := hT (x + y)
    refine hwxy.unique (hux.add hvy) (mkQ_eq_iff.mp ?_)
    rw [hw, map_add, hu, hv]; rfl
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨w, hw, hwx⟩ := hT (c • x)
    refine hwx.unique (hux.smul c) (mkQ_eq_iff.mp ?_)
    rw [hw, map_smul, hu]; rfl

theorem finiteDimensional_harmonicPolySpace (A : Mat d) (k : ℕ) :
    FiniteDimensional ℝ (harmonicPolySpace A k) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem harmonicPolySpace_mono (A : Mat d) {k k' : ℕ} (h : k ≤ k') :
    harmonicPolySpace A k ≤ harmonicPolySpace A k' := fun _ hP =>
  ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_le_of_mem_harmonicPolySpace hP).trans h), hP.2⟩

/-- **(i)_{k+1} and (ii)_{k+1} give `dim A_{k+1} = dim A_k + dim (Ā_{k+1}/Ā_k)`**, the last space
realized as the degree-`(k+1)` parts of `Ā_{k+1}`. -/
theorem finrank_classSpan_solutionGrowthSpace_succ {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    (hI : ∀ u ∈ solutionGrowthSpace a (k + 1), ∃ q, DegreeRel a A (k + 1) u q)
    (hII : ∀ P ∈ harmonicPolySpace A (k + 1), ∃ u,
      DegreeRel a A (k + 1) u (MvPolynomial.homogeneousComponent (k + 1) P))
    [FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k))] :
    FiniteDimensional ℝ (classSpan (solutionGrowthSpace a (k + 1))) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a (k + 1))) =
        finrank ℝ (classSpan (solutionGrowthSpace a k)) +
          finrank ℝ ((harmonicPolySpace A (k + 1)).map
            (MvPolynomial.homogeneousComponent (k + 1))) := by
  set V := classSpan (solutionGrowthSpace a (k + 1))
  set V' := classSpan (solutionGrowthSpace a k)
  set H := (harmonicPolySpace A (k + 1)).map (MvPolynomial.homogeneousComponent (k + 1))
  obtain ⟨T, hT⟩ := exists_degreeMap hI
  have hle : V' ≤ V := classSpan_mono fun u hu => solutionGrowthSpace_mono (Nat.le_succ k) hu
  have hker : LinearMap.ker T = V'.comap V.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    obtain ⟨u, hu, hux⟩ := hT x
    constructor
    · intro h0
      rw [← hu]
      exact mem_classSpan_solutionGrowthSpace.mpr ⟨u, (degreeRel_zero_iff hux).mp h0, rfl⟩
    · intro h
      obtain ⟨v, hv, hvx⟩ := mem_classSpan_solutionGrowthSpace.mp h
      exact hux.unique (DegreeRel.zero_of_mem hv) (mkQ_eq_iff.mp (hu.trans hvx.symm))
  have hrange : LinearMap.range T = H := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, -, -, P, hP, hPq, -⟩ := hT x
      exact ⟨P, hP, hPq⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨u, hu⟩ := hII P hP
      obtain ⟨w, hw, hwx⟩ := hT ⟨_, mem_classSpan_solutionGrowthSpace.mpr ⟨u, hu.1, rfl⟩⟩
      exact ⟨_, hwx.unique hu (mkQ_eq_iff.mp hw)⟩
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

/-- On the side of `Ā_k`: `p ↦ p_{k+1}` on `Ā_{k+1}` has kernel `Ā_k`. -/
theorem finrank_harmonicPolySpace_succ (A : Mat d) (k : ℕ) :
    finrank ℝ (harmonicPolySpace A (k + 1)) = finrank ℝ (harmonicPolySpace A k) +
      finrank ℝ ((harmonicPolySpace A (k + 1)).map
        (MvPolynomial.homogeneousComponent (k + 1))) := by
  set f := (MvPolynomial.homogeneousComponent (k + 1)).domRestrict (harmonicPolySpace A (k + 1))
  have : FiniteDimensional ℝ (harmonicPolySpace A (k + 1)) :=
    finiteDimensional_harmonicPolySpace A (k + 1)
  have hker : LinearMap.ker f =
      (harmonicPolySpace A k).comap (harmonicPolySpace A (k + 1)).subtype := by
    ext ⟨P, hP⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, f]
    constructor
    · intro h0
      exact ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (totalDegree_le_of_homogeneousComponent_eq_zero
          (totalDegree_le_of_mem_harmonicPolySpace hP) h0), hP.2⟩
    · intro h
      exact MvPolynomial.homogeneousComponent_eq_zero _ _
        (Nat.lt_succ_of_le (totalDegree_le_of_mem_harmonicPolySpace h))
  have hrange : LinearMap.range f =
      (harmonicPolySpace A (k + 1)).map (MvPolynomial.homogeneousComponent (k + 1)) :=
    LinearMap.range_domRestrict _ _
  rw [← LinearMap.finrank_range_add_finrank_ker f, (LinearEquiv.ofEq _ _ hrange).finrank_eq,
    (LinearEquiv.ofEq _ _ hker).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe (harmonicPolySpace_mono A (Nat.le_succ k))).finrank_eq,
    add_comm]

/-- `Ā_k` modulo almost-everywhere equality is `harmonicPolySpace A k`: two polynomials equal almost
everywhere are equal. -/
theorem classSpan_harmonicPolys_equiv (A : Mat d) (k : ℕ) :
    Nonempty (classSpan (harmonicPolys A k) ≃ₗ[ℝ] harmonicPolySpace A k) := by
  have hinj : Function.Injective ((aeNullSubmodule d).mkQ ∘ₗ polyEvalₗ d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    refine eq_zero_of_eval_ae_eq_zero ?_
    have h : (aeNullSubmodule d).mkQ (polyEvalₗ d P) = (aeNullSubmodule d).mkQ 0 := by
      simpa using hP
    filter_upwards [mkQ_eq_iff.mp h] with x hx
    simpa [polyEvalₗ] using hx
  have he : classSpan (harmonicPolys A k) =
      (harmonicPolySpace A k).map ((aeNullSubmodule d).mkQ ∘ₗ polyEvalₗ d) := by
    rw [classSpan, harmonicPolys_eq_image, Submodule.span_eq, Submodule.map_comp]
  exact ⟨(LinearEquiv.ofEq _ _ he).trans
    (Submodule.equivMapOfInjective _ hinj (harmonicPolySpace A k)).symm⟩

/-- **(3.76) for one coefficient field**, by induction on `k`, from `A_0 = Ā_0` and `(i)_k`,
`(ii)_k` for every `k ≥ 1`. -/
theorem finrank_classSpan_solutionGrowthSpace {a : CoefficientField d Λ} {A : Mat d}
    (h0 : classSpan (solutionGrowthSpace a 0) = classSpan (harmonicPolys A 0))
    (hI : ∀ k, ∀ u ∈ solutionGrowthSpace a (k + 1), ∃ q, DegreeRel a A (k + 1) u q)
    (hII : ∀ k, ∀ P ∈ harmonicPolySpace A (k + 1), ∃ u,
      DegreeRel a A (k + 1) u (MvPolynomial.homogeneousComponent (k + 1) P)) (k : ℕ) :
    FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) = finrank ℝ (harmonicPolySpace A k) := by
  induction k with
  | zero =>
    obtain ⟨e⟩ := classSpan_harmonicPolys_equiv A 0
    have : FiniteDimensional ℝ (harmonicPolySpace A 0) := finiteDimensional_harmonicPolySpace A 0
    rw [h0]
    exact ⟨LinearEquiv.finiteDimensional e.symm, e.finrank_eq⟩
  | succ k ih =>
    obtain ⟨hfin, hrank⟩ := ih
    obtain ⟨hfin', hrank'⟩ := finrank_classSpan_solutionGrowthSpace_succ (hI k) (hII k)
    exact ⟨hfin', by rw [hrank', hrank, finrank_harmonicPolySpace_succ]⟩

/-! ## Almost surely, for every `k` -/

private theorem tendsto_of_rpow_bound {k : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ k)
    {f : ℝ → ℝ} {X C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hf : ∀ R, X ≤ R → f R ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R)
      (fun x => MvPolynomial.eval x P)) (hf0 : ∀ R, 0 ≤ f R) :
    Tendsto (fun R : ℝ => (R ^ k)⁻¹ * f R) atTop (𝓝 0) := by
  obtain ⟨Cg, hCg, hg⟩ := scalarRms_poly_growth (d := d) k
  set M := C * (Cg * scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x P))
  have hlim : Tendsto (fun R : ℝ => M * R ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (inv_nonneg.2 (pow_pos hR k).le) (hf0 R)
  · filter_upwards [eventually_ge_atTop (max X 1)] with R hR
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have hgr := hg P hP 1 R one_pos hR1
    rw [div_one] at hgr
    have hrk : 0 < R ^ k := pow_pos hR0 k
    calc (R ^ k)⁻¹ * f R ≤ (R ^ k)⁻¹ * (C * R ^ (-δ) *
          (Cg * R ^ k * scalarRms volume (ball 0 1) (fun x => MvPolynomial.eval x P))) := by
          gcongr
          exact (hf R ((le_max_left _ _).trans hR)).trans (by gcongr)
      _ = M * R ^ (-δ) := by field_simp; simp only [M]; ring

/-- `(i)_k` of `theorem_3_8` gives the relation `u ↦ p_k` on `A_k`, almost surely. -/
theorem ae_exists_degreeRel (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) (k : ℕ) :
    ∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a k, ∃ q, DegreeRel a (homogenizedMatrix P) k u q := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨⟨δ, hδ, -, C, _, hC, -, hI⟩, -⟩ := theorem_3_8 hd hΛ one_pos hs k
  obtain ⟨X, -, -, hX⟩ := hI P hP
  filter_upwards [hX] with a ha u hu
  obtain ⟨p, ⟨⟨Q, hQ, hpQ⟩, hpH⟩, hb⟩ := ha u hu
  have hp : p = fun x => MvPolynomial.eval x Q := funext hpQ
  subst hp
  refine ⟨_, hu, Q, (mem_harmonicPolys_iff _ hQ).mp ⟨⟨Q, hQ, fun _ => rfl⟩, hpH⟩, rfl,
    tendsto_of_rpow_bound hQ hC hδ (fun R hR => hb R hR) fun R => scalarRms_nonneg _ _⟩

/-- `(ii)_k` of `theorem_3_8` reaches every degree-`k` part, almost surely. -/
theorem ae_degreeRel_surjective (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) (k : ℕ) :
    ∀ᵐ a ∂P, ∀ Q ∈ harmonicPolySpace (homogenizedMatrix P) k, ∃ u,
      DegreeRel a (homogenizedMatrix P) k u (MvPolynomial.homogeneousComponent k Q) := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨-, ⟨δ, hδ, -, C, _, hC, -, hII⟩, -⟩ := theorem_3_8 hd hΛ one_pos hs k
  obtain ⟨X, -, -, hX⟩ := hII P hP
  filter_upwards [hX] with a ha Q hQ
  have hQk := totalDegree_le_of_mem_harmonicPolySpace hQ
  obtain ⟨u, hu, hb⟩ := ha _ ((mem_harmonicPolys_iff _ hQk).mpr hQ)
  exact ⟨u, hu, Q, hQ, rfl,
    tendsto_of_rpow_bound hQk hC hδ (fun R hR => hb R hR) fun R => scalarRms_nonneg _ _⟩

/-- `A_0 = Ā_0` modulo almost-everywhere equality, from `theorem_3_8_zero`. -/
theorem ae_classSpan_zero (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, classSpan (solutionGrowthSpace a 0) =
      classSpan (harmonicPolys (homogenizedMatrix P) 0) := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ one_pos hs
  obtain ⟨X, -, -, hX⟩ := h0 P hP
  filter_upwards [hX] with a ha
  obtain ⟨hA, hAbar, -⟩ := ha
  refine le_antisymm (fun x hx => ?_) (classSpan_mono hAbar)
  obtain ⟨u, hu, rfl⟩ := mem_classSpan_solutionGrowthSpace.mp hx
  obtain ⟨p, hp, hup⟩ := hA u hu
  rw [mkQ_eq_iff.mpr hup]
  exact Submodule.mem_map_of_mem (Submodule.subset_span hp)

/-- **(3.76)**: almost surely, for every `k`, `A_k` is finite-dimensional modulo almost-everywhere
equality and `dim A_k = dim Ā_k`. -/
theorem equation_3_76 (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) := by
  filter_upwards [ae_classSpan_zero hd hΛ P hP,
    ae_all_iff.2 fun k => ae_exists_degreeRel hd hΛ P hP (k + 1),
    ae_all_iff.2 fun k => ae_degreeRel_surjective hd hΛ P hP (k + 1)] with a h0 hI hII k
  obtain ⟨hfin, hrank⟩ := finrank_classSpan_solutionGrowthSpace h0 hI hII k
  obtain ⟨e⟩ := classSpan_harmonicPolys_equiv (homogenizedMatrix P) k
  exact ⟨hfin, hrank.trans e.finrank_eq.symm⟩

theorem posDef_homogenizedMatrix {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) : (homogenizedMatrix P).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact homogenizedMatrix_transpose hP hΛ
  · rw [star_trivial]
    have h := euclideanSq_le_dot_homogenizedMatrix hP hΛ x
    have hpos : 0 < euclideanSq x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      unfold euclideanSq dot
      exact lt_of_lt_of_le (mul_self_pos.mpr (by simpa using hi)) (Finset.single_le_sum
        (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
    exact hpos.trans_le h

/-- **(3.42)** of Theorem 3.8, AKM 5960-5964: "In particular, P-almost surely, we have, for
every `k ∈ ℕ`, `dim(A_k) = dim(Ā_k) = (d+k−1 choose k) + (d+k−2 choose k−1)`."

The dimensions are those of the spans modulo almost-everywhere equality (`classSpan`), and the
statement includes that these are finite. The case `k = 0` (value `1`) is stronger than printed:
the book's `ℕ` starts at `1` (AKM 927); it holds by AKM 6684-6692 (`A_0 = Ā_0`, the constants). -/
theorem equation_3_42 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
      finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1) := by
  filter_upwards [equation_3_76 hd hΛ P hP] with a h k
  obtain ⟨e⟩ := classSpan_harmonicPolys_equiv (homogenizedMatrix P) k
  refine ⟨(h k).1, (h k).2, ?_⟩
  rw [e.finrank_eq, ← finrank_span_harmonicPolys_eq]
  exact finrank_span_harmonicPolys (posDef_homogenizedMatrix hP (by linarith)) (by omega) k

end QSH
