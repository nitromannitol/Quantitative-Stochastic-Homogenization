import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIteration

/-!
# Steps 1–3 of the proof of (3.47), every `k`

Armstrong–Kuusi–Mourrat, proof of (3.47), Steps 1–3, for every `k ≥ 1`. Along `r_j = r₀ θ^{-j}`,
for a solution `u` in `ℝ^d` with `r^{-(k+1)} ‖u‖_{L̲²(B_r)} → 0`, the minimizers `p_j` of
`E_{k+1}(r_j)` (`exists_eq_harmonicFlatness`) satisfy (3.56)–(3.64) (`steps_12_347`, from
`step_356`, `step_2_increment`, `steps_354_358`, `step_361`, `step_363_364`) and (3.65)–(3.69)
(`increment_362`, `iteration_361_369`), and their parts of degree `k` converge in the
finite-dimensional space of homogeneous `Ā`-harmonic polynomials of degree `k`
(`homogeneousHarmonic`), (3.70)–(3.71), to `q` with `‖u - q‖_{L̲²(B_{r_j})} ≤ M r_j^{k-δ}`
(`exists_homogeneous_growth`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Evaluation of polynomials, as a linear map. -/
def evalLinearMap : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Vec d → ℝ) where
  toFun P := fun x => MvPolynomial.eval x P
  map_add' P Q := by funext x; simp
  map_smul' c P := by funext x; simp

/-- The homogeneous `A`-harmonic polynomials of degree `k`, as a space of functions. -/
def homogeneousHarmonic (A : Mat d) (k : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {f | f ∈ harmonicPolys A k ∧ ∃ P ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ k,
    ∀ x, f x = MvPolynomial.eval x P}
  zero_mem' := ⟨zero_mem_harmonicPolys A k, 0, Submodule.zero_mem _, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, P, hP, hfP⟩ ⟨hg, Q, hQ, hgQ⟩
    exact ⟨add_mem_harmonicPolys hf hg, P + Q, Submodule.add_mem _ hP hQ,
      fun x => by simp [hfP, hgQ]⟩
  smul_mem' := by
    rintro c f ⟨hf, P, hP, hfP⟩
    exact ⟨const_mul_mem_harmonicPolys hf c, c • P, Submodule.smul_mem _ c hP,
      fun x => by simp [hfP]⟩

theorem finiteDimensional_homogeneousHarmonic (A : Mat d) (k : ℕ) :
    FiniteDimensional ℝ (homogeneousHarmonic A k) := by
  have hfg : ((MvPolynomial.homogeneousSubmodule (Fin d) ℝ k).map
      (evalLinearMap (d := d))).FG := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact ((Submodule.fg_span (Set.finite_range _)).pow k).map _
  have hle : homogeneousHarmonic A k ≤
      (MvPolynomial.homogeneousSubmodule (Fin d) ℝ k).map (evalLinearMap (d := d)) := by
    rintro f ⟨-, P, hP, hfP⟩
    exact ⟨P, hP, funext fun x => (hfP x).symm⟩
  have := (Submodule.fg_iff_finiteDimensional _).1 hfg
  exact Submodule.finiteDimensional_of_le hle

theorem homogeneousHarmonic_smul {A : Mat d} {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousHarmonic A k) (t : ℝ) (x : Vec d) : f (t • x) = t ^ k * f x := by
  obtain ⟨-, P, hP, hfP⟩ := hf
  rw [hfP, hfP]
  exact PDE.eval_smul_of_isHomogeneous hP t x

theorem memLp_of_mem_homogeneousHarmonic {A : Mat d} {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousHarmonic A k) (r : ℝ) :
    MemLp f 2 (volume.restrict (ball (0 : Vec d) r)) := by
  obtain ⟨-, P, -, hfP⟩ := hf
  rw [funext hfP]
  exact memLp_eval_ball P r

/-- An element of `homogeneousHarmonic A k` vanishing almost everywhere on `B_1` vanishes. -/
theorem eq_zero_of_mem_homogeneousHarmonic {A : Mat d} {k : ℕ} {f : Vec d → ℝ}
    (hf : f ∈ homogeneousHarmonic A k)
    (h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)), f x = 0) : f = 0 := by
  have hcont : Continuous f := by
    obtain ⟨-, P, -, hfP⟩ := hf
    rw [funext hfP]
    exact MvPolynomial.continuous_eval P
  have hb : ball (0 : Vec d) 1 = PDE.euclideanBall 0 1 := ball_zero_eq_pdeEuclideanBall one_pos
  have heq : EqOn f (fun _ => (0 : ℝ)) (PDE.euclideanBall 0 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d))) ?_
      (PDE.isOpen_euclideanBall 0 1) hcont.continuousOn continuousOn_const
    rw [← hb]
    exact h0
  funext x
  obtain ⟨R, hR⟩ : ∃ R, R = euclideanNorm x + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; have := Real.sqrt_nonneg (euclideanSq x); unfold euclideanNorm; linarith
  have hxR : x ∈ ball (0 : Vec d) R := mem_ball_zero_iff'.2 (by rw [hR]; linarith)
  have ht : 0 < 1 / (2 * R) := by positivity
  have htx : (1 / (2 * R)) • x ∈ ball (0 : Vec d) 1 := by
    have h := Set.smul_mem_smul_set (a := 1 / (2 * R)) hxR
    rw [smul_ball_zero ht] at h
    refine ball_zero_subset_ball_zero ?_ h
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have h1 := heq (hb ▸ htx)
  rw [homogeneousHarmonic_smul hf] at h1
  have hpow : (1 / (2 * R)) ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  simp only [Pi.zero_apply]
  exact (mul_eq_zero.1 h1).resolve_left hpow

/-- **Limits in `homogeneousHarmonic A k`**: a geometric Cauchy sequence for `‖·‖_{L̲²(B_1)}`
converges, with the tail bound. -/
theorem exists_limit_homogeneousHarmonic (A : Mat d) (k : ℕ) {q : ℕ → Vec d → ℝ}
    (hq : ∀ m, q m ∈ homogeneousHarmonic A k) {B ρ : ℝ} (hρ1 : ρ < 1)
    (hinc : ∀ m, scalarRms volume (ball 0 1) (fun x => q m x - q (m + 1) x) ≤ B * ρ ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Q ∈ homogeneousHarmonic A k, ∀ m,
      scalarRms volume (ball 0 1) (fun x => q m x - Q x) ≤ C * (B * ρ ^ m / (1 - ρ)) := by
  classical
  have := finiteDimensional_homogeneousHarmonic A k
  set V := homogeneousHarmonic A k with hV
  set b := Module.finBasis ℝ V
  set μ := volume.restrict (ball (0 : Vec d) 1) with hμ
  -- the coordinates
  let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Vec d → ℝ) :=
    V.subtype.comp b.equivFun.symm.toLinearMap
  have hLV : ∀ c, L c ∈ V := fun c => Submodule.coe_mem _
  have hmemL : ∀ c, MemLp (L c) 2 μ := fun c => memLp_of_mem_homogeneousHarmonic (hLV c) 1
  let T : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun c => (hmemL c).toLp _
      map_add' := fun c c' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_add])
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_smul]) }
  have hTc : ∀ c, T c = (hmemL c).toLp _ := fun c => rfl
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hae : ∀ᵐ x ∂μ, L c x = 0 := by
      have h1 := MemLp.coeFn_toLp (hmemL c)
      rw [← hTc, hc] at h1
      filter_upwards [h1.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
      exact hx
    have h0 := eq_zero_of_mem_homogeneousHarmonic (hLV c) hae
    have h1 : b.equivFun.symm c = 0 := Subtype.ext h0
    have h2 := congrArg b.equivFun h1
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  let T' := LinearMap.toContinuousLinearMap T
  have hvol : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
  set sv := Real.sqrt (volume.real (ball (0 : Vec d) 1))⁻¹ with hsv
  have hsv0 : 0 < sv := Real.sqrt_pos.2 (inv_pos.2 hvol)
  have hN : ∀ c, scalarRms volume (ball 0 1) (L c) = sv * ‖T c‖ := fun c => by
    rw [hTc]; exact scalarRms_eq_mul_norm_toLp (hmemL c)
  have hsvne : sv ≠ 0 := hsv0.ne'
  have hlow : ∀ c, ‖c‖ ≤ K / sv * scalarRms volume (ball 0 1) (L c) := fun c => by
    have h := hK.le_mul_dist c 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    rw [hN]
    calc ‖c‖ ≤ K * ‖T c‖ := h
      _ = K / sv * (sv * ‖T c‖) := by field_simp
  have hupp : ∀ c, scalarRms volume (ball 0 1) (L c) ≤ sv * ‖T'‖ * ‖c‖ := fun c => by
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T'.le_opNorm c) hsv0.le
  -- the coordinates of `q m`
  set cq : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun m => b.equivFun ⟨q m, hq m⟩
  have hqL : ∀ m, L (cq m) = q m := fun m => by
    show ((b.equivFun.symm (b.equivFun ⟨q m, hq m⟩) : V) : Vec d → ℝ) = q m
    rw [LinearEquiv.symm_apply_apply]
  have hdist : ∀ m, dist (cq m) (cq (m + 1)) ≤ (K / sv * B) * ρ ^ m := fun m => by
    rw [dist_eq_norm]
    have e : L (cq m - cq (m + 1)) = q m - q (m + 1) := by
      rw [map_sub, hqL, hqL]
    calc ‖cq m - cq (m + 1)‖ ≤ K / sv * scalarRms volume (ball 0 1) (L (cq m - cq (m + 1))) :=
          hlow _
      _ ≤ K / sv * (B * ρ ^ m) := by
          rw [e]; exact mul_le_mul_of_nonneg_left (hinc m) (div_nonneg (NNReal.coe_nonneg K) hsv0.le)
      _ = _ := by ring
  obtain ⟨cl, hcl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hρ1 hdist)
  refine ⟨sv * ‖T'‖ * (K / sv), mul_nonneg (mul_nonneg hsv0.le (norm_nonneg _))
    (div_nonneg (NNReal.coe_nonneg K) hsv0.le), L cl, hLV _, fun m => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto _ _ hρ1 hdist hcl m
  rw [dist_eq_norm] at h
  have e : L (cq m - cl) = q m - L cl := by
    rw [map_sub, hqL]
  calc scalarRms volume (ball 0 1) (fun x => q m x - L cl x)
      = scalarRms volume (ball 0 1) (L (cq m - cl)) := congrArg (scalarRms volume (ball 0 1)) e.symm
    _ ≤ sv * ‖T'‖ * ‖cq m - cl‖ := hupp _
    _ ≤ sv * ‖T'‖ * (K / sv * B * ρ ^ m / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hsv0.le (norm_nonneg _))
    _ = _ := by ring

/-- `Ā_k` as a space of functions. -/
def harmonicPolysSubmodule (A : Mat d) (k : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := harmonicPolys A k
  zero_mem' := zero_mem_harmonicPolys A k
  add_mem' := fun hf hg => add_mem_harmonicPolys hf hg
  smul_mem' := fun c _ hf => const_mul_mem_harmonicPolys hf c

theorem finiteDimensional_harmonicPolysSubmodule (A : Mat d) (k : ℕ) :
    FiniteDimensional ℝ (harmonicPolysSubmodule A k) := by
  set W : ℕ → Submodule ℝ (Vec d → ℝ) := fun i =>
    (MvPolynomial.homogeneousSubmodule (Fin d) ℝ i).map (evalLinearMap (d := d)) with hW
  have hWfg : ∀ i ∈ Finset.range (k + 1), (W i).FG := fun i _ => by
    simp only [hW]
    rw [← MvPolynomial.homogeneousSubmodule_one_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact ((Submodule.fg_span (Set.finite_range _)).pow i).map _
  have hfg := Submodule.fg_finset_sup (Finset.range (k + 1)) W hWfg
  have hle : harmonicPolysSubmodule A k ≤ (Finset.range (k + 1)).sup W := by
    rintro f ⟨⟨P, hP, hPe⟩, -⟩
    have e : f = ∑ i ∈ Finset.range (k + 1),
        evalLinearMap (d := d) (MvPolynomial.homogeneousComponent i P) := by
      funext x
      rw [hPe, eval_eq_sum_homogeneousComponent hP, Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      (Finset.le_sup (f := W) hi) ⟨_, MvPolynomial.homogeneousComponent_mem i P, rfl⟩
  have := (Submodule.fg_iff_finiteDimensional _).1 hfg
  exact Submodule.finiteDimensional_of_le hle

/-- **The minimizer in `E_k(r)`**: the infimum `harmonicFlatness A k u r` over `Ā_k` is attained
(orthogonal projection in `L²(B_r)` onto the finite-dimensional `Ā_k`). -/
theorem exists_eq_harmonicFlatness (A : Mat d) (k : ℕ) {u : Vec d → ℝ} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r))) :
    ∃ p ∈ harmonicPolys A k,
      scalarRms volume (ball 0 r) (fun x => u x - p x) = harmonicFlatness A k u r := by
  classical
  set V := harmonicPolysSubmodule A k
  have := finiteDimensional_harmonicPolysSubmodule A k
  set μ := volume.restrict (ball (0 : Vec d) r) with hμ
  have hmemV : ∀ f : V, MemLp (f : Vec d → ℝ) 2 μ := fun f => by
    obtain ⟨⟨P, -, hPe⟩, -⟩ := f.2
    rw [funext hPe]; exact memLp_eval_ball P r
  let T : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmemV f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hTf : ∀ f, T f = (hmemV f).toLp _ := fun f => rfl
  set K := LinearMap.range T
  have hK : IsComplete (K : Set (Lp ℝ 2 μ)) := Submodule.complete_of_finiteDimensional K
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK (hu.toLp u)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hvK
  refine ⟨f, f.2, le_antisymm ?_ (harmonicFlatness_le u r f.2)⟩
  have hN : ∀ g : V, scalarRms volume (ball 0 r) (fun x => u x - (g : Vec d → ℝ) x) =
      Real.sqrt (volume.real (ball (0 : Vec d) r))⁻¹ * ‖hu.toLp u - T g‖ := fun g => by
    have h := scalarRms_eq_mul_norm_toLp (U := ball (0 : Vec d) r)
      (g := fun x => u x - (g : Vec d → ℝ) x) (hu.sub (hmemV g))
    rw [h, hTf, ← MemLp.toLp_sub]
    rfl
  have : Nonempty (harmonicPolys A k) := ⟨⟨_, zero_mem_harmonicPolys A k⟩⟩
  refine le_ciInf fun p => ?_
  have hp := hN ⟨p, p.2⟩
  rw [hN f]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hp.symm
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨T ⟨p, p.2⟩, LinearMap.mem_range_self T _⟩ : (K : Set (Lp ℝ 2 μ)))

/-- `π_k Q`, the part of degree at most `k` of a polynomial. -/
def truncPoly (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent i Q

theorem totalDegree_truncPoly (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    (truncPoly k Q).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi =>
    (MvPolynomial.homogeneousComponent_isHomogeneous i Q).totalDegree_le.trans
      (by have := Finset.mem_range.1 hi; omega))

theorem homogeneousComponent_truncPoly {k h : ℕ} (hh : h ≤ k) (Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.homogeneousComponent h (truncPoly k Q) =
      MvPolynomial.homogeneousComponent h Q := by
  unfold truncPoly
  rw [map_sum, Finset.sum_congr rfl fun i _ =>
    MvPolynomial.homogeneousComponent_of_mem (m := h) (MvPolynomial.homogeneousComponent_mem i Q),
    Finset.sum_ite_eq]
  simp [show h < k + 1 by omega]

theorem truncPoly_sub (k : ℕ) (P Q : MvPolynomial (Fin d) ℝ) :
    truncPoly k (P - Q) = truncPoly k P - truncPoly k Q := by
  simp only [truncPoly, map_sub, Finset.sum_sub_distrib]

theorem eval_truncPoly (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    MvPolynomial.eval x (truncPoly k Q) =
      ∑ i ∈ Finset.range (k + 1), MvPolynomial.eval x (MvPolynomial.homogeneousComponent i Q) := by
  simp only [truncPoly, map_sum]

theorem eval_eq_truncPoly_add {k : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k + 1)
    (x : Vec d) : MvPolynomial.eval x Q = MvPolynomial.eval x (truncPoly k Q) +
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) := by
  rw [eval_eq_sum_homogeneousComponent hQ, Finset.sum_range_succ, eval_truncPoly]

theorem scalarRms_truncPoly_le_sum (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) (r : ℝ) :
    scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x (truncPoly k Q)) ≤
      ∑ h ∈ Finset.range (k + 1), scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h Q)) := by
  have h := scalarRms_finset_sum_le (Finset.range (k + 1)) (U := ball (0 : Vec d) r)
    (f := fun i x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent i Q))
    (fun i => memLp_eval_ball _ r) (fun _ => 1)
  simp only [one_mul, abs_one] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  funext x
  rw [eval_truncPoly]

/-- **(3.56)**: along `r_j = r₀ θ^{-j}`, with `p_j = P_j` the minimizers in `E_{k+1}(r_j)`, (3.51)
at `r_{j+1}`, the triangle inequality `r_j^{-(k+1)} ‖u‖ ≤ E_{k+1}(r_j) + r_j^{-(k+1)} ‖p_j‖` and
(3.55) (`c r₀^{-δ} ≤ ¼`) give
`E_{k+1}(r_j) ≤ ½ E_{k+1}(r_{j+1}) + c r_{j+1}^{-(k+1+δ)} ‖p_{j+1}‖_{L̲²(B_{r_{j+1}})}`. -/
theorem step_356 {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} {θ C₅ δ X r₀ c : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X)
    (hXr : X ≤ r₀) (hc : c = C₅ * θ ^ (-((k : ℝ) + 1))) (hS1 : c * r₀ ^ (-δ) ≤ 1 / 4)
    (H50 : ∀ r : ℝ, X ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness A (k + 1) v (θ * r) ≤
        1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * harmonicFlatness A (k + 1) v r +
          C₅ * r ^ (-δ) * scalarRms volume (ball 0 r) v)
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hPmin : ∀ j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = harmonicFlatness A (k + 1) u (r₀ / θ ^ j)) :
    ∀ j, (r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * harmonicFlatness A (k + 1) u (r₀ / θ ^ j) ≤
      1 / 2 * ((r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1)) *
        harmonicFlatness A (k + 1) u (r₀ / θ ^ (j + 1))) +
      c * ((r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1 + δ)) * scalarRms volume
        (ball 0 (r₀ / θ ^ (j + 1))) (fun x => MvPolynomial.eval x (P (j + 1)))) := by
  have hr₀ : 0 < r₀ := by linarith
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRr : ∀ j, r₀ ≤ R j := fun j => by
    simp only [hRdef]
    rw [le_div_iff₀ (pow_pos hθ0 j)]
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hC₅ hθn
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  set F : ℕ → ℝ := fun j => harmonicFlatness A (k + 1) u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) (fun x => MvPolynomial.eval x (P j))
    with hnP
  set E : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hE
  have hF0 : ∀ j, 0 ≤ F j := fun j => harmonicFlatness_nonneg _ _ _ _
  have hUnP : ∀ j, U j ≤ F j + nP j := fun j => by
    have h := scalarRms_add_le (U := ball (0 : Vec d) (R j))
      (f := fun x => u x - MvPolynomial.eval x (P j)) (g := fun x => MvPolynomial.eval x (P j))
      ((hmemu j).sub (memLp_eval_ball _ _)) (memLp_eval_ball _ _)
    have e : (fun x => u x - MvPolynomial.eval x (P j) + MvPolynomial.eval x (P j)) = u :=
      funext fun x => by ring
    rw [e, hPmin j] at h
    exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hE0 : ∀ j, 0 ≤ E j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  set a' : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nP j with ha'
  have hRkd : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (-δ) = R j ^ (-((k : ℝ) + 1 + δ)) := fun j => by
    rw [← Real.rpow_add (hR j)]; congr 1; ring
  have h356 : ∀ j, E j ≤ 1 / 2 * E (j + 1) + c * a' (j + 1) := by
    intro j
    have h1 := H50 (R (j + 1)) (hXr.trans (hRr _)) u (hsol _ (hR _))
    rw [hsucc j] at h1
    have eθ : θ ^ (-((k : ℝ) + 1)) * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) = θ ^ (1 - δ / 2) := by
      rw [← Real.rpow_add hθ0]; congr 1; push_cast; ring
    have hθl : θ ^ (1 - δ / 2) ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by linarith)
    have hθl0 : 0 ≤ θ ^ (1 - δ / 2) := Real.rpow_nonneg hθ0.le _
    have eE : E j = θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) * F j := by
      simp only [hE]; rw [← hsucc j, Real.mul_rpow hθ0.le (hR _).le]
    have hw := mul_nonneg hθn (hwR (-((k : ℝ) + 1)) (j + 1))
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have e2 : θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) *
        (1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * harmonicFlatness A (k + 1) u (R (j + 1)) +
          C₅ * R (j + 1) ^ (-δ) * scalarRms volume (ball 0 (R (j + 1))) u) =
        1 / 4 * (θ ^ (-((k : ℝ) + 1)) * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) * E (j + 1) +
          C₅ * θ ^ (-((k : ℝ) + 1)) *
            (R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-δ) * U (j + 1)) := by
      simp only [hE, hU, hF]; ring
    rw [e2, eθ] at h2
    have hUa : R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-δ) * U (j + 1) ≤
        R (j + 1) ^ (-δ) * E (j + 1) + a' (j + 1) := by
      have h := mul_le_mul_of_nonneg_left (hUnP (j + 1))
        (mul_nonneg (hwR (-((k : ℝ) + 1)) (j + 1)) (hwR (-δ) (j + 1)))
      refine h.trans (le_of_eq ?_)
      simp only [hE, ha']
      rw [← hRkd]
      ring
    have ht : R (j + 1) ^ (-δ) ≤ r₀ ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hr₀ (hRr _) (by linarith)
    have hA : 1 / 4 * θ ^ (1 - δ / 2) * E (j + 1) ≤ 1 / 4 * E (j + 1) := by
      have := mul_le_mul_of_nonneg_right hθl (hE0 (j + 1))
      linarith
    have hB : c * (R (j + 1) ^ (-δ) * E (j + 1)) ≤ 1 / 4 * E (j + 1) := by
      have h3 : c * R (j + 1) ^ (-δ) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left ht hc0).trans hS1
      have := mul_le_mul_of_nonneg_right h3 (hE0 (j + 1))
      linarith
    have h4 := mul_le_mul_of_nonneg_left hUa
      (by rw [← hc]; exact hc0 : 0 ≤ C₅ * θ ^ (-((k : ℝ) + 1)))
    rw [← hc] at h4
    have h2' : θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) * F j ≤
        1 / 4 * θ ^ (1 - δ / 2) * E (j + 1) + C₅ * θ ^ (-((k : ℝ) + 1)) *
          (R (j + 1) ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-δ) * U (j + 1)) := h2
    rw [← hc] at h2'
    rw [eE]
    linarith
  exact h356

/-- **Step 2 of the proof of (3.47), the increments**: along `r_j = r₀ θ^{-j}`, the parts of degree
`k + 1` of the minimizers `p_j` of `E_{k+1}(r_j)` satisfy, by (3.25) (`h27`) and the triangle
inequality, `|∇^{k+1} p_j - ∇^{k+1} p_{j+1}| ≤ C (E_{k+1}(r_j) + E_{k+1}(r_{j+1}))`, measured by
`‖·‖_{L̲²(B_1)}` of the homogeneous parts. -/
theorem step_2_increment {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} {θ r₀ C27 C : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q))
    (hC : C = C27 * (1 + Real.sqrt ((θ⁻¹) ^ d) * θ ^ (-((k : ℝ) + 1))))
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = harmonicFlatness A (k + 1) u (r₀ / θ ^ j)) :
    ∀ j, |scalarRms volume (ball 0 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) -
      scalarRms volume (ball 0 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))))| ≤
      C * ((r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * harmonicFlatness A (k + 1) u (r₀ / θ ^ j) +
        (r₀ / θ ^ (j + 1)) ^ (-((k : ℝ) + 1)) *
          harmonicFlatness A (k + 1) u (r₀ / θ ^ (j + 1))) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  set κ := Real.sqrt ((θ⁻¹) ^ d) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  set F : ℕ → ℝ := fun j => harmonicFlatness A (k + 1) u (R j) with hF
  set E : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hE
  set aq : ℕ → ℝ := fun j => scalarRms volume (ball 0 1)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => harmonicFlatness_nonneg _ _ _ _
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hE0 : ∀ j, 0 ≤ E j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  -- the increments of the parts of degree `k + 1` (Step 2)
  have hratio : ∀ j, R (j + 1) / R j = θ⁻¹ := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hmemP : ∀ j (r : ℝ), MemLp (fun x => MvPolynomial.eval x (P j)) 2
      (volume.restrict (ball (0 : Vec d) r)) := fun j r => memLp_eval_ball (P j) r
  have hdiff : ∀ j, scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1))) ≤
        F j + κ * F (j + 1) := by
    intro j
    have h1 : scalarRms volume (ball 0 (R j)) (fun x => u x - MvPolynomial.eval x (P (j + 1))) ≤
        κ * scalarRms volume (ball 0 (R (j + 1)))
          (fun x => u x - MvPolynomial.eval x (P (j + 1))) := by
      have h := scalarRms_ball_le (f := fun x => u x - MvPolynomial.eval x (P (j + 1))) (hR j)
        (hrmono j) ((hmemu (j + 1)).sub (hmemP (j + 1) _))
      rwa [hratio j, ← hκ] at h
    have h2 : scalarRms volume (ball 0 (R j))
        (fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1))) ≤
        scalarRms volume (ball 0 (R j)) (fun x => u x - MvPolynomial.eval x (P (j + 1))) +
        scalarRms volume (ball 0 (R j)) (fun x => u x - MvPolynomial.eval x (P j)) := by
      calc _ = scalarRms volume (ball 0 (R j))
            (fun x => (u x - MvPolynomial.eval x (P (j + 1))) -
              (u x - MvPolynomial.eval x (P j))) := by
            congr 1; funext x; ring
        _ ≤ _ := scalarRms_sub_le ((hmemu j).sub (hmemP (j + 1) _)) ((hmemu j).sub (hmemP j _))
    rw [hPmin (j + 1)] at h1
    rw [hPmin j] at h2
    simp only [hF]
    linarith
  have hinc : ∀ j, |aq j - aq (j + 1)| ≤ C * (E j + E (j + 1)) := by
    intro j
    have hD : (P j - P (j + 1)).totalDegree ≤ k + 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (hPdeg j) (hPdeg (j + 1)))
    have h2 := h27 (P j - P (j + 1)) hD _ (hR j)
    have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m (P j - P (j + 1)))))
      (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
    beta_reduce at hsingle
    rw [scalarRms_ball_homogeneousComponent (k + 1) _ (hR j)] at hsingle
    have e1 : (fun x => MvPolynomial.eval x
        (MvPolynomial.homogeneousComponent (k + 1) (P j - P (j + 1)))) =
        fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j)) -
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))) := by
      funext x; rw [map_sub, map_sub]
    have e2 : (fun x => MvPolynomial.eval x (P j - P (j + 1))) =
        fun x => MvPolynomial.eval x (P j) - MvPolynomial.eval x (P (j + 1)) := by
      funext x; rw [map_sub]
    rw [e1] at hsingle
    rw [e2] at h2
    have habs := abs_scalarRms_sub_le (U := ball (0 : Vec d) 1)
      (memLp_eval_ball (MvPolynomial.homogeneousComponent (k + 1) (P j)) 1)
      (memLp_eval_ball (MvPolynomial.homogeneousComponent (k + 1) (P (j + 1))) 1)
    have h3 : R j ^ (k + 1) * |aq j - aq (j + 1)| ≤ C27 * (F j + κ * F (j + 1)) :=
      (mul_le_mul_of_nonneg_left habs (pow_nonneg (hR j).le _)).trans
        (hsingle.trans (h2.trans (mul_le_mul_of_nonneg_left (hdiff j) hC27)))
    have h4 := mul_le_mul_of_nonneg_left h3 (hwR (-((k : ℝ) + 1)) j)
    rw [← mul_assoc, hRk1, one_mul] at h4
    have eA : R j ^ (-((k : ℝ) + 1)) = θ ^ (-((k : ℝ) + 1)) * R (j + 1) ^ (-((k : ℝ) + 1)) := by
      rw [← hsucc j, Real.mul_rpow hθ0.le (hR _).le]
    have e3 : R j ^ (-((k : ℝ) + 1)) * (C27 * (F j + κ * F (j + 1))) =
        C27 * (E j + κ * θ ^ (-((k : ℝ) + 1)) * E (j + 1)) := by
      simp only [hE]; rw [eA]; ring
    rw [e3] at h4
    have h5 : C27 * (E j + κ * θ ^ (-((k : ℝ) + 1)) * E (j + 1)) ≤ C * (E j + E (j + 1)) := by
      rw [hC]
      have hx := mul_nonneg hκ0 hθn
      have := mul_nonneg hx (hE0 j)
      have := hE0 (j + 1)
      have h6 : E j + κ * θ ^ (-((k : ℝ) + 1)) * E (j + 1) ≤
          (1 + κ * θ ^ (-((k : ℝ) + 1))) * (E j + E (j + 1)) := by linarith
      calc _ ≤ C27 * ((1 + κ * θ ^ (-((k : ℝ) + 1))) * (E j + E (j + 1))) :=
            mul_le_mul_of_nonneg_left h6 hC27
        _ = _ := by ring
    exact h4.trans h5
  exact hinc

/-- **(3.54) along the radii, and (3.58)**: along `r_j = r₀ θ^{-j}`, `u ∈ A_k` (`hu2`) gives a bound
`r_j^{-(k+1)} ‖u‖_{L̲²(B_{r_j})} ≤ B₀`, hence by (3.25) (`h27`) the bound
`‖(π_h - π_{h-1}) p_j‖_{L̲²(B_{r_j})} ≤ 2 C B₀ r_j^{k+1}` of the homogeneous parts of the minimizers
`p_j` of `E_{k+1}(r_j)`, and (3.58): `|∇^{k+1} p_j| → 0`. -/
theorem steps_354_358 {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} {θ r₀ C27 : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q))
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r) u) atTop (𝓝 0))
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = harmonicFlatness A (k + 1) u (r₀ / θ ^ j)) :
    ∃ B0 : ℝ, 0 ≤ B0 ∧
      (∀ j, (r₀ / θ ^ j) ^ (-((k : ℝ) + 1)) * scalarRms volume (ball 0 (r₀ / θ ^ j)) u ≤ B0) ∧
      Tendsto (fun j => scalarRms volume (ball 0 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))))
          atTop (𝓝 0) ∧
      ∀ h j, scalarRms volume (ball 0 (r₀ / θ ^ j))
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
          2 * C27 * B0 * (r₀ / θ ^ j) ^ ((k : ℝ) + 1) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRtend : Tendsto R atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hθ0).2 hθ1)).const_mul_atTop hr₀
    refine h.congr fun j => ?_
    simp only [hRdef]; rw [inv_pow, div_eq_mul_inv]
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  -- the quantities
  set F : ℕ → ℝ := fun j => harmonicFlatness A (k + 1) u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) (fun x => MvPolynomial.eval x (P j))
    with hnP
  set aq : ℕ → ℝ := fun j => scalarRms volume (ball 0 1)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => harmonicFlatness_nonneg _ _ _ _
  have hFU : ∀ j, F j ≤ U j := fun j => by
    have := harmonicFlatness_le (A := A) (k := k + 1) u (R j) (zero_mem_harmonicPolys A (k + 1))
    simpa using this
  have hnPU : ∀ j, nP j ≤ U j + F j := fun j => by
    have h := scalarRms_le_add_of_sub (hmemu j) (memLp_eval_ball (P j) (R j))
    simp only [hF, hnP, hU] at h ⊢
    rw [← hPmin j]; exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  -- (3.54) along the radii, and the bound `B₀`
  have hUlim : Tendsto (fun j => R j ^ (-((k : ℝ) + 1)) * U j) atTop (𝓝 0) := by
    refine (hu2.comp hRtend).congr fun j => ?_
    simp only [Function.comp_apply, hU]
    rw [Real.rpow_neg (hR j).le, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  obtain ⟨B0, hB0⟩ := hUlim.bddAbove_range
  have hB0j : ∀ j, R j ^ (-((k : ℝ) + 1)) * U j ≤ B0 := fun j => hB0 ⟨j, rfl⟩
  have hnP2 : ∀ j, R j ^ (-((k : ℝ) + 1)) * nP j ≤ 2 * (R j ^ (-((k : ℝ) + 1)) * U j) := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hnPU j) (hwR (-((k : ℝ) + 1)) j)
    have h2 := mul_le_mul_of_nonneg_left (hFU j) (hwR (-((k : ℝ) + 1)) j)
    rw [mul_add] at h1
    linarith
  -- the part of degree `k + 1`, by (3.25)
  have htopR : ∀ j, scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) =
        R j ^ (k + 1) * aq j := fun j => scalarRms_ball_homogeneousComponent (k + 1) _ (hR j)
  have h25 : ∀ j, ∀ h ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤ C27 * nP j :=
    fun j h hh => (Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m (P j))))
      (fun i _ => scalarRms_nonneg _ _) hh).trans (h27 (P j) (hPdeg j) _ (hR j))
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  have haqle : ∀ j, aq j ≤ C27 * (R j ^ (-((k : ℝ) + 1)) * nP j) := fun j => by
    have h := h25 j (k + 1) (by simp)
    rw [htopR] at h
    have := mul_le_mul_of_nonneg_left h (hwR (-((k : ℝ) + 1)) j)
    rw [← mul_assoc, hRk1, one_mul] at this
    linarith
  have haq0 : ∀ j, 0 ≤ aq j := fun j => scalarRms_nonneg _ _
  -- (3.58)
  have h358 : Tendsto aq atTop (𝓝 0) := by
    have hup : ∀ j, aq j ≤ 2 * C27 * (R j ^ (-((k : ℝ) + 1)) * U j) := fun j => by
      have h1 := haqle j
      have h4 := mul_le_mul_of_nonneg_left (hnP2 j) hC27
      linarith
    have hlim : Tendsto (fun j => 2 * C27 * (R j ^ (-((k : ℝ) + 1)) * U j)) atTop (𝓝 0) := by
      simpa using hUlim.const_mul (2 * C27)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim haq0 hup
  have hB00 : 0 ≤ B0 := (mul_nonneg (hwR _ 0) (scalarRms_nonneg _ _)).trans (hB0j 0)
  have hUB : ∀ j, U j ≤ R j ^ ((k : ℝ) + 1) * B0 := fun j => by
    have h := hB0j j
    rwa [Real.rpow_neg (hR j).le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (hR j) _)] at h
  have hxB : ∀ h j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
        2 * C27 * B0 * (r₀ / θ ^ j) ^ ((k : ℝ) + 1) := by
    intro h j
    by_cases hh : h < k + 1 + 1
    · have h1 := h25 j h (Finset.mem_range.2 hh)
      have h2 : nP j ≤ 2 * (R j ^ ((k : ℝ) + 1) * B0) := by
        linarith [hnPU j, hFU j, hUB j]
      have h3 := mul_le_mul_of_nonneg_left h2 hC27
      change _ ≤ 2 * C27 * B0 * R j ^ ((k : ℝ) + 1)
      linarith
    · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by have := hPdeg j; omega)]
      have e : (fun x => MvPolynomial.eval x (0 : MvPolynomial (Fin d) ℝ)) = fun _ => (0 : ℝ) :=
        funext fun x => map_zero _
      rw [e]
      have : scalarRms volume (ball (0 : Vec d) (r₀ / θ ^ j)) (fun _ => (0 : ℝ)) = 0 := by
        unfold scalarRms; simp
      rw [this]
      exact mul_nonneg (by positivity) (hwR _ j)
  exact ⟨B0, hB00, hB0j, h358, hxB⟩

/-- **(3.61), first inequality**: for a minimizer `p` of `E_{k+1}(r)` of degree `≤ k + 1`,
`‖u - π_k p‖_{L̲²(B_r)} ≤ ‖u - p‖_{L̲²(B_r)} + r^{k+1} |∇^{k+1} p|`, the last factor measured by
`‖·‖_{L̲²(B_1)}` of the homogeneous part of degree `k + 1`. -/
theorem step_361 {A : Mat d} {k : ℕ} {u : Vec d → ℝ} {Q : MvPolynomial (Fin d) ℝ} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r))) (hQ : Q.totalDegree ≤ k + 1)
    (hQmin : scalarRms volume (ball 0 r) (fun x => u x - MvPolynomial.eval x Q) =
      harmonicFlatness A (k + 1) u r) (hr : 0 < r) :
    scalarRms volume (ball 0 r) (fun x => u x - MvPolynomial.eval x (truncPoly k Q)) ≤
      harmonicFlatness A (k + 1) u r + r ^ (k + 1) * scalarRms volume (ball 0 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) := by
  have e : (fun x => u x - MvPolynomial.eval x (truncPoly k Q)) = fun x =>
      (u x - MvPolynomial.eval x Q) +
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) :=
    funext fun x => by rw [eval_eq_truncPoly_add hQ x]; ring
  have h := scalarRms_add_le (U := ball (0 : Vec d) r)
    (f := fun x => u x - MvPolynomial.eval x Q)
    (g := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q))
    (hu.sub (memLp_eval_ball Q r))
    (memLp_eval_ball (MvPolynomial.homogeneousComponent (k + 1) Q) r)
  rw [scalarRms_ball_homogeneousComponent (k + 1) _ hr, hQmin, ← e] at h
  exact h

/-- **(3.63)–(3.64)**: along `r_j = r₀ θ^{-j}`, with `x_h(j) = ‖(π_h - π_{h-1}) p_j‖_{L̲²(B_{r_j})}
≤ B r_j^{k+1}` and `b_j = r_j^{-(k+1+δ)} ‖π_k p_j‖_{L̲²(B_{r_j})}` summable,
`r_m C₁ Σ_{j ≥ m} b_j ≤ C₁ r_m^{-(k+δ)} Σ_{h ≤ k} Σ_{i ≥ 0} θ^{(k+1+δ)i} x_h(m+i)`. -/
theorem step_363_364 {θ δ r₀ C1 B : ℝ} {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ)
    (hr₀ : 0 < r₀) (hC10 : 0 ≤ C1) {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hxB : ∀ h j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
        B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1))
    (hsb' : Summable fun j => (r₀ / θ ^ j) ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (ball 0 (r₀ / θ ^ j)) (fun x => MvPolynomial.eval x (truncPoly k (P j))))
    (m : ℕ) :
    r₀ / θ ^ m * (C1 * ∑' j, (r₀ / θ ^ (m + j)) ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (ball 0 (r₀ / θ ^ (m + j)))
        (fun x => MvPolynomial.eval x (truncPoly k (P (m + j))))) ≤
      C1 * (r₀ / θ ^ m) ^ (-((k : ℝ) + δ)) * ∑ h ∈ Finset.range (k + 1), ∑' i,
        (θ ^ ((k : ℝ) + 1 + δ)) ^ i * scalarRms volume (ball 0 (r₀ / θ ^ (m + i)))
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (m + i)))) := by
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hRadd : ∀ m i, R (m + i) = R m / θ ^ i := fun m i => by
    simp only [hRdef]; rw [pow_add, div_div]
  have hRs : ∀ (s : ℝ) m i, R (m + i) ^ s = R m ^ s * (θ ^ (-s)) ^ i := fun s m i => by
    rw [hRadd]; exact radius_rpow hθ0 (hR m) s i
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set nT : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j))
    (fun x => MvPolynomial.eval x (truncPoly k (P j))) with hnT
  set b : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nT j with hb
  have hsb : Summable b := hsb'
  -- (3.63): `Σ_{j ≥ m} b_j ≤ r_m^{-(k+1+δ)} Σ_h Σ_i θ^{(k+1+δ)i} ‖(π_h - π_{h-1}) p_{m+i}‖`
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg hθ0.le _
  set x : ℕ → ℕ → ℝ := fun h j => scalarRms volume (ball 0 (r₀ / θ ^ j))
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) with hx
  have hx0 : ∀ h j, 0 ≤ x h j := fun h j => scalarRms_nonneg _ _
  have hγθ : ∀ i : ℕ, γ ^ i * (θ ^ (-((k : ℝ) + 1))) ^ i = τ ^ i := fun i => by
    rw [← mul_pow, hγ, ← Real.rpow_add hθ0]; congr 2; ring
  have hxs : ∀ h, Summable fun i => γ ^ i * x h (m + i) := fun h => by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hγ0 i) (hx0 _ _))
      (fun i => mul_le_mul_of_nonneg_left (hxB h (m + i)) (pow_nonneg hγ0 i))
      (((summable_geometric_of_lt_one hτ0.le hτ1).mul_left
        (B * R m ^ ((k : ℝ) + 1))).congr fun i => ?_)
    change _ = γ ^ i * (B * R (m + i) ^ ((k : ℝ) + 1))
    rw [hRs, ← hγθ]; ring
  have hbm : ∀ i, b (m + i) ≤ R m ^ (-((k : ℝ) + 1 + δ)) *
      ∑ h ∈ Finset.range (k + 1), γ ^ i * x h (m + i) := fun i => by
    have h1 := scalarRms_truncPoly_le_sum k (P (m + i)) (R (m + i))
    have e : R (m + i) ^ (-((k : ℝ) + 1 + δ)) = R m ^ (-((k : ℝ) + 1 + δ)) * γ ^ i := by
      rw [hRs, neg_neg]
    simp only [hb]
    rw [e, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0 i))
      (hwR _ m)
  have hsum : ∑' j, b (m + j) ≤ R m ^ (-((k : ℝ) + 1 + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x h (m + i) := by
    rw [← Summable.tsum_finsetSum fun h _ => hxs h, ← tsum_mul_left]
    refine Summable.tsum_le_tsum hbm
      (((summable_nat_add_iff m).2 hsb).congr fun j => by rw [add_comm])
      (Summable.mul_left _ (summable_sum fun h _ => hxs h))
  -- (3.64)
  have hfin : R m * (C1 * ∑' j, b (m + j)) ≤ C1 * R m ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, γ ^ i * x h (m + i) := by
    have e : R m ^ (-((k : ℝ) + δ)) = R m * R m ^ (-((k : ℝ) + 1 + δ)) := by
      rw [show -((k : ℝ) + δ) = 1 + -((k : ℝ) + 1 + δ) by ring, Real.rpow_add (hR m),
        Real.rpow_one]
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (mul_nonneg (hR m).le hC10)
    linarith
  exact hfin

/-- **Steps 1–2 of the proof of (3.47), and (3.61), (3.63), (3.64)**. Along `r_j = r₀ θ^{-j}`, with
`p_j = P_j` the minimizers in `E_{k+1}(r_j)`: (3.51) at `r_{j+1}`, the triangle inequality
`r_j^{-(k+1)} ‖u‖ ≤ E_{k+1}(r_j) + r_j^{-(k+1)} ‖p_j‖` and (3.55) (`c r₀^{-δ} ≤ ¼`) give (3.56);
(3.57)–(3.60) follow by `iteration_356_360` with (3.58) from `u ∈ A_k` (`hu2`, (3.54)) and the
smallness (3.59) (`8cC Σ_j r_j^{-δ} ≤ 1`) (`step_356`, `step_2_increment`, `steps_354_358`). Then
`Ẽ_k(r_m) = r_m^{-k} ‖u - π_k p_m‖ ≤ r_m E_{k+1}(r_m) + r_m |∇^{k+1} p_m| ≤ C₁ r_m Σ_{j ≥ m}
r_j^{-(k+1+δ)} ‖π_k p_j‖` (3.61), and by (3.63) this is at most `C₁ r_m^{-(k+δ)} ω(m)` (3.64)
(`step_361`, `step_363_364`). -/
theorem steps_12_347 {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} {θ C₅ δ X r₀ C27 c C C1 : ℝ}
    {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X)
    (hXr : X ≤ r₀) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q))
    (hc : c = C₅ * θ ^ (-((k : ℝ) + 1)))
    (hC : C = C27 * (1 + Real.sqrt ((θ⁻¹) ^ d) * θ ^ (-((k : ℝ) + 1))))
    (hC1 : C1 = 4 * c + 8 * c * C)
    (hS1 : c * r₀ ^ (-δ) ≤ 1 / 4) (hS2 : 8 * c * C * (r₀ ^ (-δ) / (1 - θ ^ δ)) ≤ 1)
    (H50 : ∀ r : ℝ, X ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness A (k + 1) v (θ * r) ≤
        1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * harmonicFlatness A (k + 1) v r +
          C₅ * r ^ (-δ) * scalarRms volume (ball 0 r) v)
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r) u) atTop (𝓝 0))
    {P : ℕ → MvPolynomial (Fin d) ℝ} (hPdeg : ∀ j, (P j).totalDegree ≤ k + 1)
    (hPmin : ∀ j, scalarRms volume (ball 0 (r₀ / θ ^ j))
      (fun x => u x - MvPolynomial.eval x (P j)) = harmonicFlatness A (k + 1) u (r₀ / θ ^ j)) :
    ∃ B : ℝ, (∀ h j, scalarRms volume (ball 0 (r₀ / θ ^ j))
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤
          B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) ∧
      ∀ m, (r₀ / θ ^ m) ^ (-(k : ℝ)) * scalarRms volume (ball 0 (r₀ / θ ^ m))
        (fun x => u x - MvPolynomial.eval x (truncPoly k (P m))) ≤
      C1 * (r₀ / θ ^ m) ^ (-((k : ℝ) + δ)) * ∑ h ∈ Finset.range (k + 1), ∑' i,
        (θ ^ ((k : ℝ) + 1 + δ)) ^ i * scalarRms volume (ball 0 (r₀ / θ ^ (m + i)))
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (m + i)))) := by
  have hr₀ : 0 < r₀ := by linarith
  set R : ℕ → ℝ := fun j => r₀ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set κ := Real.sqrt ((θ⁻¹) ^ d) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hθn : 0 ≤ θ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hθ0.le _
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hC₅ hθn
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg hC27 (by have := mul_nonneg hκ0 hθn; linarith)
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  -- the quantities
  set F : ℕ → ℝ := fun j => harmonicFlatness A (k + 1) u (R j) with hF
  set U : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) u with hU
  set nP : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j)) (fun x => MvPolynomial.eval x (P j))
    with hnP
  set E : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1)) * F j with hE
  set aq : ℕ → ℝ := fun j => scalarRms volume (ball 0 1)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) with haq
  have hF0 : ∀ j, 0 ≤ F j := fun j => harmonicFlatness_nonneg _ _ _ _
  have hFU : ∀ j, F j ≤ U j := fun j => by
    have := harmonicFlatness_le (A := A) (k := k + 1) u (R j) (zero_mem_harmonicPolys A (k + 1))
    simpa using this
  have hnPU : ∀ j, nP j ≤ U j + F j := fun j => by
    have h := scalarRms_le_add_of_sub (hmemu j) (memLp_eval_ball (P j) (R j))
    simp only [hF, hnP, hU] at h ⊢
    rw [← hPmin j]; exact h
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  -- (3.54) along the radii, (3.58), and the bound on the homogeneous parts
  obtain ⟨B0, hB00, hB0j', h358', hxB⟩ :=
    steps_354_358 hθ0 hθ1 hr₀ hC27 h27 hsol hu2 hPdeg hPmin
  have hB0j : ∀ j, R j ^ (-((k : ℝ) + 1)) * U j ≤ B0 := hB0j'
  have h358 : Tendsto aq atTop (𝓝 0) := h358'
  have hEU : ∀ j, E j ≤ R j ^ (-((k : ℝ) + 1)) * U j := fun j =>
    mul_le_mul_of_nonneg_left (hFU j) (hwR _ j)
  have hE0 : ∀ j, 0 ≤ E j := fun j => mul_nonneg (hwR _ j) (hF0 j)
  have hnP2 : ∀ j, R j ^ (-((k : ℝ) + 1)) * nP j ≤ 2 * (R j ^ (-((k : ℝ) + 1)) * U j) := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hnPU j) (hwR (-((k : ℝ) + 1)) j)
    have h2 := mul_le_mul_of_nonneg_left (hFU j) (hwR (-((k : ℝ) + 1)) j)
    rw [mul_add] at h1
    linarith
  -- the part of degree `k + 1`, by (3.25)
  have htopR : ∀ j, scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j))) =
        R j ^ (k + 1) * aq j := fun j => scalarRms_ball_homogeneousComponent (k + 1) _ (hR j)
  have h25 : ∀ j, ∀ h ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) ≤ C27 * nP j :=
    fun j h hh => (Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m (P j))))
      (fun i _ => scalarRms_nonneg _ _) hh).trans (h27 (P j) (hPdeg j) _ (hR j))
  have hRk1 : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (k + 1) = 1 := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR j)]; push_cast; simp
  have haq0 : ∀ j, 0 ≤ aq j := fun j => scalarRms_nonneg _ _
  -- (3.56)
  set a' : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nP j with ha'
  have hRkd : ∀ j, R j ^ (-((k : ℝ) + 1)) * R j ^ (-δ) = R j ^ (-((k : ℝ) + 1 + δ)) := fun j => by
    rw [← Real.rpow_add (hR j)]; congr 1; ring
  have h356 : ∀ j, E j ≤ 1 / 2 * E (j + 1) + c * a' (j + 1) :=
    step_356 hθ0 hθ1 hC₅ hδ0 hδ1 hX1 hXr hc hS1 H50 hsol hPmin
  -- the increments of the parts of degree `k + 1` (Step 2)
  have hinc : ∀ j, |aq j - aq (j + 1)| ≤ C * (E j + E (j + 1)) :=
    step_2_increment hθ0 hθ1 hr₀ hC27 h27 hC hsol hPdeg hPmin
  -- the data of (3.57)–(3.60)
  have hEB : ∀ j, E j ≤ B0 := fun j => (hEU j).trans (hB0j j)
  set t : ℕ → ℝ := fun j => R j ^ (-δ) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => hwR _ j
  have htj : ∀ j, t j = r₀ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₀ (-δ) j
    rw [neg_neg] at h
    exact h
  have hst : Summable t :=
    ((summable_geometric_of_lt_one hτ0.le hτ1).mul_left (r₀ ^ (-δ))).congr fun j => (htj j).symm
  have hT : ∑' j, t j ≤ r₀ ^ (-δ) / (1 - τ) := le_of_eq (by
    rw [tsum_congr htj, tsum_mul_left, tsum_geometric_of_lt_one hτ0.le hτ1]; ring)
  have hnP0 : ∀ j, 0 ≤ nP j := fun j => scalarRms_nonneg _ _
  have ha'0 : ∀ j, 0 ≤ a' j := fun j => mul_nonneg (hwR _ j) (hnP0 j)
  have ha'le : ∀ j, a' j ≤ t j * (2 * B0) := fun j => by
    have e : a' j = t j * (R j ^ (-((k : ℝ) + 1)) * nP j) := by
      simp only [ha', ht]; rw [← hRkd]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hnP2 j).trans (by linarith [hB0j j])) (ht0 j)
  have hsa : Summable a' := Summable.of_nonneg_of_le ha'0 ha'le (hst.mul_right _)
  set nT : ℕ → ℝ := fun j => scalarRms volume (ball 0 (R j))
    (fun x => MvPolynomial.eval x (truncPoly k (P j))) with hnT
  set b : ℕ → ℝ := fun j => R j ^ (-((k : ℝ) + 1 + δ)) * nT j with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => mul_nonneg (hwR _ j) (scalarRms_nonneg _ _)
  have hsplitP : ∀ j, nP j ≤ nT j + R j ^ (k + 1) * aq j := fun j => by
    have e : (fun x => MvPolynomial.eval x (P j)) = fun x =>
        MvPolynomial.eval x (truncPoly k (P j)) +
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) (P j)) :=
      funext fun x => eval_eq_truncPoly_add (hPdeg j) x
    have h := scalarRms_add_le (U := ball (0 : Vec d) (R j))
      (memLp_eval_ball (truncPoly k (P j)) (R j))
      (memLp_eval_ball (MvPolynomial.homogeneousComponent (k + 1) (P j)) (R j))
    rw [htopR, ← e] at h
    exact h
  have hRd : ∀ j, R j ^ (-((k : ℝ) + 1 + δ)) * R j ^ (k + 1) = t j := fun j => by
    rw [← hRkd, mul_comm (R j ^ (-((k : ℝ) + 1))), mul_assoc, hRk1, mul_one]
  have hsplit : ∀ j, a' j ≤ b j + t j * aq j := fun j => by
    have h := mul_le_mul_of_nonneg_left (hsplitP j) (hwR (-((k : ℝ) + 1 + δ)) j)
    rw [mul_add, ← mul_assoc, hRd] at h
    exact h
  have hnTle : ∀ j, nT j ≤ ((k : ℝ) + 1) * C27 * nP j := fun j =>
    (scalarRms_truncPoly_le_sum k (P j) (R j)).trans
      ((Finset.sum_le_sum fun h hh => h25 j h (by
        have := Finset.mem_range.1 hh; exact Finset.mem_range.2 (by omega))).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)))
  have hble : ∀ j, b j ≤ ((k : ℝ) + 1) * C27 * a' j := fun j => by
    have h := mul_le_mul_of_nonneg_left (hnTle j) (hwR (-((k : ℝ) + 1 + δ)) j)
    simp only [ha', hb]
    linarith
  have hsb : Summable b := Summable.of_nonneg_of_le hb0 hble (hsa.mul_left _)
  have h359 : 4 * c * C * (r₀ ^ (-δ) / (1 - τ)) ≤ 1 / 2 := by linarith
  have key := fun m => iteration_356_360 (E := E) (a := a') (b := b) (aq := aq) (t := t)
    hE0 hEB ha'0 hb0 haq0 ht0 hc0 hC0 hsa hsb hst hT h356 hsplit hinc h358 h359 m
  refine ⟨2 * C27 * B0, hxB, fun m => ?_⟩
  obtain ⟨hsE, haqm, hEm⟩ := key m
  -- (3.61): `Ẽ_k(r_m) ≤ r_m E_{k+1}(r_m) + r_m |∇^{k+1} p_m| ≤ C₁ r_m Σ_{j ≥ m} b_j`
  have hEt1 : scalarRms volume (ball 0 (R m))
      (fun x => u x - MvPolynomial.eval x (truncPoly k (P m))) ≤ F m + R m ^ (k + 1) * aq m :=
    step_361 (hmemu m) (hPdeg m) (hPmin m) (hR m)
  have hRk : R m ^ (-(k : ℝ)) = R m * R m ^ (-((k : ℝ) + 1)) := by
    rw [show -(k : ℝ) = 1 + -((k : ℝ) + 1) by ring, Real.rpow_add (hR m), Real.rpow_one]
  have hEm1 : E m ≤ ∑' j, E (m + j) := by
    have hsEm : Summable fun j => E (m + j) :=
      ((summable_nat_add_iff m).2 hsE).congr fun j => by rw [add_comm]
    have h := hsEm.le_tsum 0 (fun j _ => hE0 _)
    rwa [add_zero] at h
  have hEt2 : R m ^ (-(k : ℝ)) * scalarRms volume (ball 0 (R m))
      (fun x => u x - MvPolynomial.eval x (truncPoly k (P m))) ≤
      R m * (C1 * ∑' j, b (m + j)) := by
    have h := mul_le_mul_of_nonneg_left hEt1 (hwR (-(k : ℝ)) m)
    have e : R m ^ (-(k : ℝ)) * (F m + R m ^ (k + 1) * aq m) = R m * (E m + aq m) := by
      rw [hRk]; simp only [hE]
      rw [show R m * R m ^ (-((k : ℝ) + 1)) * (F m + R m ^ (k + 1) * aq m) =
        R m * (R m ^ (-((k : ℝ) + 1)) * F m + (R m ^ (-((k : ℝ) + 1)) * R m ^ (k + 1)) * aq m)
        by ring, hRk1, one_mul]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (hR m).le)
    rw [hC1]
    linarith
  -- (3.63)–(3.64)
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  exact hEt2.trans (step_363_364 hθ0 hθ1 hδ0 hr₀ hC10 hxB hsb m)

/-- **(3.62)**: along `r_j = r₁ θ^{-j}`, with `Ẽ_k(r_j) = r_j^{-k} ‖u - π_k p_j‖_{L̲²(B_{r_j})}`,
the increment `‖π_k(p_j - p_{j+1})‖_{L̲²(B_{r_j})} ≤ r_j^k (Ẽ_k(r_j) + θ^{-k} κ Ẽ_k(r_{j+1}))`
(triangle inequality), and by (3.25) (`h27`) the same bound, with `C₂ = C (1 + κ θ^{-k})`, for
every homogeneous part of degree `h ≤ k`. -/
theorem increment_362 {Λ : ℝ} {a : CoefficientField d Λ} {θ r₁ C27 : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₁ : 0 < r₁) (hC27 : 0 ≤ C27)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      ∑ m ∈ Finset.range (k + 1 + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C27 * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q))
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    {P : ℕ → MvPolynomial (Fin d) ℝ} :
    ∀ h ≤ k, ∀ j, scalarRms volume (ball 0 (r₁ / θ ^ j)) (fun x =>
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j)) -
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (j + 1)))) ≤
      C27 * (1 + Real.sqrt ((θ⁻¹) ^ d) * θ ^ (-(k : ℝ))) * (r₁ / θ ^ j) ^ (k : ℝ) *
        ((r₁ / θ ^ j) ^ (-(k : ℝ)) * scalarRms volume (ball 0 (r₁ / θ ^ j))
            (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) +
          (r₁ / θ ^ (j + 1)) ^ (-(k : ℝ)) * scalarRms volume (ball 0 (r₁ / θ ^ (j + 1)))
            (fun x => u x - MvPolynomial.eval x (truncPoly k (P (j + 1))))) := by
  set κ := Real.sqrt ((θ⁻¹) ^ d) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  set C2 := C27 * (1 + κ * θ ^ (-(k : ℝ))) with hC2
  have hθn : ∀ s : ℝ, 0 ≤ θ ^ s := fun s => Real.rpow_nonneg hθ0.le s
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hratio : ∀ j, R (j + 1) / R j = θ⁻¹ := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hRk1 : ∀ j, R (j + 1) ^ (k : ℝ) = R j ^ (k : ℝ) * θ ^ (-(k : ℝ)) := fun j => by
    have h := radius_rpow hθ0 (hR j) (k : ℝ) 1
    rw [pow_one, pow_one] at h
    rw [← h]; congr 1; simp only [hRdef]; rw [pow_succ, div_div]
  have hRkk : ∀ j, R j ^ (k : ℝ) * R j ^ (-(k : ℝ)) = 1 := fun j => by
    rw [← Real.rpow_add (hR j)]; simp
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (ball 0 (R j))
    (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) with hEt
  have hEt0 : ∀ j, 0 ≤ Et j := fun j => mul_nonneg (hwR _ j) (scalarRms_nonneg _ _)
  have hEtR : ∀ j, scalarRms volume (ball 0 (R j))
      (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) = R j ^ (k : ℝ) * Et j := fun j => by
    simp only [hEt]; rw [← mul_assoc, hRkk, one_mul]
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  -- the increments of `π_k p_j`
  have hD : ∀ j, scalarRms volume (ball 0 (R j)) (fun x =>
      MvPolynomial.eval x (truncPoly k (P j) - truncPoly k (P (j + 1)))) ≤
        (1 + κ * θ ^ (-(k : ℝ))) * R j ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro j
    have h1 : scalarRms volume (ball 0 (R j))
        (fun x => u x - MvPolynomial.eval x (truncPoly k (P (j + 1)))) ≤
        κ * scalarRms volume (ball 0 (R (j + 1)))
          (fun x => u x - MvPolynomial.eval x (truncPoly k (P (j + 1)))) := by
      have h := scalarRms_ball_le
        (f := fun x => u x - MvPolynomial.eval x (truncPoly k (P (j + 1))))
        (hR j) (hrmono j) ((hmemu (j + 1)).sub (memLp_eval_ball _ _))
      rwa [hratio j, ← hκ] at h
    have h2 : scalarRms volume (ball 0 (R j)) (fun x =>
        MvPolynomial.eval x (truncPoly k (P j) - truncPoly k (P (j + 1)))) ≤
        scalarRms volume (ball 0 (R j))
          (fun x => u x - MvPolynomial.eval x (truncPoly k (P (j + 1)))) +
        scalarRms volume (ball 0 (R j))
          (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) := by
      calc _ = scalarRms volume (ball 0 (R j)) (fun x =>
            (u x - MvPolynomial.eval x (truncPoly k (P (j + 1)))) -
              (u x - MvPolynomial.eval x (truncPoly k (P j)))) := by
            congr 1; funext x; rw [map_sub]; ring
        _ ≤ _ := scalarRms_sub_le ((hmemu j).sub (memLp_eval_ball _ _))
            ((hmemu j).sub (memLp_eval_ball _ _))
    rw [hEtR (j + 1), hRk1 j] at h1
    rw [hEtR j] at h2
    have hp := mul_nonneg (mul_nonneg hκ0 (hθn (-(k : ℝ)))) (mul_nonneg (hwR (k : ℝ) j) (hEt0 j))
    have hq := mul_nonneg (hwR (k : ℝ) j) (hEt0 (j + 1))
    have e : (1 + κ * θ ^ (-(k : ℝ))) * R j ^ (k : ℝ) * (Et j + Et (j + 1)) =
        κ * (R j ^ (k : ℝ) * θ ^ (-(k : ℝ)) * Et (j + 1)) + R j ^ (k : ℝ) * Et j +
          (κ * θ ^ (-(k : ℝ)) * (R j ^ (k : ℝ) * Et j) + R j ^ (k : ℝ) * Et (j + 1)) := by ring
    rw [e]
    linarith
  have hDh : ∀ h ≤ k, ∀ j, scalarRms volume (ball 0 (R j)) (fun x =>
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j)) -
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (j + 1)))) ≤
        C2 * R j ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro h hh j
    set D := truncPoly k (P j) - truncPoly k (P (j + 1))
    have hDdeg : D.totalDegree ≤ k + 1 :=
      ((MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_truncPoly k _) (totalDegree_truncPoly k _))).trans (Nat.le_succ k)
    have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 (R j))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m D)))
      (fun i _ => scalarRms_nonneg _ _) (Finset.mem_range.2 (by omega : h < k + 1 + 1))
    have e : (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h D)) = fun x =>
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j)) -
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (j + 1))) := by
      funext x
      simp only [D, map_sub, homogeneousComponent_truncPoly hh]
    beta_reduce at hsingle
    rw [e] at hsingle
    refine (hsingle.trans (h27 D hDdeg _ (hR j))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hD j) hC27).trans (le_of_eq ?_)
    simp only [hC2]; ring
  exact hDh

/-- **(3.71)**: with `q ∈ Ā_k` homogeneous of degree `k`, the bounds (3.69)
`Ẽ_k(r_m) ≤ K r_m^{-δ}`, `‖(π_h - π_{h-1}) p_m‖ ≤ K r_m^{k-δ}` (`h < k`) and the Cauchy tail
`‖π_k p_m - π_{k-1} p_m - q‖_{L̲²(B_1)} ≤ C_l L r₁^{-δ} θ^{δm} / (1 - θ^δ)` of (3.70), splitting
`u - q = (u - π_k p_m) + π_{k-1} p_m + ((π_k - π_{k-1}) p_m - q)` gives
`‖u - q‖_{L̲²(B_{r_m})} ≤ M r_m^{k-δ}` along `r_m = r₁ θ^{-m}`. -/
theorem step_371 {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} {θ δ r₁ K Cl L : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hr₁ : 0 < r₁)
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hqV : ∀ j, (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P j))) ∈
      homogeneousHarmonic A k)
    {q : Vec d → ℝ} (hq : q ∈ homogeneousHarmonic A k)
    (hKb' : ∀ m, (r₁ / θ ^ m) ^ (-(k : ℝ)) * scalarRms volume (ball 0 (r₁ / θ ^ m))
        (fun x => u x - MvPolynomial.eval x (truncPoly k (P m))) ≤ K * (r₁ / θ ^ m) ^ (-δ) ∧
      ∀ h < k, scalarRms volume (ball 0 (r₁ / θ ^ m))
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P m))) ≤
          K * (r₁ / θ ^ m) ^ ((k : ℝ) - δ))
    (hql : ∀ m, scalarRms volume (ball 0 1) (fun x =>
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P m)) - q x) ≤
      Cl * (L * r₁ ^ (-δ) * (θ ^ δ) ^ m / (1 - θ ^ δ))) (m : ℕ) :
    scalarRms volume (ball 0 (r₁ / θ ^ m)) (fun x => u x - q x) ≤
      (K + k * K + Cl * (L / (1 - θ ^ δ))) * (r₁ / θ ^ m) ^ ((k : ℝ) - δ) := by
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  set τ := θ ^ δ with hτ
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  have hRkk : ∀ j, R j ^ (k : ℝ) * R j ^ (-(k : ℝ)) = 1 := fun j => by
    rw [← Real.rpow_add (hR j)]; simp
  have hRδ : ∀ j, R j ^ (-δ) = r₁ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₁ (-δ) j
    rw [neg_neg] at h
    exact h
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (ball 0 (R j))
    (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) with hEt
  have hEtR : ∀ j, scalarRms volume (ball 0 (R j))
      (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) = R j ^ (k : ℝ) * Et j := fun j => by
    simp only [hEt]; rw [← mul_assoc, hRkk, one_mul]
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec d) (R j))) := fun j =>
    (hsol _ (hR j)).1
  have hKb : ∀ m, Et m ≤ K * R m ^ (-δ) ∧ ∀ h < k, scalarRms volume (ball 0 (R m))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P m))) ≤
        K * R m ^ ((k : ℝ) - δ) := hKb'
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have esplit : (fun x => u x - q x) = fun x =>
      ((u x - MvPolynomial.eval x (truncPoly k (P m))) +
        MvPolynomial.eval x (truncPoly (k - 1) (P m))) +
      (MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P m)) - q x) := by
    funext x
    rw [eval_truncPoly, eval_truncPoly, hk1, Finset.sum_range_succ]
    ring
  have hmq : MemLp q 2 (volume.restrict (ball (0 : Vec d) (R m))) :=
    memLp_of_mem_homogeneousHarmonic hq _
  have hT1 := scalarRms_add_le (U := ball (0 : Vec d) (R m))
    (f := fun x => u x - MvPolynomial.eval x (truncPoly k (P m)))
    (g := fun x => MvPolynomial.eval x (truncPoly (k - 1) (P m)))
    ((hmemu m).sub (memLp_eval_ball _ _)) (memLp_eval_ball _ _)
  have hT2 := scalarRms_add_le (U := ball (0 : Vec d) (R m))
    (f := fun x => (u x - MvPolynomial.eval x (truncPoly k (P m))) +
        MvPolynomial.eval x (truncPoly (k - 1) (P m)))
    (g := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P m)) - q x)
    (((hmemu m).sub (memLp_eval_ball _ _)).add (memLp_eval_ball _ _))
    ((memLp_eval_ball _ _).sub hmq)
  have hRkδ : R m ^ (k : ℝ) * R m ^ (-δ) = R m ^ ((k : ℝ) - δ) := by
    rw [← Real.rpow_add (hR m)]; ring_nf
  -- the three terms
  have hA1 : scalarRms volume (ball 0 (R m))
      (fun x => u x - MvPolynomial.eval x (truncPoly k (P m))) ≤ K * R m ^ ((k : ℝ) - δ) := by
    rw [hEtR m, ← hRkδ]
    have := mul_le_mul_of_nonneg_left (hKb m).1 (hwR (k : ℝ) m)
    linarith
  have hA2 : scalarRms volume (ball 0 (R m))
      (fun x => MvPolynomial.eval x (truncPoly (k - 1) (P m))) ≤ k * K * R m ^ ((k : ℝ) - δ) := by
    refine (scalarRms_truncPoly_le_sum (k - 1) (P m) (R m)).trans ?_
    rw [hk1]
    refine (Finset.sum_le_sum fun h hh => (hKb m).2 h (Finset.mem_range.1 hh)).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hA3 : scalarRms volume (ball 0 (R m))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P m)) - q x) ≤
      Cl * (L / (1 - τ)) * R m ^ ((k : ℝ) - δ) := by
    have hV := Submodule.sub_mem _ (hqV m) hq
    have hsc := scalarRms_ball_homogeneous (k := k)
      (q := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P m)) - q x)
      (fun t _ x => homogeneousHarmonic_smul hV t x) (r := 1) (hR m)
    rw [mul_one] at hsc
    rw [hsc, ← Real.rpow_natCast, ← hRkδ, hRδ m]
    have h := mul_le_mul_of_nonneg_left (hql m) (hwR (k : ℝ) m)
    have h1τ : 0 < 1 - τ := by linarith
    refine h.trans (le_of_eq ?_)
    field_simp
  change scalarRms volume (ball 0 (R m)) _ ≤ _ * R m ^ ((k : ℝ) - δ)
  rw [esplit]
  have := hT2.trans (add_le_add hT1 le_rfl)
  linarith

/-- **Steps 1–3 of the proof of (3.47)**: for `u ∈ A_k` (`k ≥ 1`), there are
`q ∈ Ā_k` homogeneous of degree `k`, a radius `r₁ ≥ r₀` and `M` with
`‖u - q‖_{B_{r_j}} ≤ M r_j^{k-δ}` along `r_j = r₁ θ^{-j}`. With the minimizers `p_j` of
`E_{k+1}(r_j)` (`exists_eq_harmonicFlatness`), Steps 1–2 are `steps_12_347`; (3.62) and the
increment `‖π_k(p_{j+1} - p_j)‖_{B_{r_j}} ≤ r_j^k (Ẽ_k(r_j) + θ^{-k} κ Ẽ_k(r_{j+1}))`
(`increment_362`) give (3.65), and the ω(m) iteration (3.65)–(3.69) is `iteration_361_369`;
(3.70)–(3.71) are the Cauchy limit of the parts of degree `k`
(`exists_limit_homogeneousHarmonic`, `step_371`). The radius `r₁` makes `r₁^{-δ}` small as in
(3.55), (3.59) and (3.67). -/
theorem exists_homogeneous_growth {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    {θ C₅ δ X r₀ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hX1 : 1 ≤ X) (hXr : X ≤ r₀)
    (H50 : ∀ r : ℝ, X ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness A (k + 1) v (θ * r) ≤
        1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * harmonicFlatness A (k + 1) v r +
          C₅ * r ^ (-δ) * scalarRms volume (ball 0 r) v)
    {u : Vec d → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u)
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r) u) atTop (𝓝 0)) :
    ∃ q ∈ homogeneousHarmonic A k, ∃ r₁ : ℝ, r₀ ≤ r₁ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      scalarRms volume (ball 0 (r₁ / θ ^ j)) (fun x => u x - q x) ≤
        M * (r₁ / θ ^ j) ^ ((k : ℝ) - δ) := by
  classical
  obtain ⟨C27, hC27, h27a⟩ := scalarRms_homogeneousComponents_zero (d := d) (k + 1)
  have h27 := fun Q hQ r hr => (h27a Q hQ r hr).2
  set κ := Real.sqrt ((θ⁻¹) ^ d) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set c := C₅ * θ ^ (-((k : ℝ) + 1)) with hc
  set C := C27 * (1 + κ * θ ^ (-((k : ℝ) + 1))) with hC
  set C1 := 4 * c + 8 * c * C with hC1
  set C2 := C27 * (1 + κ * θ ^ (-(k : ℝ))) with hC2
  have hθn : ∀ s : ℝ, 0 ≤ θ ^ s := fun s => Real.rpow_nonneg hθ0.le s
  have hc0 : 0 ≤ c := mul_nonneg hC₅ (hθn _)
  have hC0 : 0 ≤ C := mul_nonneg hC27 (by have := mul_nonneg hκ0 (hθn (-((k : ℝ) + 1))); linarith)
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := mul_nonneg hC27 (by have := mul_nonneg hκ0 (hθn (-(k : ℝ))); linarith)
  -- the radius `r₁`: smallness of `r₁^{-δ}` in (3.55), (3.59), (3.67)
  have hlim : ∀ L : ℝ, Tendsto (fun r : ℝ => L * r ^ (-δ)) atTop (𝓝 0) := fun L => by
    simpa using (tendsto_rpow_neg_atTop hδ0).const_mul L
  have hev : ∀ L b : ℝ, 0 < b → ∀ᶠ r : ℝ in atTop, L * r ^ (-δ) ≤ b := fun L b hb =>
    (hlim L).eventually (eventually_le_nhds hb)
  obtain ⟨r₁, hr₁r, hS1, hS2, hS3⟩ := ((eventually_ge_atTop r₀).and
    ((hev c (1 / 4) (by norm_num)).and
    ((hev (8 * c * C / (1 - τ)) 1 one_pos).and
      (hev (((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - τ))) 1 one_pos)))).exists
  have hS2' : 8 * c * C * (r₁ ^ (-δ) / (1 - τ)) ≤ 1 := by
    have e : 8 * c * C * (r₁ ^ (-δ) / (1 - τ)) = 8 * c * C / (1 - τ) * r₁ ^ (-δ) := by ring
    rw [e]; exact hS2
  have hXr₁ : X ≤ r₁ := hXr.trans hr₁r
  have hr₁ : 0 < r₁ := by linarith
  set R : ℕ → ℝ := fun j => r₁ / θ ^ j with hRdef
  have hR : ∀ j, 0 < R j := fun j => div_pos hr₁ (pow_pos hθ0 j)
  have hwR : ∀ (s : ℝ) j, 0 ≤ R j ^ s := fun s j => Real.rpow_nonneg (hR j).le s
  have hsucc : ∀ j, θ * R (j + 1) = R j := fun j => by
    simp only [hRdef]; rw [pow_succ]; field_simp
  have hrmono : ∀ j, R j ≤ R (j + 1) := fun j => by
    rw [← hsucc j]; nlinarith [hR (j + 1)]
  have hRδ : ∀ j, R j ^ (-δ) = r₁ ^ (-δ) * τ ^ j := fun j => by
    have h := radius_rpow hθ0 hr₁ (-δ) j
    rw [neg_neg] at h
    exact h
  -- the minimizers `p_j` of `E_{k+1}(r_j)`
  have hex : ∀ j, ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k + 1 ∧
      (fun x => MvPolynomial.eval x P) ∈ harmonicPolys A (k + 1) ∧
      scalarRms volume (ball 0 (r₁ / θ ^ j)) (fun x => u x - MvPolynomial.eval x P) =
        harmonicFlatness A (k + 1) u (r₁ / θ ^ j) := fun j => by
    obtain ⟨p, hp, hpe⟩ := exists_eq_harmonicFlatness A (k + 1) (hsol _ (hR j)).1
    obtain ⟨P, hP, hPe⟩ := hp.1
    have e : p = fun x => MvPolynomial.eval x P := funext hPe
    subst e
    exact ⟨P, hP, hp, hpe⟩
  choose P hPdeg hPharm hPmin using hex
  -- Steps 1–2: (3.64)
  obtain ⟨B, hxB, h364⟩ := steps_12_347 (A := A) (C27 := C27) (c := c) (C := C) (C1 := C1)
    hθ0 hθ1 hC₅ hδ0 hδ1.le hX1 hXr₁ hC27 h27 rfl rfl rfl hS1 hS2' H50 hsol hu2 hPdeg hPmin
  set x : ℕ → ℕ → ℝ := fun h j => scalarRms volume (ball 0 (r₁ / θ ^ j))
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j))) with hx
  have hx0 : ∀ h j, 0 ≤ x h j := fun h j => scalarRms_nonneg _ _
  set Et : ℕ → ℝ := fun j => R j ^ (-(k : ℝ)) * scalarRms volume (ball 0 (R j))
    (fun x => u x - MvPolynomial.eval x (truncPoly k (P j))) with hEt
  have hEt0 : ∀ j, 0 ≤ Et j := fun j => mul_nonneg (hwR _ j) (scalarRms_nonneg _ _)
  -- the increments of `π_k p_j`, (3.62)
  have hDh : ∀ h ≤ k, ∀ j, scalarRms volume (ball 0 (R j)) (fun x =>
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P j)) -
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (j + 1)))) ≤
        C2 * R j ^ (k : ℝ) * (Et j + Et (j + 1)) :=
    increment_362 (P := P) hθ0 hθ1 hr₁ hC27 h27 hsol
  -- (3.62), (3.65)
  have hw : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x h (j + 1) ≤
      x h j + C2 * (r₁ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1)) := by
    intro h hh j
    have hh' : h ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    have e : θ ^ h * x h (j + 1) = scalarRms volume (ball 0 (R j))
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent h (P (j + 1)))) := by
      change θ ^ h * scalarRms volume (ball 0 (R (j + 1))) _ = _
      rw [scalarRms_ball_homogeneousComponent h _ (hR (j + 1)),
        scalarRms_ball_homogeneousComponent h _ (hR j), ← hsucc j, mul_pow, mul_assoc]
    rw [e]
    have h1 := scalarRms_le_add_of_sub (U := ball (0 : Vec d) (R j))
      (memLp_eval_ball (MvPolynomial.homogeneousComponent h (P j)) (R j))
      (memLp_eval_ball (MvPolynomial.homogeneousComponent h (P (j + 1))) (R j))
    exact h1.trans (add_le_add le_rfl (hDh h hh' j))
  -- the ω(m) iteration (3.65)–(3.69)
  have hsmall : ((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ)) *
      r₁ ^ (-δ) ≤ 1 := hS3
  obtain ⟨K, hK, hKb⟩ := iteration_361_369 (x := x) (Et := Et) hk hθ0 hθ1 hδ0 hδ1 hr₁ hC10 hC20
    hx0 hxB hEt0 h364 hw hsmall
  -- (3.70)–(3.71): the parts of degree `k` converge
  have hqV : ∀ j, (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P j))) ∈
      homogeneousHarmonic A k := fun j =>
    ⟨homogeneousComponent_mem_harmonicPolys (hPharm j) (hPdeg j) (fun x => rfl) k,
      MvPolynomial.homogeneousComponent k (P j), MvPolynomial.homogeneousComponent_mem k (P j),
      fun x => rfl⟩
  have hinc : ∀ j, scalarRms volume (ball 0 1) (fun x =>
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P j)) -
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P (j + 1)))) ≤
      (2 * C2 * K * r₁ ^ (-δ)) * τ ^ j := by
    intro j
    have hV := Submodule.sub_mem _ (hqV j) (hqV (j + 1))
    have hsc := scalarRms_ball_homogeneous (k := k)
      (q := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P j)) -
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P (j + 1))))
      (fun t _ x => homogeneousHarmonic_smul hV t x) (r := 1) (hR j)
    rw [mul_one] at hsc
    have h1 := hDh k le_rfl j
    rw [hsc, ← Real.rpow_natCast] at h1
    have hRpos := Real.rpow_pos_of_pos (hR j) (k : ℝ)
    have h2 : C2 * (Et j + Et (j + 1)) ≤ 2 * C2 * K * r₁ ^ (-δ) * τ ^ j := by
      have hE1 := (hKb j).1
      have hE2 := (hKb (j + 1)).1
      have hm : R (j + 1) ^ (-δ) ≤ R j ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (hR j) (hrmono j) (by linarith)
      have hm' := mul_le_mul_of_nonneg_left hm hK
      have := mul_le_mul_of_nonneg_left
        (show Et j + Et (j + 1) ≤ 2 * (K * R j ^ (-δ)) by
          change Et j ≤ K * R j ^ (-δ) at hE1
          change Et (j + 1) ≤ K * R (j + 1) ^ (-δ) at hE2
          linarith) hC20
      rw [hRδ j] at this
      linarith
    have h3 : R j ^ (k : ℝ) * scalarRms volume (ball 0 1) (fun x =>
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P j)) -
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent k (P (j + 1)))) ≤
        R j ^ (k : ℝ) * (C2 * (Et j + Et (j + 1))) := by
      refine h1.trans (le_of_eq ?_); ring
    exact (le_of_mul_le_mul_left h3 hRpos).trans h2
  obtain ⟨Cl, hCl, q, hq, hql⟩ := exists_limit_homogeneousHarmonic A k hqV hτ1 hinc
  -- (3.71)
  refine ⟨q, hq, r₁, hr₁r, K + k * K + Cl * (2 * C2 * K / (1 - τ)), by positivity, fun m => ?_⟩
  exact step_371 (L := 2 * C2 * K) hk hθ0 hθ1 hδ0 hr₁ hsol hqV hq hKb hql m

end QSH
