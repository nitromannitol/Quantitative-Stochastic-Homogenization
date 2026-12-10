import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthFlatness
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate

/-!
# (8.31): the growth space `A_k(Q_∞)` lies in `Ā_k`, for a constant matrix

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, (8.31) and Exercise 8.10 (AKM.txt 19642-19735), the inclusion used in Section 8.4
(plan row N5): for a constant symmetric matrix `A` with `1 ≤ A ≤ Λ`, every `u ∈ A_k(Q_∞)`
(`caloricGrowthSpace` of the constant field `A`) agrees almost everywhere on `Q_∞` with an
`A`-caloric polynomial of parabolic degree at most `k` (`exists_caloricPoly_ae_of_mem_caloricGrowthSpace`).

The route is the one of Exercise 8.10 (AKM 19722-19735: "Show that (8.31) is a consequence of
(8.30). Show moreover that ... (8.33) ... Hint: Prove the second statement first."), with the
second statement, (8.33), proved for every `k` (`caloricPolyApproximation_unconditional`):

* on a fixed `Q_s`, (8.33) on `Q_R` gives `p_R ∈ Ā_k` with
  `‖u - p_R‖_{L^∞(Q_s)} ≤ C (s/R)^{k+1} ‖u‖_{L̲²(Q_R)} = C s^{k+1} R^{-(k+1)} ‖u‖_{L̲²(Q_R)}`, which
  tends to `0` as `R → ∞` by the growth condition (`exists_caloricPoly_scalarRms_lt`);
* the polynomials of parabolic degree at most `k` form a finite-dimensional space, so their image in
  `L²(Q_s)` is closed and `u` is one of them almost everywhere on `Q_s`
  (`exists_caloricPoly_ae_of_forall_scalarRms_lt`; the step "passing to the limit" that the
  exercise leaves to the reader);
* two polynomials that agree almost everywhere on `Q_1` are equal
  (`eq_zero_of_ae_evalSpaceTime_eq_zero`), so the polynomial does not depend on `s`, and the
  cylinders `Q_{n+1}` cover `Q_∞`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Polynomials in `L²(Q_s)` -/

section Closure

private theorem ball_subset_ball_cg {r R : ℝ} (h : r ≤ R) :
    ball (0 : Vec d) r ⊆ ball (0 : Vec d) R :=
  fun x (hx : euclideanNorm (x - 0) < r) =>
    (show euclideanNorm (x - 0) < R from lt_of_lt_of_le hx h)

private theorem eLpNorm_two_eq_sqrt_mul_scalarRms_cg {S : Set (Vec d × ℝ)}
    (hS0 : 0 < volume.real S) {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict S)) :
    eLpNorm f 2 (volume.restrict S) =
      ENNReal.ofReal (Real.sqrt (volume.real S) * scalarRms volume S f) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have e1 : (fun a => ‖f a‖ ^ (ENNReal.toReal 2)) = fun a => f a ^ 2 := by
    funext a
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [e1, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, ← Real.sqrt_mul hS0.le, ← mul_assoc,
    mul_inv_cancel₀ hS0.ne', one_mul]

private theorem exists_bound_evalSpaceTime_cg (P : MvPolynomial (Option (Fin d)) ℝ) (ρ : ℝ) :
    ∃ B : ℝ, ∀ z ∈ parabolicCylinder d ρ, ‖evalSpaceTime P z‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2) 0) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (contDiff_evalSpaceTime P (n := 0)).continuous.continuousOn
  exact ⟨B, fun z hz => hB z ⟨ball_subset_metric_closedBall 0 ρ hz.1, hz.2.1.le, hz.2.2⟩⟩

/-- **A function approximated in `L̲²(Q_s)` by caloric polynomials of parabolic degree at most `k`
is one of them almost everywhere on `Q_s`.** The polynomials of total degree at most `k` form a
finite-dimensional space; the caloric ones of parabolic degree at most `k` a subspace of it, whose
image in `L²(Q_s)` is closed. -/
theorem exists_caloricPoly_ae_of_forall_scalarRms_lt {A : Mat d} {k : ℕ} {s : ℝ} (hs : 0 < s)
    {u : Vec d × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (parabolicCylinder d s)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ p ∈ caloricPolys A k,
      scalarRms volume (parabolicCylinder d s) (fun z => u z - p z) < ε) :
    ∃ p ∈ caloricPolys A k, ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)), u z = p z := by
  classical
  set μ : Measure (Vec d × ℝ) := volume.restrict (parabolicCylinder d s) with hμdef
  have hQm : MeasurableSet (parabolicCylinder d s) :=
    (measurableSet_ball' 0 s).prod measurableSet_Ioc
  have hVpos := volume_real_parabolicCylinder_pos (d := d) hs
  have hVt : volume (parabolicCylinder d s) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hVpos
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hVt
  have hmem : ∀ P : MvPolynomial (Option (Fin d)) ℝ, MemLp (evalSpaceTime P) 2 μ := by
    intro P
    obtain ⟨B, hB⟩ := exists_bound_evalSpaceTime_cg P s
    exact MemLp.of_bound (contDiff_evalSpaceTime P (n := 0)).continuous.aestronglyMeasurable B
      (ae_restrict_of_forall_mem hQm hB)
  have hnorm : ∀ {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 μ),
      ‖hf.toLp f‖ = Real.sqrt (volume.real (parabolicCylinder d s)) *
        scalarRms volume (parabolicCylinder d s) f := fun hf => by
    rw [Lp.norm_toLp, eLpNorm_two_eq_sqrt_mul_scalarRms_cg hVpos hf,
      ENNReal.toReal_ofReal (by unfold scalarRms; positivity)]
  set W := MvPolynomial.restrictTotalDegree (Option (Fin d)) ℝ k with hWdef
  -- the map into `L²(Q_s)`
  let L : W →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun P => (hmem P.1).toLp _
      map_add' := fun P Q => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
          simp [evalSpaceTime])
      map_smul' := fun c P => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
          simp [evalSpaceTime]) }
  have hL : ∀ P : W, L P = (hmem P.1).toLp _ := fun P => rfl
  -- the caloric polynomials of parabolic degree at most `k` inside `W`
  let W₀ : Submodule ℝ W :=
    { carrier := {P | evalSpaceTime P.1 ∈ caloricPolys A k}
      add_mem' := fun {P Q} hP hQ => by
        have hP' : evalSpaceTime P.1 ∈ caloricPolys A k := hP
        have hQ' : evalSpaceTime Q.1 ∈ caloricPolys A k := hQ
        show evalSpaceTime (P.1 + Q.1) ∈ caloricPolys A k
        convert add_mem_caloricPolys hP' hQ' using 1
        funext z
        simp [evalSpaceTime]
      zero_mem' := by
        show evalSpaceTime (0 : MvPolynomial (Option (Fin d)) ℝ) ∈ caloricPolys A k
        convert zero_mem_caloricPolys A k using 1
        funext z
        simp [evalSpaceTime]
      smul_mem' := fun c {P} hP => by
        have hP' : evalSpaceTime P.1 ∈ caloricPolys A k := hP
        show evalSpaceTime (c • P.1) ∈ caloricPolys A k
        convert const_mul_mem_caloricPolys hP' c using 1
        funext z
        simp [evalSpaceTime] }
  set V := LinearMap.range (L ∘ₗ W₀.subtype) with hVdef
  have hVc : IsClosed (V : Set (Lp ℝ 2 μ)) := Submodule.closed_of_finiteDimensional V
  have hsq : 0 < Real.sqrt (volume.real (parabolicCylinder d s)) := Real.sqrt_pos.2 hVpos
  have hcl : hu.toLp u ∈ closure (V : Set (Lp ℝ 2 μ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp, hpu⟩ := happrox (ε / Real.sqrt (volume.real (parabolicCylinder d s)))
      (div_pos hε hsq)
    obtain ⟨P, hPdeg, hPp⟩ := hp.1
    have hpe : p = evalSpaceTime P := funext hPp
    subst hpe
    have hPW : P ∈ W := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_le_parabolicDegree P).trans hPdeg)
    have hP'0 : (⟨P, hPW⟩ : W) ∈ W₀ := hp
    refine ⟨L ⟨P, hPW⟩, ⟨⟨⟨P, hPW⟩, hP'0⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : MemLp (fun z => u z - evalSpaceTime P z) 2 μ := hu.sub (hmem P)
    have heq : hu.toLp u - L ⟨P, hPW⟩ = hdiff.toLp _ := by
      rw [hL, ← MemLp.toLp_sub]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => rfl)
    rw [heq, hnorm]
    have hsq' := hsq.ne'
    calc Real.sqrt (volume.real (parabolicCylinder d s)) *
          scalarRms volume (parabolicCylinder d s) (fun z => u z - evalSpaceTime P z)
        < Real.sqrt (volume.real (parabolicCylinder d s)) *
          (ε / Real.sqrt (volume.real (parabolicCylinder d s))) :=
          mul_lt_mul_of_pos_left hpu hsq
      _ = ε := by field_simp
  obtain ⟨P, hPeq⟩ := LinearMap.mem_range.1 (hVc.closure_subset hcl)
  refine ⟨evalSpaceTime P.1.1, P.2, ?_⟩
  have h1 := (hmem P.1.1).coeFn_toLp
  have hPL : (hmem P.1.1).toLp (evalSpaceTime P.1.1) = hu.toLp u := hPeq
  rw [hPL] at h1
  filter_upwards [h1, hu.coeFn_toLp] with z hz1 hz2
  rw [← hz2, hz1]

end Closure

/-! ## (8.33) at every scale -/

section Growth

/-- The normalized `L²` norm of a function bounded by `M` almost everywhere is at most `M`. -/
private theorem scalarRms_le_of_ae_abs_le {V : Set (Vec d × ℝ)} (hV : volume V ≠ ⊤)
    {f : Vec d × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ z ∂(volume.restrict V), |f z| ≤ M) :
    scalarRms volume V f ≤ M := by
  unfold scalarRms
  rw [← Real.sqrt_sq hM]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume.real V) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]
    positivity
  have hpos : 0 < volume.real V := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have hint : ∫ z in V, f z ^ 2 ≤ ∫ z in V, M ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      (integrableOn_const hV) ?_
    filter_upwards [h] with z hz
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [setIntegral_const, smul_eq_mul] at hint
  calc (volume.real V)⁻¹ * ∫ z in V, f z ^ 2 ≤ (volume.real V)⁻¹ * (volume.real V * M ^ 2) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hpos.le)
    _ = M ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **(8.33) at every scale gives approximations of `u ∈ A_k(Q_∞)` on `Q_s`**: for every `ε > 0`
there is `p ∈ Ā_k` with `‖u - p‖_{L̲²(Q_s)} < ε`. With `C` the constant of (8.33) and `R ≥ 2s`,
(8.33) on `Q_R` gives `p` with `|u - p| ≤ C (s/R)^{k+1} ‖u‖_{L̲²(Q_R)}` almost everywhere on `Q_s`,
and `(s/R)^{k+1} ‖u‖_{L̲²(Q_R)} = s^{k+1} R^{-(k+1)} ‖u‖_{L̲²(Q_R)} → 0` as `R → ∞`. -/
theorem exists_caloricPoly_scalarRms_lt {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : Mat d) (hA : A.transpose = A)
    (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) {u : Vec d × ℝ → ℝ}
    (hu : u ∈ caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k)
    {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ caloricPolys A k, scalarRms volume (parabolicCylinder d s) (fun z => u z - p z) < ε := by
  obtain ⟨hcal, hgrow⟩ := hu
  obtain ⟨C, hC, h833⟩ := caloricPolyApproximation_unconditional (d := d) hΛ k
  have hlim : Tendsto (fun R : ℝ => C * s ^ (k + 1) *
      ((R ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d R) u)) atTop (𝓝 0) := by
    have h := hgrow.const_mul (C * s ^ (k + 1))
    rwa [mul_zero] at h
  obtain ⟨R, hRε, hRs⟩ := ((tendsto_order.1 hlim).2 ε hε |>.and
    (eventually_ge_atTop (2 * s))).exists
  have hR : 0 < R := by linarith
  obtain ⟨w, hwsol, hwu⟩ := hcal R hR
  have hweak0 := isParabolicWeakSolution_of_isParabolicSolution
    (constantCoefficientField (Λ := Λ) A hA hA0 hA1) hwsol
  have hweak : PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) R)
      (Ioc (-(R ^ 2)) 0) w := hweak0
  obtain ⟨p, hp, hbound⟩ := h833 A hA (fun ξ => ⟨hA0 ξ, hA1 ξ⟩) R hR w hweak
  refine ⟨p, hp, ?_⟩
  have hsR : s ≤ R / 2 := by linarith
  have hs2 : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
  have hsub : parabolicCylinder d s ⊆ parabolicCylinder d R := fun z hz =>
    ⟨ball_subset_ball_cg (by linarith) hz.1,
      ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hwu_s : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)), w.toFun z = u z :=
    ae_restrict_of_ae_restrict_of_subset hsub hwu
  have hrms : scalarRms volume (parabolicCylinder d R) w.toFun =
      scalarRms volume (parabolicCylinder d R) u := scalarRms_congr_ae_spaceTime hwu
  have hM : 0 ≤ C * (s / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u := by
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg (div_nonneg hs.le hR.le) _))
      (Real.sqrt_nonneg _)
  have hVpos := volume_real_parabolicCylinder_pos (d := d) hs
  have hVt : volume (parabolicCylinder d s) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hVpos
  have hle : scalarRms volume (parabolicCylinder d s) (fun z => u z - p z) ≤
      C * (s / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u := by
    refine scalarRms_le_of_ae_abs_le hVt hM ?_
    filter_upwards [hbound s hs hsR, hwu_s] with z hz hzu
    rw [← hzu, ← hrms]
    exact hz
  refine lt_of_le_of_lt hle (lt_of_eq_of_lt ?_ hRε)
  rw [div_pow, div_eq_mul_inv]
  ring

/-- **`u ∈ A_k(Q_∞)` is a caloric polynomial on each `Q_s`**, almost everywhere. -/
theorem exists_caloricPoly_ae_cylinder_of_mem_caloricGrowthSpace {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : Mat d)
    (hA : A.transpose = A) (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) {u : Vec d × ℝ → ℝ}
    (hu : u ∈ caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k)
    {s : ℝ} (hs : 0 < s) :
    ∃ p ∈ caloricPolys A k, ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)), u z = p z := by
  obtain ⟨w, -, hwu⟩ := hu.1 s hs
  have hmem : MemLp u 2 (volume.restrict (parabolicCylinder d s)) := MemLp.ae_eq hwu w.memL2
  exact exists_caloricPoly_ae_of_forall_scalarRms_lt hs hmem fun ε hε =>
    exists_caloricPoly_scalarRms_lt hΛ A hA hA0 hA1 k hu hs hε

/-- **(8.31), the inclusion `A_k(Q_∞) ⊆ Ā_k`** (Exercise 8.10, from (8.33)): for a constant
symmetric matrix `A` with `1 ≤ A ≤ Λ`, every `u ∈ A_k(Q_∞)` agrees almost everywhere on `Q_∞` with
an `A`-caloric polynomial of parabolic degree at most `k`. The polynomial found on `Q_{n+1}` agrees
almost everywhere on `Q_1` with the one found on `Q_1`, so it is the same polynomial
(`eq_zero_of_ae_evalSpaceTime_eq_zero`), and the cylinders `Q_{n+1}` cover `Q_∞`. -/
theorem exists_caloricPoly_ae_of_mem_caloricGrowthSpace {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : Mat d)
    (hA : A.transpose = A) (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) {u : Vec d × ℝ → ℝ}
    (hu : u ∈ caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k) :
    ∃ p ∈ caloricPolys A k, ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = p z := by
  have hcyl : ∀ n : ℕ, ∃ p ∈ caloricPolys A k,
      ∀ᵐ z ∂(volume.restrict (parabolicCylinder d ((n : ℝ) + 1))), u z = p z := fun n =>
    exists_caloricPoly_ae_cylinder_of_mem_caloricGrowthSpace hΛ A hA hA0 hA1 k hu
      (by positivity)
  choose p hp hpu using hcyl
  refine ⟨p 0, hp 0, ?_⟩
  have hsub1 : ∀ n : ℕ, parabolicCylinder d 1 ⊆ parabolicCylinder d ((n : ℝ) + 1) := by
    intro n z hz
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨ball_subset_ball_cg (by linarith) hz.1, ⟨?_, hz.2.2⟩⟩
    have h1 := hz.2.1
    nlinarith
  -- the polynomials agree
  have hsame : ∀ n : ℕ, p n = p 0 := by
    intro n
    obtain ⟨⟨P, -, hP⟩, -⟩ := hp n
    obtain ⟨⟨P₀, -, hP₀⟩, -⟩ := hp 0
    have hae : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d 1)), evalSpaceTime (P - P₀) z = 0 := by
      have h0 := hpu 0
      simp only [Nat.cast_zero, zero_add] at h0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub1 n) (hpu n), h0] with z hz hz0
      have hsub : evalSpaceTime (P - P₀) z = evalSpaceTime P z - evalSpaceTime P₀ z := by
        simp [evalSpaceTime]
      rw [hsub, ← hP, ← hP₀, ← hz, ← hz0, sub_self]
    have hPP : P = P₀ := sub_eq_zero.1 (eq_zero_of_ae_evalSpaceTime_eq_zero one_pos hae)
    funext z
    rw [hP, hP₀, hPP]
  have hall : ∀ n : ℕ, ∀ᵐ z ∂(volume.restrict (parabolicCylinder d ((n : ℝ) + 1))),
      u z = p 0 z := fun n => by
    rw [← hsame n]
    exact hpu n
  have hcover : infiniteParabolicCylinder d ⊆ ⋃ n : ℕ, parabolicCylinder d ((n : ℝ) + 1) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm x + |t|)
    have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    have ht' : -t ≤ |t| := neg_le_abs t
    refine mem_iUnion.2 ⟨n, ?_, ?_, ht⟩
    · change euclideanNorm (x - 0) < (n : ℝ) + 1
      rw [sub_zero]
      linarith [abs_nonneg t]
    · have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [abs_nonneg t]
  exact ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff _ _).2 hall)

end Growth

end QSH
