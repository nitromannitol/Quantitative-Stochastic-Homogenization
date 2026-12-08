import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolderDual
import QuantitativeStochasticHomogenization.AppC.ReverseHolderCoverDual
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity

/-!
# Corollary C.9: the global representer of `h` and the restricted dual norm

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Corollary C.9. For `h ∈ H^{-1}(U)` on a bounded open set `U`, Remark B.6 writes
`h = ∇·H` with `H ∈ L²(U; ℝ^d)` (`exists_representer_of_negativeSobolevNorm_ne_top`). The
normalized dual norm of the restriction of `h` to the tests of a subset `V ⊆ U` is the dual norm
`‖H‖_{H̲^{-1}(V)}` of `H` (`negativeSobolevNorm_restrict_eq`), which is the right-hand side of
`reverseHolder_eighth_global_dual`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The integral of `H · ∇ψ` over `U` is the integral over `V` for a test `ψ` of `V ⊆ U`. -/
theorem integral_dot_gradient_eq_of_subset {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) (H : Vec d → Vec d) {ψ : Vec d → ℝ} (hψ : IsSpatialTest V ψ) :
    ∫ x in U, dot (H x) (gradient ψ x) = ∫ x in V, dot (H x) (gradient ψ x) := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hVU fun x hx => ?_
  have hg : gradient ψ x = 0 := by
    funext i
    by_contra hne
    have hf : fderiv ℝ ψ x ≠ 0 := fun h0 => hne (by simp [gradient, coordinateDerivative, h0])
    exact hx.2 (hψ.2.2 (support_fderiv_subset (𝕜 := ℝ) hf))
  simp [hg, dot]

/-- **The restricted functional is represented by the restriction of `H`.** If
`h φ = -∫_U H · ∇φ` on the tests of `U`, then for `V ⊆ U` and a test `φ` of `V` the normalized
pairing of `H` with `φ` on `V` is the normalized pairing of `h` with `φ`. -/
theorem distributionPairing_eq_restrict {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) {H : Vec d → Vec d} (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ)
    (hrep : ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x))
    (φ : PDE.WeakTestFunction V) :
    distributionPairing V (fun _ => 0) H φ.toFun =
      (volume.real V)⁻¹ * (h ∘ₗ restrictTests hVU) φ := by
  have hφ : IsSpatialTest V φ.toFun := ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have e : ∫ x in V, ((fun _ : Vec d => (0 : ℝ)) x * φ.toFun x -
      dot (H x) (gradient φ.toFun x)) = -∫ x in V, dot (H x) (gradient φ.toFun x) := by
    simp only [zero_mul, zero_sub]
    exact integral_neg _
  rw [distributionPairing, setAverage_eq, smul_eq_mul, e, LinearMap.comp_apply,
    hrep (restrictTests hVU φ), restrictTests_toFun,
    integral_dot_gradient_eq_of_subset hVU hUm H hφ]

/-- **The restricted dual norm is the dual norm of the representer.** Under the representation
`h φ = -∫_U H · ∇φ`, the normalized dual norm of the restriction of `h` to the tests of `V ⊆ U` is
`‖H‖_{H̲^{-1}(V)}`. -/
theorem negativeSobolevNorm_restrict_eq {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) {H : Vec d → Vec d} (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ)
    (hrep : ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x))
    (s : ℝ) :
    negativeSobolevNorm s V (h ∘ₗ restrictTests hVU) =
      negativeSobolevOneNorm s V (fun _ => 0) H := by
  unfold negativeSobolevOneNorm negativeSobolevNorm
  refine le_antisymm (iSup_le fun ψ => ?_) (iSup_le fun ψ => ?_)
  · obtain ⟨φ, hT⟩ := ψ
    refine le_iSup_of_le ⟨φ.toFun, ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩, hT⟩
      (le_of_eq ?_)
    rw [distributionPairing_eq_restrict hVU hUm h hrep φ]
  · obtain ⟨ψ, htest, hT⟩ := ψ
    refine le_iSup_of_le ⟨⟨ψ, htest.1, htest.2.1, htest.2.2⟩, hT⟩ (le_of_eq ?_)
    rw [← distributionPairing_eq_restrict hVU hUm h hrep ⟨ψ, htest.1, htest.2.1, htest.2.2⟩]

/-- **Remark B.6 for `h ∈ H^{-1}(U)`.** On an open set `U ⊆ B_R(0)` with `volume U ≠ 0`, a linear
functional `h` of finite normalized `H^{-1}` norm is `h φ = -∫_U H · ∇φ` for some `H` with
coordinates in `L²(U)`. -/
theorem exists_representer_of_negativeSobolevNorm_ne_top (hd : 0 < d) {U : Set (Vec d)}
    (hUo : IsOpen U) (hU0 : volume U ≠ 0) {R : ℝ} (hR : 0 < R) (hUR : U ⊆ ball 0 R)
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (hfin : negativeSobolevNorm 2 U h ≠ ⊤) :
    ∃ H : Vec d → Vec d, (∀ i, MemLp (fun x => H x i) 2 (volume.restrict U)) ∧
      ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x) := by
  have hUt : volume U ≠ ⊤ := ((isBounded_ball (0 : Vec d) R).subset hUR).measure_lt_top.ne
  set N := (negativeSobolevNorm 2 U h).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hN : negativeSobolevNorm 2 U h ≤ ENNReal.ofReal N := (ENNReal.ofReal_toReal hfin).ge
  obtain ⟨H, hHm, hrep, -⟩ := exists_divergence_representation_of_functional hd (s := 2)
    (by norm_num) hUo hU0 0 hR hUR (((volume.real U)⁻¹) • h) hN0 (fun φ => by
      simpa only [LinearMap.smul_apply, smul_eq_mul] using
        abs_mul_le_of_negativeSobolevNorm_le hN0 hN φ)
  have hvr : (volume.real U)⁻¹ ≠ 0 := by
    rw [measureReal_def]
    exact inv_ne_zero (ENNReal.toReal_pos hU0 hUt).ne'
  refine ⟨H, fun i => by simpa using hHm i, fun φ => ?_⟩
  have h3 := hrep φ
  rw [LinearMap.smul_apply, smul_eq_mul, ← mul_neg] at h3
  exact mul_left_cancel₀ hvr h3

/-- **Interior density at points of `U`.** If `U` is open with boundary density `c ≤ 1` up to
the scale `R₀`, then `(c / 2^d) |B_ρ(j)| ≤ |B_ρ(j) ∩ U|` for `j ∈ U` and `0 < ρ ≤ R₀`. -/
theorem volume_real_ball_inter_ge_of_mem {U : Set (Vec d)} (hUo : IsOpen U) {c R₀ : ℝ}
    (hc1 : c ≤ 1) (hden : HasBoundaryDensity U c R₀) {j : Vec d} (hj : j ∈ U) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    c / 2 ^ d * volume.real (ball j ρ) ≤ volume.real (ball j ρ ∩ U) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hω := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  have hhalf : volume.real (ball j (ρ / 2)) = volume.real (ball j ρ) / 2 ^ d := by
    rw [volume_real_ball_eq_unit j hρ, volume_real_ball_eq_unit j hρ2, div_pow]
    field_simp
  have hmono : ∀ {x : Vec d}, euclideanNorm (x - j) < ρ / 2 → ball x (ρ / 2) ⊆ ball j ρ :=
    fun hx => ball_subset_ball_of_norm (by linarith)
  have hBt : volume (ball j ρ) ≠ ⊤ := volume_ball_ne_top' j ρ
  have h0 : euclideanNorm (j - j) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  by_cases hI : ball j (ρ / 2) ⊆ U
  · have h1 : volume.real (ball j (ρ / 2)) ≤ volume.real (ball j ρ ∩ U) :=
      measureReal_mono (subset_inter (ball_subset_ball_of_norm (by linarith [h0])) hI)
        (ne_top_of_le_ne_top hBt (measure_mono inter_subset_left))
    rw [hhalf] at h1
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div]
    gcongr
    nlinarith [measureReal_nonneg (μ := volume) (s := ball j ρ)]
  · have hne : (ball j (ρ / 2) ∩ U).Nonempty := ⟨j, mem_ball_self_of_pos j hρ2, hj⟩
    obtain ⟨z', hz', hz'B⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball j hρ2)
      hne hI
    have hzj : euclideanNorm (z' - j) < ρ / 2 := hz'B
    obtain ⟨hdenI, -⟩ := hden z' hz' (ρ / 2) hρ2 (by linarith)
    have h1 : volume.real (ball z' (ρ / 2) ∩ U) ≤ volume.real (ball j ρ ∩ U) :=
      measureReal_mono (inter_subset_inter_left U (hmono hzj))
        (ne_top_of_le_ne_top hBt (measure_mono inter_subset_left))
    have hz'half : volume.real (ball z' (ρ / 2)) = volume.real (ball j ρ) / 2 ^ d := by
      rw [volume_real_ball_eq_unit z' hρ2, volume_real_ball_eq_unit j hρ, div_pow]
      field_simp
    rw [hz'half] at hdenI
    refine le_trans (le_of_eq ?_) (hdenI.trans h1)
    ring

/-- If `∫_U A·∇φ = h φ` and `h φ = -∫_U H·∇φ` for the tests of `U`, then `A + H` has weak
divergence `0` in `U`, for `A` and `H` with coordinates in `L²(U)`. -/
theorem hasWeakDivergence_of_representer {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {A H : Vec d → Vec d} {h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ}
    (hA : ∀ i, MemLp (fun x => A x i) 2 (volume.restrict U))
    (hHm : ∀ i, MemLp (fun x => H x i) 2 (volume.restrict U))
    (hdiv : ∀ φ : PDE.WeakTestFunction U, ∫ x in U, dot (A x) (gradient φ.toFun x) = h φ)
    (hrep : ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x)) :
    HasWeakDivergence U (fun x => A x + H x) (fun x => -(fun _ : Vec d => (0 : ℝ)) x) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  refine ⟨fun i => ?_, locallyIntegrableOn_zero.neg, fun ψ hψ => ?_⟩
  · have hi : IntegrableOn (fun x => (A x + H x) i) U :=
      ((hA i).integrable one_le_two).add ((hHm i).integrable one_le_two)
    exact hi.locallyIntegrableOn
  · have iA := integrableOn_dot_gradient hUt one_le_two hA hψ
    have iH := integrableOn_dot_gradient hUt one_le_two hHm hψ
    have hadd : ∀ x, dot (A x + H x) (gradient ψ x) =
        dot (A x) (gradient ψ x) + dot (H x) (gradient ψ x) := by
      intro x
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp_rw [hadd]
    rw [integral_add iA iH]
    have e1 := hdiv ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
    have e2 := hrep ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
    simp only [neg_zero, zero_mul, integral_zero]
    linarith

/-- **Corollary C.9 for large radii.** Let `U ⊆ B_R(0)` be open and `u ∈ H¹₀(U)` solve
`∫_U a∇u·∇φ = h φ` with `h ∈ H^{-1}(U)`. If `U ⊆ B_{r/2}(z)` (so `B_r(z) ∩ U = U`), then the
zero extension of `|∇u|` satisfies `‖∇u‖_{L̲²(B_{r/2}(z))} ≤ C ‖h‖_{H̲^{-1}(U)}`, by (C.17). -/
theorem corollary_C_9_large_radius (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hU0 : volume U ≠ 0) {R : ℝ} (hR : 0 < R) (hUR : U ⊆ ball 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ), H01 U u g → negativeSobolevNorm 2 U h ≠ ⊤ →
      (∀ φ : PDE.WeakTestFunction U,
        ∫ x in U, dot ((a x).mulVec (g x)) (gradient φ.toFun x) = h φ) →
      ∀ (z : Vec d) (r : ℝ), U ⊆ ball z (r / 2) →
        PDE.eLpMeanNormOn (ball z (r / 2)) 2 (fun x => euclideanNorm (U.indicator g x)) ≤
          ENNReal.ofReal C * negativeSobolevNorm 2 U h := by
  have hd0 : 0 < d := by omega
  have hUb : Bornology.IsBounded U := (isBounded_ball (0 : Vec d) R).subset hUR
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hUm : MeasurableSet U := hUo.measurableSet
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨C₀, hC₀, h17⟩ := lemma_C_8_energy (d := d) hΛ hUo hUb hU0
  refine ⟨C₀, hC₀, fun a u g h hu hfin hdiv z r hUB => ?_⟩
  obtain ⟨H, hHm, hrep⟩ :=
    exists_representer_of_negativeSobolevNorm_ne_top hd0 hUo hU0 hR hUR h hfin
  have hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => MemLp.eval hu.2.1 i
  have hA : ∀ i, MemLp (fun x => (a x).mulVec (g x) i) 2 (volume.restrict U) := fun i =>
    memLp_coefficient_mulVec_apply_of_coord (by linarith) a hg2 i
  have hweak := hasWeakDivergence_of_representer hUt hA hHm hdiv hrep
  have hid : h ∘ₗ restrictTests (subset_refl U) = h := LinearMap.ext fun φ => rfl
  have hnorm : negativeSobolevOneNorm 2 U (fun _ => 0) H = negativeSobolevNorm 2 U h := by
    rw [← negativeSobolevNorm_restrict_eq (subset_refl U) hUm h hrep 2, hid]
  have hB : MeasurableSet (ball z (r / 2)) := (isOpen_ball z _).measurableSet
  calc PDE.eLpMeanNormOn (ball z (r / 2)) 2 (fun x => euclideanNorm (U.indicator g x))
      ≤ PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (U.indicator g x)) :=
        eLpMeanNormOn_le_of_eq_zero_off hUB hUm hB (volume_ball_ne_top' z _)
          (fun x hx => euclideanNorm_indicator_of_notMem hx.2) 2
    _ = ENNReal.ofReal (vectorRms volume U g) := by
        rw [eLpMeanNormOn_indicator_eq subset_rfl hUm g 2]
        exact eLpMeanNormOn_two_euclideanNorm_eq hU0 hg2
    _ ≤ ENNReal.ofReal C₀ * negativeSobolevOneNorm 2 U (fun _ => 0) H :=
        h17 a u g (fun _ => 0) H hu MemLp.zero hHm hweak
    _ = ENNReal.ofReal C₀ * negativeSobolevNorm 2 U h := by rw [hnorm]

/-- A bounded set lies in a ball `B_R` centered at the origin. -/
theorem exists_ball_zero_subset_of_isBounded {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  refine ⟨d * max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- ROUTE DEVIATION (erratum E-C.9): printed step AKM Appendix C, proof of Corollary C.9
(after (C.19)): "If `B_r(z) ⊄ U`, then we can find a point `z' ∈ ∂U ∩ B_r(z)`, which implies that
`B_r(z) ⊆ B_{2r}(z')`. We may then apply the result of Lemma C.8 in the ball `B_{4r}(z')` and
follow the rest of the proof" (there "of Corollary C.9" means Corollary C.3); this fails because
(C.18) on `B_{4r}(z')` bounds the left side by norms on `B_{4r}(z') ∩ U ⊆ B_{5r}(z) ∩ U`, not on
`B_r(z) ∩ U`, and no single application of Lemma C.8 at a boundary point `z' ≠ z` keeps both
sides inside `B_r(z)`; the replacement proves the step from `B_{ρ/8}(y)` to `B_ρ(y)` for every
`y` (Corollary C.3 if `B_{ρ/4}(y) ⊆ U`, else Lemma C.8 on `B_{3ρ/4}(z')`, `z' ∈ ∂U ∩ B_{ρ/4}(y)`,
and the Sobolev–Poincaré inequality for functions vanishing on a set of positive measure), then
covers `B_{r/2}(z)` by such balls (Vitali).

**Corollary C.9** (C.19). For `d ≥ 2` and a bounded Lipschitz domain `U` there is
`C(U, d, Λ)` such that every `u ∈ H¹₀(U)` with `∫_U a∇u · ∇φ = h φ`, `h ∈ H^{-1}(U)`, satisfies,
for every `z ∈ U` and `r > 0`, with `u` extended by zero,
`‖∇u‖_{L̲²(B_{r/2}(z))} ≤ C (‖∇u‖_{L̲^{2_*}(B_r(z) ∩ U)} + ‖h‖_{H̲^{-1}(B_r(z) ∩ U)})`,
where `h` is restricted to the tests of `B_r(z) ∩ U`. -/
theorem corollary_C_9 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ), H01 U u g → negativeSobolevNorm 2 U h ≠ ⊤ →
      (∀ φ : PDE.WeakTestFunction U,
        ∫ x in U, dot ((a x).mulVec (g x)) (gradient φ.toFun x) = h φ) →
      ∀ z ∈ U, ∀ r : ℝ, 0 < r →
        PDE.eLpMeanNormOn (ball z (r / 2)) 2 (fun x => euclideanNorm (U.indicator g x)) ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball z r ∩ U)
              (ENNReal.ofReal (2 * d / (d + 2))) (fun x => euclideanNorm (g x)) +
            negativeSobolevNorm 2 (ball z r ∩ U)
              (h ∘ₗ restrictTests (inter_subset_right (s := ball z r) (t := U)))) := by
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hU.2.1.nonempty).ne'
  obtain ⟨R, hR, hUR⟩ := exists_ball_zero_subset_of_isBounded hUb
  have hUt : volume U ≠ ⊤ := ((isBounded_ball (0 : Vec d) R).subset hUR).measure_lt_top.ne
  obtain ⟨C₁, hC₁, hlarge⟩ := corollary_C_9_large_radius hd hΛ hUo hU0 hR hUR
  have hR₀ : 0 < 5 * R := by linarith
  obtain ⟨c, hc, hc1, hden⟩ := hasBoundaryDensity_of_isLipschitzDomain hU hUb (5 * R)
  obtain ⟨K, hK, h8⟩ := reverseHolder_eighth_global_dual hd hΛ hUo hc hc1 hden
  set M : ℝ := 2 ^ d * 2 ^ d / c with hMdef
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hM2 : (2 : ℝ) ^ d ≤ M := by
    rw [hMdef, le_div_iff₀ hc]
    nlinarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hM2
  have hq1 : (1 : ℝ) ≤ 2 * d / (d + 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨max C₁ (10 ^ d * M * K), lt_max_of_lt_left hC₁, ?_⟩
  intro a u g h hu hfin hdiv z hz r hr
  obtain ⟨H, hHm, hrep⟩ :=
    exists_representer_of_negativeSobolevNorm_ne_top hd0 hUo hU0 hR hUR h hfin
  have hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => MemLp.eval hu.2.1 i
  have hA : ∀ i, MemLp (fun x => (a x).mulVec (g x) i) 2 (volume.restrict U) := fun i =>
    memLp_coefficient_mulVec_apply_of_coord (by linarith) a hg2 i
  have hweak := hasWeakDivergence_of_representer hUt hA hHm hdiv hrep
  have hnormV : ∀ (V : Set (Vec d)) (hVU : V ⊆ U),
      negativeSobolevNorm 2 V (h ∘ₗ restrictTests hVU) =
        negativeSobolevOneNorm 2 V (fun _ => 0) H :=
    fun V hVU => negativeSobolevNorm_restrict_eq hVU hUm h hrep 2
  have hz0 : euclideanNorm (z - 0) < R := hUR hz
  have h0 : euclideanNorm (z - z) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  set P := ENNReal.ofReal (2 * d / (d + 2)) with hPdef
  by_cases hsub : U ⊆ ball z (r / 2)
  · have hlg := hlarge a u g h hu hfin hdiv z r hsub
    have hVU : ball z r ∩ U = U := inter_eq_right.mpr (hsub.trans (ball_subset_ball_of_norm
      (by linarith [h0])))
    have e : negativeSobolevNorm 2 (ball z r ∩ U)
        (h ∘ₗ restrictTests (inter_subset_right (s := ball z r) (t := U))) =
          negativeSobolevNorm 2 U h := by
      rw [hnormV _ inter_subset_right, hVU, ← hnormV U (subset_refl U),
        show h ∘ₗ restrictTests (subset_refl U) = h from LinearMap.ext fun φ => rfl]
    rw [e]
    refine hlg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_add_self)
  · obtain ⟨x, hxU, hxB⟩ := not_subset.mp hsub
    have hxz : r / 2 ≤ euclideanNorm (x - z) := not_lt.mp hxB
    have hx0 : euclideanNorm (x - 0) < R := hUR hxU
    have htri := euclideanNorm_sub_le_add x 0 z
    have hcomm := euclideanNorm_sub_comm' 0 z
    have hr4 : r < 4 * R := by linarith
    have hball : ball z r ⊆ ball 0 (5 * R) := by
      intro y hy
      have hy' : euclideanNorm (y - z) < r := hy
      have := euclideanNorm_sub_le_add y z 0
      change euclideanNorm (y - 0) < 5 * R
      linarith
    have hF1meas : AEStronglyMeasurable (fun x => euclideanNorm (U.indicator g x)) volume := by
      rw [euclideanNorm_indicator_eq, aestronglyMeasurable_indicator_iff hUm]
      exact (memLp_euclideanNorm_of_coord hg2).aestronglyMeasurable
    have hweak' : HasWeakDivergence U (fun x => (a x).mulVec (g x) + H x) (fun _ => 0) := by
      simpa using hweak
    have hcov := reverseHolder_half_of_eighth_dual (R := 5 * R) (K := K)
      (q := 2 * d / (d + 2)) (M := M) hK.le hq1 hM2 hUm hF1meas
      (fun x hx => euclideanNorm_indicator_of_notMem hx)
      (fun y ρ => negativeSobolevOneNorm 2 (ball y ρ ∩ U) (fun _ => 0) H)
      (fun y _ ρ hρ hsubρ => h8 a u g H hu hHm hweak' y ρ hρ
        (radius_le_of_ball_subset hd0 hρ hR₀ hsubρ))
      ?_ z r hr hball
    · have hWm : MeasurableSet (ball z r ∩ U) := ((isOpen_ball z _).inter hUo).measurableSet
      have hfirst : PDE.eLpMeanNormOn (ball z r) P (fun x => euclideanNorm (U.indicator g x)) ≤
          PDE.eLpMeanNormOn (ball z r ∩ U) P (fun x => euclideanNorm (g x)) := by
        refine (eLpMeanNormOn_le_of_eq_zero_off inter_subset_left hWm
          (isOpen_ball z _).measurableSet (volume_ball_ne_top' z r)
          (fun x hx => euclideanNorm_indicator_of_notMem fun hxU => hx.2 ⟨hx.1, hxU⟩)
          P).trans (le_of_eq ?_)
        exact eLpMeanNormOn_indicator_eq inter_subset_right hWm g P
      refine hcov.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (add_le_add hfirst (le_of_eq (hnormV _ inter_subset_right).symm)))
    · intro z' j r' hr' hjU hsubj hz'R
      have hr'R : r' ≤ 5 * R := radius_le_of_ball_subset hd0 hr' hR₀ hz'R
      have hr2 : 0 < r' / 2 := by linarith
      have hdens := volume_real_ball_inter_ge_of_mem hUo hc1 hden hjU hr2 (by linarith)
      have hω := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
      have hApos : 0 < volume.real (ball j (r' / 2) ∩ U) := by
        refine lt_of_lt_of_le ?_ hdens
        rw [volume_real_ball_eq_unit j hr2]
        positivity
      have hA0 : volume (ball j (r' / 2) ∩ U) ≠ 0 := by
        intro h0'
        rw [measureReal_def, h0', ENNReal.toReal_zero] at hApos
        exact lt_irrefl _ hApos
      refine negativeSobolevOneNorm_le_of_volume_le (inter_subset_inter_left U hsubj)
        ((isOpen_ball j _).measurableSet.inter hUm) ((isOpen_ball z' _).measurableSet.inter hUm)
        hA0 (ne_top_of_le_ne_top (volume_ball_ne_top' z' r') (measure_mono inter_subset_left))
        ?_ 2 _ _
      calc volume.real (ball z' r' ∩ U) ≤ volume.real (ball z' r') :=
            measureReal_mono inter_subset_left (volume_ball_ne_top' z' r')
        _ = M * (c / 2 ^ d * volume.real (ball j (r' / 2))) := by
            rw [volume_real_ball_eq_unit z' hr', volume_real_ball_eq_unit j hr2, hMdef, div_pow]
            field_simp
        _ ≤ M * volume.real (ball j (r' / 2) ∩ U) := by gcongr

end QSH
