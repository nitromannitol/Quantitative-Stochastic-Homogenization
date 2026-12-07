import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition619
import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate656
import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Section 6.4: Theorem 6.17 with the regularity (6.78) of the dual problem as a hypothesis

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Theorem 6.17 and its proof.

* `theorem_6_17_of_dual_regularity` is `theorem_6_17_statement` for a bounded Lipschitz domain `U`
  with `∃ C₀, DualRegularity U Λ C₀` in place of the convexity or `C^{1,1}` hypothesis.
* `theorem_6_17_of_dual_regularity_convexOrC11` derives `theorem_6_17_statement` from the
  regularity on bounded convex or `C^{1,1}` domains.

The proof is the book's. With `v^ε` the boundary layer solution of (6.40)
(`exists_boundaryLayerSolution`) for `G = w^ε - u`, Step 1 (6.59): `ρ_U^ε ≤ C` on the bounded set `U`,
so `‖ρ (∇u^ε - ∇w^ε)‖ ≤ C ‖∇u^ε + ∇v^ε - ∇w^ε‖ + ‖ρ ∇v^ε‖`, bounded by (6.56) and (6.71).
Step 2 (6.60): `u^ε - u = (u^ε + v^ε - w^ε) - v^ε + (w^ε - u)`; the Poincaré inequality and (6.56)
bound the first term, (6.71) the second, and Lemma 6.9 (6.33) the third, `‖w^ε - u‖_{L²(U)} ≤ C ε
X_{ε,p}(U) ‖u‖` with `ε ≤ ε^α`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- **The Poincaré inequality in `H¹₀(U)`** for a bounded `U`, in the form
`‖f‖_{L²(U)} ≤ K ‖∇f‖_{L²(U)}`. -/
theorem exists_poincare_eLpNorm_le_of_H01 [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Vec d → ℝ) (g : Vec d → Vec d), H01 U f g →
      eLpNorm f 2 (volume.restrict U) ≤
        ENNReal.ofReal K * eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict U) := by
  obtain ⟨R₀, hR₀, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hT0 : 0 ≤ testPoincareConstant d * R₀ ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  refine ⟨Real.sqrt (testPoincareConstant d * R₀ ^ 2), Real.sqrt_nonneg _, fun f g hf => ?_⟩
  have hP := setIntegral_sq_le_of_H01 0 hR₀ hUR hf
  have hsq : ∫ x in U, euclideanNorm (g x) ^ 2 = ∫ x in U, euclideanSq (g x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (euclideanSq_nonneg _))
  have hfinal : ∫ x in U, f x ^ 2 ≤
      Real.sqrt (testPoincareConstant d * R₀ ^ 2) ^ 2 * ∫ x in U, euclideanNorm (g x) ^ 2 := by
    rw [Real.sq_sqrt hT0, hsq]
    exact hP
  exact eLpNorm_le_mul_of_integral_sq_le hf.1 (memLp_euclideanNorm_of_memLp_two hf.2.1)
    (Real.sqrt_nonneg _) hfinal

/-- **The weight `ρ_U^ε` is bounded on a bounded set**, for `ε ≤ 1`. -/
theorem exists_boundaryWeight_le_of_isBounded [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ε ≤ 1 → ∀ x ∈ U, boundaryWeight U ε x ≤ C := by
  obtain ⟨r, hr⟩ := hUb.subset_closedBall (0 : Vec d)
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  refine ⟨max 1 (3 * (|r| + 1)), lt_max_of_lt_left one_pos, fun ε hε x hx => ?_⟩
  unfold boundaryWeight
  refine max_le_iff.2 ⟨hε.trans (le_max_left _ _), ?_⟩
  have hxr : ‖x‖ ≤ r := by simpa using hr hx
  have hy : (fun _ : Fin d => 2 * (|r| + 1)) ∈ Uᶜ := fun hyU => by
    have h1 : ‖(fun _ : Fin d => 2 * (|r| + 1))‖ ≤ r := by simpa using hr hyU
    have h2 : ‖(fun _ : Fin d => 2 * (|r| + 1))‖ = 2 * (|r| + 1) := by
      rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self r, abs_nonneg r]
  have hy2 : ‖(fun _ : Fin d => 2 * (|r| + 1))‖ = 2 * (|r| + 1) := by
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc Metric.infDist x Uᶜ ≤ dist x (fun _ : Fin d => 2 * (|r| + 1)) :=
        Metric.infDist_le_dist_of_mem hy
    _ ≤ ‖x‖ + ‖(fun _ : Fin d => 2 * (|r| + 1))‖ := dist_le_norm_add_norm _ _
    _ ≤ max 1 (3 * (|r| + 1)) := by
        rw [hy2]
        refine le_trans ?_ (le_max_right _ _)
        linarith [le_abs_self r, abs_nonneg r]

/-- The triangle inequality for `euclideanNorm`, for a difference. -/
private theorem euclideanNorm_sub_le_add_617 (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul] at h
  have e : x + (-1 : ℝ) • y = x - y := by
    funext l
    simp [sub_eq_add_neg]
  rwa [e] at h

/-- `f = a - b + c` gives `‖f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖` in `L²`. -/
private theorem eLpNorm_le_of_sub_add_617 {μ : Measure (Vec d)} {f a b c : Vec d → ℝ}
    (h : ∀ x, f x = a x - b x + c x) :
    eLpNorm f 2 μ ≤ eLpNorm a 2 μ + eLpNorm b 2 μ + eLpNorm c 2 μ := by
  have e : f = fun x => a x - b x + c x := funext h
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_sub_le one_le_two) le_rfl)

/-! ## The bound (6.33) of `w^ε - u` -/

/-- **`‖w^ε - u‖_{L²(U)} ≤ C ε^α X_{ε,p}(U) ‖u‖_{W^{1+α,p}(ℝ^d)}`**, from Lemma 6.9 (the first
estimate, with `f = φ^ε_{e_k}` and `g = ∂_k u`) and `ε ≤ ε^α`. -/
theorem exists_eLpNorm_twoScaleExpansion_sub_le (Λ α : ℝ) (p : ℝ≥0∞) (hd : 0 < d) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hp : 2 < p) (U : Set (Vec d)) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d) (D : CorrectorData a aBar)
      (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      eLpNorm (fun x => twoScaleExpansion ε u Du D.φ x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ α) * twoScaleXOn U ε p D.φ D.S *
          sobolevOnePlusNorm α p u Du D2u := by
  obtain ⟨C9, hC9, h9⟩ := lemma_6_9 d p α hd hp hα0 hα1
  refine ⟨d * C9, by positivity, ?_⟩
  intro a aBar D ε hε hε2 u Du D2u
  have hX : ∀ k, latticeLqNorm ε (cubeThickening U ε) (dualExponent p)
      (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) ≤
      twoScaleXOn U ε p D.φ D.S := fun k => by
    refine le_trans (latticeLqNorm_mono (B := fun z =>
      cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
        cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z)
      (dualExponent_pos hp).le fun z => le_add_self) ?_
    unfold twoScaleXOn
    exact le_iSup (fun e : {e : Vec d // euclideanNorm e = 1} =>
      latticeLqNorm ε (cubeThickening U ε) (dualExponent p) fun z =>
        cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S e.1)) z +
          cubeMeanL2 ε (rescaledCorrector ε (D.φ e.1)) z) ⟨unitVector k, euclideanNorm_unitVector k⟩
  have hT : ∀ k, eLpNorm (fun x => Du x k) p volume ≤ sobolevOnePlusNorm α p u Du D2u := fun k => by
    unfold sobolevOnePlusNorm
    exact (Finset.single_le_sum (f := fun k => eLpNorm (fun x => Du x k) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans (le_trans le_add_self le_self_add)
  have hk : ∀ k, eLpNorm (fun x => rescaledCorrector ε (D.φ (unitVector k)) x *
      mollifierConv ε (fun y => Du y k) x) 2 (volume.restrict U) ≤
      ENNReal.ofReal C9 * twoScaleXOn U ε p D.φ D.S * sobolevOnePlusNorm α p u Du D2u := fun k =>
    ((h9 U hUo hUb ε hε (rescaledCorrector ε (D.φ (unitVector k))) (fun y => Du y k)
      (D2u k)).1).trans
      (mul_le_mul' (mul_le_mul' le_rfl (hX k))
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hT k)))
  have e : (fun x => twoScaleExpansion ε u Du D.φ x - u x) =
      fun x => ε * ∑ k : Fin d, rescaledCorrector ε (D.φ (unitVector k)) x *
        mollifierConv ε (fun y => Du y k) x := by
    funext x
    simp only [twoScaleExpansion, add_sub_cancel_left]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hεα : ε ≤ ε ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε (by linarith : ε ≤ 1) hα1
  have hC9d : 0 ≤ (d : ℝ) * C9 := by positivity
  rw [e, eLpNorm_const_mul_eq hε.le]
  calc ENNReal.ofReal ε * eLpNorm (fun x => ∑ k : Fin d,
        rescaledCorrector ε (D.φ (unitVector k)) x * mollifierConv ε (fun y => Du y k) x) 2
        (volume.restrict U)
      ≤ ENNReal.ofReal ε * ((d : ℝ≥0∞) * (ENNReal.ofReal C9 * twoScaleXOn U ε p D.φ D.S *
          sobolevOnePlusNorm α p u Du D2u)) := by
        refine mul_le_mul' le_rfl ?_
        refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ (fun k x =>
          rescaledCorrector ε (D.φ (unitVector k)) x * mollifierConv ε (fun y => Du y k) x)
          one_le_two).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k).trans ?_
        exact le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    _ = ENNReal.ofReal (ε * (d * C9)) * twoScaleXOn U ε p D.φ D.S *
          sobolevOnePlusNorm α p u Du D2u := by
        rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (Nat.cast_nonneg d),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := by
        refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
        nlinarith

/-! ## Theorem 6.17 with (6.78) as a hypothesis -/

/-- **Theorem 6.17** (6.59)-(6.60), deterministic form, for a bounded Lipschitz domain `U` on which
the regularity (6.78) of the dual problem holds (`DualRegularity`): the body of
`theorem_6_17_statement` with `IsConvexOrC11Domain U` replaced by `IsLipschitzDomain U` and
`∃ C₀, DualRegularity U Λ C₀`. -/
def theorem_6_17_of_dual_regularity_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
    (∃ C₀ : ℝ, DualRegularity U Λ C₀) →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (fun _ => 0) →
    eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u ∧
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
            sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.17** (6.59)-(6.60), deterministic form, from the regularity (6.78) of the dual
problem (`theorem_6_17_of_dual_regularity_statement`). -/
theorem theorem_6_17_of_dual_regularity : theorem_6_17_of_dual_regularity_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hUl hdr
  have : NeZero d := ⟨by omega⟩
  have hUo : IsOpen U := hUl.1
  obtain ⟨C19, hC19, h19⟩ := proposition_6_19_of_dual_regularity d Λ α γ p hd hα0 hα1 hp hγ0 hγp
    hγα U hUb hUl hdr
  obtain ⟨C56, hC56, h56⟩ := estimate_6_56 d Λ α p hd hα0 hα1 hp U hUo hUb
  obtain ⟨CA, hCA, hA⟩ := exists_eLpNorm_twoScaleExpansion_sub_le Λ α p (by omega) hα0.le hα1 hp U
    hUo hUb
  obtain ⟨K, hK0, hP⟩ := exists_poincare_eLpNorm_le_of_H01 hUb
  obtain ⟨Cρ, hCρ, hρ⟩ := exists_boundaryWeight_le_of_isBounded hUb
  refine ⟨(K + Cρ) * C56 + 2 * C19 + CA, by positivity, ?_⟩
  intro a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 uε gε hH1 hdiv1
  have hΛ : 1 ≤ Λ := a.one_le (by omega)
  have hu : IsH1Loc u Du := hW.isH1Loc hp.le
  have hu1 : HasWeakGradient U u Du := hW.2.2.mono (Set.subset_univ U)
  have hDw0 : HasWeakGradient U (twoScaleExpansion ε u Du D.φ)
      (twoScaleExpansionGradient ε Du D.φ D.Dφ) :=
    (hasWeakGradient_twoScaleExpansion D hε hu).mono (Set.subset_univ U)
  obtain ⟨M, hM⟩ : ∃ M, M = optimalErrorX U ε p α γ D.φ D.Dφ D.S := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = sobolevOnePlusNorm α p u Du D2u := ⟨_, rfl⟩
  rw [← hM, ← hN]
  have hEM : ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn U ε p D.φ D.S) ≤ M := by
    rw [hM]
    exact le_self_add
  have hBM : boundaryLayerSolutionX U ε p α γ D.φ D.Dφ D.S ≤ M := by
    rw [hM]
    exact le_add_self
  have key : ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
          ENNReal.ofReal ((K + Cρ) * C56 + 2 * C19 + CA) * M * N ∧
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal ((K + Cρ) * C56 + 2 * C19 + CA) * M * N := by
    intro Dw hDw
    obtain ⟨hwu2, hDw2⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hu hUo hUb hDw
    have hDw2' : MemLp (fun x => Dw x - Du x) 2 (volume.restrict U) := memLp_pi_iff.mpr hDw2
    have hG : H1 U (fun x => twoScaleExpansion ε u Du D.φ x - u x) (fun x => Dw x - Du x) :=
      ⟨hwu2, hDw2', hasWeakGradient_sub hDw hu1⟩
    obtain ⟨vε, gv, hH, hH1v, hdivv⟩ := exists_boundaryLayerSolution hΛ a hε hUo hUb hG
    -- Proposition 6.19 and (6.56)
    obtain ⟨hv19, hρ19⟩ : eLpNorm vε 2 (volume.restrict U) ≤
          ENNReal.ofReal C19 * M * N ∧
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
          ENNReal.ofReal C19 * M * N := by
      have h := h19 a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 Dw hDw vε gv hH hdivv
      have h' : eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
          ENNReal.ofReal C19 * M * N :=
        h.trans (mul_le_mul' (mul_le_mul' le_rfl hBM) (le_of_eq hN.symm))
      exact ⟨le_trans le_self_add h', le_trans le_add_self h'⟩
    have hgz : eLpNorm (fun x => euclideanNorm (gε x + gv x - Dw x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal C56 * M * N := by
      have h := h56 a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 uε gε hH1 hdiv1 Dw hDw vε gv hH
        hdivv
      refine h.trans ?_
      rw [ENNReal.ofReal_mul hC56.le, mul_assoc (ENNReal.ofReal C56), ← hN]
      exact mul_le_mul' (mul_le_mul' le_rfl hEM) le_rfl
    have hwu : eLpNorm (fun x => twoScaleExpansion ε u Du D.φ x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal CA * M * N := by
      have h := hA a aBar D ε hε hε2 u Du D2u
      refine h.trans ?_
      rw [ENNReal.ofReal_mul hCA.le, mul_assoc (ENNReal.ofReal CA), ← hN]
      exact mul_le_mul' (mul_le_mul' le_rfl ((mul_le_mul' le_rfl le_add_self).trans hEM)) le_rfl
    have hgv : MemLp gv 2 (volume.restrict U) := hH1v.2.1
    have hz : H01 U (fun x => (uε x - u x) + 1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x)))
        (fun x => gε x + gv x - Dw x) :=
      (hH1.add_smul hH 1).congr (fun _ => rfl) fun x => by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        ring
    have hPz := hP _ _ hz
    have hzN : eLpNorm (fun x => (uε x - u x) +
        1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x))) 2 (volume.restrict U) ≤
        ENNReal.ofReal K * (ENNReal.ofReal C56 * M * N) := hPz.trans (mul_le_mul' le_rfl hgz)
    have hCle : ENNReal.ofReal ((K + Cρ) * C56 + 2 * C19 + CA) * M * N ≥
        ENNReal.ofReal (K * C56 + C19 + CA) * M * N := by
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      nlinarith [mul_nonneg hCρ.le hC56.le]
    have hCle2 : ENNReal.ofReal ((K + Cρ) * C56 + 2 * C19 + CA) * M * N ≥
        ENNReal.ofReal (Cρ * C56 + C19) * M * N := by
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      nlinarith [mul_nonneg hK0 hC56.le]
    constructor
    · -- Step 2 (6.60)
      have h1 : eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
          eLpNorm (fun x => (uε x - u x) +
            1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x))) 2 (volume.restrict U) +
          eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => twoScaleExpansion ε u Du D.φ x - u x) 2 (volume.restrict U) :=
        eLpNorm_le_of_sub_add_617 (fun x => by ring)
      have e1 : ENNReal.ofReal (K * C56 + C19 + CA) = ENNReal.ofReal K * ENNReal.ofReal C56 +
          ENNReal.ofReal C19 + ENNReal.ofReal CA := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ K * C56 + C19) hCA.le,
          ENNReal.ofReal_add (mul_nonneg hK0 hC56.le) hC19.le, ENNReal.ofReal_mul hK0]
      refine le_trans h1 (le_trans (add_le_add (add_le_add hzN hv19) hwu) (le_trans (le_of_eq ?_) hCle))
      rw [e1]
      ring
    · -- Step 1 (6.59)
      have hvec : ∀ x, gε x - Dw x = (gε x + gv x - Dw x) - gv x := fun x => by abel
      have hgd : MemLp (fun x => (gε x + gv x - Dw x) - gv x) 2 (volume.restrict U) :=
        hz.2.1.sub hgv
      have hmeas : AEStronglyMeasurable
          (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) (volume.restrict U) := by
        rw [show (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) =
          fun x => boundaryWeight U ε x * euclideanNorm ((gε x + gv x - Dw x) - gv x) from
            funext fun x => by rw [hvec x]]
        exact ((continuous_const.max (Metric.continuous_infDist_pt Uᶜ)).aestronglyMeasurable).mul
          (memLp_euclideanNorm_of_memLp_two hgd).aestronglyMeasurable
      have hpt : ∀ᵐ x ∂(volume.restrict U),
          ‖boundaryWeight U ε x * euclideanNorm (gε x - Dw x)‖ ≤
            Cρ * euclideanNorm (gε x + gv x - Dw x) +
              boundaryWeight U ε x * euclideanNorm (gv x) := by
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        have hρ0 : 0 ≤ boundaryWeight U ε x := by
          unfold boundaryWeight
          exact le_trans hε.le (le_max_left _ _)
        have hρC := hρ ε (by linarith) x hx
        have hn := euclideanNorm_sub_le_add_617 (gε x + gv x - Dw x) (gv x)
        rw [← hvec x] at hn
        rw [Real.norm_of_nonneg (mul_nonneg hρ0 (euclideanNorm_nonneg _))]
        nlinarith [mul_le_mul_of_nonneg_left hn hρ0,
          mul_nonneg (sub_nonneg.2 hρC) (euclideanNorm_nonneg (gε x + gv x - Dw x))]
      have hnorm : eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
          (volume.restrict U) ≤
          ENNReal.ofReal Cρ *
              eLpNorm (fun x => euclideanNorm (gε x + gv x - Dw x)) 2 (volume.restrict U) +
            eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2
              (volume.restrict U) := by
        refine (eLpNorm_mono_ae_real hmeas hpt).trans ?_
        refine (eLpNorm_add_le (f := fun x => Cρ * euclideanNorm (gε x + gv x - Dw x))
          (g := fun x => boundaryWeight U ε x * euclideanNorm (gv x)) (p := 2)
          (μ := volume.restrict U) one_le_two).trans ?_
        rw [eLpNorm_const_mul_eq hCρ.le]
      have e2 : ENNReal.ofReal (Cρ * C56 + C19) =
          ENNReal.ofReal Cρ * ENNReal.ofReal C56 + ENNReal.ofReal C19 := by
        rw [ENNReal.ofReal_add (mul_nonneg hCρ.le hC56.le) hC19.le, ENNReal.ofReal_mul hCρ.le]
      refine le_trans hnorm (le_trans (add_le_add (mul_le_mul' le_rfl hgz) hρ19)
        (le_trans (le_of_eq ?_) hCle2))
      rw [e2]
      ring
  exact ⟨(key _ hDw0).1, fun Dw hDw => (key Dw hDw).2⟩

/-- **Theorem 6.17 on bounded convex or `C^{1,1}` domains**, in the shape of
`theorem_6_17_statement`, from the regularity (6.78) of the dual problem on these domains
(`hreg`, the body of `dual_regularity_convexOrC11_statement`) and the fact that a bounded convex
or `C^{1,1}` domain is a Lipschitz domain (`isLipschitzDomain_of_isConvexOrC11Domain`). -/
theorem theorem_6_17_of_dual_regularity_convexOrC11
    (hreg : ∀ (d : ℕ), 2 ≤ d → ∀ (Λ : ℝ) (U : Set (Vec d)), Bornology.IsBounded U →
      IsConvexOrC11Domain U → ∃ C₀ : ℝ, DualRegularity U Λ C₀) :
    theorem_6_17_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hU
  exact theorem_6_17_of_dual_regularity d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb
    (isLipschitzDomain_of_isConvexOrC11Domain hUb hU) (hreg d hd Λ U hUb hU)

end QSH
