import QuantitativeStochasticHomogenization.AppE.LemmaE7Every
import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Lemma E.7

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E, Lemma E.7 (AKM.txt 30457-30599): the weighted estimate (E.20) for solutions in
`(0, ∞) × B_{1/δ}` with zero lateral data and initial data `0 ≤ u(0, ·) ≤ M|B_δ|⁻¹` supported
in `B_δ`.

The steps are in `AppE/LemmaE7Steps.lean`, `AppE/LemmaE7Tools.lean`, `AppE/LemmaE7Early.lean`,
`AppE/LemmaE7Late.lean` and `AppE/LemmaE7Every.lean` (namespace `QSH.E7`).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

open MaximumPrinciple

open E5 in
/-- **Lemma E.7 for `d = 0`.** FORM (forced): d = 0 is outside the printed proof. Here `B_{1/δ}` is
a point, `∇ = 0`, `ψ_{α,δ} = 1` and `|B_δ| = 1`; Lemma E.4 with `ψ ≡ 1` (`E4_one`) gives
`u(t')² ≤ u(s)²` for almost every `s ≤ t'`, and the weak continuity of `u` at `t` and at `0`
gives `|u(t)| ≤ u(0) ≤ M`, so (E.20) holds with `C = 1`. -/
theorem lemma_E_7_zero (Λ : ℝ) : lemmaE7_statement 0 Λ := by
  refine ⟨1 / 2, by norm_num, fun α _ => ⟨1, fun δ hδ a u hu hH _ M _ hbd t ht => ?_⟩⟩
  have hδ0 : 0 < δ := hδ.1
  have hR : 0 < 1 / δ := by positivity
  have hU : ball (0 : Vec 0) (1 / δ) = univ := ball_vec0 hR
  -- Lemma E.4 with `ψ ≡ 1` on `(0, t + 1)`
  have hJ : Ioo 0 (t + 1) ⊆ Ici (0 : ℝ) := fun τ hτ => hτ.1.le
  have hv := isParabolicSolution_restrict subset_rfl hJ hu
  have hHJ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 (t + 1))),
      H01 (ball (0 : Vec 0) (1 / δ)) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH
  obtain ⟨T, -, hTn, hineq⟩ := E4_one a _ hv hHJ (ε := 1 / 4) (by norm_num) (by norm_num)
  have hTae : ∀ᵐ τ ∂(volume.restrict (Ioo 0 (t + 1))), τ ∈ T := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) hTn
    simp only [Set.mem_ofPred_eq, not_imp] at hτ
    exact hτ
  have e : ∀ τ, ∫ x in ball (0 : Vec 0) (1 / δ), u.toFun (x, τ) ^ 2 = u.toFun (0, τ) ^ 2 :=
    fun τ => by rw [setIntegral_vec0 hU]
  have hmono : ∀ s ∈ T, ∀ s' ∈ T, s ≤ s' → u.toFun (0, s') ^ 2 ≤ u.toFun (0, s) ^ 2 := by
    intro s hs s' hs' hss
    have h : (1 / 2) * (∫ x in ball (0 : Vec 0) (1 / δ), u.toFun (x, s') ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec 0) (1 / δ), u.toFun (x, s) ^ 2) +
        1 / 4 * (∫ z in ball (0 : Vec 0) (1 / δ) ×ˢ Ioc s s', euclideanSq (u.grad z)) ≤ 0 :=
      hineq s hs s' hs' hss
    have hG : 0 ≤ ∫ z in ball (0 : Vec 0) (1 / δ) ×ˢ Ioc s s', euclideanSq (u.grad z) :=
      integral_nonneg fun z => euclideanSq_nonneg_mp _
    rw [e, e] at h
    linarith
  -- weak continuity of `τ ↦ u(0, τ)`
  have hL2c : PDE.IsL2c (ball (0 : Vec 0) (1 / δ)) (fun _ => (1 : ℝ)) :=
    ⟨memLp_const _, univ, (Set.subsingleton_of_subsingleton).isCompact, hU.symm.subset,
      fun x hx => absurd (mem_univ x) hx⟩
  have hfun : ∀ τ, ∫ x in ball (0 : Vec 0) (1 / δ), u.toFun (x, τ) * 1 = u.toFun (0, τ) :=
    fun τ => by rw [setIntegral_vec0 hU, mul_one]
  have hφ : ContinuousOn (fun τ => u.toFun (0, τ)) (Ici 0) :=
    (u.weakCont _ hL2c).congr fun τ _ => (hfun τ).symm
  -- good times `s_n ↓ 0` and `t_n ↓ t`
  choose sn hsnT hsn1 hsn2 using fun n : ℕ => exists_mem_of_ae hTae le_rfl
    (show (0 : ℝ) < min t (1 / ((n : ℝ) + 1)) from lt_min ht (by positivity))
    (show min t (1 / ((n : ℝ) + 1)) ≤ t + 1 by linarith [min_le_left t (1 / ((n : ℝ) + 1))])
  choose tn htnT htn1 htn2 using fun n : ℕ => exists_mem_of_ae hTae ht.le
    (show t < t + min 1 (1 / ((n : ℝ) + 1)) by
      linarith [(lt_min one_pos (by positivity) : (0 : ℝ) < min 1 (1 / ((n : ℝ) + 1)))])
    (show t + min 1 (1 / ((n : ℝ) + 1)) ≤ t + 1 by
      linarith [min_le_left (1 : ℝ) (1 / ((n : ℝ) + 1))])
  have hsnW : Tendsto sn atTop (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      Set.mem_Ici.2 (hsn1 n).le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hsn1 n).le)
      fun n => by linarith [hsn2 n, min_le_right t (1 / ((n : ℝ) + 1))]
  have htnW : Tendsto tn atTop (𝓝[Ici 0] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      Set.mem_Ici.2 (ht.trans (htn1 n)).le⟩
    have hup : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (htn1 n).le) fun n => by
        linarith [htn2 n, min_le_right (1 : ℝ) (1 / ((n : ℝ) + 1))]
  have h1 : ∀ m, u.toFun (0, t) ^ 2 ≤ u.toFun (0, sn m) ^ 2 := fun m =>
    le_of_tendsto' (((hφ t (Set.mem_Ici.2 ht.le)).tendsto.comp htnW).pow 2) fun n =>
      hmono (sn m) (hsnT m) (tn n) (htnT n)
        (by linarith [hsn2 m, min_le_left t (1 / ((m : ℝ) + 1)), htn1 n])
  have h2 : u.toFun (0, t) ^ 2 ≤ u.toFun (0, 0) ^ 2 :=
    ge_of_tendsto (((hφ 0 (Set.mem_Ici.2 le_rfl)).tendsto.comp hsnW).pow 2)
      (Eventually.of_forall h1)
  -- the initial bound at the point
  have hne : volume.restrict (ball (0 : Vec 0) (1 / δ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hU, volume_univ_vec0]; exact one_ne_zero
  have hvol0 : (volume : Measure (Vec 0)) ≠ 0 := by
    have h := hne
    rwa [hU, Measure.restrict_univ] at h
  have := ae_neBot.2 hne
  obtain ⟨x, hx0, hxM⟩ := hbd.exists
  rw [eq_zero_vec0 x] at hx0 hxM
  rw [ball_vec0 hδ0, volume_univ_vec0, ENNReal.toReal_one, inv_one, mul_one] at hxM
  have hfin : |u.toFun (0, t)| ≤ M := by
    have h3 := sq_le_sq.1 h2
    rw [abs_of_nonneg hx0] at h3
    linarith
  -- the two norms
  have hg : (fun z : Vec 0 × ℝ => greenWeight 0 α δ z.2 z.1 * euclideanNorm (u.grad z)) = 0 := by
    funext z
    rw [Subsingleton.elim (u.grad z) 0]
    simp [euclideanNorm, euclideanSq, dot]
  have hs : (fun x : Vec 0 => u.toFun (x, t) * greenWeight 0 α δ t x) =
      fun _ => u.toFun (0, t) := by
    funext x
    rw [eq_zero_vec0 x]
    simp [greenWeight, euclideanSq, dot]
  have hvolB : volume.restrict (ball (0 : Vec 0) (1 / δ)) = volume := by
    rw [hU, Measure.restrict_univ]
  rw [hg, hs, eLpNorm_zero, zero_add, hvolB, eLpNorm_const _ two_ne_zero hvol0,
    volume_univ_vec0, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, one_mul]
  exact ENNReal.ofReal_le_ofReal hfin

end E7

/-- ROUTE DEVIATION (erratum E7-1): for `t ≥ t₁ = (16C)⁻¹δ⁻²` the printed bound
`∫ u(t)² ≤ Ce^{-c'δ²t}δ^{-d}` (AKM.txt 30573-30579) is replaced by (E.22) at a good time
`s ∈ (t₁/2, t₁)`, which gives `∫ u(s)² (s + δ²)^{d/2} ≤ 2K₁M²`, and the decay
`∫ u(τ)² ≤ e^{-δ²(τ-s)/64} ∫ u(s)²` from Poincaré's inequality and Lemma E.4 with `ψ ≡ 1`
(AKM.txt 30565-30572; `E7.energy_decay`, `E7.late_decay`); (E.23) is then integrated on
`(0, t] = (0, s] ∪ (s, t]` (`E7.late_int`, `E7.late_step`, `E7.E22_ae`).

**Lemma E.7** (AKM.txt 30457-30599), (E.20): there is `δ₀(d, Λ) > 0` and, for each
`α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)` such that for `δ ∈ (0, δ₀]`, every solution `u` in
`(0, ∞) × B_{1/δ}` with zero lateral data, `supp u(0, ·) ⊆ B_δ` and `0 ≤ u(0, ·) ≤ M|B_δ|⁻¹`
satisfies `‖ψ ∇u‖_{L²((0,t) × B_{1/δ})} + ‖u(t, ·) ψ(t, ·)‖_{L²(B_{1/δ})} ≤ CM(t + δ²)^{d/4}`.

Proof (`d ≥ 1`, `E7.lemma_E_7_pos`), with `δ₀ = 1/2`: (E.25) (AKM.txt 30543-30548;
`E7.E25_ball`, a Filled gap with FORM forced by the library) and (E.26) (AKM.txt 30580-30599;
`E7.E26_full`, `E7.Hyp.slice_L1`, which gives `m_t ≤ M`) on the whole ball; (E.23) from the
initial time (AKM.txt 30510-30518, 30559-30564; `E7.E23_zero`); (E.24) for `τ < t₁` by (E.25)
when `τ ≤ δ²` and by Lemma E.5 with `q = 1` otherwise (AKM.txt 30521-30551; `E7.E5_cyl`,
`E7.Phi_early`); (E.22) for `t < t₁` by integrating (E.23) and (E.24) (AKM.txt 30559-30565;
`E7.spaceTime_early`, `E7.E22_early`); for `t ≥ t₁`, the route of erratum E7-1 above.

Filled gap (AKM.txt 30484-30491): (E.22) holds for almost every `t`; it is passed to every
`t > 0` by monotonicity of the gradient term and, for the slice term, by the weak continuity of
`u` and the weak lower semicontinuity of the `L²` norm (`E7.grad_every`, `E7.slice_every`).

FORM (forced): d = 0 is outside the printed proof; it is the separate case
`E7.lemma_E_7_zero` (`C = 1`). -/
theorem lemma_E_7 (d : ℕ) (Λ : ℝ) : lemmaE7_statement d Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact E7.lemma_E_7_zero Λ
  · exact E7.lemma_E_7_pos hd

end QSH
