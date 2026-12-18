import QuantitativeStochasticHomogenization.AppE.LemmaE5Steps
import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Lemma E.5

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E, Lemma E.5 (pp. 503–504): for `q ∈ (0, 2]` and `ε > 0` there is `C(q, ε, d, Λ)`
such that every solution of `(∂ₜ - ∇·a∇)u = 0` in `V = (-εr², 0) × B_r` satisfies (E.15),
`‖u(0, ·)‖_{L̲²(B_{r/2})} ≤ C ‖u‖_{L̲^q(V)}`.

The steps are in `AppE/LemmaE5Steps.lean` (namespace `QSH.E5`):

* (E.17): `E5.energy_E17`, from Lemma E.4 (`lemma_E_4_closedBall`) with the cutoff
  `η = E5.cylEta` and Young's `ε = 1/4`;
* Hölder's and Sobolev's inequalities on each time slice: `E5.holder_sobolev_slice`, from the
  Sobolev inequality with the exponent `2_*` for `H¹₀(B_R)` (`E5.sobolev_H01`);
* (E.16): `E5.E16_raw` (integration in time), `E5.E16` (normalized, `dμ = |V|⁻¹ dx dt`);
* Lemma E.6: `E5.E6_step` (`reverseHolder_improvement`);
* (E.15) by Lemma E.4: `E5.E15_of_L2`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH

namespace E5

variable {d : ℕ}

/-- Lemma E.5 for `d ≥ 1`. -/
theorem lemma_E_5_pos (hd : 0 < d) (Λ : ℝ) : lemmaE5_statement d Λ := by
  intro q hq ε hε
  obtain ⟨Cf, hCf, hE15⟩ := E15_of_L2 (d := d) Λ hε
  obtain ⟨C6, hC6⟩ := E6_step hd Λ hε hq.1 hq.2
  refine ⟨Cf * C6, fun a r hr u hu => ?_⟩
  calc _ ≤ ENNReal.ofReal Cf *
        eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε (19 / 30))) :=
        hE15 a r hr u hu
    _ ≤ ENNReal.ofReal Cf * (C6 * eLpNorm u.toFun (ENNReal.ofReal q) (muV r ε)) :=
        mul_le_mul' le_rfl (hC6 a r hr u hu)
    _ = _ := by
        rw [ENNReal.ofReal_mul hCf, ENNReal.ofReal_coe_nnreal, mul_assoc]
        rfl

private theorem H01_vec0' {U : Set (Vec 0)} (hU : U = univ) (f : Vec 0 → ℝ) (g : Vec 0 → Vec 0) :
    H01 U f g := by
  subst hU
  exact H01_vec0 f g

/-- On `Vec 0`, the set integral over the whole space is the value at `0`. Used by Lemma E.7. -/
theorem setIntegral_vec0 {U : Set (Vec 0)} (hU : U = univ) (f : Vec 0 → ℝ) :
    ∫ x in U, f x = f 0 := by
  subst hU
  rw [Measure.restrict_univ, integral_vec0]

/-- **Lemma E.5 for `d = 0`.** Difference of form: d = 0 is outside the printed proof (no Sobolev
step). Here `B_r` is a point and `∇ = 0`; Lemma E.4 with
`ψ = 1` gives `u(t)² ≤ u(s)²` for almost every `s ≤ t`, and weak continuity at `t = 0` gives
`|u(0)| ≤ |u(s)|` for almost every `s`, so (E.15) holds with `C = 1` (normalized norms). -/
theorem lemma_E_5_zero (Λ : ℝ) : lemmaE5_statement 0 Λ := by
  intro q hq ε hε
  refine ⟨1, fun a r hr u hu => ?_⟩
  have hU : ball (0 : Vec 0) r = univ := ball_vec0 hr
  have hU2 : ball (0 : Vec 0) (r / 2) = univ := ball_vec0 (by positivity)
  set J := Ioo (-(ε * r ^ 2)) 0 with hJdef
  let v := PDE.Parabolic.NashLower.restrictParH1 (subset_rfl : ball (0 : Vec 0) r ⊆ _)
    (Ioo_subset_Ioc_self : J ⊆ Ioc (-(ε * r ^ 2)) 0) u
  have hv := isParabolicSolution_restrict_Ioo hu
  set ψ : Vec 0 × ℝ → ℝ := fun _ => 1 with hψdef
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const
  have hgψ : ∀ z, PDE.parSpaceGrad ψ z = 0 := fun z => Subsingleton.elim _ _
  have htψ : ∀ z, PDE.parTimeDeriv ψ z = 0 := fun z => by
    simp [PDE.parTimeDeriv, hψdef]
  have hH : ∀ᵐ t ∂(volume.restrict J), H01 (ball (0 : Vec 0) r)
      (fun x => v.toFun (x, t) * ψ (x, t))
      (fun x => ψ (x, t) • v.grad (x, t) + v.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) :=
    Eventually.of_forall fun t => H01_vec0' hU _ _
  obtain ⟨T, hTJ, hTnull, hT⟩ := lemma_E_4_closedBall 0 Λ a r (-(ε * r ^ 2)) 0 v ψ univ hv
    isOpen_univ (subset_univ _) hψ.contDiffOn hH (1 / 4) (by norm_num) (by norm_num)
  have hsq : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → u.toFun (0, t) ^ 2 ≤ u.toFun (0, s) ^ 2 := by
    intro s hs t ht hst
    have h := hT s hs t ht hst
    have hR : ∫ z in ball (0 : Vec 0) r ×ˢ Ioc s t, v.toFun z ^ 2 *
        (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ z) +
          ψ z * PDE.parTimeDeriv ψ z) = 0 := by
      simp [hgψ, htψ, euclideanSq, dot]
    have e : ∀ τ, ∫ x in ball (0 : Vec 0) r, (v.toFun (x, τ) * ψ (x, τ)) ^ 2 = u.toFun (0, τ) ^ 2 :=
      fun τ => by
        rw [setIntegral_vec0 hU]
        simp [v, hψdef]
    rw [hR, e, e] at h
    have h2 := (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (integral_nonneg fun z => mul_nonneg (by simp [euclideanSq, dot]) (sq_nonneg _)))).trans h
    linarith
  -- weak continuity at `t = 0`
  have h0I : (0 : ℝ) ∈ Ioc (-(ε * r ^ 2)) 0 :=
    ⟨by have := mul_pos hε (pow_pos hr 2); linarith, le_rfl⟩
  have hL2c : PDE.IsL2c (ball (0 : Vec 0) r) (fun _ => (1 : ℝ)) := by
    refine ⟨?_, univ, (Set.subsingleton_of_subsingleton).isCompact, hU.symm.subset,
      fun x hx => absurd (mem_univ x) hx⟩
    exact memLp_const _
  have hcont := u.weakCont _ hL2c
  have hfun : ∀ τ, ∫ x in ball (0 : Vec 0) r, u.toFun (x, τ) * 1 = u.toFun (0, τ) := fun τ => by
    rw [setIntegral_vec0 hU, mul_one]
  have hle0 : ∀ s ∈ T, u.toFun (0, 0) ^ 2 ≤ u.toFun (0, s) ^ 2 := by
    intro s hs
    have hs0 : s < 0 := (hTJ hs).2
    have hex : ∀ n : ℕ, ∃ t ∈ T, max s (-(1 / ((n : ℝ) + 1))) < t ∧ t < 0 := by
      intro n
      by_contra h
      push Not at h
      have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hm : max s (-(1 / ((n : ℝ) + 1))) < 0 := max_lt hs0 (by linarith)
      have hsub : Ioo (max s (-(1 / ((n : ℝ) + 1)))) 0 ⊆ J \ T := fun t ht =>
        ⟨⟨(hTJ hs).1.trans ((le_max_left _ _).trans_lt ht.1), ht.2⟩,
          fun hT' => (not_le.2 ht.2) (h t hT' ht.1)⟩
      have h0 := measure_mono_null hsub hTnull
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
      linarith
    choose t ht using hex
    have htlim : Tendsto t atTop (𝓝[Ioc (-(ε * r ^ 2)) 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        ⟨(hTJ (ht n).1).1, (ht n).2.2.le⟩⟩
      have hn : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
        rwa [neg_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn tendsto_const_nhds
        (fun n => ((le_max_right _ _).trans_lt (ht n).2.1).le) (fun n => (ht n).2.2.le)
    have hlim := ((hcont 0 h0I).tendsto).comp htlim
    simp only [Function.comp_def, hfun] at hlim
    exact le_of_tendsto' (hlim.pow 2) fun n =>
      hsq s hs (t n) (ht n).1 ((le_max_left _ _).trans_lt (ht n).2.1).le
  -- the norms
  have hL : normalizedLqNorm (ball (0 : Vec 0) (r / 2)) 2
      (fun x => ENNReal.ofReal |u.toFun (x, 0)|) = ENNReal.ofReal |u.toFun (0, 0)| := by
    unfold normalizedLqNorm
    rw [hU2, volume_univ_vec0, inv_one, one_mul, Measure.restrict_univ,
      show (fun x : Vec 0 => ENNReal.ofReal |u.toFun (x, 0)| ^ (2 : ℝ)) =
        fun _ => ENNReal.ofReal |u.toFun (0, 0)| ^ (2 : ℝ) from
        funext fun x => by rw [eq_zero_vec0 x],
      lintegral_const, volume_univ_vec0, mul_one, ← ENNReal.rpow_mul]
    norm_num
  rw [hL, ENNReal.ofReal_one, one_mul]
  have hμ1 : muV (d := 0) r ε univ = 1 := by
    rw [muV, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (volume_cyl_ne_zero hr hε) (volume_cyl_ne_top hr)
  have hμ0 : muV (d := 0) r ε ≠ 0 := fun h => by
    rw [h, Measure.coe_zero, Pi.zero_apply] at hμ1; exact zero_ne_one hμ1
  have hconst : eLpNorm (fun _ : Vec 0 × ℝ => u.toFun (0, 0)) (ENNReal.ofReal q) (muV r ε) =
      ENNReal.ofReal |u.toFun (0, 0)| := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hq.1).ne' hμ0, hμ1, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal_abs]
  rw [← hconst]
  change eLpNorm (fun _ : Vec 0 × ℝ => u.toFun (0, 0)) (ENNReal.ofReal q) (muV r ε) ≤
    eLpNorm u.toFun (ENNReal.ofReal q) (muV r ε)
  refine eLpNorm_mono_ae aestronglyMeasurable_const
    (?_ : ∀ᵐ z ∂(muV (d := 0) r ε), ‖u.toFun (0, 0)‖ ≤ ‖u.toFun z‖)
  unfold muV
  have hae : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec 0) r ×ˢ J)), z.2 ∈ T := by
    rw [ae_restrict_iff' ((measurableSet_ball_zero r).prod measurableSet_Ioo)]
    refine (ae_iff).2 (measure_mono_null (t := univ ×ˢ (J \ T)) (fun z hz => ?_) ?_)
    · exact ⟨mem_univ _, (not_imp.1 hz).1.2, (not_imp.1 hz).2⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hTnull, mul_zero]
  refine (Measure.ae_smul_measure hae _).mono fun z hz => ?_
  obtain ⟨x, τ⟩ := z
  rw [eq_zero_vec0 x, Real.norm_eq_abs, Real.norm_eq_abs]
  exact sq_le_sq.1 (hle0 τ hz)

end E5

/-- **Lemma E.5** (pp. 503–504), (E.15): for `q ∈ (0, 2]` and `ε > 0` there is
`C(q, ε, d, Λ)` with `‖u(0, ·)‖_{L̲²(B_{r/2})} ≤ C ‖u‖_{L̲^q(V)}` for every solution `u` of
`(∂ₜ - ∇·a∇)u = 0` in `V = (-εr², 0) × B_r`.

Proof (the book's, `d ≥ 1`, `E5.lemma_E_5_pos`): (E.17) from Lemma E.4 with the cutoff `η`
(`E5.energy_E17`); Hölder's and Sobolev's inequalities with `2_*` (`E5.holder_sobolev_slice`)
integrated in time give (E.16) with `p(d) = 4 - 4/2_* > 2` and the factor `(σ - σ')⁻¹`
(`E5.E16_raw`, `E5.E16`); Lemma E.6 with `dμ = |V|⁻¹ dx dt` (`E5.E6_step`); (E.15) by Lemma E.4
as in (E.17) (`E5.E15_of_L2`).
Filled gap: Lemma E.6 bounds `‖u‖_{L^{p(d)}((19/30)V; μ)}`; the printed `L²` norm follows from
`‖·‖_{L²(μ)} ≤ ‖·‖_{L^{p(d)}(μ)}`, since `μ = |V|⁻¹dxdt` has mass `≤ 1` (`eLpNorm_muV_mono_exponent`).

Departure from the printed proof (erratum E5-2): the cutoff bound is
`|∇η|² + |∂ₜη| ≤ C₀ max(1, 1/ε)/(r²(σ - σ')²)` in place of the printed `16/(εr²(σ - σ')²)`
(`E5.cylM`, `E5.euclideanSq_grad_cylEta_le`, `E5.abs_timeDeriv_cylEta_le`); the numerical
constant `C₀ = 1024 + 2B` is the library cutoff's (the canonical ball cutoff times a smooth time
ramp; `B` bounds the derivative of the smooth transition profile).

Departure from the printed proof (erratum E5-1): Lemma E.6 is applied on `U = (9/10)V`, where
`u ∈ L^{p(d)}` by (E.16), with the family `S'(σ) = φ(σ)V`, `φ(σ) = 1/2 + (σ - 1/2)(4/5)`, whose
(E.18) is (E.16) with `A` multiplied by `5/4`; the conclusion is on `φ(2/3)V = (19/30)V`, and
(E.15) follows by Lemma E.4 on that cylinder (`E5.E6_step`, `E5.E15_of_L2`). Filled gap: for `q = 2`
the `L²` bound on `(19/30)V` is immediate (Lemma E.6 needs `q < 2`).

Difference of form: d = 0 is outside the printed proof (no Sobolev step); it is the separate case
`E5.lemma_E_5_zero`: Lemma E.4 with `ψ = 1` and weak continuity at `t = 0` give
`|u(0)| ≤ |u(s)|` for almost every `s`, so (E.15) holds with `C = 1`. -/
theorem lemma_E_5 (d : ℕ) (Λ : ℝ) : lemmaE5_statement d Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact E5.lemma_E_5_zero Λ
  · exact E5.lemma_E_5_pos hd Λ

end QSH
