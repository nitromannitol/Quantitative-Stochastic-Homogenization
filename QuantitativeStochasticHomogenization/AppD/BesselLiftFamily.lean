import QuantitativeStochasticHomogenization.AppD.BesselLiftOperator

/-!
# Appendix D, the corrected (D.25): the family `∂^ν (1 - Δ)^{-M} u`

Part of the filled gap for the corrected (D.25) (ERRATUM E-D.25, `besselLift_statement`). For `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p`, with `N = ‖u‖_{W^{-(m+β),p}} < ∞` and
`m < 2M`, the family
`G_ν = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} ∂^ν (u ∗ Φ(t, ·)) dt` (`besselFamily`), `|ν| ≤ 2M - m - 1`:

* is in `L^p` with `‖G_ν‖_{L^p} ≤ ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} ‖∂^ν (u ∗ Φ(t))‖_{L^p} dt`
  (Minkowski, `lintegral_rpow_lintegral_le`), finite by the decay of `BesselLiftHeatDecay.lean`, integrable at
  `t = 0` since `|ν| + m + β < 2M` (`exists_lintegral_eLpNorm_distribHeatFlowDeriv_le`, which
  gives `‖G_ν‖_{L^p} ≤ C_ν N`);
* pairs with tests by Fubini (`integral_besselFamily_mul_eq`), so that `G_{iν}` is the weak
  derivative `∂_i G_ν` (the pairing transfer of `BesselLiftPairing.lean`) and `G = (G_ν)` is a Sobolev family of
  order `2M - m - 1` (`IsSobolevFamilyLp`);
* `∫ G_{[]} χ = ⟨u, B_M ∗ χ⟩` for tests `χ` (`integral_besselFamily_nil_mul_eq`).

All of it is collected in `exists_besselFamily`, which states the `L^p` bound for `F = G_{[]}`
only (the bound used through the observation of Proposition D.5).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The family -/

/-- `G_ν = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} ∂^ν (u ∗ Φ(t, ·)) dt` for `u = ∑_{l ∈ S} ∂^l f_l`, the
derivative `∂^ν (1 - Δ)^{-M} u` (`M ≥ 1`). -/
def besselFamily (M : ℕ) (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
    (ν : List (Fin d)) (x : Vec d) : ℝ :=
  ((M - 1)! : ℝ)⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) * distribHeatFlowDeriv S f ν t x

/-- A jointly measurable version of `(t, x) ↦ ∂^ν (u ∗ Φ(t, ·))(x)` on `t > 0`, for measurable
`f_l`. -/
theorem exists_measurable_distribHeatFlowDeriv {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, AEStronglyMeasurable (f l) volume)
    (ν : List (Fin d)) :
    ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, distribHeatFlowDeriv S f ν t x = H (t, x) := by
  have h : ∀ l : S, ∃ H : ℝ × Vec d → ℝ, Measurable H ∧ ∀ t, 0 < t → ∀ x,
      kconv (heatKernelDeriv t (l.1 ++ ν)) (f l.1) x = H (t, x) := fun l =>
    exists_measurable_kconv_heatKernelDeriv _ (hf l.1 l.2)
  choose H hHm hH using h
  refine ⟨fun z => ∑ l : S, H l z, Finset.measurable_sum _ fun l _ => hHm l, fun t ht x => ?_⟩
  simp only [distribHeatFlowDeriv]
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun l _ => hH l t ht x

/-! ## The bound in `L^p` -/

/-- `t^{M-1} e^{-t} (t^{-a} + 1)` is integrable on `(0, ∞)` for `a < M`, `M ≥ 1`. -/
private theorem integrableOn_pow_mul_exp_neg_rpow_add_one {M : ℕ} (hM : 1 ≤ M) {a : ℝ}
    (ha : a < M) :
    IntegrableOn (fun t : ℝ => t ^ (M - 1) * Real.exp (-t) * (t ^ (-a) + 1)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((M - a) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  refine (h1.add (integrableOn_pow_mul_exp_neg (M - 1))).congr_fun (fun t ht => ?_)
    measurableSet_Ioi
  have ht0 : 0 < t := ht
  have e : t ^ (M - 1) = t ^ ((M : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hM, Nat.cast_one]
  rw [Pi.add_apply, e, show (M : ℝ) - a - 1 = ((M : ℝ) - 1) + -a by ring, Real.rpow_add ht0]
  ring

/-- **The time integral of the decay of the heat flow**: for `p ∈ (1, ∞)`, `β ∈ (0, 1)` and
`|ν| + m + β < 2M` there is `K` with
`∫_0^∞ t^{M-1} e^{-t} ‖∂^ν (u ∗ Φ(t))‖_{L^p} dt ≤ K ‖u‖_{W^{-(m+β),p}}` for `f_l ∈ L^p`. -/
theorem exists_lintegral_eLpNorm_distribHeatFlowDeriv_le {p : ℝ} (hp : 1 < p) (m : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℕ} (ν : List (Fin d))
    (hν : (ν.length : ℝ) + m + β < 2 * M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
          eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal K * negativeFractionalSobolevNormDistrib m β p S f := by
  have hM : 1 ≤ M := by
    have h0 : (0 : ℝ) < M := by
      have h1 := Nat.cast_nonneg (α := ℝ) ν.length
      have h2 := Nat.cast_nonneg (α := ℝ) m
      linarith
    have h3 : 0 < M := by exact_mod_cast h0
    omega
  obtain ⟨C, hC, hD⟩ := exists_eLpNorm_distribHeatFlowDeriv_le (d := d) hp m hβ0 hβ1 ν
  set a : ℝ := ((ν.length : ℝ) + m + β) / 2 with ha
  have haM : a < M := by rw [ha]; linarith
  have hI := integrableOn_pow_mul_exp_neg_rpow_add_one hM haM
  set J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) * (t ^ (-a) + 1) with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : 0 < t := ht
    positivity
  refine ⟨C * J, mul_nonneg hC hJ0, fun S f hf => ?_⟩
  set N := negativeFractionalSobolevNormDistrib m β p S f
  have hgm : Measurable fun t : ℝ =>
      ENNReal.ofReal (C * (t ^ (M - 1) * Real.exp (-t) * (t ^ (-a) + 1))) :=
    (measurable_const.mul (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      measurable_neg)).mul ((measurable_id.pow_const _).add measurable_const))).ennreal_ofReal
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
          eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (C * (t ^ (M - 1) * Real.exp (-t) * (t ^ (-a) + 1))) * N := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        refine (mul_le_mul' le_rfl (hD S f hf t ht0)).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have e : -((ν.length : ℝ) + m + β) / 2 = -a := by rw [ha]; ring
        rw [e]
        congr 2
        ring
    _ = ENNReal.ofReal (C * J) * N := by
        rw [lintegral_mul_const _ hgm, ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul C)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
            have : 0 < t := ht
            positivity)), integral_const_mul]

/-- `(∫ (c G)^p)^{1/p} = c (∫ G^p)^{1/p}` for `c < ∞`, `p > 0`. -/
private theorem lintegral_const_mul_rpow {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (G : Vec d → ℝ≥0∞) :
    (∫⁻ x, (c * G x) ^ p) ^ (1 / p) = c * (∫⁻ x, G x ^ p) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **`G_ν ∈ L^p`** (Minkowski): if `I = ∫_0^∞ t^{M-1} e^{-t} ‖∂^ν (u ∗ Φ(t))‖_{L^p} dt < ∞`,
then `G_ν ∈ L^p` with `‖G_ν‖_{L^p} ≤ ((M-1)!)⁻¹ I`. -/
theorem memLp_besselFamily_of_lintegral {p : ℝ} (hp : 1 < p) (M : ℕ)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) (ν : List (Fin d))
    (hint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume < ⊤) :
    MemLp (besselFamily M S f ν) (ENNReal.ofReal p) volume ∧
      eLpNorm (besselFamily M S f ν) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
            eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨H, hHm, hH⟩ :=
    exists_measurable_distribHeatFlowDeriv (fun l hl => (hf l hl).aestronglyMeasurable) ν
  have hc0 : 0 ≤ ((M - 1)! : ℝ)⁻¹ := by positivity
  set Fx : Vec d × ℝ → ℝ := fun q => q.2 ^ (M - 1) * Real.exp (-q.2) * H (q.2, q.1) with hFx
  have hFm : Measurable Fx :=
    ((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
      measurable_snd.neg)).mul (hHm.comp (measurable_snd.prodMk measurable_fst))
  have hGx : ∀ x, besselFamily M S f ν x =
      ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), Fx (x, t) := fun x => by
    simp only [besselFamily]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hFx]
    rw [hH t ht x]
  have hGm : AEStronglyMeasurable (besselFamily M S f ν) volume := by
    rw [show besselFamily M S f ν = fun x => ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), Fx (x, t)
      from funext hGx]
    exact ((hFm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).const_mul _).aestronglyMeasurable
  have hE : ∀ g : Vec d → ℝ, AEStronglyMeasurable g volume →
      eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp0.le]
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) with hw
  have hpt : ∀ x, ‖besselFamily M S f ν x‖ₑ ≤
      ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ∫⁻ t in Ioi (0 : ℝ), w t * ‖H (t, x)‖ₑ := fun x => by
    rw [hGx, enorm_mul, Real.enorm_eq_ofReal_abs (((M - 1)! : ℝ)⁻¹), abs_of_nonneg hc0]
    refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_))
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [hFx, hw]
    rw [enorm_mul (t ^ (M - 1) * Real.exp (-t)),
      Real.enorm_eq_ofReal_abs (t ^ (M - 1) * Real.exp (-t)), abs_of_nonneg (by positivity)]
  have hMk : Measurable (Function.uncurry fun (x : Vec d) (t : ℝ) => w t * ‖H (t, x)‖ₑ) :=
    (((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
      measurable_snd.neg)).ennreal_ofReal).mul
      (hHm.comp (measurable_snd.prodMk measurable_fst)).enorm
  have hb : eLpNorm (besselFamily M S f ν) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ∫⁻ t in Ioi (0 : ℝ),
        w t * eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume := by
    rw [hE _ hGm]
    calc (∫⁻ x, ‖besselFamily M S f ν x‖ₑ ^ p) ^ (1 / p)
        ≤ (∫⁻ x, (ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), w t * ‖H (t, x)‖ₑ) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp0.le)
            (one_div_nonneg.mpr hp0.le)
      _ = ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ *
            (∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), w t * ‖H (t, x)‖ₑ) ^ p) ^ (1 / p) :=
          lintegral_const_mul_rpow hp0 ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x, (w t * ‖H (t, x)‖ₑ) ^ p) ^ (1 / p) :=
          mul_le_mul' le_rfl (lintegral_rpow_lintegral_le hp.le hMk)
      _ = _ := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [lintegral_const_mul_rpow hp0 ENNReal.ofReal_ne_top,
            hE _ (memLp_distribHeatFlowDeriv hp hf ν ht).aestronglyMeasurable]
          congr 3
          funext x
          rw [hH t ht x]
  exact ⟨lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint), hb⟩

/-! ## Pairings with tests -/

/-- **Fubini for the family**: under the integrability of `memLp_besselFamily_of_lintegral`, for
`χ ∈ L^{p/(p-1)}`,
`∫ G_ν χ = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} ∫ ∂^ν (u ∗ Φ(t)) χ dt`. -/
theorem integral_besselFamily_mul_eq {p : ℝ} (hp : 1 < p) (M : ℕ)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) (ν : List (Fin d))
    (hint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume < ⊤)
    {χ : Vec d → ℝ} (hχ : MemLp χ (ENNReal.ofReal (p / (p - 1))) volume) :
    ∫ x, besselFamily M S f ν x * χ x = ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ),
      t ^ (M - 1) * Real.exp (-t) * ∫ x, distribHeatFlowDeriv S f ν t x * χ x := by
  have hab : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  obtain ⟨H, hHm, hH⟩ :=
    exists_measurable_distribHeatFlowDeriv (fun l hl => (hf l hl).aestronglyMeasurable) ν
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      (eLpNorm (fun x => H (t, x)) (ENNReal.ofReal p) volume *
        eLpNorm χ (ENNReal.ofReal (p / (p - 1))) volume) < ⊤ := by
    have e : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
        (eLpNorm (fun x => H (t, x)) (ENNReal.ofReal p) volume *
          eLpNorm χ (ENNReal.ofReal (p / (p - 1))) volume) =
        ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
          eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume *
            eLpNorm χ (ENNReal.ofReal (p / (p - 1))) volume := fun t ht => by
      rw [← mul_assoc]
      congr 3
      funext x
      exact (hH t ht x).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_mul_const' _ _ hχ.eLpNorm_ne_top]
    exact ENNReal.mul_lt_top hint hχ.eLpNorm_lt_top
  have hFi := integrable_bessel_prod hab M (Φ := fun q : Vec d × ℝ => H (q.2, q.1))
    (hHm.comp (measurable_snd.prodMk measurable_fst)) hχ.aestronglyMeasurable hfin
  set F : Vec d × ℝ → ℝ := fun q => q.2 ^ (M - 1) * Real.exp (-q.2) * (H (q.2, q.1) * χ q.1)
    with hF
  have hsw : ∀ x, besselFamily M S f ν x * χ x =
      ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), F (x, t) := fun x => by
    rw [besselFamily, mul_assoc, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hF]
    rw [hH t ht x]
    ring
  calc ∫ x, besselFamily M S f ν x * χ x
      = ∫ x, ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), F (x, t) :=
        integral_congr_ae (Eventually.of_forall hsw)
    _ = ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ x, F (x, t) := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = _ := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [hF]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [hH t ht x]

/-- **The weak derivatives**: under the integrability of `memLp_besselFamily_of_lintegral` for `l`
and for `i :: l`, `G_{i :: l}` is the weak derivative `∂_i G_l`, by Fubini and the pairing
transfer (`integral_distribHeatFlowDeriv_mul`), `∂^l ∂_i = ∂_i ∂^l` on tests. -/
theorem hasWeakPartialDerivative_besselFamily {p : ℝ} (hp : 1 < p) (M : ℕ)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) (l : List (Fin d)) (i : Fin d)
    (hint₁ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      eLpNorm (distribHeatFlowDeriv S f l t) (ENNReal.ofReal p) volume < ⊤)
    (hint₂ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      eLpNorm (distribHeatFlowDeriv S f (i :: l) t) (ENNReal.ofReal p) volume < ⊤) :
    HasWeakPartialDerivative univ i (besselFamily M S f l) (besselFamily M S f (i :: l)) := by
  have h1 := (memLp_besselFamily_of_lintegral hp M hf l hint₁).1
  have h2 := (memLp_besselFamily_of_lintegral hp M hf (i :: l) hint₂).1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [ENNReal.one_le_ofReal]; exact hp.le
  refine ⟨(h1.locallyIntegrable hp1).locallyIntegrableOn _,
    (h2.locallyIntegrable hp1).locallyIntegrableOn _, fun χ hχ => ?_⟩
  have hχs : ContDiff ℝ ∞ χ := hχ.1
  have hχd := foldr_coordinateDerivative_smooth hχs hχ.2.1 [i]
  simp only [List.foldr_cons, List.foldr_nil] at hχd
  have hq1 : MemLp (coordinateDerivative i χ) (ENNReal.ofReal (p / (p - 1))) volume :=
    hχd.1.continuous.memLp_of_hasCompactSupport hχd.2
  have hq2 : MemLp χ (ENNReal.ofReal (p / (p - 1))) volume :=
    hχs.continuous.memLp_of_hasCompactSupport hχ.2.1
  rw [Measure.restrict_univ, integral_besselFamily_mul_eq hp M hf l hint₁ hq1,
    integral_besselFamily_mul_eq hp M hf (i :: l) hint₂ hq2, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have e : l.foldr coordinateDerivative (coordinateDerivative i χ) =
      (i :: l).foldr coordinateDerivative χ := by
    have e1 : l.foldr coordinateDerivative (coordinateDerivative i χ) =
        (l ++ [i]).foldr coordinateDerivative χ := by
      rw [List.foldr_append]
      rfl
    rw [e1]
    exact foldr_coordinateDerivative_perm hχs (List.perm_append_singleton i l)
  rw [integral_distribHeatFlowDeriv_mul hp hf l ht hχd.1 hχd.2,
    integral_distribHeatFlowDeriv_mul hp hf (i :: l) ht hχs hχ.2.1, e, List.length_cons,
    pow_succ]
  ring

/-- **The pairing identity** `∫ G_{[]} χ = ⟨u, B_M ∗ χ⟩` for tests `χ`, under the integrability
of `memLp_besselFamily_of_lintegral` for `ν = []`. -/
theorem integral_besselFamily_nil_mul_eq {p : ℝ} (hp : 1 < p) (M : ℕ)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (hint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      eLpNorm (distribHeatFlowDeriv S f [] t) (ENNReal.ofReal p) volume < ⊤)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    ∫ x, besselFamily M S f [] x * χ x = distribPairing S f (kconv (besselKernel M) χ) := by
  have hχq : MemLp χ (ENNReal.ofReal (p / (p - 1))) volume :=
    hχ.continuous.memLp_of_hasCompactSupport hcχ
  have hψ : ∀ l : List (Fin d), ContDiff ℝ ∞ (l.foldr coordinateDerivative χ) ∧
      HasCompactSupport (l.foldr coordinateDerivative χ) := fun l =>
    foldr_coordinateDerivative_smooth hχ hcχ l
  have hpt : ∀ t ∈ Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) *
      ∫ x, distribHeatFlowDeriv S f [] t x * χ x =
      ∑ l ∈ S, (-1) ^ l.length * (t ^ (M - 1) * Real.exp (-t) *
        ∫ x, f l x * heatSmooth t (l.foldr coordinateDerivative χ) x) := by
    intro t ht
    rw [integral_distribHeatFlowDeriv_mul hp hf [] ht hχ hcχ]
    simp only [List.length_nil, pow_zero, one_mul, List.foldr_nil, distribPairing,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [foldr_coordinateDerivative_heatSmooth ht hχ hcχ l]
    ring
  rw [integral_besselFamily_mul_eq hp M hf [] hint hχq, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_finsetSum _ fun l hl =>
      ((integral_mul_besselSmooth_eq M hp (hf l hl) (hψ l).1.continuous (hψ l).2).1.const_mul _),
    Finset.mul_sum]
  unfold distribPairing
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [foldr_coordinateDerivative_kconv (integrable_besselKernel M).locallyIntegrable hχ hcχ l]
  have e : ∫ x, f l x * kconv (besselKernel M) (l.foldr coordinateDerivative χ) x =
      ∫ x, f l x * besselSmooth M (l.foldr coordinateDerivative χ) x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only
      rw [kconv_besselKernel_eq M (hψ l).1 (hψ l).2 x])
  rw [e, (integral_mul_besselSmooth_eq M hp (hf l hl) (hψ l).1.continuous (hψ l).2).2,
    integral_const_mul]
  ring

/-! ## Collected -/

/-- **(R2) The family of `F = (1 - Δ)^{-M} u`**: for `p ∈ (1, ∞)`, `β ∈ (0, 1)` and `m < 2M`
there is `C` such that for `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p`, `N = ‖u‖_{W^{-(m+β),p}} < ∞`:
`(G_ν)` is a Sobolev family of order `2M - m - 1` with `G_{[]} = F`, `∫ F χ = ⟨u, B_M ∗ χ⟩` for
tests `χ`, and `‖F‖_{L^p} ≤ C N` (the `L^p` bound for `F = G_{[]}` only; each `G_ν` is in `L^p`). -/
theorem exists_besselFamily {p : ℝ} (hp : 1 < p) (m : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {M : ℕ} (hmM : m < 2 * M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
      negativeFractionalSobolevNormDistrib m β p S f < ⊤ →
        IsSobolevFamilyLp p (2 * M - m - 1) (besselFamily M S f []) (besselFamily M S f) ∧
        (∀ χ : Vec d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
          ∫ x, besselFamily M S f [] x * χ x =
            distribPairing S f (kconv (besselKernel M) χ)) ∧
        eLpNorm (besselFamily M S f []) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f := by
  have hM : 1 ≤ M := by omega
  have hlen : ∀ ν : List (Fin d), ν.length ≤ 2 * M - m - 1 →
      (ν.length : ℝ) + m + β < 2 * M := fun ν hν => by
    have h : ν.length + m + 1 ≤ 2 * M := by omega
    have h' : (ν.length : ℝ) + m + 1 ≤ 2 * M := by exact_mod_cast h
    linarith
  obtain ⟨K₀, hK₀, hD₀⟩ := exists_lintegral_eLpNorm_distribHeatFlowDeriv_le (d := d) hp m hβ0 hβ1
    [] (hlen [] (by simp))
  have hc0 : 0 ≤ ((M - 1)! : ℝ)⁻¹ := by positivity
  refine ⟨((M - 1)! : ℝ)⁻¹ * K₀, mul_nonneg hc0 hK₀, fun S f hf hN => ?_⟩
  have hint : ∀ ν : List (Fin d), ν.length ≤ 2 * M - m - 1 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
        eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume < ⊤ := fun ν hν => by
    obtain ⟨K, -, hD⟩ := exists_lintegral_eLpNorm_distribHeatFlowDeriv_le (d := d) hp m hβ0 hβ1
      ν (hlen ν hν)
    exact lt_of_le_of_lt (hD S f hf) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)
  have h0 : ([] : List (Fin d)).length ≤ 2 * M - m - 1 := by simp
  refine ⟨⟨rfl, fun ν hν => (memLp_besselFamily_of_lintegral hp M hf ν (hint ν hν)).1,
    fun l i hl => ?_⟩, fun χ hχ hcχ => integral_besselFamily_nil_mul_eq hp M hf (hint [] h0) hχ hcχ,
    ?_⟩
  · have hl' : (i :: l).length ≤ 2 * M - m - 1 := by simp only [List.length_cons]; omega
    exact hasWeakPartialDerivative_besselFamily hp M hf l i (hint l hl.le) (hint (i :: l) hl')
  · calc eLpNorm (besselFamily M S f []) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
              eLpNorm (distribHeatFlowDeriv S f [] t) (ENNReal.ofReal p) volume :=
          (memLp_besselFamily_of_lintegral hp M hf [] (hint [] h0)).2
      _ ≤ ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ *
            (ENNReal.ofReal K₀ * negativeFractionalSobolevNormDistrib m β p S f) :=
          mul_le_mul' le_rfl (hD₀ S f hf)
      _ = _ := by rw [ENNReal.ofReal_mul hc0, mul_assoc]

end QSH
