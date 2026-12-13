import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals

/-!
# Proposition B.13: the corrected statement, and the case `q ≤ p`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.13 (embedding between fractional Sobolev spaces), AKM.txt 28478-28485:
for a Lipschitz domain `U`, `α ∈ (0, 1)`, `β ∈ (0, α)`, `p ∈ (1, ∞)` and `q ∈ [1, ∞]` with
`β ≤ α - d (1/p - 1/q)`, `[u]_{W^{β,q}(U)} ≤ C [u]_{W^{α,p}(U)}`.

`proposition_B_13_statement` is the statement with the approved statement erratum E-B.13-bdd: `U`
is a **bounded** Lipschitz domain. As printed (Definition B.1 does not make a Lipschitz domain
bounded) the bound fails on `ℝ^d` and on half-spaces off the critical line: for `u_λ = u(·/λ)`
the ratio of the two seminorms is `λ^{α - β - d(1/p - 1/q)} → ∞` as `λ → ∞` when
`β < α - d(1/p - 1/q)`. The `k` of the printed constant `C(α, β, p, q, k, U, d)` is a print slip
(no `k` in the statement); `C` is chosen after `α, β, p, q, U, d`. `u ∈ W^{α,p}(U)` is read as
`u` measurable (the bound is trivial when the right side is `∞`), and `[·]_{W^{β,q}(U)}` is
`fractionalSeminormOn` (Definition B.3, (B.2), with the essential supremum at `q = ∞`).

This file proves the case `q ≤ p` on every bounded measurable set `U`
(`proposition_B_13_of_le`), and from it the corrected statement when `q ≤ p`
(`proposition_B_13_of_le_statement`); then the exponent condition holds for every `β < α`. The
book refers to [1, Theorem 7.58] and the extension theorem (Proposition B.14); in this case the
bound is the elementary one. With `F = |u(x) - u(y)|^p / |x - y|^{d + αp}` and `s = q/p`,
`|u(x) - u(y)|^q / |x - y|^{d + βq} = F^s |x - y|^{(α - β) q - d (1 - s)}`, and Hölder's inequality
on `U × U` with exponents `1/s` and `1/(1 - s)` leaves `∫_U ∫_U |x - y|^{(α - β)q/(1 - s) - d}`,
finite since `α > β` and `U` is bounded. For `q = p` the second factor is at most
`diam(U)^{(α - β)p}`.

The case `q > p` is the fractional Sobolev embedding and is open: the printed route needs
Proposition B.14 for `W^{α,p}`.
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem measurable_b13Norm : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- The integrand `|u(x) - u(y)|^r / |x - y|^{d + γ r}` of (B.2) on `ℝ^d × ℝ^d`. -/
private def b13Kernel (γ r : ℝ) (u : Vec d → ℝ) (z : Vec d × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (|u z.1 - u z.2| ^ r / euclideanNorm (z.1 - z.2) ^ ((d : ℝ) + γ * r))

private theorem measurable_b13Kernel (γ r : ℝ) {u : Vec d → ℝ} (hu : Measurable u) :
    Measurable (b13Kernel γ r u) := by
  unfold b13Kernel
  refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
  · exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).abs.pow_const _
  · exact (measurable_b13Norm.comp (measurable_fst.sub measurable_snd)).pow_const _

/-- The seminorm (B.2) through the kernel on the product measure. -/
private theorem fractionalSeminormOn_eq_b13 {γ r : ℝ} (hr : 0 ≤ r) {U : Set (Vec d)}
    {u : Vec d → ℝ} (hu : Measurable u) :
    fractionalSeminormOn γ (ENNReal.ofReal r) U u =
      (ENNReal.ofReal (1 - γ) * ∫⁻ z, b13Kernel γ r u z ∂(volume.restrict U).prod
        (volume.restrict U)) ^ (1 / r) := by
  simp only [fractionalSeminormOn, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hr]
  rw [lintegral_prod _ (measurable_b13Kernel γ r hu).aemeasurable]
  rfl

/-- The exponent bookkeeping: a bound `J ≤ K J'^{q/p}` on the two double integrals gives the
bound on the seminorms. -/
private theorem b13_rpow_bound {α β p q K : ℝ} (hα1 : α < 1) (hβ1 : β < 1) (hp : 0 < p)
    (hq : 0 < q) (hK : 0 ≤ K) {J J' : ℝ≥0∞} (hJ : J ≤ ENNReal.ofReal K * J' ^ (q / p)) :
    (ENNReal.ofReal (1 - β) * J) ^ (1 / q) ≤
      ENNReal.ofReal (((1 - β) * K) ^ (1 / q) * (1 - α) ^ (-(1 / p))) *
        (ENNReal.ofReal (1 - α) * J') ^ (1 / p) := by
  have hα' : 0 < 1 - α := by linarith
  have hβ' : 0 < 1 - β := by linarith
  have hq1 : 0 ≤ 1 / q := by positivity
  have hp1 : 0 ≤ 1 / p := by positivity
  calc (ENNReal.ofReal (1 - β) * J) ^ (1 / q)
      ≤ (ENNReal.ofReal ((1 - β) * K) * J' ^ (q / p)) ^ (1 / q) := by
        rw [ENNReal.ofReal_mul hβ'.le, mul_assoc]
        gcongr
    _ = ENNReal.ofReal (((1 - β) * K) ^ (1 / q)) * J' ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq1, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq1]
        congr 2
        field_simp
    _ = ENNReal.ofReal (((1 - β) * K) ^ (1 / q) * (1 - α) ^ (-(1 / p))) *
          (ENNReal.ofReal (1 - α) * J') ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg hα'.le hp1, ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, ← Real.rpow_add hα', neg_add_cancel, Real.rpow_zero, mul_one]

/-- The pointwise identity behind Hölder's inequality: for `x ≠ y`,
`|Δu|^q / r^{d + βq} = (|Δu|^p / r^{d + αp})^{q/p} (r^{e})^{1 - q/p}` with
`e (1 - q/p) = (α - β) q - d (1 - q/p)`. -/
private theorem b13_pointwise {a r α β p q e : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hp : 0 < p)
    (he : e * (1 - q / p) = (α - β) * q - d * (1 - q / p)) :
    a ^ q / r ^ ((d : ℝ) + β * q) =
      (a ^ p / r ^ ((d : ℝ) + α * p)) ^ (q / p) * (r ^ e) ^ (1 - q / p) := by
  rw [Real.div_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul ha,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, he, mul_div_cancel₀ q hp.ne', div_mul_eq_mul_div,
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr]
  congr 2
  field_simp
  ring

/-- **Proposition B.13 for `q ≤ p`.** Let `U ⊆ ℝ^d` be bounded and measurable, `0 < β < α < 1`
and `1 ≤ q ≤ p < ∞`. Then there is `C(α, β, p, q, U, d)` with
`[u]_{W^{β,q}(U)} ≤ C [u]_{W^{α,p}(U)}` for every measurable `u`.

Filled gap (cited result): the print gives no proof of Proposition B.13; it cites
[1, Theorem 7.58] and the extension theorem, Proposition B.14 (AKM 28474-28476). For `q ≤ p` the
library proves it directly, by Hölder's inequality on `U × U` for bounded `U`; no printed step is
replaced (route check qa-r70). -/
theorem proposition_B_13_of_le {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {α β p q : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      fractionalSeminormOn β (ENNReal.ofReal q) U u ≤
        ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) U u := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hβ1 : β < 1 := hβα.trans hα1
  set μ : Measure (Vec d × Vec d) := (volume.restrict U).prod (volume.restrict U) with hμ
  have hae : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ U := by
    rw [hμ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hU.prod hU)] with z hz using hz
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hUb
  set θ : ℝ := d * |D| + 1 with hθ
  have hθ0 : 0 < θ := by positivity
  have hnear : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) < θ := by
    intro x hx y hy
    have h1 : euclideanNorm (x - y) ≤ d * |D| := by
      refine euclideanNorm_le_card_mul (abs_nonneg D) fun i => ?_
      calc |(x - y) i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
        _ = dist x y := (dist_eq_norm x y).symm
        _ ≤ |D| := (hD hx hy).trans (le_abs_self D)
    linarith
  -- the bound `∫∫ I ≤ K (∫∫ F)^{q/p}` on the double integrals
  suffices h : ∃ K : ℝ, 0 < K ∧ ∀ u : Vec d → ℝ, Measurable u →
      ∫⁻ z, b13Kernel β q u z ∂μ ≤ ENNReal.ofReal K * (∫⁻ z, b13Kernel α p u z ∂μ) ^ (q / p) by
    obtain ⟨K, hK, hKu⟩ := h
    refine ⟨((1 - β) * K) ^ (1 / q) * (1 - α) ^ (-(1 / p)), ?_, fun u hu => ?_⟩
    · have : 0 < 1 - β := by linarith
      have : 0 < 1 - α := by linarith
      positivity
    rw [fractionalSeminormOn_eq_b13 hq0.le hu, fractionalSeminormOn_eq_b13 hp0.le hu]
    exact b13_rpow_bound hα1 hβ1 hp0 hq0 hK.le (hKu u hu)
  rcases hqp.lt_or_eq with hlt | heq
  · -- `q < p`: Hölder's inequality with exponents `p/q` and `p/(p - q)`
    set s : ℝ := q / p with hs
    have hs1 : 0 < 1 - s := by rw [hs, sub_pos, div_lt_one hp0]; exact hlt
    set γ : ℝ := (α - β) * q / (1 - s) with hγ
    have hγ0 : 0 < γ := by have := sub_pos.2 hβα; positivity
    set e : ℝ := γ - d with he
    have he' : e * (1 - s) = (α - β) * q - d * (1 - s) := by
      rw [he, hγ, sub_mul, div_mul_cancel₀ _ hs1.ne']
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · -- in dimension zero both points coincide and the kernel vanishes
      subst hd0
      refine ⟨1, one_pos, fun u _ => ?_⟩
      have h0 : ∀ z : Vec 0 × Vec 0, b13Kernel β q u z = 0 := fun z => by
        have : z.1 = z.2 := Subsingleton.elim _ _
        simp [b13Kernel, this, Real.zero_rpow hq0.ne']
      simp [h0]
    obtain ⟨c, hc, hcθ⟩ := exists_lintegral_indicator_near_le hd hγ0
    set G : Vec d × Vec d → ℝ≥0∞ := fun z =>
      {y : Vec d | 0 < euclideanNorm (z.1 - y) ∧ euclideanNorm (z.1 - y) < θ}.indicator
        (fun y => ENNReal.ofReal (euclideanNorm (z.1 - y) ^ (γ - d))) z.2 with hG
    have hGm : Measurable G := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const (measurable_b13Norm.comp
          (measurable_fst.sub measurable_snd))).inter (measurableSet_lt
          (measurable_b13Norm.comp (measurable_fst.sub measurable_snd)) measurable_const)
      · exact ENNReal.measurable_ofReal.comp
          ((measurable_b13Norm.comp (measurable_fst.sub measurable_snd)).pow_const _)
    have hGint : ∫⁻ z, G z ∂μ ≤ ENNReal.ofReal (c * θ ^ γ) * volume U := by
      rw [hμ, lintegral_prod _ hGm.aemeasurable]
      calc ∫⁻ x in U, ∫⁻ y in U, G (x, y)
          ≤ ∫⁻ _x in U, ENNReal.ofReal (c * θ ^ γ) := by
            refine lintegral_mono fun x => (setLIntegral_le_lintegral U _).trans ?_
            exact hcθ θ hθ0 x
        _ = ENNReal.ofReal (c * θ ^ γ) * volume U := by
            rw [setLIntegral_const]
    set M : ℝ := c * θ ^ γ * (volume U).toReal with hM
    have hGM : ∫⁻ z, G z ∂μ ≤ ENNReal.ofReal M := by
      rw [hM, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hUb.measure_lt_top.ne]
      exact hGint
    refine ⟨(M + 1) ^ (1 - s), by positivity, fun u hu => ?_⟩
    have hpt : ∀ᵐ z ∂μ, b13Kernel β q u z ≤ b13Kernel α p u z ^ s * G z ^ (1 - s) := by
      filter_upwards [hae] with z hz
      by_cases hxy : z.1 = z.2
      · simp [b13Kernel, hxy, Real.zero_rpow hq0.ne']
      have hr : 0 < euclideanNorm (z.1 - z.2) := by
        rw [euclideanNorm_eq_norm_toLp]
        exact norm_pos_iff.2 fun h => hxy (sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 h))
      have hGz : G z = ENNReal.ofReal (euclideanNorm (z.1 - z.2) ^ e) := by
        simp only [hG, he, Set.indicator_apply, Set.mem_ofPred_eq, hr, hnear _ hz.1 _ hz.2,
          and_self, ite_true]
      rw [hGz, b13Kernel, b13Kernel, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hs1.le, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (b13_pointwise (abs_nonneg _) hr hp0 he').le
    calc ∫⁻ z, b13Kernel β q u z ∂μ
        ≤ ∫⁻ z, b13Kernel α p u z ^ s * G z ^ (1 - s) ∂μ := lintegral_mono_ae hpt
      _ ≤ (∫⁻ z, b13Kernel α p u z ∂μ) ^ s * (∫⁻ z, G z ∂μ) ^ (1 - s) :=
          ENNReal.lintegral_mul_norm_pow_le (measurable_b13Kernel α p hu).aemeasurable
            hGm.aemeasurable (by positivity) hs1.le (by ring)
      _ ≤ (∫⁻ z, b13Kernel α p u z ∂μ) ^ s * ENNReal.ofReal ((M + 1) ^ (1 - s)) := by
          gcongr
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs1.le]
          gcongr
          exact hGM.trans (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal ((M + 1) ^ (1 - s)) * (∫⁻ z, b13Kernel α p u z ∂μ) ^ (q / p) :=
          mul_comm _ _
  · -- `q = p`: the factor `|x - y|^{(α - β)p}` is at most `θ^{(α - β)p}`
    subst heq
    refine ⟨θ ^ ((α - β) * q), by positivity, fun u hu => ?_⟩
    rw [div_self hq0.ne', ENNReal.rpow_one, ← lintegral_const_mul _ (measurable_b13Kernel α q hu)]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with z hz
    by_cases hxy : z.1 = z.2
    · simp [b13Kernel, hxy, Real.zero_rpow hq0.ne']
    have hr : 0 < euclideanNorm (z.1 - z.2) := by
      rw [euclideanNorm_eq_norm_toLp]
      exact norm_pos_iff.2 fun h => hxy (sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 h))
    rw [b13Kernel, b13Kernel, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : euclideanNorm (z.1 - z.2) ^ ((α - β) * q) ≤ θ ^ ((α - β) * q) :=
      Real.rpow_le_rpow hr.le (hnear _ hz.1 _ hz.2).le (by have := sub_pos.2 hβα; positivity)
    set r := euclideanNorm (z.1 - z.2) with hrdef
    set a := |u z.1 - u z.2| with hadef
    have hid : a ^ q / r ^ ((d : ℝ) + β * q) =
        r ^ ((α - β) * q) * (a ^ q / r ^ ((d : ℝ) + α * q)) := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity),
        mul_comm (r ^ ((α - β) * q)) (a ^ q), mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Proposition B.13 (embedding between fractional Sobolev spaces).** For a bounded Lipschitz
domain `U ⊆ ℝ^d`, `α ∈ (0, 1)`, `β ∈ (0, α)`, `p ∈ (1, ∞)` and `q ∈ [1, ∞]` with
`β ≤ α - d (1/p - 1/q)`, there is `C(α, β, p, q, U, d)` with
`[u]_{W^{β,q}(U)} ≤ C [u]_{W^{α,p}(U)}` for every measurable `u`.

STATEMENT ERRATUM (E-B.13-bdd): the printed "Fix a Lipschitz domain U" is corrected to "Fix a
bounded Lipschitz domain U"; as printed the bound fails on `ℝ^d` and on half-spaces off the
critical line (dilation `u(·/λ)`, `λ → ∞`); approved lc-coord2 2026-12-13 (lc-chk2 REAL ERROR,
qa-141). The `k` of the printed constant `C(α, β, p, q, k, U, d)` is a print slip, dropped.

Proved for `q ≤ p` (`proposition_B_13_of_le_statement`); the case `q > p` is open. -/
def proposition_B_13_statement : Prop :=
  ∀ {d : ℕ} {U : Set (Vec d)} (_hU : IsLipschitzDomain U)
    (_hUb : Bornology.IsBounded U) {α β p : ℝ} {q : ℝ≥0∞} (_hα0 : 0 < α) (_hα1 : α < 1)
    (_hβ0 : 0 < β) (_hβα : β < α) (_hp1 : 1 < p) (_hq1 : 1 ≤ q)
    (_hβ : β ≤ α - d * (1 / p - q⁻¹.toReal)),
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      fractionalSeminormOn β q U u ≤
        ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) U u

/-- **Proposition B.13 for `q ≤ p`** (`proposition_B_13_statement` with the additional hypothesis
`q ≤ p`), from `proposition_B_13_of_le`. -/
theorem proposition_B_13_of_le_statement {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {α β p : ℝ} {q : ℝ≥0∞} (hα1 : α < 1)
    (hβ0 : 0 < β) (hβα : β < α) (hq1 : 1 ≤ q) (hqp : q ≤ ENNReal.ofReal p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      fractionalSeminormOn β q U u ≤
        ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) U u := by
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqp
  have hq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqtop).symm
  have hq1' : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hqtop hq1
  have hqp' : q.toReal ≤ p := by
    have hp0 : 0 ≤ p := by
      by_contra hp
      rw [ENNReal.ofReal_of_nonpos (not_le.1 hp).le] at hqp
      exact absurd (le_antisymm hqp bot_le ▸ hq1) (by simp)
    calc q.toReal ≤ (ENNReal.ofReal p).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqp
      _ = p := ENNReal.toReal_ofReal hp0
  rw [hq]
  exact proposition_B_13_of_le hU.1.measurableSet hUb hβ0 hβα hα1 hq1' hqp'

end QSH
