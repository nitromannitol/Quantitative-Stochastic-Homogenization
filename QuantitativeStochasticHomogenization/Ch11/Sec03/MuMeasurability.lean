import QuantitativeStochasticHomogenization.Ch11.Sec03.LocalMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition18

/-!
# Measurability of the subadditive quantity `μ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3: the expectations `E μ(□ₙ, p)` of (11.39) and (11.42) require
`L ↦ μ(U, p)` to be measurable.

* `measurable_mu`: for an open bounded `U` and `p ∈ ℝᵈ`, the map `L ↦ μ(U, p)` is
  `F_U`-measurable. The infimum (11.16) over `H¹₀(U)` equals the infimum over a countable set of
  smooth tests in `U`: the gradients of tests are dense among the gradients of `H¹₀(U)` in
  `L²(U)`, a separable space, and the energy `⨍_U L(p + G, ·)` is continuous in `G ∈ L²(U)` by
  the first-order bounds (11.8) for `L`. The energy of each test is `F_U`-measurable by
  `measurable_setIntegral_toFun_comp`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ K : ℝ}

/-- First-order upper bound with a free parameter `s > 0`:
`L(H') ≤ L(H) + (s/2) |a(H)|² + (1/(2s) + Λ/2) |H' - H|²`. -/
private theorem toFun_le_add_euclideanSq (L : Lagrangian d Λ K) (H H' : Vec d) (x : Vec d)
    {s : ℝ} (hs : 0 < s) :
    L.toFun H' x ≤ L.toFun H x + s / 2 * euclideanSq (L.flux H x) +
      (1 / (2 * s) + Λ / 2) * euclideanSq (H' - H) := by
  have h1 := L.le_add_dot_flux_add H H' x
  have h2 := dot_le (L.flux H x) (H' - H)
  have ha := euclideanNorm_sq (L.flux H x)
  have hw := euclideanNorm_sq (H' - H)
  have h3 : 0 ≤ (s * euclideanNorm (L.flux H x) - euclideanNorm (H' - H)) ^ 2 / (2 * s) := by
    positivity
  have h4 : (s * euclideanNorm (L.flux H x) - euclideanNorm (H' - H)) ^ 2 / (2 * s) =
      s / 2 * euclideanNorm (L.flux H x) ^ 2 + 1 / (2 * s) * euclideanNorm (H' - H) ^ 2 -
        euclideanNorm (L.flux H x) * euclideanNorm (H' - H) := by
    field_simp
    ring
  rw [ha, hw] at h4
  linarith

/-- The energy is controlled by the `L²` distance: for `H, H' ∈ L²(U)` and `s > 0`,
`∫_U L(H') ≤ ∫_U L(H) + (s/2) ∫_U |a(H)|² + (1/(2s) + Λ/2) ∫_U |H' - H|²`. -/
private theorem integral_toFun_le_add (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {H H' : Vec d → Vec d} (hH : MemLp H 2 (volume.restrict U))
    (hH' : MemLp H' 2 (volume.restrict U)) {s : ℝ} (hs : 0 < s) :
    ∫ x in U, L.toFun (H' x) x ≤ (∫ x in U, L.toFun (H x) x) +
      s / 2 * (∫ x in U, euclideanSq (L.flux (H x) x)) +
        (1 / (2 * s) + Λ / 2) * (∫ x in U, euclideanSq (H' x - H x)) := by
  have hf := integrable_euclideanSq_of_memLp (L.memLp_flux_comp hU hH)
  have hw := integrable_euclideanSq_of_memLp (hH'.sub hH)
  have hi1 : Integrable (fun x => L.toFun (H x) x) (volume.restrict U) :=
    L.integrable_toFun_comp hU hH
  have hi2 : Integrable (fun x => s / 2 * euclideanSq (L.flux (H x) x)) (volume.restrict U) :=
    hf.const_mul _
  have hi3 : Integrable (fun x => (1 / (2 * s) + Λ / 2) * euclideanSq (H' x - H x))
      (volume.restrict U) := hw.const_mul _
  have hi12 : Integrable (fun x => L.toFun (H x) x + s / 2 * euclideanSq (L.flux (H x) x))
      (volume.restrict U) := hi1.add hi2
  have hmono : ∫ x in U, L.toFun (H' x) x ≤ ∫ x in U, (L.toFun (H x) x +
      s / 2 * euclideanSq (L.flux (H x) x) + (1 / (2 * s) + Λ / 2) * euclideanSq (H' x - H x)) :=
    integral_mono (L.integrable_toFun_comp hU hH') (hi12.add hi3)
      fun x => toFun_le_add_euclideanSq L (H x) (H' x) x hs
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul] at hmono
  exact hmono

/-- **Continuity of the energy in `L²`**: for `H ∈ L²(U)` and `η > 0`, there is `δ > 0` such that
`⨍_U L(H') < ⨍_U L(H) + η` for every `H' ∈ L²(U)` with `∫_U |H' - H|² < δ`. -/
private theorem exists_setAverage_toFun_lt (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {H : Vec d → Vec d} (hH : MemLp H 2 (volume.restrict U)) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ H' : Vec d → Vec d, MemLp H' 2 (volume.restrict U) →
      ∫ x in U, euclideanSq (H' x - H x) < δ →
        ⨍ x in U, L.toFun (H' x) x < (⨍ x in U, L.toFun (H x) x) + η := by
  have hV : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  set A : ℝ := (volume.real U)⁻¹ * ∫ x in U, euclideanSq (L.flux (H x) x) with hA
  have hA0 : 0 ≤ A := mul_nonneg hV (integral_nonneg fun x => euclideanSq_nonneg _)
  set s : ℝ := η / (2 * (A + 1)) with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := (volume.real U)⁻¹ * (1 / (2 * s) + Λ / 2) with hC
  refine ⟨η / (2 * (|C| + 1)), by positivity, fun H' hH' hlt => ?_⟩
  have hint := integral_toFun_le_add L hU hH hH' hs0
  have h1 : s / 2 * A ≤ η / 4 := by
    have : s / 2 * A ≤ s / 2 * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : s / 2 * (A + 1) = η / 4 := by
      rw [hs]
      field_simp
      ring
    linarith
  have h2 : C * ∫ x in U, euclideanSq (H' x - H x) < η / 2 := by
    have hW0 : 0 ≤ ∫ x in U, euclideanSq (H' x - H x) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    calc C * ∫ x in U, euclideanSq (H' x - H x)
        ≤ |C| * ∫ x in U, euclideanSq (H' x - H x) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hW0
      _ ≤ |C| * (η / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg C)
      _ < η / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left hint hV
  have h4 : (volume.real U)⁻¹ * ((∫ x in U, L.toFun (H x) x) +
      s / 2 * (∫ x in U, euclideanSq (L.flux (H x) x)) +
        (1 / (2 * s) + Λ / 2) * (∫ x in U, euclideanSq (H' x - H x))) =
      (volume.real U)⁻¹ * (∫ x in U, L.toFun (H x) x) + s / 2 * A +
        C * ∫ x in U, euclideanSq (H' x - H x) := by
    rw [hA, hC]
    ring
  have h5 := h3.trans_eq h4
  linarith

/-- **A countable family of tests computes `μ`**: there is a sequence `t` of tests in `U`,
independent of `L`, with `μ(U, p) = infₙ ⨍_U L(p + ∇tₙ, ·)`. -/
private theorem exists_mu_eq_iInf {U : Set (Vec d)} (hU : volume U ≠ ⊤) (p : Vec d) :
    ∃ t : ℕ → Vec d → ℝ, (∀ n, IsSpatialTest U (t n)) ∧ ∀ L : Lagrangian d Λ K,
      L.mu U p = ⨅ n, ⨍ x in U, L.toFun (p + gradient (t n) x) x := by
  have := isFiniteMeasure_restrict.mpr hU
  obtain ⟨t, ht, hdense⟩ := exists_dense_tests U
  refine ⟨t, ht, fun L => ?_⟩
  have hbdd : BddBelow (Set.range fun n => ⨍ x in U, L.toFun (p + gradient (t n) x) x) :=
    ⟨L.mu U p, by rintro _ ⟨n, rfl⟩; exact L.mu_le_of_H01 hU (ht n).h01 p⟩
  refine le_antisymm (le_ciInf fun n => L.mu_le_of_H01 hU (ht n).h01 p) ?_
  refine le_csInf ⟨_, _, _, H01_zero U, rfl⟩ ?_
  rintro E ⟨u, g, hug, rfl⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨-, hg, -, v, hv, -, hconv⟩ := hug
  have hH : MemLp (fun x => p + g x) 2 (volume.restrict U) := (memLp_const p).add hg
  obtain ⟨δ₁, hδ₁, hcl₁⟩ := exists_setAverage_toFun_lt L hU hH (half_pos hη)
  obtain ⟨m, hm⟩ := (hconv.eventually (gt_mem_nhds hδ₁)).exists
  have hH₂ : MemLp (fun x => p + gradient (v m) x) 2 (volume.restrict U) :=
    (memLp_const p).add ((hv m).memLp_gradient (volume.restrict U))
  have step1 := hcl₁ _ hH₂ (by simpa only [add_sub_add_left_eq_sub] using hm)
  obtain ⟨δ₂, hδ₂, hcl₂⟩ := exists_setAverage_toFun_lt L hU hH₂ (half_pos hη)
  obtain ⟨n, hn⟩ := hdense (v m) (hv m) δ₂ hδ₂
  have step2 := hcl₂ (fun x => p + gradient (t n) x)
    ((memLp_const p).add ((ht n).memLp_gradient (volume.restrict U)))
    (by simpa only [add_sub_add_left_eq_sub] using hn)
  have := ciInf_le hbdd n
  linarith

/-- **Measurability of `μ`**: for an open bounded set `U` of positive measure and `p ∈ ℝᵈ`, the
map `L ↦ μ(U, p)` is `F_U`-measurable. -/
theorem measurable_mu {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) (p : Vec d) :
    Measurable[lagrangianLocalSigma U] (fun L : Lagrangian d Λ K => L.mu U p) := by
  have _ := hU0
  obtain ⟨t, ht, key⟩ := exists_mu_eq_iInf (Λ := Λ) (K := K) hUb.measure_lt_top.ne p
  rw [funext key]
  have hcont : Continuous (fun q : Vec d => euclideanNorm q) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  refine Measurable.iInf fun n => ?_
  have hG : Continuous (fun x => p + gradient (t n) x) :=
    continuous_const.add (ht n).continuous_gradient
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (hcont.comp hG).continuousOn
  have hfun : (fun L : Lagrangian d Λ K => ⨍ x in U, L.toFun (p + gradient (t n) x) x) =
      fun L => (volume.real U)⁻¹ * ∫ x in U, L.toFun (p + gradient (t n) x) x := by
    funext L
    rw [setAverage_eq, smul_eq_mul]
  rw [hfun]
  exact measurable_const.mul (measurable_setIntegral_toFun_comp hUo hUb hG.measurable
    ⟨R, fun x hx => (Real.le_norm_self _).trans (hR x (subset_closure hx))⟩)

end QSH
