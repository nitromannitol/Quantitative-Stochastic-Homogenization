import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec02.Maximizer
import QuantitativeStochasticHomogenization.Ch02.Sec02.MaximizerMeasurability

/-!
# Measurability of the centered mean square of the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6, (11.49): the expectation in (11.49) is that of the centered
mean square `⨍_{□ₙ} |u - c·x - (u - c·x)_{□ₙ}|²` for the maximizers `u = u(·, □ₙ, q)` of
`μ*(□ₙ, q)`, chosen arbitrarily for each Lagrangian; this file proves that it is a measurable
function of the Lagrangian for every choice of the maximizers
(`measurable_centeredMeanSq_sub_dot_of_isMaximizer`), which the book does not discuss.

As for the minimizers (`measurable_setAverage_sq_sub_dot_of_isMinimizer`), the maximizer is
approximated by tests chosen measurably from a countable family: a function `uⱼ` of the family
`exists_muStar_eq_iSup` is chosen with `⨍ (-L(∇uⱼ) + q·∇uⱼ)` within `1/(k + 1)` of `μ*(□ₙ, q)`,
which is measurable in `L` (`measurable_muStar`, `measurable_setIntegral_toFun_comp`). The quadratic
response (11.24) shows that `∇uⱼ` is within `2/(k + 1)` of `∇u` in the mean square, and the
Poincaré inequality on the cube turns this into the convergence of the centered mean squares.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ K : ℝ}

/-- The energy `L ↦ ⨍_U (-L(G, ·) + q·G)` of a bounded continuous field `G` in `L²(U)` is
measurable, for `U` bounded and open. -/
private theorem measurable_setAverage_neg_toFun_add_dot {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (q : Vec d) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (hGc : Continuous G) :
    Measurable (fun L : Lagrangian d Λ K => ⨍ x in U, (-L.toFun (G x) x + dot q (G x))) := by
  have hcont : Continuous (fun q : Vec d => euclideanNorm q) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (hcont.comp hGc).continuousOn
  have hfun : (fun L : Lagrangian d Λ K => ⨍ x in U, (-L.toFun (G x) x + dot q (G x))) =
      fun L => (volume.real U)⁻¹ *
        (-(∫ x in U, L.toFun (G x) x) + ∫ x in U, dot q (G x)) := by
    funext L
    rw [setAverage_neg_toFun_add_dot L hUb.measure_lt_top.ne hG q, setAverage_eq,
      setAverage_eq, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun]
  exact (measurable_const.mul ((measurable_setIntegral_toFun_comp hUo hUb hGc.measurable
    ⟨R, fun x hx => (Real.le_norm_self _).trans (hR x (subset_closure hx))⟩).neg.add_const
    _)).mono (lagrangianLocalSigma_le U) le_rfl

/-- **Measurability of the centered mean square of the maximizer**: for every choice of maximizers
`u(·, □ₙ, q)` of `μ*(□ₙ, q)` and every `c`, the map `L ↦ ⨍_{□ₙ} (u - c·x - (u - c·x)_{□ₙ})²` is
measurable. -/
theorem measurable_centeredMeanSq_sub_dot_of_isMaximizer (n : ℕ) (q c : Vec d)
    {u : Lagrangian d Λ K → Vec d → ℝ} {g : Lagrangian d Λ K → Vec d → Vec d}
    (hu : ∀ L : Lagrangian d Λ K, L.IsMaximizer (triadicCube d n) q (u L) (g L)) :
    Measurable (fun L => centeredMeanSq (triadicCube d n) (fun x => u L x - dot c x)) := by
  set U := triadicCube d n with hUdef
  have hUo : IsOpen U := isOpen_triadicCube n
  have hUb : Bornology.IsBounded U := isBounded_triadicCube n
  have hUc : Convex ℝ U := convex_triadicCube n
  have hU0 : volume U ≠ 0 := volume_triadicCube_ne_zero d n
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  obtain ⟨G, hG, hGc, key⟩ := exists_muStar_eq_iSup (Λ := Λ) (K := K) hUo hUb hUc q
  choose t ht using hG
  have hlin := H1.linear hUb c
  have hex : ∀ (L : Lagrangian d Λ K) (k : ℕ), ∃ j, L.muStar U q - 1 / ((k : ℝ) + 1) <
      ⨍ x in U, (-L.toFun (G j x) x + dot q (G j x)) := by
    intro L k
    refine exists_lt_of_lt_ciSup ?_
    rw [← key L]
    linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity]
  classical
  have hEm := fun j => measurable_setAverage_neg_toFun_add_dot (Λ := Λ) (K := K) hUo hUb q
    (ht j).2.1 (hGc j)
  have hμm : Measurable (fun L : Lagrangian d Λ K => L.muStar U q) :=
    (measurable_muStar hUo hUb hUc q).mono (lagrangianLocalSigma_le U) le_rfl
  have hPm : ∀ k j, MeasurableSet {L : Lagrangian d Λ K | L.muStar U q - 1 / ((k : ℝ) + 1) <
      ⨍ x in U, (-L.toFun (G j x) x + dot q (G j x))} :=
    fun k j => measurableSet_lt (hμm.sub_const _) (hEm j)
  set N : ℕ → Lagrangian d Λ K → ℕ := fun k L => Nat.find (hex L k) with hN
  have hNm : ∀ k, Measurable (N k) := by
    intro k
    refine measurable_to_countable' fun j => ?_
    have hset : N k ⁻¹' {j} = {L | L.muStar U q - 1 / ((k : ℝ) + 1) <
        ⨍ x in U, (-L.toFun (G j x) x + dot q (G j x))} ∩
        ⋂ i ∈ Finset.range j, {L | ¬ (L.muStar U q - 1 / ((k : ℝ) + 1) <
          ⨍ x in U, (-L.toFun (G i x) x + dot q (G i x)))} := by
      ext L
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq, N]
      rw [Nat.find_eq_iff]
    rw [hset]
    exact (hPm k j).inter (Finset.measurableSet_biInter _ fun i _ => (hPm k i).compl)
  have hΦm : ∀ k, Measurable fun L : Lagrangian d Λ K =>
      centeredMeanSq U fun x => t (N k L) x - dot c x := fun k =>
    (measurable_from_nat (f := fun j => centeredMeanSq U fun x => t j x - dot c x)).comp (hNm k)
  refine measurable_of_tendsto_metrizable hΦm (tendsto_pi_nhds.mpr fun L => ?_)
  set f : Vec d → ℝ := fun x => u L x - dot c x with hf
  have hfL : MemLp f 2 (volume.restrict U) := (hu L).1.1.sub hlin.1
  set F : ℕ → Vec d → ℝ := fun k x => t (N k L) x - dot c x with hF
  have hFL : ∀ k, MemLp (F k) 2 (volume.restrict U) := fun k => (ht _).1.sub hlin.1
  have hcen : ∀ (h : Vec d → ℝ), MemLp h 2 (volume.restrict U) →
      MemLp (fun x => h x - ⨍ y in U, h y) 2 (volume.restrict U) := fun h hh =>
    hh.sub (memLp_const _)
  have hclose : ∀ k, ∫ x in U, euclideanSq (G (N k L) x - g L x) ≤
      2 * volume.real U * (1 / ((k : ℝ) + 1)) := by
    intro k
    have h1 := ((hu L).quadraticResponse hUb hU0 (ht (N k L))).1
    have h2 := Nat.find_spec (hex L k)
    rw [setAverage_eq, smul_eq_mul] at h1
    have h3 : (volume.real U)⁻¹ * ∫ x in U, euclideanSq (G (N k L) x - g L x) ≤
        2 * (1 / ((k : ℝ) + 1)) := by linarith
    calc ∫ x in U, euclideanSq (G (N k L) x - g L x)
        = volume.real U * ((volume.real U)⁻¹ * ∫ x in U, euclideanSq (G (N k L) x - g L x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
      _ ≤ volume.real U * (2 * (1 / ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left h3 hV.le
      _ = 2 * volume.real U * (1 / ((k : ℝ) + 1)) := by ring
  have hsq : ∀ k, ∫ x in U, ((F k x - ⨍ y in U, F k y) - (f x - ⨍ y in U, f y)) ^ 2 ≤
      cubePoincareConstant d * ((3 : ℝ) ^ n) ^ 2 *
        (2 * volume.real U * (1 / ((k : ℝ) + 1))) := fun k => by
    have hH1 : H1 U (fun x => t (N k L) x - u L x) (fun x => G (N k L) x - g L x) :=
      (ht _).sub (hu L).1
    have hP := setIntegral_sq_sub_setAverage_le (0 : Vec d)
      (by positivity : (0 : ℝ) < (3 : ℝ) ^ n) (u := fun x => t (N k L) x - u L x)
      (g := fun x => G (N k L) x - g L x) (by rw [← triadicCube_eq_cube]; exact hH1)
    rw [← triadicCube_eq_cube] at hP
    have hmean : (⨍ y in U, F k y) - ⨍ y in U, f y =
        ⨍ y in U, (t (N k L) y - u L y) := by
      rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← mul_sub, ← integral_sub ((hFL k).integrable one_le_two) (hfL.integrable one_le_two)]
      congr 2
      funext y
      simp only [hF, hf]
      ring
    have e : ∀ x, ((F k x - ⨍ y in U, F k y) - (f x - ⨍ y in U, f y)) ^ 2 =
        ((t (N k L) x - u L x) - ⨍ y in U, (t (N k L) y - u L y)) ^ 2 := fun x => by
      rw [← hmean]
      simp only [hF, hf]
      ring
    exact (integral_congr_ae (Eventually.of_forall e)).trans_le
      (hP.trans (mul_le_mul_of_nonneg_left (hclose k) (by
        have := cubePoincareConstant_nonneg d
        positivity)))
  have hlim : Tendsto (fun k => ∫ x in U,
      ((F k x - ⨍ y in U, F k y) - (f x - ⨍ y in U, f y)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) hsq ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
      (cubePoincareConstant d * ((3 : ℝ) ^ n) ^ 2 * (2 * volume.real U))
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have hT := (tendsto_integral_sq_of_tendsto_integral_sq_sub (hcen f hfL)
    (fun k => hcen _ (hFL k)) hlim).const_mul (volume.real U)⁻¹
  simpa only [centeredMeanSq, setAverage_eq, smul_eq_mul] using hT

end QSH
