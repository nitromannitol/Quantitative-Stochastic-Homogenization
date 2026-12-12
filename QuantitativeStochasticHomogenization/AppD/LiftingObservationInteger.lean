import QuantitativeStochasticHomogenization.AppD.LpTestDuality
import QuantitativeStochasticHomogenization.AppD.PropositionD5Integer
import QuantitativeStochasticHomogenization.AppD.PropositionD1IntegerUpper

/-!
# Appendix D: the observation of the proof of Proposition D.5, `α ∈ ℕ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, the observation of the proof of Proposition D.5 (AKM.txt 30018-30020),
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)} + ‖∇^k u‖_{W^{α−k,q}(ℝ^d)}`, for `α ∈ ℕ`: the first conjunct
of the named input `liftingObservation_statement` (AppD/LiftingObservation.lean), proved here from
the second inequality of (D.1) (`propositionD1_integer_upper_statement`), taken as a hypothesis
(`liftingObservation_integer_of_upper`), then with it supplied (`propositionD1_integer_upper`,
AppD/PropositionD1IntegerUpper.lean): `liftingObservation_integer`.

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND): the mark is on
`liftingObservation_integer_of_upper`.

Route checked by lc-chk2 (batches/d5l-route.md, '### Simpler route'): duality
`eLpNorm_restrict_le_testSup`, Taylor formula `distribPairing_eq_taylor` (through
`enorm_distribPairing_le_taylor`), Proposition D.1 for `∂_w u` at the order `k − α`
(`propositionD1_integer_upper_statement`), and (D.3) at order `0` for the test
(`propositionD2_integer`, `heatSquare_test_le`). lc-chk2's alternative, without Proposition D.1:
the borderline order by `Φ(s) = Φ(s/2) ∗ Φ(s/2)` and (D.8) on both sides.

The steps, for `u ∈ W^{α,q}(ℝ^d)` with its weak derivatives `G`, a word `v` with `|v| ≤ α` and a
test `h ∈ C_c^∞(ℝ^d)`, `‖h‖_{L^{q'}} ≤ 1`, `q' = q/(q-1)`:
* `∫ G_v h = ⟨∂^{v̄} u, h⟩` (`integral_family_mul_eq_distribPairing`, `v̄` the reversed word);
* (D.21) at order `n + 1 = k + 1`: the terms `ρ^{(j)}(1)` are `≤ C ‖u‖_{L^q} ‖h‖_{L^{q'}}`; in the
  remainder, `ρ^{(k+1)}(s) = ±∑_o ∫ (∂_{A_o} Φ(s/2) ∗ u)(∂_{B_o} Φ(s/2) ∗ h)` with `|A_o| = k`,
  `|B_o| = 2(k+1) + |v| − k` (`integral_kconv_mul_iterLaplacian_eq_sum`);
* Cauchy–Schwarz in `s`, Hölder in `x`: the `u` side is the square function of (D.1) of
  `∂_{A_o} u` at the order `k − α`, the `h` side the square function of (D.3) at order `0`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff Convolution Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The pairing with a weak derivative -/

/-- `f h` is integrable for `f ∈ L^q`, `q ≥ 1`, and `h` continuous with compact support. -/
theorem integrable_mul_of_memLp_of_test {q : ℝ} (hq : 1 ≤ q) {f h : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hh : Continuous h) (hch : HasCompactSupport h) :
    Integrable (fun x => f x * h x) := by
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hch
  refine (integrable_mul_of_bound_of_memLp hq (hh.integrable_of_hasCompactSupport hch) hh
    (C := M) (fun z => by rw [← Real.norm_eq_abs]; exact hM z) hf).congr
    (Eventually.of_forall fun x => mul_comm _ _)

/-- **The weak derivatives against a test**: `∫ G_v h = ⟨∂^{v̄} u, h⟩ = (-1)^{|v|} ∫ u ∂^{v̄} h`
for `u ∈ W^{α,q}(ℝ^d)` with its weak derivatives `G`, `|v| ≤ α`, `v̄` the reversed word. -/
theorem integral_family_mul_eq_distribPairing {q : ℝ} (hq : 1 < q) {α : ℕ} {u : Vec d → ℝ}
    {G : List (Fin d) → Vec d → ℝ} (hS : IsSobolevFamilyLp q α u G) (v : List (Fin d))
    (hv : v.length ≤ α) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) (hch : HasCompactSupport h) :
    ∫ x, G v x * h x = distribPairing {v.reverse} (fun _ => u) h := by
  induction v generalizing h with
  | nil => simp [distribPairing, hS.nil]
  | cons i l ih =>
    have hl : l.length ≤ α := by simp only [List.length_cons] at hv; omega
    have hlt : l.length < α := by simp only [List.length_cons] at hv; omega
    have hdi := foldr_coordinateDerivative_smooth hh hch [i]
    simp only [List.foldr_cons, List.foldr_nil] at hdi
    have hw := integral_mul_coordinateDerivative_of_hasWeakPartialDerivative_of_integrable
      (hS.weak l i hlt) (hS.memLp l hl).aestronglyMeasurable
      (hS.memLp (i :: l) hv).aestronglyMeasurable hh
      (integrable_mul_of_memLp_of_test hq.le (hS.memLp l hl) hdi.1.continuous hdi.2)
      (integrable_mul_of_memLp_of_test hq.le (hS.memLp l hl) hh.continuous hch)
      (integrable_mul_of_memLp_of_test hq.le (hS.memLp (i :: l) hv) hh.continuous hch)
    rw [ih hl hdi.1 hdi.2] at hw
    simp only [distribPairing, Finset.sum_singleton, List.length_reverse, List.length_cons,
      List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, List.length_append,
      List.length_nil, zero_add] at hw ⊢
    rw [pow_succ]
    linarith

/-! ## The Taylor remainder with `k` derivatives on `u` -/

/-- `u (Φ(s) ∗ ψ)` is integrable for `u ∈ L^q` and a test `ψ`, `s ∈ (0, 1]`. -/
theorem integrable_mul_heatSmooth_test {q : ℝ} (hq : 1 ≤ q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Integrable (fun x => u x * heatSmooth s ψ x) := by
  obtain ⟨R, hR⟩ := hcψ.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  refine integrable_mul_heatSmooth_ball (le_max_right R 0) hu.aestronglyMeasurable
    (integrable_mul_exp_neg_norm_sq_of_memLp hq hu) hψ.continuous.measurable (M := M)
    (fun z => by rw [← Real.norm_eq_abs]; exact hM z) (fun z hz => ?_) hs hs1
  exact (hR z (subset_tsupport _ hz)).trans (le_max_left R 0)

/-- **The remainder integrand with `k` derivatives moved onto `u`**: for `u ∈ L^q`, a test `h`, a
word `v`, `k ≤ 2K` and `s ∈ (0, 1]`, with `L_o = o o ++ v` (the doubled word of `o`, then `v`),
`∫ (∂_v Φ(s) ∗ u) Δ^K h = (-1)^{|v| + k} ∑_o ∫ (∂_{A_o} Φ(s/2) ∗ u)(∂_{B_o} Φ(s/2) ∗ h)`,
`A_o` the first `k` letters of `L_o`, `B_o` the others, reversed. -/
theorem integral_kconv_mul_iterLaplacian_eq_sum {q : ℝ} (hq : 1 < q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hch : HasCompactSupport h) (v : List (Fin d)) {K k : ℕ} (hk : k ≤ 2 * K) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫ x, kconv (heatKernelDeriv s v) u x * iterLaplacian K h x =
      (-1) ^ (v.length + k) * ∑ o : Fin K → Fin d,
        ∫ x, kconv (heatKernelDeriv (s / 2) ((doubledList o ++ v).take k)) u x *
          kconv (heatKernelDeriv (s / 2) ((doubledList o ++ v).drop k).reverse) h x := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hv := foldr_coordinateDerivative_smooth hh hch v
  -- `Δ^K` and `∂_v` on the test, under `Φ(s)`
  have h1 := integral_mul_heatSmooth_iterLaplacian_foldr hs hq hu hh hch K v
  rw [← h1]
  have hsm : ∀ o : Fin K → Fin d,
      ContDiff ℝ ∞ ((doubledList o ++ v).foldr coordinateDerivative h) ∧
        HasCompactSupport ((doubledList o ++ v).foldr coordinateDerivative h) := fun o =>
    foldr_coordinateDerivative_smooth hh hch _
  have hsum : ∀ x, heatSmooth s (iterLaplacian K (v.foldr coordinateDerivative h)) x =
      ∑ o : Fin K → Fin d, heatSmooth s ((doubledList o ++ v).foldr coordinateDerivative h) x := by
    intro x
    rw [iterLaplacian_eq_sum hv.1 K, heatSmooth_finsetSum Finset.univ
      (fun o _ => ⟨(foldr_coordinateDerivative_smooth hv.1 hv.2 _).1.continuous,
        (foldr_coordinateDerivative_smooth hv.1 hv.2 _).2⟩) x]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [List.foldr_append]
  simp_rw [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ fun o _ => integrable_mul_heatSmooth_test hq.le hu (hsm o).1
    (hsm o).2 hs hs1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  -- split the word: `k` letters on `u`
  set L := doubledList o ++ v with hL
  have hLlen : k ≤ L.length := by
    rw [hL, List.length_append, length_doubledList]
    omega
  have hB := foldr_coordinateDerivative_smooth hh hch (L.drop k)
  have hAB : L.foldr coordinateDerivative h =
      (L.take k).foldr coordinateDerivative ((L.drop k).foldr coordinateDerivative h) := by
    rw [← List.foldr_append, List.take_append_drop]
  rw [hAB, integral_mul_heatSmooth_foldr_eq hs hq hu hB.1 hB.2 (L.take k),
    List.length_take_of_le hLlen]
  -- `Φ(s) = Φ(s/2) ∗ Φ(s/2)`, one factor on the test
  have hU := memLp_kconv_heatKernelDeriv hs2 hq hu (L.take k)
  have hsplit : ∫ y, kconv (heatKernelDeriv s (L.take k)) u y *
      (L.drop k).foldr coordinateDerivative h y =
      ∫ y, kconv (heatKernelDeriv (s / 2) (L.take k)) u y *
        kconv (heatKernelDeriv (s / 2) (L.drop k).reverse) h y := by
    rw [kconv_heatKernelDeriv_eq_heatSmooth hh hch (s / 2), List.reverse_reverse,
      integral_mul_heatSmooth_comm hs2 hU.aestronglyMeasurable
        (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hq.le hU) hB.1.continuous hB.2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [heatSmooth_kconv_heatKernelDeriv hs2 hs2 hq.le hu, add_halves]
  rw [hsplit, ← mul_assoc, pow_add]

/-- `|∂_B Φ(t) ∗ h| ≤ |∇^{|B|} Φ(t) ∗ h|`, in `[0, ∞]`. -/
theorem enorm_kconv_heatKernelDeriv_le_sqrt (t : ℝ) (g : Vec d → ℝ) (l : List (Fin d))
    (x : Vec d) :
    ‖kconv (heatKernelDeriv t l) g x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (heatGradSq l.length t g x)) := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt (sq_kconv_heatKernelDeriv_le_heatGradSq t g l x))

/-- The length of `B_o`: `|L_o| - k = 2K + |v| - k`. -/
theorem length_drop_doubledList_append {K : ℕ} (o : Fin K → Fin d) (v : List (Fin d)) (k : ℕ) :
    ((doubledList o ++ v).drop k).reverse.length = 2 * K + v.length - k := by
  rw [List.length_reverse, List.length_drop, List.length_append, length_doubledList]

/-- The `u`-side integrand of the remainder for one word `o`:
`s ↦ s^n ∫ |∂_{A_o} Φ(s/2) ∗ u| |∇^{|B_o|} Φ(s/2) ∗ h|`. -/
def remainderTerm (n k : ℕ) (v : List (Fin d)) {K : ℕ} (o : Fin K → Fin d) (u h : Vec d → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ n) * ∫⁻ x,
    ‖kconv (heatKernelDeriv (s / 2) ((doubledList o ++ v).take k)) u x‖ₑ *
    ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K + v.length - k) (s / 2) h x))

/-- The remainder term is measurable on `(0, 1]` (a measurable version). -/
theorem exists_measurable_remainderTerm (n k : ℕ) (v : List (Fin d)) {K : ℕ}
    (o : Fin K → Fin d) {u h : Vec d → ℝ} (hu : AEStronglyMeasurable u volume)
    (hh : AEStronglyMeasurable h volume) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∀ s, 0 < s → remainderTerm n k v o u h s = F s := by
  obtain ⟨HU, hHUm, hHU⟩ := exists_measurable_kconv_heatKernelDeriv ((doubledList o ++ v).take k) hu
  obtain ⟨HH, hHHm, hHH⟩ := exists_measurable_heatGradSq (2 * K + v.length - k) hh
  refine ⟨fun s => ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖HU (s / 2, x)‖ₑ *
    ENNReal.ofReal (Real.sqrt (HH (s / 2, x))), ?_, fun s hs => ?_⟩
  · refine (measurable_id.pow_const n).ennreal_ofReal.mul ?_
    exact ((hHUm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).enorm.mul
      (hHHm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sqrt.ennreal_ofReal
      ).lintegral_prod_right'
  · simp only [remainderTerm]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [hHU _ (half_pos hs) x, hHH _ (half_pos hs) x]

/-- **The Taylor formula (D.21) at order `k + 1` for `⟨∂^v u, h⟩`, with `k` derivatives moved onto
`u`**: for `q ∈ (1, ∞)`, `k ∈ ℕ` and a word `v` there is `C` such that for `u ∈ L^q` and a test
`h`, `|⟨∂^v u, h⟩| ≤ C ‖u‖_{L^q} ‖h‖_{L^{q'}} + (1/k!) ∑_o ∫_0^1 s^k ∫ |∂_{A_o} Φ(s/2) ∗ u|
|∇^{|B_o|} Φ(s/2) ∗ h| dx ds`, `|A_o| = k`, `|B_o| = 2(k+1) + |v| - k`. -/
theorem enorm_distribPairing_le_taylor {q : ℝ} (hq : 1 < q) (k : ℕ) (v : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ), MemLp u (ENNReal.ofReal q) volume →
      ∀ (h : Vec d → ℝ), ContDiff ℝ ∞ h → HasCompactSupport h →
        ‖distribPairing {v} (fun _ => u) h‖ₑ ≤
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal q) volume *
              eLpNorm h (ENNReal.ofReal (q / (q - 1))) volume +
            ENNReal.ofReal (1 / (k ! : ℝ)) * ∑ o : Fin (k + 1) → Fin d,
              ∫⁻ s in Ioc (0 : ℝ) 1, remainderTerm k k v o u h s := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hq1 : 1 < q / (q - 1) := hpq.symm.lt
  set cv : ℝ := (∫⁻ z, ‖heatKernelDeriv (1 / 2 : ℝ) v z‖ₑ).toReal with hcv
  have hcv0 : 0 ≤ cv := ENNReal.toReal_nonneg
  have hcvfin : ∫⁻ z, ‖heatKernelDeriv (1 / 2 : ℝ) v z‖ₑ ≠ ⊤ :=
    (integrable_heatKernelDeriv (by norm_num) v).2.ne
  have hLc : ∀ j, 0 ≤ heatLaplacianConst d j (1 / 2) := fun j =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  set C : ℝ := ∑ j ∈ Finset.range (k + 1), 1 / (j ! : ℝ) * (cv * heatLaplacianConst d j (1 / 2))
    with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (mul_nonneg hcv0 (hLc j))
  refine ⟨C, hC0, fun u hu h hh hch => ?_⟩
  have hf : ∀ l ∈ ({v} : Finset (List (Fin d))), MemLp ((fun _ => u) l) (ENNReal.ofReal q) volume :=
    fun _ _ => hu
  set U := distribHeatFlow {v} (fun _ => u) with hU
  have hUk : ∀ t x, U t x = kconv (heatKernelDeriv t v) u x := fun t x => by
    simp [hU, distribHeatFlow]
  have hUL : ∀ t : ℝ, 0 < t → MemLp (U t) (ENNReal.ofReal q) volume := fun t ht =>
    memLp_distribHeatFlow hq hf ht
  rw [distribPairing_eq_taylor hq hf hh hch k]
  refine (enorm_sub_le).trans (add_le_add ?_ ?_)
  · -- the terms `ρ^{(j)}(1)`
    have hsplit : ∀ j : ℕ, ∫ x, U 1 x * iterLaplacian j h x =
        ∫ x, U (1 / 2) x * heatSmooth (1 / 2) (iterLaplacian j h) x := by
      intro j
      have hk := iterLaplacian_smooth hh hch j
      rw [integral_mul_heatSmooth_comm (by norm_num)
        (hUL (1 / 2) (by norm_num)).aestronglyMeasurable
        (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hq.le (hUL _ (by norm_num)))
        hk.1.continuous hk.2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hU, heatSmooth_distribHeatFlow (by norm_num) (by norm_num) hq hf x]
      norm_num
    have hU2 : eLpNorm (U (1 / 2)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal cv * eLpNorm u (ENNReal.ofReal q) volume := by
      have he : U (1 / 2) = kconv (heatKernelDeriv (1 / 2 : ℝ) v) u := funext fun x => hUk _ x
      rw [he, hcv, ENNReal.ofReal_toReal hcvfin]
      exact (memLp_kconv_of_memLp hq (integrable_heatKernelDeriv (by norm_num) v)
        (continuous_heatKernelDeriv _ v).measurable hu).2
    refine (enorm_sum_le _ _).trans ?_
    rw [hC, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity)
      (mul_nonneg hcv0 (hLc j))), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsm := iterLaplacian_smooth hh hch j
    have hc : ‖(-1) ^ j / (j ! : ℝ)‖ₑ = ENNReal.ofReal (1 / (j ! : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [enorm_mul, hc, hsplit j]
    calc ENNReal.ofReal (1 / (j ! : ℝ)) *
          ‖∫ x, U (1 / 2) x * heatSmooth (1 / 2) (iterLaplacian j h) x‖ₑ
        ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * (eLpNorm (U (1 / 2)) (ENNReal.ofReal q) volume *
            eLpNorm (heatSmooth (1 / 2) (iterLaplacian j h)) (ENNReal.ofReal (q / (q - 1)))
              volume) :=
          mul_le_mul' le_rfl (enorm_integral_mul_le_eLpNorm_mul hpq
            (hUL _ (by norm_num)).aestronglyMeasurable
            (memLp_heatSmooth_of_memLp (by norm_num) hq1
              (hsm.1.continuous.memLp_of_hasCompactSupport hsm.2)).1.aestronglyMeasurable)
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) *
          ((ENNReal.ofReal cv * eLpNorm u (ENNReal.ofReal q) volume) *
            (ENNReal.ofReal (heatLaplacianConst d j (1 / 2)) *
              eLpNorm h (ENNReal.ofReal (q / (q - 1))) volume)) :=
          mul_le_mul' le_rfl (mul_le_mul' hU2
            (eLpNorm_heatSmooth_iterLaplacian_le hh hch (by norm_num) hq1 j))
      _ = _ := by
          rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (j ! : ℝ) by positivity),
            ENNReal.ofReal_mul hcv0]
          ring
  · -- the remainder `∫_0^1 s^k ρ^{(k+1)}(s) ds`
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(-s) ^ k / (k ! : ℝ) *
        ∫ x, U s x * iterLaplacian (k + 1) h x‖ₑ ≤
        ENNReal.ofReal (1 / (k ! : ℝ)) *
          ∑ o : Fin (k + 1) → Fin d, remainderTerm k k v o u h s := by
      intro s hs
      have hc : ‖(-s) ^ k / (k ! : ℝ)‖ₑ =
          ENNReal.ofReal (1 / (k ! : ℝ)) * ENNReal.ofReal (s ^ k) := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1, Nat.abs_cast]
        ring
      have hUs : ∫ x, U s x * iterLaplacian (k + 1) h x =
          ∫ x, kconv (heatKernelDeriv s v) u x * iterLaplacian (k + 1) h x :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only [hUk])
      rw [enorm_mul, hc, hUs, integral_kconv_mul_iterLaplacian_eq_sum hq hu hh hch v
        (by omega : k ≤ 2 * (k + 1)) hs.1 hs.2, enorm_mul, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      have hsgn : ‖((-1 : ℝ) ^ (v.length + k))‖ₑ = 1 := by
        rw [Real.enorm_eq_ofReal_abs, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one]
      rw [hsgn, one_mul]
      refine (mul_le_mul' le_rfl (enorm_sum_le _ _)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun o _ => ?_
      simp only [remainderTerm]
      refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun x => ?_))
      rw [enorm_mul]
      refine mul_le_mul' le_rfl ?_
      have h1 := enorm_kconv_heatKernelDeriv_le_sqrt (s / 2) h
        ((doubledList o ++ v).drop k).reverse x
      rwa [length_drop_doubledList_append] at h1
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    -- the sum and the integral commute (measurable versions on `(0, 1]`)
    have hmeas : ∀ o : Fin (k + 1) → Fin d,
        AEMeasurable (remainderTerm k k v o u h) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro o
      obtain ⟨F, hFm, hF⟩ := exists_measurable_remainderTerm k k v o hu.aestronglyMeasurable
        hh.continuous.aestronglyMeasurable
      exact hFm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun s hs => (hF s hs.1).symm))
    exact lintegral_finsetSum' _ fun o _ => hmeas o

/-! ## Cauchy–Schwarz in `s`, Hölder in `x` -/

/-- **(D.23) with fewer derivatives on the test**: as `lintegral_remainder_heatSquare_le`
(AppD/PropositionD1Integer.lean), with `∇^M Φ(s/2) ∗ g` for `M ≤ c = 2k - α` instead of
`∇^{2k} Φ(s/2) ∗ g`: on `(0, 1]`, `s^c ≤ s^M`, and the `g` side is the square function of (D.3) at
order `M`, `‖(∫_0^∞ t^M |∇^M Φ(t) ∗ g|² dt/t)^{1/2}‖_{L^q}`. -/
theorem lintegral_remainder_heatSquare_le_of_le {p q : ℝ} (hpq : p.HolderConjugate q) {α n M : ℕ}
    (hαn : α < 2 * (n + 1)) (hM : M ≤ 2 * (n + 1) - α) {U : ℝ → Vec d → ℝ}
    {HU : ℝ × Vec d → ℝ} (hHUm : Measurable HU) (hHU : ∀ t, 0 < t → ∀ x, U t x = HU (t, x))
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
        ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) g x)) ≤
      ENNReal.ofReal (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 ^ (M : ℝ)) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (U t x ^ 2)) ^ (p / 2)) ^ (1 / p) *
          (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
            ENNReal.ofReal (heatGradSq M t g x)) ^ (q / 2)) ^ (1 / q)) := by
  set c : ℕ := 2 * (n + 1) - α with hcdef
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  obtain ⟨H, hHm, hH⟩ := exists_measurable_heatGradSq M hg.continuous.aestronglyMeasurable
  set W : Vec d → ℝ≥0∞ := fun x => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
    ENNReal.ofReal (U t x ^ 2) with hW
  set G : Vec d → ℝ≥0∞ := fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
    ENNReal.ofReal (heatGradSq M t g x) with hG
  have hWm : Measurable W := by
    have heq : W = fun x => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
        ENNReal.ofReal (HU (t, x) ^ 2) := funext fun x =>
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hHU t ht.1 x]
    rw [heq]
    exact (((measurable_fst.pow_const α).div measurable_fst).ennreal_ofReal.mul
      (hHUm.pow_const 2).ennreal_ofReal).lintegral_prod_left'
  have hGm : Measurable G := measurable_lintegral_heatGradSq M M
    hg.continuous.aestronglyMeasurable
  -- the integrand with the measurable versions
  set F : ℝ → Vec d → ℝ≥0∞ := fun s x => ENNReal.ofReal (s ^ n) *
    (‖HU (s / 2, x)‖ₑ * ENNReal.ofReal (Real.sqrt (H (s / 2, x)))) with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_fst.pow_const n).ennreal_ofReal).mul
      ((hHUm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).enorm.mul
        ((hHm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sqrt.ennreal_ofReal))
  have hL : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
        ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) g x)) =
      ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x := by
    rw [← lintegral_lintegral_swap hFm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [hF, hHU _ (half_pos hs.1) x, hH _ (half_pos hs.1) x]
  -- Cauchy–Schwarz in `s`
  have hCS : ∀ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x ≤
      (ENNReal.ofReal (2 ^ (α : ℝ)) * W x) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 ^ (M : ℝ)) * G x) ^ (1 / 2 : ℝ) := by
    intro x
    set A : ℝ → ℝ≥0∞ := fun t => ‖HU (t, x)‖ₑ ^ (2 : ℝ) with hA
    set B : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (H (t, x)) with hB
    have hAm : Measurable A := (hHUm.comp (measurable_id.prodMk measurable_const)).enorm.pow_const _
    have hBm : Measurable B := (hHm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hW1 : ∀ s : ℝ, Measurable fun s : ℝ => ENNReal.ofReal (s ^ (α : ℝ) / s) := fun _ =>
      ((measurable_id.pow_const _).div measurable_id).ennreal_ofReal
    have hf : AEMeasurable (fun s : ℝ =>
        (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (((hW1 0).mul (hAm.comp (measurable_id.div_const 2))).pow_const _).aemeasurable
    have hg' : AEMeasurable (fun s : ℝ =>
        (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (((((measurable_id.pow_const _).div measurable_id).ennreal_ofReal).mul
        (hBm.comp (measurable_id.div_const 2))).pow_const _).aemeasurable
    have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
      Real.HolderConjugate.two_two hf hg'
    simp only [Pi.mul_apply] at hH2
    have e2 : ∀ (X : ℝ≥0∞), (X ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = X := fun X => by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [e2] at hH2
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, F s x =
        (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have ha0 : 0 ≤ s ^ (α : ℝ) / s := by positivity
      have hc0 : 0 ≤ s ^ (c : ℝ) / s := by positivity
      have hreal : s ^ n = (s ^ (α : ℝ) / s) ^ (1 / 2 : ℝ) * (s ^ (c : ℝ) / s) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow ha0 hc0, div_mul_div_comm, ← Real.rpow_add hs0, ← sq,
          ← Real.rpow_natCast s 2, ← Real.rpow_sub hs0, ← Real.rpow_mul hs0.le,
          ← Real.rpow_natCast]
        congr 1
        have : (c : ℝ) = 2 * (n + 1) - α := by
          rw [hcdef, Nat.cast_sub hαn.le]
          push_cast
          ring
        rw [this]
        push_cast
        ring
      have hA2 : A (s / 2) ^ (1 / 2 : ℝ) = ‖HU (s / 2, x)‖ₑ := by
        rw [hA, ← ENNReal.rpow_mul]
        norm_num
      have hB2 : B (s / 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (H (s / 2, x))) := by
        rw [hB, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg _ (by norm_num)]
        · rw [← hH _ (half_pos hs0) x]
          exact heatGradSq_nonneg _ _ _ _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        hA2, hB2, ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num), hF]
      simp only
      rw [hreal, ENNReal.ofReal_mul (Real.rpow_nonneg ha0 _)]
      ring
    have hWx : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2) ≤
        ENNReal.ofReal (2 ^ (α : ℝ)) * W x := by
      refine (lintegral_Ioc_weight_comp_half_le (α : ℝ) A).trans (le_of_eq ?_)
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hA, Real.rpow_natCast]
      beta_reduce
      rw [← hHU t ht.1 x, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    have hGx : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2) ≤
        ENNReal.ofReal (2 ^ (M : ℝ)) * G x := by
      have hMc : (M : ℝ) ≤ (c : ℝ) := by exact_mod_cast hM
      calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)
          ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (M : ℝ) / s) * B (s / 2) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs =>
              mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hMc) hs.1.le
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (M : ℝ) / s) * B (s / 2) :=
            lintegral_mono_set Ioc_subset_Ioi_self
        _ = ENNReal.ofReal (2 ^ (M : ℝ)) * G x := by
            rw [lintegral_Ioi_weight_comp_half (M : ℝ) B]
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            rw [hB, Real.rpow_natCast]
            beta_reduce
            rw [← hH t ht x]
    calc ∫⁻ s in Ioc (0 : ℝ) 1, F s x
        = ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ) :=
          setLIntegral_congr_fun measurableSet_Ioc hpt
      _ ≤ _ := hH2
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hWx (by norm_num))
          (ENNReal.rpow_le_rpow hGx (by norm_num))
  -- Hölder's inequality in `x`
  have hHx := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    ((hWm.pow_const (1 / 2 : ℝ)).aemeasurable) ((hGm.pow_const (1 / 2 : ℝ)).aemeasurable)
  simp only [Pi.mul_apply] at hHx
  have ep : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ p = X ^ (p / 2) := fun X => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have eq' : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ q = X ^ (q / 2) := fun X => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [ep, eq'] at hHx
  rw [hL]
  calc ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x
      ≤ ∫⁻ x, (ENNReal.ofReal (2 ^ (α : ℝ)) * W x) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 ^ (M : ℝ)) * G x) ^ (1 / 2 : ℝ) := lintegral_mono hCS
    _ = ENNReal.ofReal (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 ^ (M : ℝ)) ^ (1 / 2 : ℝ) *
          ∫⁻ x, W x ^ (1 / 2 : ℝ) * G x ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring
    _ ≤ _ := mul_le_mul' le_rfl hHx

/-! ## The test side: (D.3) at order `0` -/

/-- `[g]_{W^{0,q}} = ‖g‖_{L^q}` for the family of derivatives of a continuous `g`. -/
theorem sobolevSeminormLp_zero_foldr {q : ℝ} (hq : 0 < q) {g : Vec d → ℝ} (hg : Continuous g) :
    sobolevSeminormLp 0 q (fun l => l.foldr coordinateDerivative g) =
      eLpNorm g (ENNReal.ofReal q) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, sobolevSeminormLp]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, List.foldr_nil]
  rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- **(D.3) at order `0` for a test**:
`‖(∫_0^∞ t^M |∇^M Φ(t) ∗ h|² dt/t)^{1/2}‖_{L^q} ≤ C ‖h‖_{L^q}`
for `M ≥ 1` (`propositionD2_integer` at `α = 0`). -/
theorem heatSquare_test_le {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
          ENNReal.ofReal (heatGradSq M t h x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume := by
  obtain ⟨C, hC, hD⟩ := propositionD2_integer (d := d) 0 M hM q hq
  refine ⟨C, hC, fun h hh hch => ?_⟩
  have h1 := hD h _ (isSobolevFamilyLp_of_smooth q 0 hh hch)
  rwa [Nat.sub_zero, sobolevSeminormLp_zero_foldr (by linarith) hh.continuous] at h1

/-! ## Conjunct I -/

/-- **One weak derivative**: for `|v| ≤ α < k`,
`‖G_v‖_{L^q} ≤ C (‖u‖_{L^q} + ∑_{|w| = k} ‖∂_w u‖_{W^{α−k,q}})`, from Proposition D.1 (the second
inequality of (D.1)) at the order `k − α`, taken as a hypothesis. -/
theorem eLpNorm_family_le_of_upper (hU : propositionD1_integer_upper_statement d) {q : ℝ}
    (hq : 1 < q) {k α : ℕ} (hα : 1 ≤ α) (hαk : α < k) (v : List (Fin d)) (hv : v.length ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u G →
      eLpNorm (G v) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d,
            negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u)) := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hq1 : 1 < q / (q - 1) := hpq.symm.lt
  set M : ℕ := 2 * (k + 1) + v.length - k with hMdef
  have hM0 : 0 < M := by omega
  have hMc : M ≤ 2 * (k + 1) - (k - α) := by omega
  obtain ⟨CT, hCT, hT⟩ := enorm_distribPairing_le_taylor hq k v.reverse
  obtain ⟨CU, hCU, hUb⟩ := hU (k - α) (by omega) q hq
  obtain ⟨C₂, hC₂, hD2⟩ := heatSquare_test_le (d := d) hM0 hq1
  set c₁ : ℝ := (2 ^ ((k - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * (2 ^ (M : ℝ)) ^ (1 / 2 : ℝ) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set CR : ℝ := 1 / (k ! : ℝ) * (d : ℝ) ^ (k + 1) * (c₁ * (CU * C₂)) with hCR
  have hCR0 : 0 ≤ CR := by positivity
  refine ⟨CT + CR, add_nonneg hCT hCR0, fun u G hS => ?_⟩
  have hu : MemLp u (ENNReal.ofReal q) volume := by
    have h := hS.memLp [] (Nat.zero_le _)
    rwa [hS.nil] at h
  set N : ℝ≥0∞ := ∑ w : Fin k → Fin d,
    negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u) with hN
  set X : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal q) volume + N with hX
  -- duality over the tests
  have hGv := hS.memLp v hv
  refine (le_of_eq_of_le (by rw [Measure.restrict_univ]) (eLpNorm_restrict_le_testSup
    (μ := volume) isOpen_univ hq ((hGv.locallyIntegrable
      (ENNReal.one_le_ofReal.mpr hq.le)).locallyIntegrableOn univ))).trans ?_
  refine iSup_le fun ⟨h, hh, hch, _, hhn⟩ => ?_
  dsimp only
  rw [← Real.enorm_eq_ofReal_abs, integral_family_mul_eq_distribPairing hq hS v hv hh hch]
  refine (hT u hu h hh hch).trans ?_
  -- each remainder term
  have hR : ∀ o : Fin (k + 1) → Fin d,
      ∫⁻ s in Ioc (0 : ℝ) 1, remainderTerm k k v.reverse o u h s ≤
        ENNReal.ofReal (c₁ * (CU * C₂)) * N := by
    intro o
    set A := (doubledList o ++ v.reverse).take k with hA
    have hAlen : A.length = k := by
      rw [hA, List.length_take_of_le]
      rw [List.length_append, length_doubledList]
      omega
    set U := distribHeatFlow {A} (fun _ => u) with hUdef
    have hUk : ∀ t x, U t x = kconv (heatKernelDeriv t A) u x := fun t x => by
      simp [hUdef, distribHeatFlow]
    obtain ⟨HU, hHUm, hHU⟩ := exists_measurable_distribHeatFlow {A}
      (f := fun _ => u) (fun _ _ => hu.aestronglyMeasurable)
    have hlen : 2 * (k + 1) + v.reverse.length - k = M := by
      rw [List.length_reverse]
    have hrem := lintegral_remainder_heatSquare_le_of_le hpq (α := k - α) (n := k) (M := M)
      (by omega) hMc hHUm hHU hh
    have heq : ∫⁻ s in Ioc (0 : ℝ) 1, remainderTerm k k v.reverse o u h s =
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ k) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
          ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) h x)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      simp only [remainderTerm, hUk, hlen, hA]
    -- the `u` side by Proposition D.1, the `h` side by (D.3)
    have hSU : (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (k - α) / t) *
        ENNReal.ofReal (U t x ^ 2)) ^ (q / 2)) ^ (1 / q) ≤ ENNReal.ofReal CU * N := by
      refine (hUb {A} (fun _ => u) (fun _ _ => hu)).trans (mul_le_mul' le_rfl ?_)
      have hw : A = List.ofFn (fun i : Fin k => A.get (Fin.cast hAlen.symm i)) := by
        refine List.ext_get (by simp [hAlen]) fun n h1 h2 => ?_
        simp
      rw [hN, hw]
      exact Finset.single_le_sum (f := fun w : Fin k → Fin d =>
        negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u))
        (fun _ _ => bot_le) (Finset.mem_univ _)
    have hSH := (hD2 h hh hch).trans (mul_le_mul' le_rfl hhn)
    rw [mul_one] at hSH
    rw [heq]
    refine hrem.trans ?_
    calc ENNReal.ofReal (2 ^ ((k - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (2 ^ (M : ℝ)) ^ (1 / 2 : ℝ) *
          ((∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (k - α) / t) *
            ENNReal.ofReal (U t x ^ 2)) ^ (q / 2)) ^ (1 / q) *
          (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
            ENNReal.ofReal (heatGradSq M t h x)) ^ (q / (q - 1) / 2)) ^ (1 / (q / (q - 1))))
        ≤ ENNReal.ofReal (2 ^ ((k - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (2 ^ (M : ℝ)) ^ (1 / 2 : ℝ) *
              ((ENNReal.ofReal CU * N) * ENNReal.ofReal C₂) :=
          mul_le_mul' le_rfl (mul_le_mul' hSU hSH)
      _ = _ := by
          rw [hc₁, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCU,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          ring
  -- assembly
  have hsum : ∑ o : Fin (k + 1) → Fin d,
      ∫⁻ s in Ioc (0 : ℝ) 1, remainderTerm k k v.reverse o u h s ≤
      (d : ℝ≥0∞) ^ (k + 1) * (ENNReal.ofReal (c₁ * (CU * C₂)) * N) := by
    refine (Finset.sum_le_sum fun o _ => hR o).trans (le_of_eq ?_)
    simp [Finset.card_univ]
  calc ENNReal.ofReal CT * eLpNorm u (ENNReal.ofReal q) volume *
          eLpNorm h (ENNReal.ofReal (q / (q - 1))) volume +
        ENNReal.ofReal (1 / (k ! : ℝ)) * ∑ o : Fin (k + 1) → Fin d,
          ∫⁻ s in Ioc (0 : ℝ) 1, remainderTerm k k v.reverse o u h s
      ≤ ENNReal.ofReal CT * eLpNorm u (ENNReal.ofReal q) volume * 1 +
          ENNReal.ofReal (1 / (k ! : ℝ)) *
            ((d : ℝ≥0∞) ^ (k + 1) * (ENNReal.ofReal (c₁ * (CU * C₂)) * N)) :=
        add_le_add (mul_le_mul' le_rfl hhn) (mul_le_mul' le_rfl hsum)
    _ = ENNReal.ofReal CT * eLpNorm u (ENNReal.ofReal q) volume + ENNReal.ofReal CR * N := by
        rw [mul_one, hCR,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (k ! : ℝ) * (d : ℝ) ^ (k + 1) by positivity),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (k ! : ℝ) by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal (CT + CR) * X := by
        rw [hX, mul_add]
        exact add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCR0)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCT)) le_rfl)

/-- **The observation of the proof of Proposition D.5, `α ∈ ℕ`** (AKM.txt 30018-30020), the first
conjunct of `liftingObservation_statement`, from Proposition D.1 (the second inequality of (D.1),
`propositionD1_integer_upper_statement`) taken as a hypothesis.

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND): the observation
`‖u‖_{W^{α,q}} ⩽ C‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}` (AKM.txt 30018-30020) is stated without proof;
it is part of the heat kernel characterization of Sobolev spaces that the book cites from
Triebel [127] (Theorems 1.8.1, 1.8.3; AKM.txt 29108-29119). Proved here (case `α ∈ ℕ`) with the
book's Appendix D tools instead of Triebel's Fourier-analytic proof: duality over `C_c^∞` tests;
the heat-flow Taylor formula (D.21), whose remainder carries `k` derivatives onto `u`;
Cauchy–Schwarz in time and Hölder in space as in (D.23); Proposition D.1 (second inequality of
(D.1)) for each `∂_w u`, `|w| = k`, on the side of `u`; and (D.3) with `α = 0`, i.e. (D.8), on the
side of the test.

Route checked by lc-chk2 (batches/d5l-route.md, '### Simpler route'): duality
`eLpNorm_restrict_le_testSup`, Taylor formula `distribPairing_eq_taylor` (through
`enorm_distribPairing_le_taylor`), Proposition D.1 for `∂_w u` at the order `k − α`
(`propositionD1_integer_upper_statement`), and (D.3) at order `0` for the test
(`propositionD2_integer`, `heatSquare_test_le`). lc-chk2's alternative, without Proposition D.1:
the borderline order by `Φ(s) = Φ(s/2) ∗ Φ(s/2)` and (D.8) on both sides. -/
theorem liftingObservation_integer_of_upper (hU : propositionD1_integer_upper_statement d) :
    ∀ q : ℝ, 1 < q → ∀ k : ℕ, ∀ α : ℕ, 1 ≤ α → α < k →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
        IsSobolevFamilyLp q α u G →
        integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C₀ *
          (eLpNorm u (ENNReal.ofReal q) volume +
            ∑ w : Fin k → Fin d,
              negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u)) := by
  intro q hq k α hα hαk
  have hex : ∀ v : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ (v.length ≤ α →
      ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ), IsSobolevFamilyLp q α u G →
        eLpNorm (G v) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal q) volume +
            ∑ w : Fin k → Fin d,
              negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u))) := by
    intro v
    by_cases hv : v.length ≤ α
    · obtain ⟨C, hC, h⟩ := eLpNorm_family_le_of_upper hU hq hα hαk v hv
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hv⟩
  choose C hC0 hC using hex
  refine ⟨∑ j ∈ Finset.range (α + 1), ∑ w : Fin j → Fin d, C (List.ofFn w),
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hC0 _, fun u G hS => ?_⟩
  unfold integerSobolevFamilyNorm
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun w _ => hC0 _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => hC0 _), Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  have hj' : (List.ofFn w).length ≤ α := by
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact hC _ hj' u G hS

/-- **The observation of the proof of Proposition D.5, `α ∈ ℕ`** (AKM.txt 30018-30020): the first
conjunct of `liftingObservation_statement`, with Proposition D.1, the second inequality of (D.1),
supplied (`propositionD1_integer_upper`).

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND): the observation
`‖u‖_{W^{α,q}} ⩽ C‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}` (AKM.txt 30018-30020) is stated without proof;
it is part of the heat kernel characterization of Sobolev spaces that the book cites from
Triebel [127] (Theorems 1.8.1, 1.8.3; AKM.txt 29108-29119). Proved here (case `α ∈ ℕ`) with the
book's Appendix D tools instead of Triebel's Fourier-analytic proof: duality over `C_c^∞` tests;
the heat-flow Taylor formula (D.21), whose remainder carries `k` derivatives onto `u`;
Cauchy–Schwarz in time and Hölder in space as in (D.23); Proposition D.1 (second inequality of
(D.1)) for each `∂_w u`, `|w| = k`, on the side of `u`; and (D.3) with `α = 0`, i.e. (D.8), on the
side of the test.

Route checked by lc-chk2 (batches/d5l-route.md); the proof is `liftingObservation_integer_of_upper`
with `propositionD1_integer_upper`. -/
theorem liftingObservation_integer :
    ∀ q : ℝ, 1 < q → ∀ k : ℕ, ∀ α : ℕ, 1 ≤ α → α < k →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
        IsSobolevFamilyLp q α u G →
        integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C₀ *
          (eLpNorm u (ENNReal.ofReal q) volume +
            ∑ w : Fin k → Fin d,
              negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u)) :=
  liftingObservation_integer_of_upper propositionD1_integer_upper

/-- Check: `liftingObservation_integer` has the type of the first conjunct of
`liftingObservation_statement d`, by `rfl`. -/
example : ∃ B : Prop,
    liftingObservation_statement d = (type_of% (@liftingObservation_integer d) ∧ B) :=
  ⟨_, rfl⟩

end QSH
