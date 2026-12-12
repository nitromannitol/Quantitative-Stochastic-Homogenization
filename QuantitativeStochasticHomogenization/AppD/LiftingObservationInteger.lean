import QuantitativeStochasticHomogenization.AppD.LpTestDuality
import QuantitativeStochasticHomogenization.AppD.PropositionD5Integer

/-!
# Appendix D: the observation of the proof of Proposition D.5, `α ∈ ℕ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, the observation of the proof of Proposition D.5 (AKM.txt 30018-30020),
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)} + ‖∇^k u‖_{W^{α−k,q}(ℝ^d)}`, for `α ∈ ℕ`: the first conjunct
of the named input `liftingObservation_statement` (AppD/LiftingObservation.lean), proved here from
the second inequality of (D.1) (`propositionD1_integer_upper_statement`), taken as a hypothesis
(`liftingObservation_integer_of_upper`).

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND; route checked by lc-chk2,
batches/d5l-route.md): the observation `‖u‖_{W^{α,q}} ⩽ C‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}`
(AKM.txt 30018-30020) is stated without proof; it is part of the heat kernel characterization of
Sobolev spaces that the book cites from Triebel [127] (Theorems 1.8.1, 1.8.3; AKM.txt
29108-29119). Proved here with the book's Appendix D tools instead of Triebel's Fourier-analytic
proof: duality over `C_c^∞` tests (`eLpNorm_restrict_le_testSup`), the heat-flow Taylor formula
(D.21) (`distribPairing_eq_taylor`) moving `k` derivatives onto `u`, Proposition D.1 (the second
inequality of (D.1), taken as a hypothesis) for `∂_w u` and (D.3) (`propositionD2_integer` at order
`0`) for the test. (lc-chk2's alternative, without Proposition D.1: the borderline order by
`Φ(s) = Φ(s/2) ∗ Φ(s/2)` and (D.8) on both sides.)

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
  ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖kconv (heatKernelDeriv (s / 2) ((doubledList o ++ v).take k)) u x‖ₑ *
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
      rw [integral_mul_heatSmooth_comm (by norm_num) (hUL (1 / 2) (by norm_num)).aestronglyMeasurable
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
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * ((ENNReal.ofReal cv * eLpNorm u (ENNReal.ofReal q) volume) *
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
        ENNReal.ofReal (1 / (k ! : ℝ)) * ∑ o : Fin (k + 1) → Fin d, remainderTerm k k v o u h s := by
      intro s hs
      have hc : ‖(-s) ^ k / (k ! : ℝ)‖ₑ = ENNReal.ofReal (1 / (k ! : ℝ)) * ENNReal.ofReal (s ^ k) := by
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

end QSH
