import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma213
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerSubcubes
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerIndependence

/-!
# Lemma 11.5: the variance of the mean gradient of the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.5, (11.43)–(11.46): there is `κ(d) > 0` such that for every `Λ` there is
`C < ∞` such that for every `K ≥ 1`, every law of `Lagrangian d Λ K` satisfying
`LagrangianLawHypotheses`, every `q` and `m ∈ ℕ`,
`var[⨍_{□_m} ∇u(·, □_m, q)] ≤ C (K + |q|)² 3^{-mκ} + C Σ_{n=0}^m 3^{-κ(m-n)} τ_n*(q)`
(`lemma_11_5`, (11.43)).

The proof is that of Lemma 2.13 (`lemma_2_13`). Write `M_n = ⨍_{□_n} ∇u(·, □_n, q) = D_q μ*(□_n, q)`
(`Lagrangian.IsMaximizer.gradient_muStar`) and `σ²_n = var[M_n]`. Step 1, (11.44)
(`Lagrangian.euclideanSq_gradient_muStar_succ_sub_le`, integrated in
`integral_euclideanSq_gradient_muStar_succ_sub_le`): `E|M_{n+1} - 3^{-d} Σₖ M(Qₖ)|² ≤ 2 τₙ*(q)`.
Step 2, (11.45): the `M(Qₖ)` have the law of `M_n`, and for `n ≥ 1` the two opposite corner
subcubes of `□_{n+1}` are independent, so
`var[3^{-d} Σₖ M(Qₖ)] ≤ (1 - 2·9^{-d}) σ²_n`. Step 3, (11.46): Young's inequality gives
`σ²_{n+1} ≤ (1 - 9^{-d}) σ²_n + 2 (1 + 9^d) τₙ*(q)` for `n ≥ 1`
(`vecVariance_gradient_muStar_succ_le`), and iterating with the uniform bound
`σ²_n ≤ 4 (K + |q|)²` (`euclideanSq_gradient_muStar_le`) gives the claim, with
`3^{-κ} = 1 - 9^{-d}`. As in `lemma_2_13`, the contraction is used from `n = 1` on, since the
corner subcubes of `□_1` are not at distance larger than `1`.
-/

open MeasureTheory Filter Set ProbabilityTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

/-! ## A uniform bound on the mean gradient -/

/-- The mean gradient of the maximizer is bounded by `|D_q μ*(U, q)|² ≤ 4 (K + |q|)²` for `K > 0`:
by (11.29) at `q' = q + s D_q μ*(U, q)` and `0 ≤ μ*(U, q) ≤ (K + |q'|)² / 2`. -/
theorem euclideanSq_gradient_muStar_le (L : Lagrangian d Λ K) (hK : 0 < K) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (q : Vec d) :
    euclideanSq (gradient (L.muStar U) q) ≤ 4 * (K + euclideanNorm q) ^ 2 := by
  obtain ⟨u, g, hu⟩ := L.exists_isMaximizer hUo hUb hUc hne q
  have hg := hu.gradient_muStar hUo hUb hUc hne
  have hb := fun q' => hu.muStar_sub_sub_dot_bounds hUo hUb hUc hne q'
  rw [hg]
  set G : Vec d := fun i => ⨍ x in U, g x i ∂volume with hG
  have hqn : 0 ≤ euclideanNorm q := Real.sqrt_nonneg _
  have hT0 : 0 < K + euclideanNorm q := by linarith
  have hN0 : 0 ≤ euclideanNorm G := Real.sqrt_nonneg _
  have hN2 : euclideanNorm G ^ 2 = euclideanSq G := Real.sq_sqrt (by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [← hN2]
  by_contra hlt
  push Not at hlt
  set N := euclideanNorm G with hNdef
  set S := K + euclideanNorm q with hS
  have hNS : 2 * S < N := by nlinarith
  have hN : 0 < N := by linarith
  set s : ℝ := S / N with hs
  have hs0 : 0 < s := div_pos hT0 hN
  have hlow := (hb (q + s • G)).1
  have hdot : dot (q + s • G - q) G = s * euclideanSq G := by
    rw [add_sub_cancel_left]
    simp only [dot, Pi.smul_apply, smul_eq_mul, euclideanSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq (q + s • G - q) := by
    have := euclideanSq_nonneg (q + s • G - q)
    positivity
  have hm0 := L.muStar_nonneg hUb q
  have hup := L.muStar_le_sq_div_two hUb.measure_lt_top.ne (q + s • G)
  rw [abs_of_pos hK] at hup
  have hq' : euclideanNorm (q + s • G) ≤ euclideanNorm q + S := by
    refine (euclideanNorm_add_le _ _).trans ?_
    rw [euclideanNorm_smul_of_zero_le s hs0.le, hs, div_mul_cancel₀ _ hN.ne']
  rw [hdot] at hlow
  have hsE : s * euclideanSq G = S * N := by
    rw [← hN2, hs]
    field_simp
  have h1 : (K + euclideanNorm (q + s • G)) ^ 2 / 2 ≤ 2 * S ^ 2 := by
    have h2 : K + euclideanNorm (q + s • G) ≤ 2 * S := by linarith
    have h3 : 0 ≤ K + euclideanNorm (q + s • G) := by
      have : 0 ≤ euclideanNorm (q + s • G) := Real.sqrt_nonneg _
      linarith
    nlinarith
  have hSN : S * N ≤ 2 * S ^ 2 := by
    rw [hsE] at hlow
    linarith
  nlinarith

end Lagrangian

/-! ## Integrability -/

private theorem convex_partitionCube_one (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    Convex ℝ (partitionCube n 1 k) := by
  have h : Convex ℝ (triadicCube d n) := convex_triadicCube n
  convert h.translate_preimage_right (-latticeShift (partitionCenter n 1 k)) using 1
  ext x
  simp [partitionCube, sub_eq_neg_add]

private theorem isBounded_partitionCube_one (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    Bornology.IsBounded (partitionCube n 1 k) :=
  (isBounded_triadicCube (n + 1)).subset (partitionCube_subset n 1 k)

private theorem partitionCube_one_nonempty (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    (partitionCube n 1 k).Nonempty :=
  ⟨latticeShift (partitionCenter n 1 k), by
    show latticeShift (partitionCenter n 1 k) - latticeShift (partitionCenter n 1 k) ∈
      triadicCube d n
    rw [sub_self]
    exact mem_triadicCube_iff.mpr fun i => by simp⟩

/-- The components of the mean gradient `D_q μ*(U, q)` are measurable. -/
private theorem measurable_gradient_muStar {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar U) q i) :=
  (measurable_gradient_muStar_localSigma hUo hUb hUc q i).mono (lagrangianLocalSigma_le _) le_rfl

/-- The components of the mean gradient `D_q μ*(U, q)` are square integrable, for `K > 0`. -/
private theorem memLp_gradient_muStar {P : Measure (Lagrangian d Λ K)} [IsProbabilityMeasure P]
    (hK : 0 < K) {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hne : U.Nonempty) (q : Vec d) (i : Fin d) :
    MemLp (fun L : Lagrangian d Λ K => gradient (L.muStar U) q i) 2 P :=
  memLp_two_of_bound (measurable_gradient_muStar hUo hUb hUc q i) fun L =>
    (sq_apply_le_euclideanSq _ i).trans (L.euclideanSq_gradient_muStar_le hK hUo hUb hUc hne q)

/-- `L ↦ μ*(U, q)` is integrable. -/
private theorem integrable_muStar {P : Measure (Lagrangian d Λ K)} [IsProbabilityMeasure P]
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (q : Vec d) : Integrable (fun L : Lagrangian d Λ K => L.muStar U q) P :=
  Integrable.of_bound ((measurable_muStar hUo hUb hUc q).mono (lagrangianLocalSigma_le _)
    le_rfl).aestronglyMeasurable ((|K| + euclideanNorm q) ^ 2 / 2) (Eventually.of_forall fun L => by
      rw [Real.norm_eq_abs, abs_of_nonneg (L.muStar_nonneg hUb q)]
      exact L.muStar_le_sq_div_two hUb.measure_lt_top.ne q)

/-! ## The recursion -/

/-- **Step 1 of Lemma 11.5**, (11.44) in expectation:
`E|M_{n+1} - 3^{-d} Σₖ M(Qₖ)|² ≤ 2 τₙ*(q)`. -/
theorem integral_euclideanSq_gradient_muStar_succ_sub_le {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    ∫ L, euclideanSq (gradient (L.muStar (triadicCube d (n + 1))) q -
        ((3 : ℝ) ^ d)⁻¹ • ∑ k : Fin d → Fin (3 ^ 1),
          gradient (L.muStar (partitionCube n 1 k)) q) ∂P ≤ 2 * tauStar P n q := by
  have := hP.1
  have hJk : ∀ k : Fin d → Fin (3 ^ 1), Integrable (fun L : Lagrangian d Λ K =>
      L.muStar (partitionCube n 1 k) q) P := fun k =>
    integrable_muStar (isOpen_partitionCube n 1 k) (isBounded_partitionCube_one n k)
      (convex_partitionCube_one n k) q
  have hJn := integrable_muStar_triadicCube hP (n + 1) q
  have hsum : Integrable (fun L : Lagrangian d Λ K => ((3 : ℝ) ^ d)⁻¹ *
      ∑ k : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 k) q) P :=
    (integrable_finsetSum _ fun k _ => hJk k).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun L => euclideanSq_nonneg _)
    ((hsum.sub hJn).const_mul 2) (Eventually.of_forall fun L =>
      L.euclideanSq_gradient_muStar_succ_sub_le n q)).trans ?_
  rw [integral_const_mul, integral_sub' hsum hJn, integral_const_mul,
    integral_finsetSum _ fun k _ => hJk k]
  simp only [integral_muStar_partitionCube hP n _ q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ((3 : ℝ) ^ d)⁻¹ * (((3 ^ 1) ^ d : ℕ) * ∫ L, L.muStar (triadicCube d n) q ∂P) =
      ∫ L, L.muStar (triadicCube d n) q ∂P := by
    rw [← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_mul]
  rw [h3]
  unfold tauStar
  exact le_rfl

/-- `σ²_n ≤ 4 (K + |q|)²`. -/
theorem vecVariance_gradient_muStar_le {P : Measure (Lagrangian d Λ K)}
    [IsProbabilityMeasure P] (hK : 0 < K) (n : ℕ) (q : Vec d) :
    vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q) ≤
      4 * (K + euclideanNorm q) ^ 2 := by
  refine (vecVariance_le_integral_euclideanSq fun i => memLp_gradient_muStar hK
    (isOpen_triadicCube n) (isBounded_triadicCube n) (convex_triadicCube n)
    (triadicCube_nonempty n) q i).trans ?_
  have h := integral_mono_of_nonneg (Eventually.of_forall fun L => euclideanSq_nonneg _)
    (integrable_const (μ := P) (4 * (K + euclideanNorm q) ^ 2)) (Eventually.of_forall fun L =>
      L.euclideanSq_gradient_muStar_le hK (isOpen_triadicCube (d := d) n) (isBounded_triadicCube n)
        (convex_triadicCube n) (triadicCube_nonempty n) q)
  rwa [integral_const, probReal_univ, one_smul] at h

/-- **The recursion** `σ²_{n+1} ≤ (1 - 9^{-d}) σ²_n + 2 (1 + 9^d) τₙ*(q)` for `n ≥ 1`,
(11.46). -/
theorem vecVariance_gradient_muStar_succ_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n) (q : Vec d) :
    vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d (n + 1))) q) ≤
      (1 - 1 / 9 ^ d) *
          vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q) +
        2 * (1 + 9 ^ d) * tauStar P n q := by
  have : IsProbabilityMeasure P := hP.1
  set w : ℝ := ((3 : ℝ) ^ d)⁻¹ with hw
  set Z : (Fin d → Fin (3 ^ 1)) → Lagrangian d Λ K → Vec d := fun k L =>
    gradient (L.muStar (partitionCube n 1 k)) q with hZdef
  set Y : Lagrangian d Λ K → Vec d := fun L => w • ∑ k, Z k L with hYdef
  set X : Lagrangian d Λ K → Vec d := fun L =>
    gradient (L.muStar (triadicCube d (n + 1))) q - Y L with hXdef
  set σ2 := vecVariance P (fun L : Lagrangian d Λ K =>
    gradient (L.muStar (triadicCube d n)) q) with hσ2
  have hZm : ∀ k i, Measurable fun L => Z k L i := fun k i =>
    measurable_gradient_muStar (isOpen_partitionCube n 1 k) (isBounded_partitionCube_one n k)
      (convex_partitionCube_one n k) q i
  have hZ : ∀ k i, MemLp (fun L => Z k L i) 2 P := fun k i =>
    memLp_gradient_muStar hK (isOpen_partitionCube n 1 k) (isBounded_partitionCube_one n k)
      (convex_partitionCube_one n k) (partitionCube_one_nonempty n k) q i
  have hM : ∀ i, MemLp (fun L : Lagrangian d Λ K =>
      gradient (L.muStar (triadicCube d (n + 1))) q i) 2 P := fun i =>
    memLp_gradient_muStar hK (isOpen_triadicCube (n + 1)) (isBounded_triadicCube (n + 1))
      (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)) q i
  have hY : ∀ i, MemLp (fun L => Y L i) 2 P := memLp_smul_sum_apply w hZ
  have hX : ∀ i, MemLp (fun L => X L i) 2 P := fun i => (hM i).sub (hY i)
  have hvar : ∀ k, vecVariance P (Z k) = σ2 := fun k =>
    vecVariance_gradient_muStar_partitionCube hP n k q
  have hk : (fun _ : Fin d => (0 : Fin (3 ^ 1))) ≠ fun _ => 2 := fun h => by
    have := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    exact absurd this (by decide)
  have hYvar := vecVariance_smul_sum_le_of_indepFun (P := P) w hZm hZ hvar hk
    fun i => indepFun_gradient_muStar_corner hP hn q i
  have hcard : (Fintype.card (Fin d → Fin (3 ^ 1)) : ℝ) = 3 ^ d := by
    simp
  rw [hcard] at hYvar
  have hY' : vecVariance P Y ≤ (1 - 2 / 9 ^ d) * σ2 := by
    refine hYvar.trans (le_of_eq ?_)
    rw [hw]
    have h3 : (0 : ℝ) < 3 ^ d := by positivity
    have h9 : (9 : ℝ) ^ d = (3 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h9]
    field_simp
  have hXvar : vecVariance P X ≤ 2 * tauStar P n q :=
    (vecVariance_le_integral_euclideanSq hX).trans
      (integral_euclideanSq_gradient_muStar_succ_sub_le hP n q)
  have ht : (0 : ℝ) < 1 / 9 ^ d := by positivity
  have hsplit : (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d (n + 1))) q) =
      fun L => X L + Y L := funext fun L => (sub_add_cancel _ _).symm
  rw [hsplit]
  refine (vecVariance_add_le hX hY ht).trans ?_
  have hσ0 : 0 ≤ σ2 := vecVariance_nonneg _
  have hτ0 := tauStar_nonneg hP n q
  have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have hinv : (1 / 9 ^ d : ℝ)⁻¹ = 9 ^ d := by rw [one_div, inv_inv]
  rw [hinv]
  have e1 : (1 + 1 / 9 ^ d) * (1 - 2 / 9 ^ d) ≤ (1 - 1 / 9 ^ d : ℝ) := by
    have h0 : 0 < (9 : ℝ) ^ d := by positivity
    simp only [div_eq_mul_inv]
    have hi : 0 < ((9 : ℝ) ^ d)⁻¹ := inv_pos.mpr h0
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left hY' (by positivity : (0 : ℝ) ≤ 1 + 1 / 9 ^ d)
  have e3 := mul_le_mul_of_nonneg_left hXvar (by positivity : (0 : ℝ) ≤ 1 + 9 ^ d)
  have e4 := mul_le_mul_of_nonneg_right e1 hσ0
  nlinarith

/-! ## Lemma 11.5 -/

/-- **Lemma 11.5**, (11.43): there is `κ(d) > 0` such that, for every `Λ`, there is `C < ∞` such
that for every `K ≥ 1`, every law `P` of Lagrangians satisfying `LagrangianLawHypotheses`, every
`q`, every `m ∈ ℕ` and every choice of the maximizers `u(·, □_m, q)`, the spatial averages
`⨍_{□_m} ∇u(·, □_m, q)` are integrable and
`var[⨍_{□_m} ∇u(·, □_m, q)] ≤ C (K + |q|)² 3^{-mκ} + C Σ_{n=0}^m 3^{-κ(m-n)} τₙ*(q)`. -/
theorem lemma_11_5 [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ q : Vec d, ∀ m : ℕ,
      ∀ (u : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, L.IsMaximizer (triadicCube d m) q (u L) (g L)) →
        (∀ i, Integrable (fun L => ⨍ x in triadicCube d m, g L x i) P) ∧
        vecVariance P (fun L i => ⨍ x in triadicCube d m, g L x i) ≤
          C * (K + euclideanNorm q) ^ 2 * (3 : ℝ) ^ (-(κ * m)) +
            C * ∑ n ∈ Finset.range (m + 1),
              (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) * tauStar P n q := by
  set ρ : ℝ := 1 - 1 / 9 ^ d with hρdef
  have h9 : (1 : ℝ) < 9 ^ d := one_lt_pow₀ (by norm_num) (NeZero.ne d)
  have hρ0 : 0 < ρ := by
    rw [hρdef, sub_pos, div_lt_one (by positivity)]
    exact h9
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    have : (0 : ℝ) < 1 / 9 ^ d := by positivity
    linarith
  set κ : ℝ := Real.logb 3 ρ⁻¹ with hκdef
  have hκ : 0 < κ := Real.logb_pos (by norm_num) (one_lt_inv₀ hρ0 |>.mpr hρ1)
  have h3κ : (3 : ℝ) ^ (-κ) = ρ := by
    rw [Real.rpow_neg (by norm_num), hκdef, Real.rpow_logb (by norm_num) (by norm_num)
      (inv_pos.mpr hρ0), inv_inv]
  have hpowκ : ∀ k : ℕ, (3 : ℝ) ^ (-(κ * k)) = ρ ^ k := fun k => by
    rw [← h3κ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  set c : ℝ := 2 * (1 + 9 ^ d) with hc
  refine ⟨κ, hκ, fun Λ => ⟨max (4 / ρ) (c / ρ), le_max_of_le_left (by positivity), ?_⟩⟩
  intro K hK P hP q m u g hmax
  have : IsProbabilityMeasure P := hP.1
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hfun : (fun L i => ⨍ x in triadicCube d m, g L x i) =
      fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d m)) q := by
    funext L
    exact ((hmax L).gradient_muStar (isOpen_triadicCube m) (isBounded_triadicCube m)
      (convex_triadicCube m) (triadicCube_nonempty m)).symm
  refine ⟨fun i => ?_, ?_⟩
  · have e : (fun L => ⨍ x in triadicCube d m, g L x i) =
        fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d m)) q i := by
      funext L
      exact congrFun (congrFun hfun L) i
    rw [e]
    exact (memLp_gradient_muStar hK0 (isOpen_triadicCube m) (isBounded_triadicCube m)
      (convex_triadicCube m) (triadicCube_nonempty m) q i).integrable one_le_two
  rw [hfun]
  have hrec := le_of_recursion (σ := fun n => vecVariance P
      (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q))
    (τ := fun n => tauStar P n q) hρ0 hρ1.le
    (by positivity : (0 : ℝ) ≤ 4 * (K + euclideanNorm q) ^ 2) (by positivity)
    (fun n => tauStar_nonneg hP n q) (fun n => vecVariance_gradient_muStar_le hK0 n q)
    (fun n hn => vecVariance_gradient_muStar_succ_le hP hK0 hn q) m
  refine hrec.trans ?_
  have hC1 : 4 / ρ ≤ max (4 / ρ) (c / ρ) := le_max_left _ _
  have hC2 : c / ρ ≤ max (4 / ρ) (c / ρ) := le_max_right _ _
  have hterm : ∀ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) = ρ ^ (m - n) := fun n hn => by
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← hpowκ (m - n), Nat.cast_sub hnm]
  have hsum_eq : ∑ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) * tauStar P n q =
      ∑ n ∈ Finset.range (m + 1), ρ ^ (m - n) * tauStar P n q :=
    Finset.sum_congr rfl fun n hn => by rw [hterm n hn]
  rw [hpowκ m, hsum_eq]
  have hs0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), ρ ^ (m - n) * tauStar P n q :=
    Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hρ0.le _) (tauStar_nonneg hP n q)
  have hρm : 0 ≤ (K + euclideanNorm q) ^ 2 * ρ ^ m := by positivity
  have e1 : 4 * (K + euclideanNorm q) ^ 2 / ρ * ρ ^ m =
      4 / ρ * ((K + euclideanNorm q) ^ 2 * ρ ^ m) := by ring
  have := mul_le_mul_of_nonneg_right hC1 hρm
  have := mul_le_mul_of_nonneg_right hC2 hs0
  rw [e1]
  nlinarith

end QSH
