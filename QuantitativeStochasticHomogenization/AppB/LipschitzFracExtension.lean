import QuantitativeStochasticHomogenization.AppB.RemarkB12Cube
import QuantitativeStochasticHomogenization.AppB.TraceConeCubes
import QuantitativeStochasticHomogenization.AppB.FractionalChangeOfVariables

/-!
# Extension of `W^{α,p}`, `α ∈ (0, 1)`, from a bounded Lipschitz domain

Proposition B.13 follows from [1, Theorem 7.58] and the extension theorem, Proposition B.14
(p. 469); B.14 for `α ∈ (0, 1)` is cited from [47, Theorem 5.4] without proof
(p. 469). This module reconstructs that extension on bounded Lipschitz domains (standard
argument, not compared with [47]): cutoff lemma, chart partition of unity, one chart, assembly.
* `fractionalSeminormOn_mul_cutoff_le`: a cutoff `η`, `0 ≤ η ≤ 1`, vanishing on `W \ V`, with
  `|η x − η y| ≤ min(1, M|x − y|)`: `[η g]^p_{W^{α,p}(W)} ≤ 2^{p−1}([g]^p_{W^{α,p}(V ∩ W)} +
  2 d ω_d M^{αp}/(pα) ‖g‖^p_{L^p(V ∩ W)})`, from the generic cutoff bound and Lemma 9 of B.12.
* `exists_chartPartition_of_isLipschitzDomain`: the charts of `exists_coneChartData` with a
  ladder partition of unity `η_k = ψ_k ∏_{l<k}(1 − ψ_l)` of ramp cutoffs (`η_0` interior, by the
  distance to `Uᶜ`; `η_{j+1}` on `B_{ρ_j/2}(x_j)`), one Lipschitz constant, `∑ η = 1` on `U`.
* `exists_chartPiece_bound`: one chart, `χ · (g ∘ Ψ ∘ absCoord i ∘ Φ)` with `g = η u`
  (`chartReflect`, the even reflection across the graph, then an outer cutoff `χ`): it equals
  `η u` on `U`, and its `L^p` norm and seminorm on `ℝ^d` are bounded by `[u]_{W^{α,p}(U)}` and
  `‖u‖_{L^p(U)}`.
-/

open MeasureTheory Set

open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Cutoff lemma**: `[η g]^p_{W^{α,p}(W)} ≤ 2^{p−1}([g]^p_{W^{α,p}(V ∩ W)} +
2 d ω_d M^{αp}/(pα) ∫_{V ∩ W} |g|^p)` for `0 ≤ η ≤ 1`, `η = 0` on `W \ V`,
`|η x − η y| ≤ min(1, M|x − y|)`. -/
theorem fractionalSeminormOn_mul_cutoff_le (hd : 1 ≤ d) {α p M : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 1 ≤ p) (hM : 0 < M) {V W : Set (Vec d)} (hV : MeasurableSet V) (hW : MeasurableSet W)
    {η g : Vec d → ℝ} (hg : Measurable g) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηL : ∀ x y, |η x - η y| ≤ min 1 (M * euclideanNorm (x - y)))
    (hηV : ∀ x ∈ W, x ∉ V → η x = 0) :
    fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => η x * g x) ^ p ≤
      2 ^ (p - 1) * (fractionalSeminormOn α (ENNReal.ofReal p) (V ∩ W) g ^ p +
        ENNReal.ofReal (2 * d * unitBallVolume d * M ^ (α * p) / (p * α)) *
          ∫⁻ x in V ∩ W, ‖g x‖ₑ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hα1' : 0 < 1 - α := by linarith
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  set c := (d : ℝ) * unitBallVolume d * M ^ (α * p) / (p * (α * (1 - α)))
  have hΨ : ∫⁻ h, ENNReal.ofReal (min 1 (M * euclideanNorm h) ^ p) *
      incrementKernel d (α * p) h ≤ ENNReal.ofReal c := by
    have h := lintegral_min_rpow_mul_incrementKernel_le_half_rpow hd hα hα1 hp0
      (s := 2 / M) (by positivity)
    have hM2 : (2 / M / 2 : ℝ) ^ (-(α * p)) = M ^ (α * p) := by
      rw [show (2 / M / 2 : ℝ) = M⁻¹ by field_simp, Real.inv_rpow hM.le, ← Real.rpow_neg hM.le,
        neg_neg]
    rwa [div_div_cancel₀ two_ne_zero, hM2] at h
  have hc : ENNReal.ofReal (1 - α) * (2 * ENNReal.ofReal c) =
      ENNReal.ofReal (2 * d * unitBallVolume d * M ^ (α * p) / (p * α)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hα1'.le]
    congr 1
    simp only [c]
    field_simp
  rw [fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp0,
    fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp0]
  calc _ ≤ ENNReal.ofReal (1 - α) * (2 ^ (p - 1) * (gagliardoIntegral α p (V ∩ W) g +
        2 * ENNReal.ofReal c * ∫⁻ x in V ∩ W, ‖g x‖ₑ ^ p)) := by
        gcongr
        exact (gagliardoIntegral_mul_cutoff_le hV hW hp hg hη0 hη1 hηL hηV).trans (by gcongr)
    _ = 2 ^ (p - 1) * (ENNReal.ofReal (1 - α) * gagliardoIntegral α p (V ∩ W) g +
        ENNReal.ofReal (1 - α) * (2 * ENNReal.ofReal c) * ∫⁻ x in V ∩ W, ‖g x‖ₑ ^ p) := by ring
    _ = _ := by rw [hc]

/-! ## A Lipschitz partition of unity on the chart cover -/

/-- The ramp `min(1, max((b − t)/(b − a), 0))`: `1` for `t ≤ a`, `0` for `t ≥ b`. -/
def rampCutoff (a b t : ℝ) : ℝ := min 1 (max ((b - t) / (b - a)) 0)

theorem rampCutoff_nonneg (a b t : ℝ) : 0 ≤ rampCutoff a b t :=
  le_min zero_le_one (le_max_right _ _)

theorem rampCutoff_le_one (a b t : ℝ) : rampCutoff a b t ≤ 1 := min_le_left _ _

theorem rampCutoff_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rampCutoff a b t = 1 :=
  min_eq_left (le_max_of_le_left ((one_le_div (by linarith)).2 (by linarith)))

theorem rampCutoff_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rampCutoff a b t = 0 := by
  rw [rampCutoff, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

theorem abs_rampCutoff_sub_le {a b : ℝ} (hab : a < b) (t t' : ℝ) :
    |rampCutoff a b t - rampCutoff a b t'| ≤ |t - t'| / (b - a) := by
  have hb : 0 < b - a := by linarith
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
    ((abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)))
  · rw [sub_self, abs_zero]; exact div_nonneg (abs_nonneg _) hb.le
  · rw [← sub_div, abs_div, abs_of_pos hb, show b - t - (b - t') = t' - t by ring, abs_sub_comm]

/-- `|∏ f − ∏ g| ≤ ∑ |f − g|` for factors in `[−1, 1]`. -/
theorem abs_prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hP : |∏ i ∈ s, g i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hg i
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i| := by ring_nf
      _ ≤ 1 * ∑ i ∈ s, |f i - g i| + |f a - g a| * 1 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul (hf a) ih (abs_nonneg _) zero_le_one
          · exact mul_le_mul_of_nonneg_left hP (abs_nonneg _)
      _ = _ := by ring

/-- The partition `η_k = ψ_k ∏_{l < k} (1 − ψ_l)`. -/
def ladderPartition {n : ℕ} (ψ : Fin n → Vec d → ℝ) (k : Fin n) (x : Vec d) : ℝ :=
  ψ k x * ∏ l ∈ Finset.univ.filter (· < k), (1 - ψ l x)

theorem ladderPartition_props {n : ℕ} {ψ : Fin n → Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ k x, 0 ≤ ψ k x) (h1 : ∀ k x, ψ k x ≤ 1)
    (hL : ∀ k x y, |ψ k x - ψ k y| ≤ M * euclideanNorm (x - y)) :
    (∀ k x, 0 ≤ ladderPartition ψ k x) ∧ (∀ k x, ladderPartition ψ k x ≤ ψ k x) ∧
      (∀ k x y, |ladderPartition ψ k x - ladderPartition ψ k y| ≤
        (n * M) * euclideanNorm (x - y)) ∧
      ∀ x, (∃ k, ψ k x = 1) → ∑ k, ladderPartition ψ k x = 1 := by
  have hq0 : ∀ l x, 0 ≤ 1 - ψ l x := fun l x => by linarith [h1 l x]
  have hq1 : ∀ l x, |1 - ψ l x| ≤ 1 := fun l x =>
    abs_le.2 ⟨by linarith [h1 l x], by linarith [h0 l x]⟩
  have hP0 : ∀ k x, 0 ≤ ∏ l ∈ Finset.univ.filter (· < k), (1 - ψ l x) := fun k x =>
    Finset.prod_nonneg fun l _ => hq0 l x
  have hP1 : ∀ k x, ∏ l ∈ Finset.univ.filter (· < k), (1 - ψ l x) ≤ 1 := fun k x =>
    Finset.prod_le_one₀ (fun l _ => hq0 l x) fun l _ => by linarith [h0 l x]
  refine ⟨fun k x => mul_nonneg (h0 k x) (hP0 k x),
    fun k x => mul_le_of_le_one_right (h0 k x) (hP1 k x), fun k x y => ?_, fun x ⟨k, hk⟩ => ?_⟩
  · unfold ladderPartition
    set S := Finset.univ.filter (· < k)
    have hc : (1 + S.card : ℝ) ≤ n := by
      have h := Finset.card_le_univ (insert k S)
      rw [Finset.card_insert_of_notMem (by simp [S]), Fintype.card_fin] at h
      exact_mod_cast (by omega : 1 + S.card ≤ n)
    have hd := abs_prod_sub_prod_le_sum S (hq1 · x) (hq1 · y)
    have hs : ∑ l ∈ S, |1 - ψ l x - (1 - ψ l y)| ≤ S.card * (M * euclideanNorm (x - y)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun l _ => by
        rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hL l x y
    have hy1 : |ψ k y| ≤ 1 := abs_le.2 ⟨by linarith [h0 k y], h1 k y⟩
    have hx1 : |∏ l ∈ S, (1 - ψ l x)| ≤ 1 := by rw [abs_of_nonneg (hP0 k x)]; exact hP1 k x
    calc _ = |(ψ k x - ψ k y) * ∏ l ∈ S, (1 - ψ l x) +
          ψ k y * (∏ l ∈ S, (1 - ψ l x) - ∏ l ∈ S, (1 - ψ l y))| := by congr 1; ring
      _ ≤ M * euclideanNorm (x - y) * 1 + 1 * (S.card * (M * euclideanNorm (x - y))) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul (hL k x y) hx1 (abs_nonneg _)
              (mul_nonneg hM (zero_le_euclideanNorm _))
          · exact mul_le_mul hy1 (hd.trans hs) (abs_nonneg _) zero_le_one
      _ = (1 + S.card) * (M * euclideanNorm (x - y)) := by ring
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg hM (zero_le_euclideanNorm _))
  · have h := Finset.prod_one_sub_ordered Finset.univ (ψ · x)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; ring)] at h
    unfold ladderPartition
    linarith

/-- A point of `Uᶜ` nearest to `x ∈ U` lies on `∂U`. -/
theorem mem_frontier_of_infDist_compl_eq {U : Set (Vec d)} (hU : IsOpen U) {x z : Vec d}
    (hx : x ∈ U) (hz : z ∈ Uᶜ) (hxz : Metric.infDist x Uᶜ = dist x z) : z ∈ frontier U := by
  rw [hU.frontier_eq]
  refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, hz⟩
  have hδ : 0 < dist x z := dist_pos.2 fun h => hz (h ▸ hx)
  set t := min (1 / 2) (ε / (2 * dist x z))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb : dist x (z + t • (x - z)) = (1 - t) * dist x z := by
    rw [dist_eq_norm, dist_eq_norm, show x - (z + t • (x - z)) = (1 - t) • (x - z) by
      rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith)]
  refine ⟨z + t • (x - z), ?_, ?_⟩
  · by_contra hn
    have := Metric.infDist_le_dist_of_mem (x := x) (show z + t • (x - z) ∈ Uᶜ from hn)
    rw [hxz, hb] at this
    nlinarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm]
    calc t * dist x z ≤ ε / (2 * dist x z) * dist x z :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
      _ < ε := by rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _ hδ.ne']
                  linarith

/-- **Chart partition of unity**: the charts of `exists_coneChartData` with `η_0` (interior,
zero off `U`) and `η_{j+1}` (zero off `B_{ρ_j/2}(x_j)`), `0 ≤ η ≤ 1`, one Lipschitz constant
for the Euclidean norm, and `∑ η = 1` on `U`. Balls are those of the sup norm. -/
theorem exists_chartPartition_of_isLipschitzDomain (hd : 1 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (L : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ)
      (η : Fin (J + 1) → Vec d → ℝ) (M : ℝ),
      (∀ j, 0 < ρ j) ∧ (∀ j, Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
      (∀ j, LipschitzWith L (γ j)) ∧
      (∀ j, U ∩ Metric.ball (x j) (ρ j) =
        {y ∈ Metric.ball (x j) (ρ j) | γ j (coordsExcept (i j) (Q j *ᵥ y)) < (Q j *ᵥ y) (i j)}) ∧
      0 ≤ M ∧ (∀ k y, 0 ≤ η k y) ∧ (∀ k y, η k y ≤ 1) ∧
      (∀ k y y', |η k y - η k y'| ≤ M * euclideanNorm (y - y')) ∧
      (∀ y ∉ U, η 0 y = 0) ∧ (∀ j y, y ∉ Metric.ball (x j) (ρ j / 2) → η j.succ y = 0) ∧
      ∀ y ∈ U, ∑ k, η k y = 1 := by
  obtain ⟨J, L, x, ρ, Q, i, γ, r₀, hρ, hQ, hγ, hch, hr₀, -, hcov⟩ := exists_coneChartData hU hUb
  have hUo : IsOpen U := hU.1
  have hne : (Uᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hUb)
  set ψ : Fin (J + 1) → Vec d → ℝ := Fin.cons
    (fun y => rampCutoff (-(2 * r₀)) (-r₀) (-Metric.infDist y Uᶜ))
    (fun j y => rampCutoff (ρ j / 4) (ρ j / 2) (dist y (x j))) with hψ
  set M₀ : ℝ := 1 / r₀ + ∑ j, 4 / ρ j
  have hM₀ : 0 ≤ M₀ := add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (by
    have := hρ j; positivity))
  have key : ∀ (a b : ℝ) (f : Vec d → ℝ), a < b → 1 / (b - a) ≤ M₀ →
      (∀ y y', |f y - f y'| ≤ dist y y') → ∀ y y',
        |rampCutoff a b (f y) - rampCutoff a b (f y')| ≤ M₀ * euclideanNorm (y - y') := by
    intro a b f hab hM hf y y'
    have hba : 0 < b - a := by linarith
    calc _ ≤ |f y - f y'| / (b - a) := abs_rampCutoff_sub_le hab _ _
      _ ≤ euclideanNorm (y - y') / (b - a) := by
          gcongr
          exact (hf y y').trans (by rw [dist_eq_norm]; exact mollifier_norm_le_euclideanNorm _)
      _ = 1 / (b - a) * euclideanNorm (y - y') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (zero_le_euclideanNorm _)
  have hL : ∀ k y y', |ψ k y - ψ k y'| ≤ M₀ * euclideanNorm (y - y') := by
    refine Fin.cases ?_ (fun j => ?_)
    · refine key _ _ (fun y => -Metric.infDist y Uᶜ) (by linarith) ?_ fun y y' => ?_
      · rw [show -r₀ - -(2 * r₀) = r₀ by ring]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (by
          have := hρ j; positivity))
      · rw [neg_sub_neg, abs_sub_le_iff]
        constructor
        · linarith [Metric.infDist_le_infDist_add_dist (x := y') (y := y) (s := Uᶜ),
            dist_comm y y']
        · linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := y') (s := Uᶜ)]
    · refine key _ _ (fun y => dist y (x j)) (by linarith [hρ j]) ?_
        fun y y' => abs_dist_sub_le y y' (x j)
      rw [show ρ j / 2 - ρ j / 4 = ρ j / 4 by ring, one_div_div]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact Finset.single_le_sum (f := fun j => 4 / ρ j)
        (fun k _ => by have := hρ k; positivity) (Finset.mem_univ j)
  have h0 : ∀ k y, 0 ≤ ψ k y := Fin.cases (fun y => rampCutoff_nonneg _ _ _)
    fun j y => rampCutoff_nonneg _ _ _
  have h1 : ∀ k y, ψ k y ≤ 1 := Fin.cases (fun y => rampCutoff_le_one _ _ _)
    fun j y => rampCutoff_le_one _ _ _
  obtain ⟨hη0, hηψ, hηL, hη1⟩ := ladderPartition_props hM₀ h0 h1 hL
  have hz : ∀ k y, ψ k y = 0 → ladderPartition ψ k y = 0 := fun k y h =>
    le_antisymm (h ▸ hηψ k y) (hη0 k y)
  refine ⟨J, L, x, ρ, Q, i, γ, ladderPartition ψ, (J + 1 : ℕ) * M₀, hρ, hQ, hγ, hch,
    by positivity, hη0, fun k y => (hηψ k y).trans (h1 k y), hηL, fun y hy => hz 0 y ?_,
    fun j y hy => hz j.succ y ?_, fun y hy => hη1 y ?_⟩
  · simp only [hψ, Fin.cons_zero, Metric.infDist_zero_of_mem (show y ∈ Uᶜ from hy), neg_zero]
    exact rampCutoff_eq_zero (by linarith) (by linarith)
  · simp only [hψ, Fin.cons_succ]
    exact rampCutoff_eq_zero (by linarith [hρ j]) (not_lt.1 hy)
  · by_cases h2 : 2 * r₀ ≤ Metric.infDist y Uᶜ
    · exact ⟨0, rampCutoff_eq_one (by linarith) (by linarith)⟩
    obtain ⟨z, hzU, hzd⟩ := hUo.isClosed_compl.exists_infDist_eq_dist hne y
    obtain ⟨j, hj⟩ := hcov z (mem_frontier_of_infDist_compl_eq hUo hy hzU hzd)
    have hyj : y ∈ Metric.ball (x j) (ρ j / 4) :=
      hj (Metric.mem_ball.2 (by rw [← hzd]; linarith))
    exact ⟨j.succ, rampCutoff_eq_one (by linarith [hρ j]) (Metric.mem_ball.1 hyj).le⟩

/-! ## One chart, reflected across the graph and cut off -/

/-- The even reflection across the graph of a chart: `(g ∘ Ψ ∘ absCoord i ∘ Φ)(x)`, with
`Φ = chartFlatten Q i γ` and `Ψ = chartUnflatten Q i γ`. -/
def chartReflect (Q : Mat d) (i : Fin d) (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (g : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  g (chartUnflatten Q i γ (absCoord i (chartFlatten Q i γ x)))

section Chart

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
  {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
include hQ

theorem chartReflect_of_pos (g : Vec d → ℝ) {x : Vec d} (hx : 0 < chartFlatten Q i γ x i) :
    chartReflect Q i γ g x = g x := by
  rw [chartReflect, absCoord_of_pos hx, chartUnflatten_chartFlatten hQ]

theorem preimage_chartUnflatten_preimage_chartFlatten (S : Set (Vec d)) :
    chartUnflatten Q i γ ⁻¹' (chartFlatten Q i γ ⁻¹' S) = S := by
  ext y; simp [chartFlatten_chartUnflatten hQ]

/-- `∫ |R g|^p = 2 ∫_{Φ⁻¹{y_i > 0}} |g|^p`. -/
theorem lintegral_chartReflect (hγ : Measurable γ) (φ : ℝ → ℝ≥0∞) (g : Vec d → ℝ) :
    ∫⁻ x, φ (chartReflect Q i γ g x) =
      2 * ∫⁻ x in chartFlatten Q i γ ⁻¹' {y | 0 < y i}, φ (g x) := by
  show ∫⁻ x, φ (g (chartUnflatten Q i γ (absCoord i (chartFlatten Q i γ x)))) = _
  rw [(measurePreserving_chartFlatten hQ hγ).lintegral_comp_emb
      (measurableEmbedding_chartFlatten hQ hγ)
      (fun y => φ (g (chartUnflatten Q i γ (absCoord i y)))),
    lintegral_comp_absCoord i (fun y => φ (g (chartUnflatten Q i γ y)))]
  congr 1
  conv_lhs =>
    rw [← preimage_chartUnflatten_preimage_chartFlatten hQ (γ := γ) {y : Vec d | 0 < y i}]
  exact (measurePreserving_chartUnflatten hQ hγ).setLIntegral_comp_preimage_emb
    (measurableEmbedding_chartUnflatten hQ hγ) (fun x => φ (g x)) _

/-- `[R g]_{W^{α,p}(ℝ^d)} ≤ K^{e} 4^{1/p} K^{e} [g]_{W^{α,p}(Φ⁻¹{y_i > 0})}`, `K = 1 + L`,
`e = (d + αp)/p` (change of variables twice and the even reflection). -/
theorem fractionalSeminormOn_chartReflect_le {L : ℝ≥0} (hγ : LipschitzWith L γ) {α p : ℝ}
    (hα : 0 ≤ α) (hp : 0 < p) (g : Vec d → ℝ) :
    fractionalSeminormOn α (ENNReal.ofReal p) univ (chartReflect Q i γ g) ≤
      ENNReal.ofReal ((1 + L) ^ (((d : ℝ) + α * p) / p)) * (4 ^ (1 / p) *
        (ENNReal.ofReal ((1 + L) ^ (((d : ℝ) + α * p) / p)) *
          fractionalSeminormOn α (ENNReal.ofReal p) (chartFlatten Q i γ ⁻¹' {y | 0 < y i}) g)) :=
    by
  have hγm := hγ.continuous.measurable
  have hK : (0 : ℝ) < 1 + L := by positivity
  have h1 := fractionalSeminormOn_comp_le (measurePreserving_chartFlatten hQ hγm)
    (measurableEmbedding_chartFlatten hQ hγm) hK (euclideanNorm_chartFlatten_sub_le hQ hγ) hα hp
    univ ((g ∘ chartUnflatten Q i γ) ∘ absCoord i)
  have h3 := fractionalSeminormOn_comp_le (measurePreserving_chartUnflatten hQ hγm)
    (measurableEmbedding_chartUnflatten hQ hγm) hK (euclideanNorm_chartUnflatten_sub_le hQ hγ)
    hα hp (chartFlatten Q i γ ⁻¹' {y | 0 < y i}) g
  rw [preimage_univ] at h1
  rw [preimage_chartUnflatten_preimage_chartFlatten hQ] at h3
  refine h1.trans ?_
  gcongr
  refine (fractionalSeminormOn_comp_absCoord_le i hα hp _).trans ?_
  gcongr

end Chart

/-- **One chart**: for a chart `(Q, i, γ)` of `U` on `B` (`U ∩ B` = above the graph), a
cutoff `η` vanishing off `B` and an outer cutoff `χ` (`χ = 1` where `η ≠ 0`, `χ = 0` off `B`),
the piece `χ · R(η u)` equals `η u` on `U`, and its `L^p` norm and seminorm (`p`-th powers) are
at most `A ([u]^p_{W^{α,p}(U)} + ‖u‖^p_{L^p(U)})`, `A` independent of `u`. -/
theorem exists_chartPiece_bound (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 ≤ p)
    {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {L : ℝ≥0} (hγ : LipschitzWith L γ)
    {U B : Set (Vec d)} (hU : MeasurableSet U) (hB : MeasurableSet B)
    (hch : U ∩ B = {y ∈ B | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) {M : ℝ} (hM : 0 < M)
    {η χ : Vec d → ℝ} (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηL : ∀ x y, |η x - η y| ≤ min 1 (M * euclideanNorm (x - y))) (hηB : ∀ x ∉ B, η x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχL : ∀ x y, |χ x - χ y| ≤ min 1 (M * euclideanNorm (x - y)))
    (hχη : ∀ x, η x ≠ 0 → χ x = 1) (hχB : ∀ x ∉ B, χ x = 0) (hηm : Measurable η) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u : Vec d → ℝ, Measurable u →
      (∀ x ∈ U, χ x * chartReflect Q i γ (fun y => η y * u y) x = η x * u x) ∧
      ∫⁻ x, ‖χ x * chartReflect Q i γ (fun y => η y * u y) x‖ₑ ^ p ≤
        A * (fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p + ∫⁻ x in U, ‖u x‖ₑ ^ p) ∧
      fractionalSeminormOn α (ENNReal.ofReal p) univ
          (fun x => χ x * chartReflect Q i γ (fun y => η y * u y) x) ^ p ≤
        A * (fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p + ∫⁻ x in U, ‖u x‖ₑ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hγm := hγ.continuous.measurable
  set H := chartFlatten Q i γ ⁻¹' {y : Vec d | 0 < y i}
  have hH : MeasurableSet H := (measurePreserving_chartFlatten hQ hγm).measurable
    (measurableSet_lt measurable_const (measurable_pi_apply i))
  have hUB : ∀ x ∈ B, x ∈ U ↔ 0 < chartFlatten Q i γ x i := fun x hx => by
    have h := Set.ext_iff.1 hch x
    simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true, true_and] at h
    rw [h, chartFlatten_apply_self, sub_pos]
  set c := ENNReal.ofReal (2 * d * unitBallVolume d * M ^ (α * p) / (p * α))
  set a := ENNReal.ofReal ((1 + L) ^ (((d : ℝ) + α * p) / p))
  set k := a * ((4 : ℝ≥0∞) ^ (1 / p) * a)
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hkp : k ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (by simp)) ENNReal.ofReal_ne_top))
  refine ⟨2 ^ (p - 1) * (k ^ p * 2 ^ (p - 1) * (1 + c) + c * 2) + 2, ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top hkp h2)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top⟩), ENNReal.ofNat_ne_top⟩,
    fun u hu => ?_⟩
  set g : Vec d → ℝ := fun y => η y * u y
  have hg : Measurable g := hηm.mul hu
  set R := chartReflect Q i γ g
  have hR : Measurable R := hg.comp ((measurePreserving_chartUnflatten hQ hγm).measurable.comp
    ((continuous_absCoord i).measurable.comp (measurePreserving_chartFlatten hQ hγm).measurable))
  have hn1 : ∀ {f : Vec d → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → ∀ x, ‖f x‖ₑ ≤ 1 :=
    fun h0 h1 x => by rw [Real.enorm_eq_ofReal (h0 x)]; exact ENNReal.ofReal_le_one.2 (h1 x)
  set s1 := fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p
  set s2 := ∫⁻ x in U, ‖u x‖ₑ ^ p
  have hpt : ∀ x ∈ H, ‖g x‖ₑ ^ p ≤ U.indicator (fun x => ‖u x‖ₑ ^ p) x := fun x hx => by
    by_cases hη : η x = 0
    · simp [g, hη, ENNReal.zero_rpow_of_pos hp0]
    have hxB : x ∈ B := by by_contra h; exact hη (hηB x h)
    rw [indicator_of_mem ((hUB x hxB).2 hx)]
    exact ENNReal.rpow_le_rpow (by rw [enorm_mul]; exact mul_le_of_le_one_left' (hn1 hη0 hη1 x))
      hp0.le
  have hIR : ∫⁻ x, ‖R x‖ₑ ^ p ≤ 2 * s2 := by
    rw [lintegral_chartReflect hQ hγm (fun t => ‖t‖ₑ ^ p) g]
    gcongr
    exact ((setLIntegral_mono' hH hpt).trans (setLIntegral_le_lintegral _ _)).trans_eq
      (lintegral_indicator hU _)
  have hJg : fractionalSeminormOn α (ENNReal.ofReal p) H g ^ p ≤
      2 ^ (p - 1) * (s1 + c * s2) := by
    refine (fractionalSeminormOn_mul_cutoff_le hd hα hα1 hp hM hB hH hu hη0 hη1 hηL
      fun x _ h => hηB x h).trans ?_
    have hBH : B ∩ H ⊆ U := fun x hx => (hUB x hx.1).2 hx.2
    gcongr
    · exact ENNReal.rpow_le_rpow (fractionalSeminormOn_mono hBH u) hp0.le
    · exact lintegral_mono_set hBH
  have hJR : fractionalSeminormOn α (ENNReal.ofReal p) univ R ^ p ≤
      k ^ p * fractionalSeminormOn α (ENNReal.ofReal p) H g ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow ((fractionalSeminormOn_chartReflect_le hQ hγ hα.le hp0 g).trans_eq
      (by simp only [k]; ring)) hp0.le
  have h12 : s1 + c * s2 ≤ (1 + c) * (s1 + s2) := by
    calc s1 + c * s2 ≤ (s1 + s2) + c * (s1 + s2) :=
          add_le_add le_self_add (by gcongr; exact le_add_self)
      _ = (1 + c) * (s1 + s2) := by ring
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hxB : x ∈ B
    · simp only [R, chartReflect_of_pos hQ _ ((hUB x hxB).1 hx), g]
      by_cases hη : η x = 0
      · simp [hη]
      · rw [hχη x hη, one_mul]
    · rw [hχB x hxB, hηB x hxB, zero_mul, zero_mul]
  · calc ∫⁻ x, ‖χ x * R x‖ₑ ^ p ≤ ∫⁻ x, ‖R x‖ₑ ^ p := lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (by rw [enorm_mul]; exact mul_le_of_le_one_left' (hn1 hχ0 hχ1 x))
            hp0.le
      _ ≤ 2 * (s1 + s2) := hIR.trans (by gcongr; exact le_add_self)
      _ ≤ _ := by gcongr; exact le_add_self
  · have h5 := fractionalSeminormOn_mul_cutoff_le hd hα hα1 hp hM MeasurableSet.univ
      MeasurableSet.univ hR hχ0 hχ1 hχL fun x _ h => absurd (mem_univ x) h
    rw [inter_self, Measure.restrict_univ] at h5
    calc _ ≤ 2 ^ (p - 1) * (k ^ p * (2 ^ (p - 1) * (s1 + c * s2)) + c * (2 * s2)) :=
          h5.trans (by gcongr; exact hJR.trans (by gcongr))
      _ ≤ 2 ^ (p - 1) * (k ^ p * (2 ^ (p - 1) * ((1 + c) * (s1 + s2))) +
            c * (2 * (s1 + s2))) := by
          gcongr; exact le_add_self
      _ = 2 ^ (p - 1) * (k ^ p * 2 ^ (p - 1) * (1 + c) + c * 2) * (s1 + s2) := by ring
      _ ≤ _ := by gcongr; exact le_self_add

/-! ## Assembly -/

/-- `X ≤ A^{1/p} (N + S)` from `X^p ≤ A (S^p + N^p)`, `p ≥ 1`. -/
theorem le_rpow_inv_mul_add_of_rpow_le {p : ℝ} (hp : 1 ≤ p) {X N S A : ℝ≥0∞}
    (h : X ^ p ≤ A * (S ^ p + N ^ p)) : X ≤ A ^ (1 / p) * (N + S) := by
  have hp0 : 0 < p := by linarith
  have hr : ∀ Y : ℝ≥0∞, (Y ^ p) ^ (1 / p) = Y := fun Y => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  calc X = (X ^ p) ^ (1 / p) := (hr X).symm
    _ ≤ A ^ (1 / p) * (S ^ p + N ^ p) ^ (1 / p) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; gcongr
    _ ≤ A ^ (1 / p) * (N + S) := by
        gcongr
        refine (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ?_).trans_eq ?_
        · rw [div_le_one hp0]; exact hp
        · rw [hr, hr, add_comm]

theorem eLpNorm_ofReal_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) {f : Vec d → ℝ}
    {μ : Measure (Vec d)} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem continuous_of_abs_sub_le_mul_euclideanNorm {f : Vec d → ℝ} {M : ℝ}
    (h : ∀ x y, |f x - f y| ≤ M * euclideanNorm (x - y)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  have hc : Continuous fun y : Vec d => M * euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot; fun_prop
  have h0 : M * euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have ht := hc.tendsto x
  rw [h0] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => (Real.dist_eq _ _).trans_le (h y x)) ht

/-- **Triangle inequality** for `[·]_{W^{α,p}(W)}`, `p ≥ 1`: `[∑_k f_k] ≤ ∑_k [f_k]` (Minkowski
in `L^p(W × W)` for the quotient `(w x − w y)/|x − y|^{(d+αp)/p}`, linear in `w`). -/
theorem fractionalSeminormOn_sum_le {α p : ℝ} (hp : 1 ≤ p) (W : Set (Vec d)) {ι : Type*}
    (s : Finset ι) (f : ι → Vec d → ℝ) (hf : ∀ k, Measurable (f k)) :
    fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => ∑ k ∈ s, f k x) ≤
      ∑ k ∈ s, fractionalSeminormOn α (ENNReal.ofReal p) W (f k) := by
  have hp0 : 0 < p := by linarith
  set e := ((d : ℝ) + α * p) / p with he
  set G : (Vec d → ℝ) → Vec d × Vec d → ℝ :=
    fun w z => (w z.1 - w z.2) / euclideanNorm (z.1 - z.2) ^ e with hG
  have hGm : ∀ w, Measurable w → Measurable (G w) := fun w hw => by
    rw [hG]; unfold euclideanNorm euclideanSq dot; fun_prop
  have key : ∀ w, Measurable w → fractionalSeminormOn α (ENNReal.ofReal p) W w =
      ENNReal.ofReal (1 - α) ^ (1 / p) *
        eLpNorm (G w) (ENNReal.ofReal p) ((volume.restrict W).prod (volume.restrict W)) := by
    intro w hw
    have hpt : ∀ x y, ENNReal.ofReal (|w x - w y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) +
        α * p)) = ‖G w (x, y)‖ₑ ^ p := fun x y => by
      have hr := zero_le_euclideanNorm (x - y)
      rw [hG, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        abs_div, abs_of_nonneg (Real.rpow_nonneg hr _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, he,
        div_mul_cancel₀ _ hp0.ne']
    simp only [fractionalSeminormOn, ENNReal.ofReal_ne_top, ↓reduceIte]
    rw [ENNReal.toReal_ofReal hp0.le,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
        (hGm w hw).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,
      lintegral_prod _ ((hGm w hw).enorm.pow_const _).aemeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    simp_rw [hpt]
  rw [key _ (Finset.measurable_sum _ fun k _ => hf k),
    Finset.sum_congr rfl fun k _ => key _ (hf k), ← Finset.mul_sum]
  gcongr
  calc _ = eLpNorm (∑ k ∈ s, G (f k)) (ENNReal.ofReal p)
        ((volume.restrict W).prod (volume.restrict W)) := by
        congr 1; funext z
        simp only [hG, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
    _ ≤ _ := eLpNorm_sum_le (by rw [ENNReal.one_le_ofReal]; exact hp)

/-- **Extension from a bounded Lipschitz domain for `W^{α,p}`, `α ∈ (0, 1)`** (B.13 chart
step): an operator `E` with `E u = u` on `U` and
`‖E u‖_{L^p(ℝ^d)} + [E u]_{W^{α,p}(ℝ^d)} ≤ C (‖u‖_{L^p(U)} + [u]_{W^{α,p}(U)})`.

Filled gap (cited result): the print proves no extension theorem; B.13 cites [1, Theorem 7.58]
and Proposition B.14, and B.14 for `α ∈ (0, 1)` is cited from [47, Theorem 5.4]
(p. 469). Standard argument, reconstructed, not compared with [47]:
`E u = η_0 u + ∑_j χ_j · R_j(η_{j+1} u)` (chart partition of unity, even reflection across each
graph, outer cutoffs). The construction is linear on functions; the representative-level argument for
the `W^{α,p}` extension is separate. -/
theorem exists_fractionalLinearExtension_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 1 ≤ p) :
    ∃ (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) (C : ℝ), 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      Measurable (E u) ∧ (∀ x ∈ U, E u x = u x) ∧
      eLpNorm (E u) (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) (univ : Set (Vec d)) (E u) ≤
        ENNReal.ofReal C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict U) +
          fractionalSeminormOn α (ENNReal.ofReal p) U u) := by
  have hp0 : 0 < p := by linarith
  have hUm : MeasurableSet U := hU.1.measurableSet
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hUu : U = univ := eq_univ_of_forall fun x => by
      obtain ⟨y, hy⟩ := hU.2.1.nonempty
      rwa [Subsingleton.elim x y]
    refine ⟨LinearMap.id, 1, one_pos, fun u hu => ⟨hu, fun _ _ => rfl, ?_⟩⟩
    rw [hUu, Measure.restrict_univ, ENNReal.ofReal_one, one_mul, LinearMap.id_apply]
  obtain ⟨J, L, x, ρ, Q, i, γ, η, M, hρ, hQ, hγ, hch, hM, hη0, hη1, hηL, hηU, hηB, hη⟩ :=
    exists_chartPartition_of_isLipschitzDomain hd hU hUb
  set χ : Fin J → Vec d → ℝ := fun j y => rampCutoff (ρ j / 2) (3 * ρ j / 4) (dist y (x j))
  have hs : 0 ≤ ∑ j, 4 / ρ j := Finset.sum_nonneg fun j _ => by have := hρ j; positivity
  set M' := M + ∑ j, 4 / ρ j + 1 with hM'd
  have hM' : 0 < M' := by linarith
  have h4 : ∀ j, 4 / ρ j ≤ M' := fun j => by
    have : 4 / ρ j ≤ ∑ k, 4 / ρ k := Finset.single_le_sum (f := fun k => 4 / ρ k)
      (fun k _ => by have := hρ k; positivity) (Finset.mem_univ j)
    linarith
  have hmin : ∀ {f : Vec d → ℝ} {K : ℝ}, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) → K ≤ M' →
      (∀ y y', |f y - f y'| ≤ K * euclideanNorm (y - y')) →
      ∀ y y', |f y - f y'| ≤ min 1 (M' * euclideanNorm (y - y')) := fun h0 h1 hK hf y y' =>
    le_min (abs_sub_le_iff.2 ⟨by linarith [h1 y, h0 y'], by linarith [h1 y', h0 y]⟩)
      ((hf y y').trans (mul_le_mul_of_nonneg_right hK (zero_le_euclideanNorm _)))
  have hχL : ∀ j y y', |χ j y - χ j y'| ≤ 4 / ρ j * euclideanNorm (y - y') := fun j y y' => by
    have hj := hρ j
    calc _ ≤ |dist y (x j) - dist y' (x j)| / (3 * ρ j / 4 - ρ j / 2) :=
          abs_rampCutoff_sub_le (by linarith) _ _
      _ ≤ euclideanNorm (y - y') / (ρ j / 4) := by
          rw [show 3 * ρ j / 4 - ρ j / 2 = ρ j / 4 by ring]
          gcongr
          exact (abs_dist_sub_le y y' (x j)).trans
            (by rw [dist_eq_norm]; exact mollifier_norm_le_euclideanNorm _)
      _ = _ := by field_simp
  have hηm : ∀ k, Measurable (η k) := fun k =>
    (continuous_of_abs_sub_le_mul_euclideanNorm (hηL k)).measurable
  have hχm : ∀ j, Measurable (χ j) := fun j =>
    (continuous_of_abs_sub_le_mul_euclideanNorm (hχL j)).measurable
  have hn1 : ∀ k y, ‖η k y‖ₑ ≤ 1 := fun k y => by
    rw [Real.enorm_eq_ofReal (hη0 k y)]; exact ENNReal.ofReal_le_one.2 (hη1 k y)
  set c := ENNReal.ofReal (2 * d * unitBallVolume d * M' ^ (α * p) / (p * α))
  have h12 : ∀ s1 s2 : ℝ≥0∞, s1 + c * s2 ≤ (1 + c) * (s1 + s2) := fun s1 s2 => by
    calc s1 + c * s2 ≤ (s1 + s2) + c * (s1 + s2) :=
          add_le_add le_self_add (by gcongr; exact le_add_self)
      _ = (1 + c) * (s1 + s2) := by ring
  set F : Fin (J + 1) → (Vec d → ℝ) → Vec d → ℝ := Fin.cons (fun u y => η 0 y * u y)
    fun j u y => χ j y * chartReflect (Q j) (i j) (γ j) (fun z => η j.succ z * u z) y with hF
  have hpiece : ∀ k, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u : Vec d → ℝ, Measurable u →
      Measurable (F k u) ∧ (∀ y ∈ U, F k u y = η k y * u y) ∧
      ∫⁻ y, ‖F k u y‖ₑ ^ p ≤ A * (fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p +
        ∫⁻ y in U, ‖u y‖ₑ ^ p) ∧
      fractionalSeminormOn α (ENNReal.ofReal p) univ (F k u) ^ p ≤
        A * (fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p + ∫⁻ y in U, ‖u y‖ₑ ^ p) := by
    refine Fin.cases ?_ fun j => ?_
    · rw [hF, Fin.cons_zero]
      refine ⟨2 ^ (p - 1) * (1 + c) + 1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (ENNReal.add_ne_top.2
          ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩), ENNReal.one_ne_top⟩,
        fun u hu => ⟨(hηm 0).mul hu, fun _ _ => rfl, ?_, ?_⟩⟩
      · have hpt : ∀ y, ‖η 0 y * u y‖ₑ ^ p ≤ U.indicator (fun y => ‖u y‖ₑ ^ p) y := fun y => by
          by_cases hy : y ∈ U
          · rw [indicator_of_mem hy, enorm_mul]
            exact ENNReal.rpow_le_rpow (mul_le_of_le_one_left' (hn1 0 y)) hp0.le
          · simp [hηU y hy, ENNReal.zero_rpow_of_pos hp0, hy]
        calc _ ≤ ∫⁻ y in U, ‖u y‖ₑ ^ p :=
              (lintegral_mono hpt).trans_eq (lintegral_indicator hUm _)
          _ ≤ 1 * (fractionalSeminormOn α (ENNReal.ofReal p) U u ^ p +
              ∫⁻ y in U, ‖u y‖ₑ ^ p) := by rw [one_mul]; exact le_add_self
          _ ≤ _ := by gcongr; exact le_add_self
      · have h5 := fractionalSeminormOn_mul_cutoff_le hd hα hα1 hp hM' hUm MeasurableSet.univ hu
          (hη0 0) (hη1 0) (hmin (hη0 0) (hη1 0) (by linarith) (hηL 0)) fun y _ hy => hηU y hy
        rw [inter_univ] at h5
        refine h5.trans ((mul_le_mul' le_rfl (h12 _ _)).trans ?_)
        rw [← mul_assoc]; gcongr; exact le_self_add
    · have hγm := (hγ j).continuous.measurable
      obtain ⟨A, hA, hAu⟩ := exists_chartPiece_bound hd hα hα1 hp (hQ j) (hγ j) hUm
        Metric.isOpen_ball.measurableSet (hch j) hM' (hη0 j.succ) (hη1 j.succ)
        (hmin (hη0 _) (hη1 _) (by linarith) (hηL _))
        (fun y hy => hηB j y fun h => hy (Metric.ball_subset_ball (by linarith [hρ j]) h))
        (fun y => rampCutoff_nonneg _ _ _) (fun y => rampCutoff_le_one _ _ _)
        (hmin (fun y => rampCutoff_nonneg _ _ _) (fun y => rampCutoff_le_one _ _ _) (h4 j)
          (hχL j))
        (fun y hy => rampCutoff_eq_one (by linarith [hρ j])
          (Metric.mem_ball.1 (by_contra fun h => hy (hηB j y h))).le)
        (fun y hy => rampCutoff_eq_zero (by linarith [hρ j])
          (by linarith [hρ j, not_lt.1 (Metric.mem_ball.not.1 hy)])) (hηm _)
      refine ⟨A, hA, fun u hu => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hAu u hu
      simp only [hF, Fin.cons_succ]
      exact ⟨(hχm j).mul (((hηm _).mul hu).comp
        ((measurePreserving_chartUnflatten (hQ j) hγm).measurable.comp
          ((continuous_absCoord _).measurable.comp
            (measurePreserving_chartFlatten (hQ j) hγm).measurable))), h1, h2, h3⟩
  choose A hA hAF using hpiece
  have hfin : 2 * ∑ k, A k ^ (1 / p) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.sum_ne_top.2 fun k _ => ENNReal.rpow_ne_top_of_nonneg (by positivity) (hA k))
  let E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun u y => ∑ k, F k u y
      map_add' := fun u v => by
        funext y
        change (∑ k, F k (u + v) y) = (∑ k, F k u y) + ∑ k, F k v y
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [hF, Fin.cons_zero, Pi.add_apply, mul_add]
        · simp only [hF, Fin.cons_succ, chartReflect, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        funext y
        change (∑ k, F k (c • u) y) = c * ∑ k, F k u y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [hF, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [hF, Fin.cons_succ, chartReflect, Pi.smul_apply, smul_eq_mul]
          ring }
  refine ⟨E, (2 * ∑ k, A k ^ (1 / p)).toReal + 1, by positivity, fun u hu => ?_⟩
  change Measurable (fun y => ∑ k, F k u y) ∧
    (∀ y ∈ U, (∑ k, F k u y) = u y) ∧
    eLpNorm (fun y => ∑ k, F k u y) (ENNReal.ofReal p) volume +
        fractionalSeminormOn α (ENNReal.ofReal p) univ (fun y => ∑ k, F k u y) ≤
      ENNReal.ofReal ((2 * ∑ k, A k ^ (1 / p)).toReal + 1) *
        (eLpNorm u (ENNReal.ofReal p) (volume.restrict U) +
          fractionalSeminormOn α (ENNReal.ofReal p) U u)
  have hFm : ∀ k, Measurable (F k u) := fun k => (hAF k u hu).1
  refine ⟨Finset.measurable_sum _ fun k _ => hFm k, fun y hy => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun k _ => (hAF k u hu).2.1 y hy, ← Finset.sum_mul, hη y hy,
      one_mul]
  set N := eLpNorm u (ENNReal.ofReal p) (volume.restrict U)
  set S := fractionalSeminormOn α (ENNReal.ofReal p) U u
  have hN : ∫⁻ y in U, ‖u y‖ₑ ^ p = N ^ p :=
    (eLpNorm_ofReal_rpow_eq_lintegral hp0 hu.aestronglyMeasurable).symm
  have hX : ∀ k, eLpNorm (F k u) (ENNReal.ofReal p) volume ≤ A k ^ (1 / p) * (N + S) :=
    fun k => le_rpow_inv_mul_add_of_rpow_le hp (by
      rw [eLpNorm_ofReal_rpow_eq_lintegral hp0 (hFm k).aestronglyMeasurable, ← hN]
      exact (hAF k u hu).2.2.1)
  have hY : ∀ k, fractionalSeminormOn α (ENNReal.ofReal p) univ (F k u) ≤
      A k ^ (1 / p) * (N + S) := fun k =>
    le_rpow_inv_mul_add_of_rpow_le hp (by rw [← hN]; exact (hAF k u hu).2.2.2)
  calc eLpNorm (fun y => ∑ k, F k u y) (ENNReal.ofReal p) volume +
        fractionalSeminormOn α (ENNReal.ofReal p) univ (fun y => ∑ k, F k u y)
      ≤ ∑ k, eLpNorm (F k u) (ENNReal.ofReal p) volume +
          ∑ k, fractionalSeminormOn α (ENNReal.ofReal p) univ (F k u) := by
        refine add_le_add ?_ (fractionalSeminormOn_sum_le hp _ _ (fun k => F k u) hFm)
        rw [show (fun y => ∑ k, F k u y) = ∑ k, F k u from (Finset.sum_fn _ _).symm]
        exact eLpNorm_sum_le (by rw [ENNReal.one_le_ofReal]; exact hp)
    _ ≤ ∑ k, A k ^ (1 / p) * (N + S) + ∑ k, A k ^ (1 / p) * (N + S) :=
        add_le_add (Finset.sum_le_sum fun k _ => hX k) (Finset.sum_le_sum fun k _ => hY k)
    _ = (2 * ∑ k, A k ^ (1 / p)) * (N + S) := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := by
        gcongr
        exact (ENNReal.ofReal_toReal hfin).symm.le.trans
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- The fractional extension, with its linear structure forgotten, for Proposition B.13. -/
theorem exists_fractionalExtension_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 1 ≤ p) :
    ∃ (E : (Vec d → ℝ) → Vec d → ℝ) (C : ℝ), 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      Measurable (E u) ∧ (∀ x ∈ U, E u x = u x) ∧
      eLpNorm (E u) (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) (univ : Set (Vec d)) (E u) ≤
        ENNReal.ofReal C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict U) +
          fractionalSeminormOn α (ENNReal.ofReal p) U u) := by
  obtain ⟨E, C, hC, hE⟩ := exists_fractionalLinearExtension_of_isLipschitzDomain hU hUb hα hα1 hp
  exact ⟨E, C, hC, hE⟩

end QSH
