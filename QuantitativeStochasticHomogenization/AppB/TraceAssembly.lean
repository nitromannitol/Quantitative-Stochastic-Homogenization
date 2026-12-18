import QuantitativeStochasticHomogenization.Front.BallBasics
import QuantitativeStochasticHomogenization.AppB.TraceFarPairs
import QuantitativeStochasticHomogenization.AppB.PropositionB15Statement

/-!
# Proposition B.15 for `α ∈ (1/p, 1)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `exists_frontier_sup_le`: the sum over the charts of `exists_coneChartData` with `t₀ = r₀`
  (near pairs, `exists_lintegral_lintegral_near_chart_le`), the far pairs
  (`lintegral_lintegral_far_le`) and the `L^p(∂U)` part (`exists_lintegral_boundary_chart_le`),
  in the supremum distance;
* `proposition_B_15_of_lt_one`: `proposition_B_15_statement` for `α < 1`, after the conversion
  `|v| ≤ |v|_2 ≤ √d |v|` to the Euclidean kernels of `besovSeminorm` and `fractionalSeminormOn`;
* `proposition_B_15_rd_of_lt_one`: `proposition_B_15_rd_statement` for `α < 1`.

The common chart assembly also serves the first-order estimate.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Assemble chart estimates and the far-pair bound. The chart estimates may
use any common interior energy `Y`, which allows both fractional and integer
orders in the trace theorem. -/
theorem exists_frontier_sup_le_of_chartBounds {U : Set (Vec d)}
    (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {J : ℕ} (x : Fin J → Vec d) (ρ : Fin J → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcov : ∀ z ∈ frontier U, ∃ j, Metric.ball z (4 * r₀) ⊆ Metric.ball (x j) (ρ j / 4))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    {Data : Type*} (F : Data → Vec d → ℝ) {P : Data → Prop}
    (hP : ∀ u, P u → Continuous (F u)) (Y : Data → ℝ≥0∞)
    (K7 K3 : Fin J → ℝ≥0∞) (hK7 : ∀ j, K7 j ≠ ⊤) (hK3 : ∀ j, K3 j ≠ ⊤)
    (hK7f : ∀ j u, P u →
      ∫⁻ z in frontier U ∩ Metric.ball (x j) (ρ j / 4), ‖F u z‖ₑ ^ q ∂μH[(d : ℝ) - 1] ≤
        K7 j * ((∫⁻ z in U, ‖F u z‖ₑ ^ q) + Y u))
    (hK3f : ∀ j u, P u →
      ∫⁻ z in frontier U ∩ Metric.ball (x j) (ρ j / 4),
        ∫⁻ w in frontier U ∩ Metric.ball (x j) (ρ j / 4),
          {p : Vec d × Vec d | dist p.1 p.2 < r₀}.indicator
            (fun p => ‖F u p.1 - F u p.2‖ₑ ^ q *
              ENNReal.ofReal (dist p.1 p.2) ^ (-((d : ℝ) - 1 + β * q))) (z,w)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤ K3 j * Y u) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : Data, P u →
      ∫⁻ z in frontier U, ‖F u z‖ₑ ^ q ∂μH[(d : ℝ) - 1] +
        ∫⁻ z in frontier U, ∫⁻ w in frontier U, ‖F u z - F u w‖ₑ ^ q *
          ENNReal.ofReal (dist z w) ^ (-((d : ℝ) - 1 + β * q)) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ((∫⁻ z in U, ‖F u z‖ₑ ^ q) + Y u) := by
  set s := (d : ℝ) - 1 + β * q with hs
  have hq0 : 0 < q := by linarith
  have hs0 : 0 ≤ s := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                         nlinarith [mul_pos hβ hq0]
  set Γ : Fin J → Set (Vec d) := fun j => frontier U ∩ Metric.ball (x j) (ρ j / 4) with hΓ
  have hS : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hΓm : ∀ j, MeasurableSet (Γ j) := fun j =>
    hS.inter Metric.isOpen_ball.measurableSet
  have hΓS : ∀ j, Γ j ⊆ frontier U := fun j => inter_subset_left
  have hmem : ∀ z ∈ frontier U, ∃ j, z ∈ Γ j ∧ ∀ y, dist z y < r₀ → y ∈ Γ j ∨ y ∉ frontier U :=
    fun z hz => by
      obtain ⟨j, hj⟩ := hcov z hz
      refine ⟨j, ⟨hz, hj (Metric.mem_ball_self (by positivity))⟩, fun y hy => ?_⟩
      by_cases hyS : y ∈ frontier U
      · exact Or.inl ⟨hyS, hj (by rw [Metric.mem_ball, dist_comm]; linarith)⟩
      · exact Or.inr hyS
  have : IsFiniteMeasure ((μH[(d : ℝ) - 1] : Measure (Vec d)).restrict (frontier U)) :=
    isFiniteMeasure_restrict.2 hfin
  set W : ℝ≥0∞ := ENNReal.ofReal r₀ ^ (-s) * 2 ^ (q - 1) * 2 * μH[(d : ℝ) - 1] (frontier U)
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hr₀).ne' ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)) ENNReal.ofNat_ne_top) hfin
  refine ⟨(∑ j, K7 j) * (1 + W) + ∑ j, K3 j,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun j _ => hK7 j)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hWt⟩), ENNReal.sum_ne_top.2 fun j _ => hK3 j⟩,
    fun u hu => ?_⟩
  let f := F u
  have hf : Continuous f := hP u hu
  set I := ∫⁻ z in U, ‖f z‖ₑ ^ q
  set X := Y u
  set N := {p : Vec d × Vec d | dist p.1 p.2 < r₀} with hN
  have hNm : MeasurableSet N := (isOpen_lt continuous_dist continuous_const).measurableSet
  have hm : Measurable fun p : Vec d × Vec d =>
      ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s) :=
    (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm.pow_const q).mul
      ((ENNReal.measurable_ofReal.comp continuous_dist.measurable).pow_const _)
  -- the `L^p(∂U)` part
  have hA : ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] ≤ (∑ j, K7 j) * (I + X) := by
    calc _ ≤ ∑ j, ∫⁻ x in Γ j, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] :=
          setLIntegral_le_sum_of_cover _ hS hΓm hΓS (fun j => hf.measurable.enorm.pow_const q)
            fun z hz => let ⟨j, hj, _⟩ := hmem z hz; ⟨j, hj, le_rfl⟩
      _ ≤ ∑ j, K7 j * (I + X) := Finset.sum_le_sum fun j _ => hK7f j u hu
      _ = _ := (Finset.sum_mul _ _ _).symm
  -- near pairs, chart by chart
  have hnear : ∫⁻ x in frontier U, ∫⁻ y in frontier U, N.indicator (fun p =>
      ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)
        ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤ (∑ j, K3 j) * X := by
    refine (setLIntegral_le_sum_of_cover _ hS hΓm hΓS
      (G := fun j x => ∫⁻ y in Γ j, N.indicator
        (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)
        ∂μH[(d : ℝ) - 1]) (fun j => ?_) fun z hz => ?_).trans ?_
    · have : IsFiniteMeasure ((μH[(d : ℝ) - 1] : Measure (Vec d)).restrict (Γ j)) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hfin (measure_mono (hΓS j)))
      exact (hm.indicator hNm).lintegral_prod_right'
    · obtain ⟨j, hj, hy⟩ := hmem z hz
      refine ⟨j, hj, ?_⟩
      calc _ ≤ ∫⁻ y in frontier U, (Γ j).indicator (fun y => N.indicator (fun p =>
            ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (z, y)) y
              ∂μH[(d : ℝ) - 1] := by
            refine setLIntegral_mono' hS fun y hyS => ?_
            by_cases hzy : dist z y < r₀
            · rcases hy y hzy with h | h
              · rw [indicator_of_mem h]
              · exact absurd hyS h
            · rw [indicator_of_notMem (show (z, y) ∉ N from hzy)]
              exact bot_le
        _ = _ := by
            rw [lintegral_indicator (hΓm j), Measure.restrict_restrict (hΓm j),
              inter_eq_left.2 (hΓS j)]
    · calc _ ≤ ∑ j, K3 j * X := Finset.sum_le_sum fun j _ => hK3f j u hu
        _ = _ := (Finset.sum_mul _ _ _).symm
  have hfar := lintegral_lintegral_far_le (μH[(d : ℝ) - 1]) (S := frontier U)
    (r₀ := r₀) hs0 hq hf.measurable
  have hsplit : ∫⁻ x in frontier U, ∫⁻ y in frontier U, ‖f x - f y‖ₑ ^ q *
      ENNReal.ofReal (dist x y) ^ (-s) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] =
      ∫⁻ x in frontier U, ∫⁻ y in frontier U, N.indicator (fun p =>
        ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] +
      ∫⁻ x in frontier U, ∫⁻ y in frontier U, Nᶜ.indicator (fun p =>
        ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] := by
    rw [← lintegral_add_left (hm.indicator hNm).lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    have hmx : Measurable (fun y => N.indicator (fun p =>
        ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x,y)) :=
      (hm.indicator hNm).comp measurable_prodMk_left
    rw [← lintegral_add_left hmx]
    exact lintegral_congr fun y => (indicator_self_add_compl_apply N (fun p : Vec d × Vec d =>
      ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)).symm
  rw [hsplit]
  calc _ ≤ (∑ j, K7 j) * (I + X) + ((∑ j, K3 j) * X + W * ((∑ j, K7 j) * (I + X))) := by
        gcongr
        refine hfar.trans ?_
        rw [show ENNReal.ofReal r₀ ^ (-s) * 2 ^ (q - 1) * (2 * (μH[(d : ℝ) - 1] (frontier U) *
          ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1])) =
            W * ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] by
              dsimp only [W]
              ring]
        gcongr
    _ ≤ (∑ j, K7 j) * (I + X) + ((∑ j, K3 j) * (I + X) + W * ((∑ j, K7 j) * (I + X))) := by
        gcongr
        exact le_add_self
    _ = _ := by ring

/-- **The chart sum, supremum distance.** For a bounded Lipschitz domain, `d ≥ 1`, `q ≥ 1`,
`β > 0`: `∫_{∂U} |f|^q + ∫_{∂U} ∫_{∂U} |f(x) − f(y)|^q |x − y|^{-(d − 1 + βq)}
≤ K (∫_U |f|^q + ∫_U ∫_U |f(z) − f(w)|^q (c/|z − w|)^{d + 1 + βq})`, `K < ∞` independent of `f`. -/
theorem exists_frontier_sup_le {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, Continuous f →
      ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] +
        ∫⁻ x in frontier U, ∫⁻ y in frontier U, ‖f x - f y‖ₑ ^ q *
          ENNReal.ofReal (dist x y) ^ (-((d : ℝ) - 1 + β * q)) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ((∫⁻ z in U, ‖f z‖ₑ ^ q) + ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
          ENNReal.ofReal (c / dist z w) ^ ((d : ℝ) + 1 + β * q)) := by
  obtain ⟨J, L, x, ρ, Q, i, γ, r₀, -, hQ, hγ, hch, hr₀, h8, hcov⟩ := exists_coneChartData hU hUb
  obtain ⟨C, -, hC⟩ := exists_hausdorff_frontier_inter_cube_le hU hUb
  have hUo : IsOpen U := hU.1
  have hfin := (hausdorff_frontier_lt_top hU hUb).ne
  have hr4 : ∀ j, r₀ ≤ ρ j / 4 := fun j => by linarith [h8 j]
  choose K7 hK7 hK7f using fun j => exists_lintegral_boundary_chart_le hUo (hQ j) (hγ j) (hch j)
    hr₀ (hr4 j) hfin hC hd hq hβ
  choose K3 hK3 hK3f using fun j => exists_lintegral_lintegral_near_chart_le hUo (hQ j) (hγ j)
    (hch j) hr₀ (hr4 j) hfin hC hd hq hβ
  refine ⟨5 * r₀, by positivity, ?_⟩
  exact exists_frontier_sup_le_of_chartBounds hfin x ρ hr₀ hcov hd hq hβ id
    (fun f hf => hf) (fun f => ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
      ENNReal.ofReal (5 * r₀ / dist z w) ^ ((d : ℝ) + 1 + β * q))
    K7 K3 hK7 hK3 hK7f hK3f

private theorem norm_le_euclideanNorm_tr (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  simpa only [Real.norm_eq_abs, euclideanNorm] using abs_coord_le_euclideanNorm v i

private theorem euclideanNorm_le_sqrt_mul_norm_tr (v : Vec d) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  have hsq : euclideanSq v ≤ d * ‖v‖ ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun l _ => by
          have h := norm_le_pi_norm v l
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * ‖v‖ ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * ‖v‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)]

/-- The Besov kernel against the supremum distance: `|t|^q/|v|_2^s ≤ |t|^q |v|^{-s}`, `s > 0`. -/
theorem ofReal_div_euclideanNorm_rpow_le (t : ℝ) (v : Vec d) {q s : ℝ} (hq : 0 < q)
    (hs : 0 < s) :
    ENNReal.ofReal (|t| ^ q / euclideanNorm v ^ s) ≤ ‖t‖ₑ ^ q * ENNReal.ofReal ‖v‖ ^ (-s) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [h0, Real.zero_rpow hs.ne', div_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  calc ENNReal.ofReal (|t| ^ q / euclideanNorm v ^ s) ≤ ENNReal.ofReal (|t| ^ q / ‖v‖ ^ s) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow hv0.le (norm_le_euclideanNorm_tr v) hs.le))
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hv0.le hs.le, ENNReal.rpow_neg, div_eq_mul_inv,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) hq.le, Real.enorm_eq_ofReal_abs]

/-- The kernel on `U` against the Euclidean one:
`|t|^q (c/|v|)^r ≤ (c √d)^r |t|^q/|v|_2^r`, `r > 0`. -/
theorem enorm_rpow_mul_ofReal_div_norm_rpow_le (t : ℝ) (v : Vec d) {q r c : ℝ} (hq : 0 < q)
    (hr : 0 < r) (hc : 0 < c) :
    ‖t‖ₑ ^ q * ENNReal.ofReal (c / ‖v‖) ^ r ≤
      ENNReal.ofReal ((c * Real.sqrt d) ^ r) * ENNReal.ofReal (|t| ^ q / euclideanNorm v ^ r) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, div_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr, mul_zero]
    exact bot_le
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he0 : 0 < euclideanNorm v := hv0.trans_le (norm_le_euclideanNorm_tr v)
  have hle : c / ‖v‖ ≤ c * Real.sqrt d / euclideanNorm v := by
    rw [div_le_div_iff₀ hv0 he0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm_tr v) hc.le
  calc ‖t‖ₑ ^ q * ENNReal.ofReal (c / ‖v‖) ^ r ≤
        ‖t‖ₑ ^ q * ENNReal.ofReal (c * Real.sqrt d / euclideanNorm v) ^ r := by gcongr
    _ = _ := by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), Real.div_rpow (by positivity) he0.le]
        ring_nf

/-- **Proposition B.15 for `α ∈ (1/p, 1)`**: the fractional clause of
`proposition_B_15_statement`. The book cites the result without proof (p. 470).
The estimate follows from the chart bounds for near pairs and the far-pair estimate above. -/
theorem proposition_B_15_of_lt_one :
    ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
    ∀ (α : ℝ) (p : ℝ≥0∞), α < 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
      besovNorm (α - 1 / p.toReal) p (frontier U) f ≤
        ENNReal.ofReal C * (eLpNorm f p (volume.restrict U) + sobolevSeminorm α p U f Df) := by
  intro d U hU hUb α p hα1 hp1 hpt hαp
  have hq1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  set q := p.toReal with hqdef
  have hq0 : 0 < q := by linarith
  have hiq : 0 < 1 / q := one_div_pos.2 hq0
  have hα0 : 0 < α := hiq.trans hαp
  set β := α - 1 / q with hβdef
  have hβ : 0 < β := sub_pos.2 hαp
  have hβ1 : β < 1 := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfr : frontier U = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨z, hz.1⟩
      rw [Subsingleton.elim z y] at hz
      exact hz.2 (hU.1.interior_eq.symm ▸ hy)
    refine ⟨1, one_pos, fun f Df hf => ?_⟩
    rw [besovNorm, besovSeminorm, hfr]
    simp only [Measure.restrict_empty, eLpNorm_measure_zero, lintegral_zero_measure, mul_zero,
      zero_add, ← hqdef, ENNReal.zero_rpow_of_pos hiq]
    exact bot_le
  obtain ⟨c, hc, K, hK, hKf⟩ := exists_frontier_sup_le hU hUb hd hq1.le hβ
  set s := (d : ℝ) - 1 + β * q with hs
  set r := (d : ℝ) + 1 + β * q with hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by nlinarith [mul_pos hβ hq0]
  have hr0 : 0 < r := by nlinarith [mul_pos hβ hq0]
  have hrα : (d : ℝ) + α * q = r := by rw [hr, hβdef]; field_simp; ring
  set D : ℝ≥0∞ := ENNReal.ofReal ((c * Real.sqrt d) ^ r)
  set a : ℝ≥0∞ := ENNReal.ofReal (1 - α)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hα1)).ne'
  set M : ℝ≥0∞ := K * (1 + D * a⁻¹)
  have hMt : 2 * M ^ (1 / q) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hiq.le (ENNReal.mul_ne_top hK (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ha0)⟩)))
  refine ⟨(2 * M ^ (1 / q)).toReal + 1, by positivity, fun f Df hf => ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  simp only [besovNorm, besovSeminorm, sobolevSeminorm, hα0.ne', ite_false, hα1, ite_true,
    fractionalSeminormOn, hpt]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable, ← hqdef, hrα]
  set A := ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1]
  set I := ∫⁻ x in U, ‖f x‖ₑ ^ q
  set BE := ∫⁻ x in frontier U, ∫⁻ y in frontier U, ENNReal.ofReal (|f x - f y| ^ q /
    euclideanNorm (x - y) ^ s) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]
  set FE := ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (|f x - f y| ^ q / euclideanNorm (x - y) ^ r)
  have hmain : A + BE ≤ M * (I + a * FE) := by
    calc A + BE ≤ K * (I + D * FE) := by
          refine le_trans ?_ ((hKf f hf).trans ?_)
          · dsimp only [A, BE]
            gcongr with x y
            rw [dist_eq_norm]
            exact ofReal_div_euclideanNorm_rpow_le _ _ hq0 hs0
          · refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            apply lintegral_mono
            intro z
            change (∫⁻ w in U, ‖f z - f w‖ₑ ^ q * ENNReal.ofReal (c / dist z w) ^ r) ≤
              ENNReal.ofReal ((c * Real.sqrt d) ^ r) * (∫⁻ w in U,
                ENNReal.ofReal (|f z - f w| ^ q / euclideanNorm (z-w) ^ r))
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            apply lintegral_mono
            intro w
            dsimp only
            rw [dist_eq_norm]
            exact enorm_rpow_mul_ofReal_div_norm_rpow_le _ _ hq0 hr0 hc
      _ = K * (I + D * a⁻¹ * (a * FE)) := by
          rw [mul_assoc D, ← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ M * (I + a * FE) := by
          rw [mul_assoc K]
          gcongr
          calc I + D * a⁻¹ * (a * FE) ≤ (I + D * a⁻¹ * I) + (a * FE + D * a⁻¹ * (a * FE)) := by
                gcongr
                · exact le_self_add
                · exact le_add_self
            _ = _ := by ring
  have hBE : ENNReal.ofReal (1 - β) * BE ≤ A + BE :=
    (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))).trans le_add_self
  calc A ^ (1 / q) + (ENNReal.ofReal (1 - β) * BE) ^ (1 / q)
      ≤ (A + BE) ^ (1 / q) + (A + BE) ^ (1 / q) := by gcongr; exact le_self_add
    _ ≤ 2 * (M * (I + a * FE)) ^ (1 / q) := by rw [← two_mul]; gcongr
    _ = 2 * M ^ (1 / q) * (I + a * FE) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hiq.le, mul_assoc]
    _ ≤ 2 * M ^ (1 / q) * (I ^ (1 / q) + (a * FE) ^ (1 / q)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ hiq.le (by rw [div_le_one hq0]; linarith)
    _ ≤ _ := by
        gcongr
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_toReal hMt]
        exact le_self_add

/-- **Proposition B.15 with the norm on `ℝ^d`, for `α ∈ (1/p, 1)`**: `proposition_B_15_rd_statement`
for `α < 1`, from `proposition_B_15_of_lt_one`. -/
theorem proposition_B_15_rd_of_lt_one :
    ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
    ∀ (α : ℝ) (p : ℝ≥0∞), α < 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
      besovNorm (α - 1 / p.toReal) p (frontier U) f ≤
        ENNReal.ofReal C * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
  intro d U hU hUb α p hα1 hp1 hpt hαp
  obtain ⟨C, hC, h⟩ := proposition_B_15_of_lt_one d U hU hUb α p hα1 hp1 hpt hαp
  refine ⟨C, hC, fun f Df hf => (h f Df hf).trans ?_⟩
  have hα0 : α ≠ 0 := ((one_div_nonneg.2 ENNReal.toReal_nonneg).trans_lt hαp).ne'
  refine mul_le_mul' le_rfl (add_le_add (eLpNorm_mono_measure f Measure.restrict_le_self) ?_)
  simp only [sobolevSeminorm, hα0, ite_false, hα1, ite_true, fractionalSeminormOn, hpt,
    Measure.restrict_univ]
  apply ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by positivity)
  exact lintegral_mono' Measure.restrict_le_self fun x =>
    lintegral_mono' Measure.restrict_le_self le_rfl

end QSH
