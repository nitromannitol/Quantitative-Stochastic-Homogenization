import QuantitativeStochasticHomogenization.AppB.FracTwoSet

/-!
# Remark B.12, α-uniform `L^{p*}` part: slices and the isocapacitary inequality

No printed proof: p. 469 (Remark B.12) cites [96, Sect. 10.2.3]. The route is
reconstructed, not compared with [96], with Lemmas 4 and 5;
`J(w) = gagliardoIntegral α p univ w`, `θ = αp/d`.

* Lemma 4: for disjoint `(a_i, b_i]` and `ψ_i(t) = min((t − a_i)^+, b_i − a_i)`,
  `Σ_i J_U(ψ_i ∘ v) ≤ J_U(v)`, from `Σ c_i^p ≤ (Σ c_i)^p` in `ℝ≥0∞` and `tsum` under the integrals.
* Lemma 5: for `0 ≤ w ≤ 1`, `|{w = 1}|^{1−θ} ≤ C_cap α(1−α)(d − αp)^{−(p−1)} J(w)`: quantile levels
  of `μ(t) = |{w > t}|` at `M_i = m 2^{i−1}`, Lemma 3 on each slice, Hölder over `Finset.range N`.

Reading choices: `capacityConst d p = 2 C_W (1 + (p−1)/ln 2)^{p−1} d^{p−1}`.
Lemma 4 for any countable disjoint family and any `v` (the covering of `(0, T]` is not used).
`μ ≤ M_i` is written `2 μ ≤ m 2^i`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Definitions -/

/-- `C_cap = 2 C_W (1 + (p − 1)/ln 2)^{p−1} d^{p−1}` (Lemma 5). -/
def capacityConst (d : ℕ) (p : ℝ) : ℝ :=
  2 * twoSetConst d p * (1 + (p - 1) / Real.log 2) ^ (p - 1) * (d : ℝ) ^ (p - 1)

/-- The slice of `(a, b]`: `ψ(t) = min((t − a)^+, b − a)`. -/
def sliceFun (a b t : ℝ) : ℝ := min (max (t - a) 0) (b - a)

/-! ## Lemma 4 -/

/-- `Σ c_i^p ≤ (Σ c_i)^p` for `p ≥ 1`, in `ℝ≥0∞`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (c : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    ∑' i, c i ^ p ≤ (∑' i, c i) ^ p := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have hsplit : ∀ x : ℝ≥0∞, x ^ p = x * x ^ (p - 1) := fun x => by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1, ENNReal.rpow_one]
  calc ∑' i, c i ^ p = ∑' i, c i * c i ^ (p - 1) := by simp_rw [← hsplit]
    _ ≤ ∑' i, c i * (∑' j, c j) ^ (p - 1) := ENNReal.tsum_le_tsum fun i =>
        mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.le_tsum i) hp1) _
    _ = (∑' i, c i) ^ p := by rw [ENNReal.tsum_mul_right, ← hsplit]

/-- `Σ ∫ f_i ≤ ∫ Σ f_i` (no measurability needed). -/
private theorem tsum_lintegral_le_fcap {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ι → X → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  classical
  refine ENNReal.tsum_eq_iSup_sum.le.trans (iSup_le fun s => ?_)
  calc ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
    _ ≤ _ := lintegral_mono fun x => ENNReal.sum_le_tsum s

/-- **Lemma 4, core**: `Σ_i |ψ_i t − ψ_i s| ≤ |t − s|` gives `Σ_i J_U(ψ_i ∘ v) ≤ J_U(v)`. -/
theorem tsum_gagliardoIntegral_comp_le {ι : Type*} (α p : ℝ) (hp : 1 ≤ p) (U : Set (Vec d))
    (v : Vec d → ℝ) (ψ : ι → ℝ → ℝ) (hψ : ∀ s t, ∑' i, ‖ψ i t - ψ i s‖ₑ ≤ ‖t - s‖ₑ) :
    ∑' i, gagliardoIntegral α p U (fun x => ψ i (v x)) ≤ gagliardoIntegral α p U v := by
  unfold gagliardoIntegral
  refine (tsum_lintegral_le_fcap _).trans (lintegral_mono fun x => ?_)
  refine (tsum_lintegral_le_fcap _).trans (lintegral_mono fun y => ?_)
  have key : ∀ c : ℝ, ENNReal.ofReal (|c| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p)) =
      ‖c‖ₑ ^ p * ENNReal.ofReal (euclideanNorm (x - y) ^ ((d : ℝ) + α * p))⁻¹ := fun c => by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c) (by linarith), Real.enorm_eq_ofReal_abs]
  simp_rw [key]
  rw [ENNReal.tsum_mul_right]; gcongr
  exact (tsum_rpow_le_rpow_tsum _ hp).trans (ENNReal.rpow_le_rpow (hψ _ _) (by linarith))

/-- The increment of a slice is at most the length of `(a, b] ∩ (s, t]`. -/
theorem enorm_sliceFun_sub_le (a b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    ‖sliceFun a b t - sliceFun a b s‖ₑ ≤ volume (Ioc a b ∩ Ioc s t) := by
  rw [Set.Ioc_inter_Ioc, Real.volume_Ioc, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff']
  refine le_max_iff.1 (abs_le.2 ?_)
  unfold sliceFun
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- **Lemma 4 (slices)**: for disjoint `(a_i, b_i]`, `Σ_i J_U(sliceFun a_i b_i ∘ v) ≤ J_U(v)`.
Stated for any countable disjoint family; the route covering hypothesis is not needed. -/
theorem tsum_gagliardoIntegral_sliceFun_le {ι : Type*} [Countable ι] (α p : ℝ) (hp : 1 ≤ p)
    (U : Set (Vec d)) (v : Vec d → ℝ) (a b : ι → ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc (a i) (b i))) :
    ∑' i, gagliardoIntegral α p U (fun x => sliceFun (a i) (b i) (v x)) ≤
      gagliardoIntegral α p U v := by
  have main : ∀ s t, s ≤ t →
      ∑' i, ‖sliceFun (a i) (b i) t - sliceFun (a i) (b i) s‖ₑ ≤ ‖t - s‖ₑ := fun s t hst => by
    calc _ ≤ ∑' i, volume (Ioc (a i) (b i) ∩ Ioc s t) :=
          ENNReal.tsum_le_tsum fun i => enorm_sliceFun_sub_le _ _ hst
      _ = volume (⋃ i, Ioc (a i) (b i) ∩ Ioc s t) :=
          (measure_iUnion (fun i j hij => Disjoint.mono inter_subset_left inter_subset_left
            (hdisj hij)) fun i => measurableSet_Ioc.inter measurableSet_Ioc).symm
      _ ≤ volume (Ioc s t) := measure_mono (iUnion_subset fun i => inter_subset_right)
      _ = ‖t - s‖ₑ := by
          rw [Real.volume_Ioc, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 hst)]
  refine tsum_gagliardoIntegral_comp_le α p hp U v (fun i => sliceFun (a i) (b i)) fun s t => ?_
  exact (le_total s t).elim (main s t) fun h => by simpa only [enorm_sub_rev] using main t s h

/-- `J_U(c w) = |c|^p J_U(w)`. -/
theorem gagliardoIntegral_const_mul (α p : ℝ) (U : Set (Vec d)) (c : ℝ) (w : Vec d → ℝ) :
    gagliardoIntegral α p U (fun x => c * w x) =
      ENNReal.ofReal (|c| ^ p) * gagliardoIntegral α p U w := by
  unfold gagliardoIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_div_assoc,
    ENNReal.ofReal_mul (by positivity)]

/-! ## Lemma 5 -/

/-- Step 6 of Lemma 5 (Hölder over the slices, geometric weights): if `Δ_i ≥ 0` and
`Σ_{i<N} Δ_i = 1`, then `Σ_{i<N} Δ_i^p (2^q)^i ≥ ((1 + (p−1)/ln 2)/q)^{−(p−1)}`. -/
theorem rpow_neg_le_sum_rpow_mul_geom {N : ℕ} (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (hsum : ∑ i ∈ Finset.range N, Δ i = 1) {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hq1 : q ≤ 1) :
    ((1 + (p - 1) / Real.log 2) / q) ^ (-(p - 1)) ≤
      ∑ i ∈ Finset.range N, Δ i ^ p * ((2 : ℝ) ^ q) ^ i := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [sub_self, neg_zero, Real.rpow_zero, Real.rpow_one]
    refine hsum.symm.le.trans (Finset.sum_le_sum fun i _ => ?_)
    exact le_mul_of_one_le_right (hΔ i) (one_le_pow₀ (Real.one_le_rpow one_le_two hq.le))
  have hp0 : 0 < p - 1 := by linarith
  set L := (1 + (p - 1) / Real.log 2) / q with hLdef
  set y := q / (p - 1) with hy
  set ρ := (2 : ℝ) ^ (-y) with hρ
  have hy0 : 0 < y := div_pos hq hp0
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  set z := y * Real.log 2 with hz
  have hz0 : 0 < z := mul_pos hy0 hl2
  have h2y : 1 + z ≤ (2 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
    linarith [Real.add_one_le_exp (y * Real.log 2)]
  have hρz : ρ * (1 + z) ≤ 1 := by
    calc ρ * (1 + z) ≤ ρ * (2 : ℝ) ^ y := mul_le_mul_of_nonneg_left h2y hρ0.le
      _ = 1 := by rw [hρ, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hρ1 : ρ < 1 := by nlinarith
  have hT : ∑ i ∈ Finset.range N, ρ ^ i ≤ L := by
    have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hρ0.le hρ1
    rw [← Finset.range_eq_Ico, pow_zero] at hgeom
    refine hgeom.trans ?_
    have hLz : L = 1 / q + 1 / z := by
      rw [hLdef, hz, hy]; field_simp
    have h1q : 1 ≤ 1 / q := by rw [le_div_iff₀ hq]; linarith
    have h2 : ρ ≤ (1 - ρ) / z := by rw [le_div_iff₀ hz0]; linarith
    rw [div_le_iff₀ (by linarith), hLz]
    have : (1 + 1 / z) * (1 - ρ) = (1 - ρ) + (1 - ρ) / z := by ring
    nlinarith
  have hpow : ∀ i : ℕ, ρ ^ i * (Δ i / ρ ^ i) ^ p = Δ i ^ p * ((2 : ℝ) ^ q) ^ i := by
    intro i
    have hρi : 0 < ρ ^ i := pow_pos hρ0 i
    have hρp : ρ / ρ ^ p = (2 : ℝ) ^ q := by
      rw [hρ, ← Real.rpow_mul two_pos.le, ← Real.rpow_sub two_pos, hy]
      congr 1; field_simp; ring
    rw [Real.div_rpow (hΔ i) hρi.le, ← Real.rpow_pow_comm hρ0.le, ← hρp, div_pow]
    field_simp
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.range N) hp (fun i => ρ ^ i)
    (fun i => Δ i / ρ ^ i) (fun i => (pow_pos hρ0 i).le)
    (fun i => div_nonneg (hΔ i) (pow_pos hρ0 i).le)
  simp only [hpow] at hH
  rw [Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (Δ i) (pow_pos hρ0 i).ne', hsum] at hH
  set S := ∑ i ∈ Finset.range N, Δ i ^ p * ((2 : ℝ) ^ q) ^ i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hΔ i) _) (pow_nonneg (by positivity) _)
  have hL0 : 0 < L := by rw [hLdef]; positivity
  have ha : 0 ≤ 1 - p⁻¹ := by linarith [inv_le_one_of_one_le₀ hp]
  have h1 : 1 ≤ L ^ (1 - p⁻¹) * S ^ p⁻¹ := hH.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => (pow_pos hρ0 i).le) hT ha)
    (Real.rpow_nonneg hS0 _))
  have hLa : 0 < L ^ (1 - p⁻¹) := Real.rpow_pos_of_pos hL0 _
  have h2 : L ^ (-(1 - p⁻¹)) ≤ S ^ p⁻¹ := by
    rw [Real.rpow_neg hL0.le, inv_le_iff_one_le_mul₀ hLa, mul_comm]; exact h1
  calc L ^ (-(p - 1)) = (L ^ (-(1 - p⁻¹))) ^ p := by
        rw [← Real.rpow_mul hL0.le]; congr 1; field_simp
    _ ≤ (S ^ p⁻¹) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) h2 (by linarith)
    _ = S := Real.rpow_inv_rpow hS0 (by linarith)

/-- Step 2 of Lemma 5: the quantile levels `s_i` of `μ(t) = |{w > t}|` at `M_i = m 2^{i−1}`.
The route bound `μ ≤ m·2^{i−1}` written `2μ ≤ m·2^i`, no division in `ℝ≥0∞`. -/
theorem exists_quantileLevels (w : Vec d → ℝ) (hw : Measurable w) (h1 : ∀ x, w x ≤ 1)
    {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ⊤) (hmF : ∀ t < 1, m ≤ volume {x | t < w x})
    (hG : volume {x | 0 < w x} ≠ ⊤) :
    ∃ (s : ℕ → ℝ) (N : ℕ), Antitone s ∧ s 0 = 1 ∧ s N = 0 ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, 2 * volume {x | s i < w x} ≤ m * 2 ^ i) ∧
      (∀ i, 0 < s i → m * 2 ^ i ≤ 2 * volume {x | s i ≤ w x}) := by
  set μ : ℝ → ℝ≥0∞ := fun t => volume {x | t < w x} with hμ
  have hμanti : ∀ {t t'}, t ≤ t' → μ t' ≤ μ t := fun h =>
    measure_mono fun x hx => lt_of_le_of_lt h hx
  set S : ℕ → Set ℝ := fun i => {t | t ∈ Icc (0 : ℝ) 1 ∧ 2 * μ t ≤ m * 2 ^ i} with hS
  have hμ1 : μ 1 = 0 := measure_mono_null (fun x hx => not_lt.2 (h1 x) hx) measure_empty
  have h1S : ∀ i, (1 : ℝ) ∈ S i := fun i => ⟨⟨zero_le_one, le_rfl⟩, by rw [hμ1]; simp⟩
  have hbdd : ∀ i, BddBelow (S i) := fun i => ⟨0, fun t ht => ht.1.1⟩
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  refine ⟨fun i => sInf (S i), ?_⟩
  have hnn : ∀ i, 0 ≤ sInf (S i) := fun i => le_csInf ⟨1, h1S i⟩ fun t ht => ht.1.1
  have hle1 : ∀ i, sInf (S i) ≤ 1 := fun i => csInf_le (hbdd i) (h1S i)
  have hN : ∃ N : ℕ, 2 * μ 0 ≤ m * 2 ^ N := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.mul_ne_top
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hG) hm0)
    refine ⟨n, ?_⟩
    have hn2 : (n : ℝ≥0∞) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [mul_comm m]
    exact (ENNReal.div_le_iff hm0 hmt).1 (hn.le.trans hn2)
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, fun i j hij => csInf_le_csInf (hbdd j) ⟨1, h1S i⟩ fun t ht => ⟨ht.1, ht.2.trans
    (mul_le_mul_right (pow_le_pow_right₀ one_le_two hij) _)⟩, ?_, ?_, hnn, ?_, ?_⟩
  · refine le_antisymm (hle1 0) (le_csInf ⟨1, h1S 0⟩ fun t ht => not_lt.1 fun ht1 => ?_)
    have h2 := ht.2
    rw [pow_zero, mul_one, two_mul] at h2
    exact (not_le.2 (ENNReal.lt_add_right hmt hm0)) ((add_le_add (hmF t ht1) (hmF t ht1)).trans h2)
  · exact le_antisymm (csInf_le (hbdd N) ⟨⟨le_rfl, zero_le_one⟩, hN⟩) (hnn N)
  · -- right-continuity of `μ` at `s_i`
    intro i
    set s := sInf (S i)
    have hε : ∀ n : ℕ, 2 * μ (s + 1 / (n + 1)) ≤ m * 2 ^ i := fun n => by
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨1, h1S i⟩
        (lt_add_of_pos_right s (hpos n))
      exact (mul_le_mul_right (hμanti hts.le) 2).trans ht.2
    have hU : {x | s < w x} = ⋃ n : ℕ, {x | s + 1 / (n + 1) < w x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => by linarith [(hpos n)]⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
    have hmono : Monotone fun n : ℕ => {x | s + 1 / ((n : ℝ) + 1) < w x} := fun n n' h x
        (hx : s + 1 / ((n : ℝ) + 1) < w x) => show s + 1 / ((n' : ℝ) + 1) < w x from
      lt_of_le_of_lt (by gcongr) hx
    change 2 * volume {x | s < w x} ≤ _
    rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le hε
  · -- continuity from above at `s_i`
    intro i hs
    set s := sInf (S i)
    set E : ℕ → Set (Vec d) := fun n => {x | s - 1 / ((n : ℝ) + 1) < w x ∧ 0 < w x}
    have hE : ∀ n, m * 2 ^ i ≤ 2 * volume (E n) := fun n => by
      set t := max (s - 1 / ((n : ℝ) + 1)) 0
      have hts : t < s := max_lt (sub_lt_self _ (hpos n)) hs
      have htS : t ∉ S i := fun ht => (not_le.2 hts) (csInf_le (hbdd i) ht)
      have hlt : m * 2 ^ i < 2 * μ t := by
        by_contra hc
        exact htS ⟨⟨le_max_right _ _, hts.le.trans (hle1 i)⟩, not_lt.1 hc⟩
      refine hlt.le.trans (mul_le_mul_right (measure_mono fun x hx => ?_) 2)
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hx, lt_of_le_of_lt (le_max_right _ _) hx⟩
    have hI : {x | s ≤ w x} = ⋂ n, E n := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, E]
      refine ⟨fun hx n => ⟨by linarith [(hpos n)],
        lt_of_lt_of_le hs hx⟩, fun hx => not_lt.1 fun hlt => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      linarith [(hx n).1]
    have hanti : Antitone E := fun n n' h x hx =>
      ⟨lt_of_le_of_lt (sub_le_sub_left (Nat.one_div_le_one_div h) _) hx.1, hx.2⟩
    have hmeas : ∀ n, NullMeasurableSet (E n) volume := fun n => ((measurableSet_lt
      measurable_const hw).inter (measurableSet_lt measurable_const hw)).nullMeasurableSet
    have hfin : ∃ n, volume (E n) ≠ ⊤ :=
      ⟨0, ne_top_of_le_ne_top hG (measure_mono fun x hx => hx.2)⟩
    rw [hI, hanti.measure_iInter hmeas hfin, ENNReal.mul_iInf_of_ne two_ne_zero
      ENNReal.ofNat_ne_top]
    exact le_iInf hE

/-- Facts about a slice of `(a, b]` with `a < b`. -/
private theorem sliceFun_facts {a b t : ℝ} (hab : a < b) :
    0 ≤ sliceFun a b t ∧ sliceFun a b t ≤ b - a ∧ (sliceFun a b t = b - a ↔ b ≤ t) ∧
      (0 < sliceFun a b t ↔ a < t) := by
  unfold sliceFun
  refine ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _, ?_, ?_⟩ <;>
  · simp only [min_def, max_def]
    split_ifs <;> constructor <;> intro h <;> linarith

/-- Steps 4-5 of Lemma 5 for one slice: Lemma 3 applied to `w_i/Δ_i`. -/
private theorem slice_bound_fcap (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 1 ≤ p) (hαp : α * p ≤ d) (w : Vec d → ℝ) (hw : Measurable w)
    (hG : volume {x | 0 < w x} ≠ ⊤) {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ⊤) {a b : ℝ}
    (hab : a < b) (ha : 0 ≤ a) (i : ℕ) (hF : m * 2 ^ i ≤ 2 * volume {x | b ≤ w x})
    (hGa : 2 * volume {x | a < w x} ≤ m * 2 ^ (i + 1)) :
    ENNReal.ofReal (m.toReal ^ (1 - α * p / d) * ((b - a) ^ p * ((2 : ℝ) ^ (1 - α * p / d)) ^ i))
      ≤ ENNReal.ofReal (2 * twoSetConst d p * α * (1 - α)) *
        gagliardoIntegral α p univ (fun x => sliceFun a b (w x)) := by
  set θ := α * p / d with hθ
  set q := 1 - θ with hq
  have hθ0 : 0 ≤ θ := by positivity
  have hΔ : 0 < b - a := sub_pos.2 hab
  obtain ⟨u, hu⟩ : ∃ u : Vec d → ℝ, u = fun x => (b - a)⁻¹ * sliceFun a b (w x) := ⟨_, rfl⟩
  have hsl : Continuous (sliceFun a b) := by unfold sliceFun; fun_prop
  have hFu : {x | u x = 1} = {x | b ≤ w x} := by
    ext x; simp only [hu, mem_ofPred_eq, inv_mul_eq_one₀ hΔ.ne']
    rw [eq_comm]; exact (sliceFun_facts hab).2.2.1
  have hGu : {x | 0 < u x} = {x | a < w x} := by
    ext x; simp only [hu, mem_ofPred_eq, mul_pos_iff_of_pos_left (inv_pos.2 hΔ)]
    exact (sliceFun_facts hab).2.2.2
  have hGt : volume {x | a < w x} ≠ ⊤ :=
    ne_top_of_le_ne_top hG (measure_mono fun x hx => lt_of_le_of_lt ha hx)
  have hFG : {x | b ≤ w x} ⊆ {x | a < w x} := fun x hx => lt_of_lt_of_le hab hx
  have hFt : volume {x | b ≤ w x} ≠ ⊤ := ne_top_of_le_ne_top hGt (measure_mono hFG)
  have hmi : 0 < m * 2 ^ i := ENNReal.mul_pos hm0 (by positivity)
  have hF0 : 0 < volume {x | b ≤ w x} := pos_of_ne_zero fun h0 => hmi.ne' (le_antisymm
    (by rw [h0, mul_zero] at hF; exact hF) zero_le)
  have hum : Measurable u := by rw [hu]; exact (hsl.measurable.comp hw).const_mul _
  have hu0 : ∀ x, 0 ≤ u x := fun x => by
    rw [hu]; exact mul_nonneg (inv_nonneg.2 hΔ.le) (sliceFun_facts hab).1
  have hu1 : ∀ x, u x ≤ 1 := fun x => by
    rw [hu]; dsimp only; rw [inv_mul_le_one₀ hΔ]; exact (sliceFun_facts hab).2.1
  have h3 := twoSet hd α p hα hα1 hp hαp u hum hu0 hu1 (by rw [hFu]; exact hF0)
    (by rw [hGu]; exact hGt)
  rw [hFu, hGu, hu, gagliardoIntegral_const_mul α p, abs_of_pos (inv_pos.2 hΔ)] at h3
  set A := volume {x | b ≤ w x}
  set B := volume {x | a < w x}
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  set X := m.toReal * 2 ^ i with hX
  have hX0 : 0 < X := by positivity
  have hA : X / 2 ≤ A.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hFt) hF
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at this
    linarith
  have hB0 : 0 < B.toReal := ENNReal.toReal_pos (lt_of_lt_of_le hF0 (measure_mono hFG)).ne' hGt
  have hB : B.toReal ≤ X := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hmt (by simp)) hGa
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      pow_succ] at this
    nlinarith
  have hlow : m.toReal ^ q * ((2 : ℝ) ^ q) ^ i / 2 ≤ A.toReal * B.toReal ^ (-θ) := by
    have hXq : X ^ q = m.toReal ^ q * ((2 : ℝ) ^ q) ^ i := by
      rw [hX, Real.mul_rpow hmr.le (by positivity), Real.rpow_pow_comm two_pos.le]
    have hXX : X * X ^ (-θ) = X ^ q := by
      rw [hq, sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    rw [← hXq, ← hXX]
    calc X * X ^ (-θ) / 2 = X / 2 * X ^ (-θ) := by ring
      _ ≤ A.toReal * B.toReal ^ (-θ) := mul_le_mul hA
          (Real.rpow_le_rpow_of_nonpos hB0 hB (neg_nonpos.2 hθ0))
          (Real.rpow_nonneg hX0.le _) (by positivity)
  have hAB : A * B ^ (-θ) = ENNReal.ofReal (A.toReal * B.toReal ^ (-θ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_rpow_of_pos hB0,
      ENNReal.ofReal_toReal hFt, ENNReal.ofReal_toReal hGt]
  have hΔp : 0 < (b - a) ^ p := Real.rpow_pos_of_pos hΔ p
  have hcα : 0 ≤ twoSetConst d p * α * (1 - α) := by
    have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
    have : 0 ≤ p := by linarith
    unfold twoSetConst twoSetNearConst
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (by positivity)))
      hα.le) (by linarith)
  calc ENNReal.ofReal (m.toReal ^ q * ((b - a) ^ p * ((2 : ℝ) ^ q) ^ i))
        = ENNReal.ofReal (2 * (b - a) ^ p) *
            ENNReal.ofReal (m.toReal ^ q * ((2 : ℝ) ^ q) ^ i / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (2 * (b - a) ^ p) * (A * B ^ (-θ)) := by
          rw [hAB]; gcongr
    _ ≤ ENNReal.ofReal (2 * (b - a) ^ p) * (ENNReal.ofReal (twoSetConst d p * α * (1 - α)) *
          (ENNReal.ofReal ((b - a)⁻¹ ^ p) *
            gagliardoIntegral α p univ (fun x => sliceFun a b (w x)))) := by gcongr
    _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hcα)]
          congr 2; rw [Real.inv_rpow hΔ.le]; field_simp

/-- **Lemma 5 (isocapacitary inequality)**: for measurable `0 ≤ w ≤ 1` with `|{w > 0}| < ∞`,
`|{w = 1}|^{1−θ} ≤ C_cap α(1−α)(d − αp)^{−(p−1)} J(w)`, `θ = αp/d`. -/
theorem isocapacitary :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → α * p < d →
      ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
        volume {x | 0 < w x} ≠ ⊤ →
          volume {x | w x = 1} ^ (1 - α * p / d) ≤
            ENNReal.ofReal (capacityConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) *
              gagliardoIntegral α p univ w := by
  intro hd α p hα hα1 hp hαp w hw h0 h1 hG
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set θ := α * p / d with hθ
  set q := 1 - θ with hqdef
  have hθ1 : θ < 1 := (div_lt_one hd0).2 hαp
  have hq : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith [(by positivity : (0 : ℝ) ≤ θ)]
  set m := volume {x | w x = 1} with hmdef
  by_cases hm0 : m = 0
  · rw [hm0, ENNReal.zero_rpow_of_pos hq]; exact zero_le
  have hFG : {x | w x = 1} ⊆ {x | 0 < w x} := fun x hx => by
    simp only [mem_ofPred_eq] at hx ⊢; rw [hx]; exact one_pos
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top hG (measure_mono hFG)
  have hmF : ∀ t < 1, m ≤ volume {x | t < w x} := fun t ht =>
    measure_mono fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; rw [hx]; exact ht
  obtain ⟨s, N, hanti, hs0, hsN, hsnn, hright, hleft⟩ :=
    exists_quantileLevels w hw h1 hm0 hmt hmF hG
  set Δ : ℕ → ℝ := fun i => s i - s (i + 1) with hΔdef
  have hΔ : ∀ i, 0 ≤ Δ i := fun i => sub_nonneg.2 (hanti (Nat.le_succ i))
  have hsum : ∑ i ∈ Finset.range N, Δ i = 1 := by rw [Finset.sum_range_sub', hs0, hsN, sub_zero]
  -- Lemma 4 for the slices `(s_{i+1}, s_i]`
  have hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc (s (i + 1)) (s i)) :=
    fun i j hij => Set.disjoint_left.2 fun x hx hy => (lt_or_gt_of_ne hij).elim
      (fun h => (not_le.2 hx.1) (hy.2.trans (hanti h)))
      fun h => (not_le.2 hy.1) (hx.2.trans (hanti h))
  have hslices := tsum_gagliardoIntegral_sliceFun_le α p hp univ w (fun i => s (i + 1)) s hdisj
  -- steps 4-5 for each slice
  have hper : ∀ i, ENNReal.ofReal (m.toReal ^ q * (Δ i ^ p * ((2 : ℝ) ^ q) ^ i)) ≤
      ENNReal.ofReal (2 * twoSetConst d p * α * (1 - α)) *
        gagliardoIntegral α p univ (fun x => sliceFun (s (i + 1)) (s i) (w x)) := fun i => by
    rcases (hΔ i).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), zero_mul, mul_zero, ENNReal.ofReal_zero]; exact zero_le
    have hlt : s (i + 1) < s i := sub_pos.1 h
    exact slice_bound_fcap hd hα hα1 hp hαp.le w hw hG hm0 hmt hlt (hsnn _) i
      (hleft i (lt_of_le_of_lt (hsnn _) hlt)) (hright (i + 1))
  set L := (1 + (p - 1) / Real.log 2) / q with hL
  have hc : 0 ≤ (p - 1) / Real.log 2 := div_nonneg (by linarith) (Real.log_pos one_lt_two).le
  have hL0 : 0 < L := div_pos (by linarith) hq
  have hS := rpow_neg_le_sum_rpow_mul_geom Δ hΔ hsum hp hq hq1
  set S := ∑ i ∈ Finset.range N, Δ i ^ p * ((2 : ℝ) ^ q) ^ i
  have hmr : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := (Real.rpow_nonneg hL0.le _).trans hS
  have hLS : 1 ≤ L ^ (p - 1) * S := by
    calc (1 : ℝ) = L ^ (p - 1) * L ^ (-(p - 1)) := by
          rw [Real.rpow_neg hL0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hL0 _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hL0.le _)
  have hconst : L ^ (p - 1) * (2 * twoSetConst d p * α * (1 - α)) =
      capacityConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1)) := by
    have hdαp : 0 < (d : ℝ) - α * p := by linarith
    have hLd : L = (1 + (p - 1) / Real.log 2) * ((d : ℝ) / ((d : ℝ) - α * p)) := by
      rw [hL, hqdef, hθ]; field_simp
    rw [hLd, Real.mul_rpow (by linarith) (by positivity), Real.div_rpow hd0.le hdαp.le,
      Real.rpow_neg hdαp.le, capacityConst]
    ring
  calc m ^ q = ENNReal.ofReal (m.toReal ^ q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hmr hq.le, ENNReal.ofReal_toReal hmt]
    _ ≤ ENNReal.ofReal (L ^ (p - 1) * (m.toReal ^ q * S)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [Real.rpow_nonneg hmr q])
    _ = ENNReal.ofReal (L ^ (p - 1)) *
          ∑ i ∈ Finset.range N, ENNReal.ofReal (m.toReal ^ q * (Δ i ^ p * ((2 : ℝ) ^ q) ^ i)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL0.le _), Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg hmr _)
            (mul_nonneg (Real.rpow_nonneg (hΔ i) _) (pow_nonneg (by positivity) _))]
    _ ≤ ENNReal.ofReal (L ^ (p - 1)) * ∑ i ∈ Finset.range N,
          ENNReal.ofReal (2 * twoSetConst d p * α * (1 - α)) *
            gagliardoIntegral α p univ (fun x => sliceFun (s (i + 1)) (s i) (w x)) := by
        gcongr with i; exact hper i
    _ ≤ ENNReal.ofReal (L ^ (p - 1)) * (ENNReal.ofReal (2 * twoSetConst d p * α * (1 - α)) *
          gagliardoIntegral α p univ w) := by
        rw [← Finset.mul_sum]; gcongr; exact (ENNReal.sum_le_tsum _).trans hslices
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL0.le _), hconst]

end QSH
