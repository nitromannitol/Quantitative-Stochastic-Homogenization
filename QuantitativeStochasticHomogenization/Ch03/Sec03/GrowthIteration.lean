import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearCoefficients

/-!
# The iterations of the proof of (3.47)

Armstrong–Kuusi–Mourrat, proof of (3.47), the iterations on real sequences along the radii
`r_j = r₀ θ^{-j}` (`radius_rpow`): the summation of (3.56) into (3.57)
(`le_tsum_of_le_mul_succ_add`, `tsum_le_of_le_mul_succ_add`), Steps 1–2 (3.56)–(3.60)
(`iteration_356_360`) and the iteration of `ω(m)` in Step 3, (3.65)–(3.69) (`iteration_361_369`);
and the passage from the radii `r_j` to every `r ≥ r₀` (`scalarRms_le_of_radii`). The polynomials
and the solution enter in `Ch03/Sec03/GrowthIterationHigher.lean`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

theorem radius_rpow {θ r₀ : ℝ} (hθ0 : 0 < θ) (hr₀ : 0 < r₀) (γ : ℝ) (j : ℕ) :
    (r₀ / θ ^ j) ^ γ = r₀ ^ γ * (θ ^ (-γ)) ^ j := by
  rw [Real.div_rpow hr₀.le (pow_nonneg hθ0.le j), ← Real.rpow_natCast θ j, ← Real.rpow_mul hθ0.le,
    ← Real.rpow_natCast (θ ^ (-γ)) j, ← Real.rpow_mul hθ0.le, div_eq_mul_inv,
    ← Real.rpow_neg hθ0.le]
  congr 2
  ring

/-- The filled step of (3.57): iterating `E_j ≤ l E_{j+1} + a_{j+1}` upward, with `0 ≤ l < 1`, `E`
bounded above and `a ≥ 0` summable, gives `E_m ≤ Σ_{i ≥ 0} l^i a_{m+1+i}` (the bound
`l^n E_{m+n} → 0` uses only that `E` is bounded). -/
theorem le_tsum_of_le_mul_succ_add {E a : ℕ → ℝ} {l B : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hEB : ∀ j, E j ≤ B) (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (h : ∀ j, E j ≤ l * E (j + 1) + a (j + 1)) (m : ℕ) :
    E m ≤ ∑' i, l ^ i * a (m + 1 + i) := by
  have hs : Summable fun i => l ^ i * a (m + 1 + i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hl0 i) (ha0 _))
      (fun i => mul_le_of_le_one_left (ha0 _) (pow_le_one₀ hl0 hl1.le))
      (ha.comp_injective (add_right_injective (m + 1)))
  have hiter : ∀ n : ℕ, E m ≤ l ^ n * E (m + n) + ∑ i ∈ Finset.range n, l ^ i * a (m + 1 + i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (h (m + n)) (pow_nonneg hl0 n)
      have e : l ^ n * (l * E (m + n + 1) + a (m + n + 1)) +
          ∑ i ∈ Finset.range n, l ^ i * a (m + 1 + i) =
          l ^ (n + 1) * E (m + (n + 1)) + ∑ i ∈ Finset.range (n + 1), l ^ i * a (m + 1 + i) := by
        rw [Finset.sum_range_succ, show m + 1 + n = m + n + 1 by omega,
          show m + (n + 1) = m + n + 1 by omega]
        ring
      linarith
  have hbound : ∀ n : ℕ, E m ≤ l ^ n * B + ∑' i, l ^ i * a (m + 1 + i) := by
    intro n
    have h2 : l ^ n * E (m + n) ≤ l ^ n * B := mul_le_mul_of_nonneg_left (hEB _) (pow_nonneg hl0 n)
    have h3 := hs.sum_le_tsum (Finset.range n)
      (fun i _ => mul_nonneg (pow_nonneg hl0 i) (ha0 _))
    linarith [hiter n]
  have hlim : Tendsto (fun n : ℕ => l ^ n * B + ∑' i, l ^ i * a (m + 1 + i)) atTop
      (𝓝 (∑' i, l ^ i * a (m + 1 + i))) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const B
    simpa using this.add_const (∑' i, l ^ i * a (m + 1 + i))
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- (3.57), "sum over `j` in (3.56) and reabsorb": under the hypotheses of
`le_tsum_of_le_mul_succ_add` and `E ≥ 0`, the sequence `E` is summable and
`(1 - l) Σ_{j ≥ m} E_j ≤ Σ_{j ≥ m+1} a_j`. Filled gap: the printed "since `lim E_j = 0`" needs the
sums to be finite; `E_j → 0` comes from `le_tsum_of_le_mul_succ_add` (the tails of `Σ a` tend to
zero), and the finite sums of (3.56) are reabsorbed before passing to the limit. -/
theorem tsum_le_of_le_mul_succ_add {E a : ℕ → ℝ} {l B : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hE0 : ∀ j, 0 ≤ E j) (hEB : ∀ j, E j ≤ B) (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (h : ∀ j, E j ≤ l * E (j + 1) + a (j + 1)) :
    Summable E ∧ ∀ m, (1 - l) * ∑' j, E (m + j) ≤ ∑' j, a (m + 1 + j) := by
  have hsa : ∀ m, Summable fun j => a (m + 1 + j) := fun m =>
    ha.comp_injective (add_right_injective (m + 1))
  -- `E_j → 0`, from the iterated (3.56)
  have hEt : Tendsto E atTop (𝓝 0) := by
    have htail : Tendsto (fun m => ∑' j, a (j + (m + 1))) atTop (𝓝 0) :=
      (tendsto_sum_nat_add a).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail hE0 fun m => ?_
    calc E m ≤ ∑' i, l ^ i * a (m + 1 + i) :=
          le_tsum_of_le_mul_succ_add hl0 hl1 hEB ha0 ha h m
      _ ≤ ∑' i, a (m + 1 + i) :=
          Summable.tsum_le_tsum (fun i => mul_le_of_le_one_left (ha0 _) (pow_le_one₀ hl0 hl1.le))
            (Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hl0 i) (ha0 _))
              (fun i => mul_le_of_le_one_left (ha0 _) (pow_le_one₀ hl0 hl1.le)) (hsa m)) (hsa m)
      _ = ∑' j, a (j + (m + 1)) := by simp_rw [add_comm (m + 1)]
  -- summing (3.56) and reabsorbing, for finite sums
  have hpart : ∀ m N : ℕ, (1 - l) * ∑ j ∈ Finset.range N, E (m + j) + l * E m ≤
      l * E (m + N) + ∑ j ∈ Finset.range N, a (m + 1 + j) := by
    intro m N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := h (m + N)
      rw [show m + N + 1 = m + (N + 1) by omega] at h1
      rw [show m + 1 + N = m + (N + 1) by omega]
      nlinarith
  have hsumm : ∀ m, Summable fun j => E (m + j) := by
    intro m
    refine summable_of_sum_range_le (c := (l * B + ∑' j, a (m + 1 + j)) / (1 - l))
      (fun j => hE0 _) fun N => ?_
    rw [le_div_iff₀ (by linarith)]
    have h1 := hpart m N
    have h2 := (hsa m).sum_le_tsum (Finset.range N) (fun j _ => ha0 _)
    have h3 : l * E (m + N) ≤ l * B := mul_le_mul_of_nonneg_left (hEB _) hl0
    have h4 : 0 ≤ l * E m := mul_nonneg hl0 (hE0 m)
    nlinarith
  refine ⟨by simpa using hsumm 0, fun m => ?_⟩
  have hL : Tendsto (fun N => (1 - l) * ∑ j ∈ Finset.range N, E (m + j)) atTop
      (𝓝 ((1 - l) * ∑' j, E (m + j))) :=
    ((hsumm m).hasSum.tendsto_sum_nat).const_mul (1 - l)
  have hR : Tendsto (fun N => l * E (m + N) + ∑ j ∈ Finset.range N, a (m + 1 + j)) atTop
      (𝓝 (l * 0 + ∑' j, a (m + 1 + j))) :=
    ((hEt.comp (tendsto_add_atTop_nat m)).const_mul l |>.congr fun N => by
      simp [add_comm]).add (hsa m).hasSum.tendsto_sum_nat
  rw [mul_zero, zero_add] at hR
  refine le_of_tendsto_of_tendsto' hL hR fun N => ?_
  have := hpart m N
  have h4 : 0 ≤ l * E m := mul_nonneg hl0 (hE0 m)
  linarith


/-- Tails of a nonnegative summable sequence decrease. -/
theorem tsum_nat_add_le_of_le {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf : Summable f) {m n : ℕ}
    (hmn : m ≤ n) : ∑' j, f (n + j) ≤ ∑' j, f (m + j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine Summable.tsum_le_tsum_of_inj (fun j => i + j) (add_right_injective i)
    (fun _ _ => hf0 _) (fun j => by rw [add_assoc]) (hf.comp_injective (add_right_injective _))
    (hf.comp_injective (add_right_injective _))

/-- **(3.56)–(3.60)**, on sequences. `E_j = E_{k+1}(r_j)`, `a_j = r_j^{-(k+1+δ)} ‖p_j‖`,
`b_j = r_j^{-(k+1+δ)} ‖π_k p_j‖`, `aq_j = |∇^{k+1} p_j|`, `t_j = r_j^{-δ}`. From (3.56)
`E_j ≤ ½ E_{j+1} + c a_{j+1}`, the splitting `a_j ≤ b_j + t_j aq_j`
(`‖p‖ ≤ ‖π_k p‖ + r^{k+1}|∇^{k+1} p|`),
the increments `|aq_j - aq_{j+1}| ≤ C (E_j + E_{j+1})` (by (3.25)), (3.58) (`aq_j → 0`) and the
smallness (3.59) of `Σ t_j`: (3.57) is `Σ_{j ≥ m} E_j ≤ 2c Σ_{j ≥ m+1} a_j`, Step 2 gives
`|∇^{k+1} p_m| ≤ 2C Σ_{j ≥ m} E_j`, and after reabsorption of `sup_{j ≥ m} aq_j`, (3.60):
`aq_m ≤ 8cC Σ_{j ≥ m} b_j`; also `Σ_{j ≥ m} E_j ≤ 4c Σ_{j ≥ m} b_j`. -/
theorem iteration_356_360 {E a b aq t : ℕ → ℝ} {c C B T : ℝ}
    (hE0 : ∀ j, 0 ≤ E j) (hEB : ∀ j, E j ≤ B) (ha0 : ∀ j, 0 ≤ a j) (hb0 : ∀ j, 0 ≤ b j)
    (haq0 : ∀ j, 0 ≤ aq j) (ht0 : ∀ j, 0 ≤ t j) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hsa : Summable a) (hsb : Summable b) (hst : Summable t) (hT : ∑' j, t j ≤ T)
    (h356 : ∀ j, E j ≤ 1 / 2 * E (j + 1) + c * a (j + 1))
    (hsplit : ∀ j, a j ≤ b j + t j * aq j)
    (hinc : ∀ j, |aq j - aq (j + 1)| ≤ C * (E j + E (j + 1)))
    (h358 : Tendsto aq atTop (𝓝 0)) (h359 : 4 * c * C * T ≤ 1 / 2) (m : ℕ) :
    Summable E ∧ aq m ≤ 8 * c * C * ∑' j, b (m + j) ∧
      ∑' j, E (m + j) ≤ 4 * c * ∑' j, b (m + j) := by
  have hca0 : ∀ j, 0 ≤ c * a j := fun j => mul_nonneg hc (ha0 j)
  obtain ⟨hsE, h357⟩ := tsum_le_of_le_mul_succ_add (a := fun j => c * a j) (by norm_num)
    (by norm_num) hE0 hEB hca0 (hsa.mul_left c) h356
  have hT0 : 0 ≤ T := (tsum_nonneg ht0).trans hT
  -- (3.57): `Σ_{j ≥ n} E_j ≤ 2c Σ_{j ≥ n+1} a_j`
  have h357' : ∀ n, ∑' j, E (n + j) ≤ 2 * c * ∑' j, a (n + 1 + j) := fun n => by
    have h := h357 n
    rw [tsum_mul_left] at h
    linarith
  -- Step 2: `aq_n ≤ 2C Σ_{j ≥ n} E_j`, by (3.58)
  have hsE' : ∀ n, Summable fun j => E (n + j) := fun n =>
    hsE.comp_injective (add_right_injective n)
  have hstep2 : ∀ n, aq n ≤ 2 * C * ∑' j, E (n + j) := by
    intro n
    have hd : Summable fun j => C * (E j + E (j + 1)) :=
      (hsE.add ((summable_nat_add_iff 1).2 hsE)).mul_left C
    have h := dist_le_tsum_of_dist_le_of_tendsto (fun j => C * (E j + E (j + 1)))
      (fun j => by rw [Real.dist_eq]; exact hinc j) hd h358 n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (haq0 n)] at h
    have e : ∑' j, C * (E (n + j) + E (n + j + 1)) =
        C * (∑' j, E (n + j) + ∑' j, E (n + 1 + j)) := by
      rw [tsum_mul_left, ← Summable.tsum_add (hsE' n) (hsE' (n + 1))]
      congr 2
      funext j
      rw [show n + 1 + j = n + j + 1 by omega]
    have hmono := tsum_nat_add_le_of_le hE0 hsE (Nat.le_succ n)
    calc aq n ≤ _ := h
      _ = _ := e
      _ ≤ C * (∑' j, E (n + j) + ∑' j, E (n + j)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by ring
  -- the supremum `S_m = sup_{i} aq_{m+i}`
  have hbdd : BddAbove (range fun i => aq (m + i)) := by
    obtain ⟨M, hM⟩ := h358.bddAbove_range
    exact ⟨M, by rintro _ ⟨i, rfl⟩; exact hM ⟨m + i, rfl⟩⟩
  set S := ⨆ i, aq (m + i) with hS
  have hSi : ∀ i, aq (m + i) ≤ S := fun i => le_ciSup hbdd i
  have hS0 : 0 ≤ S := (haq0 m).trans (by simpa using hSi 0 : aq m ≤ S)
  have hsb' : ∀ n, Summable fun j => b (n + j) := fun n =>
    hsb.comp_injective (add_right_injective n)
  have hsa' : ∀ n, Summable fun j => a (n + j) := fun n =>
    hsa.comp_injective (add_right_injective n)
  have hst' : ∀ n, Summable fun j => t (n + j) := fun n =>
    hst.comp_injective (add_right_injective n)
  -- `Σ_{j ≥ n+1} a_j ≤ Σ_{j ≥ m} b_j + T S` for `n ≥ m`
  have hasum : ∀ i, ∑' j, a (m + i + 1 + j) ≤ ∑' j, b (m + j) + T * S := by
    intro i
    have hb' := tsum_nat_add_le_of_le hb0 hsb (show m ≤ m + i + 1 by omega)
    have ht' : ∑' j, t (m + i + 1 + j) ≤ T :=
      (tsum_nat_add_le_of_le ht0 hst (Nat.zero_le (m + i + 1))).trans (by simpa using hT)
    have hsplit' : ∀ j, a (m + i + 1 + j) ≤ b (m + i + 1 + j) + S * t (m + i + 1 + j) := fun j => by
      have h1 := hsplit (m + i + 1 + j)
      have h2 := mul_le_mul_of_nonneg_left (hSi (i + 1 + j)) (ht0 (m + i + 1 + j))
      rw [show m + (i + 1 + j) = m + i + 1 + j by omega] at h2
      linarith
    calc ∑' j, a (m + i + 1 + j) ≤ ∑' j, (b (m + i + 1 + j) + S * t (m + i + 1 + j)) :=
          Summable.tsum_le_tsum hsplit' (hsa' _) ((hsb' _).add ((hst' _).mul_left S))
      _ = ∑' j, b (m + i + 1 + j) + S * ∑' j, t (m + i + 1 + j) := by
          rw [Summable.tsum_add (hsb' _) ((hst' _).mul_left S), tsum_mul_left]
      _ ≤ ∑' j, b (m + j) + S * T := add_le_add hb' (mul_le_mul_of_nonneg_left ht' hS0)
      _ = _ := by ring
  have haqi : ∀ i, aq (m + i) ≤ 4 * c * C * (∑' j, b (m + j) + T * S) := by
    intro i
    have h1 := hstep2 (m + i)
    have h2 := h357' (m + i)
    have h3 := hasum i
    have h4 : 2 * C * ∑' j, E (m + i + j) ≤ 2 * C * (2 * c * ∑' j, a (m + i + 1 + j)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 4 * c * C * ∑' j, a (m + i + 1 + j) ≤ 4 * c * C * (∑' j, b (m + j) + T * S) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hSle : S ≤ 4 * c * C * (∑' j, b (m + j) + T * S) := ciSup_le haqi
  have hB0 : 0 ≤ ∑' j, b (m + j) := tsum_nonneg fun j => hb0 _
  have hS8 : S ≤ 8 * c * C * ∑' j, b (m + j) := by nlinarith
  refine ⟨hsE, le_trans (by simpa using hSi 0 : aq m ≤ S) hS8, ?_⟩
  have h2 := h357' m
  have h3 := hasum 0
  rw [add_zero] at h3
  have h4 : 2 * c * T * S ≤ 2 * c * ∑' j, b (m + j) := by
    have h5 : 2 * c * T * S ≤ 2 * c * T * (8 * c * C * ∑' j, b (m + j)) :=
      mul_le_mul_of_nonneg_left hS8 (by positivity)
    have e : 2 * c * T * (8 * c * C * ∑' j, b (m + j)) =
        (8 * c * C * T) * (2 * c * ∑' j, b (m + j)) := by
      ring
    have h6 : (8 * c * C * T) * (2 * c * ∑' j, b (m + j)) ≤ 2 * c * ∑' j, b (m + j) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  nlinarith

/-- **(3.65)**, on sequences: with `γ = θ^{k+1+δ}` and `x_h(j) ≤ B r_j^{k+1}` along
`r_j = r₀ θ^{-j}`, the sums `ω_h(m) = Σ_{i ≥ 0} γ^i x_h(m+i)` converge,
`ω_h(m) = x_h(m) + γ ω_h(m+1)` (so `x_h(m) ≤ ω_h(m)`), and `ω(m) = Σ_{h ≤ k} ω_h(m)` satisfies
(3.65) `γ ω(m+1) ≤ ω(m)`, iterated: `γ^i ω(m+i) ≤ ω(m)`. -/
theorem iteration_365 {k : ℕ} {θ δ r₀ B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ)
    (hr₀ : 0 < r₀) {x : ℕ → ℕ → ℝ} (hx0 : ∀ h j, 0 ≤ x h j)
    (hxB : ∀ h j, x h j ≤ B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) :
    (∀ h m, Summable fun i => (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + i)) ∧
    (∀ h m, ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + i) = x h m +
      θ ^ ((k : ℝ) + 1 + δ) * ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + 1 + i)) ∧
    (∀ h m, x h m ≤ ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + i)) ∧
    ∀ m i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i *
        ∑ h ∈ Finset.range (k + 1), ∑' j, (θ ^ ((k : ℝ) + 1 + δ)) ^ j * x h (m + i + j) ≤
      ∑ h ∈ Finset.range (k + 1), ∑' j, (θ ^ ((k : ℝ) + 1 + δ)) ^ j * x h (m + j) := by
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  have hRadd : ∀ m i, R (m + i) = R m / θ ^ i := fun m i => by
    simp only [hRdef]; rw [pow_add, div_div]
  have hRs : ∀ (s : ℝ) m i, R (m + i) ^ s = R m ^ s * (θ ^ (-s)) ^ i := fun s m i => by
    rw [hRadd]; exact radius_rpow hθ0 (hR m) s i
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  set τ := θ ^ δ with hτ
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hθ0 _
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  have hγτ : γ * θ ^ (-((k : ℝ) + 1)) = τ := by
    rw [hγ, hτ, ← Real.rpow_add hθ0]; congr 1; ring
  -- the sums `ω_h(m)`
  set ωh : ℕ → ℕ → ℝ := fun h m => ∑' i, γ ^ i * x h (m + i) with hωh
  have hsum : ∀ h m, Summable fun i => γ ^ i * x h (m + i) := by
    intro h m
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hγ0.le i) (hx0 _ _))
      (fun i => ?_) ((summable_geometric_of_lt_one hτ0.le hτ1).mul_left (B * R m ^ ((k : ℝ) + 1)))
    calc γ ^ i * x h (m + i) ≤ γ ^ i * (B * R (m + i) ^ ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hxB h (m + i)) (pow_nonneg hγ0.le i)
      _ = B * R m ^ ((k : ℝ) + 1) * τ ^ i := by
          rw [hRs, ← hγτ, mul_pow]; ring
  have hωh0 : ∀ h m, 0 ≤ ωh h m := fun h m =>
    tsum_nonneg fun i => mul_nonneg (pow_nonneg hγ0.le i) (hx0 _ _)
  -- (3.65)
  have hrec : ∀ h m, ωh h m = x h m + γ * ωh h (m + 1) := by
    intro h m
    simp only [hωh]
    rw [(hsum h m).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    refine tsum_congr fun i => ?_
    rw [pow_succ, show m + (i + 1) = m + 1 + i by omega]
    ring
  have hxle : ∀ h m, x h m ≤ ωh h m := fun h m => by
    rw [hrec h m]; have := mul_nonneg hγ0.le (hωh0 h (m + 1)); linarith
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hω
  have h365 : ∀ m, γ * ω (m + 1) ≤ ω m := fun m => by
    simp only [hω]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [hrec h m]; linarith [hx0 h m]
  have h365i : ∀ m i, γ ^ i * ω (m + i) ≤ ω m := by
    intro m i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := mul_le_mul_of_nonneg_left (h365 (m + i)) (pow_nonneg hγ0.le i)
      rw [show m + (i + 1) = m + i + 1 by omega, pow_succ]
      nlinarith
  exact ⟨hsum, hrec, hxle, h365i⟩

/-- **(3.66)**, on sequences: in the setting of `iteration_361_369`, from (3.64), (3.62)–(3.63)
(`hw`) and (3.65) (`iteration_365`),
`ω_h(m+1) ≤ θ^{-h} ω_h(m) + C₃ r_m^{-δ} ω(m)` with `C₃ = θ^{-k} C₁ C₂ (1 + θ^{-1}) / (1 - θ^δ)`. -/
theorem iteration_366 {k : ℕ} {θ δ r₀ C1 C2 B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hr₀ : 0 < r₀) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {x : ℕ → ℕ → ℝ} {Et : ℕ → ℝ} (hx0 : ∀ h j, 0 ≤ x h j)
    (hxB : ∀ h j, x h j ≤ B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) (hEt0 : ∀ j, 0 ≤ Et j)
    (h364 : ∀ j, Et j ≤ C1 * (r₀ / θ ^ j) ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (j + i))
    (hw : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x h (j + 1) ≤
      x h j + C2 * (r₀ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1))) :
    ∀ h ∈ Finset.range (k + 1), ∀ m,
      ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + 1 + i) ≤
        (θ ^ h)⁻¹ * ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (m + i) +
        θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ) * (r₀ / θ ^ m) ^ (-δ) *
          ∑ h' ∈ Finset.range (k + 1), ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h' (m + i) := by
  obtain ⟨hsum, -, -, h365i'⟩ := iteration_365 (k := k) hθ0 hθ1 hδ0 hr₀ hx0 hxB
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  have hRadd : ∀ m i, R (m + i) = R m / θ ^ i := fun m i => by
    simp only [hRdef]; rw [pow_add, div_div]
  have hRs : ∀ (s : ℝ) m i, R (m + i) ^ s = R m ^ s * (θ ^ (-s)) ^ i := fun s m i => by
    rw [hRadd]; exact radius_rpow hθ0 (hR m) s i
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  set τ := θ ^ δ with hτ
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hθ0 _
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set ωh : ℕ → ℕ → ℝ := fun h m => ∑' i, γ ^ i * x h (m + i) with hωh
  have hωh0 : ∀ h m, 0 ≤ ωh h m := fun h m =>
    tsum_nonneg fun i => mul_nonneg (pow_nonneg hγ0.le i) (hx0 _ _)
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hω
  have hω0 : ∀ m, 0 ≤ ω m := fun m => Finset.sum_nonneg fun h _ => hωh0 h m
  have h365i : ∀ m i, γ ^ i * ω (m + i) ≤ ω m := h365i'
  set C3 := θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ) with hC3
  have hθk : ∀ h ∈ Finset.range (k + 1), (θ ^ h)⁻¹ ≤ θ ^ (-(k : ℝ)) := fun h hh => by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hθ0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le
      (by have := Finset.mem_range.1 hh; have : (h : ℝ) ≤ k := by exact_mod_cast (by omega : h ≤ k)
          linarith)
  have h1τ : 0 < 1 - τ := by linarith
  have h366 : ∀ h ∈ Finset.range (k + 1), ∀ m,
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + C3 * R m ^ (-δ) * ω m := by
    intro h hh m
    -- the terms of the correction
    have hterm : ∀ i, γ ^ i * (C2 * R (m + i) ^ (k : ℝ) * (Et (m + i) + Et (m + i + 1))) ≤
        C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * τ ^ i := by
      intro i
      have hRk : R (m + i) ^ (k : ℝ) * R (m + i) ^ (-((k : ℝ) + δ)) = R (m + i) ^ (-δ) := by
        rw [← Real.rpow_add (hR _)]; congr 1; ring
      have hRmi : R (m + i) ^ (-δ) = R m ^ (-δ) * τ ^ i := by rw [hRs, neg_neg]
      have hR1 : R (m + i + 1) ^ (-((k : ℝ) + δ)) =
          R (m + i) ^ (-((k : ℝ) + δ)) * θ ^ ((k : ℝ) + δ) := by
        rw [hRs (-((k : ℝ) + δ)) (m + i) 1, neg_neg, pow_one]
      have hE1 : γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i)) ≤ C1 * R m ^ (-δ) * ω m * τ ^ i := by
        have h1 := h364 (m + i)
        have h2 := h365i m i
        have hw0 : 0 ≤ γ ^ i * R (m + i) ^ (k : ℝ) :=
          mul_nonneg (pow_nonneg hγ0.le i) (Real.rpow_nonneg (hR _).le _)
        calc γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i))
            ≤ γ ^ i * (R (m + i) ^ (k : ℝ) * (C1 * R (m + i) ^ (-((k : ℝ) + δ)) * ω (m + i))) := by
              have := mul_le_mul_of_nonneg_left h1 hw0
              simp only [hRdef, hω] at this ⊢
              linarith
          _ = C1 * R (m + i) ^ (-δ) * (γ ^ i * ω (m + i)) := by rw [← hRk]; ring
          _ ≤ C1 * R (m + i) ^ (-δ) * ω m :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hC1 (Real.rpow_nonneg (hR _).le _))
          _ = _ := by rw [hRmi]; ring
      have hE2 : γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i + 1)) ≤
          C1 * θ⁻¹ * R m ^ (-δ) * ω m * τ ^ i := by
        have h1 := h364 (m + i + 1)
        have h2 := h365i m (i + 1)
        rw [show m + (i + 1) = m + i + 1 by omega, pow_succ] at h2
        have hw0 : 0 ≤ γ ^ i * R (m + i) ^ (k : ℝ) :=
          mul_nonneg (pow_nonneg hγ0.le i) (Real.rpow_nonneg (hR _).le _)
        have eθ : θ ^ ((k : ℝ) + δ) = γ * θ⁻¹ := by
          rw [hγ, ← Real.rpow_neg_one, ← Real.rpow_add hθ0]; congr 1; ring
        calc γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i + 1))
            ≤ γ ^ i * (R (m + i) ^ (k : ℝ) *
                (C1 * R (m + i + 1) ^ (-((k : ℝ) + δ)) * ω (m + i + 1))) := by
              have := mul_le_mul_of_nonneg_left h1 hw0
              simp only [hRdef, hω] at this ⊢
              linarith
          _ = C1 * θ⁻¹ * R (m + i) ^ (-δ) * (γ ^ i * γ * ω (m + i + 1)) := by
              rw [hR1, eθ, ← hRk]; ring
          _ ≤ C1 * θ⁻¹ * R (m + i) ^ (-δ) * ω m :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hC1 (inv_pos.2 hθ0).le)
                (Real.rpow_nonneg (hR _).le _))
          _ = _ := by rw [hRmi]; ring
      have := add_le_add hE1 hE2
      have e : γ ^ i * (C2 * R (m + i) ^ (k : ℝ) * (Et (m + i) + Et (m + i + 1))) =
          C2 * (γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i)) +
            γ ^ i * (R (m + i) ^ (k : ℝ) * Et (m + i + 1))) := by ring
      rw [e]
      calc _ ≤ C2 * (C1 * R m ^ (-δ) * ω m * τ ^ i + C1 * θ⁻¹ * R m ^ (-δ) * ω m * τ ^ i) :=
            mul_le_mul_of_nonneg_left this hC2
        _ = _ := by ring
    have hD0 : ∀ i, 0 ≤ γ ^ i * (C2 * R (m + i) ^ (k : ℝ) * (Et (m + i) + Et (m + i + 1))) :=
      fun i => mul_nonneg (pow_nonneg hγ0.le i) (mul_nonneg (mul_nonneg hC2
        (Real.rpow_nonneg (hR _).le _)) (add_nonneg (hEt0 _) (hEt0 _)))
    have hgeo := (summable_geometric_of_lt_one hτ0.le hτ1).mul_left
      (C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m))
    have hsD := Summable.of_nonneg_of_le hD0 hterm hgeo
    have hD : ∑' i, γ ^ i * (C2 * R (m + i) ^ (k : ℝ) * (Et (m + i) + Et (m + i + 1))) ≤
        C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * (1 - τ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hτ0.le hτ1, ← tsum_mul_left]
      exact Summable.tsum_le_tsum hterm hsD hgeo
    -- `θ^h ω_h(m+1) ≤ ω_h(m) + Σ_i γ^i C₂ r_{m+i}^k (Ẽ + Ẽ)`
    have hmain : θ ^ h * ωh h (m + 1) ≤ ωh h m +
        ∑' i, γ ^ i * (C2 * R (m + i) ^ (k : ℝ) * (Et (m + i) + Et (m + i + 1))) := by
      simp only [hωh]
      rw [← tsum_mul_left, ← Summable.tsum_add (hsum h m) hsD]
      refine Summable.tsum_le_tsum (fun i => ?_) ((hsum h (m + 1)).mul_left _)
        ((hsum h m).add hsD)
      have h1 := hw h hh (m + i)
      rw [show m + i + 1 = m + 1 + i by omega] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0.le i)
      simp only [hRdef] at h2 ⊢
      rw [show m + 1 + i = m + i + 1 by omega] at h2 ⊢
      nlinarith
    have hθh : 0 < θ ^ h := pow_pos hθ0 h
    have hX0 : 0 ≤ C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * (1 - τ)⁻¹ :=
      mul_nonneg (mul_nonneg hC2 (mul_nonneg (mul_nonneg (mul_nonneg hC1
        (by have := inv_pos.2 hθ0; linarith)) (Real.rpow_nonneg (hR _).le _)) (hω0 m)))
        (inv_nonneg.2 h1τ.le)
    have h3 : ωh h (m + 1) ≤ (θ ^ h)⁻¹ * (ωh h m +
        C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * (1 - τ)⁻¹) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hθh]
      linarith
    have h4 : (θ ^ h)⁻¹ * (C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * (1 - τ)⁻¹) ≤
        C3 * R m ^ (-δ) * ω m := by
      calc _ ≤ θ ^ (-(k : ℝ)) * (C2 * (C1 * (1 + θ⁻¹) * R m ^ (-δ) * ω m) * (1 - τ)⁻¹) :=
            mul_le_mul_of_nonneg_right (hθk h hh) hX0
        _ = _ := by rw [hC3, hτ]; field_simp
    nlinarith
  exact h366

/-- **(3.67)–(3.68)**, on sequences: from (3.66) for nonnegative `ω_h` with
`ω(m) = Σ_{h ≤ k} ω_h(m)`, and the smallness `(k+1) C₃ r₀^{-δ} ≤ 1` of the choice of `H`,
(3.67) `ω(m+1) ≤ (θ^{-k} + θ^{δm}) ω(m)`, so the product is at most `e^{1/(1-θ^δ)} θ^{-km}`
and (3.68) `r_m^{-k} ω(m) ≤ r₀^{-k} e^{1/(1-θ^δ)} ω(0)` along `r_m = r₀ θ^{-m}`. -/
theorem iteration_367_368 {k : ℕ} {θ δ r₀ C3 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ)
    (hr₀ : 0 < r₀) {ωh : ℕ → ℕ → ℝ} (hωh0 : ∀ h m, 0 ≤ ωh h m)
    (h366' : ∀ h ∈ Finset.range (k + 1), ∀ m, ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m +
      C3 * (r₀ / θ ^ m) ^ (-δ) * ∑ h' ∈ Finset.range (k + 1), ωh h' m)
    (hsmall : ((k : ℝ) + 1) * C3 * r₀ ^ (-δ) ≤ 1) :
    ∀ m, (r₀ / θ ^ m) ^ (-(k : ℝ)) * ∑ h ∈ Finset.range (k + 1), ωh h m ≤
      r₀ ^ (-(k : ℝ)) * Real.exp (1 / (1 - θ ^ δ)) * ∑ h ∈ Finset.range (k + 1), ωh h 0 := by
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  set τ := θ ^ δ with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hω
  have hω0 : ∀ m, 0 ≤ ω m := fun m => Finset.sum_nonneg fun h _ => hωh0 h m
  have h366 : ∀ h ∈ Finset.range (k + 1), ∀ m,
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + C3 * R m ^ (-δ) * ω m := h366'
  have hθk : ∀ h ∈ Finset.range (k + 1), (θ ^ h)⁻¹ ≤ θ ^ (-(k : ℝ)) := fun h hh => by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hθ0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le
      (by have := Finset.mem_range.1 hh; have : (h : ℝ) ≤ k := by exact_mod_cast (by omega : h ≤ k)
          linarith)
  have hθk1 : 1 ≤ θ ^ (-(k : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1.le (by simp)
  -- (3.67)
  have hRδ : ∀ m, R m ^ (-δ) = r₀ ^ (-δ) * τ ^ m := fun m => by
    simpa [hRdef, neg_neg] using radius_rpow hθ0 hr₀ (-δ) m
  have h367 : ∀ m, ω (m + 1) ≤ (θ ^ (-(k : ℝ)) + τ ^ m) * ω m := by
    intro m
    have h1 : ω (m + 1) ≤ ∑ h ∈ Finset.range (k + 1),
        (θ ^ (-(k : ℝ)) * ωh h m + C3 * R m ^ (-δ) * ω m) := by
      simp only [hω]
      refine Finset.sum_le_sum fun h hh => (h366 h hh m).trans ?_
      have := mul_le_mul_of_nonneg_right (hθk h hh) (hωh0 h m)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    have h2 : ((k + 1 : ℕ) : ℝ) * (C3 * R m ^ (-δ) * ω m) ≤ τ ^ m * ω m := by
      rw [hRδ]
      have e : ((k + 1 : ℕ) : ℝ) * (C3 * (r₀ ^ (-δ) * τ ^ m) * ω m) =
          (((k : ℝ) + 1) * C3 * r₀ ^ (-δ)) * (τ ^ m * ω m) := by push_cast; ring
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hτ0.le m) (hω0 m)) hsmall
    simp only [hω] at h1 h2 ⊢
    nlinarith
  set κ := θ ^ (-(k : ℝ)) with hκ
  have hgrowth : ∀ m, ω m ≤ κ ^ m * Real.exp (∑ j ∈ Finset.range m, τ ^ j) * ω 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h367 m
      have h2 : κ + τ ^ m ≤ κ * Real.exp (τ ^ m) := by
        have h3 := Real.add_one_le_exp (τ ^ m)
        have h4 : τ ^ m ≤ κ * τ ^ m := le_mul_of_one_le_left (pow_nonneg hτ0.le m) hθk1
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right h2 (hω0 m)
      have h6 := mul_le_mul_of_nonneg_left ih
        (mul_nonneg (zero_le_one.trans hθk1) (Real.exp_pos (τ ^ m)).le)
      rw [Finset.sum_range_succ, Real.exp_add, pow_succ]
      calc ω (m + 1) ≤ _ := h1
        _ ≤ _ := h5
        _ ≤ _ := h6
        _ = _ := by ring
  -- (3.68)
  set S := r₀ ^ (-(k : ℝ)) * Real.exp (1 / (1 - τ)) * ω 0 with hS
  have hS0 : 0 ≤ S :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _) (Real.exp_pos _).le) (hω0 0)
  have h368 : ∀ m, R m ^ (-(k : ℝ)) * ω m ≤ S := by
    intro m
    have hRk : R m ^ (-(k : ℝ)) = r₀ ^ (-(k : ℝ)) * (θ ^ (k : ℝ)) ^ m := by
      simpa [hRdef, neg_neg] using radius_rpow hθ0 hr₀ (-(k : ℝ)) m
    have hκθ : (θ ^ (k : ℝ)) ^ m * κ ^ m = 1 := by
      rw [← mul_pow, hκ, ← Real.rpow_add hθ0, add_neg_cancel, Real.rpow_zero, one_pow]
    have hexp : Real.exp (∑ j ∈ Finset.range m, τ ^ j) ≤ Real.exp (1 / (1 - τ)) := by
      apply Real.exp_le_exp.2
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hτ0.le hτ1
      rw [pow_zero, ← Finset.range_eq_Ico] at h
      exact h
    have hw0 : 0 ≤ R m ^ (-(k : ℝ)) := Real.rpow_nonneg (hR m).le _
    calc R m ^ (-(k : ℝ)) * ω m ≤ R m ^ (-(k : ℝ)) *
          (κ ^ m * Real.exp (∑ j ∈ Finset.range m, τ ^ j) * ω 0) :=
          mul_le_mul_of_nonneg_left (hgrowth m) hw0
      _ = r₀ ^ (-(k : ℝ)) * ((θ ^ (k : ℝ)) ^ m * κ ^ m) *
          Real.exp (∑ j ∈ Finset.range m, τ ^ j) * ω 0 := by rw [hRk]; ring
      _ ≤ r₀ ^ (-(k : ℝ)) * 1 * Real.exp (1 / (1 - τ)) * ω 0 := by
          rw [hκθ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
            (by have := Real.rpow_nonneg hr₀.le (-(k : ℝ)); linarith)) (hω0 0)
      _ = S := by rw [hS]; ring
  exact h368

/-- **(3.69)**, on sequences: from (3.66) for nonnegative `ω_h` (`h < k`) and (3.68)
`r_m^{-k} ω(m) ≤ S`, `r_m^{δ-k} ω_h(m) ≤ r₀^{δ-k} ω_h(0) + C₃ S / (1 - θ^{1-δ})`
along `r_m = r₀ θ^{-m}`. -/
theorem iteration_369 {k : ℕ} (hk : 1 ≤ k) {θ δ r₀ C3 S : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ1 : δ < 1) (hr₀ : 0 < r₀) (hC30 : 0 ≤ C3) (hS0 : 0 ≤ S)
    {ωh : ℕ → ℕ → ℝ} (hωh0 : ∀ h m, 0 ≤ ωh h m)
    (h366' : ∀ h ∈ Finset.range (k + 1), ∀ m, ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m +
      C3 * (r₀ / θ ^ m) ^ (-δ) * ∑ h' ∈ Finset.range (k + 1), ωh h' m)
    (h368' : ∀ m, (r₀ / θ ^ m) ^ (-(k : ℝ)) * ∑ h ∈ Finset.range (k + 1), ωh h m ≤ S) :
    ∀ h < k, ∀ m, (r₀ / θ ^ m) ^ (δ - k) * ωh h m ≤
      r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - θ ^ (1 - δ)) := by
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  have hRadd : ∀ m i, R (m + i) = R m / θ ^ i := fun m i => by
    simp only [hRdef]; rw [pow_add, div_div]
  have hRs : ∀ (s : ℝ) m i, R (m + i) ^ s = R m ^ s * (θ ^ (-s)) ^ i := fun s m i => by
    rw [hRadd]; exact radius_rpow hθ0 (hR m) s i
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hω
  have hω0 : ∀ m, 0 ≤ ω m := fun m => Finset.sum_nonneg fun h _ => hωh0 h m
  have h366 : ∀ h ∈ Finset.range (k + 1), ∀ m,
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + C3 * R m ^ (-δ) * ω m := h366'
  have h368 : ∀ m, R m ^ (-(k : ℝ)) * ω m ≤ S := h368'
  -- (3.69)
  set ρ := θ ^ (1 - δ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hθ0.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  have h369 : ∀ h < k, ∀ m, R m ^ (δ - k) * ωh h m ≤
      r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - ρ) := by
    intro h hhk m
    have hh : h ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    have hD0 : 0 ≤ C3 * S / (1 - ρ) := div_nonneg (mul_nonneg hC30 hS0) (by linarith)
    have hy0 : 0 ≤ r₀ ^ (δ - k) * ωh h 0 := mul_nonneg (Real.rpow_nonneg hr₀.le _) (hωh0 h 0)
    induction m with
    | zero => simp only [hRdef, pow_zero, div_one]; linarith
    | succ m ih =>
      have h1 := h366 h hh m
      have hR1 : R (m + 1) ^ (δ - k) = R m ^ (δ - k) * θ ^ ((k : ℝ) - δ) := by
        rw [hRs (δ - k) m 1, pow_one, neg_sub]
      have hw0 : 0 ≤ R m ^ (δ - k) * θ ^ ((k : ℝ) - δ) :=
        mul_nonneg (Real.rpow_nonneg (hR m).le _) (Real.rpow_nonneg hθ0.le _)
      have h2 := mul_le_mul_of_nonneg_left h1 hw0
      have e1 : θ ^ ((k : ℝ) - δ) * (θ ^ h)⁻¹ = θ ^ ((k : ℝ) - δ - h) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hθ0.le, ← Real.rpow_add hθ0]; congr 1
      have hhk' : (h : ℝ) + 1 ≤ k := by exact_mod_cast hhk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hex : 1 - δ ≤ (k : ℝ) - δ - h := by linarith
      have hle1 : θ ^ ((k : ℝ) - δ - h) ≤ ρ := Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hex
      have hle2 : θ ^ ((k : ℝ) - δ) ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by linarith)
      have e2 : R m ^ (δ - k) * R m ^ (-δ) = R m ^ (-(k : ℝ)) := by
        rw [← Real.rpow_add (hR m)]; congr 1; ring
      have hy : 0 ≤ R m ^ (δ - k) * ωh h m := mul_nonneg (Real.rpow_nonneg (hR m).le _) (hωh0 h m)
      have h3 : R (m + 1) ^ (δ - k) * ωh h (m + 1) ≤
          ρ * (R m ^ (δ - k) * ωh h m) + C3 * S := by
        rw [hR1]
        calc _ ≤ _ := h2
          _ = θ ^ ((k : ℝ) - δ - h) * (R m ^ (δ - k) * ωh h m) +
              θ ^ ((k : ℝ) - δ) * C3 * (R m ^ (-(k : ℝ)) * ω m) := by
              rw [← e1, ← e2]; ring
          _ ≤ ρ * (R m ^ (δ - k) * ωh h m) + 1 * C3 * S := by
              refine add_le_add (mul_le_mul_of_nonneg_right hle1 hy) ?_
              exact mul_le_mul (mul_le_mul_of_nonneg_right hle2 hC30) (h368 m)
                (mul_nonneg (Real.rpow_nonneg (hR m).le _) (hω0 m)) (by positivity)
          _ = _ := by ring
      have h4 : ρ * (r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - ρ)) + C3 * S ≤
          r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - ρ) := by
        have h1ρ' : 1 - ρ ≠ 0 := (by linarith : (0 : ℝ) < 1 - ρ).ne'
        have e : ρ * (C3 * S / (1 - ρ)) + C3 * S = C3 * S / (1 - ρ) := by
          field_simp; ring
        have h5 : ρ * (r₀ ^ (δ - k) * ωh h 0) ≤ r₀ ^ (δ - k) * ωh h 0 :=
          mul_le_of_le_one_left hy0 hρ1.le
        have e2 : ρ * (r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - ρ)) + C3 * S =
            ρ * (r₀ ^ (δ - k) * ωh h 0) + (ρ * (C3 * S / (1 - ρ)) + C3 * S) := by ring
        rw [e2, e]
        linarith
      have h6 := mul_le_mul_of_nonneg_left ih hρ0
      linarith
  exact h369

/-- **(3.64)–(3.69)**, on sequences: Step 3 of the proof of (3.47). Along `r_m = r₀ θ^{-m}`, with
`x_h(j) = ‖(π_h - π_{h-1}) p_j‖_{L̲²(B_{r_j})}` (`h ≤ k`), `Ẽ_k(r_j) = Et j`,
`ω_h(m) = Σ_{j ≥ m} θ^{(k+1+δ)(j-m)} x_h(j)` and `ω(m) = Σ_{h ≤ k} ω_h(m)`: from (3.64)
`Ẽ_k(r_m) ≤ C₁ r_m^{-(k+δ)} ω(m)` and, by (3.62) and (3.63), `θ^h x_h(j+1) ≤ x_h(j) + C₂ r_j^k
(Ẽ_k(r_j) + Ẽ_k(r_{j+1}))`, one gets (3.65) `θ^{k+1+δ} ω(m+1) ≤ ω(m)` (`iteration_365`), (3.66)
`ω_h(m+1) ≤ θ^{-h} ω_h(m) + C₃ r_m^{-δ} ω(m)` (`iteration_366`), and, under the smallness
`(k+1) C₃ r₀^{-δ} ≤ 1` of the choice of `H`, (3.67) `ω(m+1) ≤ (θ^{-k} + θ^{δm}) ω(m)`, (3.68)
`sup_m r_m^{-k} ω(m) < ∞` (`iteration_367_368`) and (3.69) `sup_m r_m^{δ-k} x_h(m) < ∞` for `h < k`
(`iteration_369`). Output: `Ẽ_k(r_m) ≤ K r_m^{-δ}` (by (3.64) and (3.68)) and
`x_h(m) ≤ K r_m^{k-δ}` for `h < k`. -/
theorem iteration_361_369 {k : ℕ} (hk : 1 ≤ k) {θ δ r₀ C1 C2 B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr₀ : 0 < r₀) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {x : ℕ → ℕ → ℝ} {Et : ℕ → ℝ} (hx0 : ∀ h j, 0 ≤ x h j)
    (hxB : ∀ h j, x h j ≤ B * (r₀ / θ ^ j) ^ ((k : ℝ) + 1)) (hEt0 : ∀ j, 0 ≤ Et j)
    (h364 : ∀ j, Et j ≤ C1 * (r₀ / θ ^ j) ^ (-((k : ℝ) + δ)) *
      ∑ h ∈ Finset.range (k + 1), ∑' i, (θ ^ ((k : ℝ) + 1 + δ)) ^ i * x h (j + i))
    (hw : ∀ h ∈ Finset.range (k + 1), ∀ j, θ ^ h * x h (j + 1) ≤
      x h j + C2 * (r₀ / θ ^ j) ^ (k : ℝ) * (Et j + Et (j + 1)))
    (hsmall : ((k : ℝ) + 1) * (θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ)) *
      r₀ ^ (-δ) ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ m, Et m ≤ K * (r₀ / θ ^ m) ^ (-δ) ∧
      ∀ h < k, x h m ≤ K * (r₀ / θ ^ m) ^ ((k : ℝ) - δ) := by
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  set R : ℕ → ℝ := fun m => r₀ / θ ^ m with hRdef
  have hR : ∀ m, 0 < R m := fun m => div_pos hr₀ (pow_pos hθ0 m)
  set γ := θ ^ ((k : ℝ) + 1 + δ) with hγ
  set τ := θ ^ δ with hτ
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hθ0 _
  have hτ1 : τ < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  -- the sums `ω_h(m)`, (3.65)
  set ωh : ℕ → ℕ → ℝ := fun h m => ∑' i, γ ^ i * x h (m + i) with hωh
  have hωh0 : ∀ h m, 0 ≤ ωh h m := fun h m =>
    tsum_nonneg fun i => mul_nonneg (pow_nonneg hγ0.le i) (hx0 _ _)
  have hxle : ∀ h m, x h m ≤ ωh h m := (iteration_365 hθ0 hθ1 hδ0 hr₀ hx0 hxB).2.2.1
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hω
  have hω0 : ∀ m, 0 ≤ ω m := fun m => Finset.sum_nonneg fun h _ => hωh0 h m
  -- (3.66)
  set C3 := θ ^ (-(k : ℝ)) * C1 * C2 * (1 + θ⁻¹) / (1 - θ ^ δ) with hC3
  have hθk1 : 1 ≤ θ ^ (-(k : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1.le (by simp)
  have h1τ : 0 < 1 - τ := by linarith
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC1) hC2)
      (by have := inv_pos.2 hθ0; linarith)) h1τ.le
  have h366 : ∀ h ∈ Finset.range (k + 1), ∀ m,
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + C3 * R m ^ (-δ) * ω m :=
    iteration_366 hθ0 hθ1 hδ0 hr₀ hC1 hC2 hx0 hxB hEt0 h364 hw
  -- (3.67)–(3.68)
  set S := r₀ ^ (-(k : ℝ)) * Real.exp (1 / (1 - τ)) * ω 0 with hS
  have hS0 : 0 ≤ S :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _) (Real.exp_pos _).le) (hω0 0)
  have h368 : ∀ m, R m ^ (-(k : ℝ)) * ω m ≤ S :=
    iteration_367_368 hθ0 hθ1 hδ0 hr₀ hωh0 h366 hsmall
  -- (3.69)
  set ρ := θ ^ (1 - δ) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  have h369 : ∀ h < k, ∀ m, R m ^ (δ - k) * ωh h m ≤
      r₀ ^ (δ - k) * ωh h 0 + C3 * S / (1 - ρ) :=
    iteration_369 hk hθ0 hθ1 hδ1 hr₀ hC30 hS0 hωh0 h366 h368
  -- the constant
  set Y := ∑ h ∈ Finset.range k, r₀ ^ (δ - k) * ωh h 0 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun h _ =>
    mul_nonneg (Real.rpow_nonneg hr₀.le _) (hωh0 h 0)
  have hD0 : 0 ≤ C3 * S / (1 - ρ) := div_nonneg (mul_nonneg hC30 hS0) (by linarith)
  refine ⟨C1 * S + Y + C3 * S / (1 - ρ), by positivity, fun m => ⟨?_, fun h hhk => ?_⟩⟩
  · have h1 := h364 m
    have e : R m ^ (-((k : ℝ) + δ)) = R m ^ (-(k : ℝ)) * R m ^ (-δ) := by
      rw [← Real.rpow_add (hR m)]; congr 1; ring
    have hRδ0 : 0 ≤ R m ^ (-δ) := Real.rpow_nonneg (hR m).le _
    calc Et m ≤ C1 * R m ^ (-((k : ℝ) + δ)) * ω m := h1
      _ = C1 * R m ^ (-δ) * (R m ^ (-(k : ℝ)) * ω m) := by rw [e]; ring
      _ ≤ C1 * R m ^ (-δ) * S := mul_le_mul_of_nonneg_left (h368 m) (mul_nonneg hC1 hRδ0)
      _ ≤ (C1 * S + Y + C3 * S / (1 - ρ)) * R m ^ (-δ) := by nlinarith
  · have h1 := hxle h m
    have h2 := h369 h hhk m
    have hYh : r₀ ^ (δ - k) * ωh h 0 ≤ Y :=
      Finset.single_le_sum (f := fun h => r₀ ^ (δ - k) * ωh h 0)
        (fun h _ => mul_nonneg (Real.rpow_nonneg hr₀.le _) (hωh0 h 0)) (Finset.mem_range.2 hhk)
    have e : ωh h m = R m ^ ((k : ℝ) - δ) * (R m ^ (δ - k) * ωh h m) := by
      rw [← mul_assoc, ← Real.rpow_add (hR m), show (k : ℝ) - δ + (δ - k) = 0 by ring,
        Real.rpow_zero, one_mul]
    have hRk0 : 0 ≤ R m ^ ((k : ℝ) - δ) := Real.rpow_nonneg (hR m).le _
    calc x h m ≤ ωh h m := h1
      _ = _ := e
      _ ≤ R m ^ ((k : ℝ) - δ) * (Y + C3 * S / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hRk0
      _ ≤ R m ^ ((k : ℝ) - δ) * (C1 * S + Y + C3 * S / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hC1 hS0]) hRk0
      _ = _ := mul_comm _ _

variable {d : ℕ}

theorem abs_scalarRms_sub_le {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    |scalarRms volume U f - scalarRms volume U g| ≤ scalarRms volume U (fun x => f x - g x) := by
  have h1 := scalarRms_le_add_of_sub hf hg
  have h2 := scalarRms_le_add_of_sub hg hf
  have e : scalarRms volume U (fun x => g x - f x) = scalarRms volume U (fun x => f x - g x) := by
    have h := scalarRms_const_mul U (fun x => f x - g x) (-1)
    rw [abs_neg, abs_one, one_mul] at h
    rw [← h]
    congr 1
    funext x
    show g x - f x = -1 * (f x - g x)
    ring
  rw [e] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem scalarRms_ball_homogeneousComponent (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) {r : ℝ}
    (hr : 0 < r) :
    scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) =
      r ^ m * scalarRms volume (ball 0 1)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := by
  have h := scalarRms_ball_homogeneous
    (q := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q))
    (fun t _ x => PDE.eval_smul_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous m Q) t x) (r := 1) hr
  rwa [mul_one] at h

theorem scalarRms_dot_ball (v : Vec d) {r : ℝ} (hr : 0 < r) :
    scalarRms volume (ball 0 r) (fun x => dot v x) =
      r * scalarRms volume (ball 0 1) (fun x => dot v x) := by
  have h := scalarRms_ball_homogeneous (q := fun x => dot v x)
    (fun t _ x => dot_smul_right_pow v x t) (r := 1) hr
  rwa [mul_one, pow_one] at h

/-- From the radii `r_j = r₀ θ^{-j}` to every radius `r ≥ r₀`. -/
theorem scalarRms_le_of_radii {θ r₀ M σ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀)
    (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : Vec d → ℝ}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)))
    (h : ∀ j : ℕ, scalarRms volume (ball 0 (r₀ / θ ^ j)) f ≤ M * (r₀ / θ ^ j) ^ σ) {r : ℝ}
    (hr : r₀ ≤ r) :
    scalarRms volume (ball 0 r) f ≤ Real.sqrt ((θ⁻¹) ^ d) * M * θ ^ (-σ) * r ^ σ := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hex : ∃ j : ℕ, r ≤ r₀ / θ ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / r₀) ((one_lt_inv₀ hθ0).2 hθ1)
    refine ⟨j, ?_⟩
    rw [inv_pow, div_lt_iff₀ hr₀, ← div_eq_inv_mul] at hj
    exact hj.le
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hj1 : r ≤ r₀ / θ ^ j := by rw [hjdef]; exact Nat.find_spec hex
  have hj2 : r₀ / θ ^ j ≤ r / θ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, div_one, le_div_iff₀ hθ0]
      nlinarith
    · have hmin := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
      push Not at hmin
      have e : r₀ / θ ^ j = r₀ / θ ^ (j - 1) / θ := by
        rw [div_div, ← pow_succ, Nat.sub_add_cancel hpos]
      rw [e]
      exact div_le_div_of_nonneg_right hmin.le hθ0.le
  have hrj : 0 < r₀ / θ ^ j := div_pos hr₀ (pow_pos hθ0 j)
  have h1 := scalarRms_ball_le hr0 hj1 (hf _ hrj)
  have hratio : Real.sqrt ((r₀ / θ ^ j / r) ^ d) ≤ Real.sqrt ((θ⁻¹) ^ d) := by
    refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ?_ d)
    rw [div_le_iff₀ hr0]
    calc r₀ / θ ^ j ≤ r / θ := hj2
      _ = θ⁻¹ * r := by rw [div_eq_inv_mul]
  have hpow : (r₀ / θ ^ j) ^ σ ≤ θ ^ (-σ) * r ^ σ := by
    calc (r₀ / θ ^ j) ^ σ ≤ (r / θ) ^ σ := Real.rpow_le_rpow hrj.le hj2 hσ
      _ = θ ^ (-σ) * r ^ σ := by
        rw [Real.div_rpow hr0.le hθ0.le, Real.rpow_neg hθ0.le, div_eq_inv_mul]
  calc scalarRms volume (ball 0 r) f
      ≤ Real.sqrt ((r₀ / θ ^ j / r) ^ d) * scalarRms volume (ball 0 (r₀ / θ ^ j)) f := h1
    _ ≤ Real.sqrt ((θ⁻¹) ^ d) * (M * (θ ^ (-σ) * r ^ σ)) :=
        mul_le_mul hratio ((h j).trans (mul_le_mul_of_nonneg_left hpow hM)) (scalarRms_nonneg _ _)
          (Real.sqrt_nonneg _)
    _ = _ := by ring

end QSH
