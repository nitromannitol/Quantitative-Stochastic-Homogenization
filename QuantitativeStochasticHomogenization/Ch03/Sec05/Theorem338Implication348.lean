import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication348Steps

/-!
# The implication (3.48) on half balls, for zero data (plan row H12a)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, AKM 7962-7966: the proof "follows
closely that of Theorem 3.8"), the step (3.48) of the proof of Theorem 3.8 (AKM 6518-6623), on the
half balls `E_r = B_r ∩ H_e`, deterministic, for one coefficient field `a`, as `implication_348`
(Ch03/Sec03/Implication348.lean): from (3.146)⁰ (the flatness over `Ā_k⁰` on both sides, as
`HalfSpaceFlat0.H50_zeroTrace_halfSpace` gives above a random scale), `(i)_k` and `(ii)_k` on half
balls (`(ii)_k` in the form G9: the solution has the trace of `p`), every solution `u` in `E_R`
with zero trace on `B_R ∩ ∂H_e`, `R ⩾ r₀`, has some `φ ∈ A_k(H_e)` with zero trace and
`‖u − φ‖_{L̲²(E_r)} ⩽ C (r/R)^{k+1−δ/2} ‖u‖_{L̲²(E_R)}` for `r ∈ [r₀, R]`: the form of
`HalfSpace346.HalfStatementIIIPrime`. The steps, their order and the constants are those of the
model:
* the near-minimizers `p_{j−1}` along the radii `θ^j R` are taken in `Ā_k⁰`, a linear subspace of
  `Ā_k` (`HalfSpaceFlat0.zeroTraceHarmonicPolys`, `zeroTraceHarmonicPolys_le`) closed under the
  near-minimizer selection: the infimum of the flatness over `Ā_k⁰` is attained in `Ā_k⁰`
  (`HalfSpaceFlat0.exists_eq_zeroTraceFlatness`, an argmin on the finite-dimensional space; ruling
  qa-358r G9d, condition 2);
* `(ii)_k` gives `φ_{j−1}` with the trace of `p_{j−1}`, i.e. `0`
  (`isSolutionHalfBall_zero_of_mem_zeroTraceHarmonicPolys`), so every `u_j = u − ∑ φ_m` has zero
  trace and (3.146)⁰ applies to it (`exists_correction_step_halfSpace`,
  `exists_correction_iteration_halfSpace`, `estimate_3_73_halfSpace`);
* every element of `A_k(H_e)` grows like `(s/t)^k` above `r₀`, by `(i)_k` and (3.27) on half balls
  (`scalarRms_growth_of_near_halfSpaceHarmonic`, from `HalfSpace346.growth_halfSpaceHarmonicSpace`);
* the dyadic sum and `φ := φ_{r₀}` conclude (`scalarRms_dyadic_step_halfSpace`,
  `scalarRms_dyadic_sum_halfSpace`, `scalarRms_sub_fixed_le_halfSpace`).
The pure real inequalities of the model are reused (`pow_mul_rpow_le_rpow`,
`div_pow_mul_div_rpow`, `four_thirds_le_two_rpow`, `scalarRms_le_add_of_sub`); the comparison of
balls `‖f‖_{L̲²(B_s)} ⩽ (r/s)^{d/2} ‖f‖_{L̲²(B_r)}` is `scalarRms_halfBall_dir_le` (so the constant
`θ^{−d/2}` is written `(1/θ)^{d/2}`).

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace348

open HalfSpace346 HalfSpaceFlat0

variable {n : ℕ} {Λ : ℝ}

/-! ## The end of the proof: one correction for all radii -/

section Dyadic

variable {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ} {r₀ R K G γ U : ℝ}
  {u : Vec (n + 1) → ℝ} {φ : ℝ → Vec (n + 1) → ℝ}

/-- One dyadic step on half balls (as `scalarRms_dyadic_step`, AKM 6587-6590): if `φ_r`
satisfies (3.73) on `E_r` for `r ∈ [r₀, R]`, then
`‖φ_{2ρ} − φ_ρ‖_{L̲²(E_ρ)} ⩽ K (1 + 2^{d/2} 2^{k+1}) (ρ/R)^{k+γ} U` for `ρ ⩾ r₀`, `2ρ ⩽ R`. -/
theorem scalarRms_dyadic_step_halfSpace (he : euclideanNorm e = 1) (hR : 0 < R) (hK : 0 ≤ K)
    (hγ1 : γ ≤ 1) (hU : 0 ≤ U)
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (hφ : ∀ r, φ r ∈ halfSpaceGrowthSpace a e k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ r x) ≤
        K * (r / R) ^ ((k : ℝ) + γ) * U)
    {ρ : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ ≤ ρ) (h2ρ : 2 * ρ ≤ R) :
    scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => φ (2 * ρ) x - φ ρ x) ≤
      K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)) * (ρ / R) ^ ((k : ℝ) + γ) * U := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr₀ hρ
  have hρ2 : ρ ≤ 2 * ρ := by linarith
  have hmφ : ∀ r t, 0 < t →
      MemLp (φ r) 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
    fun r t ht => memLp_of_mem_halfSpaceGrowthSpace (hφ r) ht
  have hfe : (fun x => φ (2 * ρ) x - φ ρ x) =
      fun x => (u x - φ ρ x) - (u x - φ (2 * ρ) x) := by funext x; ring
  rw [hfe]
  have h1 := scalarRms_sub_le (f := fun x => u x - φ ρ x) (g := fun x => u x - φ (2 * ρ) x)
    ((memLp_halfBall_mono hu (hρ2.trans h2ρ)).sub (hmφ ρ ρ hρ0))
    ((memLp_halfBall_mono hu (hρ2.trans h2ρ)).sub (hmφ (2 * ρ) ρ hρ0))
  have h2 := scalarRms_halfBall_dir_le he hρ0 hρ2 (f := fun x => u x - φ (2 * ρ) x)
    ((memLp_halfBall_mono hu h2ρ).sub (hmφ (2 * ρ) _ (by linarith))).integrable_sq
  rw [show 2 * ρ / ρ = 2 by field_simp] at h2
  have h3 := h73 (2 * ρ) (hρ.trans hρ2) h2ρ
  have h4 := h73 ρ hρ (hρ2.trans h2ρ)
  have hx : 0 ≤ ρ / R := by positivity
  have h5 : (2 * ρ / R) ^ ((k : ℝ) + γ) ≤ 2 ^ (k + 1) * (ρ / R) ^ ((k : ℝ) + γ) := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) hx]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (k : ℝ) + γ ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have hsq : 0 ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  calc _ ≤ _ := h1
    _ ≤ K * (ρ / R) ^ ((k : ℝ) + γ) * U +
          2 ^ (((n + 1 : ℕ) : ℝ) / 2) * (K * (2 ^ (k + 1) * (ρ / R) ^ ((k : ℝ) + γ)) * U) := by
        refine add_le_add h4 (h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hsq))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hK) hU
    _ = _ := by ring

/-- The dyadic sum on half balls (as `scalarRms_dyadic_sum`, AKM 6591-6605): with the growth of
the elements of `A_k(H_e)`, `‖φ_{2^m r₀} − φ_{r₀}‖_{L̲²(E_s)} ⩽
3 G K (1 + 2^{d/2} 2^{k+1}) (2^m r₀/s)^γ (s/R)^{k+γ} U` for `2^m r₀ ⩽ s ⩽ R`. -/
theorem scalarRms_dyadic_sum_halfSpace (he : euclideanNorm e = 1) (hR : 0 < R) (hK : 0 ≤ K)
    (hG : 0 ≤ G) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ ≤ 1) (hU : 0 ≤ U)
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (hφ : ∀ r, φ r ∈ halfSpaceGrowthSpace a e k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ r x) ≤
        K * (r / R) ^ ((k : ℝ) + γ) * U)
    (hgrow : ∀ ψ ∈ halfSpaceGrowthSpace a e k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s ∩ halfSpace e) ψ ≤
        G * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) ψ)
    (hr₀ : 0 < r₀) {s : ℝ} (hsR : s ≤ R) :
    ∀ m : ℕ, 2 ^ m * r₀ ≤ s →
      scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ (2 ^ m * r₀) x - φ r₀ x) ≤
        3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) *
          (2 ^ m * r₀ / s) ^ γ * (s / R) ^ ((k : ℝ) + γ) * U := by
  have hmφ : ∀ r t, 0 < t →
      MemLp (φ r) 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
    fun r t ht => memLp_of_mem_halfSpaceGrowthSpace (hφ r) ht
  have hA : 0 ≤ K * (1 + (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)) := by positivity
  intro m
  induction m with
  | zero =>
    intro h0
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h0
    have hfe : (fun x => φ (2 ^ 0 * r₀) x - φ r₀ x) = fun x => (0 : ℝ) * φ r₀ x := by
      funext x; simp
    rw [hfe, scalarRms_const_mul, abs_zero, zero_mul]
    positivity
  | succ m ih =>
    intro hns
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ m * r₀ := ⟨_, rfl⟩
    have h2n : (2 : ℝ) ^ (m + 1) * r₀ = 2 * ρ := by rw [hρ, pow_succ]; ring
    rw [h2n] at hns ⊢
    rw [← hρ] at ih
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hr₀ρ : r₀ ≤ ρ := by
      rw [hρ]; exact le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
    have hs0 : 0 < s := by linarith
    have hρs : ρ ≤ s := by linarith
    have ih' := ih hρs
    have hfe : (fun x => φ (2 * ρ) x - φ r₀ x) =
        fun x => (φ (2 * ρ) x - φ ρ x) + (φ ρ x - φ r₀ x) := by funext x; ring
    rw [hfe]
    have h1 := scalarRms_add_le (f := fun x => φ (2 * ρ) x - φ ρ x)
      (g := fun x => φ ρ x - φ r₀ x) ((hmφ _ s hs0).sub (hmφ ρ s hs0))
      ((hmφ ρ s hs0).sub (hmφ r₀ s hs0))
    have h2 := hgrow _ (sub_mem_halfSpaceGrowthSpace (hφ (2 * ρ)) (hφ ρ)) ρ s hr₀ρ hρs
    have h3 := scalarRms_dyadic_step_halfSpace he hR hK hγ1 hU hu hφ h73 hr₀ hr₀ρ
      (hns.trans hsR)
    have hid := div_pow_mul_div_rpow (γ := γ) k hρ0 hs0 hR
    have h43 := four_thirds_le_two_rpow hγ0
    have h2x : (2 * ρ / s) ^ γ = 2 ^ γ * (ρ / s) ^ γ := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [h2x]
    have hxγ : 0 ≤ (ρ / s) ^ γ := by positivity
    have hy : 0 ≤ (s / R) ^ ((k : ℝ) + γ) := by positivity
    have hstep : scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ (2 * ρ) x - φ ρ x) ≤
        G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
          (s / R) ^ ((k : ℝ) + γ) * U := by
      calc _ ≤ _ := h2
        _ ≤ G * (s / ρ) ^ k * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)) *
              (ρ / R) ^ ((k : ℝ) + γ) * U) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) *
              ((s / ρ) ^ k * (ρ / R) ^ ((k : ℝ) + γ)) * U := by ring
        _ = _ := by rw [hid]; ring
    have hP : 0 ≤ G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
        (s / R) ^ ((k : ℝ) + γ) * U := by positivity
    calc _ ≤ _ := h1
      _ ≤ G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U +
          3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U := add_le_add hstep ih'
      _ = 4 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) * (ρ / s) ^ γ *
            (s / R) ^ ((k : ℝ) + γ) * U) := by ring
      _ ≤ 3 * 2 ^ γ * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) *
            (ρ / s) ^ γ * (s / R) ^ ((k : ℝ) + γ) * U) :=
          mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by ring

/-- **The end of the proof of (3.48) on half balls** (as `scalarRms_sub_fixed_le`,
AKM 6584-6618): if `φ_r ∈ A_k(H_e)` satisfies (3.73) on `E_r` for every `r ∈ [r₀, R]` and every
element of `A_k(H_e)` grows like `(s/t)^k` above `r₀`, then `φ := φ_{r₀}` satisfies
`‖u − φ‖_{L̲²(E_r)} ⩽ K M (r/R)^{k+γ} U` for every `r ∈ [r₀, R]`. Filled gap of the model (the
book sums over dyadic radii only): a radius `r` between `ρ = 2^m r₀` and `2ρ` is compared with `ρ`
by the growth. -/
theorem scalarRms_sub_fixed_le_halfSpace (he : euclideanNorm e = 1) (hR₀ : r₀ ≤ R)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ ≤ 1) (hU : 0 ≤ U)
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (hφ : ∀ r, φ r ∈ halfSpaceGrowthSpace a e k)
    (h73 : ∀ r, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ r x) ≤
        K * (r / R) ^ ((k : ℝ) + γ) * U)
    (hgrow : ∀ ψ ∈ halfSpaceGrowthSpace a e k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s ∩ halfSpace e) ψ ≤
        G * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) ψ)
    (hr₀ : 0 < r₀) {r : ℝ} (hr : r₀ ≤ r) (hrR : r ≤ R) :
    scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ r₀ x) ≤
      K * (1 + G * 2 ^ k * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) +
        3 * G * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1))) *
          (r / R) ^ ((k : ℝ) + γ) * U := by
  have hR : 0 < R := lt_of_lt_of_le hr₀ hR₀
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hmu := memLp_halfBall_mono hu hrR
  have hmφ : ∀ r' t, 0 < t →
      MemLp (φ r') 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
    fun r' t ht => memLp_of_mem_halfSpaceGrowthSpace (hφ r') ht
  -- the dyadic radius `ρ = 2^m r₀ ≤ r < 2ρ`
  have hex : ∃ m : ℕ, r < 2 ^ (m + 1) * r₀ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / r₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hr₀] at hm
    have : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    nlinarith
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hnspec : r < 2 ^ (m + 1) * r₀ := by rw [hm]; exact Nat.find_spec hex
  have hnlow : 2 ^ m * r₀ ≤ r := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hr
    · have h := Nat.find_min hex (show m - 1 < Nat.find hex by rw [← hm]; omega)
      rw [not_lt, show m - 1 + 1 = m by omega] at h
      exact h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ m * r₀ := ⟨_, rfl⟩
  rw [← hρ] at hnlow
  have hr2ρ : r ≤ 2 * ρ := by rw [hρ, ← mul_assoc, ← pow_succ']; exact hnspec.le
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hr₀ρ : r₀ ≤ ρ := by
    rw [hρ]; exact le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
  have hρR : ρ ≤ R := hnlow.trans hrR
  have hsq : 0 ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hy : 0 ≤ (r / R) ^ ((k : ℝ) + γ) := by positivity
  have hyρ : (ρ / R) ^ ((k : ℝ) + γ) ≤ (r / R) ^ ((k : ℝ) + γ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hnlow hR.le) (by positivity)
  -- `u - φ_{r₀} = (u - φ_r) + (φ_r - φ_ρ) + (φ_ρ - φ_{r₀})`
  have hfe : (fun x => u x - φ r₀ x) =
      fun x => ((u x - φ r x) + (φ r x - φ ρ x)) + (φ ρ x - φ r₀ x) := by funext x; ring
  rw [hfe]
  have hT1 := h73 r hr hrR
  -- the comparison of `φ_r` and `φ_ρ`
  have hT2 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ r x - φ ρ x) ≤
      G * 2 ^ k * (K * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1)) * (r / R) ^ ((k : ℝ) + γ) * U := by
    have hg := hgrow _ (sub_mem_halfSpaceGrowthSpace (hφ r) (hφ ρ)) ρ r hr₀ρ hnlow
    have hrρ : (r / ρ) ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ0).2 (by linarith)) k
    have e2 : (fun x => φ r x - φ ρ x) = fun x => (u x - φ ρ x) - (u x - φ r x) := by
      funext x; ring
    have hmuρ := memLp_halfBall_mono hu hρR
    have hb1 : scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => φ r x - φ ρ x) ≤
        scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - φ ρ x) +
          scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - φ r x) := by
      rw [e2]
      exact scalarRms_sub_le (f := fun x => u x - φ ρ x) (g := fun x => u x - φ r x)
        (hmuρ.sub (hmφ ρ ρ hρ0)) (hmuρ.sub (hmφ r ρ hρ0))
    have hb2 := scalarRms_halfBall_dir_le he hρ0 hnlow (hmu.sub (hmφ r r hr0)).integrable_sq
    have hsq2 : (r / ρ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hρ0).2 (by linarith)) (by positivity)
    have hbρ : scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => φ r x - φ ρ x) ≤
        K * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) * (r / R) ^ ((k : ℝ) + γ) * U := by
      have h4 := h73 ρ hr₀ρ hρR
      calc _ ≤ _ := hb1
        _ ≤ K * (r / R) ^ ((k : ℝ) + γ) * U +
              2 ^ (((n + 1 : ℕ) : ℝ) / 2) * (K * (r / R) ^ ((k : ℝ) + γ) * U) := by
            refine add_le_add (h4.trans ?_) (hb2.trans ?_)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyρ hK) hU
            · exact mul_le_mul hsq2 hT1 (scalarRms_nonneg _ _) hsq
        _ = _ := by ring
    calc _ ≤ _ := hg
      _ ≤ G * 2 ^ k * (K * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) * (r / R) ^ ((k : ℝ) + γ) * U) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrρ hG) hbρ (scalarRms_nonneg _ _)
            (by positivity)
      _ = _ := by ring
  -- the dyadic sum from `r₀` to `ρ`, on `E_r`
  have hT3 : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ ρ x - φ r₀ x) ≤
      3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) *
        (r / R) ^ ((k : ℝ) + γ) * U := by
    have h := scalarRms_dyadic_sum_halfSpace he hR hK hG hγ0 hγ1 hU hu hφ h73 hgrow hr₀ hrR m
      (by rw [← hρ]; exact hnlow)
    rw [← hρ] at h
    have hx1 : (ρ / r) ^ γ ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr0).2 hnlow) (by linarith)
    refine h.trans ?_
    have : 0 ≤ 3 * (G * (K * (1 + (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) := by
      positivity
    calc 3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) * (ρ / r) ^ γ *
          (r / R) ^ ((k : ℝ) + γ) * U
        ≤ 3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) * 1 *
          (r / R) ^ ((k : ℝ) + γ) * U := by gcongr
      _ = _ := by ring
  have hm1 : MemLp (fun x => u x - φ r x) 2
      (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) := hmu.sub (hmφ r r hr0)
  have hm2 : MemLp (fun x => φ r x - φ ρ x) 2
      (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
    (hmφ r r hr0).sub (hmφ ρ r hr0)
  have hm3 : MemLp (fun x => φ ρ x - φ r₀ x) 2
      (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
    (hmφ ρ r hr0).sub (hmφ r₀ r hr0)
  calc _ ≤ _ := scalarRms_add_le (hm1.add hm2) hm3
    _ ≤ (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ r x) +
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ r x - φ ρ x)) +
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => φ ρ x - φ r₀ x) :=
        add_le_add (scalarRms_add_le hm1 hm2) le_rfl
    _ ≤ (K * (r / R) ^ ((k : ℝ) + γ) * U +
          G * 2 ^ k * (K * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1)) * (r / R) ^ ((k : ℝ) + γ) * U) +
        3 * (G * (K * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)))) *
          (r / R) ^ ((k : ℝ) + γ) * U :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = _ := by ring

end Dyadic

/-- **The implication (3.48) on half balls, for zero data** (as `implication_348`), deterministic:
for one coefficient field `a`, (3.146)⁰ above the scale `r₀` (the flatness over `Ā_k⁰` on both
sides), `(i)_k` and `(ii)_k` on half balls above `r₀` (`(ii)_k` for `p ∈ Ā_k⁰`, with a solution
having the trace of `p`: the form G9), and `r₀` large, give `(iii')_k` on half balls: every
solution `u` in `E_R` with `u = 0` on `B_R ∩ ∂H_e`, `R ⩾ r₀`, has some `φ ∈ A_k(H_e)` with
`φ = 0` on `∂H_e` and `‖u − φ‖_{L̲²(E_r)} ⩽ C (r/R)^{k+1−δ/2} ‖u‖_{L̲²(E_R)}` for every
`r ∈ [r₀, R]`, with `C(θ, δ, k, d, Λ)` (the form of `HalfSpace346.HalfStatementIIIPrime`).
The proof is the model's (AKM 6545-6618): (3.73) at every radius (`estimate_3_73_halfSpace`),
with the near-minimizers taken in `Ā_k⁰`, a linear subspace of `Ā_k` closed under the
near-minimizer selection (`exists_eq_zeroTraceFlatness`; ruling qa-358r G9d, condition 2); the
growth of every element of `A_k(H_e)` by `(i)_k` and (3.27) on half balls
(`scalarRms_growth_of_near_halfSpaceHarmonic`); the dyadic sum and `φ := φ_{r₀}`
(`scalarRms_sub_fixed_le_halfSpace`). As in the model, the selected `p_{j−1}` is bounded in
`L̲²(E_{θ^{j+1} R})` by `((1/θ)^{d/2} + 1) ‖u_j‖_{L̲²(E_{θ^j R})}`
(in place of the book's `L^∞` bound, of which only this consequence is used).

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1. -/
theorem implication_348_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1)),
      HomogenizedMatrixBounds A Λ → ∀ e : Vec (n + 1), euclideanNorm e = 1 →
      ∀ r₀ θ δ C₅₀ C₁ C₂ : ℝ, 0 < r₀ → 0 < θ → θ < 1 → 0 < δ → δ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsSolutionHalfBall a e r (fun _ => 0) v →
        zeroTraceFlatness A e k v (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * zeroTraceFlatness A e k v r +
            C₅₀ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) v) →
      (∀ φ ∈ halfSpaceGrowthSpace a e k, ∃ p ∈ halfSpaceHarmonicSpace A e k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₁ * s ^ (-δ) * scalarRms volume (ball 0 s ∩ halfSpace e) p) →
      (∀ p ∈ zeroTraceHarmonicPolys A e k, ∃ φ ∈ halfSpaceGrowthSpace a e k,
        (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R p φ) ∧ ∀ s : ℝ, r₀ ≤ s →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => φ x - p x) ≤
            C₂ * s ^ (-δ) * scalarRms volume (ball 0 s ∩ halfSpace e) p) →
      C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) ≤
        1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ R : ℝ, r₀ ≤ R → ∀ u, IsSolutionHalfBall a e R (fun _ => 0) u →
        ∃ φ ∈ halfSpaceGrowthSpace a e k,
          (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun _ => 0) φ) ∧
          ∀ r : ℝ, r₀ ≤ r → r ≤ R →
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x) ≤
              ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) +
                Cg * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ ^ (1 - δ / 2))) *
                θ ^ (-((k : ℝ) + 1 - δ / 2)) * (r / R) ^ ((k : ℝ) + 1 - δ / 2) *
                scalarRms volume (ball 0 R ∩ halfSpace e) u := by
  obtain ⟨G, hG, hgrowth⟩ := scalarRms_growth_of_near_halfSpaceHarmonic hd hΛ k
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + G * 2 ^ k * (2 ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) +
      3 * G * (1 + 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (k + 1)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨M, hM0, ?_⟩
  intro a A hA e he r₀ θ δ C₅₀ C₁ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₁ hC₂ H50 Hi Hii hs50 hs2 hs1 R hR u hu
  -- (3.73) at every radius `r ∈ [r₀, R]`: the elements `φ_r`
  have h73 : ∀ r : ℝ, ∃ φ ∈ zeroTraceGrowthSpace a e k, r₀ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x) ≤
        (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * θ ^ (-((k : ℝ) + 1 - δ / 2)) *
          (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) u :=
    fun r => by
      by_cases h : r₀ ≤ r ∧ r ≤ R
      · obtain ⟨φ, hφ, hb⟩ :=
          estimate_3_73_halfSpace he k hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hR hu h.1 h.2
        exact ⟨φ, hφ, fun _ _ => hb⟩
      · exact ⟨_, zero_mem_zeroTraceGrowthSpace a e k, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose φ hφ hφb using h73
  -- the growth of every element of `A_k(H_e)`, from `(i)_k` and (3.27)
  have hgrow : ∀ ψ ∈ halfSpaceGrowthSpace a e k, ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (ball 0 s ∩ halfSpace e) ψ ≤
        G * (s / t) ^ k * scalarRms volume (ball 0 t ∩ halfSpace e) ψ := fun ψ hψ => by
    obtain ⟨p, hp, hpb⟩ := Hi ψ hψ
    exact hgrowth A hA e he r₀ C₁ δ hr₀ hC₁ hδ.le hs1 p hp ψ
      (fun t ht => memLp_of_mem_halfSpaceGrowthSpace hψ ht) hpb
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - δ / 2 := ⟨_, rfl⟩
  have hβγ : (k : ℝ) + 1 - δ / 2 = k + γ := by rw [hγ]; ring
  rw [hβγ] at hφb ⊢
  rw [← hγ]
  have hκ : 0 ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hK : 0 ≤ (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * θ ^ (-((k : ℝ) + γ)) := by positivity
  refine ⟨φ r₀, (hφ r₀).1, (hφ r₀).2, fun r hr hrR => ?_⟩
  have h := scalarRms_sub_fixed_le_halfSpace he hR hK hG (by rw [hγ]; linarith)
    (by rw [hγ]; linarith) (scalarRms_nonneg _ _) (memLp_of_isSolutionHalfBall hu)
    (fun r => (hφ r).1) hφb hgrow hr₀ hr hrR
  rw [← hM] at h
  refine h.trans ?_
  have hρ1 : θ ^ γ < 1 := Real.rpow_lt_one hθ0.le hθ1 (by rw [hγ]; linarith)
  have hcmp : (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * M ≤
      (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) +
        M * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ ^ γ) := by
    have h1 : M * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) ≤
        M * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ ^ γ) :=
      le_div_self (by positivity) (by linarith) (by linarith [Real.rpow_pos_of_pos hθ0 γ])
    nlinarith
  have hX : 0 ≤ θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
      scalarRms volume (ball 0 R ∩ halfSpace e) u := by
    have := scalarRms_nonneg (ball (0 : Vec (n + 1)) R ∩ halfSpace e) u
    have : 0 ≤ (r / R) ^ ((k : ℝ) + γ) := by
      have : 0 < R := lt_of_lt_of_le hr₀ hR
      have : 0 < r := lt_of_lt_of_le hr₀ hr
      positivity
    positivity
  calc (1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * θ ^ (-((k : ℝ) + γ)) * M *
        (r / R) ^ ((k : ℝ) + γ) * scalarRms volume (ball 0 R ∩ halfSpace e) u
      = ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) * M) * (θ ^ (-((k : ℝ) + γ)) *
          (r / R) ^ ((k : ℝ) + γ) * scalarRms volume (ball 0 R ∩ halfSpace e) u) := by ring
    _ ≤ ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) +
          M * ((1 / θ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ ^ γ)) *
          (θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
            scalarRms volume (ball 0 R ∩ halfSpace e) u) :=
        mul_le_mul_of_nonneg_right hcmp hX
    _ = _ := by ring

end HalfSpace348

end QSH
