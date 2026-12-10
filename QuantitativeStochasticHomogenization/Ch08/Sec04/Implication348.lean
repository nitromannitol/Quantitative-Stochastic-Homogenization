import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricGrowthSpaceGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348

/-!
# The implication (3.48) for Theorem 8.12

Armstrong–Kuusi–Mourrat, Section 8.4: "The proof of Theorem 8.12 is almost the same as that of
Theorem 3.8. With Lemma 8.11 in hand, we just needs to replace balls by parabolic cylinders in the
argument" (AKM.txt 19812-19815). This file is the proof of (3.48) (AKM.txt 6518-6618: "(i)_k and
(ii)_k imply (iii')_k") with balls replaced by the cylinders `Q_r`, for one coefficient field `a`,
following the print (ruling lc-coord 10 Dec: route (A)). The printed theorem is
`caloric_implication_348`.

* The corrections (AKM 6528-6566): the near-minimizer in `Ā_k` of the parabolic (3.50) at the
  radius `θ r`, corrected into `A_k(Q_∞)` by `(ii)_k` (`exists_caloric_correction_step`), and the
  iteration along the radii `θ^j R` (`exists_caloric_correction_iteration`).
* (3.73) (AKM 6567-6582): `caloricGrowthFlatness_le_373`, through the main term
  `scalarRms_caloric_main_term_le`.
* The choice of `φ` independent of `r` (AKM 6584-6618), in `caloric_implication_348`: the
  near-minimizers `φ_r`, the growth of `A_k(Q_∞)` from `(i)_k` and the parabolic (3.27)
  (`caloricGrowthSpace_growth`), the dyadic sum, and `φ := φ_{r₀}`.

Difference of form (ra138 FORM item 1): the radii are `θ^j R`, counted from `R` downward, in place
of `r_j = θ^{-j} r₀` counted from `r₀` upward; the steps are the same. The earlier version of this
file (commit `36f10a9d`) took `φ` as the sum of all the corrections, with their growth from `(ii)_k`
and a dilation argument; it is replaced by the printed one and no longer exists.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The iteration along the radii `θ^j R`**: if an element of `A(Q_{θ^j R})` can be corrected by a
good element of `A_k(Q_∞)` with a gain `q` from `Q_{θ^j R}` to `Q_{θ^{j+1} R}` for `j < n`, then
`‖u - ∑_{m < j} Φ_m‖_{L̲²(Q_{θ^j R})} ≤ q^j ‖u‖_{L̲²(Q_R)}` for `j ≤ n`. -/
theorem exists_caloric_correction_iteration {a : CoefficientField d Λ} {k : ℕ} {θ q R : ℝ}
    (Good : (Vec d × ℝ → ℝ) → Prop) (hGood : ∀ φ, Good φ → φ ∈ caloricGrowthSpace a k)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) (hq : 0 ≤ q) {u : Vec d × ℝ → ℝ}
    (hu : IsCaloricCylinder a R u) (n : ℕ)
    (hstep : ∀ j < n, ∀ v, IsCaloricCylinder a (θ ^ j * R) v → ∃ φ, Good φ ∧
      scalarRms volume (parabolicCylinder d (θ ^ (j + 1) * R)) (fun z => v z - φ z) ≤
        q * scalarRms volume (parabolicCylinder d (θ ^ j * R)) v) :
    ∃ Φ : ℕ → Vec d × ℝ → ℝ, (∀ m < n, Good (Φ m)) ∧ ∀ j ≤ n,
      scalarRms volume (parabolicCylinder d (θ ^ j * R))
          (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) ≤
        q ^ j * scalarRms volume (parabolicCylinder d R) u := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
    simp
  | succ n ih =>
    obtain ⟨Φ, hΦ, hb⟩ := ih (fun j hj => hstep j (by omega))
    have hθn : θ ^ n * R ≤ R := by
      have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1
      nlinarith
    have hθpos : 0 < θ ^ n * R := by positivity
    have hsol : IsCaloricCylinder a (θ ^ n * R)
        (fun z => u z - ∑ m ∈ Finset.range n, Φ m z) :=
      (hu.mono hθpos.le hθn).sub ((sum_mem_caloricGrowthSpace _
        fun m hm => hGood _ (hΦ m (Finset.mem_range.1 hm))).1 _ hθpos)
    obtain ⟨φ, hφ, hbφ⟩ := hstep n (Nat.lt_succ_self n) _ hsol
    refine ⟨Function.update Φ n φ, fun m hm => ?_, fun j hj => ?_⟩
    · by_cases h : m = n
      · subst h; rw [Function.update_self]; exact hφ
      · rw [Function.update_of_ne h]; exact hΦ m (by omega)
    · have hsum : ∀ j ≤ n, ∀ z, ∑ m ∈ Finset.range j, Function.update Φ n φ m z =
          ∑ m ∈ Finset.range j, Φ m z := fun j hj z =>
        Finset.sum_congr rfl fun m hm => by
          rw [Function.update_of_ne (by have := Finset.mem_range.1 hm; omega)]
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · simp_rw [hsum j (by omega)]
        exact hb j (by omega)
      · have hjn : j = n + 1 := by omega
        subst hjn
        have e : (fun z => u z - ∑ m ∈ Finset.range (n + 1), Function.update Φ n φ m z) =
            fun z => (u z - ∑ m ∈ Finset.range n, Φ m z) - φ z := by
          funext z
          rw [Finset.sum_range_succ, hsum n le_rfl z, Function.update_self]
          ring
        rw [e]
        refine hbφ.trans ?_
        rw [pow_succ, mul_comm (q ^ n) q, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb n le_rfl) hq

/-- **One correction step of (3.48)**, on cylinders: from the parabolic (3.50) and `(ii)_k`, with
`r₀` large, an element `v` of `A(Q_r)`, `θ r ≥ r₀`, has `φ ∈ A_k(Q_∞)` with
`‖v - φ‖_{L̲²(Q_{θr})} ≤ θ^{k+1-δ/2} ‖v‖_{L̲²(Q_r)}` (AKM 6528-6556: the near-minimizer
`p_{j-1} ∈ Ā_k` of (3.50), its bound `‖p_{j-1}‖ ≤ C ‖u_j‖`, and `φ_{j-1}` from `(ii)_k`). -/
theorem exists_caloric_correction_step (k : ℕ) :
    ∀ (a : CoefficientField d Λ) (A : Mat d) (r₀ θ δ C₅₀ C₂ : ℝ),
      0 < r₀ → 0 < θ → θ < 1 → 0 < δ → δ ≤ 1 → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness A k v (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * caloricFlatness A k v r +
            C₅₀ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) →
      (∀ p ∈ caloricPolys A k, ∃ φ ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) ≤
        1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      ∀ r : ℝ, r₀ ≤ θ * r → ∀ v, IsCaloricCylinder a r v → ∃ φ ∈ caloricGrowthSpace a k,
        scalarRms volume (parabolicCylinder d (θ * r)) (fun z => v z - φ z) ≤
          θ ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d r) v := by
  intro a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 r hθr v hv
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (k : ℝ) + 1 - δ / 2 := ⟨_, rfl⟩
  rw [← hβ] at H50 hs50 hs2 ⊢
  have hr : 0 < r := by
    by_contra h; push Not at h; nlinarith
  have hθr0 : 0 < θ * r := mul_pos hθ0 hr
  have hθrr : θ * r ≤ r := by nlinarith
  have hr₀r : r₀ ≤ r := hθr.trans hθrr
  have hθβ0 : 0 < θ ^ β := Real.rpow_pos_of_pos hθ0 β
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ (d + 2)) := Real.sqrt_nonneg _
  have hrpow : ∀ x : ℝ, r₀ ≤ x → x ^ (-δ) ≤ r₀ ^ (-δ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hr₀ hx (by linarith)
  have hnn : ∀ (ρ : ℝ) (f : Vec d × ℝ → ℝ), 0 ≤ scalarRms volume (parabolicCylinder d ρ) f :=
    fun _ _ => Real.sqrt_nonneg _
  have hvθ : MemLp v 2 (volume.restrict (parabolicCylinder d (θ * r))) :=
    hv.memLp.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hθr0.le hθrr) le_rfl)
  have hvball : scalarRms volume (parabolicCylinder d (θ * r)) v ≤
      Real.sqrt ((1 / θ) ^ (d + 2)) * scalarRms volume (parabolicCylinder d r) v := by
    have h := scalarRms_parabolicCylinder_le hθr0 hθrr hv.memLp
    rwa [show r / (θ * r) = 1 / θ by field_simp] at h
  have hv0 := hnn r v
  rcases hv0.eq_or_lt with hv00 | hvpos
  · refine ⟨fun _ => 0, zero_mem_caloricGrowthSpace a k, ?_⟩
    simp only [sub_zero]
    rw [← hv00] at hvball ⊢
    rw [mul_zero] at hvball ⊢
    exact hvball
  -- a near-minimizer in `Ā_k`
  have hflat : caloricFlatness A k v (θ * r) ≤
      3 / 8 * θ ^ β * scalarRms volume (parabolicCylinder d r) v := by
    have h1 := caloricFlatness_le v r (zero_mem_caloricPolys A k)
    simp only [sub_zero] at h1
    have h2 : C₅₀ * r ^ (-δ) ≤ 1 / 8 * θ ^ β := by
      rcases le_or_gt 0 C₅₀ with hC | hC
      · exact (mul_le_mul_of_nonneg_left (hrpow r hr₀r) hC).trans hs50
      · have : C₅₀ * r ^ (-δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg hr.le _)
        linarith
    have h3 := H50 r hr₀r v hv
    nlinarith [caloricFlatness_nonneg A k v r]
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  have hlt : caloricFlatness A k v (θ * r) <
      1 / 2 * θ ^ β * scalarRms volume (parabolicCylinder d r) v := by
    have : 3 / 8 * θ ^ β * scalarRms volume (parabolicCylinder d r) v <
        1 / 2 * θ ^ β * scalarRms volume (parabolicCylinder d r) v := by
      have := mul_pos hθβ0 hvpos
      nlinarith
    linarith
  obtain ⟨⟨p, hp⟩, hpb⟩ := exists_lt_of_ciInf_lt hlt
  simp only at hpb
  obtain ⟨φ, hφ, hφp⟩ := Hii p hp
  refine ⟨φ, hφ, ?_⟩
  have hpL2 := memLp_parabolicCylinder_of_mem_caloricPolys hp (θ * r)
  have hφL2 := (hφ.1 (θ * r) hθr0).memLp
  -- `‖p‖_{θr} ≤ (θ^{-(d+2)/2} + 1) ‖v‖_r`
  have hpn : scalarRms volume (parabolicCylinder d (θ * r)) p ≤
      (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * scalarRms volume (parabolicCylinder d r) v := by
    have h := scalarRms_le_add_of_sub_gen hvθ hpL2
    have hθβ1 : θ ^ β ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hβ]; linarith)
    nlinarith
  have hsplit : scalarRms volume (parabolicCylinder d (θ * r)) (fun z => v z - φ z) ≤
      scalarRms volume (parabolicCylinder d (θ * r)) (fun z => v z - p z) +
        scalarRms volume (parabolicCylinder d (θ * r)) (fun z => φ z - p z) := by
    have e : (fun z => v z - φ z) = fun z => (v z - p z) - (φ z - p z) := by funext z; ring
    rw [e]
    exact scalarRms_sub_le_of_memLp (hvθ.sub hpL2) (hφL2.sub hpL2)
  have hφb := hφp (θ * r) hθr
  have hC₂r : C₂ * (θ * r) ^ (-δ) ≤ C₂ * r₀ ^ (-δ) :=
    mul_le_mul_of_nonneg_left (hrpow _ hθr) hC₂
  calc scalarRms volume (parabolicCylinder d (θ * r)) (fun z => v z - φ z)
      ≤ 1 / 2 * θ ^ β * scalarRms volume (parabolicCylinder d r) v +
          C₂ * r₀ ^ (-δ) * ((Real.sqrt ((1 / θ) ^ (d + 2)) + 1) *
            scalarRms volume (parabolicCylinder d r) v) := by
        refine hsplit.trans (add_le_add hpb.le (hφb.trans ?_))
        exact mul_le_mul hC₂r hpn (hnn _ _) (by positivity)
    _ ≤ 1 / 2 * θ ^ β * scalarRms volume (parabolicCylinder d r) v +
          1 / 2 * θ ^ β * scalarRms volume (parabolicCylinder d r) v := by
        rw [← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs2 hv0)
    _ = θ ^ β * scalarRms volume (parabolicCylinder d r) v := by ring

/-- The main term of (3.48): `‖u_j‖_{L̲²(Q_r)} ≤ θ^{-(d+2)/2} (r/(θR))^{k+γ} U` for
`θ^{j+1} R < r ≤ θ^j R` and `‖u_j‖_{L̲²(Q_{θ^j R})} ≤ (θ^k ρ)^j U`, `ρ = θ^γ`. -/
theorem scalarRms_caloric_main_term_le {θ R r γ U : ℝ} {k j : ℕ} (hθ0 : 0 < θ) (hR0 : 0 < R)
    (hr0 : 0 < r) (hγ0 : 0 < γ) (hU : 0 ≤ U) (hjspec : θ ^ (j + 1) * R < r)
    (hjup : r ≤ θ ^ j * R) {uj : Vec d × ℝ → ℝ}
    (hmem : MemLp uj 2 (volume.restrict (parabolicCylinder d (θ ^ j * R))))
    (hb : scalarRms volume (parabolicCylinder d (θ ^ j * R)) uj ≤ (θ ^ k) ^ j * (θ ^ γ) ^ j * U) :
    scalarRms volume (parabolicCylinder d r) uj ≤
      Real.sqrt ((1 / θ) ^ (d + 2)) * (r / (θ * R)) ^ ((k : ℝ) + γ) * U := by
  have hT0 : 0 ≤ r / (θ * R) := by positivity
  have hθjT : θ ^ j ≤ r / (θ * R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hjspec
    nlinarith
  have h1 := scalarRms_parabolicCylinder_le hr0 hjup hmem
  have hratio : θ ^ j * R / r ≤ 1 / θ := by
    rw [div_le_div_iff₀ hr0 hθ0]
    rw [pow_succ] at hjspec
    nlinarith
  have h2 : Real.sqrt ((θ ^ j * R / r) ^ (d + 2)) ≤ Real.sqrt ((1 / θ) ^ (d + 2)) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hratio (d + 2))
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ (d + 2)) := Real.sqrt_nonneg _
  calc scalarRms volume (parabolicCylinder d r) uj
      ≤ Real.sqrt ((θ ^ j * R / r) ^ (d + 2)) *
          scalarRms volume (parabolicCylinder d (θ ^ j * R)) uj := h1
    _ ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * ((θ ^ k) ^ j * (θ ^ γ) ^ j * U) :=
        mul_le_mul h2 hb (Real.sqrt_nonneg _) hsq
    _ ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * ((r / (θ * R)) ^ ((k : ℝ) + γ) * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_mul_rpow_le_rpow hθ0 hT0 hγ0 k j hθjT) hU) hsq
    _ = _ := by ring


/-- `φ - ψ ∈ A_k(Q_∞)` for `φ, ψ ∈ A_k(Q_∞)`. -/
theorem sub_mem_caloricGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {φ ψ : Vec d × ℝ → ℝ}
    (hφ : φ ∈ caloricGrowthSpace a k) (hψ : ψ ∈ caloricGrowthSpace a k) :
    (fun z => φ z - ψ z) ∈ caloricGrowthSpace a k := by
  have hneg : (fun z => -1 * ψ z) ∈ caloricGrowthSpace a k := by
    refine ⟨fun R hR => (hψ.1 R hR).const_mul (-1), ?_⟩
    have e : (fun r : ℝ => (r ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d r) (fun z => -1 * ψ z)) =
        fun r => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) ψ := by
      funext r
      rw [scalarRms_const_mul_gen, abs_neg, abs_one, one_mul]
    rw [e]
    exact hψ.2
  have e : (fun z => φ z - ψ z) = fun z => φ z + -1 * ψ z := by funext z; ring
  rw [e]
  exact add_mem_caloricGrowthSpace hφ hneg

/-- **(3.73)** (AKM 6567-6582), on cylinders: for `r ∈ [r₀, R]`,
`inf_{φ ∈ A_k(Q_∞)} ‖u - φ‖_{L̲²(Q_r)} ≤ θ^{-(d+2)/2} θ^{-(k+γ)} (r/R)^{k+γ} ‖u‖_{L̲²(Q_R)}`. The
infimum is `caloricGrowthFlatness`. With the corrections `Φ_m` of the iteration, the witness at `r`
is `u - u_j = ∑_{m<j} Φ_m` for the index `j` with `θ^{j+1} R < r ≤ θ^j R`: the print's
`u_j = u - ∑_{m ≥ j} φ_m`, with the radii counted from `R` downward. -/
theorem caloricGrowthFlatness_le_373 {a : CoefficientField d Λ} {k N : ℕ} {θ R r r₀ γ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR0 : 0 < R) (hr₀ : 0 < r₀) (hγ0 : 0 < γ)
    {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u) {Φ : ℕ → Vec d × ℝ → ℝ}
    (hΦ : ∀ m < N, Φ m ∈ caloricGrowthSpace a k)
    (hb : ∀ j ≤ N, scalarRms volume (parabolicCylinder d (θ ^ j * R))
        (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) ≤
      (θ ^ k) ^ j * (θ ^ γ) ^ j * scalarRms volume (parabolicCylinder d R) u)
    (hNspec : θ ^ (N + 1) * R < r₀) (hr₀r : r₀ ≤ r) (hrR : r ≤ R) :
    caloricGrowthFlatness a k u r ≤
      Real.sqrt ((1 / θ) ^ (d + 2)) * θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
        scalarRms volume (parabolicCylinder d R) u := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr₀r
  have hU : 0 ≤ scalarRms volume (parabolicCylinder d R) u := Real.sqrt_nonneg _
  have hθle : ∀ i : ℕ, θ ^ i * R ≤ R := fun i => by
    have : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hexj : ∃ j : ℕ, θ ^ (j + 1) * R < r := ⟨N, lt_of_lt_of_le hNspec hr₀r⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hexj := ⟨_, rfl⟩
  have hjspec : θ ^ (j + 1) * R < r := by rw [hj]; exact Nat.find_spec hexj
  have hjN : j ≤ N := by rw [hj]; exact Nat.find_min' hexj (lt_of_lt_of_le hNspec hr₀r)
  have hjup : r ≤ θ ^ j * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hrR
    · have h := Nat.find_min hexj (show j - 1 < Nat.find hexj by rw [← hj]; omega)
      rw [not_lt, show j - 1 + 1 = j by omega] at h
      exact h
  have hmemΦ : (fun z => ∑ m ∈ Finset.range j, Φ m z) ∈ caloricGrowthSpace a k :=
    sum_mem_caloricGrowthSpace _ fun m hm => hΦ m (by have := Finset.mem_range.1 hm; omega)
  have hθj0 : 0 < θ ^ j * R := by positivity
  have hsol : IsCaloricCylinder a (θ ^ j * R) (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) :=
    (hu.mono hθj0.le (hθle j)).sub (hmemΦ.1 _ hθj0)
  have hmain := scalarRms_caloric_main_term_le (k := k) hθ0 hR0 hr0 hγ0 hU hjspec hjup
    hsol.memLp (hb j hjN)
  have hTβ : (r / (θ * R)) ^ ((k : ℝ) + γ) =
      θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) := by
    rw [show r / (θ * R) = (r / R) / θ by field_simp, Real.div_rpow (by positivity) hθ0.le,
      Real.rpow_neg hθ0.le]
    ring
  rw [hTβ] at hmain
  have h1 : caloricGrowthFlatness a k u r ≤ scalarRms volume (parabolicCylinder d r)
      (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) :=
    ciInf_le (bddBelow_caloricGrowthFlatness a k u r) (⟨_, hmemΦ⟩ : caloricGrowthSpace a k)
  refine h1.trans (hmain.trans (le_of_eq ?_))
  ring

/-- The constant `θ^{-(d+2)/2} θ^{-β}` of (3.73). -/
def caloric373Constant (d : ℕ) (θ β : ℝ) : ℝ := Real.sqrt ((1 / θ) ^ (d + 2)) * θ ^ (-β)

/-- The constant of `(iii')_k` in the proof of (3.48): `2 K + C_g L / (1 - 2^{-γ})`, with `K` the
constant of (3.73), `L = 2 K (1 + 2^{(d+2)/2} 2^β)` that of one step `r ↦ t ≤ 2r`, and `C_g` the
growth constant of `A_k(Q_∞)`. -/
def caloric348Constant (d : ℕ) (θ β γ Cg : ℝ) : ℝ :=
  2 * caloric373Constant d θ β +
    Cg * (2 * caloric373Constant d θ β * (1 + Real.sqrt (2 ^ (d + 2)) * 2 ^ β)) /
      (1 - (1 / 2) ^ γ)

/-- **The implication (3.48) for Theorem 8.12, by the print** (AKM 6518-6618, with cylinders):
for one coefficient field `a`, the parabolic (3.50) above the scale `r₀` (`H50`), `(i)_k` and
`(ii)_k` above `r₀`, and `r₀` large (the conditions (3.72) on `H`) give `(iii')_k`: every
`u ∈ A(Q_R)`, `R ≥ r₀`, has some `φ ∈ A_k(Q_∞)` with
`‖u - φ‖_{L̲²(Q_r)} ≤ C (r/R)^{k+1-δ/2} ‖u‖_{L̲²(Q_R)}` for every `r ∈ [r₀, R]`.

The steps of the print:
* the corrections along the radii `θ^j R` (`exists_caloric_correction_step`,
  `exists_caloric_correction_iteration`);
* (3.73) (`caloricGrowthFlatness_le_373`);
* "Let `φ_r ∈ A_k` achieve the infimum": `φ_r` is a near-minimizer, within the bound of (3.73) (a
  factor `2`);
* the triangle inequality for `φ_r - φ_t`, `r ≤ t ≤ 2r`;
* the growth of `A_k(Q_∞)` from `(i)_k` (`caloricGrowthSpace_growth`);
* the sum over the dyadic radii `2^l r₀ ≤ r`, ending at `r`;
* `φ := φ_{r₀}` and the triangle inequality.

The parabolic (3.50) is stated as the library's elliptic one (`caloricFlatness`, the book's (3.50)
multiplied by `(θr)^k`), and the radii are counted from `R` downward (`θ^j R`). -/
theorem caloric_implication_348 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (r₀ θ δ C₅₀ C₁ C₂ : ℝ),
      0 < r₀ → 0 < θ → θ < 1 → 0 < δ → δ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness A k v (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * caloricFlatness A k v r +
            C₅₀ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) →
      (∀ φ ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys A k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      (∀ p ∈ caloricPolys A k, ∃ φ ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      C₅₀ * r₀ ^ (-δ) ≤ 1 / 8 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) ≤
        1 / 2 * θ ^ ((k : ℝ) + 1 - δ / 2) →
      C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            caloric348Constant d θ ((k : ℝ) + 1 - δ / 2) (1 - δ / 2) Cg *
              (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d R) u := by
  obtain ⟨Cg, hCg, hgrowth⟩ := caloricGrowthSpace_growth d hΛ' k
  refine ⟨Cg, hCg, ?_⟩
  intro Λ a A hAs hbA r₀ θ δ C₅₀ C₁ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₁ hC₂ H50 Hi Hii hs50 hs2 hs1
    R hR u hu
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hgrow := hgrowth a A hAs hbA r₀ δ C₁ hr₀ hδ.le hC₁ Hi hs1
  have hstep := exists_caloric_correction_step (d := d) (Λ := Λ) k a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1
    hδ hδ1 hC₂ H50 Hii hs50 hs2
  set β : ℝ := (k : ℝ) + 1 - δ / 2 with hβ
  set γ : ℝ := 1 - δ / 2 with hγ
  have hβγ : β = k + γ := by rw [hβ, hγ]; ring
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hβ0 : 0 < β := by rw [hβγ]; positivity
  set U := scalarRms volume (parabolicCylinder d R) u with hUdef
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  -- the corrections along the radii `θ^j R`
  have hq : θ ^ β = θ ^ k * θ ^ γ := by rw [hβγ, Real.rpow_add hθ0, Real.rpow_natCast]
  have hex : ∃ n : ℕ, θ ^ (n + 1) * R < r₀ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ hR0) hθ1
    refine ⟨n, ?_⟩
    have : θ ^ (n + 1) ≤ θ ^ n := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ n)
    rw [lt_div_iff₀ hR0] at hn
    nlinarith [hR0]
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.find hex := ⟨_, rfl⟩
  have hNspec : θ ^ (N + 1) * R < r₀ := by rw [hN]; exact Nat.find_spec hex
  have hNmin : ∀ m < N, r₀ ≤ θ ^ (m + 1) * R := fun m hm => by
    rw [hN] at hm; exact not_lt.1 (Nat.find_min hex hm)
  obtain ⟨Φ, hΦ, hbΦ⟩ := exists_caloric_correction_iteration (a := a) (k := k)
    (fun φ => φ ∈ caloricGrowthSpace a k) (fun φ hφ => hφ) hθ0 hθ1.le hR0
    (Real.rpow_pos_of_pos hθ0 β).le hu N
    (fun j hj v hv => by
      have h := hstep (θ ^ j * R) (by rw [← mul_assoc, ← pow_succ']; exact hNmin j hj) v hv
      rw [← mul_assoc, ← pow_succ'] at h
      obtain ⟨φ, hφ, hφb⟩ := h
      exact ⟨φ, hφ, hφb⟩)
  simp only [hq, mul_pow] at hbΦ
  -- (3.73)
  set K := caloric373Constant d θ β with hK
  have hK0 : 0 ≤ K := by
    rw [hK, caloric373Constant]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hθ0 _).le
  have h373 : ∀ r, r₀ ≤ r → r ≤ R → caloricGrowthFlatness a k u r ≤ K * (r / R) ^ β * U := by
    intro r hr hrR
    have h := caloricGrowthFlatness_le_373 hθ0 hθ1 hR0 hr₀ hγ0 hu hΦ hbΦ hNspec hr hrR
    rw [← hβγ] at h
    rw [hK, caloric373Constant]
    exact h
  rcases hU.eq_or_lt with hU0 | hUpos
  · refine ⟨fun _ => 0, zero_mem_caloricGrowthSpace a k, fun r hr hrR => ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
    have h := scalarRms_parabolicCylinder_le hr0 hrR hu.memLp
    rw [← hUdef, ← hU0, mul_zero] at h
    rw [← hU0, mul_zero]
    simpa only [sub_zero] using h
  -- near-minimizers `φ_r`
  have hnm : ∀ r, r₀ ≤ r → r ≤ R → ∃ φ, φ ∈ caloricGrowthSpace a k ∧
      scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
        2 * (K * (r / R) ^ β * U) := by
    intro r hr hrR
    have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
    have hK0' : 0 < K := by
      rw [hK, caloric373Constant]
      exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hθ0 _)
    have hB : 0 < K * (r / R) ^ β * U :=
      mul_pos (mul_pos hK0' (Real.rpow_pos_of_pos (div_pos hr0 hR0) _)) hUpos
    have : Nonempty (caloricGrowthSpace a k) := ⟨⟨_, zero_mem_caloricGrowthSpace a k⟩⟩
    have hlt : caloricGrowthFlatness a k u r < caloricGrowthFlatness a k u r +
        K * (r / R) ^ β * U := by linarith
    obtain ⟨⟨φ, hφ⟩, hφb⟩ := exists_lt_of_ciInf_lt hlt
    simp only at hφb
    refine ⟨φ, hφ, ?_⟩
    have := h373 r hr hrR
    linarith
  choose! φr hφr using hnm
  have hmemu : ∀ t : ℝ, 0 < t → t ≤ R → MemLp u 2 (volume.restrict (parabolicCylinder d t)) :=
    fun t ht htR => (hu.mono ht.le htR).memLp
  -- one step `r ↦ t`, `r ≤ t ≤ 2r`
  set L : ℝ := 2 * K * (1 + Real.sqrt (2 ^ (d + 2)) * 2 ^ β) with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hlink : ∀ t₁ t₂ : ℝ, r₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ → t₂ ≤ R →
      scalarRms volume (parabolicCylinder d t₁) (fun z => φr t₁ z - φr t₂ z) ≤
        L * (t₁ / R) ^ β * U := by
    intro t₁ t₂ h1 h12 h21 h2R
    have ht₁ : 0 < t₁ := lt_of_lt_of_le hr₀ h1
    have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
    have h1R : t₁ ≤ R := h12.trans h2R
    have hA := hφr t₁ h1 h1R
    have hB := hφr t₂ (h1.trans h12) h2R
    have hmem2 : MemLp (fun z => u z - φr t₂ z) 2 (volume.restrict (parabolicCylinder d t₂)) :=
      (hmemu t₂ ht₂ h2R).sub (hB.1.1 t₂ ht₂).memLp
    have hv := scalarRms_parabolicCylinder_le ht₁ h12 hmem2
    have hsq : Real.sqrt ((t₂ / t₁) ^ (d + 2)) ≤ Real.sqrt (2 ^ (d + 2)) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht₁).2 (by linarith)) _)
    have hpow : (t₂ / R) ^ β ≤ 2 ^ β * (t₁ / R) ^ β := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hβ0.le
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h21 hR0.le
    have e : (fun z => φr t₁ z - φr t₂ z) = fun z => (u z - φr t₂ z) - (u z - φr t₁ z) := by
      funext z; ring
    rw [e]
    refine (scalarRms_sub_le_of_memLp ((hmemu t₁ ht₁ h1R).sub (hB.1.1 t₁ ht₁).memLp)
      ((hmemu t₁ ht₁ h1R).sub (hA.1.1 t₁ ht₁).memLp)).trans ?_
    calc _ ≤ Real.sqrt (2 ^ (d + 2)) * (2 * (K * (2 ^ β * (t₁ / R) ^ β) * U)) +
          2 * (K * (t₁ / R) ^ β * U) := by
          refine add_le_add ?_ hA.2
          refine hv.trans (mul_le_mul hsq (hB.2.trans ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hK0) hU) (by norm_num)
      _ = L * (t₁ / R) ^ β * U := by rw [hL]; ring
  -- `φ := φ_{r₀}`
  refine ⟨φr r₀, (hφr r₀ le_rfl hR).1, fun r hr hrR => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  -- the dyadic radii `c l = min (2^l r₀) r`, `l ≤ n + 1`, from `r₀` to `r`
  have hexn : ∃ n : ℕ, r < 2 ^ (n + 1) * r₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / r₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    rw [div_lt_iff₀ hr₀] at hn
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hexn := ⟨_, rfl⟩
  have hnspec : r < 2 ^ (n + 1) * r₀ := by rw [hn]; exact Nat.find_spec hexn
  have hnlow : 2 ^ n * r₀ ≤ r := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hr
    · have h := Nat.find_min hexn (show n - 1 < Nat.find hexn by rw [← hn]; omega)
      rw [not_lt, show n - 1 + 1 = n by omega] at h
      exact h
  set c : ℕ → ℝ := fun l => min (2 ^ l * r₀) r with hc
  have hcl : ∀ l ≤ n, c l = 2 ^ l * r₀ := fun l hl => by
    simp only [hc]
    refine min_eq_left (le_trans ?_ hnlow)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hr₀.le
  have hcn : c (n + 1) = r := by simp only [hc]; exact min_eq_right hnspec.le
  have hc0 : c 0 = r₀ := by rw [hcl 0 (Nat.zero_le _), pow_zero, one_mul]
  have hcr : ∀ l, c l ≤ r := fun l => min_le_right _ _
  have hcge : ∀ l, r₀ ≤ c l := fun l => by
    simp only [hc]
    refine le_min ?_ hr
    have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    nlinarith
  have hcmono : ∀ l ≤ n, c l ≤ c (l + 1) ∧ c (l + 1) ≤ 2 * c l := by
    intro l hl
    have hlr : 2 ^ l * r₀ ≤ r := by rw [← hcl l hl]; exact hcr l
    rw [hcl l hl]
    constructor
    · simp only [hc]
      refine le_min ?_ hlr
      have : (2 : ℝ) ^ l ≤ 2 ^ (l + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ l)
      nlinarith
    · simp only [hc]
      refine (min_le_left _ _).trans (le_of_eq ?_)
      ring
  have hmemd : ∀ l, (fun z => φr (c l) z - φr (c (l + 1)) z) ∈ caloricGrowthSpace a k :=
    fun l => sub_mem_caloricGrowthSpace (hφr _ (hcge l) ((hcr l).trans hrR)).1
      (hφr _ (hcge (l + 1)) ((hcr _).trans hrR)).1
  -- one dyadic step, grown to `Q_r`
  set q : ℝ := (1 / 2) ^ γ with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by rw [hqdef]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hγ0
  have hstepr : ∀ l ∈ Finset.range (n + 1),
      |(1 : ℝ)| * scalarRms volume (parabolicCylinder d r)
          (fun z => φr (c l) z - φr (c (l + 1)) z) ≤
        Cg * L * (r / R) ^ β * U * q ^ (n - l) := by
    intro l hl
    have hl' : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    obtain ⟨hm1, hm2⟩ := hcmono l hl'
    have hcpos : 0 < c l := lt_of_lt_of_le hr₀ (hcge l)
    have hg := hgrow _ (hmemd l) (c l) r (hcge l) (hcr l)
    have hlk := hlink (c l) (c (l + 1)) (hcge l) hm1 hm2 ((hcr _).trans hrR)
    have h1 : (c l / R) ^ β = (c l / r) ^ β * (r / R) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 : (r / c l) ^ k * (c l / r) ^ β = (c l / r) ^ γ := by
      rw [hβγ, Real.rpow_add (div_pos hcpos hr0), Real.rpow_natCast, ← mul_assoc, ← mul_pow,
        show r / c l * (c l / r) = 1 by field_simp, one_pow, one_mul]
    have h3 : c l / r ≤ (1 / 2) ^ (n - l) := by
      rw [div_le_iff₀ hr0, hcl l hl']
      have e2 : (2 : ℝ) ^ n = 2 ^ (n - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl']
      have e3 : ((1 : ℝ) / 2) ^ (n - l) * 2 ^ (n - l) = 1 := by
        rw [← mul_pow]; norm_num
      have h4 : ((1 : ℝ) / 2) ^ (n - l) * (2 ^ n * r₀) ≤ (1 / 2) ^ (n - l) * r :=
        mul_le_mul_of_nonneg_left hnlow (by positivity)
      calc 2 ^ l * r₀ = ((1 : ℝ) / 2) ^ (n - l) * (2 ^ n * r₀) := by
            rw [e2, ← mul_assoc, ← mul_assoc, e3, one_mul]
        _ ≤ _ := by linarith
    have hpw : ((1 / 2 : ℝ) ^ (n - l)) ^ γ = q ^ (n - l) := by
      rw [hqdef, ← Real.rpow_natCast (1 / 2 : ℝ) (n - l), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ γ) (n - l), ← Real.rpow_mul (by norm_num), mul_comm]
    have h5 : (c l / r) ^ γ ≤ q ^ (n - l) := by
      rw [← hpw]
      exact Real.rpow_le_rpow (by positivity) h3 hγ0.le
    have hrc : 0 ≤ (r / c l) ^ k := by positivity
    rw [abs_one, one_mul]
    calc scalarRms volume (parabolicCylinder d r) (fun z => φr (c l) z - φr (c (l + 1)) z)
        ≤ Cg * (r / c l) ^ k * (L * (c l / R) ^ β * U) :=
          hg.trans (mul_le_mul_of_nonneg_left hlk (by positivity))
      _ = Cg * L * (r / R) ^ β * U * ((r / c l) ^ k * (c l / r) ^ β) := by rw [h1]; ring
      _ = Cg * L * (r / R) ^ β * U * (c l / r) ^ γ := by rw [h2]
      _ ≤ Cg * L * (r / R) ^ β * U * q ^ (n - l) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  -- the sum over the dyadic radii
  have htel : (fun z => φr r₀ z - φr r z) = fun z => ∑ l ∈ Finset.range (n + 1),
      (1 : ℝ) * (fun z => φr (c l) z - φr (c (l + 1)) z) z := by
    funext z
    simp only [one_mul]
    rw [Finset.sum_range_sub' (fun l => φr (c l) z) (n + 1), hc0, hcn]
  have hsum := scalarRms_finset_sum_le_gen (μ := volume) (U := parabolicCylinder d r)
    (Finset.range (n + 1)) (fun l => ((hmemd l).1 r hr0).memLp) (fun _ => (1 : ℝ))
  rw [← htel] at hsum
  have hgeom : ∑ l ∈ Finset.range (n + 1), q ^ (n - l) ≤ 1 / (1 - q) := by
    have e : ∑ l ∈ Finset.range (n + 1), q ^ (n - l) = ∑ l ∈ Finset.range (n + 1), q ^ l := by
      rw [← Finset.sum_range_reflect (fun l => q ^ l) (n + 1)]
      refine Finset.sum_congr rfl fun l hl => ?_
      congr 1
    rw [e, Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hq0 hq1
  have hdiff : scalarRms volume (parabolicCylinder d r) (fun z => φr r₀ z - φr r z) ≤
      Cg * L * (r / R) ^ β * U * (1 / (1 - q)) := by
    refine hsum.trans ((Finset.sum_le_sum hstepr).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  -- the triangle inequality with `φ_r`
  have hr' := hφr r hr hrR
  have e : (fun z => u z - φr r₀ z) = fun z => (u z - φr r z) - (φr r₀ z - φr r z) := by
    funext z; ring
  rw [e]
  refine (scalarRms_sub_le_of_memLp ((hmemu r hr0 hrR).sub (hr'.1.1 r hr0).memLp)
    (((hφr r₀ le_rfl hR).1.1 r hr0).memLp.sub (hr'.1.1 r hr0).memLp)).trans ?_
  have h1q : 0 < 1 - q := by linarith
  calc _ ≤ 2 * (K * (r / R) ^ β * U) + Cg * L * (r / R) ^ β * U * (1 / (1 - q)) :=
        add_le_add hr'.2 hdiff
    _ = caloric348Constant d θ β γ Cg * (r / R) ^ β * U := by
        rw [caloric348Constant, ← hK, ← hL, ← hqdef]
        field_simp

end QSH
