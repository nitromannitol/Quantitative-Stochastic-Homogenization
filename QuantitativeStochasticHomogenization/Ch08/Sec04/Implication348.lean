import QuantitativeStochasticHomogenization.Ch08.Sec04.ParabolicPolyGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348

/-!
# The implication (3.48) for Theorem 8.12

Armstrong–Kuusi–Mourrat, Section 8.4: "The proof of Theorem 8.12 is almost the same as that of
Theorem 3.8. With Lemma 8.11 in hand, we just needs to replace balls by parabolic cylinders in the
argument" (AKM.txt 19812-19815). This file is the proof of (3.48) (AKM.txt 6518-6623: "(i)_k and
(ii)_k imply (iii')_k") with balls replaced by the cylinders `Q_r`, in the deterministic form of the
library's elliptic `implication_348` (`Ch03/Sec03/Implication348.lean`), for one coefficient field
`a`: from the parabolic (3.50) on the cylinders of radius at least `r₀` and from `(ii)_k` with a
scale `r₀` large enough, every `u ∈ A(Q_R)`, `R ≥ r₀`, has some `φ ∈ A_k(Q_∞)` with
`‖u - φ‖_{L̲²(Q_r)} ≤ C (r/R)^{k+1-δ/2} ‖u‖_{L̲²(Q_R)}` for `r ∈ [r₀, R]`.

The steps are those of the elliptic file, in the same order: the near-minimizers in `Ā_k` of the
parabolic (3.50) along the radii `θ^j R` (`exists_caloric_correction_step`), corrected into
`A_k(Q_∞)` by `(ii)_k`; the iteration (`exists_caloric_correction_iteration`); the correction `φ` is
the sum of all the corrections, and the corrections of the scales below `r` are summed with their
growth (`scalarRms_caloric_correction_le`). The growth of a correction, which the book takes from
`(i)_k`, comes from `(ii)_k` and the parabolic (3.27) (`scalarRms_parabolicPoly_growth`), as in the
elliptic file. The parabolic changes are the volume exponent `d + 2` of the cylinders (the factor
`θ^{-(d+2)/2}` in place of `θ^{-d/2}`) and the spaces `A(Q_R)`, `A_k(Q_∞)`, `Ā_k(Q_∞)`.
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

/-- The growth of a caloric polynomial of parabolic degree at most `k`, from the parabolic (3.27):
`‖p‖_{L̲²(Q_s)} ≤ C (s/t)^k ‖p‖_{L̲²(Q_t)}` for `0 < t ≤ s`. -/
theorem scalarRms_caloricPolys_growth (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d) (p : Vec d × ℝ → ℝ), p ∈ caloricPolys A k →
      ∀ t s : ℝ, 0 < t → t ≤ s →
        scalarRms volume (parabolicCylinder d s) p ≤
          C * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) p := by
  obtain ⟨C, hC, hgrow⟩ := scalarRms_parabolicPoly_growth (d := d) k
  refine ⟨C, hC, fun A p hp t s ht hts => ?_⟩
  obtain ⟨⟨P, hP, hPe⟩, -⟩ := hp
  have hpP : p = evalSpaceTime P := funext hPe
  rw [hpP]
  exact hgrow P hP t s ht hts

/-- **One correction step of (3.48)**, on cylinders: from the parabolic (3.50) and `(ii)_k`, with
`r₀` large, an element `v` of `A(Q_r)`, `θ r ≥ r₀`, has `φ ∈ A_k(Q_∞)` with
`‖v - φ‖_{L̲²(Q_{θr})} ≤ θ^{k+1-δ/2} ‖v‖_{L̲²(Q_r)}`, and `φ` grows like a polynomial of parabolic
degree `k` above the scale `r₀`. -/
theorem exists_caloric_correction_step (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (r₀ θ δ C₅₀ C₂ : ℝ),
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
      C₂ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ r : ℝ, r₀ ≤ θ * r → ∀ v, IsCaloricCylinder a r v → ∃ φ,
        (φ ∈ caloricGrowthSpace a k ∧ ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
          scalarRms volume (parabolicCylinder d s) φ ≤
            Cg * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) φ) ∧
        scalarRms volume (parabolicCylinder d (θ * r)) (fun z => v z - φ z) ≤
          θ ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d r) v := by
  obtain ⟨C₂₇, hC₂₇, hgrow⟩ := scalarRms_caloricPolys_growth (d := d) k
  refine ⟨4 * C₂₇, by positivity, ?_⟩
  intro a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2' r hθr v hv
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
  -- the polynomial growth of a good correction
  have hgood : ∀ p ∈ caloricPolys A k, ∀ φ, (∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
        C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      φ ∈ caloricGrowthSpace a k → ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
        scalarRms volume (parabolicCylinder d s) φ ≤
          4 * C₂₇ * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) φ := by
    intro p hp φ hφp hφ t s ht hts
    have ht0 : 0 < t := lt_of_lt_of_le hr₀ ht
    have hs0 : 0 < s := lt_of_lt_of_le ht0 hts
    have hpt0 := hnn t p
    have hps0 := hnn s p
    -- `‖p‖_t ≤ 2 ‖φ‖_t`
    have h1 : scalarRms volume (parabolicCylinder d t) p ≤
        2 * scalarRms volume (parabolicCylinder d t) φ := by
      have h := scalarRms_le_add_of_sub_gen ((hφ.1 t ht0).memLp)
        (memLp_parabolicCylinder_of_mem_caloricPolys hp t)
      have h' := hφp t ht
      have : C₂ * t ^ (-δ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hrpow t ht) hC₂).trans hs2'
      nlinarith
    -- `‖φ‖_s ≤ 2 ‖p‖_s`
    have h2 : scalarRms volume (parabolicCylinder d s) φ ≤
        2 * scalarRms volume (parabolicCylinder d s) p := by
      have h := scalarRms_le_add_of_sub_gen (memLp_parabolicCylinder_of_mem_caloricPolys hp s)
        ((hφ.1 s hs0).memLp)
      have e : (fun z => p z - φ z) = fun z => -1 * (φ z - p z) := by funext z; ring
      rw [e, scalarRms_const_mul_gen, abs_neg, abs_one, one_mul] at h
      have h' := hφp s (ht.trans hts)
      have : C₂ * s ^ (-δ) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hrpow s (ht.trans hts)) hC₂).trans hs2'
      nlinarith
    have h3 := hgrow A p hp t s ht0 hts
    have hst : 0 ≤ (s / t) ^ k := by positivity
    calc scalarRms volume (parabolicCylinder d s) φ
        ≤ 2 * scalarRms volume (parabolicCylinder d s) p := h2
      _ ≤ 2 * (C₂₇ * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) p) := by linarith
      _ ≤ 2 * (C₂₇ * (s / t) ^ k * (2 * scalarRms volume (parabolicCylinder d t) φ)) := by
          gcongr
      _ = 4 * C₂₇ * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) φ := by ring
  have hvθ : MemLp v 2 (volume.restrict (parabolicCylinder d (θ * r))) :=
    hv.memLp.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hθr0.le hθrr) le_rfl)
  have hvball : scalarRms volume (parabolicCylinder d (θ * r)) v ≤
      Real.sqrt ((1 / θ) ^ (d + 2)) * scalarRms volume (parabolicCylinder d r) v := by
    have h := scalarRms_parabolicCylinder_le hθr0 hθrr hv.memLp
    rwa [show r / (θ * r) = 1 / θ by field_simp] at h
  have hv0 := hnn r v
  rcases hv0.eq_or_lt with hv00 | hvpos
  · refine ⟨fun _ => 0, ⟨zero_mem_caloricGrowthSpace a k, fun t s _ _ => ?_⟩, ?_⟩
    · have e : ∀ ρ : ℝ, scalarRms volume (parabolicCylinder d ρ) (fun _ => (0 : ℝ)) = 0 :=
        fun ρ => by unfold scalarRms; simp
      rw [e, e, mul_zero]
    · simp only [sub_zero]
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
  refine ⟨φ, ⟨hφ, hgood p hp φ hφp hφ⟩, ?_⟩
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

/-- The bound of one correction `φ_m = u_m - u_{m+1}` of (3.48) on `Q_r`, `r ≥ θ^{m+1} R`. -/
theorem scalarRms_caloric_correction_le {θ R r r₀ Cg ρ U : ℝ} {k m : ℕ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hR0 : 0 < R) (hr₀ : 0 < r₀) (hCg : 0 ≤ Cg) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hU : 0 ≤ U) {um um1 φ : Vec d × ℝ → ℝ} (eφ : φ = fun z => um z - um1 z)
    (hmem_m : MemLp um 2 (volume.restrict (parabolicCylinder d (θ ^ m * R))))
    (hmem_m1 : MemLp um1 2 (volume.restrict (parabolicCylinder d (θ ^ (m + 1) * R))))
    (hm1 : scalarRms volume (parabolicCylinder d (θ ^ m * R)) um ≤ (θ ^ k) ^ m * ρ ^ m * U)
    (hm2 : scalarRms volume (parabolicCylinder d (θ ^ (m + 1) * R)) um1 ≤
      (θ ^ k) ^ (m + 1) * ρ ^ (m + 1) * U)
    (hg : ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (parabolicCylinder d s) φ ≤
        Cg * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) φ)
    (ht1 : r₀ ≤ θ ^ (m + 1) * R) (ht2 : θ ^ (m + 1) * R ≤ r) :
    scalarRms volume (parabolicCylinder d r) φ ≤
      Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * (r / (θ * R)) ^ k * ρ ^ m * U := by
  have hpos1 : 0 < θ ^ (m + 1) * R := lt_of_lt_of_le hr₀ ht1
  have hle : θ ^ (m + 1) * R ≤ θ ^ m * R := by
    have : θ ^ (m + 1) ≤ θ ^ m := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ m)
    nlinarith
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ (d + 2)) := Real.sqrt_nonneg _
  have hb1 := scalarRms_parabolicCylinder_le hpos1 hle hmem_m
  rw [show θ ^ m * R / (θ ^ (m + 1) * R) = 1 / θ by rw [pow_succ]; field_simp] at hb1
  have hθk1 : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hρm : ρ ^ (m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_succ m)
  have hkm : (θ ^ k) ^ (m + 1) ≤ (θ ^ k) ^ m :=
    pow_le_pow_of_le_one (by positivity) hθk1 (Nat.le_succ m)
  have hm2' : scalarRms volume (parabolicCylinder d (θ ^ (m + 1) * R)) um1 ≤
      (θ ^ k) ^ m * ρ ^ m * U :=
    hm2.trans (mul_le_mul_of_nonneg_right (mul_le_mul hkm hρm (by positivity) (by positivity)) hU)
  have hum : MemLp um 2 (volume.restrict (parabolicCylinder d (θ ^ (m + 1) * R))) :=
    hmem_m.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hpos1.le hle) le_rfl)
  have hΦm : scalarRms volume (parabolicCylinder d (θ ^ (m + 1) * R)) φ ≤
      (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * ((θ ^ k) ^ m * ρ ^ m) * U := by
    rw [eφ]
    refine (scalarRms_sub_le_of_memLp hum hmem_m1).trans ?_
    calc _ ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * ((θ ^ k) ^ m * ρ ^ m * U) +
            (θ ^ k) ^ m * ρ ^ m * U :=
          add_le_add (hb1.trans (mul_le_mul_of_nonneg_left hm1 hsq)) hm2'
      _ = _ := by ring
  have hratio : (r / (θ ^ (m + 1) * R)) ^ k * (θ ^ k) ^ m = (r / (θ * R)) ^ k := by
    rw [← pow_mul, mul_comm k m, pow_mul, ← mul_pow]
    congr 1
    rw [pow_succ]
    field_simp
  calc scalarRms volume (parabolicCylinder d r) φ
      ≤ Cg * (r / (θ ^ (m + 1) * R)) ^ k *
          ((Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * ((θ ^ k) ^ m * ρ ^ m) * U) :=
        (hg _ _ ht1 ht2).trans (mul_le_mul_of_nonneg_left hΦm
          (mul_nonneg hCg (pow_nonneg (div_nonneg (hpos1.le.trans ht2) hpos1.le) k)))
    _ = Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) *
          ((r / (θ ^ (m + 1) * R)) ^ k * (θ ^ k) ^ m) * ρ ^ m * U := by ring
    _ = _ := by rw [hratio]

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

/-- The last step of (3.48) at one radius `r ∈ [r₀, R]`: the corrections `Φ_m` along the radii
`θ^m R` (`m < N`, `θ^{N+1} R < r₀ ≤ θ^N R`) give
`‖u - ∑_{m<N} Φ_m‖_{L̲²(Q_r)} ≤ C (r/R)^{k+γ} ‖u‖_{L̲²(Q_R)}`: the main term at the index `j` with
`θ^{j+1} R < r ≤ θ^j R`, and the corrections `m ≥ j` summed with their growth. -/
theorem scalarRms_caloric_iteration_bound {a : CoefficientField d Λ} {k N : ℕ}
    {θ R r r₀ γ Cg : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR0 : 0 < R) (hr₀ : 0 < r₀) (hγ0 : 0 < γ)
    (hCg : 0 ≤ Cg) {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u)
    {Φ : ℕ → Vec d × ℝ → ℝ}
    (hΦ : ∀ m < N, Φ m ∈ caloricGrowthSpace a k ∧ ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (parabolicCylinder d s) (Φ m) ≤
        Cg * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) (Φ m))
    (hb : ∀ j ≤ N, scalarRms volume (parabolicCylinder d (θ ^ j * R))
        (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) ≤
      (θ ^ k) ^ j * (θ ^ γ) ^ j * scalarRms volume (parabolicCylinder d R) u)
    (hNspec : θ ^ (N + 1) * R < r₀) (hNmin : ∀ m < N, r₀ ≤ θ ^ (m + 1) * R)
    (hr₀r : r₀ ≤ r) (hrR : r ≤ R) :
    scalarRms volume (parabolicCylinder d r) (fun z => u z - ∑ m ∈ Finset.range N, Φ m z) ≤
      (Real.sqrt ((1 / θ) ^ (d + 2)) + Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) /
        (1 - θ ^ γ)) * θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) *
        scalarRms volume (parabolicCylinder d R) u := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr₀r
  have hU : 0 ≤ scalarRms volume (parabolicCylinder d R) u := Real.sqrt_nonneg _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = θ ^ γ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact (Real.rpow_pos_of_pos hθ0 γ).le
  have hρ1 : ρ < 1 := by rw [hρ]; exact Real.rpow_lt_one hθ0.le hθ1 hγ0
  rw [← hρ] at hb
  have hθle : ∀ i : ℕ, θ ^ i * R ≤ R := fun i => by
    have : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsolj : ∀ j ≤ N, ∀ t : ℝ, 0 < t → t ≤ R →
      IsCaloricCylinder a t (fun z => u z - ∑ m ∈ Finset.range j, Φ m z) := fun j hj t ht htR =>
    (hu.mono ht.le htR).sub ((sum_mem_caloricGrowthSpace _
      fun m hm => (hΦ m (by have := Finset.mem_range.1 hm; omega)).1).1 t ht)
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
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = r / (θ * R) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hsq : 0 ≤ Real.sqrt ((1 / θ) ^ (d + 2)) := Real.sqrt_nonneg _
  have hmain := scalarRms_caloric_main_term_le (k := k) hθ0 hR0 hr0 hγ0 hU hjspec hjup
    (hsolj j hjN _ (by positivity) (hθle j)).memLp (by rw [← hρ]; exact hb j hjN)
  rw [← hT] at hmain
  have htail : ∀ m ∈ Finset.Ico j N, scalarRms volume (parabolicCylinder d r) (Φ m) ≤
      Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * T ^ k * ρ ^ m *
        scalarRms volume (parabolicCylinder d R) u := by
    intro m hm
    obtain ⟨hjm, hmN⟩ := Finset.mem_Ico.1 hm
    have ht1 : r₀ ≤ θ ^ (m + 1) * R := hNmin m hmN
    have ht2 : θ ^ (m + 1) * R ≤ r := by
      have : θ ^ (m + 1) ≤ θ ^ (j + 1) := pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
      nlinarith
    rw [hT]
    have hbm := hb m (by omega)
    have hbm1 := hb (m + 1) (by omega)
    exact scalarRms_caloric_correction_le hθ0 hθ1 hR0 hr₀ hCg hρ0 hρ1.le hU
      (um := fun z => u z - ∑ i ∈ Finset.range m, Φ i z)
      (um1 := fun z => u z - ∑ i ∈ Finset.range (m + 1), Φ i z)
      (by funext z; rw [Finset.sum_range_succ]; ring)
      (hsolj m (by omega) _ (by positivity) (hθle m)).memLp
      (hsolj (m + 1) (by omega) _ (by positivity) (hθle (m + 1))).memLp
      hbm hbm1 (hΦ m hmN).2 ht1 ht2
  have hmemr : ∀ m, MemLp (if m < N then Φ m else fun _ => (0 : ℝ)) 2
      (volume.restrict (parabolicCylinder d r)) := fun m => by
    by_cases h : m < N
    · simp only [h, ite_true]; exact ((hΦ m h).1.1 r hr0).memLp
    · simp only [h, ite_false]; exact MemLp.zero
  have hS := scalarRms_finset_sum_le_gen (Finset.Ico j N) hmemr (fun _ => (1 : ℝ))
  have e1 : (fun z => ∑ m ∈ Finset.Ico j N, (1 : ℝ) * (if m < N then Φ m else fun _ => 0) z) =
      fun z => ∑ m ∈ Finset.Ico j N, Φ m z := by
    funext z
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [(Finset.mem_Ico.1 hm).2, ite_true, one_mul]
  have e2 : ∀ m ∈ Finset.Ico j N, |(1 : ℝ)| * scalarRms volume (parabolicCylinder d r)
      (if m < N then Φ m else fun _ => 0) = scalarRms volume (parabolicCylinder d r) (Φ m) :=
    fun m hm => by simp only [abs_one, one_mul, (Finset.mem_Ico.1 hm).2, ite_true]
  rw [e1, Finset.sum_congr rfl e2] at hS
  have hsumb : scalarRms volume (parabolicCylinder d r) (fun z => ∑ m ∈ Finset.Ico j N, Φ m z) ≤
      Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * T ^ k * (ρ ^ j / (1 - ρ)) *
        scalarRms volume (parabolicCylinder d R) u := by
    calc _ ≤ ∑ m ∈ Finset.Ico j N, scalarRms volume (parabolicCylinder d r) (Φ m) := hS
      _ ≤ ∑ m ∈ Finset.Ico j N, Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * T ^ k * ρ ^ m *
            scalarRms volume (parabolicCylinder d R) u := Finset.sum_le_sum htail
      _ = Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * T ^ k * (∑ m ∈ Finset.Ico j N, ρ ^ m) *
            scalarRms volume (parabolicCylinder d R) u := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (geom_sum_Ico_le_of_lt_one hρ0 hρ1) (by positivity)) hU
  have hθjT : θ ^ j ≤ T := by
    rw [hT, le_div_iff₀ (by positivity)]
    rw [pow_succ] at hjspec
    nlinarith
  have hρj : T ^ k * ρ ^ j ≤ T ^ ((k : ℝ) + γ) := by
    have e : ρ ^ j = (θ ^ j) ^ γ := by
      rw [hρ, ← Real.rpow_natCast (θ ^ γ) j, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast θ j,
        ← Real.rpow_mul hθ0.le, mul_comm γ]
    rw [e, Real.rpow_add' hT0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hγ0).ne',
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hθjT hγ0.le)
      (pow_nonneg hT0 k)
  have hTβ : T ^ ((k : ℝ) + γ) = θ ^ (-((k : ℝ) + γ)) * (r / R) ^ ((k : ℝ) + γ) := by
    rw [hT, show r / (θ * R) = (r / R) / θ by field_simp, Real.div_rpow (by positivity) hθ0.le,
      Real.rpow_neg hθ0.le]
    ring
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsplit : (fun z => u z - ∑ m ∈ Finset.range N, Φ m z) =
      fun z => (u z - ∑ m ∈ Finset.range j, Φ m z) - ∑ m ∈ Finset.Ico j N, Φ m z := by
    funext z
    rw [← Finset.sum_range_add_sum_Ico _ hjN]
    ring
  have hmemj := (hsolj j hjN r hr0 hrR).memLp
  have hmemsum : MemLp (fun z => ∑ m ∈ Finset.Ico j N, Φ m z) 2
      (volume.restrict (parabolicCylinder d r)) :=
    ((sum_mem_caloricGrowthSpace _
      fun m hm => (hΦ m (Finset.mem_Ico.1 hm).2).1).1 r hr0).memLp
  rw [hsplit, ← hρ]
  have hCgs : 0 ≤ Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) := by positivity
  calc scalarRms volume (parabolicCylinder d r) (fun z => (u z - ∑ m ∈ Finset.range j, Φ m z) -
        ∑ m ∈ Finset.Ico j N, Φ m z)
      ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * T ^ ((k : ℝ) + γ) *
            scalarRms volume (parabolicCylinder d R) u +
          Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * T ^ k * (ρ ^ j / (1 - ρ)) *
            scalarRms volume (parabolicCylinder d R) u :=
        (scalarRms_sub_le_of_memLp hmemj hmemsum).trans (add_le_add hmain hsumb)
    _ ≤ Real.sqrt ((1 / θ) ^ (d + 2)) * T ^ ((k : ℝ) + γ) *
            scalarRms volume (parabolicCylinder d R) u +
          Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) * (T ^ ((k : ℝ) + γ) / (1 - ρ)) *
            scalarRms volume (parabolicCylinder d R) u := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hU)
        rw [mul_assoc (Cg * _), mul_div_assoc']
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρj h1ρ.le) hCgs
    _ = _ := by
        rw [hTβ]
        field_simp

/-- **The implication (3.48) for Theorem 8.12**, deterministic form: for one coefficient field `a`,
the parabolic (3.50) above the scale `r₀` and `(ii)_k` with `r₀` large give `(iii')_k`: every
`u ∈ A(Q_R)`, `R ≥ r₀`, has some `φ ∈ A_k(Q_∞)` with
`‖u - φ‖_{L̲²(Q_r)} ≤ C' (r/R)^{k+1-δ/2} ‖u‖_{L̲²(Q_R)}` for every `r ∈ [r₀, R]`. The parabolic
(3.50) is stated as the library's elliptic one (`caloricFlatness`, the book's (3.50) multiplied by
`(θr)^k`); the smallness conditions on `r₀` are the book's conditions on `H` (3.72), with the
cylinder factor `θ^{-(d+2)/2}`. -/
theorem caloric_implication_348 (k : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (r₀ θ δ C₅₀ C₂ : ℝ),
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
      C₂ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            (Real.sqrt ((1 / θ) ^ (d + 2)) + Cg * (Real.sqrt ((1 / θ) ^ (d + 2)) + 1) /
              (1 - θ ^ (1 - δ / 2))) * θ ^ (-((k : ℝ) + 1 - δ / 2)) *
              (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d R) u := by
  obtain ⟨Cg, hCg, hstep⟩ := exists_caloric_correction_step (d := d) (Λ := Λ) k
  refine ⟨Cg, hCg, ?_⟩
  intro a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2' R hR u hu
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hstep' := hstep a A r₀ θ δ C₅₀ C₂ hr₀ hθ0 hθ1 hδ hδ1 hC₂ H50 Hii hs50 hs2 hs2'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - δ / 2 := ⟨_, rfl⟩
  have hβγ : (k : ℝ) + 1 - δ / 2 = k + γ := by rw [hγ]; ring
  rw [hβγ] at hstep' ⊢
  rw [← hγ]
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hq : θ ^ ((k : ℝ) + γ) = θ ^ k * θ ^ γ := by
    rw [Real.rpow_add hθ0, Real.rpow_natCast]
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
  obtain ⟨Φ, hΦ, hb⟩ := exists_caloric_correction_iteration (a := a) (k := k)
    (fun φ => φ ∈ caloricGrowthSpace a k ∧ ∀ t s : ℝ, r₀ ≤ t → t ≤ s →
      scalarRms volume (parabolicCylinder d s) φ ≤
        Cg * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) φ)
    (fun φ hφ => hφ.1) hθ0 hθ1.le hR0 (Real.rpow_pos_of_pos hθ0 _).le hu N
    (fun j hj v hv => by
      have h := hstep' (θ ^ j * R) (by rw [← mul_assoc, ← pow_succ']; exact hNmin j hj) v hv
      rwa [← mul_assoc, ← pow_succ'] at h)
  simp only [hq, mul_pow] at hb
  refine ⟨fun z => ∑ m ∈ Finset.range N, Φ m z,
    sum_mem_caloricGrowthSpace _ fun m hm => (hΦ m (Finset.mem_range.1 hm)).1, ?_⟩
  intro r hr₀r hrR
  exact scalarRms_caloric_iteration_bound hθ0 hθ1 hR0 hr₀ hγ0 hCg hu hΦ hb hNspec hNmin hr₀r hrR

end QSH
