import QuantitativeStochasticHomogenization.Ch08.Sec04.GrowthIterationTools
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools

/-!
# One step of the parabolic growth iteration in the proof of (3.47)

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815): the proof of (3.47), Steps 1–2
(AKM.txt 6166-6287), for one coefficient field `a`, as in the library's elliptic
`Ch03/Sec03/GrowthIterationHigher.lean` (`flatness_le_of_growth_k`, `growth_core_k`).

Along the radii `r_j = r₀ θ^{-j}`, for a solution `u` in `Q_∞` with
`r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0` and `‖u‖_{L̲²(Q_{r_j})} ≤ M r_j^β` (`β ≤ k + 1`), the parabolic
(3.51) (caloric polynomials of parabolic degree `k + 1`, the hypothesis `H50`) gives (3.56)–(3.57),
`‖u - Ā_{k+1}‖_{L̲²(Q_{r_j})} ≤ C r_j^{β-δ}` (`caloric_flatness_le_of_growth`), and polynomials
`p_j ∈ Ā_{k+1}` with `‖u - p_j‖_{L̲²(Q_{r_j})} ≤ K r_j^σ`, `σ = β - δ`, whose part of parabolic
weight `k + 1` is at most `K r_j^{σ-k-1}` on `Q_1` and whose parts of weight `m ≤ k` change from
`j` to `j + 1` by at most `K r_j^{σ-m}` (`caloric_growth_core`).

Dictionary with the elliptic file: `B_r ↦ Q_r`, `harmonicFlatness ↦ caloricFlatness`,
homogeneous components `↦ parabolicPart` (the parts of parabolic weight `m`), the volume factor
`√(θ^{-d}) ↦ √(θ^{-(d+2)})`, and the bound on the homogeneous parts in (3.27) `↦`
`scalarRms_parabolicPart_le`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

theorem exists_lt_caloricFlatness (A : Mat d) (k : ℕ) (u : Vec d × ℝ → ℝ) (r : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ p ∈ caloricPolys A k,
      scalarRms volume (parabolicCylinder d r) (fun z => u z - p z) <
        caloricFlatness A k u r + ε := by
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  obtain ⟨⟨p, hp⟩, h⟩ := exists_lt_of_ciInf_lt (f := fun p : caloricPolys A k =>
    scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z))
    (lt_add_of_pos_right _ hε)
  exact ⟨p, hp, h⟩

/-- (3.56)–(3.57) under a growth bound, parabolic: `‖u - Ā_{k+1}‖_{L̲²(Q_{r_j})} ≤ C r_j^{β-δ}`. -/
theorem caloric_flatness_le_of_growth {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    {θ C₅ δ X r₀ M β : ℝ} {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X) (hXr : X ≤ r₀)
    (H50 : ∀ r : ℝ, X ≤ r → ∀ v, IsCaloricCylinder a r v →
      caloricFlatness A (k + 1) v (θ * r) ≤
        1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) v r +
          C₅ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v)
    {u : Vec d × ℝ → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsCaloricCylinder a R u) (hM : 0 ≤ M)
    (hβ2 : β ≤ (k : ℝ) + 1)
    (hgrow : ∀ j : ℕ, scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u ≤
      M * (r₀ / θ ^ j) ^ β)
    (j : ℕ) :
    caloricFlatness A (k + 1) u (r₀ / θ ^ j) ≤
      4 / 3 * (C₅ * M * θ ^ (-(β - δ))) * (r₀ / θ ^ j) ^ (β - δ) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = β - δ := ⟨_, rfl⟩
  rw [← hσ]
  have hr₀ : 0 < r₀ := by linarith
  have hr : ∀ j : ℕ, 0 < r₀ / θ ^ j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hrX : ∀ j : ℕ, X ≤ r₀ / θ ^ j := fun j => by
    rw [le_div_iff₀ (pow_pos hθ0 j)]
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have hsucc : ∀ j : ℕ, θ * (r₀ / θ ^ (j + 1)) = r₀ / θ ^ j := fun j => by
    rw [pow_succ]
    field_simp
  have hrσ : ∀ j : ℕ, 0 < (r₀ / θ ^ j) ^ σ := fun j => Real.rpow_pos_of_pos (hr j) σ
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ j,
      y j = caloricFlatness A (k + 1) u (r₀ / θ ^ j) / (r₀ / θ ^ j) ^ σ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₅ * M * θ ^ (-σ) := ⟨_, rfl⟩
  have hθe : ∀ e : ℝ, 0 ≤ e → θ ^ e ≤ 1 := fun e he => Real.rpow_le_one hθ0.le hθ1.le he
  have hl0 : 0 ≤ l := by
    rw [hl]; have := Real.rpow_nonneg hθ0.le (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ); positivity
  have hl4 : l ≤ 1 / 4 := by
    have := hθe (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ) (by rw [hσ]; push_cast; linarith)
    rw [hl]
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg hC₅ hM) (Real.rpow_nonneg hθ0.le _)
  have hrec : ∀ j, y j ≤ l * y (j + 1) + K := by
    intro j
    have h1 := H50 (r₀ / θ ^ (j + 1)) (hrX (j + 1)) u (hsol _ (hr (j + 1)))
    rw [hsucc j] at h1
    have h2 : (r₀ / θ ^ (j + 1)) ^ (-δ) *
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ (j + 1))) u ≤
        M * (r₀ / θ ^ (j + 1)) ^ σ := by
      calc _ ≤ (r₀ / θ ^ (j + 1)) ^ (-δ) * (M * (r₀ / θ ^ (j + 1)) ^ β) :=
            mul_le_mul_of_nonneg_left (hgrow (j + 1)) (Real.rpow_nonneg (hr _).le _)
        _ = M * (r₀ / θ ^ (j + 1)) ^ σ := by
            rw [hσ, sub_eq_neg_add, Real.rpow_add (hr _)]
            ring
    have e1 : (r₀ / θ ^ (j + 1)) ^ σ = (r₀ / θ ^ j) ^ σ * θ ^ (-σ) := by
      rw [radius_rpow hθ0 hr₀, radius_rpow hθ0 hr₀, pow_succ]
      ring
    have e2 : θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) =
        θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ) * θ ^ σ := by
      rw [← Real.rpow_add hθ0]
      congr 1
      ring
    have e3 : caloricFlatness A (k + 1) u (r₀ / θ ^ (j + 1)) =
        y (j + 1) * (r₀ / θ ^ (j + 1)) ^ σ := by
      rw [hy, div_mul_cancel₀ _ (hrσ (j + 1)).ne']
    have e4 : θ ^ σ * θ ^ (-σ) = 1 := by
      rw [← Real.rpow_add hθ0, add_neg_cancel, Real.rpow_zero]
    rw [hy, div_le_iff₀ (hrσ j)]
    calc caloricFlatness A (k + 1) u (r₀ / θ ^ j)
        ≤ 1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
            caloricFlatness A (k + 1) u (r₀ / θ ^ (j + 1)) +
          C₅ * ((r₀ / θ ^ (j + 1)) ^ (-δ) *
            scalarRms volume (parabolicCylinder d (r₀ / θ ^ (j + 1))) u) := by
          rw [← mul_assoc C₅]; exact h1
      _ ≤ 1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
            caloricFlatness A (k + 1) u (r₀ / θ ^ (j + 1)) +
          C₅ * (M * (r₀ / θ ^ (j + 1)) ^ σ) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h2 hC₅)
      _ = (l * y (j + 1) + K) * (r₀ / θ ^ j) ^ σ := by
          rw [e3, e1, e2, hl, hK]
          linear_combination (1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ) * y (j + 1) *
            (r₀ / θ ^ j) ^ σ) * e4
  have hflat0 : ∀ j, caloricFlatness A (k + 1) u (r₀ / θ ^ j) ≤
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u := by
    intro j
    have := caloricFlatness_le (A := A) (k := k + 1) u (r₀ / θ ^ j)
      (zero_mem_caloricPolys A (k + 1))
    simpa using this
  have hB : ∀ j, y j ≤ (M * r₀ ^ δ) * (θ ^ (-δ)) ^ j := by
    intro j
    rw [hy, div_le_iff₀ (hrσ j)]
    have e : (M * r₀ ^ δ) * (θ ^ (-δ)) ^ j * (r₀ / θ ^ j) ^ σ = M * (r₀ / θ ^ j) ^ β := by
      rw [mul_assoc M, ← radius_rpow hθ0 hr₀, mul_assoc, ← Real.rpow_add (hr j), hσ]
      congr 2
      ring
    rw [e]
    exact (hflat0 j).trans (hgrow j)
  have hlρ : l * θ ^ (-δ) < 1 := by
    have e : l * θ ^ (-δ) = 1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ + -δ) := by
      rw [hl, mul_assoc, ← Real.rpow_add hθ0]
    rw [e]
    have := hθe (((k + 1 : ℕ) : ℝ) + 1 - δ / 2 - σ + -δ) (by rw [hσ]; push_cast; linarith)
    linarith
  have hyj := le_of_le_mul_succ_add hl0 (by linarith) hK0 (Real.rpow_nonneg hθ0.le _) hlρ hrec
    hB j
  have h43 : K / (1 - l) ≤ 4 / 3 * K := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl4 hK0]
  rw [hy, div_le_iff₀ (hrσ j)] at hyj
  rw [← hK]
  calc _ ≤ K / (1 - l) * (r₀ / θ ^ j) ^ σ := hyj
    _ ≤ 4 / 3 * K * (r₀ / θ ^ j) ^ σ := mul_le_mul_of_nonneg_right h43 (hrσ j).le

/-- **One step of the parabolic growth iteration** (Steps 1–2 of the proof of (3.47), every `k`,
with cylinders): the parabolic copy of `growth_core_k`. -/
theorem caloric_growth_core {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    {θ C₅ δ X r₀ M β : ℝ} {k : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₅ : 0 ≤ C₅) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX1 : 1 ≤ X) (hXr : X ≤ r₀)
    (H50 : ∀ r : ℝ, X ≤ r → ∀ v, IsCaloricCylinder a r v →
      caloricFlatness A (k + 1) v (θ * r) ≤
        1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) v r +
          C₅ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v)
    {u : Vec d × ℝ → ℝ} (hsol : ∀ R : ℝ, 0 < R → IsCaloricCylinder a R u)
    (hu2 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) u)
      atTop (𝓝 0))
    (hM : 0 ≤ M) (hβ2 : β ≤ (k : ℝ) + 1)
    (hgrow : ∀ j : ℕ, scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u ≤
      M * (r₀ / θ ^ j) ^ β) :
    ∃ (P : ℕ → MvPolynomial (Option (Fin d)) ℝ) (K : ℝ), 0 ≤ K ∧ ∀ j : ℕ,
      parabolicDegree (P j) ≤ k + 1 ∧ evalSpaceTime (P j) ∈ caloricPolys A (k + 1) ∧
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
          (fun z => u z - evalSpaceTime (P j) z) ≤ K * (r₀ / θ ^ j) ^ (β - δ) ∧
      scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)) ≤
        K * (r₀ / θ ^ j) ^ (β - δ - (k + 1)) ∧
      ∀ m : ℕ, m ≤ k → scalarRms volume (parabolicCylinder d 1)
          (fun z => parabolicPart (P j) m z - parabolicPart (P (j + 1)) m z) ≤
        K * (r₀ / θ ^ j) ^ (β - δ - m) := by
  have hr₀ : 0 < r₀ := by linarith
  have hr : ∀ j : ℕ, 0 < r₀ / θ ^ j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hrmono : ∀ j : ℕ, r₀ / θ ^ j ≤ r₀ / θ ^ (j + 1) := fun j =>
    div_le_div_of_nonneg_left hr₀.le (pow_pos hθ0 (j + 1))
      (pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ j))
  have hratio : ∀ j : ℕ, (r₀ / θ ^ (j + 1)) / (r₀ / θ ^ j) = θ⁻¹ := fun j => by
    rw [pow_succ]
    field_simp
  have hF := caloric_flatness_le_of_growth (A := A) hθ0 hθ1 hC₅ hδ0 hδ1 hX1 hXr H50 hsol hM hβ2
    hgrow
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = β - δ := ⟨_, rfl⟩
  rw [← hσ]
  rw [← hσ] at hF
  have hσ2 : σ < (k : ℝ) + 1 := by rw [hσ]; linarith
  obtain ⟨KF, hKF⟩ : ∃ KF, KF = 4 / 3 * (C₅ * M * θ ^ (-σ)) := ⟨_, rfl⟩
  have hKF0 : 0 ≤ KF := by
    rw [hKF]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC₅ hM) (Real.rpow_nonneg hθ0.le _))
  rw [← hKF] at hF
  -- near-minimizers in `Ā_{k+1}`
  have hex : ∀ j : ℕ, ∃ p ∈ caloricPolys A (k + 1),
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) (fun z => u z - p z) <
        caloricFlatness A (k + 1) u (r₀ / θ ^ j) + (r₀ / θ ^ j) ^ σ :=
    fun j => exists_lt_caloricFlatness A (k + 1) u _ (Real.rpow_pos_of_pos (hr j) σ)
  choose p hpA hpe using hex
  choose P hPdeg hPe using fun j => (hpA j).1
  have hmemP : ∀ j (R : ℝ), MemLp (evalSpaceTime (P j)) 2
      (volume.restrict (parabolicCylinder d R)) :=
    fun j R => memLp_parabolicCylinder_evalSpaceTime (P j) R
  have hmemu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (parabolicCylinder d R)) :=
    fun R hR => (hsol R hR).memLp
  have he : ∀ j : ℕ, scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
      (fun z => u z - evalSpaceTime (P j) z) ≤ (KF + 1) * (r₀ / θ ^ j) ^ σ := by
    intro j
    have e : (fun z => u z - evalSpaceTime (P j) z) = fun z => u z - p j z :=
      funext fun z => by rw [hPe j z]
    rw [e]
    have h1 := hpe j
    have h2 := hF j
    linarith
  -- increments of the polynomials
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.sqrt ((θ⁻¹) ^ (d + 2)) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Real.sqrt_nonneg _
  have hθσ : 0 ≤ θ ^ (-σ) := Real.rpow_nonneg hθ0.le _
  obtain ⟨KD, hKD⟩ : ∃ KD, KD = (KF + 1) * (1 + κ * θ ^ (-σ)) := ⟨_, rfl⟩
  have hKD0 : 0 ≤ KD := by
    rw [hKD]
    exact mul_nonneg (by linarith) (by have := mul_nonneg hκ0 hθσ; linarith)
  have hrσsucc : ∀ j : ℕ, (r₀ / θ ^ (j + 1)) ^ σ = (r₀ / θ ^ j) ^ σ * θ ^ (-σ) := fun j => by
    rw [radius_rpow hθ0 hr₀, radius_rpow hθ0 hr₀, pow_succ]
    ring
  have hdiff : ∀ j : ℕ, scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
      (fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z) ≤
        KD * (r₀ / θ ^ j) ^ σ := by
    intro j
    have h1 : scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
        (fun z => u z - evalSpaceTime (P (j + 1)) z) ≤
        κ * scalarRms volume (parabolicCylinder d (r₀ / θ ^ (j + 1)))
          (fun z => u z - evalSpaceTime (P (j + 1)) z) := by
      have h := scalarRms_parabolicCylinder_le
        (f := fun z => u z - evalSpaceTime (P (j + 1)) z) (hr j)
        (hrmono j) ((hmemu _ (hr (j + 1))).sub (hmemP (j + 1) _))
      rwa [hratio j, ← hκ] at h
    have h2 : scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
        (fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z) ≤
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
          (fun z => u z - evalSpaceTime (P (j + 1)) z) +
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
          (fun z => u z - evalSpaceTime (P j) z) := by
      calc _ = scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
            (fun z => (u z - evalSpaceTime (P (j + 1)) z) - (u z - evalSpaceTime (P j) z)) := by
            congr 1
            funext z
            ring
        _ ≤ _ := scalarRms_sub_le_of_memLp (f := fun z => u z - evalSpaceTime (P (j + 1)) z)
            (g := fun z => u z - evalSpaceTime (P j) z)
            ((hmemu _ (hr j)).sub (hmemP (j + 1) _)) ((hmemu _ (hr j)).sub (hmemP j _))
    have h4 := he (j + 1)
    rw [hrσsucc j] at h4
    have e : κ * ((KF + 1) * ((r₀ / θ ^ j) ^ σ * θ ^ (-σ))) + (KF + 1) * (r₀ / θ ^ j) ^ σ =
        KD * (r₀ / θ ^ j) ^ σ := by
      rw [hKD]
      ring
    calc _ ≤ _ := h2
      _ ≤ κ * ((KF + 1) * ((r₀ / θ ^ j) ^ σ * θ ^ (-σ))) + (KF + 1) * (r₀ / θ ^ j) ^ σ :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 hκ0)) (he j)
      _ = _ := e
  -- parts of the increments, by the parabolic (3.27)
  obtain ⟨C27, hC27, h27⟩ := scalarRms_parabolicPart_le (d := d) (k + 1)
  have hcomp : ∀ j : ℕ, ∀ m : ℕ, m ≤ k + 1 → (r₀ / θ ^ j) ^ m *
      scalarRms volume (parabolicCylinder d 1)
        (fun z => parabolicPart (P j) m z - parabolicPart (P (j + 1)) m z) ≤
        C27 * KD * (r₀ / θ ^ j) ^ σ := by
    intro j m hm
    have hD := parabolicDegree_sub_le (hPdeg j) (hPdeg (j + 1))
    have h2 := h27 (P j - P (j + 1)) hD m hm _ (hr j)
    rw [scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate (P j - P (j + 1)) m)
      (hr j)] at h2
    have e1 : parabolicPart (P j - P (j + 1)) m =
        fun z => parabolicPart (P j) m z - parabolicPart (P (j + 1)) m z :=
      funext fun z => parabolicPart_sub (hPdeg j) (hPdeg (j + 1)) hm z
    have e2 : evalSpaceTime (P j - P (j + 1)) =
        fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z :=
      funext fun z => by simp only [evalSpaceTime, map_sub]
    rw [e1, e2] at h2
    calc _ ≤ _ := h2
      _ ≤ C27 * (KD * (r₀ / θ ^ j) ^ σ) := mul_le_mul_of_nonneg_left (hdiff j) hC27
      _ = _ := by ring
  have hinc : ∀ m : ℕ, m ≤ k + 1 → ∀ j : ℕ, scalarRms volume (parabolicCylinder d 1)
      (fun z => parabolicPart (P j) m z - parabolicPart (P (j + 1)) m z) ≤
        C27 * KD * (r₀ / θ ^ j) ^ (σ - m) :=
    fun m hm j => le_mul_rpow_sub_of_pow_mul_le (hr j) (hcomp j m hm)
  -- the part of weight `k + 1`
  obtain ⟨aq, haq⟩ : ∃ aq : ℕ → ℝ, ∀ j,
      aq j = scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hmem1 : ∀ m j, MemLp (parabolicPart (P j) m) 2
      (volume.restrict (parabolicCylinder d 1)) := fun m j => memLp_parabolicPart _ m 1
  have hθ2σ : θ ^ ((k : ℝ) + 1 - σ) < 1 := Real.rpow_lt_one hθ0.le hθ1 (by linarith)
  have hθ2σ0 : 0 ≤ θ ^ ((k : ℝ) + 1 - σ) := Real.rpow_nonneg hθ0.le _
  have hr2 : ∀ j : ℕ, (r₀ / θ ^ j) ^ (σ - (k + 1)) =
      r₀ ^ (σ - (k + 1)) * (θ ^ ((k : ℝ) + 1 - σ)) ^ j := fun j => by
    rw [radius_rpow hθ0 hr₀, neg_sub]
  have hdist : ∀ j, dist (aq j) (aq (j + 1)) ≤
      (C27 * KD * r₀ ^ (σ - (k + 1))) * (θ ^ ((k : ℝ) + 1 - σ)) ^ j := by
    intro j
    have h := hinc (k + 1) le_rfl j
    push_cast at h
    rw [hr2] at h
    rw [Real.dist_eq, haq, haq]
    exact (abs_scalarRms_sub_le_gen (hmem1 (k + 1) j) (hmem1 (k + 1) (j + 1))).trans
      (h.trans_eq (by ring))
  have hrtend : Tendsto (fun j : ℕ => r₀ / θ ^ j) atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hθ0).2 hθ1)).const_mul_atTop hr₀
    refine h.congr fun j => ?_
    rw [inv_pow, div_eq_mul_inv]
  have haq0 : Tendsto aq atTop (𝓝 0) := by
    have hup : ∀ j, aq j ≤ C27 * (((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) +
        C27 * (KF + 1) * r₀ ^ (σ - (k + 1)) * (θ ^ ((k : ℝ) + 1 - σ)) ^ j := by
      intro j
      have hD := h27 (P j) (hPdeg j) (k + 1) le_rfl _ (hr j)
      rw [scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate (P j) (k + 1)) (hr j),
        ← haq j] at hD
      have hp := scalarRms_le_add_of_sub_gen (hmemu _ (hr j)) (hmemP j (r₀ / θ ^ j))
      have h3 : (r₀ / θ ^ j) ^ (k + 1) * aq j ≤
          C27 * (scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u +
            (KF + 1) * (r₀ / θ ^ j) ^ σ) :=
        hD.trans (mul_le_mul_of_nonneg_left (hp.trans (add_le_add (le_refl _) (he j))) hC27)
      have hr2' : 0 < (r₀ / θ ^ j) ^ (k + 1) := pow_pos (hr j) (k + 1)
      have e : (r₀ / θ ^ j) ^ σ / (r₀ / θ ^ j) ^ (k + 1) =
          r₀ ^ (σ - (k + 1)) * (θ ^ ((k : ℝ) + 1 - σ)) ^ j := by
        rw [← hr2, Real.rpow_sub (hr j),
          show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [← le_div_iff₀' hr2'] at h3
      calc aq j ≤ _ := h3
        _ = C27 * (((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
              scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) +
            C27 * (KF + 1) * ((r₀ / θ ^ j) ^ σ / (r₀ / θ ^ j) ^ (k + 1)) := by
          field_simp
        _ = _ := by rw [e]; ring
    have hlim : Tendsto (fun j : ℕ => C27 * (((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) +
        C27 * (KF + 1) * r₀ ^ (σ - (k + 1)) * (θ ^ ((k : ℝ) + 1 - σ)) ^ j) atTop (𝓝 0) := by
      have h1 := (hu2.comp hrtend).const_mul C27
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ2σ0 hθ2σ).const_mul
        (C27 * (KF + 1) * r₀ ^ (σ - (k + 1)))
      simpa [Function.comp_def] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => ?_) hup
    rw [haq]
    exact Real.sqrt_nonneg _
  have htail : ∀ j, aq j ≤ C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)) *
      (r₀ / θ ^ j) ^ (σ - (k + 1)) := by
    intro j
    have h := dist_le_of_le_geometric_of_tendsto (θ ^ ((k : ℝ) + 1 - σ))
      (C27 * KD * r₀ ^ (σ - (k + 1))) hθ2σ hdist haq0 j
    rw [Real.dist_eq, sub_zero] at h
    rw [hr2]
    calc aq j ≤ |aq j| := le_abs_self _
      _ ≤ _ := h
      _ = _ := by ring
  -- the constant
  have h1θ : 0 < 1 - θ ^ ((k : ℝ) + 1 - σ) := by linarith
  refine ⟨P, (KF + 1) + C27 * KD + C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)),
    by have := mul_nonneg hC27 hKD0; have := div_nonneg this h1θ.le; linarith, fun j => ?_⟩
  have hc1 : KF + 1 ≤ (KF + 1) + C27 * KD + C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)) := by
    have := mul_nonneg hC27 hKD0; have := div_nonneg this h1θ.le; linarith
  have hc2 : C27 * KD ≤ (KF + 1) + C27 * KD + C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)) := by
    have := div_nonneg (mul_nonneg hC27 hKD0) h1θ.le; linarith
  have hc3 : C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)) ≤
      (KF + 1) + C27 * KD + C27 * KD / (1 - θ ^ ((k : ℝ) + 1 - σ)) := by
    have := mul_nonneg hC27 hKD0; linarith
  have hnn : ∀ e : ℝ, 0 ≤ (r₀ / θ ^ j) ^ e := fun e => Real.rpow_nonneg (hr j).le e
  have hPA : evalSpaceTime (P j) ∈ caloricPolys A (k + 1) := by
    have e : evalSpaceTime (P j) = p j := funext fun z => (hPe j z).symm
    rw [e]
    exact hpA j
  refine ⟨hPdeg j, hPA, (he j).trans (mul_le_mul_of_nonneg_right hc1 (hnn _)), ?_,
    fun m hm => ?_⟩
  · rw [← haq]
    exact (htail j).trans (mul_le_mul_of_nonneg_right hc3 (hnn _))
  · have h := hinc m (by omega) j
    exact h.trans (mul_le_mul_of_nonneg_right hc2 (hnn _))

end QSH
