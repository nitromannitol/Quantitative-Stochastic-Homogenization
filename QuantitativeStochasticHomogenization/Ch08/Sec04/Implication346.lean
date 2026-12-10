import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication347
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools
import QuantitativeStochasticHomogenization.Ch08.Sec04.Bound353
import QuantitativeStochasticHomogenization.Ch08.Sec04.SolutionLimit
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812
import QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11

/-!
# Section 8.4: the implication (3.46) for Theorem 8.12

Armstrong–Kuusi–Mourrat, Theorem 8.12 (AKM 19806-19814: the proof of Theorem 3.8 with balls
replaced by parabolic cylinders), the implication (3.46), `(i)_{k-1}`, `(ii)_{k-1}` and
`(iii')_{k-1}` imply `(ii)_k`, by its printed proof (AKM 6051-6156), on the cylinders
`Q_r = B_r × (-r², 0]` and the radii `r_m = θ^{-m} r₀`. Here `(iii')_{k-1}` is the weaker form
(3.45) of `(iii)_{k-1}` (AKM 5995-6002), with the factor `(r/R)^{(k-1)+1-δ/2}`. That is the form
that (3.48) at `k - 1` supplies (`caloric_implication_348`), and the form the proof uses
(AKM 6067-6071).

* The reduction to a homogeneous `q` (AKM 6051-6053, "Due to (ii)_{k-1} and (3.27), we may
  assume ... (π_k - π_{k-1}) q = q"): `caloric_implication_346`.
* Step 1, (3.53): `caloric_bound_353` (`Bound353.lean`). Step 2, the limit:
  `caloric_solution_limit` (`SolutionLimit.lean`). Both on the homogeneous part:
  `caloric_346_homogeneous`.

As in `caloric_implication_347`, the statement is deterministic: one coefficient field `a`, the
order-`(k-1)` statements and (3.52) (Theorem 8.3 in the parabolic proof) are hypotheses above
`r₀`. The growth of `Ā_{k-1}` used in the display of AKM 6085-6088 comes from (3.27)
(`caloricPolys_scalarRms_growth`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Tools -/

/-- `A_k(Q_∞) ⊆ A_l(Q_∞)` for `k ≤ l`. -/
theorem caloricGrowthSpace_mono {Λ : ℝ} {a : CoefficientField d Λ} {k l : ℕ} (hkl : k ≤ l)
    {u : Vec d × ℝ → ℝ} (hu : u ∈ caloricGrowthSpace a k) : u ∈ caloricGrowthSpace a l := by
  refine ⟨hu.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu.2 ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr (by omega))

/-- **The growth of `Ā_k`** from (3.27) (AKM 5612-5616) and the homogeneity of the parts: for
`p ∈ Ā_k`, `t ≥ 1`, `‖p‖_{L̲²(Q_{tρ})} ≤ C t^k ‖p‖_{L̲²(Q_ρ)}`. -/
theorem caloricPolys_scalarRms_growth (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ' →
      ∀ p ∈ caloricPolys A k, ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
        scalarRms volume (parabolicCylinder d (t * ρ)) p ≤
          C * t ^ k * scalarRms volume (parabolicCylinder d ρ) p := by
  obtain ⟨C, hC, h27⟩ := caloric_equation_3_27 d hΛ' k
  refine ⟨C, hC, fun A hAs hbA p hp t ρ hρ ht => ?_⟩
  obtain ⟨⟨P, hP, hpe⟩, hc⟩ := hp
  have hpP : p = evalSpaceTime P := funext hpe
  subst hpP
  have hPA : evalSpaceTime P ∈ caloricPolys A k := ⟨⟨P, hP, fun z => rfl⟩, hc⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have h1 := (h27 A hAs hbA P hP hPA (t * ρ) (mul_pos ht0 hρ)).1
  have h2 := (h27 A hAs hbA P hP hPA ρ hρ).2
  have hpart : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (parabolicCylinder d (t * ρ)) (parabolicPart P m) ≤
        t ^ k * scalarRms volume (parabolicCylinder d ρ) (parabolicPart P m) := by
    intro m hm
    rw [scalarRms_parabolicCylinder_dilate_homogeneous (fun l _ z => parabolicPart_dilate P m l z)
      ht0 hρ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) (Real.sqrt_nonneg _)
  calc scalarRms volume (parabolicCylinder d (t * ρ)) (evalSpaceTime P)
      ≤ ∑ m ∈ Finset.range (k + 1),
          scalarRms volume (parabolicCylinder d (t * ρ)) (parabolicPart P m) := h1
    _ ≤ ∑ m ∈ Finset.range (k + 1),
          t ^ k * scalarRms volume (parabolicCylinder d ρ) (parabolicPart P m) :=
        Finset.sum_le_sum hpart
    _ = t ^ k * ∑ m ∈ Finset.range (k + 1),
          scalarRms volume (parabolicCylinder d ρ) (parabolicPart P m) := by
        rw [Finset.mul_sum]
    _ ≤ t ^ k * (C * scalarRms volume (parabolicCylinder d ρ) (evalSpaceTime P)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * t ^ k * scalarRms volume (parabolicCylinder d ρ) (evalSpaceTime P) := by ring

/-- Every `s ≥ r₀` lies in some `[θ r_n, r_n]`, `r_n = θ^{-n} r₀`. -/
theorem exists_radius_between {θ r₀ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀)
    (hs : r₀ ≤ s) : ∃ n : ℕ, s ≤ θ⁻¹ ^ n * r₀ ∧ θ⁻¹ ^ n * r₀ ≤ θ⁻¹ * s := by
  have h1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).2 hθ1
  have hex : ∃ n : ℕ, s ≤ θ⁻¹ ^ n * r₀ :=
    (((tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const hr₀).eventually_ge_atTop s).exists
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    nlinarith [inv_pos.2 hθ0]
  · have hmin : ¬ s ≤ θ⁻¹ ^ (Nat.find hex - 1) * r₀ := Nat.find_min hex (by omega)
    have e : θ⁻¹ ^ Nat.find hex * r₀ = θ⁻¹ * (θ⁻¹ ^ (Nat.find hex - 1) * r₀) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
    rw [e]
    exact mul_le_mul_of_nonneg_left (not_le.1 hmin).le (inv_pos.2 hθ0).le

/-- The constant of (3.53) (`caloric_bound_353`, first conjunct). -/
def caloric353Constant (d k : ℕ) (θ δ C₅₂ C₃ C₂₇ : ℝ) : ℝ :=
  C₅₂ + C₃ * (C₅₂ * (Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k + 1)) / (1 - θ ^ (δ / 2)) +
    4 * C₂₇ * (1 + C₃) * (C₅₂ * (Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k + 1)) / (1 - θ ^ (1 - δ))

/-- The constant of (3.46) for homogeneous `q`: that of (3.53), times the passage from the radii
`r_j` to every radius. -/
def caloric346Constant (d k : ℕ) (θ δ C₅₂ C₃ C₂₇ : ℝ) : ℝ :=
  Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k * caloric353Constant d k θ δ C₅₂ C₃ C₂₇

theorem caloric353Constant_nonneg {k : ℕ} {θ δ C₅₂ C₃ C₂₇ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₅₂ : 0 ≤ C₅₂) (hC₃ : 0 ≤ C₃) (hC₂₇ : 0 ≤ C₂₇) :
    0 ≤ caloric353Constant d k θ δ C₅₂ C₃ C₂₇ := by
  have h1 : 0 < 1 - θ ^ (δ / 2) := sub_pos.2 (Real.rpow_lt_one hθ0.le hθ1 (by linarith))
  have h2 : 0 < 1 - θ ^ (1 - δ) := sub_pos.2 (Real.rpow_lt_one hθ0.le hθ1 (by linarith))
  unfold caloric353Constant
  positivity

/-! ## The homogeneous case: Steps 1 and 2 -/

/-- **(3.46) for a homogeneous `q`** (AKM 6054-6156, with cylinders). For `q ∈ Ā_k` with
`q(l x, l² t) = l^k q(x, t)`: Step 1 takes `u_m ∈ A(Q_{r_m})` with (3.52) (`H52`), `φ_m` by
`(iii')_{k-1}` for `w_m = u_{m+1} - u_m` (`Hiii`, with the printed factor `(r/R)^{k-δ/2}`,
(3.45), AKM 6067-6071), `p_m` by `(i)_{k-1}` for `φ_m` (`Hi`), and (3.53) for
`v_n = u_n - Σ_{m<n} φ_m` (`caloric_bound_353`). Step 2 gives the limit `u` of the `v_n`,
caloric on every cylinder, with the bound on the `r_j` (`caloric_solution_limit`). The bound
for every `s ≥ r₀` ("for every `r ⩾ R₀`") follows by comparing `Q_s` with `Q_{r_n}`,
`θ r_n ≤ s ≤ r_n`. Then `‖u‖_{L̲²(Q_s)} ≤ C s^k`, so `u ∈ A_k(Q_∞)`. -/
theorem caloric_346_homogeneous {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {A : Mat d} {k : ℕ} (hk : 1 ≤ k) {θ δ r₀ C₅₂ C₁ C₃ Cg : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr₀ : 0 < r₀) (hC₅₂ : 0 ≤ C₅₂) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hCg : 0 ≤ Cg) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2)
    (hgrow : ∀ p ∈ caloricPolys A (k - 1), ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
      scalarRms volume (parabolicCylinder d (t * ρ)) p ≤
        Cg * t ^ (k - 1) * scalarRms volume (parabolicCylinder d ρ) p)
    (Hi : ∀ φ ∈ caloricGrowthSpace a (k - 1), ∃ p ∈ caloricPolys A (k - 1), ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
        C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p)
    (Hiii : ∀ R : ℝ, r₀ ≤ R → ∀ w, IsCaloricCylinder a R w → ∃ φ ∈ caloricGrowthSpace a (k - 1),
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (parabolicCylinder d r) (fun z => w z - φ z) ≤
          C₃ * (r / R) ^ (((k - 1 : ℕ) : ℝ) + 1 - δ / 2) *
            scalarRms volume (parabolicCylinder d R) w)
    {q : Vec d × ℝ → ℝ} (hq : ∀ (l : ℝ) (z : Vec d × ℝ), q (l • z.1, l ^ 2 * z.2) = l ^ k * q z)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (parabolicCylinder d r)))
    (H52 : ∀ m : ℕ, ∃ u, IsCaloricCylinder a (θ⁻¹ ^ m * r₀) u ∧
      scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀)) (fun z => u z - q z) ≤
        C₅₂ * (θ⁻¹ ^ m * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀)) q) :
    ∃ u ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => u z - q z) ≤
        caloric346Constant d k θ δ C₅₂ C₃ Cg * s ^ (-δ) *
          scalarRms volume (parabolicCylinder d s) q := by
  set r : ℕ → ℝ := fun m => θ⁻¹ ^ m * r₀ with hrdef
  have h1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).2 hθ1
  have hr : ∀ m, 0 < r m := fun m => by positivity
  have hrm : Monotone r := fun i j h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le h) hr₀.le
  have hr₀r : ∀ m, r₀ ≤ r m := fun m => by
    have := hrm (Nat.zero_le m)
    simpa [hrdef] using this
  -- Step 1
  choose u hu using H52
  have hw : ∀ m, IsCaloricCylinder a (r m) (fun z => u (m + 1) z - u m z) := fun m =>
    ((hu (m + 1)).1.mono (hr m).le (hrm (Nat.le_succ m))).sub (hu m).1
  choose φ hφA hφb using fun m => Hiii (r m) (hr₀r m) _ (hw m)
  choose p hpA hpb using fun m => Hi (φ m) (hφA m)
  have hφ' : ∀ m, φ m ∈ caloricGrowthSpace a (k - 1) ∧ ∀ s : ℝ, r₀ ≤ s → s ≤ θ⁻¹ ^ m * r₀ →
      scalarRms volume (parabolicCylinder d s) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * (s / (θ⁻¹ ^ m * r₀)) ^ ((k : ℝ) - δ / 2) *
          scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀))
            (fun x => u (m + 1) x - u m x) := by
    have e : ((k - 1 : ℕ) : ℝ) + 1 - δ / 2 = (k : ℝ) - δ / 2 := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    refine fun m => ⟨hφA m, fun s hs hsR => ?_⟩
    have h := hφb m s hs hsR
    rwa [e] at h
  have h353 := caloric_bound_353 hθ0 hθ1 hk (fun t _ z => hq t z) hqL2 hr₀ hδ0 hδ1 hC₅₂ hC₃ hC₁
    hCg hsmall u φ p hu hφ' (fun m => ⟨hpA m, hpb m⟩)
    (fun m t ρ hρ ht => hgrow (p m) (hpA m) t ρ hρ ht)
  -- Step 2
  set K := caloric353Constant d k θ δ C₅₂ C₃ Cg
  have hK : 0 ≤ K := caloric353Constant_nonneg hθ0 hθ1 hδ0 hδ1 hC₅₂ hC₃ hCg
  have hv : ∀ n, IsCaloricCylinder a (θ⁻¹ ^ n * r₀)
      (fun x => u n x - ∑ m ∈ Finset.range n, φ m x) := fun n =>
    (hu n).1.sub ((sum_mem_caloricGrowthSpace (Finset.range n) fun m _ => hφA m).1 _ (hr n))
  obtain ⟨U, hUcal, hUb⟩ := caloric_solution_limit hΛ hd a hθ0 hθ1 hr₀ hqL2
    (fun n x => u n x - ∑ m ∈ Finset.range n, φ m x) hv (K := K) h353.1
  -- every radius `s ≥ r₀`
  have hall : ∀ s : ℝ, r₀ ≤ s →
      scalarRms volume (parabolicCylinder d s) (fun z => U z - q z) ≤
        caloric346Constant d k θ δ C₅₂ C₃ Cg * s ^ (-δ) *
          scalarRms volume (parabolicCylinder d s) q := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    obtain ⟨n, hsn, hns⟩ := exists_radius_between hθ0 hθ1 hr₀ hs
    have hmem : MemLp (fun z => U z - q z) 2 (volume.restrict (parabolicCylinder d (r n))) :=
      (hUcal _ (hr n)).memLp.sub (hqL2 _ (hr n))
    have hvol := scalarRms_parabolicCylinder_le hs0 hsn hmem
    have hratio : r n / s ≤ θ⁻¹ := by
      rw [div_le_iff₀ hs0]
      linarith
    have hsq : Real.sqrt ((r n / s) ^ (d + 2)) ≤ Real.sqrt (θ⁻¹ ^ (d + 2)) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (div_pos (hr n) hs0).le hratio _)
    have hq_n : scalarRms volume (parabolicCylinder d (r n)) q ≤
        θ⁻¹ ^ k * scalarRms volume (parabolicCylinder d s) q := by
      have e : r n = (r n / s) * s := by field_simp
      rw [e, scalarRms_parabolicCylinder_dilate_homogeneous (fun t _ z => hq t z)
        (div_pos (hr n) hs0) hs0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos (hr n) hs0).le hratio k)
        (Real.sqrt_nonneg _)
    have hrδ : r n ^ (-δ) ≤ s ^ (-δ) := Real.rpow_le_rpow_of_nonpos hs0 hsn (by linarith)
    have hb := hUb n
    have hU0 : 0 ≤ scalarRms volume (parabolicCylinder d (r n)) (fun z => U z - q z) :=
      Real.sqrt_nonneg _
    calc scalarRms volume (parabolicCylinder d s) (fun z => U z - q z)
        ≤ Real.sqrt (θ⁻¹ ^ (d + 2)) *
            scalarRms volume (parabolicCylinder d (r n)) (fun z => U z - q z) :=
          hvol.trans (mul_le_mul_of_nonneg_right hsq hU0)
      _ ≤ Real.sqrt (θ⁻¹ ^ (d + 2)) *
            (K * s ^ (-δ) * (θ⁻¹ ^ k * scalarRms volume (parabolicCylinder d s) q)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (Real.sqrt_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrδ hK) hq_n (Real.sqrt_nonneg _)
            (mul_nonneg hK (by positivity))
      _ = caloric346Constant d k θ δ C₅₂ C₃ Cg * s ^ (-δ) *
            scalarRms volume (parabolicCylinder d s) q := by
          unfold caloric346Constant
          ring
  refine ⟨U, ⟨hUcal, ?_⟩, hall⟩
  -- `U ∈ A_k(Q_∞)`: `‖U‖_{L̲²(Q_s)} ≤ B s^k`
  set C' := caloric346Constant d k θ δ C₅₂ C₃ Cg
  have hC' : 0 ≤ C' := by
    unfold C' caloric346Constant
    exact mul_nonneg (by positivity) hK
  set B := (C' * r₀ ^ (-δ) + 1) * scalarRms volume (parabolicCylinder d 1) q
  have hbound : ∀ s : ℝ, max r₀ 1 ≤ s →
      (s ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d s) U ≤ B / s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ ((le_max_left _ _).trans hs)
    have hsr : r₀ ≤ s := (le_max_left _ _).trans hs
    have hqs := scalarRms_parabolicCylinder_homogeneous (d := d) hq hs0
    have hdiff : MemLp (fun z => U z - q z) 2 (volume.restrict (parabolicCylinder d s)) :=
      (hUcal _ hs0).memLp.sub (hqL2 _ hs0)
    have htri : scalarRms volume (parabolicCylinder d s) U ≤
        scalarRms volume (parabolicCylinder d s) (fun z => U z - q z) +
          scalarRms volume (parabolicCylinder d s) q := by
      have h := scalarRms_add_le_of_memLp hdiff (hqL2 _ hs0)
      have e : (fun z => (U z - q z) + q z) = U := funext fun z => by ring
      rwa [e] at h
    have hδs : s ^ (-δ) ≤ r₀ ^ (-δ) := Real.rpow_le_rpow_of_nonpos hr₀ hsr (by linarith)
    have hq0 : 0 ≤ scalarRms volume (parabolicCylinder d 1) q := Real.sqrt_nonneg _
    have hUs : scalarRms volume (parabolicCylinder d s) U ≤ B * s ^ k := by
      calc scalarRms volume (parabolicCylinder d s) U
          ≤ C' * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) q +
              scalarRms volume (parabolicCylinder d s) q :=
            htri.trans (add_le_add (hall s hsr) le_rfl)
        _ = (C' * s ^ (-δ) + 1) * (s ^ k * scalarRms volume (parabolicCylinder d 1) q) := by
            rw [hqs]; ring
        _ ≤ (C' * r₀ ^ (-δ) + 1) * (s ^ k * scalarRms volume (parabolicCylinder d 1) q) :=
            mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hδs hC'])
              (by positivity)
        _ = B * s ^ k := by ring
    calc (s ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d s) U
        ≤ (s ^ (k + 1))⁻¹ * (B * s ^ k) :=
          mul_le_mul_of_nonneg_left hUs (by positivity)
      _ = B / s := by
          field_simp
          ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.const_div_atTop B) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (max r₀ 1)] with s hs
    exact hbound s hs

/-! ## The implication (3.46) -/

/-- **The implication (3.46) for Theorem 8.12, by the print** (AKM 6051-6156, with cylinders):
`(i)_{k-1}`, `(ii)_{k-1}` and `(iii')_{k-1}` imply `(ii)_k`. For one coefficient field `a`, with
(3.52) above `r₀` (`H52`, Theorem 8.3 in the parabolic proof), `(i)_{k-1}`, `(ii)_{k-1}` and
`(iii')_{k-1}` above `r₀` (`Hi`, `Hii`, `Hiii`; `(iii')_{k-1}` is (3.45), with the printed exponent
`(k-1) + 1 - δ/2`, AKM 6067-6071) and `C₁ r₀^{-δ} ≤ 1/2` ("If H in (3.43) is
sufficiently large"): every `q ∈ Ā_k` has some `u ∈ A_k(Q_∞)` with
`‖u - q‖_{L̲²(Q_s)} ≤ C s^{-δ} ‖q‖_{L̲²(Q_s)}` for every `s ≥ r₀`.

The reduction of the print, "Due to (ii)_{k-1} and (3.27), we may assume that `q ∈ A_k` is a
homogeneous polynomial of degree `k`": `q = (π_k - π_{k-1}) q + π_{k-1} q`, the first part
handled by `caloric_346_homogeneous`, the second by `(ii)_{k-1}` (and `A_{k-1} ⊆ A_k`), both
norms bounded by that of `q` with (3.27). -/
theorem caloric_implication_346 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₂₇ : ℝ, 0 ≤ C₂₇ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → 0 < d →
      ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ' →
      ∀ (θ δ r₀ C₅₂ C₁ C₂ C₃ : ℝ), 0 < θ → θ < 1 → 0 < δ → δ < 1 → 0 < r₀ → 0 ≤ C₅₂ →
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      (∀ q ∈ caloricPolys A k, ∀ r : ℝ, r₀ ≤ r → ∃ u, IsCaloricCylinder a r u ∧
        scalarRms volume (parabolicCylinder d r) (fun z => u z - q z) ≤
          C₅₂ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q) →
      (∀ φ ∈ caloricGrowthSpace a (k - 1), ∃ p ∈ caloricPolys A (k - 1), ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      (∀ p ∈ caloricPolys A (k - 1), ∃ φ ∈ caloricGrowthSpace a (k - 1), ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      (∀ R : ℝ, r₀ ≤ R → ∀ w, IsCaloricCylinder a R w → ∃ φ ∈ caloricGrowthSpace a (k - 1),
        ∀ r : ℝ, r₀ ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => w z - φ z) ≤
            C₃ * (r / R) ^ (((k - 1 : ℕ) : ℝ) + 1 - δ / 2) *
              scalarRms volume (parabolicCylinder d R) w) →
      ∀ q ∈ caloricPolys A k, ∃ u ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => u z - q z) ≤
          (caloric346Constant d k θ δ C₅₂ C₃ Cg * C₂₇ + C₂ * (1 + C₂₇)) * s ^ (-δ) *
            scalarRms volume (parabolicCylinder d s) q := by
  obtain ⟨C₂₇, hC₂₇, h27⟩ := caloric_equation_3_27 d hΛ' k
  obtain ⟨Cg, hCg, hgrowth⟩ := caloricPolys_scalarRms_growth d hΛ' (k - 1)
  refine ⟨C₂₇, hC₂₇, Cg, hCg, ?_⟩
  intro Λ hΛ hd a A hAs hbA θ δ r₀ C₅₂ C₁ C₂ C₃ hθ0 hθ1 hδ0 hδ1 hr₀ hC₅₂ hC₁ hC₂ hC₃
    hsmall H52 Hi Hii Hiii q hq
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  obtain ⟨⟨P, hP, hpe⟩, hc⟩ := hq
  have hqP : q = evalSpaceTime P := funext hpe
  subst hqP
  have hPA : evalSpaceTime P ∈ caloricPolys A k := ⟨⟨P, hP, fun z => rfl⟩, hc⟩
  -- the two parts
  set qk : Vec d × ℝ → ℝ := parabolicPart P k with hqkdef
  set q' : Vec d × ℝ → ℝ := evalSpaceTime (parabolicTruncPoly P (k - 1)) with hq'def
  have hqk : qk ∈ caloricPolys A k := parabolicPart_mem_caloricPolys hP hPA le_rfl
  have hq' : q' ∈ caloricPolys A (k - 1) := by
    have hP' : parabolicDegree P ≤ k - 1 + 1 := hk'.symm ▸ hP
    have hPA' : evalSpaceTime P ∈ caloricPolys A (k - 1 + 1) := hk'.symm ▸ hPA
    exact evalSpaceTime_parabolicTruncPoly_mem hP' hPA'
  have hsplit : ∀ z, evalSpaceTime P z = qk z + q' z := fun z => by
    rw [evalSpaceTime_eq_sum_parabolicPart hP z, hq'def, evalSpaceTime_parabolicTruncPoly, hk',
      Finset.sum_range_succ, add_comm]
  have hqkL2 : ∀ r : ℝ, 0 < r → MemLp qk 2 (volume.restrict (parabolicCylinder d r)) :=
    fun r _ => memLp_parabolicPart P k r
  have hPL2 : ∀ r : ℝ, MemLp (evalSpaceTime P) 2 (volume.restrict (parabolicCylinder d r)) :=
    fun r => memLp_parabolicCylinder_evalSpaceTime P r
  have hq'L2 : ∀ r : ℝ, MemLp q' 2 (volume.restrict (parabolicCylinder d r)) :=
    fun r => memLp_parabolicCylinder_evalSpaceTime _ r
  -- (3.27): the norms of the parts
  have hnk : ∀ s : ℝ, 0 < s → scalarRms volume (parabolicCylinder d s) qk ≤
      C₂₇ * scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) := by
    intro s hs
    refine le_trans ?_ (h27 A hAs hbA P hP hPA s hs).2
    exact Finset.single_le_sum (f := fun m =>
      scalarRms volume (parabolicCylinder d s) (parabolicPart P m))
      (fun m _ => Real.sqrt_nonneg _) (Finset.self_mem_range_succ k)
  have hn' : ∀ s : ℝ, 0 < s → scalarRms volume (parabolicCylinder d s) q' ≤
      (1 + C₂₇) * scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) := by
    intro s hs
    have e : q' = fun z => evalSpaceTime P z - qk z := funext fun z => by
      rw [hsplit z]; ring
    rw [e]
    refine (scalarRms_sub_le_of_memLp (hPL2 s) (hqkL2 s hs)).trans ?_
    linarith [hnk s hs]
  -- the homogeneous part (Steps 1 and 2)
  obtain ⟨uh, huh, hbh⟩ := caloric_346_homogeneous hΛ hd a hk hθ0 hθ1 hδ0 hδ1 hr₀ hC₅₂ hC₁ hC₃
    hCg hsmall (hgrowth A hAs hbA) Hi Hiii (q := qk) (fun l z => parabolicPart_dilate P k l z)
    hqkL2 (fun m => H52 qk hqk _ (by
      have := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (one_lt_inv₀ hθ0 |>.2 hθ1).le : (1 : ℝ) ≤ θ⁻¹ ^ m) hr₀.le
      linarith))
  -- the part of lower degree: `(ii)_{k-1}`
  obtain ⟨φ', hφ', hbφ'⟩ := Hii q' hq'
  set Ch := caloric346Constant d k θ δ C₅₂ C₃ Cg
  have hCh : 0 ≤ Ch := mul_nonneg (by positivity)
    (caloric353Constant_nonneg hθ0 hθ1 hδ0 hδ1 hC₅₂ hC₃ hCg)
  refine ⟨fun z => uh z + φ' z, add_mem_caloricGrowthSpace huh
    (caloricGrowthSpace_mono (by omega) hφ'), fun s hs => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
  have hm1 : MemLp (fun z => uh z - qk z) 2 (volume.restrict (parabolicCylinder d s)) :=
    (huh.1 s hs0).memLp.sub (hqkL2 s hs0)
  have hm2 : MemLp (fun z => φ' z - q' z) 2 (volume.restrict (parabolicCylinder d s)) :=
    (hφ'.1 s hs0).memLp.sub (hq'L2 s)
  have e : (fun z => (uh z + φ' z) - evalSpaceTime P z) =
      fun z => (uh z - qk z) + (φ' z - q' z) := funext fun z => by rw [hsplit z]; ring
  have hsδ : 0 ≤ s ^ (-δ) := Real.rpow_nonneg hs0.le _
  have hbφ := hbφ' s hs
  rw [e]
  calc scalarRms volume (parabolicCylinder d s) (fun z => (uh z - qk z) + (φ' z - q' z))
      ≤ scalarRms volume (parabolicCylinder d s) (fun z => uh z - qk z) +
          scalarRms volume (parabolicCylinder d s) (fun z => φ' z - q' z) :=
        scalarRms_add_le_of_memLp hm1 hm2
    _ ≤ Ch * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) qk +
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) q' :=
        add_le_add (hbh s hs) hbφ
    _ ≤ Ch * s ^ (-δ) * (C₂₇ * scalarRms volume (parabolicCylinder d s) (evalSpaceTime P)) +
          C₂ * s ^ (-δ) * ((1 + C₂₇) *
            scalarRms volume (parabolicCylinder d s) (evalSpaceTime P)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hnk s hs0) (mul_nonneg hCh hsδ))
          (mul_le_mul_of_nonneg_left (hn' s hs0) (mul_nonneg hC₂ hsδ))
    _ = (Ch * C₂₇ + C₂ * (1 + C₂₇)) * s ^ (-δ) *
          scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) := by ring

/-! ## The named hypothesis of the induction -/

/-- `C₁ r₀^{-δ} ≤ 1/2` for `r₀ ≥ (2 C₁)^{1/δ}` ("If H in (3.43) is sufficiently large, depending
only on (δ, k, d, Λ), then C r₀^{-δ} ≤ 1/2", AKM 6079-6080). -/
theorem caloric346_rpow_small {C₁ δ r₀ : ℝ} (hC₁ : 0 ≤ C₁) (hδ0 : 0 < δ)
    (h : (2 * C₁) ^ (1 / δ) ≤ r₀) : C₁ * r₀ ^ (-δ) ≤ 1 / 2 := by
  rcases hC₁.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; norm_num
  have h2 : 0 < 2 * C₁ := by positivity
  have hle : r₀ ^ (-δ) ≤ ((2 * C₁) ^ (1 / δ)) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2 _) h (by linarith)
  rw [← Real.rpow_mul h2.le, show 1 / δ * -δ = -1 by field_simp, Real.rpow_neg_one] at hle
  calc C₁ * r₀ ^ (-δ) ≤ C₁ * (2 * C₁)⁻¹ := mul_le_mul_of_nonneg_left hle hC₁
    _ = 1 / 2 := by field_simp

/-- **`CaloricImplication346`**, the deterministic (3.46) named as a hypothesis of the induction
(`Theorem812.lean`), from `caloric_implication_346`, for `d ≥ 1` and `k ≥ 1`. The ratio is
`θ = 1/2`; the scale `H = max 1 (2 C₁)^{1/δ}` makes `C₁ r₀^{-δ} ≤ 1/2` for `r₀ ≥ H`
(`caloric346_rpow_small`); `1 ≤ Λ` holds for every coefficient field when `d ≥ 1`. -/
theorem caloricImplication346_holds (hd : 0 < d) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') {k : ℕ} (hk : 1 ≤ k) :
    CaloricImplication346 d Λ' k := by
  obtain ⟨C₂₇, hC₂₇, Cg, hCg, h346⟩ := caloric_implication_346 d hΛ' k hk
  intro δ C₅₂ C₁ C₂ C₃ hδ0 hδ1 hC₅₂ hC₁ hC₂ hC₃
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hK : 0 ≤ caloric346Constant d k (1 / 2) δ C₅₂ C₃ Cg := mul_nonneg (by positivity)
    (caloric353Constant_nonneg hθ0 hθ1 hδ0 hδ1 hC₅₂ hC₃ hCg)
  refine ⟨caloric346Constant d k (1 / 2) δ C₅₂ C₃ Cg * C₂₇ + C₂ * (1 + C₂₇),
    max 1 ((2 * C₁) ^ (1 / δ)), by positivity, le_max_left _ _, ?_⟩
  intro Λ a A hAs hbA r₀ hr₀ H52 Hi Hii Hiii
  have : NeZero d := ⟨hd.ne'⟩
  have hr₀pos : 0 < r₀ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hr₀)
  exact h346 (one_le_of_coefficientField a) hd a A hAs hbA (1 / 2) δ r₀ C₅₂ C₁ C₂ C₃ hθ0 hθ1
    hδ0 hδ1 hr₀pos hC₅₂ hC₁ hC₂ hC₃
    (caloric346_rpow_small hC₁ hδ0 ((le_max_right _ _).trans hr₀))
    (fun q hq r hr => H52 r hr q hq) Hi Hii Hiii

end QSH
