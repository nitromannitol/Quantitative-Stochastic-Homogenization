import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricDecay
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineImprovement
import QuantitativeStochasticHomogenization.Ch03.Sec03.Bound353

/-!
# Section 8.4: the estimate (3.53) on parabolic cylinders

Armstrong–Kuusi–Mourrat, Theorem 8.12 (AKM.txt 19806-19814: the proof is that of Theorem 3.8 with
balls replaced by parabolic cylinders), Step 1 of the proof of (3.46), AKM.txt 6054-6116, on the
cylinders `Q_r = B_r × (-r², 0]`. For `q ∈ Ā_k` parabolically homogeneous of degree `k ≥ 1`
(`q(t x, t² s) = t^k q(x, s)`) and the radii `r_m = θ^{-m} r₀`, let `u_m ∈ A(Q_{r_m})` be close
to `q` as in (3.52) (in the parabolic proof: Theorem 8.3, here a hypothesis), `w_m = u_{m+1} - u_m`,
`φ_m ∈ A_{k-1}(Q_∞)` given by `(iii')_{k-1}` for `w_m`, and `p_m ∈ Ā_{k-1}` given by `(i)_{k-1}`
for `φ_m`. Then `v_n = u_n - ∑_{m<n} φ_m` satisfies (3.53),
`‖v_n - q‖_{L̲²(Q_{r_j})} ≤ C r_j^{-δ} ‖q‖_{L̲²(Q_{r_j})}` for `j ≤ n`, and its increments
`v_{n+1} - v_n = w_n - φ_n` are geometrically small on `Q_{r_j}` (`caloric_bound_353`).

The radii are the printed `θ^{-m} r₀` (the elliptic library's `bound_353` uses `2^m r₀`), for a
ratio `θ ∈ (0, 1)` (in the proof of Theorem 8.12, the `θ` of (3.50)-(3.51),
`caloric_equation_350_351`). The volume factor from `Q_{r_m}` to `Q_{r_{m+1}}` is
`θ^{-(d+2)/2}` (parabolic dimension `d + 2`).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Norm calculus on space-time sets -/

private theorem scalarRms_const_mul_q32n9 (U : Set (Vec d × ℝ)) (f : Vec d × ℝ → ℝ) (c : ℝ) :
    scalarRms volume U (fun x => c * f x) = |c| * scalarRms volume U f := by
  show Real.sqrt (⨍ x in U, (c * f x) ^ 2) = |c| * Real.sqrt (⨍ x in U, f x ^ 2)
  have h : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * f x ^ 2 := by
    funext x
    ring
  rw [h, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
    show (volume.real U)⁻¹ * (c ^ 2 * ∫ x in U, f x ^ 2) =
      c ^ 2 * ((volume.real U)⁻¹ * ∫ x in U, f x ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem scalarRms_nonneg_q32n9 (U : Set (Vec d × ℝ)) (f : Vec d × ℝ → ℝ) :
    0 ≤ scalarRms volume U f :=
  Real.sqrt_nonneg _

private theorem scalarRms_finset_sum_le_q32n9 {ι : Type*} (s : Finset ι) {U : Set (Vec d × ℝ)}
    {f : ι → Vec d × ℝ → ℝ} (hf : ∀ i, MemLp (f i) 2 (volume.restrict U)) (c : ι → ℝ) :
    scalarRms volume U (fun x => ∑ i ∈ s, c i * f i x) ≤
      ∑ i ∈ s, |c i| * scalarRms volume U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalarRms]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    calc scalarRms volume U (fun x => c j * f j x + ∑ i ∈ s, c i * f i x)
        ≤ scalarRms volume U (fun x => c j * f j x) +
            scalarRms volume U (fun x => ∑ i ∈ s, c i * f i x) :=
          scalarRms_add_le_of_memLp ((hf j).const_mul _)
            (memLp_finsetSum _ fun i _ => (hf i).const_mul _)
      _ ≤ |c j| * scalarRms volume U (f j) + ∑ i ∈ s, |c i| * scalarRms volume U (f i) := by
          rw [scalarRms_const_mul_q32n9]
          linarith [ih]

private theorem scalarRms_le_add_of_sub_q32n9 {U : Set (Vec d × ℝ)} {f g : Vec d × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    scalarRms volume U g ≤ scalarRms volume U f + scalarRms volume U (fun x => f x - g x) := by
  have h := scalarRms_sub_le_of_memLp (f := f) (g := fun x => f x - g x) hf (hf.sub hg)
  have e : (fun x => f x - (f x - g x)) = g := by funext x; ring
  rwa [e] at h

private theorem memLp_of_isCaloricCylinder_q32n9 {a : CoefficientField d Λ} {R : ℝ}
    {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u) :
    MemLp u 2 (volume.restrict (parabolicCylinder d R)) := by
  obtain ⟨w, -, hw⟩ := hu
  exact w.memL2.ae_eq hw

/-! ## The estimate (3.53) -/

/-- The norm of a parabolically homogeneous function of degree `k` on dilated cylinders. -/
theorem scalarRms_parabolicCylinder_dilate_homogeneous {k : ℕ} {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    scalarRms volume (parabolicCylinder d (t * r)) q =
      t ^ k * scalarRms volume (parabolicCylinder d r) q := by
  rw [← scalarRms_comp_parabolicRescale ht hr q]
  have e2 : (fun y : Vec d × ℝ => q (t • y.1, t ^ 2 * y.2)) = fun y => t ^ k * q y :=
    funext (hq t ht)
  rw [e2, scalarRms_const_mul_q32n9, abs_of_pos (pow_pos ht k)]

/-- (B1) on cylinders: the increment `w_m = u_{m+1} - u_m` of two solutions close to a
parabolically homogeneous `q`, on `Q_r` and `Q_{Lr}`, `L ≥ 1`. -/
theorem scalarRms_caloric_increment_le {k : ℕ} {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (parabolicCylinder d r)))
    {r L C δ : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hC : 0 ≤ C) {u₀ u₁ : Vec d × ℝ → ℝ}
    (hu₀ : MemLp u₀ 2 (volume.restrict (parabolicCylinder d r)))
    (hu₁ : MemLp u₁ 2 (volume.restrict (parabolicCylinder d (L * r))))
    (hb₀ : scalarRms volume (parabolicCylinder d r) (fun x => u₀ x - q x) ≤
      C * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q)
    (hb₁ : scalarRms volume (parabolicCylinder d (L * r)) (fun x => u₁ x - q x) ≤
      C * (L * r) ^ (-δ) * scalarRms volume (parabolicCylinder d (L * r)) q) :
    scalarRms volume (parabolicCylinder d r) (fun x => u₁ x - u₀ x) ≤
      C * (Real.sqrt (L ^ (d + 2)) * L ^ k + 1) * r ^ (-δ) *
        scalarRms volume (parabolicCylinder d r) q := by
  have hL0 : 0 < L := by linarith
  have h2r : r ≤ L * r := by nlinarith
  have hu₁r : MemLp u₁ 2 (volume.restrict (parabolicCylinder d r)) :=
    hu₁.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le h2r) le_rfl)
  have hqr := hqL2 r hr
  have e : (fun x => u₁ x - u₀ x) = fun x => (u₁ x - q x) - (u₀ x - q x) := by funext x; ring
  rw [e]
  refine (scalarRms_sub_le_of_memLp (hu₁r.sub hqr) (hu₀.sub hqr)).trans ?_
  have h1 := scalarRms_parabolicCylinder_le hr h2r (hu₁.sub (hqL2 _ (by nlinarith)))
  rw [show L * r / r = L by field_simp] at h1
  rw [scalarRms_parabolicCylinder_dilate_homogeneous hq (by linarith) hr] at hb₁
  have hpow : (L * r) ^ (-δ) ≤ r ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hr h2r (by linarith)
  have hq0 := scalarRms_nonneg_q32n9 (d := d) (parabolicCylinder d r) q
  have hs := Real.sqrt_nonneg (L ^ (d + 2))
  calc scalarRms volume (parabolicCylinder d r) (fun x => u₁ x - q x) +
        scalarRms volume (parabolicCylinder d r) (fun x => u₀ x - q x)
      ≤ Real.sqrt (L ^ (d + 2)) * (C * (L * r) ^ (-δ) *
            (L ^ k * scalarRms volume (parabolicCylinder d r) q)) +
          C * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hb₁ hs)) hb₀
    _ ≤ Real.sqrt (L ^ (d + 2)) * (C * r ^ (-δ) *
            (L ^ k * scalarRms volume (parabolicCylinder d r) q)) +
          C * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) q := by
        gcongr
    _ = _ := by ring

/-- (B2) on cylinders: the correction of `w` by `(iii')_{k-1}` on the smaller cylinder `Q_ρ`,
`ρ = R/t`. -/
theorem scalarRms_caloric_correction_small {k : ℕ} {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    {ρ t C₃ K δ : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hC₃ : 0 ≤ C₃) {w φ : Vec d × ℝ → ℝ}
    (hφ : scalarRms volume (parabolicCylinder d ρ) (fun x => w x - φ x) ≤
      C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * scalarRms volume (parabolicCylinder d (t * ρ)) w)
    (hw : scalarRms volume (parabolicCylinder d (t * ρ)) w ≤
      K * (t * ρ) ^ (-δ) * scalarRms volume (parabolicCylinder d (t * ρ)) q) :
    scalarRms volume (parabolicCylinder d ρ) (fun x => w x - φ x) ≤
      C₃ * K * (t ^ (-(δ / 2)) * ρ ^ (-δ)) * scalarRms volume (parabolicCylinder d ρ) q := by
  rw [scalarRms_parabolicCylinder_dilate_homogeneous hq ht hρ] at hw
  have hc : 0 ≤ C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) :=
    mul_nonneg hC₃ (Real.rpow_nonneg (by positivity) _)
  refine hφ.trans ((mul_le_mul_of_nonneg_left hw hc).trans (le_of_eq ?_))
  have e := rpow_combine_one (k := (k : ℝ)) (δ := δ) ht hρ
  rw [Real.rpow_natCast] at e
  calc C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * (K * (t * ρ) ^ (-δ) *
        (t ^ k * scalarRms volume (parabolicCylinder d ρ) q))
      = C₃ * K * ((ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * (t * ρ) ^ (-δ) * t ^ k) *
          scalarRms volume (parabolicCylinder d ρ) q := by ring
    _ = _ := by rw [e]

/-- (B4) on cylinders: the growth of a correction `φ` close to `p ∈ Ā_{k-1}` from `Q_ρ` to
`Q_{tρ}`. -/
theorem scalarRms_caloric_correction_large {k : ℕ} (hk : 1 ≤ k) {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    {ρ t r₀ C₁ C₂₇ C₃ K δ : ℝ} (hρ : 0 < ρ) (ht : 1 ≤ t) (hr₀ : 0 < r₀) (hr₀ρ : r₀ ≤ ρ)
    (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2) (hC₂₇ : 0 ≤ C₂₇)
    (hC₃ : 0 ≤ C₃) {w φ p : Vec d × ℝ → ℝ}
    (hwL2 : MemLp w 2 (volume.restrict (parabolicCylinder d ρ)))
    (hφL2 : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (parabolicCylinder d r)))
    (hpL2 : ∀ r : ℝ, 0 < r → MemLp p 2 (volume.restrict (parabolicCylinder d r)))
    (hφp : ∀ R : ℝ, r₀ ≤ R → scalarRms volume (parabolicCylinder d R) (fun x => φ x - p x) ≤
      C₁ * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p)
    (hgrow : scalarRms volume (parabolicCylinder d (t * ρ)) p ≤
      C₂₇ * t ^ (k - 1) * scalarRms volume (parabolicCylinder d ρ) p)
    (hφw : scalarRms volume (parabolicCylinder d ρ) (fun x => w x - φ x) ≤
      C₃ * scalarRms volume (parabolicCylinder d ρ) w)
    (hw : scalarRms volume (parabolicCylinder d ρ) w ≤
      K * ρ ^ (-δ) * scalarRms volume (parabolicCylinder d ρ) q) :
    scalarRms volume (parabolicCylinder d (t * ρ)) φ ≤
      4 * C₂₇ * (1 + C₃) * K * (t ^ (δ - 1) * (t * ρ) ^ (-δ)) *
        scalarRms volume (parabolicCylinder d (t * ρ)) q := by
  have ht0 : 0 < t := by linarith
  have htρ : 0 < t * ρ := mul_pos ht0 hρ
  have hr₀tρ : r₀ ≤ t * ρ := hr₀ρ.trans (by nlinarith)
  have hsm : ∀ R : ℝ, r₀ ≤ R → C₁ * R ^ (-δ) ≤ 1 / 2 := fun R hR =>
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ hR (by linarith)) hC₁).trans
      hsmall
  -- `‖φ‖_{tρ} ≤ 2 ‖p‖_{tρ}` and `‖p‖_ρ ≤ 2 ‖φ‖_ρ`
  have h1 : scalarRms volume (parabolicCylinder d (t * ρ)) φ ≤
      2 * scalarRms volume (parabolicCylinder d (t * ρ)) p := by
    have h := scalarRms_le_add_of_sub_q32n9 (hpL2 _ htρ) (hφL2 _ htρ)
    have e : (fun x => p x - φ x) = fun x => -1 * (φ x - p x) := by funext x; ring
    rw [e, scalarRms_const_mul_q32n9, abs_neg, abs_one, one_mul] at h
    have h' := hφp _ hr₀tρ
    have := hsm _ hr₀tρ
    have hp0 := scalarRms_nonneg_q32n9 (d := d) (parabolicCylinder d (t * ρ)) p
    nlinarith
  have h2 : scalarRms volume (parabolicCylinder d ρ) p ≤
      2 * scalarRms volume (parabolicCylinder d ρ) φ := by
    have h := scalarRms_le_add_of_sub_q32n9 (hφL2 _ hρ) (hpL2 _ hρ)
    have h' := hφp _ hr₀ρ
    have := hsm _ hr₀ρ
    have hp0 := scalarRms_nonneg_q32n9 (d := d) (parabolicCylinder d ρ) p
    nlinarith
  have h3 : scalarRms volume (parabolicCylinder d ρ) φ ≤
      (1 + C₃) * scalarRms volume (parabolicCylinder d ρ) w := by
    have h := scalarRms_le_add_of_sub_q32n9 hwL2 (hφL2 _ hρ)
    linarith
  rw [scalarRms_parabolicCylinder_dilate_homogeneous hq ht0 hρ]
  have htk : t ^ (k - 1) * t = t ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hpow : t ^ (k - 1) * ρ ^ (-δ) = t ^ (δ - 1) * (t * ρ) ^ (-δ) * t ^ k := by
    rw [Real.mul_rpow ht0.le hρ.le, ← htk]
    have e1 : t ^ (δ - 1) * t ^ (-δ) * t = 1 := by
      rw [← Real.rpow_add ht0, show δ - 1 + -δ = -1 by ring, Real.rpow_neg_one,
        inv_mul_cancel₀ ht0.ne']
    calc t ^ (k - 1) * ρ ^ (-δ) = t ^ (k - 1) * ρ ^ (-δ) * (t ^ (δ - 1) * t ^ (-δ) * t) := by
          rw [e1, mul_one]
      _ = _ := by ring
  have hw0 := scalarRms_nonneg_q32n9 (d := d) (parabolicCylinder d ρ) w
  calc scalarRms volume (parabolicCylinder d (t * ρ)) φ
      ≤ 2 * (C₂₇ * t ^ (k - 1) * (2 * ((1 + C₃) * (K * ρ ^ (-δ) *
          scalarRms volume (parabolicCylinder d ρ) q)))) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (hgrow.trans ?_) (by norm_num))
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hw (by linarith)))
          (by norm_num)
    _ = 4 * C₂₇ * (1 + C₃) * K * (t ^ (k - 1) * ρ ^ (-δ)) *
          scalarRms volume (parabolicCylinder d ρ) q := by
        ring
    _ = _ := by rw [hpow]; ring

private theorem pow_rpow_comm_q32n9 {L : ℝ} (hL : 0 < L) (i : ℕ) (y : ℝ) :
    (L ^ i) ^ y = (L ^ y) ^ i := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm, Real.rpow_mul hL.le,
    Real.rpow_natCast]

private theorem pow_sub_mul_q32n9 {L : ℝ} {j n : ℕ} (hjn : j ≤ n) (r₀ : ℝ) :
    L ^ (n - j) * (L ^ j * r₀) = L ^ n * r₀ := by
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjn]

/-- (3.53) on the radii `L^m r₀`, `L > 1`; `caloric_bound_353` is the case `L = θ⁻¹`. -/
private theorem caloric_bound_353_of_factor {L : ℝ} (hL : 1 < L) {a : CoefficientField d Λ}
    {A : Mat d} {k : ℕ} (hk : 1 ≤ k)
    {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (parabolicCylinder d r)))
    {r₀ δ C₅₂ C₃ C₁ C₂₇ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₅₂ : 0 ≤ C₅₂)
    (hC₃ : 0 ≤ C₃) (hC₁ : 0 ≤ C₁) (hC₂₇ : 0 ≤ C₂₇) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2)
    (u φ p : ℕ → Vec d × ℝ → ℝ)
    (hu : ∀ m, IsCaloricCylinder a (L ^ m * r₀) (u m) ∧
      scalarRms volume (parabolicCylinder d (L ^ m * r₀)) (fun x => u m x - q x) ≤
        C₅₂ * (L ^ m * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ m * r₀)) q)
    (hφ : ∀ m, φ m ∈ caloricGrowthSpace a (k - 1) ∧ ∀ r : ℝ, r₀ ≤ r → r ≤ L ^ m * r₀ →
      scalarRms volume (parabolicCylinder d r) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * (r / (L ^ m * r₀)) ^ ((k : ℝ) - δ / 2) *
          scalarRms volume (parabolicCylinder d (L ^ m * r₀)) (fun x => u (m + 1) x - u m x))
    (hp : ∀ m, p m ∈ caloricPolys A (k - 1) ∧ ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (parabolicCylinder d R) (fun x => φ m x - p m x) ≤
        C₁ * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) (p m))
    (hgrow : ∀ m (t ρ : ℝ), 0 < ρ → 1 ≤ t →
      scalarRms volume (parabolicCylinder d (t * ρ)) (p m) ≤
        C₂₇ * t ^ (k - 1) * scalarRms volume (parabolicCylinder d ρ) (p m)) :
    (∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (L ^ j * r₀))
        (fun x => (u n x - ∑ m ∈ Finset.range n, φ m x) - q x) ≤
      (C₅₂ + C₃ * (C₅₂ * (Real.sqrt (L ^ (d + 2)) * L ^ k + 1)) / (1 - L ^ (-(δ / 2))) +
        4 * C₂₇ * (1 + C₃) * (C₅₂ * (Real.sqrt (L ^ (d + 2)) * L ^ k + 1)) /
          (1 - L ^ (δ - 1))) *
        (L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) ∧
    (∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (L ^ j * r₀))
        (fun x => (u (n + 1) x - u n x) - φ n x) ≤
      C₃ * (C₅₂ * (Real.sqrt (L ^ (d + 2)) * L ^ k + 1)) * ((L ^ (-(δ / 2))) ^ (n - j) *
        (L ^ j * r₀) ^ (-δ)) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = C₅₂ * (Real.sqrt (L ^ (d + 2)) * L ^ k + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  rw [← hK₁]
  have hρ : ∀ m : ℕ, 0 < L ^ m * r₀ := fun m => by positivity
  have hr₀ρ : ∀ m : ℕ, r₀ ≤ L ^ m * r₀ := fun m => by
    have : (1 : ℝ) ≤ L ^ m := one_le_pow₀ hL.le
    nlinarith
  have hρmono : ∀ m n : ℕ, m ≤ n → L ^ m * r₀ ≤ L ^ n * r₀ := fun m n h => by
    have : L ^ m ≤ L ^ n := pow_le_pow_right₀ hL.le h
    nlinarith
  have huL : ∀ m, MemLp (u m) 2 (volume.restrict (parabolicCylinder d (L ^ m * r₀))) :=
    fun m => memLp_of_isCaloricCylinder_q32n9 (hu m).1
  have hφL : ∀ m r, 0 < r → MemLp (φ m) 2 (volume.restrict (parabolicCylinder d r)) :=
    fun m r hr => memLp_of_isCaloricCylinder_q32n9 ((hφ m).1.1 r hr)
  -- (B1)
  have hw : ∀ m, scalarRms volume (parabolicCylinder d (L ^ m * r₀))
      (fun x => u (m + 1) x - u m x) ≤
      K₁ * (L ^ m * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ m * r₀)) q :=
    fun m => by
    have h1 := (hu (m + 1)).2
    rw [pow_succ, mul_comm _ L, mul_assoc] at h1
    have h := scalarRms_caloric_increment_le hq hqL2 (hρ m) hL.le hδ0.le hC₅₂ (huL m)
      (by have := huL (m + 1); rwa [pow_succ, mul_comm _ L, mul_assoc] at this)
      (hu m).2 h1
    rwa [← hK₁] at h
  -- (B2)
  have hB : ∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (L ^ j * r₀))
      (fun x => (u (n + 1) x - u n x) - φ n x) ≤
      C₃ * K₁ * ((L ^ (-(δ / 2))) ^ (n - j) * (L ^ j * r₀) ^ (-δ)) *
        scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q := fun j n hjn => by
    have ht : (0 : ℝ) < L ^ (n - j) := by positivity
    have hφn := (hφ n).2 _ (hr₀ρ j) (hρmono j n hjn)
    rw [← pow_sub_mul_q32n9 hjn r₀] at hφn
    have hwn := hw n
    rw [← pow_sub_mul_q32n9 hjn r₀] at hwn
    have h := scalarRms_caloric_correction_small hq (hρ j) ht hC₃ hφn hwn
    rwa [pow_rpow_comm_q32n9 hL0] at h
  refine ⟨fun j n hjn => ?_, fun j n hjn => hB j n hjn⟩
  -- the decomposition of `v_n - q`
  have hdec : ∀ n, j ≤ n → ∀ x, (u n x - ∑ m ∈ Finset.range n, φ m x) - q x =
      (u j x - q x) + ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x) -
        ∑ m ∈ Finset.range j, φ m x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro x; rw [Finset.Ico_self, Finset.sum_empty]; ring
    | succ n hjn ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top hjn]
      have := ih x
      linarith
  have hx1 : (0 : ℝ) ≤ L ^ (-(δ / 2)) := (Real.rpow_pos_of_pos hL0 _).le
  have hx1' : L ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hx2 : (0 : ℝ) ≤ L ^ (δ - 1) := (Real.rpow_pos_of_pos hL0 _).le
  have hx2' : L ^ (δ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hρj := hρ j
  have hqj := hqL2 _ hρj
  have hq0 := scalarRms_nonneg_q32n9 (d := d) (parabolicCylinder d (L ^ j * r₀)) q
  have hρδ : 0 ≤ (L ^ j * r₀ : ℝ) ^ (-δ) := Real.rpow_nonneg hρj.le _
  -- membership in `L²(Q_{r_j})`
  have huL2 : ∀ m, j ≤ m →
      MemLp (u m) 2 (volume.restrict (parabolicCylinder d (L ^ j * r₀))) :=
    fun m hm => (huL m).mono_measure (Measure.restrict_mono
      (parabolicCylinder_subset (hρ j).le (hρmono j m hm)) le_rfl)
  have hφL2 : ∀ m, MemLp (φ m) 2 (volume.restrict (parabolicCylinder d (L ^ j * r₀))) :=
    fun m => hφL m _ hρj
  classical
  set F : ℕ → Vec d × ℝ → ℝ := fun m => if j ≤ m then fun x => (u (m + 1) x - u m x) - φ m x
    else fun _ => 0 with hFdef
  have hF : ∀ m, MemLp (F m) 2 (volume.restrict (parabolicCylinder d (L ^ j * r₀))) := fun m => by
    by_cases h : j ≤ m
    · simp only [hFdef, h, ite_true]
      exact ((huL2 (m + 1) (by omega)).sub (huL2 m h)).sub (hφL2 m)
    · simp only [hFdef, h, ite_false]; exact MemLp.zero
  have hS1 := scalarRms_finset_sum_le_q32n9 (Finset.Ico j n) hF (fun _ => 1)
  have hS2 := scalarRms_finset_sum_le_q32n9 (Finset.range j) hφL2 (fun _ => 1)
  have eS1 : (fun x => ∑ m ∈ Finset.Ico j n, (1 : ℝ) * F m x) =
      fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x) := by
    funext x
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hFdef, (Finset.mem_Ico.1 hm).1, ite_true, one_mul]
  have eS2 : (fun x => ∑ m ∈ Finset.range j, (1 : ℝ) * φ m x) =
      fun x => ∑ m ∈ Finset.range j, φ m x := by
    funext x; simp only [one_mul]
  rw [eS1] at hS1
  rw [eS2] at hS2
  -- the terms of the scales between `r_j` and `r_n`
  have hT1 : ∑ m ∈ Finset.Ico j n,
      |(1 : ℝ)| * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) (F m) ≤
      C₃ * K₁ / (1 - L ^ (-(δ / 2))) * (L ^ j * r₀) ^ (-δ) *
        scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q := by
    have hterm : ∀ m ∈ Finset.Ico j n,
        |(1 : ℝ)| * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) (F m) ≤
        C₃ * K₁ * (L ^ (-(δ / 2))) ^ (m - j) * ((L ^ j * r₀) ^ (-δ) *
          scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) := fun m hm => by
      have hjm := (Finset.mem_Ico.1 hm).1
      simp only [abs_one, one_mul, hFdef, hjm, ite_true]
      refine (hB j m hjm).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have hgeo : ∑ i ∈ Finset.range (n - j), (L ^ (-(δ / 2))) ^ i ≤
        1 / (1 - L ^ (-(δ / 2))) := by
      have h := geom_sum_Ico_le_of_lt_one hx1 hx1' (m := 0) (n := n - j)
      rwa [← Finset.range_eq_Ico, pow_zero] at h
    have hc : 0 ≤ C₃ * K₁ := mul_nonneg hC₃ hK₁0
    calc (C₃ * K₁ * ∑ i ∈ Finset.range (n - j), (L ^ (-(δ / 2))) ^ i) *
          ((L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q)
        ≤ (C₃ * K₁ * (1 / (1 - L ^ (-(δ / 2))))) *
          ((L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeo hc) (mul_nonneg hρδ hq0)
      _ = _ := by ring
  -- the corrections of the scales below `r_j`
  have hT2 : ∑ m ∈ Finset.range j,
      |(1 : ℝ)| * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) (φ m) ≤
      4 * C₂₇ * (1 + C₃) * K₁ / (1 - L ^ (δ - 1)) * (L ^ j * r₀) ^ (-δ) *
        scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q := by
    have hterm : ∀ m ∈ Finset.range j,
        |(1 : ℝ)| * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) (φ m) ≤
        4 * C₂₇ * (1 + C₃) * K₁ * (L ^ (δ - 1)) ^ (j - m) * ((L ^ j * r₀) ^ (-δ) *
          scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) := fun m hm => by
      have hmj : m ≤ j := (Finset.mem_range.1 hm).le
      rw [abs_one, one_mul]
      have ht1 : (1 : ℝ) ≤ L ^ (j - m) := one_le_pow₀ hL.le
      have hφw : scalarRms volume (parabolicCylinder d (L ^ m * r₀))
          (fun x => (u (m + 1) x - u m x) - φ m x) ≤
          C₃ * scalarRms volume (parabolicCylinder d (L ^ m * r₀))
            (fun x => u (m + 1) x - u m x) := by
        have h := (hφ m).2 _ (hr₀ρ m) le_rfl
        rwa [div_self (hρ m).ne', Real.one_rpow, mul_one] at h
      have hwL2 : MemLp (fun x => u (m + 1) x - u m x) 2
          (volume.restrict (parabolicCylinder d (L ^ m * r₀))) :=
        ((huL (m + 1)).mono_measure (Measure.restrict_mono
          (parabolicCylinder_subset (hρ m).le (hρmono m (m + 1) (Nat.le_succ m))) le_rfl)).sub
          (huL m)
      have h := scalarRms_caloric_correction_large hk hq (hρ m) ht1 hr₀ (hr₀ρ m) hδ0.le hC₁
        hsmall hC₂₇ hC₃ hwL2 (fun r hr => hφL m r hr)
        (fun r _ => memLp_parabolicCylinder_of_mem_caloricPolys (hp m).1 r) (hp m).2
        (hgrow m _ _ (hρ m) ht1) hφw (hw m)
      rw [pow_sub_mul_q32n9 hmj, pow_rpow_comm_q32n9 hL0] at h
      refine h.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hgeo : ∑ m ∈ Finset.range j, (L ^ (δ - 1)) ^ (j - m) ≤
        1 / (1 - L ^ (δ - 1)) := by
      rw [← Finset.sum_range_reflect]
      have e : ∀ i ∈ Finset.range j, (L ^ (δ - 1)) ^ (j - (j - 1 - i)) ≤
          (L ^ (δ - 1)) ^ i := fun i hi => by
        have hi' := Finset.mem_range.1 hi
        exact pow_le_pow_of_le_one hx2 hx2'.le (by omega)
      refine (Finset.sum_le_sum e).trans ?_
      have h := geom_sum_Ico_le_of_lt_one hx2 hx2' (m := 0) (n := j)
      rwa [← Finset.range_eq_Ico, pow_zero] at h
    have hc : 0 ≤ 4 * C₂₇ * (1 + C₃) * K₁ := by positivity
    calc (4 * C₂₇ * (1 + C₃) * K₁ * ∑ m ∈ Finset.range j, (L ^ (δ - 1)) ^ (j - m)) *
          ((L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q)
        ≤ (4 * C₂₇ * (1 + C₃) * K₁ * (1 / (1 - L ^ (δ - 1)))) *
          ((L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeo hc) (mul_nonneg hρδ hq0)
      _ = _ := by ring
  -- assembly
  rw [show (fun x => (u n x - ∑ m ∈ Finset.range n, φ m x) - q x) =
      fun x => ((u j x - q x) + ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) -
        ∑ m ∈ Finset.range j, φ m x from funext (hdec n hjn)]
  have hmemA : MemLp (fun x => u j x - q x) 2
      (volume.restrict (parabolicCylinder d (L ^ j * r₀))) :=
    (huL2 j le_rfl).sub hqj
  have hmemS1 : MemLp (fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) 2
      (volume.restrict (parabolicCylinder d (L ^ j * r₀))) := by
    have h := memLp_finsetSum' (Finset.Ico j n) (fun m _ => hF m)
    have e : (∑ m ∈ Finset.Ico j n, F m) =
        fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x) := by
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hFdef, (Finset.mem_Ico.1 hm).1, ite_true]
    rwa [e] at h
  have hmemS2 : MemLp (fun x => ∑ m ∈ Finset.range j, φ m x) 2
      (volume.restrict (parabolicCylinder d (L ^ j * r₀))) := by
    have h := memLp_finsetSum' (Finset.range j) (fun m _ => hφL2 m)
    have e : (∑ m ∈ Finset.range j, φ m) = fun x => ∑ m ∈ Finset.range j, φ m x := by
      funext x; rw [Finset.sum_apply]
    rwa [e] at h
  calc scalarRms volume (parabolicCylinder d (L ^ j * r₀))
        (fun x => ((u j x - q x) + ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) -
          ∑ m ∈ Finset.range j, φ m x)
      ≤ (scalarRms volume (parabolicCylinder d (L ^ j * r₀)) (fun x => u j x - q x) +
          scalarRms volume (parabolicCylinder d (L ^ j * r₀))
            (fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x))) +
          scalarRms volume (parabolicCylinder d (L ^ j * r₀))
            (fun x => ∑ m ∈ Finset.range j, φ m x) :=
        (scalarRms_sub_le_of_memLp (hmemA.add hmemS1) hmemS2).trans
          (add_le_add (scalarRms_add_le_of_memLp hmemA hmemS1) le_rfl)
    _ ≤ (C₅₂ * (L ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q +
          C₃ * K₁ / (1 - L ^ (-(δ / 2))) * (L ^ j * r₀) ^ (-δ) *
            scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q) +
          4 * C₂₇ * (1 + C₃) * K₁ / (1 - L ^ (δ - 1)) * (L ^ j * r₀) ^ (-δ) *
            scalarRms volume (parabolicCylinder d (L ^ j * r₀)) q :=
        add_le_add (add_le_add (hu j).2 (hS1.trans hT1)) (hS2.trans hT2)
    _ = _ := by ring

/-- **(3.53) on parabolic cylinders** and the geometric smallness of the increments, for the
sequences of the proof of (3.46) on the printed radii `r_m = θ^{-m} r₀`, `θ ∈ (0, 1)`:
`u_m ∈ A(Q_{r_m})` close to `q` as in (3.52), `φ_m ∈ A_{k-1}(Q_∞)` given by `(iii')_{k-1}` for
`w_m = u_{m+1} - u_m`, `p_m ∈ Ā_{k-1}` given by `(i)_{k-1}` for `φ_m`, with the growth of `p_m`
(`hgrow`). The steps are the printed ones: `‖w_m - φ_m‖_{L̲²(Q_{r_j})} ≤ C r_j^{-δ} θ^{(m-j)δ/2}
‖q‖_{L̲²(Q_{r_j})}` for `j ≤ m`, `‖p_m‖_{L̲²(Q_{r_m})} ≤ 2 ‖φ_m‖_{L̲²(Q_{r_m})} ≤ C r_m^{-δ}
‖q‖_{L̲²(Q_{r_m})}`, `‖φ_m‖_{L̲²(Q_{r_n})} ≤ C θ^{(n-m)(1-δ)} r_n^{-δ} ‖q‖_{L̲²(Q_{r_n})}` for
`m < n`, and the decomposition `v_n - u_j = ∑_{m=j}^{n-1} (w_m - φ_m) - ∑_{m<j} φ_m`. -/
theorem caloric_bound_353 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {a : CoefficientField d Λ}
    {A : Mat d} {k : ℕ} (hk : 1 ≤ k)
    {q : Vec d × ℝ → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ z : Vec d × ℝ, q (t • z.1, t ^ 2 * z.2) = t ^ k * q z)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (parabolicCylinder d r)))
    {r₀ δ C₅₂ C₃ C₁ C₂₇ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₅₂ : 0 ≤ C₅₂)
    (hC₃ : 0 ≤ C₃) (hC₁ : 0 ≤ C₁) (hC₂₇ : 0 ≤ C₂₇) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2)
    (u φ p : ℕ → Vec d × ℝ → ℝ)
    (hu : ∀ m, IsCaloricCylinder a (θ⁻¹ ^ m * r₀) (u m) ∧
      scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀)) (fun x => u m x - q x) ≤
        C₅₂ * (θ⁻¹ ^ m * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀)) q)
    (hφ : ∀ m, φ m ∈ caloricGrowthSpace a (k - 1) ∧ ∀ r : ℝ, r₀ ≤ r → r ≤ θ⁻¹ ^ m * r₀ →
      scalarRms volume (parabolicCylinder d r) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * (r / (θ⁻¹ ^ m * r₀)) ^ ((k : ℝ) - δ / 2) *
          scalarRms volume (parabolicCylinder d (θ⁻¹ ^ m * r₀)) (fun x => u (m + 1) x - u m x))
    (hp : ∀ m, p m ∈ caloricPolys A (k - 1) ∧ ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (parabolicCylinder d R) (fun x => φ m x - p m x) ≤
        C₁ * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) (p m))
    (hgrow : ∀ m (t ρ : ℝ), 0 < ρ → 1 ≤ t →
      scalarRms volume (parabolicCylinder d (t * ρ)) (p m) ≤
        C₂₇ * t ^ (k - 1) * scalarRms volume (parabolicCylinder d ρ) (p m)) :
    (∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (θ⁻¹ ^ j * r₀))
        (fun x => (u n x - ∑ m ∈ Finset.range n, φ m x) - q x) ≤
      (C₅₂ + C₃ * (C₅₂ * (Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k + 1)) / (1 - θ ^ (δ / 2)) +
        4 * C₂₇ * (1 + C₃) * (C₅₂ * (Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k + 1)) /
          (1 - θ ^ (1 - δ))) *
        (θ⁻¹ ^ j * r₀) ^ (-δ) * scalarRms volume (parabolicCylinder d (θ⁻¹ ^ j * r₀)) q) ∧
    (∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (θ⁻¹ ^ j * r₀))
        (fun x => (u (n + 1) x - u n x) - φ n x) ≤
      C₃ * (C₅₂ * (Real.sqrt (θ⁻¹ ^ (d + 2)) * θ⁻¹ ^ k + 1)) * ((θ ^ (δ / 2)) ^ (n - j) *
        (θ⁻¹ ^ j * r₀) ^ (-δ)) * scalarRms volume (parabolicCylinder d (θ⁻¹ ^ j * r₀)) q) := by
  have hL : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).2 hθ1
  have e1 : θ⁻¹ ^ (-(δ / 2)) = θ ^ (δ / 2) := by
    rw [Real.inv_rpow hθ0.le, Real.rpow_neg hθ0.le, inv_inv]
  have e2 : θ⁻¹ ^ (δ - 1) = θ ^ (1 - δ) := by
    rw [Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le, neg_sub]
  have h := caloric_bound_353_of_factor hL hk hq hqL2 hr₀ hδ0 hδ1 hC₅₂ hC₃ hC₁ hC₂₇ hsmall u φ p
    hu hφ hp hgrow
  rw [e1, e2] at h
  exact h

end QSH
