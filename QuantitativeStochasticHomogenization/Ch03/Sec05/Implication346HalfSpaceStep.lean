import QuantitativeStochasticHomogenization.Ch03.Sec05.Implication346HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Pieces
import QuantitativeStochasticHomogenization.Ch03.Sec03.Bound353

/-!
# The estimate (3.53) on a family of sets, and (3.46) on half balls for homogeneous `q`

Armstrong–Kuusi–Mourrat, Section 3.5, Exercise 3.39 (AKM 7962-7966: "the proof of Theorem 3.38
follows closely that of Theorem 3.8"), plan row H10b: Steps 1 and 2 of the proof of (3.46)
(AKM 6051-6156) on the half balls `E_r = B_r ∩ H_e`.

* `Family353 E k q D`: the facts on a family of sets `E_r` used by the library proof of (3.53)
  (`bound_353`, Bound353.lean), which uses the balls `B_r` only through them: `E_r` increases with
  `r`, `‖q‖_{L̲²(E_{tr})} = t^k ‖q‖_{L̲²(E_r)}` (`scalarRms_ball_homogeneous`), and the doubling
  `‖f‖_{L̲²(E_r)} ⩽ D ‖f‖_{L̲²(E_{2r})}` (`scalarRms_ball_le` with `D = (2^d)^{1/2}`).
  `Family353.bound_353` is `bound_353` for such a family, step by step (B1, B2, B4, the
  decomposition of `v_n − q`, the two geometric sums). The generalization (rather than a copy for
  half balls) keeps one proof for the balls and the half balls: the half balls are a family
  (`family353_halfBall`, `D = 2^{d/2}`), since `H_e` is a cone (`t E_r = E_{tr}`).
* `implication_346_homogeneous_halfSpace`: the analogue of `implication_346_homogeneous` on half
  balls, deterministic: from (3.52) on half balls (`IsSolutionHalfBall` with the data `q`, the form
  of `HalfSpace352.equation_3_52_halfSpace`), `(iii')_{k−1}` with zero data, `(i)_{k−1}` and the
  growth (3.27) of `Ā_{k−1}(H_e)` as hypotheses, there is `u ∈ A_k(H_e)` with the SAME trace `q`
  and `‖u − q‖_{L̲²(E_{2^j r₀})} ⩽ C (2^j r₀)^{−δ} ‖q‖_{L̲²(E_{2^j r₀})}`.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace346

variable {d : ℕ}

/-- The facts on the sets `E_r` used by the proof of (3.53), for `q` homogeneous of degree `k`:
`E_r` increases with `r`, `‖q‖_{L̲²(E_{tr})} = t^k ‖q‖_{L̲²(E_r)}`, the doubling
`‖f‖_{L̲²(E_r)} ⩽ D ‖f‖_{L̲²(E_{2r})}`, and `q ∈ L²(E_r)`. -/
structure Family353 (E : ℝ → Set (Vec d)) (k : ℕ) (q : Vec d → ℝ) (D : ℝ) : Prop where
  mono : ∀ r R : ℝ, r ≤ R → E r ⊆ E R
  hom : ∀ t : ℝ, 0 < t → ∀ r : ℝ,
    scalarRms volume (E (t * r)) q = t ^ k * scalarRms volume (E r) q
  doubling : ∀ r : ℝ, 0 < r → ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (E (2 * r))) →
    scalarRms volume (E r) f ≤ D * scalarRms volume (E (2 * r)) f
  nonneg : 0 ≤ D
  memLp : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (E r))

variable {E : ℝ → Set (Vec d)} {k : ℕ} {q : Vec d → ℝ} {D : ℝ}

/-- (B1) on a family (as `scalarRms_increment_le`): the increment `w_m = u_{m+1} − u_m` of two
solutions close to `q`. -/
theorem Family353.increment_le (hE : Family353 E k q D) {r C δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) {u₀ u₁ : Vec d → ℝ} (hu₀ : MemLp u₀ 2 (volume.restrict (E r)))
    (hu₁ : MemLp u₁ 2 (volume.restrict (E (2 * r))))
    (hb₀ : scalarRms volume (E r) (fun x => u₀ x - q x) ≤
      C * r ^ (-δ) * scalarRms volume (E r) q)
    (hb₁ : scalarRms volume (E (2 * r)) (fun x => u₁ x - q x) ≤
      C * (2 * r) ^ (-δ) * scalarRms volume (E (2 * r)) q) :
    scalarRms volume (E r) (fun x => u₁ x - u₀ x) ≤
      C * (D * 2 ^ k + 1) * r ^ (-δ) * scalarRms volume (E r) q := by
  have h2r : r ≤ 2 * r := by linarith
  have hu₁r : MemLp u₁ 2 (volume.restrict (E r)) :=
    hu₁.mono_measure (Measure.restrict_mono (hE.mono _ _ h2r) le_rfl)
  have hqr := hE.memLp r hr
  have e : (fun x => u₁ x - u₀ x) = fun x => (u₁ x - q x) - (u₀ x - q x) := by funext x; ring
  rw [e]
  refine (scalarRms_sub_le (hu₁r.sub hqr) (hu₀.sub hqr)).trans ?_
  have h1 := hE.doubling r hr _ (hu₁.sub (hE.memLp _ (by linarith)))
  rw [hE.hom 2 two_pos] at hb₁
  have hpow : (2 * r) ^ (-δ) ≤ r ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hr h2r (by linarith)
  have hq0 := scalarRms_nonneg (E r) q
  have hs := hE.nonneg
  calc scalarRms volume (E r) (fun x => u₁ x - q x) +
        scalarRms volume (E r) (fun x => u₀ x - q x)
      ≤ D * (C * (2 * r) ^ (-δ) * (2 ^ k * scalarRms volume (E r) q)) +
          C * r ^ (-δ) * scalarRms volume (E r) q :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hb₁ hs)) hb₀
    _ ≤ D * (C * r ^ (-δ) * (2 ^ k * scalarRms volume (E r) q)) +
          C * r ^ (-δ) * scalarRms volume (E r) q :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC) (mul_nonneg (by positivity) hq0)) hs) le_rfl
    _ = _ := by ring

/-- (B2) on a family (as `scalarRms_correction_small`): the correction of `w` by `(iii')_{k−1}` on
the smaller set `E_ρ`, `ρ = R/t`. -/
theorem Family353.correction_small (hE : Family353 E k q D) {ρ t C₃ K δ : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) (hC₃ : 0 ≤ C₃) {w φ : Vec d → ℝ}
    (hφ : scalarRms volume (E ρ) (fun x => w x - φ x) ≤
      C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * scalarRms volume (E (t * ρ)) w)
    (hw : scalarRms volume (E (t * ρ)) w ≤
      K * (t * ρ) ^ (-δ) * scalarRms volume (E (t * ρ)) q) :
    scalarRms volume (E ρ) (fun x => w x - φ x) ≤
      C₃ * K * (t ^ (-(δ / 2)) * ρ ^ (-δ)) * scalarRms volume (E ρ) q := by
  rw [hE.hom t ht] at hw
  have hc : 0 ≤ C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) :=
    mul_nonneg hC₃ (Real.rpow_nonneg (by positivity) _)
  refine hφ.trans ((mul_le_mul_of_nonneg_left hw hc).trans (le_of_eq ?_))
  have e := rpow_combine_one (k := (k : ℝ)) (δ := δ) ht hρ
  rw [Real.rpow_natCast] at e
  calc C₃ * (ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * (K * (t * ρ) ^ (-δ) *
        (t ^ k * scalarRms volume (E ρ) q))
      = C₃ * K * ((ρ / (t * ρ)) ^ ((k : ℝ) - δ / 2) * (t * ρ) ^ (-δ) * t ^ k) *
          scalarRms volume (E ρ) q := by ring
    _ = _ := by rw [e]

/-- (B4) on a family (as `scalarRms_correction_large`): the growth of a correction `φ` close to
`p ∈ Ā_{k−1}` from `E_ρ` to `E_{tρ}`. -/
theorem Family353.correction_large (hk : 1 ≤ k) (hE : Family353 E k q D)
    {ρ t r₀ C₁ C₂₇ C₃ K δ : ℝ} (hρ : 0 < ρ) (ht : 1 ≤ t) (hr₀ : 0 < r₀) (hr₀ρ : r₀ ≤ ρ)
    (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2) (hC₂₇ : 0 ≤ C₂₇)
    (hC₃ : 0 ≤ C₃) {w φ p : Vec d → ℝ} (hwL2 : MemLp w 2 (volume.restrict (E ρ)))
    (hφL2 : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (E r)))
    (hpL2 : ∀ r : ℝ, 0 < r → MemLp p 2 (volume.restrict (E r)))
    (hφp : ∀ R : ℝ, r₀ ≤ R → scalarRms volume (E R) (fun x => φ x - p x) ≤
      C₁ * R ^ (-δ) * scalarRms volume (E R) p)
    (hgrow : scalarRms volume (E (t * ρ)) p ≤ C₂₇ * t ^ (k - 1) * scalarRms volume (E ρ) p)
    (hφw : scalarRms volume (E ρ) (fun x => w x - φ x) ≤ C₃ * scalarRms volume (E ρ) w)
    (hw : scalarRms volume (E ρ) w ≤ K * ρ ^ (-δ) * scalarRms volume (E ρ) q) :
    scalarRms volume (E (t * ρ)) φ ≤
      4 * C₂₇ * (1 + C₃) * K * (t ^ (δ - 1) * (t * ρ) ^ (-δ)) *
        scalarRms volume (E (t * ρ)) q := by
  have ht0 : 0 < t := by linarith
  have htρ : 0 < t * ρ := mul_pos ht0 hρ
  have hr₀tρ : r₀ ≤ t * ρ := hr₀ρ.trans (by nlinarith)
  have hsm : ∀ R : ℝ, r₀ ≤ R → C₁ * R ^ (-δ) ≤ 1 / 2 := fun R hR =>
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ hR (by linarith)) hC₁).trans
      hsmall
  -- `‖φ‖_{tρ} ≤ 2 ‖p‖_{tρ}` and `‖p‖_ρ ≤ 2 ‖φ‖_ρ`
  have h1 : scalarRms volume (E (t * ρ)) φ ≤ 2 * scalarRms volume (E (t * ρ)) p := by
    have h := scalarRms_le_add_of_sub (hpL2 _ htρ) (hφL2 _ htρ)
    have e : (fun x => p x - φ x) = fun x => -1 * (φ x - p x) := by funext x; ring
    rw [e, scalarRms_const_mul, abs_neg, abs_one, one_mul] at h
    have h' := hφp _ hr₀tρ
    have := hsm _ hr₀tρ
    have hp0 := scalarRms_nonneg (E (t * ρ)) p
    nlinarith
  have h2 : scalarRms volume (E ρ) p ≤ 2 * scalarRms volume (E ρ) φ := by
    have h := scalarRms_le_add_of_sub (hφL2 _ hρ) (hpL2 _ hρ)
    have h' := hφp _ hr₀ρ
    have := hsm _ hr₀ρ
    have hp0 := scalarRms_nonneg (E ρ) p
    nlinarith
  have h3 : scalarRms volume (E ρ) φ ≤ (1 + C₃) * scalarRms volume (E ρ) w := by
    have h := scalarRms_le_add_of_sub hwL2 (hφL2 _ hρ)
    linarith
  rw [hE.hom t ht0]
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
  have hw0 := scalarRms_nonneg (E ρ) w
  calc scalarRms volume (E (t * ρ)) φ
      ≤ 2 * (C₂₇ * t ^ (k - 1) * (2 * ((1 + C₃) * (K * ρ ^ (-δ) *
          scalarRms volume (E ρ) q)))) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (hgrow.trans ?_) (by norm_num))
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hw (by linarith)))
          (by norm_num)
    _ = 4 * C₂₇ * (1 + C₃) * K * (t ^ (k - 1) * ρ ^ (-δ)) * scalarRms volume (E ρ) q := by
        ring
    _ = _ := by rw [hpow]; ring

/-- The corrections of the scales below `r_j` in (3.53) (the sum `∑_{m<j} ‖φ_m‖_{L̲²(E_{r_j})}` of
`bound_353`, by (B4) and a geometric sum in `2^{δ−1}`). -/
private theorem Family353.corrections_le (hk : 1 ≤ k) (hE : Family353 E k q D)
    {r₀ δ C₃ C₁ C₂₇ K₁ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₃ : 0 ≤ C₃)
    (hC₁ : 0 ≤ C₁) (hC₂₇ : 0 ≤ C₂₇) (hK₁0 : 0 ≤ K₁) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2)
    (u φ p : ℕ → Vec d → ℝ) (huL2 : ∀ m, MemLp (u m) 2 (volume.restrict (E (2 ^ m * r₀))))
    (hφL2 : ∀ m (r : ℝ), 0 < r → MemLp (φ m) 2 (volume.restrict (E r)))
    (hφ : ∀ m (r : ℝ), r₀ ≤ r → r ≤ 2 ^ m * r₀ →
      scalarRms volume (E r) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * (r / (2 ^ m * r₀)) ^ ((k : ℝ) - δ / 2) *
          scalarRms volume (E (2 ^ m * r₀)) (fun x => u (m + 1) x - u m x))
    (hpL2 : ∀ m (r : ℝ), 0 < r → MemLp (p m) 2 (volume.restrict (E r)))
    (hp : ∀ m (R : ℝ), r₀ ≤ R → scalarRms volume (E R) (fun x => φ m x - p m x) ≤
      C₁ * R ^ (-δ) * scalarRms volume (E R) (p m))
    (hgrow : ∀ m (t ρ : ℝ), 0 < ρ → 1 ≤ t →
      scalarRms volume (E (t * ρ)) (p m) ≤ C₂₇ * t ^ (k - 1) * scalarRms volume (E ρ) (p m))
    (hw : ∀ m, scalarRms volume (E (2 ^ m * r₀)) (fun x => u (m + 1) x - u m x) ≤
      K₁ * (2 ^ m * r₀) ^ (-δ) * scalarRms volume (E (2 ^ m * r₀)) q) (j : ℕ) :
    ∑ m ∈ Finset.range j, |(1 : ℝ)| * scalarRms volume (E (2 ^ j * r₀)) (φ m) ≤
      4 * C₂₇ * (1 + C₃) * K₁ / (1 - (2 : ℝ) ^ (δ - 1)) * (2 ^ j * r₀) ^ (-δ) *
        scalarRms volume (E (2 ^ j * r₀)) q := by
  have hρ : ∀ m : ℕ, 0 < (2 : ℝ) ^ m * r₀ := fun m => by positivity
  have hr₀ρ : ∀ m : ℕ, r₀ ≤ (2 : ℝ) ^ m * r₀ := fun m => by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hx2 : (0 : ℝ) ≤ (2 : ℝ) ^ (δ - 1) := (Real.rpow_pos_of_pos two_pos _).le
  have hx2' : (2 : ℝ) ^ (δ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq0 := scalarRms_nonneg (E (2 ^ j * r₀)) q
  have hρδ : 0 ≤ (2 ^ j * r₀ : ℝ) ^ (-δ) := Real.rpow_nonneg (hρ j).le _
  have hterm : ∀ m ∈ Finset.range j, |(1 : ℝ)| * scalarRms volume (E (2 ^ j * r₀)) (φ m) ≤
      4 * C₂₇ * (1 + C₃) * K₁ * ((2 : ℝ) ^ (δ - 1)) ^ (j - m) * ((2 ^ j * r₀) ^ (-δ) *
        scalarRms volume (E (2 ^ j * r₀)) q) := fun m hm => by
    have hmj : m ≤ j := (Finset.mem_range.1 hm).le
    rw [abs_one, one_mul]
    have ht1 : (1 : ℝ) ≤ 2 ^ (j - m) := one_le_pow₀ (by norm_num)
    have hφw : scalarRms volume (E (2 ^ m * r₀)) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * scalarRms volume (E (2 ^ m * r₀)) (fun x => u (m + 1) x - u m x) := by
      have h := hφ m _ (hr₀ρ m) le_rfl
      rwa [div_self (hρ m).ne', Real.one_rpow, mul_one] at h
    have hmono : (2 : ℝ) ^ m * r₀ ≤ 2 ^ (m + 1) * r₀ := by
      rw [pow_succ]; nlinarith [hρ m]
    have hwL2 : MemLp (fun x => u (m + 1) x - u m x) 2 (volume.restrict (E (2 ^ m * r₀))) :=
      ((huL2 (m + 1)).mono_measure (Measure.restrict_mono (hE.mono _ _ hmono) le_rfl)).sub
        (huL2 m)
    have h := hE.correction_large hk (hρ m) ht1 hr₀ (hr₀ρ m) hδ0.le hC₁ hsmall hC₂₇ hC₃
      hwL2 (hφL2 m) (hpL2 m) (hp m) (hgrow m _ _ (hρ m) ht1) hφw (hw m)
    rw [two_pow_sub_mul hmj, two_pow_rpow] at h
    refine h.trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hgeo : ∑ m ∈ Finset.range j, ((2 : ℝ) ^ (δ - 1)) ^ (j - m) ≤
      1 / (1 - (2 : ℝ) ^ (δ - 1)) := by
    rw [← Finset.sum_range_reflect]
    have e : ∀ i ∈ Finset.range j, ((2 : ℝ) ^ (δ - 1)) ^ (j - (j - 1 - i)) ≤
        ((2 : ℝ) ^ (δ - 1)) ^ i := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      exact pow_le_pow_of_le_one hx2 hx2'.le (by omega)
    refine (Finset.sum_le_sum e).trans ?_
    have h := geom_sum_Ico_le_of_lt_one hx2 hx2' (m := 0) (n := j)
    rwa [← Finset.range_eq_Ico, pow_zero] at h
  have hc : 0 ≤ 4 * C₂₇ * (1 + C₃) * K₁ := by positivity
  calc (4 * C₂₇ * (1 + C₃) * K₁ * ∑ m ∈ Finset.range j, ((2 : ℝ) ^ (δ - 1)) ^ (j - m)) *
        ((2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q)
      ≤ (4 * C₂₇ * (1 + C₃) * K₁ * (1 / (1 - (2 : ℝ) ^ (δ - 1)))) *
        ((2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeo hc) (mul_nonneg hρδ hq0)
    _ = _ := by ring

/-- **(3.53) on a family of sets** (`bound_353` with the balls `B_r` replaced by a `Family353`,
step by step): for the radii `r_m = 2^m r₀`, `v_n = u_n − ∑_{m<n} φ_m` satisfies
`‖v_n − q‖_{L̲²(E_{r_j})} ⩽ C r_j^{−δ} ‖q‖_{L̲²(E_{r_j})}` for `j ⩽ n`, and its increments
`v_{n+1} − v_n = w_n − φ_n` are geometrically small on `E_{r_j}`. -/
theorem Family353.bound_353 (hk : 1 ≤ k) (hE : Family353 E k q D)
    {r₀ δ C₅₂ C₃ C₁ C₂₇ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₅₂ : 0 ≤ C₅₂)
    (hC₃ : 0 ≤ C₃) (hC₁ : 0 ≤ C₁) (hC₂₇ : 0 ≤ C₂₇) (hsmall : C₁ * r₀ ^ (-δ) ≤ 1 / 2)
    (u φ p : ℕ → Vec d → ℝ)
    (hu : ∀ m, MemLp (u m) 2 (volume.restrict (E (2 ^ m * r₀))) ∧
      scalarRms volume (E (2 ^ m * r₀)) (fun x => u m x - q x) ≤
        C₅₂ * (2 ^ m * r₀) ^ (-δ) * scalarRms volume (E (2 ^ m * r₀)) q)
    (hφL2 : ∀ m (r : ℝ), 0 < r → MemLp (φ m) 2 (volume.restrict (E r)))
    (hφ : ∀ m (r : ℝ), r₀ ≤ r → r ≤ 2 ^ m * r₀ →
      scalarRms volume (E r) (fun x => (u (m + 1) x - u m x) - φ m x) ≤
        C₃ * (r / (2 ^ m * r₀)) ^ ((k : ℝ) - δ / 2) *
          scalarRms volume (E (2 ^ m * r₀)) (fun x => u (m + 1) x - u m x))
    (hpL2 : ∀ m (r : ℝ), 0 < r → MemLp (p m) 2 (volume.restrict (E r)))
    (hp : ∀ m (R : ℝ), r₀ ≤ R → scalarRms volume (E R) (fun x => φ m x - p m x) ≤
      C₁ * R ^ (-δ) * scalarRms volume (E R) (p m))
    (hgrow : ∀ m (t ρ : ℝ), 0 < ρ → 1 ≤ t →
      scalarRms volume (E (t * ρ)) (p m) ≤ C₂₇ * t ^ (k - 1) * scalarRms volume (E ρ) (p m)) :
    (∀ j n, j ≤ n → scalarRms volume (E (2 ^ j * r₀))
        (fun x => (u n x - ∑ m ∈ Finset.range n, φ m x) - q x) ≤
      (C₅₂ + C₃ * (C₅₂ * (D * 2 ^ k + 1)) / (1 - (2 : ℝ) ^ (-(δ / 2))) +
        4 * C₂₇ * (1 + C₃) * (C₅₂ * (D * 2 ^ k + 1)) / (1 - (2 : ℝ) ^ (δ - 1))) *
        (2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q) ∧
    (∀ j n, j ≤ n → scalarRms volume (E (2 ^ j * r₀))
        (fun x => (u (n + 1) x - u n x) - φ n x) ≤
      C₃ * (C₅₂ * (D * 2 ^ k + 1)) * (((2 : ℝ) ^ (-(δ / 2))) ^ (n - j) *
        (2 ^ j * r₀) ^ (-δ)) * scalarRms volume (E (2 ^ j * r₀)) q) := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = C₅₂ * (D * 2 ^ k + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; have := hE.nonneg; positivity
  rw [← hK₁]
  have hρ : ∀ m : ℕ, 0 < (2 : ℝ) ^ m * r₀ := fun m => by positivity
  have hr₀ρ : ∀ m : ℕ, r₀ ≤ (2 : ℝ) ^ m * r₀ := fun m => by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hρmono : ∀ m n : ℕ, m ≤ n → (2 : ℝ) ^ m * r₀ ≤ 2 ^ n * r₀ := fun m n h => by
    have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  -- (B1)
  have hw : ∀ m, scalarRms volume (E (2 ^ m * r₀)) (fun x => u (m + 1) x - u m x) ≤
      K₁ * (2 ^ m * r₀) ^ (-δ) * scalarRms volume (E (2 ^ m * r₀)) q := fun m => by
    have h1 := (hu (m + 1)).2
    rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc] at h1
    have h := hE.increment_le (hρ m) hδ0.le hC₅₂ (hu m).1
      (by have := (hu (m + 1)).1; rwa [pow_succ, mul_comm _ (2 : ℝ), mul_assoc] at this)
      (hu m).2 h1
    rwa [← hK₁] at h
  -- (B2)
  have hB : ∀ j n, j ≤ n → scalarRms volume (E (2 ^ j * r₀))
      (fun x => (u (n + 1) x - u n x) - φ n x) ≤
      C₃ * K₁ * (((2 : ℝ) ^ (-(δ / 2))) ^ (n - j) * (2 ^ j * r₀) ^ (-δ)) *
        scalarRms volume (E (2 ^ j * r₀)) q := fun j n hjn => by
    have ht : (0 : ℝ) < 2 ^ (n - j) := by positivity
    have hφn := hφ n _ (hr₀ρ j) (hρmono j n hjn)
    rw [← two_pow_sub_mul hjn r₀] at hφn
    have hwn := hw n
    rw [← two_pow_sub_mul hjn r₀] at hwn
    have h := hE.correction_small (hρ j) ht hC₃ hφn hwn
    rwa [two_pow_rpow] at h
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
  have hx1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(δ / 2)) := (Real.rpow_pos_of_pos two_pos _).le
  have hx1' : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρj := hρ j
  have hqj := hE.memLp _ hρj
  have hq0 := scalarRms_nonneg (E (2 ^ j * r₀)) q
  have hρδ : 0 ≤ (2 ^ j * r₀ : ℝ) ^ (-δ) := Real.rpow_nonneg hρj.le _
  -- membership in `L²(E_{r_j})`
  have huL2 : ∀ m, j ≤ m → MemLp (u m) 2 (volume.restrict (E (2 ^ j * r₀))) :=
    fun m hm => (hu m).1.mono_measure (Measure.restrict_mono
      (hE.mono _ _ (hρmono j m hm)) le_rfl)
  classical
  set F : ℕ → Vec d → ℝ := fun m => if j ≤ m then fun x => (u (m + 1) x - u m x) - φ m x
    else fun _ => 0 with hFdef
  have hF : ∀ m, MemLp (F m) 2 (volume.restrict (E (2 ^ j * r₀))) := fun m => by
    by_cases h : j ≤ m
    · simp only [hFdef, h, ite_true]
      exact ((huL2 (m + 1) (by omega)).sub (huL2 m h)).sub (hφL2 m _ hρj)
    · simp only [hFdef, h, ite_false]; exact MemLp.zero
  have hS1 := scalarRms_finset_sum_le (Finset.Ico j n) hF (fun _ => 1)
  have hS2 := scalarRms_finset_sum_le (Finset.range j) (fun m => hφL2 m _ hρj) (fun _ => 1)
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
  have hT1 : ∑ m ∈ Finset.Ico j n, |(1 : ℝ)| * scalarRms volume (E (2 ^ j * r₀)) (F m) ≤
      C₃ * K₁ / (1 - (2 : ℝ) ^ (-(δ / 2))) * (2 ^ j * r₀) ^ (-δ) *
        scalarRms volume (E (2 ^ j * r₀)) q := by
    have hterm : ∀ m ∈ Finset.Ico j n, |(1 : ℝ)| * scalarRms volume (E (2 ^ j * r₀)) (F m) ≤
        C₃ * K₁ * ((2 : ℝ) ^ (-(δ / 2))) ^ (m - j) * ((2 ^ j * r₀) ^ (-δ) *
          scalarRms volume (E (2 ^ j * r₀)) q) := fun m hm => by
      have hjm := (Finset.mem_Ico.1 hm).1
      simp only [abs_one, one_mul, hFdef, hjm, ite_true]
      refine (hB j m hjm).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have hgeo : ∑ i ∈ Finset.range (n - j), ((2 : ℝ) ^ (-(δ / 2))) ^ i ≤
        1 / (1 - (2 : ℝ) ^ (-(δ / 2))) := by
      have h := geom_sum_Ico_le_of_lt_one hx1 hx1' (m := 0) (n := n - j)
      rwa [← Finset.range_eq_Ico, pow_zero] at h
    have hc : 0 ≤ C₃ * K₁ := mul_nonneg hC₃ hK₁0
    calc (C₃ * K₁ * ∑ i ∈ Finset.range (n - j), ((2 : ℝ) ^ (-(δ / 2))) ^ i) *
          ((2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q)
        ≤ (C₃ * K₁ * (1 / (1 - (2 : ℝ) ^ (-(δ / 2))))) *
          ((2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeo hc) (mul_nonneg hρδ hq0)
      _ = _ := by ring
  -- the corrections of the scales below `r_j`
  have hT2 := hE.corrections_le hk hr₀ hδ0 hδ1 hC₃ hC₁ hC₂₇ hK₁0 hsmall u φ p
    (fun m => (hu m).1) hφL2 hφ hpL2 hp hgrow hw j
  -- assembly
  rw [show (fun x => (u n x - ∑ m ∈ Finset.range n, φ m x) - q x) =
      fun x => ((u j x - q x) + ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) -
        ∑ m ∈ Finset.range j, φ m x from funext (hdec n hjn)]
  have hmemA : MemLp (fun x => u j x - q x) 2 (volume.restrict (E (2 ^ j * r₀))) :=
    (huL2 j le_rfl).sub hqj
  have hmemS1 : MemLp (fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) 2
      (volume.restrict (E (2 ^ j * r₀))) := by
    have h := memLp_finsetSum' (Finset.Ico j n) (fun m _ => hF m)
    have e : (∑ m ∈ Finset.Ico j n, F m) =
        fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x) := by
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hFdef, (Finset.mem_Ico.1 hm).1, ite_true]
    rwa [e] at h
  have hmemS2 : MemLp (fun x => ∑ m ∈ Finset.range j, φ m x) 2
      (volume.restrict (E (2 ^ j * r₀))) := by
    have h := memLp_finsetSum' (Finset.range j) (fun m _ => hφL2 m _ hρj)
    have e : (∑ m ∈ Finset.range j, φ m) = fun x => ∑ m ∈ Finset.range j, φ m x := by
      funext x; rw [Finset.sum_apply]
    rwa [e] at h
  calc scalarRms volume (E (2 ^ j * r₀))
        (fun x => ((u j x - q x) + ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x)) -
          ∑ m ∈ Finset.range j, φ m x)
      ≤ (scalarRms volume (E (2 ^ j * r₀)) (fun x => u j x - q x) +
          scalarRms volume (E (2 ^ j * r₀))
            (fun x => ∑ m ∈ Finset.Ico j n, ((u (m + 1) x - u m x) - φ m x))) +
          scalarRms volume (E (2 ^ j * r₀)) (fun x => ∑ m ∈ Finset.range j, φ m x) :=
        (scalarRms_sub_le (hmemA.add hmemS1) hmemS2).trans
          (add_le_add (scalarRms_add_le hmemA hmemS1) le_rfl)
    _ ≤ (C₅₂ * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (E (2 ^ j * r₀)) q +
          C₃ * K₁ / (1 - (2 : ℝ) ^ (-(δ / 2))) * (2 ^ j * r₀) ^ (-δ) *
            scalarRms volume (E (2 ^ j * r₀)) q) +
          4 * C₂₇ * (1 + C₃) * K₁ / (1 - (2 : ℝ) ^ (δ - 1)) * (2 ^ j * r₀) ^ (-δ) *
            scalarRms volume (E (2 ^ j * r₀)) q :=
        add_le_add (add_le_add (hu j).2 (hS1.trans hT1)) (hS2.trans hT2)
    _ = _ := by ring

/-- **The half balls form a `Family353`**: for `q` homogeneous of degree `k` with `q ∈ L²(E_r)`,
`E_r = B_r ∩ H_e` with the doubling constant `D = 2^{d/2}` (`t E_r = E_{tr}`, `H_e` a cone;
`scalarRms_halfBall_dir_le`). -/
theorem family353_halfBall {n k : ℕ} {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {q : Vec (n + 1) → ℝ} (hq : ∀ t : ℝ, 0 < t → ∀ x, q (t • x) = t ^ k * q x)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp q 2 (volume.restrict (ball 0 r ∩ halfSpace e))) :
    Family353 (fun r => ball (0 : Vec (n + 1)) r ∩ halfSpace e) k q
      ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) where
  mono r R h := inter_subset_inter_left _ (ball_zero_subset_ball_zero h)
  hom t ht r := by
    have h := TwoScale.scalarRms_comp_smul ht (ball (0 : Vec (n + 1)) r ∩ halfSpace e) q
    rw [← halfBall_dir_eq_smul ht] at h
    show scalarRms volume (ball 0 (t * r) ∩ halfSpace e) q = _
    rw [← h, show (fun y => q (t • y)) = fun y => t ^ k * q y from funext (hq t ht),
      scalarRms_const_mul, abs_of_pos (pow_pos ht k)]
  doubling r hr f hf := by
    have h := scalarRms_halfBall_dir_le he hr (by linarith : r ≤ 2 * r) hf.integrable_sq
    rwa [show 2 * r / r = 2 by field_simp] at h
  nonneg := by positivity
  memLp := hqL2
/-- The growth of the limit (the last step of `implication_346_homogeneous`, on half balls): from
the estimate on the half balls `E_{2^j r₀}`, `r^{−(k+1)} ‖u‖_{L̲²(E_r)} → 0`. -/
private theorem tendsto_of_estimate {n k : ℕ} {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {q ul : Vec (n + 1) → ℝ} {r₀ δ K : ℝ}
    (hE : Family353 (fun r => ball (0 : Vec (n + 1)) r ∩ halfSpace e) k q
      ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)))
    (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hK : 0 ≤ K)
    (hul : ∀ R : ℝ, 0 < R → MemLp ul 2 (volume.restrict (ball 0 R ∩ halfSpace e)))
    (hest : ∀ j : ℕ, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
      (fun x => ul x - q x) ≤
        K * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q) :
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) ul)
      atTop (𝓝 0) := by
  set D : ℝ := (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := hE.nonneg
  have hρ : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * r₀ := fun j => by positivity
  have hr₀ρ : ∀ m : ℕ, r₀ ≤ (2 : ℝ) ^ m * r₀ := fun m => by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hq1 : ∀ t : ℝ, 0 < t → scalarRms volume (ball 0 t ∩ halfSpace e) q =
      t ^ k * scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q := fun t ht => by
    have h := hE.hom t ht 1
    simpa only [mul_one] using h
  obtain ⟨Cg, hCg⟩ : ∃ C : ℝ, C = (1 + D * K * r₀ ^ (-δ) * 2 ^ k) *
      scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q := ⟨_, rfl⟩
  have hq10 := scalarRms_nonneg (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q
  have hCg0 : 0 ≤ Cg := by
    rw [hCg]; have := Real.rpow_nonneg hr₀.le (-δ); positivity
  have hbound : ∀ r : ℝ, r₀ ≤ r →
      scalarRms volume (ball 0 r ∩ halfSpace e) ul ≤ Cg * r ^ k := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
    classical
    have hex : ∃ j : ℕ, r ≤ 2 ^ j * r₀ := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / r₀) (one_lt_two : (1 : ℝ) < 2)
      exact ⟨j, by rw [div_lt_iff₀ hr₀] at hj; linarith⟩
    obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
    have hj1 : r ≤ 2 ^ j * r₀ := by rw [hjdef]; exact Nat.find_spec hex
    have hj2 : 2 ^ j * r₀ ≤ 2 * r := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, pow_zero, one_mul]; linarith
      · have h := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
        push Not at h
        have e : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [e]; nlinarith
    have hulr := hul r hr0
    have hqr : MemLp q 2 (volume.restrict (ball 0 r ∩ halfSpace e)) := hE.memLp r hr0
    have hqj : MemLp q 2 (volume.restrict (ball 0 (2 ^ j * r₀) ∩ halfSpace e)) :=
      hE.memLp _ (hρ j)
    have hsplit : scalarRms volume (ball 0 r ∩ halfSpace e) ul ≤
        scalarRms volume (ball 0 r ∩ halfSpace e) q +
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => ul x - q x) := by
      have h := scalarRms_add_le (f := q) (g := fun x => ul x - q x) hqr (hulr.sub hqr)
      simpa only [add_sub_cancel] using h
    have h1 := scalarRms_halfBall_dir_le he hr0 hj1 ((hul _ (hρ j)).sub hqj).integrable_sq
    have hratio : (2 ^ j * r₀ / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ D :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hr0]; linarith) (by positivity)
    have hpow : (2 ^ j * r₀ : ℝ) ^ (-δ) ≤ r₀ ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hr₀ (hr₀ρ j) (by linarith)
    have hqj' : scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q ≤ 2 ^ k * r ^ k *
        scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q := by
      rw [hq1 _ (hρ j), ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hρ j).le hj2 k) hq10
    calc scalarRms volume (ball 0 r ∩ halfSpace e) ul
        ≤ r ^ k * scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q +
            D * (K * r₀ ^ (-δ) * (2 ^ k * r ^ k *
              scalarRms volume (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) q)) := by
          rw [← hq1 r hr0]
          refine hsplit.trans (add_le_add le_rfl ?_)
          refine h1.trans (mul_le_mul hratio ((hest j).trans ?_) (scalarRms_nonneg _ _) hD0)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hK) hqj' (scalarRms_nonneg _ _)
            (mul_nonneg hK (Real.rpow_nonneg hr₀.le _))
      _ = Cg * r ^ k := by rw [hCg]; ring
  have hup : Tendsto (fun r : ℝ => Cg * r⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul Cg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_ge_atTop r₀] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
    calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) ul ≤
          (r ^ (k + 1))⁻¹ * (Cg * r ^ k) :=
          mul_le_mul_of_nonneg_left (hbound r hr) (by positivity)
      _ = Cg * r⁻¹ := by field_simp; ring

/-- **(3.46) on half balls for homogeneous `q`**, deterministic (the analogue of
`implication_346_homogeneous`, plan row H10b; AKM 6051-6156 on `E_r = B_r ∩ H_e`). For
`q ∈ Ā_k` homogeneous of degree `k ⩾ 1`, given above a scale `r₀`:
* (3.52) on half balls: solutions `u ∈ A(E_r)` with `u = q` on `B_r ∩ ∂H_e` and
  `‖u − q‖_{L̲²(E_r)} ⩽ C₅₂ r^{−δ} ‖q‖_{L̲²(E_r)}` (the form of
  `HalfSpace352.equation_3_52_halfSpace`);
* `(iii')_{k−1}` with zero data: for `w ∈ A(E_R)` with `w = 0` on `B_R ∩ ∂H_e`, some
  `φ ∈ A_{k−1}(H_e)` with zero trace and `‖w − φ‖_{L̲²(E_r)} ⩽ C₃ (r/R)^{k−δ/2} ‖w‖_{L̲²(E_R)}`;
* `(i)_{k−1}`: every `φ ∈ A_{k−1}(H_e)` is `C₁ R^{−δ}`-close to some `p ∈ Ā_{k−1}(H_e)`;
* the growth (3.27) of `Ā_{k−1}(H_e)`, `‖p‖_{L̲²(E_{tρ})} ⩽ C₂₇ t^{k−1} ‖p‖_{L̲²(E_ρ)}` (for the
  polynomials of `Ā_{k−1}` it is `scalarRms_poly_growth`; on `Ā_{k−1}(H_e)` it follows from (3.143),
  plan gap G3, card H11);
there is `u ∈ A_k(H_e)` with the trace `q` on `∂H_e` and
`‖u − q‖_{L̲²(E_{2^j r₀})} ⩽ C (2^j r₀)^{−δ} ‖q‖_{L̲²(E_{2^j r₀})}` for every `j`.

The steps of `implication_346_homogeneous`: Step 1 the sequences `u_m`, `w_m = u_{m+1} − u_m`,
`φ_m`, `p_m` on the radii `2^m r₀` and (3.53) (`Family353.bound_353` for the half balls); Step 2
the limit of `v_n = u_n − ∑_{m<n} φ_m` (`solution_limit_isSolutionHalfBall`), its estimate and its
growth. Filled gap (G9: the print does not say which trace the solution of (ii)_k has, nor which
data `(iii')_{k−1}` is used with): the `u_m` all have the trace `q`, so `w_m` has zero trace and
`(iii')_{k−1}` is used with zero data; the corrections `φ_m` have zero trace, so every `v_n` has
the trace `q`, the limit keeps it, and `u ∈ A_k(H_e)` with the same trace as `q`. -/
theorem implication_346_homogeneous_halfSpace {n k : ℕ} (hk : 1 ≤ k) {δ C₅₂ C₃ C₂₇ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC₅₂ : 0 ≤ C₅₂) (hC₃ : 0 ≤ C₃) (hC₂₇ : 0 ≤ C₂₇) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1))
      (e : Vec (n + 1)), euclideanNorm e = 1 → ∀ q : Vec (n + 1) → ℝ,
      q ∈ harmonicPolys A k → (∀ t : ℝ, 0 < t → ∀ x, q (t • x) = t ^ k * q x) →
      ∀ r₀ C₁ : ℝ, 0 < r₀ → 0 ≤ C₁ → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      (∀ r : ℝ, r₀ ≤ r → ∃ u, IsSolutionHalfBall a e r q u ∧
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
          C₅₂ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) q) →
      (∀ R : ℝ, r₀ ≤ R → ∀ w, IsSolutionHalfBall a e R (fun _ => 0) w →
        ∃ φ ∈ halfSpaceGrowthSpace a e (k - 1),
          (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun _ => 0) φ) ∧
          ∀ r : ℝ, r₀ ≤ r → r ≤ R →
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - φ x) ≤
              C₃ * (r / R) ^ ((k : ℝ) - δ / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) w) →
      (∀ φ ∈ halfSpaceGrowthSpace a e (k - 1), ∃ p ∈ halfSpaceHarmonicSpace A e (k - 1),
        ∀ R : ℝ, r₀ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => φ x - p x) ≤
          C₁ * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) →
      (∀ p ∈ halfSpaceHarmonicSpace A e (k - 1), ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
        scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e) p ≤
          C₂₇ * t ^ (k - 1) * scalarRms volume (ball 0 ρ ∩ halfSpace e) p) →
      ∃ u ∈ halfSpaceGrowthSpace a e k, (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R q u) ∧
        ∀ j : ℕ, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) (fun x => u x - q x) ≤
          C * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ,
      K₁ = C₅₂ * ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * 2 ^ k + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₅₃, hK₅₃⟩ : ∃ K : ℝ, K = C₅₂ + C₃ * K₁ / (1 - (2 : ℝ) ^ (-(δ / 2))) +
      4 * C₂₇ * (1 + C₃) * K₁ / (1 - (2 : ℝ) ^ (δ - 1)) := ⟨_, rfl⟩
  have hx2' : (2 : ℝ) ^ (δ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hε1 : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hK₅₃0 : 0 ≤ K₅₃ := by
    rw [hK₅₃]
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(δ / 2)) := by linarith
    have h2 : 0 < 1 - (2 : ℝ) ^ (δ - 1) := by linarith
    positivity
  refine ⟨K₅₃, hK₅₃0, ?_⟩
  intro Λ hΛ a A e he q hqA hq r₀ C₁ hr₀ hC₁ hsmall H52 Hiii Hi Hgrow
  have hρ : ∀ m : ℕ, 0 < (2 : ℝ) ^ m * r₀ := fun m => by positivity
  have hr₀ρ : ∀ m : ℕ, r₀ ≤ (2 : ℝ) ^ m * r₀ := fun m => by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hρmono : ∀ m N : ℕ, m ≤ N → (2 : ℝ) ^ m * r₀ ≤ 2 ^ N * r₀ := fun m N h => by
    have : (2 : ℝ) ^ m ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  obtain ⟨⟨P, hP, hPe⟩, -⟩ := hqA
  have hqP : q = fun x => eval x P := funext hPe
  have hqd : Differentiable ℝ q := by
    rw [hqP]; exact (contDiff_eval_mvPolynomial P (n := 1)).differentiable one_ne_zero
  have hqL2 : ∀ R : ℝ, MemLp q 2 (volume.restrict (ball 0 R ∩ halfSpace e)) ∧
      MemLp (gradient q) 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := fun R => by
    rw [hqP]; exact memLp_eval_halfBall P e R
  have hE := family353_halfBall he hq (fun r _ => (hqL2 r).1)
  -- Step 1: the sequences
  choose u hu using fun m : ℕ => H52 _ (hr₀ρ m)
  have huL2 : ∀ m, MemLp (u m) 2 (volume.restrict (ball 0 (2 ^ m * r₀) ∩ halfSpace e)) :=
    fun m => by obtain ⟨G, hG⟩ := (hu m).1; exact hG.1.1
  have hw : ∀ m, IsSolutionHalfBall a e (2 ^ m * r₀) (fun _ => 0)
      (fun x => u (m + 1) x - u m x) := fun m => by
    have h := ((hu (m + 1)).1.mono (hρmono m (m + 1) (Nat.le_succ m))).sub hqd hqd (hu m).1
    simpa only [sub_self] using h
  choose φ hφA hφ0 hφ using fun m : ℕ => Hiii _ (hr₀ρ m) _ (hw m)
  choose p hpA hp using fun m : ℕ => Hi (φ m) (hφA m)
  have hφL2 : ∀ m (r : ℝ), 0 < r →
      MemLp (φ m) 2 (volume.restrict (ball 0 r ∩ halfSpace e)) :=
    fun m r hr => by obtain ⟨G, hG⟩ := hφ0 m r hr; exact hG.1.1
  have hpL2 : ∀ m (r : ℝ), 0 < r →
      MemLp (p m) 2 (volume.restrict (ball 0 r ∩ halfSpace e)) := fun m r hr => by
    obtain ⟨⟨P', -, hP'⟩, -⟩ := hpA m
    obtain ⟨G, hG, -⟩ := hP' r hr
    exact hG.1
  obtain ⟨hA53, hB53⟩ := hE.bound_353 hk hr₀ hδ0 hδ1 hC₅₂ hC₃ hC₁ hC₂₇ hsmall u φ p
    (fun m => ⟨huL2 m, (hu m).2⟩) hφL2 hφ hpL2 hp (fun m => Hgrow (p m) (hpA m))
  rw [← hK₁] at hA53 hB53
  rw [← hK₅₃] at hA53
  -- Step 2: the limit
  have hsum : ∀ N (R : ℝ), 0 < R → IsSolutionHalfBall a e R (fun _ => 0)
      (fun x => ∑ m ∈ Finset.range N, φ m x) := by
    intro N R hR
    induction N with
    | zero =>
      have h := (hφ0 0 R hR).const_mul (differentiable_const (0 : ℝ)) 0
      simpa only [zero_mul, Finset.range_zero, Finset.sum_empty] using h
    | succ N ih =>
      have h := ih.add (differentiable_const (0 : ℝ)) (differentiable_const (0 : ℝ))
        (hφ0 N R hR)
      simpa only [add_zero, Finset.sum_range_succ] using h
  have hvsol : ∀ N, IsSolutionHalfBall a e (2 ^ N * r₀) q
      (fun x => u N x - ∑ m ∈ Finset.range N, φ m x) := fun N => by
    have h := (hu N).1.sub hqd (differentiable_const (0 : ℝ)) (hsum N _ (hρ N))
    simpa only [sub_zero] using h
  have hvL2 : ∀ N, MemLp (fun x => u N x - ∑ m ∈ Finset.range N, φ m x) 2
      (volume.restrict (ball 0 (2 ^ N * r₀) ∩ halfSpace e)) :=
    fun N => by obtain ⟨G, hG⟩ := hvsol N; exact hG.1.1
  have hε0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(δ / 2)) := (Real.rpow_pos_of_pos two_pos _).le
  obtain ⟨ul, hul, hlim⟩ := solution_limit_isSolutionHalfBall hΛ a he hr₀ hε0 hε1 hqL2
    (fun N x => u N x - ∑ m ∈ Finset.range N, φ m x) hvsol
    (fun j => C₃ * K₁ * (2 ^ j * r₀) ^ (-δ) *
      scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q)
    (fun j => by
      have := Real.rpow_nonneg (hρ j).le (-δ)
      have := scalarRms_nonneg (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩ halfSpace e) q
      positivity)
    (fun j N hjN => by
      have h := hB53 j N hjN
      have hfe : (fun x => (u (N + 1) x - ∑ m ∈ Finset.range (N + 1), φ m x) -
          (u N x - ∑ m ∈ Finset.range N, φ m x)) = fun x => (u (N + 1) x - u N x) - φ N x := by
        funext x; rw [Finset.sum_range_succ]; ring
      rw [hfe]
      refine h.trans (le_of_eq ?_)
      ring)
  have hulL2 : ∀ R : ℝ, 0 < R → MemLp ul 2 (volume.restrict (ball 0 R ∩ halfSpace e)) :=
    fun R hR => by obtain ⟨G, hG⟩ := hul R hR; exact hG.1.1
  -- the estimate for the limit
  have hest : ∀ j : ℕ, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
      (fun x => ul x - q x) ≤
        K₅₃ * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q := by
    intro j
    have hle : ∀ N, j ≤ N → scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
        (fun x => ul x - q x) ≤
        scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
          (fun x => (u N x - ∑ m ∈ Finset.range N, φ m x) - ul x) +
        K₅₃ * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q :=
        fun N hjN => by
      have hvj : MemLp (fun x => u N x - ∑ m ∈ Finset.range N, φ m x) 2
          (volume.restrict (ball 0 (2 ^ j * r₀) ∩ halfSpace e)) :=
        (hvL2 N).mono_measure (Measure.restrict_mono (hE.mono _ _ (hρmono j N hjN)) le_rfl)
      have hfe : (fun x => ul x - q x) = fun x =>
          ((u N x - ∑ m ∈ Finset.range N, φ m x) - q x) -
            ((u N x - ∑ m ∈ Finset.range N, φ m x) - ul x) := by funext x; ring
      rw [hfe]
      refine (scalarRms_sub_le (f := fun x => (u N x - ∑ m ∈ Finset.range N, φ m x) - q x)
        (g := fun x => (u N x - ∑ m ∈ Finset.range N, φ m x) - ul x)
        (hvj.sub (hqL2 _).1) (hvj.sub (hulL2 _ (hρ j)))).trans ?_
      have h := hA53 j N hjN
      linarith
    have hT := (hlim j).add_const (K₅₃ * (2 ^ j * r₀) ^ (-δ) *
      scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) q)
    rw [zero_add] at hT
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop j] with N hN
    exact hle N hN
  -- the trace and the growth of the limit
  refine ⟨ul, ⟨⟨P, hP, fun R hR => ?_⟩, tendsto_of_estimate he hE hr₀ hδ0 hK₅₃0 hulL2 hest⟩,
    hul, hest⟩
  have h := hul R hR
  rw [hqP] at h
  exact h

end HalfSpace346

end QSH
