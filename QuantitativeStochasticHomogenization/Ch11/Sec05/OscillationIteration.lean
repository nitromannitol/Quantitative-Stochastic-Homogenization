import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34

/-!
# Downward iteration of the oscillation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 11.13 (deterministic part): if the affine flatness improves by `1/2` from
`B_t` to `B_{θ t}`, up to an additive error, whenever the oscillation at the scale `t` is at most
`B`, then the oscillations stay below the threshold at all the scales `θ^j R`
(`exists_oscillation_le_of_flatness_improvement`).

The proof follows the discrete iteration of Lemma 3.4. Near-optimal affine functions `p_j` are
chosen on each ball `B_{θ^j R}`; the normalized `L²` norm of the gradient of an affine function on
a ball does not depend on the radius (`slopeNorm`), so that the gradients of two consecutive
approximations differ by the flatnesses, and the oscillation is bounded by the flatness plus the
gradient.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized oscillation `r⁻¹ ‖u - (u)_{B_r}‖_{L̲²(B_r)}`. -/
private def osc (u : Vec d → ℝ) (r : ℝ) : ℝ :=
  1 / r * scalarRms volume (ball (0 : Vec d) r) (fun x => u x - ⨍ y in ball (0 : Vec d) r, u y)

/-- The normalized flatness `r⁻¹ inf_ℓ ‖u - ℓ‖_{L̲²(B_r)}`. -/
private def flat (u : Vec d → ℝ) (r : ℝ) : ℝ :=
  1 / r * ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) r)
    (fun x => u x - (dot qc.1 x + qc.2))

/-- The normalized distance `r⁻¹ ‖u - ℓ‖_{L̲²(B_r)}` to the affine function `ℓ = q·x + c`. -/
private def dev (u : Vec d → ℝ) (r : ℝ) (qc : Vec d × ℝ) : ℝ :=
  1 / r * scalarRms volume (ball (0 : Vec d) r) (fun x => u x - (dot qc.1 x + qc.2))

/-- The `L̲²(B_1)` norm of the linear function `q·x`. -/
private def slopeNorm (q : Vec d) : ℝ :=
  scalarRms volume (ball (0 : Vec d) 1) (fun x => dot q x)

section Dilation

private theorem matrixEllipsoid_smul_one {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    matrixEllipsoid (c • (1 : Mat d)) R = ball 0 (|c| * R) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : euclideanNorm y < R := by simpa [ball] using hy
    show euclideanNorm (Matrix.toLin' (c • (1 : Mat d)) y - 0) < |c| * R
    rw [sub_zero, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      euclideanNorm_smul_abs]
    exact mul_lt_mul_of_pos_left hy' (abs_pos.2 hc)
  · intro hx
    have hx' : euclideanNorm x < |c| * R := by simpa [ball] using hx
    refine ⟨c⁻¹ • x, ?_, ?_⟩
    · show euclideanNorm (c⁻¹ • x - 0) < R
      rw [sub_zero, euclideanNorm_smul_abs, abs_inv, inv_mul_lt_iff₀ (abs_pos.2 hc)]
      exact hx'
    · rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_inv_smul₀ hc]

private theorem scalarRms_ball_abs_mul {c : ℝ} (hc : c ≠ 0) (R : ℝ) (f : Vec d → ℝ) :
    scalarRms volume (ball (0 : Vec d) (|c| * R)) f =
      scalarRms volume (ball (0 : Vec d) R) (fun y => f (c • y)) := by
  have hdet : (c • (1 : Mat d)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  rw [← matrixEllipsoid_smul_one hc R, scalarRms_matrixEllipsoid_eq hdet]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem dot_smul_right_osc (q y : Vec d) (c : ℝ) : dot q (c • y) = c * dot q y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_neg_left_osc (q x : Vec d) : dot (-q) x = - dot q x := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem dot_zero_left_osc (x : Vec d) : dot (0 : Vec d) x = 0 := by
  simp [dot]

private theorem memLp_dot_add_const (q : Vec d) (c r : ℝ) :
    MemLp (fun x => dot q x + c) 2 (volume.restrict (ball (0 : Vec d) r)) :=
  (memLp_dot_ball q r).add (memLp_const c)

private theorem memLp_ball_mono {r t : ℝ} (hrt : r ≤ t) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) t))) :
    MemLp u 2 (volume.restrict (ball (0 : Vec d) r)) :=
  hu.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero hrt) le_rfl)

/-- The `L̲²(B_r)` norm of `q·x` is `r` times its `L̲²(B_1)` norm. -/
private theorem scalarRms_dot_ball_eq (q : Vec d) {r : ℝ} (hr : 0 < r) :
    scalarRms volume (ball (0 : Vec d) r) (fun x => dot q x) = r * slopeNorm q := by
  have h := scalarRms_ball_abs_mul hr.ne' 1 (fun x => dot q x)
  rw [abs_of_pos hr, mul_one] at h
  rw [h]
  simp only [dot_smul_right_osc]
  rw [scalarRms_const_mul, abs_of_pos hr]
  rfl

private theorem slopeNorm_add_le (p q : Vec d) :
    slopeNorm (p + q) ≤ slopeNorm p + slopeNorm q := by
  unfold slopeNorm
  simp only [dot_add_left]
  exact scalarRms_add_le (memLp_dot_ball p 1) (memLp_dot_ball q 1)

private theorem slopeNorm_zero : slopeNorm (0 : Vec d) = 0 := by
  unfold slopeNorm scalarRms
  simp [dot_zero_left_osc]

/-- The linear part of an affine function has no larger `L̲²(B_r)` norm than the function. -/
private theorem scalarRms_dot_le_affine {r : ℝ} (q : Vec d) (c : ℝ) :
    scalarRms volume (ball (0 : Vec d) r) (fun x => dot q x) ≤
      scalarRms volume (ball (0 : Vec d) r) (fun x => dot q x + c) := by
  have h1 : scalarRms volume (ball (0 : Vec d) r) (fun x => dot (-q) x + c) =
      scalarRms volume (ball (0 : Vec d) r) (fun x => dot q x + c) := by
    have h := scalarRms_ball_abs_mul (c := -1) (by norm_num) r (fun x => dot q x + c)
    rw [abs_neg, abs_one, one_mul] at h
    rw [h]
    congr 1
    funext y
    rw [dot_smul_right_osc, dot_neg_left_osc]
    ring
  have e : (fun x => dot q x) =
      fun x => (1 / 2 : ℝ) * (dot q x + c) + (-1 / 2 : ℝ) * (dot (-q) x + c) := by
    funext x
    rw [dot_neg_left_osc]
    ring
  rw [e]
  refine (scalarRms_add_le ((memLp_dot_add_const q c r).const_mul _)
    ((memLp_dot_add_const (-q) c r).const_mul _)).trans ?_
  rw [scalarRms_const_mul, scalarRms_const_mul, h1]
  norm_num
  linarith

end Dilation

section Approximation

private theorem dev_nonneg_aux {r : ℝ} (hr : 0 < r) (u : Vec d → ℝ) (qc : Vec d × ℝ) :
    0 ≤ dev u r qc :=
  mul_nonneg (by positivity) (scalarRms_nonneg _ _)

private theorem flat_le_dev {r : ℝ} (hr : 0 < r) (u : Vec d → ℝ) (qc : Vec d × ℝ) :
    flat u r ≤ dev u r qc := by
  unfold flat dev
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩ qc

private theorem exists_dev_le_flat_add {r : ℝ} (hr : 0 < r) (u : Vec d → ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ qc : Vec d × ℝ, dev u r qc ≤ flat u r + η := by
  have hlt : (⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) r)
      (fun x => u x - (dot qc.1 x + qc.2))) <
      (⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) r)
        (fun x => u x - (dot qc.1 x + qc.2))) + r * η := by
    have : 0 < r * η := mul_pos hr hη
    linarith
  obtain ⟨qc, hqc⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨qc, ?_⟩
  unfold dev flat
  have h : 1 / r * scalarRms volume (ball (0 : Vec d) r) (fun x => u x - (dot qc.1 x + qc.2)) ≤
      1 / r * ((⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) r)
        (fun x => u x - (dot qc.1 x + qc.2))) + r * η) :=
    mul_le_mul_of_nonneg_left hqc.le (by positivity)
  refine h.trans (le_of_eq ?_)
  field_simp

private theorem dev_zero_mean (u : Vec d → ℝ) (r : ℝ) :
    dev u r (0, ⨍ y in ball (0 : Vec d) r, u y) = osc u r := by
  simp [dev, osc, dot_zero_left_osc]

/-- The oscillation is bounded by the distance to an affine function plus its slope. -/
private theorem osc_le_dev_add {r : ℝ} (hr : 0 < r) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r))) (p : Vec d × ℝ) :
    osc u r ≤ dev u r p + slopeNorm p.1 := by
  have h1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' 0 r) hu p.2
  have e : (fun x => u x - p.2) =
      fun x => (u x - (dot p.1 x + p.2)) + dot p.1 x := funext fun x => by ring
  rw [e] at h1
  have h2 := scalarRms_add_le (hu.sub (memLp_dot_add_const p.1 p.2 r)) (memLp_dot_ball p.1 r)
  rw [scalarRms_dot_ball_eq p.1 hr] at h2
  unfold osc dev
  have h3 : scalarRms volume (ball 0 r) (fun x => u x - ⨍ y in ball (0 : Vec d) r, u y) ≤
      scalarRms volume (ball (0 : Vec d) r) (fun x => u x - (dot p.1 x + p.2)) +
        r * slopeNorm p.1 := h1.trans h2
  calc 1 / r * scalarRms volume (ball 0 r) (fun x => u x - ⨍ y in ball (0 : Vec d) r, u y)
      ≤ 1 / r * (scalarRms volume (ball (0 : Vec d) r) (fun x => u x - (dot p.1 x + p.2)) +
        r * slopeNorm p.1) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

/-- The gradients of the near-optimal affine functions on consecutive balls differ by the
flatnesses. -/
private theorem slopeNorm_le_add {θ t : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) t)))
    (p p' : Vec d × ℝ) :
    slopeNorm p'.1 ≤ slopeNorm p.1 + dev u (θ * t) p' +
      Real.sqrt ((1 / θ) ^ d) * (1 / θ) * dev u t p := by
  have hs : 0 < θ * t := mul_pos hθ ht
  have hst : θ * t ≤ t := mul_le_of_le_one_left ht.le hθ1
  have hts : t / (θ * t) = 1 / θ := by field_simp
  set w : Vec d := p'.1 - p.1 with hw
  set δ : ℝ := p'.2 - p.2 with hδ
  have hu' : MemLp u 2 (volume.restrict (ball (0 : Vec d) (θ * t))) := memLp_ball_mono hst hu
  have hfn : (fun x => dot w x + δ) = fun x =>
      (u x - (dot p.1 x + p.2)) - (u x - (dot p'.1 x + p'.2)) := by
    funext x
    have : dot w x = dot p'.1 x - dot p.1 x := by
      have h := dot_add_left p.1 w x
      rw [hw, add_sub_cancel] at h
      linarith
    rw [this, hδ]
    ring
  have h1 := scalarRms_dot_le_affine (r := θ * t) w δ
  rw [hfn] at h1
  have h2 : scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x =>
      (u x - (dot p.1 x + p.2)) - (u x - (dot p'.1 x + p'.2))) ≤
      scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p.1 x + p.2)) +
        scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p'.1 x + p'.2)) :=
    scalarRms_sub_le (f := fun x => u x - (dot p.1 x + p.2))
      (g := fun x => u x - (dot p'.1 x + p'.2)) (hu'.sub (memLp_dot_add_const p.1 p.2 _))
      (hu'.sub (memLp_dot_add_const p'.1 p'.2 _))
  have h3 : scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p.1 x + p.2)) ≤
      Real.sqrt ((t / (θ * t)) ^ d) *
        scalarRms volume (ball (0 : Vec d) t) (fun x => u x - (dot p.1 x + p.2)) :=
    scalarRms_ball_le hs hst (f := fun x => u x - (dot p.1 x + p.2))
      (hu.sub (memLp_dot_add_const p.1 p.2 t))
  rw [hts] at h3
  rw [scalarRms_dot_ball_eq w hs] at h1
  have h4 : slopeNorm p'.1 ≤ slopeNorm p.1 + slopeNorm w := by
    have h := slopeNorm_add_le p.1 w
    rwa [hw, add_sub_cancel] at h
  have h5 : θ * t * slopeNorm w ≤
      scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p'.1 x + p'.2)) +
        Real.sqrt ((1 / θ) ^ d) *
          scalarRms volume (ball (0 : Vec d) t) (fun x => u x - (dot p.1 x + p.2)) := by
    linarith
  have h6 : slopeNorm w ≤ 1 / (θ * t) *
      (scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p'.1 x + p'.2)) +
        Real.sqrt ((1 / θ) ^ d) *
          scalarRms volume (ball (0 : Vec d) t) (fun x => u x - (dot p.1 x + p.2))) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
    linarith
  have h7 : 1 / (θ * t) *
      (scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot p'.1 x + p'.2)) +
        Real.sqrt ((1 / θ) ^ d) *
          scalarRms volume (ball (0 : Vec d) t) (fun x => u x - (dot p.1 x + p.2))) =
      dev u (θ * t) p' + Real.sqrt ((1 / θ) ^ d) * (1 / θ) * dev u t p := by
    unfold dev
    field_simp
  linarith

end Approximation

section Bookkeeping

/-- The discrete iteration: flatnesses `G` contracting by `1/2` up to `e`, gradients `N`
growing by `G (i + 1) + K G i`, and oscillation at most `G + N`. -/
private theorem seq_bound {G N D e : ℕ → ℝ} {K : ℝ} (j : ℕ) (hK : 0 ≤ K) (hG : ∀ i, 0 ≤ G i)
    (hrecG : ∀ i < j, G (i + 1) ≤ G i / 2 + e i)
    (hrecN : ∀ i < j, N (i + 1) ≤ N i + G (i + 1) + K * G i) (hN0 : N 0 = 0)
    (hD : D j ≤ G j + N j) :
    D j ≤ (1 + K) * (2 * G 0 + 2 * ∑ i ∈ Finset.range j, e i) := by
  have key : ∀ n ≤ j, (∑ i ∈ Finset.range (n + 1), G i) + G n ≤
      2 * G 0 + 2 * ∑ i ∈ Finset.range n, e i ∧
      N n + K * G n ≤ (1 + K) * ∑ i ∈ Finset.range (n + 1), G i := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, hN0]
      constructor
      · linarith
      · nlinarith [hG 0]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hrecG n (by omega)
      have h4 := hrecN n (by omega)
      have hS : ∑ i ∈ Finset.range (n + 1 + 1), G i =
          ∑ i ∈ Finset.range (n + 1), G i + G (n + 1) := Finset.sum_range_succ _ _
      have hE : ∑ i ∈ Finset.range (n + 1), e i = ∑ i ∈ Finset.range n, e i + e n :=
        Finset.sum_range_succ _ _
      rw [hS, hE]
      constructor
      · linarith
      · nlinarith
  obtain ⟨h1, h2⟩ := (key j le_rfl)
  have hGj := hG j
  have hT : 0 ≤ ∑ i ∈ Finset.range (j + 1), G i := Finset.sum_nonneg fun i _ => hG i
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + K)
  have h4 := mul_nonneg hK hGj
  nlinarith

end Bookkeeping

section Iteration

private theorem osc_le_of_recursion {θ R : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R))) {ε : ℕ → ℝ}
    {A : ℝ} (j : ℕ)
    (hrec : ∀ i < j, flat u (θ ^ (i + 1) * R) ≤ 1 / 2 * flat u (θ ^ i * R) + ε i * A) :
    osc u (θ ^ j * R) ≤
      2 * (1 + Real.sqrt ((1 / θ) ^ d) * (1 / θ)) * osc u R +
        2 * (1 + Real.sqrt ((1 / θ) ^ d) * (1 / θ)) * A * ∑ i ∈ Finset.range j, ε i := by
  set K : ℝ := Real.sqrt ((1 / θ) ^ d) * (1 / θ) with hK
  have hK0 : 0 ≤ K := by positivity
  have htpos : ∀ i : ℕ, 0 < θ ^ i * R := fun i => by positivity
  have htle : ∀ i : ℕ, θ ^ i * R ≤ R := fun i =>
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1)
  refine le_of_forall_pos_le_add fun e he => ?_
  set c : ℝ := 2 * (1 + K) with hc
  have hc0 : 0 < c := by positivity
  set η : ℝ := e / (c * (j + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hex : ∀ i : ℕ, ∃ qc : Vec d × ℝ, (i = 0 → qc = (0, ⨍ y in ball (0 : Vec d) R, u y)) ∧
      (i ≠ 0 → dev u (θ ^ i * R) qc ≤ flat u (θ ^ i * R) + η) := by
    intro i
    by_cases hi : i = 0
    · exact ⟨(0, ⨍ y in ball (0 : Vec d) R, u y), fun _ => rfl, fun h => absurd hi h⟩
    · obtain ⟨qc, hqc⟩ := exists_dev_le_flat_add (htpos i) u hη0
      exact ⟨qc, fun h => absurd h hi, fun _ => hqc⟩
  choose p hp0 hpi using hex
  have hp00 : p 0 = (0, ⨍ y in ball (0 : Vec d) R, u y) := hp0 0 rfl
  have hmem : ∀ i : ℕ, MemLp u 2 (volume.restrict (ball (0 : Vec d) (θ ^ i * R))) := fun i =>
    memLp_ball_mono (htle i) hu
  have hG0 : dev u (θ ^ 0 * R) (p 0) = osc u R := by
    rw [hp00, pow_zero, one_mul, dev_zero_mean]
  have hmain := seq_bound (G := fun i => dev u (θ ^ i * R) (p i))
    (N := fun i => slopeNorm (p i).1) (D := fun i => osc u (θ ^ i * R))
    (e := fun i => ε i * A + η) (K := K) j hK0 (fun i => dev_nonneg_aux (htpos i) u (p i))
    (fun i hi => by
      have h1 := hpi (i + 1) (Nat.succ_ne_zero i)
      have h2 := hrec i hi
      have h3 := flat_le_dev (htpos i) u (p i)
      show dev u (θ ^ (i + 1) * R) (p (i + 1)) ≤ dev u (θ ^ i * R) (p i) / 2 + (ε i * A + η)
      linarith)
    (fun i hi => by
      have h := slopeNorm_le_add hθ hθ1 (htpos i) (hmem i) (p i) (p (i + 1))
      have e1 : θ * (θ ^ i * R) = θ ^ (i + 1) * R := by ring
      rw [e1] at h
      show slopeNorm (p (i + 1)).1 ≤ slopeNorm (p i).1 + dev u (θ ^ (i + 1) * R) (p (i + 1)) +
        K * dev u (θ ^ i * R) (p i)
      linarith)
    (by
      show slopeNorm (p 0).1 = 0
      rw [hp00]
      exact slopeNorm_zero)
    (osc_le_dev_add (htpos j) (hmem j) (p j))
  simp only [hG0] at hmain
  have hsum : ∑ i ∈ Finset.range j, (ε i * A + η) =
      A * ∑ i ∈ Finset.range j, ε i + j * η := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum] at hmain
  have hcη : c * (j + 1) * η = e := by
    rw [hη]
    field_simp
  have hcη' : 0 ≤ c * η := by positivity
  have : (1 + K) * (2 * osc u R + 2 * (A * ∑ i ∈ Finset.range j, ε i + j * η)) =
      c * osc u R + c * A * ∑ i ∈ Finset.range j, ε i + c * (j * η) := by
    rw [hc]
    ring
  rw [this] at hmain
  nlinarith

end Iteration

/-- **Downward iteration of the oscillation** (proof of Theorem 11.13): for `θ ∈ (0, 1/4]` there
are `c₁, c₂` depending only on `d` and `θ` such that, if for every `j < J` an oscillation at most
`B` on `B_{θ^j R}` gives the improvement of the affine flatness from `B_{θ^j R}` to `B_{θ^{j+1} R}`
by `½` up to `ε_j A`, and `c₁ osc(R) + c₂ A Σ ε_j ≤ B`, then `osc(θ^j R) ≤ c₁ osc(R) + c₂ A Σ ε_j`
for every `j ≤ J`. -/
theorem exists_oscillation_le_of_flatness_improvement (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (R : ℝ), 0 < R → ∀ (u : Vec d → ℝ),
      MemLp u 2 (volume.restrict (ball 0 R)) → ∀ (J : ℕ) (ε : ℕ → ℝ) (A B E : ℝ),
      (∀ j, 0 ≤ ε j) → 0 ≤ A → ∑ j ∈ Finset.range J, ε j ≤ E →
      (∀ j < J, 1 / (θ ^ j * R) * scalarRms volume (ball (0 : Vec d) (θ ^ j * R))
          (fun x => u x - ⨍ y in ball (0 : Vec d) (θ ^ j * R), u y) ≤ B →
        1 / (θ ^ (j + 1) * R) * ⨅ qc : Vec d × ℝ, scalarRms volume
            (ball (0 : Vec d) (θ ^ (j + 1) * R)) (fun x => u x - (dot qc.1 x + qc.2)) ≤
          1 / 2 * (1 / (θ ^ j * R) * ⨅ qc : Vec d × ℝ, scalarRms volume
            (ball (0 : Vec d) (θ ^ j * R)) (fun x => u x - (dot qc.1 x + qc.2))) + ε j * A) →
      c₁ * (1 / R * scalarRms volume (ball (0 : Vec d) R)
          (fun x => u x - ⨍ y in ball (0 : Vec d) R, u y)) + c₂ * A * E ≤ B →
      ∀ j ≤ J, 1 / (θ ^ j * R) * scalarRms volume (ball (0 : Vec d) (θ ^ j * R))
          (fun x => u x - ⨍ y in ball (0 : Vec d) (θ ^ j * R), u y) ≤
        c₁ * (1 / R * scalarRms volume (ball (0 : Vec d) R)
          (fun x => u x - ⨍ y in ball (0 : Vec d) R, u y)) + c₂ * A * E := by
  have _ := hd
  have hθ1 : θ ≤ 1 := by linarith
  set K : ℝ := Real.sqrt ((1 / θ) ^ d) * (1 / θ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * (1 + K), 2 * (1 + K), by positivity, by positivity, ?_⟩
  intro R hR u hu J ε A B E hε hA hE hstep hB j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjJ
    have hrec : ∀ i < j, flat u (θ ^ (i + 1) * R) ≤ 1 / 2 * flat u (θ ^ i * R) + ε i * A :=
      fun i hi => hstep i (by omega) ((ih i hi (by omega)).trans hB)
    have h := osc_le_of_recursion hθ hθ1 hR hu j hrec
    unfold osc at h
    have hsum : ∑ i ∈ Finset.range j, ε i ≤ E :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjJ) fun i _ _ => hε i).trans hE
    have hc : 0 ≤ 2 * (1 + K) * A := by positivity
    have := mul_le_mul_of_nonneg_left hsum hc
    exact h.trans (by linarith)

end QSH
