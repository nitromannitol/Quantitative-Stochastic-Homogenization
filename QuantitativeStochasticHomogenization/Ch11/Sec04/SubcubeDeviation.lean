import QuantitativeStochasticHomogenization.Ch11.Sec03.Theorem114
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation

/-!
# Deviation of `μ` on the subcubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11, (11.71).

Theorem 11.4 bounds, for the origin cube `□ₙ`,
`sup_{p ∈ B_M} |μ(□ₙ, p) - L̄(p)| + sup_{q ∈ B_M} |μ*(□ₙ, q) - L̄*(q)|`
by `C 3^{-nα(d-s)} (K+M)² + O₁(C (K+M)² 3^{-ns})`. The sum is at least the first supremum, so
the first supremum satisfies the same bound. By stationarity of the law the same bound holds on
every subcube `z + □ₙ ⊆ □_{n+r}`: the supremum on `z + □ₙ` is the supremum on `□ₙ` of the
translated Lagrangian, and the translation preserves the law. This is (11.71) on every subcube.
Averaging over the `3^{rd}` subcubes, the sum of `N = 3^{rd}` terms `O₁(θ)` is `O₁(Nθ)` (the
triangle inequality of Lemma A.4), and dividing by `N` gives `O₁(θ)` again.

The supremum is also bounded deterministically by a multiple of `(K+M)²`, and is nonnegative.

* `exists_osBound_iSup_abs_mu_partitionCube_sub`: (11.71) on every subcube `z + □ₙ`.
* `exists_osBound_avg_iSup_abs_mu_partitionCube_sub`: (11.71) for the average over the subcubes.
* `exists_iSup_abs_mu_partitionCube_sub_le`: the deterministic bound `0 ≤ X ≤ C' (K+M)²`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma osBound_of_nonpos_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {θ : ℝ} (hf : Measurable f) (h : ∀ ω, f ω ≤ 0)
    (hθ : 0 < θ) : OsBound P f 1 θ := by
  refine ⟨hf, one_pos, hθ, ?_⟩
  have : ∀ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (f ω) 0) ^ (1 : ℝ))) = 1 := fun ω => by
    simp [max_eq_right (h ω)]
  simp only [this, lintegral_const, one_mul, measure_univ]
  norm_num

private lemma le_integral_of_forall_le_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, c ≤ f ω) :
    c ≤ ∫ ω, f ω ∂P := by
  have := integral_mono (integrable_const c) hf h
  simpa using this

private lemma integral_le_of_forall_le_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, f ω ≤ c) :
    ∫ ω, f ω ∂P ≤ c := by
  have := integral_mono hf (integrable_const c) h
  simpa using this

private lemma euclideanSq_eq_sq_sub (x : Vec d) : euclideanSq x = euclideanNorm x ^ 2 := by
  rw [euclideanNorm, Real.sq_sqrt]
  exact show 0 ≤ ∑ i, x i * x i from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma euclideanNorm_zero_sub : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma euclideanNorm_nonneg_sub (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma abs_abs_sub_abs_le_sub (a b c e : ℝ) :
    abs (|a - b| - |c - e|) ≤ |a - c| + |b - e| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have : a - b - (c - e) = (a - c) - (b - e) := by ring
  rw [this]
  exact abs_sub _ _

/-- Bounds `-K²/2 ≤ L̄(p) ≤ (Λ/2)|p|² + K|p|`. -/
private lemma effLagrangian_bounds_sub [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    -(K ^ 2) / 2 ≤ effLagrangian P p ∧
      effLagrangian P p ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have := hP.1
  have hUb := isBounded_triadicCube (d := d) 0
  have hU0 := volume_triadicCube_ne_zero d 0
  constructor
  · refine ge_of_tendsto (tendsto_integral_mu_effLagrangian hP p)
      (Filter.Eventually.of_forall fun n => le_integral_of_forall_le_sub
        (integrable_mu_triadicCube hP n p) fun L => ?_)
    exact L.neg_sq_div_two_le_mu (isBounded_triadicCube (d := d) n).measure_lt_top.ne p
  · obtain ⟨_, _, _, _, _, h⟩ := exists_integral_mu_muStar_sub_effLagrangian_le (d := d) Λ
    have h1 := (h K hK P hP p 0).1.1
    have h2 : ∫ L, L.mu (triadicCube d 0) p ∂P ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p :=
      integral_le_of_forall_le_sub (integrable_mu_triadicCube hP 0 p) fun L =>
        L.mu_le_growth hUb hU0 p
    linarith

/-- The pointwise bound `|μ(□ₙ, p) - L̄(p)| ≤ (Λ + 1) (K + |p|)²`. -/
private lemma abs_mu_sub_effLagrangian_le_sub [NeZero d] {Λ K : ℝ}
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (n : ℕ)
    (L : Lagrangian d Λ K) (p : Vec d) :
    |L.mu (triadicCube d n) p - effLagrangian P p| ≤ (Λ + 1) * (K + euclideanNorm p) ^ 2 := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have h1 := L.neg_sq_div_two_le_mu (isBounded_triadicCube (d := d) n).measure_lt_top.ne p
  have h2 := L.mu_le_growth (isBounded_triadicCube (d := d) n)
    (volume_triadicCube_ne_zero d n) p
  obtain ⟨h3, h4⟩ := effLagrangian_bounds_sub hK hP p
  rw [euclideanSq_eq_sq_sub] at h2 h4
  have hr := euclideanNorm_nonneg_sub p
  have hKp : 0 ≤ K * euclideanNorm p := by positivity
  have hΛr : 0 ≤ Λ * euclideanNorm p ^ 2 := by positivity
  have hΛK : 0 ≤ Λ * K ^ 2 := by positivity
  have hΛKr : 0 ≤ Λ * (K * euclideanNorm p) := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg K, sq_nonneg (euclideanNorm p)]

/-- The Lipschitz estimate for the deviation of `μ` in the slope. -/
private lemma abs_abs_mu_sub_le_sub [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (L : Lagrangian d Λ K) (k : ℕ)
    (p p' : Vec d) :
    abs (|L.mu (triadicCube d k) p' - effLagrangian P p'| -
        |L.mu (triadicCube d k) p - effLagrangian P p|) ≤
      (4 * Λ ^ 2 + 2 * |Λ| + 4) * (K + euclideanNorm p + euclideanNorm p') *
        euclideanNorm (p' - p) := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have hΛa : |Λ| = Λ := abs_of_pos (by linarith)
  have hSN : 0 ≤ (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
    have h1 := euclideanNorm_nonneg_sub p
    have h2 := euclideanNorm_nonneg_sub p'
    exact mul_nonneg (by linarith) (euclideanNorm_nonneg_sub _)
  have hc : 2 * Λ + 3 + 2 * Λ ^ 2 ≤ 4 * Λ ^ 2 + 2 * |Λ| + 4 := by
    rw [hΛa]; nlinarith [sq_nonneg Λ]
  calc _ ≤ |L.mu (triadicCube d k) p' - L.mu (triadicCube d k) p| +
        |effLagrangian P p' - effLagrangian P p| := abs_abs_sub_abs_le_sub _ _ _ _
    _ ≤ (2 * Λ + 3) * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) +
        2 * Λ ^ 2 * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) :=
      add_le_add (L.abs_mu_sub_mu_le (by linarith) (isBounded_triadicCube k)
        (volume_triadicCube_ne_zero d k) p p') (abs_effLagrangian_sub_le hK hP p p')
    _ = (2 * Λ + 3 + 2 * Λ ^ 2) *
        ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) := by ring
    _ ≤ (4 * Λ ^ 2 + 2 * |Λ| + 4) *
        ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) :=
      mul_le_mul_of_nonneg_right hc hSN
    _ = _ := by ring

/-- The supremum over `B_M` of a field that is Lipschitz in `p` and bounded above on
`B_{M + √d}` is measurable. -/
private lemma measurable_iSup_originBall_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Vec d → Ω → ℝ} {K M a c₁ : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hc₁ : 0 ≤ c₁) (hmeas : ∀ p, Measurable (X p))
    (hlip : ∀ ω p p', |X p' ω - X p ω| ≤
      c₁ * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p))
    (hbd : ∀ ω p, euclideanNorm p ≤ M + Real.sqrt d → X p ω ≤ a) :
    Measurable fun ω => ⨆ p : originBall d M, X p ω := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hcov := osBound_iSup_originBall_sub_of_lipschitz (P := P) (d := d) (X := X) (M := M)
    (A := a) (θ := 1) (Lip := c₁ * (2 * ((1 + Real.sqrt d) * (K + M)))) (ℓ := 1)
    (by linarith) one_pos (by positivity) hmeas ?_ ?_
  · have := hcov.1.add_const (a + c₁ * (2 * ((1 + Real.sqrt d) * (K + M))) * Real.sqrt d * 1)
    convert this using 1
    funext ω
    ring
  · have key : ∀ p : Vec d, euclideanNorm p ≤ M + Real.sqrt d * 1 →
        K + euclideanNorm p ≤ (1 + Real.sqrt d) * (K + M) := by
      intro p hp
      have h1 : Real.sqrt d * 1 ≤ Real.sqrt d * (K + M) :=
        mul_le_mul_of_nonneg_left (by linarith) hs
      have e : (1 + Real.sqrt d) * (K + M) = K + M + Real.sqrt d * (K + M) := by ring
      linarith
    intro ω p p' hp hp'
    refine (hlip ω p p').trans (mul_le_mul_of_nonneg_right ?_ (euclideanNorm_nonneg_sub _))
    refine mul_le_mul_of_nonneg_left ?_ hc₁
    linarith [key p hp, key p' hp']
  · intro p hp
    rw [mul_one] at hp
    exact osBound_of_nonpos_sub ((hmeas p).sub_const _) (fun ω => sub_nonpos.2 (hbd ω p hp))
      one_pos

/-- The supremum over `B_M` of `|μ(□ₙ, p) - L̄(p)|` is a measurable function of the
Lagrangian. -/
private lemma measurable_iSup_abs_mu_sub [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    Measurable fun L : Lagrangian d Λ K =>
      ⨆ p : originBall d M, |L.mu (triadicCube d n) p - effLagrangian P p| := by
  have := hP.1
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨L₀⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ := L₀.one_le_of_pos (Nat.pos_of_neZero d)
  have key : ∀ p : Vec d, euclideanNorm p ≤ M + Real.sqrt d →
      (K + euclideanNorm p) ^ 2 ≤ (1 + Real.sqrt d) ^ 2 * (K + M) ^ 2 := by
    intro p hp
    have h1 : Real.sqrt d ≤ Real.sqrt d * (K + M) :=
      le_mul_of_one_le_right hs (by linarith)
    have e : (1 + Real.sqrt d) * (K + M) = K + M + Real.sqrt d * (K + M) := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [euclideanNorm_nonneg_sub p]) (by linarith) 2
  have hmeas : ∀ p, Measurable (fun L : Lagrangian d Λ K =>
      |L.mu (triadicCube d n) p - effLagrangian P p|) := fun p =>
    (((measurable_mu (isOpen_triadicCube n) (isBounded_triadicCube n) p).mono
      (lagrangianLocalSigma_le _) le_rfl).sub_const _).abs
  have hc₁ : 0 ≤ 4 * Λ ^ 2 + 2 * |Λ| + 4 := by positivity
  exact measurable_iSup_originBall_sub (P := P) (K := K) (M := M)
    (X := fun (p : Vec d) (L : Lagrangian d Λ K) =>
      |L.mu (triadicCube d n) p - effLagrangian P p|)
    (a := (Λ + 1) * ((1 + Real.sqrt d) ^ 2 * (K + M) ^ 2)) hK hM hc₁ hmeas
    (fun L p p' => abs_abs_mu_sub_le_sub hK hP L n p p')
    (fun L p hp => (abs_mu_sub_effLagrangian_le_sub hK hP n L p).trans
      (mul_le_mul_of_nonneg_left (key p hp) (by linarith)))

/-- The translate identity: the subcube average is the unit-cube one at a translated
Lagrangian. -/
private theorem mu_partitionCube_eq_sub {Λ K : ℝ} (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r))
    (p : Vec d) (L : Lagrangian d Λ K) :
    L.mu (partitionCube n r k) p =
      (L.translate (latticeShift (partitionCenter n r k))).mu (triadicCube d n) p :=
  (L.mu_translate _ _ p).symm

/-- The deterministic bound for the supremum of the deviation of `μ` over `B_M` on the
subcube `z + □ₙ`: it is nonnegative and at most `(|Λ| + 1) (K + M)²`. -/
theorem exists_iSup_abs_mu_partitionCube_sub_le [NeZero d] {Λ : ℝ} :
    ∃ C' : ℝ, 0 < C' ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ M : ℝ, 1 ≤ M → ∀ (n r : ℕ) (z : Fin d → Fin (3 ^ r))
      (L : Lagrangian d Λ K),
      0 ≤ (⨆ p : originBall d M, |L.mu (partitionCube n r z) p - effLagrangian P p|) ∧
        (⨆ p : originBall d M, |L.mu (partitionCube n r z) p - effLagrangian P p|) ≤
          C' * (K + M) ^ 2 := by
  refine ⟨|Λ| + 1, by positivity, fun K hK P hP M hM n r z L => ?_⟩
  have := hP.1
  have hT2 : 0 ≤ (K + M) ^ 2 := sq_nonneg _
  have hne : Nonempty (originBall d M) :=
    ⟨⟨0, by show euclideanNorm (0 : Vec d) < M; rw [euclideanNorm_zero_sub]; linarith⟩⟩
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  simp_rw [mu_partitionCube_eq_sub]
  set L' := L.translate (latticeShift (partitionCenter n r z)) with hL'
  refine ⟨Real.iSup_nonneg fun p => abs_nonneg _, ciSup_le fun p => ?_⟩
  have hp : K + euclideanNorm p.1 ≤ K + M := by linarith [show euclideanNorm p.1 < M from p.2]
  have h0 : 0 ≤ K + euclideanNorm p.1 := by linarith [euclideanNorm_nonneg_sub p.1]
  have hΛ' : Λ + 1 ≤ |Λ| + 1 := by linarith [le_abs_self Λ]
  calc _ ≤ (Λ + 1) * (K + euclideanNorm p.1) ^ 2 :=
        abs_mu_sub_effLagrangian_le_sub hK hP n L' p.1
    _ ≤ (Λ + 1) * (K + M) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hp 2) (by linarith)
    _ ≤ (|Λ| + 1) * (K + M) ^ 2 := mul_le_mul_of_nonneg_right hΛ' hT2

/-- **(11.71) on every subcube.** There is `α ∈ (0, ½]` and, for each `s ∈ (0, d)`, a constant
`C` such that, for every `K ≥ 1`, every law `P` satisfying the standing assumptions, every
`M ≥ 1`, all `n, r` and every subcube `z + □ₙ ⊆ □_{n+r}`,
`sup_{p ∈ B_M} |μ(z + □ₙ, p) - L̄(p)| ≤ C 3^{-nα(d-s)} (K+M)² + O₁(C (K+M)² 3^{-ns})`.
The proof is Theorem 11.4 for `□ₙ`, with the dual supremum dropped, and stationarity. -/
theorem exists_osBound_iSup_abs_mu_partitionCube_sub [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ (n r : ℕ) (z : Fin d → Fin (3 ^ r)),
        OsBound P (fun L =>
          (⨆ p : originBall d M, |L.mu (partitionCube n r z) p - effLagrangian P p|) -
            C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s))) := by
  obtain ⟨α, hα, hα2, h⟩ := theorem_11_4 (Λ := Λ) (d := d)
  refine ⟨α, hα, hα2, fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, h2⟩ := h s hs0 hsd
  refine ⟨C, hC, fun K hK P hP M hM n r z => ?_⟩
  have := hP.1
  have h3 := h2 K hK P hP M hM n
  have hY : Measurable fun L : Lagrangian d Λ K =>
      (⨆ p : originBall d M, |L.mu (triadicCube d n) p - effLagrangian P p|) -
        C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) :=
    (measurable_iSup_abs_mu_sub hK hP hM n).sub_const _
  have h4 := h3.of_le hY fun L => by
    have : 0 ≤ ⨆ q : originBall d M, |L.muStar (triadicCube d n) q - effLagrangianDual P q| :=
      Real.iSup_nonneg fun q => abs_nonneg _
    have e : C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) * (K + M) ^ 2 =
        C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) := by ring
    rw [e]
    linarith
  have h5 := h4.comp_measurePreserving (T := (Lagrangian.translate
    (latticeShift (partitionCenter n r z)) : Lagrangian d Λ K → Lagrangian d Λ K))
    ⟨Lagrangian.measurable_translate _, hP.2.1 _⟩
  convert h5 using 3
  simp_rw [mu_partitionCube_eq_sub]

/-- **(11.71) for the average over the subcubes.** With `α`, `C` as in
`exists_osBound_iSup_abs_mu_partitionCube_sub`, the average over `z` of the suprema over `B_M`
of `|μ(z + □ₙ, p) - L̄(p)|` is at most
`C 3^{-nα(d-s)} (K+M)² + O₁(C (K+M)² 3^{-ns})`: the sum of `3^{rd}` terms `O₁(θ)` is
`O₁(3^{rd} θ)`. -/
theorem exists_osBound_avg_iSup_abs_mu_partitionCube_sub [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ n r : ℕ,
        OsBound P (fun L =>
          (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
            (⨆ p : originBall d M, |L.mu (partitionCube n r z) p - effLagrangian P p|) -
            C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s))) := by
  obtain ⟨α, hα, hα2, h⟩ := exists_osBound_iSup_abs_mu_partitionCube_sub (Λ := Λ) (d := d)
  refine ⟨α, hα, hα2, fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, h2⟩ := h s hs0 hsd
  refine ⟨C, hC, fun K hK P hP M hM n r => ?_⟩
  set c : ℝ := C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) with hc
  set θ : ℝ := C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s)) with hθ
  have hN : (0 : ℝ) < ((3 : ℝ) ^ r) ^ d := by positivity
  have hsum := osBound_finset_sum (P := P) (Finset.univ : Finset (Fin d → Fin (3 ^ r)))
    Finset.univ_nonempty (s := 1) (θ := fun _ => θ) le_rfl
    (X := fun z L => (⨆ p : originBall d M, |L.mu (partitionCube n r z) p - effLagrangian P p|)
      - c) fun z _ => h2 K hK P hP M hM n r z
  have h6 := hsum.const_mul (inv_pos.2 hN)
  have hcard : (Finset.univ : Finset (Fin d → Fin (3 ^ r))).card = ((3 : ℕ) ^ r) ^ d := by
    simp
  have hscale : (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ _z : Fin d → Fin (3 ^ r), θ = θ := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hscale] at h6
  convert h6 using 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  field_simp

end QSH
