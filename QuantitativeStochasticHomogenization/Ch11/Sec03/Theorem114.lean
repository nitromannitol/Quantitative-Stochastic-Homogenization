import QuantitativeStochasticHomogenization.Ch11.Sec03.SupDeviation

/-!
# Theorem 11.4

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Theorem 11.4, (11.41).

The proof follows the book. Step 1 is (11.62)–(11.63)
(`exists_integral_mu_muStar_sub_effLagrangian_le`). Steps 2–3 are
`exists_osBound_iSup_abs_mu_muStar_sub`, with one change in Step 2: Lemma A.7 is used in its
`(1 + δ)` form (`osBound_triadicCube_sub_one_add_mul_integral`), because the factor 2 of (A.9)
applied to `E μ(□ₘ, p)` would leave the additive term `L̄(p)` in (11.66). The parameters are
chosen at the end as `δ = ℓ = 3^{-γn}` with `γ = (d - s) / (4 (d + 1))`, and the inner scale
`⌊(d - s) n / (2 d)⌋`. The case `n = 0` is deterministic: all the quantities are bounded by
a multiple of `(K + M)²`, and the supremum is measurable by the covering lemma.

* `theorem_11_4`: Theorem 11.4.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma osBound_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {θ : ℝ} (hf : Measurable f) (h : ∀ ω, f ω ≤ 0)
    (hθ : 0 < θ) : OsBound P f 1 θ := by
  refine ⟨hf, one_pos, hθ, ?_⟩
  have : ∀ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (f ω) 0) ^ (1 : ℝ))) = 1 := fun ω => by
    simp [max_eq_right (h ω)]
  simp only [this, lintegral_const, one_mul, measure_univ]
  norm_num

private lemma le_integral_of_forall_le_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, c ≤ f ω) :
    c ≤ ∫ ω, f ω ∂P := by
  have := integral_mono (integrable_const c) hf h
  simpa using this

private lemma integral_le_of_forall_le_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, f ω ≤ c) :
    ∫ ω, f ω ∂P ≤ c := by
  have := integral_mono hf (integrable_const c) h
  simpa using this

private lemma euclideanSq_eq_sq_aux (x : Vec d) : euclideanSq x = euclideanNorm x ^ 2 := by
  rw [euclideanNorm, Real.sq_sqrt]
  exact show 0 ≤ ∑ i, x i * x i from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma euclideanNorm_zero_aux : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma euclideanNorm_nonneg_aux (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma abs_abs_sub_abs_le_aux' (a b c e : ℝ) :
    abs (|a - b| - |c - e|) ≤ |a - c| + |b - e| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have : a - b - (c - e) = (a - c) - (b - e) := by ring
  rw [this]
  exact abs_sub _ _

/-- Bounds `-K²/2 ≤ L̄(p) ≤ (Λ/2)|p|² + K|p|`. -/
private lemma effLagrangian_bounds [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    -(K ^ 2) / 2 ≤ effLagrangian P p ∧
      effLagrangian P p ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have := hP.1
  have hUb := isBounded_triadicCube (d := d) 0
  have hU0 := volume_triadicCube_ne_zero d 0
  constructor
  · refine ge_of_tendsto (tendsto_integral_mu_effLagrangian hP p)
      (Filter.Eventually.of_forall fun n => le_integral_of_forall_le_aux
        (integrable_mu_triadicCube hP n p) fun L => ?_)
    exact L.neg_sq_div_two_le_mu (isBounded_triadicCube (d := d) n).measure_lt_top.ne p
  · obtain ⟨_, _, _, _, _, h⟩ := exists_integral_mu_muStar_sub_effLagrangian_le (d := d) Λ
    have h1 := (h K hK P hP p 0).1.1
    have h2 : ∫ L, L.mu (triadicCube d 0) p ∂P ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p :=
      integral_le_of_forall_le_aux (integrable_mu_triadicCube hP 0 p) fun L =>
        L.mu_le_growth hUb hU0 p
    linarith

/-- Bounds `0 ≤ L̄*(q) ≤ (K + |q|)² / 2`. -/
private lemma effLagrangianDual_bounds [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) :
    0 ≤ effLagrangianDual P q ∧ effLagrangianDual P q ≤ (K + euclideanNorm q) ^ 2 / 2 := by
  have := hP.1
  constructor
  · have h1 := dot_sub_effLagrangian_le_effLagrangianDual hK hP 0 q
    have h2 := (effLagrangian_bounds hK hP (0 : Vec d)).2
    have hs : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    have hd : dot (0 : Vec d) q = 0 := by simp [dot]
    rw [hs, euclideanNorm_zero_aux] at h2
    rw [hd] at h1
    linarith
  · refine (effLagrangianDual_le_integral_muStar hK hP 0 q).trans
      (integral_le_of_forall_le_aux (integrable_muStar_triadicCube hP 0 q) fun L => ?_)
    have := L.muStar_le_sq_div_two (isBounded_triadicCube (d := d) 0).measure_lt_top.ne q
    rwa [abs_of_nonneg (by linarith)] at this

/-- The pointwise bound for `n = 0`. -/
private lemma abs_mu_sub_effLagrangian_le [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (L : Lagrangian d Λ K) (p : Vec d) :
    |L.mu (triadicCube d 0) p - effLagrangian P p| ≤ (Λ + 1) * (K + euclideanNorm p) ^ 2 := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have h1 := L.neg_sq_div_two_le_mu (isBounded_triadicCube (d := d) 0).measure_lt_top.ne p
  have h2 := L.mu_le_growth (isBounded_triadicCube (d := d) 0)
    (volume_triadicCube_ne_zero d 0) p
  obtain ⟨h3, h4⟩ := effLagrangian_bounds hK hP p
  rw [euclideanSq_eq_sq_aux] at h2 h4
  have hr := euclideanNorm_nonneg_aux p
  have hKp : 0 ≤ K * euclideanNorm p := by positivity
  have hΛr : 0 ≤ Λ * euclideanNorm p ^ 2 := by positivity
  have hΛK : 0 ≤ Λ * K ^ 2 := by positivity
  have hΛKr : 0 ≤ Λ * (K * euclideanNorm p) := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg K, sq_nonneg (euclideanNorm p)]

/-- The pointwise bound for `n = 0`, dual. -/
private lemma abs_muStar_sub_effLagrangianDual_le [NeZero d] {Λ K : ℝ}
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (L : Lagrangian d Λ K) (q : Vec d) :
    |L.muStar (triadicCube d 0) q - effLagrangianDual P q| ≤ (K + euclideanNorm q) ^ 2 := by
  have h1 := L.muStar_nonneg (isBounded_triadicCube (d := d) 0) q
  have h2 := L.muStar_le_sq_div_two (isBounded_triadicCube (d := d) 0).measure_lt_top.ne q
  obtain ⟨h3, h4⟩ := effLagrangianDual_bounds hK hP q
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)] at h2
  have := sq_nonneg (K + euclideanNorm q)
  rw [abs_le]
  constructor <;> linarith

/-- The Lipschitz constant of the deviation of `μ`. -/
private lemma abs_abs_mu_sub_le [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (L : Lagrangian d Λ K) (k : ℕ)
    (p p' : Vec d) :
    abs (|L.mu (triadicCube d k) p' - effLagrangian P p'| -
        |L.mu (triadicCube d k) p - effLagrangian P p|) ≤
      (4 * Λ ^ 2 + 2 * |Λ| + 4) * (K + euclideanNorm p + euclideanNorm p') *
        euclideanNorm (p' - p) := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have hΛa : |Λ| = Λ := abs_of_pos (by linarith)
  have hSN : 0 ≤ (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
    have h1 := euclideanNorm_nonneg_aux p
    have h2 := euclideanNorm_nonneg_aux p'
    exact mul_nonneg (by linarith) (euclideanNorm_nonneg_aux _)
  have hc : 2 * Λ + 3 + 2 * Λ ^ 2 ≤ 4 * Λ ^ 2 + 2 * |Λ| + 4 := by
    rw [hΛa]; nlinarith [sq_nonneg Λ]
  calc _ ≤ |L.mu (triadicCube d k) p' - L.mu (triadicCube d k) p| +
        |effLagrangian P p' - effLagrangian P p| := abs_abs_sub_abs_le_aux' _ _ _ _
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

/-- The Lipschitz constant of the deviation of `μ*`. -/
private lemma abs_abs_muStar_sub_le [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (L : Lagrangian d Λ K) (k : ℕ)
    (p p' : Vec d) :
    abs (|L.muStar (triadicCube d k) p' - effLagrangianDual P p'| -
        |L.muStar (triadicCube d k) p - effLagrangianDual P p|) ≤
      (4 * Λ ^ 2 + 2 * |Λ| + 4) * (K + euclideanNorm p + euclideanNorm p') *
        euclideanNorm (p' - p) := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have hΛa : |Λ| = Λ := abs_of_pos (by linarith)
  have hSN : 0 ≤ (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
    have h1 := euclideanNorm_nonneg_aux p
    have h2 := euclideanNorm_nonneg_aux p'
    exact mul_nonneg (by linarith) (euclideanNorm_nonneg_aux _)
  have hc : 4 + 4 * Λ ^ 2 ≤ 4 * Λ ^ 2 + 2 * |Λ| + 4 := by
    rw [hΛa]; nlinarith
  calc _ ≤ |L.muStar (triadicCube d k) p' - L.muStar (triadicCube d k) p| +
        |effLagrangianDual P p' - effLagrangianDual P p| := abs_abs_sub_abs_le_aux' _ _ _ _
    _ ≤ 2 * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) +
        (2 + 4 * Λ ^ 2) * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) :=
      add_le_add (L.abs_muStar_sub_muStar_le (by linarith) (isOpen_triadicCube k)
        (isBounded_triadicCube k) (convex_triadicCube k) (triadicCube_nonempty k) p p')
        (abs_effLagrangianDual_sub_le hK hP p p')
    _ = (4 + 4 * Λ ^ 2) *
        ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) := by ring
    _ ≤ (4 * Λ ^ 2 + 2 * |Λ| + 4) *
        ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) :=
      mul_le_mul_of_nonneg_right hc hSN
    _ = _ := by ring

/-- The supremum over `B_M` of a field that is Lipschitz in `p` and bounded above on
`B_{M + √d}` is measurable. -/
private lemma measurable_iSup_originBall_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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
    refine (hlip ω p p').trans (mul_le_mul_of_nonneg_right ?_ (euclideanNorm_nonneg_aux _))
    refine mul_le_mul_of_nonneg_left ?_ hc₁
    linarith [key p hp, key p' hp']
  · intro p hp
    rw [mul_one] at hp
    exact osBound_of_nonpos ((hmeas p).sub_const _) (fun ω => sub_nonpos.2 (hbd ω p hp))
      one_pos

/-- The case `n = 0` of Theorem 11.4: the sum of the suprema is a bounded random variable. -/
private theorem exists_iSup_zero_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ M : ℝ, 1 ≤ M →
      Measurable (fun L : Lagrangian d Λ K =>
        (⨆ p : originBall d M, |L.mu (triadicCube d 0) p - effLagrangian P p|) +
          (⨆ q : originBall d M,
            |L.muStar (triadicCube d 0) q - effLagrangianDual P q|)) ∧
      ∀ L : Lagrangian d Λ K,
        (⨆ p : originBall d M, |L.mu (triadicCube d 0) p - effLagrangian P p|) +
          (⨆ q : originBall d M,
            |L.muStar (triadicCube d 0) q - effLagrangianDual P q|) ≤ C * (K + M) ^ 2 := by
  refine ⟨(|Λ| + 2) * (1 + Real.sqrt d) ^ 2, by positivity, ?_⟩
  intro K hK P hP M hM
  have := hP.1
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨L₀⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ := L₀.one_le_of_pos (Nat.pos_of_neZero d)
  have hΛa : |Λ| = Λ := abs_of_pos (by linarith)
  have hUo := isOpen_triadicCube (d := d) 0
  have hUb := isBounded_triadicCube (d := d) 0
  have hUc := convex_triadicCube (d := d) 0
  have hT : 0 < K + M := by linarith
  have key : ∀ p : Vec d, euclideanNorm p ≤ M + Real.sqrt d →
      (K + euclideanNorm p) ^ 2 ≤ (1 + Real.sqrt d) ^ 2 * (K + M) ^ 2 := by
    intro p hp
    have h1 : Real.sqrt d ≤ Real.sqrt d * (K + M) :=
      le_mul_of_one_le_right hs (by linarith)
    have e : (1 + Real.sqrt d) * (K + M) = K + M + Real.sqrt d * (K + M) := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [euclideanNorm_nonneg_aux p]) (by linarith) 2
  have hmeasμ : ∀ p, Measurable (fun L : Lagrangian d Λ K =>
      |L.mu (triadicCube d 0) p - effLagrangian P p|) := fun p =>
    (((measurable_mu hUo hUb p).mono (lagrangianLocalSigma_le _) le_rfl).sub_const _).abs
  have hmeasν : ∀ p, Measurable (fun L : Lagrangian d Λ K =>
      |L.muStar (triadicCube d 0) p - effLagrangianDual P p|) := fun p =>
    (((measurable_muStar hUo hUb hUc p).mono (lagrangianLocalSigma_le _) le_rfl).sub_const
      _).abs
  have hc₁ : 0 ≤ 4 * Λ ^ 2 + 2 * |Λ| + 4 := by positivity
  have hμ := measurable_iSup_originBall_aux (P := P) (K := K) (M := M)
    (X := fun (p : Vec d) (L : Lagrangian d Λ K) =>
      |L.mu (triadicCube d 0) p - effLagrangian P p|)
    (a := (Λ + 1) * ((1 + Real.sqrt d) ^ 2 * (K + M) ^ 2)) hK hM hc₁ hmeasμ
    (fun L p p' => abs_abs_mu_sub_le hK hP L 0 p p')
    (fun L p hp => (abs_mu_sub_effLagrangian_le hK hP L p).trans
      (mul_le_mul_of_nonneg_left (key p hp) (by linarith)))
  have hν := measurable_iSup_originBall_aux (P := P) (K := K) (M := M)
    (X := fun (p : Vec d) (L : Lagrangian d Λ K) =>
      |L.muStar (triadicCube d 0) p - effLagrangianDual P p|)
    (a := (1 + Real.sqrt d) ^ 2 * (K + M) ^ 2) hK hM hc₁ hmeasν
    (fun L p p' => abs_abs_muStar_sub_le hK hP L 0 p p')
    (fun L p hp => (abs_muStar_sub_effLagrangianDual_le hK hP L p).trans (key p hp))
  refine ⟨hμ.add hν, fun L => ?_⟩
  have hne : Nonempty (originBall d M) :=
    ⟨⟨0, by show euclideanNorm (0 : Vec d) < M; rw [euclideanNorm_zero_aux]; linarith⟩⟩
  have h1 : (⨆ p : originBall d M, |L.mu (triadicCube d 0) p - effLagrangian P p|) ≤
      (Λ + 1) * ((1 + Real.sqrt d) ^ 2 * (K + M) ^ 2) :=
    ciSup_le fun p => (abs_mu_sub_effLagrangian_le hK hP L p).trans
      (mul_le_mul_of_nonneg_left
        (key p.1 (by linarith [show euclideanNorm p.1 < M from p.2, hs])) (by linarith))
  have h2 : (⨆ q : originBall d M, |L.muStar (triadicCube d 0) q - effLagrangianDual P q|) ≤
      (1 + Real.sqrt d) ^ 2 * (K + M) ^ 2 :=
    ciSup_le fun q => (abs_muStar_sub_effLagrangianDual_le hK hP L q).trans
      (key q.1 (by linarith [show euclideanNorm q.1 < M from q.2, hs]))
  rw [hΛa]
  linarith

private lemma three_rpow_floor_le {α₀ α η ε N n₀ : ℝ} (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1)
    (hN : 0 ≤ N) (hαη : α * η ≤ ε * α₀) (hn : ε * N - 1 ≤ n₀) :
    (3 : ℝ) ^ (-(n₀ * α₀)) ≤ 3 * (3 : ℝ) ^ (-(N * α * η)) := by
  have h1 := mul_le_mul_of_nonneg_right hn hα₀.le
  have h2 := mul_le_mul_of_nonneg_left hαη hN
  have h3 : -(n₀ * α₀) ≤ 1 + -(N * α * η) := by nlinarith
  calc (3 : ℝ) ^ (-(n₀ * α₀)) ≤ (3 : ℝ) ^ (1 + -(N * α * η)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    _ = 3 * (3 : ℝ) ^ (-(N * α * η)) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]

private lemma one_div_le_three_pow_mul_rpow (g Ns : ℝ) (m : ℕ)
    (h : g * ((d : ℝ) + 1) - m * d ≤ d - Ns) :
    1 / (((3 : ℝ) ^ (-g)) ^ d * (3 : ℝ) ^ (-g) * 3 ^ (m * d)) ≤
      (3 : ℝ) ^ d * (3 : ℝ) ^ (-Ns) := by
  have hX : ((3 : ℝ) ^ (-g)) ^ d * (3 : ℝ) ^ (-g) * 3 ^ (m * d) =
      (3 : ℝ) ^ (-(g * ((d : ℝ) + 1) - m * d)) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (-g)) d, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (3 : ℝ) (m * d),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hY : (3 : ℝ) ^ d * (3 : ℝ) ^ (-Ns) = (3 : ℝ) ^ ((d : ℝ) - Ns) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
  rw [hX, hY, one_div, ← Real.rpow_neg (by norm_num), neg_neg]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- **Theorem 11.4**, (11.41): there is `α(d, Λ) ∈ (0, ½]` and, for each `s ∈ (0, d)`, a constant
`C(s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` on `Ω` satisfying the standing
assumptions, every `M ∈ [1, ∞)` and `n ∈ ℕ`,
`sup_{p ∈ B_M} |μ(□_n, p) - L̄(p)| + sup_{q ∈ B_M} |μ*(□_n, q) - L̄*(q)|
  ≤ C 3^{-nα(d-s)} (K+M)² + O₁(C (K+M)² 3^{-ns})`.
As in `theorem_2_4`, `X ≤ A + O₁(θ)` is `OsBound P (X - A) 1 θ` (so measurability of the random
supremum is part of the conclusion).  The suprema are real `⨆` over `B_M = originBall d M`; they
are finite (quadratic bounds), so there is no junk value.

Departures: `[NeZero d]` (the book's standing assumption is `d ≥ 2`; its proof here does not use
it, so the statement is given for every `d ≥ 1`); `1 ≤ K`
is (11.4); no hypothesis on `Λ` (for `Λ < 1` the set `Ω` is empty, so `LagrangianLawHypotheses`
fails and the statement holds trivially; the Chapter 2 analogue has `1 < Λ`). -/
theorem theorem_11_4 {Λ : ℝ} [NeZero d] :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ,
        OsBound P (fun L =>
          (⨆ p : originBall d M, |L.mu (triadicCube d n) p - effLagrangian P p|) +
            (⨆ q : originBall d M, |L.muStar (triadicCube d n) q - effLagrangianDual P q|) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) * (K + M) ^ 2) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s))) := by
  obtain ⟨α₀, C₀, hα₀, hα₀2, hC₀, hW⟩ := exists_osBound_iSup_abs_mu_muStar_sub (d := d) Λ
  obtain ⟨Cd, hCd, hzero⟩ := exists_iSup_zero_le (d := d) Λ
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min (α₀ / (2 * d)) (1 / (4 * ((d : ℝ) + 1))) := ⟨_, rfl⟩
  have hαa : α ≤ α₀ / (2 * d) := hαdef ▸ min_le_left _ _
  have hαb : α ≤ 1 / (4 * ((d : ℝ) + 1)) := hαdef ▸ min_le_right _ _
  have hα0 : 0 < α := hαdef ▸ lt_min (by positivity) (by positivity)
  have hα2 : α ≤ 1 / 2 := by
    refine hαb.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨α, hα0, hα2, fun s hs0 hsd => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (d : ℝ) - s := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  rw [← hη]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 5 * C₀ * 3 ^ d + Cd := ⟨_, rfl⟩
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hC₀3 : C₀ ≤ C₀ * 3 ^ d := le_mul_of_one_le_right hC₀.le h3d
  have hCpos : 0 < C := by rw [hC]; positivity
  have hC5 : 5 * C₀ ≤ C := by rw [hC]; nlinarith
  have hCC : C₀ * 3 ^ d ≤ C := by rw [hC]; nlinarith
  have hCdC : Cd ≤ C := by rw [hC]; nlinarith
  refine ⟨C, hCpos, fun K hK P hP M hM n => ?_⟩
  have := hP.1
  have hT : 0 < K + M := by linarith
  have hT2 : 0 ≤ (K + M) ^ 2 := sq_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hmeas, hle⟩ := hzero K hK P hP M hM
    have e : (3 : ℝ) ^ (-(((0 : ℕ) : ℝ) * α * η)) = 1 := by simp
    rw [e]
    refine osBound_of_nonpos (hmeas.sub_const _) (fun L => ?_)
      (mul_pos (mul_pos hCpos (pow_pos hT 2)) (Real.rpow_pos_of_pos (by norm_num) _))
    have h1 := hle L
    have h2 := mul_le_mul_of_nonneg_right hCdC hT2
    linarith
  · obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * d) := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = η / (4 * ((d : ℝ) + 1)) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hεd : ε * d = η / 2 := by rw [hε]; field_simp
    have hγ0 : 0 < γ := by rw [hγ]; positivity
    have hγd : γ * ((d : ℝ) + 1) = η / 4 := by rw [hγ]; field_simp
    have hαη1 : α * η ≤ ε * α₀ :=
      calc α * η ≤ α₀ / (2 * d) * η := mul_le_mul_of_nonneg_right hαa hη0.le
        _ = ε * α₀ := by rw [hε]; ring
    have hαη2 : α * η ≤ γ :=
      calc α * η ≤ 1 / (4 * ((d : ℝ) + 1)) * η := mul_le_mul_of_nonneg_right hαb hη0.le
        _ = γ := by rw [hγ]; ring
    have hε1 : ε < 1 := by
      rw [hε, div_lt_one (by positivity)]
      linarith
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌊ε * n⌋₊ := ⟨_, rfl⟩
    have hn₀a : (n₀ : ℝ) ≤ ε * n := by rw [hn₀]; exact Nat.floor_le (by positivity)
    have hn₀b : ε * n - 1 ≤ n₀ := by
      rw [hn₀]; linarith [Nat.lt_floor_add_one (ε * n)]
    have hn₀c : n₀ < n := by
      have : (n₀ : ℝ) < n := by
        have : ε * n < n := mul_lt_of_lt_one_left (by linarith) hε1
        linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = n₀ + m + 1 := ⟨n - 1 - n₀, by omega⟩
    have hmR : (n : ℝ) = n₀ + m + 1 := by exact_mod_cast hm
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (3 : ℝ) ^ (-(γ * n)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := hδ ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hδ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.2 (mul_nonneg hγ0.le hn0))
    have hW' := hW K hK P hP M hM δ δ hδ0 hδ1 hδ0 hδ1 m n₀
    rw [← hm] at hW'
    have he0 : 0 < (3 : ℝ) ^ (-((n : ℝ) * α * η)) := Real.rpow_pos_of_pos (by norm_num) _
    have hdet1 := three_rpow_floor_le hα₀ (by linarith) hn0 hαη1 hn₀b
    have hdet2 : δ ≤ (3 : ℝ) ^ (-((n : ℝ) * α * η)) := by
      rw [hδ]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      calc (n : ℝ) * α * η = n * (α * η) := by ring
        _ ≤ n * γ := mul_le_mul_of_nonneg_left hαη2 hn0
        _ = γ * n := mul_comm _ _
    have hexp : γ * n * ((d : ℝ) + 1) - m * d ≤ d - n * s := by
      have h1 : γ * n * ((d : ℝ) + 1) = n * (η / 4) := by
        rw [show γ * n * ((d : ℝ) + 1) = n * (γ * ((d : ℝ) + 1)) by ring, hγd]
      have h2 : (n : ℝ) * d - d - n * (η / 2) ≤ m * d := by
        have hm' : (n : ℝ) - 1 - ε * n ≤ m := by linarith
        have := mul_le_mul_of_nonneg_right hm' hd.le
        have e : ((n : ℝ) - 1 - ε * n) * d = n * d - d - n * (ε * d) := by ring
        rw [e, hεd] at this
        exact this
      have h3 : (n : ℝ) * s = n * d - n * η := by
        rw [show s = d - η by linarith]; ring
      have h4 : 0 ≤ (n : ℝ) * η := mul_nonneg hn0 hη0.le
      rw [h1]
      linarith
    have hX := one_div_le_three_pow_mul_rpow (d := d) (γ * n) (n * s) m hexp
    rw [← hδ] at hX
    have hscale : C₀ * (K + M) ^ 2 / (δ ^ d * δ * 3 ^ (m * d)) ≤
        C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s)) := by
      calc C₀ * (K + M) ^ 2 / (δ ^ d * δ * 3 ^ (m * d))
          = C₀ * (K + M) ^ 2 * (1 / (δ ^ d * δ * 3 ^ (m * d))) := by rw [mul_one_div]
        _ ≤ C₀ * (K + M) ^ 2 * ((3 : ℝ) ^ d * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
        _ = (C₀ * 3 ^ d) * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s)) := by ring
        _ ≤ C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hT2)
            (Real.rpow_nonneg (by norm_num) _)
    have hcoef : C₀ * ((3 : ℝ) ^ (-((n₀ : ℝ) * α₀)) + δ + δ) ≤
        C * (3 : ℝ) ^ (-((n : ℝ) * α * η)) :=
      calc C₀ * ((3 : ℝ) ^ (-((n₀ : ℝ) * α₀)) + δ + δ)
          ≤ C₀ * (5 * (3 : ℝ) ^ (-((n : ℝ) * α * η))) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₀.le
        _ = (5 * C₀) * (3 : ℝ) ^ (-((n : ℝ) * α * η)) := by ring
        _ ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α * η)) := mul_le_mul_of_nonneg_right hC5 he0.le
    have m1 := hW'.1.add_const
      (C₀ * ((3 : ℝ) ^ (-((n₀ : ℝ) * α₀)) + δ + δ) * (K + M) ^ 2)
    simp only [sub_add_cancel] at m1
    refine (hW'.of_le (m1.sub_const _) fun L => ?_).mono_scale hscale
    refine sub_le_sub_left ?_ _
    exact mul_le_mul_of_nonneg_right hcoef hT2

end QSH
