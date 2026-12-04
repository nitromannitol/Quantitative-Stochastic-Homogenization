import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# A supremum over a ball from pointwise stochastic bounds

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Theorem 11.4, Step 3: a generic covering argument.

Let `X(p)` be a random field indexed by `p ∈ ℝ^d` which is `Lip`-Lipschitz in `p` on the ball
`B_{M + √d ℓ}`, and suppose that `X(p) ≤ A + O₁(θ)` for every `p` in this larger ball. Cover the
ball `B_M` by the cubes of side `ℓ` centered at the points of the lattice `ℓ ℤ^d`. Each `p ∈ B_M`
lies within `√d ℓ / 2` of a lattice point `ℓ z` and this lattice point lies in `B_{M + √d ℓ}`, so
`X(p) ≤ X(ℓ z) + Lip √d ℓ`. At most `(2 ⌈M / ℓ⌉ + 1)^d ≤ (2M / ℓ + 3)^d` lattice points are
involved, and the sum of the positive parts `(X(ℓ z) - A)₊` over them is `O₁` of the number of
points times `θ`. Hence
`sup_{p ∈ B_M} X(p) ≤ A + Lip √d ℓ + O₁((2M / ℓ + 2 √d + 3)^d θ)`.

The supremum is a measurable random variable, since it is a supremum over the rational points
of the ball, by continuity.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma euclideanNorm_eq_toLp_sup (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanNorm, euclideanSq, dot, sq]

private lemma euclideanNorm_add_le_sup (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq_toLp_sup]
  exact norm_add_le _ _

private lemma euclideanNorm_zero_sup : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma euclideanNorm_nonneg_sup (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

/-- A vector whose coordinates are bounded by `c ≥ 0` has Euclidean norm at most `√d c`. -/
private lemma euclideanNorm_le_sqrt_mul_sup {x : Vec d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |x i| ≤ c) : euclideanNorm x ≤ Real.sqrt d * c := by
  rw [euclideanNorm]
  have h2 : euclideanSq x ≤ (Real.sqrt d * c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc euclideanSq x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => by
          have := mul_self_le_mul_self (abs_nonneg (x i)) (h i)
          rw [abs_mul_abs_self] at this
          nlinarith
      _ = d * c ^ 2 := by simp
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩

/-- The lattice point `ℓ z` of the grid of spacing `ℓ`. -/
private def gridPt (d : ℕ) (ℓ : ℝ) (z : Fin d → ℤ) : Vec d := fun i => ℓ * (z i : ℝ)

open Classical in
/-- The set of `z ∈ ℤ^d` with all `|z i| ≤ ⌈M / ℓ⌉` such that the grid point `ℓ z` lies in the
closed ball of radius `M + √d ℓ`. -/
private def gridSet (d : ℕ) (M ℓ : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈M / ℓ⌉₊ : ℤ)) (⌈M / ℓ⌉₊ : ℤ)).filter
    fun z => euclideanNorm (gridPt d ℓ z) ≤ M + Real.sqrt d * ℓ

private lemma gridSet_card_le {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) :
    ((gridSet d M ℓ).card : ℝ) ≤ (2 * M / ℓ + 3) ^ d := by
  have h1 : (gridSet d M ℓ).card ≤ (2 * ⌈M / ℓ⌉₊ + 1) ^ d := by
    calc (gridSet d M ℓ).card
        ≤ (Fintype.piFinset fun _ : Fin d =>
            Finset.Icc (-(⌈M / ℓ⌉₊ : ℤ)) (⌈M / ℓ⌉₊ : ℤ)).card := Finset.card_filter_le _ _
      _ = (2 * ⌈M / ℓ⌉₊ + 1) ^ d := by
          rw [Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
          congr 1
          omega
  have h2 : ((2 * ⌈M / ℓ⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * M / ℓ + 3 := by
    have := Nat.ceil_lt_add_one (div_nonneg hM.le hℓ.le)
    push_cast
    rw [mul_div_assoc]
    linarith
  calc ((gridSet d M ℓ).card : ℝ) ≤ (((2 * ⌈M / ℓ⌉₊ + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((2 * ⌈M / ℓ⌉₊ + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
    _ ≤ (2 * M / ℓ + 3) ^ d := pow_le_pow_left₀ (by positivity) h2 d

private lemma zero_mem_gridSet {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) :
    (0 : Fin d → ℤ) ∈ gridSet d M ℓ := by
  classical
  have : euclideanNorm (gridPt d ℓ 0) = 0 := by
    have : gridPt d ℓ 0 = 0 := by funext i; simp [gridPt]
    rw [this, euclideanNorm_zero_sup]
  simp only [gridSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, this]
  refine ⟨fun i => ⟨by simp, by simp⟩, by positivity⟩

private lemma abs_apply_le_euclideanNorm_sup (x : Vec d) (i : Fin d) :
    |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)

private lemma coord_round_le {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    |x - ℓ * (round (x / ℓ) : ℤ)| ≤ ℓ := by
  have h := abs_sub_round (x / ℓ)
  have e : x - ℓ * (round (x / ℓ) : ℤ) = ℓ * (x / ℓ - round (x / ℓ)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hℓ]
  nlinarith

private lemma round_mem_gridSet {M ℓ : ℝ} (hℓ : 0 < ℓ) {p : Vec d}
    (hp : euclideanNorm p < M) : (fun i => round (p i / ℓ)) ∈ gridSet d M ℓ := by
  classical
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hdiff : euclideanNorm (gridPt d ℓ (fun i => round (p i / ℓ)) - p) ≤ Real.sqrt d * ℓ :=
    euclideanNorm_le_sqrt_mul_sup hℓ.le fun i => by
      rw [Pi.sub_apply, abs_sub_comm]
      exact coord_round_le hℓ (p i)
  have hnorm : euclideanNorm (gridPt d ℓ (fun i => round (p i / ℓ))) ≤ M + Real.sqrt d * ℓ := by
    have := euclideanNorm_add_le_sup p (gridPt d ℓ (fun i => round (p i / ℓ)) - p)
    rw [add_sub_cancel] at this
    linarith
  simp only [gridSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun i => ?_, hnorm⟩
  have hi : |p i / ℓ| < ⌈M / ℓ⌉₊ := by
    rw [abs_div, abs_of_pos hℓ, div_lt_iff₀ hℓ, ← mul_comm]
    calc |p i| < M := (abs_apply_le_euclideanNorm_sup p i).trans_lt hp
      _ ≤ ℓ * ⌈M / ℓ⌉₊ := by
        have := Nat.le_ceil (M / ℓ)
        rwa [div_le_iff₀ hℓ, mul_comm] at this
  have h1 := abs_sub_round (p i / ℓ)
  have h2 : |((round (p i / ℓ) : ℤ) : ℝ)| < (⌈M / ℓ⌉₊ : ℝ) + 1 := by
    have := abs_sub_abs_le_abs_sub (((round (p i / ℓ) : ℤ) : ℝ)) (p i / ℓ)
    rw [abs_sub_comm] at this
    linarith
  have h3 : |round (p i / ℓ)| < (⌈M / ℓ⌉₊ : ℤ) + 1 := by exact_mod_cast h2
  exact abs_le.1 (Int.lt_add_one_iff.1 h3)

/-- The pointwise covering bound: a point of `B_M` is within `√d ℓ` of a grid point. -/
private lemma sub_le_sum_gridSet {Ω : Type*} {X : Vec d → Ω → ℝ} {M A Lip ℓ : ℝ} (hℓ : 0 < ℓ)
    (hLip : 0 ≤ Lip)
    (hlip : ∀ ω p p', euclideanNorm p ≤ M + Real.sqrt d * ℓ →
      euclideanNorm p' ≤ M + Real.sqrt d * ℓ → |X p' ω - X p ω| ≤ Lip * euclideanNorm (p' - p))
    (ω : Ω) {p : Vec d} (hp : euclideanNorm p < M) :
    X p ω - A - Lip * Real.sqrt d * ℓ ≤
      ∑ z ∈ gridSet d M ℓ, max (X (gridPt d ℓ z) ω - A) 0 := by
  classical
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hz := round_mem_gridSet hℓ hp
  set z : Fin d → ℤ := fun i => round (p i / ℓ) with hzdef
  have hzn : euclideanNorm (gridPt d ℓ z) ≤ M + Real.sqrt d * ℓ := by
    have := (Finset.mem_filter.1 hz).2
    exact this
  have hpn : euclideanNorm p ≤ M + Real.sqrt d * ℓ := by
    nlinarith [mul_nonneg hsd hℓ.le]
  have hdiff : euclideanNorm (p - gridPt d ℓ z) ≤ Real.sqrt d * ℓ :=
    euclideanNorm_le_sqrt_mul_sup hℓ.le fun i => by
      rw [Pi.sub_apply]
      exact coord_round_le hℓ (p i)
  have h1 := hlip ω (gridPt d ℓ z) p hzn hpn
  have h2 : X p ω ≤ X (gridPt d ℓ z) ω + Lip * Real.sqrt d * ℓ := by
    have := le_abs_self (X p ω - X (gridPt d ℓ z) ω)
    have h3 := mul_le_mul_of_nonneg_left hdiff hLip
    nlinarith
  have h4 : max (X (gridPt d ℓ z) ω - A) 0 ≤
      ∑ z ∈ gridSet d M ℓ, max (X (gridPt d ℓ z) ω - A) 0 :=
    Finset.single_le_sum (f := fun z => max (X (gridPt d ℓ z) ω - A) 0)
      (fun _ _ => le_max_right _ _) hz
  have h5 := le_max_left (X (gridPt d ℓ z) ω - A) 0
  linarith

/-- The supremum over the ball of a family that is Lipschitz and bounded above on the ball is
measurable, since it is a supremum over the rational points of the ball. -/
private lemma measurable_iSup_originBall {Ω : Type*} [MeasurableSpace Ω] {X : Vec d → Ω → ℝ}
    {M Lip : ℝ} (hM : 0 < M) (hLip : 0 ≤ Lip) (hmeas : ∀ p, Measurable (X p))
    (hlip : ∀ ω p p', euclideanNorm p < M → euclideanNorm p' < M →
      |X p' ω - X p ω| ≤ Lip * euclideanNorm (p' - p))
    (hbdd : ∀ ω, BddAbove (Set.range fun p : originBall d M => X p ω)) :
    Measurable fun ω => ⨆ p : originBall d M, X p ω := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  let ι := {q : Fin d → ℚ // euclideanNorm (fun i => (q i : ℝ)) < M}
  have : Nonempty ι := ⟨⟨0, by simpa [euclideanNorm, euclideanSq, dot] using hM⟩⟩
  have : Nonempty (originBall d M) := ⟨⟨0, by simpa [originBall, euclideanNorm_zero_sup] using hM⟩⟩
  have hbdd' : ∀ ω, BddAbove (Set.range fun q : ι => X (fun i => (q.1 i : ℝ)) ω) := by
    intro ω
    obtain ⟨B, hB⟩ := hbdd ω
    exact ⟨B, by
      rintro _ ⟨q, rfl⟩
      exact hB ⟨⟨_, q.2⟩, rfl⟩⟩
  have key : (fun ω => ⨆ p : originBall d M, X p ω) =
      fun ω => ⨆ q : ι, X (fun i => (q.1 i : ℝ)) ω := by
    funext ω
    refine le_antisymm (ciSup_le fun p => ?_) (ciSup_le fun q => le_ciSup (hbdd ω) ⟨_, q.2⟩)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm : 0 < M - euclideanNorm p.1 := sub_pos.2 p.2
    have hs : 0 < Real.sqrt d + 1 := by positivity
    have hLs : 0 < (Lip + 1) * (Real.sqrt d + 1) := by positivity
    set δ := min ((M - euclideanNorm p.1) / (2 * (Real.sqrt d + 1)))
      (ε / ((Lip + 1) * (Real.sqrt d + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ1 : δ * (2 * (Real.sqrt d + 1)) ≤ M - euclideanNorm p.1 :=
      (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have hδ2 : δ * ((Lip + 1) * (Real.sqrt d + 1)) ≤ ε :=
      (le_div_iff₀ hLs).1 (min_le_right _ _)
    have hr : ∀ i, ∃ r : ℚ, p.1 i - δ < r ∧ (r : ℝ) < p.1 i := fun i =>
      exists_rat_btwn (sub_lt_self _ hδ0)
    choose r hr1 hr2 using hr
    have hdiff : euclideanNorm ((fun i => (r i : ℝ)) - p.1) ≤ Real.sqrt d * δ :=
      euclideanNorm_le_sqrt_mul_sup hδ0.le fun i => by
        rw [Pi.sub_apply, abs_le]
        constructor <;> linarith [hr1 i, hr2 i]
    have hq : euclideanNorm (fun i => (r i : ℝ)) < M := by
      have := euclideanNorm_add_le_sup p.1 ((fun i => (r i : ℝ)) - p.1)
      rw [add_sub_cancel] at this
      nlinarith
    have h1 := hlip ω p.1 (fun i => (r i : ℝ)) p.2 hq
    have h2 := mul_le_mul_of_nonneg_left hdiff hLip
    have h3 : X (fun i => (r i : ℝ)) ω ≤ ⨆ q : ι, X (fun i => (q.1 i : ℝ)) ω :=
      le_ciSup (hbdd' ω) (⟨r, hq⟩ : ι)
    have := le_abs_self (X p.1 ω - X (fun i => (r i : ℝ)) ω)
    rw [abs_sub_comm] at h1
    nlinarith [mul_nonneg hLip hsd, mul_nonneg hLip hδ0.le, mul_nonneg hsd hδ0.le]
  rw [key]
  exact Measurable.iSup fun q => hmeas _

/-- A random field which is Lipschitz in `p` on a ball, and satisfies `X(p) ≤ A + O₁(θ)` at
every point of the slightly larger ball, satisfies
`sup_{p ∈ B_M} X(p) ≤ A + Lip √d ℓ + O₁((2M/ℓ + 2√d + 3)^d θ)`, by the union bound over a grid
of spacing `ℓ`. -/
theorem osBound_iSup_originBall_sub_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Vec d → Ω → ℝ} {M A θ Lip ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ)
    (hLip : 0 ≤ Lip) (hmeas : ∀ p, Measurable (X p))
    (hlip : ∀ ω p p', euclideanNorm p ≤ M + Real.sqrt d * ℓ →
      euclideanNorm p' ≤ M + Real.sqrt d * ℓ → |X p' ω - X p ω| ≤ Lip * euclideanNorm (p' - p))
    (hbound : ∀ p, euclideanNorm p ≤ M + Real.sqrt d * ℓ →
      OsBound P (fun ω => X p ω - A) 1 θ) :
    OsBound P (fun ω => (⨆ p : originBall d M, X p ω) - A - Lip * Real.sqrt d * ℓ) 1
      ((2 * M / ℓ + 2 * Real.sqrt d + 3) ^ d * θ) := by
  classical
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hR0 : 0 ≤ M + Real.sqrt d * ℓ := by positivity
  have hθ : 0 < θ :=
    (hbound 0 (by rw [euclideanNorm_zero_sup]; exact hR0)).scale_pos
  have hG0 := zero_mem_gridSet (d := d) hM hℓ
  have hGnorm : ∀ z ∈ gridSet d M ℓ, euclideanNorm (gridPt d ℓ z) ≤ M + Real.sqrt d * ℓ :=
    fun z hz => (Finset.mem_filter.1 hz).2
  have hmax : ∀ z ∈ gridSet d M ℓ,
      OsBound P (fun ω => max (X (gridPt d ℓ z) ω - A) 0) 1 θ := by
    intro z hz
    obtain ⟨hm, hs, hθ', hint⟩ := hbound _ (hGnorm z hz)
    refine ⟨hm.max measurable_const, hs, hθ', ?_⟩
    simpa only [max_assoc, max_self] using hint
  have hsum := osBound_finset_sum (P := P) (gridSet d M ℓ) ⟨0, hG0⟩
    (X := fun z ω => max (X (gridPt d ℓ z) ω - A) 0) (s := 1) (θ := fun _ => θ) le_rfl hmax
  have hup : ∀ ω (p : originBall d M), X p ω ≤
      (∑ z ∈ gridSet d M ℓ, max (X (gridPt d ℓ z) ω - A) 0) + A + Lip * Real.sqrt d * ℓ := by
    intro ω p
    have := sub_le_sum_gridSet (X := X) (A := A) hℓ hLip hlip ω p.2
    linarith
  have hbdd : ∀ ω, BddAbove (Set.range fun p : originBall d M => X p ω) := fun ω =>
    ⟨_, by rintro _ ⟨p, rfl⟩; exact hup ω p⟩
  have hne : Nonempty (originBall d M) :=
    ⟨⟨0, by simpa [originBall, euclideanNorm_zero_sup] using hM⟩⟩
  have hle : ∀ ω, (⨆ p : originBall d M, X p ω) - A - Lip * Real.sqrt d * ℓ ≤
      ∑ z ∈ gridSet d M ℓ, max (X (gridPt d ℓ z) ω - A) 0 := by
    intro ω
    have := ciSup_le (hup ω)
    linarith
  have hYm : Measurable fun ω =>
      (⨆ p : originBall d M, X p ω) - A - Lip * Real.sqrt d * ℓ := by
    have := measurable_iSup_originBall hM hLip hmeas (fun ω p p' hp hp' => hlip ω p p'
      (hp.le.trans (by linarith [mul_nonneg hsd hℓ.le])) (hp'.le.trans (by
        linarith [mul_nonneg hsd hℓ.le]))) hbdd
    exact (this.sub measurable_const).sub measurable_const
  have hcard : ∑ _z ∈ gridSet d M ℓ, θ ≤ (2 * M / ℓ + 2 * Real.sqrt d + 3) ^ d * θ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ((gridSet_card_le hM hℓ).trans ?_) hθ.le
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  exact ((hsum.of_le hYm hle).mono_scale hcard)

end QSH
