import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Nets
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Metric
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Tight

/-!
# Theorem 5.32: `K_M` is relatively compact; tightness

Armstrong–Kuusi–Mourrat, proof of Theorem 5.32 (p. 238): "By translation invariance of
the law of `∇φ_e` and the fact that the embedding `H^{-γ'}_loc → H^{-γ}_loc` is compact, this
ensures that the family `{r^{d/2}(∇φ_e)(r·), r ≥ 1}` is tight in `H^{-γ}_loc`."

* `hMinusLoc_isCompact_closure`: for `γ > m` the set
  `{u : ‖u‖_{H^{-m}(B_{n+1})} ≤ c_n ∀ n}` has compact closure in `H^{-γ}_loc`. It is totally
  bounded for the metric `∑ₙ 2^{-n} min(1, ‖·‖_{H^{-γ}(B_{n+1})})`: the tail `n > N` is at most
  `2^{-N}`, and for `n ≤ N` the finite nets (`negSobolevBall_totallyBounded`, on
  `B_{n+1}` from the bound on `B_{n+2}`) give a finite discretization
  (`Metric.totallyBounded_of_finite_discretization`); the space is complete for `γ ≥ 0`
  (`hMinusLoc_completeSpace`).
* `rescaledCorrectorField_tight`: at the integer order `m = ⌊d/2⌋ + 1 ∈ (d/2, γ)`, the compact set
  is the closure of `K_M` with `c_n = M 2^n (n+1)^m`, `M = C (1 + |e|) / ε`, and the bad event is
  bounded by `rescaledCorrector_outside`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Statements -/

/-- **`K_M` is relatively compact** in `H^{-γ}_loc` (heat smoothing, the Arzelà–Ascoli step, diagonal over `n`; needs the
metric of `Theorem532Metric.lean`): `{u : ‖u‖_{H^{-m}(B_{n+1})} ≤ c_n ∀ n}`, `γ > m`. -/
def hMinusLoc_isCompact_closure_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (γ : ℝ), (m : ℝ) < γ → ∀ c : ℕ → ℝ,
    IsCompact (closure {u : HMinusLoc γ d |
      ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) u.1 ≤ ENNReal.ofReal (c n)})

/-- **Tightness** (p. 238) on the proved range `γ > ⌊d/2⌋ + 1`: for every
family of versions `X r` of `r^{d/2}(∇φ_e)(r·)` in `H^{-γ}_loc` and `ε > 0` there is a compact
`K` with `P[X_r ∉ K] ≤ ε` for every `r > 2`. -/
def rescaledCorrectorField_tight_statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ Λ γ : ℝ, 1 < Λ → ((d / 2 : ℕ) : ℝ) + 1 < γ →
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec d) (X : ℝ → CoefficientField d Λ → HMinusLoc γ d),
      (∀ r, IsRescaledCorrectorField S γ e r (X r)) →
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (HMinusLoc γ d), IsCompact K ∧
        ∀ r : ℝ, 2 < r → P {a | X r a ∉ K} ≤ ENNReal.ofReal ε

/-! ## e-4: the compact closure of `K_M` -/

/-- Two functionals within `δ` of a common `v` on `B_{n+1}` are within `2δ` of each other. -/
private theorem negSobolevBallNorm_sub_le_of_near {γ R δ : ℝ} (hδ : 0 ≤ δ)
    {u w v : TestVecField d →ₗ[ℝ] ℝ} (hu : negSobolevBallNorm γ R (u - v) < ENNReal.ofReal δ)
    (hw : negSobolevBallNorm γ R (w - v) < ENNReal.ofReal δ) :
    negSobolevBallNorm γ R (u - w) ≤ ENNReal.ofReal (2 * δ) := by
  rw [show u - w = (u - v) + -(w - v) by abel]
  refine (negSobolevBallNorm_add_le _ _ _ _).trans ?_
  rw [negSobolevBallNorm_neg, two_mul, ENNReal.ofReal_add hδ hδ]
  exact add_le_add hu.le hw.le

/-- The tail `∑_{n > N} 2^{-n}` as a summable family. -/
private theorem summable_ite_geometric (N : ℕ) :
    Summable fun n : ℕ => ite (N + 1 ≤ n) ((2 : ℝ)⁻¹ ^ n) 0 :=
  Summable.of_nonneg_of_le (f := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
    (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> first | exact le_rfl | positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Step of the filled gap on the compact embedding; see `heatSmoothing_pairing`. -/
theorem hMinusLoc_isCompact_closure : hMinusLoc_isCompact_closure_statement d := by
  intro m γ hmγ c
  have hγ : 0 ≤ γ := (Nat.cast_nonneg m).trans hmγ.le
  have := hMinusLoc_completeSpace (d := d) hγ
  set K := {u : HMinusLoc γ d |
    ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) u.1 ≤ ENNReal.ofReal (c n)} with hK_def
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine Metric.totallyBounded_of_finite_discretization fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set δ := ε / 8 with hδ_def
  have hδ : 0 < δ := by positivity
  have hnet : ∀ n : ℕ, ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ), ∀ u : HMinusLoc γ d, u ∈ K →
      ∃ v ∈ F, negSobolevBallNorm γ ((n : ℝ) + 1) (u.1 - v) < ENNReal.ofReal δ := by
    intro n
    obtain ⟨F, hF⟩ := negSobolevBall_totallyBounded (d := d) m γ ((n : ℝ) + 1) (c (n + 1)) hmγ
      (by positivity) δ hδ
    refine ⟨F, fun u hu => hF u.1 ?_⟩
    have h := hu (n + 1)
    rwa [Nat.cast_succ] at h
  choose F hF using hnet
  let pick : K → ∀ i : Fin (N + 1), F i := fun x i =>
    ⟨Classical.choose (hF i x.1 x.2), (Classical.choose_spec (hF i x.1 x.2)).1⟩
  have hpick : ∀ (x : K) (i : Fin (N + 1)),
      negSobolevBallNorm γ (((i : ℕ) : ℝ) + 1) (x.1.1 - (pick x i).1) < ENNReal.ofReal δ :=
    fun x i => (Classical.choose_spec (hF i x.1 x.2)).2
  refine ⟨∀ i : Fin (N + 1), F i, inferInstance, pick, fun x y hxy => ?_⟩
  have hclose : ∀ n : ℕ, n ≤ N →
      negSobolevBallNorm γ ((n : ℝ) + 1) (x.1.1 - y.1.1) ≤ ENNReal.ofReal (2 * δ) := by
    intro n hn
    have hx := hpick x ⟨n, Nat.lt_succ_of_le hn⟩
    have hy := hpick y ⟨n, Nat.lt_succ_of_le hn⟩
    rw [hxy] at hx
    exact negSobolevBallNorm_sub_le_of_near hδ.le hx hy
  set g : ℕ → ℝ := fun n => 2 * δ * (2 : ℝ)⁻¹ ^ n + ite (N + 1 ≤ n) ((2 : ℝ)⁻¹ ^ n) 0
  have hg : Summable g :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      (summable_ite_geometric N)
  have hterm : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ n *
      min 1 (negSobolevBallNorm γ ((n : ℝ) + 1) (x.1.1 - y.1.1)).toReal ≤ g n := by
    intro n
    have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    rcases le_or_gt n N with hn | hn
    · have h1 : ¬ N + 1 ≤ n := by omega
      simp only [g, h1, ite_false, add_zero]
      rw [mul_comm (2 * δ)]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hp
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hclose n hn)
    · have h1 : N + 1 ≤ n := hn
      simp only [g, h1, ite_true]
      have := mul_le_of_le_one_right hp (min_le_left 1
        (negSobolevBallNorm γ ((n : ℝ) + 1) (x.1.1 - y.1.1)).toReal)
      nlinarith
  have hsum : ∑' n, g n = 4 * δ + 2⁻¹ ^ N := by
    rw [Summable.tsum_add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (summable_ite_geometric N), tsum_mul_left, tsum_geometric_inv_two,
      tsum_geometric_inv_two_ge, pow_succ]
    ring
  calc dist x.1 y.1 = hMinusLocDist γ x.1 y.1 := hMinusLoc_dist_eq _ _
    _ ≤ ∑' n, g n := Summable.tsum_le_tsum hterm (hMinusLocDist_summable _ _) hg
    _ < ε := by rw [hsum, hδ_def]; linarith

/-! ## Tightness -/

/-- Filled gap: the print deduces tightness in H^{−γ}_loc from the B₁ tail (p. 238)
without naming the compact sets; here K_M = {‖u‖_{H^{−m}(B_{n+1})} ⩽ M2^n(n+1)^m ∀n} and the
union bound over n; the bounds on B_{n+1} are (5.136) on B_R by the departure from the printed proof
(DEVIATIONS row 'Theorem 5.32, (5.136) on B_R'). -/
theorem rescaledCorrectorField_tight : rescaledCorrectorField_tight_statement d := by
  intro hd Λ γ hΛ hγ P hP S e X hX ε hε
  set m : ℕ := d / 2 + 1 with hm_def
  have hmd : (d : ℝ) / 2 < m := by
    have h : d < 2 * (d / 2 + 1) := by omega
    have h' : (d : ℝ) < 2 * ((d / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast h
    rw [hm_def, Nat.cast_add, Nat.cast_one]
    linarith
  have hmγ : (m : ℝ) < γ := by rwa [hm_def, Nat.cast_add, Nat.cast_one]
  obtain ⟨C, hC, hout⟩ := rescaledCorrector_outside (d := d) hd Λ hΛ m hmd
  have hen : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  set M := C * (1 + euclideanNorm e) / ε with hM_def
  have hM : 0 < M := by positivity
  refine ⟨closure {u : HMinusLoc γ d | ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) u.1 ≤
      ENNReal.ofReal (M * 2 ^ n * ((n : ℝ) + 1) ^ m)},
    hMinusLoc_isCompact_closure m γ hmγ _, fun r hr => ?_⟩
  refine (measure_mono fun a ha => ?_).trans
    ((hout P hP S e r M hr hM (fun a => (X r a).1) (hX r)).trans_eq ?_)
  · exact fun h => ha (subset_closure h)
  · congr 1
    rw [hM_def]
    field_simp

end QSH
