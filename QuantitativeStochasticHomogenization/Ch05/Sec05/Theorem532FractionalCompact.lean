import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532FractionalNets
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532FractionalTight

/-!
# Tightness of the corrector fields for every γ > d/2

Use the fractional finite nets on each ball, then the same weighted metric
as in the integer-order compactness argument. The intermediate order is
chosen strictly between d/2 and γ, avoiding integers and half-integers.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ} {Λ : ℝ}

/-- Two functionals within `δ` of a common `v` on `B_{n+1}` are within `2δ` of each other. -/
private theorem negSobolevBallNorm_sub_le_of_near_frac {γ R δ : ℝ} (hδ : 0 ≤ δ)
    {u w v : TestVecField d →ₗ[ℝ] ℝ} (hu : negSobolevBallNorm γ R (u - v) < ENNReal.ofReal δ)
    (hw : negSobolevBallNorm γ R (w - v) < ENNReal.ofReal δ) :
    negSobolevBallNorm γ R (u - w) ≤ ENNReal.ofReal (2 * δ) := by
  rw [show u - w = (u - v) + -(w - v) by abel]
  refine (negSobolevBallNorm_add_le _ _ _ _).trans ?_
  rw [negSobolevBallNorm_neg, two_mul, ENNReal.ofReal_add hδ hδ]
  exact add_le_add hu.le hw.le

/-- The tail `∑_{n > N} 2^{-n}` as a summable family. -/
private theorem summable_ite_geometric_frac (N : ℕ) :
    Summable fun n : ℕ => ite (N + 1 ≤ n) ((2 : ℝ)⁻¹ ^ n) 0 :=
  Summable.of_nonneg_of_le (f := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
    (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> first | exact le_rfl | positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Step of the filled gap on the compact embedding; see `heatSmoothing_pairing`. -/
theorem hMinusLoc_isCompact_closure_fractional (hd : 1 ≤ d) {m : ℕ} {a γ : ℝ}
    (ha : 0 < a) (haγ : (m : ℝ)+a < γ) (hγm : γ ≤ (m : ℝ)+1) (c : ℕ → ℝ) :
    IsCompact (closure {u : HMinusLoc γ d | ∀ n : ℕ,
      negSobolevBallNorm ((m : ℝ)+a) ((n : ℝ)+1) u.1 ≤ ENNReal.ofReal (c n)}) := by
  have hγ : 0 ≤ γ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have := hMinusLoc_completeSpace (d := d) hγ
  set K := {u : HMinusLoc γ d |
    ∀ n : ℕ, negSobolevBallNorm ((m : ℝ)+a) ((n : ℝ) + 1) u.1 ≤ ENNReal.ofReal (c n)} with hK_def
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine Metric.totallyBounded_of_finite_discretization fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set δ := ε / 8 with hδ_def
  have hδ : 0 < δ := by positivity
  have hnet : ∀ n : ℕ, ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ), ∀ u : HMinusLoc γ d, u ∈ K →
      ∃ v ∈ F, negSobolevBallNorm γ ((n : ℝ) + 1) (u.1 - v) < ENNReal.ofReal δ := by
    intro n
    obtain ⟨F, hF⟩ := negSobolevBall_totallyBounded_fractional (d := d) hd ha haγ hγm
      (R := (n : ℝ)+1) (M := c n) (ε := δ) (by positivity) hδ
    exact ⟨F, fun u hu => hF u.1 (hu n)⟩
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
    exact negSobolevBallNorm_sub_le_of_near_frac hδ.le hx hy
  set g : ℕ → ℝ := fun n => 2 * δ * (2 : ℝ)⁻¹ ^ n + ite (N + 1 ≤ n) ((2 : ℝ)⁻¹ ^ n) 0
  have hg : Summable g :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      (summable_ite_geometric_frac N)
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
      (summable_ite_geometric_frac N), tsum_mul_left, tsum_geometric_inv_two,
      tsum_geometric_inv_two_ge, pow_succ]
    ring
  calc dist x.1 y.1 = hMinusLocDist γ x.1 y.1 := hMinusLoc_dist_eq _ _
    _ ≤ ∑' n, g n := Summable.tsum_le_tsum hterm (hMinusLocDist_summable _ _) hg
    _ < ε := by rw [hsum, hδ_def]; linarith

/-- There is a noninteger and non-half-integer order available in the gap
between `d/2` and `γ`, provided `γ ≤ floor(d/2)+1`. -/
theorem exists_fractional_intermediateOrder {γ : ℝ} (hγ : (d : ℝ)/2 < γ)
    (hγm : γ ≤ (((d/2 : ℕ) : ℝ)+1)) :
    ∃ a : ℝ, 0 < a ∧ (d : ℝ)/2 < ((d/2 : ℕ) : ℝ)+a ∧
      ((d/2 : ℕ) : ℝ)+a < γ ∧ a < 1 ∧ a ≠ 1/2 := by
  set m : ℕ := d/2
  have hm : (m : ℝ) ≤ (d : ℝ)/2 := by
    have h : 2*m ≤ d := by omega
    have h' : (2 : ℝ)*m ≤ d := by exact_mod_cast h
    linarith
  let l := (d : ℝ)/2 - m
  let u := γ-m
  have hlu : l < u := by dsimp [l,u]; linarith
  have hl : 0 ≤ l := by dsimp [l]; linarith
  let b := (l+u)/2
  have hlb : l < b := by dsimp [b]; linarith
  have hbu : b < u := by dsimp [b]; linarith
  have hex : ∃ a : ℝ, l < a ∧ a < u ∧ a ≠ 1/2 := by
    by_cases hb : b = 1/2
    · refine ⟨(l+b)/2, by linarith, by linarith, ?_⟩
      intro h; linarith
    · exact ⟨b, hlb, hbu, hb⟩
  obtain ⟨a, hla, hau, ha⟩ := hex
  refine ⟨a, hl.trans_lt hla, ?_, ?_, ?_, ha⟩
  · dsimp [l] at hla; linarith
  · dsimp [u] at hau; linarith
  · dsimp [u] at hau; linarith

/-- The full range of tightness in Theorem 5.32. -/
theorem rescaledCorrectorField_tight_full (hd : 2 ≤ d) (Λ γ : ℝ) (hΛ : 1 < Λ)
    (hγ : (d : ℝ) / 2 < γ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) (X : ℝ → CoefficientField d Λ → HMinusLoc γ d)
    (hX : ∀ r, IsRescaledCorrectorField S γ e r (X r))
    (ε : ℝ) (hε : 0 < ε) : ∃ K : Set (HMinusLoc γ d), IsCompact K ∧
      ∀ r : ℝ, 2 < r → P {a | X r a ∉ K} ≤ ENNReal.ofReal ε := by
  by_cases hγm : ((d/2 : ℕ) : ℝ)+1 < γ
  · exact rescaledCorrectorField_tight hd Λ γ hΛ hγm P hP S e X hX ε hε
  have hγm' := le_of_not_gt hγm
  obtain ⟨a, ha, hα, haγ, ha1, hahalf⟩ := exists_fractional_intermediateOrder hγ hγm'
  let m := d/2
  let α := (m : ℝ)+a
  have hαnat (k : ℕ) : α ≠ k := by
    intro he
    have h1 : (m : ℝ) < (k : ℝ) := by rw [← he]; dsimp [α]; linarith
    have h2 : (k : ℝ) < (m : ℝ)+1 := by rw [← he]; dsimp [α]; linarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m+1 := by exact_mod_cast h2
    omega
  have hαhalf : α - ⌊α⌋ ≠ 1/2 := by
    have hf : ⌊α⌋ = (m : ℤ) := Int.floor_eq_iff.2 (by push_cast; constructor <;> dsimp [α] <;> linarith)
    rw [hf, Int.cast_natCast, show α-(m : ℝ)=a by dsimp [α]; ring]
    exact hahalf
  obtain ⟨C, hC, hout⟩ := rescaledCorrector_outside_fractional hd hΛ (α := α) hα hαnat hαhalf
  have hen : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  let M := C * (1+euclideanNorm e) / ε
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨closure {u : HMinusLoc γ d | ∀ n : ℕ, negSobolevBallNorm α ((n : ℝ)+1) u.1 ≤
      ENNReal.ofReal (M * 2^n * ((n : ℝ)+1)^α)},
    hMinusLoc_isCompact_closure_fractional (d := d) (by omega) ha haγ hγm' _, fun r hr => ?_⟩
  refine (measure_mono fun u hu => ?_).trans
    ((hout P hP S e r M hr hM (fun a => (X r a).1) (hX r)).trans_eq ?_)
  · exact fun h => hu (subset_closure h)
  · congr 1
    dsimp [M]
    field_simp

end QSH
