import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball

/-!
# Theorem 5.32: the order monotonicity, Chebyshev, the bad event of `K_M`

Armstrong–Kuusi–Mourrat, proof of Theorem 5.32 (p. 238): from (5.136), "by Chebyshev's
inequality, we have for every `r, M ≥ 1` that `P[‖r^{d/2}(∇φ_e)(r·)‖_{H^{-γ'}(B_1)} ≥ M] ≤ C/M`"
(p. 238), then tightness in `H^{-γ}_loc` (p. 238).

* `negSobolevBallNorm_anti`: `‖u‖_{H^{-γ}(B_R)} ≤ ‖u‖_{H^{-m}(B_R)}` for `m ≤ γ`: the test norm
  of order `γ` (Definition B.3) dominates the one of order `m`, so the supremum (B.4) of order `γ`
  runs over fewer tests.
* `osBound_chebyshev`: `X ≤ O_s(θ)` gives `P[X ≥ M] ≤ C(s) θ / M`, from the tail bound of
  Lemma A.1 (`OsBound.measureReal_ge_le`) and `x ≤ k^k exp(x^s)` (`s k ≥ 1`).
* `rescaledCorrector_outside`: with `c_n = M 2^n (n+1)^m`, (5.136) on `B_{n+1}`
  (`correctorFluctuation_negSobolevBall`, `s = 1`), Chebyshev at each `n` and the union bound
  over `n` give `P[∃ n, ‖u_r‖_{H^{-m}(B_{n+1})} > c_n] ≤ C (1 + |e|) / M`, uniformly in `r > 2`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

universe u

variable {d : ℕ} {Λ : ℝ}

/-! ## Statements -/

/-- **Order monotonicity**: `‖u‖_{H^{-γ}(B_R)} ≤ ‖u‖_{H^{-m}(B_R)}` for `m ≤ γ` (the test norm
(B.3) of order `γ` dominates the one of order `m`); so the sets `K_M` lie in `HMinusLoc γ d`. -/
def negSobolevBallNorm_anti_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (γ R : ℝ), (m : ℝ) ≤ γ → ∀ u : TestVecField d →ₗ[ℝ] ℝ,
    negSobolevBallNorm γ R u ≤ negSobolevBallNorm m R u

/-- **Chebyshev for `O_s`** (p. 238): `X ≤ O_s(θ)` gives `P[X ≥ M] ≤ C(s) θ / M`. -/
def osBound_chebyshev_statement : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
      (θ : ℝ), OsBound P X s θ → ∀ M : ℝ, 0 < M →
        P {ω | M ≤ X ω} ≤ ENNReal.ofReal (C * θ / M)

/-- **The bad event of `K_M`** (Chebyshev, union bound over `n` with
`c_n = M 2^n (n+1)^m`): `P[u_r ∉ K_M] ≤ C (1 + |e|) / M` uniformly in `r > 2`. -/
def rescaledCorrector_outside_statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ m : ℕ, (d : ℝ) / 2 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec d) (r M : ℝ), 2 < r → 0 < M →
      ∀ u : CoefficientField d Λ → TestVecField d →ₗ[ℝ] ℝ,
        (∀ᵐ a ∂P, ∀ G : TestVecField d,
          u a G = correctorFluctuation S e r (G : Vec d → Vec d) a) →
        P {a | ¬ ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) (u a) ≤
            ENNReal.ofReal (M * 2 ^ n * ((n : ℝ) + 1) ^ m)} ≤
          ENNReal.ofReal (C * (1 + euclideanNorm e) / M)

/-! ## The order monotonicity -/

/-- The order monotonicity, a step of the filled gap; see `heatSmoothing_pairing`. -/
theorem negSobolevBallNorm_anti : negSobolevBallNorm_anti_statement d := by
  intro m γ R hmγ u
  refine iSup_mono fun i => iSup_le fun g => ?_
  have hg : sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent (QSH.ball (0 : Vec d) R) g.1.toFun ≤ 1 :=
    calc sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent (QSH.ball (0 : Vec d) R) g.1.toFun
        = wkpNorm (QSH.ball (0 : Vec d) R) (2 : ℝ≥0∞).conjExponent m
            (fun l => listDerivative l g.1.toFun) := by rw [sobolevTestNormOn]; simp
      _ ≤ 1 := (wkpNorm_le_sobolevTestNormOn hmγ _ _ _).trans g.2
  exact le_iSup (fun g : {g : PDE.WeakTestFunction (QSH.ball (0 : Vec d) R) //
    sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent (QSH.ball 0 R) g.toFun ≤ 1} =>
      ENNReal.ofReal |testVecComponent _ i u g.1|) ⟨g.1, hg⟩

/-! ## Chebyshev for `O_s` -/

/-- `x ≤ k^k exp(x^s)` for `x > 0`, `k ≥ 1`, `s k ≥ 1`: `exp(x^s) = exp(x^s/k)^k ≥ (x^s/k)^k`. -/
private theorem le_pow_mul_exp_rpow {s x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hks : 1 ≤ s * k) (hx : 0 < x) : x ≤ (k : ℝ) ^ k * Real.exp (x ^ s) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rcases le_or_gt x 1 with hx1 | hx1
  · calc x ≤ 1 := hx1
      _ ≤ (k : ℝ) ^ k * 1 := by
          rw [mul_one]
          exact one_le_pow₀ (by exact_mod_cast hk)
      _ ≤ (k : ℝ) ^ k * Real.exp (x ^ s) := by
          gcongr
          exact Real.one_le_exp (Real.rpow_nonneg hx.le _)
  have ht : 0 ≤ x ^ s / k := by positivity
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (s * k) := Real.rpow_le_rpow_of_exponent_le hx1.le hks
    _ = (k : ℝ) ^ k * (x ^ s / k) ^ k := by
        rw [Real.rpow_mul hx.le, Real.rpow_natCast, div_pow]
        field_simp
    _ ≤ (k : ℝ) ^ k * Real.exp (x ^ s / k) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (x ^ s / k)]
    _ = (k : ℝ) ^ k * Real.exp (x ^ s) := by
        rw [← Real.exp_nat_mul]
        congr 2
        field_simp

theorem osBound_chebyshev : osBound_chebyshev_statement.{u} := by
  intro s hs
  set k : ℕ := ⌈s⁻¹⌉₊ + 1 with hk_def
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hks : 1 ≤ s * k := by
    have h1 : s⁻¹ ≤ (k : ℝ) := by
      rw [hk_def, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil s⁻¹]
    calc (1 : ℝ) = s * s⁻¹ := (mul_inv_cancel₀ hs.ne').symm
      _ ≤ s * k := by gcongr
  have hK : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  refine ⟨2 * (k : ℝ) ^ k, by positivity, fun {Ω} _ P _ X θ hX M hM => ?_⟩
  have hθ : 0 < θ := hX.scale_pos
  set x := M / θ with hx_def
  have hx : 0 < x := div_pos hM hθ
  have hset : {ω | M ≤ X ω} = {ω | θ * x ≤ X ω} := by
    rw [hx_def, mul_div_cancel₀ M hθ.ne']
  rw [hset, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((hX.measureReal_ge_le hx.le).trans ?_)
  have hE : 0 < Real.exp (x ^ s) := Real.exp_pos _
  have hkey := le_pow_mul_exp_rpow hk hks hx
  have hinv : Real.exp (-(x ^ s)) ≤ (k : ℝ) ^ k / x := by
    rw [Real.exp_neg, le_div_iff₀ hx, inv_mul_le_iff₀ hE]
    linarith
  calc 2 * Real.exp (-(x ^ s)) ≤ 2 * ((k : ℝ) ^ k / x) := by gcongr
    _ = 2 * (k : ℝ) ^ k * θ / M := by
        rw [hx_def]
        field_simp

/-! ## The bad event of `K_M` -/

/-- Filled gap: the print deduces tightness in H^{−γ}_loc from the B₁ tail (p. 238)
without naming the compact sets; here K_M = {‖u‖_{H^{−m}(B_{n+1})} ⩽ M2^n(n+1)^m ∀n} and the
union bound over n; the bounds on B_{n+1} are (5.136) on B_R
(`correctorFluctuation_negSobolevBall_statement`). -/
theorem rescaledCorrector_outside : rescaledCorrector_outside_statement d := by
  intro hd Λ hΛ m hm
  obtain ⟨C0, hC0, hB⟩ :=
    correctorFluctuation_negSobolevBall (d := d) hd Λ 1 hΛ one_pos one_lt_two m hm
  obtain ⟨C1, hC1, hch⟩ := osBound_chebyshev.{0} 1 one_pos
  refine ⟨2 * C1 * C0, by positivity, fun P hP S e r M hr hM u hu => ?_⟩
  have := hP.1
  have hR : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose Z _ hZ hZa using fun n : ℕ => hB P hP S e r ((n : ℝ) + 1) hr (hR n) u hu
  have hen : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  set t := 1 + euclideanNorm e with ht_def
  have ht : 0 < t := by linarith
  set c : ℕ → ℝ := fun n => M * 2 ^ n * ((n : ℝ) + 1) ^ m with hc_def
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hsub : {a | ¬ ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) (u a) ≤ ENNReal.ofReal (c n)}
      ≤ᵐ[P] ⋃ n, {a | c n ≤ Z n a} := by
    filter_upwards [ae_all_iff.2 hZa] with a ha
    change a ∈ {a | _} → a ∈ ⋃ n, {a | c n ≤ Z n a}
    intro hbad
    obtain ⟨n, hn⟩ := not_forall.1 hbad
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hc n).le).1
      ((not_le.1 hn).trans_le (ha n))).le
  have hK : 0 ≤ C1 * C0 * t / M := by positivity
  have hn : ∀ n, P {a | c n ≤ Z n a} ≤ ENNReal.ofReal (C1 * C0 * t / M) * 2⁻¹ ^ n := by
    intro n
    refine (hch P (Z n) _ (hZ n) (c n) (hc n)).trans (le_of_eq ?_)
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ m := by positivity
    have hreal : C1 * (C0 * t * ((n : ℝ) + 1) ^ m) / c n = C1 * C0 * t / M * (2⁻¹) ^ n := by
      rw [hc_def, inv_pow]
      field_simp
    rw [hreal, ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc P {a | ¬ ∀ n : ℕ, negSobolevBallNorm m ((n : ℝ) + 1) (u a) ≤ ENNReal.ofReal (c n)}
      ≤ P (⋃ n, {a | c n ≤ Z n a}) := measure_mono_ae hsub
    _ ≤ ∑' n, P {a | c n ≤ Z n a} := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (C1 * C0 * t / M) * 2⁻¹ ^ n := ENNReal.tsum_le_tsum hn
    _ = ENNReal.ofReal (C1 * C0 * t / M) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (2 * C1 * C0 * t / M) := by
        rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end QSH
