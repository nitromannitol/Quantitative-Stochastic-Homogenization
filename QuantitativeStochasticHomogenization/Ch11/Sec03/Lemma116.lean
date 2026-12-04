import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangianScales
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerFlatness
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerVarianceSum
import QuantitativeStochasticHomogenization.Ch11.Sec03.MeanGradientDrift
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerFlatness
import QuantitativeStochasticHomogenization.Ch11.Sec03.TauStarScales

/-!
# Lemma 11.6

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.3, Lemma 11.6, estimates (11.49) and (11.50).
The book omits the proof.

* `lemma_11_6`: for the maximizers `u(·, □ₙ₊₁, D L̄ₙ(p))` the expectation of
  `⨍_{□ₙ₊₁} |u - p·x|²` (after centering) is at most
  `C 3^{2n} ((K + |p|)² 3^{-κn} + Σ_{m ≤ n} 3^{-κ(n-m)} τₘ*(D L̄ₘ(p)))`, and for the minimizers
  `v(·, □ₙ₊₁, p)` the expectation of `⨍_{□ₙ₊₁} |v - p·x|²` obeys the same bound with
  `τₘ(p)` in place of `τₘ*(D L̄ₘ(p))`.

The maximizer estimate combines the flatness estimate for the centered maximizer, with
`q = D L̄ₙ(p)` and `c = p`, with the bound on the variances of the mean gradients (Lemma 11.5
summed over the scales), the bound on the drift of their means to `p` (the mean at scale `n` is
`p`), the rearrangement of the sums over the scales and the comparison of `τₘ*(D L̄ₙ(p))` with
`τₘ*(D L̄ₘ(p))`. The minimizer estimate is (11.50) with the exponent `1`, weakened to `κ ≤ 1`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- For `κ ≤ 1` and `j ≤ n`, `3^j ≤ 3^n 3^{-κ(n - j)}`. -/
private theorem three_pow_le_mul_rpow {κ : ℝ} (hκ : κ ≤ 1) {j n : ℕ} (h : j ≤ n) :
    (3 : ℝ) ^ j ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ (-(κ * ((n : ℝ) - j))) := by
  have hnj : (j : ℝ) ≤ n := Nat.cast_le.2 h
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- The final inequality of the maximizer half, in terms of the quantities involved. -/
private theorem final_estimate {C₁ C₃ Cd CX A a X w T T' R S : ℝ} (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hCd : 0 ≤ Cd) (hCX : 0 ≤ CX) (hX : 0 ≤ X) (hw : 0 ≤ w) (hT' : 0 ≤ T')
    (hone : 1 ≤ X * X * w) (hT : T ≤ CX * T') (hR : R ≤ (A * a) ^ 2)
    (hS : S ≤ 3 / 2 * X * T + C₃ * X * ((A * a) ^ 2 * w + T) + Cd * X * T) :
    C₁ * R + C₁ * X * S ≤
      (C₁ * A ^ 2 + C₁ * C₃ * A ^ 2 + C₁ * (3 / 2 + Cd + C₃) * CX) * (X * X) *
        (a ^ 2 * w + T') := by
  have e1 := mul_le_mul_of_nonneg_left hR hC₁
  have e3 := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ C₁ * X)
  have e4 : C₁ * (A * a) ^ 2 ≤ C₁ * (A * a) ^ 2 * (X * X * w) :=
    le_mul_of_one_le_right (by positivity) hone
  have e5 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ C₁ * (3 / 2 + Cd + C₃) * (X * X))
  have e6 : 0 ≤ (C₁ * A ^ 2 + C₁ * C₃ * A ^ 2) * (X * X) * T' := by positivity
  have e7 : 0 ≤ C₁ * (3 / 2 + Cd + C₃) * CX * (X * X) * (a ^ 2 * w) := by positivity
  nlinarith

/-- The maximizer half of Lemma 11.6. -/
private theorem exists_integral_centeredMeanSq_le_of_isMaximizer [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (n : ℕ) (p : Vec d)
      (u : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, L.IsMaximizer (triadicCube d (n + 1))
          (gradient (coarseLagrangian P (triadicCube d n)) p) (u L) (g L)) →
        Integrable (fun L => centeredMeanSq (triadicCube d (n + 1))
          fun x => u L x - dot p x) P ∧
        ∫ L, centeredMeanSq (triadicCube d (n + 1)) (fun x => u L x - dot p x) ∂P ≤
          C * (3 : ℝ) ^ (2 * n) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
              tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p)) := by
  obtain ⟨κ, hκ0, hκ1, h3⟩ := exists_sum_three_pow_mul_vecVariance_gradient_muStar_le (d := d)
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_centeredMeanSq_sub_dot_le_of_isMaximizer (d := d)
  refine ⟨κ, hκ0, hκ1, fun Λ => ?_⟩
  obtain ⟨C₃, hC₃, h3Λ⟩ := h3 Λ
  obtain ⟨CX, hCX, hX⟩ := exists_sum_tauStar_gradient_coarseLagrangian_le (d := d) hκ0 Λ
  have hM : 0 ≤ (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact inv_nonneg.2 (by linarith)
  set Cd : ℝ := 6 + 2 * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  set A : ℝ := 2 + 2 * Λ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C₁ * A ^ 2 + C₁ * C₃ * A ^ 2 + C₁ * (3 / 2 + Cd + C₃) * CX, by positivity,
    fun K hK P hP n p u g hu => ?_⟩
  obtain ⟨hint, hle⟩ := h1 Λ K (by linarith) P hP n
    (gradient (coarseLagrangian P (triadicCube d n)) p) p u g hu
  refine ⟨hint, hle.trans ?_⟩
  set q := gradient (coarseLagrangian P (triadicCube d n)) p with hq
  set X : ℝ := (3 : ℝ) ^ n with hXdef
  set w : ℝ := (3 : ℝ) ^ (-(κ * n)) with hwdef
  set a : ℝ := K + euclideanNorm p with hadef
  set T : ℝ := ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tauStar P m q
    with hTdef
  set T' : ℝ := ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
    tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) with hT'def
  have hX0 : 0 < X := by positivity
  have hw0 : 0 < w := by positivity
  have hτ : ∀ j, 0 ≤ tauStar P j q := fun j => tauStar_nonneg hP j q
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (hτ m)
  have hT'0 : 0 ≤ T' :=
    Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (tauStar_nonneg hP m _)
  have hnorm := euclideanNorm_gradient_coarseLagrangian_le hP (by linarith : 0 < K) n p
  have hp0 := euclideanNorm_nonneg p
  have hq0 := euclideanNorm_nonneg q
  have hΛ2 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have ha1 : 1 ≤ a := by linarith
  have hKq : K + euclideanNorm q ≤ A * a := by
    rw [hA, hadef]; nlinarith
  have hKqp : K + euclideanNorm q + euclideanNorm p ≤ A * a := by
    rw [hA, hadef]; nlinarith
  -- the three weighted sums
  have hS : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      ∑ j ∈ Finset.Ico k (n + 1), tauStar P j q ≤ 3 / 2 * X * T := by
    refine (sum_three_pow_mul_sum_Ico_le n (fun j => tauStar P j q) hτ).trans ?_
    rw [hTdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_right
      (three_pow_le_mul_rpow hκ1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hτ j)
    rw [pow_succ]
    nlinarith
  have hD : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - p) ≤
      Cd * X * T := by
    refine (sum_three_pow_mul_euclideanSq_integral_gradient_muStar_gradient_coarseLagrangian_sub_le
      hP n p).trans ?_
    change Cd * _ ≤ Cd * X * T
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCd0
    rw [hTdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_right
      (three_pow_le_mul_rpow hκ1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hτ j)
    nlinarith
  have hV := h3Λ K hK P hP n q
  have hsq : (K + euclideanNorm q) ^ 2 ≤ (A * a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hKq 2
  have hV' : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) ≤
        C₃ * X * ((A * a) ^ 2 * w + T) :=
    hV.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
  have hsplit : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      (∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - p)) =
      ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * ∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
      ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
      ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - p) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  have hsq' : (K + euclideanNorm q + euclideanNorm p) ^ 2 ≤ (A * a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hKqp 2
  have hXX : (3 : ℝ) ^ (2 * n) = X * X := by rw [hXdef, ← pow_add]; congr 1; omega
  have hone : 1 ≤ X * X * w := by
    rw [← hXX, hwdef, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    refine Real.one_le_rpow (by norm_num) ?_
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    nlinarith
  rw [hXX]
  exact final_estimate hC₁ hC₃ hCd0 hCX hX0.le hw0.le hT'0 hone (hX K P hP n p) hsq'
    (add_le_add (add_le_add hS hV') hD)

/-- The minimizer half of Lemma 11.6, from (11.50) with the exponent `1`. -/
private theorem exists_integral_setAverage_sq_sub_dot_le_of_isMinimizer_of_le_one [NeZero d]
    {κ : ℝ} (hκ1 : κ ≤ 1) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (n : ℕ) (p : Vec d)
      (v : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d (n + 1)) p (v L) (g L)) →
        Integrable (fun L => ⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) P ∧
        ∫ L, (⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) ∂P ≤
          C * (3 : ℝ) ^ (2 * n) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tau P m p) := by
  obtain ⟨C, hC, h⟩ := exists_integral_setAverage_sq_sub_dot_le_of_isMinimizer (d := d) Λ
  refine ⟨C, hC, fun K hK P hP n p v g hv => ?_⟩
  obtain ⟨hint, hle⟩ := h K hK P hP n p v g hv
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (tau_nonneg hP m p))
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm)))
    nlinarith

/-- **Lemma 11.6**, (11.49) and (11.50): there are `κ(d) > 0` and `C(d, Λ) < ∞` such that, for
every `K ∈ [1, ∞)`, every law `P`, `n ∈ ℕ` and `p ∈ ℝᵈ`, and every choice of the maximizers
`u(·, □_{n+1}, D L̄_n(p))` and the minimizers `v(·, □_{n+1}, p)`,
`E ⨍_{□_{n+1}} |u - p·x|² ≤ C 3^{2n} ((K+|p|)² 3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ*_m(D L̄_m(p)))` and
`E ⨍_{□_{n+1}} |v - p·x|² ≤ C 3^{2n} ((K+|p|)² 3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m(p))`.

Interpretations: (a) in (11.49) `u` is determined only up to an additive constant, so, as in
`lemma_2_15`, `u - p·x` is centered (`centeredMeanSq`); in (11.50) `v - p·x ∈ H¹₀` is unique, no
centering.  (b) The OCR of the book lost the brackets; the factor `C 3^{2n}` is read as multiplying
the whole sum, as in (2.47) and (11.52).  (c) `D L̄_m = gradient (coarseLagrangian P □_m)` is a
genuine derivative, by `differentiable_coarseLagrangian`.
(d) Integrability is added to the conclusion; `[NeZero d]` and `1 ≤ K` as in Lemma 11.5. -/
theorem lemma_11_6 [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (n : ℕ) (p : Vec d),
      (∀ (u : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, L.IsMaximizer (triadicCube d (n + 1))
          (gradient (coarseLagrangian P (triadicCube d n)) p) (u L) (g L)) →
        Integrable (fun L => centeredMeanSq (triadicCube d (n + 1))
          fun x => u L x - dot p x) P ∧
        ∫ L, centeredMeanSq (triadicCube d (n + 1)) (fun x => u L x - dot p x) ∂P ≤
          C * (3 : ℝ) ^ (2 * n) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
              tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p))) ∧
      (∀ (v : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d (n + 1)) p (v L) (g L)) →
        Integrable (fun L => ⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) P ∧
        ∫ L, (⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) ∂P ≤
          C * (3 : ℝ) ^ (2 * n) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tau P m p)) := by
  obtain ⟨κ, hκ0, hκ1, hmax⟩ := exists_integral_centeredMeanSq_le_of_isMaximizer (d := d)
  refine ⟨κ, hκ0, fun Λ => ?_⟩
  obtain ⟨Ca, hCa, ha⟩ := hmax Λ
  obtain ⟨Cb, hCb, hb⟩ :=
    exists_integral_setAverage_sq_sub_dot_le_of_isMinimizer_of_le_one (d := d) hκ1 Λ
  refine ⟨max Ca Cb, le_max_of_le_left hCa, fun K hK P hP n p => ⟨fun u g hu => ?_,
    fun v g hv => ?_⟩⟩
  · obtain ⟨hint, hle⟩ := ha K hK P hP n p u g hu
    refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)⟩
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (by positivity) (tauStar_nonneg hP m _))
  · obtain ⟨hint, hle⟩ := hb K hK P hP n p v g hv
    refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ?_)⟩
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (by positivity) (tau_nonneg hP m p))

end QSH
