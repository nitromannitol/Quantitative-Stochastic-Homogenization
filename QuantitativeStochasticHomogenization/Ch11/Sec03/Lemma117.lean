import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution
import QuantitativeStochasticHomogenization.Ch11.Sec03.CentralSubcube
import QuantitativeStochasticHomogenization.Ch11.Sec03.CubeCaccioppoli
import QuantitativeStochasticHomogenization.Ch11.Sec03.Lemma116
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerScaleBounds
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerSolution
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerFlatness

/-!
# Lemma 11.7

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.3, Lemma 11.7, estimate (11.51):
`E J(□ₙ, p, D L̄ₙ(p)) ≤ C ((K + |p|)² 3^{-κn} + Σ_{m ≤ n} 3^{-κ(n-m)} (τₘ*(D L̄ₘ(p)) + τₘ(p)))`.

By (11.24), `J(□ₙ, p, q)` is at most `Λ/2` times the mean square of the difference of the
gradients of the minimizer `v(·, □ₙ, p)` and the maximizer `u(·, □ₙ, q)`, `q = D L̄ₙ(p)`. The
triangle inequality passes through the gradients of the minimizer and the maximizer on `□ₙ₊₁`. The
gradients of the minimizers (maximizers) on `□ₙ₊₁` and `□ₙ` differ in mean square on `□ₙ` by at
most the subadditivity defect, whose expectation is `τₙ(p)` (`τₙ*(q)`). The gradients of the
minimizer and the maximizer on `□ₙ₊₁` are compared by the Caccioppoli inequality, Lemma 11.1,
in terms of the mean square of `v - u` up to a constant, which Lemma 11.6 bounds.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The average of a pointwise smaller integrable function is smaller. -/
private theorem average_le_average {μ : Measure (Vec d)} [IsFiniteMeasure μ] {f g : Vec d → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, f x ≤ g x) :
    ⨍ x, f x ∂μ ≤ ⨍ x, g x ∂μ := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg h) (inv_nonneg.mpr measureReal_nonneg)

/-- The mean square of a difference of three gradients, split by the triangle inequality. -/
private theorem average_euclideanSq_sub_le_three {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {a b c e : Vec d → Vec d} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ)
    (he : MemLp e 2 μ) :
    ⨍ x, euclideanSq (a x - e x) ∂μ ≤ 3 * (⨍ x, euclideanSq (b x - a x) ∂μ +
      ⨍ x, euclideanSq (b x - c x) ∂μ + ⨍ x, euclideanSq (c x - e x) ∂μ) := by
  have hab : Integrable (fun x => euclideanSq (b x - a x)) μ :=
    integrable_euclideanSq_of_memLp (hb.sub ha)
  have hbc : Integrable (fun x => euclideanSq (b x - c x)) μ :=
    integrable_euclideanSq_of_memLp (hb.sub hc)
  have hce : Integrable (fun x => euclideanSq (c x - e x)) μ :=
    integrable_euclideanSq_of_memLp (hc.sub he)
  have hae : Integrable (fun x => euclideanSq (a x - e x)) μ :=
    integrable_euclideanSq_of_memLp (ha.sub he)
  rw [← average_fun_add hab hbc, ← average_fun_add (hab.fun_add hbc) hce, ← average_const_mul]
  refine average_le_average hae (((hab.fun_add hbc).fun_add hce).const_mul 3) fun x => ?_
  have := euclideanSq_add_add_le (a x - b x) (b x - c x) (c x - e x)
  rw [euclideanSq_sub_comm (a x) (b x)] at this
  simpa using this

/-- The mean square of `a - (b - ⨍ b)` is at most twice the sum of those of `a` and `b - ⨍ b`. -/
private theorem average_sq_sub_le {μ : Measure (Vec d)} [IsFiniteMeasure μ] {a b : Vec d → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ⨍ x, (a x - (b x - ⨍ y, b y ∂μ)) ^ 2 ∂μ ≤
      2 * ⨍ x, a x ^ 2 ∂μ + 2 * ⨍ x, (b x - ⨍ y, b y ∂μ) ^ 2 ∂μ := by
  have hb' : MemLp (fun x => b x - ⨍ y, b y ∂μ) 2 μ := hb.sub (memLp_const _)
  have h1 := ha.integrable_sq
  have h2 := hb'.integrable_sq
  have h3 := (ha.sub hb').integrable_sq
  rw [← average_const_mul, ← average_const_mul, ← average_fun_add (h1.const_mul 2)
    (h2.const_mul 2)]
  refine average_le_average h3 ((h1.const_mul 2).fun_add (h2.const_mul 2)) fun x => ?_
  nlinarith [sq_nonneg (a x + (b x - ⨍ y, b y ∂μ))]

/-- The central subcube `□ₙ` lies in `□ₙ₊₁`. -/
private theorem triadicCube_subset_succ (n : ℕ) : triadicCube d n ⊆ triadicCube d (n + 1) := by
  rw [← partitionCube_one_const_one n]
  exact partitionCube_subset n 1 _

/-- **The deterministic bound of the proof of Lemma 11.7**: `J(□ₙ, p, q)` is bounded by the
subadditivity defects of `μ` and `μ*` and the mean squares of `v - p·x` and `u - p·x` on `□ₙ₊₁`,
for the minimizers `v, v'` and the maximizers `u, u'` on `□ₙ₊₁` and `□ₙ`. -/
private theorem exists_dualityDefect_le (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℝ) (L : Lagrangian d Λ K) (n : ℕ) (p q : Vec d)
      (v v' u u' : Vec d → ℝ) (h h' g g' : Vec d → Vec d),
      L.IsMinimizer (triadicCube d (n + 1)) p v h → L.IsMinimizer (triadicCube d n) p v' h' →
      L.IsMaximizer (triadicCube d (n + 1)) q u g → L.IsMaximizer (triadicCube d n) q u' g' →
      L.dualityDefect (triadicCube d n) p q ≤ 3 * Λ / 2 * (2 * 3 ^ d) *
          ((((3 : ℝ) ^ 1) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ 1),
            L.mu (partitionCube n 1 z) p - L.mu (triadicCube d (n + 1)) p) +
        3 * Λ / 2 * (2 * 3 ^ d) *
          ((((3 : ℝ) ^ 1) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ 1),
            L.muStar (partitionCube n 1 z) q - L.muStar (triadicCube d (n + 1)) q) +
        3 * Λ / 2 * (C * (((3 : ℝ) ^ n) ^ 2)⁻¹ * 2) *
          (⨍ x in triadicCube d (n + 1), (v x - dot p x) ^ 2) +
        3 * Λ / 2 * (C * (((3 : ℝ) ^ n) ^ 2)⁻¹ * 2) *
          centeredMeanSq (triadicCube d (n + 1)) fun x => u x - dot p x := by
  obtain ⟨C, hC0, hC⟩ := exists_setAverage_euclideanSq_sub_le_of_isSolution (d := d) hΛ
  refine ⟨C, hC0, fun K L n p q v v' u u' h h' g g' hv hv' hu hu' => ?_⟩
  have hb := isBounded_triadicCube (d := d) (n + 1)
  have hb' := isBounded_triadicCube (d := d) n
  have h0 := volume_triadicCube_ne_zero d (n + 1)
  have h0' := volume_triadicCube_ne_zero d n
  have : IsFiniteMeasure (volume.restrict (triadicCube d n)) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d n)
  have : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (n + 1))
  have hJ := Lagrangian.dualityDefect_le_of_isMinimizer_of_isMaximizer hb' h0' hv' hu'
  have hres := Measure.restrict_mono (triadicCube_subset_succ (d := d) n) (le_refl volume)
  have hvH := hv.h1 hb
  have huH := hu.1
  have hmem : MemLp (fun x => v x - dot p x) 2 (volume.restrict (triadicCube d (n + 1))) :=
    hv.1.h1.1
  have hmem' : MemLp (fun x => u x - dot p x) 2 (volume.restrict (triadicCube d (n + 1))) :=
    (huH.sub (H1.linear hb p)).1
  have h3 := average_euclideanSq_sub_le_three (hv'.h1 hb').2.1 (hvH.2.1.mono_measure hres)
    (huH.2.1.mono_measure hres) hu'.1.2.1
  have e1 := hv.setAverage_euclideanSq_sub_le n hv'
  have e3 := hu.setAverage_euclideanSq_sub_le n hu'
  have e2 := hC K L n v u h g (-⨍ y in triadicCube d (n + 1), (u y - dot p y)) hvH huH
    (hv.isSolution hb h0) (hu.isSolution hb h0)
  have e4 := average_sq_sub_le hmem hmem'
  have hpt : ∀ x, v x - u x - -⨍ y in triadicCube d (n + 1), (u y - dot p y) =
      (v x - dot p x) - ((u x - dot p x) - ⨍ y in triadicCube d (n + 1), (u y - dot p y)) :=
    fun x => by ring
  have e5 : ⨍ x in triadicCube d n, euclideanSq (h x - g x) ≤
      C * (((3 : ℝ) ^ n) ^ 2)⁻¹ * (2 * (⨍ x in triadicCube d (n + 1), (v x - dot p x) ^ 2) +
        2 * centeredMeanSq (triadicCube d (n + 1)) fun x => u x - dot p x) := by
    refine e2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [hpt]
    exact e4
  have hsum := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add e1 e5) e3) (by norm_num : (0 : ℝ) ≤ 3))) (by linarith : 0 ≤ Λ / 2)
  linarith

/-- The integral of a linear combination of four integrable functions. -/
private theorem integral_add_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (c₁ c₃ : ℝ) (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    ∫ ω, (c₁ * f₁ ω + c₁ * f₂ ω + c₃ * f₃ ω + c₃ * f₄ ω) ∂P =
      c₁ * ∫ ω, f₁ ω ∂P + c₁ * ∫ ω, f₂ ω ∂P + c₃ * ∫ ω, f₃ ω ∂P + c₃ * ∫ ω, f₄ ω ∂P := by
  rw [integral_add (((h₁.const_mul c₁).fun_add (h₂.const_mul c₁)).fun_add (h₃.const_mul c₃))
      (h₄.const_mul c₃),
    integral_add ((h₁.const_mul c₁).fun_add (h₂.const_mul c₁)) (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₁), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- The final inequality of Lemma 11.7, in terms of the quantities involved. -/
private theorem final_bound {Λ Cc C₆ D T T' X Sv Su IA IB w W : ℝ} (hΛ : 0 ≤ Λ) (hCc : 0 ≤ Cc)
    (hC₆ : 0 ≤ C₆) (hD : 0 ≤ D) (hX : 0 ≤ X) (hw : 0 ≤ w) (hSv : 0 ≤ Sv) (hSu : 0 ≤ Su)
    (hT : T ≤ Sv) (hT' : T' ≤ Su) (hwW : w * W = 1) (hIA : IA ≤ C₆ * W * (X + Sv))
    (hIB : IB ≤ C₆ * W * (X + Su)) :
    3 * Λ / 2 * (2 * D) * T + 3 * Λ / 2 * (2 * D) * T' + 3 * Λ / 2 * (Cc * w * 2) * IA +
      3 * Λ / 2 * (Cc * w * 2) * IB ≤
    3 * Λ / 2 * (2 * D + 4 * Cc * C₆) * (X + (Su + Sv)) := by
  have hc : 0 ≤ 3 * Λ / 2 * (Cc * w * 2) := by positivity
  have hd : 0 ≤ 3 * Λ / 2 * (2 * D) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hIA hc
  have e2 := mul_le_mul_of_nonneg_left hIB hc
  have e3 := mul_le_mul_of_nonneg_left hT hd
  have e4 := mul_le_mul_of_nonneg_left hT' hd
  have e5 : 3 * Λ / 2 * (Cc * w * 2) * (C₆ * W * (X + Sv)) = 3 * Λ * Cc * C₆ * (X + Sv) := by
    calc _ = 3 * Λ * Cc * C₆ * (X + Sv) * (w * W) := by ring
      _ = _ := by rw [hwW, mul_one]
  have e6 : 3 * Λ / 2 * (Cc * w * 2) * (C₆ * W * (X + Su)) = 3 * Λ * Cc * C₆ * (X + Su) := by
    calc _ = 3 * Λ * Cc * C₆ * (X + Su) * (w * W) := by ring
      _ = _ := by rw [hwW, mul_one]
  have e7 : 0 ≤ Λ * D * X := by positivity
  have e8 : 0 ≤ Λ * Cc * C₆ * (Sv + Su) := by positivity
  nlinarith

/-- There is no law of Lagrangians if `Λ < 1` and `d ≥ 1`. -/
private theorem one_le_of_law [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) : 1 ≤ Λ := by
  have := hP.1
  obtain ⟨L⟩ := nonempty_of_isProbabilityMeasure P
  exact L.one_le_of_pos (Nat.pos_of_neZero d)

/-- **Lemma 11.7**, (11.51): there are `κ(d) > 0` and `C(d, Λ) < ∞` such that, for every
`K ∈ [1, ∞)`, every law `P`, `p ∈ ℝᵈ` and `n ∈ ℕ`, `J(□_n, p, D L̄_n(p))` is integrable and
`E J(□_n, p, D L̄_n(p)) ≤ C ((K+|p|)² 3^{-κn}
  + Σ_{m=0}^n 3^{-κ(n-m)} (τ*_m(D L̄_m(p)) + τ_m(p)))`.
Departures as in Lemmas 11.5 and 11.6 (integrability added; `[NeZero d]`; `1 ≤ K`; `D L̄_m` is
`gradient`). -/
theorem lemma_11_7 [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (p : Vec d) (n : ℕ),
        Integrable (fun L => L.dualityDefect (triadicCube d n) p
          (gradient (coarseLagrangian P (triadicCube d n)) p)) P ∧
        ∫ L, L.dualityDefect (triadicCube d n) p
            (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P ≤
          C * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
              (tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) +
                tau P m p)) := by
  obtain ⟨κ, hκ, h6⟩ := lemma_11_6 (d := d)
  refine ⟨κ, hκ, fun Λ => ?_⟩
  by_cases hΛ : 1 ≤ Λ
  swap
  · exact ⟨0, le_rfl, fun K _ P hP => absurd (one_le_of_law hP) hΛ⟩
  obtain ⟨C₆, hC₆, h6Λ⟩ := h6 Λ
  obtain ⟨Cc, hCc, hL⟩ := exists_dualityDefect_le (d := d) hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨3 * Λ / 2 * (2 * 3 ^ d + 4 * Cc * C₆), by positivity, fun K hK P hP p n => ?_⟩
  set q := gradient (coarseLagrangian P (triadicCube d n)) p
  choose v h hv using fun L : Lagrangian d Λ K => L.exists_isMinimizer
    (isBounded_triadicCube (d := d) (n + 1)) (volume_triadicCube_ne_zero d (n + 1)) p
  choose v' h' hv' using fun L : Lagrangian d Λ K => L.exists_isMinimizer
    (isBounded_triadicCube (d := d) n) (volume_triadicCube_ne_zero d n) p
  choose u g hu using fun L : Lagrangian d Λ K => L.exists_isMaximizer
    (isOpen_triadicCube (n + 1)) (isBounded_triadicCube (d := d) (n + 1))
    (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)) q
  choose u' g' hu' using fun L : Lagrangian d Λ K => L.exists_isMaximizer
    (isOpen_triadicCube n) (isBounded_triadicCube (d := d) n)
    (convex_triadicCube n) (triadicCube_nonempty n) q
  obtain ⟨hIu, hEu⟩ := (h6Λ K hK P hP n p).1 u g hu
  obtain ⟨hIv, hEv⟩ := (h6Λ K hK P hP n p).2 v h hv
  obtain ⟨hIσ, hEσ⟩ := integral_sum_muStar_partitionCube_sub hP n 1 q
  obtain ⟨hIμ, hEμ⟩ := integral_sum_mu_partitionCube_sub hP n 1 p
  rw [Nat.Ico_succ_singleton] at hEσ hEμ
  rw [Finset.sum_singleton] at hEσ hEμ
  have := hP.1
  have hJint : Integrable (fun L : Lagrangian d Λ K =>
      L.dualityDefect (triadicCube d n) p q) P :=
    ((integrable_mu_triadicCube hP n p).add (integrable_muStar_triadicCube hP n q)).sub
      (integrable_const _)
  have hmono := integral_mono hJint ((((hIμ.const_mul _).fun_add (hIσ.const_mul _)).fun_add
    (hIv.const_mul _)).fun_add (hIu.const_mul _)) fun L =>
      hL K L n p q (v L) (v' L) (u L) (u' L) (h L) (h' L) (g L) (g' L) (hv L) (hv' L) (hu L)
        (hu' L)
  rw [integral_add_four _ _ hIμ hIσ hIv hIu, hEμ, hEσ] at hmono
  refine ⟨hJint, hmono.trans ?_⟩
  have hw : (((3 : ℝ) ^ n) ^ 2)⁻¹ * (3 : ℝ) ^ (2 * n) = 1 := by
    have : ((3 : ℝ) ^ n) ^ 2 = (3 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    rw [this]
    exact inv_mul_cancel₀ (by positivity)
  have hτ : ∀ m : ℕ, 0 ≤ (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) := fun m => by positivity
  have hSv : tau P n p ≤ ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      tau P m p := by
    simpa using Finset.single_le_sum (f := fun m : ℕ => (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      tau P m p) (fun m _ => mul_nonneg (hτ m) (tau_nonneg hP m p))
      (Finset.self_mem_range_succ n)
  have hSu : tauStar P n q ≤ ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) := by
    simpa using Finset.single_le_sum (f := fun m : ℕ => (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p))
      (fun m _ => mul_nonneg (hτ m) (tauStar_nonneg hP m _)) (Finset.self_mem_range_succ n)
  have hS : ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      (tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) + tau P m p) =
      ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
        tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) +
      ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tau P m p := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hS]
  exact final_bound (D := (3 : ℝ) ^ d) hΛ0 hCc hC₆ (by positivity) (by positivity) (by positivity)
    (Finset.sum_nonneg fun m _ => mul_nonneg (hτ m) (tau_nonneg hP m p))
    (Finset.sum_nonneg fun m _ => mul_nonneg (hτ m) (tauStar_nonneg hP m _)) hSv hSu hw hEv hEu

end QSH
