import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Random

/-!
# Section 8.5: (8.53) of Theorem 8.15, the mixed derivative

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5: (8.53) (AKM.txt 20034-20046) and its proof (AKM.txt 20134-20181).

The printed route, at the exact time `t` (statement `theorem_8_15_statement`, third conjunct):
1. (20134-20136) for almost every `x'` and every `i`, `(y, τ) ↦ ∂_{x_i}P(τ, x', y)` solves the
   equation, with gradient `DDP τ x' · i` (the third field of `IsParabolicGreenRegular`);
2. (20136-20148) Theorem 8.7 with Remark 8.8 in the variable `y` gives
   `‖∇_y ∂_{x_i}P(t, x', ·)‖_{L̲²(B_{r'}(y))} ≤ C t^{-1/2} ‖∂_{x_i}P(·, x', ·)‖_{L̲²(Q)}` on a cylinder
   `Q` of size `√t` about `(t, y)`: the hypothesis `SolutionSliceBound`, the form for a general
   solution of p30m5's slice bounds (small radii by Remark 8.8 and M3, the exact time by M4, the
   radii near `√t` by the covering of erratum 8.5-c (ii));
3. (20150-20179) average over `x' ∈ B_r(x)`, exchange the integrals (Fubini) and apply (8.51) at
   each time `τ` of `Q` (`bracket_le`);
4. (20181) sum over `i` (`fiber_bound`: the Frobenius norm is the sum of the rows).

ROUTE DEVIATION (erratum 8.5-c (ii)) (AKM 20136-20150 vs 20034-20046): the printed display covers
only `r ≤ ½√(t−s)`, while (8.53) claims `r ∈ [X(x), √t]`; (8.51) at time `τ` needs `r ≤ √τ`, and
the times of `Q` go below `t`. For `√τ < r ≤ √t` the ball `B_r(x)` is covered by `(16(d+1))^d`
balls of radius `√t/8` (`ball_subset_iUnion_cover`), on each of which the deterministic
large-radius bound (`GreenSliceLargeBound`, erratum 8.5-c (ii)) holds at time `τ`; the shifts of
centre, of `y'` and of time are absorbed by an exponent `β ∈ (α, α₁)` (`gauss_shift`,
`green_factor_le`).

The exchange of integrals needs `∇ₓP` jointly measurable in `(x', y', τ)` and `DDP t` jointly
measurable in `(x', y')` (`GreenDerivMeasurable`, the two measurability hypotheses of
`theorem_8_15_statement`, ruled 10 Dec). The result here is `mixed_bound`, at one coefficient
field; the statements with the constant chosen first (`theorem_8_15_mixed_of_parts`,
`theorem_8_15_of_parts`) are in `Theorem815.lean`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Theorem815Mixed

open Theorem815Random

variable {d : ℕ}

/-! ## The hypotheses -/

/-- The space-time cylinder `B_{2√t}(y) × (t/2, (1+ε)t)` about `(t, y)` on which the slice bound of
step 2 is stated. -/
def sliceCylinder (y : Vec d) (t ε : ℝ) : Set (Vec d × ℝ) :=
  ball y (2 * Real.sqrt t) ×ˢ Ioo (t / 2) ((1 + ε) * t)

/-- **Step 2 of the proof of (8.53)** (AKM 20136-20148, Theorem 8.7 with Remark 8.8): for a solution
`v` of the equation in `(0, ∞) × ℝ^d` with weak gradient `Dv` at every time, at a centre `y` above
the scale `X` and at the exact time `t`, for every `r' ∈ [X(y), √t]`,
`‖Dv(·, t)‖_{L̲²(B_{r'}(y))} ≤ C₂ t^{-1/2} ‖v‖_{L̲²(B_{2√t}(y) × (t/2, (1+ε)t))}`. This is the
form for a general solution of p30m5's `green_slice_small` and `green_slice_large` (with an `L²` right side
instead of (8.47)); the exact time uses M4 with the weak continuity of `H¹_par` in time. -/
def SolutionSliceBound : Prop :=
  ∀ (d : ℕ) (Λ CL ε : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < CL → 0 < ε → ε ≤ 1 →
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a : CoefficientField d Λ) (X : Vec d → ℝ) (v : Vec d × ℝ → ℝ)
    (Dv : Vec d × ℝ → Vec d),
    (∀ z, 1 ≤ X z) → ParabolicLipschitzEstimateAbove a X CL →
    IsHalfSpaceParabolicSolution a v Dv →
    (∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ))) →
    ∀ (y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
      ∀ r' : ℝ, X y ≤ r' → r' ≤ Real.sqrt t →
        setMeanLpNorm volume (ball y r') 2 (fun y' => euclideanNorm (Dv (y', t))) ≤
          ENNReal.ofReal (C₂ / Real.sqrt t) * spaceTimeMeanLpNorm (sliceCylinder y t ε) 2 v

/-- **Joint measurability of the derivatives of the Green function**:
`(x', (y', τ)) ↦ ∇ₓP(τ, x', y')` and `(x', y') ↦ ∇ₓ∇_yP(t, x', y')` are measurable. Used for the exchange of integrals in step 3
(AKM 20158-20168) and for the `MemLp` part of (8.53); not part of `IsParabolicGreenRegular`. -/
def GreenDerivMeasurable (DxP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) :
    Prop :=
  (∀ i : Fin d, Measurable fun p : Vec d × (Vec d × ℝ) => DxP p.2.2 p.1 p.2.1 i) ∧
  ∀ (t : ℝ) (i j : Fin d), Measurable fun q : Vec d × Vec d => DDP t q.1 q.2 i j

/-! ## Euclidean facts -/

theorem euclideanSq_nonneg' (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem euclideanSq_eq_sq (v : Vec d) : euclideanSq v = euclideanNorm v ^ 2 :=
  (Real.sq_sqrt (euclideanSq_nonneg' v)).symm

theorem euclideanNorm_nonneg' (v : Vec d) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

theorem euclideanNorm_zero' : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

theorem euclideanNorm_add_le' (u v : Vec d) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v := by
  have hu := euclideanSq_nonneg' u
  have he : euclideanSq (u + v) = euclideanSq u + 2 * dot u v + euclideanSq v := by
    simp only [euclideanSq, dot, Pi.add_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : dot u v ^ 2 ≤ euclideanSq u * euclideanSq v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simpa only [euclideanSq, dot, sq] using h
  have hd : dot u v ≤ euclideanNorm u * euclideanNorm v :=
    calc dot u v ≤ |dot u v| := le_abs_self _
      _ = Real.sqrt (dot u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (euclideanSq u * euclideanSq v) := Real.sqrt_le_sqrt hcs
      _ = euclideanNorm u * euclideanNorm v := Real.sqrt_mul hu _
  have hsq : euclideanSq (u + v) ≤ (euclideanNorm u + euclideanNorm v) ^ 2 := by
    rw [he, add_sq, ← euclideanSq_eq_sq, ← euclideanSq_eq_sq]
    linarith
  calc euclideanNorm (u + v) = Real.sqrt (euclideanSq (u + v)) := rfl
    _ ≤ Real.sqrt ((euclideanNorm u + euclideanNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclideanNorm u + euclideanNorm v :=
        Real.sqrt_sq (add_nonneg (euclideanNorm_nonneg' u) (euclideanNorm_nonneg' v))

theorem coord_abs_le (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  rw [euclideanNorm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

theorem euclideanNorm_le_of_coord {v : Vec d} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    euclideanNorm v ≤ Real.sqrt d * s := by
  have hle : euclideanSq v ≤ d * s ^ 2 := by
    unfold euclideanSq dot
    calc ∑ i, v i * v i ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = d * s ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * s ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt d * s := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs]

/-! ## Shifts of the Gaussian factor -/

/-- The scalar shift: if `A ≤ B + D√t`, `τ ≤ (1+ε)t` and `α(1+ε)² ≤ β`, then
`exp(-βB²/(4τ)) ≤ exp(β(1+1/ε)D²/4) exp(-αA²/(4t))`. -/
theorem gauss_shift {α β ε t τ A B D : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hαβ : α * (1 + ε) ^ 2 ≤ β) (ht : 0 < t) (hτ0 : 0 < τ) (hτ : τ ≤ (1 + ε) * t)
    (hA : 0 ≤ A) (hAB : A ≤ B + D * Real.sqrt t) :
    Real.exp (-(β * B ^ 2) / (4 * τ)) ≤
      Real.exp (β * (1 + 1 / ε) * D ^ 2 / 4) * Real.exp (-(α * A ^ 2) / (4 * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : A ^ 2 ≤ (1 + ε) * B ^ 2 + (1 + 1 / ε) * (D ^ 2 * t) := by
    have hsq : A ^ 2 ≤ (B + D * Real.sqrt t) ^ 2 := pow_le_pow_left₀ hA hAB 2
    have hpos : 0 ≤ (ε * B - D * Real.sqrt t) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have e : (1 + ε) * B ^ 2 + (1 + 1 / ε) * (D ^ 2 * Real.sqrt t ^ 2) -
        (B + D * Real.sqrt t) ^ 2 = (ε * B - D * Real.sqrt t) ^ 2 / ε := by
      field_simp
      ring
    rw [hs] at e
    linarith
  have hαβ' : α ≤ β := by nlinarith [sq_nonneg ε]
  have h1e : 0 ≤ 1 + 1 / ε := by have := one_div_pos.2 hε; linarith
  have h2 : α * A ^ 2 / (4 * t) ≤ α * (1 + ε) * B ^ 2 / (4 * t) + α * (1 + 1 / ε) * D ^ 2 / 4 := by
    calc α * A ^ 2 / (4 * t) ≤ α * ((1 + ε) * B ^ 2 + (1 + 1 / ε) * (D ^ 2 * t)) / (4 * t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hα) (by positivity)
      _ = _ := by field_simp
  have h3 : α * (1 + ε) * B ^ 2 / (4 * t) ≤ β * B ^ 2 / (4 * τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : α * (1 + ε) * B ^ 2 * (4 * τ) ≤ α * (1 + ε) * B ^ 2 * (4 * ((1 + ε) * t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : α * (1 + ε) ^ 2 * (4 * B ^ 2 * t) ≤ β * (4 * B ^ 2 * t) :=
      mul_le_mul_of_nonneg_right hαβ (by positivity)
    calc α * (1 + ε) * B ^ 2 * (4 * τ) ≤ α * (1 + ε) * B ^ 2 * (4 * ((1 + ε) * t)) := e1
      _ = α * (1 + ε) ^ 2 * (4 * B ^ 2 * t) := by ring
      _ ≤ β * (4 * B ^ 2 * t) := e2
      _ = β * B ^ 2 * (4 * t) := by ring
  have h4 : α * (1 + 1 / ε) * D ^ 2 / 4 ≤ β * (1 + 1 / ε) * D ^ 2 / 4 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ' h1e) (sq_nonneg D))
      (by norm_num)
  rw [neg_div, neg_div]
  linarith

/-- `τ^{-d/2-1/2} ≤ 2^{d/2+1/2} t^{-d/2-1/2}` for `τ > t/2`. -/
theorem rpow_le_of_half {t τ : ℝ} (ht : 0 < t) (hτ : t / 2 < τ) :
    τ ^ (-(d : ℝ) / 2 - 1 / 2) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * t ^ (-(d : ℝ) / 2 - 1 / 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : τ ^ (-(d : ℝ) / 2 - 1 / 2) ≤ (t / 2) ^ (-(d : ℝ) / 2 - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hτ.le (by linarith)
  have h2 : (t / 2) ^ (-(d : ℝ) / 2 - 1 / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * t ^ (-(d : ℝ) / 2 - 1 / 2) := by
    rw [Real.div_rpow ht.le (by norm_num),
      show -(d : ℝ) / 2 - 1 / 2 = -((d : ℝ) / 2 + 1 / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  rw [← h2]
  exact h1

/-- The constant of the shifts: `2^{d/2+1/2} exp(β(1+1/ε)(√d+2)²/4)`. -/
def greenShift (d : ℕ) (β ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Real.exp (β * (1 + 1 / ε) * (Real.sqrt d + 2) ^ 2 / 4)

theorem greenShift_nonneg (d : ℕ) (β ε : ℝ) : 0 ≤ greenShift d β ε :=
  mul_nonneg (by positivity) (Real.exp_pos _).le

/-- **The shifts of step 3**: a centre `c` with `|x - c| ≤ √d √t`, a point `y' ∈ B_{2√t}(y)` and a
time `τ ∈ (t/2, (1+ε)t)`. -/
theorem green_factor_le {α β ε t τ : ℝ} {x y c y' : Vec d} (hα : 0 ≤ α) (hε : 0 < ε)
    (hαβ : α * (1 + ε) ^ 2 ≤ β) (ht : 0 < t) (hτ1 : t / 2 < τ) (hτ2 : τ < (1 + ε) * t)
    (hc : euclideanNorm (x - c) ≤ Real.sqrt d * Real.sqrt t)
    (hy : euclideanNorm (y' - y) < 2 * Real.sqrt t) :
    τ ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(β * euclideanSq (c - y')) / (4 * τ)) ≤
      greenShift d β ε * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := by
  have hτ0 : 0 < τ := by linarith
  have hA : euclideanNorm (x - y) ≤
      euclideanNorm (c - y') + (Real.sqrt d + 2) * Real.sqrt t := by
    have e : (x - c) + ((c - y') + (y' - y)) = x - y := by abel
    have h1 := euclideanNorm_add_le' (x - c) ((c - y') + (y' - y))
    have h2 := euclideanNorm_add_le' (c - y') (y' - y)
    rw [e] at h1
    linarith
  have hg := gauss_shift hα hε hαβ ht hτ0 hτ2.le (euclideanNorm_nonneg' _) hA
  have hp := rpow_le_of_half (d := d) ht hτ1
  rw [euclideanSq_eq_sq, euclideanSq_eq_sq]
  calc τ ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(β * euclideanNorm (c - y') ^ 2) / (4 * τ))
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * t ^ (-(d : ℝ) / 2 - 1 / 2)) *
          (Real.exp (β * (1 + 1 / ε) * (Real.sqrt d + 2) ^ 2 / 4) *
            Real.exp (-(α * euclideanNorm (x - y) ^ 2) / (4 * t))) :=
        mul_le_mul hp hg (Real.exp_pos _).le
          (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _))
    _ = _ := by unfold greenShift; ring

/-! ## Covering a ball by small balls -/

/-- The centres `x - R + (2R/M) k`, `k ∈ {0, …, M-1}^d`, of the cover of `B_R(x)`. -/
def coverCentre (x : Vec d) (R : ℝ) (M : ℕ) (k : Fin d → Fin M) : Vec d :=
  fun i => x i - R + 2 * R / M * ((k i : ℕ) : ℝ)

theorem coverCentre_dist (x : Vec d) {R : ℝ} {M : ℕ} (hR : 0 ≤ R) (k : Fin d → Fin M) :
    euclideanNorm (x - coverCentre x R M k) ≤ Real.sqrt d * R := by
  apply euclideanNorm_le_of_coord hR
  intro i
  simp only [Pi.sub_apply, coverCentre]
  have hk : ((k i : ℕ) : ℝ) < M := by exact_mod_cast (k i).isLt
  have hk0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) < M := lt_of_le_of_lt hk0 hk
  have h1 : 2 * R / M * ((k i : ℕ) : ℝ) ≤ 2 * R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    nlinarith
  have h2 : 0 ≤ 2 * R / M * ((k i : ℕ) : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) hM.le) hk0
  rw [abs_le]
  constructor <;> linarith

/-- **The cover** (filled gap of step 3): if `2R√d < Mρ`, the `M^d` balls `B_ρ(c_k)` cover
`B_R(x)`. -/
theorem ball_subset_iUnion_cover (x : Vec d) {R ρ : ℝ} {M : ℕ} (hR : 0 < R) (hM : 0 < M)
    (h : 2 * R * Real.sqrt d < M * ρ) :
    ball x R ⊆ ⋃ k : Fin d → Fin M, ball (coverCentre x R M k) ρ := by
  intro z hz
  have hz' : euclideanNorm (z - x) < R := hz
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * R / M := ⟨_, rfl⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs0 : 0 < s := by rw [hs]; positivity
  have hMs : (M : ℝ) * s = 2 * R := by rw [hs]; field_simp
  have hw : ∀ i, 0 ≤ (z i - x i + R) / s ∧ (z i - x i + R) / s < M := fun i => by
    have h1 := coord_abs_le (z - x) i
    simp only [Pi.sub_apply] at h1
    have h3 := abs_lt.1 (lt_of_le_of_lt h1 hz')
    constructor
    · exact div_nonneg (by linarith [h3.1]) hs0.le
    · rw [div_lt_iff₀ hs0]
      linarith [h3.2]
  refine Set.mem_iUnion.2 ⟨fun i => ⟨⌊(z i - x i + R) / s⌋₊, (Nat.floor_lt (hw i).1).2 (hw i).2⟩,
    ?_⟩
  show euclideanNorm (z - coverCentre x R M _) < ρ
  have hcoord : ∀ i, |(z - coverCentre x R M
      (fun i => ⟨⌊(z i - x i + R) / s⌋₊, (Nat.floor_lt (hw i).1).2 (hw i).2⟩)) i| ≤ s := by
    intro i
    have hfl := Nat.floor_le (hw i).1
    have hlt := Nat.lt_floor_add_one ((z i - x i + R) / s)
    simp only [Pi.sub_apply, coverCentre]
    rw [← hs]
    have e1 : s * (⌊(z i - x i + R) / s⌋₊ : ℝ) ≤ z i - x i + R :=
      calc s * (⌊(z i - x i + R) / s⌋₊ : ℝ) ≤ s * ((z i - x i + R) / s) :=
            mul_le_mul_of_nonneg_left hfl hs0.le
        _ = z i - x i + R := by field_simp
    have e2 : z i - x i + R < s * ((⌊(z i - x i + R) / s⌋₊ : ℝ) + 1) :=
      calc z i - x i + R = s * ((z i - x i + R) / s) := by field_simp
        _ < _ := mul_lt_mul_of_pos_left hlt hs0
    rw [abs_le]
    constructor <;> nlinarith
  calc euclideanNorm _ ≤ Real.sqrt d * s := euclideanNorm_le_of_coord hs0.le hcoord
    _ < ρ := by
      rw [hs, mul_div_assoc', div_lt_iff₀ hM']
      linarith

theorem lintegral_ball_le_sum (f : Vec d → ℝ≥0∞) (x : Vec d) {R ρ : ℝ} {M : ℕ} (hR : 0 < R)
    (hM : 0 < M) (h : 2 * R * Real.sqrt d < M * ρ) :
    ∫⁻ z in ball x R, f z ≤ ∑ k : Fin d → Fin M, ∫⁻ z in ball (coverCentre x R M k) ρ, f z :=
  calc ∫⁻ z in ball x R, f z
      ≤ ∫⁻ z in ⋃ k : Fin d → Fin M, ball (coverCentre x R M k) ρ, f z :=
        lintegral_mono_set (ball_subset_iUnion_cover x hR hM h)
    _ ≤ ∑' k : Fin d → Fin M, ∫⁻ z in ball (coverCentre x R M k) ρ, f z :=
        lintegral_iUnion_le _ _
    _ = _ := tsum_fintype _

/-! ## Normalized integrals -/

/-- The mean `|U|⁻¹ ∫_U f` of a function with values in `[0, ∞]`. -/
def avg {α : Type*} [MeasureSpace α] (U : Set α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (volume U)⁻¹ * ∫⁻ z in U, f z

theorem inv_mul_self_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases ht : a = ⊤
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

theorem avg_le_const {α : Type*} [MeasureSpace α] {U : Set α} (hU : MeasurableSet U)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z ∈ U, f z ≤ c) : avg U f ≤ c := by
  unfold avg
  have h1 : ∫⁻ z in U, f z ≤ ∫⁻ _ in U, c := setLIntegral_mono' hU h
  rw [setLIntegral_const] at h1
  calc (volume U)⁻¹ * ∫⁻ z in U, f z ≤ (volume U)⁻¹ * (c * volume U) :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = c * ((volume U)⁻¹ * volume U) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (inv_mul_self_le_one _) zero_le
    _ = c := mul_one c

theorem avg_mono_ae {α : Type*} [MeasureSpace α] {U : Set α} {f g : α → ℝ≥0∞}
    (h : ∀ᵐ z ∂(volume.restrict U), f z ≤ g z) : avg U f ≤ avg U g :=
  mul_le_mul_of_nonneg_left (lintegral_mono_ae h) zero_le

theorem avg_sum {α : Type*} [MeasureSpace α] (U : Set α) {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    avg U (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg U (f i) := by
  unfold avg
  rw [lintegral_finsetSum s fun i _ => hf i, Finset.mul_sum]

theorem lintegral_le_of_avg {α : Type*} [MeasureSpace α] {U : Set α} {f : α → ℝ≥0∞}
    {b : ℝ≥0∞} (hU : volume U ≠ ⊤) (h : avg U f ≤ b) : ∫⁻ z in U, f z ≤ volume U * b := by
  by_cases h0 : volume U = 0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
    exact zero_le
  calc ∫⁻ z in U, f z = volume U * avg U f := by
        unfold avg
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hU, one_mul]
    _ ≤ volume U * b := mul_le_mul_of_nonneg_left h zero_le

/-- **Fubini on `B × B'`** (AKM 20158-20168): the mean on a product is the iterated mean. -/
theorem avg_prod {A B : Set (Vec d)} (hA0 : volume A ≠ 0) (hAt : volume A ≠ ⊤)
    {F : Vec d × Vec d → ℝ≥0∞} (hF : Measurable F) :
    avg (A ×ˢ B) F = avg A (fun x' => avg B (fun y' => F (x', y'))) := by
  unfold avg
  have hvol : volume (A ×ˢ B) = volume A * volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hres : (volume : Measure (Vec d × Vec d)).restrict (A ×ˢ B) =
      (volume.restrict A).prod (volume.restrict B) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hm : Measurable fun x' => ∫⁻ y' in B, F (x', y') := hF.lintegral_prod_right'
  have hR : ∫⁻ x' in A, (volume B)⁻¹ * ∫⁻ y' in B, F (x', y') =
      (volume B)⁻¹ * ∫⁻ x' in A, ∫⁻ y' in B, F (x', y') := lintegral_const_mul _ hm
  rw [hvol, hres, lintegral_prod _ hF.aemeasurable, ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt), hR]
  ring

/-- **The exchange of the integrals in `x'` and `(y', τ)`** (AKM 20164-20168). -/
theorem avg_swap {A : Set (Vec d)} {Q : Set (Vec d × ℝ)} {g : Vec d → Vec d × ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (c : ℝ≥0∞) :
    avg A (fun x' => c * avg Q (g x')) = c * avg Q (fun q => avg A (fun x' => g x' q)) := by
  unfold avg
  have hm : Measurable fun x' => ∫⁻ q in Q, g x' q := hg.lintegral_prod_right'
  have hm' : Measurable fun q => ∫⁻ x' in A, g x' q := hg.lintegral_prod_left'
  have h1 : ∫⁻ x' in A, c * ((volume Q)⁻¹ * ∫⁻ q in Q, g x' q) =
      c * (volume Q)⁻¹ * ∫⁻ x' in A, ∫⁻ q in Q, g x' q := by
    simp_rw [← mul_assoc]
    exact lintegral_const_mul _ hm
  have h2 : ∫⁻ q in Q, (volume A)⁻¹ * ∫⁻ x' in A, g x' q =
      (volume A)⁻¹ * ∫⁻ q in Q, ∫⁻ x' in A, g x' q := lintegral_const_mul _ hm'
  have h3 : ∫⁻ x' in A, ∫⁻ q in Q, g x' q = ∫⁻ q in Q, ∫⁻ x' in A, g x' q :=
    lintegral_lintegral_swap hg.aemeasurable
  rw [h1, h2, h3]
  ring

/-! ## Squares of normalized norms -/

theorem enorm_rpow_two (u : ℝ) : ‖u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (u ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

theorem setMeanLpNorm_rpow_two {X : Type*} [MeasurableSpace X] (μ : Measure X) (U : Set X)
    (g : X → ℝ) (hg : AEStronglyMeasurable g ((μ U)⁻¹ • μ.restrict U)) :
    setMeanLpNorm μ U 2 g ^ (2 : ℝ) = (μ U)⁻¹ * ∫⁻ z in U, ENNReal.ofReal (g z ^ 2) ∂μ := by
  unfold setMeanLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg, ← ENNReal.rpow_mul,
    lintegral_smul_measure]
  simp only [ENNReal.toReal_ofNat, enorm_rpow_two, smul_eq_mul]
  norm_num

theorem spaceTimeMeanLpNorm_rpow_two (V : Set (Vec d × ℝ)) (f : Vec d × ℝ → ℝ)
    (hf : AEStronglyMeasurable f ((volume V)⁻¹ • volume.restrict V)) :
    spaceTimeMeanLpNorm V 2 f ^ (2 : ℝ) = avg V (fun z => ENNReal.ofReal (f z ^ 2)) :=
  setMeanLpNorm_rpow_two volume V f hf

theorem setMeanLpNorm_le_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {g : X → ℝ} {B : ℝ} (hg : AEStronglyMeasurable g ((μ U)⁻¹ • μ.restrict U)) (hB : 0 ≤ B) :
    setMeanLpNorm μ U 2 g ≤ ENNReal.ofReal B ↔
      (μ U)⁻¹ * ∫⁻ z in U, ENNReal.ofReal (g z ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2) := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), setMeanLpNorm_rpow_two _ _ _ hg,
    ENNReal.ofReal_rpow_of_nonneg hB (by norm_num), Real.rpow_two]

theorem setMean_norm_le_iff {U : Set (Vec d)} {G : Vec d → Vec d} {B : ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict U)) (hB : 0 ≤ B) :
    setMeanLpNorm volume U 2 (fun z => euclideanNorm (G z)) ≤ ENNReal.ofReal B ↔
      avg U (fun z => ENNReal.ofReal (euclideanSq (G z))) ≤ ENNReal.ofReal (B ^ 2) := by
  rw [setMeanLpNorm_le_iff
    ((continuous_euclideanNorm_rand.comp_aestronglyMeasurable hG).smul_measure _) hB]
  simp only [avg, euclideanSq_eq_sq]

theorem eLpNorm_two_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (h : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ < ⊤) :
    eLpNorm g 2 μ < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat, enorm_rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne

/-- `|M|² = Σ_i |M_{i·}|²`: the Frobenius norm is the sum over the rows (step 4, AKM 20181). -/
theorem frob_sq (M : Mat d) : matFrobeniusNorm M ^ 2 = ∑ i, euclideanSq (fun j => M i j) := by
  rw [matFrobeniusNorm, Real.sq_sqrt (by positivity)]
  simp only [euclideanSq, dot, sq]

theorem norm_entries_le (M : Mat d) :
    ‖(fun i j => M i j : Fin d → Fin d → ℝ)‖ ≤ ‖matFrobeniusNorm M‖ := by
  have h0 : 0 ≤ matFrobeniusNorm M := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg h0]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-! ## Balls -/

theorem volume_unitBall : 0 < volume (ball (0 : Vec d) 1) ∧ volume (ball (0 : Vec d) 1) < ⊤ := by
  have h := ball_volume_pos_finite d 1 one_pos
  rw [measureReal_def] at h
  exact ENNReal.toReal_pos_iff.1 h

theorem volume_ball_ne_top' (x : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ ⊤ := by
  rw [volume_ball_eq x hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unitBall.2.ne

theorem volume_ball_ne_zero' (x : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ 0 := by
  rw [volume_ball_eq x hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' volume_unitBall.1.ne'

theorem volume_ball_mono' (x c : Vec d) {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) :
    volume (ball c ρ) ≤ volume (ball x r) := by
  rw [volume_ball_eq c hρ, volume_ball_eq x (hρ.trans_le h)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.le h d)) zero_le

theorem isOpen_ball' (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (continuous_euclideanNorm_rand.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The number `(16(d+1))^d` of balls of the cover. -/
def coverCount (d : ℕ) : ℝ := ((16 * (d + 1)) ^ d : ℕ)

theorem one_le_coverCount (d : ℕ) : 1 ≤ coverCount d := by
  unfold coverCount
  exact_mod_cast Nat.one_le_pow _ _ (by omega)

/-! ## Step 3: (8.51) at the times of the cylinder -/

/-- ROUTE DEVIATION (erratum 8.5-c (ii)): the printed step covers only `r ≤ ½√(t−s)`
(AKM 20136-20150), while (8.53) claims `r ∈ [X(x), √t]` (AKM 20034-20046); here, for `√τ < r`,
the cover and the large-radius bound of 8.5-c (ii) replace (8.51).

**Step 3 of the proof of (8.53)** (AKM 20168-20179): for `(y', τ)` in the cylinder,
`|B_r(x)|⁻¹ ∫_{B_r(x)} |∇ₓP(τ, ·, y')|² ≤ (16(d+1))^d (C' t^{-d/2-1/2} exp(-α|x-y|²/(4t)))²`. If
`r ≤ √τ` this is (8.51) at time `τ`. If `√τ < r` (then `τ < t`), `B_r(x)` is covered by
`(16(d+1))^d` balls of radius `√t/8 ∈ [√τ/8, √τ]`, on which the large-radius bound holds. -/
theorem bracket_le {DxP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ}
    {α β ε C C₁ t τ r : ℝ} {x y y' : Vec d} (hα : 0 ≤ α) (hε : 0 < ε)
    (hαβ : α * (1 + ε) ^ 2 ≤ β) (hC : 0 ≤ C)
    (h51 : ∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t → ∀ r : ℝ, X x ≤ r →
      r ≤ Real.sqrt t →
        MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(β * euclideanSq (x - y)) / (4 * t))))
    (hcr : ∀ (x y : Vec d) (t : ℝ), 0 < t → ∀ r : ℝ, Real.sqrt t / 8 ≤ r → r ≤ Real.sqrt t →
      MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
      setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
        ENNReal.ofReal (C₁ * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) / Real.sqrt t))
    (ht : 0 < t) (hr0 : 0 < r) (hXr : X x ≤ r) (hr : r ≤ Real.sqrt t)
    (hy' : euclideanNorm (y' - y) < 2 * Real.sqrt t) (hτ1 : t / 2 < τ)
    (hτ2 : τ < (1 + ε) * t) :
    avg (ball x r) (fun x' => ENNReal.ofReal (euclideanSq (DxP τ x' y'))) ≤
      ENNReal.ofReal (coverCount d * (max C C₁ * greenShift d β ε *
        t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) ^ 2) := by
  have hτ0 : 0 < τ := by linarith
  obtain ⟨Bnd, hBnd⟩ : ∃ B : ℝ, B = max C C₁ * greenShift d β ε *
      t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := ⟨_, rfl⟩
  rw [← hBnd]
  have hmax : 0 ≤ max C C₁ := le_max_of_le_left hC
  have hB0 : 0 ≤ Bnd := by
    rw [hBnd]
    exact mul_nonneg (mul_nonneg (mul_nonneg hmax (greenShift_nonneg d β ε))
      (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le
  have hpt : ∀ c : Vec d, euclideanNorm (x - c) ≤ Real.sqrt d * Real.sqrt t → ∀ C' : ℝ,
      C' ≤ max C C₁ →
      C' * τ ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(β * euclideanSq (c - y')) / (4 * τ)) ≤
        Bnd := by
    intro c hc C' hC'
    have hg := green_factor_le (d := d) hα hε hαβ ht hτ1 hτ2 hc hy'
    calc C' * τ ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(β * euclideanSq (c - y')) / (4 * τ))
        = C' * (τ ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(β * euclideanSq (c - y')) / (4 * τ))) := by ring
      _ ≤ max C C₁ * (greenShift d β ε * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) :=
          mul_le_mul hC' hg (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.exp_pos _).le) hmax
      _ = Bnd := by rw [hBnd]; ring
  have hcount := one_le_coverCount d
  rcases le_or_gt r (Real.sqrt τ) with hA | hA
  · obtain ⟨hm, h⟩ := h51 x y' τ hτ0 (hXr.trans hA) r hXr hA
    have hb := hpt x (by rw [sub_self, euclideanNorm_zero']; positivity) C (le_max_left _ _)
    have h' := h.trans (ENNReal.ofReal_le_ofReal hb)
    rw [setMean_norm_le_iff hm.aestronglyMeasurable hB0] at h'
    exact h'.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) hcount))
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hρ0 : 0 < Real.sqrt t / 8 := by positivity
  have h64 : Real.sqrt (t / 64) = Real.sqrt t / 8 := by
    rw [Real.sqrt_div ht.le, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ1 : Real.sqrt τ / 8 ≤ Real.sqrt t / 8 := by linarith
  have hρ2 : Real.sqrt t / 8 ≤ Real.sqrt τ := by
    rw [← h64]
    exact Real.sqrt_le_sqrt (by linarith)
  have hρr : Real.sqrt t / 8 ≤ r := hρ2.trans hA.le
  have hsd : Real.sqrt d < d + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have hcov : 2 * r * Real.sqrt d < ((16 * (d + 1) : ℕ) : ℝ) * (Real.sqrt t / 8) := by
    push_cast
    have h1 : 2 * r * Real.sqrt d ≤ 2 * Real.sqrt t * Real.sqrt d :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h2 : 2 * Real.sqrt t * Real.sqrt d < 2 * Real.sqrt t * ((d : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hsd (by positivity)
    linarith
  have hsum := lintegral_ball_le_sum (fun x' => ENNReal.ofReal (euclideanSq (DxP τ x' y'))) x
    hr0 (by positivity) hcov
  have hk : ∀ k : Fin d → Fin (16 * (d + 1)),
      ∫⁻ z in ball (coverCentre x r (16 * (d + 1)) k) (Real.sqrt t / 8),
        ENNReal.ofReal (euclideanSq (DxP τ z y')) ≤
      volume (ball x r) * ENNReal.ofReal (Bnd ^ 2) := by
    intro k
    obtain ⟨c, hcdef⟩ : ∃ c, c = coverCentre x r (16 * (d + 1)) k := ⟨_, rfl⟩
    rw [← hcdef]
    have hc : euclideanNorm (x - c) ≤ Real.sqrt d * Real.sqrt t := by
      rw [hcdef]
      exact (coverCentre_dist x hr0.le k).trans
        (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))
    obtain ⟨hm, h⟩ := hcr c y' τ hτ0 (Real.sqrt t / 8) hρ1 hρ2
    have hb := hpt c hc C₁ (le_max_right _ _)
    have e : C₁ * τ ^ (-(d : ℝ) / 2) * Real.exp (-(β * euclideanSq (c - y')) / (4 * τ)) /
        Real.sqrt τ = C₁ * τ ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(β * euclideanSq (c - y')) / (4 * τ)) := by
      rw [← rpow_div_sqrt hτ0]
      ring
    rw [e] at h
    have h' := h.trans (ENNReal.ofReal_le_ofReal hb)
    rw [setMean_norm_le_iff hm.aestronglyMeasurable hB0] at h'
    calc _ ≤ volume (ball c (Real.sqrt t / 8)) * ENNReal.ofReal (Bnd ^ 2) :=
          lintegral_le_of_avg (volume_ball_ne_top' c hρ0) h'
      _ ≤ volume (ball x r) * ENNReal.ofReal (Bnd ^ 2) :=
          mul_le_mul_of_nonneg_right (volume_ball_mono' x c hρ0 hρr) zero_le
  have hvol0 := volume_ball_ne_zero' x hr0
  have hvolt := volume_ball_ne_top' x hr0
  unfold avg
  calc (volume (ball x r))⁻¹ * ∫⁻ z in ball x r, ENNReal.ofReal (euclideanSq (DxP τ z y'))
      ≤ (volume (ball x r))⁻¹ * ∑ _k : Fin d → Fin (16 * (d + 1)),
          volume (ball x r) * ENNReal.ofReal (Bnd ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum fun k _ => hk k)) zero_le
    _ = (((16 * (d + 1)) ^ d : ℕ) : ℝ≥0∞) * ((volume (ball x r))⁻¹ * volume (ball x r)) *
          ENNReal.ofReal (Bnd ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ = ENNReal.ofReal (coverCount d * Bnd ^ 2) := by
        rw [ENNReal.inv_mul_cancel hvol0 hvolt, mul_one,
          ENNReal.ofReal_mul (by unfold coverCount; positivity)]
        unfold coverCount
        rw [ENNReal.ofReal_natCast]

/-! ## Steps 2 and 4: the slice in `y`, summed over the rows -/

theorem measurable_DDP_slice {DxP : ℝ → Vec d → Vec d → Vec d}
    {DDP : ℝ → Vec d → Vec d → Mat d} (hmeas : GreenDerivMeasurable DxP DDP) (t : ℝ)
    (x' : Vec d) (i j : Fin d) : Measurable fun y' => DDP t x' y' i j :=
  (show Measurable (Function.uncurry fun x' y' => DDP t x' y' i j) from
    hmeas.2 t i j).of_uncurry_left

theorem measurable_DxP_slice {DxP : ℝ → Vec d → Vec d → Vec d}
    {DDP : ℝ → Vec d → Vec d → Mat d} (hmeas : GreenDerivMeasurable DxP DDP) (x' : Vec d)
    (i : Fin d) : Measurable fun q : Vec d × ℝ => DxP q.2 x' q.1 i :=
  (show Measurable (Function.uncurry fun (x' : Vec d) (q : Vec d × ℝ) => DxP q.2 x' q.1 i) from
    hmeas.1 i).of_uncurry_left

/-- **Steps 2 and 4 at a fixed `x'`** (AKM 20136-20148 and 20181): the slice bound for each row
`∂_{x_i}P(·, x', ·)`, squared and summed over `i`. -/
theorem fiber_bound {Λ ε C₂ t r' : ℝ} {a : CoefficientField d Λ} {X : Vec d → ℝ}
    {DxP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d} (hC₂ : 0 ≤ C₂)
    (hmeas : GreenDerivMeasurable DxP DDP)
    (hsol : ∀ (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d), IsHalfSpaceParabolicSolution a v Dv →
      (∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ))) →
      ∀ (y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t → ∀ r' : ℝ, X y ≤ r' →
        r' ≤ Real.sqrt t →
        setMeanLpNorm volume (ball y r') 2 (fun y' => euclideanNorm (Dv (y', t))) ≤
          ENNReal.ofReal (C₂ / Real.sqrt t) * spaceTimeMeanLpNorm (sliceCylinder y t ε) 2 v)
    {x' y : Vec d} (hx' : ∀ i : Fin d,
      (∀ t, 0 < t → HasWeakGradient univ (fun y => DxP t x' y i) (fun y j => DDP t x' y i j)) ∧
      IsHalfSpaceParabolicSolution a (fun z => DxP z.2 x' z.1 i) (fun z j => DDP z.2 x' z.1 i j))
    (ht : 0 < t) (hXy : X y ≤ Real.sqrt t) (hXr' : X y ≤ r') (hr' : r' ≤ Real.sqrt t) :
    avg (ball y r') (fun y' => ENNReal.ofReal (matFrobeniusNorm (DDP t x' y') ^ 2)) ≤
      ENNReal.ofReal (C₂ ^ 2 / t) *
        avg (sliceCylinder y t ε) (fun q => ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1))) := by
  have hc2 : ENNReal.ofReal (C₂ / Real.sqrt t) ^ (2 : ℝ) = ENNReal.ofReal (C₂ ^ 2 / t) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hC₂ (Real.sqrt_nonneg _)) (by norm_num),
      Real.rpow_two, div_pow, Real.sq_sqrt ht.le]
  have hrow : ∀ i : Fin d,
      avg (ball y r') (fun y' => ENNReal.ofReal (euclideanSq (fun j => DDP t x' y' i j))) ≤
        ENNReal.ofReal (C₂ ^ 2 / t) *
          avg (sliceCylinder y t ε) (fun q => ENNReal.ofReal (DxP q.2 x' q.1 i ^ 2)) := by
    intro i
    have h := hsol (fun z => DxP z.2 x' z.1 i) (fun z j => DDP z.2 x' z.1 i j) (hx' i).2
      (fun τ hτ => (hx' i).1 τ hτ) y t ht hXy r' hXr' hr'
    dsimp only at h
    have hrowm : AEStronglyMeasurable (fun y' => euclideanNorm (fun j => DDP t x' y' i j))
        ((volume (ball y r'))⁻¹ • volume.restrict (ball y r')) :=
      (continuous_euclideanNorm_rand.measurable.comp
        (measurable_pi_iff.2 fun j => measurable_DDP_slice hmeas t x' i j)).aestronglyMeasurable
    have hvm : AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 x' z.1 i)
        ((volume (sliceCylinder y t ε))⁻¹ • volume.restrict (sliceCylinder y t ε)) :=
      (measurable_DxP_slice hmeas x' i).aestronglyMeasurable
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hc2, setMeanLpNorm_rpow_two _ _ _ hrowm,
      spaceTimeMeanLpNorm_rpow_two _ _ hvm] at h2
    simpa only [avg, euclideanSq_eq_sq] using h2
  have hmR : ∀ i : Fin d,
      Measurable fun y' => ENNReal.ofReal (euclideanSq (fun j => DDP t x' y' i j)) := by
    intro i
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [euclideanSq, dot]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_DDP_slice hmeas t x' i j).mul (measurable_DDP_slice hmeas t x' i j)
  have hmQ : ∀ i : Fin d, Measurable fun q : Vec d × ℝ => ENNReal.ofReal (DxP q.2 x' q.1 i ^ 2) :=
    fun i => ENNReal.measurable_ofReal.comp ((measurable_DxP_slice hmeas x' i).pow_const 2)
  have hF : ∀ y', ENNReal.ofReal (matFrobeniusNorm (DDP t x' y') ^ 2) =
      ∑ i, ENNReal.ofReal (euclideanSq (fun j => DDP t x' y' i j)) := by
    intro y'
    rw [frob_sq, ENNReal.ofReal_sum_of_nonneg fun i _ => euclideanSq_nonneg' _]
  have hS : ∀ q : Vec d × ℝ, ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1)) =
      ∑ i, ENNReal.ofReal (DxP q.2 x' q.1 i ^ 2) := by
    intro q
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp only [euclideanSq, dot, sq]
  calc avg (ball y r') (fun y' => ENNReal.ofReal (matFrobeniusNorm (DDP t x' y') ^ 2))
      = avg (ball y r') (fun y' => ∑ i, ENNReal.ofReal (euclideanSq (fun j => DDP t x' y' i j))) :=
        by simp only [hF]
    _ = ∑ i, avg (ball y r') (fun y' => ENNReal.ofReal (euclideanSq (fun j => DDP t x' y' i j))) :=
        avg_sum _ _ hmR
    _ ≤ ∑ i, ENNReal.ofReal (C₂ ^ 2 / t) *
          avg (sliceCylinder y t ε) (fun q => ENNReal.ofReal (DxP q.2 x' q.1 i ^ 2)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ENNReal.ofReal (C₂ ^ 2 / t) *
          avg (sliceCylinder y t ε) (fun q => ∑ i, ENNReal.ofReal (DxP q.2 x' q.1 i ^ 2)) := by
        rw [avg_sum _ _ hmQ, Finset.mul_sum]
    _ = _ := by simp only [hS]

/-! ## (8.53) -/

/-- **(8.53), deterministic form at one coefficient field**, from (8.51) at the exponent `β`, the
large-radius bound at `β`, and the slice bound of step 2: for `√t ≥ X(x) ∨ X(y)`,
`r ∈ [X(x), √t]`, `r' ∈ [X(y), √t]`,
`‖∇ₓ∇_yP(t, ·, ·)‖_{L̲²(B_r(x) × B_{r'}(y))} ≤ C' t^{-d/2-1} exp(-α|x-y|²/(4t))`. -/
theorem mixed_bound {Λ α β ε C C₁ C₂ : ℝ} {a : CoefficientField d Λ} {X : Vec d → ℝ}
    {DxP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}
    (hα : 0 ≤ α) (hε : 0 < ε) (hαβ : α * (1 + ε) ^ 2 ≤ β) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hX1 : ∀ z, 1 ≤ X z) (hmeas : GreenDerivMeasurable DxP DDP)
    (hreg : ∀ᵐ x', ∀ i : Fin d,
      (∀ t, 0 < t → HasWeakGradient univ (fun y => DxP t x' y i) (fun y j => DDP t x' y i j)) ∧
      IsHalfSpaceParabolicSolution a (fun z => DxP z.2 x' z.1 i) (fun z j => DDP z.2 x' z.1 i j))
    (h51 : ∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t → ∀ r : ℝ, X x ≤ r →
      r ≤ Real.sqrt t →
        MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(β * euclideanSq (x - y)) / (4 * t))))
    (hcr : ∀ (x y : Vec d) (t : ℝ), 0 < t → ∀ r : ℝ, Real.sqrt t / 8 ≤ r → r ≤ Real.sqrt t →
      MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
      setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
        ENNReal.ofReal (C₁ * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) / Real.sqrt t))
    (hsol : ∀ (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d), IsHalfSpaceParabolicSolution a v Dv →
      (∀ τ, 0 < τ → HasWeakGradient univ (fun y' => v (y', τ)) (fun y' => Dv (y', τ))) →
      ∀ (y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t → ∀ r' : ℝ, X y ≤ r' →
        r' ≤ Real.sqrt t →
        setMeanLpNorm volume (ball y r') 2 (fun y' => euclideanNorm (Dv (y', t))) ≤
          ENNReal.ofReal (C₂ / Real.sqrt t) * spaceTimeMeanLpNorm (sliceCylinder y t ε) 2 v)
    {x y : Vec d} {t r r' : ℝ} (ht : 0 < t) (hX : max (X x) (X y) ≤ Real.sqrt t)
    (hXr : X x ≤ r) (hr : r ≤ Real.sqrt t) (hXr' : X y ≤ r') (hr' : r' ≤ Real.sqrt t) :
    MemLp (fun q : Vec d × Vec d => fun i j => DDP t q.1 q.2 i j) 2
        (volume.restrict (ball x r ×ˢ ball y r')) ∧
      setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
          (fun q => matFrobeniusNorm (DDP t q.1 q.2)) ≤
        ENNReal.ofReal (C₂ * Real.sqrt (coverCount d) * max C C₁ * greenShift d β ε *
          t ^ (-(d : ℝ) / 2 - 1) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  have hXy : X y ≤ Real.sqrt t := le_of_max_le_right hX
  have hr0 : 0 < r := by linarith [hX1 x]
  have hr'0 : 0 < r' := by linarith [hX1 y]
  have hQ : MeasurableSet (sliceCylinder y t ε) :=
    (isOpen_ball' y _).measurableSet.prod measurableSet_Ioo
  obtain ⟨Bnd, hBnd⟩ : ∃ B : ℝ, B = max C C₁ * greenShift d β ε *
      t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := ⟨_, rfl⟩
  have hFrm : Measurable fun q : Vec d × Vec d => matFrobeniusNorm (DDP t q.1 q.2) := by
    unfold matFrobeniusNorm
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (hmeas.2 t i j).pow_const 2)
  have hFm : Measurable fun q : Vec d × Vec d =>
      ENNReal.ofReal (matFrobeniusNorm (DDP t q.1 q.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hFrm.pow_const 2)
  have hgm : Measurable (Function.uncurry fun (x' : Vec d) (q : Vec d × ℝ) =>
      ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1))) := by
    show Measurable fun p : Vec d × (Vec d × ℝ) =>
      ENNReal.ofReal (euclideanSq (DxP p.2.2 p.1 p.2.1))
    simp only [euclideanSq, dot]
    exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ => (hmeas.1 i).mul (hmeas.1 i))
  have hbr : ∀ q ∈ sliceCylinder y t ε,
      avg (ball x r) (fun x' => ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1))) ≤
        ENNReal.ofReal (coverCount d * Bnd ^ 2) := by
    intro q hq
    rw [hBnd]
    exact bracket_le hα hε hαβ hC h51 hcr ht hr0 hXr hr hq.1 hq.2.1 hq.2.2
  have hfib : ∀ᵐ x' ∂(volume.restrict (ball x r)),
      avg (ball y r') (fun y' => ENNReal.ofReal (matFrobeniusNorm (DDP t x' y') ^ 2)) ≤
        ENNReal.ofReal (C₂ ^ 2 / t) *
          avg (sliceCylinder y t ε) (fun q => ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1))) :=
    ae_restrict_of_ae (hreg.mono fun x' hx' => fiber_bound hC₂ hmeas hsol hx' ht hXy hXr' hr')
  have hmain : avg (ball x r ×ˢ ball y r')
      (fun q => ENNReal.ofReal (matFrobeniusNorm (DDP t q.1 q.2) ^ 2)) ≤
        ENNReal.ofReal (C₂ ^ 2 / t) * ENNReal.ofReal (coverCount d * Bnd ^ 2) := by
    rw [avg_prod (volume_ball_ne_zero' x hr0) (volume_ball_ne_top' x hr0) hFm]
    calc _ ≤ avg (ball x r) (fun x' => ENNReal.ofReal (C₂ ^ 2 / t) *
            avg (sliceCylinder y t ε)
              (fun q => ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1)))) := avg_mono_ae hfib
      _ = ENNReal.ofReal (C₂ ^ 2 / t) * avg (sliceCylinder y t ε) (fun q =>
            avg (ball x r) (fun x' => ENNReal.ofReal (euclideanSq (DxP q.2 x' q.1)))) :=
          avg_swap hgm _
      _ ≤ ENNReal.ofReal (C₂ ^ 2 / t) * ENNReal.ofReal (coverCount d * Bnd ^ 2) :=
          mul_le_mul_of_nonneg_left (avg_le_const hQ hbr) zero_le
  have hfin : ENNReal.ofReal (C₂ ^ 2 / t) * ENNReal.ofReal (coverCount d * Bnd ^ 2) =
      ENNReal.ofReal ((C₂ * Real.sqrt (coverCount d) * max C C₁ * greenShift d β ε *
        t ^ (-(d : ℝ) / 2 - 1) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) ^ 2) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) ht.le)]
    congr 1
    have e1 : t ^ (-(d : ℝ) / 2 - 1) = t ^ (-(d : ℝ) / 2 - 1 / 2) * t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have e2 : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num [Real.rpow_neg_one]
    have e3 : Real.sqrt (coverCount d) ^ 2 = coverCount d :=
      Real.sq_sqrt (by linarith [one_le_coverCount d])
    calc C₂ ^ 2 / t * (coverCount d * Bnd ^ 2)
        = C₂ ^ 2 * coverCount d * (max C C₁ * greenShift d β ε * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) ^ 2 * t⁻¹ := by
          rw [hBnd, div_eq_mul_inv]
          ring
      _ = C₂ ^ 2 * Real.sqrt (coverCount d) ^ 2 * (max C C₁ * greenShift d β ε *
            t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) ^ 2 *
            (t ^ (-(1 / 2 : ℝ))) ^ 2 := by rw [e2, e3]
      _ = _ := by rw [e1]; ring
  have hle := hmain.trans hfin.le
  have hF0 : 0 ≤ C₂ * Real.sqrt (coverCount d) * max C C₁ * greenShift d β ε *
      t ^ (-(d : ℝ) / 2 - 1) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₂ (Real.sqrt_nonneg _))
      (le_max_of_le_left hC)) (greenShift_nonneg d β ε)) (Real.rpow_nonneg ht.le _))
      (Real.exp_pos _).le
  have hSt : volume (ball x r ×ˢ ball y r') ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' x hr0) (volume_ball_ne_top' y hr'0)
  refine ⟨?_, (setMeanLpNorm_le_iff hFrm.aestronglyMeasurable hF0).2 hle⟩
  have hI := lintegral_le_of_avg hSt hle
  have hgMem : MemLp (fun q : Vec d × Vec d => matFrobeniusNorm (DDP t q.1 q.2)) 2
      (volume.restrict (ball x r ×ˢ ball y r')) :=
    eLpNorm_two_lt_top hFrm.aestronglyMeasurable
      (hI.trans_lt (ENNReal.mul_lt_top hSt.lt_top ENNReal.ofReal_lt_top))
  exact hgMem.of_le (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      hmeas.2 t i j).aestronglyMeasurable
    (ae_of_all _ fun q => norm_entries_le (DDP t q.1 q.2))

end Theorem815Mixed

end QSH
