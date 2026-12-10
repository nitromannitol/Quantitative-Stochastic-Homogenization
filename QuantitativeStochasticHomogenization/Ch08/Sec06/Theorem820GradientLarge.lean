import Mathlib.MeasureTheory.SpecificCodomains.Pi
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientSmallRate
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Instantiation

/-!
# Theorem 8.20, (8.71), Step 3: all radii `r ∈ [Y(x), √t/2]`

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21266-21432), for one realization.

ROUTE DEVIATION (erratum 8.20-large): the print proves (8.71) at `r ⩽ t^{1/2-δ(d-σ)/2}` only
(AKM 21418-21421: "under the additional restriction r ⩽ t^{1/2−δ(d−σ)/2}"). For the radii up to
`√t/2` that the statement asks, the print says (AKM 21428-21432) "the desired estimate follows from
the Caccioppoli inequality, (8.70) and Lemma 8.24"; these tools give no estimate at a fixed time
slice for those radii. Replacement (ruling lc-coord 2026-12-10T12:44Z,
route of coord-check-q31g10c '## RE-CHECK'): the scale of (8.71) charges the distance sub-linearly,
`E(x) = sup_z (2d (8d X₀(z))^q - |x - z|)` with `q = 1/(1 - θ₃)` (`theorem820EnvelopeScale`), so
that `E(x) ⩽ √t/2` gives `X(x') ⩽ r₀ = ½ t^{(1-θ₃)/2}` for the corrector scale
`X = latticeSupScale X₀` at every `x'` with `|x' - x| ⩽ d√t`
(`latticeSupScale_le_of_envelopeScale_le`); then `B_r(x)` is covered by balls `B_ρ(x_j)`,
`ρ = t^{1/2-κ₀}`, `κ₀ ⩽ θ₃/2`, with `C(d) (r/ρ)^d` centres (`vectorRms_ball_le_of_centres`), and the
small-radius estimate at every centre (`green_gradient_centre_rate`) is moved from `x_j` to `x` by
the Gaussian shift (`gaussian_shift_le`, `α(1 + η)² ⩽ α₀`). `E` is `O_σ` when
`θ₃ < (d - σ)/(2d)` (`osBound_theorem820EnvelopeScale`, Remark 8.14 for `(8d X₀)^q`;
`envelope_exponent_lt`). No statement change: the scale of Theorem 8.20 is existential.

ROUTE DEVIATION (erratum 8.20-E1): the print takes `r = ½ √t^{1-θ}` "with θ as in Step 1"
(AKM 21360-21364); the term `r^{-1} t^{-δ(d-σ)}` then decays only if `δ(d-σ) > θ/2`, which fails for
`d - σ ⩽ 2`. Replacement (ruling lc-coord 2026-12-10T12:44Z, coord-check-8.20-E1): Step 3 uses its
own exponent `θ₃ = min(θ, δ'(d-σ), (d-σ)/(4d))` (`theorem820RadiusExponent`), the scale power
`q = 1/(1 - θ₃)` and the rates `κ ⩽ θ₃/2` (`theorem820StepThreeRate`).

* `latticeSupScale_le_envelopeScale`: `X ⩽ E`.
* `latticeSupScale_le_of_envelopeScale_le`: the envelope bound `X(x') ⩽ r₀`.
* `exists_ball_cover_grid`, `vectorRms_ball_le_of_centres`: the covering of `B_r(x)` by `ρ`-balls
  and `‖f‖_{L̲²(B_r(x))} ⩽ (5d)^{d/2} max_j ‖f‖_{L̲²(B_ρ(x_j))}`.
* `osBound_theorem820EnvelopeScale`, `envelope_exponent_lt`: the `O_σ` check.
* `green_gradient_centre_rate_uniform`: `green_gradient_small_radius_rate` at a centre where
  `X ⩽ r₀` is known.
* `green_gradient_envelope_rate_uniform`: (8.71) for all `r ∈ [E(x), √t/2]`.
* `theorem820RadiusExponent`, `theorem820StepThreeRate`,
  `theorem820GradientAbove_of_envelope_uniform`: the exponents fixed, the bounds of `P̄_{ā}` (the
  law-free lemmas applied to `ā`) and the corrector bounds discharged (`Theorem820ScaleAt`),
  and `Theorem820GradientAbove` for the scale `max(E, √2 Y₀)`. Filled gap (lead-approved, ra194
  Note 2): (8.70) is used on `Q_r(t, x)` at times below `t`, which needs `√(t/2) ⩾ Y₀(y)`; the
  factor `√2` in the scale gives it from `√t ⩾ Y(y)`.
* Filled gap: the print writes `C(α, σ, d, Λ)` without saying where the constant is chosen; in the
  three `_uniform` lemmas it depends only on the numbers and is chosen before the law, the Green
  function and the realization. `green_gradient_centre_rate`, `green_gradient_envelope_rate` and
  `theorem820GradientAbove_of_envelope` are their corollaries for one realization.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The envelope scale -/

/-- **The envelope scale of (8.71)** (erratum 8.20-large): `E(x) = latticeSupScale ((8d X₀)^q) x
= sup_z (2d (8d X₀(z))^q - |x - z|)`, with `q = 1/(1 - θ₃)`. -/
def theorem820EnvelopeScale (q : ℝ) (X₀ : LatticeIndex d → ℝ) (x : Vec d) : ℝ :=
  latticeSupScale (fun z => (8 * d * X₀ z) ^ q) x

/-- **`X ⩽ E`** for `X₀ ⩾ 1`, `q ⩾ 1`, where the supremum of `E` is finite. -/
theorem latticeSupScale_le_envelopeScale (hd : 1 ≤ d) {X₀ : LatticeIndex d → ℝ}
    (hX₀ : ∀ z, 1 ≤ X₀ z) {q : ℝ} (hq : 1 ≤ q) {x : Vec d}
    (hb : BddAbove (range fun z => 2 * d * (8 * d * X₀ z) ^ q -
      euclideanNorm (x - latticeShift z))) :
    latticeSupScale X₀ x ≤ theorem820EnvelopeScale q X₀ x := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold theorem820EnvelopeScale latticeSupScale
  refine ciSup_le fun z => le_trans ?_ (le_ciSup hb z)
  have hz := hX₀ z
  have h8 : 1 ≤ 8 * d * X₀ z := by nlinarith
  have h1 : X₀ z ≤ (8 * d * X₀ z) ^ q :=
    le_trans (by nlinarith) (Real.self_le_rpow_of_one_le h8 hq)
  have h2 : (2 : ℝ) * d * X₀ z ≤ 2 * d * (8 * d * X₀ z) ^ q :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- **The envelope bound** (erratum 8.20-large, coord-check-q31g10c '## RE-CHECK'): for `t ⩾ 1`,
`E(x) ⩽ √t/2`, `q(1 - θ₃) ⩾ 1` and `|x' - x| ⩽ d√t`, the corrector scale satisfies
`X(x') ⩽ ½ t^{(1-θ₃)/2}`. For every `z`: `(8d X₀(z))^q ⩽ |x' - z| + √t`, so
`8d X₀(z) ⩽ (|x' - z| + √t)^{1-θ₃} ⩽ 1 + |x' - z| + t^{(1-θ₃)/2}`. -/
theorem latticeSupScale_le_of_envelopeScale_le (hd : 1 ≤ d) {X₀ : LatticeIndex d → ℝ}
    (hX₀ : ∀ z, 0 ≤ X₀ z) {q θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hq : 1 ≤ q * (1 - θ))
    {x x' : Vec d}
    (hb : BddAbove (range fun z => 2 * d * (8 * d * X₀ z) ^ q -
      euclideanNorm (x - latticeShift z)))
    (ht : 1 ≤ t) (hE : theorem820EnvelopeScale q X₀ x ≤ Real.sqrt t / 2)
    (hx' : euclideanNorm (x' - x) ≤ d * Real.sqrt t) :
    latticeSupScale X₀ x' ≤ t ^ ((1 - θ) / 2) / 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ' : 0 < 1 - θ := by linarith
  have hq0 : 0 < q := by
    by_contra h
    rw [not_lt] at h
    have : q * (1 - θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hθ'.le
    linarith
  set s := Real.sqrt t with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ht
  have hst : s ^ (1 - θ) = t ^ ((1 - θ) / 2) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    congr 1
    ring
  rw [← hst]
  unfold latticeSupScale
  refine ciSup_le fun z => ?_
  set D := euclideanNorm (x' - latticeShift z) with hD
  have hD0 : 0 ≤ D := euclideanNorm_nonneg _
  have hz : 2 * d * (8 * d * X₀ z) ^ q - euclideanNorm (x - latticeShift z) ≤ s / 2 :=
    (le_ciSup hb z).trans hE
  have htri : euclideanNorm (x - latticeShift z) ≤ d * s + D := by
    have h := euclideanNorm_add_le (x - x') (x' - latticeShift z)
    rw [show x - x' + (x' - latticeShift z) = x - latticeShift z by abel,
      euclideanNorm_sub_comm x x'] at h
    linarith
  set W := (8 * d * X₀ z) ^ q with hW
  have h8 : 0 ≤ 8 * d * X₀ z := by have := hX₀ z; positivity
  have hW0 : 0 ≤ W := Real.rpow_nonneg h8 q
  -- `W ≤ D + s`
  have hWB : W ≤ D + s := by
    have h1 : 2 * d * W ≤ 2 * d * (D + s) := by nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hB1 : 1 ≤ D + s := by linarith
  have e8 : 8 * d * X₀ z = W ^ q⁻¹ := (Real.rpow_rpow_inv h8 hq0.ne').symm
  have hqi : q⁻¹ ≤ 1 - θ := by
    rw [inv_le_iff_one_le_mul₀ hq0, mul_comm]
    exact hq
  have h1 : W ^ q⁻¹ ≤ (D + s) ^ q⁻¹ := Real.rpow_le_rpow hW0 hWB (inv_nonneg.2 hq0.le)
  have h2 : (D + s) ^ q⁻¹ ≤ (D + s) ^ (1 - θ) := Real.rpow_le_rpow_of_exponent_le hB1 hqi
  have h3 : (D + s) ^ (1 - θ) ≤ D ^ (1 - θ) + s ^ (1 - θ) :=
    Real.rpow_add_le_add_rpow hD0 (by linarith) hθ'.le (by linarith)
  have h4 : D ^ (1 - θ) ≤ 1 + D := by
    rcases le_total D 1 with hD1 | hD1
    · have := Real.rpow_le_one hD0 hD1 hθ'.le
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hD1 (show 1 - θ ≤ 1 by linarith)
      rw [Real.rpow_one] at this
      linarith
  have h5 : 1 ≤ s ^ (1 - θ) := Real.one_le_rpow hs1 hθ'.le
  have h6 : 8 * d * X₀ z ≤ 1 + D + s ^ (1 - θ) := by rw [e8]; linarith
  have h7 : 2 * d * X₀ z = (8 * d * X₀ z) / 4 := by ring
  rw [h7]
  linarith

/-! ## The covering of `B_r(x)` by `ρ`-balls -/

private theorem sq_apply_le_euclideanSq_lg (v : Vec d) (j : Fin d) : v j ^ 2 ≤ euclideanSq v := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
    (Finset.mem_univ j)

private theorem euclideanSq_le_of_apply_le_lg (v : Vec d) {b : ℝ} (h : ∀ j, v j ^ 2 ≤ b) :
    euclideanSq v ≤ d * b := by
  simp only [euclideanSq, dot]
  calc ∑ j, v j * v j ≤ ∑ _j : Fin d, b := Finset.sum_le_sum fun j _ => by
        rw [← sq]; exact h j
    _ = d * b := by simp

/-- **The grid covering**: for `0 < ρ ⩽ r`, `B_r(x)` is covered by the balls `B_ρ(c_i)` of a grid
of step `ρ/d`, with `|c_i - x| ⩽ 2dr` and `#centres · ρ^d ⩽ (5dr)^d`. -/
theorem exists_ball_cover_grid (hd : 1 ≤ d) (x : Vec d) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∃ n : ℕ, ∃ c : (Fin d → Fin n) → Vec d, ball x r ⊆ ⋃ i, ball (c i) ρ ∧
      (∀ i, euclideanNorm (c i - x) ≤ 2 * d * r) ∧
      (Fintype.card (Fin d → Fin n) : ℝ) * ρ ^ d ≤ (5 * d * r) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set h := ρ / d with hh
  have hh0 : 0 < h := div_pos hρ hd'
  have hhρ : h ≤ ρ := div_le_self hρ.le hd1
  set M : ℕ := ⌈r / h⌉₊ with hM
  have hM1 : r / h ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < r / h + 1 := Nat.ceil_lt_add_one (div_nonneg (hρ.le.trans hρr) hh0.le)
  have hhM : h * M ≤ 2 * r := by
    have : h * M ≤ h * (r / h + 1) := mul_le_mul_of_nonneg_left hM2.le hh0.le
    rw [mul_add, mul_div_cancel₀ r hh0.ne', mul_one] at this
    linarith
  refine ⟨2 * M + 1, fun i j => x j + h * (((i j : ℕ) : ℝ) - M), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : euclideanNorm (w - x) < r := hw
    have hq : ∀ j, |(w j - x j) / h| < M := fun j => by
      have h1 := sq_apply_le_euclideanSq_lg (w - x) j
      have h2 : euclideanSq (w - x) < r ^ 2 := by
        rw [euclideanSq_eq_euclideanNorm_sq]
        exact pow_lt_pow_left₀ hw' (euclideanNorm_nonneg _) two_ne_zero
      have h3 : |w j - x j| < r := abs_lt_of_sq_lt_sq (h1.trans_lt h2) (by linarith)
      rw [abs_div, abs_of_pos hh0, div_lt_iff₀ hh0]
      calc |w j - x j| < r := h3
        _ = h * (r / h) := by field_simp
        _ ≤ h * M := mul_le_mul_of_nonneg_left hM1 hh0.le
        _ = M * h := mul_comm _ _
    set n : Fin d → ℤ := fun j => ⌊(w j - x j) / h + 1 / 2⌋ with hn
    have hn1 : ∀ j, (n j : ℝ) ≤ (w j - x j) / h + 1 / 2 := fun j => Int.floor_le _
    have hn2 : ∀ j, (w j - x j) / h + 1 / 2 < n j + 1 := fun j => Int.lt_floor_add_one _
    have hlo : ∀ j, -(M : ℤ) ≤ n j := fun j => by
      by_contra hc
      push Not at hc
      have : (n j : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hc
      have := (abs_lt.1 (hq j)).1
      linarith [hn2 j]
    have hhi : ∀ j, n j ≤ (M : ℤ) := fun j => by
      by_contra hc
      push Not at hc
      have : (M : ℝ) + 1 ≤ (n j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hc
      have := (abs_lt.1 (hq j)).2
      linarith [hn1 j]
    let i : Fin d → Fin (2 * M + 1) := fun j => ⟨(n j + M).toNat, by
      have := hhi j
      omega⟩
    have hi : ∀ j, ((i j : ℕ) : ℝ) = n j + M := fun j => by
      have h0 : 0 ≤ n j + (M : ℤ) := by linarith [hlo j]
      have : (((n j + M).toNat : ℕ) : ℤ) = n j + M := Int.toNat_of_nonneg h0
      have h' : ((((n j + M).toNat : ℕ) : ℤ) : ℝ) = ((n j + M : ℤ) : ℝ) := by rw [this]
      push_cast at h'
      exact h'
    refine mem_iUnion.2 ⟨i, ?_⟩
    show euclideanNorm (w - fun j => x j + h * (((i j : ℕ) : ℝ) - M)) < ρ
    have hco : ∀ j, (w - fun j => x j + h * (((i j : ℕ) : ℝ) - M)) j ^ 2 ≤ (h / 2) ^ 2 := by
      intro j
      have e : (w - fun j => x j + h * (((i j : ℕ) : ℝ) - M)) j =
          h * ((w j - x j) / h - n j) := by
        simp only [Pi.sub_apply, hi j]
        field_simp
        ring
      rw [e, mul_pow, div_pow h 2]
      have h1 : ((w j - x j) / h - n j) ^ 2 ≤ (1 / 2) ^ 2 :=
        sq_le_sq' (by linarith [hn1 j]) (by linarith [hn2 j])
      calc h ^ 2 * ((w j - x j) / h - n j) ^ 2 ≤ h ^ 2 * (1 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = h ^ 2 / 2 ^ 2 := by ring
    have hsq := euclideanSq_le_of_apply_le_lg _ hco
    have hlt : (d : ℝ) * (h / 2) ^ 2 < ρ ^ 2 := by
      have e : (d : ℝ) * (h / 2) ^ 2 = ρ ^ 2 / (4 * d) := by rw [hh]; field_simp; ring
      rw [e, div_lt_iff₀ (by positivity)]
      nlinarith [pow_pos hρ 2]
    rw [euclideanNorm, Real.sqrt_lt' hρ]
    exact hsq.trans_lt hlt
  · intro i
    have hco : ∀ j, ((fun j => x j + h * (((i j : ℕ) : ℝ) - M)) - x) j ^ 2 ≤ (2 * r) ^ 2 := by
      intro j
      have hi : ((i j : ℕ) : ℝ) ≤ 2 * M := by
        have := (i j).isLt
        exact_mod_cast Nat.lt_succ_iff.1 this
      have hi0 : (0 : ℝ) ≤ ((i j : ℕ) : ℝ) := Nat.cast_nonneg _
      have e : ((fun j => x j + h * (((i j : ℕ) : ℝ) - M)) - x) j =
          h * (((i j : ℕ) : ℝ) - M) := by simp
      rw [e]
      have h1 : |h * (((i j : ℕ) : ℝ) - M)| ≤ 2 * r := by
        rw [abs_mul, abs_of_pos hh0]
        have : |((i j : ℕ) : ℝ) - M| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
        calc h * |((i j : ℕ) : ℝ) - M| ≤ h * M := mul_le_mul_of_nonneg_left this hh0.le
          _ ≤ 2 * r := hhM
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq := euclideanSq_le_of_apply_le_lg _ hco
    have h2 : (d : ℝ) * (2 * r) ^ 2 ≤ (2 * d * r) ^ 2 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * r)]
    rw [euclideanNorm]
    calc Real.sqrt (euclideanSq _) ≤ Real.sqrt ((2 * d * r) ^ 2) :=
          Real.sqrt_le_sqrt (hsq.trans h2)
      _ = 2 * d * r := Real.sqrt_sq (by nlinarith)
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : (2 * (M : ℝ) + 1) * ρ ≤ (2 * (r / h + 1) + 1) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h2 : (2 * (r / h + 1) + 1) * ρ = 2 * d * r + 3 * ρ := by rw [hh]; field_simp; ring
    nlinarith

/-- **The covering inequality**: for `0 < ρ ⩽ r`, if `f ∈ L²(B_ρ(c))` with
`‖f‖_{L̲²(B_ρ(c))} ⩽ m` at every centre `|c - x| ⩽ 2dr`, then `f ∈ L²(B_r(x))` and
`‖f‖_{L̲²(B_r(x))} ⩽ (5d)^{d/2} m` (the grid of `exists_ball_cover_grid`). -/
theorem vectorRms_ball_le_of_centres (hd : 1 ≤ d) {x : Vec d} {ρ r m : ℝ} (hρ : 0 < ρ)
    (hρr : ρ ≤ r) (hm : 0 ≤ m) {G : Vec d → Vec d}
    (hG : ∀ c, euclideanNorm (c - x) ≤ 2 * d * r →
      MemLp G 2 (volume.restrict (ball c ρ)) ∧ vectorRms volume (ball c ρ) G ≤ m) :
    MemLp G 2 (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) G ≤ Real.sqrt ((5 * d) ^ d) * m := by
  have hr : 0 < r := hρ.trans_le hρr
  obtain ⟨n, c, hcov, hcx, hcard⟩ := exists_ball_cover_grid hd x hρ hρr
  have hGi : ∀ i j, MemLp (fun z => G z j) 2 (volume.restrict (ball (c i) ρ)) :=
    fun i => memLp_pi_iff.1 (hG (c i) (hcx i)).1
  have hmeasj : ∀ j, AEStronglyMeasurable (fun z => G z j) (volume.restrict (ball x r)) :=
    fun j => (aestronglyMeasurable_iUnion_iff.2 fun i =>
      (hGi i j).aestronglyMeasurable).mono_measure (Measure.restrict_mono hcov le_rfl)
  have hmemj : ∀ j, MemLp (fun z => G z j) 2 (volume.restrict (ball x r)) := by
    intro j
    refine (memLp_two_iff_integrable_sq (hmeasj j)).2 ?_
    have h := (integrableOn_finite_iUnion (μ := volume) (t := fun i => ball (c i) ρ)).2
      fun i => (hGi i j).integrable_sq
    exact h.mono_set hcov
  refine ⟨memLp_pi_iff.2 hmemj, ?_⟩
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hV : ∀ i, volume.real (ball (c i) ρ) = ρ ^ d * ω := fun i => volBall_t815 _ hρ
  have hVr : volume.real (ball x r) = r ^ d * ω := volBall_t815 x hr
  have hintg : ∀ i, Integrable (fun z => euclideanSq (G z)) (volume.restrict (ball (c i) ρ)) := by
    intro i
    unfold euclideanSq dot
    exact integrable_finsetSum _ fun j _ => (hGi i j).integrable_mul (hGi i j)
  have hint : ∀ i, ∫ z in ball (c i) ρ, euclideanSq (G z) ≤ m ^ 2 * (ρ ^ d * ω) := by
    intro i
    have h := (hG (c i) (hcx i)).2
    unfold vectorRms at h
    rw [Real.sqrt_le_left hm, setAverage_eq, smul_eq_mul,
      inv_mul_le_iff₀ (volBallPos_t815 _ hρ), hV i] at h
    linarith
  have hmeas : AEStronglyMeasurable (fun z => euclideanSq (G z)) (volume.restrict (ball x r)) :=
    (aestronglyMeasurable_iUnion_iff.2 fun i => (hintg i).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hcov le_rfl)
  set N := Fintype.card (Fin d → Fin n) with hN
  have hlin : ∫⁻ z in ball x r, ENNReal.ofReal (euclideanSq (G z)) ≤
      ENNReal.ofReal (N * (m ^ 2 * (ρ ^ d * ω))) :=
    calc ∫⁻ z in ball x r, ENNReal.ofReal (euclideanSq (G z))
        ≤ ∫⁻ z in ⋃ i, ball (c i) ρ, ENNReal.ofReal (euclideanSq (G z)) :=
          lintegral_mono_set hcov
      _ ≤ ∑' i, ∫⁻ z in ball (c i) ρ, ENNReal.ofReal (euclideanSq (G z)) :=
          lintegral_iUnion_le _ _
      _ = ∑ i, ∫⁻ z in ball (c i) ρ, ENNReal.ofReal (euclideanSq (G z)) := tsum_fintype _
      _ ≤ ∑ _i : Fin d → Fin n, ENNReal.ofReal (m ^ 2 * (ρ ^ d * ω)) :=
          Finset.sum_le_sum fun i _ => by
            rw [← ofReal_integral_eq_lintegral_ofReal (hintg i)
              (ae_of_all _ fun z => euclideanSq_nonneg' _)]
            exact ENNReal.ofReal_le_ofReal (hint i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hI : ∫ z in ball x r, euclideanSq (G z) ≤ N * (m ^ 2 * (ρ ^ d * ω)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => euclideanSq_nonneg' _) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  have hNb : (N : ℝ) * (m ^ 2 * (ρ ^ d * ω)) ≤ r ^ d * ω * ((5 * d) ^ d * m ^ 2) := by
    have h1 : (N : ℝ) * (m ^ 2 * (ρ ^ d * ω)) = ((N : ℝ) * ρ ^ d) * (m ^ 2 * ω) := by ring
    have h2 : r ^ d * ω * ((5 * d) ^ d * m ^ 2) = (5 * d * r) ^ d * (m ^ 2 * ω) := by
      rw [mul_pow, mul_pow]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul, hVr]
  calc Real.sqrt ((r ^ d * ω)⁻¹ * ∫ z in ball x r, euclideanSq (G z))
      ≤ Real.sqrt ((5 * d) ^ d * m ^ 2) := Real.sqrt_le_sqrt (by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith)
    _ = Real.sqrt ((5 * d) ^ d) * m := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm]

/-! ## The `O_σ` check -/

/-- **The exponent condition of the `O_σ` check**: for `0 ⩽ θ₃ < (d - σ)/(2d)`, the power
`q = 1/(1 - θ₃)` has `q (σ + d)/2 < d`, so the lattice field `X₀ ⩽ O_{q(σ+d)/2}` exists at an
exponent below `d` (coord-check-8.20-E1). -/
theorem envelope_exponent_lt {σ θ : ℝ} (hσ : 0 < σ) (hσd : σ < d)
    (hθ : θ < ((d : ℝ) - σ) / (2 * d)) : 1 / (1 - θ) * ((σ + d) / 2) < d := by
  have hd0 : (0 : ℝ) < d := hσ.trans hσd
  have h1 : θ * (2 * d) < d - σ := (lt_div_iff₀ (by positivity)).1 hθ
  have hθ1 : θ < 1 := by nlinarith
  have hpos : 0 < 1 - θ := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpos]
  nlinarith

/-- **`E = O_σ(C)`** (erratum 8.20-large, the `O_σ` check of coord-check-q31g10c): for
`0 < σ < d`, `C₀ > 0` and `q ⩾ 1` there is `C` such that, for every probability measure and every
lattice family `X₀ ⩾ 0` with `X₀(z) ⩽ O_{q(σ+d)/2}(C₀)`, the supremum of `E` is finite almost surely
and `E(x) ⩽ O_σ(C)` at every `x`: `(8d X₀)^q ⩽ O_{(σ+d)/2}((8dC₀)^q)` (homogeneity and the power
rule) and Remark 8.14. -/
theorem osBound_theorem820EnvelopeScale {σ C₀ q : ℝ} (hd : 1 ≤ d) (hσ : 0 < σ) (hσd : σ < d)
    (hC₀ : 0 < C₀) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω), IsProbabilityMeasure Pr →
      ∀ X₀ : Ω → LatticeIndex d → ℝ, (∀ ω z, 0 ≤ X₀ ω z) →
      (∀ z, OsBound Pr (fun ω => X₀ ω z) (q * ((σ + d) / 2)) C₀) →
      (∀ᵐ ω ∂Pr, BddAbove (range fun z => 2 * d * (8 * d * X₀ ω z) ^ q -
        euclideanNorm (latticeShift z))) ∧
      ∀ x, AEOsBound Pr (fun ω => theorem820EnvelopeScale q (X₀ ω) x) σ C := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, h⟩ := remark_8_14 d σ ((8 * d * C₀) ^ q) hd hσ hσd (by positivity)
  refine ⟨C, hC, ?_⟩
  intro Ω _ Pr hPr X₀ h0 hos
  have hY : ∀ z, OsBound Pr (fun ω => (8 * d * X₀ ω z) ^ q) ((σ + d) / 2) ((8 * d * C₀) ^ q) := by
    intro z
    have h1 := (hos z).const_mul (c := 8 * d) (by positivity)
    have h2 := h1.rpow (fun ω => by have := h0 ω z; positivity) hq0
    have e : q * ((σ + d) / 2) / q = (σ + d) / 2 := by field_simp
    rw [e] at h2
    exact h2
  obtain ⟨hb, hae, -, -, -⟩ := h Pr hPr (fun ω z => (8 * d * X₀ ω z) ^ q)
    (fun ω z => Real.rpow_nonneg (by have := h0 ω z; positivity) q) hY
  exact ⟨hb, fun x => hae x⟩

/-! ## The small-radius estimate at a centre -/

/-- `c ≤ t^a` for `t ≥ c^{1/a}`, `c, a > 0`. -/
private theorem le_rpow_of_threshold_lg {c a t : ℝ} (hc : 0 < c) (ha : 0 < a)
    (ht : c ^ a⁻¹ ≤ t) : c ≤ t ^ a := by
  calc c = (c ^ a⁻¹) ^ a := (Real.rpow_inv_rpow hc.le ha.ne').symm
    _ ≤ t ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) ht ha.le

/-- **(8.71) at a centre where `X ⩽ r₀` is known** (AKM 21266-21420; erratum 8.20-large): the
proof of `green_gradient_small_radius_rate` with the hypothesis `X(x) ⩽ ½ t^{(1-θ)/2}` in place of
`r ⩾ X(x)^p`, for `r ∈ [X(x), t^{1/2-κ₀}]`. At the centres of the covering the envelope bound
(`latticeSupScale_le_of_envelopeScale_le`) gives `X(x_j) ⩽ r₀`. Here `θ` is Step 3's radius exponent
(erratum 8.20-E1). The constant `C` is chosen before `t, x, y`; above the threshold `T₀` this is
`green_gradient_small_radius_le` and `small_radius_rates_le`, below it `green_gradient_crude_le`.
Filled gap: the print writes `C(α, σ, d, Λ)` without saying where the constant is chosen; here `C`
depends only on the numbers and is chosen before the law, the Green function and the realization. -/
theorem green_gradient_centre_rate_uniform {Λ : ℝ} {CA CGf : ℝ → ℝ}
    {C₁ C81 C82 α α₁ α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82) (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82)
    (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA α₁) (hCG0 : 0 ≤ CGf α) (hα : 0 < α) (hα₁ : 0 < α₁)
    (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCg0 : 0 ≤ Cg) (hcB : 0 ≤ cB) (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH)
    (hε' : 0 < ε') (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε') (hγ : 0 < γ) (hγ' : 0 ≤ γ') (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ) (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2)
    (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2) (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {Y : Vec d → CoefficientField d Λ → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ},
      (IsParabolicGreenFunction a (Pg a) DxP DyP) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y)) →
      (IsNashAronsonBounded Λ (Pg a) CA) →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ x, 1 ≤ X x) →
      (∀ x, CaloricC11At S a (X x) C₁ x) →
      (∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K) →
      (∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K') →
      (∀ x r, X x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      (GreenGradientDecayAbove Λ DxP X CGf) →
      (∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
              dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
              homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
            CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
          ≤ Cg * gaussianDecay α₁ t w) →
      (Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
          CH * gaussianDecay α₂ t w) →
      ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
        X y ≤ Real.sqrt t → X x ≤ t ^ ((1 - θ) / 2) / 2 → ∀ r : ℝ, X x ≤ r →
          r ≤ t ^ (1 / 2 - κ₀) →
          MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
              (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
              (fun e => (S.corrector e).grad a) t z y) ≤
            C * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
              (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  -- the constants
  set K₁ := 32 * C82 * C81 * C₁ * CA α₁ + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * (1 + d * L)
    with hK₁
  set K₂ := (1 + d * L) * (4 * 2 ^ d) * (4 * C₁ * CA α₁ + CT) with hK₂
  set K₃ := (1 + d * L) * (4 * 2 ^ d) * cB with hK₃
  set K₄ := (1 + d * L) * (4 * 2 ^ d) * (d * K * Cg) with hK₄
  set K₅ := d * (2 * |K'| * (1 + correctorHeatAverageConst d)) * CH * (1 + 1 / (4 * ε'))
    with hK₅
  set Cm := K₁ + K₂ + 2 ^ (1 + δ' * ((d : ℝ) - σ)) * K₃ + 2 ^ γ * K₄ + K₅ with hCm
  set Cc := CGf α + (Cg + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH) * (1 + d * L) + K₅ with hCc
  set Ra := (4 * 2 ^ d * (d : ℝ) * K + 1) ^ γ⁻¹ with hRa
  set T₀ := max (max (max ((2 : ℝ) ^ (κ₀ * (1 - θ))⁻¹) ((4 : ℝ) ^ (θ / 2)⁻¹))
    ((8 : ℝ) ^ κ₀⁻¹)) (max ((2 * Ra) ^ ((1 - θ) / 2)⁻¹) 1) with hT₀
  have hℓ : 0 ≤ 1 + (d : ℝ) * L := by positivity
  have hC80 : 0 ≤ 2 * |K'| * (1 + correctorHeatAverageConst d) := by
    have := correctorHeatAverageConst_nonneg (d := d); positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; positivity
  have hK₅0 : 0 ≤ K₅ := by rw [hK₅]; positivity
  have hCm0 : 0 ≤ Cm := by
    rw [hCm]
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + δ' * ((d : ℝ) - σ))
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ
    positivity
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hT₀1 : 1 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT₀κ : 0 ≤ T₀ ^ κ := Real.rpow_nonneg (by linarith) _
  refine ⟨Cm + Cc * T₀ ^ κ, by positivity, fun {Pr} S {a} {Pg} {Y} {DxP DyP} {X} hP hDx hNA hφc hφg
    hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH t x y ht hY hXy hXr0 r hr1 hr2 => ?_⟩
  have ht0 : 0 < t := by linarith
  have hXx := hX1 x
  have hXr : X x ≤ r := hr1
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ (Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y)) := by
    have := gaussianDecay_nonneg (α := α) ht0 (x - y)
    have := one_le_envelopeConst (d := d) hα.le hε
    have := Real.sqrt_nonneg t
    positivity
  have htκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  have hrt : r ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact hr2.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  by_cases hbig : T₀ ≤ t
  · -- the conditions of Step 3
    have hTb : (4 : ℝ) ^ (θ / 2)⁻¹ ≤ t :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hbig)
    have hTc : (8 : ℝ) ^ κ₀⁻¹ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbig)
    have hTd : (2 * Ra) ^ ((1 - θ) / 2)⁻¹ ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbig)
    have hθ' : 0 < 1 - θ := by linarith
    have hb := le_rpow_of_threshold_lg (by norm_num) (by positivity) hTb
    have hc := le_rpow_of_threshold_lg (by norm_num) hκ₀ hTc
    have hRa0 : 0 < Ra := Real.rpow_pos_of_pos (by positivity) _
    have hd := le_rpow_of_threshold_lg (by positivity) (by positivity) hTd
    have hs : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
    have hpθ : 0 < t ^ ((1 - θ) / 2) := Real.rpow_pos_of_pos ht0 _
    -- `r₀ ≤ √t/8`
    have hr8 : t ^ ((1 - θ) / 2) / 2 ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ ((1 - θ) / 2) * t ^ (θ / 2) := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hb hpθ.le
      linarith
    -- `ρ ≤ √t/8`
    have hρ : t ^ (1 / 2 - κ₀) ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ (1 / 2 - κ₀) * t ^ κ₀ := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      have h0 : 0 ≤ t ^ (1 / 2 - κ₀) := Real.rpow_nonneg ht0.le _
      rw [e]
      have := mul_le_mul_of_nonneg_left hc h0
      linarith
    -- the absorption
    have habs : 2 * 2 ^ d * (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 1 / 2 := by
      have hr0' : Ra ≤ t ^ ((1 - θ) / 2) / 2 := by linarith
      have h1 : (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ Ra ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hRa0 hr0' (by linarith)
      have h2 : Ra ^ (-γ) = (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ := by
        rw [Real.rpow_neg hRa0.le, hRa, Real.rpow_inv_rpow (by positivity) hγ.ne']
      rw [h2] at h1
      have hM0 : 0 ≤ 2 * 2 ^ d * (d : ℝ) * K := by positivity
      have h3 : 2 * 2 ^ d * (d : ℝ) * K * (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hM0).trans h3
    -- Step 3
    set δ := min (ε * t) 1 with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) one_pos
    have hδt : δ ≤ ε * t := min_le_left _ _
    have hδX : δ ≤ X x ^ 2 := (min_le_right _ _).trans (one_le_pow₀ hXx)
    have hYy : Y y a ≤ Real.sqrt (t / 2) := hY
    obtain hsm := green_gradient_small_radius_le (ρ := t ^ (1 / 2 - κ₀)) S h81 h82 hC81 hC82 hC₁
      hP (hDx y) hNA hCA hφc hφg (hC11 x) hα.le hα₁ hα₁Λ hε hεα ht0 (by linarith) hδ0 hδt hδX hK
      (hosc x) hCT0 hCT hCg0 (hCg t ht0 (x - y)) h870 hcB hκ hYy hXr0 hr8 habs hρ hL hCH0 hε'
      hεα₂ (hH t ht0) (hoscy y) hγ' hXy (fun r h1 _ => (hDφ x r h1).1)
      (fun r h1 _ => (hDφ x r h1).2) r hXr hr2
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    have hrate := small_radius_rates_le (t := t) (θ := θ) (γ := γ) (γ' := γ') (δ' := δ')
      (D := (d : ℝ) - σ) (κ := κ) (κ₀ := κ₀) ht hK₁0 hK₂0 hK₃0 hK₄0 hK₅0 h0 h1 h2 h3 h4
    calc _ ≤ Cm * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          mul_le_mul_of_nonneg_right hrate hu0
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htκ) hu0
          have := mul_nonneg hCc0 hT₀κ
          linarith
  · -- the bounded times
    rw [not_le] at hbig
    have hαΛ : α < Λ⁻¹ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    have hαα₁ : α ≤ α₁ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    obtain ⟨hGDm, hGDb⟩ := hGD α hα hαΛ t ht0 y x r hXr hrt
    have hcr := green_gradient_crude_le S ht hr0 hrt hL hCH0 hα.le hε hε' hεα₂ (hH t ht0) hφc
      ((hDφ x r hXr).1) ((hDφ x r hXr).2) (hoscy y) hγ' hXy hαα₁ hCg0 (hCg t ht0 (x - y)) hCG0
      hGDm hGDb
    refine ⟨hcr.1, hcr.2.trans ?_⟩
    have hT : 1 ≤ T₀ ^ κ * t ^ (-κ) := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), one_mul]
      exact Real.rpow_le_rpow ht0.le hbig.le hκ0
    have hcc : Cc ≤ Cc * T₀ ^ κ * t ^ (-κ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hCc0 hT
    calc _ ≤ Cc * ((Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          le_rfl
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          have := mul_nonneg hCm0 htκ
          rw [add_mul]
          linarith

/-- **(8.71) at a centre where `X ⩽ r₀` is known, for one realization**: the corollary of
`green_gradient_centre_rate_uniform` (AKM 21266-21420; erratum 8.20-large). -/
theorem green_gradient_centre_rate {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ} {Y : Vec d → CoefficientField d Λ → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA CGf : ℝ → ℝ} {X : Vec d → ℝ}
    {C₁ C81 C82 α α₁ α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁)
    (hP : IsParabolicGreenFunction a (Pg a) DxP DyP)
    (hDx : ∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
      HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hX1 : ∀ x, 1 ≤ X x) (hC11 : ∀ x, CaloricC11At S a (X x) C₁ x)
    (hosc : ∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K)
    (hoscy : ∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K')
    (hDφ : ∀ x r, X x ≤ r → (∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
      ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hGD : GreenGradientDecayAbove Λ DxP X CGf) (hCG0 : 0 ≤ CGf α)
    (hα : 0 < α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
      r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
        |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
            dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
            homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
          CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2)
    (hCg0 : 0 ≤ Cg)
    (hCg : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
        ≤ Cg * gaussianDecay α₁ t w)
    (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH) (hε' : 0 < ε')
    (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hH : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
        CH * gaussianDecay α₂ t w)
    (hγ : 0 < γ) (hγ' : 0 ≤ γ') (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ)
    (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2) (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2)
    (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
      X y ≤ Real.sqrt t → X x ≤ t ^ ((1 - θ) / 2) / 2 → ∀ r : ℝ, X x ≤ r →
        r ≤ t ^ (1 / 2 - κ₀) →
        MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
            (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
            (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
            (fun e => (S.corrector e).grad a) t z y) ≤
          C * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
            (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  obtain ⟨C, hC, hU⟩ := green_gradient_centre_rate_uniform (CA := CA) (CGf := CGf) (α₂ := α₂)
    (K' := K') (CT := CT) (Cg := Cg) (CH := CH) h81 h82 hC81 hC82 hC₁ hCA hCG0 hα hα₁ hα₁Λ hε hεα hK
    hCT0 hCg0 hcB hκ hL hCH0 hε' hεα₂ hγ hγ' hθ0 hθ1 hκ₀ hκ0 h0 h1 h2 h3 h4
  exact ⟨C, hC, hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH⟩

/-! ## (8.71) for all radii -/

/-- **(8.71) for all `r ∈ [E(x), √t/2]`** (AKM 21266-21432; ROUTE DEVIATION, erratum 8.20-large,
with Step 3's radius exponent `θ` of erratum 8.20-E1): for one realization with the corrector scale
`X = latticeSupScale X₀` (`X₀ ⩾ 1`) and the envelope scale `E` of power `q`, `q(1 - θ) ⩾ 1`, and the
hypotheses of `green_gradient_centre_rate` at the Gaussian exponent `α₀ ⩾ α(1 + η)²`, there is `C`,
chosen before `t, x, y`, such that for `t ⩾ 1`, `Y(y) ⩽ √(t/2)`, `E(y) ⩽ √t` and
`r ∈ [E(x), √t/2]`, `‖∇ₓP(t, ·, y) - ∇ₓH(t, ·, y)‖_{L̲²(B_r(x))} ⩽ C t^{-κ} t^{-1/2} G_α(x - y)`.
For `r ⩽ ρ = t^{1/2-κ₀}` the estimate at `x`; for `r > ρ` the covering of `B_r(x)` by balls
`B_ρ(x_j)`, `|x_j - x| ⩽ 2dr ⩽ d√t`. At every centre `X(x_j) ⩽ r₀ ⩽ ρ` (the envelope bound,
`κ₀ ⩽ θ/2`), and the Gaussian moves from `x_j` to `x` by `gaussian_shift_le`. Filled gap: the
print writes `C(α, σ, d, Λ)` without saying where the constant is chosen; here `C` depends only on
the numbers and is chosen before the law, the Green function and the realization. -/
theorem green_gradient_envelope_rate_uniform {Λ : ℝ} {CA CGf : ℝ → ℝ}
    {C₁ C81 C82 α α₀ α₁ η q α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82) (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82)
    (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA α₁) (hCG0 : 0 ≤ CGf α₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε) (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCg0 : 0 ≤ Cg) (hcB : 0 ≤ cB) (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH)
    (hε' : 0 < ε') (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε') (hγ : 0 < γ) (hγ' : 0 ≤ γ')
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ) (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2)
    (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2) (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) (hd : 1 ≤ d)
    (hq : 1 ≤ q * (1 - θ)) (hκ₀θ : κ₀ ≤ θ / 2) (hα : 0 < α) (hη : 0 < η)
    (hηα : α * (1 + η) ^ 2 ≤ α₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {Y : Vec d → CoefficientField d Λ → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ}
      {X₀ : LatticeIndex d → ℝ},
      (IsParabolicGreenFunction a (Pg a) DxP DyP) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y)) →
      (IsNashAronsonBounded Λ (Pg a) CA) →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ x, 1 ≤ X x) →
      (∀ x, CaloricC11At S a (X x) C₁ x) →
      (∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K) →
      (∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K') →
      (∀ x r, X x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      (GreenGradientDecayAbove Λ DxP X CGf) →
      (∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
              dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
              homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
            CT * envelopeConst d α₀ ε * t⁻¹ * gaussianDecay α₀ t (x - y) * r ^ 2) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
          ≤ Cg * gaussianDecay α₁ t w) →
      (Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
          CH * gaussianDecay α₂ t w) →
      (∀ x, X x = latticeSupScale X₀ x) →
      (∀ z, 1 ≤ X₀ z) →
      (∀ x, BddAbove (range fun z => 2 * d * (8 * d * X₀ z) ^ q -
        euclideanNorm (x - latticeShift z))) →
      ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
        theorem820EnvelopeScale q X₀ y ≤ Real.sqrt t → ∀ r : ℝ, theorem820EnvelopeScale q X₀ x ≤ r →
          r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
              (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
              (fun e => (S.corrector e).grad a) t z y) ≤
            C * t ^ (-κ) * ((Real.sqrt t)⁻¹ * gaussianDecay α t (x - y)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ' : 0 < 1 - θ := by linarith
  have hq0 : 0 < q := by
    by_contra h
    rw [not_lt] at h
    have : q * (1 - θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hθ'.le
    linarith
  have hq1 : 1 ≤ q := by
    have : q * (1 - θ) ≤ q := mul_le_of_le_one_right hq0.le (by linarith)
    linarith
  obtain ⟨C₀, hC₀, hU⟩ := green_gradient_centre_rate_uniform (CA := CA) (CGf := CGf) (K' := K')
    h81 h82 hC81 hC82 hC₁ hCA hCG0 hα₀ hα₁ hα₁Λ hε hεα hK hCT0 hCg0 hcB hκ hL hCH0 hε' hεα₂ hγ hγ'
    hθ0 hθ1 hκ₀ hκ0 h0 h1 h2 h3 h4
  set Ke := envelopeConst d α₀ ε with hKe
  set Ks := envelopeConst d α η with hKs
  have hKe0 : 0 ≤ Ke := (zero_le_one.trans (one_le_envelopeConst (d := d) hα₀.le hε))
  have hKs0 : 0 ≤ Ks := (zero_le_one.trans (one_le_envelopeConst (d := d) hα.le hη))
  set A := Real.sqrt ((5 * d) ^ d) with hA
  have hA1 : 1 ≤ A := by
    rw [hA, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by linarith))
  refine ⟨A * (C₀ * (Ke * Ks)), by positivity, fun {Pr} S {a} {Pg} {Y} {DxP DyP} {X} {X₀} hP hDx
    hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH hX hX₀ hbE t x y ht hY hEy r hr1 hr2 =>
    ?_⟩
  have hcore := hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH
  have hX₀0 : ∀ z, 0 ≤ X₀ z := fun z => zero_le_one.trans (hX₀ z)
  have hXE : ∀ x, X x ≤ theorem820EnvelopeScale q X₀ x := fun x => by
    rw [hX x]; exact latticeSupScale_le_envelopeScale hd hX₀ hq1 (hbE x)
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hG0 : 0 ≤ gaussianDecay α t (x - y) := gaussianDecay_nonneg ht0 _
  have htκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  set M := C₀ * t ^ (-κ) * ((Real.sqrt t)⁻¹ * (Ke * (Ks * gaussianDecay α t (x - y)))) with hM
  have hM0 : 0 ≤ M := by positivity
  have hXy : X y ≤ Real.sqrt t := (hXE y).trans hEy
  have hEx : theorem820EnvelopeScale q X₀ x ≤ Real.sqrt t / 2 := hr1.trans hr2
  -- the envelope bound at the centres
  have hXc : ∀ c, euclideanNorm (c - x) ≤ d * Real.sqrt t → X c ≤ t ^ ((1 - θ) / 2) / 2 :=
    fun c hc => by
      rw [hX c]
      exact latticeSupScale_le_of_envelopeScale_le hd hX₀0 hθ0 hθ1 hq (hbE x) ht hEx hc
  -- the estimate at a centre, moved to `x`
  have hcen : ∀ c, euclideanNorm (c - x) ≤ d * Real.sqrt t → ∀ r' : ℝ, X c ≤ r' →
      r' ≤ t ^ (1 / 2 - κ₀) →
      MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
        (volume.restrict (ball c r')) ∧
      vectorRms volume (ball c r') (fun z => DxP t z y - greenTwoScaleExpansionGrad
          (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
          (fun e => (S.corrector e).grad a) t z y) ≤ M := by
    intro c hc r' hr'1 hr'2
    obtain ⟨hm, hb⟩ := hcore t c y ht hY hXy (hXc c hc) r' hr'1 hr'2
    refine ⟨hm, hb.trans ?_⟩
    have hsh : gaussianDecay α₀ t (c - y) ≤ Ks * gaussianDecay α t (x - y) := by
      have h := gaussian_shift_le (d := d) (τ := t) hα.le hη hηα ht0 (by linarith)
        (by nlinarith [mul_pos hη ht0]) (x := x) (x' := c) (y := y)
        (by rw [add_mul, one_mul]; linarith)
      unfold gaussianDecay
      exact h
    have h1 : 0 ≤ C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke := by positivity
    calc C₀ * t ^ (-κ) * ((Real.sqrt t)⁻¹ * (Ke * gaussianDecay α₀ t (c - y)))
        = C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke * gaussianDecay α₀ t (c - y) := by ring
      _ ≤ C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke * (Ks * gaussianDecay α t (x - y)) :=
          mul_le_mul_of_nonneg_left hsh h1
      _ = M := by rw [hM]; ring
  have hMC : A * M = A * (C₀ * (Ke * Ks)) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
      gaussianDecay α t (x - y)) := by rw [hM]; ring
  set ρ := t ^ (1 / 2 - κ₀) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos ht0 _
  by_cases hrρ : r ≤ ρ
  · have hxx : euclideanNorm (x - x) ≤ d * Real.sqrt t := by
      rw [sub_self]
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]; positivity
    obtain ⟨hm, hb⟩ := hcen x hxx r ((hXE x).trans hr1) hrρ
    refine ⟨hm, hb.trans ?_⟩
    rw [← hMC]
    exact le_mul_of_one_le_left hM0 hA1
  · rw [not_le] at hrρ
    have hr0 : 0 < r := hρ0.trans hrρ
    have hr0' : r ≤ Real.sqrt t / 2 := hr2
    have hr₀ρ : t ^ ((1 - θ) / 2) / 2 ≤ ρ := by
      have h1 : t ^ ((1 - θ) / 2) ≤ ρ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      have h2 : 0 ≤ t ^ ((1 - θ) / 2) := Real.rpow_nonneg ht0.le _
      linarith
    have h := vectorRms_ball_le_of_centres hd hρ0 hrρ.le hM0 (fun c hc => by
      have hc' : euclideanNorm (c - x) ≤ d * Real.sqrt t := by
        have := mul_le_mul_of_nonneg_left hr0' (show (0 : ℝ) ≤ 2 * d by positivity)
        linarith
      exact hcen c hc' ρ ((hXc c hc').trans hr₀ρ) le_rfl)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hMC]

/-- **(8.71) for all `r ∈ [E(x), √t/2]`, for one realization**: the corollary of
`green_gradient_envelope_rate_uniform` (AKM 21266-21432; ROUTE DEVIATION, errata 8.20-large and
8.20-E1). -/
theorem green_gradient_envelope_rate {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ} {Y : Vec d → CoefficientField d Λ → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA CGf : ℝ → ℝ} {X : Vec d → ℝ}
    {X₀ : LatticeIndex d → ℝ}
    {C₁ C81 C82 α α₀ α₁ η q α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁)
    (hP : IsParabolicGreenFunction a (Pg a) DxP DyP)
    (hDx : ∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
      HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hX1 : ∀ x, 1 ≤ X x) (hC11 : ∀ x, CaloricC11At S a (X x) C₁ x)
    (hosc : ∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K)
    (hoscy : ∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K')
    (hDφ : ∀ x r, X x ≤ r → (∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
      ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hGD : GreenGradientDecayAbove Λ DxP X CGf) (hCG0 : 0 ≤ CGf α₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
      r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
        |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
            dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
            homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
          CT * envelopeConst d α₀ ε * t⁻¹ * gaussianDecay α₀ t (x - y) * r ^ 2)
    (hCg0 : 0 ≤ Cg)
    (hCg : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
        ≤ Cg * gaussianDecay α₁ t w)
    (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH) (hε' : 0 < ε')
    (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hH : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
        CH * gaussianDecay α₂ t w)
    (hγ : 0 < γ) (hγ' : 0 ≤ γ') (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ)
    (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2) (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2)
    (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2)
    (hd : 1 ≤ d) (hX : ∀ x, X x = latticeSupScale X₀ x) (hX₀ : ∀ z, 1 ≤ X₀ z)
    (hbE : ∀ x, BddAbove (range fun z => 2 * d * (8 * d * X₀ z) ^ q -
      euclideanNorm (x - latticeShift z)))
    (hq : 1 ≤ q * (1 - θ)) (hκ₀θ : κ₀ ≤ θ / 2) (hα : 0 < α) (hη : 0 < η)
    (hηα : α * (1 + η) ^ 2 ≤ α₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
      theorem820EnvelopeScale q X₀ y ≤ Real.sqrt t → ∀ r : ℝ, theorem820EnvelopeScale q X₀ x ≤ r →
        r ≤ Real.sqrt t / 2 →
        MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
            (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
            (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
            (fun e => (S.corrector e).grad a) t z y) ≤
          C * t ^ (-κ) * ((Real.sqrt t)⁻¹ * gaussianDecay α t (x - y)) := by
  obtain ⟨C, hC, hU⟩ := green_gradient_envelope_rate_uniform (CA := CA) (CGf := CGf) (α₂ := α₂)
    (K' := K') (CT := CT) (Cg := Cg) (CH := CH) (q := q) h81 h82 hC81 hC82 hC₁ hCA hCG0 hα₀ hα₁ hα₁Λ
    hε hεα hK hCT0 hCg0 hcB hκ hL hCH0 hε' hεα₂ hγ hγ' hθ0 hθ1 hκ₀ hκ0 h0 h1 h2 h3 h4 hd hq hκ₀θ hα
    hη hηα
  exact ⟨C, hC, hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH hX hX₀ hbE⟩

/-! ## The exponents and the instance for one realization -/

/-- **Step 3's radius exponent** (erratum 8.20-E1): `θ₃ = min(θ, δ'(d - σ), (d - σ)/(4d))`. -/
def theorem820RadiusExponent (d : ℕ) (θ δ' σ : ℝ) : ℝ :=
  min (min θ (δ' * ((d : ℝ) - σ))) (((d : ℝ) - σ) / (4 * d))

/-- **The power of the envelope scale** (erratum 8.20-large): `q = 1/(1 - θ₃)`. -/
def theorem820EnvelopePower (d : ℕ) (θ δ' σ : ℝ) : ℝ :=
  1 / (1 - theorem820RadiusExponent d θ δ' σ)

/-- **The rate of Step 3** ("after shrinking δ", AKM 21364, 21418; erratum 8.20-E1):
`κ = min(θ₃/2, δ'(d - σ)/2, γ(1 - θ₃)/2)`, also the covering exponent `κ₀ = κ ⩽ θ₃/2`. -/
def theorem820StepThreeRate (d : ℕ) (θ δ' σ γ : ℝ) : ℝ :=
  min (min (theorem820RadiusExponent d θ δ' σ / 2) (δ' * ((d : ℝ) - σ) / 2))
    (γ * (1 - theorem820RadiusExponent d θ δ' σ) / 2)

/-- **(8.71) above the scale `max(E, √2 Y₀)`, with the constant before the law** (AKM 21266-21432;
ROUTE DEVIATION, errata 8.20-large and 8.20-E1). With the lattice family `Yl` of
`Theorem820ScaleAt` (corrector exponent `θc`, `X = latticeSupScale (Yl a)`), (8.70) above `Y₀`
with exponent `δ'` (`h870`), Step 1's exponent `θ > 0`, the exponents fixed as
`θ₃ = theorem820RadiusExponent`, `q = 1/(1 - θ₃)`, `κ = κ₀ = theorem820StepThreeRate` and
`δ(d - σ) ⩽ κ`: there is `c` with `Theorem820GradientAbove` for the scale `max(E, √2 Y₀)`. (3.85),
(3.94) and (8.52) come from `Theorem820ScaleAt`; the bounds of `P̄_{ā}` are the law-free ones
(`exists_homogenizedHeatKernel_taylor_le`, `exists_gradient_homogenizedHeatKernel_le_gaussianDecay`,
`exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay`) applied to `ā`. Named hypotheses: the
`C^{1,1}` estimate (`CaloricC11At`), the corrector gradients (`hDφ`), (8.70).
Filled gap (lead-approved, ra194 Note 2): the factor `√2` in the scale gives `√(t/2) ⩾ Y₀(y)`,
which (8.70) on `Q_r(t, x)` at times below `t` needs. Filled gap: the print writes
`C(α, σ, d, Λ)` without saying where the constant is chosen; here `c` depends only on the numbers
(`d, Λ`, the Gaussian exponents, the constants of Lemmas 8.1, 8.2, of the `C^{1,1}` estimate, of
the corrector bounds, of (8.52) and of (8.70)) and is chosen before the law, the Green function and
the realization. -/
theorem theorem820GradientAbove_of_envelope_uniform {Λ : ℝ} {CA CG : ℝ → ℝ}
    {C₁ C81 C82 α α₀ α₁ α₂ η ε ε' θ θc K L δ' δ σ cB : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hΛ : 0 ≤ Λ) (hCA : 0 ≤ CA α₁)
    (hd : 1 ≤ d) (hCG0 : 0 ≤ CG α₀) (hα : 0 < α) (hη : 0 < η) (hηα : α * (1 + η) ^ 2 ≤ α₀)
    (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hα₂ : 0 < α₂) (hα₂Λ : α₂ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hε' : 0 < ε') (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hcB : 0 ≤ cB)
    (hδ' : 0 < δ') (hσ : 0 < σ) (hσd : σ < d) (hθ : 0 < θ) (hθc : 0 < θc)
    (hδ : δ * ((d : ℝ) - σ) ≤ theorem820StepThreeRate d θ δ' σ θc) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
      {Yl : CoefficientField d Λ → LatticeIndex d → ℝ} {Y₀ : Vec d → CoefficientField d Λ → ℝ}
      {CE : ℝ → ℝ},
      LawHypotheses Pr → IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DPg a τ w y)) →
      IsNashAronsonBounded Λ (Pg a) CA →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ z, 1 ≤ Yl a z) →
      BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      (∀ x, BddAbove (range fun z =>
        2 * d * (8 * d * Yl a z) ^ theorem820EnvelopePower d θ δ' σ -
        euclideanNorm (x - latticeShift z))) →
      Theorem820ScaleAt S DPg DyPg Yl θc K CG CE a →
      (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) →
      (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      Theorem820PointwiseAbove S Pg Y₀ δ' σ cB α₁ a →
      Theorem820GradientAbove S DPg
        (fun x a' => max (theorem820EnvelopeScale (theorem820EnvelopePower d θ δ' σ) (Yl a') x)
          (Real.sqrt 2 * Y₀ x a')) δ σ c α a := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) - σ := by linarith
  set θ₃ := theorem820RadiusExponent d θ δ' σ with hθ₃
  set q := theorem820EnvelopePower d θ δ' σ with hqdef
  set κ := theorem820StepThreeRate d θ δ' σ θc with hκdef
  have hδD : 0 < δ' * ((d : ℝ) - σ) := mul_pos hδ' hD
  have hθ₃θ : θ₃ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ₃δ : θ₃ ≤ δ' * ((d : ℝ) - σ) := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₃d : θ₃ ≤ ((d : ℝ) - σ) / (4 * d) := min_le_right _ _
  have hθ₃0 : 0 < θ₃ := lt_min (lt_min hθ hδD) (div_pos hD (by linarith))
  have hθ₃1 : θ₃ < 1 := by
    have : ((d : ℝ) - σ) / (4 * d) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hq : 1 ≤ q * (1 - θ₃) := by
    rw [hqdef, theorem820EnvelopePower, ← hθ₃, div_mul_cancel₀ (1 : ℝ) (by linarith)]
  have hq1 : 1 ≤ q := by
    rw [hqdef, theorem820EnvelopePower, ← hθ₃, le_div_iff₀ (by linarith)]
    linarith
  have hκ1 : κ ≤ θ₃ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ δ' * ((d : ℝ) - σ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ θc * (1 - θ₃) / 2 := min_le_right _ _
  have hκ0' : 0 < κ := lt_min (lt_min (by linarith) (by linarith))
    (by have := mul_pos hθc (show 0 < 1 - θ₃ by linarith); linarith)
  have h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ₃ / 2 := by linarith
  have h4 : κ ≤ θc / 2 := by
    have : θc * (1 - θ₃) ≤ θc := by nlinarith
    linarith
  have hα₀ : 0 < α₀ := by
    have : 0 < α * (1 + η) ^ 2 := by positivity
    linarith
  obtain ⟨CT, hCT0, hCTf⟩ := exists_homogenizedHeatKernel_taylor_le (d := d) (Λ := Λ)
    ⟨hα₁, hα₁Λ⟩ hα₀.le hε hεα
  obtain ⟨Cg, hCg0, hCgf⟩ := exists_gradient_homogenizedHeatKernel_le_gaussianDecay (d := d)
    (Λ := Λ) ⟨hα₁, hα₁Λ⟩
  obtain ⟨CH, hCH0, hHf⟩ := exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay (d := d)
    (Λ := Λ) ⟨hα₂, hα₂Λ⟩
  obtain ⟨C, hC, hU⟩ := green_gradient_envelope_rate_uniform (CA := CA) (CGf := CG) (K' := K)
    (α := α) (κ₀ := κ) h81 h82 hC81 hC82 hC₁ hCA hCG0 hα₀ hα₁ hα₁Λ hε hεα hK hCT0 hCg0 hcB hδD.le
    hL hCH0 hε' hεα₂ hθc hθc.le hθ₃0 hθ₃1 hκ0' hκ0'.le le_rfl hκ1 h2 hκ3 h4 hd hq hκ1 hα hη hηα
  refine ⟨C, hC, fun {Pr} S {a} {Pg} {DPg DyPg} {Yl} {Y₀} {CE} hLaw hP hDx hNA hφc hφg hY1 hbdd hbE
    hscale hC11 hDφ h870 => ?_⟩
  obtain ⟨⟨cd, hcd, hcorr⟩, hGD, -⟩ := hscale
  have : IsProbabilityMeasure Pr := hLaw.1
  have hsymm := homogenizedMatrix_transpose hLaw hΛ
  have hA : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := by
    rw [← S.homogenized_eq_homogenizedMatrix hLaw hΛ]
    exact S.homogenizedMatrixBounds hΛ
  have hCT := hCTf _ hsymm hA
  have hCg := hCgf _ hsymm hA
  have hH := hHf _ hsymm hA
  have hosc : ∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x
      (latticeSupScale (Yl a) x) θc K := fun x r hr k => by
    have h := (hcorr x).2.1 r hr k
    rw [hcd k] at h
    exact h
  have hoscy : ∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y
      (latticeSupScale (Yl a) y) θc K := fun y r hr k => by
    have h := (hcorr y).1 r hr k
    rw [hcd k] at h
    exact h
  have hX1 : ∀ x, 1 ≤ latticeSupScale (Yl a) x := one_le_latticeSupScale hd hbdd hY1
  have hmain := hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH (fun _ => rfl)
    hY1 hbE
  intro x y t ht hY r hr1 hr2
  have hEy : theorem820EnvelopeScale q (Yl a) y ≤ Real.sqrt t := (le_max_left _ _).trans hY
  have hst1 : 1 ≤ Real.sqrt t :=
    (hX1 y).trans ((latticeSupScale_le_envelopeScale hd hY1 hq1 (hbE y)).trans hEy)
  have ht1 : 1 ≤ t := by
    have h := mul_le_mul hst1 hst1 zero_le_one (by linarith)
    rw [Real.mul_self_sqrt ht.le, one_mul] at h
    exact h
  have hY₀ : Y₀ y a ≤ Real.sqrt (t / 2) := by
    have h := (le_max_right _ _).trans hY
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    rw [Real.sqrt_div' t (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ h2]
    linarith
  have hEx : theorem820EnvelopeScale q (Yl a) x ≤ r := (le_max_left _ _).trans hr1
  obtain ⟨hm, hb⟩ := hmain t x y ht1 hY₀ hEy r hEx hr2
  refine ⟨hm, hb.trans ?_⟩
  have hG0 : 0 ≤ gaussianDecay α t (x - y) := gaussianDecay_nonneg ht _
  have e : (Real.sqrt t)⁻¹ = t ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg ht.le]
  have hpow : t ^ (-κ) ≤ t ^ (-δ * ((d : ℝ) - σ)) := by
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    have : -δ * ((d : ℝ) - σ) = -(δ * ((d : ℝ) - σ)) := by ring
    rw [this]
    linarith
  rw [e]
  calc C * t ^ (-κ) * (t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y))
      = C * t ^ (-κ) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y) := by ring
    _ ≤ C * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC) (Real.rpow_nonneg ht.le _)) hG0

/-- **(8.71) above the scale `max(E, √2 Y₀)`, for one realization**: the corollary of
`theorem820GradientAbove_of_envelope_uniform` (AKM 21266-21432; ROUTE DEVIATION, errata
8.20-large and 8.20-E1). -/
theorem theorem820GradientAbove_of_envelope {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Yl : CoefficientField d Λ → LatticeIndex d → ℝ} {Y₀ : Vec d → CoefficientField d Λ → ℝ}
    {CA CG CE : ℝ → ℝ} {C₁ C81 C82 α α₀ α₁ α₂ η ε ε' θ θc K L δ' δ σ cB : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hLaw : LawHypotheses Pr) (hΛ : 0 ≤ Λ)
    (hP : IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a))
    (hDx : ∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
      HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DPg a τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hd : 1 ≤ d) (hY1 : ∀ z, 1 ≤ Yl a z)
    (hbdd : BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)))
    (hbE : ∀ x, BddAbove (range fun z =>
      2 * d * (8 * d * Yl a z) ^ theorem820EnvelopePower d θ δ' σ -
      euclideanNorm (x - latticeShift z)))
    (hscale : Theorem820ScaleAt S DPg DyPg Yl θc K CG CE a)
    (hC11 : ∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x)
    (hDφ : ∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
      ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hCG0 : 0 ≤ CG α₀) (hα : 0 < α) (hη : 0 < η) (hηα : α * (1 + η) ^ 2 ≤ α₀)
    (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hα₂ : 0 < α₂) (hα₂Λ : α₂ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hε' : 0 < ε') (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h870 : Theorem820PointwiseAbove S Pg Y₀ δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hδ' : 0 < δ') (hσ : 0 < σ) (hσd : σ < d) (hθ : 0 < θ) (hθc : 0 < θc)
    (hδ : δ * ((d : ℝ) - σ) ≤ theorem820StepThreeRate d θ δ' σ θc) :
    ∃ c : ℝ, Theorem820GradientAbove S DPg
      (fun x a' => max (theorem820EnvelopeScale (theorem820EnvelopePower d θ δ' σ) (Yl a') x)
        (Real.sqrt 2 * Y₀ x a')) δ σ c α a := by
  obtain ⟨c, -, hU⟩ := theorem820GradientAbove_of_envelope_uniform (CA := CA) (CG := CG)
    (C₁ := C₁) h81 h82 hC81 hC82 hC₁ hΛ hCA hd hCG0 hα hη hηα hα₁ hα₁Λ hα₂ hα₂Λ hε hεα hε' hεα₂ hK
    hL hcB hδ' hσ hσd hθ hθc hδ
  exact ⟨c, hU S hLaw hP hDx hNA hφc hφg hY1 hbdd hbE hscale hC11 hDφ h870⟩

end QSH
