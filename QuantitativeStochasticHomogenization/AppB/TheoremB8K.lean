import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.AppB.TheoremB8

/-!
# Theorem B.8 for every `k`: the global Sobolev inequality in `W^{k,p}(ℝ^d)`

Armstrong–Kuusi–Mourrat, Appendix B, Theorem B.8: for `k ≥ 1` and `p ∈ [1, d/k)` there is
`C(k, p, d)` such that every `v ∈ W^{k,p}(ℝ^d)` satisfies
`‖v‖_{L^{dp/(d-kp)}(ℝ^d)} ≤ C ‖v‖_{W^{k,p}(ℝ^d)}` (B.6). The case `k = 1` is `theorem_B_8_one`.

The book prints no proof (AKM 28266, "They can be found in [96]"). The proof here is by induction on
`k`: each `g l`, `|l| ≤ k`, of a `W^{k+1,p}` family is in `W^{1,p}(ℝ^d)`, hence in `L^{p₁}`,
`p₁ = dp/(d - p)`, by `theorem_B_8_one`; so the family is a `W^{k,p₁}` family with norm at most
`2 C ‖v‖_{W^{k+1,p}}` (`IsWkp.lift_exponent`), and `k p₁ < d`, `dp₁/(d - kp₁) = dp/(d - (k+1)p)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The sum over lists of length `j + 1` splits off the head: `Σ_w Σ_i a (i :: w) = Σ_{|w'| = j+1}
a w'`. -/
theorem appB_sum_sum_cons_ofFn {M : Type*} [AddCommMonoid M] {j : ℕ} (a : List (Fin d) → M) :
    ∑ w : Fin j → Fin d, ∑ i : Fin d, a (i :: List.ofFn w) =
      ∑ w : Fin (j + 1) → Fin d, a (List.ofFn w) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d) _ _ fun w => by
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The `W^{1,p}` norms of the `g l`, `|l| ≤ k`, sum to at most twice the norm (B.1) of order
`k + 1`. -/
theorem sum_w1pNorm_le_wkpNorm (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ)
    (g : List (Fin d) → Vec d → ℝ) :
    ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
        w1pNorm U p (g (List.ofFn w)) (fun x i => g (i :: List.ofFn w) x) ≤
      2 * wkpNorm U p (k + 1) g := by
  set a : List (Fin d) → ℝ≥0∞ := fun l => eLpNorm (g l) p (volume.restrict U)
  have h1 : ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) ≤
      wkpNorm U p (k + 1) g :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))
  have h2 : ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, ∑ i : Fin d, a (i :: List.ofFn w) ≤
      wkpNorm U p (k + 1) g := by
    simp_rw [appB_sum_sum_cons_ofFn a]
    rw [wkpNorm, Finset.sum_range_succ' _ (k + 1)]
    exact le_self_add
  calc ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
        w1pNorm U p (g (List.ofFn w)) (fun x i => g (i :: List.ofFn w) x)
      = ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) +
          ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, ∑ i : Fin d,
            a (i :: List.ofFn w) := by
        simp only [w1pNorm, a, Finset.sum_add_distrib]
    _ ≤ wkpNorm U p (k + 1) g + wkpNorm U p (k + 1) g := add_le_add h1 h2
    _ = 2 * wkpNorm U p (k + 1) g := (two_mul _).symm

/-- One step of the induction: by `theorem_B_8_one`, a `W^{k+1,p}(ℝ^d)` family is a
`W^{k,p₁}(ℝ^d)` family, `p₁ = dp/(d - p)`, with norm at most `2 C ‖v‖_{W^{k+1,p}}`. -/
theorem IsWkp.lift_exponent (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp Set.univ (ENNReal.ofReal p) (k + 1) v g →
        IsWkp Set.univ (ENNReal.ofReal (d * p / (d - p))) k v g ∧
          wkpNorm Set.univ (ENNReal.ofReal (d * p / (d - p))) k g ≤
            ENNReal.ofReal C * wkpNorm Set.univ (ENNReal.ofReal p) (k + 1) g := by
  obtain ⟨C, hC, hS⟩ := theorem_B_8_one p hp hpd
  refine ⟨2 * C, by positivity, fun k v g hv => ?_⟩
  have hbd : ∀ l : List (Fin d), l.length ≤ k →
      eLpNorm (g l) (ENNReal.ofReal (d * p / (d - p))) volume ≤
        ENNReal.ofReal C * w1pNorm Set.univ (ENNReal.ofReal p) (g l) (fun x i => g (i :: l) x) :=
    fun l hl => hS _ _ (hv.isW1p (by omega))
  refine ⟨⟨hv.nil, fun l hl => ?_, fun l i hl => hv.weak l i (by omega)⟩, ?_⟩
  · have hw := hv.isW1p (l := l) (by omega)
    have hfin : w1pNorm Set.univ (ENNReal.ofReal p) (g l) (fun x i => g (i :: l) x) < ⊤ := by
      refine ENNReal.add_lt_top.2 ⟨hw.1.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => ?_⟩
      exact (hw.2.1.eval i).eLpNorm_lt_top
    rw [Measure.restrict_univ]
    exact (hbd l hl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  · calc wkpNorm Set.univ (ENNReal.ofReal (d * p / (d - p))) k g
        ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, ENNReal.ofReal C *
            w1pNorm Set.univ (ENNReal.ofReal p) (g (List.ofFn w))
              (fun x i => g (i :: List.ofFn w) x) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => ?_
          rw [Measure.restrict_univ]
          exact hbd _ (by simpa [Nat.lt_succ_iff] using hj)
      _ = ENNReal.ofReal C * ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
            w1pNorm Set.univ (ENNReal.ofReal p) (g (List.ofFn w))
              (fun x i => g (i :: List.ofFn w) x) := by
          simp only [Finset.mul_sum]
      _ ≤ ENNReal.ofReal C * (2 * wkpNorm Set.univ (ENNReal.ofReal p) (k + 1) g) :=
          mul_le_mul' le_rfl (sum_w1pNorm_le_wkpNorm _ _ _ _)
      _ = ENNReal.ofReal (2 * C) * wkpNorm Set.univ (ENNReal.ofReal p) (k + 1) g := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
            mul_comm (2 : ℝ≥0∞)]

/-- The exponent algebra of the induction: for `p₁ = dp/(d - p)`, `k p₁ < d ⟺ (k+1) p < d`, and
then `d p₁/(d - k p₁) = dp/(d - (k+1)p)`. -/
theorem appB_sobolev_exponent_step {k : ℕ} {p : ℝ} (hp : 0 < p) (hpd : ((k + 1 : ℕ) : ℝ) * p < d) :
    (k : ℝ) * (d * p / (d - p)) < d ∧
      d * (d * p / (d - p)) / (d - k * (d * p / (d - p))) =
        d * p / (d - ((k + 1 : ℕ) : ℝ) * p) := by
  push_cast at hpd ⊢
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hdp : 0 < (d : ℝ) - p := by nlinarith
  have hd : 0 < (d : ℝ) := by linarith
  constructor
  · rw [mul_div_assoc', div_lt_iff₀ hdp]
    nlinarith
  · have hden : (d : ℝ) - k * (d * p / (d - p)) = d * (d - (k + 1) * p) / (d - p) := by
      field_simp
      ring
    rw [hden]
    have h2 : 0 < (d : ℝ) - (k + 1) * p := by linarith
    field_simp

/-- **Theorem B.8** (global Sobolev inequality), every `k ≥ 1`: for `p ∈ [1, d/k)` there is
`C(k, p, d)` with `‖v‖_{L^{dp/(d-kp)}(ℝ^d)} ≤ C ‖v‖_{W^{k,p}(ℝ^d)}` for every `v ∈ W^{k,p}(ℝ^d)`,
(B.6).

Filled gap (AKM 28266, cited from [96]): induction on `k` from `theorem_B_8_one`, which puts every
derivative of order `< k` into `L^{p₁}`, `p₁ = dp/(d - p)`, and `(k - 1) p₁ < d`. -/
theorem theorem_B_8 (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 1 ≤ p) (hpd : k * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp Set.univ (ENNReal.ofReal p) k v g →
        eLpNorm v (ENNReal.ofReal (d * p / (d - k * p))) volume ≤
          ENNReal.ofReal C * wkpNorm Set.univ (ENNReal.ofReal p) k g := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hS⟩ := theorem_B_8_one p hp (by simpa using hpd)
    refine ⟨C, hC, fun v g hv => ?_⟩
    obtain ⟨hnil, hw⟩ := isWkp_one_iff.1 hv
    rw [wkpNorm_one, hnil]
    simpa using hS v _ hw
  | succ k hk ih =>
    have hp0 : 0 < p := by linarith
    have hkp : (1 : ℝ) * p < d := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
      nlinarith
    rw [one_mul] at hkp
    obtain ⟨hk1, hexp⟩ := appB_sobolev_exponent_step hp0 hpd
    have hp1 : 1 ≤ d * p / (d - p) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    obtain ⟨C₁, hC₁, hL⟩ := IsWkp.lift_exponent p hp hkp
    obtain ⟨C₂, hC₂, hS⟩ := ih (d * p / (d - p)) hp1 hk1
    refine ⟨C₂ * C₁, by positivity, fun v g hv => ?_⟩
    obtain ⟨hv1, hn⟩ := hL k v g hv
    rw [← hexp]
    calc eLpNorm v (ENNReal.ofReal (d * (d * p / (d - p)) / (d - k * (d * p / (d - p))))) volume
        ≤ ENNReal.ofReal C₂ * wkpNorm Set.univ (ENNReal.ofReal (d * p / (d - p))) k g := hS v g hv1
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ *
            wkpNorm Set.univ (ENNReal.ofReal p) (k + 1) g) := mul_le_mul' le_rfl hn
      _ = ENNReal.ofReal (C₂ * C₁) * wkpNorm Set.univ (ENNReal.ofReal p) (k + 1) g := by
          rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]

end QSH
