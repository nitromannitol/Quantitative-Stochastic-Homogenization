import QuantitativeStochasticHomogenization.AppE.GreenHolderGainApprox
import QuantitativeStochasticHomogenization.AppE.LemmaE8Assembly
import QuantitativeStochasticHomogenization.AppE.PropositionE1Columns
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppE.GreenHolderGainStatement
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletBall

/-!
# Appendix E: proof of the interior Hölder gain of the parabolic Green function (b24)

`greenHolderGain_of` proves `greenHolderGain_statement d Λ` (library statement, not numbered; the
named input b24 of Lemma 9.3, Step 1) from Proposition E.3 on balls
(`propositionE3_balls_statement`) and the existence for the Cauchy-Dirichlet problem on balls
(`cauchyDirichletBall_existence_statement`), the inputs of Lemma E.8 at the pole `0`
(`exists_limit_with_column`, AppE/LemmaE8Assembly.lean); `greenHolderGain_of_E3` discharges the
second by the library's `CauchyDirichlet.cauchyDirichletBall_existence`. The proof uses the
book's tool: AKM.txt 30671-30672, "by Lemma E.4 and Proposition E.3 the norm of u_δ in the
spaces indicated in (E.28) is uniformly bounded", on interior cylinders where `ψ = 0`. The
inequality itself is not printed (Filled gap); the book uses it implicitly in Lemma E.8 (uniform
`C^{0,β}` bounds) and in Lemma 9.3, Step 1 after (9.16) (AKM.txt 21749-21791, erratum 9.16-t2).

## Route table (step | content | source | Lean)

* 0 | `d = 0`: `P = 1`; `Λ < 1`: no coefficient field | — | `greenHolderGain_of`.
* 1 | the oscillation of `u_δ` on `Q_{√s/4}(s, y)` by Proposition E.3 with the datum cut off in
  time (`ψ = 0` on `Q_{√s/2}(s, y)`) | AKM.txt 30671-30672 | `uDelta_osc_le`
  (GreenHolderGainApprox.lean).
* 2 | the locally uniform limit `u = lim u_{δ_k}` keeps it; for `ρ > √s/4` the bound `2 sup |u|`
  | AKM.txt 30673-30676 | `limit_osc_le`, `limit_gain`.
* 3 | `u` is a column with pole `0`, and `P(t, 0, x) = u(x, t)` by the duality (E.3) of two
  columns | AKM.txt 30757-30790 | `isGreenColumn_of_green`, `IsGreenColumn.symm`.
* 4 | `sup_{Q_{√s/2}(s, y)} |u|` by (E.30) at `α' = (α + Λ⁻¹)/2` and the shift of the Gaussian
  centre | (E.30), AKM.txt 30626-30630 | `gauss_shift`, `greenHolderGain_pole_zero`.
* 5 | the general pole `x` by translation of the coefficient field | — |
  `isParabolicGreenFunction_translate`.

Step 4 uses (E.30) for the limit `u` of Lemma E.8 (the clause of `exists_limit_with_column`), which
is (E.7) for the column `P(·, 0, ·) = u` (the proof of Proposition E.1 defines `P` from these
limits, AKM.txt 30754-30756 and 30791), so Proposition E.1 is not an input.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **The column of a Green function in its first variable** (Step 3(a)): for `y₀ ∈ ℝ^d`,
`v(x, t) = P(t, x, y₀)` is an `IsGreenColumn` with pole `y₀` (continuity, (E.1), (E.4), and the
bound `exists_green_le` at positive times). -/
theorem isGreenColumn_of_green (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) (y₀ : Vec d) :
    IsGreenColumn a (fun z => P z.2 z.1 y₀) (fun z => DxP z.2 z.1 y₀) y₀ where
  continuousOn := hP.continuousOn.comp
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousOn
    (fun z hz => ⟨hz.2, mem_univ _⟩)
  nonneg := fun z hz => hP.nonneg z.2 hz z.1 y₀
  solves := hP.solves_fst y₀
  initial := hP.initial_fst y₀
  mass := fun t ht => by
    rw [← hP.mass_fst t ht y₀]
    exact lintegral_congr fun x => by rw [abs_of_nonneg (hP.nonneg t ht x y₀)]
  bounded := fun τ₀ hτ₀ => by
    obtain ⟨M, hM⟩ := exists_green_le hd a hP hτ₀
    exact ⟨M, fun t ht x => hM t ht x y₀⟩

/-- Points of `Q_ρ(s, y)`, `ρ ⩽ √s/2`, have positive time. -/
theorem pos_of_mem_backwardCylinder {s ρ : ℝ} (hs : 0 < s) (hρ : ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2))
    {y : Vec d} {z : Vec d × ℝ} (hz : z ∈ backwardCylinder y s ρ) : 0 < z.2 := by
  have h := pow_le_pow_left₀ hρ.1.le hρ.2 2
  rw [sqrt_half_sq hs.le] at h
  have := hz.2.1
  linarith

/-- **The gain at the pole `0`** (Steps 1-4), for `d ⩾ 1` and `Λ ⩾ 1`: with `γ = min γ₃ 1` from
Proposition E.3 and `C(α)` from the constants of Proposition E.3 and of (E.30),
`|P(t, 0, x) − P(t', 0, x')| ⩽ C(α) (ρ/√s)^γ s^{-d/2} exp(−α|y|²/(4s))` on `Q_ρ(s, y)`.
Filled gap: the inequality is not printed (see the module docstring). -/
theorem greenHolderGain_pole_zero (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE3 : propositionE3_balls_statement d Λ)
    (hCD : cauchyDirichletBall_existence_statement d Λ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ → ℝ, ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ s : ℝ, 0 < s → ∀ y : Vec d, ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2),
        ∀ z ∈ backwardCylinder y s ρ, ∀ w ∈ backwardCylinder y s ρ,
          |P z.2 0 z.1 - P w.2 0 w.1| ≤
            C α * (ρ / Real.sqrt s) ^ γ * s ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq y / (4 * s)) := by
  have hd0 : 0 < d := hd
  have hE3' := hE3
  obtain ⟨γ₃, hγ₃, CE, hC⟩ := hE3'
  obtain ⟨β, -, Cu, C', hR1⟩ := exists_limit_with_column hd hΛ hCD hγ₃ hC
  set γ := min γ₃ 1 with hγdef
  set K₀ : ℝ := max (12 ^ γ * max CE 0) (2 * 4 ^ γ) with hK₀
  set A : ℝ → ℝ := fun α => (α + Λ⁻¹) / 2 with hAdef
  refine ⟨γ, lt_min hγ₃ one_pos, fun α => K₀ * (max (Cu (A α)) 0 * (3 / 4) ^ (-(d : ℝ) / 2) *
    Real.exp (α * A α / (16 * (A α - α)))), ?_⟩
  intro a P DxP DyP hP α hα s hs y ρ hρ z hz w hw
  obtain ⟨δs, hδs, us, u, Du, hl, hδ2, hU, -, hconv, hnn, hsol, hdirac, hW, hE28, hmg, hE33⟩ :=
    hR1 a
  have hA : A α ∈ Ioo (0 : ℝ) Λ⁻¹ ∧ α < A α :=
    ⟨⟨by simp only [A]; linarith [hα.1, hα.2], by simp only [A]; linarith [hα.2]⟩,
      by simp only [A]; linarith [hα.2]⟩
  -- Step 3: `u` is a column with pole `0`, and `P(t, 0, x) = u(x, t)` by duality
  have hcol : IsGreenColumn a u Du 0 :=
    PropositionE1.E8Column.isGreenColumn (β := β) (C := Cu)
      ⟨hnn, hsol, hdirac, hW, hE28, hmg, hE33⟩
  have hid : ∀ p : Vec d × ℝ, 0 < p.2 → P p.2 0 p.1 = u p := fun p hp =>
    (IsGreenColumn.symm (isGreenColumn_of_green hd0 hP p.1) hcol hp).symm
  -- Step 4: the bound of `|u|` on `Q_{√s/2}(s, y)` from (E.30) at `A α`
  set M : ℝ := max (Cu (A α)) 0 * (3 / 4) ^ (-(d : ℝ) / 2) *
    Real.exp (α * A α / (16 * (A α - α))) *
      (s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq y / (4 * s))) with hMdef
  have hM : ∀ p ∈ backwardCylinder y s (Real.sqrt s / 2), |u p| ≤ M := by
    rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    rw [sqrt_half_sq hs.le] at ht1
    have ht : 0 < t := by linarith
    have hb := ((hmg t ht).2 (A α) hA.1 x).1
    rw [sub_zero] at hb
    have hSq : 0 ≤ euclideanSq x := by rw [← sq_euclideanNorm]; positivity
    have htpow : t ^ (-(d : ℝ) / 2) ≤ (3 / 4) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hs.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    have he1 : -A α * euclideanSq x / (4 * t) ≤ -A α * euclideanSq x / (4 * s) := by
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (mul_nonneg hA.1.1.le hSq) (by positivity) (by linarith)
    have he2 := gauss_shift hα.1 hA.2 hs (y := y) (w := x) hx
    have hexp : Real.exp (-A α * euclideanSq x / (4 * t)) ≤
        Real.exp (α * A α / (16 * (A α - α))) * Real.exp (-α * euclideanSq y / (4 * s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (he1.trans he2)
    calc |u (x, t)| ≤ Cu (A α) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-A α * euclideanSq x / (4 * t)) := hb
      _ ≤ max (Cu (A α)) 0 * ((3 / 4) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) *
          (Real.exp (α * A α / (16 * (A α - α))) *
            Real.exp (-α * euclideanSq y / (4 * s))) := by
          gcongr
          exact le_max_left _ _
      _ = M := by rw [hMdef]; ring
  -- Steps 1-2
  have hgain := limit_gain hE3 hC hγ₃ a δs hδs us u hl hδ2 (hU (A α) hA.1) hconv hs y hM hρ hz hw
  rw [hid z (pos_of_mem_backwardCylinder hs hρ hz), hid w (pos_of_mem_backwardCylinder hs hρ hw)]
  refine hgain.trans (le_of_eq ?_)
  rw [hMdef]
  ring

/-- `(z.1 − x, z.2) ∈ Q_ρ(s, y − x)` for `z ∈ Q_ρ(s, y)`. -/
theorem shift_mem_backwardCylinder {x y : Vec d} {s ρ : ℝ} {z : Vec d × ℝ}
    (hz : z ∈ backwardCylinder y s ρ) : (z.1 - x, z.2) ∈ backwardCylinder (y - x) s ρ := by
  refine ⟨?_, hz.2⟩
  show euclideanNorm (z.1 - x - (y - x)) < ρ
  rw [sub_sub_sub_cancel_right]
  exact hz.1

/-- **Interior Hölder gain of the parabolic Green function** (named input b24,
`greenHolderGain_statement`), library statement (not numbered); proof uses the book's tool
(AKM.txt 30671-30672: "by Lemma E.4 and Proposition E.3 ... uniformly bounded", on interior
cylinders where `ψ = 0`). Filled gap: the inequality is not printed; route table in the module
docstring. Inputs: Proposition E.3 on balls (open) and the existence for the Cauchy-Dirichlet
problem on balls (proved in the library, see `greenHolderGain_of_E3`). Step 0: `d = 0` (`P = 1`)
and `Λ < 1` (no coefficient field); Step 5: the pole `x` by translation
(`isParabolicGreenFunction_translate`). -/
theorem greenHolderGain_of {Λ : ℝ} (hE3 : propositionE3_balls_statement d Λ)
    (hCD : cauchyDirichletBall_existence_statement d Λ) : greenHolderGain_statement d Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun _ => 0, fun a P DxP DyP hP α hα s hs x y ρ hρ z hz w hw => ?_⟩
    rw [green_eq_one_of_dim_zero hP (pos_of_mem_backwardCylinder hs hρ hz),
      green_eq_one_of_dim_zero hP (pos_of_mem_backwardCylinder hs hρ hw)]
    simp
  by_cases hΛ : 1 ≤ Λ
  swap
  · exact ⟨1, one_pos, fun _ => 0, fun a =>
      absurd (haveI : NeZero d := ⟨hd.ne'⟩; one_le_of_coefficientField a) hΛ⟩
  obtain ⟨γ, hγ, C, hC⟩ := greenHolderGain_pole_zero hd hΛ hE3 hCD
  refine ⟨γ, hγ, C, fun a P DxP DyP hP α hα s hs x y ρ hρ z hz w hw => ?_⟩
  have h := hC (translate x a) _ _ _ (isParabolicGreenFunction_translate a x hP) α hα s hs
    (y - x) ρ hρ _ (shift_mem_backwardCylinder (x := x) hz) _
    (shift_mem_backwardCylinder (x := x) hw)
  simp only [add_zero, add_sub_cancel] at h
  rwa [← sq_euclideanNorm (y - x), HolderRep.euclideanNorm_sub_comm, sq_euclideanNorm] at h

/-- **The interior Hölder gain from Proposition E.3 on balls alone**: `greenHolderGain_of` with
the existence for the Cauchy-Dirichlet problem on balls
(`CauchyDirichlet.cauchyDirichletBall_existence`, proved in the library). Input open:
`propositionE3_balls_statement`. -/
theorem greenHolderGain_of_E3 {Λ : ℝ} (hE3 : propositionE3_balls_statement d Λ) :
    greenHolderGain_statement d Λ :=
  greenHolderGain_of hE3 (CauchyDirichlet.cauchyDirichletBall_existence d Λ)

end E8

end QSH
