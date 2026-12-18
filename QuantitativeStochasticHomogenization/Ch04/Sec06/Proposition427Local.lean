import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Blocks
import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Corner2
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch05.Sec04.BlockEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Commutator
import QuantitativeStochasticHomogenization.Ch04.Sec06.OsInterpolation
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatFormula
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Inputs

/-!
# Proposition 4.27, Step 6 of the gap erratum: the localized commutator average

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 181–188), `d = 2`, Step 6 (pp. 186–187), replaced by the
gap erratum E-4.27-S6.

Departure from the printed proof (erratum E-4.27-S6): the printed Step 6 localizes `Φ(T) ∗ ∇φ_e` through (4.164)-
(4.165), and (4.165) is (4.140), which fails. The replacement localizes the commutator average
`𝕏 = Φ(T) ∗ Ξ_e` through the fixed combination `𝕏̂ = (Bᵀ − āP_qq)ā` of values of `J₁` of item 6
(`Proposition427Blocks.lean`), each value replaced by the localized `J₁^{(δ)}` of Theorem 4.6 (iv)
as printed (p. 132), at the scale `ρ = √T` with range `ρ^{1+δ} = T^{(1+δ)/2}`.

Defined and proved here:
* `p427HatPqq`, `p427HatB`, `p427HatX`: the matrices `P_qq`, `B` and `𝕏̂` read off a function `J`
  of the loads `(p, q)`, at the loads `e_i/2`, `e_j/2` and `(e_i + e_j)/4`, all in the open unit
  ball (`J₁` is used on `B₁ × B₁` only); for `J = blockJ1 𝔾 𝔽 N` they are `𝔾N𝔾ᵀ`, `𝔾N𝔽ᵀ` and
  `𝕏̂` of item 6 (`p427HatPqq_blockJ1`, `p427HatB_blockJ1`, `p427HatX_blockJ1`);
* `p427HatX` is Lipschitz in the values of `J` on these loads (`p427_abs_hatX_sub_le`);
* `p427LocalS` (the `S(T, x)` of item 8) and **item 8**: `S(T, x)` is
  `F(B_{T^{(1+δ)/2}}(x))`-measurable, and the hat combination of `J₁(Φ_{x,√T}, ·, ·)` differs from
  `S(T, x)` by `O_s(C T^{-(1 + 3δ/2)/2})` for `1 + 2δ ≤ 2/s`, `ε = δ/2` (the book's exponent of
  (4.166)) (`p427_step6_localization`);
* **item 7 applied** (filled gap): almost surely `J₁(Φ_{x,r}, ·, ·) = blockJ1 𝔾 𝔽 M⁻¹` and
  `𝕏 = 𝔽 − ā𝔾` (`p427_ae_blocks`); the quadratic bound on `Σ|𝔾 − I| ≤ 1/2`
  (`p427_abs_sub_hatX_le`); `𝕏̂(J̄) = 0`, `P_qq(J̄) = ā⁻¹` for `J̄ = homogenizedJ1 ā`
  (`p427HatX_homogenizedJ1`); and `|𝕏 − 𝕏̂(J₁)| = O_s(C T^{-(1+δ₃)/2})` (`p427_step6_quadratic`).

* Item 9 in part: `(a, x) ↦ 1_U(x) S(T, x)` is `F(V) ⊗ Borel`-measurable (filled gap, the joint
  clause of `p427_step6_localization`, from `uniformLocalizationJ1Full_holds_measurable`), and the
  measurability lemma for `S_k` (`p427_measurable_integral_mul_of_joint`); `Ξ_e = Σ e_j Ξ_{e_j}`
  (`p427_ae_xi_doubleHalf_eq_sum`).

Open (item 9): the definition of `S_k = −∫ ∇Ψ_k · S(T_k, ·)e` with its `F(Ã_k)`-measurability
(`U = supp ∇Ψ_k`, `V = Ã_k`), and (4.163^ā).
-/

open MeasureTheory Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The block matrices read off the values of `J` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: `P_qq` read off the values of `J` at the loads
`(0, e_i/2)`, `(0, e_j/2)` and `(0, (e_i + e_j)/4)` (polarization, `blockJ1_polar_qq_half_l263`
at `e_j/2`, `e_i/2`). -/
def p427HatPqq (J : Vec d → Vec d → ℝ) : Mat d := fun i j =>
  16 * J 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j)) - 4 * J 0 ((1 / 2 : ℝ) • unitVector j) -
    4 * J 0 ((1 / 2 : ℝ) • unitVector i)

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: `B` read off the values of `J` at the loads
`(e_j/2, 0)`, `(0, e_i/2)` and `(e_j/2, e_i/2)` (polarization, `blockJ1_polar_pq_l263`). -/
def p427HatB (J : Vec d → Vec d → ℝ) : Mat d := fun i j =>
  4 * (J ((1 / 2 : ℝ) • unitVector j) 0 + J 0 ((1 / 2 : ℝ) • unitVector i) -
    J ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i))

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: `𝕏̂ = (Bᵀ − āP_qq)ā` of the values of `J`. -/
def p427HatX (J : Vec d → Vec d → ℝ) (abar : Mat d) : Mat d :=
  ((p427HatB J)ᵀ - abar * p427HatPqq J) * abar

private theorem half_smul_dotProduct_l369 (A : Mat d) (i j : Fin d) :
    ((1 / 2 : ℝ) • unitVector i) ⬝ᵥ (A *ᵥ ((1 / 2 : ℝ) • unitVector j)) = A i j / 4 := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, ← entry_eq_dotProduct_l263, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
`p427HatPqq J = 𝔾N𝔾ᵀ`. -/
theorem p427HatPqq_blockJ1 {G F N : Mat d} (hN : Nᵀ = N) :
    p427HatPqq (blockJ1 G F N) = G * N * Gᵀ := by
  ext i j
  have h := blockJ1_polar_qq_half_l263 (G := G) (F := F) hN ((1 / 2 : ℝ) • unitVector j)
    ((1 / 2 : ℝ) • unitVector i)
  rw [half_smul_dotProduct_l369] at h
  have hl : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector j + (1 / 2 : ℝ) • unitVector i) =
      (1 / 4 : ℝ) • (unitVector i + unitVector j) := by
    rw [smul_add, smul_smul, smul_smul, add_comm]
    norm_num
  rw [hl] at h
  simp only [p427HatPqq]
  linarith

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
`p427HatB J = 𝔾N𝔽ᵀ`. -/
theorem p427HatB_blockJ1 {G F N : Mat d} (hN : Nᵀ = N) :
    p427HatB (blockJ1 G F N) = G * N * Fᵀ := by
  ext i j
  have h := blockJ1_polar_pq_l263 (G := G) (F := F) hN ((1 / 2 : ℝ) • unitVector j)
    ((1 / 2 : ℝ) • unitVector i)
  rw [half_smul_dotProduct_l369] at h
  simp only [p427HatB]
  linarith

/-- Departure from the printed proof (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
`p427HatX J ā = ((𝔾N𝔽ᵀ)ᵀ − ā𝔾N𝔾ᵀ)ā`, the `𝕏̂` of `commutator_sub_hat_eq_l263`. -/
theorem p427HatX_blockJ1 {G F N : Mat d} (hN : Nᵀ = N) (abar : Mat d) :
    p427HatX (blockJ1 G F N) abar = ((G * N * Fᵀ)ᵀ - abar * (G * N * Gᵀ)) * abar := by
  rw [p427HatX, p427HatPqq_blockJ1 hN, p427HatB_blockJ1 hN]

/-! ## The hat combination is Lipschitz in the values of `J` -/

/-- The sum of `|D|` over the loads used by `p427HatX`. -/
def p427LoadSum (D : Vec d → Vec d → ℝ) : ℝ :=
  ∑ i, ∑ j, (|D 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j))| +
    |D 0 ((1 / 2 : ℝ) • unitVector i)| + |D ((1 / 2 : ℝ) • unitVector j) 0| +
    |D ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i)|)

private theorem loads_le_l369 (D : Vec d → Vec d → ℝ) (i j : Fin d) :
    |D 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j))| ≤ p427LoadSum D ∧
    |D 0 ((1 / 2 : ℝ) • unitVector i)| ≤ p427LoadSum D ∧
    |D ((1 / 2 : ℝ) • unitVector j) 0| ≤ p427LoadSum D ∧
    |D ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i)| ≤ p427LoadSum D := by
  set t : Fin d → Fin d → ℝ := fun i' j' =>
    |D 0 ((1 / 4 : ℝ) • (unitVector i' + unitVector j'))| +
      |D 0 ((1 / 2 : ℝ) • unitVector i')| + |D ((1 / 2 : ℝ) • unitVector j') 0| +
      |D ((1 / 2 : ℝ) • unitVector j') ((1 / 2 : ℝ) • unitVector i')| with ht
  have hnn : ∀ i' j', 0 ≤ t i' j' := fun _ _ => by simp only [ht]; positivity
  have hle : t i j ≤ p427LoadSum D :=
    (Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' => ∑ j', t i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i))
  simp only [ht] at hle
  have h1 := abs_nonneg (D 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j)))
  have h2 := abs_nonneg (D 0 ((1 / 2 : ℝ) • unitVector i))
  have h3 := abs_nonneg (D ((1 / 2 : ℝ) • unitVector j) 0)
  have h4 := abs_nonneg (D ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem abs_hatPqq_le_l369 (D : Vec d → Vec d → ℝ) (i j : Fin d) :
    |p427HatPqq D i j| ≤ 24 * p427LoadSum D := by
  obtain ⟨h1, h2, -, -⟩ := loads_le_l369 D i j
  obtain ⟨-, h3, -, -⟩ := loads_le_l369 D j i
  simp only [p427HatPqq]
  have := abs_sub (16 * D 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j)) -
    4 * D 0 ((1 / 2 : ℝ) • unitVector j)) (4 * D 0 ((1 / 2 : ℝ) • unitVector i))
  have := abs_sub (16 * D 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j)))
    (4 * D 0 ((1 / 2 : ℝ) • unitVector j))
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)] at *
  linarith

private theorem abs_hatB_le_l369 (D : Vec d → Vec d → ℝ) (i j : Fin d) :
    |p427HatB D i j| ≤ 12 * p427LoadSum D := by
  obtain ⟨-, h2, h3, h4⟩ := loads_le_l369 D i j
  simp only [p427HatB, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := abs_sub (D ((1 / 2 : ℝ) • unitVector j) 0 + D 0 ((1 / 2 : ℝ) • unitVector i))
    (D ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i))
  have := abs_add_le (D ((1 / 2 : ℝ) • unitVector j) 0) (D 0 ((1 / 2 : ℝ) • unitVector i))
  linarith

private theorem abs_mul_entry_le_l369 {M N : Mat d} {a b : ℝ} (hM : ∀ i k, |M i k| ≤ a)
    (hN : ∀ k j, |N k j| ≤ b) (i j : Fin d) : |(M * N) i j| ≤ d * (a * b) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |M i k * N k j| ≤ ∑ _k : Fin d, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hM i k) (hN k j) (abs_nonneg _) ((abs_nonneg _).trans (hM i k))
    _ = d * (a * b) := by simp

/-- Departure from the printed proof (erratum E-4.27-S6), item 7: `P_qq` is linear in the values of `J`. -/
theorem p427HatPqq_sub (J J' : Vec d → Vec d → ℝ) :
    p427HatPqq J - p427HatPqq J' = p427HatPqq (J - J') := by
  ext i j; simp only [p427HatPqq, Matrix.sub_apply, Pi.sub_apply]; ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 8: `𝕏̂` is linear in the values of `J`. -/
theorem p427HatX_sub (J J' : Vec d → Vec d → ℝ) (abar : Mat d) :
    p427HatX J abar - p427HatX J' abar = p427HatX (J - J') abar := by
  have hP := p427HatPqq_sub J J'
  have hB : p427HatB J - p427HatB J' = p427HatB (J - J') := by
    ext i j; simp only [p427HatB, Matrix.sub_apply, Pi.sub_apply]; ring
  unfold p427HatX
  rw [← hP, ← hB, transpose_sub, mul_sub, ← sub_mul]
  congr 1
  abel

/-- Departure from the printed proof (erratum E-4.27-S6), item 8: **`𝕏̂` is Lipschitz in the values of `J`** on
the loads: for `|ā_{ij}| ≤ A`,
`|𝕏̂(J)_{ij} − 𝕏̂(J')_{ij}| ≤ d (12 + 24 d A) A · Σ_{loads} |J − J'|`. -/
theorem p427_abs_hatX_sub_le (J J' : Vec d → Vec d → ℝ) {abar : Mat d} {A : ℝ}
    (hA : ∀ i j, |abar i j| ≤ A) (i j : Fin d) :
    |p427HatX J abar i j - p427HatX J' abar i j| ≤
      d * ((12 + d * (A * 24)) * A) * p427LoadSum (J - J') := by
  set L := p427LoadSum (J - J') with hL
  rw [← Matrix.sub_apply, p427HatX_sub]
  have hM : ∀ i k, |((p427HatB (J - J'))ᵀ - abar * p427HatPqq (J - J')) i k| ≤
      (12 + d * (A * 24)) * L := fun i k => by
    rw [Matrix.sub_apply, transpose_apply]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_mul_entry_le_l369 hA (fun k j => abs_hatPqq_le_l369 (J - J') k j) i k
    have h1 := abs_hatB_le_l369 (J - J') k i
    linarith
  calc |p427HatX (J - J') abar i j| ≤ d * (((12 + d * (A * 24)) * L) * A) :=
        abs_mul_entry_le_l369 hM hA i j
    _ = _ := by ring

/-! ## Item 8: the localized `S(T, x)` -/

/-- The loads of `p427HatX` lie in the open unit ball. -/
private theorem loads_lt_one_l369 (i j : Fin d) :
    euclideanNorm (0 : Vec d) < 1 ∧ euclideanNorm ((1 / 2 : ℝ) • unitVector i) < 1 ∧
      euclideanNorm ((1 / 4 : ℝ) • (unitVector i + unitVector j)) < 1 := by
  refine ⟨by simp [euclideanNorm, euclideanSq, dot], ?_, ?_⟩
  · rw [euclideanNorm_smul_abs, euclideanNorm_unitVector_eq_one]; norm_num
  · rw [euclideanNorm_smul_abs]
    have h := euclideanNorm_add_le_add (unitVector i : Vec d) (unitVector j)
    rw [euclideanNorm_unitVector_eq_one, euclideanNorm_unitVector_eq_one] at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith

private theorem measurable_hatX_l369 {Ω : Type*} {m : MeasurableSpace Ω}
    {J : Ω → Vec d → Vec d → ℝ}
    (hJ : ∀ p q, euclideanNorm p < 1 → euclideanNorm q < 1 → Measurable fun ω => J ω p q)
    (abar : Mat d) (i j : Fin d) : Measurable fun ω => p427HatX (J ω) abar i j := by
  have a1 : ∀ i : Fin d, Measurable fun ω => J ω ((1 / 2 : ℝ) • unitVector i) 0 := fun i =>
    hJ _ _ (loads_lt_one_l369 i i).2.1 (loads_lt_one_l369 i i).1
  have a2 : ∀ k : Fin d, Measurable fun ω => J ω 0 ((1 / 2 : ℝ) • unitVector k) := fun k =>
    hJ _ _ (loads_lt_one_l369 k k).1 (loads_lt_one_l369 k k).2.1
  have a3 : ∀ i k : Fin d, Measurable fun ω =>
      J ω ((1 / 2 : ℝ) • unitVector i) ((1 / 2 : ℝ) • unitVector k) := fun i k =>
    hJ _ _ (loads_lt_one_l369 i i).2.1 (loads_lt_one_l369 k k).2.1
  have a4 : ∀ l k : Fin d, Measurable fun ω =>
      J ω 0 ((1 / 4 : ℝ) • (unitVector l + unitVector k)) := fun l k =>
    hJ _ _ (loads_lt_one_l369 l k).1 (loads_lt_one_l369 l k).2.2
  simp only [p427HatX, mul_apply, Matrix.sub_apply, transpose_apply, p427HatB, p427HatPqq]
  exact Finset.measurable_sum _ fun k _ => (((((a1 i).add (a2 k)).sub (a3 i k)).const_mul
    4).sub (Finset.measurable_sum _ fun l _ => ((((a4 l k).const_mul 16).sub
      ((a2 k).const_mul 4)).sub ((a2 l).const_mul 4)).const_mul _)).mul_const _

private theorem aemeasurable_hatX_l369 {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {J : Ω → Vec d → Vec d → ℝ}
    (hJ : ∀ p q, euclideanNorm p < 1 → euclideanNorm q < 1 →
      AEMeasurable (fun ω => J ω p q) P)
    (abar : Mat d) (i j : Fin d) : AEMeasurable (fun ω => p427HatX (J ω) abar i j) P := by
  have a1 : ∀ i : Fin d, AEMeasurable (fun ω => J ω ((1 / 2 : ℝ) • unitVector i) 0) P :=
    fun i => hJ _ _ (loads_lt_one_l369 i i).2.1 (loads_lt_one_l369 i i).1
  have a2 : ∀ k : Fin d, AEMeasurable (fun ω => J ω 0 ((1 / 2 : ℝ) • unitVector k)) P :=
    fun k => hJ _ _ (loads_lt_one_l369 k k).1 (loads_lt_one_l369 k k).2.1
  have a3 : ∀ i k : Fin d, AEMeasurable (fun ω =>
      J ω ((1 / 2 : ℝ) • unitVector i) ((1 / 2 : ℝ) • unitVector k)) P := fun i k =>
    hJ _ _ (loads_lt_one_l369 i i).2.1 (loads_lt_one_l369 k k).2.1
  have a4 : ∀ l k : Fin d, AEMeasurable (fun ω =>
      J ω 0 ((1 / 4 : ℝ) • (unitVector l + unitVector k))) P := fun l k =>
    hJ _ _ (loads_lt_one_l369 l k).1 (loads_lt_one_l369 l k).2.2
  simp only [p427HatX, mul_apply, Matrix.sub_apply, transpose_apply, p427HatB, p427HatPqq]
  fun_prop

private theorem aeOsBound_loadSum_l369 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NeZero d] {D : Ω → Vec d → Vec d → ℝ} {s θ : ℝ} (hs1 : 1 ≤ s)
    (hD : ∀ p q, euclideanNorm p < 1 → euclideanNorm q < 1 →
      AEOsBound P (fun ω => |D ω p q|) s θ) :
    AEOsBound P (fun ω => p427LoadSum (D ω)) s (d * (d * (4 * θ))) := by
  have h4 : ∀ i' j' : Fin d, AEOsBound P (fun ω =>
      |D ω 0 ((1 / 4 : ℝ) • (unitVector i' + unitVector j'))| +
      |D ω 0 ((1 / 2 : ℝ) • unitVector i')| + |D ω ((1 / 2 : ℝ) • unitVector j') 0| +
      |D ω ((1 / 2 : ℝ) • unitVector j') ((1 / 2 : ℝ) • unitVector i')|) s
      (θ + θ + θ + θ) := fun i' j' => by
    obtain ⟨l0, li, lij⟩ := loads_lt_one_l369 (d := d) i' j'
    obtain ⟨-, lj, -⟩ := loads_lt_one_l369 (d := d) j' i'
    exact (((hD _ _ l0 lij).add (hD _ _ l0 li) hs1).add (hD _ _ lj l0) hs1).add
      (hD _ _ lj li) hs1
  have h := aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun i' _ =>
    aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun j' _ => h4 i' j'
  refine h.mono_scale (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 8: **`S(T, x)`**, the matrix `𝕏̂` of item 6 with
every value of `J₁` replaced by the localized `J₁^{(δ)}(x, √T, ·, ·)` of Theorem 4.6 (iv). New:
the printed Step 6 localizes `Φ(T) ∗ ∇φ_e` instead. -/
def p427LocalS {Λ : ℝ} (Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ)
    (abar : Mat d) (a : CoefficientField d Λ) (x : Vec d) (T : ℝ) : Mat d :=
  p427HatX (Jδ a x (Real.sqrt T)) abar

private theorem sqrt_rpow_l369 {T : ℝ} (hT : 0 ≤ T) (δ : ℝ) :
    Real.sqrt T ^ (1 + δ) = T ^ ((1 + δ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]
  congr 1
  ring

/-- Departure from the printed proof (erratum E-4.27-S6), **item 8** (Theorem 4.6 (iv) as printed, p. 132,
at the scale `ρ = √T` with range `ρ^{1+δ} = T^{(1+δ)/2}`, `ε = δ/2`): for `1 ≤ s < 2`, `δ > 0`
with `1 + 2δ ≤ 2/s` (so that the exponent of (iv) is `γ = 1 + 3δ/2`, the book's exponent of
(4.166)), there are `C` and the localized energies `J₁^{(δ)}` such that for every law, every
`ā` with entries bounded by `A`, every `x` and `T ≥ 1`, `S(T, x)` (`p427LocalS`) is
`F(B_{T^{(1+δ)/2}}(x))`-measurable and differs from `𝕏̂` of `J₁(Φ_{x,√T}, ·, ·)` by
`O_s(C T^{-(1 + 3δ/2)/2})`. The proof sums the errors of (iv) over the `16` loads of
`p427HatX` (`p427_abs_hatX_sub_le` and the triangle inequality of `O_s` for `s ≥ 1`). Moreover
(filled gap, E-4.27-S6 item 9) `(a, x) ↦ 1_U(x) S(T, x)` is `F(V) ⊗ Borel`-measurable when
`B_{T^{(1+δ)/2}}(x) ⊆ V` for `x ∈ U` (`uniformLocalizationJ1Full_holds_measurable`). -/
theorem p427_step6_localization {Λ : ℝ} (hΛ : 1 < Λ) {s δ : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    (hδ : 0 < δ) (hδs : 1 + 2 * δ ≤ 2 / s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ abar : Mat 2,
        (∀ i j, |abar i j| ≤ A) → ∀ (x : Vec 2) (T : ℝ), 1 ≤ T → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ) ℝ (localSigma (ball x (T ^ ((1 + δ) / 2))))
          inferInstance (fun a => p427LocalS Jδ abar a x T i j) ∧
        AEOsBound P (fun a => |p427HatX (J1Heat a x (Real.sqrt T)) abar i j -
          p427LocalS Jδ abar a x T i j|) s (C * T ^ (-(1 + 3 * δ / 2) / 2))) ∧
      ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2) := by
  obtain ⟨C₀, hC₀, Jδ, hJ, hJm⟩ := uniformLocalizationJ1Full_holds_measurable 2 le_rfl Λ s δ
    (δ / 2) hΛ (by linarith) hs2 hδ (by linarith)
  have hγ : min (((2 : ℕ) : ℝ) / s) (((2 : ℕ) : ℝ) / 2 * (1 + δ) + δ) - δ / 2 =
      1 + 3 * δ / 2 := by
    push_cast
    rw [min_eq_right (by linarith)]
    ring
  set K : ℝ := (2 : ℕ) * ((12 + (2 : ℕ) * (|A| * 24)) * |A|) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (16 * C₀), by positivity, Jδ, ?_, ?_⟩
  swap
  · -- joint measurability (filled gap, E-4.27-S6 item 9)
    intro abar T hT0 U V hU hV i j
    have hV' : ∀ x ∈ U, ball x (Real.sqrt T ^ (1 + δ)) ⊆ V := fun x hx => by
      rw [sqrt_rpow_l369 hT0]; exact hV x hx
    have hm := measurable_hatX_l369 (m := @Prod.instMeasurableSpace _ _ (localSigma V) _)
      (J := fun w p q => U.indicator (fun x => Jδ w.1 x (Real.sqrt T) p q) w.2)
      (fun p q _ _ => hJm (Real.sqrt T) p q U V hU hV') abar i j
    convert hm using 1
    funext w
    by_cases hw : w.2 ∈ U
    · simp only [Set.indicator_of_mem hw, p427LocalS]
    · have hB : (p427HatB fun _ _ => (0 : ℝ) : Mat 2) = 0 := by
        funext k l; simp [p427HatB]
      have hQ : (p427HatPqq fun _ _ => (0 : ℝ) : Mat 2) = 0 := by
        funext k l; simp [p427HatPqq]
      simp [Set.indicator_of_notMem hw, p427HatX, hB, hQ]
  intro P hP abar hA x T hT i j
  have hPr := hP.1
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hr1 : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hT
  have hr0 : 0 < Real.sqrt T := one_pos.trans_le hr1
  have hball : ball x (Real.sqrt T ^ (1 + δ)) = ball x (T ^ ((1 + δ) / 2)) := by
    rw [sqrt_rpow_l369 (by linarith : (0 : ℝ) ≤ T)]
  have hscale : C₀ * Real.sqrt T ^ (-(min (((2 : ℕ) : ℝ) / s)
      (((2 : ℕ) : ℝ) / 2 * (1 + δ) + δ) - δ / 2)) = C₀ * T ^ (-(1 + 3 * δ / 2) / 2) := by
    rw [hγ, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ T)]
    congr 2
    ring
  have hJp : ∀ p q : Vec 2, euclideanNorm p < 1 → euclideanNorm q < 1 →
      @Measurable (CoefficientField 2 Λ) ℝ (localSigma (ball x (T ^ ((1 + δ) / 2))))
        inferInstance (fun a => Jδ a x (Real.sqrt T) p q) ∧
      AEOsBound P (fun a => |J1Heat a x (Real.sqrt T) p q - Jδ a x (Real.sqrt T) p q|) s
        (C₀ * T ^ (-(1 + 3 * δ / 2) / 2)) := fun p q hp hq => by
    obtain ⟨h1, h2⟩ := hJ P hP x (Real.sqrt T) hr1 p q hp hq
    rw [hball] at h1
    rw [hscale] at h2
    exact ⟨h1, h2⟩
  refine ⟨measurable_hatX_l369 (fun p q hp hq => (hJp p q hp hq).1) abar i j, ?_⟩
  -- the sum over the loads
  set θ : ℝ := C₀ * T ^ (-(1 + 3 * δ / 2) / 2) with hθ
  set D : CoefficientField 2 Λ → Vec 2 → Vec 2 → ℝ :=
    fun a => (fun p q => J1Heat a x (Real.sqrt T) p q) - Jδ a x (Real.sqrt T) with hD
  have hDl : ∀ p q, euclideanNorm p < 1 → euclideanNorm q < 1 →
      AEOsBound P (fun a => |D a p q|) s θ := fun p q hp hq => by
    simpa only [hD, Pi.sub_apply] using (hJp p q hp hq).2
  have hsum : AEOsBound P (fun a => p427LoadSum (D a)) s (16 * θ) :=
    (aeOsBound_loadSum_l369 hs1 hDl).mono_scale (le_of_eq (by push_cast; ring))
  -- the pointwise Lipschitz bound
  have hle : ∀ a, |p427HatX (J1Heat a x (Real.sqrt T)) abar i j - p427LocalS Jδ abar a x T i j| ≤
      K * p427LoadSum (D a) := fun a => by
    have h := p427_abs_hatX_sub_le (J1Heat a x (Real.sqrt T)) (Jδ a x (Real.sqrt T))
      (A := |A|) (fun i' j' => (hA i' j').trans (le_abs_self A)) i j
    have hL0 : 0 ≤ p427LoadSum (D a) :=
      (abs_nonneg _).trans (loads_le_l369 (D a) i j).1
    have hc : ((2 : ℕ) : ℝ) * ((12 + ((2 : ℕ) : ℝ) * (|A| * 24)) * |A|) ≤ K := by
      rw [hK]; linarith
    exact h.trans (mul_le_mul_of_nonneg_right hc hL0)
  have hJ1m : ∀ p q : Vec 2, AEMeasurable (fun a => J1Heat a x (Real.sqrt T) p q) P :=
    fun p q => (aestronglyMeasurable_J1Heat hΛ0 P x (Real.sqrt T) hr0 p q).aemeasurable
  have hJδm : ∀ p q : Vec 2, euclideanNorm p < 1 → euclideanNorm q < 1 →
      AEMeasurable (fun a => Jδ a x (Real.sqrt T) p q) P := fun p q hp hq =>
    ((hJp p q hp hq).1.mono (localSigma_le _) le_rfl).aemeasurable
  have hYm : AEMeasurable (fun a => |p427HatX (J1Heat a x (Real.sqrt T)) abar i j -
      p427LocalS Jδ abar a x T i j|) P :=
    ((aemeasurable_hatX_l369 (fun p q _ _ => hJ1m p q) abar i j).sub
      (aemeasurable_hatX_l369 hJδm abar i j)).abs
  refine ((hsum.const_mul hK0).of_le_ae hYm (Filter.Eventually.of_forall hle)).mono_scale
    (le_of_eq ?_)
  ring

/-! ## Item 7: the quadratic error `|𝕏 − 𝕏̂(J₁)|`

Departure from the printed proof (erratum E-4.27-S6), item 7 (filled gap): on the event `|𝔾 − I| ≤ 1/2`,
`|𝕏 − 𝕏̂| ≤ C|𝕏|(|𝔾 − I| + |P_qq − ā⁻¹|)` (`p427_abs_sub_hatX_le`); off it
`|𝕏 − 𝕏̂| ≤ |𝕏| + C|J₁ − J̄|` on the loads, where `J̄ = homogenizedJ1 ā` has `𝕏̂(J̄) = 0`,
`P_qq(J̄) = ā⁻¹`. The three factors are `O_s(C T^{-1/2})` by (4.2), (4.3) and Theorem 4.6
(ii)-(iii) (`J1Heat_sub_homogenizedJ1`), and the interpolation lemma `osBound_of_split_l262` gives
`O_{s'}(C T^{-(1+δ₃)/2})`. -/

/-- The sum `Σ_{k,l} |A_{kl}|` of the absolute values of the entries. -/
def p427MatSum (A : Mat d) : ℝ := ∑ k, ∑ l, |A k l|

private theorem matSum_le_of_abs_le_l369 {A : Mat d} {c : ℝ} (h : ∀ k l, |A k l| ≤ c) :
    p427MatSum A ≤ d * (d * c) := by
  calc p427MatSum A ≤ ∑ _k : Fin d, ∑ _l : Fin d, c :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k l
    _ = d * (d * c) := by simp

private theorem matSum_one_l369 : p427MatSum (1 : Mat d) = d := by
  simp [p427MatSum, Matrix.one_apply, apply_ite]

section LinftyNorm

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem norm_le_matSum_l369 (A : Mat d) : ‖A‖ ≤ p427MatSum A := by
  rw [linfty_opNorm_def]
  have h : (Finset.univ.sup fun k : Fin d => ∑ l, ‖A k l‖₊) ≤ ∑ k, ∑ l, ‖A k l‖₊ :=
    Finset.sup_le fun k _ => Finset.single_le_sum (f := fun k => ∑ l, ‖A k l‖₊)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  calc ((Finset.univ.sup fun k : Fin d => ∑ l, ‖A k l‖₊ : NNReal) : ℝ)
      ≤ ((∑ k, ∑ l, ‖A k l‖₊ : NNReal) : ℝ) := by exact_mod_cast h
    _ = p427MatSum A := by simp [p427MatSum, NNReal.coe_sum, Real.norm_eq_abs]

private theorem abs_le_norm_l369 (A : Mat d) (i j : Fin d) : |A i j| ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ l, ‖A i l‖₊ :=
    Finset.single_le_sum (f := fun l => ‖A i l‖₊) (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ l, ‖A i l‖₊ ≤ Finset.univ.sup fun k => ∑ l, ‖A k l‖₊ :=
    Finset.le_sup (f := fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ i)
  have h3 : |A i j| = ((‖A i j‖₊ : NNReal) : ℝ) := by simp [Real.norm_eq_abs]
  rw [h3]
  exact_mod_cast h1.trans h2

/-- Departure from the printed proof (erratum E-4.27-S6), item 7: **the quadratic error on the event
`Σ|𝔾 − I| ≤ 1/2`**, entrywise: for `N` symmetric and `ā` invertible,
`|(𝕏 − 𝕏̂)_{ij}| ≤ 2d Σ|𝕏| (Σ|𝔾 − I| + Σ|P_qq − ā⁻¹| Σ|ā|)` with `𝕏 = 𝔽 − ā𝔾`,
`𝕏̂ = p427HatX (blockJ1 𝔾 𝔽 N) ā` and `P_qq = 𝔾N𝔾ᵀ` (`norm_sub_hat_le_l263` in the `ℓ^∞`
operator norm; `𝔾` is invertible by the Neumann series). -/
theorem p427_abs_sub_hatX_le {G F N abar : Mat d} (hN : Nᵀ = N) (habar : IsUnit abar.det)
    (hG : p427MatSum (G - 1) ≤ 1 / 2) (i j : Fin d) :
    |(F - abar * G) i j - p427HatX (blockJ1 G F N) abar i j| ≤
      2 * d * p427MatSum (F - abar * G) *
        (p427MatSum (G - 1) + p427MatSum (G * N * Gᵀ - abar⁻¹) * p427MatSum abar) := by
  have : CompleteSpace (Mat d) := FiniteDimensional.complete ℝ (Mat d)
  have hG' : ‖G - 1‖ ≤ 1 / 2 := (norm_le_matSum_l369 _).trans hG
  have h1 : ‖1 - G‖ < 1 := by rw [norm_sub_rev]; linarith
  have hGG : (↑(Units.oneSub (1 - G) h1)⁻¹ : Mat d) * G = 1 := by
    simpa using (Units.oneSub (1 - G) h1).inv_mul
  have haa : abar⁻¹ * abar = 1 := Matrix.nonsing_inv_mul abar habar
  have hX : p427HatX (blockJ1 G F N) abar = (F - abar * G) * N * Gᵀ * abar := by
    rw [p427HatX_blockJ1 hN, transpose_sub_mul_eq_l263 hN]
  have hb := norm_sub_hat_le_l263 (X := F - abar * G) (N := N) (Gt := Gᵀ) hGG haa hG'
  rw [← hX] at hb
  have hent := abs_le_norm_l369 ((F - abar * G) - p427HatX (blockJ1 G F N) abar) i j
  rw [Matrix.sub_apply] at hent
  have h1n : ‖(1 : Mat d)‖ ≤ d := (norm_le_matSum_l369 1).trans (le_of_eq matSum_one_l369)
  have hx := norm_le_matSum_l369 (F - abar * G)
  have hg := norm_le_matSum_l369 (G - 1)
  have hp := norm_le_matSum_l369 (G * N * Gᵀ - abar⁻¹)
  have ha := norm_le_matSum_l369 abar
  have h0 : ∀ A : Mat d, 0 ≤ p427MatSum A := fun A => by unfold p427MatSum; positivity
  refine hent.trans (hb.trans ?_)
  gcongr
  · exact mul_nonneg (by positivity) (h0 _)
  · exact h0 _

end LinftyNorm

/-- `J̄ = homogenizedJ1 ā` is `blockJ1 I ā ā⁻¹` for `ā` symmetric and invertible. -/
private theorem homogenizedJ1_eq_blockJ1_l369 {A : Mat d} (hs : Aᵀ = A) (hA : IsUnit A.det) :
    homogenizedJ1 A = blockJ1 1 A A⁻¹ := by
  funext p q
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hAi' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have e1 : A⁻¹ *ᵥ (A *ᵥ p) = p := by rw [mulVec_mulVec, hAi, one_mulVec]
  have e2 : (A *ᵥ p) ⬝ᵥ (A⁻¹ *ᵥ q) = p ⬝ᵥ q := by
    have h := transpose_mulVec_dotProduct_l263 A p (A⁻¹ *ᵥ q)
    rw [hs, mulVec_mulVec, hAi', one_mulVec] at h
    exact h
  have e3 : (A *ᵥ p) ⬝ᵥ p = p ⬝ᵥ (A *ᵥ p) := dotProduct_comm _ _
  have e4 : q ⬝ᵥ p = p ⬝ᵥ q := dotProduct_comm _ _
  show (1 / 2 : ℝ) * (p ⬝ᵥ (A *ᵥ p)) + (1 / 2 : ℝ) * (q ⬝ᵥ (A⁻¹ *ᵥ q)) - p ⬝ᵥ q =
    (1 / 2 : ℝ) * ((1ᵀ *ᵥ q - Aᵀ *ᵥ p) ⬝ᵥ (A⁻¹ *ᵥ (1ᵀ *ᵥ q - Aᵀ *ᵥ p)))
  rw [transpose_one, one_mulVec, hs, mulVec_sub, e1, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, e2, e3, e4]
  ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 7: `𝕏̂(J̄) = 0` and `P_qq(J̄) = ā⁻¹` for
`J̄ = homogenizedJ1 ā`. -/
theorem p427HatX_homogenizedJ1 {A : Mat d} (hs : Aᵀ = A) (hA : IsUnit A.det) :
    p427HatX (homogenizedJ1 A) A = 0 ∧ p427HatPqq (homogenizedJ1 A) = A⁻¹ := by
  have hN : (A⁻¹)ᵀ = A⁻¹ := transpose_inv_eq_l263 hs
  rw [homogenizedJ1_eq_blockJ1_l369 hs hA, p427HatX_blockJ1 hN, p427HatPqq_blockJ1 hN]
  refine ⟨?_, by simp⟩
  rw [hs, one_mul, Matrix.nonsing_inv_mul A hA, transpose_one, mul_one,
    Matrix.mul_nonsing_inv A hA, sub_self, zero_mul]

private theorem abs_le_matSum_l369 (A : Mat d) (k l : Fin d) : |A k l| ≤ p427MatSum A :=
  (Finset.single_le_sum (f := fun l => |A k l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-! ### The block matrices at the heat kernel -/

section Blocks

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- `𝔾`: the `i`-th column is `∫ Φ_{x,r} Wᵢ`, `Wᵢ = eᵢ + ∇φ_{eᵢ}` (`gradientMatrix`). -/
def p427GradAvg (S : HomogenizationData P) (a : CoefficientField d Λ) (x : Vec d) (r : ℝ) :
    Mat d := gradientMatrix (heatKernel x r) (correctorColumn S a)

/-- `𝔽`: the `i`-th column is `∫ Φ_{x,r} a Wᵢ` (`fluxMatrix`). -/
def p427FluxAvg (S : HomogenizationData P) (a : CoefficientField d Λ) (x : Vec d) (r : ℝ) :
    Mat d := fluxMatrix a (heatKernel x r) (correctorColumn S a)

/-- Departure from the printed proof (erratum E-4.27-S6): `𝕏`, the `i`-th column is `∫ Φ_{x,r} Ξ_{eᵢ}`. -/
def p427XiAvg (S : HomogenizationData P) (a : CoefficientField d Λ) (x : Vec d) (r : ℝ) :
    Mat d := fun k i => ∫ y, heatKernel x r y * p427Xi S a (unitVector i) y k

private def dotCLM_l369 (v : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ k, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k

private theorem dotCLM_apply_l369 (v w : Vec d) : dotCLM_l369 v w = v ⬝ᵥ w := by
  simp [dotCLM_l369, dotProduct]

private theorem integral_apply_l369 {F : Vec d → Vec d} (hF : Integrable F) (k : Fin d) :
    (∫ y, F y) k = ∫ y, F y k :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).integral_comp_comm hF).symm

private theorem dot_comm_l369 (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Departure from the printed proof (erratum E-4.27-S6), item 6 at the heat kernel: almost surely, the Gram
matrix of `Φ_{x,r}` is symmetric, `J₁(Φ_{x,r}, ·, ·) = blockJ1 𝔾 𝔽 N` with `N` its inverse (the
formula (4.8), `ae_J1Heat_eq_half_dot_inv`), and `𝕏 = 𝔽 − ā𝔾`. -/
theorem p427_ae_blocks (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P, (∃ N : Mat d, Nᵀ = N ∧
      J1Heat a x r = blockJ1 (p427GradAvg S a x r) (p427FluxAvg S a x r) N) ∧
      p427XiAvg S a x r = p427FluxAvg S a x r - S.homogenized * p427GradAvg S a x r := by
  have hgood := ae_all_iff.2 fun i : Fin d =>
    ae_corrector_good_t41 hd hΛ hP S (unitVector i) x hr
  filter_upwards [ae_J1Heat_eq_half_dot_inv firstOrderLiouville_printed hd hΛ hP S, hgood] with a hJ hg
  have hW : ∀ i, Integrable fun y => heatKernel x r y • correctorColumn S a i y := fun i => by
    have h := ((integrable_heatKernel x hr).smul_const (unitVector i)).add (hg i).2.2.1
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [correctorColumn, smul_add, Pi.add_apply]
  have hF : ∀ i, Integrable fun y => heatKernel x r y • (a y).mulVec (correctorColumn S a i y) :=
    fun i => (hg i).2.2.2.1
  have hload : ∀ p q, J1Load S a (heatKernel x r) p q =
      (p427GradAvg S a x r)ᵀ *ᵥ q - (p427FluxAvg S a x r)ᵀ *ᵥ p := fun p q => by
    funext i
    have hpt : (fun y => heatKernel x r y * (-dot p ((a y).mulVec (correctorColumn S a i y)) +
        dot q (correctorColumn S a i y))) = fun y =>
        -dotCLM_l369 p (heatKernel x r y • (a y).mulVec (correctorColumn S a i y)) +
          dotCLM_l369 q (heatKernel x r y • correctorColumn S a i y) := by
      funext y
      rw [dotCLM_apply_l369, dotCLM_apply_l369, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      unfold dot dotProduct
      ring
    show (∫ y, heatKernel x r y * (-dot p ((a y).mulVec (correctorColumn S a i y)) +
      dot q (correctorColumn S a i y))) = _
    rw [hpt, integral_add ((dotCLM_l369 p).integrable_comp (hF i)).fun_neg
      ((dotCLM_l369 q).integrable_comp (hW i)), integral_neg,
      (dotCLM_l369 p).integral_comp_comm (hF i), (dotCLM_l369 q).integral_comp_comm (hW i),
      dotCLM_apply_l369, dotCLM_apply_l369, neg_add_eq_sub]
    simp only [Pi.sub_apply, mulVec, dotProduct, transpose_apply, p427GradAvg, p427FluxAvg,
      gradientMatrix, fluxMatrix, Matrix.of_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hMs : (J1Gram S a (heatKernel x r))ᵀ = J1Gram S a (heatKernel x r) := by
    ext i j
    simp only [transpose_apply, J1Gram]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [dot_comm_l369, dot_mulVec_comm_of_symm_l267 (a.symmetric y), dot_comm_l369]
  refine ⟨⟨(J1Gram S a (heatKernel x r))⁻¹, transpose_inv_eq_l263 hMs, ?_⟩, ?_⟩
  · funext p q
    rw [(hJ x r hr p q).2]
    exact half_dot_eq_blockJ1_l263 (hload p q)
  · ext k i
    set L : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).comp
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.homogenized)) with hL
    have hLapp : ∀ v : Vec d, L v = (S.homogenized *ᵥ v) k := fun v => rfl
    have hpt : (fun y => heatKernel x r y * p427Xi S a (unitVector i) y k) = fun y =>
        (heatKernel x r y • (a y).mulVec (correctorColumn S a i y)) k -
          L (heatKernel x r y • correctorColumn S a i y) := by
      funext y
      rw [hLapp, Matrix.mulVec_smul]
      simp only [p427Xi, correctorColumn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hFk : Integrable fun y =>
        (heatKernel x r y • (a y).mulVec (correctorColumn S a i y)) k :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).integrable_comp (hF i)
    show (∫ y, heatKernel x r y * p427Xi S a (unitVector i) y k) = _
    rw [hpt, integral_sub hFk (L.integrable_comp (hW i)), L.integral_comp_comm (hW i), hLapp,
      ← integral_apply_l369 (hF i)]
    simp only [Matrix.sub_apply, p427FluxAvg, p427GradAvg, gradientMatrix, fluxMatrix,
      Matrix.of_apply, mul_apply, mulVec, dotProduct]

/-- `∫ Φ_{x,r} Wᵢ` for the correctors of `S.doubleHalf` is `eᵢ + 2 ∫ Φ_{x,r} ∇φ_{eᵢ/2}`. -/
private theorem integral_heatKernel_smul_doubleHalf_l369 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {r : ℝ} (hr : 0 < r) (l : Fin d)
    (hg : Integrable fun y => heatKernel x r y •
      (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y) :
    (∫ y, heatKernel x r y • correctorColumn S.doubleHalf a l y) = unitVector l +
      (2 : ℝ) • ∫ y, heatKernel x r y • (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y := by
  have hpt : (fun y => heatKernel x r y • correctorColumn S.doubleHalf a l y) = fun y =>
      heatKernel x r y • unitVector l + (2 : ℝ) • (heatKernel x r y •
        (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y) := by
    funext y
    have hg2 : (S.doubleHalf.corrector (unitVector l)).grad a y =
        (2 : ℝ) • (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y :=
      funext fun j => HomogenizationData.doubleHalf_grad S (unitVector l) a y j
    simp only [correctorColumn, hg2, smul_add]
    rw [smul_comm]
  have hg2 : Integrable fun y => (2 : ℝ) • (heatKernel x r y •
      (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y) := hg.smul (2 : ℝ)
  rw [hpt, integral_add ((integrable_heatKernel x hr).smul_const _) hg2,
    integral_smul_const, integral_smul, integral_heatKernel x hr, one_smul]

end Blocks

/-! ### The `O_s` bound of item 7 -/

private theorem exists_osBound_nonneg_l369 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s θ : ℝ} (h : AEOsBound P X s θ) :
    ∃ Y : Ω → ℝ, (∀ ω, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, X ω ≤ Y ω) ∧ OsBound P Y s θ := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have e : ∀ ω, max (max (Y ω) 0) 0 = max (Y ω) 0 := fun ω => max_eq_left (le_max_right _ _)
  refine ⟨fun ω => max (Y ω) 0, fun _ => le_max_right _ _,
    hXY.mono fun ω hω => by rw [hω]; exact le_max_left _ _, hY.1.max measurable_const, hY.2.1,
    hY.2.2.1, ?_⟩
  simpa only [e] using hY.2.2.2

private theorem aeOsBound_matSum_l369 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NeZero d] {A : Ω → Mat d} {s θ : ℝ} (hs1 : 1 ≤ s)
    (h : ∀ k l, AEOsBound P (fun ω => |A ω k l|) s θ) :
    AEOsBound P (fun ω => p427MatSum (A ω)) s (d * (d * θ)) := by
  have h2 := aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun k _ =>
    aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun l _ => h k l
  refine h2.mono_scale (le_of_eq ?_)
  simp

/-- `|ā_{ij}| ≤ Λ` for a symmetric `ā` with `|āξ| ≤ Λ|ξ|` (the bound `A = Λ` of item 8). -/
theorem p427_abs_homogenized_le {Λ : ℝ} {A : Mat d} (hs : Aᵀ = A)
    (hB : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (i j : Fin d) : |A i j| ≤ Λ := by
  have h1 := abs_apply_le_euclideanNorm (A *ᵥ unitVector j) i
  have h2 := euclideanNorm_homogenized_mulVec_le hs hB hΛ (unitVector j)
  have h3 : (A *ᵥ unitVector j) i = A i j := by
    simp [unitVector, mulVec, dotProduct, Pi.single_apply]
  rw [h3] at h1
  rw [euclideanNorm_unitVector_eq_one, mul_one] at h2
  linarith

/-- The exponent conditions of `osBound_of_split_l262` for `s₁ = (s + 2)/2`, `σ = s₁/2`,
`κ = s₁/(2s)`, `δ₃ = (2 − s)/8` and `ς = s₁` (E-4.27-S6, item 7). -/
private theorem p427_split_exponents_l369 {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    (2 - s) / 8 * ((s + 2) / 2) ≤ (s + 2) / 2 / (2 * s) * ((s + 2) / 2 - s) ∧
    (s + 2) / 2 / (2 * s) * (s - (s + 2) / 2 / 2) ≤ (1 - (2 - s) / 8) * ((s + 2) / 2 / 2) ∧
    (s + 2) / 2 / (2 * s) * s < (s + 2) / 2 := by
  have h2s : 0 ≤ 2 - s := by linarith
  have hs2' : 0 ≤ s + 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : (s + 2) / 2 / (2 * s) * ((s + 2) / 2 - s) - (2 - s) / 8 * ((s + 2) / 2) =
        (s + 2) * (2 - s) * (2 - s) / (16 * s) := by field_simp; ring
    have : 0 ≤ (s + 2) * (2 - s) * (2 - s) / (16 * s) :=
      div_nonneg (mul_nonneg (mul_nonneg hs2' h2s) h2s) (by positivity)
    linarith
  · have e : (1 - (2 - s) / 8) * ((s + 2) / 2 / 2) - (s + 2) / 2 / (2 * s) *
        (s - (s + 2) / 2 / 2) = (s + 2) * (s ^ 2 + 4) / (32 * s) := by field_simp; ring
    have : 0 ≤ (s + 2) * (s ^ 2 + 4) / (32 * s) := by positivity
    linarith
  · have e : (s + 2) / 2 / (2 * s) * s = (s + 2) / 4 := by field_simp; ring
    rw [e]
    linarith

/-- Departure from the printed proof (erratum E-4.27-S6), item 7 (filled gap): the three inputs of
`p427_step6_quadratic` at `r = √T`, each `O_{s₁}(C T^{-1/2})`: `Σ|𝕏|` ((4.3) at `e_l/2`,
`p427_xi_heat_large_l267`), a variable `Z_G = Σ_l 4|∫Φ_{x,r} ∇φ_{e_l/2}|` dominating `Σ|𝔾 − I|`
((4.2), `theorem_4_1_gradient`), and `Σ_{loads}|J₁ − J̄|` (Theorem 4.6 (ii)-(iii),
`J1Heat_sub_homogenizedJ1`). -/
private theorem p427_step6_inputs_l369 {Λ : ℝ} (hΛ : 1 < Λ) {s₁ : ℝ} (hs₁0 : 0 < s₁)
    (hs₁1 : 1 < s₁) (hs₁2 : s₁ < 2) :
    ∃ cX cG cJ : ℝ, 0 < cX ∧ 0 < cG ∧ 0 < cJ ∧ ∀ P : Measure (CoefficientField 2 Λ),
      LawHypotheses P → ∀ (S : HomogenizationData P) (x : Vec 2) (T : ℝ), 1 ≤ T →
        AEOsBound P (fun a => p427MatSum (p427XiAvg S.doubleHalf a x (Real.sqrt T))) s₁
          (cX * T ^ (-(1 : ℝ) / 2)) ∧
        (∃ ZG : CoefficientField 2 Λ → ℝ, AEOsBound P ZG s₁ (cG * T ^ (-(1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, p427MatSum (p427GradAvg S.doubleHalf a x (Real.sqrt T) - 1) ≤ ZG a) ∧
        AEOsBound P (fun a => p427LoadSum (J1Heat a x (Real.sqrt T) -
          homogenizedJ1 S.homogenized)) s₁ (cJ * T ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨Cx, hCx, hXin⟩ := p427_xi_heat_large_l267 (d := 2) le_rfl hΛ hs₁0 hs₁2
  obtain ⟨Cg, hCg, hGin⟩ := theorem_4_1_gradient (d := 2) le_rfl hΛ hs₁0 hs₁2
  obtain ⟨CJ, hCJ, hJin⟩ := J1Heat_sub_homogenizedJ1 (d := 2) le_rfl hΛ hs₁0 hs₁2
  set cX : ℝ := 8 * Cx with hcX
  set cG : ℝ := 8 * Cg with hcG
  set cJ : ℝ := 16 * CJ with hcJ
  refine ⟨cX, cG, cJ, by positivity, by positivity, by positivity, ?_⟩
  intro P hP S x T hT
  have := hP.1
  set r : ℝ := Real.sqrt T with hr
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hr1 : 1 ≤ r := by rw [hr, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have hr0 : 0 < r := by linarith
  set θ : ℝ := T ^ (-(1 : ℝ) / 2) with hθ
  have hrθ : r ^ (-((2 : ℕ) : ℝ) / 2) = θ := by
    rw [hr, hθ, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
    congr 1
    push_cast
    ring
  have he : ∀ l : Fin 2, euclideanNorm ((1 / 2 : ℝ) • unitVector l) < 1 :=
    euclideanNorm_half_smul_unitVector_lt_one
  -- `Z_X = Σ|𝕏|`
  have hZX : AEOsBound P (fun a => p427MatSum (p427XiAvg S.doubleHalf a x r)) s₁ (cX * θ) := by
    have hk : ∀ k l : Fin 2, AEOsBound P (fun a => |p427XiAvg S.doubleHalf a x r k l|) s₁
        (2 * (Cx * θ)) := fun k l => by
      have hpt : ∀ a y, heatKernel x r y * p427Xi S.doubleHalf a (unitVector l) y k =
          2 * (heatKernel x r y * p427Xi S a ((1 / 2 : ℝ) • unitVector l) y k) := fun a y => by
        rw [p427Xi_doubleHalf]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have e : (fun a => |p427XiAvg S.doubleHalf a x r k l|) = fun a =>
          2 * |∫ y, heatKernel x r y * p427Xi S a ((1 / 2 : ℝ) • unitVector l) y k| := by
        funext a
        simp only [p427XiAvg, hpt, integral_const_mul, abs_mul, abs_two]
      rw [e, ← hrθ]
      exact (hXin P hP S _ (he l) k x r hr1).const_mul two_pos
    refine (aeOsBound_matSum_l369 hs₁1.le hk).mono_scale (le_of_eq ?_)
    rw [hcX]; push_cast; ring
  -- `Z_G = Σ_l 4|∫Φ ∇φ_{e_l/2}|` dominates `Σ|𝔾 − I|`
  set ZG : CoefficientField 2 Λ → ℝ := fun a => ∑ l : Fin 2, 4 * euclideanNorm
    (∫ y, heatKernel x r y • (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y) with hZGdef
  have hZG : AEOsBound P ZG s₁ (cG * θ) := by
    have h := aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs₁1.le fun l _ =>
      ((hGin P hP S _ (he l) x r hr1).2.const_mul (by norm_num : (0 : ℝ) < 4))
    refine h.mono_scale (le_of_eq ?_)
    rw [hrθ, hcG]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hG2 : ∀ᵐ a ∂P, p427MatSum (p427GradAvg S.doubleHalf a x r - 1) ≤ ZG a := by
    filter_upwards [ae_all_iff.2 fun l => (hGin P hP S _ (he l) x r hr1).1] with a hint
    have hent : ∀ k l, (p427GradAvg S.doubleHalf a x r - 1) k l = 2 *
        (∫ y, heatKernel x r y • (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y) k :=
      fun k l => by
        simp only [Matrix.sub_apply, p427GradAvg, gradientMatrix, Matrix.of_apply,
          integral_heatKernel_smul_doubleHalf_l369 S a x hr0 l (hint l), Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, unitVector, Pi.single_apply, Matrix.one_apply]
        ring
    unfold p427MatSum
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [hent, abs_mul, abs_two]
    set v := ∫ y, heatKernel x r y • (S.corrector ((1 / 2 : ℝ) • unitVector l)).grad a y
    calc ∑ k, 2 * |v k| ≤ ∑ _k : Fin 2, 2 * euclideanNorm v :=
          Finset.sum_le_sum fun k _ => by
            have := abs_apply_le_euclideanNorm v k
            linarith
      _ = 4 * euclideanNorm v := by simp; ring
  -- `Z_J = Σ_{loads} |J₁ − J̄|`
  set D : CoefficientField 2 Λ → Vec 2 → Vec 2 → ℝ :=
    fun a => J1Heat a x r - homogenizedJ1 S.homogenized with hD
  have hZJ : AEOsBound P (fun a => p427LoadSum (D a)) s₁ (cJ * θ) := by
    have hl : ∀ p q, euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |D a p q|) s₁ (CJ * θ) := fun p q hp hq => by
      rw [← hrθ]
      simpa only [hD, Pi.sub_apply] using hJin P hP S x r hr1 p q hp hq
    refine (aeOsBound_loadSum_l369 hs₁1.le hl).mono_scale (le_of_eq ?_)
    rw [hcJ]; push_cast; ring
  exact ⟨hZX, ⟨ZG, hZG, hG2⟩, hZJ⟩

/-- Departure from the printed proof (erratum E-4.27-S6), **item 7** (filled gap): in
`d = 2`, for `0 < s < 2` there are `C` and `δ₃ > 0` such that for every law, every `x` and
`T ≥ 1`, the commutator average `𝕏 = Φ(T) ∗ Ξ(x)` (columns `∫Φ_{x,√T} Ξ_{eⱼ}`, correctors of
`S.doubleHalf`) and the combination `𝕏̂` of the values of `J₁(Φ_{x,√T}, ·, ·)` (`p427HatX`)
satisfy `|𝕏 − 𝕏̂|_{ij} = O_s(C T^{-(1+δ₃)/2})`. Here `s₁ = (s + 2)/2`, `δ₃ = (2 − s)/8`,
`κ = s₁/(2s)`; the inputs are (4.2), (4.3) at `e_l/2` (`theorem_4_1_gradient`,
`p427_xi_heat_large_l267`) and Theorem 4.6 (ii)-(iii) (`J1Heat_sub_homogenizedJ1`), each
`O_{s₁}(C T^{-1/2})` (`p427_step6_inputs_l369`); the fine bound is `p427_abs_sub_hatX_le` on
`Σ|𝔾 − I| ≤ 1/2`, the coarse bound `|𝕏| + C Σ|J₁ − J̄|`, and `osBound_of_split_l262`
interpolates. -/
theorem p427_step6_quadratic {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C δ₃ : ℝ, 0 < C ∧ 0 < δ₃ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (x : Vec 2) (T : ℝ), 1 ≤ T → ∀ i j : Fin 2,
        AEOsBound P (fun a => |p427XiAvg S.doubleHalf a x (Real.sqrt T) i j -
          p427HatX (J1Heat a x (Real.sqrt T)) S.homogenized i j|) s
          (C * T ^ (-(1 + δ₃) / 2)) := by
  -- the exponents of `osBound_of_split_l262`
  set s₁ : ℝ := (s + 2) / 2 with hs₁
  have hs₁1 : 1 < s₁ := by rw [hs₁]; linarith
  have hs₁2 : s₁ < 2 := by rw [hs₁]; linarith
  have hss₁ : s < s₁ := by rw [hs₁]; linarith
  have hs₁0 : 0 < s₁ := by linarith
  set σ : ℝ := s₁ * s₁ / (s₁ + s₁) with hσ
  have hσe : σ = s₁ / 2 := by rw [hσ]; field_simp; ring
  have hσ0 : 0 < σ := by rw [hσe]; linarith
  set κ : ℝ := s₁ / (2 * s) with hκ
  set δ₃ : ℝ := (2 - s) / 8 with hδ₃
  have hδ0 : 0 < δ₃ := by rw [hδ₃]; linarith
  have hδ1 : δ₃ < 1 := by rw [hδ₃]; linarith
  have hκ0 : 0 < κ := by positivity
  obtain ⟨hδκ, hσκ', hςκ⟩ := p427_split_exponents_l369 hs0 hs2
  have hσκ : κ * (s - σ) ≤ (1 - δ₃) * σ := by rw [hσe]; exact hσκ'
  -- the inputs, `O_{s₁}(C T^{-1/2})`
  obtain ⟨cX, cG, cJ, hcX, hcG, hcJ, hin⟩ := p427_step6_inputs_l369 hΛ hs₁0 hs₁1 hs₁2
  have hΛ0 : 0 < Λ := by linarith
  set KA : ℝ := ((2 : ℕ) : ℝ) * ((12 + ((2 : ℕ) : ℝ) * (Λ * 24)) * Λ) with hKA
  have hKA0 : 0 < KA := by positivity
  set K : ℝ := max (cX + KA * cJ) (4 * (cX * (cG + 384 * Λ * cJ))) with hK
  have hK0 : 0 < K := lt_max_of_lt_left (by positivity)
  set K₃ : ℝ := 2 * cG with hK₃
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨(8 : ℝ) ^ s⁻¹ * splitConstant_l262 s₁ σ s₁ s δ₃ κ K K₃ 2, δ₃,
    mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (le_max_left _ _)), hδ0, ?_⟩
  intro P hP S x T hT i j
  have := hP.1
  obtain ⟨hZX, ⟨ZG, hZG, hG2⟩, hZJ⟩ := hin P hP S x T hT
  set r : ℝ := Real.sqrt T with hr
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  set θ : ℝ := T ^ (-(1 : ℝ) / 2) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by linarith) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hdet : IsUnit S.homogenized.det :=
    BaseExponent.isUnit_det_of_coercive fun ξ => (S.homogenizedMatrixBounds hΛ0.le ξ).1
  have hA : ∀ k l, |S.homogenized k l| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  obtain ⟨hX0, hP0⟩ := p427HatX_homogenizedJ1 S.symmetric hdet
  set D : CoefficientField 2 Λ → Vec 2 → Vec 2 → ℝ :=
    fun a => J1Heat a x r - homogenizedJ1 S.homogenized with hD
  replace hZJ : AEOsBound P (fun a => p427LoadSum (D a)) s₁ (cJ * θ) := hZJ
  obtain ⟨YX, hYX0, hYXle, hYX⟩ := exists_osBound_nonneg_l369 hZX
  obtain ⟨YG, hYG0, hYGle, hYG⟩ := exists_osBound_nonneg_l369 hZG
  obtain ⟨YJ, hYJ0, hYJle, hYJ⟩ := exists_osBound_nonneg_l369 hZJ
  -- the variable `X` and a measurable version
  set X : CoefficientField 2 Λ → ℝ := fun a => |p427XiAvg S.doubleHalf a x r i j -
    p427HatX (J1Heat a x r) S.homogenized i j| with hXdef
  have hXm : AEMeasurable X P :=
    ((measurable_integral_heatKernel_mul_p427Xi S.doubleHalf (unitVector j) x r i).aemeasurable.sub
      (aemeasurable_hatX_l369 (fun p q _ _ =>
        (aestronglyMeasurable_J1Heat hΛ0.le P x r hr0 p q).aemeasurable) S.homogenized i j)).abs
  -- the coarse bound
  have hcoarse : ∀ a, X a ≤ p427MatSum (p427XiAvg S.doubleHalf a x r) + KA * p427LoadSum (D a) :=
    fun a => by
      have h1 := p427_abs_hatX_sub_le (J1Heat a x r) (homogenizedJ1 S.homogenized) hA i j
      rw [hX0, Matrix.zero_apply, sub_zero] at h1
      have h2 := abs_le_matSum_l369 (p427XiAvg S.doubleHalf a x r) i j
      have h3 := abs_sub (p427XiAvg S.doubleHalf a x r i j)
        (p427HatX (J1Heat a x r) S.homogenized i j)
      show _ ≤ _ + KA * p427LoadSum (J1Heat a x r - homogenizedJ1 S.homogenized)
      linarith
  -- the fine bound on `E`
  set E : Set (CoefficientField 2 Λ) :=
    {a | p427MatSum (p427GradAvg S.doubleHalf a x r - 1) ≤ 1 / 2} with hE
  have hfine : ∀ᵐ a ∂P, a ∈ E → X a ≤ 4 * (YX a * (YG a + 384 * Λ * YJ a)) := by
    filter_upwards [p427_ae_blocks le_rfl hΛ hP S.doubleHalf x hr0, hG2, hYXle, hYGle, hYJle]
      with a hblk hg2 hx hg hj ha
    obtain ⟨⟨N, hN, hJb⟩, hXi⟩ := hblk
    set Gm := p427GradAvg S.doubleHalf a x r
    set Fm := p427FluxAvg S.doubleHalf a x r
    have hXi' : p427XiAvg S.doubleHalf a x r = Fm - S.homogenized * Gm := hXi
    have hb := p427_abs_sub_hatX_le (F := Fm) hN hdet ha i j
    rw [← hJb, ← hXi'] at hb
    have hPq : Gm * N * Gmᵀ - S.homogenized⁻¹ = p427HatPqq (D a) := by
      rw [← p427HatPqq_blockJ1 (F := Fm) hN, ← hJb, ← hP0, p427HatPqq_sub]
    have hmP : p427MatSum (Gm * N * Gmᵀ - S.homogenized⁻¹) ≤ 2 * (2 * (24 * YJ a)) := by
      rw [hPq]
      refine (matSum_le_of_abs_le_l369 (c := 24 * YJ a) fun k l =>
        (abs_hatPqq_le_l369 (D a) k l).trans ?_).trans (le_of_eq (by push_cast; ring))
      exact mul_le_mul_of_nonneg_left hj (by norm_num)
    have hmA : p427MatSum S.homogenized ≤ 2 * (2 * Λ) :=
      (matSum_le_of_abs_le_l369 hA).trans (le_of_eq (by push_cast; ring))
    have h0 : ∀ A : Mat 2, 0 ≤ p427MatSum A := fun A => by unfold p427MatSum; positivity
    have hPA : p427MatSum (Gm * N * Gmᵀ - S.homogenized⁻¹) * p427MatSum S.homogenized ≤
        384 * Λ * YJ a := by
      have := mul_le_mul hmP hmA (h0 _) (by have := hYJ0 a; positivity)
      linarith
    have hsum : p427MatSum (Gm - 1) + p427MatSum (Gm * N * Gmᵀ - S.homogenized⁻¹) *
        p427MatSum S.homogenized ≤ YG a + 384 * Λ * YJ a := by linarith
    have hfin := mul_le_mul hx hsum (add_nonneg (h0 _) (mul_nonneg (h0 _) (h0 _))) (hYX0 a)
    push_cast at hb
    show X a ≤ _
    linarith
  -- the bad event
  have hEc : P Eᶜ ≤ ENNReal.ofReal (2 * Real.exp (-((K₃⁻¹ * θ⁻¹) ^ s₁))) := by
    have hx0 : (0 : ℝ) ≤ K₃⁻¹ * θ⁻¹ := by positivity
    have htail := hYG.measureReal_ge_le hx0
    have hcG0 : 0 < cG := by positivity
    have hhalf : cG * θ * (K₃⁻¹ * θ⁻¹) = 1 / 2 := by
      rw [hK₃]; field_simp
    rw [hhalf] at htail
    have hsub : Eᶜ ≤ᵐ[P] {a | 1 / 2 ≤ YG a} := by
      filter_upwards [hG2, hYGle] with a h1 h2 ha
      have ha' : ¬ p427MatSum (p427GradAvg S.doubleHalf a x r - 1) ≤ 1 / 2 := ha
      show 1 / 2 ≤ YG a
      linarith [not_le.mp ha']
    refine (measure_mono_ae hsub).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htail
  -- the interpolation
  have h1 : OsBound P (fun a => YX a + KA * YJ a) s₁ (K * θ) := by
    refine (osBound_add hYX (hYJ.const_mul hKA0) hs₁1.le).mono_scale ?_
    calc cX * θ + KA * (cJ * θ) = (cX + KA * cJ) * θ := by ring
      _ ≤ K * θ := mul_le_mul_of_nonneg_right (le_max_left _ _) hθ0.le
  have h2 : OsBound P (fun a => 4 * (YX a * (YG a + 384 * Λ * YJ a))) σ (K * θ ^ 2) := by
    have hW := osBound_add hYG (hYJ.const_mul (by positivity : (0 : ℝ) < 384 * Λ)) hs₁1.le
    have hM := (hYX.mul hW hYX0 fun a => by have := hYG0 a; have := hYJ0 a; positivity).const_mul
      (by norm_num : (0 : ℝ) < 4)
    refine hM.mono_scale ?_
    calc 4 * (cX * θ * (cG * θ + 384 * Λ * (cJ * θ))) =
        4 * (cX * (cG + 384 * Λ * cJ)) * θ ^ 2 := by ring
      _ ≤ K * θ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hX1 : ∀ᵐ a ∂P, hXm.mk X a ≤ YX a + KA * YJ a := by
    filter_upwards [hXm.ae_eq_mk, hYXle, hYJle] with a hmk hx hj
    rw [← hmk]
    have := hcoarse a
    have := mul_le_mul_of_nonneg_left hj hKA0.le
    linarith
  have hX2 : ∀ᵐ a ∂P, a ∈ E → hXm.mk X a ≤ 4 * (YX a * (YG a + 384 * Λ * YJ a)) := by
    filter_upwards [hXm.ae_eq_mk, hfine] with a hmk hf ha
    rw [← hmk]
    exact hf ha
  have hsplit := osBound_of_split_l262 hs0 hss₁ hσ0 hδ0 hδ1 hκ0 hδκ hσκ hςκ hK0 hK₃0
    (by norm_num : (1 : ℝ) ≤ 2) hθ0 hθ1 hXm.measurable_mk h1 hX1 h2 hX2 hEc
  refine (hsplit.aeOsBound_of_ae_eq hXm.ae_eq_mk).mono_scale (le_of_eq ?_)
  rw [hθ, ← Real.rpow_mul hT0]
  have : -(1 : ℝ) / 2 * (1 + δ₃) = -(1 + δ₃) / 2 := by ring
  rw [this]
  ring

/-! ## Item 9: the measurability of `S_k` and the linearity of `Ξ_e` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: **the measurability lemma for `S_k`**. If
`(a, x) ↦ 1_U(x) F(a, x)` is `F(V) ⊗ Borel`-measurable (for `F = S(T, ·)_{ij}`: the joint clause of
`p427_step6_localization`) and `g` is measurable and vanishes off `U`, then `a ↦ ∫ g F(a, ·)` is
`F(V)`-measurable. It is to be applied with `g = ∂_iΨ_k`, `U = supp ∇Ψ_k` and `V = Ã_k` to
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e`. -/
theorem p427_measurable_integral_mul_of_joint {Λ : ℝ} {U V : Set (Vec d)}
    {F : CoefficientField d Λ → Vec d → ℝ}
    (hF : @Measurable (CoefficientField d Λ × Vec d) ℝ
      (@Prod.instMeasurableSpace _ _ (localSigma V) _) _ (fun w => U.indicator (F w.1) w.2))
    {g : Vec d → ℝ} (hg : Measurable g) (hgU : ∀ x, x ∉ U → g x = 0) :
    @Measurable (CoefficientField d Λ) ℝ (localSigma V) _ (fun a => ∫ x, g x * F a x) := by
  let _ : MeasurableSpace (CoefficientField d Λ) := localSigma V
  have he : (fun a => ∫ x, g x * F a x) = fun a => ∫ x,
      (fun w : CoefficientField d Λ × Vec d => g w.2 * U.indicator (F w.1) w.2) (a, x) := by
    funext a
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · simp [Set.indicator_of_mem hx]
    · simp [hgU x hx]
  rw [he]
  exact ((hg.comp measurable_snd).mul hF).stronglyMeasurable.integral_prod_right'.measurable

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: almost surely, `Ξ_e = Σ_j e_j Ξ_{e_j}` almost
everywhere for the correctors of `S.doubleHalf` (linearity of the corrected fields in the slope,
`ae_corrector_ae_eq_correctedField_l417`); so `Φ(T) ∗ Ξ_e(x) = 𝕏(x) e` with the columns of
`p427XiAvg`. -/
theorem p427_ae_xi_doubleHalf_eq_sum {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) :
    ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      p427Xi S.doubleHalf a e y = ∑ j, e j • p427Xi S.doubleHalf a (unitVector j) y := by
  filter_upwards [ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S ((1 / 2 : ℝ) • e),
    ae_all_iff.2 fun j : Fin d => ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S
      ((1 / 2 : ℝ) • unitVector j)] with a h0 hj
  filter_upwards [h0, ae_all_iff.2 hj] with y hy0 hyj
  have hXi : ∀ v, p427Xi S a v y =
      (a.field y - S.homogenized) *ᵥ (v + (S.corrector v).grad a y) := fun v => by
    simp only [p427Xi, Matrix.sub_mulVec]
  have hcf : correctedField S a ((1 / 2 : ℝ) • e) y =
      ∑ j, e j • correctedField S a ((1 / 2 : ℝ) • unitVector j) y := by
    simp only [correctedField, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [unitVector, Pi.single_apply, smul_ite, smul_smul, mul_comm]
  simp only [p427Xi_doubleHalf, hXi, hy0, hyj, hcf, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end QSH
