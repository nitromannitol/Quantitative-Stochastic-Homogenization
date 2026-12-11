import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Blocks
import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Corner2
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch05.Sec04.BlockEstimates

/-!
# Proposition 4.27, Step 6 of the gap erratum: the localized commutator average

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (AKM 11642-12095), `d = 2`, Step 6 (AKM 11950-12030), replaced by the
gap erratum E-4.27-S6 (drafts qa-244, §3 item 8; conditions N1, N2, N4).

ROUTE DEVIATION (erratum E-4.27-S6): the printed Step 6 localizes `Φ(T) ∗ ∇φ_e` through (4.164)-
(4.165), and (4.165) is (4.140), which fails. The replacement localizes the commutator average
`𝕏 = Φ(T) ∗ Ξ_e` through the fixed combination `𝕏̂ = (Bᵀ − āP_qq)ā` of values of `J₁` of item 6
(`Proposition427Blocks.lean`), each value replaced by the localized `J₁^{(δ)}` of Theorem 4.6 (iv)
as printed (AKM 8669-8674), at the scale `ρ = √T` with range `ρ^{1+δ} = T^{(1+δ)/2}`.

Defined and proved here:
* `p427HatPqq`, `p427HatB`, `p427HatX`: the matrices `P_qq`, `B` and `𝕏̂` read off a function `J`
  of the loads `(p, q)`, at the loads `e_i/2`, `e_j/2` and `(e_i + e_j)/4`, all in the open unit
  ball (`J₁` is used on `B₁ × B₁` only); for `J = blockJ1 𝔾 𝔽 N` they are `𝔾N𝔾ᵀ`, `𝔾N𝔽ᵀ` and
  `𝕏̂` of item 6 (`p427HatPqq_blockJ1`, `p427HatB_blockJ1`, `p427HatX_blockJ1`);
* `p427HatX` is Lipschitz in the values of `J` on these loads (`p427_abs_hatX_sub_le`);
* `p427LocalS` (the `S(T, x)` of item 8) and **item 8**: `S(T, x)` is
  `F(B_{T^{(1+δ)/2}}(x))`-measurable, and the hat combination of `J₁(Φ_{x,√T}, ·, ·)` differs from
  `S(T, x)` by `O_s(C T^{-(1 + 3δ/2)/2})` for `1 + 2δ ≤ 2/s`, `ε = δ/2` (the book's exponent of
  (4.166)) (`p427_step6_localization`).

Open (item 9 and the rest of item 8): the quadratic error `|𝕏 − 𝕏̂(J₁)| = O_{s'}(C T^{-(1+δ₃)/2})`
(item 7 with the J₁ formula `ae_J1Heat_eq_half_dot_inv` and Theorem 4.6 (ii)-(iii)), the
measurability of `S_k = −∫ ∇Ψ_k · S(T_k, ·)e` in `F(Ã_k)` (joint measurability in the centre), and
(4.163^ā).
-/

open MeasureTheory Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The block matrices read off the values of `J` -/

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: `P_qq` read off the values of `J` at the loads
`(0, e_i/2)`, `(0, e_j/2)` and `(0, (e_i + e_j)/4)` (polarization, `blockJ1_polar_qq_half_l263`
at `e_j/2`, `e_i/2`). -/
def p427HatPqq (J : Vec d → Vec d → ℝ) : Mat d := fun i j =>
  16 * J 0 ((1 / 4 : ℝ) • (unitVector i + unitVector j)) - 4 * J 0 ((1 / 2 : ℝ) • unitVector j) -
    4 * J 0 ((1 / 2 : ℝ) • unitVector i)

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: `B` read off the values of `J` at the loads
`(e_j/2, 0)`, `(0, e_i/2)` and `(e_j/2, e_i/2)` (polarization, `blockJ1_polar_pq_l263`). -/
def p427HatB (J : Vec d → Vec d → ℝ) : Mat d := fun i j =>
  4 * (J ((1 / 2 : ℝ) • unitVector j) 0 + J 0 ((1 / 2 : ℝ) • unitVector i) -
    J ((1 / 2 : ℝ) • unitVector j) ((1 / 2 : ℝ) • unitVector i))

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: `𝕏̂ = (Bᵀ − āP_qq)ā` of the values of `J`. -/
def p427HatX (J : Vec d → Vec d → ℝ) (abar : Mat d) : Mat d :=
  ((p427HatB J)ᵀ - abar * p427HatPqq J) * abar

private theorem half_smul_dotProduct_l369 (A : Mat d) (i j : Fin d) :
    ((1 / 2 : ℝ) • unitVector i) ⬝ᵥ (A *ᵥ ((1 / 2 : ℝ) • unitVector j)) = A i j / 4 := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, ← entry_eq_dotProduct_l263, smul_eq_mul,
    smul_eq_mul]
  ring

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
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

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
`p427HatB J = 𝔾N𝔽ᵀ`. -/
theorem p427HatB_blockJ1 {G F N : Mat d} (hN : Nᵀ = N) :
    p427HatB (blockJ1 G F N) = G * N * Fᵀ := by
  ext i j
  have h := blockJ1_polar_pq_l263 (G := G) (F := F) hN ((1 / 2 : ℝ) • unitVector j)
    ((1 / 2 : ℝ) • unitVector i)
  rw [half_smul_dotProduct_l369] at h
  simp only [p427HatB]
  linarith

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 6: for `J = blockJ1 𝔾 𝔽 N`, `N` symmetric,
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

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 8: `𝕏̂` is linear in the values of `J`. -/
theorem p427HatX_sub (J J' : Vec d → Vec d → ℝ) (abar : Mat d) :
    p427HatX J abar - p427HatX J' abar = p427HatX (J - J') abar := by
  have hP : p427HatPqq J - p427HatPqq J' = p427HatPqq (J - J') := by
    ext i j; simp only [p427HatPqq, Matrix.sub_apply, Pi.sub_apply]; ring
  have hB : p427HatB J - p427HatB J' = p427HatB (J - J') := by
    ext i j; simp only [p427HatB, Matrix.sub_apply, Pi.sub_apply]; ring
  unfold p427HatX
  rw [← hP, ← hB, transpose_sub, mul_sub, ← sub_mul]
  congr 1
  abel

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 8: **`𝕏̂` is Lipschitz in the values of `J`** on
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

private theorem euclideanNorm_smul_l369' (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  unfold euclideanNorm
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem euclideanNorm_unitVector_l369 (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
  have h : euclideanSq (unitVector i : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- The loads of `p427HatX` lie in the open unit ball. -/
private theorem loads_lt_one_l369 (i j : Fin d) :
    euclideanNorm (0 : Vec d) < 1 ∧ euclideanNorm ((1 / 2 : ℝ) • unitVector i) < 1 ∧
      euclideanNorm ((1 / 4 : ℝ) • (unitVector i + unitVector j)) < 1 := by
  refine ⟨by simp [euclideanNorm, euclideanSq, dot], ?_, ?_⟩
  · rw [euclideanNorm_smul_l369', euclideanNorm_unitVector_l369]; norm_num
  · rw [euclideanNorm_smul_l369']
    have h := euclideanNorm_add_le_add (unitVector i : Vec d) (unitVector j)
    rw [euclideanNorm_unitVector_l369, euclideanNorm_unitVector_l369] at h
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

private theorem aeOsBound_finset_sum_l369 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) {X : ι → Ω → ℝ} {s : ℝ} {θ : ι → ℝ}
    (hs : 1 ≤ s) (h : ∀ i ∈ I, AEOsBound P (X i) s (θ i)) :
    AEOsBound P (fun ω => ∑ i ∈ I, X i ω) s (∑ i ∈ I, θ i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a t)).add
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)) hs

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 8: **`S(T, x)`**, the matrix `𝕏̂` of item 6 with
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

/-- ROUTE DEVIATION (erratum E-4.27-S6), **item 8** (Theorem 4.6 (iv) as printed, AKM 8669-8674,
at the scale `ρ = √T` with range `ρ^{1+δ} = T^{(1+δ)/2}`, `ε = δ/2`): for `1 ≤ s < 2`, `δ > 0`
with `1 + 2δ ≤ 2/s` (so that the exponent of (iv) is `γ = 1 + 3δ/2`, the book's exponent of
(4.166)), there are `C` and the localized energies `J₁^{(δ)}` such that for every law, every
`ā` with entries bounded by `A`, every `x` and `T ≥ 1`, `S(T, x)` (`p427LocalS`) is
`F(B_{T^{(1+δ)/2}}(x))`-measurable and differs from `𝕏̂` of `J₁(Φ_{x,√T}, ·, ·)` by
`O_s(C T^{-(1 + 3δ/2)/2})`. The proof sums the errors of (iv) over the `16` loads of
`p427HatX` (`p427_abs_hatX_sub_le` and the triangle inequality of `O_s` for `s ≥ 1`). -/
theorem p427_step6_localization {Λ : ℝ} (hΛ : 1 < Λ) {s δ : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    (hδ : 0 < δ) (hδs : 1 + 2 * δ ≤ 2 / s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ abar : Mat 2,
        (∀ i j, |abar i j| ≤ A) → ∀ (x : Vec 2) (T : ℝ), 1 ≤ T → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ) ℝ (localSigma (ball x (T ^ ((1 + δ) / 2))))
          inferInstance (fun a => p427LocalS Jδ abar a x T i j) ∧
        AEOsBound P (fun a => |p427HatX (J1Heat a x (Real.sqrt T)) abar i j -
          p427LocalS Jδ abar a x T i j|) s (C * T ^ (-(1 + 3 * δ / 2) / 2)) := by
  obtain ⟨C₀, hC₀, Jδ, hJ⟩ := uniformLocalizationJ1Full_holds 2 le_rfl Λ s δ (δ / 2) hΛ
    (by linarith) hs2 hδ (by linarith)
  have hγ : min (((2 : ℕ) : ℝ) / s) (((2 : ℕ) : ℝ) / 2 * (1 + δ) + δ) - δ / 2 =
      1 + 3 * δ / 2 := by
    push_cast
    rw [min_eq_right (by linarith)]
    ring
  set K : ℝ := (2 : ℕ) * ((12 + (2 : ℕ) * (|A| * 24)) * |A|) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (16 * C₀), by positivity, Jδ, ?_⟩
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
  have hsum : AEOsBound P (fun a => p427LoadSum (D a)) s (16 * θ) := by
    have h4 : ∀ i' j' : Fin 2, AEOsBound P (fun a =>
        |D a 0 ((1 / 4 : ℝ) • (unitVector i' + unitVector j'))| +
        |D a 0 ((1 / 2 : ℝ) • unitVector i')| + |D a ((1 / 2 : ℝ) • unitVector j') 0| +
        |D a ((1 / 2 : ℝ) • unitVector j') ((1 / 2 : ℝ) • unitVector i')|) s
        (θ + θ + θ + θ) := fun i' j' => by
      obtain ⟨l0, li, lij⟩ := loads_lt_one_l369 i' j'
      obtain ⟨-, lj, -⟩ := loads_lt_one_l369 j' i'
      exact (((hDl _ _ l0 lij).add (hDl _ _ l0 li) hs1).add (hDl _ _ lj l0) hs1).add
        (hDl _ _ lj li) hs1
    have h := aeOsBound_finset_sum_l369 Finset.univ Finset.univ_nonempty hs1 fun i' _ =>
      aeOsBound_finset_sum_l369 Finset.univ Finset.univ_nonempty hs1 fun j' _ => h4 i' j'
    refine h.mono_scale (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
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

end QSH
