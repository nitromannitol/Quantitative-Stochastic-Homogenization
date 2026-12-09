import QuantitativeStochasticHomogenization.Ch02.Sec02.CubeCaccioppoli

/-!
# Lemma 2.16: the rate of `E[J(□_n, p, ā_n p)]` in terms of the additivity defects

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, Lemma 2.16, (2.54): there are `κ(d) > 0` and `C(d, Λ) < ∞` such that for every law
satisfying (0.10)–(0.11), `n ∈ ℕ` and `p ∈ B₁`,
`E[J(□_n, p, ā_n p)] ≤ C (3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m)` (`lemma_2_16`).

The proof is the book's: Lemma 2.15 with `q = ā_n p` (for which `ā_n⁻¹ q - p = 0`), the Caccioppoli
inequality on `□_n ⊆ □_{n+1}` (`caccioppoli_triadicCube`), and (2.55),
`E[J(□_n, p, q)] ≤ C E ⨍_{□_n} |∇v(·, □_{n+1}, p, q)|² + C τ_n`, from
`J(□_n) = ⨍_{□_n} ½ ∇w·a∇w + ⨍_{□_n} ½ (∇v - ∇w)·a(∇v + ∇w)`, `v = v(·, □_n)`, `w = v(·, □_{n+1})`,
as printed: Hölder's inequality in `L̲²(□_n)` for the second term
(`dualityDefect_triadicCube_le_holder`), the bounds `‖∇v - ∇w‖² ≤ C D` (Lemma 2.12 on the centre
subcube, `E[D] ≤ Λ²τ_n`), `‖∇v‖² ≤ 2J(□_n)`, `‖∇w‖²_{□_n} ≤ 2·3^d J(□_{n+1})`, the Cauchy–Schwarz
inequality in expectation (`integral_sqrt_mul_sqrt_le`), `E J(□_{n+1}) ≤ E J(□_n)` (since
`E[D] = E J(□_n) - E J(□_{n+1}) ≥ 0`), and Young's inequality, then rearranging. The three bounds
on the norms are applied for each coefficient field before the expectation, since the maximizers
are chosen field by field (difference of form (ruling coord-check-qa-0r19-form): the
per-field bounds by `J` and the defect are applied before the Cauchy–Schwarz inequality in `P`,
since the norms of the field-wise maximizers carry no measurability in `a`). Since `|ā_n p| ≤ Λ`,
Lemma 2.15 and the definition of `τ_n` (over `B₁ × B₁`) are used at `(p/Λ, q/Λ)` and scaled:
`J` and `v` are homogeneous of degrees two and one in `(p, q)`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Homogeneity -/

theorem dualityDefect_smul_smul [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (t : ℝ)
    (p q : Vec d) :
    dualityDefect a U (t • p) (t • q) = t ^ 2 * dualityDefect a U p q := by
  rw [dualityDefect_eq_coarseMatrix a hUo hUb hUc hne,
    dualityDefect_eq_coarseMatrix a hUo hUb hUc hne]
  simp only [dot_eq_dotProduct, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem IsDefectMaximizer.const_mul [NeZero d] {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    {p q : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d} (h : IsDefectMaximizer a U p q v g) (t : ℝ) :
    IsDefectMaximizer a U (t • p) (t • q) (fun x => t * v x) (fun x => t • g x) := by
  have h2 := h.linearCombination hUo hUb hUc hne h t 0
  simp only [zero_smul, add_zero, zero_mul] at h2
  exact h2

theorem centeredMeanSq_const_mul (U : Set (Vec d)) (f : Vec d → ℝ) (t : ℝ) :
    centeredMeanSq U (fun x => t * f x) = t ^ 2 * centeredMeanSq U f := by
  unfold centeredMeanSq
  have e : ∀ x, (t * f x - ⨍ y in U, t * f y) ^ 2 = t ^ 2 * (f x - ⨍ y in U, f y) ^ 2 := fun x => by
    rw [show (⨍ y in U, t * f y) = t * ⨍ y in U, f y by
      rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring]
    ring
  simp only [e]
  rw [setAverage_eq (f := fun x => t ^ 2 * (f x - ⨍ y in U, f y) ^ 2),
    setAverage_eq (f := fun x => (f x - ⨍ y in U, f y) ^ 2), integral_const_mul, smul_eq_mul,
    smul_eq_mul]
  ring

theorem euclideanSq_lt_one_of_mem_originBall {p : Vec d} (hp : p ∈ originBall d 1) :
    euclideanSq p < 1 := by
  have h : euclideanNorm p < 1 := hp
  have h0 : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  rw [← euclideanNorm_sq]
  nlinarith

theorem mem_originBall_of_euclideanSq_lt_one {p : Vec d} (hp : euclideanSq p < 1) :
    p ∈ originBall d 1 := by
  show Real.sqrt (euclideanSq p) < 1
  rw [Real.sqrt_lt' one_pos]
  linarith

/-! ## The centre subcube -/

theorem triadicSubcube_one (n : ℕ) : triadicSubcube (d := d) n (fun _ => 1) = triadicCube d n := by
  ext x
  show x - latticeShift (subcubeOffset (d := d) n (fun _ => 1)) ∈ triadicCube d n ↔
    x ∈ triadicCube d n
  have e : latticeShift (subcubeOffset (d := d) n (fun _ => 1)) = 0 := by
    funext i
    simp [latticeShift, subcubeOffset]
  rw [e, sub_zero]

/-! ## Hölder's and the Cauchy–Schwarz inequality -/

/-- The scalar step of the Cauchy–Schwarz inequality: `x ≤ (t a + b / t) / 2` for every `t > 0`
gives `x ≤ √a √b`. -/
private theorem le_sqrt_mul_sqrt_of_forall {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → x ≤ (t * a + b / t) / 2) : x ≤ √a * √b := by
  have hs0 : 0 ≤ √a := Real.sqrt_nonneg a
  have hr0 : 0 ≤ √b := Real.sqrt_nonneg b
  have hs2 : √a ^ 2 = a := Real.sq_sqrt ha
  have hr2 : √b ^ 2 = b := Real.sq_sqrt hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set s := √a
  set r := √b
  set η := 2 * ε / (r + s + 1) with hη
  have hη0 : 0 < η := by positivity
  have hsη : 0 < s + η := by positivity
  have hrη : 0 < r + η := by positivity
  have h1 := h ((r + η) / (s + η)) (by positivity)
  have h2 : (r + η) / (s + η) * a ≤ (r + η) * s := by
    rw [← hs2, div_mul_eq_mul_div, div_le_iff₀ hsη]
    nlinarith [mul_nonneg (mul_nonneg hrη.le hs0) hη0.le]
  have h3 : b / ((r + η) / (s + η)) ≤ r * (s + η) := by
    rw [← hr2, div_div_eq_mul_div, div_le_iff₀ hrη]
    nlinarith [mul_nonneg (mul_nonneg hr0 hsη.le) hη0.le]
  have h4 : η * (r + s) ≤ 2 * ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **The Cauchy–Schwarz inequality** for an integral, in the form `∫ √A √B ≤ √(∫A) √(∫B)` for
nonnegative integrable `A` and `B` (used in `L²(□_n)` and in expectation). -/
theorem integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x) (hA : Integrable A μ)
    (hB : Integrable B μ) :
    Integrable (fun x => √(A x) * √(B x)) μ ∧
      ∫ x, √(A x) * √(B x) ∂μ ≤ √(∫ x, A x ∂μ) * √(∫ x, B x ∂μ) := by
  have key : ∀ t : ℝ, 0 < t → ∀ u v : ℝ, u * v ≤ (t * u ^ 2 + v ^ 2 / t) / 2 := by
    intro t ht u v
    have hv : v = t * (v / t) := by field_simp
    have hv2 : v ^ 2 / t = t * (v / t) ^ 2 := by field_simp
    rw [hv2]
    conv_lhs => rw [hv]
    nlinarith [mul_nonneg ht.le (sq_nonneg (u - v / t))]
  have hamgm : ∀ t : ℝ, 0 < t → ∀ x, √(A x) * √(B x) ≤ (t * A x + B x / t) / 2 := by
    intro t ht x
    have := key t ht (√(A x)) (√(B x))
    rwa [Real.sq_sqrt (hA0 x), Real.sq_sqrt (hB0 x)] at this
  have hmeas : AEStronglyMeasurable (fun x => √(A x) * √(B x)) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hA.1).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hB.1)
  have hint : Integrable (fun x => √(A x) * √(B x)) μ := by
    refine ((hA.add hB).div_const 2).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa using hamgm 1 one_pos x
  refine ⟨hint, le_sqrt_mul_sqrt_of_forall (integral_nonneg hA0) (integral_nonneg hB0)
    fun t ht => ?_⟩
  have hR : Integrable (fun x => (t * A x + B x / t) / 2) μ :=
    ((hA.const_mul t).add (hB.div_const t)).div_const 2
  refine (integral_mono hint hR (hamgm t ht)).trans_eq ?_
  rw [integral_div, integral_add (hA.const_mul t) (hB.div_const t), integral_const_mul,
    integral_div]

/-- The Cauchy–Schwarz inequality in `ℝ^d`: `u·w ≤ |u| |w|`. -/
private theorem dot_le_sqrt_mul_sqrt (u w : Vec d) :
    dot u w ≤ √(euclideanSq u) * √(euclideanSq w) := by
  simp only [euclideanSq, dot, ← sq]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u w

/-- The mean is monotone on integrable functions. -/
private theorem setAverage_mono_of_integrable {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hg : Integrable g (volume.restrict U))
    (h : ∀ x, f x ≤ g x) : ⨍ x in U, f x ≤ ⨍ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg h) (inv_nonneg.mpr measureReal_nonneg)

/-- The mean of `c₁ f + c₂ g`. -/
private theorem setAverage_const_mul_add {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hg : Integrable g (volume.restrict U)) (c₁ c₂ : ℝ) :
    ⨍ x in U, (c₁ * f x + c₂ * g x) = c₁ * (⨍ x in U, f x) + c₂ * ⨍ x in U, g x := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul, integral_const_mul]
  ring

/-- **Hölder's inequality** in `L̲²(U)` for means: `⨍ √A √B ≤ √(⨍ A) √(⨍ B)`. -/
private theorem setAverage_sqrt_mul_sqrt_le {U : Set (Vec d)} {A B : Vec d → ℝ} (hA0 : ∀ x, 0 ≤ A x)
    (hB0 : ∀ x, 0 ≤ B x) (hA : Integrable A (volume.restrict U))
    (hB : Integrable B (volume.restrict U)) :
    Integrable (fun x => √(A x) * √(B x)) (volume.restrict U) ∧
      ⨍ x in U, √(A x) * √(B x) ≤ √(⨍ x in U, A x) * √(⨍ x in U, B x) := by
  obtain ⟨hint, hcs⟩ := integral_sqrt_mul_sqrt_le hA0 hB0 hA hB
  refine ⟨hint, ?_⟩
  simp only [setAverage_eq, smul_eq_mul]
  set c := (volume.real U)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr measureReal_nonneg
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
  have e : √c * √(∫ x in U, A x) * (√c * √(∫ x in U, B x)) =
      (√c * √c) * (√(∫ x in U, A x) * √(∫ x in U, B x)) := by ring
  rw [e, Real.mul_self_sqrt hc]
  exact mul_le_mul_of_nonneg_left hcs hc

/-! ## (2.55): the splitting (2.19) and Hölder's inequality, for one coefficient field -/

/-- **(2.19) and Hölder's inequality** in `L̲²(□_n)`, for one coefficient
field. With `g` the gradient of the maximizer `v` of `J(□_n, p, q)` and `h` that of the maximizer
`w` of `J(□_{n+1}, p, q)`, `J(□_n) = ⨍ ½ h·ah + ⨍ ½ (g - h)·a(g + h)` and
`⨍ ½ (g - h)·a(g + h) ≤ ½Λ ‖g - h‖_{L̲²(□_n)} ‖g + h‖_{L̲²(□_n)}`. The three norms are then bounded
as in the book: `‖g - h‖² ≤ 2·3^d D` by Lemma 2.12 on the centre subcube, where
`D = 3^{-d} Σ_z J(z + □_n) - J(□_{n+1})` is the defect whose expectation is at most `Λ²τ_n`;
`‖g‖² ≤ 2J(□_n)`; and `‖h‖²_{L̲²(□_n)} ≤ 3^d ‖h‖²_{L̲²(□_{n+1})} ≤ 2·3^d J(□_{n+1})`. These
bounds are taken for each coefficient field before the expectation, because the maximizers are
chosen field by field (difference of form (ruling coord-check-qa-0r19-form): the per-field bounds
by `J` and the defect are applied before the Cauchy–Schwarz inequality in `P`, since the norms of
the field-wise maximizers carry no measurability in `a`).
The conclusion also records `J(□_n), J(□_{n+1}), D ≥ 0`. -/
theorem dualityDefect_triadicCube_le_holder [NeZero d] (a : CoefficientField d Λ) (hΛ : 1 ≤ Λ)
    (n : ℕ) (p q : Vec d) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : IsDefectMaximizer a (triadicCube d (n + 1)) p q w h) :
    0 ≤ dualityDefect a (triadicCube d n) p q ∧
      0 ≤ dualityDefect a (triadicCube d (n + 1)) p q ∧
      0 ≤ ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * dualityDefect a (triadicSubcube n z) p q -
        dualityDefect a (triadicCube d (n + 1)) p q ∧
      dualityDefect a (triadicCube d n) p q ≤
        Λ / 2 * (⨍ x in triadicCube d n, euclideanSq (h x)) +
          Λ / 2 * (√(2 * 3 ^ d * (∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
            dualityDefect a (triadicSubcube n z) p q -
              dualityDefect a (triadicCube d (n + 1)) p q)) *
          √(4 * dualityDefect a (triadicCube d n) p q +
            4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q)) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  have hU : volume (triadicCube d n) ≠ ⊤ := volume_triadicCube_ne_top d n
  have hU0 : volume (triadicCube d n) ≠ 0 := volume_triadicCube_ne_zero d n
  have hU' : volume (triadicCube d (n + 1)) ≠ ⊤ := volume_triadicCube_ne_top d (n + 1)
  have hU0' : volume (triadicCube d (n + 1)) ≠ 0 := volume_triadicCube_ne_zero d (n + 1)
  have := isFiniteMeasure_restrict.mpr hU
  obtain ⟨v, g, hv⟩ := exists_isDefectMaximizer a hUo hUb hUc hne p q
  have hJ := hv.dualityDefect_eq hUb hU0
  have hJ1 := hw.dualityDefect_eq (isBounded_triadicCube (n + 1)) hU0'
  have hgL : MemLp g 2 (volume.restrict (triadicCube d n)) := hv.1.1.2.1
  have hsub : triadicCube d n ⊆ triadicCube d (n + 1) := by
    rw [← triadicSubcube_one]
    exact triadicSubcube_subset n _
  have hhL' : MemLp h 2 (volume.restrict (triadicCube d (n + 1))) := hw.1.1.2.1
  have hhL : MemLp h 2 (volume.restrict (triadicCube d n)) :=
    hhL'.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- Lemma 2.12 and the centre subcube
  choose wk hk hwk using fun z => exists_isDefectMaximizer a (isOpen_triadicSubcube n z)
    (isBounded_triadicSubcube n z) (convex_triadicSubcube n z) (triadicSubcube_nonempty n z) p q
  have hS := sum_setAverage_euclideanSq_sub_le a (isBounded_triadicCube (n + 1))
    (isOpen_triadicSubcube n) (pairwise_disjoint_triadicSubcube n) (triadicSubcube_subset n)
    (volume_triadicCube_diff n) (by positivity : (0 : ℝ) ≤ 1 / 3 ^ d)
    (fun z => volumeReal_triadicSubcube_div n z) p q hw hwk
  have hcentre := Finset.single_le_sum (f := fun z : Fin d → Fin 3 => (1 / 3 ^ d : ℝ) *
    ⨍ x in triadicSubcube n z, euclideanSq (h x - hk z x))
    (fun z _ => mul_nonneg (by positivity)
      (setAverage_nonneg_of_nonneg fun _ => euclideanSq_nonneg _))
    (Finset.mem_univ (fun _ => (1 : Fin 3)))
  have hk1 := hwk (fun _ => 1)
  rw [triadicSubcube_one] at hk1 hcentre
  have hae := hk1.ae_eq hUb hU0 hv
  have hcongr : ⨍ x in triadicCube d n, euclideanSq (h x - hk (fun _ => 1) x) =
      ⨍ x in triadicCube d n, euclideanSq (g x - h x) := by
    refine average_congr ?_
    filter_upwards [hae] with x hx
    rw [hx]
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcongr] at hcentre
  set D := ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * dualityDefect a (triadicSubcube n z) p q -
    dualityDefect a (triadicCube d (n + 1)) p q with hDdef
  have hgh : ⨍ x in triadicCube d n, euclideanSq (g x - h x) ≤ 2 * 3 ^ d * D := by
    have h3 : (0 : ℝ) < 3 ^ d := by positivity
    have := hcentre.trans hS
    have e : (3 : ℝ) ^ d * ((1 / 3 ^ d : ℝ) * ⨍ x in triadicCube d n, euclideanSq (g x - h x)) =
        ⨍ x in triadicCube d n, euclideanSq (g x - h x) := by field_simp
    rw [← e]
    have h4 := mul_le_mul_of_nonneg_left this h3.le
    linarith
  have hA0 : 0 ≤ ⨍ x in triadicCube d n, euclideanSq (g x - h x) :=
    setAverage_nonneg_of_nonneg fun _ => euclideanSq_nonneg _
  have hD0 : 0 ≤ D := by
    have : (0 : ℝ) < 2 * 3 ^ d := by positivity
    nlinarith
  -- `‖g‖² ≤ 2J(□_n)` and `‖h‖²_{□_n} ≤ 3^d ‖h‖²_{□_{n+1}} ≤ 2·3^d J(□_{n+1})`
  have hg2 := setAverage_euclideanSq_le_two_mul a hU hgL
  have hh2 := setAverage_euclideanSq_le_two_mul a hU' hhL'
  rw [← hJ] at hg2
  rw [← hJ1] at hh2
  have hG0 : 0 ≤ ⨍ x in triadicCube d n, euclideanSq (g x) :=
    setAverage_nonneg_of_nonneg fun _ => euclideanSq_nonneg _
  have hH0' : 0 ≤ ⨍ x in triadicCube d (n + 1), euclideanSq (h x) :=
    setAverage_nonneg_of_nonneg fun _ => euclideanSq_nonneg _
  have hJ0 : 0 ≤ dualityDefect a (triadicCube d n) p q := by linarith
  have hJ10 : 0 ≤ dualityDefect a (triadicCube d (n + 1)) p q := by linarith
  have hiH' : Integrable (fun x => euclideanSq (h x)) (volume.restrict (triadicCube d (n + 1))) :=
    integrable_euclideanSq_of_memLp hhL'
  have hHn : ⨍ x in triadicCube d n, euclideanSq (h x) ≤
      3 ^ d * ⨍ x in triadicCube d (n + 1), euclideanSq (h x) := by
    have hV : volume.real (triadicCube d (n + 1)) = 3 ^ d * volume.real (triadicCube d n) := by
      rw [volumeReal_triadicCube, volumeReal_triadicCube, pow_succ, mul_pow]
      ring
    have hVn : 0 < volume.real (triadicCube d n) := by rw [volumeReal_triadicCube]; positivity
    have hint : ∫ x in triadicCube d n, euclideanSq (h x) ≤
        ∫ x in triadicCube d (n + 1), euclideanSq (h x) :=
      setIntegral_mono_set hiH' (ae_of_all _ fun _ => euclideanSq_nonneg _)
        (Eventually.of_forall hsub)
    simp only [setAverage_eq, smul_eq_mul]
    have e : (3 : ℝ) ^ d * ((3 ^ d * volume.real (triadicCube d n))⁻¹ *
        ∫ x in triadicCube d (n + 1), euclideanSq (h x)) =
        (volume.real (triadicCube d n))⁻¹ * ∫ x in triadicCube d (n + 1), euclideanSq (h x) := by
      field_simp
    rw [hV, e]
    exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hVn.le)
  -- the splitting (2.19) and Hölder's inequality, pointwise
  have hpt : ∀ x, (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) ≤
      Λ / 2 * euclideanSq (h x) +
        Λ / 2 * (√(euclideanSq (g x - h x)) * √(euclideanSq (g x + h x))) := by
    intro x
    have hs := dot_mulVec_comm_of_symm (a.symmetric x) (g x) (h x)
    have hsplit : (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) =
        (1 / 2 : ℝ) * dot (h x) ((a x).mulVec (h x)) +
          (1 / 2 : ℝ) * dot (g x - h x) ((a x).mulVec (g x + h x)) := by
      simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, sub_dotProduct] at hs ⊢
      change g x ⬝ᵥ (a x).mulVec (h x) = h x ⬝ᵥ (a x).mulVec (g x) at hs
      linarith
    have hh : dot (h x) ((a x).mulVec (h x)) ≤ Λ * euclideanSq (h x) := (a.elliptic x (h x)).2
    have hcs := dot_le_sqrt_mul_sqrt (g x - h x) ((a x).mulVec (g x + h x))
    have ha : √(euclideanSq ((a x).mulVec (g x + h x))) ≤ Λ * √(euclideanSq (g x + h x)) := by
      have := Real.sqrt_le_sqrt (euclideanSq_coefficient_mulVec_le_sq a x (g x + h x))
      rwa [Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ0.le] at this
    have hc := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg (euclideanSq (g x - h x)))
    rw [hsplit]
    nlinarith
  -- averaged
  have hiG : Integrable (fun x => euclideanSq (g x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp hgL
  have hiH : Integrable (fun x => euclideanSq (h x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp hhL
  have hiD : Integrable (fun x => euclideanSq (g x - h x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp (hgL.sub hhL)
  have hiS : Integrable (fun x => euclideanSq (g x + h x)) (volume.restrict (triadicCube d n)) :=
    integrable_euclideanSq_of_memLp (hgL.add hhL)
  have hiJ : Integrable (fun x => (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)))
      (volume.restrict (triadicCube d n)) := (integrable_dot_mulVec a _ hgL).const_mul _
  obtain ⟨hiC, hhol⟩ := setAverage_sqrt_mul_sqrt_le (U := triadicCube d n)
    (fun x => euclideanSq_nonneg (g x - h x)) (fun x => euclideanSq_nonneg (g x + h x)) hiD hiS
  have hmono : ⨍ x in triadicCube d n, (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) ≤
      ⨍ x in triadicCube d n, (Λ / 2 * euclideanSq (h x) +
        Λ / 2 * (√(euclideanSq (g x - h x)) * √(euclideanSq (g x + h x)))) :=
    setAverage_mono_of_integrable hiJ ((hiH.const_mul (Λ / 2)).add (hiC.const_mul (Λ / 2))) hpt
  rw [setAverage_const_mul_add hiH hiC, ← hJ] at hmono
  -- `‖g + h‖² ≤ 2‖g‖² + 2‖h‖²`
  have hsum : ⨍ x in triadicCube d n, euclideanSq (g x + h x) ≤
      2 * (⨍ x in triadicCube d n, euclideanSq (g x)) +
        2 * ⨍ x in triadicCube d n, euclideanSq (h x) := by
    rw [← setAverage_const_mul_add hiG hiH]
    refine setAverage_mono_of_integrable hiS ((hiG.const_mul 2).add (hiH.const_mul 2))
      fun x => ?_
    simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (g x i - h x i)]
  have hB : ⨍ x in triadicCube d n, euclideanSq (g x + h x) ≤
      4 * dualityDefect a (triadicCube d n) p q +
        4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q := by
    have : (0 : ℝ) ≤ 3 ^ d := by positivity
    nlinarith
  have hsA := Real.sqrt_le_sqrt hgh
  have hsB := Real.sqrt_le_sqrt hB
  have hprod := mul_le_mul hsA hsB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hJ0, hJ10, hD0, hmono.trans ?_⟩
  have := mul_le_mul_of_nonneg_left (hhol.trans hprod) (by positivity : (0 : ℝ) ≤ Λ / 2)
  linarith

/-! ## Lemma 2.16 -/

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
2.16, the printed route ((2.55): Hölder in L²(□_n), Cauchy–Schwarz in expectation, Lemma 2.12, E
J(□_{n+1}) ≤ E J(□_n), then Young) is replaced by: Young pointwise inside the integral, the
centre subcube term of Lemma 2.12 pathwise and absorption, expectations only at the end; the
printed step is correct.

**Lemma 2.16**, (2.54): there is `κ(d) > 0` such that for every `Λ` there is `C(d, Λ) < ∞` with,
for every law satisfying (0.10)–(0.11), every `n ∈ ℕ` and every `p ∈ B₁`, `J(□_n, p, ā_n p)` is
integrable and `E[J(□_n, p, ā_n p)] ≤ C (3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m)`. -/
theorem lemma_2_16 [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ (n : ℕ), ∀ p ∈ originBall d 1,
        Integrable (fun a => dualityDefect a (triadicCube d n) p
          ((averagedDualMatrix P (triadicCube d n)).mulVec p)) P ∧
        ∫ a, dualityDefect a (triadicCube d n) p ((averagedDualMatrix P (triadicCube d n)).mulVec p) ∂P ≤
          C * ((3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
            (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * additivityDefect P m) := by
  obtain ⟨κ, hκ, h215⟩ := lemma_2_15 (d := d)
  refine ⟨κ, hκ, fun Λ => ?_⟩
  obtain ⟨C₁₅, hC₁₅, h15⟩ := h215 Λ
  set L := |Λ| with hL
  set A₁ := L * (64 * L * cutoffGradConst d * 3 ^ d * L ^ 2 / 9) * C₁₅ with hA₁
  set A₂ := 2 * 3 ^ d * (1 + 3 ^ d) * L ^ 2 * L ^ 2 with hA₂
  have hcG : 0 ≤ cutoffGradConst d := by unfold cutoffGradConst; positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, by positivity, fun P hP n p hp => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ1 : 1 ≤ Λ := by
    rcases isEmpty_or_nonempty (CoefficientField d Λ) with h | h
    · have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
      have h1 := measure_univ (μ := P)
      rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
      exact absurd h1 zero_ne_one
    · obtain ⟨a⟩ := h
      exact one_le_of_coefficientField a
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  have hLΛ : L = Λ := abs_of_pos hΛ0
  rw [hLΛ] at hA₁ hA₂
  set Abar := averagedDualMatrix P (triadicCube d n) with hAbar
  set q := Abar.mulVec p with hq
  -- the rescaled loads
  set p' := Λ⁻¹ • p with hp'
  set q' := Λ⁻¹ • q with hq'
  have hb := averagedDualMatrix_bounds P (isOpen_triadicCube' n) (isBounded_triadicCube n)
    (convex_triadicCube n) (triadicCube_nonempty n) hΛ1
  have hAq : euclideanSq q ≤ Λ ^ 2 * euclideanSq p :=
    euclideanSq_mulVec_le_of_dot_le hb.1 (fun v => (euclideanSq_nonneg v).trans (hb.2 v).1)
      (fun v => (hb.2 v).2) p
  have hp1 := euclideanSq_lt_one_of_mem_originBall hp
  have hp0 := euclideanSq_nonneg p
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hΛ0
  have hΛi1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
  have hpB : p' ∈ originBall d 1 := by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [hp', euclideanSq_smul]
    have : Λ⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hΛi.le hΛi1
    nlinarith
  have hqB : q' ∈ originBall d 1 := by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [hq', euclideanSq_smul]
    have e : Λ⁻¹ ^ 2 * (Λ ^ 2 * euclideanSq p) = euclideanSq p := by field_simp
    have := mul_le_mul_of_nonneg_left hAq (sq_nonneg Λ⁻¹)
    linarith
  have hpp : Λ • p' = p := by rw [hp', smul_smul, mul_inv_cancel₀ hΛ0.ne', one_smul]
  have hqq : Λ • q' = q := by rw [hq', smul_smul, mul_inv_cancel₀ hΛ0.ne', one_smul]
  -- the slope `ā_n⁻¹ q' - p' = 0`
  have hdet := det_expectedDualInvMatrix_ne_zero (P := P) hΛ1 (isOpen_triadicCube' n)
    (isBounded_triadicCube n) (convex_triadicCube n) (triadicCube_nonempty n)
  have hslope : Abar⁻¹.mulVec q' - p' = 0 := by
    have hinv : Abar⁻¹ * Abar = 1 := by
      rw [hAbar, inv_averagedDualMatrix hΛ1 (isOpen_triadicCube' n) (isBounded_triadicCube n)
        (convex_triadicCube n) (triadicCube_nonempty n), averagedDualMatrix]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    rw [hq', hq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, hp', sub_self]
  -- the maximizers on `□_{n+1}`
  choose w' h' hw' using fun a : CoefficientField d Λ => exists_isDefectMaximizer a
    (isOpen_triadicCube' (n + 1)) (isBounded_triadicCube (n + 1)) (convex_triadicCube (n + 1))
    (triadicCube_nonempty (n + 1)) p' q'
  obtain ⟨hFi, hFE⟩ := h15 P hP n p' hpB q' hqB w' h' hw'
  rw [hslope] at hFi hFE
  have hdot0 : ∀ x : Vec d, dot (0 : Vec d) x = 0 := fun x => by simp [dot]
  simp only [hdot0, sub_zero] at hFi hFE
  set F : CoefficientField d Λ → ℝ := fun a => centeredMeanSq (triadicCube d (n + 1)) (w' a) with hF
  -- (2.19) and Hölder's inequality for each field, with the Caccioppoli inequality for `h`
  set Kc := cutoffGradConst d / (1 / 4 : ℝ) ^ 2 / ((3 : ℝ) ^ (n + 1)) ^ 2 with hKcdef
  set K := 4 * Λ * Kc * 3 ^ d * Λ ^ 2 with hK
  set D : CoefficientField d Λ → ℝ := fun a => ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
    dualityDefect a (triadicSubcube n z) p q - dualityDefect a (triadicCube d (n + 1)) p q with hD
  have hpt : ∀ a, 0 ≤ dualityDefect a (triadicCube d n) p q ∧
      0 ≤ dualityDefect a (triadicCube d (n + 1)) p q ∧ 0 ≤ D a ∧
      dualityDefect a (triadicCube d n) p q ≤ Λ / 2 * (K * F a) +
        Λ / 2 * (√(2 * 3 ^ d * D a) * √(4 * dualityDefect a (triadicCube d n) p q +
          4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q)) := by
    intro a
    have hmax := (hw' a).const_mul (isOpen_triadicCube' (n + 1)) (isBounded_triadicCube (n + 1))
      (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)) Λ
    rw [hpp, hqq] at hmax
    obtain ⟨h0, h1, h2, hc⟩ := dualityDefect_triadicCube_le_holder a hΛ1 n p q hmax
    -- the Caccioppoli inequality
    have hcac := caccioppoli_triadicCube hΛ1 a n hmax.1.1.1 (fun i => MemLp.eval hmax.1.1.2.1 i)
      hmax.1.1.2.2 hmax.1.2 (⨍ y in triadicCube d (n + 1), Λ * w' a y)
    have hV : volume.real (triadicCube d (n + 1)) = 3 ^ d * volume.real (triadicCube d n) := by
      rw [volumeReal_triadicCube, volumeReal_triadicCube, pow_succ, mul_pow]
      ring
    have hVn : 0 < volume.real (triadicCube d n) := by rw [volumeReal_triadicCube]; positivity
    have hcm : ∫ x in triadicCube d (n + 1),
        (Λ * w' a x - ⨍ y in triadicCube d (n + 1), Λ * w' a y) ^ 2 =
        volume.real (triadicCube d (n + 1)) * (Λ ^ 2 * F a) := by
      show _ = _ * (Λ ^ 2 * centeredMeanSq (triadicCube d (n + 1)) (w' a))
      rw [← centeredMeanSq_const_mul]
      unfold centeredMeanSq
      rw [setAverage_eq (f := fun x => (Λ * w' a x - ⨍ y in triadicCube d (n + 1), Λ * w' a y) ^ 2),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by rw [hV]; positivity), one_mul]
    rw [hcm, hV] at hcac
    have hAh : ⨍ x in triadicCube d n, euclideanSq ((Λ • h' a) x) ≤ K * F a := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hVn]
      have : 4 * Λ * Kc * (3 ^ d * volume.real (triadicCube d n) * (Λ ^ 2 * F a)) =
          volume.real (triadicCube d n) * (K * F a) := by rw [hK]; ring
      rw [← this]
      exact hcac
    have hAh' : ⨍ x in triadicCube d n, euclideanSq (Λ • h' a x) ≤ K * F a := hAh
    have hc' : dualityDefect a (triadicCube d n) p q ≤
        Λ / 2 * (⨍ x in triadicCube d n, euclideanSq (Λ • h' a x)) +
          Λ / 2 * (√(2 * 3 ^ d * D a) * √(4 * dualityDefect a (triadicCube d n) p q +
            4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q)) := hc
    refine ⟨h0, h1, h2, hc'.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hAh' (by positivity : (0 : ℝ) ≤ Λ / 2)
    linarith
  -- integrability
  have hJn : Integrable (fun a => dualityDefect a (triadicCube d n) p q) P := by
    have e : (fun a : CoefficientField d Λ => dualityDefect a (triadicCube d n) p q) =
        fun a => Λ ^ 2 * dualityDefect a (triadicCube d n) p' q' := by
      funext a
      rw [← hpp, ← hqq, dualityDefect_smul_smul a (isOpen_triadicCube' n) (isBounded_triadicCube n)
        (convex_triadicCube n) (triadicCube_nonempty n)]
    rw [e]
    exact (integrable_dualityDefect hΛ0.le (isOpen_triadicCube' n) (isBounded_triadicCube n)
      (convex_triadicCube n) (triadicCube_nonempty n) hpB hqB).const_mul _
  have hscaleJ : ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → Convex ℝ U → U.Nonempty →
      ∀ a : CoefficientField d Λ, dualityDefect a U p q = Λ ^ 2 * dualityDefect a U p' q' :=
      fun U h1 h2 h3 h4 a => by
    rw [← hpp, ← hqq, dualityDefect_smul_smul a h1 h2 h3 h4]
  have hJsub : ∀ z, Integrable (fun a => dualityDefect a (triadicSubcube n z) p q) P := fun z => by
    have e := funext (hscaleJ _ (isOpen_triadicSubcube n z) (isBounded_triadicSubcube n z)
      (convex_triadicSubcube n z) (triadicSubcube_nonempty n z))
    rw [e]
    exact (integrable_dualityDefect hΛ0.le (isOpen_triadicSubcube n z)
      (isBounded_triadicSubcube n z) (convex_triadicSubcube n z) (triadicSubcube_nonempty n z)
      hpB hqB).const_mul _
  have hJn1 : Integrable (fun a => dualityDefect a (triadicCube d (n + 1)) p q) P := by
    have e := funext (hscaleJ _ (isOpen_triadicCube' (n + 1)) (isBounded_triadicCube (n + 1))
      (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)))
    rw [e]
    exact (integrable_dualityDefect hΛ0.le (isOpen_triadicCube' (n + 1))
      (isBounded_triadicCube (n + 1)) (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1))
      hpB hqB).const_mul _
  have hS : Integrable (fun a => ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
      dualityDefect a (triadicSubcube n z) p q) P :=
    integrable_finsetSum _ fun z _ => (hJsub z).const_mul _
  have hDi : Integrable D P := hS.sub hJn1
  refine ⟨hJn, ?_⟩
  -- `E[D] = E J(□_n) - E J(□_{n+1}) ≤ Λ² τ_n`
  have e1 : ∫ a, D a ∂P = ∫ a, dualityDefect a (triadicCube d n) p q ∂P -
      ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P := by
    rw [hD, integral_sub hS hJn1, integral_finsetSum _ fun z _ => (hJsub z).const_mul _]
    simp only [integral_const_mul, integral_dualityDefect_triadicSubcube hP hΛ0.le n _ p q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hED : ∫ a, D a ∂P ≤ Λ ^ 2 * additivityDefect P n := by
    rw [e1, integral_congr_ae (Eventually.of_forall (hscaleJ _ (isOpen_triadicCube' n)
      (isBounded_triadicCube n) (convex_triadicCube n) (triadicCube_nonempty n))),
      integral_congr_ae (Eventually.of_forall (hscaleJ _ (isOpen_triadicCube' (n + 1))
      (isBounded_triadicCube (n + 1)) (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)))),
      integral_const_mul, integral_const_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_additivityDefect hΛ0.le n hpB hqB) (sq_nonneg Λ)
  -- `E J(□_{n+1}) ≤ E J(□_n)`
  have hED0 : 0 ≤ ∫ a, D a ∂P := integral_nonneg fun a => (hpt a).2.2.1
  have hu0 : 0 ≤ ∫ a, dualityDefect a (triadicCube d n) p q ∂P :=
    integral_nonneg fun a => (hpt a).1
  have hJJ : ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P ≤
      ∫ a, dualityDefect a (triadicCube d n) p q ∂P := by linarith
  -- the Cauchy–Schwarz inequality in expectation
  obtain ⟨hiC, hcsP⟩ := integral_sqrt_mul_sqrt_le (μ := P) (A := fun a => 2 * 3 ^ d * D a)
    (B := fun a => 4 * dualityDefect a (triadicCube d n) p q +
      4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q)
    (fun a => mul_nonneg (by positivity) (hpt a).2.2.1)
    (fun a => add_nonneg (mul_nonneg (by norm_num) (hpt a).1)
      (mul_nonneg (by positivity) (hpt a).2.1))
    (hDi.const_mul _) ((hJn.const_mul 4).add (hJn1.const_mul _))
  have eA : ∫ a, 2 * 3 ^ d * D a ∂P = 2 * 3 ^ d * ∫ a, D a ∂P := integral_const_mul _ _
  have eB : ∫ a, (4 * dualityDefect a (triadicCube d n) p q +
      4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q) ∂P =
      4 * (∫ a, dualityDefect a (triadicCube d n) p q ∂P) +
        4 * 3 ^ d * ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P := by
    rw [integral_add (hJn.const_mul 4) (hJn1.const_mul _), integral_const_mul, integral_const_mul]
  rw [eA, eB] at hcsP
  have hFi' : Integrable F P := hFi
  have hmain : ∫ a, dualityDefect a (triadicCube d n) p q ∂P ≤
      ∫ a, (Λ / 2 * (K * F a) + Λ / 2 * (√(2 * 3 ^ d * D a) *
        √(4 * dualityDefect a (triadicCube d n) p q +
          4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q))) ∂P :=
    integral_mono hJn (((hFi'.const_mul K).const_mul (Λ / 2)).add (hiC.const_mul (Λ / 2)))
      fun a => (hpt a).2.2.2
  rw [integral_add ((hFi'.const_mul K).const_mul _) (hiC.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hmain
  -- Young's inequality and the conclusion
  set u := ∫ a, dualityDefect a (triadicCube d n) p q ∂P with hu
  set j₁ := ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P with hj₁
  set e := ∫ a, D a ∂P with he
  set f := ∫ a, F a ∂P with hf
  have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hsB : √(4 * u + 4 * 3 ^ d * j₁) ≤ √(4 * (1 + 3 ^ d)) * √u := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 4 * (1 + 3 ^ d) by positivity) u]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set ρ := √(2 * 3 ^ d * e) * √(4 * (1 + 3 ^ d)) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 = 8 * 3 ^ d * (1 + 3 ^ d) * e := by
    rw [hρ, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hED0),
      Real.sq_sqrt (show (0 : ℝ) ≤ 4 * (1 + 3 ^ d) by positivity)]
    ring
  have hcs2 : ∫ a, √(2 * 3 ^ d * D a) * √(4 * dualityDefect a (triadicCube d n) p q +
      4 * 3 ^ d * dualityDefect a (triadicCube d (n + 1)) p q) ∂P ≤ ρ * √u := by
    refine hcsP.trans ?_
    have := mul_le_mul_of_nonneg_left hsB (Real.sqrt_nonneg (2 * 3 ^ d * e))
    rw [hρ]
    have e0 : √(2 * 3 ^ d * e) * (√(4 * (1 + 3 ^ d)) * √u) =
      √(2 * 3 ^ d * e) * √(4 * (1 + 3 ^ d)) * √u := by ring
    linarith only [this, e0]
  have hu' : u ≤ Λ / 2 * (K * f) + Λ * ρ * √u / 2 := by
    have := mul_le_mul_of_nonneg_left hcs2 (by positivity : (0 : ℝ) ≤ Λ / 2)
    have e' : Λ / 2 * (ρ * √u) = Λ * ρ * √u / 2 := by ring
    linarith only [this, e', hmain]
  have hs2 : √u ^ 2 = u := Real.sq_sqrt hu0
  have hq : Λ * ρ * √u ≤ u + Λ ^ 2 * ρ ^ 2 / 4 := by
    have h := sq_nonneg (√u - Λ * ρ / 2)
    have e0 : (√u - Λ * ρ / 2) ^ 2 = √u ^ 2 - Λ * ρ * √u + Λ ^ 2 * ρ ^ 2 / 4 := by ring
    rw [e0, hs2] at h
    linarith only [h]
  have hfin : u ≤ Λ * K * f + 2 * Λ ^ 2 * 3 ^ d * (1 + 3 ^ d) * e := by
    have : Λ ^ 2 * ρ ^ 2 / 4 = 2 * Λ ^ 2 * 3 ^ d * (1 + 3 ^ d) * e := by rw [hρ2]; ring
    have e2 : Λ / 2 * (K * f) = Λ * K * f / 2 := by ring
    linarith only [hu', hq, this, e2]
  set T := ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * additivityDefect P m
    with hTdef
  have hτT : additivityDefect P n ≤ T := by
    have h := Finset.single_le_sum (f := fun m : ℕ => (3 : ℝ) ^ (-(κ * ((n : ℝ) - (m : ℝ)))) *
      additivityDefect P m) (fun m _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (additivityDefect_nonneg hΛ0.le m)) (Finset.self_mem_range_succ n)
    simpa using h
  have hKc3 : Kc * (3 : ℝ) ^ (2 * n) = 16 * cutoffGradConst d / 9 := by
    have e1 : ((3 : ℝ) ^ (n + 1)) ^ 2 = 9 * ((3 : ℝ) ^ n) ^ 2 := by ring
    have e2 : (3 : ℝ) ^ (2 * n) = ((3 : ℝ) ^ n) ^ 2 := by ring
    rw [hKcdef, e1, e2]
    have : (0 : ℝ) < ((3 : ℝ) ^ n) ^ 2 := by positivity
    field_simp
    ring
  have hFE' : f ≤ C₁₅ * (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-(κ * n)) + T) := hFE
  have hKc0 : 0 ≤ Kc := by
    rw [hKcdef]
    exact div_nonneg (div_nonneg hcG (by positivity)) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hFE' (by positivity : (0 : ℝ) ≤ Λ * K)
  have e3 : Λ * K * (C₁₅ * (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-(κ * n)) + T)) =
      A₁ * ((3 : ℝ) ^ (-(κ * n)) + T) := by
    rw [hA₁, hK]
    have : Λ * (4 * Λ * Kc * 3 ^ d * Λ ^ 2) * (C₁₅ * (3 : ℝ) ^ (2 * n)) =
        Λ * (64 * Λ * cutoffGradConst d * 3 ^ d * Λ ^ 2 / 9) * C₁₅ := by
      calc Λ * (4 * Λ * Kc * 3 ^ d * Λ ^ 2) * (C₁₅ * (3 : ℝ) ^ (2 * n))
          = Λ * (4 * Λ * (Kc * (3 : ℝ) ^ (2 * n)) * 3 ^ d * Λ ^ 2) * C₁₅ := by ring
        _ = _ := by rw [hKc3]; ring
    calc Λ * (4 * Λ * Kc * 3 ^ d * Λ ^ 2) * (C₁₅ * (3 : ℝ) ^ (2 * n) *
          ((3 : ℝ) ^ (-(κ * n)) + T))
        = Λ * (4 * Λ * Kc * 3 ^ d * Λ ^ 2) * (C₁₅ * (3 : ℝ) ^ (2 * n)) *
          ((3 : ℝ) ^ (-(κ * n)) + T) := by ring
      _ = _ := by rw [this]
  rw [e3] at h1
  have h2 := mul_le_mul_of_nonneg_left hED
    (by positivity : (0 : ℝ) ≤ 2 * Λ ^ 2 * 3 ^ d * (1 + 3 ^ d))
  have h3 : 2 * Λ ^ 2 * 3 ^ d * (1 + 3 ^ d) * (Λ ^ 2 * additivityDefect P n) ≤ A₂ * T := by
    rw [hA₂]
    have := mul_le_mul_of_nonneg_left hτT
      (by positivity : (0 : ℝ) ≤ 2 * 3 ^ d * (1 + 3 ^ d) * Λ ^ 2 * Λ ^ 2)
    linarith
  have hr0 : 0 ≤ (3 : ℝ) ^ (-(κ * n)) := Real.rpow_nonneg (by norm_num) _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun m _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (additivityDefect_nonneg hΛ0.le m)
  have h4 : A₂ * T ≤ A₂ * ((3 : ℝ) ^ (-(κ * n)) + T) :=
    mul_le_mul_of_nonneg_left (by linarith) hA₂0
  have e4 : (A₁ + A₂) * ((3 : ℝ) ^ (-(κ * n)) + T) =
      A₁ * ((3 : ℝ) ^ (-(κ * n)) + T) + A₂ * ((3 : ℝ) ^ (-(κ * n)) + T) := by ring
  rw [e4]
  linarith only [hfin, h1, h2, h3, h4]

end QSH
