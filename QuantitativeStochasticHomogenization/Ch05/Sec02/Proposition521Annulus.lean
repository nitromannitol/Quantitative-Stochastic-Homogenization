import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Steps
import QuantitativeStochasticHomogenization.Ch05.Sec02.HolderTestNorm
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation

/-!
# Proposition 5.21, Step 2: the annulus estimate (5.55)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.21, Step 2, AKM 13419-13474: for `r ≥ 4`,
`sup {W((χ_{2r} - χ_r) f) : ‖(χ_{2r} - χ_r) f‖_{W^{d,1}} ≤ 1} ≤ O₂(C log^{1/2} r)`.

The steps are the printed ones, in the printed order.
* The partition of unity `∑_{z ∈ ℤ^d} θ(· - z) = 1` (`latticePartition`, `θ(x) = ∏ᵢ η(xᵢ)`
  with `η(t) = s(2t + 3/2) - s(2t - 1/2)`, `s` the smooth transition, so
  `supp θ ⊆ [-3/4, 3/4]^d`), and the decomposition `W(g) = ∑_z W(g θ(· - z))`
  (`sum_latticePartitionTest`).
* `|W(g θ(· - z))| ≤ X(z) ‖g θ(· - z)‖_{W^{d,1}}`, with `X(z)` the supremum of `W` over the tests
  supported in the cell of `z`, which Proposition 5.14 bounds by `O₂(C)` (the two hypotheses
  of `annulus_majorant`: the translated (5.20), on the cube `z + (-1, 1)^d`).
* `sup_{z ∈ Z} X(z) ≤ O₂(C log^{1/2} r)` for `|Z| ≤ C r^d` cells, as in Step 2.a of the proof of
  Proposition 5.14 (`osBound_finset_sup'_of_osBound`: a union bound on the tails, Lemma A.1).
  The cells are taken in the integer box around `B_{4r}`; the cells not meeting the support give
  zero terms.
* `∑_z ‖g θ(· - z)‖_{W^{d,1}} ≤ C ‖g‖_{W^{d,1}}`
  (`exists_sum_smoothSobolevOneNorm_latticePartitionTest_le`),
  by the Leibniz rule (`foldr_coordinateDerivative_mul`) and the bounded overlap of the cells.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The partition of unity -/

/-- The one-dimensional profile `η(t) = s(2t + 3/2) - s(2t - 1/2)`, supported in `[-3/4, 3/4]`,
whose integer translates sum to one. -/
def latticeBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 3 / 2) - Real.smoothTransition (2 * t - 1 / 2)

/-- The one-dimensional bump `θ₁` is smooth. -/
theorem contDiff_latticeBump : ContDiff ℝ ∞ latticeBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `θ₁(t) = 0` for `|t| ≥ 3/4`. -/
theorem latticeBump_eq_zero {t : ℝ} (ht : 3 / 4 ≤ |t|) : latticeBump t = 0 := by
  unfold latticeBump
  rcases le_abs'.mp ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The three integer translates of `η` that can be nonzero at `t` sum to one. -/
theorem sum_latticeBump_Icc (t : ℝ) :
    ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), latticeBump (t - k) = 1 := by
  have hI : Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) = {⌊t⌋ - 1, ⌊t⌋, ⌊t⌋ + 1} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [latticeBump, Int.cast_sub, Int.cast_add, Int.cast_one]
  have e1 : 2 * (t - ((⌊t⌋ : ℝ) - 1)) - 1 / 2 = 2 * (t - ⌊t⌋) + 3 / 2 := by ring
  have e2 : 2 * (t - ((⌊t⌋ : ℝ) + 1)) + 3 / 2 = 2 * (t - ⌊t⌋) - 1 / 2 := by ring
  rw [e1, e2, Real.smoothTransition.one_of_one_le (x := 2 * (t - ((⌊t⌋ : ℝ) - 1)) + 3 / 2)
    (by linarith), Real.smoothTransition.zero_of_nonpos (x := 2 * (t - ((⌊t⌋ : ℝ) + 1)) - 1 / 2)
    (by linarith)]
  ring

/-- The partition of unity `θ(x) = ∏ᵢ η(xᵢ)` of Step 2. -/
def latticePartition (d : ℕ) (x : Vec d) : ℝ := ∏ i, latticeBump (x i)

/-- The partition function `θ = ∏ᵢ θ₁(xᵢ)` is smooth. -/
theorem contDiff_latticePartition : ContDiff ℝ ∞ (latticePartition d) :=
  contDiff_prod fun i _ => contDiff_latticeBump.comp (contDiff_apply ℝ ℝ i)

/-- `θ(x) = 0` when some `|xᵢ| ≥ 3/4`. -/
theorem latticePartition_eq_zero {x : Vec d} (hx : ∃ i, 3 / 4 ≤ |x i|) :
    latticePartition d x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (latticeBump_eq_zero hi)

/-- The support of `θ` lies in `[-3/4, 3/4]^d`. -/
theorem tsupport_latticePartition_subset :
    tsupport (latticePartition d) ⊆ Metric.closedBall 0 (3 / 4) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  by_contra h
  exact hx (latticePartition_eq_zero ⟨i, (Real.norm_eq_abs _ ▸ (not_le.mp h)).le⟩)

/-- `θ` has compact support. -/
theorem hasCompactSupport_latticePartition : HasCompactSupport (latticePartition d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4))
    (subset_tsupport _ |>.trans tsupport_latticePartition_subset)

/-- The cells `z ∈ ℤ^d` whose translate of `[-1, 1]^d` can contain `x`. -/
def nearCells (x : Vec d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 1) (⌊x i⌋ + 1)

/-- There are `3^d` cells near a point. -/
theorem card_nearCells (x : Vec d) : (nearCells x).card = 3 ^ d := by
  rw [nearCells, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ =>
    (by rw [Int.card_Icc]; omega : (Finset.Icc (⌊x i⌋ - 1) (⌊x i⌋ + 1)).card = 3)]
  simp

/-- A cell whose translate of `θ` can be nonzero at `x` is a near cell of `x`. -/
theorem mem_nearCells {x : Vec d} {z : Fin d → ℤ} (h : x - intVec z ∈ Metric.closedBall 0 1) :
    z ∈ nearCells x := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at h
  simp only [nearCells, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi := abs_le.mp (Real.norm_eq_abs _ ▸ h i)
  simp only [Pi.sub_apply, intVec] at hi
  have h0 := Int.floor_le (x i)
  have h1 := Int.lt_floor_add_one (x i)
  constructor
  · have : ((⌊x i⌋ - 1 : ℤ) : ℝ) < z i + 1 := by push_cast; linarith
    exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
  · have : (z i : ℝ) < ((⌊x i⌋ + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)

/-- The partition of unity: `∑_{z} θ(x - z) = 1`, the sum over the cells near `x`. -/
theorem sum_nearCells_latticePartition (x : Vec d) :
    ∑ z ∈ nearCells x, latticePartition d (x - intVec z) = 1 := by
  simp only [nearCells, latticePartition, Pi.sub_apply, intVec]
  rw [← Finset.prod_univ_sum (fun i => Finset.Icc (⌊x i⌋ - 1) (⌊x i⌋ + 1))
    (fun i k => latticeBump (x i - k))]
  exact Finset.prod_eq_one fun i _ => sum_latticeBump_Icc (x i)

/-! ## The Leibniz rule for list derivatives -/

/-- Derivatives commute with translations. -/
theorem coordinateDerivative_comp_sub_const {f : Vec d → ℝ} (c : Vec d) (j : Fin d) :
    coordinateDerivative j (fun y => f (y - c)) = fun y => coordinateDerivative j f (y - c) := by
  funext y
  simp only [coordinateDerivative, fderiv_comp_sub]

/-- Iterated derivatives commute with translations. -/
theorem foldr_coordinateDerivative_comp_sub_const {f : Vec d → ℝ} (c : Vec d) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun y => f (y - c)) =
      fun y => l.foldr coordinateDerivative f (y - c) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons, ih, coordinateDerivative_comp_sub_const]

private theorem coordinateDerivative_sum_mul {ι : Type*} [Fintype ι] {F G : ι → Vec d → ℝ}
    (hF : ∀ k, Differentiable ℝ (F k)) (hG : ∀ k, Differentiable ℝ (G k)) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (fun y => ∑ k, F k y * G k y) x =
      ∑ k, (coordinateDerivative j (F k) x * G k x + F k x * coordinateDerivative j (G k) x) := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum (A := fun k y => F k y * G k y) fun k _ => ((hF k) x).fun_mul ((hG k) x)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul ((hF k) x) ((hG k) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Leibniz rule**: `∂_l (a b) = ∑_k ∂_{A_k} a ∂_{B_k} b` with `2^{|l|}` terms and lists `A_k`,
`B_k` no longer than `l`, the same for all smooth `a`, `b`. -/
theorem foldr_coordinateDerivative_mul (l : List (Fin d)) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → List (Fin d)), Fintype.card ι ≤ 2 ^ l.length ∧
      (∀ k, (A k).length ≤ l.length ∧ (B k).length ≤ l.length) ∧
      ∀ a b : Vec d → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        l.foldr coordinateDerivative (fun y => a y * b y) = fun x =>
          ∑ k, (A k).foldr coordinateDerivative a x * (B k).foldr coordinateDerivative b x := by
  induction l with
  | nil => exact ⟨Unit, inferInstance, fun _ => [], fun _ => [], by simp, by simp, by simp⟩
  | cons j l ih =>
    obtain ⟨ι, _, A, B, hcard, hlen, h⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun k => j :: A k) A, Sum.elim B (fun k => j :: B k),
      ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, List.length_cons, pow_succ]; omega
    · rintro (k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr, List.length_cons] <;>
        exact ⟨by have := (hlen k).1; omega, by have := (hlen k).2; omega⟩
    · intro a b ha hb
      have hA := fun k => foldr_coordinateDerivative_contDiff ha (A k)
      have hB := fun k => foldr_coordinateDerivative_contDiff hb (B k)
      funext x
      rw [List.foldr_cons, h a b ha hb, coordinateDerivative_sum_mul
        (fun k => (hA k).differentiable (by simp)) (fun k => (hB k).differentiable (by simp)),
        Fintype.sum_sum_type, Finset.sum_add_distrib]
      simp only [Sum.elim_inl, Sum.elim_inr, List.foldr_cons]

/-- A list derivative of length at most `m` is a multi-index derivative of order at most `m`. -/
theorem exists_multiIndex_of_length_le {m : ℕ} {l : List (Fin d)} (hl : l.length ≤ m) :
    ∃ v : Fin d → Fin (m + 1), ∑ i, (v i).val ≤ m ∧ ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f →
      l.foldr coordinateDerivative f = multiIndexDerivative v f := by
  have hc : ∀ i, l.count i < m + 1 := fun i => by
    have := List.count_le_length (a := i) (l := l); omega
  refine ⟨fun i => ⟨l.count i, hc i⟩, ?_, fun f hf =>
    foldr_coordinateDerivative_eq_multiIndexDerivative hf _ fun i => rfl⟩
  have : ∀ l : List (Fin d), ∑ i, l.count i = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]
  simpa [this] using hl

/-! ## The cell decomposition of a test and its norm -/

/-- The localized test `θ(· - z) f`. -/
def latticePartitionTest (z : Fin d → ℤ) (f : NoiseTest d) : NoiseTest d :=
  ⟨fun x => latticePartition d (x - intVec z) * f x,
    (contDiff_latticePartition.comp (contDiff_id.sub contDiff_const)).mul f.contDiff,
    f.hasCompactSupport.mul_left, by simp⟩

/-- `(f θ(· - z))(x) = f(x) θ(x - z)`. -/
theorem latticePartitionTest_apply (z : Fin d → ℤ) (f : NoiseTest d) (x : Vec d) :
    latticePartitionTest z f x = latticePartition d (x - intVec z) * f x := rfl

/-- The localized test `f θ(· - z)` is supported in the cell of `z`. -/
theorem tsupport_latticePartitionTest (z : Fin d → ℤ) (f : NoiseTest d) :
    tsupport (latticePartitionTest z f : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1 := by
  refine (tsupport_mul_subset_left (f := fun x => latticePartition d (x - intVec z))).trans ?_
  refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1))
  have := tsupport_latticePartition_subset (d := d) (subset_tsupport _ hx)
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← Metric.mem_closedBall] at this

/-- The localized tests over the cells of a box around the support sum to the test. -/
theorem sum_latticePartitionTest {f : NoiseTest d} {R : ℝ}
    (hf : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) :
    ∑ z ∈ Finset.Icc (fun _ => -⌈R⌉ - 1) (fun _ => ⌈R⌉ + 1), latticePartitionTest z f = f := by
  have hsum : ∀ (s : Finset (Fin d → ℤ)) (x : Vec d), (∑ z ∈ s, latticePartitionTest z f) x =
      ∑ z ∈ s, latticePartition d (x - intVec z) * f x := by
    intro s x
    simp [latticePartitionTest_apply]
  refine TestFunction.ext fun x => ?_
  rw [hsum, ← Finset.sum_mul]
  by_cases hx : f x = 0
  · rw [hx, mul_zero]
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hf (subset_tsupport _ hx))
  rw [← Finset.sum_subset (s₁ := nearCells x) ?_ ?_, sum_nearCells_latticePartition, one_mul]
  · intro z hz
    simp only [nearCells, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    simp only [Finset.mem_Icc]
    have hR := fun i => (abs_le.mp ((norm_le_pi_norm x i).trans hxR |>.trans_eq'
      (Real.norm_eq_abs _).symm))
    have hc := Int.le_ceil R
    constructor <;> intro i <;> have h0 := Int.floor_le (x i) <;>
      have h1 := Int.lt_floor_add_one (x i) <;>
      have := hz i <;> have := hR i
    · have : (-⌈R⌉ - 1 : ℝ) < ⌊x i⌋ := by linarith
      have : -⌈R⌉ - 1 < ⌊x i⌋ := by exact_mod_cast this
      dsimp only; omega
    · have : (⌊x i⌋ : ℝ) ≤ ⌈R⌉ := by linarith
      have : ⌊x i⌋ ≤ ⌈R⌉ := by exact_mod_cast this
      dsimp only; omega
  · intro z _ hz
    by_contra h
    exact hz (mem_nearCells (Metric.closedBall_subset_closedBall (by norm_num : (3 / 4 : ℝ) ≤ 1)
      (tsupport_latticePartition_subset (subset_tsupport _ h))))

/-- The `W^{k,1}` norm at a natural exponent, as a sum over multi-indices. -/
theorem smoothSobolevOneNorm_natCast_eq (k : ℕ) (f : NoiseTest d) :
    smoothSobolevOneNorm (k : ℝ≥0) f = ∑ w : Fin d → Fin (⌊((k : ℝ≥0) : ℝ)⌋₊ + 1),
      if ∑ j, (w j).val ≤ ⌊((k : ℝ≥0) : ℝ)⌋₊ then
        ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ else 0 := by
  have hβ : ((k : ℝ≥0) : ℝ) - (⌊((k : ℝ≥0) : ℝ)⌋₊ : ℝ) = 0 := by simp
  simp only [smoothSobolevOneNorm, hβ, ite_true, add_zero]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [eLpNorm_one_eq_lintegral_enorm]
    exact (foldr_coordinateDerivative_contDiff f.contDiff _).continuous.aestronglyMeasurable
  · rfl

/-- `smoothSobolevOneNorm_natCast_eq` with the floor of the exponent named. -/
theorem smoothSobolevOneNorm_natCast_eq' (k m : ℕ) (hm : ⌊((k : ℝ≥0) : ℝ)⌋₊ = m)
    (f : NoiseTest d) :
    smoothSobolevOneNorm (k : ℝ≥0) f = ∑ w : Fin d → Fin (m + 1),
      if ∑ j, (w j).val ≤ m then ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ else 0 := by
  subst hm
  exact smoothSobolevOneNorm_natCast_eq k f

/-- **The localized norms are controlled by the norm** (Step 2):
`∑_z ‖θ(· - z) f‖_{W^{d,1}} ≤ C ‖f‖_{W^{d,1}}`, by the Leibniz rule and the bounded overlap of the
supports of the `θ(· - z)`. -/
theorem exists_sum_smoothSobolevOneNorm_latticePartitionTest_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (s : Finset (Fin d → ℤ)) (f : NoiseTest d),
      ∑ z ∈ s, smoothSobolevOneNorm (d : ℝ≥0) (latticePartitionTest z f) ≤
        C * smoothSobolevOneNorm (d : ℝ≥0) f := by
  obtain ⟨m, hm⟩ : ∃ m, ⌊((d : ℝ≥0) : ℝ)⌋₊ = m := ⟨_, rfl⟩
  have hθ : ContDiff ℝ ∞ (latticePartition d) := contDiff_latticePartition
  have hb : ∀ v : Fin d → Fin (m + 1), ∃ C, ∀ y,
      ‖multiIndexDerivative v (latticePartition d) y‖ ≤ C := fun v =>
    (foldr_coordinateDerivative_contDiff hθ _).continuous.bounded_above_of_compact_support
      (hasCompactSupport_latticePartition.mono'
        ((subset_tsupport _).trans (tsupport_multiIndexDerivative_subset v _)))
  choose Cv hCv using hb
  set M : ℝ := ∑ v, |Cv v|
  have hM : ∀ l : List (Fin d), l.length ≤ m → ∀ y,
      ‖l.foldr coordinateDerivative (latticePartition d) y‖ₑ ≤ ENNReal.ofReal M := by
    intro l hl y
    obtain ⟨v, -, hv⟩ := exists_multiIndex_of_length_le hl
    rw [hv _ hθ, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hCv v y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun v => |Cv v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v))))
  have hover : ∀ l : List (Fin d), l.length ≤ m → ∀ (s : Finset (Fin d → ℤ)) x,
      ∑ z ∈ s, ‖l.foldr coordinateDerivative (fun y => latticePartition d (y - intVec z)) x‖ₑ ≤
        3 ^ d * ENNReal.ofReal M := by
    intro l hl s x
    simp_rw [foldr_coordinateDerivative_comp_sub_const]
    calc _ ≤ ∑ z ∈ nearCells x,
          ‖l.foldr coordinateDerivative (latticePartition d) (x - intVec z)‖ₑ := by
          refine Finset.sum_le_sum_of_ne_zero fun z _ hz => mem_nearCells ?_
          refine Metric.closedBall_subset_closedBall (by norm_num : (3 / 4 : ℝ) ≤ 1)
            (tsupport_latticePartition_subset (tsupport_foldr_coordinateDerivative_subset _ l
              (subset_tsupport _ fun h => hz ?_)))
          rw [h, enorm_zero]
      _ ≤ ∑ z ∈ nearCells x, ENNReal.ofReal M := Finset.sum_le_sum fun z _ => hM l hl _
      _ = 3 ^ d * ENNReal.ofReal M := by
          rw [Finset.sum_const, card_nearCells, nsmul_eq_mul]; push_cast; rfl
  have hN : ∀ (f : NoiseTest d) (l : List (Fin d)), l.length ≤ m →
      ∫⁻ x, ‖l.foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ ≤
        smoothSobolevOneNorm (d : ℝ≥0) f := by
    intro f l hl
    obtain ⟨v, hvs, hv⟩ := exists_multiIndex_of_length_le hl
    rw [hv _ f.contDiff, smoothSobolevOneNorm_natCast_eq' d m hm]
    exact le_trans (le_of_eq (ite_eq_left_iff.2 fun h => absurd hvs h).symm) (Finset.single_le_sum
      (f := fun w : Fin d → Fin (m + 1) => if ∑ j, (w j).val ≤ m then
        ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ else 0)
      (fun _ _ => bot_le) (Finset.mem_univ v))
  set K : ℝ≥0∞ := 2 ^ m * (3 ^ d * ENNReal.ofReal M)
  refine ⟨(Fintype.card (Fin d → Fin (m + 1)) : ℝ≥0∞) * K, by simp [K, ENNReal.mul_eq_top],
    fun s f => ?_⟩
  rw [Finset.sum_congr rfl fun z _ =>
    smoothSobolevOneNorm_natCast_eq' d m hm (latticePartitionTest z f),
    Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => K * smoothSobolevOneNorm (d : ℝ≥0) f)
    fun w _ => ?_).trans (le_of_eq ?_)
  swap
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_assoc _ _ _).symm
  by_cases hw : ∑ j, (w j).val ≤ m
  swap
  · simp only [hw, ite_false, Finset.sum_const_zero]; exact bot_le
  simp only [hw, ite_true]
  have hl : (multiIndexList w).length ≤ m := by rw [length_multiIndexList]; exact hw
  obtain ⟨ι, _, A, B, hcard, hlen, hL⟩ := foldr_coordinateDerivative_mul (multiIndexList w)
  have hθz : ∀ z : Fin d → ℤ, ContDiff ℝ ∞ (fun y => latticePartition d (y - intVec z)) :=
    fun z => hθ.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ ∞ (f : Vec d → ℝ) := f.contDiff
  have hmA : ∀ z k, Measurable fun x =>
      ‖(A k).foldr coordinateDerivative (fun y => latticePartition d (y - intVec z)) x‖ₑ :=
    fun z k => (foldr_coordinateDerivative_contDiff (hθz z) _).continuous.enorm.measurable
  have hmB : ∀ k, Measurable fun x => ‖(B k).foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ :=
    fun k => (foldr_coordinateDerivative_contDiff hf _).continuous.enorm.measurable
  calc ∑ z ∈ s, ∫⁻ x, ‖multiIndexDerivative w (latticePartitionTest z f : Vec d → ℝ) x‖ₑ
      ≤ ∑ z ∈ s, ∫⁻ x, ∑ k, ‖(A k).foldr coordinateDerivative
          (fun y => latticePartition d (y - intVec z)) x‖ₑ *
            ‖(B k).foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ := by
        refine Finset.sum_le_sum fun z _ => lintegral_mono fun x => ?_
        change ‖(multiIndexList w).foldr coordinateDerivative
          (fun y => latticePartition d (y - intVec z) * f y) x‖ₑ ≤ _
        rw [hL _ _ (hθz z) hf]
        exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (enorm_mul _ _).le)
    _ = ∫⁻ x, ∑ z ∈ s, ∑ k, ‖(A k).foldr coordinateDerivative
          (fun y => latticePartition d (y - intVec z)) x‖ₑ *
            ‖(B k).foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ :=
        (lintegral_finsetSum _ fun z _ =>
          Finset.measurable_sum _ fun k _ => (hmA z k).mul (hmB k)).symm
    _ ≤ ∫⁻ x, ∑ k, 3 ^ d * ENNReal.ofReal M *
          ‖(B k).foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (hover (A k) ((hlen k).1.trans hl) s x) _
    _ = ∑ k, 3 ^ d * ENNReal.ofReal M *
          ∫⁻ x, ‖(B k).foldr coordinateDerivative (f : Vec d → ℝ) x‖ₑ := by
        rw [lintegral_finsetSum _ fun k _ => (hmB k).const_mul _]
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hmB k)
    _ ≤ ∑ _k : ι, 3 ^ d * ENNReal.ofReal M * smoothSobolevOneNorm (d : ℝ≥0) f :=
        Finset.sum_le_sum fun k _ => mul_le_mul_right (hN f (B k) ((hlen k).2.trans hl)) _
    _ ≤ K * smoothSobolevOneNorm (d : ℝ≥0) f := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_left (mul_le_mul_left ?_ _) _
        calc (Fintype.card ι : ℝ≥0∞) ≤ 2 ^ (multiIndexList w).length := by exact_mod_cast hcard
          _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hl

/-! ## The maximum over the cells -/

/-- **The maximum of `N` variables `≤ O₂(θ)`** is `≤ O₂(C θ log^{1/2}(2N))`, by the union bound on
the tails (Lemma A.1), as in Step 2.a of the proof of Proposition 5.14. -/
theorem osBound_finset_sup'_of_osBound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) {X : ι → Ω → ℝ} {θ : ℝ}
    (hX : ∀ i ∈ s, OsBound P (X i) 2 θ) :
    OsBound P (fun a => s.sup' hs fun i => X i a) 2
      ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (θ * Real.sqrt (1 + Real.log (2 * s.card)))) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hθ : 0 < θ := (hX i₀ hi₀).scale_pos
  have hN : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hlog : 0 ≤ Real.log (2 * s.card) := Real.log_nonneg (by linarith)
  set L := 1 + Real.log (2 * s.card)
  have hmeas : Measurable fun a => s.sup' ⟨i₀, hi₀⟩ fun i => X i a := by
    convert Finset.measurable_sup' ⟨i₀, hi₀⟩ fun i hi => (hX i hi).1 using 1
    funext a; exact (Finset.sup'_apply _ _ _).symm
  refine osBound_of_tail hmeas two_pos le_rfl (mul_pos hθ (Real.sqrt_pos.2 (by linarith)))
    fun t ht => ?_
  have hsub : {a | t * (θ * Real.sqrt L) ≤ s.sup' ⟨i₀, hi₀⟩ fun i => X i a} ⊆
      ⋃ i ∈ s, {a | θ * (t * Real.sqrt L) ≤ X i a} := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (Finset.le_sup'_iff _).mp (Set.mem_ofPred_eq ▸ ha)
    exact Set.mem_biUnion hi (by simp only [Set.mem_ofPred_eq]; linarith)
  have hx : 0 ≤ t * Real.sqrt L := by positivity
  have hterm : ∀ i ∈ s, P {a | θ * (t * Real.sqrt L) ≤ X i a} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * L))) := by
    intro i hi
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hX i hi).measureReal_ge_le hx |>.trans_eq ?_)
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by linarith)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hterm).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  rw [Real.rpow_two, ← mul_assoc, ← Real.exp_log (by linarith : (0 : ℝ) < s.card * 2),
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [mul_comm (s.card : ℝ) 2]
  nlinarith

/-! ## The annulus estimate (5.55) -/

theorem vecPairing_finset_sum {ι : Type*} (w : VecNoiseSample d) (s : Finset ι)
    (g : ι → Fin d → NoiseTest d) :
    vecPairing w (∑ z ∈ s, g z) = ∑ z ∈ s, vecPairing w (g z) := by
  simpa using vecPairing_sum_smul s w (fun _ => 1) g

/-- The number of cells in the box around `B_{4r}`: `log(2 |Z|) ≤ (3d + 1) log r` for `r ≥ 4`. -/
theorem one_add_log_card_cellBox_le {r : ℝ} (hr : 4 ≤ r) :
    1 + Real.log (2 * (Finset.Icc (fun _ : Fin d => -⌈4 * r⌉ - 1)
      (fun _ => ⌈4 * r⌉ + 1)).card) ≤ (3 * d + 2) * Real.log r := by
  have hc0 : (0 : ℤ) ≤ ⌈4 * r⌉ := Int.ceil_nonneg (by linarith)
  have hc1 : (⌈4 * r⌉ : ℝ) < 4 * r + 1 := Int.ceil_lt_add_one _
  have hcard : ((Finset.Icc (fun _ : Fin d => -⌈4 * r⌉ - 1) (fun _ => ⌈4 * r⌉ + 1)).card : ℝ) ≤
      (8 * r + 5) ^ d := by
    have hf : ((Finset.Icc (-⌈4 * r⌉ - 1) (⌈4 * r⌉ + 1)).card : ℝ) ≤ 8 * r + 5 := by
      have h := Int.card_Icc_of_le (a := -⌈4 * r⌉ - 1) (b := ⌈4 * r⌉ + 1) (by omega)
      have h' : ((Finset.Icc (-⌈4 * r⌉ - 1) (⌈4 * r⌉ + 1)).card : ℝ) =
          ((⌈4 * r⌉ + 1 + 1 - (-⌈4 * r⌉ - 1) : ℤ) : ℝ) := by rw [← h]; norm_cast
      rw [h']; push_cast; linarith
    rw [Pi.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hf d
  have hlogr : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h8 : 8 * r + 5 ≤ r ^ 3 := by
    have : 16 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * ((Finset.Icc (fun _ : Fin d => -⌈4 * r⌉ - 1) (fun _ => ⌈4 * r⌉ + 1)).card : ℝ) ≤
      r ^ (3 * d + 1) := by
    rw [pow_succ, pow_mul]
    calc _ ≤ 2 * (8 * r + 5) ^ d := by linarith
      _ ≤ (r ^ 3) ^ d * r := by
          rw [mul_comm]
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) h8 d) (by linarith) zero_le_two
            (by positivity)
  have hpos : (0 : ℝ) < 2 * (Finset.Icc (fun _ : Fin d => -⌈4 * r⌉ - 1)
      (fun _ => ⌈4 * r⌉ + 1)).card := by
    have : (Finset.Icc (fun _ : Fin d => -⌈4 * r⌉ - 1) (fun _ => ⌈4 * r⌉ + 1)).Nonempty :=
      Finset.nonempty_Icc.mpr fun _ => by dsimp only; omega
    have := Finset.card_pos.mpr this
    positivity
  have := (Real.log_le_log hpos h2).trans_eq (Real.log_pow _ _)
  push_cast at this
  nlinarith

/-- **(5.55)**, Step 2 of the proof of Proposition 5.21. There is `C(d)` such that the following
holds. Let `W` be a random vector distribution and `X(z)`, `z ∈ ℤ^d`, random variables with
`X(z) ≤ O₂(C₀)` and, almost surely, `|W(g)| ≤ X(z) ‖g‖_{W^{d,1}}` for the tests `g` supported in the
cell `z + (-1, 1)^d` (Proposition 5.14 on the translated cell). Then for every `r ≥ 4` there is
`Y ≤ O₂(C C₀ log^{1/2} r)` with, almost surely, `|W(g)| ≤ Y ‖g‖_{W^{d,1}}` for every test `g`
supported in `B_{4r}`; in particular for `g = (χ_{2r} - χ_r) f`, which is (5.55). -/
theorem annulus_majorant (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → VecNoiseSample d) (X : (Fin d → ℤ) → Ω → ℝ) {C₀ : ℝ},
      (∀ z, OsBound P (X z) 2 C₀) →
      (∀ z, ∀ᵐ a ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1) →
        |vecPairing (W a) f| ≤ X z a * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∀ r : ℝ, 4 ≤ r → ∃ Y : Ω → ℝ, OsBound P Y 2 (C * C₀ * Real.sqrt (Real.log r)) ∧
        ∀ᵐ a ∂P, ∀ f : Fin d → NoiseTest d,
          (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r)) →
          |vecPairing (W a) f| ≤ Y a * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal := by
  obtain ⟨Cpu, hCpu, hpu⟩ := exists_sum_smoothSobolevOneNorm_latticePartitionTest_le (d := d)
  set c := Cpu.toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * (8 : ℝ) ^ (2 : ℝ)⁻¹ * Real.sqrt (3 * d + 2), by positivity, ?_⟩
  intro Ω _ P _ W X C₀ hX hmaj r hr
  set S : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -⌈4 * r⌉ - 1) (fun _ => ⌈4 * r⌉ + 1)
  have hS : S.Nonempty := Finset.nonempty_Icc.mpr fun _ => by
    have := Int.ceil_nonneg (by linarith : (0 : ℝ) ≤ 4 * r); dsimp only; omega
  have hX' : ∀ z ∈ S, OsBound P (fun a => max (X z a) 0) 2 C₀ := fun z _ =>
    ⟨(hX z).1.max measurable_const, two_pos, (hX z).scale_pos, by
      simpa only [max_assoc, max_self] using (hX z).2.2.2⟩
  have hC₀ : 0 < C₀ := (hX 0).scale_pos
  refine ⟨fun a => c * S.sup' hS fun z => max (X z a) 0,
    ((osBound_finset_sup'_of_osBound S hS hX').const_mul hc0).mono_scale ?_, ?_⟩
  · have hA : Real.sqrt (1 + Real.log (2 * S.card)) ≤
        Real.sqrt (3 * d + 2) * Real.sqrt (Real.log r) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (one_add_log_card_cellBox_le hr)
    calc c * ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (C₀ * Real.sqrt (1 + Real.log (2 * S.card))))
        = c * (8 : ℝ) ^ (2 : ℝ)⁻¹ * C₀ * Real.sqrt (1 + Real.log (2 * S.card)) := by ring
      _ ≤ c * (8 : ℝ) ^ (2 : ℝ)⁻¹ * C₀ * (Real.sqrt (3 * d + 2) * Real.sqrt (Real.log r)) := by
          gcongr
      _ = _ := by ring
  · filter_upwards [ae_all_iff.2 hmaj] with a ha f hf
    have hdec : f = ∑ z ∈ S, fun i => latticePartitionTest z (f i) := by
      funext i; rw [Finset.sum_apply]; exact (sum_latticePartitionTest (hf i)).symm
    set Mx := S.sup' hS fun z => max (X z a) 0
    have hMx0 : 0 ≤ Mx := (le_max_right _ _).trans
      (Finset.le_sup' (fun z => max (X z a) 0) hS.choose_spec)
    have hfin : ∀ g : NoiseTest d, smoothSobolevOneNorm (d : ℝ≥0) g ≠ ⊤ :=
      smoothSobolevOneNorm_natCast_ne_top d
    have hnorm : ∑ z ∈ S, (vecSmoothSobolevOneNorm (d : ℝ≥0)
        (fun i => latticePartitionTest z (f i))).toReal ≤
          Cpu.toReal * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal := by
      simp only [vecSmoothSobolevOneNorm]
      rw [← ENNReal.toReal_sum fun z _ => ENNReal.sum_ne_top.2 fun i _ => hfin _,
        ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top hCpu
        (ENNReal.sum_ne_top.2 fun i _ => hfin _)) ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hpu S (f i)
    have hN0 : 0 ≤ Mx * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal :=
      mul_nonneg hMx0 ENNReal.toReal_nonneg
    calc |vecPairing (W a) f|
        = |∑ z ∈ S, vecPairing (W a) (fun i => latticePartitionTest z (f i))| := by
          conv_lhs => rw [hdec]
          rw [vecPairing_finset_sum]
      _ ≤ ∑ z ∈ S, |vecPairing (W a) (fun i => latticePartitionTest z (f i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S, Mx * (vecSmoothSobolevOneNorm (d : ℝ≥0)
            (fun i => latticePartitionTest z (f i))).toReal := by
          refine Finset.sum_le_sum fun z hz =>
            (ha z _ fun i => tsupport_latticePartitionTest z (f i)).trans ?_
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
            (Finset.le_sup' (fun z => max (X z a) 0) hz)) ENNReal.toReal_nonneg
      _ = Mx * ∑ z ∈ S, (vecSmoothSobolevOneNorm (d : ℝ≥0)
            (fun i => latticePartitionTest z (f i))).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ Mx * (Cpu.toReal * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) :=
          mul_le_mul_of_nonneg_left hnorm hMx0
      _ ≤ c * Mx * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal := by rw [hc]; nlinarith

end QSH.WhiteNoise
