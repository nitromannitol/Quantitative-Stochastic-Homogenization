import QuantitativeStochasticHomogenization.AppB.DefinitionB4Scaling
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma535
import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorAt
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Theorem 5.32: (5.136) on `B_R`, integer order

Armstrong–Kuusi–Mourrat, proof of Theorem 5.32, (5.136) (p. 238): for `γ' > d/2`,
`‖r^{d/2}(∇φ_e)(r·)‖_{H^{-γ'}(B_1)} ≤ O_s(C)`, "by Theorem 4.21" (read as Theorem 4.24, (4.126)
with `α = γ'`, `p = 2`; integer `γ' = m`).

Here on `B_R` for every `R ≥ 1`, in the norm (B.4) of `H^{-m}(B_R; ℝ^d)` (`negSobolevBallNorm`):
the scaling law of Definition B.4 (`negativeSobolevNormOnFun_scaling`) moves `B_R` to `B_1` at the
scale `rR`, where (4.126) (`negativeSobolevCorrectorAt_holds`, `ε = 1/(rR)`) applies after the
comparison of (B.4) on `B_1` with the normalized norm (0.29)
(`negSobolevUnitBall_le_normalized`). The given datum `S` is reached from the library's datum by
the almost sure uniqueness of corrector gradients (`Corrector.ae_grad_eq`) and linearity in `e`
(`Corrector.linearCombination`).

Also: the integer comparability of the local norms, `negSobolevBallNorm_mono_nat`.
-/

open MeasureTheory Filter
open scoped ENNReal Distributions

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The `H^{-γ}(B_R; ℝ^d)` norm -/

/-- Test vector fields `C_c^∞(ℝ^d; ℝ^d)` (Mathlib's `𝓓(⊤, ℝ^d)`). -/
abbrev TestVecField (d : ℕ) : Type :=
  𝓓((⊤ : TopologicalSpace.Opens (Vec d)), Vec d)

/-- The test vector field `x ↦ g(x) eᵢ` of a scalar test `g` of `U` (`eᵢ = Pi.single i 1`). -/
def weakTestVecField {U : Set (Vec d)} (i : Fin d) (g : PDE.WeakTestFunction U) :
    TestVecField d where
  toFun x := g x • (Pi.single i 1 : Vec d)
  contDiff' := g.contDiff.smul contDiff_const
  hasCompactSupport' := g.hasCompactSupport.smul_right
  tsupport_subset' := fun _ _ => trivial

/-- `g ↦ g eᵢ`, linear from the scalar tests of `U` to the test vector fields. -/
def weakTestVecFieldLinear (U : Set (Vec d)) (i : Fin d) :
    PDE.WeakTestFunction U →ₗ[ℝ] TestVecField d where
  toFun := weakTestVecField i
  map_add' g h := TestFunction.ext fun x => funext fun j => by
    change (g.toFun x + h.toFun x) * (Pi.single i 1 : Vec d) j =
      g.toFun x * (Pi.single i 1 : Vec d) j + h.toFun x * (Pi.single i 1 : Vec d) j
    ring
  map_smul' c g := TestFunction.ext fun x => funext fun j => by
    change (c * g.toFun x) * (Pi.single i 1 : Vec d) j = c * (g.toFun x * (Pi.single i 1 : Vec d) j)
    ring

/-- The `i`-th component of `u` on `U`: the distribution `g ↦ u(g eᵢ)` on the tests of `U`. -/
def testVecComponent (U : Set (Vec d)) (i : Fin d) (u : TestVecField d →ₗ[ℝ] ℝ) :
    PDE.WeakTestFunction U →ₗ[ℝ] ℝ :=
  u ∘ₗ weakTestVecFieldLinear U i

/-- **The norm (B.4) of `H^{-γ}(B_R; ℝ^d)`** (p. 467, `p = 2`): Definition B.4's
`negativeSobolevNormOn γ 2 B_R` of each component of `u`, maximum over the components. -/
def negSobolevBallNorm (γ R : ℝ) (u : TestVecField d →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin d, negativeSobolevNormOn γ 2 (QSH.ball (0 : Vec d) R) (testVecComponent _ i u)

/-! ## Statements -/

/-- The two balls agree: `QSH.ball 0 R = originBall d R` (the scaling statement of
`AppB/DefinitionB4.lean` is written on `originBall`). -/
def ball_zero_eq_originBall_statement (d : ℕ) : Prop :=
  ∀ R : ℝ, QSH.ball (0 : Vec d) R = originBall d R

/-- **The vector norm of a field `F`**: if `u` is the pairing `G ↦ ∫ G · F`, its norm
`negSobolevBallNorm γ R u` is the maximum over the components of the function form of (B.4). -/
def negSobolevBallNorm_eq_fun_statement (d : ℕ) : Prop :=
  ∀ (γ R : ℝ) (F : Vec d → Vec d) (u : TestVecField d →ₗ[ℝ] ℝ),
    (∀ G : TestVecField d, u G = ∫ x, dot (G x) (F x)) →
      negSobolevBallNorm γ R u =
        ⨆ i : Fin d, negativeSobolevNormOnFun γ 2 (QSH.ball (0 : Vec d) R) (fun x => F x i)

/-- **Integer orders**: `‖u‖_{H^{-m}(B_r)} ≤ ‖u‖_{H^{-m}(B_R)}` for `r ≤ R` (constant `1`): a test
of `B_r` has the same `H^m` norm on `B_r` and on `B_R`. -/
def negSobolevBallNorm_mono_nat_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (r R : ℝ), r ≤ R → ∀ u : TestVecField d →ₗ[ℝ] ℝ,
    negSobolevBallNorm m r u ≤ negSobolevBallNorm m R u

/-- **The normalized norm (0.29) on `B₁` bounds (B.4)**, integer order: the maximum over the
components of the B.4 norm on `B₁` is at most `C(m, d)` times `vectorNegativeIntegerSobolevNorm`
(the norm of `negativeSobolevCorrectorAt_holds`). -/
def negSobolevUnitBall_le_normalized_statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ F : Vec d → Vec d,
    (⨆ i : Fin d, negativeSobolevNormOnFun m 2 (originBall d 1) (fun x => F x i)) ≤
      ENNReal.ofReal C * vectorNegativeIntegerSobolevNorm m (originBall d 1) F

/-- **(5.136) on `B_R`** (p. 238, integer `γ' = m > d/2`): for every version
`u` of `r^{d/2}(∇φ_e)(r·)` (`r > 2`, the range of `negativeSobolevCorrectorAt_holds`) and every
`R ≥ 1`, `‖u‖_{H^{-m}(B_R)} ≤ O_s(C (1 + |e|) R^m)`; `S` is given (not chosen after `C`). -/
def correctorFluctuation_negSobolevBall_statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec d) (r R : ℝ), 2 < r → 1 ≤ R →
      ∀ u : CoefficientField d Λ → TestVecField d →ₗ[ℝ] ℝ,
        (∀ᵐ a ∂P, ∀ G : TestVecField d,
          u a G = correctorFluctuation S e r (G : Vec d → Vec d) a) →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * (1 + euclideanNorm e) * R ^ m) ∧
          ∀ᵐ a ∂P, negSobolevBallNorm m R (u a) ≤ ENNReal.ofReal (Z a)

/-! ## The norm of a field -/

theorem ball_zero_eq_originBall : ball_zero_eq_originBall_statement d := by
  intro R
  ext x
  simp [QSH.ball, originBall]

theorem dot_smul_piSingle (c : ℝ) (i : Fin d) (v : Vec d) :
    dot (c • (Pi.single i 1 : Vec d)) v = c * v i := by
  simp [dot, Pi.single_apply]

theorem negSobolevBallNorm_eq_fun : negSobolevBallNorm_eq_fun_statement d := by
  intro γ R F u hu
  refine iSup_congr fun i => negativeSobolevNormOn_eq_fun γ 2 _ (fun x => F x i) _ fun g => ?_
  change u (weakTestVecField i g) = _
  rw [hu]
  have h1 : ∀ x, dot ((weakTestVecField i g : TestVecField d) x) (F x) = F x i * g.toFun x := by
    intro x
    change dot (g.toFun x • (Pi.single i 1 : Vec d)) (F x) = _
    rw [dot_smul_piSingle, mul_comm]
  simp_rw [h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (g.tsupport_subset h)), mul_zero]

theorem negativeSobolevNormOnFun_const_mul (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (f : Vec d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    negativeSobolevNormOnFun α p U (fun x => c * f x) =
      ENNReal.ofReal c * negativeSobolevNormOnFun α p U f := by
  unfold negativeSobolevNormOnFun
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun g => ?_
  simp_rw [mul_assoc]
  rw [integral_const_mul, abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]

/-! ## (B.4) on `B₁` and the normalized norm (0.29) -/

theorem conjExponent_two_eq_two : (2 : ℝ≥0∞).conjExponent = 2 := by
  have h : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [ENNReal.conjExponent, h, inv_one, one_add_one_eq_two]

theorem sobolevTestNormOn_natCast_two (m : ℕ) (U : Set (Vec d)) (g : Vec d → ℝ) :
    sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent U g =
      wkpNorm U 2 m (fun l => listDerivative l g) := by
  rw [conjExponent_two_eq_two, sobolevTestNormOn]
  simp

theorem length_multiIndexList_eq {m : ℕ} (β : Fin d → Fin (m + 1)) :
    ((List.finRange d).flatMap fun j => List.replicate (β j).val j).length =
      ∑ j : Fin d, (β j).val := by
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp

/-- One derivative of order `≤ m` has `L²(U)` norm at most the norm (B.1). -/
theorem eLpNorm_listDerivative_le_wkpNorm {m : ℕ} (U : Set (Vec d)) (g : Vec d → ℝ)
    (L : List (Fin d)) (hL : L.length ≤ m) :
    eLpNorm (listDerivative L g) 2 (volume.restrict U) ≤
      wkpNorm U 2 m (fun l => listDerivative l g) := by
  unfold wkpNorm
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
    eLpNorm (listDerivative (List.ofFn w) g) 2 (volume.restrict U)) (fun _ _ => zero_le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hL)))
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w : Fin L.length → Fin d =>
    eLpNorm (listDerivative (List.ofFn w) g) 2 (volume.restrict U)) (fun _ _ => zero_le)
    (Finset.mem_univ L.get))
  rw [List.ofFn_get]

/-- **The normalized test norm on `B₁` is bounded by the B.4 test norm** (integer order). -/
theorem integerSobolevTestNorm_le_of_wkpNorm_le {m : ℕ} {g : Vec d → ℝ}
    (hg : IsSpatialTest (originBall d 1) g)
    (h1 : wkpNorm (originBall d 1) 2 m (fun l => listDerivative l g) ≤ 1) :
    integerSobolevTestNorm m (originBall d 1) g ≤
      ∑ β : Fin d → Fin (m + 1), volume.real (originBall d 1) ^
        ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d) *
          Real.sqrt (volume.real (originBall d 1))⁻¹ := by
  have hv : 0 < volume.real (originBall d 1) := measureReal_originBall_one_pos
  unfold integerSobolevTestNorm
  refine Finset.sum_le_sum fun β _ => ?_
  split_ifs with hβ
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv.le _)
    set L := (List.finRange d).flatMap fun j => List.replicate (β j).val j
    have hL : L.length ≤ m := by rw [length_multiIndexList_eq]; exact hβ
    have hf : multiIndexDerivative β g = listDerivative L g := rfl
    obtain ⟨hs, hcs⟩ := foldr_coordinateDerivative_smooth hg.1 hg.2.1 L
    have hmem : MemLp (listDerivative L g) 2 (volume.restrict (originBall d 1)) :=
      (hs.continuous.memLp_of_hasCompactSupport hcs).restrict _
    have hle := (eLpNorm_listDerivative_le_wkpNorm (originBall d 1) g L hL).trans h1
    have hI : ∫ x in originBall d 1, listDerivative L g x ^ 2 ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
      rw [toReal_eLpNorm_two_eq hmem, ENNReal.toReal_one, Real.sqrt_le_one] at h
      simpa only [sq_abs] using h
    rw [hf]
    change Real.sqrt (⨍ x in originBall d 1, listDerivative L g x ^ 2) ≤ _
    rw [setAverage_eq, smul_eq_mul]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (inv_nonneg.2 hv.le) hI)
  · exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.sqrt_nonneg _)

theorem negSobolevUnitBall_le_normalized : negSobolevUnitBall_le_normalized_statement d := by
  intro _ m
  set v := volume.real (originBall d 1)
  have hv : 0 < v := measureReal_originBall_one_pos
  set K0 := ∑ β : Fin d → Fin (m + 1),
    v ^ ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d) * Real.sqrt v⁻¹
  have hK0 : 0 < K0 := Finset.sum_pos (fun β _ => mul_pos (Real.rpow_pos_of_pos hv _)
    (Real.sqrt_pos.2 (inv_pos.2 hv))) Finset.univ_nonempty
  refine ⟨v * K0, mul_pos hv hK0, fun F => iSup_le fun i => ?_⟩
  have hi : negativeIntegerSobolevNorm m (originBall d 1) (fun x => F x i) ≤
      vectorNegativeIntegerSobolevNorm m (originBall d 1) F :=
    Finset.single_le_sum (f := fun j => negativeIntegerSobolevNorm m (originBall d 1)
      (fun x => F x j)) (fun _ _ => zero_le) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_right hi _)
  rcases eq_or_ne (negativeIntegerSobolevNorm m (originBall d 1) (fun x => F x i)) ⊤ with hN | hN
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hv hK0)).ne']
    exact le_top
  refine iSup_le fun g => ?_
  obtain ⟨hg, hg1⟩ := g.2
  rw [sobolevTestNormOn_natCast_two] at hg1
  have hT := integerSobolevTestNorm_le_of_wkpNorm_le hg hg1
  have hA := abs_setAverage_mul_le_negativeIntegerSobolevNorm hg hN
  have hint : ∫ x in originBall d 1, F x i * g.1 x =
      v * ⨍ x in originBall d 1, F x i * g.1 x := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  rw [hint, abs_mul, abs_of_pos hv, ← ENNReal.ofReal_toReal hN,
    ← ENNReal.ofReal_mul (mul_pos hv hK0).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v * |⨍ x in originBall d 1, F x i * g.1 x|
      ≤ v * ((negativeIntegerSobolevNorm m (originBall d 1) (fun x => F x i)).toReal * K0) :=
        mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hT
          ENNReal.toReal_nonneg)) hv.le
    _ = v * K0 * (negativeIntegerSobolevNorm m (originBall d 1) (fun x => F x i)).toReal := by
        ring

/-! ## The integer comparability of the local norms -/

theorem negSobolevBallNorm_mono_nat : negSobolevBallNorm_mono_nat_statement d := by
  intro m r R hrR u
  refine iSup_mono fun i => iSup_le fun g => ?_
  have hsub : QSH.ball (0 : Vec d) r ⊆ QSH.ball 0 R := fun x hx => lt_of_lt_of_le hx hrR
  let g' : PDE.WeakTestFunction (QSH.ball (0 : Vec d) R) :=
    ⟨g.1.toFun, g.1.contDiff, g.1.hasCompactSupport, g.1.tsupport_subset.trans hsub⟩
  have hnorm : ∀ l : List (Fin d), eLpNorm (listDerivative l g.1.toFun) 2
      (volume.restrict (QSH.ball 0 R)) =
      eLpNorm (listDerivative l g.1.toFun) 2 (volume.restrict (QSH.ball 0 r)) := by
    intro l
    have hs : Function.support (listDerivative l g.1.toFun) ⊆ QSH.ball 0 r :=
      (subset_tsupport _).trans
        ((tsupport_foldr_coordinateDerivative_subset _ l).trans g.1.tsupport_subset)
    have hm : AEStronglyMeasurable (listDerivative l g.1.toFun) volume :=
      (foldr_coordinateDerivative_smooth g.1.contDiff g.1.hasCompactSupport l).1.continuous
        |>.aestronglyMeasurable
    rw [eLpNorm_restrict_eq_of_support_subset hm hs,
      eLpNorm_restrict_eq_of_support_subset hm (hs.trans hsub)]
  have hg' : sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent (QSH.ball 0 R) g'.toFun ≤ 1 := by
    have h := g.2
    rw [sobolevTestNormOn_natCast_two] at h ⊢
    change wkpNorm _ 2 m (fun l => listDerivative l g.1.toFun) ≤ 1
    simpa only [wkpNorm, hnorm] using h
  refine le_trans (le_of_eq ?_) (le_iSup (fun g : {g : PDE.WeakTestFunction (QSH.ball 0 R) //
    sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent (QSH.ball 0 R) g.toFun ≤ 1} =>
      ENNReal.ofReal |testVecComponent _ i u g.1|) ⟨g', hg'⟩)
  rfl

/-! ## (5.136) on `B_R` -/

/-- The corrector gradient of the given datum `S` in the direction `e` is almost surely `t` times
the library's in the direction `t⁻¹ e`. -/
theorem ae_corrector_grad_eq_smul (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (S S' : HomogenizationData P) (e : Vec d) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ a ∂P, (S.corrector e).grad a =ᵐ[volume]
      fun x => t • (S'.corrector (t⁻¹ • e)).grad a x := by
  have he : ∑ _ : Unit, t • t⁻¹ • e = e := by
    simp [smul_smul, mul_inv_cancel₀ ht.ne']
  let φ : Corrector P e := (Corrector.linearCombination (fun _ : Unit =>
    S'.corrector (t⁻¹ • e)) (fun _ => t)).ofEq he
  filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) φ] with a ha
  filter_upwards [ha] with x hx
  rw [hx]
  simp [φ, Corrector.ofEq, Corrector.linearCombination]

/-- Departure from the printed proof: the print passes from B₁ to bounded sets
by translation invariance (p. 238); here (5.136) is applied at radius rR and B_R is moved to B₁
by the B.4 scaling law. -/
theorem correctorFluctuation_negSobolevBall : correctorFluctuation_negSobolevBall_statement d := by
  intro hd Λ s hΛ hs0 hs2 m hm
  obtain ⟨C, hC, hP⟩ := negativeSobolevCorrectorAt_holds d hd Λ s hΛ hs0 hs2 m hm
  obtain ⟨C1, hC1, hU⟩ := negSobolevUnitBall_le_normalized (d := d) hd m
  refine ⟨C1 * C, mul_pos hC1 hC, fun P hPl S e r R hr hR u hu => ?_⟩
  obtain ⟨S', hS'⟩ := hP P hPl
  have hen : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  set t := 1 + euclideanNorm e with ht_def
  have ht : 0 < t := by linarith
  have he' : euclideanNorm (t⁻¹ • e) < 1 := by
    rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 ht), inv_mul_lt_iff₀ ht]
    linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ : 2 < r * R := by nlinarith
  have hρ0 : 0 < r * R := by linarith
  obtain ⟨Z', hZm, hZ, hae⟩ := hS' (t⁻¹ • e) he' (r * R)⁻¹ (inv_pos.2 hρ0)
    (by rw [one_div]; exact inv_strictAnti₀ two_pos hρ)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  set A := R ^ ((m : ℝ) + (d : ℝ) / 2) with hA_def
  set B := r ^ ((d : ℝ) / 2) * t with hB_def
  have hA : 0 < A := Real.rpow_pos_of_pos hR0 _
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hr0 _) ht
  refine ⟨fun a => A * B * C1 * Z' a, hZm.const_mul _, ?_, ?_⟩
  · have hK : A * B * C1 * (C * (r * R)⁻¹ ^ ((d : ℝ) / 2)) = C1 * C * t * R ^ m := by
      rw [hA_def, hB_def, Real.inv_rpow hρ0.le, Real.mul_rpow hr0.le hR0.le,
        Real.rpow_add hR0, Real.rpow_natCast]
      have h1 : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
      have h2 : 0 < R ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hR0 _
      field_simp
    rw [← hK]
    exact hZ.const_mul (mul_pos (mul_pos hA hB) hC1)
  have hq : Measure.QuasiMeasurePreserving (fun x : Vec d => r • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hr0.ne'
  filter_upwards [hu, hae, ae_corrector_grad_eq_smul hd hΛ hPl S S' e ht] with a hua haa hga
  set g' := (S'.corrector (t⁻¹ • e)).grad a
  have hF : ∀ G : TestVecField d, u a G = ∫ x, dot (G x) (B • g' (r • x)) := by
    intro G
    rw [hua, correctorFluctuation, hB_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hq.ae hga] with x hx
    rw [hx, mul_smul]
    simp only [dot_smul_right_vec]
  rw [negSobolevBallNorm_eq_fun _ _ _ _ hF]
  refine iSup_le fun i => ?_
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt hd2 hm
  have hscale := (negativeSobolevNormOnFun_scaling (d := d) (m : ℝ) hm0 2 one_le_two R hR
    (fun x => (B • g' (r • x)) i)).2
  rw [ENNReal.toReal_ofNat] at hscale
  have hfun : (fun y => (B • g' (r • R • y)) i) = fun y => B * g' ((r * R)⁻¹⁻¹ • y) i := by
    funext y
    rw [inv_inv, smul_smul, Pi.smul_apply, smul_eq_mul]
  have hunit := (le_iSup (fun j => negativeSobolevNormOnFun m 2 (originBall d 1)
    (fun y => g' ((r * R)⁻¹⁻¹ • y) j)) i).trans (hU fun y => g' ((r * R)⁻¹⁻¹ • y))
  have hvec := (le_self_add).trans haa
  rw [ball_zero_eq_originBall]
  calc negativeSobolevNormOnFun m 2 (originBall d R) (fun x => (B • g' (r • x)) i)
      ≤ ENNReal.ofReal A * negativeSobolevNormOnFun m 2 (originBall d 1)
          (fun y => (B • g' (r • R • y)) i) := hscale
    _ = ENNReal.ofReal A * (ENNReal.ofReal B * negativeSobolevNormOnFun m 2 (originBall d 1)
          (fun y => g' ((r * R)⁻¹⁻¹ • y) i)) := by
        rw [hfun, negativeSobolevNormOnFun_const_mul _ _ _ _ hB.le]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * (ENNReal.ofReal C1 * ENNReal.ofReal (Z' a))) := by
        gcongr
        exact hunit.trans (mul_le_mul_right hvec _)
    _ = ENNReal.ofReal (A * B * C1 * Z' a) := by
        rw [ENNReal.ofReal_mul (mul_pos (mul_pos hA hB) hC1).le,
          ENNReal.ofReal_mul (mul_pos hA hB).le, ENNReal.ofReal_mul hA.le]
        ring

/-- The norm (B.1) of order `k ≤ γ` is at most the norm of order `γ` (Definition B.3). -/
theorem wkpNorm_le_sobolevTestNormOn {k : ℕ} {γ : ℝ} (hk : (k : ℝ) ≤ γ) (q : ℝ≥0∞)
    (U : Set (Vec d)) (g : Vec d → ℝ) :
    wkpNorm U q k (fun l => listDerivative l g) ≤ sobolevTestNormOn γ q U g := by
  have hmono : wkpNorm U q k (fun l => listDerivative l g) ≤
      wkpNorm U q ⌊γ⌋₊ (fun l => listDerivative l g) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_floor hk)))
  refine hmono.trans ?_
  unfold sobolevTestNormOn
  split_ifs
  · exact le_rfl
  · simp only [fractionalSobolevNormOn]
    exact le_self_add

end QSH
