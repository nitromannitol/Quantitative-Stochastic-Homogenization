import QuantitativeStochasticHomogenization.AppB.DefinitionB4

/-!
# Definition B.4: the scaling law of the norm (B.4) from `B₁` to `B_R`

For `α > 0`, `p ∈ [1, ∞]`, `R ≥ 1` and `u_R = u(R ·)` (`negativeSobolevNormOnFun_scaling`):
`R^{d/p} ‖u_R‖_{W^{-α,p}(B₁)} ≤ ‖u‖_{W^{-α,p}(B_R)} ≤ R^{α + d/p} ‖u_R‖_{W^{-α,p}(B₁)}`,
the statement `negativeSobolevNormOnFun_scaling_statement` of `AppB/DefinitionB4.lean`. It is not
a statement of the book; it is used in the proof of Theorem 5.32.

The proof is a change of variables `x = S y`, `S > 0`, on `U = S⁻¹ V`:
* the dilation laws of `∫`, `∫⁻`, `eLpNorm` and of the essential supremum on `U × U`;
* the fractional seminorm (B.2): `[k g(S ·)]_{W^{θ,q}(U)} = |k| S^{θ − d/q} [g]_{W^{θ,q}(V)}`;
* the derivatives: `∂_l (k g(S ·)) = k S^{|l|} (∂_l g)(S ·)`;
* the test norm: each term of order `s ∈ [0, α]` of `‖k g(S ·)‖_{W^{α,q}(U)}` is the term of
  `‖g‖_{W^{α,q}(V)}` times `|k| S^{s − d/q}`, so the norm is at most `|k| M S^{−d/q}` times
  `‖g‖_{W^{α,q}(V)}` when `S^s ≤ M` for `s ∈ [0, α]`.

With `q = p'` and `d/p + d/q = d`: a test `g₁` of `B₁` gives the test `R^{−d/q} g₁(R⁻¹ ·)` of
`B_R` (`S = R⁻¹`, `M = 1`), and a test `g` of `B_R` gives the test `R^{d/q − α} g(R ·)` of `B₁`
(`S = R`, `M = R^α`); the pairings agree up to the factors `R^{d/p}` and `R^{α + d/p}`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Dilations of measures, integrals and norms -/

/-- The image of Lebesgue measure on `S⁻¹ V` under `y ↦ S y` is `S^{-d}` times Lebesgue measure
on `V`. -/
theorem map_restrict_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d)) :
    (volume.restrict ((S • ·) ⁻¹' V)).map (S • ·) =
      ENNReal.ofReal (S ^ d)⁻¹ • volume.restrict V := by
  have e := (measurableEmbedding_const_smul₀ (α := Vec d) hS.ne')
  rw [← e.restrict_map, Measure.map_addHaar_smul _ hS.ne', Module.finrank_fin_fun,
    abs_of_pos (inv_pos.2 (pow_pos hS d)), Measure.restrict_smul]

/-- `∫⁻_{S⁻¹ V} H(S y) dy = S^{-d} ∫⁻_V H`. -/
theorem lintegral_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d)) (H : Vec d → ℝ≥0∞) :
    ∫⁻ y in (S • ·) ⁻¹' V, H (S • y) = ENNReal.ofReal (S ^ d)⁻¹ * ∫⁻ y in V, H y := by
  rw [← (measurableEmbedding_const_smul₀ (α := Vec d) hS.ne').lintegral_map,
    map_restrict_preimage_smul hS, lintegral_smul_measure, smul_eq_mul]

/-- `∫_{S⁻¹ V} F(S y) dy = S^{-d} ∫_V F`. -/
theorem integral_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d)) (F : Vec d → ℝ) :
    ∫ y in (S • ·) ⁻¹' V, F (S • y) = (S ^ d)⁻¹ * ∫ y in V, F y := by
  rw [← (measurableEmbedding_const_smul₀ (α := Vec d) hS.ne').integral_map,
    map_restrict_preimage_smul hS, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hS.le d))]

/-- `‖k f(S ·)‖_{L^q(S⁻¹ V)} = |k| S^{-d/q} ‖f‖_{L^q(V)}`. -/
theorem eLpNorm_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d)) (f : Vec d → ℝ)
    (k : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun y => k * f (S • y)) q (volume.restrict ((S • ·) ⁻¹' V)) =
      ENNReal.ofReal (|k| * S ^ (-((d : ℝ) / q.toReal))) * eLpNorm f q (volume.restrict V) := by
  have e := measurableEmbedding_const_smul₀ (α := Vec d) hS.ne'
  have h1 : (fun y => k * f (S • y)) = k • (f ∘ (S • ·)) := rfl
  rw [h1, eLpNorm_const_smul, ← e.eLpNorm_map_measure, map_restrict_preimage_smul hS,
    eLpNorm_smul_measure_of_ne_zero (by simpa using pow_pos hS d), smul_eq_mul, ← mul_assoc,
    Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg k), one_div, ENNReal.toReal_inv, Real.inv_rpow
      (pow_nonneg hS.le d), ← Real.rpow_natCast, ← Real.rpow_mul hS.le, Real.rpow_neg hS.le,
      div_eq_mul_inv]

/-- The essential supremum on `S⁻¹ V × S⁻¹ V` of `F(S ·, S ·)` is that of `F` on `V × V`. -/
theorem essSup_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d))
    (F : Vec d × Vec d → ℝ≥0∞) :
    essSup (fun z : Vec d × Vec d => F (S • z.1, S • z.2))
        ((volume.restrict ((S • ·) ⁻¹' V)).prod (volume.restrict ((S • ·) ⁻¹' V))) =
      essSup F ((volume.restrict V).prod (volume.restrict V)) := by
  let e := MeasurableEquiv.smul₀ (α := Vec d) S hS.ne'
  have hc : ENNReal.ofReal (S ^ d)⁻¹ ≠ 0 := by simpa using pow_pos hS d
  have h := Measure.map_prod_map (volume.restrict ((S • ·) ⁻¹' V))
    (volume.restrict ((S • ·) ⁻¹' V)) e.measurable e.measurable
  have hm : (volume.restrict ((S • ·) ⁻¹' V)).map e =
      ENNReal.ofReal (S ^ d)⁻¹ • volume.restrict V := map_restrict_preimage_smul hS V
  rw [hm, Measure.prod_smul_left, Measure.prod_smul_right] at h
  refine ((e.prodCongr e).measurableEmbedding.essSup_map_measure (g := F)).symm.trans ?_
  change essSup F (Measure.map (Prod.map e e) _) = _
  rw [← h, essSup_ennreal_smul_measure hc, essSup_ennreal_smul_measure hc]

/-- `|x − y| = S⁻¹ |S x − S y|` for `S > 0`. -/
theorem euclideanNorm_sub_eq_inv_mul {S : ℝ} (hS : 0 < S) (x y : Vec d) :
    euclideanNorm (x - y) = S⁻¹ * euclideanNorm (S • x - S • y) := by
  rw [← smul_sub, euclideanNorm_smul_abs, abs_of_pos hS, inv_mul_cancel_left₀ hS.ne']

/-- **The fractional seminorm (B.2) under dilation**:
`[k f(S ·)]_{W^{θ,q}(S⁻¹ V)} = |k| S^θ S^{-d/q} [f]_{W^{θ,q}(V)}` (`d/q = 0` at `q = ∞`). -/
theorem fractionalSeminormOn_preimage_smul {S : ℝ} (hS : 0 < S) (V : Set (Vec d))
    (f : Vec d → ℝ) (k θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    fractionalSeminormOn θ q ((S • ·) ⁻¹' V) (fun y => k * f (S • y)) =
      ENNReal.ofReal (|k| * S ^ θ * S ^ (-((d : ℝ) / q.toReal))) *
        fractionalSeminormOn θ q V f := by
  have hS0 : 0 ≤ S⁻¹ := inv_nonneg.2 hS.le
  have hnn : ∀ x : Vec d, 0 ≤ euclideanNorm x := fun x => Real.sqrt_nonneg _
  by_cases hqt : q = ⊤
  · set F : Vec d × Vec d → ℝ≥0∞ := fun w =>
      ENNReal.ofReal (|f w.1 - f w.2| / euclideanNorm (w.1 - w.2) ^ θ) with hF
    have key : ∀ z : Vec d × Vec d,
        ENNReal.ofReal (|k * f (S • z.1) - k * f (S • z.2)| / euclideanNorm (z.1 - z.2) ^ θ) =
          ENNReal.ofReal (|k| * S ^ θ) * F (S • z.1, S • z.2) := by
      intro z
      simp only [hF]
      rw [euclideanNorm_sub_eq_inv_mul hS, Real.mul_rpow hS0 (hnn _), ← mul_sub,
        abs_mul, ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hS.le]
      congr 1
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    simp only [fractionalSeminormOn, hqt, ↓reduceIte, key]
    rw [ENNReal.essSup_const_mul, essSup_preimage_smul hS V F]
    simp [hF]
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq hqt
    simp only [fractionalSeminormOn, hqt, ↓reduceIte]
    set r := q.toReal
    set G : Vec d → Vec d → ℝ≥0∞ := fun a b =>
      ENNReal.ofReal (|f a - f b| ^ r / euclideanNorm (a - b) ^ ((d : ℝ) + θ * r)) with hG
    have key : ∀ x y : Vec d,
        ENNReal.ofReal (|k * f (S • x) - k * f (S • y)| ^ r /
            euclideanNorm (x - y) ^ ((d : ℝ) + θ * r)) =
          ENNReal.ofReal (|k| ^ r * S ^ ((d : ℝ) + θ * r)) * G (S • x) (S • y) := by
      intro x y
      simp only [hG]
      rw [euclideanNorm_sub_eq_inv_mul hS, Real.mul_rpow hS0 (hnn _), ← mul_sub,
        abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hS.le]
      congr 1
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have outer := lintegral_preimage_smul hS V (fun a => ∫⁻ y in V, G a y)
    simp only [key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      fun x => lintegral_preimage_smul hS V (G (S • x)), outer]
    rw [show ∀ a b c e : ℝ≥0∞, a * (b * (c * (c * e))) = (b * c * c) * (a * e) by
      intros; ring, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul
        (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 2
    have hSd : (S ^ d : ℝ) ≠ 0 := pow_ne_zero _ hS.ne'
    have h1 : |k| ^ r * S ^ ((d : ℝ) + θ * r) * (S ^ d)⁻¹ * (S ^ d)⁻¹ =
        (|k| * S ^ θ * S ^ (-((d : ℝ) / r))) ^ r := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul hS.le, ← Real.rpow_mul hS.le, Real.rpow_add hS,
        Real.rpow_natCast, neg_mul, div_mul_cancel₀ _ hr.ne', Real.rpow_neg hS.le,
        Real.rpow_natCast]
      field_simp
    rw [h1, one_div, Real.rpow_rpow_inv (by positivity) hr.ne']

/-! ## Derivatives, tests and the test norm under dilation -/

/-- The classical derivatives of a smooth function are smooth. -/
private theorem contDiff_listDerivative_aux {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (l : List (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (listDerivative l g) := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact ((contDiff_infty_iff_fderiv.mp ih).2).clm_apply contDiff_const

/-- `∂_l (k g(S ·)) = k S^{|l|} (∂_l g)(S ·)` for a smooth `g`. -/
theorem listDerivative_const_mul_comp_smul {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (k S : ℝ) (l : List (Fin d)) :
    listDerivative l (fun y => k * g (S • y)) =
      fun y => k * S ^ l.length * listDerivative l g (S • y) := by
  induction l with
  | nil => funext y; simp [listDerivative]
  | cons i l ih =>
    funext y
    change coordinateDerivative i (listDerivative l (fun y => k * g (S • y))) y =
      k * S ^ (l.length + 1) * coordinateDerivative i (listDerivative l g) (S • y)
    rw [ih, TwoScale.coordinateDerivative_const_mul_comp_smul
      ((contDiff_listDerivative_aux hg l).differentiable (by simp)), pow_succ]
    ring

/-- A test `g` of `V` gives the test `k g(S ·)` of `S⁻¹ V`. -/
theorem isSpatialTest_const_mul_comp_smul {S : ℝ} (hS : 0 < S) {V : Set (Vec d)}
    {g : Vec d → ℝ} (hg : IsSpatialTest V g) (k : ℝ) :
    IsSpatialTest ((S • ·) ⁻¹' V) (fun y => k * g (S • y)) := by
  let e : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero S hS.ne'
  refine ⟨contDiff_const.mul (hg.1.comp (contDiff_const_smul S)), ?_, ?_⟩
  · exact (hg.2.1.comp_homeomorph e).mul_left
  · exact (tsupport_mul_subset_right (f := fun _ => k)).trans
      ((tsupport_comp_eq_preimage g e).subset.trans (preimage_mono hg.2.2))

/-- **The test norm under dilation**: if `S^s ≤ M` for `s ∈ [0, α]`, then
`‖k g(S ·)‖_{W^{α,q}(S⁻¹ V)} ≤ |k| M S^{-d/q} ‖g‖_{W^{α,q}(V)}`. -/
theorem sobolevTestNormOn_const_mul_comp_smul_le {α : ℝ} (hα : 0 ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0)
    {S M : ℝ} (hS : 0 < S) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ α → S ^ s ≤ M) (V : Set (Vec d))
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℝ) :
    sobolevTestNormOn α q ((S • ·) ⁻¹' V) (fun y => k * g (S • y)) ≤
      ENNReal.ofReal (|k| * M * S ^ (-((d : ℝ) / q.toReal))) * sobolevTestNormOn α q V g := by
  have hwkp : wkpNorm ((S • ·) ⁻¹' V) q ⌊α⌋₊
      (fun l => listDerivative l (fun y => k * g (S • y))) ≤
      ENNReal.ofReal (|k| * M * S ^ (-((d : ℝ) / q.toReal))) *
        wkpNorm V q ⌊α⌋₊ (fun l => listDerivative l g) := by
    rw [wkpNorm, wkpNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [listDerivative_const_mul_comp_smul hg, eLpNorm_preimage_smul hS]
    gcongr
    rw [List.length_ofFn, abs_mul, abs_of_pos (pow_pos hS j)]
    have hj' : (j : ℝ) ≤ α :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans (Nat.floor_le hα)
    have := hM j (Nat.cast_nonneg j) hj'
    rw [Real.rpow_natCast] at this
    gcongr
  unfold sobolevTestNormOn
  split_ifs with h
  · exact hwkp
  rw [fractionalSobolevNormOn, fractionalSobolevNormOn, mul_add]
  refine add_le_add hwkp ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [listDerivative_const_mul_comp_smul hg, fractionalSeminormOn_preimage_smul hS V _ _ _ hq,
    List.length_ofFn, abs_mul, abs_of_pos (pow_pos hS _), mul_assoc |k|, ← Real.rpow_natCast,
    ← Real.rpow_add hS, add_sub_cancel]
  gcongr
  exact hM α hα le_rfl

/-! ## The scaling law -/

/-- `S⁻¹ B_r = B_{r/S}` for `S > 0`. -/
theorem originBall_preimage_smul {S : ℝ} (hS : 0 < S) (r : ℝ) :
    (S • ·) ⁻¹' originBall d r = originBall d (r / S) := by
  ext y
  simp only [mem_preimage, originBall, mem_ofPred_eq, euclideanNorm_smul_abs, abs_of_pos hS]
  rw [lt_div_iff₀ hS, mul_comm]

/-- `1/p + 1/p' = 1` in the real exponents, `1 ≤ p ≤ ∞` (`1/∞ = 0`). -/
theorem inv_toReal_add_inv_toReal_conjExponent {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p.toReal⁻¹ + p.conjExponent.toReal⁻¹ = 1 := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have h := ENNReal.HolderConjugate.inv_add_inv_eq_one p p.conjExponent
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0)
    (ENNReal.inv_ne_top.2 hq0), h, ENNReal.toReal_one]

/-- **Scaling from `B₁` to `B_R`** of the norm (B.4), `R ≥ 1`, `u_R = u(R ·)`:
`R^{d/p} ‖u_R‖_{W^{-α,p}(B₁)} ≤ ‖u‖_{W^{-α,p}(B_R)} ≤ R^{α + d/p} ‖u_R‖_{W^{-α,p}(B₁)}`. -/
theorem negativeSobolevNormOnFun_scaling : negativeSobolevNormOnFun_scaling_statement d := by
  intro α hα p hp R hR u
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hq0 : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hpq : (d : ℝ) / p.toReal = d - d / p.conjExponent.toReal := by
    have h := inv_toReal_add_inv_toReal_conjExponent hp
    calc (d : ℝ) / p.toReal = d * (1 - p.conjExponent.toReal⁻¹) := by rw [← h]; ring
      _ = _ := by ring
  have hB1 : (R • ·) ⁻¹' originBall d R = originBall d 1 := by
    rw [originBall_preimage_smul hR0, div_self hR0.ne']
  have hBR : (R⁻¹ • ·) ⁻¹' originBall d 1 = originBall d R := by
    rw [originBall_preimage_smul (inv_pos.2 hR0), one_div, inv_inv]
  have hpair : ∀ F : Vec d → ℝ,
      ∫ x in originBall d R, F x = R ^ d * ∫ y in originBall d 1, F (R • y) := by
    intro F
    rw [← hB1, integral_preimage_smul hR0, mul_inv_cancel_left₀ (pow_ne_zero d hR0.ne')]
  set x := (d : ℝ) / p.conjExponent.toReal
  unfold negativeSobolevNormOnFun
  constructor
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun g => ?_
    have hk : 0 < R ^ (-x) := Real.rpow_pos_of_pos hR0 _
    have htest := isSpatialTest_const_mul_comp_smul (inv_pos.2 hR0) g.2.1 (R ^ (-x))
    rw [hBR] at htest
    have hnorm := sobolevTestNormOn_const_mul_comp_smul_le hα.le hq0 (inv_pos.2 hR0) (M := 1)
      (fun s hs _ => Real.rpow_le_one (inv_nonneg.2 hR0.le) (inv_le_one_of_one_le₀ hR) hs)
      (originBall d 1) g.2.1.1 (R ^ (-x))
    have hfac : |R ^ (-x)| * 1 * R⁻¹ ^ (-x) = 1 := by
      rw [abs_of_pos hk, mul_one, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hR0 x).ne']
    rw [hBR, hfac, ENNReal.ofReal_one, one_mul] at hnorm
    refine le_trans (le_of_eq ?_) (le_iSup_of_le ⟨_, htest, hnorm.trans g.2.2⟩ le_rfl)
    rw [hpair, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [inv_smul_smul₀ hR0.ne', mul_left_comm _ (R ^ (-x))]
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hR0 d), abs_of_pos hk, hpq,
      Real.rpow_sub hR0, Real.rpow_natCast, Real.rpow_neg hR0.le]
    ring
  · refine iSup_le fun g => ?_
    have hκ : 0 < R ^ α * R ^ (-x) := by positivity
    have htest := isSpatialTest_const_mul_comp_smul hR0 g.2.1 (R ^ α * R ^ (-x))⁻¹
    rw [hB1] at htest
    have hnorm := sobolevTestNormOn_const_mul_comp_smul_le hα.le hq0 hR0 (M := R ^ α)
      (fun s _ hs => Real.rpow_le_rpow_of_exponent_le hR hs) (originBall d R) g.2.1.1
      (R ^ α * R ^ (-x))⁻¹
    have hfac : |(R ^ α * R ^ (-x))⁻¹| * R ^ α * R ^ (-x) = 1 := by
      rw [abs_of_pos (inv_pos.2 hκ), mul_assoc, inv_mul_cancel₀ hκ.ne']
    rw [hB1, hfac, ENNReal.ofReal_one, one_mul] at hnorm
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_iSup_of_le ⟨_, htest,
      hnorm.trans g.2.2⟩ le_rfl) _)
    rw [hpair, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [mul_left_comm _ (R ^ α * R ^ (-x))⁻¹]
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hR0 d),
      abs_of_pos (inv_pos.2 hκ), hpq, Real.rpow_add hR0, Real.rpow_sub hR0, Real.rpow_natCast,
      Real.rpow_neg hR0.le]
    have h1 : 0 < R ^ x := Real.rpow_pos_of_pos hR0 x
    have h2 : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
    field_simp

end QSH
