import QuantitativeStochasticHomogenization.Ch05.Sec02.Existence
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseDistribution
import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The `W^{α,∞}` norm of signed sums of rescaled bumps, (5.23)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.2, proof of Lemma 5.16. For a test `f` supported in `B_{1/2}`, `ε ∈ (0, 1]` and centers
`z` at mutual distance at least `ε`, the rescaled bumps `f_{ε,z} = ε^{d/2} f(ε⁻¹(· - z))` have
disjoint supports, and (5.23) holds:
`‖∑_z s_z f_{ε,z}‖_{W^{α,∞}} ≤ C ε^{d/2-α}` for all `|s_z| ≤ 1`, with `C` depending on `f` and `α`.

Defined here: `smoothSobolevInftyNorm`, the unnormalized `W^{α,∞}` norm (B.3) of a smooth
compactly supported test (the `p = ∞` twin of `smoothSobolevOneNorm`), and the rescaled bump
`scaledNoiseTest`.

Proof of (5.23) (`exists_smoothSobolevInftyNorm_sum_scaledNoiseTest_le`): a derivative `∂^w` of
`f_{ε,z}` is `ε^{d/2-|w|} (∂^w f)(ε⁻¹(· - z))` (`coe_foldrLineDeriv_scaledNoiseTest`). At each
point at most one bump is nonzero, which gives the sup bound; a difference `g(x) - g(y)` involves
at most two bumps, each bounded by `min(2M, L ε⁻¹|x - y|) ≤ (2M)^{1-β} (L ε⁻¹|x - y|)^β`, which
gives the Hölder bound `2 (2M)^{1-β} L^β ε^{d/2-m-β}`, where `M` bounds `∂^w f` and `L` is its
Lipschitz constant.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- The unnormalized `W^{α,∞}(ℝ^d)` norm (B.3) of a smooth compactly supported test: with
`α = m + β`, `m = ⌊α⌋`, the sum of `‖∂^w f‖_{L^∞}` over `|w| ≤ m` and, if `β ≠ 0`, of the Hölder
seminorms `[∂^w f]_{W^{β,∞}}` (`fractionalSeminormOn` at `p = ⊤`) over `|w| = m`. It is the
`p = ∞` twin of `smoothSobolevOneNorm`. -/
def smoothSobolevInftyNorm (α : ℝ≥0) (f : NoiseTest d) : ℝ≥0∞ :=
  let m := Nat.floor (α : ℝ)
  let β := (α : ℝ) - m
  (∑ w : Fin d → Fin (m + 1),
    if (∑ j, (w j).val) ≤ m then eLpNorm (multiIndexDerivative w f) ⊤ volume else 0) +
  if β = 0 then 0 else
    ∑ w : Fin d → Fin (m + 1),
      if (∑ j, (w j).val) = m then
        fractionalSeminormOn β ⊤ Set.univ (multiIndexDerivative w f) else 0

/-! ### Elementary bounds -/

/-- `min(p, q) ≤ p^{1-β} q^β` for `p, q ≥ 0` and `β ∈ [0, 1]`. -/
theorem min_le_rpow_mul_rpow {p q β : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    min p q ≤ p ^ (1 - β) * q ^ β := by
  have h1 : (1 - β) + β ≠ 0 := by norm_num
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    calc p = p ^ (1 - β) * p ^ β := by rw [← Real.rpow_add' hp h1]; simp
      _ ≤ p ^ (1 - β) * q ^ β := by gcongr
  · rw [min_eq_right h]
    calc q = q ^ (1 - β) * q ^ β := by rw [← Real.rpow_add' hq h1]; simp
      _ ≤ p ^ (1 - β) * q ^ β := by gcongr

/-- A finite sum with at most `k` nonzero terms, each bounded by `B`, is bounded by `k B`. -/
theorem abs_sum_le_of_card_filter_le {ι : Type*} [Fintype ι] (a : ι → ℝ) {B : ℝ} {k : ℕ}
    (hB : ∀ i, |a i| ≤ B) (hk : (Finset.univ.filter fun i => a i ≠ 0).card ≤ k) (hB0 : 0 ≤ B) :
    |∑ i, a i| ≤ k * B := by
  rw [← Finset.sum_filter_ne_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => hB i).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB0

/-! ### Rescaled bumps -/

/-- The affine map `x ↦ ε⁻¹(x - z)` as a homeomorphism, for `ε ≠ 0`. -/
def scaleHomeomorph {ε : ℝ} (hε : ε ≠ 0) (z : Vec d) : Vec d ≃ₜ Vec d :=
  (Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε))

/-- **The rescaled bump** `f_{ε,z} = ε^{d/2} f(ε⁻¹(· - z))` of the proof of Lemma 5.16. -/
def scaledNoiseTest (f : NoiseTest d) {ε : ℝ} (hε : ε ≠ 0) (z : Vec d) : NoiseTest d where
  toFun x := ε ^ ((d : ℝ) / 2) * f (ε⁻¹ • (x - z))
  contDiff' := contDiff_const.mul (f.contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul ε⁻¹))
  hasCompactSupport' :=
    (f.hasCompactSupport.comp_homeomorph (scaleHomeomorph hε z)).mul_left
      (f := fun _ : Vec d => ε ^ ((d : ℝ) / 2))
  tsupport_subset' := by simp

theorem scaledNoiseTest_apply (f : NoiseTest d) {ε : ℝ} (hε : ε ≠ 0) (z x : Vec d) :
    scaledNoiseTest f hε z x = ε ^ ((d : ℝ) / 2) * f (ε⁻¹ • (x - z)) := rfl

/-- The chain rule for `x ↦ c g(ε⁻¹(x - z))` along a coordinate. -/
theorem pderiv_const_mul_comp_scale (i : Fin d) {g : Vec d → ℝ} (hg : Differentiable ℝ g)
    (c ε : ℝ) (z : Vec d) :
    pderiv i (fun x => c * g (ε⁻¹ • (x - z))) = fun x => c * ε⁻¹ * pderiv i g (ε⁻¹ • (x - z)) := by
  funext x
  have hA : HasFDerivAt (fun x : Vec d => ε⁻¹ • (x - z))
      (ε⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul ε⁻¹
  have h : HasFDerivAt (fun x => c * g (ε⁻¹ • (x - z)))
      (c • ((fderiv ℝ g (ε⁻¹ • (x - z))).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Vec d)))) x :=
    ((hg (ε⁻¹ • (x - z))).hasFDerivAt.comp x hA).const_mul c
  unfold pderiv
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- Iterated coordinate derivatives of `x ↦ c f(ε⁻¹(x - z))`. -/
theorem foldr_pderiv_const_mul_comp_scale (f : NoiseTest d) (c ε : ℝ) (z : Vec d)
    (l : List (Fin d)) :
    l.foldr pderiv (fun x => c * f (ε⁻¹ • (x - z))) =
      fun x => c * ε⁻¹ ^ l.length * foldrLineDeriv l f (ε⁻¹ • (x - z)) := by
  induction l with
  | nil =>
    funext x
    simp only [List.foldr_nil, List.length_nil, pow_zero, mul_one]
    rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih, pderiv_const_mul_comp_scale i
      ((foldrLineDeriv l f).contDiff.differentiable (by simp))]
    funext x
    have h : pderiv i ⇑(foldrLineDeriv l f) = ⇑(foldrLineDeriv (i :: l) f) := by
      rw [coe_foldrLineDeriv, coe_foldrLineDeriv, List.foldr_cons]
    rw [h, List.length_cons, pow_succ]
    ring

theorem coe_foldrLineDeriv_scaledNoiseTest (f : NoiseTest d) {ε : ℝ} (hε : ε ≠ 0) (z : Vec d)
    (l : List (Fin d)) :
    ⇑(foldrLineDeriv l (scaledNoiseTest f hε z)) =
      fun x => ε ^ ((d : ℝ) / 2) * ε⁻¹ ^ l.length * foldrLineDeriv l f (ε⁻¹ • (x - z)) := by
  rw [coe_foldrLineDeriv]
  exact foldr_pderiv_const_mul_comp_scale f (ε ^ ((d : ℝ) / 2)) ε z l

theorem length_multiIndexList {m : ℕ} (w : Fin d → Fin (m + 1)) :
    (multiIndexList w).length = ∑ j, (w j).val := by
  simp [multiIndexList, List.length_flatMap, Fin.sum_univ_def]

/-- A point where `∂^w f(ε⁻¹(x - z)) ≠ 0` lies within `ε/2` of `z`, if `f` is supported in
`B_{1/2}`. -/
theorem euclideanNorm_sub_lt_of_foldrLineDeriv_ne_zero {f : NoiseTest d}
    (hf : tsupport (f : Vec d → ℝ) ⊆ ball 0 (1 / 2)) (l : List (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {x z : Vec d} (h : foldrLineDeriv l f (ε⁻¹ • (x - z)) ≠ 0) :
    euclideanNorm (x - z) < ε / 2 := by
  have hmem := hf (tsupport_foldrLineDeriv_subset l f (subset_tsupport _ h))
  change euclideanNorm (ε⁻¹ • (x - z) - 0) < 1 / 2 at hmem
  rw [sub_zero, euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hε)] at hmem
  rw [inv_mul_lt_iff₀ hε] at hmem
  linarith

/-- At most one of the bumps `∂^w f(ε⁻¹(· - z_i))` is nonzero at a point, for centers at mutual
distance at least `ε`. -/
theorem card_filter_foldrLineDeriv_ne_zero_le_one {ι : Type*} [Fintype ι] {f : NoiseTest d}
    (hf : tsupport (f : Vec d → ℝ) ⊆ ball 0 (1 / 2)) (l : List (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {z : ι → Vec d} (hz : ∀ i j, i ≠ j → ε ≤ euclideanNorm (z i - z j)) (x : Vec d)
    (a : ι → ℝ) (ha : ∀ i, a i ≠ 0 → foldrLineDeriv l f (ε⁻¹ • (x - z i)) ≠ 0) :
    (Finset.univ.filter fun i => a i ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  by_contra hij
  have h1 := euclideanNorm_sub_lt_of_foldrLineDeriv_ne_zero hf l hε
    (ha i (Finset.mem_filter.1 hi).2)
  have h2 := euclideanNorm_sub_lt_of_foldrLineDeriv_ne_zero hf l hε
    (ha j (Finset.mem_filter.1 hj).2)
  have h3 := euclideanNorm_sub_le_add (z i) x (z j)
  have h4 : euclideanNorm (z i - x) = euclideanNorm (x - z i) := by
    rw [← neg_sub, euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp, WithLp.toLp_neg,
      norm_neg]
  have := hz i j hij
  linarith

/-! ### The bound (5.23) -/

theorem testFunction_sum_apply {ι : Type*} (s : Finset ι) (g : ι → NoiseTest d) (x : Vec d) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- `∂^w f` is bounded and Lipschitz (for the sup norm). -/
theorem exists_bound_lipschitz_foldrLineDeriv (f : NoiseTest d) (l : List (Fin d)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x, |foldrLineDeriv l f x| ≤ M) ∧
      ∀ x y, |foldrLineDeriv l f x - foldrLineDeriv l f y| ≤ L * ‖x - y‖ := by
  set G := foldrLineDeriv l f
  obtain ⟨M, hM⟩ := G.hasCompactSupport.exists_bound_of_continuous G.contDiff.continuous
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport G.hasCompactSupport G.contDiff
    (by simp)
  refine ⟨max M 0, K, le_max_right _ _, K.2, fun x => (hM x).trans (le_max_left _ _),
    fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at h

/-- `ε^{d/2} ε^{-n} = ε^{d/2-n}`. -/
theorem rpow_half_mul_inv_pow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ε ^ ((d : ℝ) / 2) * ε⁻¹ ^ n = ε ^ ((d : ℝ) / 2 - n) := by
  rw [Real.rpow_sub hε, Real.rpow_natCast, inv_pow]
  ring

/-- **(5.23)**: for a test `f` supported in `B_{1/2}` and `α ≥ 0` there is `C` such that, for
`ε ∈ (0, 1]`, centers `z_i` at mutual distance at least `ε` and coefficients `|s_i| ≤ 1`,
`‖∑_i s_i f_{ε,z_i}‖_{W^{α,∞}} ≤ C ε^{d/2-α}`. -/
theorem exists_smoothSobolevInftyNorm_sum_scaledNoiseTest_le (α : ℝ≥0) (f : NoiseTest d)
    (hf : tsupport (f : Vec d → ℝ) ⊆ ball 0 (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (z : ι → Vec d) (s : ι → ℝ) {ε : ℝ}
      (hε : 0 < ε), ε ≤ 1 → (∀ i, |s i| ≤ 1) → (∀ i j, i ≠ j → ε ≤ euclideanNorm (z i - z j)) →
      smoothSobolevInftyNorm α (∑ i, s i • scaledNoiseTest f hε.ne' (z i)) ≤
        ENNReal.ofReal (C * ε ^ ((d : ℝ) / 2 - α)) := by
  set m := Nat.floor (α : ℝ) with hm
  set β := (α : ℝ) - m with hβ
  have hβ0 : 0 ≤ β := sub_nonneg.2 (Nat.floor_le α.2)
  have hβ1 : β ≤ 1 := by
    have := Nat.lt_floor_add_one (α : ℝ)
    rw [hβ]
    linarith
  choose M L hM hL hMb hLb using fun w : Fin d → Fin (m + 1) =>
    exists_bound_lipschitz_foldrLineDeriv f (multiIndexList w)
  have hH : ∀ w, 0 ≤ 2 * ((2 * M w) ^ (1 - β) * L w ^ β) := fun w =>
    mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (by linarith [hM w]) _)
      (Real.rpow_nonneg (hL w) _))
  refine ⟨∑ w, M w + ∑ w, 2 * ((2 * M w) ^ (1 - β) * L w ^ β),
    add_nonneg (Finset.sum_nonneg fun w _ => hM w) (Finset.sum_nonneg fun w _ => hH w), ?_⟩
  intro ι _ z s ε hε hε1 hs hz
  set F := ∑ i, s i • scaledNoiseTest f hε.ne' (z i)
  set γ := (d : ℝ) / 2 - α
  have hγ : 0 ≤ ε ^ γ := Real.rpow_nonneg hε.le _
  set G := fun w : Fin d → Fin (m + 1) => foldrLineDeriv (multiIndexList w) f
  set c := fun w : Fin d → Fin (m + 1) => ε ^ ((d : ℝ) / 2) * ε⁻¹ ^ (∑ j, (w j).val)
  have hc : ∀ w, 0 ≤ c w := fun w => mul_nonneg (Real.rpow_nonneg hε.le _)
    (pow_nonneg (inv_nonneg.2 hε.le) _)
  have hD : ∀ w x, multiIndexDerivative w F x = ∑ i, s i * (c w * G w (ε⁻¹ • (x - z i))) := by
    intro w x
    rw [multiIndexDerivative_eq_foldrLineDeriv, map_sum, testFunction_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change s i * _ = _
    rw [coe_foldrLineDeriv_scaledNoiseTest, length_multiIndexList]
  have hcard : ∀ w x (a : ι → ℝ), (∀ i, a i ≠ 0 → G w (ε⁻¹ • (x - z i)) ≠ 0) →
      (Finset.univ.filter fun i => a i ≠ 0).card ≤ 1 :=
    fun w x a ha => card_filter_foldrLineDeriv_ne_zero_le_one hf _ hε hz x a ha
  -- the derivative terms
  have hA : ∀ w, (∑ j, (w j).val) ≤ m →
      eLpNorm (multiIndexDerivative w F) ⊤ volume ≤ ENNReal.ofReal (M w * ε ^ γ) := by
    intro w hw
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, hD]
    have hcw : c w ≤ ε ^ γ := by
      simp only [c]
      rw [rpow_half_mul_inv_pow hε]
      refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
      have h1 : ((∑ j, (w j).val : ℕ) : ℝ) ≤ m := by exact_mod_cast hw
      have h2 : (m : ℝ) ≤ α := Nat.floor_le α.2
      simp only [γ]
      linarith
    have hb : ∀ i, |s i * (c w * G w (ε⁻¹ • (x - z i)))| ≤ c w * M w := by
      intro i
      rw [abs_mul, abs_mul, abs_of_nonneg (hc w)]
      calc |s i| * (c w * |G w (ε⁻¹ • (x - z i))|) ≤ 1 * (c w * M w) := by
            gcongr
            · exact hs i
            · exact hMb w _
        _ = c w * M w := one_mul _
    have h := abs_sum_le_of_card_filter_le _ hb (hcard w x _ fun i hi h0 => hi (by
      rw [h0, mul_zero, mul_zero])) (mul_nonneg (hc w) (hM w))
    calc |∑ i, s i * (c w * G w (ε⁻¹ • (x - z i)))| ≤ ((1 : ℕ) : ℝ) * (c w * M w) := h
      _ ≤ M w * ε ^ γ := by
          rw [Nat.cast_one, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hcw (hM w)
    all_goals
      rw [multiIndexDerivative_eq_foldrLineDeriv]
      exact (foldrLineDeriv _ F).contDiff.continuous.aestronglyMeasurable
  -- the Hölder terms
  have hB : β ≠ 0 → ∀ w, (∑ j, (w j).val) = m →
      fractionalSeminormOn β ⊤ Set.univ (multiIndexDerivative w F) ≤
        ENNReal.ofReal (2 * ((2 * M w) ^ (1 - β) * L w ^ β) * ε ^ γ) := by
    intro hβne w hw
    unfold fractionalSeminormOn
    simp only [↓reduceIte]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun q => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    set x := q.1
    set y := q.2
    set e := euclideanNorm (x - y)
    have he0 : 0 ≤ e := by
      simp only [e]
      rw [euclideanNorm_eq_norm_toLp]
      exact norm_nonneg _
    set K := 2 * ((2 * M w) ^ (1 - β) * L w ^ β) * ε ^ γ
    have hK : 0 ≤ K := mul_nonneg (hH w) hγ
    rcases he0.eq_or_lt with he | he
    · rw [← he, Real.zero_rpow hβne, div_zero]
      exact hK
    rw [div_le_iff₀ (Real.rpow_pos_of_pos he _), hD, hD, ← Finset.sum_sub_distrib]
    set H := (2 * M w) ^ (1 - β) * (L w * (ε⁻¹ * e)) ^ β
    have hterm : ∀ i, |G w (ε⁻¹ • (x - z i)) - G w (ε⁻¹ • (y - z i))| ≤ H := by
      intro i
      have hdist : ‖ε⁻¹ • (x - z i) - ε⁻¹ • (y - z i)‖ ≤ ε⁻¹ * e := by
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hε)]
        exact mul_le_mul_of_nonneg_left (pi_norm_le_euclideanNorm _) (inv_nonneg.2 hε.le)
      have h2M : |G w (ε⁻¹ • (x - z i)) - G w (ε⁻¹ • (y - z i))| ≤ 2 * M w := by
        have := abs_sub (G w (ε⁻¹ • (x - z i))) (G w (ε⁻¹ • (y - z i)))
        linarith [hMb w (ε⁻¹ • (x - z i)), hMb w (ε⁻¹ • (y - z i))]
      have hLip : |G w (ε⁻¹ • (x - z i)) - G w (ε⁻¹ • (y - z i))| ≤ L w * (ε⁻¹ * e) :=
        (hLb w _ _).trans (mul_le_mul_of_nonneg_left hdist (hL w))
      calc _ ≤ min (2 * M w) (L w * (ε⁻¹ * e)) := le_min h2M hLip
        _ ≤ H := min_le_rpow_mul_rpow (by linarith [hM w])
            (mul_nonneg (hL w) (mul_nonneg (inv_nonneg.2 hε.le) he0)) hβ0 hβ1
    have hH0 : 0 ≤ H := mul_nonneg (Real.rpow_nonneg (by linarith [hM w]) _)
      (Real.rpow_nonneg (mul_nonneg (hL w) (mul_nonneg (inv_nonneg.2 hε.le) he0)) _)
    have hb : ∀ i, |s i * (c w * G w (ε⁻¹ • (x - z i))) - s i * (c w * G w (ε⁻¹ • (y - z i)))|
        ≤ c w * H := by
      intro i
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hc w)]
      calc |s i| * (c w * |G w (ε⁻¹ • (x - z i)) - G w (ε⁻¹ • (y - z i))|)
          ≤ 1 * (c w * H) := by
            gcongr
            · exact hs i
            · exact hterm i
        _ = c w * H := one_mul _
    have hcard2 : (Finset.univ.filter fun i => s i * (c w * G w (ε⁻¹ • (x - z i))) -
        s i * (c w * G w (ε⁻¹ • (y - z i))) ≠ 0).card ≤ 2 := by
      classical
      refine (Finset.card_le_card (t := (Finset.univ.filter fun i =>
          s i * (c w * G w (ε⁻¹ • (x - z i))) ≠ 0) ∪ (Finset.univ.filter fun i =>
          s i * (c w * G w (ε⁻¹ • (y - z i))) ≠ 0)) ?_).trans ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        simp only [not_or, ne_eq, not_not] at h
        exact hi (by rw [h.1, h.2, sub_zero])
      · refine (Finset.card_union_le _ _).trans ?_
        have h1 := hcard w x (fun i => s i * (c w * G w (ε⁻¹ • (x - z i))))
          fun i hi h0 => hi (by rw [h0, mul_zero, mul_zero])
        have h2 := hcard w y (fun i => s i * (c w * G w (ε⁻¹ • (y - z i))))
          fun i hi h0 => hi (by rw [h0, mul_zero, mul_zero])
        omega
    have h := abs_sum_le_of_card_filter_le _ hb hcard2 (mul_nonneg (hc w) hH0)
    have hcH : c w * H = (2 * M w) ^ (1 - β) * L w ^ β * ε ^ γ * e ^ β := by
      have hcw : c w * ε⁻¹ ^ β = ε ^ γ := by
        simp only [c]
        rw [rpow_half_mul_inv_pow hε, hw, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le,
          ← Real.rpow_add hε]
        congr 1
        simp only [γ, hβ]
        ring
      simp only [H]
      rw [Real.mul_rpow (hL w) (mul_nonneg (inv_nonneg.2 hε.le) he0),
        Real.mul_rpow (inv_nonneg.2 hε.le) he0, ← hcw]
      ring
    calc |∑ i, (s i * (c w * G w (ε⁻¹ • (x - z i))) - s i * (c w * G w (ε⁻¹ • (y - z i))))|
        ≤ ((2 : ℕ) : ℝ) * (c w * H) := h
      _ = K * e ^ β := by
          rw [hcH]
          simp only [K]
          push_cast
          ring
  -- assembling the norm
  have hsumA : (∑ w : Fin d → Fin (m + 1),
      if (∑ j, (w j).val) ≤ m then eLpNorm (multiIndexDerivative w F) ⊤ volume else 0) ≤
      ENNReal.ofReal ((∑ w, M w) * ε ^ γ) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hM w) hγ]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · exact hA w hw
    · exact zero_le
  have hsumB : (if β = 0 then 0 else ∑ w : Fin d → Fin (m + 1),
      if (∑ j, (w j).val) = m then
        fractionalSeminormOn β ⊤ Set.univ (multiIndexDerivative w F) else 0) ≤
      ENNReal.ofReal ((∑ w, 2 * ((2 * M w) ^ (1 - β) * L w ^ β)) * ε ^ γ) := by
    split_ifs with hβz
    · exact zero_le
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hH w) hγ]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · exact hB hβz w hw
    · exact zero_le
  calc smoothSobolevInftyNorm α F
      = (∑ w : Fin d → Fin (m + 1),
          if (∑ j, (w j).val) ≤ m then eLpNorm (multiIndexDerivative w F) ⊤ volume else 0) +
        (if β = 0 then 0 else ∑ w : Fin d → Fin (m + 1),
          if (∑ j, (w j).val) = m then
            fractionalSeminormOn β ⊤ Set.univ (multiIndexDerivative w F) else 0) := rfl
    _ ≤ ENNReal.ofReal ((∑ w, M w) * ε ^ γ) +
        ENNReal.ofReal ((∑ w, 2 * ((2 * M w) ^ (1 - β) * L w ^ β)) * ε ^ γ) :=
      add_le_add hsumA hsumB
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg (Finset.sum_nonneg fun w _ => hM w) hγ)
        (mul_nonneg (Finset.sum_nonneg fun w _ => hH w) hγ), ← add_mul]

end QSH.WhiteNoise
