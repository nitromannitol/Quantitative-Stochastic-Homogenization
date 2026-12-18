import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Remark B.12: the folding extension `W^{α,p}(Q) → W^{α,p}(3Q)`

No printed proof (citation [96], not available); standard argument, reconstructed, not compared
with [96]. It serves the `α`-uniform part of Remark B.12.

Let `Q = cube 0 s` and `3Q = cube 0 (3s)`, `s > 0`. The fold `R₁` of `(−3s/2, 3s/2)` onto
`[−s/2, s/2]` is `R₁ t = t` (`|t| ≤ s/2`), `s − t` (`t > s/2`), `−s − t` (`t < −s/2`), and
`R x = (R₁ x_i)_i` (`foldPoint`). For `g` on `Q` the extension is `Eg = g ∘ R` on `3Q`.

* `R` is 1-Lipschitz: `|Rx − Ry| ≤ |x − y|` (`euclideanNorm_foldPoint_sub_le`).
* On each of the `3^d` open subcubes `Q_σ = T_σ⁻¹(Q)`, `σ : Fin d → Fin 3`, `R` coincides with the
  affine isometry `T_σ` (`foldPieceEquiv`), which preserves Lebesgue measure
  (`foldPoint_eq_foldPieceEquiv`, `euclideanNorm_foldPieceEquiv_sub`,
  `measurePreserving_foldPieceEquiv`); the subcubes are disjoint and fill `3Q` up to the null set of
  the hyperplanes `x_i = ±s/2`.
* Hence `∫_{3Q} G(Rx) dx = 3^d ∫_Q G` (`lintegral_comp_foldPoint`); in particular
  `‖Eg‖^p_{L^p(3Q)} = 3^d ‖g‖^p_{L^p(Q)}` (`eLpNorm_comp_foldPoint_rpow`).
* `J_{3Q}(Eg) ≤ 9^d J_Q(g)` for the double integral of (B.2), for every `α ≥ 0`
  (`lintegral_gagliardo_comp_foldPoint_le`): pointwise `|x − y| ≥ |Rx − Ry|`, then the change of
  variables twice. With the factor `1 − α`: `[Eg]^p_{W^{α,p}(3Q)} ≤ 9^d [g]^p_{W^{α,p}(Q)}`
  (`fractionalSeminormOn_comp_foldPoint_rpow_le`, the seminorm of Definition B.3), uniformly in `α`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ} {s : ℝ}

/-! ## The fold of one coordinate -/

/-- The fold `R₁`: `t` for `|t| ≤ s/2`, `s − t` for `t > s/2`, `−s − t` for `t < −s/2`. -/
def foldCoord (s t : ℝ) : ℝ := if t < -(s / 2) then -s - t else if t ≤ s / 2 then t else s - t

/-- The fold map `R(x) = (R₁(x_i))_i`. -/
def foldPoint (s : ℝ) (x : Vec d) : Vec d := fun i => foldCoord s (x i)

/-- The three affine pieces of the fold, `t`, `s − t` and `−s − t` (indices `0`, `1`, `2`). -/
def foldMap (s : ℝ) (k : Fin 3) (t : ℝ) : ℝ :=
  if k = 0 then t else if k = 1 then s - t else -s - t

/-- The index of the piece containing `t`. -/
def foldIndex (s t : ℝ) : Fin 3 := if t < -(s / 2) then 2 else if t < s / 2 then 0 else 1

theorem abs_foldCoord_sub_le (hs : 0 < s) (t t' : ℝ) :
    |foldCoord s t - foldCoord s t'| ≤ |t - t'| := by
  have h1 := le_abs_self (t - t')
  have h2 := neg_abs_le (t - t')
  rw [abs_sub_le_iff]
  unfold foldCoord
  constructor <;> split_ifs <;> linarith

theorem continuous_foldPoint (hs : 0 < s) : Continuous (foldPoint (d := d) s) := by
  have hc : Continuous (foldCoord s) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun t t' => by
      simpa [Real.dist_eq] using abs_foldCoord_sub_le hs t t').continuous
  exact continuous_pi fun i => hc.comp (continuous_apply i)

theorem foldMap_cases (s : ℝ) (k : Fin 3) :
    (k = 0 ∧ foldMap s k = id) ∨ (k = 1 ∧ foldMap s k = fun t => s - t) ∨
      (k = 2 ∧ foldMap s k = fun t => -s - t) := by
  by_cases h0 : k = 0
  · exact Or.inl ⟨h0, funext fun t => by simp [foldMap, h0]⟩
  by_cases h1 : k = 1
  · exact Or.inr (Or.inl ⟨h1, funext fun t => by simp [foldMap, h1]⟩)
  refine Or.inr (Or.inr ⟨by omega, funext fun t => by simp [foldMap, h0, h1]⟩)

theorem foldMap_foldMap (s : ℝ) (k : Fin 3) (t : ℝ) : foldMap s k (foldMap s k t) = t := by
  rcases foldMap_cases s k with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp

theorem measurePreserving_foldMap (s : ℝ) (k : Fin 3) :
    MeasurePreserving (foldMap s k) volume volume := by
  rcases foldMap_cases s k with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exacts [MeasurePreserving.id volume, Measure.measurePreserving_sub_left volume s,
    Measure.measurePreserving_sub_left volume (-s)]

/-- On the piece `{t : |foldMap s k t| < s/2}`: `|t| < 3s/2` and `R₁ t = foldMap s k t`. -/
theorem foldCoord_eq_of_abs_foldMap_lt {k : Fin 3} {t : ℝ} (hk : |foldMap s k t| < s / 2) :
    |t| < 3 * s / 2 ∧ foldCoord s t = foldMap s k t := by
  rcases foldMap_cases s k with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hk ⊢ <;>
    simp only [id] at hk ⊢ <;> rw [abs_lt] at hk <;> unfold foldCoord <;>
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩ <;> split_ifs <;> linarith

/-- The piece of `t` is unique: `|foldMap s k t| < s/2` forces `k = foldIndex s t`. -/
theorem eq_foldIndex_of_abs_foldMap_lt {k : Fin 3} {t : ℝ} (hk : |foldMap s k t| < s / 2) :
    k = foldIndex s t := by
  rcases foldMap_cases s k with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at hk <;>
    simp only [id] at hk <;> rw [abs_lt] at hk <;> unfold foldIndex <;> split_ifs <;>
    first | rfl | (exfalso; linarith [hk.1, hk.2])

/-- Off the two break points, every `t ∈ (−3s/2, 3s/2)` lies in the piece `foldIndex s t`. -/
theorem abs_foldMap_foldIndex_lt {t : ℝ} (ht : |t| < 3 * s / 2) (h1 : t ≠ s / 2)
    (h2 : t ≠ -(s / 2)) : |foldMap s (foldIndex s t) t| < s / 2 := by
  rw [abs_lt] at ht ⊢
  unfold foldIndex
  split_ifs with ha hb
  · simp only [foldMap, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
    constructor <;> linarith
  · have : -(s / 2) < t := lt_of_le_of_ne (not_lt.1 ha) (Ne.symm h2)
    simp only [foldMap, ite_true]
    constructor <;> linarith
  · have : s / 2 < t := lt_of_le_of_ne (not_lt.1 hb) (Ne.symm h1)
    simp only [foldMap, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
    constructor <;> linarith

/-! ## The subcubes -/

/-- The measurable equivalence `ℝ → ℝ`, `t ↦ foldMap s k t` (an involution). -/
def foldEquiv (s : ℝ) (k : Fin 3) : ℝ ≃ᵐ ℝ where
  toFun := foldMap s k
  invFun := foldMap s k
  left_inv := foldMap_foldMap s k
  right_inv := foldMap_foldMap s k
  measurable_toFun := (measurePreserving_foldMap s k).measurable
  measurable_invFun := (measurePreserving_foldMap s k).measurable

/-- The affine isometry `T_σ x = (foldMap s (σ i) (x i))_i`; `R = T_σ` on `Q_σ = T_σ⁻¹(Q)`. -/
def foldPieceEquiv (s : ℝ) (σ : Fin d → Fin 3) : Vec d ≃ᵐ Vec d :=
  MeasurableEquiv.piCongrRight fun i => foldEquiv s (σ i)

theorem foldPieceEquiv_apply (s : ℝ) (σ : Fin d → Fin 3) (x : Vec d) (i : Fin d) :
    foldPieceEquiv s σ x i = foldMap s (σ i) (x i) := rfl

theorem measurePreserving_foldPieceEquiv (s : ℝ) (σ : Fin d → Fin 3) :
    MeasurePreserving (foldPieceEquiv s σ) volume volume :=
  volume_preserving_pi fun i => measurePreserving_foldMap s (σ i)

/-- `T_σ` is an isometry. -/
theorem euclideanNorm_foldPieceEquiv_sub (s : ℝ) (σ : Fin d → Fin 3) (x y : Vec d) :
    euclideanNorm (foldPieceEquiv s σ x - foldPieceEquiv s σ y) = euclideanNorm (x - y) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, foldPieceEquiv_apply]
  rcases foldMap_cases s (σ i) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp only [id] <;> ring

theorem mem_preimage_foldPieceEquiv {σ : Fin d → Fin 3} {x : Vec d} :
    x ∈ foldPieceEquiv s σ ⁻¹' cube 0 s ↔ ∀ i, |foldMap s (σ i) (x i)| < s / 2 := by
  simp only [mem_preimage, cube, mem_ofPred_eq, Pi.zero_apply, sub_zero, foldPieceEquiv_apply]

/-- On the subcube `Q_σ` the fold is `T_σ`. -/
theorem foldPoint_eq_foldPieceEquiv {σ : Fin d → Fin 3} {x : Vec d}
    (hx : x ∈ foldPieceEquiv s σ ⁻¹' cube 0 s) : foldPoint s x = foldPieceEquiv s σ x :=
  funext fun i => (foldCoord_eq_of_abs_foldMap_lt (mem_preimage_foldPieceEquiv.1 hx i)).2

/-- The subcubes fill `3Q` up to a null set. -/
theorem cube_three_ae_eq_iUnion (s : ℝ) :
    cube (0 : Vec d) (3 * s) =ᵐ[volume] ⋃ σ : Fin d → Fin 3, foldPieceEquiv s σ ⁻¹' cube 0 s := by
  have hnull : ∀ (i : Fin d) (c : ℝ), volume {x : Vec d | x i = c} = 0 := fun i c => by
    rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i c
  refine ae_eq_set.2 ⟨measure_mono_null (t := ⋃ i : Fin d,
    ({x : Vec d | x i = s / 2} ∪ {x | x i = -(s / 2)})) ?_
    (measure_iUnion_null fun i => measure_union_null (hnull i _) (hnull i _)), ?_⟩
  · rintro x ⟨hx3, hxP⟩
    by_contra hne
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hne
    refine hxP (mem_iUnion.2 ⟨fun i => foldIndex s (x i),
      mem_preimage_foldPieceEquiv.2 fun i => abs_foldMap_foldIndex_lt ?_ (hne i).1 (hne i).2⟩)
    simpa using hx3 i
  · rw [sdiff_eq_empty.2, measure_empty]
    intro x hx i
    obtain ⟨σ, hσ⟩ := mem_iUnion.1 hx
    simpa using (foldCoord_eq_of_abs_foldMap_lt (mem_preimage_foldPieceEquiv.1 hσ i)).1

/-! ## Change of variables -/

/-- **`∫_{3Q} G(Rx) dx = 3^d ∫_Q G`.** -/
theorem lintegral_comp_foldPoint (s : ℝ) (G : Vec d → ℝ≥0∞) :
    ∫⁻ x in cube 0 (3 * s), G (foldPoint s x) = 3 ^ d * ∫⁻ y in cube 0 s, G y := by
  set P : (Fin d → Fin 3) → Set (Vec d) := fun σ => foldPieceEquiv s σ ⁻¹' cube 0 s with hP
  have hPm : ∀ σ, MeasurableSet (P σ) := fun σ =>
    (isOpen_cube_eq 0 s).measurableSet.preimage (foldPieceEquiv s σ).measurable
  have hPd : Pairwise (Function.onFun Disjoint P) := fun σ τ hστ =>
    Set.disjoint_left.2 fun x hσ hτ => hστ (funext fun i =>
      (eq_foldIndex_of_abs_foldMap_lt (mem_preimage_foldPieceEquiv.1 hσ i)).trans
        (eq_foldIndex_of_abs_foldMap_lt (mem_preimage_foldPieceEquiv.1 hτ i)).symm)
  have hpiece : ∀ σ, ∫⁻ x in P σ, G (foldPoint s x) = ∫⁻ y in cube 0 s, G y := fun σ => by
    have heq : EqOn (fun x => G (foldPoint s x)) (fun x => G (foldPieceEquiv s σ x)) (P σ) :=
      fun x hx => by simp only [foldPoint_eq_foldPieceEquiv hx]
    rw [setLIntegral_congr_fun (hPm σ) heq]
    exact (measurePreserving_foldPieceEquiv s σ).setLIntegral_comp_preimage_emb
      (foldPieceEquiv s σ).measurableEmbedding G _
  rw [setLIntegral_congr (cube_three_ae_eq_iUnion s), lintegral_iUnion hPm hPd, tsum_fintype]
  simp only [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The image of `volume` on `3Q` under `R` is `3^d` times `volume` on `Q`. -/
theorem map_foldPoint_restrict (hs : 0 < s) :
    Measure.map (foldPoint s) (volume.restrict (cube (0 : Vec d) (3 * s))) =
      (3 ^ d : ℝ≥0∞) • volume.restrict (cube 0 s) := by
  have hm := (continuous_foldPoint (d := d) hs).measurable
  ext A hA
  rw [Measure.map_apply hm hA, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (hA.preimage hm)]
  rw [show ((foldPoint s ⁻¹' A).indicator 1 : Vec d → ℝ≥0∞) =
      fun x => A.indicator 1 (foldPoint s x) from funext fun x => rfl]
  exact lintegral_comp_foldPoint s _

/-- `Eg = g ∘ R` is a.e. strongly measurable on `3Q` when `g` is on `Q`. -/
theorem aestronglyMeasurable_comp_foldPoint (hs : 0 < s) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (cube 0 s))) :
    AEStronglyMeasurable (fun x => g (foldPoint s x)) (volume.restrict (cube 0 (3 * s))) :=
  hg.comp_quasiMeasurePreserving ⟨(continuous_foldPoint hs).measurable, by
    rw [map_foldPoint_restrict hs]; exact Measure.smul_absolutelyContinuous⟩

/-- **`‖Eg‖^p_{L^p(3Q)} = 3^d ‖g‖^p_{L^p(Q)}`**, `0 < p < ∞`. -/
theorem eLpNorm_comp_foldPoint_rpow (hs : 0 < s) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (cube 0 s))) :
    eLpNorm (fun x => g (foldPoint s x)) p (volume.restrict (cube 0 (3 * s))) ^ p.toReal =
      3 ^ d * eLpNorm g p (volume.restrict (cube 0 s)) ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (aestronglyMeasurable_comp_foldPoint hs hg),
    eLpNorm_eq_eLpNorm' hp0 hpt hg, eLpNorm', eLpNorm', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one, ENNReal.rpow_one]
  exact lintegral_comp_foldPoint s fun y => ‖g y‖ₑ ^ p.toReal

/-! ## The Gagliardo integral -/

/-- The fold is 1-Lipschitz: `|Rx − Ry| ≤ |x − y|`. -/
theorem euclideanNorm_foldPoint_sub_le (hs : 0 < s) (x y : Vec d) :
    euclideanNorm (foldPoint s x - foldPoint s y) ≤ euclideanNorm (x - y) := by
  unfold euclideanNorm euclideanSq dot
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [Pi.sub_apply, foldPoint]
  rw [← abs_mul_abs_self (foldCoord s (x i) - _), ← abs_mul_abs_self (x i - y i)]
  exact mul_self_le_mul_self (abs_nonneg _) (abs_foldCoord_sub_le hs _ _)

private theorem euclideanNorm_pos_of_ne_zero_fold {v : Vec d} (hv : v ≠ 0) :
    0 < euclideanNorm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine Real.sqrt_pos.2 (lt_of_lt_of_le (mul_self_pos.2 hi) ?_)
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **Lemma 8**: `J_{3Q}(g ∘ R) ≤ 9^d J_Q(g)` for the double integral
`J_U(w) = ∫_U ∫_U |w(x) − w(y)|^p / |x − y|^{d+αp}` of (B.2), every `α ≥ 0` and `p > 0`. -/
theorem lintegral_gagliardo_comp_foldPoint_le (hs : 0 < s) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (g : Vec d → ℝ) :
    ∫⁻ x in cube 0 (3 * s), ∫⁻ y in cube 0 (3 * s),
        ENNReal.ofReal (|g (foldPoint s x) - g (foldPoint s y)| ^ p /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p)) ≤
      9 ^ d * ∫⁻ x in cube 0 s, ∫⁻ y in cube 0 s,
        ENNReal.ofReal (|g x - g y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p)) := by
  set e : ℝ := (d : ℝ) + α * p with hedef
  have he : 0 ≤ e := by positivity
  set F : Vec d → Vec d → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (|g a - g b| ^ p / euclideanNorm (a - b) ^ e) with hF
  have hpt : ∀ x y : Vec d, ENNReal.ofReal (|g (foldPoint s x) - g (foldPoint s y)| ^ p /
      euclideanNorm (x - y) ^ e) ≤ F (foldPoint s x) (foldPoint s y) := fun x y => by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h : foldPoint s x = foldPoint s y
    · rw [h, sub_self, abs_zero, Real.zero_rpow hp.ne', zero_div, zero_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_zero_fold (sub_ne_zero.2 h)) _)
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) (euclideanNorm_foldPoint_sub_le hs x y) he)
  have h3 : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc _ ≤ ∫⁻ x in cube 0 (3 * s), ∫⁻ y in cube 0 (3 * s), F (foldPoint s x) (foldPoint s y) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x in cube 0 (3 * s), 3 ^ d * ∫⁻ b in cube 0 s, F (foldPoint s x) b :=
        lintegral_congr fun x => lintegral_comp_foldPoint s (F (foldPoint s x))
    _ = 3 ^ d * (3 ^ d * ∫⁻ a in cube 0 s, ∫⁻ b in cube 0 s, F a b) := by
        rw [lintegral_const_mul' _ _ h3,
          lintegral_comp_foldPoint s fun a => ∫⁻ b in cube 0 s, F a b]
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num; rfl

/-- **Lemma 8 for the seminorm of Definition B.3**:
`[g ∘ R]^p_{W^{α,p}(3Q)} ≤ 9^d [g]^p_{W^{α,p}(Q)}`
for every `α ≥ 0`, `0 < p < ∞` (one constant `9^d` for all `α`). -/
theorem fractionalSeminormOn_comp_foldPoint_rpow_le (hs : 0 < s) {α : ℝ} (hα : 0 ≤ α)
    {p : ℝ≥0∞} (hp : 0 < p.toReal) (g : Vec d → ℝ) :
    fractionalSeminormOn α p (cube 0 (3 * s)) (fun x => g (foldPoint s x)) ^ p.toReal ≤
      9 ^ d * fractionalSeminormOn α p (cube 0 s) g ^ p.toReal := by
  rw [fractionalSeminormOn_rpow_eq hp, fractionalSeminormOn_rpow_eq hp, mul_left_comm]
  gcongr
  exact lintegral_gagliardo_comp_foldPoint_le hs hα hp g

end QSH
