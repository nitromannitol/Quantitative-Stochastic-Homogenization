import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Construction
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Bump

/-!
# Lemma 9.3: the `y`-gradient of `P̃_r`

The weak gradient in `y` of the pre-localized Green function (AKM.txt 21848-21858)
`P̃_r(t, x, y) = Σ_k ψ(x − rk) ζ(y − rk) P_{a_k}(t, x, y)`:
`∇_y P̃_r(t, x, y) = Σ_k ψ(x − rk) (ζ(y − rk) ∇_y P_{a_k}(t, x, y) + P_{a_k}(t, x, y) ∇ζ(y − rk))`
(the product rule with the smooth factor `ζ(· − rk)`, `HasWeakGradient.mul_smooth`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The shifted cutoff `y ↦ ζ(y − rk)`. -/
def shiftedCutoff (r : ℝ) (k : LatticeIndex d) (y : Vec d) : ℝ :=
  latticeCutoff r (y - r • latticeShift k)

theorem contDiff_shiftedCutoff (r : ℝ) (k : LatticeIndex d) {n : ℕ∞} :
    ContDiff ℝ n (shiftedCutoff r k) :=
  (contDiff_latticeCutoff r).comp (contDiff_id.sub contDiff_const)

/-- **The `y`-gradient of `P̃_r`**:
`Σ_k ψ(x − rk) (ζ(y − rk) ∇_y P_{a_k}(t, x, y) + P_{a_k}(t, x, y) ∇ζ(y − rk))`. -/
def preLocalizedGreenGrad (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) : Vec d :=
  ∑' k : LatticeIndex d, latticePartition r (x - r • latticeShift k) •
    (shiftedCutoff r k y • DyG (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y +
      G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y •
        gradient (shiftedCutoff r k) y)

theorem preLocalizedGreenGrad_eq_sum (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r : ℝ} (hr : r ≠ 0)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) :
    preLocalizedGreenGrad hΛ G DyG r a t x y =
      ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) •
        (shiftedCutoff r k y • DyG (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y +
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y •
            gradient (shiftedCutoff r k) y) := by
  unfold preLocalizedGreenGrad
  refine tsum_eq_sum fun k hk => ?_
  rw [latticePartition_sub_eq_zero hr hk, zero_smul]

/-- **The weak gradient of `P̃_r(t, x, ·)`** is `preLocalizedGreenGrad`, from the weak gradients
of the Green functions of the modified fields. -/
theorem hasWeakGradient_preLocalizedGreen (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r : ℝ} (hr : r ≠ 0)
    (a : CoefficientField d Λ) (t : ℝ) (x : Vec d)
    (hG : ∀ b : CoefficientField d Λ, HasWeakGradient univ (G b t x) (DyG b t x)) :
    HasWeakGradient univ (preLocalizedGreen hΛ G r a t x)
      (preLocalizedGreenGrad hΛ G DyG r a t x) := by
  have hfun : preLocalizedGreen hΛ G r a t x = fun y =>
      ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) *
        (G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y *
          shiftedCutoff r k y) := by
    funext y
    rw [preLocalizedGreen_eq_sum hΛ G hr]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [shiftedCutoff]; ring
  have hgrad : preLocalizedGreenGrad hΛ G DyG r a t x = fun y =>
      ∑ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) •
        (shiftedCutoff r k y • DyG (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y +
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y •
            gradient (shiftedCutoff r k) y) := by
    funext y; exact preLocalizedGreenGrad_eq_sum hΛ G DyG hr a t x y
  rw [hfun, hgrad]
  exact hasWeakGradient_finset_sum_const_mul _ _ fun k _ =>
    (hG _).mul_smooth (contDiff_shiftedCutoff r k)

/-- **The Sobolev quotient rule** (library input of the proof of Lemma 9.3, the form of card cQR,
`HasWeakGradient.div_of_ge` in `AppB/SobolevQuotient.lean`, open): if `f, N ∈ W^{1,1}_loc ∩ L^∞` in
an open `U` and `N ⩾ 1/2`, then `∇(f/N) = ∇f/N − f ∇N/N²` weakly in `U`. Used for the printed
division `P_r = P̃_r / N` of AKM.txt 21852-21858 (`N(y) = ∫ P̃_r(t, x', y) dx'` is not known to be
Lipschitz in `y`, so the Lipschitz product rule of the library does not apply). -/
def sobolevQuotient_statement (d : ℕ) : Prop :=
  ∀ {U : Set (Vec d)}, IsOpen U → ∀ {f N : Vec d → ℝ} {Df DN : Vec d → Vec d},
    HasWeakGradient U f Df → HasWeakGradient U N DN →
    (∃ M : ℝ, ∀ x ∈ U, |f x| ≤ M) → (∃ M : ℝ, ∀ x ∈ U, |N x| ≤ M) → (∀ x ∈ U, 1 / 2 ≤ N x) →
    HasWeakGradient U (fun x => f x / N x) (fun x => (N x)⁻¹ • Df x - (f x / N x ^ 2) • DN x)

/-! ## Weak derivatives of a parametric integral -/

section ParametricIntegral

/-- `y ↦ ∫ H(x', y) dx'` is locally integrable if `H` is integrable on `ℝ^d × K` for every compact
`K` (Fubini). -/
theorem locallyIntegrableOn_integral_param {H : Vec d → Vec d → ℝ}
    (hH : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => H p.2 p.1) (K ×ˢ univ) (volume.prod volume)) :
    LocallyIntegrableOn (fun y => ∫ x', H x' y) univ volume := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have h := hH K hK
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h.integral_prod_left

/-- Fubini against a continuous compactly supported weight:
`∫ (∫ H(x', y) dx') φ(y) dy = ∫∫ H(x', y) φ(y) dy dx'`. -/
theorem integral_integral_param_mul {H : Vec d → Vec d → ℝ}
    (hH : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => H p.2 p.1) (K ×ˢ univ) (volume.prod volume))
    {φ : Vec d → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∫ y, (∫ x', H x' y) * φ y = ∫ x', ∫ y, H x' y * φ y := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have hint : Integrable (Function.uncurry fun y x' => H x' y * φ y) (volume.prod volume) := by
    have h2 : IntegrableOn (fun p : Vec d × Vec d => H p.2 p.1 * φ p.1) (tsupport φ ×ˢ univ)
        (volume.prod volume) :=
      (hH _ hs.isCompact).mul_bdd (hc.comp continuous_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hC p.1)
    refine h2.integrable_of_forall_notMem_eq_zero fun p hp => ?_
    have : p.1 ∉ tsupport φ := fun h => hp ⟨h, mem_univ _⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hint

/-- **Differentiation under the integral, weakly**: if `∂_i H(x', ·) = g(x', ·)` weakly for every
`x'`, and `H`, `g` are integrable on `ℝ^d × K` for every compact `K`, then
`∂_i ∫ H(x', ·) dx' = ∫ g(x', ·) dx'` weakly. -/
theorem hasWeakPartialDerivative_integral_param {H g : Vec d → Vec d → ℝ} {i : Fin d}
    (hHg : ∀ x', HasWeakPartialDerivative univ i (H x') (g x'))
    (hH : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => H p.2 p.1) (K ×ˢ univ) (volume.prod volume))
    (hg : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => g p.2 p.1) (K ×ˢ univ) (volume.prod volume)) :
    HasWeakPartialDerivative univ i (fun y => ∫ x', H x' y) (fun y => ∫ x', g x' y) := by
  refine ⟨locallyIntegrableOn_integral_param hH, locallyIntegrableOn_integral_param hg,
    fun φ hφ => ?_⟩
  have hd : Continuous (coordinateDerivative i φ) :=
    continuous_coordinateDerivative (hφ.1.of_le (by norm_cast)) i
  have hcs : HasCompactSupport (coordinateDerivative i φ) :=
    (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) (by simp)
  try simp only [Measure.restrict_univ]
  rw [integral_integral_param_mul hH hd hcs,
    integral_integral_param_mul hg hφ.1.continuous hφ.2.1, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
  have h := (hHg x').2.2 φ hφ
  try simp only [Measure.restrict_univ] at h
  exact h

/-- The vector form of `hasWeakPartialDerivative_integral_param`. -/
theorem hasWeakGradient_integral_param {H : Vec d → Vec d → ℝ} {g : Vec d → Vec d → Vec d}
    (hHg : ∀ x', HasWeakGradient univ (H x') (g x'))
    (hH : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => H p.2 p.1) (K ×ˢ univ) (volume.prod volume))
    (hg : ∀ i : Fin d, ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => g p.2 p.1 i) (K ×ˢ univ) (volume.prod volume)) :
    HasWeakGradient univ (fun y => ∫ x', H x' y) (fun y i => ∫ x', g x' y i) := fun i =>
  hasWeakPartialDerivative_integral_param (fun x' => hHg x' i) hH (hg i)

end ParametricIntegral

/-! ## The weak gradients of `N` and of `P_r = P̃_r / N` -/

/-- The `y`-gradient of the normalizer `N(y) = ∫ P̃_r(t, x', y) dx'`:
`∇N(y) = ∫ ∇_y P̃_r(t, x', y) dx'`. -/
def normalizerGrad (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) (y : Vec d) : Vec d :=
  fun i => ∫ x', preLocalizedGreenGrad hΛ G DyG r a t x' y i

/-- **The weak gradient of the normalizer** (differentiation under the integral, by Fubini), under
the integrability of `P̃_r` and `∇_y P̃_r` on `ℝ^d × K` for compact `K`. -/
theorem hasWeakGradient_normalizer (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r : ℝ} (hr : r ≠ 0)
    (a : CoefficientField d Λ) (t : ℝ)
    (hG : ∀ (b : CoefficientField d Λ) (x : Vec d), HasWeakGradient univ (G b t x) (DyG b t x))
    (hH : ∀ K : Set (Vec d), IsCompact K → IntegrableOn
      (fun p : Vec d × Vec d => preLocalizedGreen hΛ G r a t p.2 p.1) (K ×ˢ univ)
      (volume.prod volume))
    (hg : ∀ i : Fin d, ∀ K : Set (Vec d), IsCompact K → IntegrableOn
      (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG r a t p.2 p.1 i) (K ×ˢ univ)
      (volume.prod volume)) :
    HasWeakGradient univ (fun y => ∫ x', preLocalizedGreen hΛ G r a t x' y)
      (normalizerGrad hΛ G DyG r a t) :=
  hasWeakGradient_integral_param
    (fun x' => hasWeakGradient_preLocalizedGreen hΛ G DyG hr a t x' fun b => hG b x') hH hg

/-- The `y`-gradient of `P_r = P̃_r / N`: `∇P̃_r / N − P̃_r ∇N / N²`. -/
def localizedGreenGrad (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) : Vec d :=
  (∫ x', preLocalizedGreen hΛ G r a t x' y)⁻¹ • preLocalizedGreenGrad hΛ G DyG r a t x y -
    (preLocalizedGreen hΛ G r a t x y / (∫ x', preLocalizedGreen hΛ G r a t x' y) ^ 2) •
      normalizerGrad hΛ G DyG r a t y

/-- **The weak gradient of `P_r(t, x, ·)`** (the printed division, AKM.txt 21852-21858), from the
Sobolev quotient rule (`sobolevQuotient_statement`, card cQR), the weak gradient of `N`, and the
bounds `|P̃_r| ⩽ M`, `|N| ⩽ M'`, `N ⩾ 1/2` (for `t ⩽ c r²`, from the normalizer estimate). -/
theorem hasWeakGradient_localizedGreen (hQ : sobolevQuotient_statement d) (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r : ℝ} (hr : r ≠ 0)
    (a : CoefficientField d Λ) (t : ℝ) (x : Vec d)
    (hG : ∀ (b : CoefficientField d Λ) (x : Vec d), HasWeakGradient univ (G b t x) (DyG b t x))
    (hH : ∀ K : Set (Vec d), IsCompact K → IntegrableOn
      (fun p : Vec d × Vec d => preLocalizedGreen hΛ G r a t p.2 p.1) (K ×ˢ univ)
      (volume.prod volume))
    (hg : ∀ i : Fin d, ∀ K : Set (Vec d), IsCompact K → IntegrableOn
      (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG r a t p.2 p.1 i) (K ×ˢ univ)
      (volume.prod volume))
    (hfb : ∃ M : ℝ, ∀ y : Vec d, |preLocalizedGreen hΛ G r a t x y| ≤ M)
    (hNb : ∃ M : ℝ, ∀ y : Vec d, |∫ x', preLocalizedGreen hΛ G r a t x' y| ≤ M)
    (hN : ∀ y : Vec d, 1 / 2 ≤ ∫ x', preLocalizedGreen hΛ G r a t x' y) :
    HasWeakGradient univ (localizedGreen hΛ G r a t x) (localizedGreenGrad hΛ G DyG r a t x) := by
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨M', hM'⟩ := hNb
  have h := hQ isOpen_univ (hasWeakGradient_preLocalizedGreen hΛ G DyG hr a t x fun b => hG b x)
    (hasWeakGradient_normalizer hΛ G DyG hr a t hG hH hg) ⟨M, fun y _ => hM y⟩
    ⟨M', fun y _ => hM' y⟩ fun y _ => hN y
  have hf : localizedGreen hΛ G r a t x = fun y => preLocalizedGreen hΛ G r a t x y /
      ∫ x', preLocalizedGreen hΛ G r a t x' y := by
    funext y; rw [localizedGreen, div_eq_inv_mul]
  rw [hf]
  exact h

/-- **`∫ ∇_y P(t, x', y) dx' = 0`** for a.e. `y` (the `y`-gradient of the unit mass `∫ P dx' = 1`,
used in AKM.txt 21962-21966), under the integrability of `P` and `∇_y P` on `ℝ^d × K`. -/
theorem integral_greenGrad_ae_eq_zero {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (hw : ∀ x', HasWeakGradient univ (P t x') (DyP t x'))
    (hH : ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => P t p.2 p.1) (K ×ˢ univ) (volume.prod volume))
    (hg : ∀ i : Fin d, ∀ K : Set (Vec d), IsCompact K →
      IntegrableOn (fun p : Vec d × Vec d => DyP t p.2 p.1 i) (K ×ˢ univ) (volume.prod volume)) :
    (fun y i => ∫ x', DyP t x' y i) =ᵐ[volume] fun _ => 0 := by
  have h1 := hasWeakGradient_integral_param hw hH hg
  have hone : (fun y => ∫ x', P t x' y) = fun _ => (1 : ℝ) := by
    funext y; exact integral_green_fst hP ht y
  rw [hone] at h1
  have h := hasWeakGradient_ae_eq_of_isOpen isOpen_univ h1 (hasWeakGradient_const (d := d) 1)
  rwa [Measure.restrict_univ] at h

/-! ## The `L²` bound of an integral of vector fields (Minkowski, by weighted Cauchy-Schwarz) -/

open scoped ENNReal

/-- Weighted Cauchy-Schwarz: `(∫ e)² ⩽ (∫ β) ∫ e²/β` for a weight `0 < β < ∞`. -/
theorem lintegral_sq_le_mul_weighted {e β : Vec d → ℝ≥0∞} (he : AEMeasurable e)
    (hβm : AEMeasurable β) (hβ0 : ∀ x, β x ≠ 0) (hβt : ∀ x, β x ≠ ⊤) :
    (∫⁻ x, e x) ^ (2 : ℝ) ≤ (∫⁻ x, β x) * ∫⁻ x, e x ^ (2 : ℝ) / β x := by
  have hs : ∀ x, β x ^ (1 / 2 : ℝ) ≠ 0 := fun x =>
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hβ0 x)) (hβt x)).ne'
  have hst : ∀ x, β x ^ (1 / 2 : ℝ) ≠ ⊤ := fun x =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hβt x)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun x => β x ^ (1 / 2 : ℝ)) (g := fun x => e x / β x ^ (1 / 2 : ℝ))
    (hβm.pow_const _) (he.div (hβm.pow_const _))
  have e1 : ∀ x, β x ^ (1 / 2 : ℝ) * (e x / β x ^ (1 / 2 : ℝ)) = e x := fun x =>
    ENNReal.mul_div_cancel (hs x) (hst x)
  have e2 : ∀ x, (β x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = β x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (e x / β x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = e x ^ (2 : ℝ) / β x := fun x => by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), e2]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ x, e x) ^ (2 : ℝ)
      ≤ ((∫⁻ x, β x) ^ (1 / 2 : ℝ) * (∫⁻ x, e x ^ (2 : ℝ) / β x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = (∫⁻ x, β x) * ∫⁻ x, e x ^ (2 : ℝ) / β x := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- `|v|² = Σ_i ‖v_i‖ₑ²`. -/
theorem ofReal_euclideanSq_eq_sum (v : Vec d) :
    ENNReal.ofReal (euclideanSq v) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [euclideanSq, dot, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_self_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs, sq]

/-- The pointwise step of `lintegral_euclideanSq_integral_le`:
`|∫ F(x', y) dx'|² ⩽ (∫ β) ∫ |F(x', y)|²/β(x') dx'`. -/
theorem ofReal_euclideanSq_integral_le {F : Vec d → Vec d → Vec d}
    (hF : Measurable (fun p : Vec d × Vec d => F p.1 p.2)) {β : Vec d → ℝ≥0∞}
    (hβm : Measurable β) (hβ0 : ∀ x, β x ≠ 0) (hβt : ∀ x, β x ≠ ⊤) (y : Vec d) :
    ENNReal.ofReal (euclideanSq (fun i => ∫ x', F x' y i)) ≤
      (∫⁻ x', β x') * ∫⁻ x', ENNReal.ofReal (euclideanSq (F x' y)) / β x' := by
  have hmi : ∀ i, Measurable fun x' => F x' y i := fun i =>
    (measurable_pi_apply i).comp (hF.comp (measurable_id.prodMk measurable_const))
  have hmi' : ∀ i, Measurable fun x' => ‖F x' y i‖ₑ ^ (2 : ℝ) / β x' := fun i =>
    ((hmi i).enorm.pow_const _).div hβm
  have hsum : ∫⁻ x', ENNReal.ofReal (euclideanSq (F x' y)) / β x' =
      ∑ i, ∫⁻ x', ‖F x' y i‖ₑ ^ (2 : ℝ) / β x' := by
    rw [← lintegral_finsetSum _ fun i _ => hmi' i]
    refine lintegral_congr fun x' => ?_
    rw [ofReal_euclideanSq_eq_sum, div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv]
  rw [ofReal_euclideanSq_eq_sum, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)).trans
    (lintegral_sq_le_mul_weighted (hmi i).enorm.aemeasurable hβm.aemeasurable hβ0 hβt)

theorem lintegral_lintegral_div_swap {F : Vec d → Vec d → Vec d}
    (hF : Measurable (fun p : Vec d × Vec d => F p.1 p.2)) {β : Vec d → ℝ≥0∞}
    (hβm : Measurable β) (B : Set (Vec d)) :
    ∫⁻ y in B, ∫⁻ x', ENNReal.ofReal (euclideanSq (F x' y)) / β x' =
      ∫⁻ x', ∫⁻ y in B, ENNReal.ofReal (euclideanSq (F x' y)) / β x' := by
  have hG : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (euclideanSq (F p.2 p.1)) / β p.2 :=
    (ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp
      (hF.comp measurable_swap))).div (hβm.comp measurable_snd)
  exact lintegral_lintegral_swap hG.aemeasurable

theorem lintegral_div_le_of_le {f : Vec d → ℝ≥0∞} {B : Set (Vec d)} {c v : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (h : ∫⁻ y in B, f y ≤ v * c ^ (2 : ℕ)) : ∫⁻ y in B, f y / c ≤ v * c := by
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc0)]
  calc (∫⁻ y in B, f y) * c⁻¹ ≤ v * c ^ (2 : ℕ) * c⁻¹ := mul_le_mul_left h _
    _ = v * c := by
        rw [pow_two, ← mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]

/-- The integrated form with a general weight `β`. -/
theorem lintegral_euclideanSq_integral_le_weight {F : Vec d → Vec d → Vec d}
    (hF : Measurable (fun p : Vec d × Vec d => F p.1 p.2)) {β : Vec d → ℝ≥0∞}
    (hβm : Measurable β) (hβ0 : ∀ x, β x ≠ 0) (hβt : ∀ x, β x ≠ ⊤) {B : Set (Vec d)}
    (h : ∀ x', ∫⁻ y in B, ENNReal.ofReal (euclideanSq (F x' y)) ≤ volume B * β x' ^ (2 : ℕ)) :
    ∫⁻ y in B, ENNReal.ofReal (euclideanSq (fun i => ∫ x', F x' y i)) ≤
      volume B * (∫⁻ x', β x') ^ (2 : ℝ) := by
  have hL : Measurable fun y => ∫⁻ x', ENNReal.ofReal (euclideanSq (F x' y)) / β x' :=
    Measurable.lintegral_prod_left' (f := fun p : Vec d × Vec d =>
      ENNReal.ofReal (euclideanSq (F p.1 p.2)) / β p.1)
      ((ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hF)).div
        (hβm.comp measurable_fst))
  have h1 := lintegral_mono (μ := volume.restrict B)
    fun y => ofReal_euclideanSq_integral_le hF hβm hβ0 hβt y
  rw [lintegral_const_mul _ hL, lintegral_lintegral_div_swap hF hβm B] at h1
  refine h1.trans ?_
  have h2 : ∫⁻ x', ∫⁻ y in B, ENNReal.ofReal (euclideanSq (F x' y)) / β x' ≤
      ∫⁻ x', volume B * β x' :=
    lintegral_mono fun x' => lintegral_div_le_of_le (hβ0 x') (hβt x') (h x')
  refine (mul_le_mul_right h2 _).trans_eq ?_
  rw [lintegral_const_mul _ hβm, ENNReal.rpow_two]; ring

/-- **Minkowski's inequality for the `L²(B)` norm of `∫ F(x', ·) dx'`** (the step
`‖∇_y ∫ P̃_r dx'‖ ⩽ ∫ ‖∇_y(P̃_r − P)‖ dx'` of AKM.txt 21962-21970, FILLED GAP: the book bounds the
integrand pointwise, (9.19) only in `L²` on balls): if `∫_B |F(x', ·)|² ⩽ |B| b(x')²` for every
`x'`, then `∫_B |∫ F(x', ·) dx'|² ⩽ |B| (∫ b)²`. -/
theorem lintegral_euclideanSq_integral_le {F : Vec d → Vec d → Vec d}
    (hF : Measurable (fun p : Vec d × Vec d => F p.1 p.2)) {b : Vec d → ℝ} (hbm : Measurable b)
    (hb : ∀ x', 0 < b x') {B : Set (Vec d)}
    (h : ∀ x', ∫⁻ y in B, ENNReal.ofReal (euclideanSq (F x' y)) ≤
      volume B * ENNReal.ofReal (b x' ^ 2)) :
    ∫⁻ y in B, ENNReal.ofReal (euclideanSq (fun i => ∫ x', F x' y i)) ≤
      volume B * (∫⁻ x', ENNReal.ofReal (b x')) ^ (2 : ℝ) :=
  lintegral_euclideanSq_integral_le_weight hF (ENNReal.measurable_ofReal.comp hbm)
    (fun x => (ENNReal.ofReal_pos.2 (hb x)).ne') (fun _ => ENNReal.ofReal_ne_top)
    fun x' => (h x').trans_eq (by rw [ENNReal.ofReal_pow (hb x').le]; rfl)

/-! ## (9.21): the gradient of the quotient against the gradient of `P̃_r` -/

theorem euclideanSq_smul_l93 (c : ℝ) (u : Vec d) : euclideanSq (c • u) = c ^ 2 * euclideanSq u := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring


/-- **The step (9.21)** (AKM.txt 21930-21938) in `L²(B)`: on `B`, if `|N − 1| ⩽ η ⩽ 1/2` and
`|f| ⩽ p`, then `∇(f/N) − ∇f = (N⁻¹ − 1)∇f − (f/N²)∇N` has
`∫_B |∇(f/N) − ∇f|² ⩽ |B| (2(2ηA + 4pD))²` when `∫_B |∇f|² ⩽ |B| A²`, `∫_B |∇N|² ⩽ |B| D²`. -/
theorem lintegral_quotientGrad_sub_le {B : Set (Vec d)} (hB : MeasurableSet B)
    {g h : Vec d → Vec d} {N f : Vec d → ℝ} {η p A D : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hD : 0 ≤ D) (hN : ∀ y ∈ B, |N y - 1| ≤ η)
    (hf : ∀ y ∈ B, |f y| ≤ p)
    (hgm : AEMeasurable (fun y => ENNReal.ofReal (euclideanSq (g y))) (volume.restrict B))
    (hg : ∫⁻ y in B, ENNReal.ofReal (euclideanSq (g y)) ≤ volume B * ENNReal.ofReal (A ^ 2))
    (hh : ∫⁻ y in B, ENNReal.ofReal (euclideanSq (h y)) ≤ volume B * ENNReal.ofReal (D ^ 2)) :
    ∫⁻ y in B, ENNReal.ofReal
        (euclideanSq (((N y)⁻¹ • g y - (f y / N y ^ 2) • h y) - g y)) ≤
      volume B * ENNReal.ofReal ((2 * (2 * η * A + 4 * p * D)) ^ 2) := by
  have hpt : ∀ y ∈ B, ENNReal.ofReal
      (euclideanSq (((N y)⁻¹ • g y - (f y / N y ^ 2) • h y) - g y)) ≤
      ENNReal.ofReal (8 * η ^ 2) * ENNReal.ofReal (euclideanSq (g y)) +
        ENNReal.ofReal (32 * p ^ 2) * ENNReal.ofReal (euclideanSq (h y)) := by
    intro y hy
    have hN1 := hN y hy
    have hNlo : 1 / 2 ≤ N y := by
      have := (abs_le.1 hN1).1; linarith
    have hNpos : 0 < N y := by linarith
    have h1 : |(N y)⁻¹ - 1| ≤ 2 * η := by
      rw [show (N y)⁻¹ - 1 = (1 - N y) / N y by field_simp, abs_div, abs_of_pos hNpos,
        div_le_iff₀ hNpos, abs_sub_comm]
      nlinarith [abs_nonneg (N y - 1)]
    have h2 : |f y / N y ^ 2| ≤ 4 * p := by
      rw [abs_div, abs_of_pos (by positivity : 0 < N y ^ 2), div_le_iff₀ (by positivity)]
      have := hf y hy
      have hN2 : 1 / 4 ≤ N y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hN2 hp]
    have heq : ((N y)⁻¹ • g y - (f y / N y ^ 2) • h y) - g y =
        ((N y)⁻¹ - 1) • g y - (f y / N y ^ 2) • h y := by
      rw [sub_smul, one_smul]; abel
    rw [heq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity [euclideanSq_nonneg' (g y)])
        (by positivity [euclideanSq_nonneg' (h y)])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := euclideanSq_sub_le (((N y)⁻¹ - 1) • g y) ((f y / N y ^ 2) • h y)
    rw [euclideanSq_smul_l93, euclideanSq_smul_l93] at hs
    have hg0 := euclideanSq_nonneg' (g y)
    have hh0 := euclideanSq_nonneg' (h y)
    have e1 : ((N y)⁻¹ - 1) ^ 2 ≤ (2 * η) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 : (f y / N y ^ 2) ^ 2 ≤ (4 * p) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [mul_le_mul_of_nonneg_right e1 hg0, mul_le_mul_of_nonneg_right e2 hh0]
  calc ∫⁻ y in B, ENNReal.ofReal
        (euclideanSq (((N y)⁻¹ • g y - (f y / N y ^ 2) • h y) - g y))
      ≤ ∫⁻ y in B, (ENNReal.ofReal (8 * η ^ 2) * ENNReal.ofReal (euclideanSq (g y)) +
          ENNReal.ofReal (32 * p ^ 2) * ENNReal.ofReal (euclideanSq (h y))) :=
        setLIntegral_mono' hB hpt
    _ = ENNReal.ofReal (8 * η ^ 2) * (∫⁻ y in B, ENNReal.ofReal (euclideanSq (g y))) +
          ENNReal.ofReal (32 * p ^ 2) * ∫⁻ y in B, ENNReal.ofReal (euclideanSq (h y)) := by
        rw [lintegral_add_left' (hgm.const_mul _), lintegral_const_mul'' _ hgm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 * η ^ 2) * (volume B * ENNReal.ofReal (A ^ 2)) +
          ENNReal.ofReal (32 * p ^ 2) * (volume B * ENNReal.ofReal (D ^ 2)) := by
        gcongr
    _ = volume B * ENNReal.ofReal (8 * η ^ 2 * A ^ 2 + 32 * p ^ 2 * D ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 8 * η ^ 2) (q := A ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := 32 * p ^ 2) (q := D ^ 2) (by positivity)]
        ring
    _ ≤ volume B * ENNReal.ofReal ((2 * (2 * η * A + 4 * p * D)) ^ 2) := by
        gcongr
        nlinarith [mul_nonneg (mul_nonneg hη hA) (mul_nonneg hp hD)]

/-! ## Bounds and integrability of `P̃_r` on `K × ℝ^d` -/

/-- A finite part of the sum defining `P̃_r` is bounded by the bound `g` of the Green functions
(`Σ_k ψ(x − rk) = 1`, `0 ⩽ ζ ⩽ 1`). -/
theorem abs_sum_preLocalizedGreen_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) (S : Finset (LatticeIndex d)) (x y : Vec d) {g : ℝ}
    (hg : ∀ b : CoefficientField d Λ, |G b t x y| ≤ g) :
    |∑ k ∈ S, latticePartition r (x - r • latticeShift k) *
        latticeCutoff r (y - r • latticeShift k) *
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y| ≤ g := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg a)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ S, |latticePartition r (x - r • latticeShift k) *
          latticeCutoff r (y - r • latticeShift k) *
            G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y|
      ≤ ∑ k ∈ S, latticePartition r (x - r • latticeShift k) * g := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (latticePartition_nonneg _ _),
          abs_of_nonneg (latticeCutoff_nonneg _ _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (latticePartition_nonneg _ _)
        calc latticeCutoff r (y - r • latticeShift k) *
              |G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y|
            ≤ 1 * g := mul_le_mul (latticeCutoff_le_one _ _) (hg _) (abs_nonneg _) zero_le_one
          _ = g := one_mul g
    _ = (∑ k ∈ S, latticePartition r (x - r • latticeShift k)) * g := by rw [Finset.sum_mul]
    _ ≤ 1 * g := mul_le_mul_of_nonneg_right
        (sum_le_hasSum S (fun k _ => latticePartition_nonneg _ _) (hasSum_latticePartition hr x))
        hg0
    _ = g := one_mul g

/-- `|P̃_r(t, x, y)| ⩽ g` if `|P_b(t, x, y)| ⩽ g` for every field `b`. -/
theorem abs_preLocalizedGreen_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) (x y : Vec d) {g : ℝ}
    (hg : ∀ b : CoefficientField d Λ, |G b t x y| ≤ g) :
    |preLocalizedGreen hΛ G r a t x y| ≤ g := by
  rw [preLocalizedGreen_eq_sum hΛ G hr.ne']
  exact abs_sum_preLocalizedGreen_le hΛ G hr a t _ x y hg

/-- The lattice points `k` with `ζ(y − rk) ≠ 0` for some `y` with `|y_i| ⩽ R`. -/
def cutoffWindow (r R : ℝ) : Finset (LatticeIndex d) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌈(R + 5 * r) / r⌉) ⌈(R + 5 * r) / r⌉

theorem latticeCutoff_eq_zero_of_notMem_cutoffWindow {r R : ℝ} (hr : 0 < r)
    {y : Vec d} (hy : ∀ i, |y i| ≤ R) {k : LatticeIndex d} (hk : k ∉ cutoffWindow r R) :
    latticeCutoff r (y - r • latticeShift k) = 0 := by
  simp only [cutoffWindow, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  set m := ⌈(R + 5 * r) / r⌉
  have hm : m < |k i| := by
    rcases not_and_or.1 hi with h | h
    · rw [lt_abs]; right; omega
    · rw [lt_abs]; left; omega
  have hm' : (R + 5 * r) / r < |(k i : ℝ)| := by
    rw [← Int.cast_abs]
    exact (Int.le_ceil _).trans_lt (by exact_mod_cast hm)
  have h1 : R + 5 * r < r * |(k i : ℝ)| := by
    rw [div_lt_iff₀ hr] at hm'; linarith
  refine latticeCutoff_eq_zero hr (i := i) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul]
  have h2 : |r * (k i : ℝ)| = r * |(k i : ℝ)| := by rw [abs_mul, abs_of_pos hr]
  have h3 := abs_sub_abs_le_abs_sub (r * (k i : ℝ)) (y i)
  rw [abs_sub_comm] at h3
  linarith [hy i]

/-- On `{|y_i| ⩽ R}`, `P̃_r(t, x, y)` is the finite sum over `cutoffWindow r R`. -/
theorem preLocalizedGreen_eq_sum_cutoffWindow (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {r R : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) (x : Vec d) {y : Vec d} (hy : ∀ i, |y i| ≤ R) :
    preLocalizedGreen hΛ G r a t x y =
      ∑ k ∈ cutoffWindow r R, latticePartition r (x - r • latticeShift k) *
        latticeCutoff r (y - r • latticeShift k) *
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y := by
  unfold preLocalizedGreen
  refine tsum_eq_sum fun k hk => ?_
  rw [latticeCutoff_eq_zero_of_notMem_cutoffWindow hr hy hk, mul_zero, zero_mul]

/-- **`P̃_r` is integrable on `K × ℝ^d`** (in the variables `(y, x')`), for compact `K`, from a
Gaussian bound `|P_b(t, x, y)| ⩽ C exp(−c|x − y|²)` uniform in the field and the measurability
of `(x, y) ↦ P_b(t, x, y)`. -/
theorem integrableOn_preLocalizedGreen (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) {K : Set (Vec d)} (hK : IsCompact K)
    (hGm : ∀ b : CoefficientField d Λ, Measurable fun p : Vec d × Vec d => G b t p.1 p.2)
    {C c : ℝ} (hc : 0 < c)
    (hE : ∀ (b : CoefficientField d Λ) (x y : Vec d),
      |G b t x y| ≤ C * Real.exp (-c * euclideanSq (x - y))) :
    IntegrableOn (fun p : Vec d × Vec d => preLocalizedGreen hΛ G r a t p.2 p.1) (K ×ˢ univ)
      (volume.prod volume) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0
  have hyK : ∀ y ∈ K, ∀ i, |y i| ≤ R := fun y hy i =>
    ((norm_le_pi_norm y i).trans (hR₀ y hy)).trans (le_max_left _ _)
  set F : Vec d × Vec d → ℝ := fun p => ∑ k ∈ cutoffWindow r R,
    latticePartition r (p.2 - r • latticeShift k) * latticeCutoff r (p.1 - r • latticeShift k) *
      G (modifiedField hΛ (measurableSet_localizationBox r k) a) t p.2 p.1
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun k _ => ?_
    refine (Measurable.mul ?_ ?_).mul ((hGm _).comp measurable_swap)
    · exact (contDiff_latticePartition r (n := 0)).continuous.measurable.comp
        (measurable_snd.sub_const _)
    · exact (contDiff_latticeCutoff r (n := 0)).continuous.measurable.comp
        (measurable_fst.sub_const _)
  set g : Vec d × Vec d → ℝ := fun p => C * Real.exp (-c * euclideanSq (p.2 - p.1))
  have hgm : Measurable g :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (continuous_euclideanSq.measurable.comp (measurable_snd.sub measurable_fst))))
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hgi : Integrable g ((volume.restrict K).prod volume) := by
    rw [integrable_prod_iff hgm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y =>
      ((integrable_exp_neg_mul_euclideanSq (d := d) hc).comp_sub_right y).const_mul C, ?_⟩
    have hconst : (fun y => ∫ x', ‖g (y, x')‖) = fun _ => ∫ x', ‖g (0, x')‖ := by
      funext y
      simp only [g]
      rw [show (fun x' : Vec d => ‖C * Real.exp (-c * euclideanSq (x' - y))‖) =
          fun x' => (fun z : Vec d => ‖C * Real.exp (-c * euclideanSq z)‖) (x' - y) from rfl,
        integral_sub_right_eq_self (fun z : Vec d => ‖C * Real.exp (-c * euclideanSq z)‖) y]
      simp only [sub_zero]
    rw [hconst]
    exact integrable_const _
  have hFi : Integrable F ((volume.restrict K).prod volume) := by
    refine hgi.mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sum_preLocalizedGreen_le hΛ G hr a t _ p.2 p.1 fun b => by
      have := hE b p.2 p.1
      exact this
  have hrestr : (volume.prod volume).restrict (K ×ˢ (univ : Set (Vec d))) =
      (volume.restrict K).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hrestr]
  refine hFi.congr ?_
  rw [← hrestr]
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod MeasurableSet.univ)] with p hp
  exact (preLocalizedGreen_eq_sum_cutoffWindow hΛ G hr a t p.2 (hyK p.1 hp.1)).symm

/-! ## Integrability of `∇_y P̃_r` on `K × ℝ^d` -/

/-- Outside the window, some coordinate of `y − rk` exceeds `5r` strictly. -/
theorem exists_lt_abs_of_notMem_cutoffWindow {r R : ℝ} (hr : 0 < r) {y : Vec d}
    (hy : ∀ i, |y i| ≤ R) {k : LatticeIndex d} (hk : k ∉ cutoffWindow r R) :
    ∃ i, 5 * r < |(y - r • latticeShift k) i| := by
  simp only [cutoffWindow, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  set m := ⌈(R + 5 * r) / r⌉
  have hm : m < |k i| := by
    rcases not_and_or.1 hi with h | h
    · rw [lt_abs]; right; omega
    · rw [lt_abs]; left; omega
  have hm' : (R + 5 * r) / r < |(k i : ℝ)| := by
    rw [← Int.cast_abs]
    exact (Int.le_ceil _).trans_lt (by exact_mod_cast hm)
  have h1 : R + 5 * r < r * |(k i : ℝ)| := by
    rw [div_lt_iff₀ hr] at hm'; linarith
  refine ⟨i, ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul]
  have h2 : |r * (k i : ℝ)| = r * |(k i : ℝ)| := by rw [abs_mul, abs_of_pos hr]
  have h3 := abs_sub_abs_le_abs_sub (r * (k i : ℝ)) (y i)
  rw [abs_sub_comm] at h3
  linarith [hy i]

/-- `∇ζ(· − rk)` vanishes where a coordinate of `y − rk` exceeds `5r`. -/
theorem gradient_shiftedCutoff_eq_zero {r : ℝ} (hr : 0 < r) {k : LatticeIndex d} {y : Vec d}
    {i : Fin d} (h : 5 * r < |(y - r • latticeShift k) i|) :
    gradient (shiftedCutoff r k) y = 0 := by
  have hc : Continuous fun z : Vec d => |(z - r • latticeShift k) i| :=
    ((continuous_apply i).comp (continuous_id.sub continuous_const)).abs
  have hev : shiftedCutoff r k =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact latticeCutoff_eq_zero hr hz.le
  funext j
  simp only [gradient, coordinateDerivative, hev.fderiv_eq, fderiv_const_apply, Pi.zero_apply,
    zero_apply]

/-- On `{|y_i| ⩽ R}`, `∇_y P̃_r(t, x, y)` is the finite sum over `cutoffWindow r R`. -/
theorem preLocalizedGreenGrad_eq_sum_cutoffWindow (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r R : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) (x : Vec d) {y : Vec d} (hy : ∀ i, |y i| ≤ R) :
    preLocalizedGreenGrad hΛ G DyG r a t x y =
      ∑ k ∈ cutoffWindow r R, latticePartition r (x - r • latticeShift k) •
        (shiftedCutoff r k y • DyG (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y +
          G (modifiedField hΛ (measurableSet_localizationBox r k) a) t x y •
            gradient (shiftedCutoff r k) y) := by
  unfold preLocalizedGreenGrad
  refine tsum_eq_sum fun k hk => ?_
  obtain ⟨i, hi⟩ := exists_lt_abs_of_notMem_cutoffWindow hr hy hk
  rw [gradient_shiftedCutoff_eq_zero hr hi,
    show shiftedCutoff r k y = 0 from latticeCutoff_eq_zero hr hi.le]
  simp

/-- `|∂_i ζ(· − rk)| ⩽ C_r` uniformly in `k` and `y`. -/
theorem exists_abs_coordinateDerivative_shiftedCutoff_le {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : LatticeIndex d) (i : Fin d) (y : Vec d),
      |coordinateDerivative i (shiftedCutoff r k) y| ≤ C := by
  have hb : ∀ i : Fin d, ∃ C, ∀ z : Vec d, ‖coordinateDerivative i (latticeCutoff r) z‖ ≤ C := by
    intro i
    refine (continuous_coordinateDerivative (contDiff_latticeCutoff r) i
      ).bounded_above_of_compact_support ?_
    exact ((hasCompactSupport_latticeCutoff hr).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) (by simp)
  choose C hC using hb
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun k i y => ?_⟩
  have htr : coordinateDerivative i (shiftedCutoff r k) y =
      coordinateDerivative i (latticeCutoff r) (y - r • latticeShift k) := by
    simp only [coordinateDerivative]
    rw [show shiftedCutoff r k = fun z => latticeCutoff r (z - r • latticeShift k) from rfl,
      fderiv_comp_sub (f := latticeCutoff r)]
  rw [htr]
  have h1 := hC i (y - r • latticeShift k)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

/-- A Gaussian in `x' − y` is integrable on `K × ℝ^d` (in the variables `(y, x')`). -/
theorem integrable_gaussian_prod {K : Set (Vec d)} (hK : IsCompact K) (C : ℝ) {c : ℝ}
    (hc : 0 < c) :
    Integrable (fun p : Vec d × Vec d => C * Real.exp (-c * euclideanSq (p.2 - p.1)))
      ((volume.restrict K).prod volume) := by
  have hgm : Measurable fun p : Vec d × Vec d => C * Real.exp (-c * euclideanSq (p.2 - p.1)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (continuous_euclideanSq.measurable.comp (measurable_snd.sub measurable_fst))))
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  rw [integrable_prod_iff hgm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y =>
    ((integrable_exp_neg_mul_euclideanSq (d := d) hc).comp_sub_right y).const_mul C, ?_⟩
  have hconst : (fun y : Vec d => ∫ x', ‖C * Real.exp (-c * euclideanSq ((y, x').2 - (y, x').1))‖)
      = fun _ => ∫ x' : Vec d, ‖C * Real.exp (-c * euclideanSq x')‖ := by
    funext y
    exact integral_sub_right_eq_self (fun z : Vec d => ‖C * Real.exp (-c * euclideanSq z)‖) y
  rw [hconst]
  exact integrable_const _

/-- **`∇_y P̃_r` is integrable on `K × ℝ^d`**, from the integrability of `∇_y P_b` on `K × ℝ^d`
for every field `b`, a Gaussian bound for `P_b`, and measurability. -/
theorem integrableOn_preLocalizedGreenGrad (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (t : ℝ) {K : Set (Vec d)} (hK : IsCompact K) (i : Fin d)
    (hGm : ∀ b : CoefficientField d Λ, Measurable fun p : Vec d × Vec d => G b t p.1 p.2)
    (hDint : ∀ b : CoefficientField d Λ, IntegrableOn
      (fun p : Vec d × Vec d => DyG b t p.2 p.1 i) (K ×ˢ univ) (volume.prod volume))
    {C c : ℝ} (hc : 0 < c)
    (hE : ∀ (b : CoefficientField d Λ) (x y : Vec d),
      |G b t x y| ≤ C * Real.exp (-c * euclideanSq (x - y))) :
    IntegrableOn (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG r a t p.2 p.1 i)
      (K ×ˢ univ) (volume.prod volume) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0
  have hyK : ∀ y ∈ K, ∀ i, |y i| ≤ R := fun y hy i =>
    ((norm_le_pi_norm y i).trans (hR₀ y hy)).trans (le_max_left _ _)
  obtain ⟨Cζ, hCζ0, hCζ⟩ := exists_abs_coordinateDerivative_shiftedCutoff_le (d := d) hr
  have hrestr : (volume.prod volume).restrict (K ×ˢ (univ : Set (Vec d))) =
      (volume.restrict K).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  set b : LatticeIndex d → CoefficientField d Λ := fun k =>
    modifiedField hΛ (measurableSet_localizationBox r k) a
  set F : Vec d × Vec d → ℝ := fun p => ∑ k ∈ cutoffWindow r R,
    (latticePartition r (p.2 - r • latticeShift k) * shiftedCutoff r k p.1 *
        DyG (b k) t p.2 p.1 i +
      latticePartition r (p.2 - r • latticeShift k) *
        coordinateDerivative i (shiftedCutoff r k) p.1 * G (b k) t p.2 p.1)
  have hψm : ∀ k : LatticeIndex d,
      Measurable fun p : Vec d × Vec d => latticePartition r (p.2 - r • latticeShift k) := fun k =>
    (contDiff_latticePartition r (n := 0)).continuous.measurable.comp (measurable_snd.sub_const _)
  have hFi : Integrable F ((volume.restrict K).prod volume) := by
    refine integrable_finsetSum _ fun k _ => Integrable.add ?_ ?_
    · have h1 := hDint (b k)
      rw [IntegrableOn, hrestr] at h1
      have hm : Measurable fun p : Vec d × Vec d =>
          latticePartition r (p.2 - r • latticeShift k) * shiftedCutoff r k p.1 :=
        (hψm k).mul (((contDiff_shiftedCutoff r k (n := 0)).continuous.measurable).comp
          measurable_fst)
      refine h1.bdd_mul (c := 1) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (latticePartition_nonneg _ _),
        abs_of_nonneg (show 0 ≤ shiftedCutoff r k p.1 from latticeCutoff_nonneg _ _)]
      have h1 := latticePartition_le_one r (p.2 - r • latticeShift k)
      have h2 := latticePartition_nonneg r (p.2 - r • latticeShift k)
      have h3 : shiftedCutoff r k p.1 ≤ 1 := latticeCutoff_le_one _ _
      have h4 : 0 ≤ shiftedCutoff r k p.1 := latticeCutoff_nonneg _ _
      nlinarith
    · have hG : Integrable (fun p : Vec d × Vec d => G (b k) t p.2 p.1)
          ((volume.restrict K).prod volume) :=
        (integrable_gaussian_prod hK C hc).mono'
          ((hGm _).comp measurable_swap).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hE _ p.2 p.1)
      refine hG.bdd_mul (c := Cζ) ((hψm k).mul ((continuous_coordinateDerivative
        (contDiff_shiftedCutoff r k) i).measurable.comp measurable_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (latticePartition_nonneg _ _)]
      calc latticePartition r (p.2 - r • latticeShift k) *
            |coordinateDerivative i (shiftedCutoff r k) p.1| ≤ 1 * Cζ :=
            mul_le_mul (latticePartition_le_one _ _) (hCζ k i p.1) (abs_nonneg _) zero_le_one
        _ = Cζ := one_mul _
  rw [IntegrableOn, hrestr]
  refine hFi.congr ?_
  rw [← hrestr]
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod MeasurableSet.univ)] with p hp
  rw [preLocalizedGreenGrad_eq_sum_cutoffWindow hΛ G DyG hr a t p.2 (hyK p.1 hp.1)]
  simp only [F, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, b]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [gradient]
  ring

/-! ## From `L²` bounds on balls of a fixed radius to integrability on `K × ℝ^d` -/

theorem isOpen_ball_l93 (z : Vec d) (ρ : ℝ) : IsOpen (ball z ρ) :=
  isOpen_lt (Real.continuous_sqrt.comp (continuous_euclideanSq.comp
    (continuous_id.sub continuous_const))) continuous_const

theorem mem_ball_self_l93 (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) : z ∈ ball z ρ := by
  show euclideanNorm (z - z) < ρ
  simp [euclideanNorm, euclideanSq, dot, hρ]

/-- Cauchy-Schwarz on a ball: `∫_B |f| ⩽ |B|^{1/2} (∫_B f²)^{1/2}`; with `∫_B f² ⩽ |B| g²` this is
`∫_B |f| ⩽ |B| g`. -/
theorem lintegral_ball_enorm_le {f : Vec d → ℝ} (hf : Measurable f) {B : Set (Vec d)} {g : ℝ}
    (hg : 0 ≤ g) (h : ∫⁻ y in B, ENNReal.ofReal (f y ^ 2) ≤ volume B * ENNReal.ofReal (g ^ 2)) :
    ∫⁻ y in B, ‖f y‖ₑ ≤ volume B * ENNReal.ofReal g := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := fun y => ‖f y‖ₑ) aemeasurable_const
    hf.enorm.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, one_mul] at hcs
  have hsq : ∀ y, ‖f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f y ^ 2) := fun y => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  simp only [hsq] at hcs
  refine hcs.trans ?_
  calc volume B ^ (1 / 2 : ℝ) * (∫⁻ y in B, ENNReal.ofReal (f y ^ 2)) ^ (1 / 2 : ℝ)
      ≤ volume B ^ (1 / 2 : ℝ) * (volume B * ENNReal.ofReal (g ^ 2)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = volume B * ENNReal.ofReal g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← ENNReal.rpow_add_of_nonneg
          _ _ (by norm_num) (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hg]
        norm_num

/-- **Integrability on `K × ℝ^d` from `L²` bounds on balls**: if `(x', y) ↦ D(x', y)` is measurable
and `∫_{B_ρ(z)} D(x', ·)² ⩽ |B_ρ| g(x' − z)²` for all `x', z`, with `g ⩾ 0` integrable, then
`(y, x') ↦ D(x', y)` is integrable on `K × ℝ^d` for every compact `K` (cover `K` by finitely many
balls, Cauchy-Schwarz on each). -/
theorem integrableOn_prod_of_ball_sq_le {D : Vec d → Vec d → ℝ}
    (hD : Measurable fun p : Vec d × Vec d => D p.1 p.2) {ρ : ℝ} (hρ : 0 < ρ) {g : Vec d → ℝ}
    (hg : Integrable g) (hg0 : ∀ z, 0 ≤ g z)
    (hB : ∀ x' z : Vec d, ∫⁻ y in ball z ρ, ENNReal.ofReal (D x' y ^ 2) ≤
      volume (ball z ρ) * ENNReal.ofReal (g (x' - z) ^ 2))
    {K : Set (Vec d)} (hK : IsCompact K) :
    IntegrableOn (fun p : Vec d × Vec d => D p.2 p.1) (K ×ˢ univ) (volume.prod volume) := by
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover (fun z => ball z ρ) fun z _ =>
    (isOpen_ball_l93 z ρ).mem_nhds (mem_ball_self_l93 z hρ)
  have hcov' : K ⊆ ⋃ z : t, ball (z : Vec d) ρ := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  have hrestr : (volume.prod volume).restrict (K ×ˢ (univ : Set (Vec d))) =
      (volume.restrict K).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hDs : Measurable fun p : Vec d × Vec d => D p.2 p.1 := hD.comp measurable_swap
  rw [IntegrableOn, hrestr]
  refine ⟨hDs.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖D p.2 p.1‖ₑ ∂((volume.restrict K).prod volume) < ⊤
  rw [lintegral_prod _ hDs.enorm.aemeasurable]
  have hgf : ∫⁻ x', ENNReal.ofReal (g x') < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun x' => ?_) hg.hasFiniteIntegral
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hball : ∀ z : Vec d, ∫⁻ y in ball z ρ, ∫⁻ x', ‖D x' y‖ₑ < ⊤ := by
    intro z
    rw [lintegral_lintegral_swap ((hD.comp measurable_swap).enorm.aemeasurable)]
    calc ∫⁻ x', ∫⁻ y in ball z ρ, ‖D x' y‖ₑ
        ≤ ∫⁻ x', volume (ball z ρ) * ENNReal.ofReal (g (x' - z)) :=
          lintegral_mono fun x' => lintegral_ball_enorm_le
            (hD.comp (measurable_const.prodMk measurable_id)) (hg0 _) (hB x' z)
      _ = volume (ball z ρ) * ∫⁻ x', ENNReal.ofReal (g x') := by
          rw [lintegral_const_mul' _ _ (volume_ball_ne_top' z ρ)]
          congr 1
          exact lintegral_sub_right_eq_self (fun x' => ENNReal.ofReal (g x')) z
      _ < ⊤ := ENNReal.mul_lt_top (volume_ball_ne_top' z ρ).lt_top hgf
  calc ∫⁻ y in K, ∫⁻ x', ‖D x' y‖ₑ
      ≤ ∫⁻ y in ⋃ z : t, ball (z : Vec d) ρ, ∫⁻ x', ‖D x' y‖ₑ := lintegral_mono_set hcov'
    _ ≤ ∑' z : t, ∫⁻ y in ball (z : Vec d) ρ, ∫⁻ x', ‖D x' y‖ₑ := lintegral_iUnion_le _ _
    _ = ∑ z : t, ∫⁻ y in ball (z : Vec d) ρ, ∫⁻ x', ‖D x' y‖ₑ := tsum_fintype _
    _ < ⊤ := ENNReal.sum_lt_top.2 fun z _ => hball z

end QSH
