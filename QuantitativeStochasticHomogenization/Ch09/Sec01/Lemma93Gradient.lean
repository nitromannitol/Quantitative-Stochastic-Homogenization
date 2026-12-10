import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Construction
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff

/-!
# Lemma 9.3: the `y`-gradient of `P̃_r`

The weak gradient in `y` of the pre-localized Green function (AKM.txt 21848-21858)
`P̃_r(t, x, y) = Σ_k ψ(x − rk) ζ(y − rk) P_{a_k}(t, x, y)`:
`∇_y P̃_r(t, x, y) = Σ_k ψ(x − rk) (ζ(y − rk) ∇_y P_{a_k}(t, x, y) + P_{a_k}(t, x, y) ∇ζ(y − rk))`
(the product rule with the smooth factor `ζ(· − rk)`, `HasWeakGradient.mul_smooth`).
-/

open MeasureTheory Set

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

end QSH
