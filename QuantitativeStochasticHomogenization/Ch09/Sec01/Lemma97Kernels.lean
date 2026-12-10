import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97CellSum

/-!
# Lemma 9.7, Steps 2-3: the localized kernels and the test function

Armstrong–Kuusi–Mourrat, Lemma 9.7, AKM.txt 22234-22360. This file checks the hypotheses of the
core `exists_osBound_fluxPairing_sub` (`Lemma97CellSum.lean`) for the data of Lemma 9.7:

* the localized Green gradient `∇_z P_r(t, y, z)` of Lemma 9.3 is a random cell kernel at scale `r`
  (`isRandomCellKernel_localized`): the joint measurability from (9.10) (`IsLocalizedGreenFunction`,
  the G2 field), the support from `P_r(t, y, ·) = 0` off `B_{r-1}(y)`, the vanishing `y`-integral
  from (9.12) (`ae_integral_gradY_localized_eq_zero`) and the `L¹` bound (9.36);
* differences of cell kernels are cell kernels (`IsRandomCellKernel.sub`, for Step 3), the pairing
  is linear in the kernel (`fluxPairing_sub_eq`);
* the test function `y ↦ P̄(s, x - y)` is in `H¹` of every cube with
  `∫ |∇P̄(s, x - ·)|² ≤ C s^{-1-d/2}` (`exists_heatKernel_test_bounds`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem measurable_dot_k {Ω : Type*} {mΩ : MeasurableSpace Ω} {f k : Ω → Vec d}
    (hf : Measurable f) (hk : Measurable k) : Measurable fun ω => dot (f ω) (k ω) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hk)

private theorem measurable_euclideanNorm_k {Ω : Type*} {_ : MeasurableSpace Ω} {f : Ω → Vec d}
    (hf : Measurable f) : Measurable fun ω => euclideanNorm (f ω) := by
  unfold euclideanNorm euclideanSq dot
  exact (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hf)).sqrt

private theorem abs_apply_le_euclideanNorm_k (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem abs_dot_le_of_le_one_k {u v : Vec d} (hu : euclideanNorm u ≤ 1) :
    |dot u v| ≤ euclideanNorm v :=
  (abs_dot_le_euclideanNorm_mul_euclideanNorm u v).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu)

private theorem continuous_euclideanNorm_sub_k (c : Vec d) :
    Continuous fun y : Vec d => euclideanNorm (y - c) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp (by fun_prop)

private theorem isOpen_ball_k (c : Vec d) (r : ℝ) : IsOpen (ball c r) :=
  isOpen_lt (continuous_euclideanNorm_sub_k c) continuous_const

private theorem dot_sub_k (v x y : Vec d) : dot v (x - y) = dot v x - dot v y := by
  unfold dot
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem euclideanNorm_neg_k (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

private theorem prod_le_prod_k {α β : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ ≤ m₂)
    (n : MeasurableSpace β) : m₁.prod n ≤ m₂.prod n :=
  sup_le_sup_right (MeasurableSpace.comap_mono h) _

private theorem localSigma_le_k (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le u.1 le_rfl

/-! ## Operations on cell kernels -/

section Kernel

variable {ρ M : ℝ} {h : Vec d → Vec d} {Dk D₁ D₂ : Vec d → Vec d → Vec d}

/-- For a.e. `z`, the slices `y ↦ 1_B(y) Dk(y, z)` are integrable (Tonelli and the `L¹` bound). -/
theorem IsCellKernel.ae_integrable_indicator (hk : IsCellKernel ρ M h Dk) {B : Set (Vec d)}
    (hBm : MeasurableSet B) (hB : volume B ≠ ⊤) :
    ∀ᵐ z, ∀ i, Integrable fun y => B.indicator (fun y => Dk y z) y i := by
  have hm : Measurable fun q : Vec d × Vec d => ENNReal.ofReal (euclideanNorm (Dk q.2 q.1)) :=
    (measurable_euclideanNorm_k (hk.measurable.comp measurable_swap)).ennreal_ofReal
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure (Vec d)))
    (ν := volume.restrict B) (f := fun z y => ENNReal.ofReal (euclideanNorm (Dk y z)))
    hm.aemeasurable
  have hfin : ∫⁻ z, ∫⁻ y in B, ENNReal.ofReal (euclideanNorm (Dk y z)) ≠ ⊤ := by
    rw [hswap]
    refine (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) hB.lt_top)).ne
    calc ∫⁻ y in B, ∫⁻ z, ENNReal.ofReal (euclideanNorm (Dk y z))
        ≤ ∫⁻ _y in B, ENNReal.ofReal M := lintegral_mono fun y => hk.lintegral_le y
      _ = ENNReal.ofReal M * volume B := setLIntegral_const _ _
  filter_upwards [ae_lt_top' (hm.lintegral_prod_right' (ν := volume.restrict B)).aemeasurable hfin]
    with z hz i
  have e : (fun y => B.indicator (fun y => Dk y z) y i) = B.indicator (fun y => Dk y z i) :=
    funext fun y => by by_cases hy : y ∈ B <;> simp [hy]
  rw [e, integrable_indicator_iff hBm]
  refine ⟨((measurable_pi_apply i).comp
    (hk.measurable.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hz
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_apply_le_euclideanNorm_k _ _)

/-- A cell kernel at scale `ρ` is one at every larger scale. -/
theorem IsCellKernel.mono (hk : IsCellKernel ρ M h Dk) {ρ' : ℝ} (hρ : ρ ≤ ρ') :
    IsCellKernel ρ' M h Dk where
  measurable_h := hk.measurable_h
  norm_h := hk.norm_h
  measurable := hk.measurable
  lintegral_le := hk.lintegral_le
  support y := (hk.support y).mono fun z hz hz' => hz fun h' => hz' (by
    have h'' : euclideanNorm (z - y) < ρ := h'
    show euclideanNorm (z - y) < ρ'
    linarith)
  integral_eq_zero R hR := by
    have h1 := hk.integral_eq_zero (R + (ρ' - ρ)) (by linarith)
    rw [show R + (ρ' - ρ) + ρ = R + ρ' by ring] at h1
    filter_upwards [h1] with z hz hzR
    have h2 : euclideanNorm (z - 0) < R := hzR
    exact hz (show euclideanNorm (z - 0) < R + (ρ' - ρ) by linarith)

/-- **The difference of two cell kernels** (Step 3: `∇P_{2r} - ∇P_r`), with an `L¹` bound for the
difference. -/
theorem IsCellKernel.sub {M₁ M₂ : ℝ} (hk₁ : IsCellKernel ρ M₁ h D₁) (hk₂ : IsCellKernel ρ M₂ h D₂)
    (hM : ∀ y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (D₁ y z - D₂ y z)) ≤ ENNReal.ofReal M) :
    IsCellKernel ρ M h fun y z => D₁ y z - D₂ y z where
  measurable_h := hk₁.measurable_h
  norm_h := hk₁.norm_h
  measurable := hk₁.measurable.sub hk₂.measurable
  lintegral_le := hM
  support y := by
    filter_upwards [hk₁.support y, hk₂.support y] with z h1 h2 hz
    rw [h1 hz, h2 hz, sub_zero]
  integral_eq_zero R hR := by
    have hBm : MeasurableSet (ball (0 : Vec d) (R + ρ)) := (isOpen_ball_k 0 _).measurableSet
    filter_upwards [hk₁.integral_eq_zero R hR, hk₂.integral_eq_zero R hR,
      hk₁.ae_integrable_indicator hBm (volume_ball_ne_top' 0 _),
      hk₂.ae_integrable_indicator hBm (volume_ball_ne_top' 0 _)] with z e1 e2 i1 i2 hz i
    have e : (fun y => (ball (0 : Vec d) (R + ρ)).indicator (fun y => D₁ y z - D₂ y z) y i) =
        fun y => (ball (0 : Vec d) (R + ρ)).indicator (fun y => D₁ y z) y i -
          (ball (0 : Vec d) (R + ρ)).indicator (fun y => D₂ y z) y i :=
      funext fun y => by by_cases hy : y ∈ ball (0 : Vec d) (R + ρ) <;> simp [hy]
    rw [e, integral_sub (i1 i) (i2 i), e1 hz i, e2 hz i, sub_zero]

theorem IsCellKernel.abs_integral_dot_le (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M) (y : Vec d) :
    |∫ z, dot (h z) (Dk y z)| ≤ M := by
  have h1 := norm_integral_le_lintegral_norm (μ := volume) (fun z => dot (h z) (Dk y z))
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (ENNReal.toReal_le_of_le_ofReal hM ((lintegral_mono_ae
    (hk.norm_h.mono fun z hz => ?_)).trans (hk.lintegral_le y)))
  rw [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (abs_dot_le_of_le_one_k hz)

theorem IsCellKernel.measurable_integral_dot (hk : IsCellKernel ρ M h Dk) :
    Measurable fun y => ∫ z, dot (h z) (Dk y z) :=
  (measurable_dot_k (hk.measurable_h.comp measurable_snd)
    hk.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem IsCellKernel.integrable_pairing (hk : IsCellKernel ρ M h Dk) (hM : 0 ≤ M)
    {K : Vec d → ℝ} (hK : Integrable K) :
    Integrable fun y => (∫ z, dot (h z) (Dk y z)) * K y :=
  hK.bdd_mul (c := M) hk.measurable_integral_dot.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hk.abs_integral_dot_le hM y)

/-- The pairing is linear in the kernel. -/
theorem fluxPairing_sub_eq {g : CoefficientField d Λ → Vec d → Vec d}
    {D₁ D₂ : CoefficientField d Λ → Vec d → Vec d → Vec d} {M₁ M₂ : ℝ} (a : CoefficientField d Λ)
    (hk₁ : IsCellKernel ρ M₁ (g a) (D₁ a)) (hk₂ : IsCellKernel ρ M₂ (g a) (D₂ a)) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) {K : Vec d → ℝ} (hK : Integrable K) :
    fluxPairing g (fun a y z => D₁ a y z - D₂ a y z) K a =
      fluxPairing g D₁ K a - fluxPairing g D₂ K a := by
  unfold fluxPairing
  rw [← integral_sub (hk₁.integrable_pairing hM₁ hK) (hk₂.integrable_pairing hM₂ hK)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← sub_mul, ← integral_sub (hk₁.integrable_dot y) (hk₂.integrable_dot y)]
  simp only [dot_sub_k]

end Kernel

section Random

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {D D₁ D₂ : CoefficientField d Λ → Vec d → Vec d → Vec d} {ρ M : ℝ}

theorem IsRandomCellKernel.mono (hk : IsRandomCellKernel P ρ M g D) {ρ' : ℝ} (hρ : ρ ≤ ρ') :
    IsRandomCellKernel P ρ' M g D where
  law := hk.law
  measurable_g := hk.measurable_g
  local_g := hk.local_g
  measurable := hk.measurable
  local_D y := (hk.local_D y).mono
    (prod_le_prod_k (monotone_localSigma fun z hz => by
      have h' : euclideanNorm (z - y) < ρ := hz
      show euclideanNorm (z - y) < ρ'
      linarith) _) le_rfl
  cell a := (hk.cell a).mono hρ

theorem IsRandomCellKernel.sub {M₁ M₂ : ℝ} (hk₁ : IsRandomCellKernel P ρ M₁ g D₁)
    (hk₂ : IsRandomCellKernel P ρ M₂ g D₂)
    (hM : ∀ a y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (D₁ a y z - D₂ a y z)) ≤ ENNReal.ofReal M) :
    IsRandomCellKernel P ρ M g fun a y z => D₁ a y z - D₂ a y z where
  law := hk₁.law
  measurable_g := hk₁.measurable_g
  local_g := hk₁.local_g
  measurable := hk₁.measurable.sub hk₂.measurable
  local_D y := (hk₁.local_D y).sub (hk₂.local_D y)
  cell a := (hk₁.cell a).sub (hk₂.cell a) (hM a)

end Random

/-! ## The localized Green gradient is a random cell kernel -/

section Localized

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
  {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} {C r t : ℝ}

/-- `(a, y, z) ↦ ∇_z P_r(a, t, y, z)` is measurable: the limit of the G2 indicators on `B_n`. -/
theorem IsLocalizedGreenFunction.measurable_gradient
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (ht : t ∈ Ioc (0 : ℝ) (r ^ 2)) :
    Measurable fun p : CoefficientField d Λ × Vec d × Vec d => DPr p.1 t p.2.1 p.2.2 := by
  have hn : ∀ n : ℕ, Measurable fun p : CoefficientField d Λ × Vec d × Vec d =>
      (ball (0 : Vec d) (n + 1)).indicator (fun x' => DPr p.1 t x' p.2.2) p.2.1 := fun n =>
    ((hL.measurable t ht 0).2.2 (n + 1) (by positivity)).2.mono
      (prod_le_prod_k (localSigma_le_k _) _) le_rfl
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm p.2.1)
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have hmem : p.2.1 ∈ ball (0 : Vec d) (n + 1) := by
    show euclideanNorm (p.2.1 - 0) < n + 1
    rw [sub_zero]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (Set.indicator_of_mem hmem (fun x' => DPr p.1 t x' p.2.2)).symm

/-- `∇_z P_r(t, y, z) = 0` for a.e. `z ∉ B_r(y)`: `P_r(t, y, ·)` vanishes off `B_{r-1}(y)` (9.10). -/
theorem IsLocalizedGreenFunction.ae_gradient_eq_zero
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (a : CoefficientField d Λ)
    (ht : t ∈ Ioc (0 : ℝ) (r ^ 2)) (y : Vec d) :
    ∀ᵐ z, z ∉ ball y r → DPr a t y z = 0 := by
  set U : Set (Vec d) := {z | r - 1 < euclideanNorm (z - y)} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_euclideanNorm_sub_k y)
  have hw := hasWeakGradient_mono (subset_univ U) (hL.weakGradient a t ht y)
  have h0 := HasWeakGradient.ae_eq_zero_of_ae_eq_zero hUo hw
    ((ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun z hz =>
      hL.support a t ht y z fun h' => by
        have h1 : euclideanNorm (z - y) < r - 1 := h'
        have h2 : r - 1 < euclideanNorm (z - y) := hz
        linarith))
  filter_upwards [h0] with z hz hzb
  refine hz ?_
  have hzb' : ¬ euclideanNorm (z - y) < r := hzb
  have : r ≤ euclideanNorm (z - y) := not_lt.1 hzb'
  show r - 1 < euclideanNorm (z - y)
  linarith

/-- **`∇_z P_r(t, ·, ·)` is a random cell kernel at scale `r`** (AKM.txt 22243-22264, 22281-22290):
(9.10), the support of `P_r`, (9.12) and the `L¹` bound `M` ((9.36)). -/
theorem isRandomCellKernel_localized (hD : IsSemigroupDecayData P g G DxG DyG)
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (hr : 1 ≤ r) (ht : t ∈ Ioc (0 : ℝ) (r ^ 2))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (DPr a t y z)) ≤ ENNReal.ofReal M) :
    IsRandomCellKernel P r M g fun a y z => DPr a t y z where
  law := hD.law
  measurable_g := hD.stationary.1
  local_g := hD.localDependence
  measurable := hL.measurable_gradient ht
  local_D y := (hL.measurable t ht y).2.1
  cell a :=
    { measurable_h := hD.stationary.1.comp measurable_prodMk_left
      norm_h := hD.bounded a
      measurable := (hL.measurable_gradient ht).comp (measurable_const.prodMk measurable_id)
      lintegral_le := hM a
      support := hL.ae_gradient_eq_zero a ht
      integral_eq_zero := fun R hR => by
        have h := fun i => ae_integral_gradY_localized_eq_zero hL hr a ht hM0 (hM a) hR i
        filter_upwards [ae_all_iff.2 h] with z hz hzR i
        exact hz i hzR }

end Localized

end QSH
