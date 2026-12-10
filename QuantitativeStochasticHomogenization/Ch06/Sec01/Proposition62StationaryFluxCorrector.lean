import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62StationaryLargeScale
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62StationaryLocalBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianDecayAboveTwo
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianSquareEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate

/-!
# The stationary flux corrector (Proposition 6.2, `d ≥ 3`, existence in (6.14))

AKM 15612-15615: the second and third statements of Proposition 6.2 "follow from (6.9), (6.8) and
Lemma 4.19 in exactly the same way as (4.5) and (4.6) are proved from (4.2), (3.87) and
Lemma 4.19". This file runs the proof of (4.5) (Theorem 4.1, Step 2) for every entry of the flux
corrector `S_e`:

* (4.136) and the dyadic argument: the heat averages `(S_{e,ij} ∗ Φ_{2^n})(x)` converge almost
  surely to a limit `(S_{e,ij})_∞` independent of `x`, with
  `|(S_{e,ij})_∞ - (S_{e,ij} ∗ Φ_1)(0)| ≤ O_s(C)` (`heatDyadic_largeScaleLimit`, from the decay
  `|∫ Φ_{x,r} ∇S_{e,ij}| ≤ O_s(C r^{-3d/8})` of (6.9) and (6.8));
* (4.131)-(4.135) at `R = 1`: `‖S_{e,ij} - (S_{e,ij} ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_s(C)`
  (`exists_unitCell_heatOscillation_osBound`, with (6.9) and the Gaussian energy bound from (6.8));
* `S_{e,ij} - (S_{e,ij})_∞` is lattice stationary, because the translation constants of
  `S_{e,ij}` pass to the limit (`ae_heatDyadicLimit_translate`);
* subtracting the expectation of its cell integral gives `E[∫_{□₀} S_e] = 0`, and the cell bound
  is kept.

The stationary field is taken in its lattice-cell form `x ↦ G(T_{[x]} a, x - [x])`
(`latticeCellRepresentative`), an almost everywhere equal version that is stationary for every
coefficient field and every point, as the statement of Proposition 6.2 requires.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ}

/-! ## Translations and the lattice-cell form -/

/-- `T_v (T_w a) = T_{w + v} a`. -/
theorem translate_translate_coefficientField (v w : Vec d) (a : CoefficientField d K) :
    translate v (translate w a) = translate (w + v) a := by
  simp only [translate, add_assoc]

private theorem latticeShift_add_p62 (z w : LatticeIndex d) :
    latticeShift (z + w) = latticeShift z + latticeShift w := by
  ext i
  simp [latticeShift]

private theorem latticeRound_add_latticeShift (x : Vec d) (z : LatticeIndex d) :
    latticeRound (x + latticeShift z) = latticeRound x + z := by
  ext i
  simp only [latticeRound, Pi.add_apply, latticeShift]
  rw [show x i + (z i : ℝ) + 1 / 2 = (x i + 1 / 2) + (z i : ℝ) by ring, Int.floor_add_intCast]

/-- The lattice-cell form `G^♯(a, x) = G(T_{[x]} a, x - [x])` of a random field, `[x]` the
lattice point of the cell of `x`. -/
def latticeCellRepresentative {β : Type*} (G : CoefficientField d K → Vec d → β)
    (a : CoefficientField d K) (x : Vec d) : β :=
  G (translate (latticeShift (latticeRound x)) a) (x - latticeShift (latticeRound x))

/-- The lattice-cell form is stationary for every coefficient field and every point. -/
theorem latticeCellRepresentative_add_latticeShift {β : Type*}
    (G : CoefficientField d K → Vec d → β) (a : CoefficientField d K) (z : LatticeIndex d)
    (x : Vec d) :
    latticeCellRepresentative G a (x + latticeShift z) =
      latticeCellRepresentative G (translate (latticeShift z) a) x := by
  simp only [latticeCellRepresentative, latticeRound_add_latticeShift, latticeShift_add_p62,
    translate_translate_coefficientField]
  rw [add_sub_add_right_eq_sub, add_comm (latticeShift (latticeRound x)) (latticeShift z)]

theorem measurable_latticeCellRepresentative {β : Type*} [MeasurableSpace β]
    {G : CoefficientField d K → Vec d → β}
    (hG : Measurable fun p : CoefficientField d K × Vec d => G p.1 p.2) :
    Measurable fun p : CoefficientField d K × Vec d => latticeCellRepresentative G p.1 p.2 := by
  let H : (CoefficientField d K × Vec d) × LatticeIndex d → β := fun q =>
    G (translate (latticeShift q.2) q.1.1) (q.1.2 - latticeShift q.2)
  have hH : Measurable H := measurable_from_prod_countable_left fun z => by
    show Measurable fun p : CoefficientField d K × Vec d =>
      G (translate (latticeShift z) p.1) (p.2 - latticeShift z)
    exact hG.comp (((measurable_translateCoefficient (latticeShift z)).comp
      measurable_fst).prodMk (measurable_snd.sub_const (latticeShift z)))
  exact hH.comp (measurable_id.prodMk (measurable_latticeRound.comp measurable_snd))

/-- A field that is stationary almost everywhere in space agrees almost everywhere with its
lattice-cell form. -/
theorem ae_latticeCellRepresentative_eq {β : Type*} {G : CoefficientField d K → Vec d → β}
    {a : CoefficientField d K}
    (ha : ∀ z : LatticeIndex d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      G a (x + latticeShift z) = G (translate (latticeShift z) a) x) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), latticeCellRepresentative G a x = G a x := by
  have h : ∀ z : LatticeIndex d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      G (translate (latticeShift z) a) (x - latticeShift z) = G a x := by
    intro z
    have hq := (measurePreserving_sub_right (volume : Measure (Vec d))
      (latticeShift z)).quasiMeasurePreserving.ae (ha z)
    filter_upwards [hq] with x hx
    have hx' : G a (x - latticeShift z + latticeShift z) =
        G (translate (latticeShift z) a) (x - latticeShift z) := hx
    rw [← hx', sub_add_cancel]
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx (latticeRound x)

/-! ## The limit of the heat averages under the lattice translations -/

/-- If `F(a, · + z) = F(T_z a, ·) + κ(a)`, the dyadic limit of the heat averages shifts by the
same constant: `(F)_∞(a) = (F)_∞(T_z a) + κ(a)`, since the limit is the same at the centres
`0` and `z`. -/
theorem ae_heatDyadicLimit_translate {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {F : CoefficientField d K → Vec d → ℝ} {G : CoefficientField d K → Vec d → Vec d}
    (hH : ∀ᵐ a ∂P, HeatCalculusData (F a) (G a)) (z : LatticeIndex d)
    {κ : CoefficientField d K → ℝ}
    (hshift : ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)),
      F a (x + latticeShift z) = F (translate (latticeShift z) a) x + κ a)
    (h0 : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F a y) atTop
      (𝓝 (heatDyadicLimit F a)))
    (hz : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel (latticeShift z) ((2 : ℝ) ^ n) y *
      F a y) atTop (𝓝 (heatDyadicLimit F a))) :
    ∀ᵐ a ∂P, heatDyadicLimit F a = heatDyadicLimit F (translate (latticeShift z) a) + κ a := by
  have hT : ∀ {p : CoefficientField d K → Prop}, (∀ᵐ a ∂P, p a) →
      ∀ᵐ a ∂P, p (translate (latticeShift z) a) := fun h =>
    ae_of_ae_map (measurable_translateCoefficient _).aemeasurable (by rw [hP.2.1 z]; exact h)
  filter_upwards [hshift, hz, hT h0, hT hH] with a hs hza h0a hHa
  refine tendsto_nhds_unique hza ?_
  have heq : ∀ n : ℕ, ∫ y, heatKernel (latticeShift z) ((2 : ℝ) ^ n) y * F a y =
      (∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F (translate (latticeShift z) a) y) + κ a := by
    intro n
    have hr : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk : ∀ y : Vec d, heatKernel (latticeShift z) ((2 : ℝ) ^ n) (y + latticeShift z) =
        heatKernel 0 ((2 : ℝ) ^ n) y := fun y => by
      simp only [heatKernel, add_sub_cancel_right, sub_zero]
    have hsh : ∫ y, heatKernel (latticeShift z) ((2 : ℝ) ^ n) y * F a y =
        ∫ y, heatKernel (latticeShift z) ((2 : ℝ) ^ n) (y + latticeShift z) *
          F a (y + latticeShift z) :=
      (integral_add_right_eq_self
        (fun y => heatKernel (latticeShift z) ((2 : ℝ) ^ n) y * F a y) (latticeShift z)).symm
    have hcongr : (fun y => heatKernel (latticeShift z) ((2 : ℝ) ^ n) (y + latticeShift z) *
        F a (y + latticeShift z)) =ᵐ[volume] fun y => heatKernel 0 ((2 : ℝ) ^ n) y *
          F (translate (latticeShift z) a) y + κ a * heatKernel 0 ((2 : ℝ) ^ n) y := by
      filter_upwards [hs] with y hy
      rw [hy, hk]
      ring
    rw [hsh, integral_congr_ae hcongr, integral_add (hHa.integrable_heatKernel_mul 0 hr)
      ((integrable_heatKernel 0 hr).const_mul _), integral_const_mul, integral_heatKernel 0 hr,
      mul_one]
  simp_rw [heq]
  exact h0a.add_const _

/-! ## Each entry: (4.131)-(4.136) for `S_{e,ij}` -/

private theorem heatKernel_one_le_mul_heatKernel_sqrt_two_p62 (x y : Vec d) :
    heatKernel x 1 y ≤ heatKernelPeak d 1 / heatKernelPeak d (Real.sqrt 2) *
      Real.exp (euclideanSq x / 4) * heatKernel 0 (Real.sqrt 2) y := by
  have hP1 : 0 < heatKernelPeak d 1 := heatKernelPeak_pos one_ne_zero
  have hP2 : 0 < heatKernelPeak d (Real.sqrt 2) := heatKernelPeak_pos (by positivity)
  have hsq : euclideanSq y ≤ 2 * euclideanSq (y - x) + 2 * euclideanSq x := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (y i - 2 * x i)]
  rw [heatKernel_eq, heatKernel_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_zero,
    one_pow]
  have hexp : Real.exp (-euclideanSq (y - x) / (4 * 1)) ≤
      Real.exp (euclideanSq x / 4) * Real.exp (-euclideanSq y / (4 * 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc heatKernelPeak d 1 * Real.exp (-euclideanSq (y - x) / (4 * 1))
      ≤ heatKernelPeak d 1 * (Real.exp (euclideanSq x / 4) *
          Real.exp (-euclideanSq y / (4 * 2))) :=
        mul_le_mul_of_nonneg_left hexp hP1.le
    _ = _ := by field_simp

private theorem unitCell_subset_ball_p62 : unitCell d ⊆ ball (0 : Vec d) (2 + Real.sqrt d) := by
  intro x hx
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    have hi : x i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) := hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  change euclideanNorm (x - 0) < 2 + Real.sqrt d
  have h := euclideanNorm_le_sqrt_mul_of_abs_le hcoord
  simp only [sub_zero, mul_one] at h ⊢
  linarith

variable {P : Measure (CoefficientField d K)} {e : Vec d} {φ : Corrector P e}

/-- **(4.135) and (4.136) for an entry of the flux corrector**, `d ≥ 3`: almost surely the heat
averages `(S_{e,ij} ∗ Φ_{2^n})(x)` converge to `(S_{e,ij})_∞` at every centre, and
`‖S_{e,ij} - (S_{e,ij})_∞‖_{L²(□₀)} ≤ O_s(θ)` with `s > 2` and `θ` chosen before the law. -/
theorem exists_fluxCorrector_entry_cell_bound (d : ℕ) (hd : 3 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ s θ : ℝ, 2 < s ∧ 0 < θ ∧ ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin d),
        (∀ x : Vec d, ∀ᵐ a ∂P, Tendsto (fun n : ℕ =>
          ∫ y, heatKernel x ((2 : ℝ) ^ n) y * S.potential a y i j) atTop
          (𝓝 (heatDyadicLimit (fun a y => S.potential a y i j) a))) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
          (S.potential a x i j - heatDyadicLimit (fun a y => S.potential a y i j) a) ^ 2)) s θ := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨s₁, C₁, hs₁, hC₁, hdec⟩ := exists_fluxCorrector_gradient_gaussian_decay_above_two d hd K hK
  obtain ⟨δ, C₂, hδ, hC₂, hE⟩ := exists_fluxCorrector_gradient_gaussian_square_energy_tail d hd2 K hK
  obtain ⟨K₀, hK₀, hloc⟩ := exists_unitCell_heatOscillation_osBound (d := d)
    (Ω := CoefficientField d K)
  set α : ℝ := 3 * (d : ℝ) / 8 with hαdef
  have hα : 1 < α := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hαdef]
    linarith
  set s₂ : ℝ := 2 + 2 * δ with hs₂def
  set s : ℝ := min s₁ s₂ with hsdef
  have hs : 2 < s := lt_min hs₁ (by rw [hs₂def]; linarith)
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  set κ : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set θB : ℝ := Real.sqrt K₀ * ((2 * Real.exp 1 - 1) ^ s⁻¹ * Real.sqrt (oscMass d * C₁ ^ 2)) +
    Real.sqrt K₀ * ((2 * Real.exp 1 - 1) ^ s⁻¹ * Real.sqrt (oscMass d * C₂)) with hθB
  have hθB0 : 0 < θB := by
    have hm : 0 < oscMass d := oscMass_pos
    have h1 : 0 < Real.sqrt (oscMass d * C₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (oscMass d * C₂) := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < Real.sqrt K₀ := Real.sqrt_pos.mpr hK₀
    exact add_pos (mul_pos h3 (mul_pos hκ0 h1)) (mul_pos h3 (mul_pos hκ0 h2))
  set θA : ℝ := averageConstant s₁ * ((4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1) * C₁ *
    (1 - (2 : ℝ) ^ (1 - α))⁻¹) with hθA
  have hθA0 : 0 < θA := by
    have h2α : (2 : ℝ) ^ (1 - α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h1 : 0 < (1 - (2 : ℝ) ^ (1 - α))⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < averageConstant s₁ := zero_lt_one.trans_le (one_le_averageConstant _)
    have h3 : 0 < 4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1 := by positivity
    exact mul_pos h2 (mul_pos (mul_pos h3 hC₁) h1)
  refine ⟨s, θB + κ * θA, hs, add_pos hθB0 (mul_pos hκ0 hθA0),
    fun P hP e he φ S i j => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  set F : CoefficientField d K → Vec d → ℝ := fun a y => S.potential a y i j with hFdef
  have hent : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hFm : Measurable fun p : CoefficientField d K × Vec d => F p.1 p.2 :=
    hent.measurable.comp S.measurable_potential
  have hGm := S.measurable_grad i j
  have hH : ∀ᵐ a ∂P, HeatCalculusData (F a) (S.grad a i j) :=
    (S.ae_heatCalculusData hd2 hK.le hP he).mono fun a ha => ha i j
  have hdec' : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → OsBound P
      (fun a => euclideanNorm (∫ y, heatKernel z r y • S.grad a i j y)) s₁ (C₁ * r ^ (-α)) :=
    fun z r hr => (hdec P hP e he φ S i j z r hr).2
  have hlim := heatDyadic_largeScaleLimit (P := P) (F := F) (G := fun a => S.grad a i j)
    hFm hGm hH (by linarith) hα hdec'
  refine ⟨fun x => (hlim x).1, ?_⟩
  /- (4.131)-(4.135) at `R = 1` -/
  have hgrad1 : ∀ x : Vec d, OsBound P
      (fun a => euclideanNorm (∫ y, heatKernel x 1 y • S.grad a i j y)) s₁ C₁ := fun x => by
    simpa only [Real.one_rpow, mul_one] using hdec' x 1 le_rfl
  have hZ1 : ∀ x : Vec d, OsBound P
      (fun a => ∫ y, heatKernel x 1 y * euclideanSq (S.grad a i j y)) (s₂ / 2) C₂ := fun x => by
    rw [show s₂ / 2 = 1 + δ by rw [hs₂def]; ring]
    exact (hE P hP e he φ S i j x 1 le_rfl).2
  have hZint : ∀ᵐ a ∂P, ∀ x : Vec d,
      Integrable (fun y => heatKernel x 1 y * euclideanSq (S.grad a i j y)) := by
    have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    filter_upwards [(hE P hP e he φ S i j 0 (Real.sqrt 2) hs2).1] with a ha x
    have hgm : Measurable (S.grad a i j) := hGm.comp (measurable_const.prodMk measurable_id)
    have hsqm : Measurable (fun y => euclideanSq (S.grad a i j y)) := by
      unfold euclideanSq dot
      exact Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp hgm).mul ((measurable_pi_apply k).comp hgm)
    refine (ha.2.const_mul (heatKernelPeak d 1 / heatKernelPeak d (Real.sqrt 2) *
      Real.exp (euclideanSq x / 4))).mono'
      (((measurable_heatKernel x 1).mul hsqm).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x 1 y)
      (euclideanSq_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heatKernel_one_le_mul_heatKernel_sqrt_two_p62 x y)
      (euclideanSq_nonneg _)
  have hB : OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
      (F a x - ∫ y, heatKernel 0 1 y * F a y) ^ 2)) s θB :=
    hloc P F (fun a => S.grad a i j) hFm hGm hH (by linarith) (by rw [hs₂def]; linarith)
      hgrad1 hZ1 hZint
  /- the large-scale limit at the scale one -/
  have hA0 : AEOsBound P (fun a => |heatDyadicLimit F a - ∫ y, heatKernel 0 1 y * F a y|) s₁
      θA := by
    have h := (hlim 0).2 0
    simp only [pow_zero, Real.one_rpow, mul_one] at h
    exact h
  obtain ⟨Y₂, hY₂eq, hY₂b⟩ := AEOsBound.exists_osBound hA0
  have hY₂s : OsBound P Y₂ s (κ * θA) := hY₂b.mono_exponent hs0 (min_le_left _ _)
  have hsum := osBound_add hB hY₂s hs1
  /- the bound -/
  have hLm := measurable_heatDyadicLimit hFm
  have hXm : Measurable fun a => Real.sqrt (∫ x in unitCell d,
      (S.potential a x i j - heatDyadicLimit F a) ^ 2) := by
    have hm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d K) (x : Vec d) =>
        (F a x - heatDyadicLimit F a) ^ 2) :=
      ((hFm.sub (hLm.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact Real.continuous_sqrt.measurable.comp
      (hm.integral_prod_right (ν := volume.restrict (unitCell d))).measurable
  refine hsum.of_le_ae hXm ?_
  filter_upwards [S.locally_square_integrable, hY₂eq] with a hloca h2
  have hL2 : MemLp (F a) 2 (volume.restrict (unitCell d)) :=
    (hloca (2 + Real.sqrt d) (by positivity) i j).1.mono_measure
      (Measure.restrict_mono unitCell_subset_ball_p62 le_rfl)
  set c := ∫ y, heatKernel 0 1 y * F a y with hc
  have e1 : ∫ x in unitCell d, (S.potential a x i j - heatDyadicLimit F a) ^ 2 =
      ∫ x in unitCell d, ((F a x - c) - (heatDyadicLimit F a - c)) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hFdef]
    ring
  have h := sqrt_setIntegral_unitCell_sub_sq_le (f := fun x => F a x - c)
    (hL2.sub (memLp_const c)) (heatDyadicLimit F a - c)
  show Real.sqrt (∫ x in unitCell d, (S.potential a x i j - heatDyadicLimit F a) ^ 2) ≤
    Real.sqrt (∫ x in unitCell d, (F a x - c) ^ 2) + Y₂ a
  rw [e1, ← h2]
  exact h

/-! ## The stationary flux corrector -/

/-- `(S_e)_∞`, entrywise the dyadic limit of the heat averages of the flux corrector. -/
def FluxCorrector.heatLimit (S : FluxCorrector φ) (a : CoefficientField d K) : Mat d :=
  fun i j => heatDyadicLimit (fun a y => S.potential a y i j) a

/-- `S_e - (S_e)_∞`. -/
def FluxCorrector.heatLimitPotential (S : FluxCorrector φ) (a : CoefficientField d K)
    (x : Vec d) : Mat d :=
  S.potential a x - S.heatLimit a

private theorem measurable_mat_of_entries_p62 {α : Type*} [MeasurableSpace α] {f : α → Mat d}
    (h : ∀ i j, Measurable fun x => f x i j) : Measurable f := by
  have hp : @Measurable α (Fin d → Fin d → ℝ) _ MeasurableSpace.pi f :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => h i j
  rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq] at hp
  exact hp

private theorem sqrt_finsetSum_le_p62 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have ha := Real.sq_sqrt (hf i)
    have hb : Real.sqrt (∑ j ∈ s, f j) ^ 2 = ∑ j ∈ s, f j :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => hf j)
    have hab := mul_nonneg (Real.sqrt_nonneg (f i))
      (Real.sqrt_nonneg (∑ j ∈ s, f j))
    have hsum : 0 ≤ Real.sqrt (f i) + Real.sqrt (∑ j ∈ s, f j) := by positivity
    calc
      Real.sqrt (f i + ∑ j ∈ s, f j) ≤ Real.sqrt (f i) + Real.sqrt (∑ j ∈ s, f j) := by
        apply (Real.sqrt_le_iff).2
        exact ⟨hsum, by nlinarith⟩
      _ ≤ _ := add_le_add_right ih _

private theorem volume_unitCell_p62 : volume (unitCell d) = 1 := by
  have h := volume_latticeCell_one (0 : LatticeIndex d)
  rw [latticeCell_one_eq_translate_unitCell] at h
  have hz : latticeShift (0 : LatticeIndex d) = 0 := by
    ext i
    simp [latticeShift]
  simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h

private instance isProbabilityMeasure_unitCell_p62 :
    IsProbabilityMeasure ((volume : Measure (Vec d)).restrict (unitCell d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCell_p62]⟩

/-- **Proposition 6.2, existence in (6.14)**, `d ≥ 3`, by the proof of (4.5): there is a flux
corrector `T` with the gradient of `S`, a potential that is lattice stationary for every
coefficient field, `E[∫_{□₀} T] = 0`, and `‖T‖_{L²(□₀)} ≤ O_s(C)` (unsquared norm, see
DEVIATIONS.md) with `s > 2` and `C` chosen before the law. -/
theorem exists_stationary_fluxCorrector_cell_bound (d : ℕ) (hd : 3 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
        ∃ T : FluxCorrector φ,
        T.grad = S.grad ∧
        (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
          T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x) ∧
        (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
          (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (T.potential a x)) (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) s C := by
  obtain ⟨s, θ, hs, hθ, hentry⟩ := exists_fluxCorrector_entry_cell_bound d hd K hK
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hl2 : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set θE : ℝ := θ + 2 * θ / Real.log 2 ^ s⁻¹ with hθE
  have hθE0 : 0 < θE := by positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨s, (d : ℝ) * ((d : ℝ) * θE), hs, by positivity, ?_⟩
  intro P hP e he φ S
  have : IsProbabilityMeasure P := hP.1
  have hent (i j : Fin d) : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hFm (i j : Fin d) : Measurable fun p : CoefficientField d K × Vec d =>
      S.potential p.1 p.2 i j :=
    (hent i j).measurable.comp S.measurable_potential
  have hGm : Measurable fun p : CoefficientField d K × Vec d => S.heatLimitPotential p.1 p.2 :=
    measurable_mat_of_entries_p62 fun i j =>
      (hFm i j).sub ((measurable_heatDyadicLimit (hFm i j)).comp measurable_fst)
  have hH (i j : Fin d) : ∀ᵐ a ∂P,
      HeatCalculusData (fun x => S.potential a x i j) (S.grad a i j) :=
    (S.ae_heatCalculusData hd2 hK.le hP he).mono fun a ha => ha i j
  /- `S_e - (S_e)_∞` is lattice stationary almost everywhere -/
  have hlimz (z : LatticeIndex d) (i j : Fin d) : ∀ᵐ a ∂P,
      S.heatLimit a i j = S.heatLimit (translate (latticeShift z) a) i j +
        S.latticePotentialOffset z i j a :=
    ae_heatDyadicLimit_translate hP (F := fun a y => S.potential a y i j) (hH i j) z
      (κ := S.latticePotentialOffset z i j)
      ((S.ae_potential_add_latticeShift hd1 hP).mono fun a ha => ha z i j)
      ((hentry P hP e he φ S i j).1 0) ((hentry P hP e he φ S i j).1 (latticeShift z))
  have hstatG : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      S.heatLimitPotential a (x + latticeShift z) =
        S.heatLimitPotential (translate (latticeShift z) a) x := by
    refine ae_all_iff.mpr fun z => ?_
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hlimz z i j,
      S.ae_potential_add_latticeShift hd1 hP] with a hL hS
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hS z i j] with x hx
    ext i j
    show S.potential a (x + latticeShift z) i j - S.heatLimit a i j =
      S.potential (translate (latticeShift z) a) x i j -
        S.heatLimit (translate (latticeShift z) a) i j
    rw [hx i j, hL i j]
    ring
  set V : CoefficientField d K → Vec d → Mat d :=
    latticeCellRepresentative S.heatLimitPotential with hVdef
  have hVm : Measurable fun p : CoefficientField d K × Vec d => V p.1 p.2 :=
    measurable_latticeCellRepresentative hGm
  have hVG : ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), V a x = S.heatLimitPotential a x := by
    filter_upwards [hstatG] with a ha
    exact ae_latticeCellRepresentative_eq ha
  have hVij (i j : Fin d) : Measurable fun p : CoefficientField d K × Vec d => V p.1 p.2 i j :=
    (hent i j).measurable.comp hVm
  /- square integrability on the cell and the entry bound before centring -/
  have hVL2 : ∀ᵐ a ∂P, ∀ i j : Fin d,
      MemLp (fun x => V a x i j) 2 (volume.restrict (unitCell d)) := by
    filter_upwards [hVG, S.locally_square_integrable] with a ha hs i j
    refine MemLp.ae_eq ?_ (((hs (2 + Real.sqrt d) (by positivity) i j).1.mono_measure
      (Measure.restrict_mono unitCell_subset_ball_p62 le_rfl)).sub
        (memLp_const (S.heatLimit a i j)))
    filter_upwards [ae_restrict_of_ae ha] with x hx
    show S.potential a x i j - S.heatLimit a i j = V a x i j
    rw [hx]
    rfl
  set X : Fin d → Fin d → CoefficientField d K → ℝ := fun i j a =>
    Real.sqrt (∫ x in unitCell d, V a x i j ^ 2) with hXdef
  have hXm (i j : Fin d) : Measurable (X i j) :=
    (((hVij i j).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)).restrict (unitCell d))).measurable.sqrt
  have hX (i j : Fin d) : OsBound P (X i j) s θ := by
    refine (hentry P hP e he φ S i j).2.of_le_ae (hXm i j) ?_
    filter_upwards [hVG] with a ha
    refine le_of_eq (congrArg Real.sqrt (integral_congr_ae (ae_restrict_of_ae ?_)))
    filter_upwards [ha] with x hx
    rw [hx]
    rfl
  /- the centring constant -/
  set m : Fin d → Fin d → CoefficientField d K → ℝ := fun i j a =>
    ∫ x in unitCell d, V a x i j with hmdef
  have hmm (i j : Fin d) : Measurable (m i j) := ((hVij i j).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (unitCell d))).measurable
  have hmX (i j : Fin d) : ∀ᵐ a ∂P, |m i j a| ≤ X i j a := by
    filter_upwards [hVL2] with a ha
    exact Real.abs_le_sqrt (sq_setIntegral_unitCell_le (ha i j))
  have hXi (i j : Fin d) := (hX i j).integrable_and_integral_le hs1 (fun a => Real.sqrt_nonneg _)
  have hmi (i j : Fin d) : Integrable (m i j) P :=
    (hXi i j).1.mono' (hmm i j).aestronglyMeasurable
      ((hmX i j).mono fun a ha => by rwa [Real.norm_eq_abs])
  set c₀ : Mat d := fun i j => ∫ a, m i j a ∂P with hc₀
  have hc₀le (i j : Fin d) : |c₀ i j| ≤ 2 * θ :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono_ae (hmi i j).abs (hXi i j).1 (hmX i j)).trans (hXi i j).2)
  have hmean (i j : Fin d) : (fun a => ∫ x in unitCell d, (V a x i j - c₀ i j)) =ᵐ[P]
      fun a => m i j a - c₀ i j := by
    filter_upwards [hVL2] with a ha
    rw [integral_sub ((ha i j).integrable one_le_two) (integrable_const (c₀ i j)),
      setIntegral_const, measureReal_def, volume_unitCell_p62, ENNReal.toReal_one, one_smul]
  /- the flux corrector -/
  let T : FluxCorrector φ :=
    { potential := fun a x => V a x - c₀
      grad := S.grad
      measurable_potential := hVm.sub measurable_const
      measurable_grad := S.measurable_grad
      weak_gradient := by
        filter_upwards [hVG, S.weak_gradient] with a ha hw
        intro i j
        have h1 := hasWeakGradient_sub_const univ
          (hasWeakGradient_sub_const univ (hw i j) (S.heatLimit a i j)) (c₀ i j)
        refine hasWeakGradient_congr_ae isOpen_univ h1 ?_ (ae_eq_refl _)
        rw [Measure.restrict_univ]
        filter_upwards [ha] with x hx
        show S.potential a x i j - S.heatLimit a i j - c₀ i j = V a x i j - c₀ i j
        rw [hx]
        rfl
      locally_square_integrable := by
        filter_upwards [hVG, S.locally_square_integrable] with a ha hs
        intro R hR i j
        refine ⟨MemLp.ae_eq ?_ (((hs R hR i j).1.sub (memLp_const (S.heatLimit a i j))).sub
          (memLp_const (c₀ i j))), (hs R hR i j).2⟩
        filter_upwards [ae_restrict_of_ae ha] with x hx
        show S.potential a x i j - S.heatLimit a i j - c₀ i j = V a x i j - c₀ i j
        rw [hx]
        rfl
      heat_selected := S.heat_selected }
  have hTij (a : CoefficientField d K) (x : Vec d) (i j : Fin d) :
      T.potential a x i j = V a x i j - c₀ i j := rfl
  /- the entries of `T` -/
  have hentries (i j : Fin d) :
      (∀ᵐ a ∂P, IntegrableOn (fun x => (T.potential a x i j) ^ 2) (unitCell d) volume) ∧
      OsBound P (fun a => Real.sqrt (∫ x in unitCell d, (T.potential a x i j) ^ 2)) s θE := by
    simp only [hTij]
    refine ⟨?_, ?_⟩
    · filter_upwards [hVL2] with a ha
      exact ((ha i j).sub (memLp_const (c₀ i j))).integrable_sq
    · have hFm' : Measurable fun a => Real.sqrt (∫ x in unitCell d, (V a x i j - c₀ i j) ^ 2) :=
        (((hVij i j).sub measurable_const).pow_const 2).stronglyMeasurable.integral_prod_right'
          (ν := (volume : Measure (Vec d)).restrict (unitCell d)) |>.measurable.sqrt
      have hc : OsBound P (fun _ => |c₀ i j|) s (2 * θ / Real.log 2 ^ s⁻¹) :=
        osBound_of_le_const measurable_const hs0 (by positivity)
          (Eventually.of_forall fun _ => hc₀le i j)
      refine (osBound_add (hX i j) hc hs1).of_le_ae hFm' ?_
      filter_upwards [hVL2] with a ha
      exact sqrt_setIntegral_unitCell_sub_sq_le (ha i j) (c₀ i j)
  refine ⟨T, rfl, Eventually.of_forall fun a z x => ?_, fun i j => ⟨?_, ?_⟩, ?_, ?_⟩
  · show V a (x + latticeShift z) - c₀ = V (translate (latticeShift z) a) x - c₀
    rw [hVdef, latticeCellRepresentative_add_latticeShift]
  · simp only [hTij]
    exact ((hmi i j).sub (integrable_const (c₀ i j))).congr (hmean i j).symm
  · simp only [hTij]
    rw [integral_congr_ae (hmean i j), integral_sub (hmi i j) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  /- the Frobenius norm, as in the erratum to (6.14) -/
  · have hentriesInt : ∀ᵐ a ∂P, ∀ i j : Fin d,
        IntegrableOn (fun x => (T.potential a x i j) ^ 2) (unitCell d) volume := by
      simp only [ae_all_iff]
      exact fun i j => (hentries i j).1
    filter_upwards [hentriesInt] with a ha
    simp only [IntegrableOn, frobeniusSq, ← pow_two]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j
  · let A (a : CoefficientField d K) (i j : Fin d) :=
      ∫ x in unitCell d, (T.potential a x i j) ^ 2
    have hI : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr
      ⟨⟨0, by omega⟩⟩
    have hRows (i : Fin d) :
        OsBound P (fun a => ∑ j : Fin d, Real.sqrt (A a i j)) s ((d : ℝ) * θE) := by
      simpa [nsmul_eq_mul] using
        (osBound_finset_sum Finset.univ hI (X := fun j a => Real.sqrt (A a i j))
          (θ := fun _ => θE) hs1 (fun j _ => (hentries i j).2))
    have hsum : OsBound P (fun a => ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (A a i j)) s
        ((d : ℝ) * ((d : ℝ) * θE)) := by
      simpa [nsmul_eq_mul] using
        (osBound_finset_sum Finset.univ hI (θ := fun _ => (d : ℝ) * θE)
          hs1 (fun i _ => hRows i))
    have hentriesInt : ∀ᵐ a ∂P, ∀ i j : Fin d,
        IntegrableOn (fun x => (T.potential a x i j) ^ 2) (unitCell d) volume := by
      simp only [ae_all_iff]
      exact fun i j => (hentries i j).1
    have hm : Measurable (fun p : CoefficientField d K × Vec d =>
        frobeniusSq (T.potential p.1 p.2)) := by
      have hentry (i j : Fin d) : Measurable (fun p : CoefficientField d K × Vec d =>
          T.potential p.1 p.2 i j) :=
        (hent i j).measurable.comp T.measurable_potential
      exact Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => (hentry i j).mul (hentry i j)
    refine hsum.of_le_ae
      ((hm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (unitCell d))).measurable.sqrt) ?_
    filter_upwards [hentriesInt] with a ha
    have hnonneg (i j : Fin d) : 0 ≤ A a i j :=
      integral_nonneg fun _ => sq_nonneg _
    have heq : (∫ x in unitCell d, frobeniusSq (T.potential a x)) = ∑ i, ∑ j, A a i j := by
      simp only [frobeniusSq, ← pow_two, A]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ha i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => ha i j
    rw [heq]
    refine (sqrt_finsetSum_le_p62 _ _ fun i => Finset.sum_nonneg fun j _ => hnonneg i j).trans ?_
    exact Finset.sum_le_sum fun i _ => sqrt_finsetSum_le_p62 _ _ (hnonneg i)

end QSH
