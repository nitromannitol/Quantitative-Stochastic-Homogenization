import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import EllipticRegularity.Parabolic.WeakSlice.Result

/-!
# The elliptic Green function `G = ellipticGreenOf P` and the hypotheses of Theorem 8.16 (`d ≥ 3`)

Armstrong–Kuusi–Mourrat, Section 8.5, (8.49) and the identification `∇G = ∫_0^∞ ∇_x P dt`
(AKM.txt 20070). Plan task M10 (part a).

For `d ≥ 3`, `G(x, y) = ∫_0^∞ P(t, x, y) dt` and `DG(x, y) = ∫_0^∞ ∇_x P(t, x, y) dt`. The analytic
input is a weighted space-time bound on annuli `A = B_M(y) \ B_δ(y)` around the pole,
`∫_0^∞ ∫_A (1 + t^{3/2}) |∇_x P(t, w, y)|² dw dt < ∞`, obtained from the gradient bound (E.8) by
averaging over the centres of the cylinders `Q_{ρ(t)}(t, x)`, `ρ(t) = min(√t/2, δ/4)` (Fubini). It
gives, by the Cauchy–Schwarz inequality in time, `∇_x P ∈ L¹(A × (0, ∞))` and `DG(·, y) ∈ L²(A)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## A time integral -/

/-- `∫_0^∞ t^e exp(-c/t) dt < ∞` for `c > 0` and `e < -1`. -/
theorem lintegral_rpow_mul_exp_neg_div_ne_top {e c : ℝ} (he : e < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ e * Real.exp (-c / t)) ≠ ∞ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-e)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have hb : ∀ t ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ e * Real.exp (-c / t)) ≤
        ENNReal.ofReal (n.factorial / c ^ n) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.pow_div_factorial_le_exp (c / t) (by positivity) n
      have hexp : Real.exp (-c / t) ≤ n.factorial * t ^ n / c ^ n := by
        rw [neg_div, Real.exp_neg]
        calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ n / n.factorial)⁻¹ :=
              inv_anti₀ (by positivity) h1
          _ = n.factorial * t ^ n / c ^ n := by
              rw [inv_div, div_pow, div_div_eq_mul_div]
      have hpow : t ^ e * t ^ n ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
        exact Real.rpow_le_one ht0.le ht.2 (by linarith)
      calc t ^ e * Real.exp (-c / t) ≤ t ^ e * (n.factorial * t ^ n / c ^ n) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = n.factorial / c ^ n * (t ^ e * t ^ n) := by ring
        _ ≤ n.factorial / c ^ n * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = n.factorial / c ^ n := mul_one _
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hb)
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · have hint := integrableOn_Ioi_rpow_of_lt he one_pos
    have h2 : ∫⁻ t in Ioi (1 : ℝ), ‖t ^ e‖ₑ < ∞ := hint.2
    refine ne_top_of_le_ne_top h2.ne (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le e)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t ^ e * Real.exp (-c / t) ≤ t ^ e * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by
            rw [neg_div]; exact neg_nonpos.2 (div_nonneg hc.le ht0.le))) (by positivity)
      _ = t ^ e := mul_one _

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-! ## The gradient of `P` in space-time -/

/-- `euclideanSq` is continuous. -/
theorem continuous_euclideanSq_gb : Continuous (fun v : Vec d => euclideanSq v) := by
  unfold euclideanSq dot
  fun_prop

/-- On every bounded cylinder in `(0, ∞) × ℝ^d`, `∇_x P(·, ·, y)` is (componentwise) in `L²`. -/
theorem memLp_greenDxP_cylinder (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d)
    {R t₀ t₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (ht : t₀ < t₁) (i : Fin d) :
    MemLp (fun z : Vec d × ℝ => DxP z.2 z.1 y i) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := by
  obtain ⟨u, hu, -⟩ := hP.solves_fst y R hR t₀ t₁ ht₀ ht
  refine (u.gradMemL2 i).ae_eq ?_
  have hm : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
    (measurableSet_ball' _ _).prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [(hu z hz).2]

/-- `∇_x P(·, ·, y)` is a.e.-measurable on `ℝ^d × (0, ∞)`. -/
theorem aemeasurable_greenDxP (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) :
    AEMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y) (volume.restrict (univ ×ˢ Ioi 0)) := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  set S : ℕ → Set (Vec d × ℝ) := fun n =>
    ball (0 : Vec d) (n + 1) ×ˢ Icc (1 / ((n : ℝ) + 1)) (n + 2) with hS
  have hcov : univ ×ˢ Ioi (0 : ℝ) ⊆ ⋃ n, S n := by
    rintro ⟨w, τ⟩ ⟨-, hτ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (euclideanNorm w) (max τ τ⁻¹))
    have h1 : euclideanNorm w < n + 1 := by
      linarith [le_max_left (euclideanNorm w) (max τ τ⁻¹)]
    have h2 : τ ≤ n + 1 := by
      linarith [le_max_left τ τ⁻¹, le_max_right (euclideanNorm w) (max τ τ⁻¹)]
    have h3 : τ⁻¹ ≤ n + 1 := by
      linarith [le_max_right τ τ⁻¹, le_max_right (euclideanNorm w) (max τ τ⁻¹)]
    refine mem_iUnion.2 ⟨n, ?_, ?_, by linarith⟩
    · show euclideanNorm (w - 0) < n + 1
      rwa [sub_zero]
    · rw [one_div]
      exact (inv_le_comm₀ (a := (n : ℝ) + 1) (by positivity) (Set.mem_Ioi.1 hτ)).2 h3
  have hS' : ∀ n, AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y i)
      (volume.restrict (S n)) := by
    intro n
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlt : 1 / ((n : ℝ) + 1) < n + 2 := by
      calc 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn1
        _ < n + 2 := by linarith
    exact (memLp_greenDxP_cylinder hP y (R := (n : ℝ) + 1) (t₀ := 1 / ((n : ℝ) + 1))
      (t₁ := n + 2) (by positivity) (by positivity) hlt i).aestronglyMeasurable
  exact ((aestronglyMeasurable_iUnion_iff.2 hS').mono_measure
    (Measure.restrict_mono hcov le_rfl)).aemeasurable

end Green

/-! ## Annuli around the pole -/

/-- The closed annulus `{w : δ ≤ |w - y| ≤ M}` around the pole `y`. -/
def poleAnnulus (y : Vec d) (δ M : ℝ) : Set (Vec d) :=
  {w | δ ≤ euclideanNorm (w - y) ∧ euclideanNorm (w - y) ≤ M}

private theorem continuous_euclideanNorm_geb : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem euclideanNorm_sub_le_geb (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have h := euclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

private theorem euclideanNorm_sub_comm_geb (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem euclideanNorm_sub_pos_geb {x y : Vec d} (h : x ≠ y) :
    0 < euclideanNorm (x - y) := by
  rcases (Real.sqrt_nonneg (euclideanSq (x - y))).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have h0 : euclideanSq (x - y) = 0 :=
      le_antisymm (Real.sqrt_eq_zero'.1 h'.symm) (euclideanSq_nonneg _)
    refine h (sub_eq_zero.1 (funext fun i => ?_))
    have hi : (x - y) i ^ 2 ≤ euclideanSq (x - y) := by
      simp only [euclideanSq, dot]
      have := Finset.single_le_sum (f := fun k => (x - y) k * (x - y) k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [sq] using this
    rw [h0] at hi
    show (x - y) i = 0
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hi (sq_nonneg _))

theorem measurableSet_poleAnnulus (y : Vec d) (δ M : ℝ) :
    MeasurableSet (poleAnnulus y δ M) := by
  have hc : Continuous fun w : Vec d => euclideanNorm (w - y) :=
    continuous_euclideanNorm_geb.comp (continuous_id.sub continuous_const)
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)

/-- A ball avoiding the pole lies in an annulus around it. -/
theorem ball_subset_poleAnnulus {x y : Vec d} {R : ℝ} :
    ball x R ⊆ poleAnnulus y (euclideanNorm (x - y) - R) (euclideanNorm (x - y) + R) := by
  intro w hw
  have hw' : euclideanNorm (w - x) < R := hw
  have h1 := euclideanNorm_sub_le_geb x w y
  have h2 := euclideanNorm_sub_le_geb w x y
  rw [euclideanNorm_sub_comm_geb x w] at h1
  exact ⟨by linarith, by linarith⟩

/-- A compact set avoiding the pole lies in an annulus around it with `δ > 0`. -/
theorem exists_poleAnnulus_of_isCompact {K : Set (Vec d)} (hK : IsCompact K) {y : Vec d}
    (hy : y ∉ K) : ∃ δ M : ℝ, 0 < δ ∧ K ⊆ poleAnnulus y δ M := by
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 0, one_pos, by simp [h]⟩
  have hc : Continuous fun w : Vec d => euclideanNorm (w - y) :=
    continuous_euclideanNorm_geb.comp (continuous_id.sub continuous_const)
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨w₁, -, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨euclideanNorm (w₀ - y), euclideanNorm (w₁ - y),
    euclideanNorm_sub_pos_geb fun h => hy (h ▸ hw₀), fun w hw => ⟨hmin hw, hmax hw⟩⟩

theorem volume_poleAnnulus_lt_top (y : Vec d) (δ M : ℝ) : volume (poleAnnulus y δ M) < ∞ := by
  refine lt_of_le_of_lt (measure_mono fun w hw => ?_) (volume_ball_lt_top y (M + 1))
  show euclideanNorm (w - y) < M + 1
  linarith [hw.2]

/-! ## The time integrals -/

/-- `DG(x, y) = ∫_0^∞ ∇_x P(t, x, y) dt` (componentwise), the gradient of `G` for `d ≥ 3`
(AKM.txt 20070). -/
def greenGradOf (DxP : ℝ → Vec d → Vec d → Vec d) (x y : Vec d) : Vec d :=
  fun i => ∫ t in Ioi (0 : ℝ), DxP t x y i

/-- The weighted space-time bound for `∇_x P(·, ·, y)` on the annuli around `y`:
`∫_A (∫_0^∞ |∂_i P(t, w, y)| dt)² dw < ∞` for every annulus `A = {δ ≤ |w - y| ≤ M}`, `δ > 0`. -/
def GreenGradientTimeSq (DxP : ℝ → Vec d → Vec d → Vec d) (y : Vec d) : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∀ i : Fin d,
    ∫⁻ w in poleAnnulus y δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ) ^ 2 ≠ ∞

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- The product measure `volume ⊗ volume|_(0,∞)` is `volume` restricted to `ℝ^d × (0, ∞)`. -/
theorem prod_restrict_Ioi_eq (S : Set (Vec d)) :
    (volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Vec d × ℝ)).restrict (S ×ˢ Ioi 0) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

/-- `∂_i P(·, ·, y)` is a.e.-strongly measurable for `volume|_S ⊗ volume|_(0,∞)`. -/
theorem aestronglyMeasurable_greenDxP_prod (hP : IsParabolicGreenFunction a P DxP DyP)
    (y : Vec d) (S : Set (Vec d)) (i : Fin d) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y i)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [prod_restrict_Ioi_eq]
  have h := (aemeasurable_greenDxP hP y).mono_measure
    (Measure.restrict_mono (prod_mono (subset_univ S) subset_rfl) le_rfl)
  exact ((measurable_pi_apply i).comp_aemeasurable h).aestronglyMeasurable

/-- The component `DG_i(·, y)` is a.e.-strongly measurable on every `S`. -/
theorem aestronglyMeasurable_greenGradOf (hP : IsParabolicGreenFunction a P DxP DyP)
    (y : Vec d) (S : Set (Vec d)) (i : Fin d) :
    AEStronglyMeasurable (fun w => greenGradOf DxP w y i) (volume.restrict S) :=
  (aestronglyMeasurable_greenDxP_prod hP y S i).integral_prod_right'

/-- **`DG(·, y) ∈ L²` on every annulus around `y`**, from the weighted time bound. -/
theorem memLp_greenGradOf_poleAnnulus (hP : IsParabolicGreenFunction a P DxP DyP)
    {y : Vec d} (hT : GreenGradientTimeSq DxP y) {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) :
    MemLp (fun w => greenGradOf DxP w y i) 2 (volume.restrict (poleAnnulus y δ M)) := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_greenGradOf hP y _ i)).2 ?_
  refine ⟨(aestronglyMeasurable_greenGradOf hP y _ i).pow 2, ?_⟩
  refine lt_of_le_of_lt ?_ (hT δ M hδ i).lt_top
  refine lintegral_mono fun w => ?_
  have h1 : ‖greenGradOf DxP w y i‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ :=
    enorm_integral_le_lintegral_enorm _
  calc ‖greenGradOf DxP w y i ^ 2‖ₑ = ‖greenGradOf DxP w y i‖ₑ ^ 2 := by
        rw [enorm_pow]
    _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ) ^ 2 := pow_le_pow_left' h1 2

/-- **The `H¹_loc` clause of Theorem 8.16 for `DG`**: `DG(·, y) ∈ L²(B_R(x))` for `R < |x - y|`. -/
theorem memLp_greenGradOf_ball (hP : IsParabolicGreenFunction a P DxP DyP)
    {y : Vec d} (hT : GreenGradientTimeSq DxP y) {x : Vec d} {R : ℝ}
    (hR : R < euclideanNorm (x - y)) (i : Fin d) :
    MemLp (fun w => greenGradOf DxP w y i) 2 (volume.restrict (ball x R)) :=
  (memLp_greenGradOf_poleAnnulus hP hT (by linarith) i).mono_measure
    (Measure.restrict_mono ball_subset_poleAnnulus le_rfl)

/-- `∫_A ∫_0^∞ |∂_i P(t, w, y)| dt dw < ∞` on every annulus around `y`. -/
theorem lintegral_greenDxP_poleAnnulus_ne_top {y : Vec d} (hT : GreenGradientTimeSq DxP y)
    {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ ≠ ∞ := by
  have hfin : volume (poleAnnulus y δ M) ≠ ∞ := (volume_poleAnnulus_lt_top y δ M).ne
  have hle : ∀ c : ℝ≥0∞, c ≤ 1 + c ^ 2 := fun c => by
    rcases le_total c 1 with h | h
    · exact h.trans le_self_add
    · calc c = c * 1 := (mul_one c).symm
        _ ≤ c * c := mul_le_mul' le_rfl h
        _ = c ^ 2 := (sq c).symm
        _ ≤ 1 + c ^ 2 := le_add_self
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun w => hle _)
  rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, one_mul]
  exact ENNReal.add_ne_top.2 ⟨hfin, hT δ M hδ i⟩

end Green

/-! ## `G = ∫_0^∞ P dt` for `d ≥ 3`, (8.49) -/

/-- For `d ≥ 3`, `G(x, y) = ∫_0^∞ P(t, x, y) dt`, (8.49). -/
theorem ellipticGreenOf_of_two_lt (hd : 2 < d) (Pt : ℝ → Vec d → Vec d → ℝ) (x y : Vec d) :
    ellipticGreenOf Pt x y = ∫ t in Ioi (0 : ℝ), Pt t x y := by
  simp only [ellipticGreenOf, hd, ↓reduceIte]

/-- The Nash–Aronson envelope at distance `δ` from the pole, `K t^{-d/2} exp(-αδ²/(4t))`. -/
def nashEnvelope (d : ℕ) (α K δ t : ℝ) : ℝ :=
  K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * δ ^ 2) / (4 * t))

theorem nashEnvelope_nonneg {α K δ t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) :
    0 ≤ nashEnvelope d α K δ t := by
  unfold nashEnvelope
  positivity

/-- For `d ≥ 3` the envelope is integrable on `(0, ∞)`: (8.47) makes (8.49) finite. -/
theorem integrableOn_nashEnvelope (hd : 2 < d) {α K δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    IntegrableOn (nashEnvelope d α K δ) (Ioi 0) := by
  set c := α * δ ^ 2 / 4 with hcdef
  have hc : 0 < c := by positivity
  have he : -(d : ℝ) / 2 < -1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set g : ℝ → ℝ := fun t => t ^ (-(d : ℝ) / 2) * Real.exp (-c / t) with hg
  have hcont : ContinuousOn g (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl ht0)).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht0))).continuousWithinAt
  have hint : IntegrableOn g (Ioi 0) := by
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    show ∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ < ∞
    refine lt_of_le_of_lt (le_of_eq ?_) (lintegral_rpow_mul_exp_neg_div_ne_top he hc).lt_top
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [hg]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have e : nashEnvelope d α K δ = fun t => K * g t := by
    funext t
    simp only [nashEnvelope, hg, hcdef]
    rw [show -(α * δ ^ 2) / (4 * t) = -(α * δ ^ 2 / 4) / t by ring]
    ring
  rw [e]
  exact hint.const_mul K

/-- (8.47) at distance at least `δ` from the pole. -/
theorem abs_green_le_nashEnvelope {P : ℝ → Vec d → Vec d → ℝ} {α K : ℝ}
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 ≤ α) {δ t : ℝ} (hδ : 0 ≤ δ)
    (ht : 0 < t) {w y : Vec d} (hw : δ ≤ euclideanNorm (w - y)) :
    |P t w y| ≤ nashEnvelope d α K δ t := by
  refine (hNA t w y ht).trans ?_
  unfold nashEnvelope
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : δ ^ 2 ≤ euclideanSq (w - y) := by
    have := pow_le_pow_left₀ hδ hw 2
    rwa [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)] at this
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hα) (by positivity)

/-- `ℝ^d \ {y}` has full measure (`d ≥ 1`). -/
theorem restrict_compl_singleton_vec (hd : 0 < d) (y : Vec d) :
    (volume : Measure (Vec d)).restrict {y}ᶜ = volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : NullSingletonClass (volume : Measure (Vec d)) := Measure.pi_nullSingletonClass'
  exact restrict_compl_singleton (μ := (volume : Measure (Vec d))) y

/-- A function integrable on every annulus around `y` is locally integrable on `ℝ^d \ {y}`. -/
theorem locallyIntegrableOn_compl_of_poleAnnulus {f : Vec d → ℝ} {y : Vec d}
    (hf : ∀ δ M : ℝ, 0 < δ → IntegrableOn f (poleAnnulus y δ M)) :
    LocallyIntegrableOn f {y}ᶜ := by
  intro x hx
  have hr : 0 < euclideanNorm (x - y) / 2 :=
    half_pos (euclideanNorm_sub_pos_geb (Set.mem_compl_singleton_iff.1 hx))
  refine ⟨ball x (euclideanNorm (x - y) / 2),
    mem_nhdsWithin_of_mem_nhds ((isOpen_ball x _).mem_nhds (mem_ball_self x hr)), ?_⟩
  exact (hf _ _ (by linarith)).mono_set ball_subset_poleAnnulus

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

theorem continuousOn_green_fst (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) :
    ContinuousOn (fun z : Vec d × ℝ => P z.2 z.1 y) (univ ×ˢ Ioi 0) :=
  hP.continuousOn.comp (Continuous.continuousOn
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))) fun _z hz =>
      ⟨hz.2, mem_univ _⟩

/-- `P(·, ·, y)` is a.e.-strongly measurable for `volume|_S ⊗ volume|_(0,∞)`. -/
theorem aestronglyMeasurable_green_prod (hP : IsParabolicGreenFunction a P DxP DyP)
    (y : Vec d) (S : Set (Vec d)) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => P z.2 z.1 y)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [prod_restrict_Ioi_eq]
  exact ((continuousOn_green_fst hP y).aestronglyMeasurable
    (MeasurableSet.univ.prod measurableSet_Ioi)).mono_measure
    (Measure.restrict_mono (prod_mono (subset_univ S) subset_rfl) le_rfl)

/-- `|G(w, y)| ≤ ∫_0^∞ K t^{-d/2} e^{-αδ²/(4t)} dt` for `|w - y| ≥ δ`. -/
theorem abs_ellipticGreenOf_le (hd : 2 < d) {α K : ℝ} (hNA : NashAronsonUpperBound P α K)
    (hK : 0 ≤ K) (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) {w y : Vec d}
    (hw : δ ≤ euclideanNorm (w - y)) :
    |ellipticGreenOf P w y| ≤ ∫ t in Ioi (0 : ℝ), nashEnvelope d α K δ t := by
  rw [ellipticGreenOf_of_two_lt hd, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_nashEnvelope hd hα hδ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact abs_green_le_nashEnvelope hNA hK hα.le hδ.le ht hw

/-- `G(·, y)` is integrable on every annulus around `y`. -/
theorem integrableOn_ellipticGreenOf_poleAnnulus (hd : 2 < d)
    (hP : IsParabolicGreenFunction a P DxP DyP) {α K : ℝ} (hNA : NashAronsonUpperBound P α K)
    (hK : 0 ≤ K) (hα : 0 < α) {y : Vec d} {δ M : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun w => ellipticGreenOf P w y) (poleAnnulus y δ M) := by
  have hm : AEStronglyMeasurable (fun w => ellipticGreenOf P w y)
      (volume.restrict (poleAnnulus y δ M)) := by
    simp only [ellipticGreenOf_of_two_lt hd]
    exact (aestronglyMeasurable_green_prod hP y _).integral_prod_right'
  refine IntegrableOn.of_bound (volume_poleAnnulus_lt_top y δ M) hm
    (∫ t in Ioi (0 : ℝ), nashEnvelope d α K δ t) ?_
  filter_upwards [ae_restrict_mem (measurableSet_poleAnnulus y δ M)] with w hw
  rw [Real.norm_eq_abs]
  exact abs_ellipticGreenOf_le hd hNA hK hα hδ hw.1

/-- `DG_i(·, y)` is integrable on every annulus around `y`. -/
theorem integrableOn_greenGradOf_poleAnnulus (hP : IsParabolicGreenFunction a P DxP DyP)
    {y : Vec d} (hT : GreenGradientTimeSq DxP y) {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) :
    IntegrableOn (fun w => greenGradOf DxP w y i) (poleAnnulus y δ M) := by
  have : IsFiniteMeasure (volume.restrict (poleAnnulus y δ M)) :=
    isFiniteMeasure_restrict.2 (volume_poleAnnulus_lt_top y δ M).ne
  exact (memLp_greenGradOf_poleAnnulus hP hT hδ i).integrable one_le_two

/-- For `ψ` bounded, a.e.-measurable and zero off an annulus around `y`, `∂_iP(t, x, y) ψ(x)` is
integrable in `(x, t) ∈ ℝ^d × (0, ∞)`. -/
theorem integrable_greenDxP_mul (hP : IsParabolicGreenFunction a P DxP DyP) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) {ψ : Vec d → ℝ}
    (hψm : AEStronglyMeasurable ψ volume) {C : ℝ} (hψC : ∀ x, |ψ x| ≤ C)
    (hψ0 : ∀ x, x ∉ poleAnnulus y δ M → ψ x = 0) :
    Integrable (fun z : Vec d × ℝ => DxP z.2 z.1 y i * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y i * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h := aestronglyMeasurable_greenDxP_prod hP y univ i
    rw [Measure.restrict_univ] at h
    exact h.mul (hψm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine ⟨hmeas, ?_⟩
  show ∫⁻ z, ‖DxP z.2 z.1 y i * ψ z.1‖ₑ
    ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) < ∞
  rw [lintegral_prod _ hmeas.enorm]
  have hpt : ∀ x, ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i * ψ x‖ₑ ≤
      (poleAnnulus y δ M).indicator (fun x => ENNReal.ofReal C *
        ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) x := by
    intro x
    by_cases hx : x ∈ poleAnnulus y δ M
    · rw [indicator_of_mem hx]
      calc ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i * ψ x‖ₑ
          = ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ * ‖ψ x‖ₑ := by simp only [enorm_mul]
        _ = (∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) * ‖ψ x‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) * ENNReal.ofReal C := by
            gcongr
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hψC x)
        _ = _ := mul_comm _ _
    · have h0 : (fun t => ‖DxP t x y i * ψ x‖ₑ) = fun _ => 0 := by
        funext t
        rw [hψ0 x hx, mul_zero, enorm_zero]
      rw [h0, lintegral_zero]
      exact bot_le
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_indicator (measurableSet_poleAnnulus y δ M),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_greenDxP_poleAnnulus_ne_top hT hδ i).lt_top

/-- `∫ DG_i(x, y) ψ(x) dx = ∫_0^∞ ∫ ∂_iP(t, x, y) ψ(x) dx dt` (Fubini). -/
theorem integral_greenGradOf_mul (hP : IsParabolicGreenFunction a P DxP DyP) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) {ψ : Vec d → ℝ}
    (hψm : AEStronglyMeasurable ψ volume) {C : ℝ} (hψC : ∀ x, |ψ x| ≤ C)
    (hψ0 : ∀ x, x ∉ poleAnnulus y δ M → ψ x = 0) :
    ∫ x, greenGradOf DxP x y i * ψ x = ∫ t in Ioi (0 : ℝ), ∫ x, DxP t x y i * ψ x :=
  (integral_congr_ae (ae_of_all _ fun x => (integral_mul_const (ψ x) _).symm)).trans
    (integral_integral_swap (f := fun x t => DxP t x y i * ψ x)
      (integrable_greenDxP_mul hP hT hδ i hψm hψC hψ0))

/-- `x ↦ DG_i(x, y) ψ(x)` is integrable. -/
theorem integrable_greenGradOf_mul (hP : IsParabolicGreenFunction a P DxP DyP) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) {δ M : ℝ} (hδ : 0 < δ) (i : Fin d) {ψ : Vec d → ℝ}
    (hψm : AEStronglyMeasurable ψ volume) {C : ℝ} (hψC : ∀ x, |ψ x| ≤ C)
    (hψ0 : ∀ x, x ∉ poleAnnulus y δ M → ψ x = 0) :
    Integrable (fun x => greenGradOf DxP x y i * ψ x) :=
  ((integrable_greenDxP_mul hP hT hδ i hψm hψC hψ0).integral_prod_left).congr
    (ae_of_all _ fun x => integral_mul_const (ψ x) _)

/-- **The weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y)`** (`d ≥ 3`, AKM.txt 20070),
given the weighted time bound `GreenGradientTimeSq`: Fubini in `(x, t)` and the weak gradient of
every slice `P(t, ·, y)`; (8.47) dominates `P` on the support of the test function. -/
theorem hasWeakGradient_ellipticGreenOf (hd : 2 < d) {α K : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) :
    HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) := by
  intro i
  refine ⟨locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_ellipticGreenOf_poleAnnulus hd hP hNA hK hα hδ,
    locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_greenGradOf_poleAnnulus hP hT hδ i, fun φ hφ => ?_⟩
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_poleAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton y))
  -- the test function and its derivative
  have hφc : Continuous φ := hφ.1.continuous
  have hφ'c : Continuous fun x => coordinateDerivative i φ x := by
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hφ'0 : ∀ x, x ∉ T → coordinateDerivative i φ x = 0 := by
    intro x hx
    have h0 : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    show fderiv ℝ φ x (unitVector i) = 0
    rw [h0, zero_apply]
  have hφ0 : ∀ x, x ∉ T → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C₁, hC₁⟩ := hTc.exists_bound_of_continuousOn hφ'c.continuousOn
  obtain ⟨C₂, hC₂⟩ := hTc.exists_bound_of_continuousOn hφc.continuousOn
  have hb₁ : ∀ x ∈ T, |coordinateDerivative i φ x| ≤ max C₁ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₁ x hx; rwa [Real.norm_eq_abs] at this)
  have hb₂ : ∀ x ∈ T, |φ x| ≤ max C₂ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₂ x hx; rwa [Real.norm_eq_abs] at this)
  have hprod : (volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    have h := prod_restrict_Ioi_eq (d := d) univ
    rwa [Measure.restrict_univ] at h
  have hpos : ∀ᵐ z ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))),
      z.2 ∈ Ioi (0 : ℝ) := by
    rw [hprod]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with z hz
    exact hz.2
  -- integrability of `P(t, x, y) ∂_iφ(x)` in `(x, t)`
  have hF1 : Integrable (fun z : Vec d × ℝ => P z.2 z.1 y * coordinateDerivative i φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun z : Vec d × ℝ =>
        T.indicator (fun _ => max C₁ 0) z.1 * nashEnvelope d α K δ z.2)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Integrable.mul_prod ((integrable_indicator_iff hTc.measurableSet).2
        (integrableOn_const hTc.measure_lt_top.ne)) (integrableOn_nashEnvelope hd hα hδ)
    have hmeas : AEStronglyMeasurable
        (fun z : Vec d × ℝ => P z.2 z.1 y * coordinateDerivative i φ z.1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h := aestronglyMeasurable_green_prod hP y univ
      rw [Measure.restrict_univ] at h
      exact h.mul (hφ'c.comp continuous_fst).aestronglyMeasurable
    refine hg.mono' hmeas ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hzT : z.1 ∈ T
    · rw [indicator_of_mem hzT, mul_comm (max C₁ 0)]
      exact mul_le_mul (abs_green_le_nashEnvelope hNA hK hα.le hδ.le hz (hsub hzT).1)
        (hb₁ z.1 hzT) (abs_nonneg _) (nashEnvelope_nonneg hK hz)
    · rw [hφ'0 z.1 hzT, abs_zero, mul_zero, indicator_of_notMem hzT, zero_mul]
  have hφA : ∀ x, x ∉ poleAnnulus y δ M → φ x = 0 := fun x hx => hφ0 x fun h => hx (hsub h)
  have hφC : ∀ x, |φ x| ≤ max C₂ 0 := fun x => by
    by_cases hx : x ∈ T
    · exact hb₂ x hx
    · rw [hφ0 x hx, abs_zero]
      exact le_max_right _ _
  -- the weak gradient of every slice
  have hφU : IsSpatialTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hslice : ∀ t ∈ Ioi (0 : ℝ), ∫ x, P t x y * coordinateDerivative i φ x =
      -(∫ x, DxP t x y i * φ x) := by
    intro t ht
    have h := ((hR.1 t y ht) i).2.2 φ hφU
    simpa only [Measure.restrict_univ] using h
  rw [restrict_compl_singleton_vec (by omega) y]
  simp only [ellipticGreenOf_of_two_lt hd, greenGradOf]
  calc ∫ x, (∫ t in Ioi (0 : ℝ), P t x y) * coordinateDerivative i φ x
      = ∫ x, ∫ t in Ioi (0 : ℝ), P t x y * coordinateDerivative i φ x :=
        integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, P t x y * coordinateDerivative i φ x :=
        integral_integral_swap (f := fun x t => P t x y * coordinateDerivative i φ x) hF1
    _ = ∫ t in Ioi (0 : ℝ), -(∫ x, DxP t x y i * φ x) :=
        setIntegral_congr_fun measurableSet_Ioi hslice
    _ = -(∫ t in Ioi (0 : ℝ), ∫ x, DxP t x y i * φ x) := integral_neg _
    _ = -(∫ x, (∫ t in Ioi (0 : ℝ), DxP t x y i) * φ x) :=
        congrArg Neg.neg
          (integral_greenGradOf_mul hP hT hδ i hφc.aestronglyMeasurable hφC hφA).symm

/-! ## The weak divergence of `a DG(·, y)` -/

private theorem sq_apply_le_euclideanSq_geb (v : Vec d) (j : Fin d) :
    v j ^ 2 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  have := Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ j)
  simpa [sq] using this

/-- The entries of a coefficient field are bounded by `|Λ|`. -/
theorem abs_coefficientField_apply_le (b : CoefficientField d Λ) (x : Vec d) (i j : Fin d) :
    |b x i j| ≤ |Λ| := by
  have h1 := euclideanSq_coefficient_mulVec_le_sq b x (Pi.single j 1)
  have h2 : euclideanSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    unfold euclideanSq dot
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h3 := sq_apply_le_euclideanSq_geb ((b x).mulVec (Pi.single j 1)) i
  have e : ((b x).mulVec (Pi.single j 1)) i = b x i j := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [e] at h3
  rw [h2, mul_one] at h1
  exact sq_le_sq.1 (h3.trans h1)

/-- For a symmetric coefficient field, `a(x)v · g = Σ_j v_j (a(x)g)_j`. -/
theorem dot_coefficientField_mulVec (b : CoefficientField d Λ) (x v g : Vec d) :
    dot ((b x).mulVec v) g = ∑ j, v j * ((b x).mulVec g) j := by
  have hs : (b x).transpose = b x := b.symmetric x
  show dotProduct ((b x).mulVec v) g = dotProduct v ((b x).mulVec g)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

/-- `volume ⊗ volume|_I` is `volume` restricted to `ℝ^d × I`. -/
theorem prod_restrict_univ_eq (I : Set ℝ) :
    (volume : Measure (Vec d)).prod (volume.restrict I) =
      (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ I) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The envelope tends to `0` along `t = 1/(n + 1)`. -/
theorem tendsto_nashEnvelope_zero {α K δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => nashEnvelope d α K δ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) (α * δ ^ 2 / 4)
    (by positivity)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e1 : (1 / ((n : ℝ) + 1)) ^ (-(d : ℝ) / 2) = ((n : ℝ) + 1) ^ ((d : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow hn.le, neg_div, Real.rpow_neg hn.le, inv_inv]
  have e2 : -(α * δ ^ 2) / (4 * (1 / ((n : ℝ) + 1))) = -(α * δ ^ 2 / 4) * ((n : ℝ) + 1) := by
    rw [mul_one_div, div_div_eq_mul_div]
    ring
  show K * (((n : ℝ) + 1) ^ ((d : ℝ) / 2) * Real.exp (-(α * δ ^ 2 / 4) * ((n : ℝ) + 1))) =
    K * (1 / ((n : ℝ) + 1)) ^ (-(d : ℝ) / 2) * Real.exp (-(α * δ ^ 2) / (4 * (1 / ((n : ℝ) + 1))))
  rw [e1, e2, mul_assoc]

/-- The envelope tends to `0` along `t = n + 2`. -/
theorem tendsto_nashEnvelope_top (hd : 0 < d) {α K δ : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => nashEnvelope d α K δ ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ => K * ((n : ℝ) + 2) ^ (-(d : ℝ) / 2))
    (fun n => nashEnvelope_nonneg hK (by positivity)) (fun n => ?_) ?_
  · unfold nashEnvelope
    have hexp : Real.exp (-(α * δ ^ 2) / (4 * ((n : ℝ) + 2))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
    calc K * ((n : ℝ) + 2) ^ (-(d : ℝ) / 2) * Real.exp (-(α * δ ^ 2) / (4 * ((n : ℝ) + 2)))
        ≤ K * ((n : ℝ) + 2) ^ (-(d : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := mul_one _
  · have hd' : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.2 hd
      positivity
    have h2 := ((tendsto_rpow_neg_atTop hd').comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul K
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, neg_div]

/-- **`∇·(a DG(·, y)) = 0` weakly on `ℝ^d \ {y}`** (`d ≥ 3`), given the weighted time bound
`GreenGradientTimeSq`. For a test function `φ` and `k(τ) = ∫ a∇ₓP(τ, ·, y)·∇φ`: the slice identity
`∫ P(t)φ - ∫ P(s)φ = -∫_s^t k` of the equation (E.1) for `P(·, ·, y)` (`PDE.Parabolic.weak_slice`),
`∫ P(τ)φ → 0` as `τ → 0` and `τ → ∞` by (8.47) since `φ` vanishes near `y`, and
`∫ a DG·∇φ = ∫_0^∞ k` by Fubini. -/
theorem hasWeakDivergence_greenGradOf (hd : 2 < d) {α K : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K)
    (hα : 0 < α) {y : Vec d} (hT : GreenGradientTimeSq DxP y) :
    HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (greenGradOf DxP x y)) (fun _ => 0) := by
  have hd0 : 0 < d := by omega
  refine ⟨fun i => locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ => ?_,
    locallyIntegrableOn_compl_of_poleAnnulus fun δ M _ => integrableOn_zero,
    fun φ hφ => ?_⟩
  · have h : IntegrableOn (fun x => ∑ j, a x i j * greenGradOf DxP x y j) (poleAnnulus y δ M) :=
      integrable_finsetSum _ fun j _ =>
        Integrable.bdd_mul (c := |Λ|) (integrableOn_greenGradOf_poleAnnulus hP hT hδ j)
          ((a.locally_integrable i j).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            exact abs_coefficientField_apply_le a x i j)
    exact h
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_poleAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton y))
  have hAm : MeasurableSet (poleAnnulus y δ M) := measurableSet_poleAnnulus y δ M
  have hφc : Continuous φ := hφ.1.continuous
  have hφ0 : ∀ x, x ∉ T → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hφA : ∀ x, x ∉ poleAnnulus y δ M → φ x = 0 := fun x hx => hφ0 x fun h => hx (hsub h)
  -- the gradient of `φ`
  have hgc : ∀ k : Fin d, Continuous fun x => gradient φ x k := fun k => by
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hg0 : ∀ x, x ∉ T → gradient φ x = 0 := by
    intro x hx
    have h0 : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    funext k
    show fderiv ℝ φ x (unitVector k) = 0
    rw [h0, zero_apply]
  have hgb : ∀ k : Fin d, ∃ C, ∀ x, |gradient φ x k| ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hTc.exists_bound_of_continuousOn (hgc k).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ T
    · exact le_max_of_le_left (by have := hC x hx; rwa [Real.norm_eq_abs] at this)
    · rw [hg0 x hx]
      simp
  choose Cg hCg using hgb
  -- `ψ_j = (a∇φ)_j`
  set ψ : Fin d → Vec d → ℝ := fun j x => ((a x).mulVec (gradient φ x)) j with hψdef
  have hψm : ∀ j, AEStronglyMeasurable (ψ j) volume := fun j => by
    show AEStronglyMeasurable (fun x => ∑ k, a x j k * gradient φ x k) volume
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (a.locally_integrable j k).aestronglyMeasurable.mul (hgc k).aestronglyMeasurable
  have hψC : ∀ j x, |ψ j x| ≤ ∑ k, |Λ| * Cg k := fun j x => by
    show |∑ k, a x j k * gradient φ x k| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_coefficientField_apply_le a x j k) (hCg k x) (abs_nonneg _)
      (abs_nonneg _)
  have hψ0 : ∀ j x, x ∉ poleAnnulus y δ M → ψ j x = 0 := fun j x hx => by
    show ((a x).mulVec (gradient φ x)) j = 0
    rw [hg0 x fun h => hx (hsub h), Matrix.mulVec_zero, Pi.zero_apply]
  have hint : ∀ j, Integrable (fun z : Vec d × ℝ => DxP z.2 z.1 y j * ψ j z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := fun j =>
    integrable_greenDxP_mul hP hT hδ j (hψm j) (hψC j) (hψ0 j)
  have hintR : ∀ j, IntegrableOn (fun z : Vec d × ℝ => DxP z.2 z.1 y j * ψ j z.1)
      (univ ×ˢ Ioi 0) := fun j => by
    have h := hint j
    rwa [prod_restrict_univ_eq] at h
  have hkint : IntegrableOn (fun τ => ∑ j, ∫ x, DxP τ x y j * ψ j x) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => (hint j).integral_prod_right
  -- the left side is `∫_0^∞ k`
  have hLHS : ∫ x, dot ((a x).mulVec (greenGradOf DxP x y)) (gradient φ x) =
      ∫ τ in Ioi (0 : ℝ), ∑ j, ∫ x, DxP τ x y j * ψ j x := by
    calc ∫ x, dot ((a x).mulVec (greenGradOf DxP x y)) (gradient φ x)
        = ∫ x, ∑ j, greenGradOf DxP x y j * ψ j x :=
          integral_congr_ae (ae_of_all _ fun x => dot_coefficientField_mulVec a x _ _)
      _ = ∑ j, ∫ x, greenGradOf DxP x y j * ψ j x :=
          integral_finsetSum _ fun j _ =>
            integrable_greenGradOf_mul hP hT hδ j (hψm j) (hψC j) (hψ0 j)
      _ = ∑ j, ∫ τ in Ioi (0 : ℝ), ∫ x, DxP τ x y j * ψ j x :=
          Finset.sum_congr rfl fun j _ =>
            integral_greenGradOf_mul hP hT hδ j (hψm j) (hψC j) (hψ0 j)
      _ = ∫ τ in Ioi (0 : ℝ), ∑ j, ∫ x, DxP τ x y j * ψ j x :=
          (integral_finsetSum _ fun j _ => (hint j).integral_prod_right).symm
  -- a ball containing the support
  set R := euclideanNorm y + |M| + 1 with hRdef
  have hR : 0 < R := by
    have := Real.sqrt_nonneg (euclideanSq y)
    have := abs_nonneg M
    show 0 < euclideanNorm y + |M| + 1
    unfold euclideanNorm
    linarith
  have hAR : poleAnnulus y δ M ⊆ ball (0 : Vec d) R := fun w hw => by
    have h1 := euclideanNorm_sub_le_geb w y 0
    simp only [sub_zero] at h1
    show euclideanNorm (w - 0) < R
    rw [sub_zero]
    linarith [hw.2, le_abs_self M]
  -- the slice identity on `(s, t]`
  have hslice : ∀ s t : ℝ, 0 < s → s < t →
      (∫ x, P t x y * φ x) - (∫ x, P s x y * φ x) =
        -(∫ τ in Ioc s t, ∑ j, ∫ x, DxP τ x y j * ψ j x) := by
    intro s t hs hst
    obtain ⟨u, hu1, hu2⟩ := hP.solves_fst y R hR s t hs hst
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    obtain ⟨-, hid⟩ := PDE.Parabolic.weak_slice d 1 (max Λ 1) (ball (0 : Vec d) R)
      (isOpen_ball 0 R) (Icc s t) ordConnected_Icc (fun z => a z.1)
      (isParabolicCoeff_coefficientField a _ _) u
      (isParabolicWeakSolution_of_isParabolicSolution a hu2) φ hφ1 hφ.2.1 (hsub.trans hAR) s t
      (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
    have hsl : ∀ τ ∈ Icc s t, ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) * φ x =
        ∫ x, P τ x y * φ x := by
      intro τ hτ
      have e : ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) * φ x =
          ∫ x in ball (0 : Vec d) R, P τ x y * φ x :=
        setIntegral_congr_fun (measurableSet_ball' 0 R) fun x hx => by
          rw [(hu1 (x, τ) ⟨hx, hτ⟩).1]
      rw [e]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφA x fun h' => hx (hAR h'), mul_zero]
    have hIoc : Ioc s t ⊆ Ioi 0 := fun τ hτ => (hs.trans hτ.1 : (0 : ℝ) < τ)
    rw [← hsl t (right_mem_Icc.2 hst.le), ← hsl s (left_mem_Icc.2 hst.le), hid]
    congr 1
    have hm : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc s t) :=
      (measurableSet_ball' 0 R).prod measurableSet_Ioc
    calc _ = ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, ∑ j, DxP z.2 z.1 y j * ψ j z.1 :=
          setIntegral_congr_fun hm fun z hz => by
            have e := (hu1 z ⟨hz.1, Ioc_subset_Icc_self hz.2⟩).2
            show dot ((a z.1).mulVec (u.grad z)) (gradient φ z.1) = _
            rw [e]
            exact dot_coefficientField_mulVec a z.1 _ _
      _ = ∫ z in univ ×ˢ Ioc s t, ∑ j, DxP z.2 z.1 y j * ψ j z.1 :=
          (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (MeasurableSet.univ.prod measurableSet_Ioc) (prod_mono (subset_univ _) subset_rfl)
            fun z hz => by
              have hz1 : z.1 ∉ ball (0 : Vec d) R := fun h' => hz.2 ⟨h', hz.1.2⟩
              exact Finset.sum_eq_zero fun j _ => by
                rw [hψ0 j z.1 fun h' => hz1 (hAR h'), mul_zero]).symm
      _ = ∑ j, ∫ z in univ ×ˢ Ioc s t, DxP z.2 z.1 y j * ψ j z.1 :=
          integral_finsetSum _ fun j _ =>
            (hintR j).mono_set (prod_mono subset_rfl hIoc)
      _ = ∑ j, ∫ τ in Ioc s t, ∫ x, DxP τ x y j * ψ j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← prod_restrict_univ_eq]
          refine integral_prod_symm _ ?_
          rw [prod_restrict_univ_eq]
          exact (hintR j).mono_set (prod_mono subset_rfl hIoc)
      _ = ∫ τ in Ioc s t, ∑ j, ∫ x, DxP τ x y j * ψ j x :=
          (integral_finsetSum _ fun j _ =>
            IntegrableOn.mono_set (hint j).integral_prod_right hIoc).symm
  -- the slices tend to `0` at `0` and at `∞`
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφ.2.1
  have hbound : ∀ τ, 0 < τ →
      ‖∫ x, P τ x y * φ x‖ ≤ volume.real (poleAnnulus y δ M) * (Cφ * nashEnvelope d α K δ τ) := by
    intro τ hτ
    have hpt : ∀ x, ‖P τ x y * φ x‖ ≤
        (poleAnnulus y δ M).indicator (fun _ => Cφ * nashEnvelope d α K δ τ) x := by
      intro x
      by_cases hx : x ∈ poleAnnulus y δ M
      · rw [indicator_of_mem hx, norm_mul, mul_comm]
        exact mul_le_mul (hCφ x) (by
          rw [Real.norm_eq_abs]
          exact abs_green_le_nashEnvelope hNA hK hα.le hδ.le hτ hx.1) (norm_nonneg _)
          ((norm_nonneg _).trans (hCφ x))
      · rw [indicator_of_notMem hx, hφA x hx, mul_zero, norm_zero]
    calc ‖∫ x, P τ x y * φ x‖
        ≤ ∫ x, (poleAnnulus y δ M).indicator (fun _ => Cφ * nashEnvelope d α K δ τ) x :=
          norm_integral_le_of_norm_le ((integrable_indicator_iff hAm).2
            (integrableOn_const (volume_poleAnnulus_lt_top y δ M).ne)) (ae_of_all _ hpt)
      _ = _ := by rw [integral_indicator_const _ hAm, smul_eq_mul]
  have hlim0 : Tendsto (fun n : ℕ => ∫ x, P (1 / ((n : ℝ) + 1)) x y * φ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hbound _ (by positivity)) ?_
    have h := (tendsto_nashEnvelope_zero (d := d) (K := K) hα hδ).const_mul Cφ
      |>.const_mul (volume.real (poleAnnulus y δ M))
    simpa only [mul_zero] using h
  have hlimT : Tendsto (fun n : ℕ => ∫ x, P ((n : ℝ) + 2) x y * φ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hbound _ (by positivity)) ?_
    have h := (tendsto_nashEnvelope_top (d := d) (δ := δ) hd0 hK hα.le).const_mul Cφ
      |>.const_mul (volume.real (poleAnnulus y δ M))
    simpa only [mul_zero] using h
  -- the windows `(1/(n+1), n+2]` exhaust `(0, ∞)`
  have hmono : Monotone fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact Ioc_subset_Ioc (one_div_le_one_div_of_le (by positivity) (by linarith))
      (by linarith)
  have hunion : (⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2)) = Ioi 0 := by
    ext τ
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n, hn, -⟩
      exact lt_trans (by positivity) hn
    · intro hτ
      obtain ⟨n, hn⟩ := exists_nat_gt (max τ τ⁻¹)
      refine ⟨n, ?_, by linarith [le_max_left τ τ⁻¹]⟩
      rw [one_div_lt (by positivity) hτ, one_div]
      linarith [le_max_right τ τ⁻¹]
  have hlimI := tendsto_setIntegral_of_monotone (fun n => measurableSet_Ioc) hmono
    (by rw [hunion]; exact hkint)
  rw [hunion] at hlimI
  have hlimH : Tendsto (fun n : ℕ => -(∫ τ in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2),
      ∑ j, ∫ x, DxP τ x y j * ψ j x)) atTop (𝓝 0) := by
    refine Tendsto.congr (fun n => hslice _ _ (by positivity) ?_) (by simpa using hlimT.sub hlim0)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hzero := tendsto_nhds_unique hlimH hlimI.neg
  rw [restrict_compl_singleton_vec hd0 y]
  simp only [zero_mul, integral_zero, neg_zero]
  rw [hLHS]
  linarith

/-! ## Joint measurability of `DG` -/

/-- `∂_xP(t, x, y)` is jointly a.e.-strongly measurable in `((x, y), t) ∈ (ℝ^d × ℝ^d) × (0, ∞)`.
The Green function of Proposition E.1 satisfies this by its construction (to be bridged with
Appendix E); `IsParabolicGreenRegular` gives `∂_xP` only through weak gradients, which do not fix a
jointly measurable representative. -/
def GreenGradJointMeasurable (DxP : ℝ → Vec d → Vec d → Vec d) : Prop :=
  ∀ i : Fin d, AEStronglyMeasurable (fun q : (Vec d × Vec d) × ℝ => DxP q.2 q.1.1 q.1.2 i)
    ((volume : Measure (Vec d × Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))

/-- `(x, y) ↦ DG(x, y)` is jointly a.e.-strongly measurable. -/
theorem aestronglyMeasurable_greenGradOf_joint (hJ : GreenGradJointMeasurable DxP) :
    AEStronglyMeasurable (fun q : Vec d × Vec d => greenGradOf DxP q.1 q.2) volume := by
  refine (aemeasurable_pi_iff.2 fun i => ?_).aestronglyMeasurable
  exact (hJ i).integral_prod_right'.aemeasurable

end Green

end QSH
