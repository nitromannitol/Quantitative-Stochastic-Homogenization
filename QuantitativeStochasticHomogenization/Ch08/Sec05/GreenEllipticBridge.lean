import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling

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

open MeasureTheory Set Filter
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
  have hAm : MeasurableSet (poleAnnulus y δ M) := measurableSet_poleAnnulus y δ M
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
  -- integrability of `∂_iP(t, x, y) φ(x)` in `(x, t)`
  have hF2 : Integrable (fun z : Vec d × ℝ => DxP z.2 z.1 y i * φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y i * φ z.1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h := aestronglyMeasurable_greenDxP_prod hP y univ i
      rw [Measure.restrict_univ] at h
      exact h.mul (hφc.comp continuous_fst).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    show ∫⁻ z, ‖DxP z.2 z.1 y i * φ z.1‖ₑ
      ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) < ∞
    rw [lintegral_prod _ hmeas.enorm]
    have hpt : ∀ x, ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i * φ x‖ₑ ≤
        (poleAnnulus y δ M).indicator (fun x => ENNReal.ofReal (max C₂ 0) *
          ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) x := by
      intro x
      by_cases hx : x ∈ T
      · rw [indicator_of_mem (hsub hx)]
        calc ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i * φ x‖ₑ
            = ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ * ‖φ x‖ₑ := by simp only [enorm_mul]
          _ = (∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) * ‖φ x‖ₑ :=
              lintegral_mul_const' _ _ enorm_ne_top
          _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖DxP t x y i‖ₑ) * ENNReal.ofReal (max C₂ 0) := by
              gcongr
              rw [Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (hb₂ x hx)
          _ = _ := mul_comm _ _
      · have h0 : (fun t => ‖DxP t x y i * φ x‖ₑ) = fun _ => 0 := by
          funext t
          rw [hφ0 x hx, mul_zero, enorm_zero]
        rw [h0, lintegral_zero]
        exact bot_le
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_indicator hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_greenDxP_poleAnnulus_ne_top hT hδ i).lt_top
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
    _ = -(∫ x, ∫ t in Ioi (0 : ℝ), DxP t x y i * φ x) :=
        congrArg Neg.neg
          (integral_integral_swap (f := fun x t => DxP t x y i * φ x) hF2).symm
    _ = -(∫ x, (∫ t in Ioi (0 : ℝ), DxP t x y i) * φ x) :=
        congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => integral_mul_const _ _))

end Green

end QSH
