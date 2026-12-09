import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary

/-!
# Lemma C.8, the estimate (C.18): the volume factor

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Lemma C.8 and its proof (lines 29044-29047 of the text): "The proof of (C.18) is
similar to that of Lemma C.2. Note that we have control on the volume factor
`|B_r(z) ∩ U|/|B_{r/2}(z) ∩ U|` by `κ_U < ∞` since `U` is Lipschitz."

`boundaryCaccioppoli` gives (C.18) with the constant `C² = (|V|/|W|) · 2 (256 D + 2 D² + 16384 Λ)`,
`V = B_r(z) ∩ U`, `W = B_{r/2}(z) ∩ U`. This file bounds the volume factor:
* `volume_ball_inter_le_kappa_sq`: by `κ_U` of (C.13), `|B_r(z) ∩ U| ≤ κ_U² |B_{r/2}(z) ∩ U|`
  for `z ∈ ∂U` (two doubling steps at a point of `U` near `z`), and
  `boundaryCaccioppoli_of_kappa` is (C.18) with the constant `C(d, Λ, κ_U)`, as printed;
* `boundaryCaccioppoli_of_density`: by the interior density `|B_r(z) ∩ U| ≥ c |B_r|`
  (`HasBoundaryDensity`), the form used by the global reverse Hölder inequality.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Interior and exterior density of `U` at its boundary up to the scale `R₀`:
`c |B_r| ≤ |B_r(z) ∩ U|` and `c |B_r| ≤ |B_r(z) \ U|` for `z ∈ ∂U` and `0 < r ≤ R₀`. -/
def HasBoundaryDensity (U : Set (Vec d)) (c R₀ : ℝ) : Prop :=
  ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r → r ≤ R₀ →
    c * volume.real (ball z r) ≤ volume.real (ball z r ∩ U) ∧
      c * volume.real (ball z r) ≤ volume.real (ball z r \ U)

/-- The constant `(2^d/c · 2 (256 D + 2 D² + 16384 Λ))^{1/2}` of (C.18) on a domain with boundary
density `c`, `D = caccioppoliTestConstant d`. -/
def boundaryCaccioppoliConstant (d : ℕ) (Λ c : ℝ) : ℝ :=
  Real.sqrt (2 ^ d / c * (2 * (256 * caccioppoliTestConstant d +
    2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ)))

/-- The constant of (C.18) is positive. -/
theorem boundaryCaccioppoliConstant_pos (d : ℕ) {Λ c : ℝ} (hΛ : 1 ≤ Λ) (hc : 0 < c) :
    0 < boundaryCaccioppoliConstant d Λ c := by
  have := caccioppoliTestConstant_nonneg d
  exact Real.sqrt_pos.mpr (by positivity)

/-- **(C.18) on a domain with boundary density.** If `U` has boundary density `c` up to `R₀`,
then for `z ∈ ∂U` and `r/2 ≤ R₀`, `|B_{r/2}(z) ∩ U| > 0` and
`‖∇u‖_{L̲²(B_{r/2}(z) ∩ U)} ≤ C (r^{-1} ‖u‖_{L̲²(B_r(z) ∩ U)} + ‖h‖_{H̲^{-1}(B_r(z) ∩ U)})` with
`C = boundaryCaccioppoliConstant d Λ c`. -/
theorem boundaryCaccioppoli_of_density (hd : 0 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (a : CoefficientField d Λ) {u : Vec d → ℝ} {g : Vec d → Vec d}
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : H01 U u g) (hf : MemLp f 2 (volume.restrict U))
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x))
    {c R₀ : ℝ} (hc : 0 < c) (hden : HasBoundaryDensity U c R₀) {z : Vec d} (hz : z ∈ frontier U)
    {r : ℝ} (hr : 0 < r) (hrR : r / 2 ≤ R₀) :
    ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
        ENNReal.ofReal (boundaryCaccioppoliConstant d Λ c) *
          (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
            negativeSobolevOneNorm 2 (ball z r ∩ U) f F) ∧
      volume (ball z (r / 2) ∩ U) ≠ 0 := by
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hD := caccioppoliTestConstant_nonneg d
  set B₁ := 2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
    16384 * Λ) with hB₁
  have hr2 : 0 < r / 2 := by linarith
  rw [boundaryCaccioppoliConstant, ← hB₁]
  have hdz := (hden z hz (r / 2) hr2 hrR).1
  have hBpos : 0 < volume.real (ball z (r / 2)) := by
    rw [volume_real_ball_eq_unit z hr2]
    positivity
  have hWpos : 0 < volume.real (ball z (r / 2) ∩ U) := lt_of_lt_of_le (by positivity) hdz
  have hW0 : volume (ball z (r / 2) ∩ U) ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hWpos
    exact lt_irrefl _ hWpos
  have hVt : volume (ball z r ∩ U) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [ball_eq_euclideanBall z hr]
    exact PDE.volume_euclideanBall_ne_top z hr.le
  have hBrt : volume (ball z r) ≠ ⊤ := by
    rw [ball_eq_euclideanBall z hr]
    exact PDE.volume_euclideanBall_ne_top z hr.le
  have hWV : volume.real (ball z (r / 2) ∩ U) ≤ volume.real (ball z r ∩ U) :=
    measureReal_mono (inter_subset_inter_left U (ball_half_subset z)) hVt
  have hVB : volume.real (ball z r ∩ U) ≤ volume.real (ball z r) :=
    measureReal_mono inter_subset_left hBrt
  have hratio : volume.real (ball z r ∩ U) / volume.real (ball z (r / 2) ∩ U) ≤ 2 ^ d / c := by
    calc volume.real (ball z r ∩ U) / volume.real (ball z (r / 2) ∩ U)
        ≤ volume.real (ball z r) / volume.real (ball z (r / 2) ∩ U) :=
          div_le_div_of_nonneg_right hVB hWpos.le
      _ ≤ volume.real (ball z r) / (c * volume.real (ball z (r / 2))) :=
          div_le_div_of_nonneg_left measureReal_nonneg (by positivity) hdz
      _ = 2 ^ d / c := by
          have e : (r / 2) ^ d * 2 ^ d = r ^ d := by
            rw [← mul_pow, div_mul_cancel₀ r two_ne_zero]
          rw [volume_real_ball_eq_unit z hr, volume_real_ball_eq_unit z hr2,
            div_eq_div_iff (by positivity) hc.ne']
          linear_combination (-(c * ω)) * e
  have h := boundaryCaccioppoli (by omega) hΛ hUo a hu hf hF hdiv z hr hW0
  refine ⟨h.trans ?_, hW0⟩
  gcongr ENNReal.ofReal ?_ * _
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hratio (by positivity))

/-- **The volume factor by `κ_U`** (proof of Lemma C.8): if `κ_U < ∞`, then for `z ∈ ∂U` and
`r > 0`, `|B_r(z) ∩ U| ≤ κ_U² |B_{r/2}(z) ∩ U|`. With `y ∈ U`, `|y - z| < r/5`, and
`s = r + |y - z|`: `B_r(z) ⊆ B_s(y)`, two doubling steps of (C.13) at `y`, and
`B_{s/4}(y) ⊆ B_{r/2}(z)`. -/
theorem volume_ball_inter_le_kappa_sq {U : Set (Vec d)} (hUo : IsOpen U)
    {z : Vec d} (hz : z ∈ frontier U) {r : ℝ} (hr : 0 < r) :
    volume (ball z r ∩ U) ≤ kappaConstant U ^ 2 * volume (ball z (r / 2) ∩ U) := by
  obtain ⟨y, hyB, hy⟩ := mem_closure_iff.mp (frontier_subset_closure hz) (ball z (r / 5))
    (isOpen_ball z _) (QSH.mem_ball_self z (by positivity))
  set δ := euclideanNorm (y - z) with hδ
  have hδr : δ < r / 5 := hyB
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  set s := r + δ with hs
  have hs0 : 0 < s := by positivity
  -- one doubling step of (C.13) at `y ∈ U`
  have hstep : ∀ t : ℝ, 0 < t →
      volume (ball y t ∩ U) ≤ kappaConstant U * volume (ball y (t / 2) ∩ U) := by
    intro t ht
    have h0 : volume (ball y (t / 2) ∩ U) ≠ 0 :=
      (((isOpen_ball y _).inter hUo).measure_pos volume
        ⟨y, QSH.mem_ball_self y (by positivity), hy⟩).ne'
    have ht' : volume (ball y (t / 2) ∩ U) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_ball_ne_top' y _) (measure_mono inter_subset_left)
    have hle : volume (ball y t ∩ U) / volume (ball y (t / 2) ∩ U) ≤ kappaConstant U := by
      unfold kappaConstant
      refine le_trans ?_ le_self_add
      exact le_iSup₂_of_le (f := fun z (_ : z ∈ U) => ⨆ (r : ℝ) (_ : 0 < r),
        volume (ball z r ∩ U) / volume (ball z (r / 2) ∩ U)) y hy
        (le_iSup₂_of_le (f := fun r (_ : 0 < r) =>
          volume (ball y r ∩ U) / volume (ball y (r / 2) ∩ U)) t ht le_rfl)
    exact (ENNReal.div_le_iff h0 ht').mp hle
  have h1 : ball z r ⊆ ball y s := fun x hx => by
    have hx' : euclideanNorm (x - z) < r := hx
    change euclideanNorm (x - y) < s
    have := euclideanNorm_sub_le_sub_add x y z
    rw [euclideanNorm_sub_comm z y] at this
    linarith
  have h4 : ball y (s / 2 / 2) ⊆ ball z (r / 2) := fun x hx => by
    have hx' : euclideanNorm (x - y) < s / 2 / 2 := hx
    change euclideanNorm (x - z) < r / 2
    have := euclideanNorm_sub_le_sub_add x z y
    linarith
  calc volume (ball z r ∩ U) ≤ volume (ball y s ∩ U) :=
        measure_mono (inter_subset_inter_left U h1)
    _ ≤ kappaConstant U * volume (ball y (s / 2) ∩ U) := hstep s hs0
    _ ≤ kappaConstant U * (kappaConstant U * volume (ball y (s / 2 / 2) ∩ U)) :=
        mul_le_mul_right (hstep (s / 2) (by positivity)) _
    _ ≤ kappaConstant U * (kappaConstant U * volume (ball z (r / 2) ∩ U)) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono (inter_subset_inter_left U h4)) _) _
    _ = kappaConstant U ^ 2 * volume (ball z (r / 2) ∩ U) := by ring

/-- **(C.18) with the volume factor controlled by `κ_U`**, as in the proof of Lemma C.8: for an
open set `U` with `κ_U < ∞`, `u ∈ H¹₀(U)` solving `-∇·(a∇u) = f + ∇·F` in `U`, `z ∈ ∂U` and
`r > 0`, `‖∇u‖_{L̲²(B_{r/2}(z) ∩ U)} ≤ C (r^{-1} ‖u‖_{L̲²(B_r(z) ∩ U)} + ‖h‖_{H̲^{-1}(B_r(z) ∩ U)})`
with `C² = κ_U² · 2 (256 D + 2 D² + 16384 Λ)`, `D = caccioppoliTestConstant d`. -/
theorem boundaryCaccioppoli_of_kappa (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hκ : kappaConstant U ≠ ⊤) (a : CoefficientField d Λ) {u : Vec d → ℝ}
    {g : Vec d → Vec d} {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : H01 U u g)
    (hf : MemLp f 2 (volume.restrict U)) (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x))
    {z : Vec d} (hz : z ∈ frontier U) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
      ENNReal.ofReal (Real.sqrt ((kappaConstant U).toReal ^ 2 *
        (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
          16384 * Λ)))) *
        (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
          negativeSobolevOneNorm 2 (ball z r ∩ U) f F) := by
  have hD := caccioppoliTestConstant_nonneg d
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨y, hyB, hy⟩ := mem_closure_iff.mp (frontier_subset_closure hz) (ball z (r / 2))
    (isOpen_ball z _) (QSH.mem_ball_self z hr2)
  have hW0 : volume (ball z (r / 2) ∩ U) ≠ 0 :=
    (((isOpen_ball z _).inter hUo).measure_pos volume ⟨y, hyB, hy⟩).ne'
  have hWt : volume (ball z (r / 2) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  have hWpos : 0 < volume.real (ball z (r / 2) ∩ U) := ENNReal.toReal_pos hW0 hWt
  have hratio : volume.real (ball z r ∩ U) / volume.real (ball z (r / 2) ∩ U) ≤
      (kappaConstant U).toReal ^ 2 := by
    rw [div_le_iff₀ hWpos, measureReal_def, measureReal_def]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top hκ) hWt)
      (volume_ball_inter_le_kappa_sq hUo hz hr)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow] at h
  refine (boundaryCaccioppoli hd hΛ hUo a hu hf hF hdiv z hr hW0).trans ?_
  gcongr ENNReal.ofReal ?_ * _
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hratio (by positivity))

end QSH
