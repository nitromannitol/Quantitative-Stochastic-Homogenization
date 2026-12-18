import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicDualNorm
import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicSkew
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Harmonic
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Forms
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Cutoffs
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch02.Sec03.HatNormAlgebra
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffProductRms

/-!
# Lemma 10.8: the Caccioppoli inequality in `S(U)` on triadic cubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 10.8, Steps 1-3. For `S = (S₁, S₂) ∈ S(□_{n+1})` write `S₁ = ∇u` and `g = S₂`, and let
`η` be a cutoff equal to one on `□_n` with support in the cube of relative side `1/2`.

* `lemma108_energy_core`: the energy identity obtained by testing `S ∈ S(U)` with
  `(∇(η²(u - ū)), ∇·(η²T))`, and the Cauchy–Schwarz and coercivity estimates, which give
  `∫ η²|S|² ≤ C ∫ |W|²` with `W = (-2(u - ū)∇η, η(∇h + c) - 2T∇η)`;
* `lemma108_W_energy_le`: the bound of `∫ |W|²` by the `L²` norms of `u - ū`, `∇h`, `h`, `T`;
* `lemma108_scale_estimate`, `lemma_10_8_scale`: the periodic decomposition of `η' g`, the
  bounds of `h`, `T`, `c` by the dual norm, Lemma 1.13 for `u - ū`, and the normalization to
  `‖S‖_{L̲²(□_n)} ≤ C 3^{-n} ‖S‖_{Ĥ̲⁻¹(□_{n+1})}`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The bilinear form `X'·A X`: linearity -/

private theorem dot_eq_dotProduct_aux (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

theorem representativePairing_add_left (m : Mat d) (p₁ q₁ p₂ q₂ p q : Vec d) :
    representativePairing m (p₁ + p₂) (q₁ + q₂) p q =
      representativePairing m p₁ q₁ p q + representativePairing m p₂ q₂ p q := by
  unfold representativePairing
  simp only [dot_eq_dotProduct_aux, Matrix.mulVec_add, add_dotProduct, sub_dotProduct]
  ring

theorem representativePairing_smul_left (m : Mat d) (t : ℝ) (p' q' p q : Vec d) :
    representativePairing m (t • p') (t • q') p q = t * representativePairing m p' q' p q := by
  unfold representativePairing
  simp only [dot_eq_dotProduct_aux, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

theorem representativePairing_smul_right (m : Mat d) (t : ℝ) (p' q' p q : Vec d) :
    representativePairing m p' q' (t • p) (t • q) = t * representativePairing m p' q' p q := by
  rw [representativePairing_comm, representativePairing_smul_left,
    representativePairing_comm m p q p' q']

/-- The splitting of the pairing of the test pair of Lemma 10.8:
`B((e² S - e W), S) = B(eS, eS) - B(W, eS)`. -/
theorem representativePairing_cutoff_split (m : Mat d) (e : ℝ) (S₁ S₂ W₁ W₂ : Vec d) :
    representativePairing m ((e * e) • S₁ + (-e) • W₁) ((e * e) • S₂ + (-e) • W₂) S₁ S₂ =
      representativePairing m (e • S₁) (e • S₂) (e • S₁) (e • S₂) -
        representativePairing m W₁ W₂ (e • S₁) (e • S₂) := by
  simp only [representativePairing_add_left, representativePairing_smul_left,
    representativePairing_smul_right]
  ring

/-! ## Elementary facts -/

private theorem lemma108_euclideanSq_eq_sum (w : Vec d) : euclideanSq w = ∑ i, w i ^ 2 := by
  simp only [euclideanSq, dot, sq]

private theorem lemma108_euclideanSq_nonneg (w : Vec d) : 0 ≤ euclideanSq w :=
  euclideanSq_nonneg w

theorem memLp_cont_bdd_mul {μ : Measure (Vec d)} {w f : Vec d → ℝ} (hw : Continuous w) {C : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => w x * f x) 2 μ :=
  MemLp.of_le_mul (c := C) hf (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

theorem memLp_mul_cont_bdd {μ : Measure (Vec d)} {w f : Vec d → ℝ} (hw : Continuous w) {C : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => f x * w x) 2 μ := by
  simpa only [mul_comm] using memLp_cont_bdd_mul hw hb hf

theorem memLp_smul_vec {μ : Measure (Vec d)} {e : Vec d → ℝ} (he : Continuous e) {C : ℝ}
    (hb : ∀ x, ‖e x‖ ≤ C) {f : Vec d → Vec d} (hf : MemLp f 2 μ) :
    MemLp (fun x => e x • f x) 2 μ :=
  MemLp.of_eval fun i => memLp_cont_bdd_mul he hb (hf.eval i)

theorem cubeCutoffGradConst_nonneg (d : ℕ) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    0 ≤ cubeCutoffGradConst d ρ₁ ρ₂ := by
  unfold cubeCutoffGradConst
  exact div_nonneg (mul_nonneg (by positivity) _root_.Homogenization.smoothTransitionProfile.derivBound_nonneg)
    (sub_nonneg.2 h)

/-- The constant of the gradient bound of the cutoff `η`. -/
def lemma108EtaGradConst (d : ℕ) : ℝ := cubeCutoffGradConst d (2 / 5) (1 / 2)

/-- The constant of the gradient bound of the cutoff `η'`. -/
def lemma108EtaOuterGradConst (d : ℕ) : ℝ := cubeCutoffGradConst d (7 / 10) (4 / 5)

/-- The bound `d (K / 3^m)²` of `|∇η|²`. -/
def lemma108EtaGradSq (d m : ℕ) : ℝ := d * (lemma108EtaGradConst d / (3 : ℝ) ^ m) ^ 2

theorem lemma108EtaGradSq_nonneg (d m : ℕ) : 0 ≤ lemma108EtaGradSq d m := by
  unfold lemma108EtaGradSq
  positivity

theorem lemma108EtaOuterGradConst_nonneg (d : ℕ) : 0 ≤ lemma108EtaOuterGradConst d :=
  cubeCutoffGradConst_nonneg d (by norm_num)

/-! ## The cutoff `η` and its square -/

theorem lemma108Eta_smooth (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lemma108Eta d m) :=
  cubeCutoff_smooth (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) (by norm_num) (by norm_num)

theorem lemma108Eta_hasCompactSupport (m : ℕ) : HasCompactSupport (lemma108Eta d m) :=
  cubeCutoff_hasCompactSupport (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) (by norm_num)
    (by norm_num)

theorem lemma108Eta_nonneg (m : ℕ) (x : Vec d) : 0 ≤ lemma108Eta d m x :=
  cubeCutoff_nonneg (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) x

theorem lemma108Eta_le_one (m : ℕ) (x : Vec d) : lemma108Eta d m x ≤ 1 :=
  cubeCutoff_le_one (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) x

theorem lemma108Eta_norm_le_one (m : ℕ) (x : Vec d) : ‖lemma108Eta d m x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (lemma108Eta_nonneg m x)]
  exact lemma108Eta_le_one m x

theorem lemma108Eta_tsupport_subset (m : ℕ) :
    tsupport (lemma108Eta d m) ⊆ cube (0 : Vec d) ((3 : ℝ) ^ m) := by
  have := tsupport_cubeCutoff_subset_cube (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2)
    (by norm_num) (by norm_num) (ρ := 1) (by norm_num)
  unfold lemma108Eta
  simpa using this

theorem lemma108Eta_abs_coordinateDerivative_le (m : ℕ) (i : Fin d) (x : Vec d) :
    |coordinateDerivative i (lemma108Eta d m) x| ≤ lemma108EtaGradConst d / (3 : ℝ) ^ m :=
  abs_coordinateDerivative_cubeCutoff_le (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2)
    (by norm_num) (by norm_num) i x

theorem lemma108Eta_euclideanSq_gradient_le (m : ℕ) (x : Vec d) :
    euclideanSq (gradient (lemma108Eta d m) x) ≤ lemma108EtaGradSq d m :=
  euclideanSq_gradient_cubeCutoff_le (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2)
    (by norm_num) (by norm_num) x

theorem lemma108Eta_continuous_coordinateDerivative (m : ℕ) (i : Fin d) :
    Continuous (coordinateDerivative i (lemma108Eta d m)) :=
  ((lemma108Eta_smooth (d := d) m).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The square `η²` of the cutoff `η`. -/
def lemma108EtaSq (d m : ℕ) : Vec d → ℝ := fun x => lemma108Eta d m x * lemma108Eta d m x

theorem lemma108EtaSq_smooth (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lemma108EtaSq d m) :=
  (lemma108Eta_smooth (d := d) m).mul (lemma108Eta_smooth (d := d) m)

theorem lemma108EtaSq_hasCompactSupport (m : ℕ) : HasCompactSupport (lemma108EtaSq d m) :=
  HasCompactSupport.intro (show IsCompact (tsupport (lemma108Eta d m)) from
    lemma108Eta_hasCompactSupport (d := d) m) fun x hx => by
    simp [lemma108EtaSq, image_eq_zero_of_notMem_tsupport hx]

theorem lemma108EtaSq_tsupport_subset (m : ℕ) :
    tsupport (lemma108EtaSq d m) ⊆ tsupport (lemma108Eta d m) :=
  tsupport_mul_subset_left (f := lemma108Eta d m) (g := lemma108Eta d m)

theorem lemma108EtaSq_norm_le (m : ℕ) (x : Vec d) : ‖lemma108EtaSq d m x‖ ≤ 1 := by
  have h0 := lemma108Eta_nonneg (d := d) m x
  have h1 := lemma108Eta_le_one (d := d) m x
  simp only [Real.norm_eq_abs, lemma108EtaSq]
  rw [abs_of_nonneg (mul_nonneg h0 h0)]
  nlinarith

theorem lemma108EtaSq_fderiv_bound (m : ℕ) : ∃ C, ∀ x, ‖fderiv ℝ (lemma108EtaSq d m) x‖ ≤ C :=
  ((lemma108EtaSq_smooth (d := d) m).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((lemma108EtaSq_hasCompactSupport (d := d) m).fderiv (𝕜 := ℝ))

theorem gradient_lemma108EtaSq (m : ℕ) (x : Vec d) :
    gradient (lemma108EtaSq d m) x = (2 * lemma108Eta d m x) • gradient (lemma108Eta d m) x := by
  have hd : Differentiable ℝ (lemma108Eta d m) :=
    (lemma108Eta_smooth (d := d) m).differentiable (by simp)
  funext i
  simp only [gradient, Pi.smul_apply, smul_eq_mul]
  have := coordinateDerivative_fun_mul hd hd i x
  show coordinateDerivative i (fun z => lemma108Eta d m z * lemma108Eta d m z) x = _
  rw [this]
  ring

/-! ## The cutoff `η'` -/

theorem lemma108EtaOuter_smooth (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lemma108EtaOuter d m) :=
  cubeCutoff_smooth (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5) (by norm_num) (by norm_num)

theorem lemma108EtaOuter_hasCompactSupport (m : ℕ) : HasCompactSupport (lemma108EtaOuter d m) :=
  cubeCutoff_hasCompactSupport (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5) (by norm_num)
    (by norm_num)

theorem lemma108EtaOuter_nonneg (m : ℕ) (x : Vec d) : 0 ≤ lemma108EtaOuter d m x :=
  cubeCutoff_nonneg (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5) x

theorem lemma108EtaOuter_le_one (m : ℕ) (x : Vec d) : lemma108EtaOuter d m x ≤ 1 :=
  cubeCutoff_le_one (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5) x

theorem lemma108EtaOuter_norm_le_one (m : ℕ) (x : Vec d) : ‖lemma108EtaOuter d m x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (lemma108EtaOuter_nonneg m x)]
  exact lemma108EtaOuter_le_one m x

theorem lemma108EtaOuter_euclideanSq_gradient_le (m : ℕ) (x : Vec d) :
    euclideanSq (gradient (lemma108EtaOuter d m) x) ≤
      d * (lemma108EtaOuterGradConst d / (3 : ℝ) ^ m) ^ 2 :=
  euclideanSq_gradient_cubeCutoff_le (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5)
    (by norm_num) (by norm_num) x

/-- Where `η ≠ 0` the cutoff `η'` is equal to one. -/
theorem lemma108EtaOuter_eq_one_of_eta_ne_zero {m : ℕ} {x : Vec d}
    (hx : lemma108Eta d m x ≠ 0) : lemma108EtaOuter d m x = 1 := by
  have hxt : x ∈ tsupport (lemma108Eta d m) := subset_tsupport _ (Function.mem_support.mpr hx)
  refine cubeCutoff_eq_one_of_forall_abs_le (by norm_num) (by norm_num) fun i => ?_
  have h := abs_le_of_mem_tsupport_cubeCutoff (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) (by norm_num)
    (by norm_num) hxt i
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  linarith

/-! ## From the elliptic regularity library to the coarse-graining library -/

/-- An `H¹₀(U)` function of the elliptic regularity library, on a set of finite measure, as an
`H¹₀(U)` function of the coarse-graining library. -/
def pdeH10ToCG {U : Set (Vec d)} (hU : volume U ≠ ⊤) (w : PDE.H10Function U) :
    _root_.Homogenization.H10Function U where
  toH1Function := H1.toH1Function' (H1.ofPDEH10Function hU w)
  approx := w.approx
  approx_smooth := w.approx_smooth
  approx_hasCompactSupport := w.approx_hasCompactSupport
  approx_support_subset := w.approx_support_subset
  tendsto_approx := w.tendsto_approx
  tendsto_approx_grad := w.tendsto_approx_grad

/-! ## The functions `W₁`, `W₂`, `σ` -/

/-- The first component `W₁ = -2 (u - ū) ∇η` of the vector `W` of Lemma 10.8, Step 3. -/
def lemma108W₁ (d m : ℕ) (v : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => -2 * v x * gradient (lemma108Eta d m) x i

/-- The second component `W₂ = η (∇h + c) - 2 T∇η` of the vector `W` of Lemma 10.8, Step 3. -/
def lemma108W₂ (d m : ℕ) (gh : Vec d → Vec d) (T : Fin d → Fin d → Vec d → ℝ) (c : Vec d)
    (x : Vec d) : Vec d :=
  fun i => lemma108Eta d m x * (gh x i + c i) -
    2 * ∑ j, T i j x * gradient (lemma108Eta d m) x j

/-- The field `σ_i = ∑_j ∂_j (η² T_ij)` of the test pair. -/
def lemma108Sigma (d m : ℕ) (T : Fin d → Fin d → Vec d → ℝ)
    (gT : Fin d → Fin d → Vec d → Vec d) (x : Vec d) : Vec d :=
  fun i => ∑ j, (lemma108EtaSq d m x • gT i j x + T i j x • gradient (lemma108EtaSq d m) x) j

theorem lemma108W₁_memLp (m : ℕ) {μ : Measure (Vec d)} {v : Vec d → ℝ} (hv : MemLp v 2 μ) :
    MemLp (lemma108W₁ d m v) 2 μ := by
  refine MemLp.of_eval fun i => ?_
  have h := (memLp_cont_bdd_mul (lemma108Eta_continuous_coordinateDerivative (d := d) m i)
    (C := lemma108EtaGradConst d / (3 : ℝ) ^ m)
    (fun x => by rw [Real.norm_eq_abs]; exact lemma108Eta_abs_coordinateDerivative_le m i x)
    hv).const_mul (-2)
  have e : (fun x => lemma108W₁ d m v x i) =
      fun x => -2 * (coordinateDerivative i (lemma108Eta d m) x * v x) := by
    funext x
    show -2 * v x * coordinateDerivative i (lemma108Eta d m) x = _
    ring
  rw [e]
  exact h

theorem lemma108W₂_memLp (m : ℕ) {μ : Measure (Vec d)} [IsFiniteMeasure μ] (c : Vec d)
    {gh : Vec d → Vec d} {T : Fin d → Fin d → Vec d → ℝ} (hgh : MemLp gh 2 μ)
    (hT : ∀ i j, MemLp (T i j) 2 μ) : MemLp (lemma108W₂ d m gh T c) 2 μ := by
  refine MemLp.of_eval fun i => ?_
  have h1 : MemLp (fun x => lemma108Eta d m x * (gh x i + c i)) 2 μ :=
    memLp_cont_bdd_mul (lemma108Eta_smooth (d := d) m).continuous (lemma108Eta_norm_le_one m)
      ((hgh.eval i).add (memLp_const (c i)))
  have h2 : MemLp (fun x => ∑ j, T i j x * gradient (lemma108Eta d m) x j) 2 μ :=
    memLp_finsetSum _ fun j _ =>
      memLp_mul_cont_bdd (lemma108Eta_continuous_coordinateDerivative (d := d) m j)
        (C := lemma108EtaGradConst d / (3 : ℝ) ^ m)
        (fun x => by rw [Real.norm_eq_abs]; exact lemma108Eta_abs_coordinateDerivative_le m j x)
        (hT i j)
  exact h1.sub (h2.const_mul 2)

/-! ## The energy estimate -/

/-- **Lemma 10.8, Steps 1-3: the energy identity and the Cauchy–Schwarz estimate.** Let
`S = (S₁, S₂) ∈ S(□_m)` with `S₁ = ∇u` almost everywhere, `v = u - ū`. If `g = S₂` is
decomposed as `η' g = ∇h + ∇·T + c` with `T` skew (so that `g = ∇h + ∇·T + c` on the set where
`η ≠ 0`), then `∫ η²|S|² ≤ C ∫ |W|²`, `W = (-2 v ∇η, η(∇h + c) - 2 T∇η)`. -/
theorem lemma108_energy_core (a : GeneralCoefficientField d Λ) (m : ℕ)
    {S₁ S₂ G : Vec d → Vec d} {v : Vec d → ℝ} {gh : Vec d → Vec d}
    {T : Fin d → Fin d → Vec d → ℝ} {gT : Fin d → Fin d → Vec d → Vec d} {c : Vec d}
    (hS : a.IsResponseField (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₁ S₂)
    (hSG : S₁ =ᵐ[volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))] G)
    (hv : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) v G)
    (hgh : MemLp gh 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))))
    (hT : ∀ i j, H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) (T i j) (gT i j))
    (hskew : ∀ i j x, T i j x = -T j i x)
    (hdec : ∀ᵐ x ∂(volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))),
      lemma108Eta d m x ≠ 0 → ∀ i, S₂ x i = gh x i + ∑ j, gT i j x j + c i) :
    ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108Eta d m x • S₁ x) +
        euclideanSq (lemma108Eta d m x • S₂ x)) ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * ((3 + 2 * Λ ^ 2) *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108W₁ d m v x) +
          euclideanSq (lemma108W₂ d m gh T c x))) := by
  classical
  have hR : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hQfin : volume (cube (0 : Vec d) ((3 : ℝ) ^ m)) ≠ ⊤ := (volume_cube_zero_lt_top _).ne
  have := isFiniteMeasure_restrict_cube_zero (d := d) ((3 : ℝ) ^ m)
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) ((3 : ℝ) ^ m)
  have hηs := lemma108Eta_smooth (d := d) m
  have hηc := lemma108Eta_hasCompactSupport (d := d) m
  have hηK := lemma108Eta_tsupport_subset (d := d) m
  have hη0 : ∀ x, ‖lemma108Eta d m x‖ ≤ 1 := lemma108Eta_norm_le_one m
  have hS₁L : MemLp S₁ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := hS.1.1
  have hS₂L : MemLp S₂ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := hS.2.1.1
  have hηS₁ := memLp_smul_vec hηs.continuous hη0 hS₁L
  have hηS₂ := memLp_smul_vec hηs.continuous hη0 hS₂L
  have hW₁ := lemma108W₁_memLp m hv.1
  have hW₂ := lemma108W₂_memLp m c hgh (fun i j => (hT i j).1)
  have hSS := a.integrable_representativePairing hηS₁ hηS₂ hηS₁ hηS₂
  have hWS := a.integrable_representativePairing hW₁ hW₂ hηS₁ hηS₂
  have hWW := a.integrable_representativePairing hW₁ hW₂ hW₁ hW₂
  -- the test function `η² v` and the test field `σ`
  have hφ := H1.smooth_mul hv (lemma108EtaSq_smooth (d := d) m) ⟨1, lemma108EtaSq_norm_le m⟩
    (lemma108EtaSq_fderiv_bound m)
  have hφc : HasCompactSupport (fun x => lemma108EtaSq d m x * v x) :=
    HasCompactSupport.intro (show IsCompact (tsupport (lemma108Eta d m)) from hηc) fun x hx => by
      simp [lemma108EtaSq, image_eq_zero_of_notMem_tsupport hx]
  have hφs : tsupport (fun x => lemma108EtaSq d m x * v x) ⊆
      cube (0 : Vec d) ((3 : ℝ) ^ m) :=
    (tsupport_mul_subset_left (f := lemma108EtaSq d m) (g := v)).trans
      ((lemma108EtaSq_tsupport_subset (d := d) m).trans hηK)
  obtain ⟨w, -, hw⟩ := H1.exists_h10_of_hasCompactSupport hU hφ hφc hφs
  have hY : ∀ i j, H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) (fun x => lemma108EtaSq d m x * T i j x)
      (fun x => lemma108EtaSq d m x • gT i j x + T i j x • gradient (lemma108EtaSq d m) x) :=
    fun i j => H1.smooth_mul (hT i j) (lemma108EtaSq_smooth (d := d) m)
      ⟨1, lemma108EtaSq_norm_le m⟩ (lemma108EtaSq_fderiv_bound m)
  have hσ : IsL2Sol0On (cube (0 : Vec d) ((3 : ℝ) ^ m)) (lemma108Sigma d m T gT) :=
    isL2Sol0On_skew hR (K := tsupport (lemma108Eta d m)) hηc hηK hY
      (fun i j x hx => by simp [lemma108EtaSq, image_eq_zero_of_notMem_tsupport hx])
      (fun i j x => by
        simp only [lemma108EtaSq]
        rw [hskew i j x]
        ring)
  have h0 := GeneralCoefficientField.IsResponseField.integral_representativePairing_grad_eq_zero
    a hS hσ (pdeH10ToCG hQfin w)
  have key : (fun x => representativePairing (a x) ((pdeH10ToCG hQfin w).toH1Function.grad x)
        (lemma108Sigma d m T gT x) (S₁ x) (S₂ x)) =ᵐ[volume.restrict
          (cube (0 : Vec d) ((3 : ℝ) ^ m))]
      fun x => representativePairing (a x) (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x)
          (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x) -
        representativePairing (a x) (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x)
          (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x) := by
    filter_upwards [hw, hSG, hdec] with x hgx hSx hdx
    have hgx' : (pdeH10ToCG hQfin w).toH1Function.grad x =
        (lemma108Eta d m x * lemma108Eta d m x) • S₁ x +
          (-lemma108Eta d m x) • lemma108W₁ d m v x := by
      have e1 : (pdeH10ToCG hQfin w).toH1Function.grad x = w.toH1Function.grad x := rfl
      rw [e1, hgx, hSx, gradient_lemma108EtaSq]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lemma108EtaSq, lemma108W₁]
      ring
    have hσx : lemma108Sigma d m T gT x =
        (lemma108Eta d m x * lemma108Eta d m x) • S₂ x +
          (-lemma108Eta d m x) • lemma108W₂ d m gh T c x := by
      funext i
      by_cases he : lemma108Eta d m x = 0
      · have hz : ∀ j, (lemma108EtaSq d m x • gT i j x +
            T i j x • gradient (lemma108EtaSq d m) x) j = 0 := by
          intro j
          rw [gradient_lemma108EtaSq]
          simp [lemma108EtaSq, he]
        have h00 : lemma108Sigma d m T gT x i = 0 := by
          show ∑ j, (lemma108EtaSq d m x • gT i j x +
            T i j x • gradient (lemma108EtaSq d m) x) j = 0
          exact Finset.sum_eq_zero fun j _ => hz j
        rw [h00]
        simp [he]
      · have hterm : ∀ j, (lemma108EtaSq d m x • gT i j x +
            T i j x • gradient (lemma108EtaSq d m) x) j =
            (lemma108Eta d m x * lemma108Eta d m x) * gT i j x j +
              (2 * lemma108Eta d m x) * (T i j x * gradient (lemma108Eta d m) x j) := by
          intro j
          rw [gradient_lemma108EtaSq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lemma108EtaSq]
          ring
        have hs : lemma108Sigma d m T gT x i =
            (lemma108Eta d m x * lemma108Eta d m x) * ∑ j, gT i j x j +
              (2 * lemma108Eta d m x) * ∑ j, T i j x * gradient (lemma108Eta d m) x j := by
          refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hdx' := hdx he i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lemma108W₂]
        rw [hs]
        linear_combination (-(lemma108Eta d m x * lemma108Eta d m x)) * hdx'
    rw [hgx', hσx]
    exact representativePairing_cutoff_split (a x) (lemma108Eta d m x) (S₁ x) (S₂ x)
      (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x)
  have hI : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), representativePairing (a x)
        (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x) (lemma108Eta d m x • S₁ x)
        (lemma108Eta d m x • S₂ x) =
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), representativePairing (a x)
        (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x) (lemma108Eta d m x • S₁ x)
        (lemma108Eta d m x • S₂ x) := by
    have h1 := (integral_congr_ae key).symm.trans h0
    rw [integral_sub hSS hWS] at h1
    linarith
  have hcs := a.integral_representativePairing_cross_le (cube (0 : Vec d) ((3 : ℝ) ^ m))
    (ε := 1 / 2) (by norm_num) hWS hSS hWW
  have e4 : ((4 : ℝ) * (1 / 2))⁻¹ = 1 / 2 := by norm_num
  rw [e4] at hcs
  have hCo0 : 0 ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by
    have := le_max_right Λ 1
    nlinarith [sq_nonneg Λ]
  have hcoer : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108Eta d m x • S₁ x) +
        euclideanSq (lemma108Eta d m x • S₂ x)) ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
        representativePairing (a x) (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x)
          (lemma108Eta d m x • S₁ x) (lemma108Eta d m x • S₂ x) := by
    rw [← integral_const_mul]
    exact integral_mono ((integrable_euclideanSq_of_memLp hηS₁).add
      (integrable_euclideanSq_of_memLp hηS₂)) (hSS.const_mul _)
      (fun x => a.euclideanSq_add_le_const_mul_representativePairing x _ _)
  have hWb : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), representativePairing (a x)
        (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x) (lemma108W₁ d m v x)
        (lemma108W₂ d m gh T c x) ≤
      (3 + 2 * Λ ^ 2) * ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
        (euclideanSq (lemma108W₁ d m v x) + euclideanSq (lemma108W₂ d m gh T c x)) := by
    rw [← integral_const_mul]
    exact integral_mono hWW (((integrable_euclideanSq_of_memLp hW₁).add
      (integrable_euclideanSq_of_memLp hW₂)).const_mul _)
      (fun x => a.representativePairing_self_le_const x _ _)
  calc _ ≤ _ := hcoer
    _ ≤ (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
        representativePairing (a x) (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x)
          (lemma108W₁ d m v x) (lemma108W₂ d m gh T c x) :=
      mul_le_mul_of_nonneg_left (by linarith) hCo0
    _ ≤ _ := mul_le_mul_of_nonneg_left hWb hCo0

/-! ## The bound of `∫ |W|²` -/

private theorem W₂_component_sq_le (e g c s : ℝ) :
    (e * (g + c) - 2 * s) ^ 2 ≤ 3 * e ^ 2 * g ^ 2 + 3 * e ^ 2 * c ^ 2 + 12 * s ^ 2 := by
  nlinarith [sq_nonneg (e * g - e * c), sq_nonneg (e * g + 2 * s), sq_nonneg (e * c + 2 * s)]

theorem lemma108W_pointwise_le (m : ℕ) (v : Vec d → ℝ) (gh : Vec d → Vec d)
    (T : Fin d → Fin d → Vec d → ℝ) (c : Vec d) (x : Vec d) :
    euclideanSq (lemma108W₁ d m v x) + euclideanSq (lemma108W₂ d m gh T c x) ≤
      4 * lemma108EtaGradSq d m * v x ^ 2 +
        3 * (lemma108Eta d m x ^ 2 * euclideanSq (gh x)) + 3 * euclideanSq c +
        12 * lemma108EtaGradSq d m * ∑ i, ∑ j, T i j x ^ 2 := by
  have hgrad := lemma108Eta_euclideanSq_gradient_le (d := d) m x
  have hB0 := lemma108EtaGradSq_nonneg d m
  have he0 := lemma108Eta_nonneg (d := d) m x
  have he1 := lemma108Eta_le_one (d := d) m x
  have he2 : lemma108Eta d m x ^ 2 ≤ 1 := pow_le_one₀ he0 he1
  -- the first component
  have h1 : euclideanSq (lemma108W₁ d m v x) =
      4 * v x ^ 2 * euclideanSq (gradient (lemma108Eta d m) x) := by
    simp only [lemma108W₁, lemma108_euclideanSq_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1' : euclideanSq (lemma108W₁ d m v x) ≤ 4 * lemma108EtaGradSq d m * v x ^ 2 := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left hgrad (sq_nonneg (v x))
    linarith
  -- the second component
  have hpt : ∀ i, (lemma108W₂ d m gh T c x i) ^ 2 ≤
      3 * lemma108Eta d m x ^ 2 * (gh x i) ^ 2 + 3 * lemma108Eta d m x ^ 2 * (c i) ^ 2 +
        12 * (∑ j, T i j x * gradient (lemma108Eta d m) x j) ^ 2 :=
    fun i => W₂_component_sq_le (lemma108Eta d m x) (gh x i) (c i)
      (∑ j, T i j x * gradient (lemma108Eta d m) x j)
  have hsum : ∑ i, (lemma108W₂ d m gh T c x i) ^ 2 ≤
      3 * lemma108Eta d m x ^ 2 * euclideanSq (gh x) +
        3 * lemma108Eta d m x ^ 2 * euclideanSq c +
        12 * ∑ i, (∑ j, T i j x * gradient (lemma108Eta d m) x j) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_)
    rw [lemma108_euclideanSq_eq_sum (gh x), lemma108_euclideanSq_eq_sum c,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hcs : ∀ i, (∑ j, T i j x * gradient (lemma108Eta d m) x j) ^ 2 ≤
      (∑ j, T i j x ^ 2) * euclideanSq (gradient (lemma108Eta d m) x) := fun i => by
    rw [lemma108_euclideanSq_eq_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hcs' : ∑ i, (∑ j, T i j x * gradient (lemma108Eta d m) x j) ^ 2 ≤
      (∑ i, ∑ j, T i j x ^ 2) * lemma108EtaGradSq d m := by
    refine (Finset.sum_le_sum fun i _ => hcs i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left hgrad
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hc1 : lemma108Eta d m x ^ 2 * euclideanSq c ≤ euclideanSq c :=
    mul_le_of_le_one_left (lemma108_euclideanSq_nonneg c) he2
  have e2 : euclideanSq (lemma108W₂ d m gh T c x) =
      ∑ i, (lemma108W₂ d m gh T c x i) ^ 2 := lemma108_euclideanSq_eq_sum _
  nlinarith [hsum, hcs', hc1, h1', e2]

theorem lemma108_W_energy_le (m : ℕ) {v : Vec d → ℝ} {gh : Vec d → Vec d}
    {T : Fin d → Fin d → Vec d → ℝ} (c : Vec d)
    (hv : MemLp v 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))))
    (hgh : MemLp gh 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))))
    (hT : ∀ i j, MemLp (T i j) 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m)))) :
    ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108W₁ d m v x) +
        euclideanSq (lemma108W₂ d m gh T c x)) ≤
      4 * lemma108EtaGradSq d m * (∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), v x ^ 2) +
        3 * (∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
          lemma108Eta d m x ^ 2 * euclideanSq (gh x)) +
        3 * (euclideanSq c * (volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m))) +
        12 * lemma108EtaGradSq d m * ∑ i, ∑ j, ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
          T i j x ^ 2 := by
  classical
  have := isFiniteMeasure_restrict_cube_zero (d := d) ((3 : ℝ) ^ m)
  have hηs := lemma108Eta_smooth (d := d) m
  have hW₁ := lemma108W₁_memLp m hv
  have hW₂ := lemma108W₂_memLp m c hgh hT
  have iL : Integrable (fun x => euclideanSq (lemma108W₁ d m v x) +
      euclideanSq (lemma108W₂ d m gh T c x)) (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) :=
    (integrable_euclideanSq_of_memLp hW₁).add (integrable_euclideanSq_of_memLp hW₂)
  have i1 : Integrable (fun x => v x ^ 2) (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) :=
    hv.integrable_sq
  have i2 : Integrable (fun x => lemma108Eta d m x ^ 2 * euclideanSq (gh x))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) :=
    (integrable_euclideanSq_of_memLp hgh).bdd_mul (c := 1) (hηs.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (lemma108Eta_nonneg m x) (lemma108Eta_le_one m x))
  have i3 : Integrable (fun x => ∑ i, ∑ j, T i j x ^ 2)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hT i j).integrable_sq
  have hI3 : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), ∑ i, ∑ j, T i j x ^ 2 =
      ∑ i, ∑ j, ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), T i j x ^ 2 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hT i j).integrable_sq]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ fun j _ => (hT i j).integrable_sq
  have iA : Integrable (fun x => 4 * lemma108EtaGradSq d m * v x ^ 2)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := i1.const_mul _
  have iB : Integrable (fun x => 3 * (lemma108Eta d m x ^ 2 * euclideanSq (gh x)))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := i2.const_mul 3
  have iC : Integrable (fun _ : Vec d => 3 * euclideanSq c)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := integrable_const _
  have iD : Integrable (fun x => 12 * lemma108EtaGradSq d m * ∑ i, ∑ j, T i j x ^ 2)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := i3.const_mul _
  have iAB : Integrable (fun x => 4 * lemma108EtaGradSq d m * v x ^ 2 +
      3 * (lemma108Eta d m x ^ 2 * euclideanSq (gh x)))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := iA.add iB
  have iABC : Integrable (fun x => 4 * lemma108EtaGradSq d m * v x ^ 2 +
      3 * (lemma108Eta d m x ^ 2 * euclideanSq (gh x)) + 3 * euclideanSq c)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := iAB.add iC
  have iABCD : Integrable (fun x => 4 * lemma108EtaGradSq d m * v x ^ 2 +
      3 * (lemma108Eta d m x ^ 2 * euclideanSq (gh x)) + 3 * euclideanSq c +
        12 * lemma108EtaGradSq d m * ∑ i, ∑ j, T i j x ^ 2)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := iABC.add iD
  have hmono := integral_mono iL iABCD (fun x => lemma108W_pointwise_le m v gh T c x)
  rw [integral_add iABC iD, integral_add iAB iC, integral_add iA iB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hI3,
    setIntegral_const,
    smul_eq_mul] at hmono
  linarith

/-! ## The normalizations -/

/-- The `Ĥ⁻¹` norm of a vector field depends on it only almost everywhere. -/
theorem vectorHatNegativeSobolevNorm_congr_ae {U : Set (Vec d)} {F F' : Vec d → Vec d}
    (h : F =ᵐ[volume.restrict U] F') :
    vectorHatNegativeSobolevNorm U F = vectorHatNegativeSobolevNorm U F' := by
  unfold vectorHatNegativeSobolevNorm
  refine Finset.sum_congr rfl fun j _ => hatNegativeSobolevNorm_congr_ae ?_
  exact h.mono fun x hx => congrFun hx j

theorem integral_sq_eq_mul_scalarRms_sq {U : Set (Vec d)} (hU : 0 < (volume : Measure (Vec d)).real U)
    (f : Vec d → ℝ) :
    ∫ x in U, f x ^ 2 = (volume : Measure (Vec d)).real U * scalarRms volume U f ^ 2 := by
  have h0 : 0 ≤ ⨍ x in U, f x ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hU.le) (integral_nonneg fun x => sq_nonneg _)
  unfold scalarRms
  rw [Real.sq_sqrt h0, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]

/-- The constants of the proof: the combination of the bounds of Steps 1-3. -/
def lemma108M (d : ℕ) (C₁₃ : ℝ) : ℝ :=
  4 * d * lemma108EtaGradConst d ^ 2 * C₁₃ ^ 2 +
    (3 * lemma108CaccioppoliConst d * periodicHodgeConst ^ 2 + 3 * d +
      12 * (d : ℝ) ^ 3 * lemma108EtaGradConst d ^ 2 * periodicHodgeConst ^ 2) *
      (2 + Real.sqrt d * lemma108EtaOuterGradConst d) ^ 2

def lemma108KE (d : ℕ) (Λ C₁₃ : ℝ) : ℝ :=
  (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * ((3 + 2 * Λ ^ 2) * lemma108M d C₁₃)

def lemma108Const (d : ℕ) (Λ C₁₃ : ℝ) : ℝ :=
  2 * Real.sqrt (lemma108KE d Λ C₁₃ * (3 : ℝ) ^ d) + 1

theorem lemma108M_nonneg (d : ℕ) (C₁₃ : ℝ) : 0 ≤ lemma108M d C₁₃ := by
  unfold lemma108M lemma108CaccioppoliConst
  positivity

theorem lemma108KE_nonneg (d : ℕ) (Λ C₁₃ : ℝ) : 0 ≤ lemma108KE d Λ C₁₃ := by
  unfold lemma108KE
  have h1 : 0 ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by
    have := le_max_right Λ 1
    nlinarith [sq_nonneg Λ]
  have h2 : 0 ≤ 3 + 2 * Λ ^ 2 := by nlinarith [sq_nonneg Λ]
  exact mul_nonneg h1 (mul_nonneg h2 (lemma108M_nonneg d C₁₃))

theorem lemma108Const_pos (d : ℕ) (Λ C₁₃ : ℝ) : 0 < lemma108Const d Λ C₁₃ := by
  unfold lemma108Const
  have := Real.sqrt_nonneg (lemma108KE d Λ C₁₃ * (3 : ℝ) ^ d)
  linarith

/-- The real-number chain of Steps 2-3. -/
theorem lemma108_real_chain (d : ℕ) {R VQ Kη K' Cc C0 C13 Cco Λ3 N₁ N₂ P Iv Ih cc IT E L : ℝ}
    (hR : 0 < R) (hVQ : 0 ≤ VQ) (hCc : 0 ≤ Cc) (hCco : 0 ≤ Cco) (hΛ3 : 0 ≤ Λ3)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hP : 0 ≤ P)
    (hIv : Iv ≤ VQ * (C13 * N₁) ^ 2)
    (hIh : Ih ≤ Cc / R ^ 2 * (VQ * (C0 * P) ^ 2))
    (hcc : cc ≤ d * (R⁻¹ * P) ^ 2)
    (hIT : IT ≤ d * d * (VQ * (C0 * P) ^ 2))
    (hE : E ≤ 4 * (d * (Kη / R) ^ 2) * Iv + 3 * Ih + 3 * (cc * VQ) +
      12 * (d * (Kη / R) ^ 2) * IT)
    (hPN : P ≤ (2 + K') * N₂)
    (hL : L ≤ Cco * (Λ3 * E)) :
    L ≤ Cco * (Λ3 * (4 * d * Kη ^ 2 * C13 ^ 2 +
        (3 * Cc * C0 ^ 2 + 3 * d + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * (2 + K') ^ 2)) *
      (VQ / R ^ 2 * (N₁ + N₂) ^ 2) := by
  have hB : 0 ≤ 4 * ((d : ℝ) * (Kη / R) ^ 2) := by positivity
  have hB' : 0 ≤ 12 * ((d : ℝ) * (Kη / R) ^ 2) := by positivity
  have hY : 0 ≤ VQ / R ^ 2 := by positivity
  have t1 : 4 * (d * (Kη / R) ^ 2) * Iv ≤ VQ / R ^ 2 * (4 * d * Kη ^ 2 * C13 ^ 2 * N₁ ^ 2) :=
    calc 4 * (d * (Kη / R) ^ 2) * Iv ≤ 4 * (d * (Kη / R) ^ 2) * (VQ * (C13 * N₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hIv hB
      _ = _ := by ring
  have t2 : 3 * Ih ≤ VQ / R ^ 2 * (3 * Cc * C0 ^ 2 * P ^ 2) := by
    have : 3 * Ih ≤ 3 * (Cc / R ^ 2 * (VQ * (C0 * P) ^ 2)) := by linarith
    refine this.trans (le_of_eq ?_)
    ring
  have t3 : 3 * (cc * VQ) ≤ VQ / R ^ 2 * (3 * d * P ^ 2) := by
    have : cc * VQ ≤ d * (R⁻¹ * P) ^ 2 * VQ := mul_le_mul_of_nonneg_right hcc hVQ
    calc 3 * (cc * VQ) ≤ 3 * (d * (R⁻¹ * P) ^ 2 * VQ) := by linarith
      _ = _ := by ring
  have t4 : 12 * (d * (Kη / R) ^ 2) * IT ≤
      VQ / R ^ 2 * (12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2 * P ^ 2) :=
    calc 12 * (d * (Kη / R) ^ 2) * IT ≤
          12 * (d * (Kη / R) ^ 2) * (d * d * (VQ * (C0 * P) ^ 2)) :=
          mul_le_mul_of_nonneg_left hIT hB'
      _ = _ := by ring
  have hA₁ : 0 ≤ 4 * (d : ℝ) * Kη ^ 2 * C13 ^ 2 := by positivity
  have hA₂ : 0 ≤ 3 * Cc * C0 ^ 2 + 3 * (d : ℝ) + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) (sq_nonneg C0))
      (by positivity)) (by positivity)
  have hP2 : P ^ 2 ≤ (2 + K') ^ 2 * N₂ ^ 2 := by
    have := pow_le_pow_left₀ hP hPN 2
    rw [mul_pow] at this
    exact this
  have hN1sq : N₁ ^ 2 ≤ (N₁ + N₂) ^ 2 := by nlinarith
  have hN2sq : N₂ ^ 2 ≤ (N₁ + N₂) ^ 2 := by nlinarith
  have h5 : 4 * (d : ℝ) * Kη ^ 2 * C13 ^ 2 * N₁ ^ 2 +
      (3 * Cc * C0 ^ 2 + 3 * (d : ℝ) + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * P ^ 2 ≤
      (4 * d * Kη ^ 2 * C13 ^ 2 +
        (3 * Cc * C0 ^ 2 + 3 * d + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * (2 + K') ^ 2) *
        (N₁ + N₂) ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_left hN1sq hA₁
    have q2 := mul_le_mul_of_nonneg_left hP2 hA₂
    have q3 := mul_le_mul_of_nonneg_left hN2sq (mul_nonneg hA₂ (sq_nonneg (2 + K')))
    linarith
  have hE' : E ≤ VQ / R ^ 2 * ((4 * d * Kη ^ 2 * C13 ^ 2 +
        (3 * Cc * C0 ^ 2 + 3 * d + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * (2 + K') ^ 2) *
        (N₁ + N₂) ^ 2) := by
    have e : VQ / R ^ 2 * (4 * d * Kη ^ 2 * C13 ^ 2 * N₁ ^ 2 +
        (3 * Cc * C0 ^ 2 + 3 * (d : ℝ) + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * P ^ 2) =
        VQ / R ^ 2 * (4 * d * Kη ^ 2 * C13 ^ 2 * N₁ ^ 2) + VQ / R ^ 2 * (3 * Cc * C0 ^ 2 * P ^ 2) +
          VQ / R ^ 2 * (3 * d * P ^ 2) +
            VQ / R ^ 2 * (12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2 * P ^ 2) := by ring
    have := mul_le_mul_of_nonneg_left h5 hY
    linarith
  calc L ≤ Cco * (Λ3 * E) := hL
    _ ≤ Cco * (Λ3 * (VQ / R ^ 2 * ((4 * d * Kη ^ 2 * C13 ^ 2 +
        (3 * Cc * C0 ^ 2 + 3 * d + 12 * (d : ℝ) ^ 3 * Kη ^ 2 * C0 ^ 2) * (2 + K') ^ 2) *
        (N₁ + N₂) ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' hΛ3) hCco
    _ = _ := by ring

/-- The normalization of the energy bound to the cube `□_n`. -/
theorem lemma108_sqrt_bound {KE s L₁ N : ℝ} (d : ℕ) (hKE : 0 ≤ KE) (hs : 0 < s) (hN : 0 ≤ N)
    (hL : L₁ ≤ KE * (((3 : ℝ) * s) ^ d / ((3 : ℝ) * s) ^ 2 * N ^ 2)) :
    Real.sqrt ((s ^ d)⁻¹ * L₁) ≤ Real.sqrt (KE * 3 ^ d) * (s⁻¹ * N) := by
  have hsd : 0 < s ^ d := pow_pos hs d
  have hX : 0 ≤ KE * 3 ^ d * (s⁻¹ * N) ^ 2 := by positivity
  have h1 : (s ^ d)⁻¹ * L₁ ≤ KE * 3 ^ d * (s⁻¹ * N) ^ 2 := by
    have e : (s ^ d)⁻¹ * (KE * (((3 : ℝ) * s) ^ d / ((3 : ℝ) * s) ^ 2 * N ^ 2)) =
        (KE * 3 ^ d * (s⁻¹ * N) ^ 2) / 9 := by
      have := hs.ne'
      have := hsd.ne'
      rw [mul_pow]
      field_simp
      ring
    calc (s ^ d)⁻¹ * L₁ ≤ (s ^ d)⁻¹ * (KE * (((3 : ℝ) * s) ^ d / ((3 : ℝ) * s) ^ 2 * N ^ 2)) :=
          mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hsd.le)
      _ = (KE * 3 ^ d * (s⁻¹ * N) ^ 2) / 9 := e
      _ ≤ KE * 3 ^ d * (s⁻¹ * N) ^ 2 := div_le_self hX (by norm_num)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h1

/-! ## The bound at scale `3^m` -/

theorem lemma108_eta_gh_le (m : ℕ) {gh : Vec d → Vec d}
    (hgh : MemLp gh 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m)))) :
    ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), lemma108Eta d m x ^ 2 * euclideanSq (gh x) ≤
      ∫ x in tsupport (lemma108Eta d m), euclideanSq (gh x) := by
  have hsub := lemma108Eta_tsupport_subset (d := d) m
  have i1 := integrable_euclideanSq_of_memLp hgh
  have i2 : Integrable (fun x => lemma108Eta d m x ^ 2 * euclideanSq (gh x))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) :=
    i1.bdd_mul (c := 1) ((lemma108Eta_smooth (d := d) m).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (lemma108Eta_nonneg m x) (lemma108Eta_le_one m x))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_cube 0 _) hsub
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx.2])]
  exact integral_mono (IntegrableOn.mono_set i2 hsub) (IntegrableOn.mono_set i1 hsub) fun x => by
    have h0 := lemma108_euclideanSq_nonneg (gh x)
    have h1 : lemma108Eta d m x ^ 2 ≤ 1 :=
      pow_le_one₀ (lemma108Eta_nonneg m x) (lemma108Eta_le_one m x)
    nlinarith

/-- Steps 1–3 of Lemma 10.8 with separate bounds for the oscillation of the
potential and the periodic dual norm of the localized solenoidal field. -/
theorem lemma108_energy_of_local_bounds (a : GeneralCoefficientField d Λ) (m : ℕ) {C₁₃ : ℝ}
    {S₁ S₂ : Vec d → Vec d} {N₁ N₂ : ℝ} (hN₁0 : 0 ≤ N₁) (hN₂0 : 0 ≤ N₂)
    (hS : a.IsResponseField (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₁ S₂)
    (hosc : ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) u G →
      S₁ =ᵐ[volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))] G →
      scalarRms volume (cube (0 : Vec d) ((3 : ℝ) ^ m))
        (fun x => u x - ⨍ y in cube (0 : Vec d) ((3 : ℝ) ^ m), u y) ≤ C₁₃ * N₁)
    (hperiod : periodicNegNorm ((3 : ℝ) ^ m) (fun x => lemma108EtaOuter d m x • S₂ x) ≤
      (2 + Real.sqrt d * lemma108EtaOuterGradConst d) * N₂) :
    ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108Eta d m x • S₁ x) +
        euclideanSq (lemma108Eta d m x • S₂ x)) ≤
      lemma108KE d Λ C₁₃ * ((volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) /
        ((3 : ℝ) ^ m) ^ 2 * (N₁ + N₂) ^ 2) := by
  classical
  have hR : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hQfin : volume (cube (0 : Vec d) ((3 : ℝ) ^ m)) ≠ ⊤ := (volume_cube_zero_lt_top _).ne
  have := isFiniteMeasure_restrict_cube_zero (d := d) ((3 : ℝ) ^ m)
  have hVQ : (0 : ℝ) < (volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) := by
    rw [volume_real_cube_zero hR]
    positivity
  have hS₂L : MemLp S₂ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := hS.2.1.1
  -- the potential part: `u - ū`
  obtain ⟨u, hu⟩ := hS.1.2
  have hH1 : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) u.toFun u.grad := H1.ofH1Function hQfin u
  obtain ⟨v, hvd⟩ : ∃ v : Vec d → ℝ, v = fun x => u.toFun x -
      ⨍ y in cube (0 : Vec d) ((3 : ℝ) ^ m), u.toFun y := ⟨_, rfl⟩
  have hv : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) v u.grad := by
    rw [hvd]
    exact H1.sub_const hQfin hH1 _
  have hrmsv : scalarRms volume (cube (0 : Vec d) ((3 : ℝ) ^ m)) v ≤ C₁₃ * N₁ := by
    rw [hvd]
    exact hosc _ _ hH1 hu
  have hIv : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), v x ^ 2 ≤
      (volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) * (C₁₃ * N₁) ^ 2 := by
    rw [integral_sq_eq_mul_scalarRms_sq hVQ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrmsv 2) hVQ.le
  -- the solenoidal part: the periodic Hodge decomposition of `η' S₂`
  have hF : ∀ j, MemLp (fun x => (lemma108EtaOuter d m x • S₂ x) j) 2
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := fun j =>
    (memLp_smul_vec (lemma108EtaOuter_smooth (d := d) m).continuous
      (lemma108EtaOuter_norm_le_one m) hS₂L).eval j
  obtain ⟨h, gh, T, gT, hh, hT, hskew, hdecF, hweak, -, hhrms, hTrms, hc⟩ :=
    periodicHodge hR (F := fun x => lemma108EtaOuter d m x • S₂ x) hF
  obtain ⟨P, hPd⟩ : ∃ P, P = periodicNegNorm ((3 : ℝ) ^ m)
      (fun x => lemma108EtaOuter d m x • S₂ x) := ⟨_, rfl⟩
  rw [← hPd] at hhrms hTrms hc
  have hP0 : 0 ≤ P := by
    rw [hPd]
    exact Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hPN : P ≤ (2 + Real.sqrt d * lemma108EtaOuterGradConst d) * N₂ := hPd.le.trans hperiod
  -- the mean `c`
  obtain ⟨c, hcd⟩ : ∃ c : Vec d, c = fun i => ⨍ y in cube (0 : Vec d) ((3 : ℝ) ^ m),
      (lemma108EtaOuter d m y • S₂ y) i := ⟨_, rfl⟩
  have hdec : ∀ᵐ x ∂(volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))),
      lemma108Eta d m x ≠ 0 → ∀ i, S₂ x i = gh x i + ∑ j, gT i j x j + c i := by
    filter_upwards [hdecF] with x hx hne i
    have h1 := hx i
    rw [lemma108EtaOuter_eq_one_of_eta_ne_zero hne] at h1
    rw [hcd]
    simpa only [one_smul] using h1
  -- Caccioppoli for `h`
  have hcap := lemma108_gradient_energy_le m hh hweak hS.2.1
  have hCc : 0 ≤ lemma108CaccioppoliConst d := by
    unfold lemma108CaccioppoliConst
    positivity
  have hC0 : 0 ≤ periodicHodgeConst := Real.sqrt_nonneg _
  have hIh : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), lemma108Eta d m x ^ 2 * euclideanSq (gh x) ≤
      lemma108CaccioppoliConst d / ((3 : ℝ) ^ m) ^ 2 *
        ((volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) *
          (periodicHodgeConst * P) ^ 2) := by
    refine (lemma108_eta_gh_le m hh.2.1).trans (hcap.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCc (sq_nonneg _))
    rw [integral_sq_eq_mul_scalarRms_sq hVQ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hhrms 2) hVQ.le
  have hIT : ∑ i, ∑ j, ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), T i j x ^ 2 ≤
      d * d * ((volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) *
        (periodicHodgeConst * P) ^ 2) := by
    calc ∑ i, ∑ j, ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), T i j x ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d,
          (volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) *
            (periodicHodgeConst * P) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [integral_sq_eq_mul_scalarRms_sq hVQ]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hTrms i j) 2) hVQ.le
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcc : euclideanSq c ≤ d * (((3 : ℝ) ^ m)⁻¹ * P) ^ 2 := by
    rw [lemma108_euclideanSq_eq_sum]
    calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin d, (((3 : ℝ) ^ m)⁻¹ * P) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h1 : |c i| ≤ ((3 : ℝ) ^ m)⁻¹ * P := by
              rw [hcd]
              exact hc i
            exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      _ = _ := by simp
  have hcore := lemma108_energy_core a m hS hu hv hh.2.1 hT hskew hdec
  have hW := lemma108_W_energy_le m c hv.1 hh.2.1 (fun i j => (hT i j).1)
  exact lemma108_real_chain d (R := (3 : ℝ) ^ m) hR hVQ.le hCc
    (by
      have := le_max_right Λ 1
      nlinarith [sq_nonneg Λ]) (by nlinarith [sq_nonneg Λ]) hN₁0 hN₂0 hP0 hIv hIh hcc hIT hW hPN
    hcore

/-- The periodic dual bound for the outer cutoff in Step 2 of Lemma 10.8. -/
theorem lemma108_periodic_of_hat (hd : 0 < d) (m : ℕ) {S₂ : Vec d → Vec d}
    (hS₂L : MemLp S₂ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))))
    {N₂ : ℝ} (hN₂0 : 0 ≤ N₂)
    (hN₂ : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₂ =
      ENNReal.ofReal N₂) :
    periodicNegNorm ((3 : ℝ) ^ m) (fun x => lemma108EtaOuter d m x • S₂ x) ≤
      (2 + Real.sqrt d * lemma108EtaOuterGradConst d) * N₂ := by
  have hR : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hK : 0 ≤ Real.sqrt d * lemma108EtaOuterGradConst d :=
    mul_nonneg (Real.sqrt_nonneg _) (lemma108EtaOuterGradConst_nonneg d)
  have hηK : ∀ x ∈ cube (0 : Vec d) ((3 : ℝ) ^ m), euclideanNorm (gradient (lemma108EtaOuter d m) x) ≤
      Real.sqrt d * lemma108EtaOuterGradConst d / (3 : ℝ) ^ m := by
    intro x _
    have hg := lemma108EtaOuter_euclideanSq_gradient_le (d := d) m x
    unfold euclideanNorm
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq
      (div_nonneg (lemma108EtaOuterGradConst_nonneg d) hR.le)]
    ring
  have hsumE : (∑ j, hatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m))
        (fun x => S₂ x j)) = ENNReal.ofReal N₂ := hN₂
  have hfinj : ∀ j, hatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m))
      (fun x => S₂ x j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (by rw [hsumE]; exact ENNReal.ofReal_ne_top)
      (Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm
        (cube (0 : Vec d) ((3 : ℝ) ^ m)) (fun x => S₂ x j)) (fun _ _ => bot_le)
        (Finset.mem_univ j))
  have hsum : (∑ j, (hatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m))
      (fun x => S₂ x j)).toReal) = N₂ := by
    rw [← ENNReal.toReal_sum fun j _ => hfinj j, hsumE, ENNReal.toReal_ofReal hN₂0]
  rw [periodicNegNorm, ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact periodicNegNormSq_cutoff_le hR hd hK (lemma108EtaOuter_smooth (d := d) m)
    (lemma108EtaOuter_hasCompactSupport (d := d) m)
    (fun x _ => by
      rw [← Real.norm_eq_abs]
      exact lemma108EtaOuter_norm_le_one m x) hηK
    (hS₂L.eval j) (hfinj j)

/-- **Lemma 10.8 at scale `3^m`**: the weighted energy of `S ∈ S(□_m)` on the support of `η`
is bounded by the `Ĥ⁻¹` norms of `S₁` and `S₂`. -/
theorem lemma108_L_bound (hd : 0 < d) (a : GeneralCoefficientField d Λ) (m : ℕ) {C₁₃ : ℝ}
    (hC₁₃ : 0 ≤ C₁₃)
    (h13 : ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) u G →
      ENNReal.ofReal (scalarRms volume (cube (0 : Vec d) ((3 : ℝ) ^ m))
          (fun x => u x - ⨍ y in cube (0 : Vec d) ((3 : ℝ) ^ m), u y)) ≤
        ENNReal.ofReal C₁₃ *
          vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m)) G)
    {S₁ S₂ : Vec d → Vec d} {N₁ N₂ : ℝ} (hN₁0 : 0 ≤ N₁) (hN₂0 : 0 ≤ N₂)
    (hS : a.IsResponseField (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₁ S₂)
    (hN₁ : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₁ =
      ENNReal.ofReal N₁)
    (hN₂ : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ m)) S₂ =
      ENNReal.ofReal N₂) :
    ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), (euclideanSq (lemma108Eta d m x • S₁ x) +
        euclideanSq (lemma108Eta d m x • S₂ x)) ≤
      lemma108KE d Λ C₁₃ * ((volume : Measure (Vec d)).real (cube (0 : Vec d) ((3 : ℝ) ^ m)) /
        ((3 : ℝ) ^ m) ^ 2 * (N₁ + N₂) ^ 2) := by
  refine lemma108_energy_of_local_bounds a m (C₁₃ := C₁₃) hN₁0 hN₂0 hS ?_
    (lemma108_periodic_of_hat hd m hS.2.1.1 hN₂0 hN₂)
  intro u G hH1 hu
  have h := h13 u G hH1
  rw [← vectorHatNegativeSobolevNorm_congr_ae hu, hN₁, ← ENNReal.ofReal_mul hC₁₃] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁₃ hN₁0)).1 h

/-! ## The normalization and the frozen statement -/

theorem lemma108_vectorRms_eq {s : ℝ} (hs : 0 < s) (S : Vec d → Vec d) :
    vectorRms volume (cube (0 : Vec d) s) S =
      Real.sqrt ((s ^ d)⁻¹ * ∫ x in cube (0 : Vec d) s, euclideanSq (S x)) := by
  unfold vectorRms
  rw [setAverage_eq, volume_real_cube_zero hs, smul_eq_mul]

/-- The estimate of Lemma 10.8 on `□_n`, from the one at scale `3^{n+1}` and the cutoff. -/
theorem lemma108_scale_estimate (hd : 0 < d) (a : GeneralCoefficientField d Λ) (n : ℕ)
    {C₁₃ : ℝ} (hC₁₃ : 0 ≤ C₁₃)
    (h13 : ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) u G →
      ENNReal.ofReal (scalarRms volume (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)))
          (fun x => u x - ⨍ y in cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)), u y)) ≤
        ENNReal.ofReal C₁₃ *
          vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) G)
    {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseField (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₁ S₂) :
    ENNReal.ofReal (vectorRms volume (cube (0 : Vec d) ((3 : ℝ) ^ n)) S₁ +
        vectorRms volume (cube (0 : Vec d) ((3 : ℝ) ^ n)) S₂) ≤
      ENNReal.ofReal (lemma108Const d Λ C₁₃ * ((3 : ℝ) ^ n)⁻¹) *
        (vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₁ +
          vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₂) := by
  classical
  have hs : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hR : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  have hCpos : 0 < lemma108Const d Λ C₁₃ * ((3 : ℝ) ^ n)⁻¹ :=
    mul_pos (lemma108Const_pos d Λ C₁₃) (inv_pos.2 hs)
  by_cases htop : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₁ +
      vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₂ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  obtain ⟨hf₁, hf₂⟩ := ENNReal.add_ne_top.1 htop
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = (vectorHatNegativeSobolevNorm
    (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₁).toReal := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N, N = (vectorHatNegativeSobolevNorm
    (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₂).toReal := ⟨_, rfl⟩
  have e₁ : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₁ =
      ENNReal.ofReal N₁ := by rw [hN₁, ENNReal.ofReal_toReal hf₁]
  have e₂ : vectorHatNegativeSobolevNorm (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) S₂ =
      ENNReal.ofReal N₂ := by rw [hN₂, ENNReal.ofReal_toReal hf₂]
  have hN₁0 : 0 ≤ N₁ := by rw [hN₁]; exact ENNReal.toReal_nonneg
  have hN₂0 : 0 ≤ N₂ := by rw [hN₂]; exact ENNReal.toReal_nonneg
  have hL := lemma108_L_bound hd a (n + 1) hC₁₃ h13 hN₁0 hN₂0 hS e₁ e₂
  rw [volume_real_cube_zero hR] at hL
  -- the integral over `□_n`
  have hS₁L : MemLp S₁ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)))) := hS.1.1
  have hS₂L : MemLp S₂ 2 (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)))) := hS.2.1.1
  have hη := (lemma108Eta_smooth (d := d) (n + 1)).continuous
  have hηS₁ := memLp_smul_vec hη (lemma108Eta_norm_le_one (n + 1)) hS₁L
  have hηS₂ := memLp_smul_vec hη (lemma108Eta_norm_le_one (n + 1)) hS₂L
  have hsub : cube (0 : Vec d) ((3 : ℝ) ^ n) ⊆ cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)) :=
    cube_zero_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hL₁ : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ (n + 1)), (euclideanSq (lemma108Eta d (n + 1) x • S₁ x) +
        euclideanSq (lemma108Eta d (n + 1) x • S₂ x)) := by
    have e : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x)) =
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (lemma108Eta d (n + 1) x • S₁ x) +
          euclideanSq (lemma108Eta d (n + 1) x • S₂ x)) :=
      setIntegral_congr_fun (measurableSet_cube 0 _) fun x hx => by
        have h1 : lemma108Eta d (n + 1) x = 1 :=
          lemma108Eta_eq_one_on_triadicCube n (by rw [triadicCube_eq_cube]; exact hx)
        simp only [h1, one_smul]
    rw [e]
    exact setIntegral_mono_set
      ((integrable_euclideanSq_of_memLp hηS₁).add (integrable_euclideanSq_of_memLp hηS₂))
      (Eventually.of_forall fun x => add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))
      hsub.eventuallyLE
  have iS₁ : Integrable (fun x => euclideanSq (S₁ x))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ n))) :=
    (integrable_euclideanSq_of_memLp hS₁L).mono_measure (Measure.restrict_mono hsub le_rfl)
  have iS₂ : Integrable (fun x => euclideanSq (S₂ x))
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ n))) :=
    (integrable_euclideanSq_of_memLp hS₂L).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hA : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x)) =
      (∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₁ x)) +
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₂ x) := integral_add iS₁ iS₂
  have hA₁ : 0 ≤ ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₁ x) :=
    integral_nonneg fun x => euclideanSq_nonneg _
  have hA₂ : 0 ≤ ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₂ x) :=
    integral_nonneg fun x => euclideanSq_nonneg _
  have e3 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
  have hL' : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤
      lemma108KE d Λ C₁₃ * (((3 : ℝ) * (3 : ℝ) ^ n) ^ d / ((3 : ℝ) * (3 : ℝ) ^ n) ^ 2 *
        (N₁ + N₂) ^ 2) := by
    have h := hL₁.trans hL
    rwa [e3] at h
  have hb := lemma108_sqrt_bound d (lemma108KE_nonneg d Λ C₁₃) hs (add_nonneg hN₁0 hN₂0) hL'
  have hVinv : 0 ≤ (((3 : ℝ) ^ n) ^ d)⁻¹ := inv_nonneg.2 (pow_pos hs d).le
  have r₁ : Real.sqrt ((((3 : ℝ) ^ n) ^ d)⁻¹ *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₁ x)) ≤
      Real.sqrt ((((3 : ℝ) ^ n) ^ d)⁻¹ *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by rw [hA]; linarith) hVinv)
  have r₂ : Real.sqrt ((((3 : ℝ) ^ n) ^ d)⁻¹ *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), euclideanSq (S₂ x)) ≤
      Real.sqrt ((((3 : ℝ) ^ n) ^ d)⁻¹ *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ n), (euclideanSq (S₁ x) + euclideanSq (S₂ x))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by rw [hA]; linarith) hVinv)
  rw [lemma108_vectorRms_eq hs, lemma108_vectorRms_eq hs, e₁, e₂,
    ← ENNReal.ofReal_add hN₁0 hN₂0, ← ENNReal.ofReal_mul hCpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX := Real.sqrt_nonneg (lemma108KE d Λ C₁₃ * 3 ^ d)
  have hNN : 0 ≤ ((3 : ℝ) ^ n)⁻¹ * (N₁ + N₂) := mul_nonneg (inv_nonneg.2 hs.le)
    (add_nonneg hN₁0 hN₂0)
  have key : 2 * (Real.sqrt (lemma108KE d Λ C₁₃ * 3 ^ d) * (((3 : ℝ) ^ n)⁻¹ * (N₁ + N₂))) +
      ((3 : ℝ) ^ n)⁻¹ * (N₁ + N₂) =
      lemma108Const d Λ C₁₃ * ((3 : ℝ) ^ n)⁻¹ * (N₁ + N₂) := by
    unfold lemma108Const
    ring
  linarith

/-- **Lemma 10.8 on cubes**, the statement frozen in `WIP10j.lean`. -/
def lemma_10_8_scale_statement (d : ℕ) : Prop :=
  ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (S₁ S₂ : Vec d → Vec d),
    a.IsResponseField (triadicCube d (n + 1)) S₁ S₂ →
      ENNReal.ofReal (vectorRms volume (triadicCube d n) S₁ +
          vectorRms volume (triadicCube d n) S₂) ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ n)⁻¹) *
          (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
            vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂)

/-- **Lemma 10.8 on cubes** (the Caccioppoli inequality in `S(U)`), in the form used in the proof of
Lemma 10.16. -/
theorem lemma_10_8_scale (d : ℕ) : lemma_10_8_scale_statement d := by
  intro Λ
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, le_rfl, fun a n S₁ S₂ _ => ?_⟩
    have h : ∀ (U : Set (Vec 0)) (S : Vec 0 → Vec 0), vectorRms volume U S = 0 := by
      intro U S
      simp [vectorRms, euclideanSq, dot]
    simp [h]
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C₁₃, hC₁₃, h13⟩ := lemma_1_13_first (d := d)
    refine ⟨lemma108Const d Λ C₁₃, (lemma108Const_pos d Λ C₁₃).le, fun a n S₁ S₂ hS => ?_⟩
    simp only [triadicCube_eq_cube] at hS ⊢
    exact lemma108_scale_estimate (Nat.pos_of_ne_zero hd) a n hC₁₃
      (fun u G hH => by
        simpa only [triadicCube_eq_cube] using
          h13 (n + 1) u G (by simpa only [triadicCube_eq_cube] using hH)) hS


end QSH
