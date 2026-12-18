import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Smoothing

/-!
# Theorem 5.32, the Arzelà–Ascoli step

Armstrong–Kuusi–Mourrat, proof of Theorem 5.32 (p. 238): the embedding
`H^{-m}_loc → H^{-γ}_loc` (`γ > m`) is compact (the Filled gap recorded on `heatSmoothing_pairing`).
Its second half: the smoothed field
`G' = χ (Φ_ρ ∗ G)` of `heatSmoothing_pairing` pairs as `⟨u, G'⟩ = ∫ Σᵢ Gᵢ(x) ⟨u, K x i⟩ dx`, with the test fields
`K x i = (χ Φ_{x,ρ}) eᵢ` (`heatCutoffField_exists`, `pairing_heatCutoff_eq`).

The interchange of `u` and the integral (`pairing_integral_eq`): the Riemann sums on `a ℤ^d`
(`latticeFloor`) converge in every derivative of order `≤ m` (differentiation under the integral,
`listDerivative_integral_mul`, and uniform continuity, `partialY_modulus`), the norm of
`W^{m,2}(U)` is bounded by the suprema of the derivatives (`wkpNorm_le_of_abs_le`), and (B.4)
duality bounds the pairing. The same estimates give the bound and the equicontinuity of
`z ↦ ⟨u, K z i⟩` uniformly over `‖u‖_{H^{-m}(B_{R+1})} ≤ M` (`exists_pairing_modulus`).

The finite net (`heatCutoffPairing_finiteNet`): those bounds, a finite `δ`-net of the ball
`|x| ≤ R` and a finite net of the bounded set of the values at its points. The total boundedness
(`negSobolevBall_totallyBounded`): the heat smoothing at a small `ρ`, the finite net, and
`‖g‖_{L¹(B_R)} ≤ |B_R|^{1/2} ‖g‖_{H^γ(B_R)}`.

Step of the filled gap on the compact embedding; see `heatSmoothing_pairing`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Distributions ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Arzelà–Ascoli step -/

/-- The test fields `K x i = (χ · Φ_{x,ρ}) eᵢ` exist (`χ` smooth, compactly supported). -/
def heatCutoffField_exists_statement (d : ℕ) : Prop :=
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Vec d → Fin d → TestVecField d,
      ∀ x i y, K x i y = (χ y * heatKernel x ρ y) • (Pi.single i 1 : Vec d)

theorem heatCutoffField_exists : heatCutoffField_exists_statement d := by
  intro χ hχ hcχ ρ _
  refine ⟨fun x i => {
    toFun := fun y => (χ y * heatKernel x ρ y) • (Pi.single i 1 : Vec d)
    contDiff' := (hχ.mul (contDiff_heatKernel x ρ)).smul contDiff_const
    hasCompactSupport' := (hcχ.mul_right).smul_right
    tsupport_subset' := fun _ _ => trivial }, fun _ _ _ => rfl⟩

/-! ## Derivatives in `y` of a function of `(z, y)` -/

/-- The `y`-derivatives `∂_y^l F(z, y)` of a function of `(z, y)`. -/
def partialY (F : Vec d × Vec d → ℝ) : List (Fin d) → Vec d × Vec d → ℝ
  | [] => F
  | j :: l => fun p => fderiv ℝ (partialY F l) p (0, unitVector j)

theorem contDiff_partialY {F : Vec d × Vec d → ℝ} (hF : ContDiff ℝ ∞ F) (l : List (Fin d)) :
    ContDiff ℝ ∞ (partialY F l) := by
  induction l with
  | nil => exact hF
  | cons j l ih => exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_partialY {F : Vec d × Vec d → ℝ} (hF : HasCompactSupport F)
    (l : List (Fin d)) : HasCompactSupport (partialY F l) := by
  induction l with
  | nil => exact hF
  | cons j l ih =>
    exact (ih.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d × Vec d →L[ℝ] ℝ => L (0, unitVector j)) (by simp)

theorem listDerivative_partialY {F : Vec d × Vec d → ℝ} (hF : ContDiff ℝ ∞ F)
    (l : List (Fin d)) (z : Vec d) :
    listDerivative l (fun y => F (z, y)) = fun y => partialY F l (z, y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext y
    have hd : DifferentiableAt ℝ (partialY F l) (z, y) :=
      ((contDiff_partialY hF l).differentiable (by simp)) _
    change coordinateDerivative j (listDerivative l fun y => F (z, y)) y = _
    rw [ih]
    unfold coordinateDerivative
    rw [show (fun y => partialY F l (z, y)) = partialY F l ∘ fun y => (z, y) from rfl,
      (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)).fderiv]
    simp [partialY]

/-- Differentiation under the integral: `∂_j ∫ w(z) F(z, y) dz = ∫ w(z) ∂_{y_j} F(z, y) dz`. -/
theorem coordinateDerivative_integral_mul {F : Vec d × Vec d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hcF : HasCompactSupport F) {w : Vec d → ℝ} (hw : Integrable w) (j : Fin d) (y : Vec d) :
    coordinateDerivative j (fun y => ∫ z, w z * F (z, y)) y =
      ∫ z, w z * partialY F [j] (z, y) := by
  obtain ⟨C, hC⟩ := (hF.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcF.fderiv (𝕜 := ℝ))
  set F' : Vec d → Vec d → Vec d →L[ℝ] ℝ := fun y z =>
    w z • (fderiv ℝ F (z, y)).comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) with hF'
  have hcont : ∀ y, Continuous fun z => (fderiv ℝ F (z, y)).comp
      (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) := fun y =>
    ((hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const
  have hbd : ∀ y z, ‖F' y z‖ ≤ |w z| * C := fun y z => by
    rw [hF', norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans
      (hC _)
  obtain ⟨C0, hC0⟩ := hF.continuous.bounded_above_of_compact_support hcF
  have hFi : ∀ y, Integrable fun z => w z * F (z, y) := fun y =>
    hw.mul_bdd (hF.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC0 _)
  have hF'm : ∀ y, AEStronglyMeasurable (F' y) volume := fun y =>
    hw.aestronglyMeasurable.smul (hcont y).aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := y)
    (F := fun y z => w z * F (z, y)) (F' := F') (bound := fun z => |w z| * C) univ_mem
    (Eventually.of_forall fun y => (hFi y).aestronglyMeasurable) (hFi y) (hF'm y)
    (Eventually.of_forall fun z y _ => hbd y z) (hw.abs.mul_const C)
    (Eventually.of_forall fun z y _ => (((hF.differentiable (by simp)) (z, y)).hasFDerivAt.comp
      y (hasFDerivAt_prodMk_right z y)).const_mul (w z))
  have hF'i : Integrable (F' y) volume :=
    (hw.abs.mul_const C).mono' (hF'm y) (Eventually.of_forall fun z => hbd y z)
  unfold coordinateDerivative
  rw [hmain.fderiv, ContinuousLinearMap.integral_apply hF'i]
  simp [hF', partialY]

theorem listDerivative_integral_mul {F : Vec d × Vec d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hcF : HasCompactSupport F) {w : Vec d → ℝ} (hw : Integrable w) (l : List (Fin d)) :
    listDerivative l (fun y => ∫ z, w z * F (z, y)) = fun y => ∫ z, w z * partialY F l (z, y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext y
    change coordinateDerivative j (listDerivative l _) y = _
    rw [ih, coordinateDerivative_integral_mul (contDiff_partialY hF l)
      (hasCompactSupport_partialY hcF l) hw]
    rfl

/-! ## `W^{m,2}(U)` by the suprema; the pairing as a function of `z` -/

/-- The constant `Σ_{|l| ≤ m} |U|^{1/2}` bounding `‖f‖_{W^{m,2}(U)}` by the suprema of the
derivatives. -/
def supSobolevConst (U : Set (Vec d)) (m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1), ∑ _v : Fin j → Fin d, volume U ^ (2 : ℝ≥0∞).toReal⁻¹

theorem supSobolevConst_ne_top {U : Set (Vec d)} (hU : volume U ≠ ⊤) (m : ℕ) :
    supSobolevConst U m ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU

theorem wkpNorm_le_of_abs_le (U : Set (Vec d)) (m : ℕ) {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) {η : ℝ}
    (hη : ∀ j < m + 1, ∀ v : Fin j → Fin d, ∀ y, |listDerivative (List.ofFn v) f y| ≤ η) :
    wkpNorm U 2 m (fun l => listDerivative l f) ≤ supSobolevConst U m * ENNReal.ofReal η := by
  unfold wkpNorm supSobolevConst
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun v _ => ?_
  have h := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict U)
    (foldr_coordinateDerivative_smooth hf hcf (List.ofFn v)).1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le
      (hη j (Finset.mem_range.1 hj) v y))
  rwa [Measure.restrict_apply_univ] at h

theorem tsupport_partialY_subset (F : Vec d × Vec d → ℝ) (l : List (Fin d)) :
    tsupport (partialY F l) ⊆ tsupport F := by
  induction l with
  | nil => exact subset_rfl
  | cons j l ih =>
    exact (tsupport_comp_subset (g := fun L : Vec d × Vec d →L[ℝ] ℝ => L (0, unitVector j))
      (by simp) _).trans ((tsupport_fderiv_subset ℝ).trans ih)

/-- Uniform continuity in `z` of `∂_y^l Ψ(z, y)`, `|l| ≤ m`, uniformly in `y`. -/
theorem partialY_modulus {Ψ : Vec d × Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hcΨ : HasCompactSupport Ψ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z z' y, dist z z' < δ → ∀ j < m + 1, ∀ v : Fin j → Fin d,
      |partialY Ψ (List.ofFn v) (z, y) - partialY Ψ (List.ofFn v) (z', y)| ≤ η := by
  let I := Σ j : Fin (m + 1), (Fin j → Fin d)
  let P : Vec d × Vec d → I → ℝ := fun p l => partialY Ψ (List.ofFn l.2) p
  have hUC : UniformContinuous P := uniformContinuous_pi.2 fun l =>
    (hasCompactSupport_partialY hcΨ (List.ofFn l.2)).uniformContinuous_of_continuous
      (contDiff_partialY hΨ _).continuous
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuous_iff.1 hUC _ hη
  refine ⟨δ, hδ, fun z z' y hzz j hj v => ?_⟩
  have hd : dist (z, y) (z', y) < δ := by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  exact (dist_le_pi_dist (P (z, y)) (P (z', y)) ⟨⟨j, hj⟩, v⟩).trans (hδP hd).le

/-- **Bound and equicontinuity of `z ↦ ⟨L, h_z⟩`** for `h_z = Ψ(z, ·)`, `Ψ` smooth with compact
support, uniformly over `‖L‖_{H^{-m}(U)}`. -/
theorem exists_pairing_modulus {U : Set (Vec d)} (hU : IsOpen U) (hV : volume U ≠ ⊤) (m : ℕ)
    {Ψ : Vec d × Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hcΨ : HasCompactSupport Ψ)
    (h : Vec d → PDE.WeakTestFunction U) (hh : ∀ z y, h z y = Ψ (z, y)) :
    ∃ B : ℝ, (∀ z (L : PDE.WeakTestFunction U →ₗ[ℝ] ℝ),
        ENNReal.ofReal |L (h z)| ≤ negativeSobolevNormOn m 2 U L * ENNReal.ofReal B) ∧
      ∀ η > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → ∀ L : PDE.WeakTestFunction U →ₗ[ℝ] ℝ,
        ENNReal.ofReal |L (h z) - L (h z')| ≤
          negativeSobolevNormOn m 2 U L * ENNReal.ofReal η := by
  let I := Σ j : Fin (m + 1), (Fin j → Fin d)
  have hhd : ∀ z z' (l : List (Fin d)), listDerivative l (h z - h z').toFun =
      fun y => partialY Ψ l (z, y) - partialY Ψ l (z', y) := fun z z' l => by
    have e : (h z - h z').toFun = fun y => Ψ (z, y) - Ψ (z', y) := by
      funext y; simp [hh]
    have hs := foldr_coordinateDerivative_sub (hΨ.comp (contDiff_const.prodMk contDiff_id))
      (hΨ.comp (contDiff_const.prodMk contDiff_id)) l (f := fun y => Ψ (z, y))
      (g := fun y => Ψ (z', y))
    rw [e]
    refine hs.trans ?_
    funext y
    exact congrArg₂ (· - ·) (congrFun (listDerivative_partialY hΨ l z) y)
      (congrFun (listDerivative_partialY hΨ l z') y)
  set A := supSobolevConst U m with hAdef
  have hA : A ≠ ⊤ := supSobolevConst_ne_top hV m
  have hAe : ∀ c : ℝ, A * ENNReal.ofReal c = ENNReal.ofReal (A.toReal * c) := fun c => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
  choose C hC using fun l : I => Continuous.bounded_above_of_compact_support
    (contDiff_partialY hΨ (List.ofFn l.2)).continuous (hasCompactSupport_partialY hcΨ _)
  have hC0 : ∀ l, 0 ≤ C l := fun l => (norm_nonneg _).trans (hC l 0)
  refine ⟨A.toReal * ∑ l, C l, fun z L => ?_, fun η hη => ?_⟩
  · refine (ofReal_abs_le_negativeSobolevNormOn_mul_wkpNorm hU L (h z)).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [← hAe]
    have e : (h z).toFun = fun y => Ψ (z, y) := funext (hh z)
    refine wkpNorm_le_of_abs_le U m (h z).contDiff (h z).hasCompactSupport fun j hj v y => ?_
    rw [e, listDerivative_partialY hΨ]
    exact (hC ⟨⟨j, hj⟩, v⟩ (z, y)).trans
      (Finset.single_le_sum (fun l _ => hC0 l) (Finset.mem_univ (⟨⟨j, hj⟩, v⟩ : I)))
  · have hη' : 0 < η / (A.toReal + 1) := div_pos hη (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := partialY_modulus hΨ hcΨ m hη'
    refine ⟨δ, hδ, fun z z' hzz L => ?_⟩
    rw [← map_sub]
    refine (ofReal_abs_le_negativeSobolevNormOn_mul_wkpNorm hU L _).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine (wkpNorm_le_of_abs_le U m (h z - h z').contDiff (h z - h z').hasCompactSupport
      (η := η / (A.toReal + 1)) fun j hj v y => ?_).trans ?_
    · rw [hhd]
      exact hδP z z' y hzz j hj v
    · rw [hAe]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := A)]

/-! ## Riemann sums on `a ℤ^d` -/

/-- The lattice point `a ⌊z/a⌋` of `a ℤ^d` below `z`. -/
def latticeFloor (a : ℝ) (z : Vec d) : Vec d := fun j => a * ⌊z j / a⌋

theorem measurable_latticeFloor (a : ℝ) : Measurable (latticeFloor (d := d) a) := by
  refine measurable_pi_iff.2 fun j => ?_
  exact ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
    (Measurable.floor (f := fun z : Vec d => z j / a) (by fun_prop))).const_mul a

theorem dist_latticeFloor_lt {a : ℝ} (ha : 0 < a) (z : Vec d) : dist z (latticeFloor a z) < a := by
  rw [dist_pi_lt_iff ha]
  intro j
  rw [Real.dist_eq, latticeFloor, abs_lt]
  have h1 := (le_div_iff₀ ha).1 (Int.floor_le (z j / a))
  have h2 := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one (z j / a))
  constructor <;> linarith

theorem exists_finset_latticeFloor {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ P : Finset (Vec d), ∀ z : Vec d, ‖z‖ ≤ A → latticeFloor a z ∈ P := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈A / a⌉) ⌈A / a⌉).image
    fun k j => a * (k j : ℝ), fun z hz => Finset.mem_image.2 ⟨fun j => ⌊z j / a⌋, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro j
  have hj := abs_le.1 ((Real.norm_eq_abs (z j)).symm.trans_le ((norm_le_pi_norm z j).trans hz))
  have hA := Int.le_ceil (A / a)
  rw [Finset.mem_Icc]
  constructor
  · refine Int.le_floor.2 ?_
    rw [Int.cast_neg, le_div_iff₀ ha]
    nlinarith [(div_le_iff₀ ha).1 hA]
  · refine Int.cast_le.1 ((Int.floor_le _).trans (le_trans ?_ hA))
    exact div_le_div_of_nonneg_right hj.2 ha.le

/-- **Riemann sums on `a ℤ^d`**: `|Σ_{p ∈ P} (∫_{⌊z⌋_a = p} w) F(p) - ∫ w F| ≤ η ∫ |w|` when `F`
varies by at most `η` at distance `< a` and vanishes where `⌊z⌋_a ∉ P`. -/
theorem abs_sum_latticeFloor_sub_integral_le {a η : ℝ} (ha : 0 < a) {P : Finset (Vec d)}
    {w F : Vec d → ℝ} (hw : Integrable w) (hF : Continuous F) {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (hP : ∀ z, latticeFloor a z ∉ P → F z = 0)
    (hη : ∀ z z', dist z z' < a → |F z - F z'| ≤ η) :
    |∑ p ∈ P, (∫ z, (latticeFloor a ⁻¹' {p}).indicator w z) * F p - ∫ z, w z * F z| ≤
      η * ∫ z, |w z| := by
  classical
  have hm : ∀ p, MeasurableSet (latticeFloor (d := d) a ⁻¹' {p}) := fun p =>
    measurable_latticeFloor a (measurableSet_singleton p)
  have hwF : Integrable fun z => w z * F z := hw.mul_bdd hF.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hC z))
  have hi : ∀ p ∈ P, Integrable fun z => (latticeFloor a ⁻¹' {p}).indicator w z * F p :=
    fun p _ => (hw.indicator (hm p)).mul_const _
  have hη0 : 0 ≤ η := (abs_nonneg (F 0 - F 0)).trans (hη 0 0 (by rw [dist_self]; exact ha))
  rw [show ∑ p ∈ P, (∫ z, (latticeFloor a ⁻¹' {p}).indicator w z) * F p =
      ∫ z, ∑ p ∈ P, (latticeFloor a ⁻¹' {p}).indicator w z * F p by
    rw [integral_finsetSum P hi]
    exact Finset.sum_congr rfl fun p _ => (integral_mul_const _ _).symm,
    ← integral_sub (integrable_finsetSum P hi) hwF, ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hw.abs.const_mul η)
    (Eventually.of_forall fun z => ?_))
  have e : ∑ p ∈ P, (latticeFloor a ⁻¹' {p}).indicator w z * F p =
      if latticeFloor a z ∈ P then w z * F (latticeFloor a z) else 0 := by
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, ite_mul, zero_mul]
    exact Finset.sum_ite_eq P (latticeFloor a z) fun p => w z * F p
  rw [e, Real.norm_eq_abs]
  split_ifs with hz
  · rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hη _ _ (by rw [dist_comm]; exact dist_latticeFloor_lt ha z))
      (abs_nonneg _)
  · rw [hP z hz]
    simpa using mul_nonneg hη0 (abs_nonneg (w z))

theorem listDerivative_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (l : List (Fin d)) :
    listDerivative l (fun y => ∑ i ∈ s, c i * f i y) =
      fun y => ∑ i ∈ s, c i * listDerivative l (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := foldr_coordinateDerivative_const_mul (contDiff_const (c := (0 : ℝ))) 0 l
    simp only [zero_mul] at h
    simp only [Finset.sum_empty]
    exact h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := foldr_coordinateDerivative_add ((hf a).const_smul (c a))
      (ContDiff.sum (s := s) fun i _ => (hf i).const_smul (c i)) l
    simp only [smul_eq_mul] at h
    change l.foldr coordinateDerivative _ = _
    rw [h, foldr_coordinateDerivative_const_mul (hf a)]
    have ih' : l.foldr coordinateDerivative (fun y => ∑ i ∈ s, c i * f i y) =
        fun y => ∑ i ∈ s, c i * l.foldr coordinateDerivative (f i) y := ih
    rw [ih']
    rfl

/-! ## The interchange of the pairing and the integral -/

/-- `z ↦ ⟨L, Ψ(z, ·)⟩` is continuous when `‖L‖_{H^{-m}(U)} < ∞`. -/
theorem continuous_pairing {U : Set (Vec d)} (hU : IsOpen U) (hV : volume U ≠ ⊤) {m : ℕ}
    {Ψ : Vec d × Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hcΨ : HasCompactSupport Ψ)
    (h : Vec d → PDE.WeakTestFunction U) (hh : ∀ z y, h z y = Ψ (z, y))
    (L : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (hL : negativeSobolevNormOn m 2 U L ≠ ⊤) :
    Continuous fun z => L (h z) := by
  set N := (negativeSobolevNormOn m 2 U L).toReal
  obtain ⟨-, -, hmod⟩ := exists_pairing_modulus hU hV m hΨ hcΨ h hh
  refine Metric.continuous_iff.2 fun z ε hε => ?_
  have hε' : 0 < ε / (N + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδL⟩ := hmod _ hε'
  refine ⟨δ, hδ, fun z' hz' => ?_⟩
  have hle := hδL z' z hz' L
  rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  rw [Real.dist_eq]
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := negativeSobolevNormOn m 2 U L)]

/-- **The interchange of `L` and the integral**: `⟨L, ∫ w(z) Ψ(z, ·) dz⟩ = ∫ w(z) ⟨L, Ψ(z, ·)⟩ dz`
for `L` of finite `H^{-m}(U)` norm, `Ψ` smooth with compact support, `w` continuous with compact
support (Riemann sums on `a ℤ^d`, `a → 0`, in every derivative of order `≤ m`). Sup-norm
`Metric.closedBall` only as auxiliary compact/bounded sets (any compact set containing `{|x| ≤ R}`
works); every stated ball is `QSH.ball`. -/
theorem pairing_integral_eq {U : Set (Vec d)} (hU : IsOpen U) (hV : volume U ≠ ⊤) {m : ℕ}
    (L : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (hL : negativeSobolevNormOn m 2 U L ≠ ⊤)
    {Ψ : Vec d × Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hcΨ : HasCompactSupport Ψ)
    (h : Vec d → PDE.WeakTestFunction U) (hh : ∀ z y, h z y = Ψ (z, y))
    {w : Vec d → ℝ} (hw : Continuous w) (hcw : HasCompactSupport w)
    (g : PDE.WeakTestFunction U) (hg : ∀ y, g y = ∫ z, w z * Ψ (z, y)) :
    L g = ∫ z, w z * L (h z) := by
  classical
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hcw
  set N := (negativeSobolevNormOn m 2 U L).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set A := (supSobolevConst U m).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hreal : ∀ {x c : ℝ}, 0 ≤ c → ENNReal.ofReal x ≤ negativeSobolevNormOn m 2 U L *
      ENNReal.ofReal c → x ≤ N * c := fun {x c} hc hle => by
    rwa [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul hN0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hN0 hc)] at hle
  obtain ⟨B, hB, hmod⟩ := exists_pairing_modulus hU hV m hΨ hcΨ h hh
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec d × Vec d)).1
    hcΨ.isCompact.isBounded
  have hout : ∀ z y, R0 < ‖z‖ → (z, y) ∉ tsupport Ψ := fun z y hz hzy => by
    have := mem_closedBall_zero_iff.1 (hR0 hzy)
    rw [Prod.norm_def] at this
    exact absurd ((le_max_left _ _).trans this) (not_le.2 hz)
  have hh0 : ∀ z, R0 < ‖z‖ → h z = 0 := fun z hz => PDE.WeakTestFunction.ext (funext fun y => by
    rw [hh]; exact image_eq_zero_of_notMem_tsupport (hout z y hz))
  have hFc : Continuous fun z => L (h z) := continuous_pairing hU hV hΨ hcΨ h hh L hL
  -- the estimate at precision `η`
  have key : ∀ η > 0, |L g - ∫ z, w z * L (h z)| ≤ η * ((N * A + N) * ∫ z, |w z|) := by
    intro η hη
    obtain ⟨δ, hδ, hδL⟩ := hmod η hη
    obtain ⟨δ', hδ', hδP⟩ := partialY_modulus hΨ hcΨ m hη
    set a := min δ δ' with ha_def
    have ha : 0 < a := lt_min hδ hδ'
    obtain ⟨P, hP⟩ := exists_finset_latticeFloor (d := d) ha R0
    have hPz : ∀ z, latticeFloor a z ∉ P → R0 < ‖z‖ := fun z hz =>
      not_le.1 fun h' => hz (hP z h')
    set c : Vec d → ℝ := fun p => ∫ z, (latticeFloor a ⁻¹' {p}).indicator w z with hc
    set ga : PDE.WeakTestFunction U := ∑ p ∈ P, c p • h p with hga
    have hev : ∀ y, ga y = ∑ p ∈ P, c p * Ψ (p, y) := fun y => by
      rw [hga]
      have := map_sum (AddMonoidHom.mk' (fun φ : PDE.WeakTestFunction U => φ.toFun y)
        fun _ _ => rfl) (fun p => c p • h p) P
      simp only [AddMonoidHom.mk'_apply] at this
      change (∑ p ∈ P, c p • h p).toFun y = _
      rw [this]
      exact Finset.sum_congr rfl fun p _ => by simp [hh]
    -- the sum against `L`
    have h1 : |L ga - ∫ z, w z * L (h z)| ≤ η * N * ∫ z, |w z| := by
      have hLga : L ga = ∑ p ∈ P, c p * L (h p) := by
        rw [hga, map_sum]; exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
      rw [hLga, mul_comm η N]
      refine abs_sum_latticeFloor_sub_integral_le ha hwi hFc (C := N * max B 0)
        (fun z => hreal (le_max_right B 0) ((hB z L).trans (mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)))
        (fun z hz => by rw [hh0 z (hPz z hz), map_zero]) fun z z' hzz => ?_
      exact hreal hη.le (hδL z z' (hzz.trans_le (min_le_left _ _)) L)
    -- the difference `g - ga` in `W^{m,2}(U)`
    have h2 : |L g - L ga| ≤ N * (A * (η * ∫ z, |w z|)) := by
      have hwη : 0 ≤ η * ∫ z, |w z| := mul_nonneg hη.le (integral_nonneg fun _ => abs_nonneg _)
      rw [← map_sub]
      refine hreal (mul_nonneg hA0 hwη)
        ((ofReal_abs_le_negativeSobolevNormOn_mul_wkpNorm hU L _).trans
          (mul_le_mul_of_nonneg_left ?_ zero_le))
      rw [ENNReal.ofReal_mul hA0, hA, ENNReal.ofReal_toReal (supSobolevConst_ne_top hV m)]
      refine wkpNorm_le_of_abs_le U m (g - ga).contDiff (g - ga).hasCompactSupport
        fun j hj v y => ?_
      set l := List.ofFn v
      have eg : listDerivative l g.toFun = fun y => ∫ z, w z * partialY Ψ l (z, y) := by
        rw [show g.toFun = fun y => ∫ z, w z * Ψ (z, y) from funext hg]
        exact listDerivative_integral_mul hΨ hcΨ hwi l
      have ega : listDerivative l ga.toFun = fun y => ∑ p ∈ P, c p * partialY Ψ l (p, y) := by
        rw [show ga.toFun = fun y => ∑ p ∈ P, c p * Ψ (p, y) from funext hev,
          listDerivative_finset_sum P c (f := fun p y => Ψ (p, y))
            (fun p => hΨ.comp (contDiff_const.prodMk contDiff_id)) l]
        funext y
        exact Finset.sum_congr rfl fun p _ => by rw [listDerivative_partialY hΨ l p]
      have es : listDerivative l (g - ga).toFun y =
          listDerivative l g.toFun y - listDerivative l ga.toFun y :=
        congrFun (foldr_coordinateDerivative_sub g.contDiff ga.contDiff l) y
      rw [es, eg, ega, abs_sub_comm]
      obtain ⟨C, hC⟩ := (contDiff_partialY hΨ l).continuous.bounded_above_of_compact_support
        (hasCompactSupport_partialY hcΨ l)
      refine abs_sum_latticeFloor_sub_integral_le ha hwi
        ((contDiff_partialY hΨ l).continuous.comp (continuous_id.prodMk continuous_const))
        (fun z => (Real.norm_eq_abs _).symm.trans_le (hC _)) (fun z hz => ?_)
        fun z z' hzz => hδP z z' y (hzz.trans_le (min_le_right _ _)) j hj v
      exact image_eq_zero_of_notMem_tsupport fun hm =>
        hout z y (hPz z hz) (tsupport_partialY_subset Ψ l hm)
    calc |L g - ∫ z, w z * L (h z)| ≤ |L g - L ga| + |L ga - ∫ z, w z * L (h z)| :=
          abs_sub_le _ _ _
      _ ≤ N * (A * (η * ∫ z, |w z|)) + η * N * ∫ z, |w z| := add_le_add h2 h1
      _ = η * ((N * A + N) * ∫ z, |w z|) := by ring
  have hK : 0 ≤ (N * A + N) * ∫ z, |w z| :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK1 : 0 < ((N * A + N) * ∫ z, |w z|) + 1 := add_pos_of_nonneg_of_pos hK one_pos
  refine (key _ (div_pos hε hK1)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hK1, mul_add, mul_one]
  exact le_add_of_nonneg_right hε.le

/-- **The smoothed pairing**: `⟨u, χ (Φ_ρ ∗ G)⟩ = ∫ ∑ᵢ Gᵢ(x) ⟨u, K x i⟩ dx` for `u` with finite
`H^{-m}(B_{R+1})` norm (the interchange of `u` and the integral). -/
def pairing_heatCutoff_eq_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (R ρ : ℝ), 0 < R → 0 < ρ →
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1) →
  ∀ K : Vec d → Fin d → TestVecField d,
    (∀ x i y, K x i y = (χ y * heatKernel x ρ y) • (Pi.single i 1 : Vec d)) →
  ∀ G G' : TestVecField d, (∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z) →
  ∀ u : TestVecField d →ₗ[ℝ] ℝ, negSobolevBallNorm m (R + 1) u ≠ ⊤ →
    u G' = ∫ x, ∑ i : Fin d, G x i * u (K x i)

theorem pairing_heatCutoff_eq : pairing_heatCutoff_eq_statement d := by
  intro m R ρ _ _ χ hχ hcχ hχR K hK G G' hG' u hu
  set U := QSH.ball (0 : Vec d) (R + 1) with hUdef
  have hUo : IsOpen U := isOpen_ball 0 (R + 1)
  have hV : volume U ≠ ⊤ := volume_ball_ne_top' 0 (R + 1)
  have hGs : ∀ i, Continuous fun z => G z i := fun i => (contDiff_pi.1 G.contDiff i).continuous
  have hGc : ∀ i, HasCompactSupport fun z => G z i := fun i =>
    G.hasCompactSupport.comp_left (g := fun v : Vec d => v i) rfl
  obtain ⟨θ, hθ, hcθ, -, -, hθ1⟩ := exists_cutoff_of_isCompact isOpen_univ
    G.hasCompactSupport.isCompact (Set.subset_univ _)
  have hθG : ∀ z i, θ z * G z i = G z i := fun z i => by
    by_cases hz : z ∈ tsupport (G : Vec d → Vec d)
    · rw [(hθ1 z hz).eq_of_nhds, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have hΦ : ContDiff ℝ ∞ fun p : Vec d × Vec d => heatKernel p.1 ρ p.2 :=
    (contDiff_euclideanHeatKernel (ρ ^ 2)).comp (contDiff_snd.sub contDiff_fst)
  set Ψ : Vec d × Vec d → ℝ := fun p => θ p.1 * (χ p.2 * heatKernel p.1 ρ p.2) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := (hθ.comp contDiff_fst).mul ((hχ.comp contDiff_snd).mul hΦ)
  have hcΨ : HasCompactSupport Ψ :=
    HasCompactSupport.intro (hcθ.isCompact.prod hcχ.isCompact) fun p hp => by
      rcases not_and_or.1 (Set.mem_prod.not.1 hp) with h1 | h1 <;>
        simp [hΨdef, image_eq_zero_of_notMem_tsupport h1]
  let k : Vec d → PDE.WeakTestFunction U := fun z =>
    { toFun := fun y => χ y * heatKernel z ρ y
      contDiff := hχ.mul (contDiff_heatKernel z ρ)
      hasCompactSupport := hcχ.mul_right
      tsupport_subset := tsupport_mul_subset_left.trans hχR }
  have hG'U : tsupport (G' : Vec d → Vec d) ⊆ U := by
    rw [show (G' : Vec d → Vec d) = fun y => χ y • ∫ z, heatKernel z ρ y • G z from funext hG']
    exact (tsupport_smul_subset_left _ _).trans hχR
  let g : Fin d → PDE.WeakTestFunction U := fun i =>
    { toFun := fun y => G' y i
      contDiff := (testVecField_component G' hG'U i).1
      hasCompactSupport := (testVecField_component G' hG'U i).2.1
      tsupport_subset := (testVecField_component G' hG'U i).2.2 }
  have hsum : G' = ∑ i, weakTestVecField i (g i) := TestFunction.ext fun y => funext fun j => by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    change G' y j = ∑ i, G' y i * (Pi.single i 1 : Vec d) j
    simp [Pi.single_apply]
  have hL : ∀ i, negativeSobolevNormOn m 2 U (testVecComponent U i u) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hu (le_iSup (fun i => negativeSobolevNormOn (m : ℝ) 2 U
      (testVecComponent U i u)) i)
  have hint : ∀ y i, Integrable fun z => (heatKernel z ρ y • G z) i := fun y i => by
    have hc : Continuous fun z => heatKernel z ρ y * G z i :=
      ((contDiff_euclideanHeatKernel (ρ ^ 2)).continuous.comp
        (continuous_const.sub continuous_id)).mul (hGs i)
    exact hc.integrable_of_hasCompactSupport ((hGc i).mul_left (f := fun z => heatKernel z ρ y))
  have hS : ∀ i, testVecComponent U i u (g i) =
      ∫ z, G z i * testVecComponent U i u (θ z • k z) := fun i =>
    pairing_integral_eq hUo hV _ (hL i) hΨ hcΨ (fun z => θ z • k z) (fun z y => rfl) (hGs i)
      (hGc i) (g i) fun y => by
        change G' y i = _
        rw [hG', Pi.smul_apply, smul_eq_mul, eval_integral (hint y) i, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, hΨdef]
        linear_combination (-(χ y * heatKernel z ρ y)) * hθG z i
  have hpt : ∀ z i, G z i * testVecComponent U i u (θ z • k z) = G z i * u (K z i) := by
    intro z i
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (G z i) (θ z), hθG]
    congr 1
    exact congrArg u (TestFunction.ext fun y => (hK z i y).symm)
  have hc : ∀ i, Integrable fun z => G z i * testVecComponent U i u (θ z • k z) := fun i =>
    ((hGs i).mul (continuous_pairing hUo hV hΨ hcΨ (fun z => θ z • k z) (fun z y => rfl) _
      (hL i))).integrable_of_hasCompactSupport (hGc i).mul_right
  calc u G' = ∑ i, testVecComponent U i u (g i) := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        rfl
    _ = ∫ x, ∑ i : Fin d, G x i * testVecComponent U i u (θ x • k x) := by
        rw [integral_finsetSum _ fun i _ => hc i]
        exact Finset.sum_congr rfl fun i _ => hS i
    _ = ∫ x, ∑ i : Fin d, G x i * u (K x i) := by
        simp only [hpt]

/-! ## The finite net -/

/-- **Arzelà–Ascoli** (the content of Mathlib
`BoundedContinuousFunction.arzela_ascoli`, proved here directly by finite nets): on
`{u : ‖u‖_{H^{-m}(B_{R+1})} ≤ M}` the functions `x ↦ ⟨u, K x i⟩` on `|x| ≤ R` are bounded and
equicontinuous, so for every `ε > 0` finitely many `v` of that set are `ε`-close in sup norm. -/
def heatCutoffPairing_finiteNet_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (R ρ M : ℝ), 0 < R → 0 < ρ →
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1) →
  ∀ K : Vec d → Fin d → TestVecField d,
    (∀ x i y, K x i y = (χ y * heatKernel x ρ y) • (Pi.single i 1 : Vec d)) →
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ),
    (∀ v ∈ F, negSobolevBallNorm m (R + 1) v ≤ ENNReal.ofReal M) ∧
    ∀ u : TestVecField d →ₗ[ℝ] ℝ, negSobolevBallNorm m (R + 1) u ≤ ENNReal.ofReal M →
      ∃ v ∈ F, ∀ x : Vec d, euclideanNorm x ≤ R → ∀ i : Fin d, |u (K x i) - v (K x i)| < ε

/-- **The Arzelà–Ascoli step, the finite net** (`heatCutoffPairing_finiteNet_statement`): bound and equicontinuity
of `x ↦ ⟨u, K x i⟩` on `|x| ≤ R` (`exists_pairing_modulus`), a finite `δ`-net of the ball, and a
finite net of the bounded set of the values at its points. Sup-norm `Metric.closedBall` only as
auxiliary compact/bounded sets (any compact set containing `{|x| ≤ R}` works); every stated ball is
`QSH.ball`. -/
theorem heatCutoffPairing_finiteNet : heatCutoffPairing_finiteNet_statement d := by
  intro m R ρ M _ _ χ hχ hcχ hχR K hK ε hε
  set U := QSH.ball (0 : Vec d) (R + 1)
  obtain ⟨θ, hθ, hcθ, -, -, hθ1⟩ := exists_cutoff_of_isCompact isOpen_univ
    (isCompact_closedBall (0 : Vec d) R) (Set.subset_univ _)
  set Ψ : Vec d × Vec d → ℝ := fun p => θ p.1 * (χ p.2 * heatKernel p.1 ρ p.2) with hΨdef
  have hcΨ : HasCompactSupport Ψ :=
    HasCompactSupport.intro (hcθ.isCompact.prod hcχ.isCompact) fun p hp => by
      rcases not_and_or.1 (Set.mem_prod.not.1 hp) with h1 | h1 <;>
        simp [hΨdef, image_eq_zero_of_notMem_tsupport h1]
  let k : Vec d → PDE.WeakTestFunction U := fun z =>
    { toFun := fun y => θ z * (χ y * heatKernel z ρ y)
      contDiff := contDiff_const.mul (hχ.mul (contDiff_heatKernel z ρ))
      hasCompactSupport := hcχ.mul_right.mul_left
      tsupport_subset := tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχR) }
  obtain ⟨B, hB, hmod⟩ := exists_pairing_modulus (isOpen_ball 0 (R + 1))
    (volume_ball_ne_top' 0 (R + 1)) m ((hθ.comp contDiff_fst).mul ((hχ.comp contDiff_snd).mul
      ((contDiff_euclideanHeatKernel (ρ ^ 2)).comp (contDiff_snd.sub contDiff_fst)))) hcΨ k
    fun _ _ => rfl
  have hKk : ∀ x : Vec d, ‖x‖ ≤ R → ∀ i (u : TestVecField d →ₗ[ℝ] ℝ),
      u (K x i) = testVecComponent U i u (k x) := fun x hx i u => by
    have hθx : θ x = 1 := (hθ1 x (mem_closedBall_zero_iff.2 hx)).eq_of_nhds
    exact congrArg u (TestFunction.ext fun y => by rw [hK]; simp [k, hθx]; rfl)
  set S := {u : TestVecField d →ₗ[ℝ] ℝ | negSobolevBallNorm m (R + 1) u ≤ ENNReal.ofReal M}
  set M' := max M 0
  have hre : ∀ {x c : ℝ}, 0 ≤ c → ∀ u ∈ S, ∀ i, ENNReal.ofReal x ≤
      negativeSobolevNormOn m 2 U (testVecComponent U i u) * ENNReal.ofReal c → x ≤ M' * c := by
    intro x c hc u hu i h
    have := h.trans (mul_le_mul_of_nonneg_right ((le_iSup (fun i => negativeSobolevNormOn (m : ℝ)
      2 U (testVecComponent U i u)) i).trans (hu.trans (ENNReal.ofReal_le_ofReal
        (le_max_left M 0)))) zero_le)
    rwa [← ENNReal.ofReal_mul (le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hc)] at this
  have hη : 0 < ε / (4 * (M' + 1)) := by positivity
  obtain ⟨δ, hδ, hδL⟩ := hmod _ hη
  have hu1 : ∀ u ∈ S, ∀ x p, ‖x‖ ≤ R → ‖p‖ ≤ R → dist x p < δ → ∀ i,
      |u (K x i) - u (K p i)| < ε / 4 := fun u hu x p hx hp hxp i => by
    rw [hKk x hx, hKk p hp]
    refine (hre hη.le u hu i (hδL x p hxp _)).trans_lt ?_
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_max_right M 0]
  obtain ⟨T, hTs, hT, hTc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Vec d) R) hδ
  have := hT.fintype
  let Φ : (TestVecField d →ₗ[ℝ] ℝ) → T → Fin d → ℝ := fun u p i => u (K p i)
  have hbdd : Bornology.IsBounded (Φ '' S) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨M' * max B 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    change |u (K p i)| ≤ _
    rw [hKk p (mem_closedBall_zero_iff.1 (hTs p.2)) i u]
    exact hre (le_max_right B 0) u hu i ((hB _ _).trans (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (le_max_left B 0)) zero_le))
  obtain ⟨F0, hF0S, hF0f, hcov⟩ := Set.exists_subset_image_finite_and.1
    (Metric.finite_approx_of_totallyBounded
      (hbdd.isCompact_closure.totallyBounded.subset subset_closure) (ε / 4) (by positivity))
  refine ⟨hF0f.toFinset, fun v hv => hF0S (hF0f.mem_toFinset.1 hv), fun u hu => ?_⟩
  obtain ⟨_, ⟨v, hvF, rfl⟩, huv⟩ := Set.mem_iUnion₂.1 (hcov ⟨u, hu, rfl⟩)
  refine ⟨v, hF0f.mem_toFinset.2 hvF, fun x hx i => ?_⟩
  have hx' : ‖x‖ ≤ R := (norm_le_euclideanNorm x).trans hx
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hTc (mem_closedBall_zero_iff.2 hx'))
  have hp : ‖p‖ ≤ R := mem_closedBall_zero_iff.1 (hTs hpT)
  have h2 : |u (K p i) - v (K p i)| < ε / 4 := by
    have := (dist_le_pi_dist (Φ u ⟨p, hpT⟩) (Φ v ⟨p, hpT⟩) i).trans_lt
      ((dist_le_pi_dist (Φ u) (Φ v) ⟨p, hpT⟩).trans_lt (Metric.mem_ball.1 huv))
    rwa [Real.dist_eq] at this
  obtain ⟨a1, a2⟩ := abs_sub_lt_iff.1 (hu1 u hu x p hx' hp hxp i)
  obtain ⟨b1, b2⟩ := abs_sub_lt_iff.1 h2
  obtain ⟨c1, c2⟩ := abs_sub_lt_iff.1 (hu1 v (hF0S hvF) x p hx' hp hxp i)
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

/-! ## The total boundedness -/

/-- **The compact embedding as total boundedness** (heat smoothing and the Arzelà–Ascoli step; p. 238, no proof
printed): a set bounded in `H^{-m}(B_{R+1})` is totally bounded in `H^{-γ}(B_R)`, `γ > m`. -/
def negSobolevBall_totallyBounded_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (γ R M : ℝ), (m : ℝ) < γ → 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ F : Finset (TestVecField d →ₗ[ℝ] ℝ), ∀ u : TestVecField d →ₗ[ℝ] ℝ,
      negSobolevBallNorm m (R + 1) u ≤ ENNReal.ofReal M →
      ∃ v ∈ F, negSobolevBallNorm γ R (u - v) < ENNReal.ofReal ε

/-- `x ↦ ⟨u, K x i⟩` is continuous when `‖u‖_{H^{-m}(B_{R+1})} < ∞`: near a point `K x i` is
`θ(x) K x i` with `θ = 1` there (`continuous_pairing`). -/
theorem continuous_pairing_heatCutoff {m : ℕ} {R ρ : ℝ} {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hχR : tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1))
    {K : Vec d → Fin d → TestVecField d}
    (hK : ∀ x i y, K x i y = (χ y * heatKernel x ρ y) • (Pi.single i 1 : Vec d))
    {u : TestVecField d →ₗ[ℝ] ℝ} (hu : negSobolevBallNorm m (R + 1) u ≠ ⊤) (i : Fin d) :
    Continuous fun x => u (K x i) := by
  set U := QSH.ball (0 : Vec d) (R + 1)
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  obtain ⟨θ, hθ, hcθ, -, -, hθ1⟩ := exists_cutoff_of_isCompact isOpen_univ
    (isCompact_singleton (x := x0)) (Set.subset_univ _)
  set Ψ : Vec d × Vec d → ℝ := fun p => θ p.1 * (χ p.2 * heatKernel p.1 ρ p.2) with hΨdef
  have hcΨ : HasCompactSupport Ψ :=
    HasCompactSupport.intro (hcθ.isCompact.prod hcχ.isCompact) fun p hp => by
      rcases not_and_or.1 (Set.mem_prod.not.1 hp) with h1 | h1 <;>
        simp [hΨdef, image_eq_zero_of_notMem_tsupport h1]
  let k : Vec d → PDE.WeakTestFunction U := fun z =>
    { toFun := fun y => θ z * (χ y * heatKernel z ρ y)
      contDiff := contDiff_const.mul (hχ.mul (contDiff_heatKernel z ρ))
      hasCompactSupport := hcχ.mul_right.mul_left
      tsupport_subset := tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχR) }
  have hL : negativeSobolevNormOn m 2 U (testVecComponent U i u) ≠ ⊤ := ne_top_of_le_ne_top hu
    (le_iSup (fun i => negativeSobolevNormOn (m : ℝ) 2 U (testVecComponent U i u)) i)
  refine (continuous_pairing (isOpen_ball 0 (R + 1)) (volume_ball_ne_top' 0 (R + 1))
    ((hθ.comp contDiff_fst).mul ((hχ.comp contDiff_snd).mul
      ((contDiff_euclideanHeatKernel (ρ ^ 2)).comp (contDiff_snd.sub contDiff_fst)))) hcΨ k
    (fun _ _ => rfl) _ hL).continuousAt.congr ?_
  filter_upwards [hθ1 x0 rfl] with x hx
  exact (congrArg u (TestFunction.ext fun y => by rw [hK]; simp [k, hx]; rfl)).symm

/-- The norm (B.3) of the zero function is `0`. -/
theorem sobolevTestNormOn_zero (γ : ℝ) (U : Set (Vec d)) :
    sobolevTestNormOn γ 2 U (fun _ => 0) = 0 := by
  have hl : ∀ l : List (Fin d), listDerivative l (fun _ : Vec d => (0 : ℝ)) = fun _ => 0 :=
    fun l => by
      have h := foldr_coordinateDerivative_const_mul (contDiff_const (c := (0 : ℝ))) 0 l
      simp only [zero_mul] at h
      exact h
  unfold sobolevTestNormOn
  split_ifs <;> simp [wkpNorm, fractionalSobolevNormOn, fractionalSeminormOn, hl]

/-- **The Arzelà–Ascoli step, the total boundedness** (`negSobolevBall_totallyBounded_statement`): cut off at
`B_{R+1/2}`, smooth at a small `ρ` (`heatSmoothing_pairing`), take the finite net of the pairings
(`heatCutoffPairing_finiteNet`) and `‖g‖_{L¹(B_R)} ≤ |B_R|^{1/2} ‖g‖_{H^γ(B_R)}`. Sup-norm
`Metric.closedBall` only as auxiliary compact/bounded sets (any compact set containing
`{|x| ≤ R}` works); every stated ball is `QSH.ball`. -/
theorem negSobolevBall_totallyBounded : negSobolevBall_totallyBounded_statement d := by
  intro m γ R M hmγ hR ε hε
  set B := QSH.ball (0 : Vec d) R
  have hKc : IsCompact {x : Vec d | euclideanNorm x ≤ R + 1 / 2} :=
    (isCompact_closedBall (0 : Vec d) (R + 1 / 2)).of_isClosed_subset
      (isClosed_le euclideanNorm_continuous continuous_const)
      fun x hx => mem_closedBall_zero_iff.2 ((norm_le_euclideanNorm x).trans hx)
  obtain ⟨χ, hχ, hcχ, hχR, -, hχ1⟩ := exists_cutoff_of_isCompact (isOpen_ball 0 (R + 1)) hKc
    fun x (hx : euclideanNorm x ≤ R + 1 / 2) =>
      show euclideanNorm (x - 0) < R + 1 by rw [sub_zero]; linarith
  obtain ⟨κ, C, hκ, hC, hsm⟩ := heatSmoothing_pairing m γ R hmγ hR χ hχ hcχ hχR fun x hx =>
    (hχ1 x (show euclideanNorm x ≤ R + 1 / 2 by
      have h : euclideanNorm (x - 0) < R + 1 / 2 := hx
      rw [sub_zero] at h; exact h.le)).eq_of_nhds
  -- the smoothing scale
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set t := ε / (8 * C * (M' + 1)) with ht
  have ht0 : 0 < t := by positivity
  set ρ := min 1 (t ^ (1 / κ)) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (Real.rpow_pos_of_pos ht0 _)
  have hρκ : C * ρ ^ κ * M' ≤ ε / 8 := by
    have h1 : ρ ^ κ ≤ t := by
      calc ρ ^ κ ≤ (t ^ (1 / κ)) ^ κ := Real.rpow_le_rpow hρ.le (min_le_right _ _) hκ.le
        _ = t := by rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
    calc C * ρ ^ κ * M' ≤ C * t * M' := by gcongr
      _ = ε / 8 * (M' / (M' + 1)) := by rw [ht]; field_simp
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  -- the net
  obtain ⟨K, hK⟩ := heatCutoffField_exists χ hχ hcχ ρ hρ
  set V := volume B ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hVdef
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_ne_top' 0 R)
  set ε' := ε / (4 * (V.toReal + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨F, hFM, hFnet⟩ := heatCutoffPairing_finiteNet m R ρ M hR hρ χ hχ hcχ hχR K hK ε' hε'0
  refine ⟨F, fun u hu => ?_⟩
  obtain ⟨v, hvF, hv⟩ := hFnet u hu
  refine ⟨v, hvF, lt_of_le_of_lt (b := ENNReal.ofReal (ε / 2)) ?_
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))⟩
  unfold negSobolevBallNorm negativeSobolevNormOn
  refine iSup_le fun i => iSup_le fun g => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨g, hg⟩ := g
  change |(u - v) (weakTestVecField i g)| ≤ ε / 2
  set G := weakTestVecField i g with hGdef
  obtain ⟨G', hG'eq, hG'⟩ := hsm ρ hρ (min_le_left _ _) G
    ((tsupport_smul_subset_left _ _).trans g.tsupport_subset)
  -- `‖G‖_{H^γ(B_R)} ≤ 1`
  have hnorm : vecSobolevTestNormOn γ B (G : Vec d → Vec d) ≤ 1 := by
    unfold vecSobolevTestNormOn
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    · change sobolevTestNormOn γ _ B (fun x => g x * (Pi.single i 1 : Vec d) i) ≤ 1
      simpa only [Pi.single_eq_same, mul_one] using hg
    · change sobolevTestNormOn γ _ B (fun x => g x * (Pi.single i 1 : Vec d) j) = 0
      simp only [Pi.single_eq_of_ne hji, mul_zero, conjExponent_two_eq_two]
      exact sobolevTestNormOn_zero γ B
  have hsmo : ∀ w : TestVecField d →ₗ[ℝ] ℝ, negSobolevBallNorm m (R + 1) w ≤ ENNReal.ofReal M →
      |w G - w G'| ≤ ε / 8 := fun w hw => by
    have h := (hG' w).trans (mul_le_mul' (mul_le_mul' le_rfl
      (hw.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))) hnorm)
    rw [mul_one, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h.trans hρκ
  -- the smoothed part
  have hpair : ∀ w : TestVecField d →ₗ[ℝ] ℝ, negSobolevBallNorm m (R + 1) w ≤ ENNReal.ofReal M →
      w G' = ∫ x, g x * w (K x i) := fun w hw => by
    rw [pairing_heatCutoff_eq m R ρ hR hρ χ hχ hcχ hχR K hK G G' hG'eq w
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∑ j, G x j * w (K x j) = g x * w (K x i)
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    · change g x * (Pi.single i 1 : Vec d) i * _ = _
      rw [Pi.single_eq_same, mul_one]
    · change g x * (Pi.single i 1 : Vec d) j * _ = 0
      rw [Pi.single_eq_of_ne hji, mul_zero, zero_mul]
  have hint : ∀ w : TestVecField d →ₗ[ℝ] ℝ, negSobolevBallNorm m (R + 1) w ≤ ENNReal.ofReal M →
      Integrable fun x => g x * w (K x i) := fun w hw =>
    (g.contDiff.continuous.mul (continuous_pairing_heatCutoff hχ hcχ hχR hK
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) i)).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right
  -- `∫ |g| ≤ |B_R|^{1/2} ‖g‖_{L²(B_R)} ≤ |B_R|^{1/2}`
  have hL1 : ∫ x, |g x| ≤ V.toReal := by
    have hm : AEStronglyMeasurable g.toFun volume := g.contDiff.continuous.aestronglyMeasurable
    have hg2 := hg
    rw [conjExponent_two_eq_two] at hg2
    have h2 : eLpNorm g.toFun 2 (volume.restrict B) ≤ 1 :=
      (eLpNorm_listDerivative_le_wkpNorm (m := 0) B g.toFun [] (by simp)).trans
        ((wkpNorm_le_sobolevTestNormOn (k := 0) (by push_cast; linarith [(Nat.cast_nonneg m :
          (0 : ℝ) ≤ m)]) 2 B g.toFun).trans hg2)
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm.restrict
      (μ := volume.restrict B)
    rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hm
      ((subset_tsupport _).trans g.tsupport_subset)] at h1
    have h3 : eLpNorm g.toFun 1 volume ≤ V :=
      h1.trans ((mul_le_mul' h2 le_rfl).trans_eq (one_mul _))
    calc ∫ x, |g x| = (eLpNorm g.toFun 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hm]
          · exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_eq_abs _).symm)
          · exact hm
      _ ≤ V.toReal := ENNReal.toReal_mono hV h3
  have hgi : Integrable fun x => |g x| :=
    (g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).abs
  have hI : |∫ x, g x * (u (K x i) - v (K x i))| ≤ ε / 4 := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hgi.const_mul ε')
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, mul_comm]
      by_cases hx : g x = 0
      · simp [hx]
      · have hxB : euclideanNorm (x - 0) < R := g.tsupport_subset (subset_tsupport _ hx)
        rw [sub_zero] at hxB
        exact mul_le_mul_of_nonneg_right (hv x hxB.le i).le (abs_nonneg _)
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hL1 hε'0.le).trans ?_
      rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [ENNReal.toReal_nonneg (a := V)]
  have e : (u - v) G = (u G - u G') - (v G - v G') + ∫ x, g x * (u (K x i) - v (K x i)) := by
    simp_rw [mul_sub]
    rw [integral_sub (hint u hu) (hint v (hFM v hvF)), ← hpair u hu, ← hpair v (hFM v hvF),
      LinearMap.sub_apply]
    ring
  rw [e]
  obtain ⟨a1, a2⟩ := abs_le.1 (hsmo u hu)
  obtain ⟨b1, b2⟩ := abs_le.1 (hsmo v (hFM v hvF))
  obtain ⟨c1, c2⟩ := abs_le.1 hI
  exact abs_le.2 ⟨by linarith, by linarith⟩

end QSH
