import QuantitativeStochasticHomogenization.AppE.CauchyDirichletUniqueness
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletBallStatement
import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate

/-!
# The Cauchy–Dirichlet problem on `(0, ∞) × B_R`: existence

Proof of `QSH.cauchyDirichletBall_existence_statement` (b15a), the existence input of Lemma E.8,
Step 1 (AKM.txt 30656–30667, (E.34)); card 4 of the route of `AppE/CauchyDirichletMollified.lean`.

* On `[0, n + 1]` the Lions construction of `AppE/CauchyDirichletTrace.lean`
  (`exists_domain_parH1_solution_initial`, datum `1_{B_R} γ`) gives a solution `sol n`
  (`exists_ballSolution`).
* By uniqueness (`ballSolution_unique`), `sol m = sol n` on `[0, n + 1]` for `n ≤ m`
  (`BallFamily.agree`).
* The glued function, `sol ⌊t⌋₊` at time `t` in `B_R` and `0` outside (`BallFamily.glued`), is
  in `L²(B_R × [0, ∞))` with its gradient: by the dissipation bound
  `2 ∫∫ a∇u·∇u ≤ ∫ γ²` (`integral_flux_grad_le_initial`) and the Poincaré inequality on the
  `H¹₀(B_R)` slices (`QSH.E7.poincare_H01_ball`, which needs `d ≥ 1`), uniformly in `n`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH.CauchyDirichlet

open QSH.MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-! ### Restriction in time -/

/-- Restriction of an energy function to a smaller time set (same representatives). -/
def restrictTimeSet {U : Set (Vec d)} {I J : Set ℝ} (hJI : J ⊆ I)
    (u : PDE.ParH1Function U I) : PDE.ParH1Function U J where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hJI) le_rfl)
  gradMemL2 i := (u.gradMemL2 i).mono_measure
    (Measure.restrict_mono (prod_mono subset_rfl hJI) le_rfl)
  sliceWeakGradient := ae_mono (Measure.restrict_mono hJI le_rfl) u.sliceWeakGradient
  sliceL2loc t ht K hK hKU := u.sliceL2loc t (hJI ht) K hK hKU
  weakCont ψ hψ := (u.weakCont ψ hψ).mono hJI

/-- The weak integrand vanishes off the support of the test. -/
theorem solIntegrand_eq_zero (a : CoefficientField d Λ) {φ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hz : z ∉ tsupport φ) (v : ℝ) (g : Vec d) :
    -(v * PDE.parTimeDeriv φ z) + dot ((a z.1).mulVec g + (fun _ => (0 : Vec d)) z)
      (PDE.parSpaceGrad φ z) = 0 :=
  weakIntegrand_eq_zero_of_notMem_tsupport hz v _

/-- A solution on `U × [0, T]` restricts to a solution on `U × [0, T']`, `T' ≤ T`. -/
theorem isParabolicSolution_restrictTimeSet (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : MeasurableSet U) {T T' : ℝ} (hTT : T' ≤ T) {u : PDE.ParH1Function U (Icc 0 T)}
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) :
    IsParabolicSolution a U (Icc 0 T') (restrictTimeSet (Icc_subset_Icc_right hTT) u)
      (fun _ => 0) := by
  intro φ
  let φ' : PDE.ParTestFunction U (interior (Icc 0 T)) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, fun z hz =>
      ⟨(φ.tsupport_subset hz).1, interior_mono (Icc_subset_Icc_right hTT)
        (φ.tsupport_subset hz).2⟩⟩
  obtain ⟨hi, he⟩ := hu φ'
  have hsub : tsupport φ.toFun ⊆ U ×ˢ Icc 0 T' := fun z hz =>
    ⟨(φ.tsupport_subset hz).1, interior_subset (φ.tsupport_subset hz).2⟩
  have hsub' : U ×ˢ Icc 0 T' ⊆ U ×ˢ Icc 0 T := prod_mono subset_rfl (Icc_subset_Icc_right hTT)
  refine ⟨hi.mono_set hsub', ?_⟩
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.prod measurableSet_Icc) hsub'
    fun z hz => solIntegrand_eq_zero a (fun h => hz.2 (hsub h)) _ _).symm.trans he

/-! ### The solutions on `[0, T]` -/

/-- **A solution on `B_R × [0, T]`** with initial value `γ` (the Lions construction). -/
theorem exists_ballSolution (a : CoefficientField d Λ) {R : ℝ} {γ : Vec d → ℝ}
    (hγ : MemLp γ 2 (volume.restrict (ball (0 : Vec d) R))) {T : ℝ} (hT : 0 < T) :
    ∃ w : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T),
      IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) w (fun _ => 0) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        H01 (ball (0 : Vec d) R) (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), w.toFun (x, 0) = γ x := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  obtain ⟨w, h0, hH, heq⟩ := exists_domain_parH1_solution_initial (isOpen_ball_zero R)
    (volume_ball_zero_lt_top R).ne hT (isParabolicCoeff_coefficientField a univ (Icc 0 T))
    ((ball (0 : Vec d) R).indicator γ) ((memLp_indicator_iff_restrict hBm).2 hγ)
  refine ⟨w, fun φ => ?_, hH, ?_⟩
  · simp only [add_zero]
    exact heq φ
  · filter_upwards [h0, ae_restrict_mem hBm] with x hx hxB
    rw [hx, indicator_of_mem hxB]

/-! ### Equality from the time slices -/

/-- Two functions on `U × J` whose slices agree almost everywhere at every time of `J` agree
almost everywhere. -/
theorem ae_eq_of_forall_slice {U : Set (Vec d)} {J : Set ℝ} (hJ : MeasurableSet J)
    {f g : Vec d × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (U ×ˢ J)))
    (hg : AEStronglyMeasurable g (volume.restrict (U ×ˢ J)))
    (h : ∀ t ∈ J, ∀ᵐ x ∂(volume.restrict U), f (x, t) = g (x, t)) :
    f =ᵐ[volume.restrict (U ×ˢ J)] g := by
  have hm : AEMeasurable (fun z => ‖f z - g z‖ₑ) (volume.restrict (U ×ˢ J)) :=
    (hf.sub hg).enorm
  have h0 : ∫⁻ z, ‖f z - g z‖ₑ ∂(volume.restrict (U ×ˢ J)) = 0 := by
    rw [PDE.Parabolic.Energy.volume_restrict_prod] at hm ⊢
    rw [lintegral_prod_symm _ hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem hJ] with t ht
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h t ht] with x hx
    simp [hx]
  rw [lintegral_eq_zero_iff' hm] at h0
  filter_upwards [h0] with z hz
  have hz' : ‖f z - g z‖ₑ = 0 := hz
  rw [enorm_eq_zero, sub_eq_zero] at hz'
  exact hz'

/-! ### The energy bounds -/

section Bounds

variable (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R) {T : ℝ}
  (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
  (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
  (hH : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
    H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
  (hinit : IntegrableOn (fun x => u.toFun (x, 0) ^ 2) (ball (0 : Vec d) R))
include hΛ hR hu hH hinit

/-- `∫_0^T ∫_{B_R} |∇u|² ≤ ½ ∫_{B_R} u(·, 0)²`. -/
theorem integral_gradSq_le_initial (hT : 0 ≤ T) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 T, euclideanSq (u.grad z) ≤
      (1 / 2) * ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
  have hD := integral_flux_grad_le_initial hΛ a hR u hu hH hinit (t := T) ⟨hT, le_rfl⟩
  have hμT : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl
  have hfg : Integrable (fun z => PDE.vecDot (flux a u z) (u.grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)) :=
    integrable_vecDot (fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
      (fun i => (u.gradMemL2 i).mono_measure hμT)
  have hgg : Integrable (fun z => euclideanSq (u.grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)) :=
    integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hμT)
      (fun i => (u.gradMemL2 i).mono_measure hμT)
  have hle := integral_mono hgg hfg fun z => euclideanSq_le_vecDot_flux a u z
  linarith

omit hΛ hu hinit in
/-- **Poincaré on the slices**: `∫∫_{B_R × (0, T)} u² ≤ 16 R² ∫∫ |∇u|²` (as lower integrals). -/
theorem lintegral_sq_le_gradSq (hd : 0 < d) :
    ∫⁻ z in ball (0 : Vec d) R ×ˢ Ioo 0 T, ENNReal.ofReal (u.toFun z ^ 2) ≤
      ENNReal.ofReal (16 * R ^ 2 *
        ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 T, euclideanSq (u.grad z)) := by
  have hμT : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl
  have hm : AEMeasurable (fun z => ENNReal.ofReal (u.toFun z ^ 2))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)) :=
    ((u.memL2.aestronglyMeasurable.mono_measure hμT).aemeasurable.pow_const 2).ennreal_ofReal
  have hgg : Integrable (fun z => euclideanSq (u.grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)) :=
    integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hμT)
      (fun i => (u.gradMemL2 i).mono_measure hμT)
  rw [PDE.Parabolic.Energy.volume_restrict_prod] at hm hgg ⊢
  rw [lintegral_prod_symm _ hm, integral_prod_symm _ hgg, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((hgg.integral_prod_right).const_mul _)
      (Eventually.of_forall fun t => mul_nonneg (by positivity)
        (integral_nonneg fun x => euclideanSq_nonneg_mp _))]
  refine lintegral_mono_ae ?_
  filter_upwards [hH] with t ht
  have hu2 := ht.1
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => u.toFun (x, t) ^ 2) hu2.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (QSH.E7.poincare_H01_ball hd hR ht)

end Bounds

/-- A coordinate squared is below `|ξ|²`. -/
theorem sq_le_euclideanSq (v : Vec d) (i : Fin d) : v i ^ 2 ≤ euclideanSq v := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- `L²(U × [0, ∞))` from uniform bounds on the `U × (0, m + 1)`. -/
theorem memLp_Ici_of_pieces {U : Set (Vec d)} {f : Vec d × ℝ → ℝ}
    (hm : ∀ m : ℕ, AEStronglyMeasurable f (volume.restrict (U ×ˢ Ioo 0 ((m : ℝ) + 1))))
    {C : ℝ} (hC : ∀ m : ℕ, ∫⁻ z in U ×ˢ Ioo 0 ((m : ℝ) + 1), ENNReal.ofReal (f z ^ 2) ≤
      ENNReal.ofReal C) :
    MemLp f 2 (volume.restrict (U ×ˢ Ici 0)) := by
  have hunion : U ×ˢ Ioi (0 : ℝ) = ⋃ m : ℕ, U ×ˢ Ioo 0 ((m : ℝ) + 1) := by
    rw [← prod_iUnion]
    congr 1
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_gt t
      exact ⟨m, ht, by linarith⟩
    · rintro ⟨m, h1, -⟩
      exact h1
  have hμ : volume.restrict (U ×ˢ Ici (0 : ℝ)) = volume.restrict (U ×ˢ Ioi 0) := by
    rw [PDE.Parabolic.Energy.volume_restrict_prod, PDE.Parabolic.Energy.volume_restrict_prod,
      Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  have hdir : Directed (· ⊆ ·) (fun m : ℕ => U ×ˢ Ioo (0 : ℝ) ((m : ℝ) + 1)) :=
    Monotone.directed_le fun n m hnm => prod_mono subset_rfl (Ioo_subset_Ioo_right (by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith))
  rw [hμ, hunion]
  have hae : AEStronglyMeasurable f (volume.restrict (⋃ m : ℕ, U ×ˢ Ioo 0 ((m : ℝ) + 1))) :=
    aestronglyMeasurable_iUnion_iff.2 hm
  refine (memLp_two_iff_integrable_sq hae).2 ⟨hae.pow 2, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (f z))).2
    (lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top)
  rw [setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le hC

theorem floor_mem_Icc {t : ℝ} (ht : 0 ≤ t) : t ∈ Icc 0 ((⌊t⌋₊ : ℝ) + 1) :=
  ⟨ht, (Nat.lt_floor_add_one t).le⟩

theorem floor_le_of_lt {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (htm : t < (m : ℝ) + 1) : ⌊t⌋₊ ≤ m := by
  have h : ⌊t⌋₊ < m + 1 := (Nat.floor_lt ht).2 (by push_cast; exact htm)
  omega

/-! ### The family of solutions on `[0, n + 1]` and the glued solution -/

/-- Solutions on `B_R × [0, n + 1]`, `n ∈ ℕ`, with initial value `γ`. -/
structure BallFamily (a : CoefficientField d Λ) (R : ℝ) (γ : Vec d → ℝ) where
  sol : ∀ n : ℕ, PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 ((n : ℝ) + 1))
  solves : ∀ n : ℕ, IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 ((n : ℝ) + 1)) (sol n)
    (fun _ => 0)
  h01 : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Icc 0 ((n : ℝ) + 1))),
    H01 (ball (0 : Vec d) R) (PDE.parSlice (sol n).toFun t) (PDE.parSlice (sol n).grad t)
  init : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), (sol n).toFun (x, 0) = γ x

namespace BallFamily

variable {a : CoefficientField d Λ} {R : ℝ} {γ : Vec d → ℝ} (F : BallFamily a R γ)

theorem h01_Ioo (n : ℕ) {T : ℝ} (hT : T ≤ (n : ℝ) + 1) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice (F.sol n).toFun t) (PDE.parSlice (F.sol n).grad t) :=
  ae_restrict_of_ae_restrict_of_subset
    (fun τ (ht : τ ∈ Ioo 0 T) => (⟨ht.1.le, ht.2.le.trans hT⟩ : τ ∈ Icc 0 ((n : ℝ) + 1)))
    (F.h01 n)

/-- **The solutions agree**: `sol m = sol k` on `[0, k + 1]` for `k ≤ m`. -/
theorem agree (hΛ : 1 ≤ Λ) (hR : 0 < R) {k m : ℕ} (hkm : k ≤ m) :
    (∀ t ∈ Icc 0 ((k : ℝ) + 1), ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      (F.sol m).toFun (x, t) = (F.sol k).toFun (x, t)) ∧
    (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((k : ℝ) + 1))),
      (F.sol m).toFun z = (F.sol k).toFun z) ∧
    ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((k : ℝ) + 1))),
      (F.sol m).grad z = (F.sol k).grad z := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  obtain ⟨h1, h2⟩ := ballSolution_unique hΛ a hR
    (u := restrictTimeSet (Icc_subset_Icc_right hkm') (F.sol m)) (v := F.sol k)
    (isParabolicSolution_restrictTimeSet a hBm hkm' (F.solves m)) (F.solves k)
    (F.h01_Ioo m hkm') (F.h01_Ioo k le_rfl)
    (by filter_upwards [F.init m, F.init k] with x hx1 hx2; exact hx1.trans hx2.symm)
  have hμ : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((k : ℝ) + 1)) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ Icc 0 ((k : ℝ) + 1)) :=
    Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl
  refine ⟨h1, ?_, h2⟩
  exact ae_eq_of_forall_slice measurableSet_Ioo
    ((restrictTimeSet (Icc_subset_Icc_right hkm') (F.sol m)).memL2.aestronglyMeasurable.mono_measure
      hμ)
    ((F.sol k).memL2.aestronglyMeasurable.mono_measure hμ)
    (fun t ht => h1 t (Ioo_subset_Icc_self ht))

open scoped Classical in
/-- The glued value: `sol ⌊t⌋₊` at time `t` in `B_R`, `0` outside. -/
def gF (z : Vec d × ℝ) : ℝ := if z.1 ∈ ball (0 : Vec d) R then (F.sol ⌊z.2⌋₊).toFun z else 0

open scoped Classical in
/-- The glued gradient. -/
def gG (z : Vec d × ℝ) : Vec d := if z.1 ∈ ball (0 : Vec d) R then (F.sol ⌊z.2⌋₊).grad z else 0

theorem gF_slice (hΛ : 1 ≤ Λ) (hR : 0 < R) {m : ℕ} {t : ℝ} (ht : t ∈ Ico 0 ((m : ℝ) + 1)) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), F.gF (x, t) = (F.sol m).toFun (x, t) := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hk := floor_le_of_lt ht.1 ht.2
  filter_upwards [(F.agree hΛ hR hk).1 t (floor_mem_Icc ht.1), ae_restrict_mem hBm] with x hx hxB
  simp only [gF, hxB, ↓reduceIte]
  exact hx.symm

/-- The glued function is `sol m` almost everywhere on `B_R × (0, m + 1)`. -/
theorem glue_ae (hΛ : 1 ≤ Λ) (hR : 0 < R) (m : ℕ) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1))),
      F.gF z = (F.sol m).toFun z ∧ F.gG z = (F.sol m).grad z := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hS : ∀ k : ℕ, MeasurableSet (ball (0 : Vec d) R ×ˢ Ioo (0 : ℝ) ((k : ℝ) + 1)) :=
    fun k => hBm.prod measurableSet_Ioo
  have hk : ∀ k : ℕ, ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1))),
      ⌊z.2⌋₊ = k → (F.sol k).toFun z = (F.sol m).toFun z ∧
        (F.sol k).grad z = (F.sol m).grad z := by
    intro k
    rcases le_or_gt k m with hkm | hkm
    · obtain ⟨-, hf, hg⟩ := F.agree hΛ hR hkm
      rw [ae_restrict_iff' (hS k)] at hf hg
      rw [ae_restrict_iff' (hS m)]
      filter_upwards [hf, hg] with z hzf hzg hz hfl
      have hz' : z ∈ ball (0 : Vec d) R ×ˢ Ioo 0 ((k : ℝ) + 1) := by
        refine ⟨hz.1, hz.2.1, ?_⟩
        rw [← hfl]
        exact Nat.lt_floor_add_one z.2
      exact ⟨(hzf hz').symm, (hzg hz').symm⟩
    · filter_upwards [ae_restrict_mem (hS m)] with z hz hfl
      have := floor_le_of_lt hz.2.1.le hz.2.2
      omega
  filter_upwards [ae_all_iff.2 hk, ae_restrict_mem (hS m)] with z hz hzS
  obtain ⟨h1, h2⟩ := hz ⌊z.2⌋₊ rfl
  simp only [gF, gG, hzS.1, ↓reduceIte]
  exact ⟨h1, h2⟩

section Bounds

variable (hΛ : 1 ≤ Λ) (hR : 0 < R) (hγ : MemLp γ 2 (volume.restrict (ball (0 : Vec d) R)))
include hΛ hR hγ

omit hΛ hR in
theorem integrableOn_init (n : ℕ) :
    IntegrableOn (fun x => (F.sol n).toFun (x, 0) ^ 2) (ball (0 : Vec d) R) :=
  hγ.integrable_sq.congr (by filter_upwards [F.init n] with x hx; rw [hx])

theorem integral_gradSq_le (m : ℕ) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1), euclideanSq ((F.sol m).grad z) ≤
      (1 / 2) * ∫ x in ball (0 : Vec d) R, γ x ^ 2 := by
  have h := integral_gradSq_le_initial hΛ a hR (F.sol m) (F.solves m) (F.h01_Ioo m le_rfl)
    (F.integrableOn_init hγ m) (by positivity)
  have e : ∫ x in ball (0 : Vec d) R, (F.sol m).toFun (x, 0) ^ 2 =
      ∫ x in ball (0 : Vec d) R, γ x ^ 2 :=
    integral_congr_ae (by filter_upwards [F.init m] with x hx; rw [hx])
  rwa [e] at h

theorem piece_sq (hd : 0 < d) (m : ℕ) :
    ∫⁻ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1), ENNReal.ofReal (F.gF z ^ 2) ≤
      ENNReal.ofReal (16 * R ^ 2 * ((1 / 2) * ∫ x in ball (0 : Vec d) R, γ x ^ 2)) := by
  rw [lintegral_congr_ae (by filter_upwards [F.glue_ae hΛ hR m] with z hz; rw [hz.1])]
  exact (lintegral_sq_le_gradSq hR (F.sol m) (F.h01_Ioo m le_rfl) hd).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (F.integral_gradSq_le hΛ hR hγ m)
      (by positivity)))

theorem piece_grad (m : ℕ) (i : Fin d) :
    ∫⁻ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1), ENNReal.ofReal (F.gG z i ^ 2) ≤
      ENNReal.ofReal ((1 / 2) * ∫ x in ball (0 : Vec d) R, γ x ^ 2) := by
  have hμ : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1)) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ Icc 0 ((m : ℝ) + 1)) :=
    Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl
  have hgg : Integrable (fun z => euclideanSq ((F.sol m).grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1))) :=
    integrable_vecDot (fun i => ((F.sol m).gradMemL2 i).mono_measure hμ)
      (fun i => ((F.sol m).gradMemL2 i).mono_measure hμ)
  calc ∫⁻ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1), ENNReal.ofReal (F.gG z i ^ 2)
      ≤ ∫⁻ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1),
          ENNReal.ofReal (euclideanSq ((F.sol m).grad z)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [F.glue_ae hΛ hR m] with z hz
        rw [hz.2]
        exact ENNReal.ofReal_le_ofReal (sq_le_euclideanSq _ i)
    _ = ENNReal.ofReal (∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1),
          euclideanSq ((F.sol m).grad z)) :=
        (ofReal_integral_eq_lintegral_ofReal hgg
          (Eventually.of_forall fun z => euclideanSq_nonneg_mp _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (F.integral_gradSq_le hΛ hR hγ m)

end Bounds

theorem aesm_gF (hΛ : 1 ≤ Λ) (hR : 0 < R) (m : ℕ) :
    AEStronglyMeasurable F.gF (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1))) :=
  ((F.sol m).memL2.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl)).congr
    (by filter_upwards [F.glue_ae hΛ hR m] with z hz; exact hz.1.symm)

theorem aesm_gG (hΛ : 1 ≤ Λ) (hR : 0 < R) (m : ℕ) (i : Fin d) :
    AEStronglyMeasurable (fun z => F.gG z i)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1))) :=
  (((F.sol m).gradMemL2 i).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl)).congr
    (by filter_upwards [F.glue_ae hΛ hR m] with z hz; rw [hz.2])

/-- The glued slices are in `H¹₀(B_R)` at almost every positive time. -/
theorem h01_glued :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      H01 (ball (0 : Vec d) R) (PDE.parSlice F.gF t) (PDE.parSlice F.gG t) := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hk : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ⌊t⌋₊ = k →
      H01 (ball (0 : Vec d) R) (PDE.parSlice F.gF t) (PDE.parSlice F.gG t) := by
    intro k
    have h := F.h01 k
    rw [ae_restrict_iff' measurableSet_Icc] at h
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [h] with t ht htpos hfl
    subst hfl
    refine H01_congr_ae (ht (floor_mem_Icc (le_of_lt htpos))) ?_ ?_
    · filter_upwards [ae_restrict_mem hBm] with x hx
      simp only [PDE.parSlice, gF, hx, ↓reduceIte]
    · filter_upwards [ae_restrict_mem hBm] with x hx
      simp only [PDE.parSlice, gG, hx, ↓reduceIte]
  filter_upwards [ae_all_iff.2 hk] with t ht
  exact ht _ rfl

/-- **The glued solution** on `B_R × [0, ∞)`. -/
def glued (hd : 0 < d) (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (hγ : MemLp γ 2 (volume.restrict (ball (0 : Vec d) R))) :
    PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0) where
  toFun := F.gF
  grad := F.gG
  memL2 := memLp_Ici_of_pieces (F.aesm_gF hΛ hR) (F.piece_sq hΛ hR hγ hd)
  gradMemL2 i := memLp_Ici_of_pieces (fun m => F.aesm_gG hΛ hR m i)
    (fun m => F.piece_grad hΛ hR hγ m i)
  sliceWeakGradient := by
    rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
    filter_upwards [F.h01_glued] with t ht
    exact pdeHasWeakGradientOn_of_hasWeakGradient ht.2.2.1
  sliceL2loc t ht K hK hKU := by
    refine ((F.sol ⌊t⌋₊).sliceL2loc t (floor_mem_Icc ht) K hK hKU).ae_eq ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp only [PDE.parSlice, gF, hKU hx, ↓reduceIte]
  weakCont ψ hψ := by
    refine continuousOn_of_locally_continuousOn fun t ht =>
      ⟨Iio ((⌊t⌋₊ : ℝ) + 1), isOpen_Iio, Nat.lt_floor_add_one t, ?_⟩
    refine (((F.sol ⌊t⌋₊).weakCont ψ hψ).mono fun τ hτ => ⟨hτ.1, le_of_lt hτ.2⟩).congr
      fun τ hτ => ?_
    exact integral_congr_ae (by
      filter_upwards [F.gF_slice hΛ hR ⟨hτ.1, hτ.2⟩] with x hx
      rw [hx])

/-- The glued function solves `(∂ₜ - ∇·a∇)u = 0` in `(0, ∞) × B_R`. -/
theorem glued_solves (hd : 0 < d) (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (hγ : MemLp γ 2 (volume.restrict (ball (0 : Vec d) R))) :
    IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) (F.glued hd hΛ hR hγ) (fun _ => 0) := by
  intro φ
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  obtain ⟨M, hM⟩ := (φ.hasCompactSupport.isCompact.image continuous_snd).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt M
  set S : Set (Vec d × ℝ) := ball (0 : Vec d) R ×ˢ Ioo 0 ((m : ℝ) + 1) with hSdef
  have hsub : tsupport φ.toFun ⊆ S := fun z hz => by
    have h1 := φ.tsupport_subset hz
    rw [interior_Ici] at h1
    have h2 : z.2 ≤ M := hM ⟨z, hz, rfl⟩
    exact ⟨h1.1, h1.2, by linarith⟩
  let φ' : PDE.ParTestFunction (ball (0 : Vec d) R) (interior (Icc 0 ((m : ℝ) + 1))) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, fun z hz => by rw [interior_Icc]; exact hsub hz⟩
  set Gg : Vec d × ℝ → ℝ := fun z => -(F.gF z * PDE.parTimeDeriv φ.toFun z) +
    dot ((a z.1).mulVec (F.gG z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z)
    with hGg
  set Gm : Vec d × ℝ → ℝ := fun z => -((F.sol m).toFun z * PDE.parTimeDeriv φ.toFun z) +
    dot ((a z.1).mulVec ((F.sol m).grad z) + (fun _ => (0 : Vec d)) z)
      (PDE.parSpaceGrad φ.toFun z) with hGm
  suffices h : IntegrableOn Gg (ball (0 : Vec d) R ×ˢ Ici 0) ∧
      ∫ z in ball (0 : Vec d) R ×ˢ Ici 0, Gg z = 0 from h
  obtain ⟨hi, he⟩ := F.solves m φ'
  have hi' : IntegrableOn Gm (ball (0 : Vec d) R ×ˢ Icc 0 ((m : ℝ) + 1)) := hi
  have he' : ∫ z in ball (0 : Vec d) R ×ˢ Icc 0 ((m : ℝ) + 1), Gm z = 0 := he
  have hS1 : S ⊆ ball (0 : Vec d) R ×ˢ Icc 0 ((m : ℝ) + 1) :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  have hS2 : S ⊆ ball (0 : Vec d) R ×ˢ Ici 0 :=
    prod_mono subset_rfl fun t ht => le_of_lt ht.1
  have hae : Gg =ᵐ[volume.restrict S] Gm := by
    filter_upwards [F.glue_ae hΛ hR m] with z hz
    simp only [hGg, hGm, hz.1, hz.2]
  have hzg : ∀ z, z ∉ S → Gg z = 0 := fun z hz =>
    solIntegrand_eq_zero a (fun h => hz (hsub h)) _ _
  have hzm : ∀ z, z ∉ S → Gm z = 0 := fun z hz =>
    solIntegrand_eq_zero a (fun h => hz (hsub h)) _ _
  have hIS : IntegrableOn Gg S := (hi'.mono_set hS1).congr_fun_ae hae.symm
  refine ⟨hIS.of_forall_sdiff_eq_zero (hBm.prod measurableSet_Ici) fun z hz => hzg z hz.2, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hBm.prod measurableSet_Ici) hS2
      fun z hz => hzg z hz.2, integral_congr_ae hae,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hBm.prod measurableSet_Icc) hS1
      fun z hz => hzm z hz.2]
  exact he'

end BallFamily

/-- **The Cauchy–Dirichlet problem on a ball is solvable** (b15a). -/
theorem cauchyDirichletBall_existence (d : ℕ) (Λ : ℝ) :
    QSH.cauchyDirichletBall_existence_statement d Λ := by
  intro hd a R hR γ hγ
  have hd' : 0 < d := hd
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hΛ : 1 ≤ Λ := by
    have h := (a.elliptic 0 (unitVector ⟨0, hd'⟩))
    have e : euclideanSq (unitVector (d := d) ⟨0, hd'⟩) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [e] at h
    linarith [h.1, h.2]
  choose sol hsol hH h0 using fun n : ℕ =>
    exists_ballSolution a hγ (T := (n : ℝ) + 1) (by positivity)
  let F : BallFamily a R γ := ⟨sol, hsol, hH, h0⟩
  refine ⟨F.glued hd' hΛ hR hγ, F.glued_solves hd' hΛ hR hγ, F.h01_glued, ?_,
    fun z hz => ⟨?_, ?_⟩⟩
  · filter_upwards [F.init 0, ae_restrict_mem hBm] with x hx hxB
    show F.gF (x, 0) = γ x
    simp only [BallFamily.gF, hxB, ↓reduceIte]
    rw [show ⌊(0 : ℝ)⌋₊ = 0 from Nat.floor_zero]
    exact hx
  · show F.gF z = 0
    simp [BallFamily.gF, hz]
  · show F.gG z = 0
    simp [BallFamily.gG, hz]

end QSH.CauchyDirichlet
