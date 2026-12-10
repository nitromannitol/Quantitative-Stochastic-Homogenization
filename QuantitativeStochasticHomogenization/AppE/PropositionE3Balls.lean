import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111
import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import EllipticRegularity.Parabolic.Rescale.Affine
import EllipticRegularity.Parabolic.WeakSlice.DuBoisReymond

/-!
# Appendix E: Proposition E.3 in the case used (balls, data vanishing near the lateral boundary)

Armstrong–Kuusi–Mourrat, Proposition E.3, AKM.txt 30267-30300. This is the named hypothesis of
lc-coord's ruling (9 Dec): Proposition E.3 has no printed proof (the book cites Nash and Moser), so
Lemma E.8, Proposition E.1 and Chapter 9 are proved from the one case of E.3 they use. Their rows
are conditional on it.

The uses (all in the proof of Lemma E.8, AKM.txt 30603-30720). Proposition E.1 (30754-30815) and
Chapter 9 use Lemma E.8 and (E.7), not E.3 directly.
1. Step 1, 30667: "by Proposition E.3, u_δ is continuous on [0, ∞) × ℝ^d", with u_δ solving (E.34)
   in `(0, ∞) × B_{1/δ}(y)`, `u_δ = 0` on the lateral boundary and `u_δ(0, ·) = γ_δ(· - y)`, where
   `γ_δ` is smooth and supported in `B_δ`. Used at every point, with `δ` fixed.
2. Step 1, 30672: "by Lemma E.4 and Proposition E.3 the norm of u_δ in the spaces indicated in
   (E.28) is uniformly bounded in δ". Away from `(0, y)`, uniformly as the radius `1/δ → ∞`.
3. Step 2, 30694: "the L^∞–L² estimate provided by Proposition E.3 implies (E.30)". This is the
   bound at interior points, on cylinders of radius `~ (εt)^{1/2}`, uniformly in `δ`.
The data is `ψ(t, x) = η(t) γ_δ(x - y)`, with `η` a smooth cutoff equal to `1` at the initial time.
It is smooth and vanishes near the lateral boundary. In uses 2-3, `ψ = 0` on the cylinders `Q_{2r}`,
so the `ψ` term vanishes there. Uses 2-3 need a constant that is the same for every ball.

## The implication from Proposition E.3

`propositionE3_balls_of_propositionE3` derives the ball statement from `propositionE3_statement`
(with the range of erratum E3-r) by the parabolic scaling `Φ(x, s) = (y + R x, R² s)` of batch b6:
E.3 is applied once, on `U = B₁` (a bounded Lipschitz domain, `isLipschitzDomain_ball`), to
`u ∘ Φ`, `ψ ∘ Φ` and the coefficient field `x ↦ a(y + R x)`. The `L^∞` norm and the mean `L²` norm
are invariant, the `C^{0,γ'}_par` seminorms scale by `R^{γ'}`, `Φ⁻¹(Q_ρ(t, x) ∩ B_R(y) × I) =
Q_{ρ/R}(t/R², R⁻¹(x - y)) ∩ B₁ × I/R²`, and `ρ ⩽ 2R ∧ |I|^{1/2}` becomes `ρ/R ⩽ diam B₁ ∧ |I/R²|^{1/2}`.
Proposition E.3 has no printed proof, so this is a library lemma; there is no printed route to follow.
Under erratum E3-gamma, E.3 gives `γ` after `U`; the ball statement keeps one `γ` for every ball,
namely `γ := γ(B₁)`, since only `U = B₁` is used.

Two notes of the statement audit (c31):
1. `d = 0`. Then `B₁` is a point and `diam B₁ = 0`, so scaling gives nothing. The ball statement
   holds directly: the equation says `∂ₜu = 0`, so `u` is constant in time (du Bois-Reymond, with
   the weak continuity of `u`), and the bound holds with `γ = 1`, `C = 1`. This is `balls_zero`.
2. The uses 2-3 need `ψ = 0` on `Q_{2r}`. This is achieved per point: for each `(t, x)` the time
   cutoff `η` is chosen with `η(t₀) = 1` and `supp η ⊂ [t₀, t - 4r²)`; `ψ` is quantified per
   application of the statement, and only `u = ψ` at `t₀` and `ψ = 0` near `∂B_R(y)` are used. Since
   `I` is bounded, `t₁` is taken beyond the times used.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition E.3 on balls** (named hypothesis; AKM.txt 30267-30300, in the case used by the
proof of Lemma E.8, AKM.txt 30665-30694). The printed statement:

"Proposition E.3 There exist γ(d, Λ) > 0 and, for each bounded open connected interval I ⊆ R and
Lipschitz domain U ⊆ Rd , a constant C(U, d, Λ) < ∞ such that the following holds. Let β ∈ (0, 1],
ψ ∈ H¹par(I × U) ∩ C^{0,β}par(I × U) and u ∈ H¹par(I × U) be such that (∂t − ∇ · a∇) u = 0 in I × U,
u = ψ on ∂⊔(I × U). (E.12) Then we have, for every (t, x) ∈ I × U and r > 0,
‖u‖_{L∞(Qr(t,x)∩(I×U))} + r^{γ∧β} [u]_{C^{0,γ∧β}par(Qr(t,x)∩(I×U))}
⩽ C (‖u‖_{L̲²(Q2r(t,x)∩(I×U))} + ‖ψ‖_{C^{0,β}(Q2r(t,x)∩(I×U))})."

The case: `U = B_R(y)` and `I = (t₀, t₁)`. `ψ` is smooth on space-time and vanishes for `x` outside
a compact subset of `B_R(y)`, so `u = 0` near the lateral boundary and `u = ψ` at time `t₀`
(`u - ψ ∈ H¹_par,⊔`, `IsParabolicDirichletZero`). `r` ranges over `(0, 2R ∧ |I|^{1/2}]`, the range
of erratum E3-r, since `diam B_R = 2R`. The constant is `C(d, Λ)`, the same for every ball, and the
Hölder seminorm of `ψ` is scaled by `R^β`. This is what the parabolic scaling
`(x, t) ↦ (y + Rx, R²t)` gives from the corrected E.3 on `B_1`, since the seminorm of
`ψ(y + R·, R²·)` is `R^β [ψ]_{C^{0,β}_par}` (batch b6). -/
def propositionE3_balls_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∀ (y : Vec d) (R : ℝ), 0 < R → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ β ∈ Ioc (0 : ℝ) 1, ∀ (a : CoefficientField d Λ) (ψ : Vec d × ℝ → ℝ), ContDiff ℝ ∞ ψ →
    (∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball y R ∧ ∀ z : Vec d × ℝ, z.1 ∉ K → ψ z = 0) →
    ∀ u : PDE.ParH1Function (ball y R) (Ioo t₀ t₁),
      IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero (ball y R) t₀ t₁ (fun z => u.toFun z - ψ z)
        (fun z => u.grad z - gradient (fun x' => ψ (x', z.2)) z.1) →
      ∀ x ∈ ball y R, ∀ t ∈ Ioo t₀ t₁, ∀ r : ℝ, 0 < r → r ≤ min (2 * R) (Real.sqrt (t₁ - t₀)) →
        essSupNorm (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁) u.toFun +
            ENNReal.ofReal (r ^ min γ β) *
              essParabolicHolderSeminorm (min γ β) (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁)
                u.toFun ≤
          ENNReal.ofReal C *
            (spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) 2 u.toFun +
              ((⨆ z ∈ backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁, ENNReal.ofReal |ψ z|) +
                ENNReal.ofReal (R ^ β) * parabolicHolderSeminorm β
                  (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) ψ))

namespace E3Balls

open PDE PDE.Parabolic.Rescale Filter Topology

variable {d : ℕ}

/-! ## The parabolic rescaling `(x, s) ↦ (y + R x, R² s)` -/

theorem spaceMap_image_ball (y : Vec d) {R : ℝ} (hR : 0 < R) :
    spaceMap y R '' ball (0 : Vec d) 1 = ball y R := by
  rw [ball_eq_euclideanBall _ one_pos, ball_eq_euclideanBall _ hR, spaceMap_image_unitBall y hR]

theorem timeMap_image_Ioo {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ) :
    timeMap 0 R '' Ioo (t₀ / R ^ 2) (t₁ / R ^ 2) = Ioo t₀ t₁ := by
  have hR2 : 0 < R ^ 2 := by positivity
  ext t
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [div_lt_iff₀ hR2] at h1
    rw [lt_div_iff₀ hR2] at h2
    rw [timeMap_apply]
    constructor <;> linarith [mul_comm s (R ^ 2)]
  · rintro ⟨h1, h2⟩
    refine ⟨t / R ^ 2, ⟨div_lt_div_of_pos_right h1 hR2, div_lt_div_of_pos_right h2 hR2⟩, ?_⟩
    rw [timeMap_apply]
    field_simp
    ring

theorem map_restrict_cyl (y : Vec d) {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ) :
    ((volume : Measure (Vec d × ℝ)).restrict
        (ball (0 : Vec d) 1 ×ˢ Ioo (t₀ / R ^ 2) (t₁ / R ^ 2))).map (cylMap y R 0) =
      ENNReal.ofReal ((R ^ (d + 2))⁻¹) •
        (volume : Measure (Vec d × ℝ)).restrict (ball y R ×ˢ Ioo t₀ t₁) := by
  rw [map_restrict_cylMap y hR 0, cylMap_image_prod, spaceMap_image_ball y hR,
    timeMap_image_Ioo hR]

theorem map_restrict_time {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ) :
    ((volume : Measure ℝ).restrict (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2))).map (timeMap 0 R) =
      ENNReal.ofReal ((R ^ 2)⁻¹) • (volume : Measure ℝ).restrict (Ioo t₀ t₁) := by
  rw [map_restrict_timeMap 0 hR, timeMap_image_Ioo hR]

theorem map_restrict_ball (y : Vec d) {R : ℝ} (hR : 0 < R) :
    ((volume : Measure (Vec d)).restrict (ball (0 : Vec d) 1)).map (spaceMap y R) =
      ENNReal.ofReal ((R ^ d)⁻¹) • (volume : Measure (Vec d)).restrict (ball y R) := by
  rw [map_restrict_spaceMap y hR, spaceMap_image_ball y hR]

theorem isL2c_comp_inv (y : Vec d) {R : ℝ} (hR : 0 < R) {ψ : Vec d → ℝ}
    (hψ : IsL2c (ball (0 : Vec d) 1) ψ) :
    IsL2c (ball y R) (fun x => ψ (R⁻¹ • (x - y))) := by
  rw [ball_eq_euclideanBall _ one_pos] at hψ
  rw [ball_eq_euclideanBall _ hR]
  exact isL2c_comp_spaceMap_inv y hR hψ

/-! ## The rescaled coefficient field -/

/-- The coefficient field `x ↦ a(y + R x)`. -/
def rescaleCoeff {Λ : ℝ} (a : CoefficientField d Λ) (y : Vec d) {R : ℝ} (hR : 0 < R) :
    CoefficientField d Λ where
  field x := a (y + R • x)
  locally_integrable i j := by
    let e : Vec d ≃ₜ Vec d := (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft y)
    have he : (e : Vec d → Vec d) = spaceMap y R := rfl
    have h1 : LocallyIntegrable (fun x => a.field x i j)
        ((volume : Measure (Vec d)).map e) := by
      rw [he, map_spaceMap_volume y hR]
      intro x
      obtain ⟨U, hU, hI⟩ := a.locally_integrable i j x
      refine ⟨U, hU, ?_⟩
      change Integrable _ ((ENNReal.ofReal ((R ^ d)⁻¹) • volume).restrict U)
      rw [Measure.restrict_smul]
      exact hI.smul_measure ENNReal.ofReal_ne_top
    exact (locallyIntegrable_map_homeomorph e).1 h1
  symmetric x := a.symmetric _
  elliptic x ξ := a.elliptic _ ξ

/-! ## The rescaled function of `H¹_par` -/

/-- `u ∘ Φ` with spatial gradient `R (∇u) ∘ Φ`, `Φ(x, s) = (y + R x, R² s)`, from
`B_R(y) × (t₀, t₁)` to `B₁ × (t₀/R², t₁/R²)`. -/
def rescaleBall (y : Vec d) {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ)
    (u : ParH1Function (ball y R) (Ioo t₀ t₁)) :
    ParH1Function (ball (0 : Vec d) 1) (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2)) where
  toFun z := u.toFun (cylMap y R 0 z)
  grad z := R • u.grad (cylMap y R 0 z)
  memL2 := memLp_comp_of_map_eq_smul (cylMap_measurableEmbedding y hR 0) ENNReal.ofReal_ne_top
    (map_restrict_cyl y hR t₀ t₁) u.memL2
  gradMemL2 i := (memLp_comp_of_map_eq_smul (cylMap_measurableEmbedding y hR 0)
    ENNReal.ofReal_ne_top (map_restrict_cyl y hR t₀ t₁) (u.gradMemL2 i)).const_mul R
  sliceWeakGradient := by
    have h := ae_comp_of_map_eq_smul (timeMap_measurableEmbedding 0 hR)
      (map_restrict_time hR t₀ t₁) u.sliceWeakGradient
    filter_upwards [h] with s hs
    have hs' := (congrArg (fun U => HasWeakGradientOn U (parSlice u.toFun (timeMap 0 R s))
      (parSlice u.grad (timeMap 0 R s))) (ball_eq_euclideanBall y hR)).mp hs
    refine (congrArg (fun U => HasWeakGradientOn U _ _)
      (ball_eq_euclideanBall (0 : Vec d) one_pos)).mpr ?_
    exact hasWeakGradientOn_comp_spaceMap y hR hs'
  sliceL2loc t ht K hK hKU := by
    have htI : timeMap 0 R t ∈ Ioo t₀ t₁ := by
      rw [← timeMap_image_Ioo hR t₀ t₁]
      exact mem_image_of_mem _ ht
    have hsub : spaceMap y R '' K ⊆ ball y R := by
      rw [← spaceMap_image_ball y hR]
      exact image_mono hKU
    exact memLp_comp_of_map_eq_smul (spaceMap_measurableEmbedding y hR) ENNReal.ofReal_ne_top
      (map_restrict_spaceMap y hR K)
      (u.sliceL2loc _ htI _ (hK.image (continuous_spaceMap y R)) hsub)
  weakCont ψ hψ := by
    have h := u.weakCont _ (isL2c_comp_inv y hR hψ)
    have hmaps : MapsTo (timeMap 0 R) (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2)) (Ioo t₀ t₁) := by
      intro t ht
      rw [← timeMap_image_Ioo hR t₀ t₁]
      exact mem_image_of_mem _ ht
    have hc := (h.comp (continuous_timeMap 0 R).continuousOn hmaps).const_smul
      (ENNReal.ofReal ((R ^ d)⁻¹)).toReal
    refine hc.congr fun s _ => ?_
    have key := integral_comp_of_map_eq_smul (spaceMap_measurableEmbedding y hR)
      (map_restrict_ball y hR) (fun x => u.toFun (x, timeMap 0 R s) * ψ (R⁻¹ • (x - y)))
    have hpt : ∀ x : Vec d, u.toFun (spaceMap y R x, timeMap 0 R s) *
        ψ (R⁻¹ • (spaceMap y R x - y)) = u.toFun (spaceMap y R x, timeMap 0 R s) * ψ x := by
      intro x
      simp [spaceMap_apply, hR.ne']
    simp only [hpt] at key
    exact key

/-! ## Test functions, weak solutions and `H¹_par,⊔` under the rescaling -/

theorem euclideanNorm_smul' (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem cylMap_cylInv' (y : Vec d) {R : ℝ} (hR : 0 < R) (z : Vec d × ℝ) :
    cylInv y R 0 (cylMap y R 0 z) = z :=
  (cylHomeo y hR 0).injective (cylMap_cylInv y hR 0 (cylMap y R 0 z))

/-- A test function of `B₁ × (t₀/R², t₁/R²)` pushed to `B_R(y) × (t₀, t₁)`. -/
def pullTest (y : Vec d) {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ)
    (φ : ParTestFunction (ball (0 : Vec d) 1) (interior (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2)))) :
    ParTestFunction (ball y R) (interior (Ioo t₀ t₁)) where
  toFun := φ.toFun ∘ cylInv y R 0
  contDiff := φ.contDiff.comp (contDiff_cylInv y R 0)
  hasCompactSupport := by
    have : φ.toFun ∘ cylInv y R 0 = φ.toFun ∘ ⇑(cylHomeo y hR 0).symm := by
      funext w; simp [cylHomeo_symm_apply]
    rw [this]
    exact φ.hasCompactSupport.comp_homeomorph _
  tsupport_subset := by
    have : φ.toFun ∘ cylInv y R 0 = φ.toFun ∘ ⇑(cylHomeo y hR 0).symm := by
      funext w; simp [cylHomeo_symm_apply]
    rw [this, tsupport_comp_eq_preimage]
    intro w hw
    have hz := φ.tsupport_subset hw
    have hwz : w = cylMap y R 0 ((cylHomeo y hR 0).symm w) := by
      rw [← cylHomeo_apply y hR 0, Homeomorph.apply_symm_apply]
    rw [interior_Ioo] at hz
    rw [hwz, interior_Ioo]
    have := mem_image_of_mem (cylMap y R 0) hz
    rwa [cylMap_image_prod, spaceMap_image_ball y hR, timeMap_image_Ioo hR] at this

theorem pullTest_comp (y : Vec d) {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ)
    (φ : ParTestFunction (ball (0 : Vec d) 1) (interior (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2)))) :
    (pullTest y hR t₀ t₁ φ).toFun ∘ cylMap y R 0 = φ.toFun := by
  funext z
  simp [pullTest, cylMap_cylInv' y hR z]

theorem dot_mulVec_smul_smul (A : Mat d) (v w : Vec d) (b c : ℝ) :
    dot (A.mulVec (b • v)) (c • w) = b * c * dot (A.mulVec v) w := by
  simp only [Matrix.mulVec_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The equation under the rescaling.** -/
theorem isParabolicSolution_rescale {Λ : ℝ} (a : CoefficientField d Λ) (y : Vec d) {R : ℝ}
    (hR : 0 < R) (t₀ t₁ : ℝ) (u : ParH1Function (ball y R) (Ioo t₀ t₁))
    (hu : IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0)) :
    IsParabolicSolution (rescaleCoeff a y hR) (ball (0 : Vec d) 1)
      (Ioo (t₀ / R ^ 2) (t₁ / R ^ 2)) (rescaleBall y hR t₀ t₁ u) (fun _ => 0) := by
  intro φ
  set φ' := pullTest y hR t₀ t₁ φ with hφ'
  have hcomp : φ'.toFun ∘ cylMap y R 0 = φ.toFun := pullTest_comp y hR t₀ t₁ φ
  obtain ⟨hint, hzero⟩ := hu φ'
  set F : Vec d × ℝ → ℝ := fun z => -(u.toFun z * parTimeDeriv φ'.toFun z) +
    dot ((a z.1).mulVec (u.grad z) + 0) (parSpaceGrad φ'.toFun z) with hF
  have hfun : (fun z => -((rescaleBall y hR t₀ t₁ u).toFun z * parTimeDeriv φ.toFun z) +
      dot (((rescaleCoeff a y hR) z.1).mulVec ((rescaleBall y hR t₀ t₁ u).grad z) + 0)
        (parSpaceGrad φ.toFun z)) = fun z => R ^ 2 * F (cylMap y R 0 z) := by
    funext z
    rw [← hcomp, parTimeDeriv_comp_cylMap y R 0 φ'.contDiff,
      parSpaceGrad_comp_cylMap y R 0 φ'.contDiff]
    simp only [hF, add_zero]
    change -(u.toFun (cylMap y R 0 z) * (R ^ 2 * parTimeDeriv φ'.toFun (cylMap y R 0 z))) +
        dot ((a (cylMap y R 0 z).1).mulVec (R • u.grad (cylMap y R 0 z)))
          (R • parSpaceGrad φ'.toFun (cylMap y R 0 z)) = _
    rw [dot_mulVec_smul_smul]
    ring
  have hF' := cylMap_measurableEmbedding y hR 0
  have hmap := map_restrict_cyl y hR t₀ t₁
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (integrable_comp_of_map_eq_smul hF' ENNReal.ofReal_ne_top hmap hint).const_mul _
  · rw [integral_const_mul, integral_comp_of_map_eq_smul hF' hmap F, hzero]
    simp

/-- **`H¹₀` under the spatial rescaling** `x ↦ y + R x`. -/
theorem H01_rescale (y : Vec d) {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 (ball y R) f g) :
    H01 (ball (0 : Vec d) 1) (fun x => f (y + R • x)) (fun x => R • g (y + R • x)) := by
  have hset : {x : Vec d | x - y ∈ ball (0 : Vec d) R} = ball y R := by
    ext x
    simp [ball]
  have hopen : IsOpen (ball (0 : Vec d) R) := by
    rw [ball_eq_euclideanBall _ hR]; exact isOpen_euclideanBall _ _
  have h1 := H01.comp_add_of_isOpen hopen y (hset ▸ h)
  have h2 := H01.comp_smul_left hR h1
  have hset2 : {x : Vec d | R • x ∈ ball (0 : Vec d) R} = ball (0 : Vec d) 1 := by
    ext x
    simp only [ball, mem_ofPred_eq, sub_zero, euclideanNorm_smul', abs_of_pos hR]
    constructor
    · intro hx; nlinarith
    · intro hx; nlinarith
  rw [hset2] at h2
  have h3 := (H01_zero (ball (0 : Vec d) 1)).add_smul h2 R
  refine h3.congr (fun x => ?_) (fun x => ?_)
  · simp only [zero_add]
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, add_comm]
  · simp only [zero_add, add_comm (R • x) y]

theorem tendsto_timeMap {R : ℝ} (hR : 0 < R) (t₀ : ℝ) :
    Tendsto (timeMap 0 R) (𝓝[>] (t₀ / R ^ 2)) (𝓝[>] t₀) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hval : timeMap 0 R (t₀ / R ^ 2) = t₀ := by
    rw [timeMap_apply]; field_simp; ring
  have hc : Tendsto (timeMap 0 R) (𝓝[>] (t₀ / R ^ 2)) (𝓝 t₀) := by
    have := ((continuous_timeMap 0 R).tendsto (t₀ / R ^ 2)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (t₀ / R ^ 2)))
    rwa [hval] at this
  refine tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  have hs' : t₀ / R ^ 2 < s := hs
  rw [div_lt_iff₀ hR2] at hs'
  show t₀ < 0 + R ^ 2 * s
  linarith [mul_comm s (R ^ 2)]

/-- **`H¹_par,⊔` under the rescaling.** -/
theorem dirichletZero_rescale (y : Vec d) {R : ℝ} (hR : 0 < R) (t₀ t₁ : ℝ)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d}
    (h : IsParabolicDirichletZero (ball y R) t₀ t₁ v Dv) :
    IsParabolicDirichletZero (ball (0 : Vec d) 1) (t₀ / R ^ 2) (t₁ / R ^ 2)
      (fun z => v (cylMap y R 0 z)) (fun z => R • Dv (cylMap y R 0 z)) := by
  refine ⟨?_, fun ψ hψ => ?_⟩
  · have hae := ae_comp_of_map_eq_smul (timeMap_measurableEmbedding 0 hR)
      (map_restrict_time hR t₀ t₁) h.1
    filter_upwards [hae] with s hs
    exact H01_rescale y hR hs
  · have h2 := h.2 _ (isL2c_comp_inv y hR hψ)
    have heq : ∀ s, ∫ x in ball (0 : Vec d) 1, v (cylMap y R 0 (x, s)) * ψ x =
        (ENNReal.ofReal ((R ^ d)⁻¹)).toReal •
          ∫ x in ball y R, v (x, timeMap 0 R s) * ψ (R⁻¹ • (x - y)) := by
      intro s
      have key := integral_comp_of_map_eq_smul (spaceMap_measurableEmbedding y hR)
        (map_restrict_ball y hR) (fun x => v (x, timeMap 0 R s) * ψ (R⁻¹ • (x - y)))
      have hpt : ∀ x : Vec d, v (spaceMap y R x, timeMap 0 R s) *
          ψ (R⁻¹ • (spaceMap y R x - y)) = v (cylMap y R 0 (x, s)) * ψ x := by
        intro x
        simp [spaceMap_apply, hR.ne', cylMap_apply, timeMap_apply]
      simp only [hpt] at key
      exact key
    simp_rw [heq]
    simpa using (h2.comp (tendsto_timeMap hR t₀)).const_smul
      (ENNReal.ofReal ((R ^ d)⁻¹)).toReal

/-! ## The smooth data `ψ` as a function of `H¹_par` -/

theorem memLp_restrict_of_continuous {X E : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] [SecondCountableTopology E] {f : X → E} (hf : Continuous f) {S : Set X}
    (hS : Bornology.IsBounded S) (p : ℝ≥0∞) : MemLp f p (μ.restrict S) := by
  have hK : IsCompact (closure S) := hS.isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (μ.restrict (closure S)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h1 : MemLp f p (μ.restrict (closure S)) :=
    MemLp.of_bound hf.aestronglyMeasurable M
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hM)
  exact h1.mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem contDiff_slice {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Vec d => ψ (x, t)) :=
  hψ.comp (contDiff_id.prodMk contDiff_const)

theorem fderiv_slice {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : Vec d) (t : ℝ) (v : Vec d) :
    fderiv ℝ (fun x' : Vec d => ψ (x', t)) x v = fderiv ℝ ψ (x, t) (v, 0) := by
  have hd : DifferentiableAt ℝ ψ (x, t) := (hψ.differentiable (by simp)).differentiableAt
  have hf : HasFDerivAt (fun x' : Vec d => (x', t)) ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h := hd.hasFDerivAt.comp x hf
  rw [show (fun x' : Vec d => ψ (x', t)) = ψ ∘ fun x' => (x', t) from rfl, h.fderiv]
  simp

theorem continuous_gradient_slice {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    Continuous (fun z : Vec d × ℝ => gradient (fun x' => ψ (x', z.2)) z.1 i) := by
  have h : (fun z : Vec d × ℝ => gradient (fun x' => ψ (x', z.2)) z.1 i) =
      fun z => fderiv ℝ ψ z (unitVector i, 0) := by
    funext z
    exact fderiv_slice hψ z.1 z.2 (unitVector i)
  rw [h]
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gradient_slice_vec {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun z : Vec d × ℝ => gradient (fun x' => ψ (x', z.2)) z.1) :=
  continuous_pi fun i => continuous_gradient_slice hψ i

/-- A smooth `ψ` on a bounded open `U` and a bounded interval, as a function of `H¹_par`, with
spatial gradient the gradient of its slices. -/
def smoothParH1 {U : Set (Vec d)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    (t₀ t₁ : ℝ) (ψ : Vec d × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ParH1Function U (Ioo t₀ t₁) where
  toFun := ψ
  grad z := gradient (fun x' => ψ (x', z.2)) z.1
  memL2 := memLp_restrict_of_continuous hψ.continuous (hU.prod (Metric.isBounded_Ioo t₀ t₁)) 2
  gradMemL2 i := memLp_restrict_of_continuous (continuous_gradient_slice hψ i)
    (hU.prod (Metric.isBounded_Ioo t₀ t₁)) 2
  sliceWeakGradient := Eventually.of_forall fun t =>
    HasWeakGradientOn.of_contDiff ((contDiff_slice hψ t).of_le (by simp))
  sliceL2loc t _ K hK _ :=
    memLp_restrict_of_continuous (hψ.continuous.comp (continuous_id.prodMk continuous_const))
      hK.isBounded 2
  weakCont φ hφ := by
    have hK : IsCompact (closure U ×ˢ Icc t₀ t₁) := hU.isCompact_closure.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict U) :=
      isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
    have hφi : Integrable φ ((volume : Measure (Vec d)).restrict U) :=
      hφ.1.integrable one_le_two
    refine continuousOn_of_dominated (bound := fun x => M * ‖φ x‖) (fun t _ => ?_)
      (fun t ht => ?_) (hφi.norm.const_mul M) (Eventually.of_forall fun x => ?_)
    · exact ((hψ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
        hφ.1.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hUm fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hM (x, t) ⟨subset_closure hx, ht.1.le, ht.2.le⟩) (norm_nonneg _)
    · exact ((hψ.continuous.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).continuousOn

/-! ## Norms and cylinders under the rescaling -/

theorem euclideanNorm_sub_le'' (x x' : Vec d) :
    euclideanNorm (x - x') ≤ euclideanNorm x + euclideanNorm x' := by
  have h := PDE.vecEuclideanNorm_add_le x (-x')
  rw [← sub_eq_add_neg, PDE.vecEuclideanNorm_neg] at h
  exact h

theorem euclideanNorm_nonneg' (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

theorem parabolicDist_nonneg (z w : Vec d × ℝ) : 0 ≤ parabolicDist z w :=
  add_nonneg (euclideanNorm_nonneg' _) (Real.sqrt_nonneg _)

theorem cylMap_surjective (y : Vec d) {R : ℝ} (hR : 0 < R) :
    Function.Surjective (cylMap y R 0) :=
  (cylHomeo y hR 0).surjective

theorem k_ne_zero {R : ℝ} (hR : 0 < R) : ENNReal.ofReal ((R ^ (d + 2))⁻¹) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

theorem map_restrict_preimage (y : Vec d) {R : ℝ} (hR : 0 < R) (S : Set (Vec d × ℝ)) :
    ((volume : Measure (Vec d × ℝ)).restrict (cylMap y R 0 ⁻¹' S)).map (cylMap y R 0) =
      ENNReal.ofReal ((R ^ (d + 2))⁻¹) • (volume : Measure (Vec d × ℝ)).restrict S := by
  rw [map_restrict_cylMap y hR 0, image_preimage_eq S (cylMap_surjective y hR)]

theorem essSupNorm_rescale (y : Vec d) {R : ℝ} (hR : 0 < R) (S : Set (Vec d × ℝ))
    (u : Vec d × ℝ → ℝ) :
    essSupNorm (cylMap y R 0 ⁻¹' S) (fun z => u (cylMap y R 0 z)) = essSupNorm S u := by
  unfold essSupNorm
  exact essSup_comp_of_map_eq_smul (cylMap_measurableEmbedding y hR 0) (k_ne_zero hR)
    (map_restrict_preimage y hR S) (fun z => ENNReal.ofReal |u z|)

theorem spaceTimeMeanLpNorm_rescale (y : Vec d) {R : ℝ} (hR : 0 < R) (S : Set (Vec d × ℝ))
    (p : ℝ≥0∞) (u : Vec d × ℝ → ℝ) :
    spaceTimeMeanLpNorm (cylMap y R 0 ⁻¹' S) p (fun z => u (cylMap y R 0 z)) =
      spaceTimeMeanLpNorm S p u := by
  set k := ENNReal.ofReal ((R ^ (d + 2))⁻¹) with hk
  have hk0 : k ≠ 0 := k_ne_zero hR
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hE := cylMap_measurableEmbedding y hR 0
  have hmap := map_restrict_preimage y hR S
  have hvol : volume (cylMap y R 0 ⁻¹' S) = k * volume S := by
    have := congrArg (fun μ : Measure (Vec d × ℝ) => μ univ) hmap
    simpa [Measure.map_apply hE.measurable MeasurableSet.univ] using this
  unfold spaceTimeMeanLpNorm
  change eLpNorm (u ∘ cylMap y R 0) p _ = _
  rw [← hE.eLpNorm_map_measure, Measure.map_smul, hmap, hvol, smul_smul,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt), mul_comm k⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hk0 hkt, mul_one]
  exact hE.measurable.aemeasurable

theorem parabolicDist_cylMap (y : Vec d) {R : ℝ} (hR : 0 < R) (z w : Vec d × ℝ) :
    parabolicDist (cylMap y R 0 z) (cylMap y R 0 w) = R * parabolicDist z w := by
  simp only [parabolicDist, cylMap_apply]
  have h1 : y + R • z.1 - (y + R • w.1) = R • (z.1 - w.1) := by rw [smul_sub]; abel
  have h2 : 0 + R ^ 2 * z.2 - (0 + R ^ 2 * w.2) = R ^ 2 * (z.2 - w.2) := by ring
  rw [h1, h2, euclideanNorm_smul', abs_of_pos hR, abs_mul, abs_of_pos (by positivity : 0 < R ^ 2),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  ring

theorem quot_rescale {R : ℝ} (hR : 0 < R) (γ a D : ℝ) (hD : 0 ≤ D) :
    a / D ^ γ = R ^ γ * (a / (R * D) ^ γ) := by
  rw [Real.mul_rpow hR.le hD, ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hR γ).ne']

theorem essHolder_rescale (y : Vec d) {R : ℝ} (hR : 0 < R) (γ : ℝ) (S : Set (Vec d × ℝ))
    (u : Vec d × ℝ → ℝ) :
    essParabolicHolderSeminorm γ (cylMap y R 0 ⁻¹' S) (fun z => u (cylMap y R 0 z)) =
      ENNReal.ofReal (R ^ γ) * essParabolicHolderSeminorm γ S u := by
  set Φ := cylMap y R 0 with hΦ
  set k := ENNReal.ofReal ((R ^ (d + 2))⁻¹) with hk
  have hE := cylMap_measurableEmbedding y hR 0
  have hmap := map_restrict_preimage y hR S
  have hprod : (((volume : Measure (Vec d × ℝ)).restrict (Φ ⁻¹' S)).prod
      ((volume : Measure (Vec d × ℝ)).restrict (Φ ⁻¹' S))).map (Prod.map Φ Φ) =
      (k * k) • (((volume : Measure (Vec d × ℝ)).restrict S).prod
        ((volume : Measure (Vec d × ℝ)).restrict S)) := by
    rw [← Measure.map_prod_map _ _ hE.measurable hE.measurable, hmap, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul]
  unfold essParabolicHolderSeminorm
  have hfun : (fun p : (Vec d × ℝ) × (Vec d × ℝ) =>
      ENNReal.ofReal (|u (Φ p.1) - u (Φ p.2)| / parabolicDist p.1 p.2 ^ γ)) =
      (fun p : (Vec d × ℝ) × (Vec d × ℝ) => ENNReal.ofReal (R ^ γ) *
        ENNReal.ofReal (|u p.1 - u p.2| / parabolicDist p.1 p.2 ^ γ)) ∘ Prod.map Φ Φ := by
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hΦ, parabolicDist_cylMap y hR]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← quot_rescale hR γ _ _ (parabolicDist_nonneg _ _)]
  rw [hfun, essSup_comp_of_map_eq_smul (hE.prodMap hE) (mul_ne_zero (k_ne_zero hR)
    (k_ne_zero hR)) hprod, ENNReal.essSup_const_mul]

theorem supAbs_rescale_le (y : Vec d) (R : ℝ) (S : Set (Vec d × ℝ)) (ψ : Vec d × ℝ → ℝ) :
    (⨆ z ∈ cylMap y R 0 ⁻¹' S, ENNReal.ofReal |ψ (cylMap y R 0 z)|) ≤
      ⨆ w ∈ S, ENNReal.ofReal |ψ w| :=
  iSup₂_le fun z hz => le_iSup₂_of_le (cylMap y R 0 z) hz le_rfl

theorem holder_rescale_le (y : Vec d) {R : ℝ} (hR : 0 < R) (β : ℝ) (S : Set (Vec d × ℝ))
    (ψ : Vec d × ℝ → ℝ) :
    parabolicHolderSeminorm β (cylMap y R 0 ⁻¹' S) (fun z => ψ (cylMap y R 0 z)) ≤
      ENNReal.ofReal (R ^ β) * parabolicHolderSeminorm β S ψ := by
  unfold parabolicHolderSeminorm
  refine iSup₂_le fun z hz => iSup₂_le fun w hw => ?_
  rw [quot_rescale hR β _ _ (parabolicDist_nonneg z w), ← parabolicDist_cylMap y hR,
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact le_iSup₂_of_le (cylMap y R 0 z) hz (le_iSup₂_of_le (cylMap y R 0 w) hw le_rfl)

theorem norm_cylMap_sub (y x : Vec d) {R : ℝ} (hR : 0 < R) (z : Vec d) :
    euclideanNorm (y + R • z - x) = R * euclideanNorm (z - R⁻¹ • (x - y)) := by
  have e : y + R • z - x = R • (z - R⁻¹ • (x - y)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
  rw [e, euclideanNorm_smul', abs_of_pos hR]

theorem preimage_cyl (y : Vec d) {R : ℝ} (hR : 0 < R) (x : Vec d) (t ρ t₀ t₁ : ℝ) :
    cylMap y R 0 ⁻¹' (backwardCylinder x t ρ ∩ ball y R ×ˢ Ioo t₀ t₁) =
      backwardCylinder (R⁻¹ • (x - y)) (t / R ^ 2) (ρ / R) ∩
        ball (0 : Vec d) 1 ×ˢ Ioo (t₀ / R ^ 2) (t₁ / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  ext ⟨z, s⟩
  simp only [mem_preimage, mem_inter_iff, backwardCylinder, mem_prod, cylMap_apply, ball,
    mem_ofPred_eq, mem_Ioo]
  rw [norm_cylMap_sub y x hR, norm_cylMap_sub y y hR, sub_self, smul_zero, lt_div_iff₀ hR,
    div_pow, ← sub_div, div_lt_iff₀ hR2, lt_div_iff₀ hR2, div_lt_iff₀ hR2, lt_div_iff₀ hR2]
  have h0 : (0 : ℝ) + R ^ 2 * s = s * R ^ 2 := by ring
  rw [h0, mul_comm R (euclideanNorm (z - R⁻¹ • (x - y))), mul_lt_iff_lt_one_right hR]

theorem two_le_diam_ball (hd : 0 < d) :
    2 ≤ sSup ((fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2)) ''
      (ball (0 : Vec d) 1 ×ˢ ball (0 : Vec d) 1)) := by
  have hbdd : BddAbove ((fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2)) ''
      (ball (0 : Vec d) 1 ×ˢ ball (0 : Vec d) 1)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    simp only [ball, mem_ofPred_eq, sub_zero] at hp hq
    have := euclideanNorm_sub_le'' p q
    simp only
    linarith
  set e : Vec d := unitVector (⟨0, hd⟩ : Fin d)
  have he : euclideanNorm e = 1 := by
    simp [e, euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  refine le_of_forall_lt fun c hc => ?_
  set s := (max (c / 2) 0 + 1) / 2 with hs
  have hm := le_max_right (c / 2) 0
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by
    have : max (c / 2) 0 < 1 := max_lt (by linarith) one_pos
    rw [hs]; linarith
  have hcs : c < 2 * s := by
    have := le_max_left (c / 2) 0
    rw [hs]; linarith
  refine lt_csSup_of_lt hbdd ⟨(s • e, (-s) • e), ⟨?_, ?_⟩, rfl⟩ ?_
  · simp only [ball, mem_ofPred_eq, sub_zero, euclideanNorm_smul', he, abs_of_pos hs0]
    linarith
  · simp only [ball, mem_ofPred_eq, sub_zero, euclideanNorm_smul', he, abs_neg, abs_of_pos hs0]
    linarith
  · show c < euclideanNorm (s • e - (-s) • e)
    rw [show s • e - (-s) • e = (2 * s) • e by module, euclideanNorm_smul', he,
      abs_of_pos (by linarith)]
    linarith

/-! ## The smooth boundary data is Hölder on bounded sets -/

theorem norm_le_euclideanNorm' (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

theorem isBounded_ball_qsh (y : Vec d) (R : ℝ) : Bornology.IsBounded (ball y R) := by
  refine (Metric.isBounded_ball (x := y) (r := R + 1)).subset fun x hx => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 := norm_le_euclideanNorm' (x - y)
  have h2 : euclideanNorm (x - y) < R := hx
  linarith

theorem isOpen_ball_qsh (y : Vec d) {R : ℝ} (hR : 0 < R) : IsOpen (ball y R) := by
  rw [ball_eq_euclideanBall _ hR]; exact isOpen_euclideanBall _ _

theorem contDiff_cylMap' (y : Vec d) (R : ℝ) : ContDiff ℝ ∞ (cylMap y R 0) := by
  have h : cylMap y R 0 = fun z : Vec d × ℝ => (y + R • z.1, 0 + R ^ 2 * z.2) := by
    funext z; rfl
  rw [h]
  exact (contDiff_const.add (contDiff_fst.const_smul R)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))

/-- A smooth function is `C^{0,β}_par` on a bounded set, `β ∈ (0, 1]`. -/
theorem isParabolicHolder_of_contDiff {S : Set (Vec d × ℝ)} (hS : Bornology.IsBounded S)
    {f : Vec d × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    IsParabolicHolder β S f := by
  obtain ⟨r₀, hr₀⟩ := hS.subset_closedBall (0 : Vec d × ℝ)
  set ρ := max r₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hSB : S ⊆ Metric.closedBall 0 ρ :=
    hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d × ℝ) ρ).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (s := Metric.closedBall 0 ρ)
    (by simp) (convex_closedBall 0 ρ) (isCompact_closedBall 0 ρ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hρ0.le))
  set L : ℝ := K * (1 + Real.sqrt (2 * ρ)) + 2 * M with hL
  have hbound : ∀ z ∈ S, ∀ w ∈ S, |f z - f w| / parabolicDist z w ^ β ≤ L := by
    intro z hz w hw
    have hzB := hSB hz
    have hwB := hSB hw
    set D := parabolicDist z w with hD
    have hD0 : 0 ≤ D := parabolicDist_nonneg z w
    -- the Lipschitz bound
    have ht : |z.2 - w.2| ≤ 2 * ρ := by
      have h1 : |z.2| ≤ ρ := by
        have := le_trans (le_max_right ‖z.1‖ ‖z.2‖) (by
          simpa [Prod.norm_def, dist_zero_right] using hzB)
        rwa [Real.norm_eq_abs] at this
      have h2 : |w.2| ≤ ρ := by
        have := le_trans (le_max_right ‖w.1‖ ‖w.2‖) (by
          simpa [Prod.norm_def, dist_zero_right] using hwB)
        rwa [Real.norm_eq_abs] at this
      calc |z.2 - w.2| ≤ |z.2| + |w.2| := abs_sub _ _
        _ ≤ 2 * ρ := by linarith
    have hsq : |z.2 - w.2| ≤ Real.sqrt (2 * ρ) * Real.sqrt |z.2 - w.2| := by
      have := Real.mul_self_sqrt (abs_nonneg (z.2 - w.2))
      have hs := Real.sqrt_le_sqrt ht
      nlinarith [Real.sqrt_nonneg |z.2 - w.2|]
    have hdist : dist z w ≤ (1 + Real.sqrt (2 * ρ)) * D := by
      rw [Prod.dist_eq]
      have hx : dist z.1 w.1 ≤ D := by
        rw [dist_eq_norm]
        exact (norm_le_euclideanNorm' _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      have hs : Real.sqrt |z.2 - w.2| ≤ D := le_add_of_nonneg_left (euclideanNorm_nonneg' _)
      have hy : dist z.2 w.2 ≤ Real.sqrt (2 * ρ) * D := by
        rw [Real.dist_eq]
        exact hsq.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
      refine max_le ?_ ?_
      · nlinarith [Real.sqrt_nonneg (2 * ρ)]
      · nlinarith
    have hlip : |f z - f w| ≤ K * (1 + Real.sqrt (2 * ρ)) * D := by
      have := hK.dist_le_mul z hzB w hwB
      rw [Real.dist_eq] at this
      calc |f z - f w| ≤ K * dist z w := this
        _ ≤ K * ((1 + Real.sqrt (2 * ρ)) * D) := mul_le_mul_of_nonneg_left hdist K.2
        _ = _ := by ring
    have hosc : |f z - f w| ≤ 2 * M := by
      have h1 := hM z hzB
      have h2 := hM w hwB
      rw [Real.norm_eq_abs] at h1 h2
      calc |f z - f w| ≤ |f z| + |f w| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    have hK0 : 0 ≤ (K : ℝ) * (1 + Real.sqrt (2 * ρ)) :=
      mul_nonneg K.2 (by positivity)
    rcases eq_or_lt_of_le hD0 with hD | hDpos
    · rw [← hD, Real.zero_rpow hβ.1.ne', div_zero]
      positivity
    have hDβ : 0 < D ^ β := Real.rpow_pos_of_pos hDpos β
    rw [div_le_iff₀ hDβ]
    rcases le_or_gt D 1 with hD1 | hD1
    · have : D ≤ D ^ β := by
        have := Real.rpow_le_rpow_of_exponent_ge hDpos hD1 hβ.2
        rwa [Real.rpow_one] at this
      calc |f z - f w| ≤ K * (1 + Real.sqrt (2 * ρ)) * D := hlip
        _ ≤ K * (1 + Real.sqrt (2 * ρ)) * D ^ β := mul_le_mul_of_nonneg_left this hK0
        _ ≤ L * D ^ β := by rw [hL]; nlinarith
    · have : 1 ≤ D ^ β := Real.one_le_rpow hD1.le hβ.1.le
      calc |f z - f w| ≤ 2 * M := hosc
        _ ≤ L := by rw [hL]; linarith
        _ ≤ L * D ^ β := by
          have : 0 ≤ L := by rw [hL]; positivity
          nlinarith
  refine ⟨hf.continuous.continuousOn, ?_⟩
  unfold parabolicHolderNorm parabolicHolderSeminorm
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun z hz => ?_) (ENNReal.ofReal_lt_top (r := M))
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Real.norm_eq_abs] using hM z (hSB hz)
  · refine lt_of_le_of_lt (iSup₂_le fun z hz => iSup₂_le fun w hw => ?_)
      (ENNReal.ofReal_lt_top (r := L))
    exact ENNReal.ofReal_le_ofReal (hbound z hz w hw)

/-- The spatial gradient of the rescaled slices. -/
theorem gradient_comp_cylMap (y : Vec d) (R : ℝ) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (z : Vec d × ℝ) :
    gradient (fun x' => ψ (cylMap y R 0 (x', z.2))) z.1 =
      R • gradient (fun x' => ψ (x', (cylMap y R 0 z).2)) (cylMap y R 0 z).1 := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul]
  set g := fun x' : Vec d => ψ (x', (cylMap y R 0 z).2) with hg
  have hgd : DifferentiableAt ℝ g (y + R • z.1) :=
    ((contDiff_slice hψ _).differentiable (by simp)).differentiableAt
  have hA : HasFDerivAt (fun x' : Vec d => y + R • x') (R • ContinuousLinearMap.id ℝ (Vec d))
      z.1 := ((hasFDerivAt_id z.1).const_smul R).const_add y
  have h := hgd.hasFDerivAt.comp z.1 hA
  have heq : (fun x' => ψ (cylMap y R 0 (x', z.2))) = g ∘ fun x' => y + R • x' := by
    funext x'; simp [hg, cylMap_apply]
  rw [heq, h.fderiv]
  simp [cylMap_apply]

/-! ## The implication for `d ≥ 1` -/

theorem balls_of_E3_pos (hd : 0 < d) {Λ : ℝ} (hE3 : propositionE3_statement d Λ) :
    propositionE3_balls_statement d Λ := by
  -- `γ := γ(B₁)` (erratum E3-gamma: E.3 gives `γ` after `U`)
  obtain ⟨γ, hγ, C, hC⟩ := hE3 (ball (0 : Vec d) 1) (isLipschitzDomain_ball 0 one_pos)
    (isBounded_ball_qsh 0 1)
  refine ⟨γ, hγ, C, ?_⟩
  intro y R hR t₀ t₁ ht β hβ a ψ hψ _hK u hu hD x hx t htI r hr hrR
  have hR2 : 0 < R ^ 2 := by positivity
  have ht' : t₀ / R ^ 2 < t₁ / R ^ 2 := div_lt_div_of_pos_right ht hR2
  set Φ := cylMap y R 0 with hΦ
  set u' := rescaleBall y hR t₀ t₁ u with hu'
  set ψ' := smoothParH1 (isBounded_ball_qsh (0 : Vec d) 1)
    (isOpen_ball_qsh (0 : Vec d) one_pos).measurableSet (t₀ / R ^ 2) (t₁ / R ^ 2)
    (fun z => ψ (Φ z)) (hψ.comp (contDiff_cylMap' y R)) with hψ'
  have hHol : IsParabolicHolder β (ball (0 : Vec d) 1 ×ˢ Ioo (t₀ / R ^ 2) (t₁ / R ^ 2))
      ψ'.toFun :=
    isParabolicHolder_of_contDiff ((isBounded_ball_qsh 0 1).prod (Metric.isBounded_Ioo _ _))
      (hψ.comp (contDiff_cylMap' y R)) hβ
  have hsol := isParabolicSolution_rescale a y hR t₀ t₁ u hu
  have hDZ : IsParabolicDirichletZero (ball (0 : Vec d) 1) (t₀ / R ^ 2) (t₁ / R ^ 2)
      (fun z => u'.toFun z - ψ'.toFun z) (fun z => u'.grad z - ψ'.grad z) := by
    have h := dirichletZero_rescale y hR t₀ t₁ hD
    have hg : (fun z => u'.grad z - ψ'.grad z) = fun z =>
        R • (u.grad (Φ z) - gradient (fun x' => ψ (x', (Φ z).2)) (Φ z).1) := by
      funext z
      rw [smul_sub]
      change R • u.grad (Φ z) - gradient (fun x' => ψ (Φ (x', z.2))) z.1 = _
      rw [gradient_comp_cylMap y R hψ z]
    rw [hg]
    exact h
  have hx' : R⁻¹ • (x - y) ∈ ball (0 : Vec d) 1 := by
    have hx0 : euclideanNorm (x - y) < R := hx
    show euclideanNorm (R⁻¹ • (x - y) - 0) < 1
    rw [sub_zero, euclideanNorm_smul', abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR, mul_one]
    exact hx0
  have ht'' : t / R ^ 2 ∈ Ioo (t₀ / R ^ 2) (t₁ / R ^ 2) :=
    ⟨div_lt_div_of_pos_right htI.1 hR2, div_lt_div_of_pos_right htI.2 hR2⟩
  have hr' : 0 < r / R := div_pos hr hR
  have hrR' : r / R ≤ min (sSup ((fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2)) ''
      (ball (0 : Vec d) 1 ×ˢ ball (0 : Vec d) 1))) (Real.sqrt (t₁ / R ^ 2 - t₀ / R ^ 2)) := by
    refine le_min ?_ ?_
    · refine le_trans ?_ (two_le_diam_ball hd)
      rw [div_le_iff₀ hR]
      linarith [min_le_left (2 * R) (Real.sqrt (t₁ - t₀)), hrR]
    · rw [← sub_div, Real.sqrt_div' _ hR2.le, Real.sqrt_sq hR.le]
      exact div_le_div_of_nonneg_right (hrR.trans (min_le_right _ _)) hR.le
  have key := hC (t₀ / R ^ 2) (t₁ / R ^ 2) ht' β hβ (rescaleCoeff a y hR) ψ' u' hHol hsol hDZ
    _ hx' _ ht'' _ hr' hrR'
  rw [show 2 * (r / R) = (2 * r) / R by ring, ← preimage_cyl y hR x t r t₀ t₁,
    ← preimage_cyl y hR x t (2 * r) t₀ t₁] at key
  set V := backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁ with hV
  set V₂ := backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁ with hV₂
  have e1 : essSupNorm (Φ ⁻¹' V) u'.toFun = essSupNorm V u.toFun :=
    essSupNorm_rescale y hR V u.toFun
  have e2 : essParabolicHolderSeminorm (min γ β) (Φ ⁻¹' V) u'.toFun =
      ENNReal.ofReal (R ^ min γ β) * essParabolicHolderSeminorm (min γ β) V u.toFun :=
    essHolder_rescale y hR (min γ β) V u.toFun
  have e3 : spaceTimeMeanLpNorm (Φ ⁻¹' V₂) 2 u'.toFun = spaceTimeMeanLpNorm V₂ 2 u.toFun :=
    spaceTimeMeanLpNorm_rescale y hR V₂ 2 u.toFun
  have e4 : parabolicHolderNorm β (Φ ⁻¹' V₂) ψ'.toFun ≤
      (⨆ z ∈ V₂, ENNReal.ofReal |ψ z|) +
        ENNReal.ofReal (R ^ β) * parabolicHolderSeminorm β V₂ ψ := by
    unfold parabolicHolderNorm
    exact add_le_add (supAbs_rescale_le y R V₂ ψ) (holder_rescale_le y hR β V₂ ψ)
  have e5 : ENNReal.ofReal ((r / R) ^ min γ β) * ENNReal.ofReal (R ^ min γ β) =
      ENNReal.ofReal (r ^ min γ β) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow hr.le hR.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  rw [e1, e2, e3, ← mul_assoc, e5] at key
  exact key.trans (by gcongr)

/-! ## The case `d = 0` -/

theorem eq_zero_vec0 (x : Vec 0) : x = 0 := Subsingleton.elim x 0

theorem volume_univ_vec0 : volume (univ : Set (Vec 0)) = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

theorem volume_vec0 : (volume : Measure (Vec 0)) = Measure.dirac 0 := by
  ext s _
  by_cases h : (0 : Vec 0) ∈ s
  · have hs : s = univ := eq_univ_of_forall fun x => by rwa [eq_zero_vec0 x]
    rw [hs, volume_univ_vec0, Measure.dirac_apply_of_mem (mem_univ _)]
  · have hs : s = ∅ := eq_empty_of_forall_notMem fun x hx => h (eq_zero_vec0 x ▸ hx)
    rw [hs]
    simp

theorem ball_vec0' (y : Vec 0) {R : ℝ} (hR : 0 < R) : ball y R = univ :=
  eq_univ_of_forall fun x => by simp [ball, euclideanNorm, euclideanSq, dot, hR]

/-- Integrals over `Vec 0 × J` are integrals over `J`. -/
theorem setIntegral_vec0_prod (J : Set ℝ) (F : Vec 0 × ℝ → ℝ) :
    ∫ z in (univ : Set (Vec 0)) ×ˢ J, F z = ∫ s in J, F (0, s) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, volume_vec0,
    Measure.dirac_prod, (measurableEmbedding_prodMk_left (0 : Vec 0)).integral_map]

theorem tsupport_comp_snd (θ : ℝ → ℝ) :
    tsupport (fun z : Vec 0 × ℝ => θ z.2) = (univ : Set (Vec 0)) ×ˢ tsupport θ := by
  have : Function.support (fun z : Vec 0 × ℝ => θ z.2) = (univ : Set (Vec 0)) ×ˢ
      Function.support θ := by
    ext z; simp
  rw [tsupport, this, closure_prod_eq, closure_univ]
  rfl

/-- For `d = 0` the equation says `∫ m θ' = 0` for the time profile `m(s) = u(0, s)`. -/
theorem weak_vec0 {Λ : ℝ} (a : CoefficientField 0 Λ) (y : Vec 0) {R : ℝ} (hR : 0 < R)
    {t₀ t₁ : ℝ} (u : ParH1Function (ball y R) (Ioo t₀ t₁))
    (hu : IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ Ioo t₀ t₁) :
    ∫ s in Ioo t₀ t₁, u.toFun (0, s) * deriv θ s = 0 := by
  have hball := ball_vec0' y hR
  let φ : ParTestFunction (ball y R) (interior (Ioo t₀ t₁)) :=
    { toFun := fun z => θ z.2
      contDiff := hθ.comp contDiff_snd
      hasCompactSupport := by
        rw [HasCompactSupport, tsupport_comp_snd]
        exact (Set.subsingleton_of_subsingleton).isCompact.prod hθc
      tsupport_subset := by
        rw [tsupport_comp_snd, hball, interior_Ioo]
        exact prod_mono subset_rfl hθs }
  obtain ⟨-, h0⟩ := hu φ
  have hT : ∀ z : Vec 0 × ℝ, parTimeDeriv φ.toFun z = deriv θ z.2 := by
    intro z
    have hd : DifferentiableAt ℝ θ z.2 := (hθ.differentiable (by norm_num)).differentiableAt
    have h := hd.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
    unfold parTimeDeriv
    change fderiv ℝ (θ ∘ Prod.snd) z ((0 : Vec 0), (1 : ℝ)) = _
    rw [h.fderiv]
    simp
  have hI : (fun z : Vec 0 × ℝ => -(u.toFun z * parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + 0) (parSpaceGrad φ.toFun z)) =
      fun z => -(u.toFun z * deriv θ z.2) := by
    funext z
    rw [hT]
    simp [dot]
  have hs : ball y R ×ˢ Ioo t₀ t₁ = (univ : Set (Vec 0)) ×ˢ Ioo t₀ t₁ := by rw [hball]
  rw [hI, hs, setIntegral_vec0_prod, integral_neg, neg_eq_zero] at h0
  exact h0

/-- For `d = 0`, `u(0, ·)` is constant on the time interval. -/
theorem const_vec0 {Λ : ℝ} (a : CoefficientField 0 Λ) (y : Vec 0) {R : ℝ} (hR : 0 < R)
    {t₀ t₁ : ℝ} (u : ParH1Function (ball y R) (Ioo t₀ t₁))
    (hu : IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0)) :
    ∀ p ∈ Ioo t₀ t₁, ∀ q ∈ Ioo t₀ t₁, u.toFun (0, p) = u.toFun (0, q) := by
  have hball := ball_vec0' y hR
  -- weak continuity with the test function `1`
  have hL2c : IsL2c (ball y R) (fun _ => (1 : ℝ)) := by
    refine ⟨?_, univ, (Set.subsingleton_of_subsingleton).isCompact, by rw [hball], fun x hx =>
      (hx (mem_univ x)).elim⟩
    rw [hball]
    have : IsFiniteMeasure (volume : Measure (Vec 0)) :=
      ⟨by rw [volume_univ_vec0]; exact ENNReal.one_lt_top⟩
    exact memLp_const _
  have hm : ContinuousOn (fun s => u.toFun (0, s)) (Ioo t₀ t₁) := by
    refine (u.weakCont _ hL2c).congr fun s _ => ?_
    simp only [mul_one]
    have hμ : (volume : Measure (Vec 0)).restrict (ball y R) = Measure.dirac 0 := by
      rw [hball, Measure.restrict_univ, volume_vec0]
    rw [hμ, integral_dirac]
  -- du Bois-Reymond on every `[p, q] ⊆ (t₀, t₁)`
  have key : ∀ p ∈ Ioo t₀ t₁, ∀ q ∈ Ioo t₀ t₁, p < q → u.toFun (0, p) = u.toFun (0, q) := by
    intro p hp q hq hpq
    have hIcc : Icc p q ⊆ Ioo t₀ t₁ := fun s hs => ⟨hp.1.trans_le hs.1, hs.2.trans_lt hq.2⟩
    set m : ℝ → ℝ := fun τ => u.toFun (0, (projIcc p q hpq.le τ : ℝ)) with hmdef
    have hmc : Continuous m :=
      hm.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun τ => hIcc (projIcc p q hpq.le τ).2
    have hmeq : ∀ τ ∈ Icc p q, m τ = u.toFun (0, τ) := fun τ hτ => by
      simp [hmdef, projIcc_of_mem hpq.le hτ]
    have h := PDE.Parabolic.WeakSlice.dubois_reymond hpq m 0 hmc integrableOn_zero fun θ hθ hθc hθs => by
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo (fun τ hτ => by
        rw [hmeq τ (Ioo_subset_Icc_self hτ)])]
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Icc_self.trans hIcc) (fun τ hτ => by
          have : τ ∉ tsupport θ := fun h' => hτ.2 (hθs h')
          rw [Function.notMem_support.1 (fun h' => this (support_deriv_subset h')), mul_zero])]
      exact weak_vec0 a y hR u hu θ hθ hθc (hθs.trans (Ioo_subset_Icc_self.trans hIcc))
    simp only [Pi.zero_apply, integral_zero, sub_eq_zero] at h
    rwa [hmeq p (left_mem_Icc.2 hpq.le), hmeq q (right_mem_Icc.2 hpq.le)] at h
  intro p hp q hq
  rcases lt_trichotomy p q with h | h | h
  · exact key p hp q hq h
  · rw [h]
  · exact (key q hq p hp h).symm

theorem balls_zero (Λ : ℝ) : propositionE3_balls_statement 0 Λ := by
  refine ⟨1, one_pos, 1, ?_⟩
  intro y R hR t₀ t₁ _ β _ a ψ _ _ u hu _ x _ t ht r hr _
  have hball := ball_vec0' y hR
  set c := u.toFun (0, t) with hc
  have hconst := const_vec0 a y hR u hu
  have hcyl : ∀ ρ : ℝ, 0 < ρ → backwardCylinder x t ρ ∩ ball y R ×ˢ Ioo t₀ t₁ =
      (univ : Set (Vec 0)) ×ˢ (Ioo (t - ρ ^ 2) t ∩ Ioo t₀ t₁) := by
    intro ρ hρ
    rw [backwardCylinder, ball_vec0' x hρ, hball, prod_inter_prod, univ_inter]
  have hval : ∀ ρ : ℝ, 0 < ρ → ∀ z ∈ backwardCylinder x t ρ ∩ ball y R ×ˢ Ioo t₀ t₁,
      u.toFun z = c := by
    intro ρ hρ z hz
    rw [hcyl ρ hρ] at hz
    rw [show z = (0, z.2) from Prod.ext (eq_zero_vec0 _) rfl]
    exact hconst _ hz.2.2 _ ht
  have hmeas : ∀ ρ : ℝ, MeasurableSet ((univ : Set (Vec 0)) ×ˢ (Ioo (t - ρ ^ 2) t ∩ Ioo t₀ t₁)) :=
    fun ρ => MeasurableSet.univ.prod (measurableSet_Ioo.inter measurableSet_Ioo)
  -- the left side is at most `|c|`
  have h1 : essSupNorm (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁) u.toFun ≤
      ENNReal.ofReal |c| := by
    refine essSup_le_of_ae_le _ ?_
    rw [hcyl r hr]
    refine ae_restrict_of_forall_mem (hmeas r) fun z hz => ?_
    show ENNReal.ofReal |u.toFun z| ≤ ENNReal.ofReal |c|
    rw [hval r hr z (by rwa [hcyl r hr])]
  have h2 : essParabolicHolderSeminorm (min 1 β)
      (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁) u.toFun ≤ 0 := by
    refine essSup_le_of_ae_le _ ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ae_restrict_of_forall_mem ?_ fun p hp => ?_
    · rw [hcyl r hr]; exact (hmeas r).prod (hmeas r)
    · simp [hval r hr p.1 hp.1, hval r hr p.2 hp.2]
  -- the mean `L²` norm on the larger cylinder is `|c|`
  have h3 : ENNReal.ofReal |c| ≤
      spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) 2 u.toFun := by
    have h2r : 0 < 2 * r := by positivity
    set V₂ := backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁ with hV₂
    have hlt : max (t - (2 * r) ^ 2) t₀ < t := max_lt (by nlinarith) ht.1
    have hvol : volume V₂ = ENNReal.ofReal (t - max (t - (2 * r) ^ 2) t₀) := by
      rw [hV₂, hcyl _ h2r, Measure.volume_eq_prod, Measure.prod_prod, volume_univ_vec0, one_mul,
        Ioo_inter_Ioo, min_eq_left ht.2.le, Real.volume_Ioo]
    have hv0 : volume V₂ ≠ 0 := by
      rw [hvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    have hvt : volume V₂ ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
    have hae : u.toFun =ᵐ[(volume V₂)⁻¹ • volume.restrict V₂] fun _ => c := by
      refine Measure.ae_smul_measure ?_ _
      refine ae_restrict_of_forall_mem ?_ fun z hz => hval _ h2r z hz
      rw [hV₂, hcyl _ h2r]; exact hmeas _
    have hμ : (volume V₂)⁻¹ • volume.restrict V₂ ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure (Vec 0 × ℝ) => μ univ) h0
      simp [ENNReal.inv_mul_cancel hv0 hvt] at this
    unfold spaceTimeMeanLpNorm
    rw [eLpNorm_congr_ae hae, eLpNorm_const _ two_ne_zero hμ]
    simp [ENNReal.inv_mul_cancel hv0 hvt, Real.enorm_eq_ofReal_abs]
  calc _ ≤ ENNReal.ofReal |c| + ENNReal.ofReal (r ^ min 1 β) * 0 := by gcongr
    _ = ENNReal.ofReal |c| := by simp
    _ ≤ _ := by
      rw [ENNReal.ofReal_one, one_mul]
      exact h3.trans le_self_add

/-- **Proposition E.3 on balls, from Proposition E.3** (batch b6; library lemma, E.3 has no
printed proof). For `d ⩾ 1` by the parabolic scaling from `B₁` (`balls_of_E3_pos`); for `d = 0`
directly (`balls_zero`, note 1 of the module docstring). -/
theorem propositionE3_balls_of_propositionE3 {d : ℕ} {Λ : ℝ}
    (h : propositionE3_statement d Λ) : propositionE3_balls_statement d Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact balls_zero Λ
  · exact balls_of_E3_pos hd h

end E3Balls

end QSH
