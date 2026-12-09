import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicCutoff

/-!
# Section 8.2: the global Caccioppoli inequality for the Meyers estimate (8.17)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17), cited from [7, Prop. B.2]; any standard proof is
acceptable there. This file gives its first piece, for a constant symmetric matrix `ā` with
`Id ≤ ā ≤ Λ Id`: for `v ∈ H¹_par,⊔(I × U)`, `I = (t₀, t₁)`, solving `∂ₜv - ∇·ā∇v = ∇·F`, the
Caccioppoli inequality
`∫_{(I × U) ∩ Q_r(x, t)} |∇v|² ≤ C r⁻² ∫_{(I × U) ∩ Q_{2r}(x, t)} v² + C ∫_{(I × U) ∩ Q_{2r}(x, t)} |F|²`
on every parabolic cylinder `Q_r(x, t) = B_r(x) × (t - r², t]` (`parabolicCylinderAt`), with
`C` depending only on `Λ`. The cylinders may meet the lateral boundary `I × ∂U` and the initial time
`t₀`: the integrals over `(I × U) ∩ Q` are the integrals over `Q` of the zero extension of `v`,
`∇v` and `F`, which is the form a Gehring lemma on parabolic cylinders uses.

The proof is the standard one. With the cutoff `ψ(y, τ) = θ_r(τ - t) ζ_r(y - x)` of Lemma 8.1
(`parabolicCutoff`, translated to `(x, t)`), testing the equation with `ψ² v` on `(t₀, t)` and
using `v(t₀) = 0` gives `∫∫ (ā∇v + F) · ∇(ψ² v) ≤ ∫∫ v² ψ ∂ₜψ`; the left side is bounded below
pointwise by `¼ ψ² |∇v|² - (2Λ + 1) v² |∇ψ|² - 2 ψ² |F|²` (`flux_cutoff_lower`, from the
ellipticity of `ā`, its symmetry and Young's inequality), and `ψ = 1` on `Q_r(x, t)`, `ψ`, `∇ψ` and
`∂ₜψ` vanish on `{τ ≤ t}` outside `Q_{2r}(x, t)`, `|∇ψ| ≤ 64/r` and `|∂ₜψ| ≤ M r⁻²`.

The energy inequality for `H¹_par,⊔` used in the first step is not yet in the library: the library
has the energy identity only for cutoffs with compact support in `U × I`
(`fluxEnergyIdentity`), and the inequality up to the parabolic boundary needs the Steklov
averaging argument. It is stated here as `parabolicDirichletZeroCutoffEnergy_statement`, and the
Caccioppoli inequality is proved from it (`globalMeyersCaccioppoli_of_cutoffEnergy`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

open PDE.Parabolic.WeakSlice

variable {d : ℕ}

/-- The parabolic cylinder `Q_r(x, t) = B_r(x) × (t - r², t]`. -/
def parabolicCylinderAt (x : Vec d) (t r : ℝ) : Set (Vec d × ℝ) :=
  ball x r ×ˢ Ioc (t - r ^ 2) t

theorem measurableSet_parabolicCylinderAt (x : Vec d) (t r : ℝ) :
    MeasurableSet (parabolicCylinderAt x t r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp (by fun_prop)
  exact (isOpen_lt hc continuous_const).measurableSet.prod measurableSet_Ioc

/-- **The energy inequality of `H¹_par,⊔` with a cutoff** (statement). For `v ∈ H¹_par,⊔(I × U)`,
`I = (t₀, t₁)`, with `∂ₜv = ∇·G`, `G ∈ L²`, and a `C¹` function `ψ` with `ψ`, `∂ₜψ`, `∇ψ` bounded,
on every slab `U × (I ∩ (-∞, s])`:
`∫∫ G · (ψ² ∇v + 2 ψ v ∇ψ) ≤ ∫∫ v² ψ ∂ₜψ`.
This is the energy identity `½ ∫_U ψ² v²(s) - ½ ∫_U ψ² v²(t₀) = ∫∫ v² ψ ∂ₜψ - ∫∫ G · ∇(ψ² v)`
tested with `ψ² v`, which vanishes on the lateral boundary, together with `v(t₀) = 0` and
`∫_U ψ² v²(s) ≥ 0`. -/
def parabolicDirichletZeroCutoffEnergy_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)) (t₀ t₁ : ℝ), IsOpen U → t₀ < t₁ →
  ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v G →
    ∀ ψ : Vec d × ℝ → ℝ, ContDiff ℝ 1 ψ →
    (∃ K : ℝ, ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) →
    ∀ s : ℝ,
      IntegrableOn (fun z => ∑ i, G z i * (ψ z ^ 2 * v.grad z i +
        2 * ψ z * v.toFun z * PDE.parSpaceGrad ψ z i)) (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ∧
      IntegrableOn (fun z => v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z)
        (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ∧
      ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ∑ i, G z i * (ψ z ^ 2 * v.grad z i +
          2 * ψ z * v.toFun z * PDE.parSpaceGrad ψ z i) ≤
        ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z

/-- The pointwise lower bound of the flux term for `∂ₜv = ∇·(ā∇v + F)` with constant symmetric
`ā`, `Id ≤ ā ≤ L Id`: `(āg + f) · (η² g + 2ηw e) ≥ ¼ η² |g|² - (2L + 1) w² |e|² - 2 η² |f|²`. -/
private theorem flux_cutoff_lower {aBar : Mat d} (hsym : aBar.transpose = aBar) {L : ℝ}
    (hlow : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ))
    (hup : ∀ ξ : Vec d, dot ξ (aBar.mulVec ξ) ≤ L * euclideanSq ξ) (g e f : Vec d) (η w : ℝ) :
    η ^ 2 * euclideanSq g / 4 - (2 * L + 1) * w ^ 2 * euclideanSq e -
        2 * η ^ 2 * euclideanSq f ≤
      ∑ i, (aBar.mulVec g + f) i * (η ^ 2 * g i + 2 * η * w * e i) := by
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  have hsq : ∀ x : Vec d, euclideanSq x = x ⬝ᵥ x := fun _ => rfl
  have hnn : ∀ x : Vec d, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsymm : (aBar.mulVec g) ⬝ᵥ e = g ⬝ᵥ (aBar.mulVec e) := by
    calc (aBar.mulVec g) ⬝ᵥ e = (Matrix.vecMul g aBar.transpose) ⬝ᵥ e := by rw [Matrix.vecMul_transpose]
      _ = g ⬝ᵥ (aBar.transpose.mulVec e) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = g ⬝ᵥ (aBar.mulVec e) := by rw [hsym]
  have hsymm' : e ⬝ᵥ (aBar.mulVec g) = g ⬝ᵥ (aBar.mulVec e) := by
    rw [dotProduct_comm, hsymm]
  have h1 : 0 ≤ (η • g + (2 * w) • e) ⬝ᵥ (aBar.mulVec (η • g + (2 * w) • e)) :=
    (hnn _).trans (by rw [← hsq, ← hdot]; exact hlow _)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm'] at h1
  have hY1 := hnn (η • f + (η / 2) • g)
  have hY2 := hnn (η • f + w • e)
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm g f, dotProduct_comm e f] at hY1 hY2
  have ha := hlow g
  have hc := hup e
  rw [hdot, hsq] at ha
  rw [hdot, hsq] at hc
  have hp1 := mul_nonneg (sq_nonneg η) (sub_nonneg.2 ha)
  have hp2 := mul_nonneg (sq_nonneg w) (sub_nonneg.2 hc)
  have hT : ∑ i, (aBar.mulVec g + f) i * (η ^ 2 * g i + 2 * η * w * e i) =
      (aBar.mulVec g + f) ⬝ᵥ (η ^ 2 • g + (2 * η * w) • e) := rfl
  rw [hT, hsq, hsq, hsq]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul, hsymm,
    dotProduct_comm (aBar.mulVec g) g]
  nlinarith [hnn g, hnn e, hnn f]

/-- The cutoff `ψ(y, τ) = θ_r(τ - t) ζ_r(y - x)` of the cylinder `Q_r(x, t)`: the cutoff of
Lemma 8.1 translated to `(x, t)`. -/
private def meyersCutoff {r : ℝ} (hr : 0 < r) (x : Vec d) (t : ℝ) : Vec d × ℝ → ℝ :=
  fun z => (parabolicCutoff hr).toFun (z - (x, t))

private theorem meyersCutoff_contDiff {r : ℝ} (hr : 0 < r) (x : Vec d) (t : ℝ) :
    ContDiff ℝ 1 (meyersCutoff hr x t) :=
  (parabolicCutoff hr).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem parTimeDeriv_meyersCutoff {r : ℝ} (hr : 0 < r) (x : Vec d) (t : ℝ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (meyersCutoff hr x t) z =
      PDE.parTimeDeriv (parabolicCutoff hr).toFun (z - (x, t)) := by
  unfold PDE.parTimeDeriv meyersCutoff
  rw [fderiv_comp_sub]

private theorem parSpaceGrad_meyersCutoff {r : ℝ} (hr : 0 < r) (x : Vec d) (t : ℝ)
    (z : Vec d × ℝ) :
    PDE.parSpaceGrad (meyersCutoff hr x t) z =
      PDE.parSpaceGrad (parabolicCutoff hr).toFun (z - (x, t)) := by
  unfold PDE.parSpaceGrad meyersCutoff
  rw [fderiv_comp_sub]

/-- `ψ = 1` on `B_r(x) × [t - r², ∞)`. -/
private theorem meyersCutoff_eq_one {r : ℝ} (hr : 0 < r) {x y : Vec d} (hy : y ∈ ball x r)
    {t τ : ℝ} (hτ : t - r ^ 2 ≤ τ) : meyersCutoff hr x t (y, τ) = 1 :=
  parabolicCutoff_eq_one hr (x := y - x) (by show euclideanNorm (y - x - 0) < r; rwa [sub_zero])
    (t := τ - t) (by linarith)

/-- `ψ`, `∂ₜψ` and `∇ψ` vanish outside `B_{2r}(x) × (t - 4r², ∞)`. -/
private theorem meyersCutoff_eq_zero {r : ℝ} (hr : 0 < r) {x y : Vec d} {t τ : ℝ}
    (h : y ∉ ball x (2 * r) ∨ τ ≤ t - 4 * r ^ 2) :
    meyersCutoff hr x t (y, τ) = 0 ∧ PDE.parTimeDeriv (meyersCutoff hr x t) (y, τ) = 0 ∧
      PDE.parSpaceGrad (meyersCutoff hr x t) (y, τ) = 0 := by
  rw [parTimeDeriv_meyersCutoff, parSpaceGrad_meyersCutoff]
  have hz : (y, τ) - (x, t) = (y - x, τ - t) := rfl
  rw [hz, parTimeDeriv_parabolicCutoff, parSpaceGrad_parabolicCutoff]
  show (parabolicCutoff hr).toFun (y - x, τ - t) = 0 ∧ _
  rw [parabolicCutoff_apply]
  rcases h with hy | hτ
  · have hns : y - x ∉ tsupport (spaceCutoff (d := d) hr).toFun := fun h' => hy (by
      have h2 := spaceCutoff_tsupport_subset hr h'
      show euclideanNorm (y - x) < 2 * r
      simpa [ball] using h2)
    have h0 : (spaceCutoff (d := d) hr).toFun (y - x) = 0 := image_eq_zero_of_notMem_tsupport hns
    have hg0 : PDE.classicalGradient (spaceCutoff (d := d) hr).toFun (y - x) = 0 := by
      funext i
      simp [PDE.classicalGradient, fderiv_of_notMem_tsupport ℝ hns]
    simp [h0, hg0]
  · have hr2 : 0 < r ^ 2 := by positivity
    have h0 : timeCutoff r (τ - t) = 0 := timeCutoff_eq_zero hr (by linarith)
    have h0' : deriv (timeCutoff r) (τ - t) = 0 := by
      rw [(hasDerivAt_timeCutoff r _).deriv, rampDeriv_eq_zero_of_notMem, zero_div]
      intro hm
      have hneg : (τ - t + 3 * r ^ 2) / (2 * r ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith [hm.1]
    simp [h0, h0']

/-- **The global Caccioppoli inequality for the Meyers estimate (8.17)**, constant symmetric `ā`
with `Id ≤ ā ≤ Λ Id`, from the energy inequality of `H¹_par,⊔`
(`parabolicDirichletZeroCutoffEnergy_statement`). For `v ∈ H¹_par,⊔(I × U)`, `I = (t₀, t₁)`,
solving `∂ₜv - ∇·ā∇v = ∇·F` with `F ∈ L²`, and every parabolic cylinder
`Q_r(x, t) = B_r(x) × (t - r², t]`:
`∫_{(I × U) ∩ Q_r} |∇v|² ≤ C r⁻² ∫_{(I × U) ∩ Q_{2r}} v² + C ∫_{(I × U) ∩ Q_{2r}} |F|²`,
with `C` depending only on `Λ`; the three integrands are integrable. The cylinder may meet the
lateral boundary and the initial time; the integrals over `(I × U) ∩ Q` are those of the zero
extensions over `Q`. -/
theorem globalMeyersCaccioppoli_of_cutoffEnergy
    (h : parabolicDirichletZeroCutoffEnergy_statement) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r →
      IntegrableOn (fun z => euclideanSq (v.grad z))
        (U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t r) ∧
      IntegrableOn (fun z => v.toFun z ^ 2) (U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r)) ∧
      IntegrableOn (fun z => euclideanSq (F z))
        (U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r)) ∧
      ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t r, euclideanSq (v.grad z) ≤
        C / r ^ 2 * (∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r), v.toFun z ^ 2) +
          C * ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r), euclideanSq (F z) := by
  obtain ⟨M, hM0, hM⟩ := exists_rampDeriv_bound
  set L := max Λ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set K := (2 * L + 1) * 4096 + M / 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * (K + 2), by positivity, ?_⟩
  intro U hU t₀ t₁ _ aBar hsym hā v F hF hv hsol x t r hr
  set Ω := U ×ˢ Ioo t₀ t₁ with hΩdef
  have hΩ : MeasurableSet Ω := hU.measurableSet.prod measurableSet_Ioo
  have hsqsum : ∀ w : Vec d, euclideanSq w = ∑ i, w i ^ 2 := fun w => by
    simp only [euclideanSq, dot, sq]
  have hg2 : IntegrableOn (fun z => euclideanSq (v.grad z)) Ω := by
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (v.gradMemL2 i).integrable_sq
  have hv2 : IntegrableOn (fun z => v.toFun z ^ 2) Ω := v.memL2.integrable_sq
  have hF2 : IntegrableOn (fun z => euclideanSq (F z)) Ω := by
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_sq
  have hQ : ∀ ρ, MeasurableSet (parabolicCylinderAt x t ρ) :=
    measurableSet_parabolicCylinderAt x t
  refine ⟨hg2.mono_set inter_subset_left, hv2.mono_set inter_subset_left,
    hF2.mono_set inter_subset_left, ?_⟩
  -- the flux and the cutoff
  set G : Vec d × ℝ → Vec d := fun z => aBar.mulVec (v.grad z) + F z with hGdef
  have hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict Ω) := by
    intro i
    refine MemLp.add ?_ (hF i)
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (v.gradMemL2 j).const_mul (aBar i j)
  set ψ := meyersCutoff (d := d) hr x t with hψdef
  have hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
    ⟨parabolicCutoff_nonneg hr _, parabolicCutoff_le_one hr _⟩
  have hψt : ∀ z, |PDE.parTimeDeriv ψ z| ≤ M / (2 * r ^ 2) := fun z => by
    rw [hψdef, parTimeDeriv_meyersCutoff]; exact abs_parTimeDeriv_parabolicCutoff_le hM hr _
  have hψx : ∀ z, PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ (64 / r) ^ 2 := fun z => by
    rw [hψdef, parSpaceGrad_meyersCutoff]; exact vecNormSq_parSpaceGrad_parabolicCutoff_le hr _
  have hbdd : ∃ Kψ : ℝ, ∀ z, |ψ z| ≤ Kψ ∧ |PDE.parTimeDeriv ψ z| ≤ Kψ ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ Kψ := by
    refine ⟨1 + M / (2 * r ^ 2) + (64 / r) ^ 2, fun z => ⟨?_, ?_, ?_⟩⟩
    · rw [abs_of_nonneg (hψ01 z).1]
      have : 0 ≤ M / (2 * r ^ 2) := by positivity
      nlinarith [(hψ01 z).2, sq_nonneg (64 / r)]
    · have : (0 : ℝ) ≤ 1 := zero_le_one
      nlinarith [hψt z, sq_nonneg (64 / r)]
    · have : 0 ≤ M / (2 * r ^ 2) := by positivity
      linarith [hψx z]
  obtain ⟨hAi, hBi, hAB⟩ := h d U t₀ t₁ hU (by assumption) v G hG hv hsol ψ
    (meyersCutoff_contDiff hr x t) hbdd t
  -- the slab `S = U × (I ∩ (-∞, t])`
  set S := U ×ˢ (Ioo t₀ t₁ ∩ Iic t) with hSdef
  have hS : MeasurableSet S := hU.measurableSet.prod (measurableSet_Ioo.inter measurableSet_Iic)
  have hSΩ : S ⊆ Ω := prod_mono subset_rfl inter_subset_left
  have hSQ : ∀ ρ, S ∩ parabolicCylinderAt x t ρ = Ω ∩ parabolicCylinderAt x t ρ := by
    intro ρ
    ext ⟨y, τ⟩
    simp only [hSdef, hΩdef, parabolicCylinderAt, mem_inter_iff, mem_prod, mem_Ioo, mem_Iic,
      mem_Ioc]
    tauto
  set A : Vec d × ℝ → ℝ := fun z => ∑ i, G z i * (ψ z ^ 2 * v.grad z i +
    2 * ψ z * v.toFun z * PDE.parSpaceGrad ψ z i) with hAdef
  set B : Vec d × ℝ → ℝ := fun z => v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z with hBdef
  -- the pointwise inequality on `S`
  have hpt : ∀ z ∈ S, (1 / 4 : ℝ) * (parabolicCylinderAt x t r).indicator
        (fun z => euclideanSq (v.grad z)) z ≤
      A z - B z + K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
        (fun z => v.toFun z ^ 2) z +
        2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z := by
    rintro ⟨y, τ⟩ hz
    have hτt : τ ≤ t := hz.2.2
    have hnng := euclideanSq_nonneg_coords (v.grad (y, τ))
    have hnnF := euclideanSq_nonneg_coords (F (y, τ))
    have hQr2 : parabolicCylinderAt x t r ⊆ parabolicCylinderAt x t (2 * r) := by
      rintro ⟨y', τ'⟩ ⟨hy', hτ'⟩
      refine ⟨?_, ?_, hτ'.2⟩
      · show euclideanNorm (y' - x) < 2 * r
        have : euclideanNorm (y' - x) < r := hy'
        linarith
      · have : t - r ^ 2 < τ' := hτ'.1
        nlinarith
    by_cases h2 : (y, τ) ∈ parabolicCylinderAt x t (2 * r)
    · have hlow := flux_cutoff_lower hsym (fun ξ => (hā ξ).1)
        (fun ξ => (hā ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left Λ 0)
          (euclideanSq_nonneg_coords ξ))) (v.grad (y, τ)) (PDE.parSpaceGrad ψ (y, τ)) (F (y, τ))
        (ψ (y, τ)) (v.toFun (y, τ))
      have hAz : A (y, τ) = ∑ i, (aBar.mulVec (v.grad (y, τ)) + F (y, τ)) i *
          (ψ (y, τ) ^ 2 * v.grad (y, τ) i +
            2 * ψ (y, τ) * v.toFun (y, τ) * PDE.parSpaceGrad ψ (y, τ) i) := rfl
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
      rw [← hAz] at hlow
      obtain ⟨h0, h1⟩ := hψ01 (y, τ)
      have hind : (1 / 4 : ℝ) * (parabolicCylinderAt x t r).indicator
          (fun z => euclideanSq (v.grad z)) (y, τ) ≤
          ψ (y, τ) ^ 2 * euclideanSq (v.grad (y, τ)) / 4 := by
        by_cases h1r : (y, τ) ∈ parabolicCylinderAt x t r
        · rw [Set.indicator_of_mem h1r, hψdef, meyersCutoff_eq_one hr h1r.1 h1r.2.1.le]
          linarith
        · rw [Set.indicator_of_notMem h1r, mul_zero]
          exact div_nonneg (mul_nonneg (sq_nonneg _) hnng) (by norm_num)
      have hB : B (y, τ) ≤ v.toFun (y, τ) ^ 2 * (M / (2 * r ^ 2)) := by
        have hpd : ψ (y, τ) * PDE.parTimeDeriv ψ (y, τ) ≤ M / (2 * r ^ 2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg h0]
          have := hψt (y, τ)
          have := abs_nonneg (PDE.parTimeDeriv ψ (y, τ))
          nlinarith
        have hBz : B (y, τ) = v.toFun (y, τ) ^ 2 * (ψ (y, τ) * PDE.parTimeDeriv ψ (y, τ)) := by
          simp only [hBdef]; ring
        rw [hBz]
        exact mul_le_mul_of_nonneg_left hpd (sq_nonneg _)
      have hgr : (2 * L + 1) * v.toFun (y, τ) ^ 2 *
          euclideanSq (PDE.parSpaceGrad ψ (y, τ)) ≤
          (2 * L + 1) * v.toFun (y, τ) ^ 2 * (64 / r) ^ 2 :=
        mul_le_mul_of_nonneg_left (hψx (y, τ)) (by positivity)
      have hFF : ψ (y, τ) ^ 2 * euclideanSq (F (y, τ)) ≤ euclideanSq (F (y, τ)) := by
        have : ψ (y, τ) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hKr : K / r ^ 2 = (2 * L + 1) * (64 / r) ^ 2 + M / (2 * r ^ 2) := by
        rw [hK]; field_simp; ring
      rw [hKr]
      linarith
    · have hor : y ∉ ball x (2 * r) ∨ τ ≤ t - 4 * r ^ 2 := by
        by_contra hc
        obtain ⟨hc1, hc2⟩ := not_or.1 hc
        refine h2 ⟨not_not.1 hc1, ?_, hτt⟩
        have : t - (2 * r) ^ 2 = t - 4 * r ^ 2 := by ring
        rw [this]; exact not_le.1 hc2
      obtain ⟨hψ0, hψt0, hψx0⟩ := meyersCutoff_eq_zero hr hor
      have hA0 : A (y, τ) = 0 := by
        simp only [hAdef]
        rw [← hψdef] at hψ0 hψx0
        simp [hψ0, hψx0]
      have hB0 : B (y, τ) = 0 := by
        simp only [hBdef]
        rw [← hψdef] at hψt0
        simp [hψt0]
      have hn1 : (parabolicCylinderAt x t r).indicator (fun z => euclideanSq (v.grad z))
          (y, τ) = 0 := Set.indicator_of_notMem (fun h1 => h2 (hQr2 h1)) _
      rw [hA0, hB0, hn1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
      norm_num
  -- integrate over `S`
  have hv2S : IntegrableOn (fun z => v.toFun z ^ 2) S := hv2.mono_set hSΩ
  have hF2S : IntegrableOn (fun z => euclideanSq (F z)) S := hF2.mono_set hSΩ
  have i1 : IntegrableOn (fun z => A z - B z) S := hAi.sub hBi
  have i2 : IntegrableOn (fun z => K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
      (fun z => v.toFun z ^ 2) z) S := (hv2S.indicator (hQ _)).const_mul _
  have i3 : IntegrableOn (fun z => 2 * (parabolicCylinderAt x t (2 * r)).indicator
      (fun z => euclideanSq (F z)) z) S := (hF2S.indicator (hQ _)).const_mul _
  have i12 : IntegrableOn (fun z => A z - B z + K / r ^ 2 *
      (parabolicCylinderAt x t (2 * r)).indicator (fun z => v.toFun z ^ 2) z) S := i1.add i2
  have i123 : IntegrableOn (fun z => A z - B z + K / r ^ 2 *
      (parabolicCylinderAt x t (2 * r)).indicator (fun z => v.toFun z ^ 2) z +
      2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z) S :=
    i12.add i3
  have hmono : ∫ z in S, (1 / 4 : ℝ) * (parabolicCylinderAt x t r).indicator
        (fun z => euclideanSq (v.grad z)) z ≤
      ∫ z in S, (A z - B z + K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
        (fun z => v.toFun z ^ 2) z +
        2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z) :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => mul_nonneg (by norm_num)
        (Set.indicator_nonneg (fun z _ => euclideanSq_nonneg_coords (v.grad z)) z))
      i123 (ae_restrict_of_forall_mem hS hpt)
  rw [integral_add i12 i3, integral_add i1 i2, integral_sub hAi hBi, integral_const_mul,
    integral_const_mul, integral_const_mul, setIntegral_indicator (hQ _),
    setIntegral_indicator (hQ _), setIntegral_indicator (hQ _), hSQ, hSQ] at hmono
  have hAB' : ∫ z in S, A z ≤ ∫ z in S, B z := hAB
  set X := ∫ z in Ω ∩ parabolicCylinderAt x t (2 * r), v.toFun z ^ 2 with hX
  set Y := ∫ z in Ω ∩ parabolicCylinderAt x t (2 * r), euclideanSq (F z) with hY
  have hv0 : 0 ≤ X := setIntegral_nonneg (hΩ.inter (hQ _)) fun z _ => sq_nonneg _
  have hF0 : 0 ≤ Y := setIntegral_nonneg (hΩ.inter (hQ _)) fun z _ => euclideanSq_nonneg_coords _
  have h8 : 0 ≤ 8 / r ^ 2 * X := mul_nonneg (by positivity) hv0
  have hKF : 0 ≤ K * Y := mul_nonneg hK0.le hF0
  have hC : 4 * (K + 2) / r ^ 2 * X + 4 * (K + 2) * Y =
      4 * (K / r ^ 2 * X) + 8 / r ^ 2 * X + 4 * (K * Y) + 8 * Y := by ring
  rw [hC]
  linarith
