import QuantitativeStochasticHomogenization.Ch08.Sec02.FluxPairingSign
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110

/-!
# The energy estimate for the homogenized Cauchy–Dirichlet problem

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, proof of Lemma 8.4. The factor `‖f‖_{H¹_par(I × U)}` of the bounds of the first three
terms (AKM 19272-19274, 19292, 19301) comes from the right side of (8.16) (AKM 19146-19148, in the
corrected form of erratum E3), which is the energy estimate for the solution
`u ∈ f + H¹_par,⊔(I × U)` of `∂ₜu - ∇·aBar∇u = 0`: the print asserts it, and it is proved here by
testing the equation with `u - f` (filled gap).

With `z = u - f` and `∂ₜf = ∇·G`, `∂ₜz = ∇·(aBar∇u - G)`, that is
`∂ₜz - ∇·aBar∇z = ∇·(aBar∇f - G)`. The first lines of the proof of Lemma 8.5
(`integral_euclideanSq_grad_le_of_flux_pairing_nonpos`, with `∫_I ⟨∂ₜz, z⟩ ≥ 0`) give
`∫ |∇z|² ≤ -∫ (aBar∇f - G) · ∇z ≤ ½ ∫ |aBar∇f - G|² + ½ ∫ |∇z|²`, and `|aBar ξ| ≤ Λ |ξ|`.

* `subParH1`: the difference of two energy functions;
* `isParabolicFluxSolution_subParH1`: `∂ₜ(u - f) = ∇·(G_u - G_f)` weakly;
* `integral_euclideanSq_grad_le_of_parabolicDirichlet`:
  `∫ |∇u|² ≤ (4Λ² + 2) ∫ |∇f|² + 4 ∫ |G|²` on `U × I`;
* `vectorRms_grad_le_of_parabolicDirichlet`: the same in normalized norms,
  `‖∇u‖_{L̲²(I × U)} ≤ (2|Λ| + 2) ‖∇f‖_{L̲²(I × U)} + 2 ‖G‖_{L̲²(I × U)}`; the right side is
  `C(Λ)` times the parts `‖∇f‖_{L̲²}` and `‖G‖_{L̲²} ≥ ‖∂ₜf‖_{L̲²(I; H̲⁻¹(U))}` of the norm
  `‖f‖_{H̲¹_par(I × U)}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The difference of two energy functions -/

/-- The difference `u - f` of two energy functions on `U × I`, with gradient `∇u - ∇f`. -/
def subParH1 {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (u f : PDE.ParH1Function U I) : PDE.ParH1Function U I where
  toFun p := u.toFun p - f.toFun p
  grad p := u.grad p - f.grad p
  memL2 := u.memL2.sub f.memL2
  gradMemL2 i := (u.gradMemL2 i).sub (f.gradMemL2 i)
  sliceWeakGradient := by
    have h1 := ae_slice_memLp_restrict hU u.memL2
    have h2 := ae_slice_memLp_restrict hU f.memL2
    have h3 := ae_all_iff.2 fun i => ae_slice_memLp_restrict hU (u.gradMemL2 i)
    have h4 := ae_all_iff.2 fun i => ae_slice_memLp_restrict hU (f.gradMemL2 i)
    filter_upwards [u.sliceWeakGradient, f.sliceWeakGradient, h1, h2, h3, h4]
      with t hu hf m1 m2 m3 m4
    exact hu.sub hf (m1.locallyIntegrable (by norm_num)) (m2.locallyIntegrable (by norm_num))
      (fun i => (m3 i).locallyIntegrable (by norm_num))
      (fun i => (m4 i).locallyIntegrable (by norm_num))
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).sub (f.sliceL2loc t ht K hK hKU)
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    refine ((u.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩).sub
      (f.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩)).congr fun t ht => ?_
    have hint : ∀ w : PDE.ParH1Function U I,
        IntegrableOn (fun x => w.toFun (x, t) * ψ x) U := fun w =>
      (PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hK hKU) hψK).of_forall_sdiff_eq_zero
        hU fun x hx => by simp [hψ0 x hx.2]
    show (∫ x in U, (u.toFun (x, t) - f.toFun (x, t)) * ψ x) =
      (∫ x in U, u.toFun (x, t) * ψ x) - ∫ x in U, f.toFun (x, t) * ψ x
    rw [← integral_sub (hint u) (hint f)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem dot_sub_left_eb (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem dot_comm_eb (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem euclideanSq_nonneg_eb (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `|x + y|² ≤ 2|x|² + 2|y|²`. -/
private theorem euclideanSq_add_le_eb (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  have h : 2 * euclideanSq x + 2 * euclideanSq y - euclideanSq (x + y) =
      ∑ i, (x i - y i) ^ 2 := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  have : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- `|x - y|² ≤ 2|x|² + 2|y|²`. -/
private theorem euclideanSq_sub_le_eb (x y : Vec d) :
    euclideanSq (x - y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  have h : 2 * euclideanSq x + 2 * euclideanSq y - euclideanSq (x - y) =
      ∑ i, (x i + y i) ^ 2 := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have : 0 ≤ ∑ i, (x i + y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Young's inequality `-x · y ≤ |x|²/2 + |y|²/2`. -/
private theorem neg_dot_le_eb (x y : Vec d) :
    -dot x y ≤ euclideanSq x / 2 + euclideanSq y / 2 := by
  have h : euclideanSq x + 2 * dot x y + euclideanSq y = ∑ i, (x i + y i) ^ 2 := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have : 0 ≤ ∑ i, (x i + y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem integrable_dot_eb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec d}
    (hf : ∀ i, MemLp (fun w => f w i) 2 μ) (hg : ∀ i, MemLp (fun w => g w i) 2 μ) :
    Integrable (fun w => dot (f w) (g w)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

/-- `∂ₜ(u - f) = ∇·(G_u - G_f)` weakly when `∂ₜu = ∇·G_u` and `∂ₜf = ∇·G_f`. -/
theorem isParabolicFluxSolution_subParH1 {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    {u f : PDE.ParH1Function U I} {Gu Gf : Vec d × ℝ → Vec d}
    (hu : IsParabolicFluxSolution U I u Gu) (hf : IsParabolicFluxSolution U I f Gf) :
    IsParabolicFluxSolution U I (subParH1 hU u f) (fun z => Gu z - Gf z) := by
  intro φ
  obtain ⟨hui, hu0⟩ := hu φ
  obtain ⟨hfi, hf0⟩ := hf φ
  have e : (fun z => -((subParH1 hU u f).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (Gu z - Gf z) (PDE.parSpaceGrad φ.toFun z)) =
      fun z => (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
          dot (Gu z) (PDE.parSpaceGrad φ.toFun z)) -
        (-(f.toFun z * PDE.parTimeDeriv φ.toFun z) + dot (Gf z) (PDE.parSpaceGrad φ.toFun z)) := by
    funext z
    show -((u.toFun z - f.toFun z) * PDE.parTimeDeriv φ.toFun z) +
      dot (Gu z - Gf z) (PDE.parSpaceGrad φ.toFun z) = _
    rw [dot_sub_left_eb]
    ring
  rw [e]
  exact ⟨hui.sub hfi, by rw [integral_sub hui hfi, hu0, hf0, sub_zero]⟩

/-! ## The energy estimate -/

/-- **The energy estimate for the homogenized Cauchy–Dirichlet problem** (AKM, Section 8.2, the
right side of (8.16) in the corrected form of erratum E3; asserted by the print, filled gap): for
`u ∈ f + H¹_par,⊔(I × U)` solving `∂ₜu - ∇·aBar∇u = 0`, with `∂ₜf = ∇·G`,
`∫_{U × I} |∇u|² ≤ (4Λ² + 2) ∫_{U × I} |∇f|² + 4 ∫_{U × I} |G|²`. Proof: the equation tested with
`z = u - f` (`integral_euclideanSq_grad_le_of_flux_pairing_nonpos`), Young's inequality and
`|aBar ξ| ≤ Λ |ξ|`. The integrals exist: `∇u`, `∇f` and `G` are in `L²(U × I)`. -/
theorem integral_euclideanSq_grad_le_of_parabolicDirichlet {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {Λ : ℝ} {aBar : Mat d} (hsym : aBar.transpose = aBar)
    (haBar : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (f u : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hf : IsParabolicFluxSolution U (Ioo t₀ t₁) f G)
    (hDir : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z))) :
    ∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (u.grad z) ≤
      (4 * Λ ^ 2 + 2) * (∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (f.grad z)) +
        4 * ∫ z in U ×ˢ Ioo t₀ t₁, euclideanSq (G z) := by
  set z := subParH1 hU.measurableSet u f with hz
  set F : Vec d × ℝ → Vec d := fun p => aBar.mulVec (f.grad p) - G p with hF
  have hmulVec : ∀ (w : PDE.ParH1Function U (Ioo t₀ t₁)) (i : Fin d),
      MemLp (fun p => aBar.mulVec (w.grad p) i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro w i
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum (f := fun j p => aBar i j * w.grad p j) Finset.univ
      fun j _ => (w.gradMemL2 j).const_mul (aBar i j)
  have hFm : ∀ i, MemLp (fun p => F p i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hmulVec f i).sub (hG i)
  have hGz : ∀ i, MemLp (fun p => (aBar.mulVec (u.grad p) - G p) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i => (hmulVec u i).sub (hG i)
  have hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z
      (fun p => aBar.mulVec (u.grad p) - G p) :=
    isParabolicFluxSolution_subParH1 hU.measurableSet hu hf
  have hell : ∀ᵐ p ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      euclideanSq (z.grad p) ≤ dot ((aBar.mulVec (u.grad p) - G p) - F p) (z.grad p) :=
    ae_of_all _ fun p => by
      have e : (aBar.mulVec (u.grad p) - G p) - F p = aBar.mulVec (z.grad p) := by
        show (aBar.mulVec (u.grad p) - G p) - (aBar.mulVec (f.grad p) - G p) =
          aBar.mulVec (u.grad p - f.grad p)
        rw [Matrix.mulVec_sub]
        abel
      rw [e, dot_comm_eb]
      exact (haBar _).1
  have hE := integral_euclideanSq_grad_le_of_flux_pairing_nonpos hU ht z
    (G := fun p => aBar.mulVec (u.grad p) - G p) (F := F) hGz hFm hDir hsol hell
  -- integrability
  have hzg : ∀ i, MemLp (fun p => z.grad p i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    z.gradMemL2
  have hiz : Integrable (fun p => euclideanSq (z.grad p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb hzg hzg
  have hiF : Integrable (fun p => euclideanSq (F p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb hFm hFm
  have hiFz : Integrable (fun p => dot (F p) (z.grad p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb hFm hzg
  have hif : Integrable (fun p => euclideanSq (f.grad p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb f.gradMemL2 f.gradMemL2
  have hiG : Integrable (fun p => euclideanSq (G p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb hG hG
  have hiu : Integrable (fun p => euclideanSq (u.grad p)) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_eb u.gradMemL2 u.gradMemL2
  -- `∫ |∇z|² ≤ ∫ |F|²`
  have h1 : -∫ p in U ×ˢ Ioo t₀ t₁, dot (F p) (z.grad p) ≤
      ∫ p in U ×ˢ Ioo t₀ t₁, (euclideanSq (F p) / 2 + euclideanSq (z.grad p) / 2) := by
    rw [← integral_neg]
    exact integral_mono hiFz.neg ((hiF.div_const 2).add (hiz.div_const 2))
      fun p => neg_dot_le_eb _ _
  rw [integral_add (hiF.div_const 2) (hiz.div_const 2), integral_div, integral_div] at h1
  have hz2 : ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad p) ≤
      ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (F p) := by linarith
  -- `∫ |F|² ≤ 2Λ² ∫ |∇f|² + 2 ∫ |G|²`
  have hF2 : ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (F p) ≤
      2 * Λ ^ 2 * (∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (f.grad p)) +
        2 * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (G p) := by
    have hpt : ∀ p, euclideanSq (F p) ≤
        2 * Λ ^ 2 * euclideanSq (f.grad p) + 2 * euclideanSq (G p) := fun p => by
      have hA := euclideanSq_mulVec_le_of_dot_le hsym
        (fun v => (euclideanSq_nonneg_eb v).trans (haBar v).1) (fun v => (haBar v).2) (f.grad p)
      have hs := euclideanSq_sub_le_eb (aBar.mulVec (f.grad p)) (G p)
      show euclideanSq (aBar.mulVec (f.grad p) - G p) ≤ _
      linarith
    have hm := integral_mono hiF ((hif.const_mul (2 * Λ ^ 2)).add (hiG.const_mul 2)) hpt
    simp only [Pi.add_apply] at hm
    rw [integral_add (hif.const_mul _) (hiG.const_mul _), integral_const_mul,
      integral_const_mul] at hm
    exact hm
  -- `∫ |∇u|² ≤ 2 ∫ |∇z|² + 2 ∫ |∇f|²`
  have hu2 : ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (u.grad p) ≤
      2 * (∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad p)) +
        2 * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (f.grad p) := by
    have hpt : ∀ p, euclideanSq (u.grad p) ≤
        2 * euclideanSq (z.grad p) + 2 * euclideanSq (f.grad p) := fun p => by
      have e : u.grad p = z.grad p + f.grad p := by
        show u.grad p = (u.grad p - f.grad p) + f.grad p
        abel
      rw [e]
      exact euclideanSq_add_le_eb _ _
    have hm := integral_mono hiu ((hiz.const_mul 2).add (hif.const_mul 2)) hpt
    simp only [Pi.add_apply] at hm
    rw [integral_add (hiz.const_mul _) (hif.const_mul _), integral_const_mul,
      integral_const_mul] at hm
    exact hm
  linarith

/-- **The energy estimate in normalized norms**: for `u ∈ f + H¹_par,⊔(I × U)` solving
`∂ₜu - ∇·aBar∇u = 0`, with `∂ₜf = ∇·G`,
`‖∇u‖_{L̲²(I × U)} ≤ (2|Λ| + 2) ‖∇f‖_{L̲²(I × U)} + 2 ‖G‖_{L̲²(I × U)}`
(`integral_euclideanSq_grad_le_of_parabolicDirichlet`). The normalized norms are those of
`L²(U × I)` divided by `|U × I|^{1/2}`; the integrals exist, the fields being in `L²(U × I)`. -/
theorem vectorRms_grad_le_of_parabolicDirichlet {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {Λ : ℝ} {aBar : Mat d} (hsym : aBar.transpose = aBar)
    (haBar : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (f u : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hf : IsParabolicFluxSolution U (Ioo t₀ t₁) f G)
    (hDir : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z))) :
    vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ≤
      (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad +
        2 * vectorRms volume (U ×ˢ Ioo t₀ t₁) G := by
  have h := integral_euclideanSq_grad_le_of_parabolicDirichlet hU ht hsym haBar f u hG hf hDir hu
  set c : ℝ := (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 measureReal_nonneg
  have hav : ∀ g : Vec d × ℝ → Vec d, ⨍ p in U ×ˢ Ioo t₀ t₁, euclideanSq (g p) =
      c * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (g p) := fun g => by
    rw [setAverage_eq, smul_eq_mul]
  unfold vectorRms
  rw [hav, hav, hav]
  set A : ℝ := c * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (f.grad p) with hA
  set B : ℝ := c * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (G p) with hB
  have hA0 : 0 ≤ A := mul_nonneg hc0 (integral_nonneg fun p => euclideanSq_nonneg_eb _)
  have hB0 : 0 ≤ B := mul_nonneg hc0 (integral_nonneg fun p => euclideanSq_nonneg_eb _)
  have hX : c * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (u.grad p) ≤ (4 * Λ ^ 2 + 2) * A + 4 * B := by
    have := mul_le_mul_of_nonneg_left h hc0
    rw [hA, hB]
    exact this.trans_eq (by ring)
  set a := Real.sqrt A with ha
  set b := Real.sqrt B with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a ^ 2 = A := Real.sq_sqrt hA0
  have hbb : b ^ 2 = B := Real.sq_sqrt hB0
  have hL0 : 0 ≤ |Λ| := abs_nonneg Λ
  have hLL : |Λ| ^ 2 = Λ ^ 2 := sq_abs Λ
  have hy0 : 0 ≤ (2 * |Λ| + 2) * a + 2 * b := by positivity
  have hsq : (4 * Λ ^ 2 + 2) * A + 4 * B ≤ ((2 * |Λ| + 2) * a + 2 * b) ^ 2 := by
    rw [← haa, ← hbb, ← hLL]
    nlinarith [mul_nonneg hL0 (sq_nonneg a), mul_nonneg (mul_nonneg hL0 ha0) hb0,
      mul_nonneg ha0 hb0, sq_nonneg a]
  calc Real.sqrt (c * ∫ p in U ×ˢ Ioo t₀ t₁, euclideanSq (u.grad p))
      ≤ Real.sqrt (((2 * |Λ| + 2) * a + 2 * b) ^ 2) := Real.sqrt_le_sqrt (hX.trans hsq)
    _ = (2 * |Λ| + 2) * a + 2 * b := Real.sqrt_sq hy0

end QSH
