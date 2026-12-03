import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAverages

/-!
# The maximizer `u(·, U, q)` of `μ*(U, q)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, (11.22) and (11.24).

* `Lagrangian.IsMaximizer.setAverage_dot_flux_eq`: the first variation (11.22), obtained from the
  upper first-order bound for `L` along `∇u + t ∇w`.
* `Lagrangian.IsMaximizer.quadraticResponse`: the quadratic response (11.24), obtained by
  integrating the two first-order bounds for `L` at `∇u` and using the first variation.
* `Lagrangian.isMaximizer_iff`: the characterization (11.22) of the maximizer.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-! ## Elementary lemmas -/

private theorem integrable_dot_of_memLp {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

private theorem dot_smul_right_of (t : ℝ) (x y : Vec d) : dot x (t • y) = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_smul_of (t : ℝ) (x : Vec d) :
    euclideanSq (t • x) = t ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_comm_of (x y : Vec d) : dot x y = dot y x := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The first-order bounds of `L`, integrated over `U` along two `L²` fields `G` and `G'`. -/
private theorem integral_tangent_of (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {G G' : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hG' : MemLp G' 2 (volume.restrict U)) :
    ((∫ x in U, L.toFun (G x) x) + (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        (1 / 2 : ℝ) * ∫ x in U, euclideanSq (G' x - G x) ≤ ∫ x in U, L.toFun (G' x) x) ∧
      (∫ x in U, L.toFun (G' x) x ≤ (∫ x in U, L.toFun (G x) x) +
        (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        Λ / 2 * ∫ x in U, euclideanSq (G' x - G x)) := by
  have hf := L.memLp_flux_comp hU hG
  have i1 := L.integrable_toFun_comp hU hG
  have i2 := L.integrable_toFun_comp hU hG'
  have i3 : Integrable (fun x => dot (L.flux (G x) x) (G' x - G x)) (volume.restrict U) :=
    integrable_dot_of_memLp hf (hG'.sub hG)
  have i4 : Integrable (fun x => euclideanSq (G' x - G x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (hG'.sub hG)
  have i13 : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x))
      (volume.restrict U) := i1.add i3
  have iA : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      (1 / 2 : ℝ) * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  have iB : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      Λ / 2 * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  constructor
  · have h := integral_mono iA i2 fun x => L.add_dot_flux_add_le (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h
  · have h := integral_mono i2 iB fun x => L.le_add_dot_flux_add (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h

/-- The functional `∫_U (-L(G, ·) + q·G)` splits as `-∫_U L(G, ·) + ∫_U q·G`. -/
private theorem integral_functional_of (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (q : Vec d) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    ∫ x in U, (-L.toFun (G x) x + dot q (G x)) =
      -(∫ x in U, L.toFun (G x) x) + ∫ x in U, dot q (G x) := by
  have h := integral_add (L.integrable_toFun_comp hU hG).neg (integrable_dot_comp hU q hG)
  simp only [Pi.neg_apply, integral_neg] at h
  exact h

/-- Linearity of the `q`-component integral: `∫ q·h = q · (∫ h)`. -/
private theorem integral_dot_eq_of {U : Set (Vec d)} (hU : volume U ≠ ⊤) (q : Vec d)
    {h : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U)) :
    ∫ x in U, dot q (h x) = dot q (fun i => ∫ x in U, h x i) := by
  have := isFiniteMeasure_restrict.mpr hU
  simp only [dot]
  rw [integral_finsetSum _ fun i _ => ((MemLp.eval hh i).integrable one_le_two).const_mul (q i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- `⨍_U q·h = q · ⨍_U h`. -/
private theorem setAverage_dot_eq_of {U : Set (Vec d)} (hU : volume U ≠ ⊤) (q : Vec d)
    {h : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U)) :
    ⨍ x in U, dot q (h x) ∂volume = dot q (fun i => ⨍ x in U, h x i ∂volume) := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_dot_eq_of hU q hh]
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The first variation in integral form: `∫_U h·D_pL(g, ·) = ∫_U q·h`. -/
private theorem integral_dot_flux_eq_of {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {q : Vec d} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H1 U w h) :
    ∫ x in U, dot (h x) (L.flux (g x) x) = ∫ x in U, dot q (h x) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hh : MemLp h 2 (volume.restrict U) := hw.2.1
  have hcomm : (fun x => dot (h x) (L.flux (g x) x)) =
      fun x => dot (L.flux (g x) x) (h x) := funext fun x => dot_comm_of _ _
  rw [hcomm]
  set B := ∫ x in U, dot (L.flux (g x) x) (h x) with hB
  set Q := ∫ x in U, dot q (h x) with hQ
  set A := ∫ x in U, euclideanSq (h x) with hA
  have key : ∀ t : ℝ, (Q - B) * t ≤ (Λ / 2 * A) * t ^ 2 := by
    intro t
    have hH := hu.1.add_smul hw t
    have hth : MemLp (fun x => g x + t • h x) 2 (volume.restrict U) :=
      hg.add (hh.const_smul t)
    have hle := L.le_muStar_of_H1 hUt hH q
    rw [← hu.2, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_functional_of L hUt q hth, integral_functional_of L hUt q hg] at hle
    have hup := (L.integral_tangent_of hUt hg hth).2
    simp only [add_sub_cancel_left, dot_smul_right_of, euclideanSq_smul_of] at hup
    rw [integral_const_mul, integral_const_mul, ← hB, ← hA] at hup
    have hdq : ∫ x in U, dot q (g x + t • h x) =
        (∫ x in U, dot q (g x)) + t * Q := by
      simp only [dot_add_right_eq, dot_smul_right_of]
      rw [integral_add (integrable_dot_comp hUt q hg)
        ((integrable_dot_comp hUt q hh).const_mul t), integral_const_mul]
    rw [hdq] at hle
    have := (mul_le_mul_iff_of_pos_left (inv_pos.mpr hV)).mp hle
    nlinarith
  have h0 := eq_zero_of_forall_mul_le_mul_sq key
  linarith

/-! ## The first variation and the quadratic response -/

/-- **The first variation (11.22)**: `⨍_U ∇w·D_pL(∇u, ·) = q·⨍_U ∇w` for every `w ∈ H¹(U)`. -/
theorem IsMaximizer.setAverage_dot_flux_eq {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {q : Vec d} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H1 U w h) :
    ⨍ x in U, dot (h x) (L.flux (g x) x) ∂volume = dot q (fun i => ⨍ x in U, h x i ∂volume) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  rw [← setAverage_dot_eq_of hUt q hw.2.1, setAverage_eq, setAverage_eq, smul_eq_mul,
    smul_eq_mul, integral_dot_flux_eq_of hUb hU0 hu hw]

/-- **The quadratic response (11.24)**. -/
theorem IsMaximizer.quadraticResponse {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {q : Vec d} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H1 U w h) :
    (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ∂volume ≤
        L.muStar U q - ⨍ x in U, (-L.toFun (h x) x + dot q (h x)) ∂volume ∧
      L.muStar U q - ⨍ x in U, (-L.toFun (h x) x + dot q (h x)) ∂volume ≤
        Λ / 2 * ⨍ x in U, euclideanSq (h x - g x) ∂volume := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hh : MemLp h 2 (volume.restrict U) := hw.2.1
  have fv := integral_dot_flux_eq_of hUb hU0 hu (hw.sub hu.1)
  have hcomm : (fun x => dot (L.flux (g x) x) (h x - g x)) =
      fun x => dot (h x - g x) (L.flux (g x) x) := funext fun x => dot_comm_of _ _
  obtain ⟨hlow, hup⟩ := L.integral_tangent_of hUt hg hh
  rw [hcomm, fv] at hlow hup
  have hdq : ∫ x in U, dot q (h x - g x) =
      (∫ x in U, dot q (h x)) - ∫ x in U, dot q (g x) := by
    simp only [dot_sub_right_eq]
    exact integral_sub (integrable_dot_comp hUt q hh) (integrable_dot_comp hUt q hg)
  rw [hdq] at hlow hup
  have hmu : L.muStar U q = (volume.real U)⁻¹ * ∫ x in U, (-L.toFun (g x) x + dot q (g x)) := by
    rw [← hu.2, setAverage_eq, smul_eq_mul]
  rw [hmu, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    integral_functional_of L hUt q hh, integral_functional_of L hUt q hg]
  have hVi : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr hV.le
  constructor
  · have := mul_le_mul_of_nonneg_left hlow hVi
    nlinarith
  · have := mul_le_mul_of_nonneg_left hup hVi
    nlinarith

/-! ## The characterization of the maximizer -/

/-- **The characterization (11.22) of the maximizer**: `(u, g)` is a maximizer of (11.17) if and
only if `u ∈ H¹(U)` is a solution in `U` with `⨍_U ∇w·D_pL(∇u, ·) = q·⨍_U ∇w` for every
`w ∈ H¹(U)`. -/
theorem isMaximizer_iff {L : Lagrangian d Λ K} {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (q : Vec d) (u : Vec d → ℝ)
    (g : Vec d → Vec d) :
    L.IsMaximizer U q u g ↔
      (H1 U u g ∧ L.IsSolution U u g ∧ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H1 U w h →
        ⨍ x in U, dot (h x) (L.flux (g x) x) ∂volume =
          dot q (fun i => ⨍ x in U, h x i ∂volume)) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  constructor
  · intro hu
    have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
    refine ⟨hu.1, ⟨⟨hu.1.2.2, fun V _ hVU => ?_⟩, ?_⟩, fun w h hw =>
      hu.setAverage_dot_flux_eq hUb hU0 hw⟩
    · exact ⟨hu.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
        hg.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
    · have hf := L.memLp_flux_comp hUt hg
      refine ⟨fun i => (show IntegrableOn (fun x => L.flux (g x) x i) U volume from
        (MemLp.eval hf i).integrable one_le_two).locallyIntegrableOn,
        locallyIntegrableOn_zero, fun φ hφ => ?_⟩
      have h1 := hu.setAverage_dot_flux_eq hUb hU0 hφ.h01.h1
      have hz : (fun i => ⨍ x in U, gradient φ x i ∂volume) = 0 :=
        funext fun i => setAverage_gradient_eq_zero hφ i
      rw [hz, show dot q (0 : Vec d) = 0 by simp [dot]] at h1
      rw [setAverage_eq, smul_eq_mul] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hV.ne')
      simp only [zero_mul, integral_zero, neg_zero]
      rw [← h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm_of _ _)
  · rintro ⟨hH, -, hid⟩
    refine ⟨hH, le_antisymm (L.le_muStar_of_H1 hUt hH q) ?_⟩
    have hg : MemLp g 2 (volume.restrict U) := hH.2.1
    refine csSup_le ⟨_, u, g, hH, rfl⟩ ?_
    rintro E ⟨w, h, hw, rfl⟩
    have hh : MemLp h 2 (volume.restrict U) := hw.2.1
    have hD := hw.sub hH
    have e := hid _ _ hD
    rw [← setAverage_dot_eq_of hUt q (hD.2.1), setAverage_eq, setAverage_eq, smul_eq_mul,
      smul_eq_mul] at e
    have e' := mul_left_cancel₀ (inv_pos.mpr hV).ne' e
    have hdq : ∫ x in U, dot q (h x - g x) =
        (∫ x in U, dot q (h x)) - ∫ x in U, dot q (g x) := by
      simp only [dot_sub_right_eq]
      exact integral_sub (integrable_dot_comp hUt q hh) (integrable_dot_comp hUt q hg)
    obtain ⟨hlow, -⟩ := L.integral_tangent_of hUt hg hh
    have hcomm : (fun x => dot (L.flux (g x) x) (h x - g x)) =
        fun x => dot (h x - g x) (L.flux (g x) x) := funext fun x => dot_comm_of _ _
    rw [hcomm, e', hdq] at hlow
    have hS : 0 ≤ ∫ x in U, euclideanSq (h x - g x) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_functional_of L hUt q hh, integral_functional_of L hUt q hg]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hV.le)

end Lagrangian

end QSH
