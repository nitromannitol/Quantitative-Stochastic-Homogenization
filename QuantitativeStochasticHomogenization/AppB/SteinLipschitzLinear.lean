import QuantitativeStochasticHomogenization.AppB.SteinLipschitzGlue
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The linear extension operator for a special Lipschitz domain

The integral formula is linear on functions whose zero extension is
locally integrable. This is a submodule containing the Sobolev inputs.
Extend the linear map algebraically to the full function space, so the
operator has the exact type used in Proposition B.14.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- The natural submodule of inputs for the integral. -/
def admissibleFunctions (H : Depth d) : Submodule ℝ (Vec d → ℝ) where
  carrier := {f | LocallyIntegrable (H.interior.indicator f) volume}
  zero_mem' := by
    change LocallyIntegrable (H.interior.indicator (0 : Vec d → ℝ)) volume
    change LocallyIntegrable (H.interior.indicator (fun _ : Vec d => (0 : ℝ))) volume
    rw [indicator_zero]
    exact locallyIntegrable_const (μ := (volume : Measure (Vec d))) (0 : ℝ)
  add_mem' := by
    intro f g hf hg
    change LocallyIntegrable (H.interior.indicator f) volume at hf
    change LocallyIntegrable (H.interior.indicator g) volume at hg
    change LocallyIntegrable (H.interior.indicator (f+g)) volume
    rw [show H.interior.indicator (f+g) = H.interior.indicator f+H.interior.indicator g from
      funext fun x => by by_cases hx : x ∈ H.interior <;> simp [hx]]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change LocallyIntegrable (H.interior.indicator f) volume at hf
    change LocallyIntegrable (H.interior.indicator (c • f)) volume
    rw [show H.interior.indicator (c • f) = c • H.interior.indicator f from
      funext fun x => by by_cases hx : x ∈ H.interior <;> simp [hx]]
    exact hf.smul c

/-- The original function on the closed interior side; the kernel integral
uses only values strictly inside the domain. -/
def specialExtension (H : Depth d) (k : ℕ) (f : Vec d → ℝ) (y : Vec d) : ℝ := by
  classical
  exact if y ∈ H.exterior then exteriorIntegral H k (H.interior.indicator f) y else f y

private theorem exteriorIntegral_add (H : Depth d) (k : ℕ) {f g : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) {y : Vec d} (hy : y ∈ H.exterior) :
    exteriorIntegral H k (f+g) y = exteriorIntegral H k f y + exteriorIntegral H k g y := by
  unfold exteriorIntegral
  simp_rw [Pi.add_apply,add_mul]
  exact integral_add (exteriorIntegral_integrable H k hf hy) (exteriorIntegral_integrable H k hg hy)

private theorem exteriorIntegral_smul (H : Depth d) (k : ℕ) (c : ℝ) (f : Vec d → ℝ) (y : Vec d) :
    exteriorIntegral H k (c • f) y = c * exteriorIntegral H k f y := by
  unfold exteriorIntegral
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact integral_const_mul _ _

/-- Linear extension on the natural submodule. -/
def specialExtensionLinear (H : Depth d) (k : ℕ) : admissibleFunctions H →ₗ[ℝ] (Vec d → ℝ) where
  toFun f := specialExtension H k f.1
  map_add' f g := by
    funext y
    by_cases hy : y ∈ H.exterior
    · simp only [specialExtension,hy,ite_true,Submodule.coe_add,Pi.add_apply]
      rw [show H.interior.indicator (f.1+g.1) = H.interior.indicator f.1+H.interior.indicator g.1 from
        funext fun x => by by_cases hx : x ∈ H.interior <;> simp [hx]]
      exact exteriorIntegral_add H k f.property g.property hy
    · simp [specialExtension,hy]
  map_smul' c f := by
    funext y
    by_cases hy : y ∈ H.exterior
    · simp only [specialExtension,hy,ite_true,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply]
      rw [show H.interior.indicator (c • f.1) = c • H.interior.indicator f.1 from
        funext fun x => by by_cases hx : x ∈ H.interior <;> simp [hx],exteriorIntegral_smul]
      rfl
    · simp [specialExtension,hy]

/-- The operator on all functions, with the integral formula on the
admissible submodule. -/
theorem exists_specialExtensionLinear (H : Depth d) (k : ℕ) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ f ∈ admissibleFunctions H,
      E f = specialExtension H k f := by
  obtain ⟨E,hE⟩ := (specialExtensionLinear H k).exists_extend
  exact ⟨E,fun f hf => congrFun (congrArg DFunLike.coe hE) ⟨f,hf⟩⟩

theorem admissible_of_memLp (H : Depth d) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : MemLp f p (volume.restrict H.interior)) : f ∈ admissibleFunctions H :=
  ((memLp_indicator_iff_restrict H.interior_open.measurableSet).2 hf).locallyIntegrable hp

theorem specialExtension_on_interior (H : Depth d) (k : ℕ) (f : Vec d → ℝ) :
    EqOn (specialExtension H k f) f H.interior := by
  intro y hy
  exact ite_eq_right (show y ∉ H.exterior from not_lt_of_gt (show H.h y < 0 from hy))

/-- Values outside the interior cannot affect the exterior integral. -/
theorem exteriorIntegral_indicator_interior (H : Depth d) (k : ℕ) (f : Vec d → ℝ)
    {y : Vec d} (hy : y ∈ H.exterior) : exteriorIntegral H k (H.interior.indicator f) y =
      exteriorIntegral H k f y := by
  unfold exteriorIntegral
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change H.interior.indicator f p.2 * kernelPair H k (y,p) = f p.2 * kernelPair H k (y,p)
  by_cases hp : p.2 ∈ H.interior
  · rw [indicator_of_mem hp]
  · have hs : p ∉ samplingRegion H y := fun h => hp (H.sample_inside hy h.2)
    have hz := kernelPair_deriv_zero H k 0 hy hs
    have he := congrArg (fun L => L (fun i : Fin 0 => Fin.elim0 i)) hz
    simp only [iteratedFDeriv_zero_apply,zero_apply] at he
    simp [he]

/-- The glued derivative family for a smooth input. -/
def smoothExtensionFamily (H : Depth d) (k : ℕ) (f : Vec d → ℝ) (l : List (Fin d)) : Vec d → ℝ :=
  fun y => listDerivative l f y + exteriorDifference H k f l y

theorem smoothExtensionFamily_nil (H : Depth d) (k : ℕ) (f : Vec d → ℝ) :
    smoothExtensionFamily H k f [] = specialExtension H k f := by
  funext y
  by_cases hy : y ∈ H.exterior
  · simp [smoothExtensionFamily,exteriorDifference,listDerivative,specialExtension,hy,
      exteriorIntegral_indicator_interior H k f hy]
  · simp [smoothExtensionFamily,exteriorDifference,listDerivative,specialExtension,hy]

private theorem smoothExtensionFamily_ae (H : Depth d) (k : ℕ) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin d)) :
    smoothExtensionFamily H k f l =ᵐ[volume]
      H.interior.indicator (listDerivative l f) + exteriorDerivative H k f l := by
  have hboundary : ∀ᵐ y ∂(volume : Measure (Vec d)), H.h y ≠ 0 :=
    (ae_iff.2 (by simpa using H.zero_level_null))
  filter_upwards [hboundary] with y hy
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hyI : y ∈ H.interior := hneg
    have hyE : y ∉ H.exterior := not_lt_of_gt hneg
    simp [smoothExtensionFamily,exteriorDerivative,exteriorDifference,hyI,hyE]
  · have hyE : y ∈ H.exterior := hpos
    have hyI : y ∉ H.interior := not_lt_of_gt hpos
    have h := listDerivative_ofFn_on H.exterior_open
      ((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.sub hf.contDiffOn)
      l.length l.get y hyE
    rw [List.ofFn_get] at h
    rw [fun_iteratedFDeriv_sub_apply (((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.contDiffAt
      (H.exterior_open.mem_nhds hyE)).of_le (by exact_mod_cast le_top))
      (hf.contDiffAt.of_le (by exact_mod_cast le_top)),_root_.sub_apply] at h
    have h1 := listDerivative_ofFn_on H.exterior_open (exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1
      l.length l.get y hyE
    have h2 := listDerivative_ofFn hf l.length l.get y
    rw [List.ofFn_get] at h1 h2
    rw [← h1,← h2] at h
    simp [smoothExtensionFamily,exteriorDifference,exteriorDerivative,hyE,hyI,h]

/-- Sobolev extension and uniform norm bound on smooth compactly supported
functions. -/
theorem specialExtension_smooth_bound (H : Depth d) {k m : ℕ} (hm : m ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      IsWkp univ (ENNReal.ofReal p) m (specialExtension H k f) (smoothExtensionFamily H k f) ∧
      wkpNorm univ (ENNReal.ofReal p) m (smoothExtensionFamily H k f) ≤
      ENNReal.ofReal C * wkpNorm H.interior (ENNReal.ofReal p) m (fun l => listDerivative l f) := by
  choose C hC hb using fun j : Fin (m+1) => exteriorDerivative_memLp_bound H k j.1 ((Nat.le_of_lt_succ j.2).trans hm) hp
  let M := 1 + ∑ j : Fin (m+1), C j
  have hM : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => hC _)
  refine ⟨(∑ j ∈ Finset.range (m+1), Fintype.card (Fin j → Fin d)) * M,by positivity,fun {f} hf hfc => ?_⟩
  let q := ENNReal.ofReal p
  let V := smoothExtensionFamily H k f
  let N := wkpNorm H.interior q m (fun l => listDerivative l f)
  have h1 (l : List (Fin d)) (hl : l.length ≤ m) : MemLp (V l) q volume ∧
      eLpNorm (V l) q volume ≤ ENNReal.ofReal M * N := by
    let j : Fin (m+1) := ⟨l.length,Nat.lt_succ_of_le hl⟩
    have hi0 : MemLp (listDerivative l f) q (volume : Measure (Vec d)) :=
      (contDiff_listDerivative hf l).continuous.memLp_of_hasCompactSupport
        (listDerivative_smooth hf hfc l).2.1
    have hi := hi0.indicator H.interior_open.measurableSet
    obtain ⟨he,heb⟩ := hb j hf hfc l rfl
    have hae := smoothExtensionFamily_ae H k hf l
    refine ⟨(hi.add he).ae_eq hae.symm,?_⟩
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le (by exact ENNReal.one_le_ofReal.mpr hp.le)).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict H.interior_open.measurableSet]
    have ht : ∑ w : Fin l.length → Fin d, eLpNorm (listDerivative (List.ofFn w) f) q (volume.restrict H.interior) ≤ N :=
      Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
        eLpNorm (listDerivative (List.ofFn w) f) q (volume.restrict H.interior))
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    have hlb : eLpNorm (listDerivative l f) q (volume.restrict H.interior) ≤ N := by
      simpa only [List.ofFn_get] using
        (Finset.single_le_sum (f := fun w : Fin l.length → Fin d =>
          eLpNorm (listDerivative (List.ofFn w) f) q (volume.restrict H.interior))
          (fun _ _ => zero_le) (Finset.mem_univ l.get) :
          eLpNorm (listDerivative (List.ofFn l.get) f) q (volume.restrict H.interior) ≤ _).trans ht
    have hc : C j ≤ ∑ j : Fin (m+1), C j :=
      Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ j)
    refine (add_le_add hlb (heb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) ht))).trans_eq ?_
    rw [show M = 1 + ∑ j : Fin (m+1), C j from rfl,ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => hC i),
      add_mul,ENNReal.ofReal_one,one_mul]
  refine ⟨⟨smoothExtensionFamily_nil H k f, fun l hl => by simpa using (h1 l hl).1,
    fun l i hl => ?_⟩,?_⟩
  · have h1 := hasWeakGradient_of_contDiff (U := univ) (contDiff_listDerivative hf l) i
    have h2 := exteriorDifference_weak H hf hfc (hl.trans_le hm) i
    exact hasWeakPartialDerivative_add h1 h2
  · unfold wkpNorm
    simp only [Measure.restrict_univ]
    refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
      (h1 (List.ofFn w) (by simp; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
    rw [← Nat.cast_sum,← ENNReal.ofReal_natCast,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    rfl

end QSH.SteinLipschitz
