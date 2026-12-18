import QuantitativeStochasticHomogenization.AppB.DirichletMean
import QuantitativeStochasticHomogenization.AppC.InteriorCaccioppoli
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# Interior pointwise estimate from local Dirichlet energy

For the comparison function of Proposition B.16, apply Lemma C.2 for the
identity coefficient on an interior ball. Monotonicity for the gradient
controls its value at the center. Monotonicity for the solution on a larger
ball then costs just one inverse power of the interior radius.
-/

open MeasureTheory Set Filter
namespace QSH.Dirichlet

variable {d : ℕ} {u : Vec d → ℝ} {g : Vec d → Vec d} {U V : Set (Vec d)}

private theorem div_zero (hu : H1 V u g)
    (hh : ∀ w G, H01 U w G → (∫ y in U, dot (g y) (G y)) = 0)
    (hs : V ⊆ U) : HasWeakDivergence V g (fun _ => 0) := by
  refine ⟨fun i => (hu.2.2 i).2.1, (locallyIntegrable_const _).locallyIntegrableOn _, ?_⟩
  intro φ hφ
  have hl : IsSpatialTest U φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩
  have he (S : Set (Vec d)) (hc : tsupport φ ⊆ S) :
      (∫ y in S, dot (g y) (gradient φ y)) = ∫ y, dot (g y) (gradient φ y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h : y ∉ tsupport φ := fun h => hy (hc h)
    simp [gradient_eq_zero_of_notMem_tsupport' h, dot]
  rw [he V hφ.2.2, ← he U hl.2.2, hh _ _ hl.h01]
  simp

theorem harmonic_caccioppoli :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (a : ℝ), 0 < a →
      ∀ (w : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball x a) w G →
        HasWeakDivergence (ball x a) G (fun _ => 0) →
          vectorRms volume (ball x (a/2)) G ≤ C * (a⁻¹ * scalarRms volume (ball x a) w) := by
  obtain ⟨C,hC,h⟩ := interiorCaccioppoli (d := d) (Λ := 1) le_rfl
  refine ⟨C,hC,fun x a ha w G hw hg => ?_⟩
  let A : CoefficientField d 1 :=
    { field := fun _ => 1
      locally_integrable := fun _ _ => locallyIntegrable_const _
      symmetric := fun _ => Matrix.transpose_one
      elliptic := fun _ ξ => by simp [Matrix.one_mulVec, euclideanSq] }
  have hd : HasWeakDivergence (ball x a) (fun y => (A y).mulVec (G y) + (0 : Vec d))
      (fun _ => -(0 : ℝ)) := by
    change HasWeakDivergence (ball x a) (fun y => (1 : Mat d).mulVec (G y) + 0) _
    simpa only [Matrix.one_mulVec, add_zero, neg_zero] using hg
  have he := h x a ha A w G (fun _ => 0) (fun _ => 0) hw.1
    (fun i => hw.2.1.eval i) hw.2.2 (MemLp.zero) (fun _ => MemLp.zero) hd
  rw [negativeSobolevOneNorm_zero_zero, add_zero, ← ENNReal.ofReal_mul hC.le] at he
  have hm : scalarRms volume (ball x a) (fun y => w y - ⨍ z in ball x a, w z) ≤
      scalarRms volume (ball x a) w := by
    simpa only [sub_zero] using scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' x a) hw.1 0
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le
    (mul_nonneg (inv_nonneg.mpr ha.le) (scalarRms_nonneg _ _)))).mp
  exact he.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hC.le))

/-- The outer radius b need not stay inside U. The comparison may be
used at all interior radii at the same center outside one null set. -/
theorem gradient_bound [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (U V : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
      IsOpen V → Bornology.IsBounded V → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 univ u g → (∀ y ∉ U, u y = 0 ∧ g y = 0) →
      (∀ w G, H01 (V ∩ U) w G → (∫ y in V ∩ U, dot (g y) (G y)) = 0) →
      ∀ᵐ x ∂volume, ∀ a b R : ℝ, 0 < a → a ≤ b → b < R → ball x R ⊆ V → ball x a ⊆ U →
        euclideanNorm (g x) ≤ C * (a⁻¹ * scalarRms volume (ball x b) u) := by
  obtain ⟨C,hC,h⟩ := harmonic_caccioppoli (d := d)
  refine ⟨C,hC,fun A B hA hb hB hBb f G hf h0 hh => ?_⟩
  filter_upwards [interior_gradient_mean hf.h1 hh] with x hx
  intro a b R ha hab hbR hR hi
  have hs : ball x a ⊆ B ∩ A :=
    subset_inter (fun _ hy => hR (lt_of_lt_of_le hy (hab.trans hbR.le))) hi
  have hs' : ball x (a/2) ⊆ B ∩ A := fun _ hy => hs (lt_trans hy (half_lt_self ha))
  have hw := hf.h1.mono (subset_univ (ball x a))
  have hp : euclideanNorm (G x) ≤ vectorRms volume (ball x (a/2)) G :=
    Real.sqrt_le_sqrt (hx _ (half_pos ha) hs')
  have hm : scalarRms volume (ball x a) f ≤ scalarRms volume (ball x b) f :=
    Real.sqrt_le_sqrt (boundary_square_mean hA hb hB hBb hf h0 hh ha hab hbR hR)
  exact (hp.trans (h x a ha f G hw (div_zero hw hh hs))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hC.le)

end QSH.Dirichlet
