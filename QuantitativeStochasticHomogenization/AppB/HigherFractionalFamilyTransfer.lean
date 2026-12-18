import QuantitativeStochasticHomogenization.AppB.HigherFractionalMultiplier
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzSobolev

/-!
# Localizing entire higher fractional Sobolev families

Each term in the usual Leibniz formula is a smooth signed multiplier of a
weak derivative. Applying the scalar transfer estimate to every term and
summing gives the B.3 bound for the zero-extended localized family.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open SteinLipschitz Wkp

variable {d : ℕ}

/-- The triangle inequality in the finite-p seminorm also holds for inputs
specified by restricted-measure representatives. -/
theorem fractionalSeminormOn_sum_le_ae {α p : ℝ} (hp : 1 ≤ p) (W : Set (Vec d))
    {ι : Type*} [Fintype ι] (f : ι → Vec d → ℝ)
    (hf : ∀ i, AEMeasurable (f i) (volume.restrict W)) :
    fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => ∑ i, f i x) ≤
      ∑ i, fractionalSeminormOn α (ENNReal.ofReal p) W (f i) := by
  classical
  let F := fun i => (hf i).mk (f i)
  have hF (i : ι) : Measurable (F i) := (hf i).measurable_mk
  have he (i : ι) : f i =ᵐ[volume.restrict W] F i := (hf i).ae_eq_mk
  have he' : (fun x => ∑ i, f i x) =ᵐ[volume.restrict W] fun x => ∑ i, F i x := by
    filter_upwards [ae_all_iff.2 he] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [fractionalSeminormOn_congr_restrict he' α (ENNReal.ofReal p)]
  refine (fractionalSeminormOn_sum_le hp W Finset.univ F hF).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ =>
    (fractionalSeminormOn_congr_restrict (he i) α (ENNReal.ofReal p)).symm

/-- The Leibniz family is measurable if its original family is measurable. -/
theorem measurable_leibnizFamily {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {g : List (Fin d) → Vec d → ℝ} (hg : ∀ l, Measurable (g l)) (l : List (Fin d)) :
    Measurable (leibnizFamily g χ l) := by
  unfold leibnizFamily
  generalize listSplits l = L
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((hg a.1).mul (contDiff_listDerivative hχ a.2).continuous.measurable).add ih

/-- A common bound on all derivative components gives a bound for the
localized family's full higher fractional norm, including transfer to the
special domain of a chart. -/
theorem exists_fractionalFamilyTransfer_bound (hd : 0 < d) (m : ℕ)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U W V : Set (Vec d)} (hU : IsOpen U) (hW : IsOpen W) (hV : IsOpen V)
    (hEq : U ∩ V = W ∩ V)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V) :
    ∃ C : ℝ≥0, ∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
      ∀ R : ℝ≥0∞, R ≠ ⊤ → wkpNorm U (ENNReal.ofReal p) m g ≤ R →
      (∀ l : List (Fin d), l.length ≤ m →
        fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤ R) →
      IsWkαp W (ENNReal.ofReal p) m α (U.indicator (fun x => u x*χ x))
        (fun l => U.indicator (leibnizFamily g χ l)) ∧
      fractionalSobolevNormOn m α (ENNReal.ofReal p) W
        (fun l => U.indicator (leibnizFamily g χ l)) ≤ C*R := by
  classical
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨C₀,hC₀,hI⟩ := exists_norm_mul_bound (k := m) hq hχ hχc
  have htop : ∀ w : Fin m → Fin d, ∃ Cw : ℝ≥0,
      ∀ u g, IsWkp U q m u g → ∀ R : ℝ≥0∞, wkpNorm U q m g ≤ R →
      (∀ l : List (Fin d), l.length ≤ m → fractionalSeminormOn α q U (g l) ≤ R) →
      fractionalSeminormOn α q W (U.indicator (leibnizFamily g χ (List.ofFn w))) ≤ Cw*R := by
    intro w
    let S := listSplits (List.ofFn w)
    let ψ : Fin S.length → Vec d → ℝ := fun i => listDerivative (S.get i).2 χ
    have hψ (i : Fin S.length) := listDerivative_smooth hχ hχc (S.get i).2
    choose D hD using fun i : Fin S.length =>
      exists_fractionalSmoothMultiplier_transfer_bound hd hα hα1 hp
        hU.measurableSet hW.measurableSet hV.measurableSet hEq
        (hψ i).1 (hψ i).2.1 ((hψ i).2.2.trans hχV)
    refine ⟨2*∑ i,D i,fun u g hu R hR hfrac => ?_⟩
    let F : Fin S.length → Vec d → ℝ := fun i =>
      U.indicator (fun x => g (S.get i).1 x*ψ i x)
    have hl (i : Fin S.length) : (S.get i).1.length ≤ m := by
      have hi : S.get i ∈ listSplits (List.ofFn w) := List.get_mem _ _
      simpa using length_le_of_mem_listSplits hi
    have hFm (i : Fin S.length) : AEMeasurable (F i) (volume.restrict W) := by
      have hm : AEMeasurable (U.indicator (g (S.get i).1)) volume :=
        ((memLp_indicator_iff_restrict hU.measurableSet).2 (hu.memLp _ (hl i))).aemeasurable
      have he : F i = fun x => U.indicator (g (S.get i).1) x*ψ i x := by
        funext x
        by_cases hx : x ∈ U <;> simp [F,hx]
      rw [he]
      exact (hm.mul (hψ i).1.continuous.measurable.aemeasurable).mono_measure Measure.restrict_le_self
    have he : U.indicator (leibnizFamily g χ (List.ofFn w)) = fun x => ∑ i,F i x := by
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        simp only [F,indicator_of_mem hx,leibnizFamily,ψ]
        rw [← List.sum_ofFn]
        congr 1
        exact (List.ofFn_getElem_eq_map S (fun s => g s.1 x*listDerivative s.2 χ x)).symm
      · simp [F,hx]
    rw [he]
    refine (fractionalSeminormOn_sum_le_ae hp.le W F hFm).trans ?_
    calc
      _ ≤ ∑ i : Fin S.length, (D i : ℝ≥0∞)*(R+R) := by
        refine Finset.sum_le_sum fun i _ => (hD i (g (S.get i).1) (hu.memLp _ (hl i))).trans ?_
        exact mul_le_mul_right (add_le_add (hfrac _ (hl i))
          ((eLpNorm_family_le_wkpNorm g (hl i)).trans hR)) _
      _ = _ := by
        push_cast
        rw [← Finset.sum_mul,two_mul]
        ring
  choose D hD using htop
  let C' : ℝ≥0∞ := ENNReal.ofReal C₀ + ∑ w, (D w : ℝ≥0∞)
  have hC' : C' ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top⟩
  refine ⟨C'.toNNReal,fun u g hu R hR hRb hfrac => ?_⟩
  have hI' := transfer hU.measurableSet hW.measurableSet hV hχc.isCompact hχV hEq hq
    (mul_family hu hχ hχc) (fun l _ x hx => leibniz_zero_off_support (g := g) hχ hχc l hx)
  refine ⟨⟨hI'.1,fun w => (hD w u g hu R hRb hfrac).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hR.lt_top)⟩,?_⟩
  rw [ENNReal.coe_toNNReal hC']
  unfold fractionalSobolevNormOn
  calc _ ≤ ENNReal.ofReal C₀*R + ∑ w,(D w : ℝ≥0∞)*R :=
      add_le_add ((hI'.2.trans (hI U u g hu)).trans (mul_le_mul_right hRb _))
        (Finset.sum_le_sum fun w _ => hD w u g hu R hRb hfrac)
    _ = _ := by rw [← Finset.sum_mul,← add_mul]

end QSH
