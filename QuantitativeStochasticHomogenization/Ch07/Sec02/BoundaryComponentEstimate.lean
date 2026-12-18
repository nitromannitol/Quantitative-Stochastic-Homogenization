import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryComponentGeometry
import QuantitativeStochasticHomogenization.Ch07.Sec02.RelativeDoubling
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Boundary Lipschitz estimates on the auxiliary open set of Lemma 7.15

The transfer is deterministic. For small radii the open set coincides locally
with one component. Between this radius and a fixed bound for the diameter,
use the uniform lower volume bound. At the largest radii the homogeneous
solution with zero boundary values vanishes.
-/

open MeasureTheory Set
open scoped NNReal

namespace QSH.BoundaryComponents

open UtildeDomain

variable {d : ℕ} {γ : ℝ≥0} {V : Set (Vec d)}

private theorem nested {z : Vec d} {t R : ℝ} (h : t ≤ R) : ball z t ⊆ ball z R :=
  fun _ hx => lt_of_lt_of_le hx h

private theorem contains_closure (hv : V ⊆ ball 0 1) {z : Vec d} (hz : z ∈ frontier V)
    {R : ℝ} (hr : 3 ≤ R) : closure V ⊆ ball z R := by
  have hc : closure V ⊆ {x | euclideanNorm (x - 0) ≤ 1} :=
    closure_minimal (fun x hx => show euclideanNorm (x - 0) ≤ 1 from (hv hx).le)
      (isClosed_le (euclideanNorm_continuous.comp (continuous_id.sub continuous_const))
        continuous_const)
  have h1 : euclideanNorm (0 - z) ≤ 1 := by
    rw [euclideanNorm_sub_comm]
    exact hc (frontier_subset_closure hz)
  intro x hx
  exact (euclideanNorm_sub_le_sub_add x z 0).trans_lt
    ((add_le_add (hc hx) h1).trans_lt (by linarith))

private theorem rms_zero {u : Vec d → ℝ} (hu : u =ᵐ[volume.restrict V] 0) (B : Set (Vec d)) :
    scalarRms volume (B ∩ V) u = 0 := by
  have hz : u =ᵐ[volume.restrict (B ∩ V)] 0 :=
    hu.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
  have hi : (∫ x in B ∩ V, u x ^ 2) = 0 := by
    rw [show (0 : ℝ) = ∫ _x in B ∩ V, (0 : ℝ) by simp]
    refine integral_congr_ae ?_
    filter_upwards [hz] with x hx
    simp [hx]
  simp [scalarRms, setAverage_eq, hi]

/-- A deterministic bound for radii bounded below by δ and above by 3. -/
private theorem intermediate (hV : IsCkAlphaOpenSet 1 γ V) (hb : Bornology.IsBounded V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ frontier V, ∀ t R : ℝ, δ ≤ t → t ≤ R → R ≤ 3 →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball z R ∩ V)) →
        1 / t * scalarRms volume (ball z t ∩ V) u ≤
          M / R * scalarRms volume (ball z R ∩ V) u := by
  obtain ⟨c, hc, _, hd⟩ := exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet
    (isCkAlphaOpenSet_zero_one_of_one hV) hb hδ
  let b := c * volume.real (ball (0 : Vec d) δ)
  have hb0 : 0 < b := mul_pos hc (volume_real_ball_pos _ hδ)
  let K := volume.real V / b
  have hk : 0 ≤ K := div_nonneg measureReal_nonneg hb0.le
  refine ⟨1 + 3 * Real.sqrt K / δ, by positivity, fun z hz t R ht htr hr u hu => ?_⟩
  have ht0 := hδ.trans_le ht
  have hr0 := ht0.trans_le htr
  have hl : b ≤ volume.real (ball z t ∩ V) := by
    have h := hd z (frontier_subset_closure hz) t ht0
    rw [min_eq_right ht, volume_real_ball_eq_unit z hδ] at h
    unfold b
    rwa [volume_real_ball_eq_unit 0 hδ]
  have hne : volume (ball z t ∩ V) ≠ 0 := by
    intro heq
    have := hb0.trans_le hl
    simp [measureReal_def, heq] at this
  have hvol : volume.real (ball z R ∩ V) ≤ K * volume.real (ball z t ∩ V) := by
    refine (measureReal_mono inter_subset_right hb.measure_lt_top.ne).trans ?_
    calc
      volume.real V = K * b := (div_mul_cancel₀ _ hb0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hk
  have hcomp := scalarRms_le_sqrt_mul_of_subset (g := u)
    (inter_subset_inter_left V (nested htr)) hne
    (ne_top_of_le_ne_top hb.measure_lt_top.ne (measure_mono inter_subset_right)) hvol hk
    hu.integrable_sq
  refine (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 1 / t)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (scalarRms_nonneg _ _)
  calc
    1 / t * Real.sqrt K ≤ 1 / δ * Real.sqrt K :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ ht) (Real.sqrt_nonneg _)
    _ ≤ (1 + 3 * Real.sqrt K / δ) / R := by
      apply (le_div_iff₀ hr0).mpr
      refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 / δ * Real.sqrt K)).trans ?_
      linarith [show 1 / δ * Real.sqrt K * 3 = 3 * Real.sqrt K / δ by ring]

/-- Transfer a common threshold to the union of all components. The constant
is independent of the field and of the choice of threshold. -/
theorem estimate [NeZero d] (hV : IsCkAlphaOpenSet 1 γ V) (hsub : V ⊆ ball 0 1)
    (hf : (components V).Finite) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, C ≤ D ∧ ∀ {Λ : ℝ} {a : Vec d → Mat d}, IsSymmetricEllipticField Λ a →
      ∀ ρ : Vec d → ℝ, (∀ W ∈ components V, BoundaryLipschitzEstimateAbove a W ρ C) →
        BoundaryLipschitzEstimateAbove a V ρ D := by
  have hb := (isBounded_ball (0 : Vec d) 1).subset hsub
  obtain ⟨δ, hδ, hpatch⟩ := uniform_patch (chart_form hV) hb hf
  obtain ⟨M, hM, hmid⟩ := intermediate hV hb hδ
  let D := max C (max M (C * M))
  have hD : C ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro Λ a ha ρ h z hz R _ u g hu hv hdiv r hr hρ hrR
  have hr0 := hr.trans_le hrR
  by_cases hlarge : 3 ≤ R
  · have hzero := zero_on_large_ball (chart_form hV) hb hf (isOpen_ball z R)
      (contains_closure hsub hz hlarge) ha hu hv hdiv
    rw [rms_zero hzero, rms_zero hzero, mul_zero, mul_zero]
  have hloc (t : ℝ) (hrt : r ≤ t) (htR : t ≤ R) (htδ : t ≤ δ) :
      1 / r * scalarRms volume (ball z r ∩ V) u ≤
        C / t * scalarRms volume (ball z t ∩ V) u := by
    obtain ⟨W, hw, hzW, hp⟩ := hpatch z hz
    have eq (q : ℝ) (hq : q ≤ δ) : ball z q ∩ V = ball z q ∩ W := by
      ext x
      exact and_congr_right fun hx => agrees_on_patch hw (hp (nested hq hx))
    have hs : ball z t ∩ W ⊆ ball z R ∩ V :=
      inter_subset_inter (nested htR) (component_subset hw)
    rw [eq r (hrt.trans htδ), eq t htδ]
    exact h W hw z hzW t (hρ.trans hrt) u g (hu.mono hs)
      (restrict_trace hw (isOpen_ball z t) (nested htR) ((nested htδ).trans hp) hv)
      (hdiv.mono' hs) r hr hρ hrt
  have liftC {A : ℝ} (hA : A ≤ D) :
      A / R * scalarRms volume (ball z R ∩ V) u ≤ D / R * scalarRms volume (ball z R ∩ V) u :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hr0.le) (scalarRms_nonneg _ _)
  rcases le_total R δ with hR | hR
  · exact (hloc R hrR le_rfl hR).trans (liftC hD)
  rcases le_total δ r with hδr | hrδ
  · exact (hmid z hz r R hδr hrR (le_of_not_ge hlarge) u hu.1).trans
      (liftC ((le_max_left _ _).trans (le_max_right _ _)))
  refine (hloc δ hrδ hR le_rfl).trans ?_
  have he := mul_le_mul_of_nonneg_left (hmid z hz δ R le_rfl hR (le_of_not_ge hlarge) u hu.1) hC.le
  rw [← mul_assoc, ← mul_div_assoc, mul_one, ← mul_assoc, ← mul_div_assoc] at he
  exact he.trans (liftC ((le_max_right _ _).trans (le_max_right _ _)))

end QSH.BoundaryComponents
