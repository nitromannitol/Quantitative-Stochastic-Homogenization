import QuantitativeStochasticHomogenization.AppE.LemmaE8Bounds

/-!
# Appendix E: Lemma E.8, Step 1 — bounds on `u_δ` on the region of (E.28), uniformly in `δ`

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30671-30672 ("by Lemma E.4 and Proposition
E.3 the norm of u_δ in the spaces indicated in (E.28) is uniformly bounded in δ"), for the
`C^{0,β}_par` space of (E.28) on `((0, ∞) × ℝ^d) \ ((0, ε²) × B_ε)` (pole at `0`), intersected
with `{|x| ⩽ R₀}` (`δ ⩽ 1/(R₀ + 3)`); the constant does not depend on `R₀` or `δ`.

* `uDelta_region_bounds`: sup and parabolic Hölder bounds of the continuous representative
  `HolderRep.holderRep u_δ` on `regionE8 ε R₀`. Points with `t ⩾ ε²` use Proposition E.3 with the
  datum cut off in time (`uDelta_E3_bound`) and the mean `L²` bound of (E.35)
  (`uDelta_mean_sq_le`); points with `|x| ⩾ ε` use Proposition E.3 with the datum `γ_δ`, which
  vanishes near `x` (`uDelta_E3_bound_far`), down to `t = 0`, and the weighted slices of (E.35)
  away from the pole (`slice_lintegral_le_far`). The two are combined by
  `holderRep_bounds_of_cylinders`.

Lemma E.4 is not needed: the energy bound uniform in `δ` comes from the first term of (E.35)
(`uDelta_energy_le`, `uDelta_energy_le_far`), and the bounds here from Proposition E.3.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- The hypotheses on `u_δ` used below: it solves (E.34) on `B_{1/δ}` (pole `0`), with
`H¹₀` slices, initial value `γ_δ`, and (E.35) with constant `C` and exponent `α`. -/
def IsUDelta (Λ α C : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : CoefficientField d Λ)
    (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)) : Prop :=
  IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) ∧
  (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) ∧
  (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))), u.toFun (x, 0) = gammaDelta hδ x) ∧
  ∀ t : ℝ, 0 < t →
    eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
      eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
        (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
    ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))

/-- The region of (E.28) at the pole `0`, cut at `|x| ⩽ R₀`:
`{|x| ⩽ R₀, t > 0, |x| ⩾ ε or t ⩾ ε²}`. -/
def regionE8 (ε R₀ : ℝ) : Set (Vec d × ℝ) :=
  {z | euclideanNorm z.1 ≤ R₀ ∧ 0 < z.2 ∧ (ε ≤ euclideanNorm z.1 ∨ ε ^ 2 ≤ z.2)}

/-- `m ⩽ Y` from `m² ⩽ Y²`-type data: `m ⩽ X^{1/2}` when `m² ⩽ X`. -/
theorem le_rpow_half_of_sq_le {m X : ℝ≥0∞} (h : m ^ 2 ≤ X) : m ≤ X ^ (((2 : ℕ) : ℝ)⁻¹) :=
  calc m = (m ^ 2) ^ (((2 : ℕ) : ℝ)⁻¹) := (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
    _ ≤ X ^ (((2 : ℕ) : ℝ)⁻¹) := ENNReal.rpow_le_rpow h (by positivity)

/-- **From the inequality of Proposition E.3 to the cylinder data** of
`holderRep_bounds_of_cylinders`. -/
theorem cyl_of_E3 {u : Vec d × ℝ → ℝ} {W : Set (Vec d × ℝ)} {B : ℝ≥0∞} (hB : B ≠ ⊤) {β r : ℝ}
    (hr : 0 < r)
    (h : essSupNorm W u + ENNReal.ofReal (r ^ β) * essParabolicHolderSeminorm β W u ≤ B) :
    essSupNorm W u ≤ ENNReal.ofReal B.toReal ∧
      essParabolicHolderSeminorm β W u ≤ ENNReal.ofReal (B / ENNReal.ofReal (r ^ β)).toReal := by
  have hrβ0 : ENNReal.ofReal (r ^ β) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr β)).ne'
  rw [ENNReal.ofReal_toReal hB, ENNReal.ofReal_toReal (ENNReal.div_ne_top hB hrβ0)]
  refine ⟨le_self_add.trans h, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hrβ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact le_add_self.trans h

/-- **The bounds on the region of (E.28), uniformly in `δ`** (AKM.txt 30671-30672). -/
theorem uDelta_region_bounds {Λ γ₃ CE : ℝ} (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ M : ℝ, ∀ R₀ : ℝ, 0 ≤ R₀ → ∀ δ (hδ : 0 < δ), δ ≤ ε / 2 → δ ≤ 1 / (R₀ + 3) →
      ∀ (a : CoefficientField d Λ) (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
      IsUDelta Λ α C hδ a u →
      ∀ z ∈ regionE8 (d := d) ε R₀, ∀ w ∈ regionE8 (d := d) ε R₀,
        |HolderRep.holderRep u.toFun z| ≤ M ∧
          |HolderRep.holderRep u.toFun z - HolderRep.holderRep u.toFun w| ≤
            M * parabolicDist z w ^ min γ₃ 1 := by
  set β := min γ₃ 1 with hβdef
  have hβ : 0 < β := lt_min hγ₃ one_pos
  set r : ℝ := min (1 / 4) (ε / 4) with hrdef
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hrε : r ≤ ε / 4 := min_le_right _ _
  have hr2 : r ^ 2 ≤ ε ^ 2 / 16 := by
    have h := pow_le_pow_left₀ hr.le hrε 2
    nlinarith
  have hvol0 : volume (ball (0 : Vec d) (2 * r)) ≠ 0 := volume_ball_ne_zero' (by positivity)
  -- the constant of the upper part
  set s : ℝ := ε ^ 2 / 2 with hsdef
  have hs : 0 < s := by positivity
  set Bup : ℝ≥0∞ := ENNReal.ofReal CE *
    (ENNReal.ofReal ((C * 2) ^ 2 * s ^ (-(d : ℝ) / 2)) / volume (ball (0 : Vec d) (2 * r))) ^
      (((2 : ℕ) : ℝ)⁻¹) with hBup
  -- the constant of the part away from the pole
  set m : ℝ := min 1 ((α * (ε / 2) ^ 2 / 8) ^ d / d.factorial * 2 ^ (-(d : ℝ) / 2)) with hmdef
  set Bfar : ℝ≥0∞ := ENNReal.ofReal CE *
    (ENNReal.ofReal ((C * 2) ^ 2 / m) / volume (ball (0 : Vec d) (2 * r))) ^
      (((2 : ℕ) : ℝ)⁻¹) with hBfar
  have hfin : ∀ X : ℝ, ENNReal.ofReal CE *
      (ENNReal.ofReal X / volume (ball (0 : Vec d) (2 * r))) ^ (((2 : ℕ) : ℝ)⁻¹) ≠ ⊤ :=
    fun X => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.div_ne_top ENNReal.ofReal_ne_top hvol0))
  set B : ℝ≥0∞ := max Bup Bfar with hBdef
  have hB : B ≠ ⊤ := max_ne_top (hfin _) (hfin _)
  set Bre : ℝ := B.toReal
  set Bre' : ℝ := (B / ENNReal.ofReal (r ^ β)).toReal
  refine ⟨max Bre (max Bre' (2 * Bre * (2 / r) ^ β)), ?_⟩
  intro R₀ hR₀ δ hδ hδε hδR a u hU
  obtain ⟨hu, hH01, hinit, hE⟩ := hU
  have hR3 : (0 : ℝ) < R₀ + 3 := by linarith
  have hRδ : R₀ + 3 ≤ 1 / δ := (le_one_div hR3 hδ).2 hδR
  have hδ1 : δ < 1 := by
    have h3 : (3 : ℝ) ≤ 1 / δ := by linarith
    rw [le_div_iff₀ hδ] at h3
    linarith
  refine fun z₀ hz₀ w₀ hw₀ => (fun h => ⟨h.1.trans (le_max_left _ _), h.2⟩)
    (holderRep_bounds_of_cylinders (V := regionE8 (d := d) ε R₀) (u := u.toFun) (B := Bre)
      (B' := Bre') hβ hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ z₀ hz₀ w₀ hw₀)
  intro z hz
  obtain ⟨hzR, hzt, hzreg⟩ := hz
  set x := z.1
  set t' := z.2 + r ^ 2 / 2 with ht'
  set D := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t' + 4 * r ^ 2) with hD
  set W := backwardCylinder x t' r ∩ D with hW
  have hball : ball x (2 * r) ⊆ ball (0 : Vec d) (1 / δ) := fun y hy => by
    have hy' : euclideanNorm (y - x) < 2 * r := hy
    show euclideanNorm (y - 0) < 1 / δ
    rw [sub_zero]
    have h := euclideanNorm_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith
  have hxc : x ∈ ball x r := by
    show euclideanNorm (x - x) < r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using hr
  have hx : x ∈ ball (0 : Vec d) (1 / δ) := hball (by
    show euclideanNorm (x - x) < 2 * r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using (by positivity : (0 : ℝ) < 2 * r))
  have hWo : IsOpen W :=
    ((isOpen_ball' x r).prod isOpen_Ioo).inter ((isOpen_ball' 0 _).prod isOpen_Ioo)
  have hzW : z ∈ W := ⟨⟨hxc, by simp only [ht']; nlinarith, by simp only [ht']; nlinarith⟩,
    hx, hzt, by simp only [ht']; nlinarith⟩
  have hWD : W ⊆ D := inter_subset_right
  have hWt : volume W ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hWD)
    rw [hD, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top (volume_ball_zero_lt_top _).ne ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWt
  have hWsub : W ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
    hWD.trans (prod_mono subset_rfl fun τ hτ => mem_Ici.2 hτ.1.le)
  have hWi : IntegrableOn u.toFun W :=
    (u.memL2.mono_measure (Measure.restrict_mono hWsub le_rfl)).integrable one_le_two
  have hnear : ∀ w ∈ regionE8 (d := d) ε R₀, parabolicDist z w < r / 2 → w ∈ W := by
    intro w hw hρ
    obtain ⟨hwR, hwt, -⟩ := hw
    have hxw : euclideanNorm (z.1 - w.1) < r / 2 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρ
    have ht : Real.sqrt |z.2 - w.2| < r / 2 :=
      lt_of_le_of_lt (le_add_of_nonneg_left
        (Real.sqrt_nonneg _ : 0 ≤ euclideanNorm (z.1 - w.1))) hρ
    rw [Real.sqrt_lt' (by positivity), abs_lt] at ht
    have hw1 : euclideanNorm (w.1 - x) < r := by
      rw [HolderRep.euclideanNorm_sub_comm]; linarith
    refine ⟨⟨hw1, ?_, ?_⟩, hball (show euclideanNorm (w.1 - x) < 2 * r by linarith), hwt, ?_⟩
    · simp only [ht']; nlinarith [ht.2]
    · simp only [ht']; nlinarith [ht.1]
    · simp only [ht']; nlinarith [ht.1]
  -- the cylinder `Q_{2r} ∩ D` is a product
  have hV2 : backwardCylinder x t' (2 * r) ∩ D =
      ball x (2 * r) ×ˢ Ioo (max (t' - (2 * r) ^ 2) 0) t' := by
    ext ⟨y, τ⟩
    simp only [hD, backwardCylinder, mem_inter_iff, mem_prod, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨hy, h1, h2⟩, -, h3, -⟩
      exact ⟨hy, ⟨h1, h3⟩, h2⟩
    · rintro ⟨hy, ⟨h1, h3⟩, h2⟩
      exact ⟨⟨hy, h1, h2⟩, hball hy, h3, by nlinarith⟩
  have hS0 : volume (ball x (2 * r)) ≠ 0 := by
    rw [volume_ball_center x (by positivity)]; exact hvol0
  have hSt : volume (ball x (2 * r)) ≠ ⊤ := by
    rw [volume_ball_center x (by positivity)]; exact (volume_ball_zero_lt_top _).ne
  have hab : max (t' - (2 * r) ^ 2) 0 < t' := max_lt (by nlinarith) (by simp only [ht']; positivity)
  have hm2 : AEStronglyMeasurable u.toFun
      (volume.restrict (ball x (2 * r) ×ˢ Ioo (max (t' - (2 * r) ^ 2) 0) t')) :=
    u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (prod_mono hball fun τ hτ => mem_Ici.2 ((le_max_right _ _).trans hτ.1.le)) le_rfl)
  -- the bound of Proposition E.3 at `z`, in each case
  have hE3z : essSupNorm W u.toFun + ENNReal.ofReal (r ^ β) *
      essParabolicHolderSeminorm β W u.toFun ≤ B := by
    rcases hzreg with hfar | hup
    · -- away from the pole: datum `γ_δ`, down to `t = 0`
      have hxδ : δ + 2 * r ≤ euclideanNorm x := by linarith
      have hb := uDelta_E3_bound_far hC δ hδ hδ1 a u hu hH01 hinit x hx t' r hr (by
        have : (1 : ℝ) ≤ 1 / δ := by linarith
        linarith) (by simp only [ht']; positivity) hxδ
      rw [hV2] at hb
      have hsl : ∀ τ ∈ Ioo (max (t' - (2 * r) ^ 2) 0) t',
          ∫⁻ y in ball x (2 * r), ENNReal.ofReal (u.toFun (y, τ) ^ 2) ≤
            ENNReal.ofReal ((C * 2) ^ 2 / m) := by
        intro τ hτ
        have hτ0 : 0 < τ := lt_of_le_of_lt (le_max_right _ _) hτ.1
        refine slice_lintegral_le_far hα hτ0 (by positivity : 0 < ε / 2) (fun y hy => ?_)
          (isOpen_ball' x _).measurableSet
          ((eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans
            (le_add_self.trans (hE τ hτ0)))
        have hy' : euclideanNorm (y - x) < 2 * r := hy
        have h := euclideanNorm_add_le y (x - y)
        rw [add_sub_cancel, HolderRep.euclideanNorm_sub_comm] at h
        linarith
      have hmean := mean_sq_le_of_slices hab hm2 hS0 hSt hsl
      rw [volume_ball_center x (by positivity)] at hmean
      exact hb.trans ((mul_le_mul_of_nonneg_left (le_rpow_half_of_sq_le hmean) zero_le).trans
        (le_max_right _ _))
    · -- after the time `ε²`: datum cut off in time
      have hst : s ≤ t' - 4 * r ^ 2 := by simp only [hsdef, ht']; linarith
      have hb := uDelta_E3_bound hC δ hδ hδ1 a u hu hH01 hinit s hs x hx t' r hr (by
        have : (1 : ℝ) ≤ 1 / δ := by linarith
        linarith) hst
      rw [hV2] at hb
      have hmax : max (t' - (2 * r) ^ 2) 0 = t' - (2 * r) ^ 2 :=
        max_eq_left (by simp only [ht']; linarith)
      have hmean := uDelta_mean_sq_le hα.le hE hball hS0 hSt hs
        (a := max (t' - (2 * r) ^ 2) 0) (b := t') (by rw [hmax]; exact hst.trans_eq (by ring)) hab
      rw [volume_ball_center x (by positivity)] at hmean
      exact hb.trans ((mul_le_mul_of_nonneg_left (le_rpow_half_of_sq_le hmean) zero_le).trans
        (le_max_left _ _))
  obtain ⟨hs1, hs2⟩ := cyl_of_E3 hB hr hE3z
  exact ⟨W, hWo, hzW, hWi, hs1, hs2, hnear⟩

end E8

end QSH
