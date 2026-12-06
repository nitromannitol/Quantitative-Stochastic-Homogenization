import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicMultipliers
import QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer

/-!
# Lemma 10.8: the divergence of a compactly supported skew field is solenoidal

If `Y_ij = -Y_ji` are `H¹` functions of the cell `□_R` vanishing outside a compact subset `K` of the
open cell, then the field `σ_i = ∑_j ∂_j Y_ij` lies in `L²_sol,0(□_R)`. Replacing a test function by
its product with a cutoff equal to one near `K`, the pairing is computed on the Fourier side, where it
vanishes because the skew coefficients `Ŷ_ij(k)` annihilate the symmetric form `ξ ⊗ ξ`.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Skew coefficients annihilate the symmetric quadratic form `a ⊗ a`. -/
private theorem sum_mul_mul_eq_zero_of_antisymm (a : Fin d → ℂ) (Y : Fin d → Fin d → ℂ)
    (hY : ∀ i j, Y i j = -Y j i) : ∑ i, ∑ j, a i * a j * Y i j = 0 := by
  have h : ∑ i, ∑ j, a i * a j * Y i j = -∑ i, ∑ j, a i * a j * Y i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hY j i]
    ring
  linear_combination h / 2

/-- The weak gradient of an `H¹` function vanishing outside a compact set vanishes almost
everywhere outside that set. -/
private theorem ae_weakGradient_eq_zero_off {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (cube (0 : Vec d) R) u g) {K : Set (Vec d)} (hK : IsCompact K)
    (hsupp : ∀ x, x ∉ K → u x = 0) (l : Fin d) :
    ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)), x ∉ K → g x l = 0 := by
  have hQo := isOpen_cube_zero (d := d) R
  have hV : IsOpen (cube (0 : Vec d) R \ K) := hQo.sdiff hK.isClosed
  have hGV : HasWeakGradient (cube (0 : Vec d) R \ K) u g :=
    hasWeakGradient_mono Set.sdiff_subset hu.2.2
  have h0 := TwoScale.ae_gradient_eq_of_ae_eq hV hGV (φ := fun _ => (0 : ℝ)) contDiff_const
    ((ae_restrict_iff' hV.measurableSet).2
      (Eventually.of_forall fun x hx => (hsupp x hx.2).symm))
  have h1 := (ae_restrict_iff' hV.measurableSet).1 h0
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hQo.measurableSet] with x hx hxQ hxK
  have := hx ⟨hxQ, hxK⟩
  rw [← this]
  simp [gradient, coordinateDerivative]

/-- The Fourier coefficients of a function and of its negative. -/
private theorem cellCoeff_neg_of_eq_neg {R : ℝ} {f f' : Vec d → ℝ} (h : ∀ x, f x = -f' x)
    (k : Fin d → ℤ) :
    cellCoeff R (fun x => (f x : ℂ)) k = -cellCoeff R (fun x => (f' x : ℂ)) k := by
  unfold cellCoeff
  simp only [h, Complex.ofReal_neg, mul_neg, average_eq, integral_neg, smul_neg]

/-- The pairing of a skew-symmetric family of weak gradients with an `H¹` function supported in a
compact subset of the cell vanishes. -/
private theorem sum_integral_mul_skew_eq_zero {R : ℝ} (hR : 0 < R)
    {Ψ : Vec d → ℝ} {gΨ : Vec d → Vec d} (hΨ : H1 (cube (0 : Vec d) R) Ψ gΨ)
    {K' : Set (Vec d)} (hK' : IsCompact K') (hK'Q : K' ⊆ cube (0 : Vec d) R)
    (hΨs : ∀ x, x ∉ K' → Ψ x = 0)
    {Y : Fin d → Fin d → Vec d → ℝ} {G : Fin d → Fin d → Vec d → Vec d} {K : Set (Vec d)}
    (hK : IsCompact K) (hKQ : K ⊆ cube (0 : Vec d) R)
    (hY : ∀ i j, H1 (cube (0 : Vec d) R) (Y i j) (G i j))
    (hsupp : ∀ i j x, x ∉ K → Y i j x = 0) (hskew : ∀ i j x, Y i j x = -Y j i x) :
    ∑ i, ∑ j, ∫ x in cube (0 : Vec d) R, G i j x j * gΨ x i = 0 := by
  have hP : ∀ i j, HasSum (fun k : Fin d → ℤ => conj (cellCoeff R (fun x => (gΨ x i : ℂ)) k) *
        cellCoeff R (fun x => (G i j x j : ℂ)) k)
      (⨍ x in cube (0 : Vec d) R, conj (gΨ x i : ℂ) * (G i j x j : ℂ)) := fun i j =>
    cellCoeff_parseval hR (hΨ.2.1.eval i).ofReal ((hY i j).2.1.eval j).ofReal
  have hsum : HasSum (fun k : Fin d → ℤ => ∑ i, ∑ j,
        conj (cellCoeff R (fun x => (gΨ x i : ℂ)) k) * cellCoeff R (fun x => (G i j x j : ℂ)) k)
      (∑ i, ∑ j, ⨍ x in cube (0 : Vec d) R, conj (gΨ x i : ℂ) * (G i j x j : ℂ)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => hP i j
  have hz : ∀ k : Fin d → ℤ, ∑ i, ∑ j,
      conj (cellCoeff R (fun x => (gΨ x i : ℂ)) k) * cellCoeff R (fun x => (G i j x j : ℂ)) k
        = 0 := by
    intro k
    obtain ⟨t, ht⟩ : ∃ t : Fin d → ℂ, ∀ l, t l = ((cellFreq R k l : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
    have hct : ∀ l, conj (t l) = t l := fun l => by rw [ht, Complex.conj_ofReal]
    have hc : ∀ l : Fin d, (2 * Real.pi * Complex.I * (k l : ℂ) / R : ℂ) = Complex.I * t l :=
      fun l => by
        rw [ht]
        unfold cellFreq
        push_cast
        ring
    have e1 : ∀ i, cellCoeff R (fun x => (gΨ x i : ℂ)) k =
        Complex.I * t i * cellCoeff R (fun x => (Ψ x : ℂ)) k := fun i => by
      rw [cellCoeff_weakGradient hΨ hK' hK'Q hΨs i k, hc]
    have e2 : ∀ i j, cellCoeff R (fun x => (G i j x j : ℂ)) k =
        Complex.I * t j * cellCoeff R (fun x => (Y i j x : ℂ)) k := fun i j => by
      rw [cellCoeff_weakGradient (hY i j) hK hKQ (hsupp i j) j k, hc]
    have e3 : ∀ i j, cellCoeff R (fun x => (Y i j x : ℂ)) k =
        -cellCoeff R (fun x => (Y j i x : ℂ)) k := fun i j =>
      cellCoeff_neg_of_eq_neg (hskew i j) k
    have e4 : ∀ i j, conj (cellCoeff R (fun x => (gΨ x i : ℂ)) k) *
        cellCoeff R (fun x => (G i j x j : ℂ)) k =
        conj (cellCoeff R (fun x => (Ψ x : ℂ)) k) *
          (t i * t j * cellCoeff R (fun x => (Y i j x : ℂ)) k) := fun i j => by
      rw [e1, e2]
      generalize cellCoeff R (fun x => (Ψ x : ℂ)) k = P
      generalize cellCoeff R (fun x => (Y i j x : ℂ)) k = Z
      simp only [map_mul, Complex.conj_I, hct]
      linear_combination (-(conj P * t i * t j * Z)) * Complex.I_mul_I
    have h0 : ∑ i, ∑ j, t i * t j * cellCoeff R (fun x => (Y i j x : ℂ)) k = 0 :=
      sum_mul_mul_eq_zero_of_antisymm t (fun i j => cellCoeff R (fun x => (Y i j x : ℂ)) k) e3
    simp only [e4, ← Finset.mul_sum]
    rw [h0, mul_zero]
  have hfun : (fun k : Fin d → ℤ => ∑ i, ∑ j,
        conj (cellCoeff R (fun x => (gΨ x i : ℂ)) k) * cellCoeff R (fun x => (G i j x j : ℂ)) k)
      = fun _ => 0 := funext hz
  rw [hfun] at hsum
  have hS := hsum.unique hasSum_zero
  have hterm : ∀ i j, ⨍ x in cube (0 : Vec d) R, conj (gΨ x i : ℂ) * (G i j x j : ℂ) =
      (((((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real Set.univ)⁻¹ *
        ∫ x in cube (0 : Vec d) R, G i j x j * gΨ x i : ℝ) : ℂ) := fun i j => by
    have e : (fun x => conj (gΨ x i : ℂ) * (G i j x j : ℂ)) =
        fun x => ((G i j x j * gΨ x i : ℝ) : ℂ) := by
      funext x
      simp only [Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [e, average_ofReal, average_eq, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j] at hS
  have hS' : ∑ i, ∑ j, (((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real
      Set.univ)⁻¹ * ∫ x in cube (0 : Vec d) R, G i j x j * gΨ x i = 0 := by
    exact_mod_cast hS
  simp only [← Finset.mul_sum] at hS'
  have hc : (((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real Set.univ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    rw [measureReal_def, Measure.restrict_apply_univ]
    refine ENNReal.toReal_ne_zero.2 ⟨?_, (volume_cube_zero_lt_top (d := d) R).ne⟩
    exact ((isOpen_cube_zero (d := d) R).measure_pos volume
      ⟨0, fun i => by simp [hR]⟩).ne'
  exact (mul_eq_zero.1 hS').resolve_left hc

/-- **The divergence of a compactly supported skew field is solenoidal with zero normal trace.**
If `Y_ij ∈ H¹(□_R)` have weak gradients `G_ij`, vanish outside a compact subset `K` of the open
cell, and `Y_ij = -Y_ji`, then `σ_i = ∑_j (G_ij)_j = ∑_j ∂_j Y_ij` lies in `L²_sol,0(□_R)`. -/
theorem isL2Sol0On_skew {R : ℝ} (hR : 0 < R) {Y : Fin d → Fin d → Vec d → ℝ}
    {G : Fin d → Fin d → Vec d → Vec d} {K : Set (Vec d)} (hK : IsCompact K)
    (hKQ : K ⊆ cube (0 : Vec d) R)
    (hY : ∀ i j, H1 (cube (0 : Vec d) R) (Y i j) (G i j))
    (hsupp : ∀ i j x, x ∉ K → Y i j x = 0) (hskew : ∀ i j x, Y i j x = -Y j i x) :
    IsL2Sol0On (cube (0 : Vec d) R) (fun x i => ∑ j, G i j x j) := by
  have hQo := isOpen_cube_zero (d := d) R
  have hQfin : volume (cube (0 : Vec d) R) ≠ ⊤ := (volume_cube_zero_lt_top (d := d) R).ne
  have hGmem : ∀ i j, MemLp (fun x => G i j x j) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun i j =>
    (hY i j).2.1.eval j
  refine ⟨MemLp.of_eval fun i => memLp_finsetSum _ fun j _ => hGmem i j, fun φ => ?_⟩
  have hφ : H1 (cube (0 : Vec d) R) φ.toFun φ.grad := H1.ofH1Function hQfin φ
  obtain ⟨χ, hχs, hχc, hχU, hχ1⟩ := exists_cutoff_one_nhds hQo hK hKQ
  have hχb : ∃ C, ∀ x, ‖χ x‖ ≤ C := hχs.continuous.bounded_above_of_compact_support hχc
  have hχg : ∃ C, ∀ x, ‖fderiv ℝ χ x‖ ≤ C :=
    (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hχc)
  have hΨ := H1.smooth_mul hφ hχs hχb hχg
  have hΨs : ∀ x, x ∉ tsupport χ → χ x * φ.toFun x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hcore := sum_integral_mul_skew_eq_zero hR hΨ hχc hχU hΨs hK hKQ hY hsupp hskew
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x hx
  have hdχ : ∀ x ∈ K, ∀ i, coordinateDerivative i χ x = 0 := fun x hx i =>
    coordinateDerivative_eq_zero_of_eventually_one
      (hχ1.filter_mono (nhds_le_nhdsSet hx)) i
  have hae : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)),
      ∀ i j, x ∉ K → G i j x j = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact ae_weakGradient_eq_zero_off (hY i j) hK (hsupp i j) j
  have hgi : ∀ x i, (χ x • φ.grad x + φ.toFun x • gradient χ x) i =
      χ x * φ.grad x i + φ.toFun x * coordinateDerivative i χ x := fun x i => by
    simp [gradient]
  have hint : ∫ x in cube (0 : Vec d) R,
      _root_.Homogenization.vecDot (fun i => ∑ j, G i j x j) (φ.grad x) =
      ∫ x in cube (0 : Vec d) R, _root_.Homogenization.vecDot (fun i => ∑ j, G i j x j)
        (χ x • φ.grad x + φ.toFun x • gradient χ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    unfold _root_.Homogenization.vecDot
    beta_reduce
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxK : x ∈ K
    · rw [hgi, hχK x hxK, hdχ x hxK i]
      ring
    · rw [Finset.sum_eq_zero fun j _ => hx i j hxK]
      ring
  have hI : ∀ i j, Integrable (fun x => G i j x j * (χ x • φ.grad x + φ.toFun x • gradient χ x) i)
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun i j =>
    (hGmem i j).integrable_mul (hΨ.2.1.eval i)
  refine hint.trans ?_
  have e : ∀ x, _root_.Homogenization.vecDot (fun i => ∑ j, G i j x j)
      (χ x • φ.grad x + φ.toFun x • gradient χ x) =
      ∑ i, ∑ j, G i j x j * (χ x • φ.grad x + φ.toFun x • gradient χ x) i := fun x => by
    simp only [_root_.Homogenization.vecDot, Finset.sum_mul]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine Eq.trans ?_ hcore
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_finsetSum _ fun j _ => hI i j

end QSH
