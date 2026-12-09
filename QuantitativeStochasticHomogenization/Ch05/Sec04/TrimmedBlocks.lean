import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationEstimateReduction
import QuantitativeStochasticHomogenization.Ch04.Sec05.FluctuationPieces
import QuantitativeStochasticHomogenization.Ch04.Sec05.Proposition412
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Independence of the trimmed blocks in the proof of Proposition 5.25

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, proof of Proposition 5.25, (5.111)-(5.115), and proof of Theorem 5.26, (5.125). The
cube `□_r` is cut into the cubes `□_{r₀}(z)`, `z ∈ r₀ℤ^d`, each cube is trimmed, and Lemma 5.28 is
applied to the integrals of `J₁^{(δ)}(·, t)` over the trimmed cubes, which must be independent.

The localized energy `J₁^{(δ)}(x, t)` is measurable for the field on `B_ρ(x)`, `ρ = t^{1+δ}`
(`familyJ1`, `measurable_indicator_familyJ1`); in Section 5.4, `t = r^{η₁}`, so
`ρ = r^{η₁(1+δ)}`. The trimming printed in (5.112) and (5.125), `□_{r₀ - ρ}(z)`, removes only `ρ/2`
from each side, and the `ρ`-neighbourhoods of adjacent trimmed cubes overlap. As ruled, each side
is moved in by `2ρ + 2` (`trimWidth`); the `ρ`-neighbourhoods of distinct trimmed cubes are then
`2ρ + 4 > 1` apart in one coordinate, and the blocks are independent under (P1)-(P2). Only the
exponents change: the removed volume is at most `d · 2(2ρ + 2)/r₀` times the volume of the cube.

Proved here:

* `iIndepFun_of_localSigma`: under `LawHypotheses`, variables measurable for the field on pairwise
  separated measurable sets are independent;
* `separatedByUnit_trimmedCube`: the `ρ`-neighbourhoods of distinct trimmed lattice cubes are
  separated;
* `iIndepFun_trimmedBlock`: the trimmed blocks `∫_{□̃(z)} f (J₁^{(δ)}(·, t) - m)` are independent;
* the volume of a trimmed cube (`toReal_volume_trimmedCube`), the lower bound
  `(1 - 2w/L)^d ≥ 1 - 2dw/L` (`one_sub_le_trimmedFraction`) and the limit of the volume fraction
  (`tendsto_trimmedFraction`, `tendsto_trimmedFraction_rpow`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ### Independence from separation -/

/-- **Independence from the unit range of dependence**: under (P1)-(P2), random variables
measurable for the field on pairwise separated measurable sets are independent. -/
theorem iIndepFun_of_localSigma {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {ι : Type*} {U : ι → Set (Vec d)} (hU : ∀ i, MeasurableSet (U i))
    (hsep : Pairwise fun i j => SeparatedByUnit (U i) (U j)) {X : ι → CoefficientField d Λ → ℝ}
    (hX : ∀ i, Measurable[localSigma (U i)] (X i)) : iIndepFun X P :=
  haveI := hP.1
  iIndepFun_of_separated hP.hasUnitRange monotone_localSigma hU hsep hX

/-! ### Trimmed cubes -/

/-- The cube `□_L(z)` with each side moved in by `w`: `□_{L - 2w}(z)`. -/
def trimmedCube (z : Vec d) (L w : ℝ) : Set (Vec d) := cube z (L - 2 * w)

/-- The trimming `2ρ + 2` of the ruling on (5.112) and (5.125), with `ρ = t^{1+δ}` the
localization radius of `J₁^{(δ)}(·, t)`. -/
noncomputable def trimWidth (δ t : ℝ) : ℝ := 2 * localizationOuterRadius δ t + 2

theorem measurableSet_trimmedCube (z : Vec d) (L w : ℝ) : MeasurableSet (trimmedCube z L w) :=
  measurableSet_cube z _

theorem trimmedCube_subset_cube (z : Vec d) {L w : ℝ} (hw : 0 ≤ w) :
    trimmedCube z L w ⊆ cube z L := fun x hx i => (hx i).trans_le (by linarith)

/-- The center of the lattice cube of index `k`: `c + L k`. -/
theorem latticeCenter_apply (c : Vec d) (L : ℝ) (k : LatticeIndex d) (i : Fin d) :
    (c + L • latticeShift k) i = c i + L * (k i : ℝ) := by
  simp [latticeShift]

/-- Points of distinct trimmed lattice cubes differ by at least `2w` in some coordinate. -/
theorem exists_two_mul_le_abs_sub_of_trimmedCube {c : Vec d} {L w : ℝ} (hL : 0 ≤ L)
    {k k' : LatticeIndex d} (hk : k ≠ k') {u v : Vec d}
    (hu : u ∈ trimmedCube (c + L • latticeShift k) L w)
    (hv : v ∈ trimmedCube (c + L • latticeShift k') L w) : ∃ i, 2 * w ≤ |u i - v i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  refine ⟨i, ?_⟩
  have h1 := hu i
  have h2 := hv i
  rw [latticeCenter_apply] at h1 h2
  have hki : (1 : ℝ) ≤ |(k i : ℝ) - k' i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hLk : L ≤ |L * (k i : ℝ) - L * k' i| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    simpa using mul_le_mul_of_nonneg_left hki hL
  have htri : |L * (k i : ℝ) - L * k' i| ≤
      |u i - (c i + L * k i)| + |u i - v i| + |v i - (c i + L * k' i)| := by
    calc |L * (k i : ℝ) - L * k' i|
        = |(-(u i - (c i + L * k i)) + (u i - v i)) + (v i - (c i + L * k' i))| := by ring_nf
      _ ≤ |-(u i - (c i + L * k i)) + (u i - v i)| + |v i - (c i + L * k' i)| := abs_add_le _ _
      _ ≤ |u i - (c i + L * k i)| + |u i - v i| + |v i - (c i + L * k' i)| := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

/-- **The trimming of the ruling separates the blocks**: for `L, ρ ≥ 0` and distinct lattice
indices, the `ρ`-neighbourhoods of the cubes `□_L(c + Lk)` trimmed by `2ρ + 2` per side are
separated by a unit (they are `2ρ + 4` apart in one coordinate). The trimming `ρ/2` of (5.112)
and (5.125) does not give this. -/
theorem separatedByUnit_trimmedCube {c : Vec d} {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    {k k' : LatticeIndex d} (hk : k ≠ k') :
    SeparatedByUnit
      (euclideanThickening ρ (trimmedCube (c + L • latticeShift k) L (2 * ρ + 2)))
      (euclideanThickening ρ (trimmedCube (c + L • latticeShift k') L (2 * ρ + 2))) :=
  separatedByUnit_euclideanThickening (g := 2 * (2 * ρ + 2)) (by linarith)
    fun _ hu _ hv => exists_two_mul_le_abs_sub_of_trimmedCube hL hk hu hv

/-! ### The trimmed blocks -/

variable {δ γ α σ θ C₀ : ℝ}

/-- **The trimmed block** `∫_{□̃(c + Lk)} f (J₁^{(δ)}(·, t, p, q) - m)` of (5.113)-(5.114) and
(5.125), over the cube `□_L(c + Lk)` trimmed by `trimWidth δ t = 2t^{1+δ} + 2` per side. With
`m = 0` and `f = 1` it is the block of (5.113); with `m` the mean it is the centered block of
(5.86). -/
noncomputable def trimmedBlock (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t L : ℝ) (c : Vec d)
    (f m : Vec d → ℝ) (p q : Vec d) (k : LatticeIndex d) (a : CoefficientField d Λ) : ℝ :=
  ∫ x in trimmedCube (c + L • latticeShift k) L (trimWidth δ t),
    f x * (familyJ1 W a x t p q - m x)

/-- **Locality of a block of the localized energy**: for a measurable set `T`, measurable `f`
and `m`, `∫_T f (J₁^{(δ)}(·, t, p, q) - m)` is measurable for the field on the
`t^{1+δ}`-neighbourhood of `T`. -/
theorem measurable_setIntegral_familyJ1_localSigma (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d)
    {T : Set (Vec d)} (hT : MeasurableSet T) {f m : Vec d → ℝ} (hf : Measurable f)
    (hm : Measurable m) :
    Measurable[localSigma (euclideanThickening (localizationOuterRadius δ t) T)]
      (fun a => ∫ x in T, f x * (familyJ1 W a x t p q - m x)) := by
  set V := euclideanThickening (localizationOuterRadius δ t) T
  have hJ := measurable_indicator_familyJ1 hΛ hσ hθ hC₀ W t p q hT (V := V)
    (fun x hx _ hy => ⟨x, hx, hy⟩)
  have hX : @Measurable (CoefficientField d Λ × Vec d) ℝ
      (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
      (fun w => T.indicator (fun x => familyJ1 W w.1 x t p q - m x) w.2) := by
    have e : (fun w : CoefficientField d Λ × Vec d =>
        T.indicator (fun x => familyJ1 W w.1 x t p q - m x) w.2) =
        fun w => T.indicator (fun x => familyJ1 W w.1 x t p q) w.2 - T.indicator m w.2 := by
      funext w
      by_cases hx : w.2 ∈ T <;> simp [hx]
    rw [e]
    exact Measurable.sub (m := @Prod.instMeasurableSpace _ _ (localSigma V) _) hJ
      ((hm.indicator hT).comp (@measurable_snd _ (Vec d) (localSigma V) _))
  have e2 : (fun a => ∫ x in T, f x * (familyJ1 W a x t p q - m x)) =
      fun a => ∫ x, T.indicator f x * (familyJ1 W a x t p q - m x) := by
    funext a
    rw [← integral_indicator hT]
    congr 1
    funext x
    by_cases hx : x ∈ T <;> simp [hx]
  rw [e2]
  exact measurable_integral_mul_local hX (hf.indicator hT) fun x hx => Set.indicator_of_notMem hx f

/-- **Independence of the trimmed blocks** (the hypothesis of Lemma 5.28 in (5.114), and the
independence claimed after (5.125)), with the trimming `2ρ + 2` of the ruling,
`ρ = t^{1+δ}`: under (P1)-(P2), for `t, L ≥ 0`, any center `c` and measurable `f`, `m`, the
blocks `trimmedBlock W t L c f m p q k`, `k ∈ ℤ^d`, are independent. -/
theorem iIndepFun_trimmedBlock {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (c : Vec d) {f m : Vec d → ℝ} (hf : Measurable f)
    (hm : Measurable m) (p q : Vec d) :
    iIndepFun (fun k => trimmedBlock W t L c f m p q k) P := by
  have hρ : 0 ≤ localizationOuterRadius δ t := Real.rpow_nonneg ht _
  exact iIndepFun_of_localSigma hP (fun _ => measurableSet_euclideanThickening _ _)
    (fun _ _ hk => separatedByUnit_trimmedCube hL hρ hk)
    (fun k => measurable_setIntegral_familyJ1_localSigma hΛ hσ hθ hC₀ W t p q
      (measurableSet_trimmedCube _ _ _) hf hm)

/-- The mean `x ↦ E[J₁^{(δ)}(x, t, p, q)]` of the localized energy is measurable. -/
theorem measurable_integral_familyJ1 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d)
    (P : Measure (CoefficientField d Λ)) [SFinite P] :
    Measurable fun x => ∫ a, familyJ1 W a x t p q ∂P := by
  have h := measurable_indicator_familyJ1 hΛ hσ hθ hC₀ W t p q MeasurableSet.univ
    (V := Set.univ) (fun _ _ _ _ => trivial)
  simp only [Set.indicator_univ] at h
  exact (measurable_prod_of_le (localSigma_le_measurableSpace _) h).stronglyMeasurable
    |>.integral_prod_left'.measurable

/-- **Independence of the centered trimmed blocks** `∫_{□̃(c + Lk)} f J̄₁^{(δ)}(·, t, p, q)`,
with `J̄₁^{(δ)} = J₁^{(δ)} - E[J₁^{(δ)}]` as in (5.86) and the trimming of the ruling. -/
theorem iIndepFun_centeredTrimmedBlock {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (c : Vec d)
    {f : Vec d → ℝ} (hf : Measurable f) (p q : Vec d) :
    iIndepFun (fun k => trimmedBlock W t L c f (fun x => ∫ a, familyJ1 W a x t p q ∂P) p q k)
      P :=
  haveI := hP.1
  iIndepFun_trimmedBlock hP hΛ hσ hθ hC₀ W ht hL c hf
    (measurable_integral_familyJ1 hΛ hσ hθ hC₀ W t p q P) p q

/-! ### The volume removed by the trimming -/

/-- The volume of a trimmed cube: `|□_{L-2w}| = (1 - 2w/L)^d |□_L|` for `0 ≤ 2w ≤ L`. -/
theorem toReal_volume_trimmedCube (z : Vec d) {L w : ℝ} (hL : 0 < L) (hwL : 2 * w ≤ L) :
    (volume (trimmedCube z L w)).toReal = (1 - 2 * w / L) ^ d * (volume (cube z L)).toReal := by
  rw [trimmedCube, toReal_volume_cube z (by linarith), toReal_volume_cube z hL.le, ← mul_pow,
    sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']

/-- The trimmed volume fraction is at least `1 - d · 2w/L` (Bernoulli's inequality). -/
theorem one_sub_le_trimmedFraction {L w : ℝ} (hL : 0 < L) (hwL : 2 * w ≤ L) :
    1 - d * (2 * w / L) ≤ (1 - 2 * w / L) ^ d := by
  have h1 : 2 * w / L ≤ 1 := (div_le_one hL).2 hwL
  have h := one_add_mul_le_pow (a := -(2 * w / L)) (by linarith) d
  simpa [sub_eq_add_neg] using h

/-- **The volume removed by the trimming** is at most `d · 2w/L` times the volume of the cube; with
`w = 2ρ + 2` this replaces the volume `≈ d ρ/L` of the printed trimming, so only the exponents
change. -/
theorem volume_cube_sub_trimmedCube_le (z : Vec d) {L w : ℝ} (hL : 0 < L) (hwL : 2 * w ≤ L) :
    (volume (cube z L)).toReal - (volume (trimmedCube z L w)).toReal ≤
      d * (2 * w / L) * (volume (cube z L)).toReal := by
  rw [toReal_volume_trimmedCube z hL hwL]
  have h := one_sub_le_trimmedFraction (d := d) hL hwL
  have hV : 0 ≤ (volume (cube z L)).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **The trimmed volume fraction tends to one** when `ρ ≪ L`: if `ρ/L → 0` and `L → ∞`, then
`(1 - 2(2ρ + 2)/L)^d → 1`. -/
theorem tendsto_trimmedFraction {ι : Type*} {l : Filter ι} {ρ L : ι → ℝ}
    (hρ : Tendsto (fun n => ρ n / L n) l (𝓝 0)) (hL : Tendsto (fun n => (L n)⁻¹) l (𝓝 0)) :
    Tendsto (fun n => (1 - 2 * (2 * ρ n + 2) / L n) ^ d) l (𝓝 1) := by
  have h : Tendsto (fun n => 4 * (ρ n / L n) + 4 * (L n)⁻¹) l (𝓝 0) := by
    simpa using (hρ.const_mul 4).add (hL.const_mul 4)
  have e : (fun n => (1 - 2 * (2 * ρ n + 2) / L n) ^ d) =
      fun n => (1 - (4 * (ρ n / L n) + 4 * (L n)⁻¹)) ^ d := by
    funext n
    ring
  rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h |>.pow d

/-- **The trimmed volume fraction of Section 5.4**: with `t = r^{η₁}` and `η₁(1+δ) < 1`
((5.83), (5.110)), the cube `□_r` trimmed by `trimWidth δ (r^{η₁}) = 2r^{η₁(1+δ)} + 2` keeps
the fraction `(1 - 2 trimWidth/r)^d → 1` of its volume as `r → ∞`. -/
theorem tendsto_trimmedFraction_rpow {δ η : ℝ} (hη : η * (1 + δ) < 1) :
    Tendsto (fun r : ℝ => (1 - 2 * trimWidth δ (r ^ η) / r) ^ d) atTop (𝓝 1) := by
  have hρ : Tendsto (fun r : ℝ => localizationOuterRadius δ (r ^ η) / r) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (y := 1 - η * (1 + δ)) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [localizationOuterRadius, ← Real.rpow_mul hr.le, ← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  exact tendsto_trimmedFraction hρ tendsto_inv_atTop_zero

end QSH
