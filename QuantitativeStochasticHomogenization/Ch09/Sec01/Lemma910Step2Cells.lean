import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97CellSum
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Expect

/-!
# Lemma 9.10, Step 2: the cube sums with per-cube centring

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22786-22810: "For each y ∈ ℝ^d, the
random variables f(r, y) and g_k(r, y) are F(B_r(y))-measurable and F(B_{2^k r}(y))-measurable,
respectively. We may therefore apply Lemmas A.12 and A.4 and the previous two displays".

This file gives that step in an abstract form, for one family of summands at a time.
* `exists_local_setIntegral_latticeCell`: if the integrals of a random density `H` over measurable
  subsets of balls `B_ρ(z′)` are almost surely `F(B_{ρ+R}(z′))`-measurable (the form in which the
  locality of the localized density is proved, `exists_localSigma_ae_eq_setIntegral_localizedFlux`),
  then the integral over the cell `latticeCell L j` is almost surely
  `F(□_{2L}(L j))`-measurable when `R + 1 ⩽ L/4`. The cell is cut into the cells of side
  `L/(4d + 2)`, which lie in balls of radius `L√d/(4d + 2)`.
* `exists_osBound_integral_sub_of_local`: Lemma A.12 (`osBound_abs_of_tendsto_lattice_sum`) on the
  centred cell integrals (Filled gap L910-S2d: the print centres `f`, `f(r)` per point (22713-22716) and
  drops the mean `∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity; here each
  summand is centred, `exists_centeredOsBound_sub_integral`), the sum over all cells being
  the almost sure limit over the boxes `|j| ⩽ N`:
  `|∫ H − E ∫ H| ⩽ O_σ(C (∑_j θ_j²)^{1/2})` when `|∫_{cell j} H| ⩽ O_σ(θ_j)`.

ROUTE DEVIATION (errata E-L910-r, E-L910-A12): E-L910-r (AKM 22704-22706; Lemma 9.3 is
stated for `r ∈ [2, ∞)`, 21683-21684): the printed `r := t^{(1+ε)/2}` is `< 2` for
`t ∈ [1, 2^{2/(1+ε)})`; here `r = M t^{(1+ε)/2}`, `M = 2 + √(cd)` (`M ⩾ 2` for Lemma 9.3, `M² ⩾ cd`
for the constant-free geometric sum `geom_exp_le_l910`). E-L910-A12 (AKM 22785-22800; Lemma A.12:
28199-28203): no `R` admits Lemma A.12 at the printed lattices `rℤ^d` and `2^k rℤ^d`; here the cells
have side `4(R + 1)`, `R = r + 1` for `f(r, ·)` and `R = 2^{k+1}r + 1` for `g_k`. Print slip (22786):
`g_k(r, y)` is `F(B_{2^{k+1}r}(y))`-measurable, not `F(B_{2^k r}(y))`-measurable.
In this file: the cells have side `L ⩾ 4(R + 1)` for the locality radius `R`, so that the colour
classes of Lemma A.12 apply.

Difference of form (lc-chk2 L910-RQ1, FORCED): AKM 22785-22786 "For each y ∈ ℝ^d, the random
variables f(r, y) and g_k(r, y) are F(B_r(y))-measurable and F(B_{2^k r}(y))-measurable, respectively.
We may therefore apply Lemmas A.12 and A.4" passes from per-point measurability to the cube
integrals; the printed per-point locality of `g` (21646, `localDependence`) gives no jointly
`F(U) ⊗ Borel`-measurable version, so the cube integrals are almost surely equal to local variables
(conditional expectation, as in Lemma 9.4), not local themselves, and Lemma A.12 is applied to the
local versions, equal almost surely.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Geometry of the subcells -/

theorem euclideanSq_le_of_abs_le_l910 {v : Vec d} {c : ℝ} (hv : ∀ i, |v i| ≤ c) :
    euclideanSq v ≤ d * c ^ 2 := by
  unfold euclideanSq dot
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := hv i
        have h0 : 0 ≤ |v i| := abs_nonneg _
        rw [← abs_mul_abs_self, sq]
        exact mul_le_mul h h h0 (h0.trans h)
    _ = d * c ^ 2 := by simp

/-- A cell of side `ℓ` lies in the ball of radius `ℓ√d` around its centre. -/
theorem latticeCell_subset_ball_l910 (hd : 0 < d) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : LatticeIndex d) :
    latticeCell ℓ i ⊆ ball (ℓ • latticeShift i) (ℓ * Real.sqrt d) := by
  intro x hx
  have hv : ∀ c, |(x - ℓ • latticeShift i) c| ≤ ℓ / 2 := fun c => by
    obtain ⟨h1, h2⟩ := hx c
    simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith
  have h1 := euclideanSq_le_of_abs_le_l910 hv
  show Real.sqrt (euclideanSq (x - ℓ • latticeShift i)) < ℓ * Real.sqrt d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc Real.sqrt (euclideanSq (x - ℓ • latticeShift i)) ≤ Real.sqrt (d * (ℓ / 2) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt d * (ℓ / 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    _ < ℓ * Real.sqrt d := by
        have := Real.sqrt_pos.2 hd'
        nlinarith

/-- **The reach of a subcell**: with `ℓ = L/(4d + 2)` and `R + 1 ⩽ L/4`, the ball of radius
`ℓ√d + R` around a subcell that meets `latticeCell L j` lies in the cube of side `2L` around `L j`. -/
theorem ball_subset_cube_l910 (hd : 0 < d) {L R : ℝ} (hL : 0 < L) (hR : 4 * (R + 1) ≤ L)
    {i j : LatticeIndex d} {z : Vec d}
    (hzi : z ∈ latticeCell (L / (4 * d + 2)) i) (hzj : z ∈ latticeCell L j) :
    ball ((L / (4 * d + 2)) • latticeShift i) (L / (4 * d + 2) * Real.sqrt d + R) ⊆
      cube (L • latticeShift j) (2 * L) := by
  intro w hw c
  set ℓ := L / (4 * d + 2) with hℓdef
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) < 4 * d + 2 := by positivity
  have hsq : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hℓ : ℓ * (Real.sqrt d + 1 / 2) ≤ L / 4 := by
    rw [hℓdef, div_mul_eq_mul_div, div_le_div_iff₀ hm (by norm_num)]
    nlinarith
  have h1 := (abs_apply_le_euclideanNorm_l910 (w - ℓ • latticeShift i) c).trans_lt hw
  obtain ⟨h2, h3⟩ := hzi c
  obtain ⟨h4, h5⟩ := hzj c
  simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  have hℓ0 : 0 < ℓ := by positivity
  constructor <;> nlinarith

/-! ## Locality of the cell integrals -/

/-- **The cell integral is almost surely local**: from the locality of the integrals over measurable
subsets of balls (radius `ρ`, reach `ρ + R`), the integral of `H` over `latticeCell L j` is almost
surely equal to an `F(□_{2L}(L j))`-measurable random variable, for `4(R + 1) ⩽ L`.

Difference of form (lc-chk2 L910-RQ1, FORCED): AKM 22785-22786 "For each y ∈ ℝ^d, the random
variables f(r, y) and g_k(r, y) are F(B_r(y))-measurable and F(B_{2^k r}(y))-measurable, respectively.
We may therefore apply Lemmas A.12 and A.4" passes from per-point measurability to the cube
integrals; the printed per-point locality of `g` (21646, `localDependence`) gives no jointly
`F(U) ⊗ Borel`-measurable version, so the cube integrals are almost surely equal to local variables
(conditional expectation, as in Lemma 9.4), not local themselves, and Lemma A.12 is applied to the
local versions, equal almost surely. -/
theorem exists_local_setIntegral_latticeCell (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {H : CoefficientField d Λ → Vec d → ℝ} (hHi : ∀ a, Integrable (H a)) {R L : ℝ} (hL : 0 < L)
    (hRL : 4 * (R + 1) ≤ L)
    (hloc : ∀ (z' : Vec d) (ρ : ℝ), 0 < ρ → ∀ Q : Set (Vec d), MeasurableSet Q → Q ⊆ ball z' ρ →
      ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball z' (ρ + R))] X ∧
        (fun a => ∫ z in Q, H a z) =ᵐ[P] X)
    (j : LatticeIndex d) :
    ∃ X : CoefficientField d Λ → ℝ,
      Measurable[localSigma (cube (L • latticeShift j) (2 * L))] X ∧
        (fun a => ∫ z in latticeCell L j, H a z) =ᵐ[P] X := by
  classical
  set ℓ := L / (4 * d + 2) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  set U := cube (L • latticeShift j) (2 * L) with hUdef
  set Q : LatticeIndex d → Set (Vec d) := fun i => latticeCell ℓ i ∩ latticeCell L j with hQdef
  have hQm : ∀ i, MeasurableSet (Q i) := fun i =>
    (measurableSet_latticeCell ℓ i).inter (measurableSet_latticeCell L j)
  have hpiece : ∀ i, ∃ X' : CoefficientField d Λ → ℝ, Measurable[localSigma U] X' ∧
      (fun a => ∫ z in Q i, H a z) =ᵐ[P] X' := by
    intro i
    by_cases hne : (Q i).Nonempty
    · obtain ⟨z, hzi, hzj⟩ := hne
      obtain ⟨X, hXm, hXe⟩ := hloc (ℓ • latticeShift i) (ℓ * Real.sqrt d)
        (by have := Real.sqrt_pos.2 (show (0 : ℝ) < d by exact_mod_cast hd); positivity)
        (Q i) (hQm i) (inter_subset_left.trans (latticeCell_subset_ball_l910 hd hℓ i))
      exact ⟨X, hXm.mono (monotone_localSigma (ball_subset_cube_l910 hd hL hRL hzi hzj)) le_rfl,
        hXe⟩
    · refine ⟨fun _ => 0, measurable_const, Eventually.of_forall fun a => ?_⟩
      simp only [not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty, integral_zero_measure]
  choose X' hX'm hX'e using hpiece
  refine ⟨fun a => ∑' i, X' i a, ?_, ?_⟩
  · let _ : MeasurableSpace (CoefficientField d Λ) := localSigma U
    exact Measurable.tsum hX'm
  · filter_upwards [ae_all_iff.2 hX'e] with a ha
    have hf : Integrable ((latticeCell L j).indicator (H a)) :=
      (hHi a).indicator (measurableSet_latticeCell L j)
    have hs := hasSum_setIntegral_latticeCell hℓ hf
    rw [integral_indicator (measurableSet_latticeCell L j)] at hs
    rw [← hs.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [setIntegral_indicator (measurableSet_latticeCell L j)]
    exact ha i

/-! ## Lemma A.12 on the centred cell integrals -/

theorem localSigma_le_cells (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  exact iSup_le fun u => le_iSup_of_le u.1 le_rfl

/-- Filled gap (L910 S2d): the print centres `f`, `f(r)` per point (AKM 22713-22716) and drops the
mean `∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity; here each cell
integral is centred.

Difference of form (lc-chk2 L910-RQ1, FORCED): AKM 22785-22786 "For each y ∈ ℝ^d, the random
variables f(r, y) and g_k(r, y) are F(B_r(y))-measurable and F(B_{2^k r}(y))-measurable, respectively.
We may therefore apply Lemmas A.12 and A.4" passes from per-point measurability to the cube
integrals; the printed per-point locality of `g` (21646, `localDependence`) gives no jointly
`F(U) ⊗ Borel`-measurable version, so the cube integrals are almost surely equal to local variables
(conditional expectation, as in Lemma 9.4), not local themselves, and Lemma A.12 is applied to the
local versions, equal almost surely.

**Lemma A.12 on the centred cell integrals of a local density**: let `H(a, ·)` be integrable with
`|H(a, z)| ⩽ B(z)`, `B` integrable, let its integrals over measurable subsets of balls `B_ρ(z′)` be
almost surely `F(B_{ρ+R}(z′))`-measurable, `4(R + 1) ⩽ L`, and let
`|∫_{latticeCell L j} H| ⩽ O_σ(θ_j)` with `∑_{|j| ⩽ N} θ_j² ⩽ S` for every `N`. Then
`Y = ∫ H` (a measurable version) satisfies `|Y − E Y| ⩽ O_σ(C S^{1/2})`, `C = C(σ, d)`.
Each cell integral is replaced by its local version (`exists_local_setIntegral_latticeCell`) and
centred (`exists_centeredOsBound_sub_integral`, Lemma A.9); Lemma A.12 on the boxes `|j| ⩽ N` and the
almost sure limit (`osBound_abs_of_tendsto_lattice_sum`); the sums of the cell integrals and of their
means converge absolutely (`|∫_{cell j} H| ⩽ ∫_{cell j} B`). -/
theorem exists_osBound_integral_sub_of_local (hd : 0 < d) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ (H : CoefficientField d Λ → Vec d → ℝ) (Bd : Vec d → ℝ) (R L S : ℝ)
        (θ : LatticeIndex d → ℝ),
      (∀ a, Integrable (H a)) → Integrable Bd → (∀ z, 0 ≤ Bd z) →
      (∀ a, ∀ᵐ z ∂(volume : Measure (Vec d)), |H a z| ≤ Bd z) →
      0 ≤ R → 4 * (R + 1) ≤ L →
      (∀ (z' : Vec d) (ρ : ℝ), 0 < ρ → ∀ Q : Set (Vec d), MeasurableSet Q → Q ⊆ ball z' ρ →
        ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball z' (ρ + R))] X ∧
          (fun a => ∫ z in Q, H a z) =ᵐ[P] X) →
      (∀ j, ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y σ (θ j) ∧
        ∀ᵐ a ∂P, |∫ z in latticeCell L j, H a z| ≤ Y a) →
      (∀ N : ℕ, ∑ j ∈ latticeBox d N, θ j ^ 2 ≤ S) →
      ∃ Y : CoefficientField d Λ → ℝ, Measurable Y ∧ (∀ᵐ a ∂P, Y a = ∫ z, H a z) ∧
        Integrable Y P ∧ OsBound P (fun a => |Y a - ∫ a', Y a' ∂P|) σ (C * Real.sqrt S) := by
  obtain ⟨Cc, hCc, hcent⟩ := exists_centeredOsBound_sub_integral hσ1 hσ2
  refine ⟨(8 : ℝ) ^ σ⁻¹ * (4 * (Real.sqrt (2 * 4 ^ d) * Cc)), by positivity, ?_⟩
  intro P hP H Bd R L S θ hHi hBi hB0 hHB hR hRL hloc hθ hS
  have : IsProbabilityMeasure P := hP.1
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- the local versions of the cell integrals
  choose X hXloc hXe using fun j => exists_local_setIntegral_latticeCell hd hHi hL hRL hloc j
  have hXm : ∀ j, Measurable (X j) := fun j => (hXloc j).mono (localSigma_le_cells _) le_rfl
  -- the deterministic bounds of the cells
  set b : LatticeIndex d → ℝ := fun j => ∫ z in latticeCell L j, Bd z with hbdef
  have hb0 : ∀ j, 0 ≤ b j := fun j => setIntegral_nonneg (measurableSet_latticeCell L j) fun z _ => hB0 z
  have hb : HasSum b (∫ z, Bd z) := hasSum_setIntegral_latticeCell hL hBi
  have hcellb : ∀ a j, |∫ z in latticeCell L j, H a z| ≤ b j := fun a j =>
    abs_integral_le_integral_abs.trans
      (integral_mono_ae (hHi a).integrableOn.abs hBi.integrableOn (ae_restrict_of_ae (hHB a)))
  have hXb : ∀ j, ∀ᵐ a ∂P, |X j a| ≤ b j := fun j =>
    (hXe j).mono fun a ha => by rw [← ha]; exact hcellb a j
  have hXi : ∀ j, Integrable (X j) P := fun j =>
    (integrable_const (b j)).mono' (hXm j).aestronglyMeasurable
      ((hXb j).mono fun a ha => by rw [Real.norm_eq_abs]; exact ha)
  have hEXb : ∀ j, |∫ a, X j a ∂P| ≤ b j := fun j => by
    calc |∫ a, X j a ∂P| ≤ ∫ a, |X j a| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _a, b j ∂P := integral_mono_ae (hXi j).abs (integrable_const _) (hXb j)
      _ = b j := by simp
  -- the stochastic bounds of the cells, centred
  have hXos : ∀ j, OsBound P (fun a => |X j a|) σ (θ j) := fun j => by
    obtain ⟨Y, hY, hYle⟩ := hθ j
    refine hY.of_le_ae (hXm j).abs ?_
    filter_upwards [hYle, hXe j] with a h1 h2
    rw [← h2]
    exact h1
  set Z : LatticeIndex d → CoefficientField d Λ → ℝ := fun j a => X j a - ∫ a', X j a' ∂P
    with hZdef
  have hZ : ∀ j, CenteredOsBound P (Z j) σ (Cc * θ j) := fun j =>
    hcent P (X j) (θ j) (hXm j) (hXos j)
  have hZloc : ∀ j, Measurable[localSigma (cube (L • latticeShift j) (2 * L))] (Z j) := fun j => by
    let _ : MeasurableSpace (CoefficientField d Λ) := localSigma (cube (L • latticeShift j) (2 * L))
    exact (hXloc j).sub_const _
  -- the sums
  have hXsum : ∀ᵐ a ∂P, HasSum (fun j => X j a) (∫ z, H a z) := by
    filter_upwards [ae_all_iff.2 hXe] with a ha
    have h := hasSum_setIntegral_latticeCell hL (hHi a)
    convert h using 1
    funext j
    exact (ha j).symm
  have hEs : Summable fun j => ∫ a, X j a ∂P :=
    Summable.of_norm_bounded hb.summable fun j => by rw [Real.norm_eq_abs]; exact hEXb j
  set Yt : CoefficientField d Λ → ℝ := fun a => ∑' j, X j a with hYtdef
  set c : ℝ := ∑' j, ∫ a, X j a ∂P with hcdef
  have hYtm : Measurable Yt := Measurable.tsum hXm
  have hYeq : ∀ᵐ a ∂P, Yt a = ∫ z, H a z := hXsum.mono fun a h => h.tsum_eq
  have hYi : Integrable Yt P := by
    refine (integrable_const (∫ z, Bd z)).mono' hYtm.aestronglyMeasurable ?_
    filter_upwards [hYeq] with a h
    rw [Real.norm_eq_abs, h]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae (hHi a).abs hBi (hHB a))
  have hEY : ∫ a, Yt a ∂P = c := by
    rw [hYtdef, hcdef]
    refine integral_tsum (fun j => (hXm j).aestronglyMeasurable) ?_
    refine ne_top_of_le_ne_top (b := ∑' j, ENNReal.ofReal (b j)) ?_ (ENNReal.tsum_le_tsum fun j => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb.summable]
      exact ENNReal.ofReal_ne_top
    · calc ∫⁻ a, ‖X j a‖ₑ ∂P ≤ ∫⁻ _a, ENNReal.ofReal (b j) ∂P := lintegral_mono_ae
            ((hXb j).mono fun a ha => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal ha)
        _ = ENNReal.ofReal (b j) := by simp
  -- the partial sums over the boxes
  have htend : Tendsto (latticeBox d) atTop atTop :=
    tendsto_atTop_finset_of_monotone monotone_latticeBox exists_mem_latticeBox
  have hlim : ∀ᵐ a ∂P, Tendsto (fun N => ∑ k ∈ latticeBox d N, Z k a) atTop (𝓝 (Yt a - c)) := by
    filter_upwards [hXsum] with a ha
    have hs : HasSum (fun k => Z k a) (Yt a - c) := by
      have e : Yt a = ∫ z, H a z := ha.tsum_eq
      rw [e]
      exact ha.sub hEs.hasSum
    exact (show Tendsto (fun s : Finset (LatticeIndex d) => ∑ k ∈ s, Z k a) atTop
      (𝓝 (Yt a - c)) from hs).comp htend
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun j _ => sq_nonneg (θ j)).trans (hS 0)
  have hS' : ∀ N, ∑ k ∈ latticeBox d N, (Cc * θ k) ^ 2 ≤ Cc ^ 2 * S := fun N => by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS N) (sq_nonneg _)
  have hfinal := osBound_abs_of_tendsto_lattice_sum hP hL1 (X := Z) (θ := fun k => Cc * θ k)
    (s := σ) (S := Cc ^ 2 * S) (latticeBox d)
    (fun N => ⟨0, by rw [mem_latticeBox]; intro i; simp⟩) hZloc hZ hS' (hYtm.sub_const c) hlim
  refine ⟨Yt, hYtm, hYeq, hYi, ?_⟩
  rw [hEY]
  refine hfinal.mono_scale (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCc.le]
  ring

end QSH
