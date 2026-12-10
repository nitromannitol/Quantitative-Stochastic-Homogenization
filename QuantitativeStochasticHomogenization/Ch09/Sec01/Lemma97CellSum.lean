import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Cells

/-!
# Lemma 9.7, Steps 2-3: Lemma A.12 on the cell pieces

Armstrong–Kuusi–Mourrat, Lemma 9.7, Step 2, AKM.txt 22234-22339 (and Step 3, 22341-22360, which
is the same argument for a difference of two localized kernels). For a random kernel `D` with the
hypotheses `IsRandomCellKernel` (support radius and locality radius `ρ`, `L¹` bound `M`) and a test
function `K ∈ H¹` with `∫ |∇K|² ≤ Γ`, the pairing `V = ∫ (∫ g(z)·D(y, z) dz) K(y) dy` satisfies

`|V - E[V]| ≤ O₂(C M ρ (ρ^d Γ)^{1/2})`

(`exists_osBound_fluxPairing_sub`). With `D = ∇P_r(t, ·, ·)`, `M = C t^{-1/2}` (9.36), `ρ = r`
and `K = P̄(s, x - ·)`, `Γ = C s^{-1-d/2}`, this is (9.34).

The cell pieces (`Lemma97Cells.lean`) are replaced by `F(Q_j)`-measurable versions
(`IsRandomCellKernel.exists_local_cellPiece`), clamped at their bounds and centered; Lemma A.12
(`osBound_abs_of_tendsto_lattice_sum`) applies to the partial sums over the boxes `|j| ≤ N`, which
converge almost surely to `V - E[V]`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem measurable_dot_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {f k : Ω → Vec d}
    (hf : Measurable f) (hk : Measurable k) : Measurable fun ω => dot (f ω) (k ω) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hk)

private theorem euclideanSq_nonneg_s (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem abs_apply_le_euclideanNorm_c (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem abs_dot_le_of_le_one {u v : Vec d} (hu : euclideanNorm u ≤ 1) :
    |dot u v| ≤ euclideanNorm v :=
  (abs_dot_le_euclideanNorm_mul_euclideanNorm u v).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu)

/-! ## Locality of the cell pieces -/

section Random

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {D : CoefficientField d Λ → Vec d → Vec d → Vec d} {ρ M : ℝ}

private theorem localSigma_le_c (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le u.1 le_rfl

private theorem measurable_section_right_c {m : MeasurableSpace (CoefficientField d Λ)}
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {F : CoefficientField d Λ × β → γ} (hF : Measurable[m.prod inferInstance] F) (b : β) :
    Measurable[m] fun a => F (a, b) := by
  let _ : MeasurableSpace (CoefficientField d Λ) := m
  exact hF.comp measurable_prodMk_right

/-- **The hypotheses of Steps 2-3 on the random kernel**: the law, the field `g` (measurable,
`F(B₁(z))`-measurable at every `z`) and the kernel `D(a, y, z)` (jointly measurable,
`F(B_ρ(y)) ⊗ Borel`-measurable in `(a, z)` for each `y`, as (9.10)), and `IsCellKernel` for every
coefficient field. -/
structure IsRandomCellKernel (P : Measure (CoefficientField d Λ)) (ρ M : ℝ)
    (g : CoefficientField d Λ → Vec d → Vec d)
    (D : CoefficientField d Λ → Vec d → Vec d → Vec d) : Prop where
  law : LawHypotheses P
  measurable_g : Measurable fun p : CoefficientField d Λ × Vec d => g p.1 p.2
  local_g : ∀ z, Measurable[localSigma (ball z 1)] fun a => g a z
  measurable : Measurable fun p : CoefficientField d Λ × Vec d × Vec d => D p.1 p.2.1 p.2.2
  local_D : ∀ y, Measurable[(localSigma (ball y ρ)).prod inferInstance]
    fun p : CoefficientField d Λ × Vec d => D p.1 y p.2
  cell : ∀ a, IsCellKernel ρ M (g a) (D a)

/-- `(a, y) ↦ cellFlux(a, y)` is jointly measurable. -/
theorem IsRandomCellKernel.measurable_cellFlux (hk : IsRandomCellKernel P ρ M g D) (L : ℝ)
    (j : LatticeIndex d) :
    Measurable fun p : CoefficientField d Λ × Vec d => cellFlux (g p.1) (D p.1) L j p.2 := by
  have hm : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      (latticeCell L j).indicator (fun z => dot (g q.1.1 z) (D q.1.1 q.1.2 z)) q.2 := by
    refine Measurable.indicator ?_ ((measurableSet_latticeCell L j).preimage measurable_snd)
    exact measurable_dot_c (hk.measurable_g.comp (measurable_fst.fst.prodMk measurable_snd))
      (hk.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have e : (fun p : CoefficientField d Λ × Vec d => cellFlux (g p.1) (D p.1) L j p.2) =
      fun p => ∫ z, (latticeCell L j).indicator
        (fun z => dot (g p.1 z) (D p.1 p.2 z)) z := funext fun p => by
    rw [cellFlux, integral_indicator (measurableSet_latticeCell L j)]
  rw [e]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- **The cell piece is almost surely local** (AKM.txt 22296-22298, "the measurability follows from
(9.10) and the definition of w"): with `L = 4ρ`, the piece
`∫ cellFlux_j (K - c)` is almost surely equal to an `F(Q_j)`-measurable random variable, `Q_j` the
cube of side `2L` around `L j`. Each integrand `g(z)·D(y, z)` with `z` in the cell and `y` within
`L/2 + ρ` of `L j` (in each coordinate) is `F(B₁(z) ∪ B_ρ(y))`-measurable, and
`exists_stronglyMeasurable_ae_eq_integral` is applied twice (in `z`, then in `y`). -/
theorem IsRandomCellKernel.exists_local_cellPiece (hk : IsRandomCellKernel P ρ M g D)
    (hρ : 1 ≤ ρ) (hM : 0 ≤ M) {K : Vec d → ℝ} (hKm : Measurable K) (hK : Integrable K)
    (j : LatticeIndex d) (c : ℝ) :
    ∃ Y : CoefficientField d Λ → ℝ,
      StronglyMeasurable[localSigma (cube ((4 * ρ) • latticeShift j) (2 * (4 * ρ)))] Y ∧
      (fun a => ∫ y, cellFlux (g a) (D a) (4 * ρ) j y * (K y - c)) =ᵐ[P] Y := by
  have : IsProbabilityMeasure P := hk.law.1
  set L := 4 * ρ with hLdef
  set U := cube (L • latticeShift j) (2 * L) with hUdef
  set N := cube (L • latticeShift j) (L + 2 * ρ) with hNdef
  set C := latticeCell L j with hCdef
  have hm : localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) :=
    localSigma_le_c U
  have hNm : MeasurableSet N := measurableSet_cube _ _
  have hCm : MeasurableSet C := measurableSet_latticeCell L j
  -- the balls lie in `U`
  have hUz : ∀ z ∈ C, ball z 1 ⊆ U := fun z hz x hx i => by
    obtain ⟨h1, h2⟩ := hz i
    have h3 := (abs_apply_le_euclideanNorm_c (x - z) i).trans_lt hx
    simp only [Pi.sub_apply] at h3
    simp only [Pi.smul_apply, latticeShift, smul_eq_mul]
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  have hUy : ∀ y ∈ N, ball y ρ ⊆ U := fun y hy x hx i => by
    have h1 := hy i
    have h3 := (abs_apply_le_euclideanNorm_c (x - y) i).trans_lt hx
    simp only [Pi.sub_apply] at h3
    simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at h1 ⊢
    rw [abs_lt] at h1 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  -- the integral over `y ∈ N`
  have e : (fun a => ∫ y, cellFlux (g a) (D a) L j y * (K y - c)) =
      fun a => ∫ y, cellFlux (g a) (D a) L j y * (K y - c) ∂(volume.restrict N) :=
    funext fun a => (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [cellFlux_eq_zero_of_notMem (hk.cell a) j hy, zero_mul]).symm
  rw [e]
  have hKN : ∫⁻ y in N, ENNReal.ofReal |K y - c| ≠ ⊤ := by
    have hNfin : volume N ≠ ⊤ := by
      rw [volume_cube_eq_ofReal_pow]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hi : IntegrableOn (fun y => K y - c) N := hK.integrableOn.sub (integrableOn_const hNfin)
    refine (lt_of_le_of_lt (le_of_eq ?_) hi.2).ne
    exact lintegral_congr fun y => (Real.enorm_eq_ofReal_abs _).symm
  refine exists_stronglyMeasurable_ae_eq_integral (m := localSigma U) hm
    ((hk.measurable_cellFlux L j).mul (hKm.comp measurable_snd |>.sub_const c)) ?_
    (B := M * (∫⁻ y in N, ENNReal.ofReal |K y - c|).toReal) fun a => ?_
  · -- each `y ∈ N`: the inner integral over the cell
    filter_upwards [ae_restrict_mem hNm] with y hy
    have hφ : Measurable (Function.uncurry fun a z => dot (g a z) (D a y z)) :=
      measurable_dot_c hk.measurable_g
        (hk.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    obtain ⟨Y', hY'm, hY'eq⟩ := exists_stronglyMeasurable_ae_eq_integral (m := localSigma U) hm
      (P := P) (μ := volume.restrict C) hφ (B := M) (by
        filter_upwards [ae_restrict_mem hCm] with z hz
        refine (Measurable.aestronglyMeasurable ?_)
        refine measurable_dot_c (mΩ := localSigma U) ?_ ?_
        · exact (hk.local_g z).mono (monotone_localSigma (hUz z hz)) le_rfl
        · exact (measurable_section_right_c (hk.local_D y) z).mono
            (monotone_localSigma (hUy y hy)) le_rfl) fun a => by
        refine le_trans (lintegral_mono_ae ?_) ((setLIntegral_le_lintegral _ _).trans
          ((hk.cell a).lintegral_le y))
        filter_upwards [ae_restrict_of_ae (hk.cell a).norm_h] with z hz
        exact ENNReal.ofReal_le_ofReal (abs_dot_le_of_le_one hz)
    exact ⟨fun a => Y' a * (K y - c), hY'm.mul_const _, hY'eq.mono fun a ha =>
      congrArg (fun v => v * (K y - c)) ha⟩
  · calc ∫⁻ y in N, ENNReal.ofReal |cellFlux (g a) (D a) L j y * (K y - c)|
        ≤ ∫⁻ y in N, ENNReal.ofReal M * ENNReal.ofReal |K y - c| := lintegral_mono fun y => by
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
          gcongr
          exact abs_cellFlux_le (hk.cell a) hM L j y
      _ = ENNReal.ofReal (M * (∫⁻ y in N, ENNReal.ofReal |K y - c|).toReal) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hM,
            ENNReal.ofReal_toReal hKN]

end Random

/-! ## Lemma A.12 on the cell pieces -/

section Sum

/-- The pairing `V(a) = ∫ (∫ g(a, z)·D(a, y, z) dz) K(y) dy`: with `D = ∇_z P_r(t, ·, ·)` it is
`-∫ u'(r, t, y) K(y) dy` ((9.22); the book's `∫∫ w(r, t, y, z) P̄(s, y) dz dy`). -/
def fluxPairing (g : CoefficientField d Λ → Vec d → Vec d)
    (D : CoefficientField d Λ → Vec d → Vec d → Vec d) (K : Vec d → ℝ)
    (a : CoefficientField d Λ) : ℝ :=
  ∫ y, (∫ z, dot (g a z) (D a y z)) * K y

theorem monotone_latticeBox : Monotone (latticeBox d) := fun N N' hNN' k hk => by
  rw [mem_latticeBox] at hk ⊢
  exact fun i => (hk i).trans (by exact_mod_cast hNN')

theorem exists_mem_latticeBox (k : LatticeIndex d) : ∃ N, k ∈ latticeBox d N := by
  refine ⟨Finset.univ.sup fun i => (k i).natAbs, ?_⟩
  rw [mem_latticeBox]
  intro i
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)

theorem measurable_fluxPairing {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {D : CoefficientField d Λ → Vec d → Vec d → Vec d}
    {ρ M : ℝ} (hk : IsRandomCellKernel P ρ M g D) {K : Vec d → ℝ} (hKm : Measurable K) :
    Measurable (fluxPairing g D K) := by
  have h1 : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (g q.1.1 q.2) (D q.1.1 q.1.2 q.2) :=
    measurable_dot_c (hk.measurable_g.comp (measurable_fst.fst.prodMk measurable_snd))
      (hk.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have h2 : Measurable fun p : CoefficientField d Λ × Vec d =>
      (∫ z, dot (g p.1 z) (D p.1 p.2 z)) * K p.2 :=
    h1.stronglyMeasurable.integral_prod_right'.measurable.mul (hKm.comp measurable_snd)
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

/-- **Steps 2-3 of Lemma 9.7, the core** (AKM.txt 22234-22360): there is `C(d)` such that for a
random kernel `D` with `IsRandomCellKernel P ρ M g D` (`ρ ≥ 1`, `M > 0`) and `K ∈ H¹` on every cube
with `∫ |∇K|² ≤ Γ`,
`|V - E[V]| ≤ O₂(C M ρ (ρ^d Γ)^{1/2})` for the pairing `V = ∫ (∫ g·D(y, ·)) K(y) dy`.

The book: (9.35), (9.36), the Poincaré inequality on `z + 3r□₀`, Lemma A.12 on the `3^d`
sublattices and Hölder's inequality. Here the cells have side `L = 4ρ` (so that the pieces are
local to the cubes of `centeredOsBound_sum_of_localSigma_cube` and its colour classes replace the
sublattices), the Poincaré inequality is the `L²` one (1.43) on the cube `Q_j` of side `2L`, with
Cauchy–Schwarz on `Q_j`, and the overlap of the cubes `Q_j` is `3^d`. The pieces are made
`F(Q_j)`-measurable up to a null set (`IsRandomCellKernel.exists_local_cellPiece`), clamped and
centered; their scales get a positive term `B₀ w_j` (`w_j² = ∫_{cell j} P̄_1`) so that every scale
is positive, as Lemma A.12 requires.

Differences of form: the cells of side `4r` with the colour classes of Lemma A.12 in place of the
`3^d` sublattices, and the `L²` Poincaré inequality after Cauchy–Schwarz in place of the `L¹`
Poincaré inequality and Hölder. Filled gaps: the positive scales `B₀ w_j`, and the infinite lattice
sum through finite sums and the almost sure limit (`osBound_abs_of_tendsto_lattice_sum`). -/
theorem exists_osBound_fluxPairing_sub :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d)
      (D : CoefficientField d Λ → Vec d → Vec d → Vec d) (ρ M : ℝ) (K : Vec d → ℝ)
      (DK : Vec d → Vec d) (Γ : ℝ),
      IsRandomCellKernel P ρ M g D → 1 ≤ ρ → 0 < M → 0 < Γ → Measurable K → Integrable K →
      (∀ (z : Vec d) (R : ℝ), 0 < R → H1 (cube z R) K DK) →
      ∫⁻ y, ENNReal.ofReal (euclideanSq (DK y)) ≤ ENNReal.ofReal Γ →
      OsBound P (fun a => |fluxPairing g D K a - ∫ a', fluxPairing g D K a' ∂P|) 2
        (C * M * ρ * Real.sqrt (ρ ^ d * Γ)) := by
  obtain ⟨C₀, hC₀, hcent⟩ := exists_centeredOsBound_of_abs_le (s := 2) (by norm_num) le_rfl
  set CP := cubePoincareConstant d + 1 with hCPdef
  have hCP0 : 0 < CP := by have := cubePoincareConstant_nonneg d; linarith
  set A : ℝ := 10 * (8 ^ (d + 2) * CP * 3 ^ d) with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(8 : ℝ) ^ (2 : ℝ)⁻¹ * (4 * (Real.sqrt (2 * 4 ^ d) * (C₀ * Real.sqrt A))),
    by positivity, ?_⟩
  intro P g D ρ M K DK Γ hk hρ hM hΓ hKm hK hH1 hDK
  have : IsProbabilityMeasure P := hk.law.1
  have hρ0 : 0 < ρ := by linarith
  set L := 4 * ρ with hLdef
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hρL : 2 * ρ ≤ L := by linarith
  -- the cubes `Q_j`
  set Q : LatticeIndex d → Set (Vec d) := fun j => cube (L • latticeShift j) (2 * L) with hQdef
  have hQm : ∀ j, MeasurableSet (Q j) := fun j => measurableSet_cube _ _
  have hQvol : ∀ j, volume (Q j) = ENNReal.ofReal (2 * L) ^ d := fun j =>
    volume_cube_eq_ofReal_pow _ _
  have hQfin : ∀ j, volume (Q j) ≠ ⊤ := fun j => by
    rw [hQvol]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hQ0 : ∀ j, volume (Q j) ≠ 0 := fun j => by
    rw [hQvol]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQreal : ∀ j, volume.real (Q j) = (2 * L) ^ d := fun j => by
    rw [measureReal_def, hQvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  set cK : LatticeIndex d → ℝ := fun j => ⨍ y in Q j, K y with hcKdef
  set θ : LatticeIndex d → ℝ := fun j => M * ∫ y in Q j, |K y - cK j| with hθdef
  set X : LatticeIndex d → CoefficientField d Λ → ℝ :=
    fun j a => ∫ y, cellFlux (g a) (D a) L j y * (K y - cK j) with hXdef
  set V := fluxPairing g D K with hVdef
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => mul_nonneg hM.le (integral_nonneg fun y => abs_nonneg _)
  -- the cell pieces sum to `V`, and their bounds
  have hXsum : ∀ a, HasSum (fun j => X j a) (V a) := fun a => by
    have h := hasSum_integral_cellFlux_mul (hk.cell a) hL hK
    have e : (fun j => X j a) = fun j => ∫ y, cellFlux (g a) (D a) L j y * K y := funext fun j =>
      integral_cellFlux_mul_sub (hk.cell a) hM.le hL hρ0 hK j (cK j)
    rw [e]
    exact h
  have hXb : ∀ j a, |X j a| ≤ θ j := fun j a =>
    abs_integral_cellFlux_mul_sub_le (hk.cell a) hM.le hρL hK j (cK j)
  have hXm : ∀ j, Measurable (X j) := fun j =>
    ((hk.measurable_cellFlux L j).mul
      ((hKm.comp measurable_snd).sub_const _)).stronglyMeasurable.integral_prod_right'.measurable
  -- `θ` is summable: `θ_j ≤ 2 M ∫_{Q_j} |K|`
  have hθK : ∀ j, θ j ≤ 2 * M * ∫ y in Q j, |K y| := fun j => by
    have hKQ : IntegrableOn K (Q j) := hK.integrableOn
    have hc : IntegrableOn (fun _ : Vec d => cK j) (Q j) := integrableOn_const (hQfin j)
    have h1 : ∫ y in Q j, |K y - cK j| ≤ ∫ y in Q j, (|K y| + |cK j|) :=
      integral_mono (hKQ.sub hc).abs (hKQ.abs.add hc.abs) fun y => abs_sub _ _
    have h2 : ∫ y in Q j, (|K y| + |cK j|) = (∫ y in Q j, |K y|) + volume.real (Q j) * |cK j| := by
      rw [integral_add hKQ.abs hc.abs, setIntegral_const, smul_eq_mul]
    have h3 : volume.real (Q j) * |cK j| ≤ ∫ y in Q j, |K y| := by
      have hv : 0 ≤ volume.real (Q j) := measureReal_nonneg
      rw [← abs_of_nonneg hv, ← abs_mul, ← setIntegral_eq_volume_mul_setAverage (hQ0 j) (hQfin j)]
      exact abs_integral_le_integral_abs
    simp only [hθdef]
    nlinarith [hM.le]
  have hKQs : Summable fun j => ∫ y in Q j, |K y| := by
    have hfin : ∑' j, ∫⁻ y in Q j, ‖K y‖ₑ ≠ ⊤ :=
      ((tsum_setLIntegral_cube_le hL fun y => ‖K y‖ₑ).trans_lt
        (ENNReal.mul_lt_top (by simp) hK.2)).ne
    refine (ENNReal.summable_toReal hfin).congr fun j => ?_
    rw [← integral_norm_eq_lintegral_enorm hK.1.restrict]
    rfl
  have hθs : Summable θ :=
    Summable.of_nonneg_of_le hθ0 hθK (hKQs.mul_left (2 * M))
  -- the expectations
  have hEX : HasSum (fun j => ∫ a, X j a ∂P) (∫ a, V a ∂P) := by
    have hf' : ∑' j, ∫⁻ a, ‖X j a‖ₑ ∂P ≠ ⊤ := by
      refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_)
        (ENNReal.ofReal_tsum_of_nonneg hθ0 hθs ▸ ENNReal.ofReal_lt_top)).ne
      calc ∫⁻ a, ‖X j a‖ₑ ∂P ≤ ∫⁻ _a, ENNReal.ofReal (θ j) ∂P := lintegral_mono fun a => by
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hXb j a)
        _ = ENNReal.ofReal (θ j) := by simp
    have hint := integral_tsum (fun j => (hXm j).aestronglyMeasurable) hf'
    have e : (fun a => ∑' j, X j a) = V := funext fun a => (hXsum a).tsum_eq
    rw [e] at hint
    rw [hint]
    refine (Summable.of_norm_bounded hθs fun j => ?_).hasSum
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (Eventually.of_forall fun a => (Real.norm_eq_abs (X j a)).trans_le (hXb j a))
    simpa using h
  -- the local versions, clamped and centered
  have hloc := fun j => hk.exists_local_cellPiece hρ hM.le hKm hK j (cK j)
  choose Y hYm hYeq using hloc
  set cl : LatticeIndex d → ℝ → ℝ := fun j v => max (min v (θ j)) (-θ j) with hcldef
  have hclc : ∀ j, Continuous (cl j) := fun j => by fun_prop
  set Z : LatticeIndex d → CoefficientField d Λ → ℝ :=
    fun j a => cl j (Y j a) - ∫ a', X j a' ∂P with hZdef
  have hZm : ∀ j, Measurable[localSigma (Q j)] (Z j) := fun j =>
    ((hclc j).measurable.comp (hYm j).measurable).sub_const _
  have hZm' : ∀ j, Measurable (Z j) := fun j =>
    (hZm j).mono (localSigma_le_c _) le_rfl
  have hZae : ∀ j, ∀ᵐ a ∂P, Z j a = X j a - ∫ a', X j a' ∂P := fun j =>
    (hYeq j).mono fun a ha => by
      simp only [hZdef, hcldef]
      rw [← ha]
      have := abs_le.1 (hXb j a)
      rw [min_eq_left this.2, max_eq_left this.1]
  have hEXb : ∀ j, |∫ a, X j a ∂P| ≤ θ j := fun j => by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (Eventually.of_forall fun a => (Real.norm_eq_abs (X j a)).trans_le (hXb j a))
    simpa using h
  have hZb : ∀ j a, |Z j a| ≤ 2 * θ j := fun j a => by
    have h1 : |cl j (Y j a)| ≤ θ j := abs_le.2
      ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hθ0 j])⟩
    calc |Z j a| ≤ |cl j (Y j a)| + |∫ a', X j a' ∂P| := abs_sub _ _
      _ ≤ 2 * θ j := by linarith [hEXb j]
  have hXi : ∀ j, Integrable (X j) P := fun j =>
    (integrable_const (θ j)).mono' (hXm j).aestronglyMeasurable
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (hXb j a))
  have hZ0 : ∀ j, ∫ a, Z j a ∂P = 0 := fun j => by
    rw [integral_congr_ae (hZae j), integral_sub (hXi j) (integrable_const _)]
    simp
  -- positive weights `w_j² = ∫_{cell j} P̄_1`, `∑ w_j² ≤ 1`
  set ψ : Vec d → ℝ := homogenizedHeatKernel (1 : Mat d) 1 with hψdef
  have hψb : HomogenizedMatrixBounds (1 : Mat d) 1 := homogenizedMatrixBounds_one (Λ := 1) le_rfl
  have hψi : Integrable ψ := integrable_homogenizedHeatKernel Matrix.transpose_one hψb one_pos
  have hψ1 : ∫ y, ψ y = 1 := integral_homogenizedHeatKernel Matrix.transpose_one hψb one_pos
  have hψpos : ∀ y, 0 < ψ y := fun y => by
    simp only [hψdef, homogenizedHeatKernel, Matrix.det_one, Real.one_rpow, mul_one]
    positivity
  set w : LatticeIndex d → ℝ := fun j => Real.sqrt (∫ y in latticeCell L j, ψ y) with hwdef
  have hwpos : ∀ j, 0 < w j := fun j => by
    refine Real.sqrt_pos.2 ?_
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (hψpos y).le) hψi.integrableOn).2 ?_
    have hsupp : Function.support ψ ∩ latticeCell L j = latticeCell L j :=
      Set.inter_eq_right.2 fun y _ => (hψpos y).ne'
    rw [hsupp]
    have hsub : cube (L • latticeShift j) L ⊆ latticeCell L j := fun y hy i => by
      have := hy i
      simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at this
      rw [abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [volume_cube_eq_ofReal_pow]
    exact pos_iff_ne_zero.2 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hL).ne')
  have hw2 : ∀ N, ∑ k ∈ latticeBox d N, w k ^ 2 ≤ 1 := fun N => by
    have e : ∀ k, w k ^ 2 = ∫ y in latticeCell L k, ψ y := fun k =>
      Real.sq_sqrt (integral_nonneg fun y => (hψpos y).le)
    simp_rw [e]
    rw [← integral_biUnion_finset (latticeBox d N) (fun k _ => measurableSet_latticeCell L k)
      (fun k _ k' _ hkk' => pairwise_disjoint_latticeCell hL hkk')
      (fun k _ => hψi.integrableOn), ← hψ1]
    exact setIntegral_le_integral hψi (Eventually.of_forall fun y => (hψpos y).le)
  -- `∑ θ_j² ≤ T` by the Poincaré inequality (1.43) and Cauchy–Schwarz on `Q_j`
  set T : ℝ := M ^ 2 * (2 * L) ^ d * (CP * (2 * L) ^ 2) * (3 ^ d * Γ) with hTdef
  have hT0 : 0 < T := by positivity
  have hcs : Continuous (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot
    fun_prop
  have hθsq : ∀ k, θ k ^ 2 ≤
      M ^ 2 * (2 * L) ^ d * (CP * (2 * L) ^ 2) * ∫ y in Q k, euclideanSq (DK y) := fun k => by
    have hH := hH1 (L • latticeShift k) (2 * L) (by positivity)
    have hPo := setIntegral_sq_sub_setAverage_le (L • latticeShift k) (by positivity) hH
    have : IsFiniteMeasure (volume.restrict (Q k)) := isFiniteMeasure_restrict.2 (hQfin k)
    have hmem : MemLp (fun y => |K y - cK k|) 2 (volume.restrict (Q k)) := by
      have h1 : MemLp (fun y => K y - cK k) 2 (volume.restrict (Q k)) :=
        hH.1.sub (memLp_const _)
      simpa only [Real.norm_eq_abs] using h1.norm
    have hCS := sq_setIntegral_mul_le (U := Q k) hmem (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, sq_abs, setIntegral_const, smul_eq_mul] at hCS
    rw [hQreal k] at hCS
    have hE0 : 0 ≤ ∫ y in Q k, euclideanSq (DK y) :=
      integral_nonneg fun y => euclideanSq_nonneg_s (DK y)
    have hPo' : ∫ y in Q k, (K y - cK k) ^ 2 ≤ CP * (2 * L) ^ 2 * ∫ y in Q k, euclideanSq (DK y) :=
      hPo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)) hE0)
    have hpow : 0 ≤ (2 * L) ^ d := by positivity
    calc θ k ^ 2 = M ^ 2 * (∫ y in Q k, |K y - cK k|) ^ 2 := by simp only [hθdef]; ring
      _ ≤ M ^ 2 * ((∫ y in Q k, (K y - cK k) ^ 2) * (2 * L) ^ d) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
      _ ≤ M ^ 2 * ((CP * (2 * L) ^ 2 * ∫ y in Q k, euclideanSq (DK y)) * (2 * L) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPo' hpow) (sq_nonneg M)
      _ = _ := by ring
  have hDKsum : ∀ N, ∑ k ∈ latticeBox d N, ∫ y in Q k, euclideanSq (DK y) ≤ 3 ^ d * Γ := by
    intro N
    have htot : ∑' j, ∫⁻ y in Q j, ENNReal.ofReal (euclideanSq (DK y)) ≤
        3 ^ d * ENNReal.ofReal Γ := by
      refine (tsum_setLIntegral_cube_le hL fun y => ENNReal.ofReal (euclideanSq (DK y))).trans ?_
      gcongr
    have hne : ∀ k, ∫⁻ y in Q k, ENNReal.ofReal (euclideanSq (DK y)) ≠ ⊤ := fun k =>
      ((ENNReal.le_tsum k).trans htot |>.trans_lt (ENNReal.mul_lt_top (by simp)
        ENNReal.ofReal_lt_top)).ne
    have e : ∀ k, ∫ y in Q k, euclideanSq (DK y) =
        (∫⁻ y in Q k, ENNReal.ofReal (euclideanSq (DK y))).toReal := fun k => by
      obtain ⟨-, hDKm, -⟩ := hH1 (L • latticeShift k) (2 * L) (by positivity)
      exact integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun y => euclideanSq_nonneg_s (DK y))
        (hcs.comp_aestronglyMeasurable hDKm.aestronglyMeasurable)
    simp_rw [e]
    rw [← ENNReal.toReal_sum fun k _ => hne k]
    have h3 : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal Γ = ENNReal.ofReal (3 ^ d * Γ) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← h3]
    exact (ENNReal.sum_le_tsum _).trans htot
  have hθ2 : ∀ N, ∑ k ∈ latticeBox d N, θ k ^ 2 ≤ T := fun N => by
    calc ∑ k ∈ latticeBox d N, θ k ^ 2
        ≤ ∑ k ∈ latticeBox d N,
            M ^ 2 * (2 * L) ^ d * (CP * (2 * L) ^ 2) * ∫ y in Q k, euclideanSq (DK y) :=
          Finset.sum_le_sum fun k _ => hθsq k
      _ = M ^ 2 * (2 * L) ^ d * (CP * (2 * L) ^ 2) *
            ∑ k ∈ latticeBox d N, ∫ y in Q k, euclideanSq (DK y) := by rw [Finset.mul_sum]
      _ ≤ T := mul_le_mul_of_nonneg_left (hDKsum N) (by positivity)
  -- the scales of the centered pieces
  set B₀ := Real.sqrt T with hB₀def
  have hB₀sq : B₀ ^ 2 = T := Real.sq_sqrt hT0.le
  have hB₀0 : 0 < B₀ := Real.sqrt_pos.2 hT0
  set b : LatticeIndex d → ℝ := fun k => 2 * θ k + B₀ * w k with hbdef
  have hb : ∀ k, 0 < b k := fun k => by
    have := hθ0 k
    have := mul_pos hB₀0 (hwpos k)
    simp only [hbdef]
    linarith
  have hcentk : ∀ k, CenteredOsBound P (Z k) 2 (C₀ * b k) := fun k =>
    hcent P (Z k) (b k) (hZm' k) (hb k) (fun a => (hZb k a).trans (by
      have := mul_pos hB₀0 (hwpos k)
      simp only [hbdef]
      linarith)) (hZ0 k)
  set S : ℝ := (C₀ * (M * ρ)) ^ 2 * (A * (ρ ^ d * Γ)) with hSdef
  have hS : ∀ N, ∑ k ∈ latticeBox d N, (C₀ * b k) ^ 2 ≤ S := fun N => by
    have hb2 : ∀ k, (C₀ * b k) ^ 2 ≤ C₀ ^ 2 * (8 * θ k ^ 2 + 2 * T * w k ^ 2) := fun k => by
      rw [mul_pow, ← hB₀sq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simp only [hbdef]
      nlinarith [sq_nonneg (2 * θ k - B₀ * w k)]
    calc ∑ k ∈ latticeBox d N, (C₀ * b k) ^ 2
        ≤ ∑ k ∈ latticeBox d N, C₀ ^ 2 * (8 * θ k ^ 2 + 2 * T * w k ^ 2) :=
          Finset.sum_le_sum fun k _ => hb2 k
      _ = C₀ ^ 2 * (8 * ∑ k ∈ latticeBox d N, θ k ^ 2 +
            2 * T * ∑ k ∈ latticeBox d N, w k ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C₀ ^ 2 * (8 * T + 2 * T * 1) := by
          have := hθ2 N
          have := hw2 N
          gcongr
      _ = S := by
          simp only [hSdef, hAdef, hTdef, hLdef]
          ring
  -- the partial sums over the boxes converge to `V - E[V]`
  have htend : Tendsto (latticeBox d) atTop atTop :=
    tendsto_atTop_finset_of_monotone monotone_latticeBox exists_mem_latticeBox
  have hlim : ∀ᵐ a ∂P, Tendsto (fun N => ∑ k ∈ latticeBox d N, Z k a) atTop
      (𝓝 (V a - ∫ a', V a' ∂P)) := by
    filter_upwards [ae_all_iff.2 hZae] with a ha
    have hs : HasSum (fun k => Z k a) (V a - ∫ a', V a' ∂P) := by
      rw [show (fun k => Z k a) = fun k => X k a - ∫ a', X k a' ∂P from funext ha]
      exact (hXsum a).sub hEX
    exact (show Tendsto (fun s : Finset (LatticeIndex d) => ∑ k ∈ s, Z k a) atTop
      (𝓝 (V a - ∫ a', V a' ∂P)) from hs).comp htend
  have hfinal := osBound_abs_of_tendsto_lattice_sum hk.law hL1 (X := Z)
    (θ := fun k => C₀ * b k) (s := 2) (S := S) (latticeBox d)
    (fun N => ⟨0, by rw [mem_latticeBox]; intro i; simp⟩) (fun k => hZm k) hcentk hS
    ((measurable_fluxPairing hk hKm).sub_const _) hlim
  refine hfinal.mono_scale (le_of_eq ?_)
  have hsqrtS : Real.sqrt S = C₀ * (M * ρ) * (Real.sqrt A * Real.sqrt (ρ ^ d * Γ)) := by
    rw [hSdef, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hA0]
  rw [hsqrtS]
  ring

end Sum

end QSH
