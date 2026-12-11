import QuantitativeStochasticHomogenization.AppE.PropositionE3Subsolution
import QuantitativeStochasticHomogenization.AppE.PropositionE3Bridges
import QuantitativeStochasticHomogenization.AppE.PropositionE3Oscillation

/-!
# Proposition E.3: the weak Harnack inequality for the truncations, up to the top time `t₁`

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory. Its weak Harnack step
(`TruncationWeakHarnack`, AppE/PropositionE3Oscillation.lean) is proved here on the cylinders
`B_r(c) × (T - r², T]` with `t₀ ≤ T - r²` and `T < t₁`, in its two cases:

* `truncWeakHarnack_crossing`: `ψ ≤ k` on the part of the cylinder in `Ω = U × (t₀, t₁)`; the
  library weak Harnack inequality (`weakHarnack_cylinder_measure`) for the nonnegative weak
  supersolution `M - k - 1_U (u - k)₊` (`constSubPar_truncPar_isParabolicWeakSupersolution`);
* `truncWeakHarnack_interior`: `B_r(c) ⊆ U`; the same inequality for `M - u`.

with `ae_upperWindow_of_weakHarnack` (the library inequality read on `v = m - f`). Then:

* `truncationWeakHarnack_inner`: both alternatives of `TruncationWeakHarnack` on `Q_ρ(z)` with
  `t₀ ≤ z_t - ρ²` and `z_t < t₁`, with `C = C_WH η^{-1/p}`; `ψ ≤ k` at the top time `z_t` by the
  continuity of `ψ`;
* `truncationWeakHarnack_top`: from the cylinders with `z_t < t₁` to those with `z_t ≤ t₁`, by
  exhaustion of `Q_ρ(z)` with `η/2` in place of `η`. The cylinders crossing `t₀` are in
  AppE/PropositionE3TruncInitial.lean.

CORRESPONDENCE: no line of AKM states these lemmas; they are inputs of the weak Harnack
inequality behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E3

open PDE PDE.Parabolic.Rescale

variable {d : ℕ} {Λ : ℝ}

theorem euclideanBall_isOpen (c : Vec d) {r : ℝ} (hr : 0 < r) : IsOpen (euclideanBall c r) := by
  rw [← ball_eq_euclideanBall c hr]; exact isOpen_eball c r

theorem volume_euclideanBall_ne_top (c : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (euclideanBall c r) ≠ ⊤ := by
  rw [← ball_eq_euclideanBall c hr]; exact volume_ball_ne_top' c r

theorem volume_euclideanBall_prod_ne_top (c : Vec d) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    volume (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_euclideanBall_ne_top c hr) (by simp)

/-- **The weak Harnack inequality for a nonnegative weak supersolution `v ≥ 0` of the form
`v = m - f`**, read on `f`: if `f ≤ m - m'` on a fraction `η` of the lower window (as a measure
bound on `{m' ≤ v}`), then `m' η^{1/p} ≤ C (m - f)` a.e. on the upper window. -/
theorem ae_upperWindow_of_weakHarnack {p C : ℝ}
    (hWH : ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (T₀ : ℝ) (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Λ a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ∀ m η : ℝ, ENNReal.ofReal η * volume (lowerWindow c ρ T₀) ≤
          volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) →
        ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤
          ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
            (volume.restrict (upperWindow c ρ T₀)))
    (a : ParCoeffField d) (c : Vec d) {r : ℝ} (hr : 0 < r) (T : ℝ)
    (ha : IsParabolicCoeff 1 Λ a (euclideanBall c r) (Ioc (T - r ^ 2) T))
    (v : ParH1Function (euclideanBall c r) (Ioc (T - r ^ 2) T))
    (hv : IsParabolicWeakSupersolution a (euclideanBall c r) (Ioc (T - r ^ 2) T) v)
    (hpos : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)), 0 ≤ v.toFun z)
    (m η : ℝ) (hη : ENNReal.ofReal η * volume (lowerWindow c r T) ≤
      volume (lowerWindow c r T ∩ {z | m ≤ v.toFun z})) :
    ∀ᵐ z ∂(volume.restrict (upperWindow c r T)),
      ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤ ENNReal.ofReal C * ENNReal.ofReal (v.toFun z) := by
  have key := hWH a c r hr T (Ioc (T - r ^ 2) T) measurableSet_Ioc subset_rfl ha v hv hpos m η hη
  filter_upwards [ae_essInf_le (f := fun z => ENNReal.ofReal (v.toFun z))
    (μ := volume.restrict (upperWindow c r T))] with z hz
  exact key.trans (by gcongr)

section Crossing

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

/-- **The crossing case**: `ψ ≤ k` on `(B_r(c) ∩ U) × (T - r², T]`, `t₀ ≤ T - r²`, `T < t₁`,
`k ≤ M` and `u ≤ M` a.e. there. If `{z ∈ Ω → u ≤ k}` fills a fraction `η` of the lower window,
then `(M - k) η^{1/p} ≤ C (M - k - (u - k)₊)` a.e. on the part of the upper window in
`Ω = U × (t₀, t₁)`. -/
theorem truncWeakHarnack_crossing (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc (T - r ^ 2) T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {p C : ℝ}
    (hWH : ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (T₀ : ℝ) (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Λ a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ∀ m η : ℝ, ENNReal.ofReal η * volume (lowerWindow c ρ T₀) ≤
          volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) →
        ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤
          ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
            (volume.restrict (upperWindow c ρ T₀)))
    {M η : ℝ} (hkM : k ≤ M)
    (hM : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)),
      z ∈ U ×ˢ Ioo t₀ t₁ → u.toFun z ≤ M)
    (hη : ENNReal.ofReal η * volume (lowerWindow c r T) ≤
      volume (lowerWindow c r T ∩ {z | z ∈ U ×ˢ Ioo t₀ t₁ → u.toFun z ≤ k})) :
    ∀ᵐ z ∂(volume.restrict (upperWindow c r T)), z ∈ U ×ˢ Ioo t₀ t₁ →
      ENNReal.ofReal (M - k) * ENNReal.ofReal η ^ (1 / p) ≤
        ENNReal.ofReal C * ENNReal.ofReal (M - k - max (u.toFun z - k) 0) := by
  have hV := euclideanBall_isOpen c hr
  have hfin := volume_euclideanBall_prod_ne_top c hr T
  have hVfin := volume_euclideanBall_ne_top c hr
  set w := truncPar ψ u k hd hΛ a hUL hb hu hD hr hT0 hT1 hψk
  have hsup := constSubPar_truncPar_isParabolicWeakSupersolution ψ u k hd hΛ a hUL hb hu hD hr
    hT0 hT1 hψk hV measurableSet_Ioc hfin hVfin (M - k)
  have hcoef : IsParabolicCoeff 1 Λ (fun z : Vec d × ℝ => a z.1) (euclideanBall c r)
      (Ioc (T - r ^ 2) T) := by
    have h := isParabolicCoeff_coefficientField a (euclideanBall c r) (Ioc (T - r ^ 2) T)
    rwa [max_eq_left hΛ] at h
  have hv : ∀ z, (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z =
      M - k - truncExt U t₀ t₁ u.toFun k z := fun z => rfl
  have hpos : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)),
      0 ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z := by
    filter_upwards [hM] with z hz
    rw [hv]
    unfold truncExt
    by_cases hzΩ : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [indicator_of_mem hzΩ]
      have h1 := hz hzΩ
      have : max (u.toFun z - k) 0 ≤ M - k := max_le (by linarith) (by linarith)
      linarith
    · rw [indicator_of_notMem hzΩ]; linarith
  have hη' : ENNReal.ofReal η * volume (lowerWindow c r T) ≤ volume (lowerWindow c r T ∩
      {z | M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z}) := by
    refine hη.trans (measure_mono fun z hz => ⟨hz.1, ?_⟩)
    change M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z
    rw [hv]
    unfold truncExt
    by_cases hzΩ : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [indicator_of_mem hzΩ, max_eq_right (by linarith [hz.2 hzΩ])]; linarith
    · rw [indicator_of_notMem hzΩ]; linarith
  filter_upwards [ae_upperWindow_of_weakHarnack hWH _ c hr T hcoef _ hsup hpos (M - k) η hη']
    with z hz hzΩ
  rw [hv] at hz
  unfold truncExt at hz
  rwa [indicator_of_mem hzΩ] at hz

end Crossing

section Interior

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (u : ParH1Function U (Ioo t₀ t₁)) {c : Vec d} {r T : ℝ}

/-- **The interior case**: `B_r(c) ⊆ U`, `t₀ ≤ T - r²`, `T < t₁`, `u ≤ M` a.e. on
`B_r(c) × (T - r², T]`. If `{u ≤ k}` fills a fraction `η` of the lower window, then
`(M - k) η^{1/p} ≤ C (M - u)` a.e. on the upper window. -/
theorem truncWeakHarnack_interior (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hr : 0 < r) (hT0 : t₀ ≤ T - r ^ 2) (hT1 : T < t₁) (hBU : euclideanBall c r ⊆ U)
    {p C : ℝ}
    (hWH : ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (T₀ : ℝ) (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Λ a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ∀ m η : ℝ, ENNReal.ofReal η * volume (lowerWindow c ρ T₀) ≤
          volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) →
        ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤
          ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
            (volume.restrict (upperWindow c ρ T₀)))
    {k M η : ℝ}
    (hM : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)), u.toFun z ≤ M)
    (hη : ENNReal.ofReal η * volume (lowerWindow c r T) ≤
      volume (lowerWindow c r T ∩ {z | u.toFun z ≤ k})) :
    ∀ᵐ z ∂(volume.restrict (upperWindow c r T)),
      ENNReal.ofReal (M - k) * ENNReal.ofReal η ^ (1 / p) ≤
        ENNReal.ofReal C * ENNReal.ofReal (M - u.toFun z) := by
  have hV := euclideanBall_isOpen c hr
  have hfin := volume_euclideanBall_prod_ne_top c hr T
  have hVfin := volume_euclideanBall_ne_top c hr
  have hJ : Ioc (T - r ^ 2) T ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hT0.trans_lt hτ.1, hτ.2.trans_lt hT1⟩
  set w := restrictParH1Space hBU (restrictParH1Time hJ u)
  have hsolw := isParabolicWeakSolution_of_isParabolicSolution a hu
  have hsub : IsParabolicWeakSubsolution (fun z : Vec d × ℝ => a z.1) (euclideanBall c r)
      (Ioc (T - r ^ 2) T) w :=
    isParabolicWeakSubsolution_restrict hBU hJ fun φ _ => by
      obtain ⟨h1, h2⟩ := hsolw φ
      exact ⟨h1, h2.le⟩
  have hsup := constSubPar_isParabolicWeakSupersolution hΛ a hV measurableSet_Ioc hfin hVfin M w
    hsub
  have hcoef : IsParabolicCoeff 1 Λ (fun z : Vec d × ℝ => a z.1) (euclideanBall c r)
      (Ioc (T - r ^ 2) T) := by
    have h := isParabolicCoeff_coefficientField a (euclideanBall c r) (Ioc (T - r ^ 2) T)
    rwa [max_eq_left hΛ] at h
  have hv : ∀ z, (constSubPar hV measurableSet_Ioc hfin hVfin M w).toFun z = M - u.toFun z :=
    fun z => rfl
  have hpos : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)),
      0 ≤ (constSubPar hV measurableSet_Ioc hfin hVfin M w).toFun z := by
    filter_upwards [hM] with z hz
    rw [hv]; linarith
  have hη' : ENNReal.ofReal η * volume (lowerWindow c r T) ≤ volume (lowerWindow c r T ∩
      {z | M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin M w).toFun z}) := by
    refine hη.trans (measure_mono fun z hz => ⟨hz.1, ?_⟩)
    change M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin M w).toFun z
    rw [hv]
    have := hz.2
    simp only [mem_ofPred_eq] at this
    linarith
  filter_upwards [ae_upperWindow_of_weakHarnack hWH _ c hr T hcoef _ hsup hpos (M - k) η hη']
    with z hz
  rwa [hv] at hz

end Interior

section Inner

/-- **`TruncationWeakHarnack` on the cylinders inside the time interval**: for `Q_ρ(z)` with
`t₀ ≤ z_t - ρ²` and `z_t < t₁`, both alternatives of `TruncationWeakHarnack`, with
`C = C_WH η^{-1/p}` (`p`, `C_WH` from `weakHarnack_cylinder_measure`). The value of `ψ` at the
top time `z_t` (which `Q_ρ(z)` leaves out) is `≤ k` by the continuity of `ψ`. -/
theorem truncationWeakHarnack_inner (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : ParH1Function U (Ioo t₀ t₁))
      (a : CoefficientField d Λ), IsLipschitzDomain U → Bornology.IsBounded U →
      ContinuousOn ψ.toFun (U ×ˢ Ioo t₀ t₁) →
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      ∀ z : Vec d × ℝ, ∀ ρ : ℝ, 0 < ρ → t₀ ≤ z.2 - ρ ^ 2 → z.2 < t₁ → ∀ k M : ℝ,
      (backwardCylinder z.1 z.2 ρ ⊆ U ×ˢ Ioo t₀ t₁ ∨
        ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun w ≤ k) →
      k ≤ M →
      (∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁)), u.toFun w ≤ M) →
      ENNReal.ofReal η * volume (QSH.lowerWindow z ρ) ≤
        volume {w | w ∈ QSH.lowerWindow z ρ ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ k)} →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
        u.toFun w ≤ M - (M - k) / C := by
  obtain ⟨p, C, hp, hC, hWH⟩ := weakHarnack_cylinder_measure hd Λ hΛ
  have he0 : 0 < η ^ (1 / p) := Real.rpow_pos_of_pos hη _
  refine ⟨C / η ^ (1 / p), div_pos hC he0, ?_⟩
  intro U t₀ t₁ ψ u a hUL hb hψc hu hD z ρ hρ hT0 hT1 k M halt hkM hM hLW
  have hρ2 : 0 < ρ / 2 := by positivity
  have hρsq : 0 < ρ ^ 2 := by positivity
  have hUo : IsOpen U := hUL.1
  have hΩm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUo.measurableSet.prod measurableSet_Ioo
  have hLWeq : QSH.lowerWindow z ρ = lowerWindow z.1 ρ z.2 := by
    rw [show QSH.lowerWindow z ρ = ball z.1 (ρ / 2) ×ˢ Ioo (z.2 - 3 * ρ ^ 2 / 4) (z.2 - ρ ^ 2 / 2)
      from rfl, ball_eq_euclideanBall z.1 hρ2]
    rfl
  have hη' : ENNReal.ofReal η * volume (lowerWindow z.1 ρ z.2) ≤
      volume (lowerWindow z.1 ρ z.2 ∩ {w | w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ k}) := by
    rw [← hLWeq]; exact hLW
  -- `u ≤ M` on the cylinder with the top time
  have hnull : volume ((univ : Set (Vec d)) ×ˢ ({z.2} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hQm : MeasurableSet (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁) :=
    ((isOpen_eball z.1 ρ).measurableSet.prod measurableSet_Ioo).inter hΩm
  have hMall : ∀ᵐ w ∂volume, w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁ →
      u.toFun w ≤ M := (ae_restrict_iff' hQm).1 hM
  have hMc : ∀ᵐ w ∂(volume.restrict (euclideanBall z.1 ρ ×ˢ Ioc (z.2 - ρ ^ 2) z.2)),
      w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ M := by
    refine (ae_restrict_iff' ((euclideanBall_isOpen z.1 hρ).measurableSet.prod
      measurableSet_Ioc)).2 ?_
    filter_upwards [hMall, measure_eq_zero_iff_ae_notMem.1 hnull] with w hw hw0 hwB hwΩ
    have hne : w.2 ≠ z.2 := fun h => hw0 ⟨mem_univ _, h⟩
    refine hw ⟨⟨?_, hwB.2.1, lt_of_le_of_ne hwB.2.2 hne⟩, hwΩ⟩
    rw [ball_eq_euclideanBall z.1 hρ]; exact hwB.1
  -- the half cylinder lies in the upper window
  have hsubU : backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁ ⊆ upperWindow z.1 ρ z.2 :=
    fun w hw => by
      obtain ⟨⟨h1, h2a, h2b⟩, -⟩ := hw
      have h4 : z.2 - (ρ / 2) ^ 2 = z.2 - ρ ^ 2 / 4 := by ring
      rw [h4] at h2a
      refine ⟨?_, h2a, h2b.le⟩
      rw [← ball_eq_euclideanBall z.1 hρ2]; exact h1
  have hQ2m : MeasurableSet (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁) :=
    ((isOpen_eball z.1 (ρ / 2)).measurableSet.prod measurableSet_Ioo).inter hΩm
  have hM2 : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
      u.toFun w ≤ M :=
    ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (QSH.backwardCylinder_mono hρ2.le (by linarith))) hM
  -- from the `ℝ≥0∞` inequality to the real one
  have key : ∀ y : ℝ, ENNReal.ofReal (M - k) * ENNReal.ofReal η ^ (1 / p) ≤
      ENNReal.ofReal C * ENNReal.ofReal y → M - k = 0 ∨ (M - k) * η ^ (1 / p) / C ≤ y := by
    intro y h
    rw [ENNReal.ofReal_rpow_of_nonneg hη.le (by positivity), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff'] at h
    rcases h with h | h
    · right; rw [div_le_iff₀ hC]; linarith
    · left
      by_contra hne
      have h0 : 0 < M - k := lt_of_le_of_ne (sub_nonneg.2 hkM) (Ne.symm hne)
      have := mul_pos h0 he0
      linarith
  have hfin : M - (M - k) / (C / η ^ (1 / p)) = M - (M - k) * η ^ (1 / p) / C := by
    rw [div_div_eq_mul_div]
  rcases halt with hsub | hψ
  · -- interior: `B_ρ(z_x) ⊆ U`
    have hBU : euclideanBall z.1 ρ ⊆ U := fun x hx => by
      have hmem : (x, z.2 - ρ ^ 2 / 2) ∈ backwardCylinder z.1 z.2 ρ := by
        refine ⟨?_, by linarith, by linarith⟩
        rw [ball_eq_euclideanBall z.1 hρ]; exact hx
      exact (hsub hmem).1
    have hBIm : MeasurableSet (euclideanBall z.1 ρ ×ˢ Ioc (z.2 - ρ ^ 2) z.2) :=
      (euclideanBall_isOpen z.1 hρ).measurableSet.prod measurableSet_Ioc
    have hMi : ∀ᵐ w ∂(volume.restrict (euclideanBall z.1 ρ ×ˢ Ioc (z.2 - ρ ^ 2) z.2)),
        u.toFun w ≤ M := by
      filter_upwards [hMc, ae_restrict_mem hBIm] with w h hw
      exact h ⟨hBU hw.1, hT0.trans_lt hw.2.1, hw.2.2.trans_lt hT1⟩
    have hηi : ENNReal.ofReal η * volume (lowerWindow z.1 ρ z.2) ≤
        volume (lowerWindow z.1 ρ z.2 ∩ {w | u.toFun w ≤ k}) := by
      refine hη'.trans (measure_mono fun w hw => ⟨hw.1, ?_⟩)
      have hw' := lowerWindow_subset hρ (subset_rfl : Ioc (z.2 - ρ ^ 2) z.2 ⊆ _) hw.1
      exact hw.2 ⟨hBU hw'.1, hT0.trans_lt hw'.2.1, hw'.2.2.trans_lt hT1⟩
    have hcore := truncWeakHarnack_interior u hΛ a hu hρ hT0 hT1 hBU hWH hMi hηi
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubU hcore, hM2] with w hw hwM
    rw [hfin]
    rcases key _ hw with h0 | h1
    · rw [h0, zero_mul, zero_div, sub_zero]; exact hwM
    · linarith
  · -- crossing: `ψ ≤ k` on `Q_ρ(z) ∩ Ω`, and at the top time by continuity
    have hψk : ∀ w ∈ U ×ˢ Ioc (z.2 - ρ ^ 2) z.2, w.1 ∈ ball z.1 ρ → ψ.toFun w ≤ k := by
      intro w hw hwB
      rcases lt_or_eq_of_le hw.2.2 with hlt | heq
      · exact hψ w ⟨⟨hwB, hw.2.1, hlt⟩, hw.1, hT0.trans_lt hw.2.1, hlt.trans hT1⟩
      · have hwΩ : w ∈ U ×ˢ Ioo t₀ t₁ := ⟨hw.1, hT0.trans_lt hw.2.1, heq ▸ hT1⟩
        have hca : ContinuousAt ψ.toFun w :=
          hψc.continuousAt ((hUo.prod isOpen_Ioo).mem_nhds hwΩ)
        have hw' : ((w.1, z.2) : Vec d × ℝ) = w := by rw [← heq]
        have ht : Tendsto (fun s : ℝ => ((w.1, s) : Vec d × ℝ)) (𝓝[<] z.2) (𝓝 w) := by
          have h : Tendsto (fun s : ℝ => ((w.1, s) : Vec d × ℝ)) (𝓝 z.2) (𝓝 (w.1, z.2)) :=
            (continuous_const.prodMk continuous_id).tendsto z.2
          rw [hw'] at h
          exact h.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto (hca.tendsto.comp ht) ?_
        filter_upwards [Ioo_mem_nhdsLT (show z.2 - ρ ^ 2 < z.2 by linarith)] with s hs
        exact hψ (w.1, s) ⟨⟨hwB, hs⟩, hw.1, hT0.trans_lt hs.1, hs.2.trans hT1⟩
    have hcore := truncWeakHarnack_crossing ψ u k hd hΛ a hUL hb hu hD hρ hT0 hT1 hψk hWH hkM
      hMc hη'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubU hcore, hM2,
      ae_restrict_mem hQ2m] with w hw hwM hwS
    rw [hfin]
    rcases key _ (hw hwS.2) with h0 | h1
    · rw [h0, zero_mul, zero_div, sub_zero]; exact hwM
    · linarith [le_max_left (u.toFun w - k) 0]

end Inner

section Top

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} {u ψ : Vec d × ℝ → ℝ}

/-- **From the cylinders with top time `z_t < t₁` to those with top time `z_t ≤ t₁`**, with
`η/2` in place of `η` on the cylinders with `z_t < t₁`: `Q_ρ(z)` with `z_t = t₁` is exhausted by the
cylinders `Q_{r_n}(z_x, t₁ - 2ε_n)`, `r_n² = ρ² - 3ε_n`, `ε_n ↓ 0`, which lie in `Q_ρ(z)`, have
their lower windows in that of `Q_ρ(z)`, and whose half cylinders cover `Q_{ρ/2}(z)`. -/
theorem truncationWeakHarnack_top {η C : ℝ} (hη : 0 < η)
    (hin : ∀ z : Vec d × ℝ, ∀ ρ : ℝ, 0 < ρ → z.2 < t₁ → ∀ k M : ℝ,
      (backwardCylinder z.1 z.2 ρ ⊆ U ×ˢ Ioo t₀ t₁ ∨
        ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁, ψ w ≤ k) →
      k ≤ M →
      (∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁)), u w ≤ M) →
      ENNReal.ofReal (η / 2) * volume (QSH.lowerWindow z ρ) ≤
        volume {w | w ∈ QSH.lowerWindow z ρ ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u w ≤ k)} →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
        u w ≤ M - (M - k) / C)
    (z : Vec d × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hT1 : z.2 ≤ t₁) (k M : ℝ)
    (halt : backwardCylinder z.1 z.2 ρ ⊆ U ×ˢ Ioo t₀ t₁ ∨
      ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁, ψ w ≤ k)
    (hkM : k ≤ M)
    (hM : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁)), u w ≤ M)
    (hLW : ENNReal.ofReal η * volume (QSH.lowerWindow z ρ) ≤
      volume {w | w ∈ QSH.lowerWindow z ρ ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u w ≤ k)}) :
    ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
      u w ≤ M - (M - k) / C := by
  have hη2 : ENNReal.ofReal (η / 2) * volume (QSH.lowerWindow z ρ) ≤
      ENNReal.ofReal η * volume (QSH.lowerWindow z ρ) :=
    by gcongr; linarith
  rcases lt_or_eq_of_le hT1 with hlt | heq
  · exact hin z ρ hρ hlt k M halt hkM hM (hη2.trans hLW)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  -- the radii and times
  obtain ⟨ε, hεpos, hεle, hεanti, hεlim⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      (∀ n, ε n ≤ ρ ^ 2 / 4) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) := by
    refine ⟨fun n => ρ ^ 2 / 4 * (1 / ((n : ℝ) + 1)), fun n => by positivity, fun n => ?_,
      fun m n hmn => ?_, ?_⟩
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      nlinarith
    · have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
        (by positivity)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul (ρ ^ 2 / 4)
      rwa [mul_zero] at h
  obtain ⟨r, hrsq, hrpos, hrmono⟩ : ∃ r : ℕ → ℝ, (∀ n, r n ^ 2 = ρ ^ 2 - 3 * ε n) ∧
      (∀ n, 0 < r n) ∧ Monotone r :=
    ⟨fun n => Real.sqrt (ρ ^ 2 - 3 * ε n), fun n => Real.sq_sqrt (by linarith [hεle n]),
      fun n => Real.sqrt_pos.2 (by linarith [hεle n]),
      fun m n hmn => Real.sqrt_le_sqrt (by linarith [hεanti hmn])⟩
  have hrle : ∀ n, r n ≤ ρ := fun n => by nlinarith [hrsq n, hεpos n, hrpos n]
  have hnorm : ∀ v : Vec d, 0 ≤ euclideanNorm v := fun v => Real.sqrt_nonneg _
  -- the cylinders `Q_{r_n}(z_x, z_t - 2ε_n)` lie in `Q_ρ(z)`
  have hsubQ : ∀ n, backwardCylinder z.1 (z.2 - 2 * ε n) (r n) ⊆ backwardCylinder z.1 z.2 ρ :=
    fun n w hw => by
      obtain ⟨h1, h2a, h2b⟩ := hw
      change euclideanNorm (w.1 - z.1) < r n at h1
      refine ⟨show euclideanNorm (w.1 - z.1) < ρ by linarith [hrle n], ?_, ?_⟩
      · linarith [hrsq n, hεpos n]
      · linarith [hεpos n]
  -- the lower windows
  set LW := QSH.lowerWindow z ρ
  set LWn : ℕ → Set (Vec d × ℝ) := fun n => QSH.lowerWindow (z.1, z.2 - 2 * ε n) (r n)
  have hLWm : ∀ (y : Vec d × ℝ) (s : ℝ), MeasurableSet (QSH.lowerWindow y s) := fun y s =>
    (isOpen_eball y.1 (s / 2)).measurableSet.prod measurableSet_Ioo
  have hLWsub : ∀ n, LWn n ⊆ LW := fun n w hw => by
    obtain ⟨h1, h2, h3⟩ := hw
    refine ⟨by linarith [hrle n], ?_, ?_⟩
    · have := hrsq n; simp only at h2; nlinarith [hεpos n]
    · have := hrsq n; simp only at h3; nlinarith [hεpos n]
  have hLWmono : Monotone LWn := fun m n hmn w hw => by
    obtain ⟨h1, h2, h3⟩ := hw
    have hm := hrsq m
    have hn := hrsq n
    have he := hεanti hmn
    refine ⟨by linarith [hrmono hmn], ?_, ?_⟩
    · simp only at h2 ⊢; nlinarith
    · simp only at h3 ⊢; nlinarith
  have hLWeq : LW = lowerWindow z.1 ρ z.2 := by
    rw [show LW = ball z.1 (ρ / 2) ×ˢ Ioo (z.2 - 3 * ρ ^ 2 / 4) (z.2 - ρ ^ 2 / 2) from rfl,
      ball_eq_euclideanBall z.1 (by positivity : (0 : ℝ) < ρ / 2)]
    rfl
  have hLWtop : volume LW ≠ ⊤ := by rw [hLWeq]; exact volume_lowerWindow_ne_top z.1 hρ z.2
  have hLW0 : volume LW ≠ 0 := by rw [hLWeq]; exact volume_lowerWindow_ne_zero z.1 hρ z.2
  -- `|LW \ LW_n| → 0`
  have hF : Tendsto (fun n => volume (LW \ LWn n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := volume) (s := fun n => LW \ LWn n)
      (fun n => ((hLWm z ρ).diff (hLWm _ _)).nullMeasurableSet)
      (fun m n hmn => sdiff_subset_sdiff_right (hLWmono hmn))
      ⟨0, ne_top_of_le_ne_top hLWtop (measure_mono sdiff_subset)⟩
    have hempty : (⋂ n, LW \ LWn n) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      have hw0 := mem_iInter.1 hw 0
      obtain ⟨h1, h2, h3⟩ := hw0.1
      have hd1 : 0 < ρ ^ 2 - 4 * euclideanNorm (w.1 - z.1) ^ 2 := by
        nlinarith [hnorm (w.1 - z.1)]
      have hev := hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < min (min ((ρ ^ 2 -
        4 * euclideanNorm (w.1 - z.1) ^ 2) / 3) (4 * (w.2 - (z.2 - 3 * ρ ^ 2 / 4))))
        (2 * (z.2 - ρ ^ 2 / 2 - w.2)) by
          refine lt_min (lt_min (by linarith) (by linarith)) (by linarith)))
      obtain ⟨n, hn⟩ := hev.exists
      have hb1 : ε n < (ρ ^ 2 - 4 * euclideanNorm (w.1 - z.1) ^ 2) / 3 :=
        lt_of_lt_of_le hn ((min_le_left _ _).trans (min_le_left _ _))
      have hb2 : ε n < 4 * (w.2 - (z.2 - 3 * ρ ^ 2 / 4)) :=
        lt_of_lt_of_le hn ((min_le_left _ _).trans (min_le_right _ _))
      have hb3 : ε n < 2 * (z.2 - ρ ^ 2 / 2 - w.2) := lt_of_lt_of_le hn (min_le_right _ _)
      refine (mem_iInter.1 hw n).2 ⟨?_, ?_, ?_⟩
      · change euclideanNorm (w.1 - z.1) < r n / 2
        nlinarith [hrsq n, hrpos n, hnorm (w.1 - z.1)]
      · simp only; nlinarith [hrsq n]
      · simp only; nlinarith [hrsq n]
    rw [hempty, measure_empty] at h
    exact h
  have hApos : 0 < ENNReal.ofReal (η / 2) * volume LW :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' hLW0
  have hAtop : ENNReal.ofReal (η / 2) * volume LW ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLWtop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hF _ hApos)
  -- the hypotheses on the inner cylinders, for `n ≥ N`
  have hinn : ∀ n, N ≤ n → ∀ᵐ w ∂(volume.restrict
      (backwardCylinder z.1 (z.2 - 2 * ε n) (r n / 2) ∩ U ×ˢ Ioo t₀ t₁)),
      u w ≤ M - (M - k) / C := fun n hn => by
    refine hin (z.1, z.2 - 2 * ε n) (r n) (hrpos n) (by simp only; linarith [hεpos n]) k M ?_ hkM
      (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ (hsubQ n)) hM) ?_
    · rcases halt with h | h
      · exact Or.inl fun w hw => h (hsubQ n hw)
      · exact Or.inr fun w hw => h w ⟨hsubQ n hw.1, hw.2⟩
    · have h1 : ENNReal.ofReal (η / 2) * volume (LWn n) ≤ ENNReal.ofReal (η / 2) * volume LW :=
        by gcongr; exact hLWsub n
      have h2 : ENNReal.ofReal η * volume LW =
          ENNReal.ofReal (η / 2) * volume LW + ENNReal.ofReal (η / 2) * volume LW := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
      have h3 : volume {w | w ∈ LW ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u w ≤ k)} ≤
          volume {w | w ∈ LWn n ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u w ≤ k)} + volume (LW \ LWn n) := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro w hw
        by_cases hwn : w ∈ LWn n
        · exact Or.inl ⟨hwn, hw.2⟩
        · exact Or.inr ⟨hw.1, hwn⟩
      refine ENNReal.le_of_add_le_add_right hAtop ?_
      calc ENNReal.ofReal (η / 2) * volume (LWn n) + ENNReal.ofReal (η / 2) * volume LW
          ≤ ENNReal.ofReal (η / 2) * volume LW + ENNReal.ofReal (η / 2) * volume LW :=
            by gcongr
        _ = ENNReal.ofReal η * volume LW := h2.symm
        _ ≤ _ := hLW
        _ ≤ _ := h3
        _ ≤ _ := by gcongr; exact hN n hn
  -- the half cylinders cover `Q_{ρ/2}(z)`
  have hcover : backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁ ⊆
      ⋃ n : ℕ, backwardCylinder z.1 (z.2 - 2 * ε (n + N)) (r (n + N) / 2) ∩ U ×ˢ Ioo t₀ t₁ := by
    intro w hw
    obtain ⟨⟨h1, h2a, h2b⟩, hwΩ⟩ := hw
    change euclideanNorm (w.1 - z.1) < ρ / 2 at h1
    have hd1 : 0 < ρ ^ 2 - 4 * euclideanNorm (w.1 - z.1) ^ 2 := by
      nlinarith [hnorm (w.1 - z.1)]
    have hev := (hεlim.eventually (gt_mem_nhds (show (0 : ℝ) <
      min ((ρ ^ 2 - 4 * euclideanNorm (w.1 - z.1) ^ 2) / 3) ((z.2 - w.2) / 2) from
        lt_min (by linarith) (by linarith)))).and (eventually_ge_atTop N)
    obtain ⟨n, hn, hnN⟩ := hev.exists
    have hb1 : ε n < (ρ ^ 2 - 4 * euclideanNorm (w.1 - z.1) ^ 2) / 3 :=
      lt_of_lt_of_le hn (min_le_left _ _)
    have hb2 : ε n < (z.2 - w.2) / 2 := lt_of_lt_of_le hn (min_le_right _ _)
    refine mem_iUnion.2 ⟨n - N, ?_⟩
    rw [Nat.sub_add_cancel hnN]
    refine ⟨⟨?_, ?_, ?_⟩, hwΩ⟩
    · change euclideanNorm (w.1 - z.1) < r n / 2
      nlinarith [hrsq n, hrpos n, hnorm (w.1 - z.1)]
    · nlinarith [hrsq n, hεpos n]
    · linarith
  refine ae_restrict_of_ae_restrict_of_subset hcover ?_
  rw [ae_restrict_iUnion_iff]
  exact fun n => hinn (n + N) (Nat.le_add_left N n)

end Top

end E3

end QSH
