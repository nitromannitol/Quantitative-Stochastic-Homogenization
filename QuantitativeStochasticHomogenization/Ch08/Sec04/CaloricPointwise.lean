import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricInteriorAllOrder
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthFlatness
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# The parabolic (3.7) for caloric polynomials

Armstrong–Kuusi–Mourrat, Section 3.3, (3.7) (AKM 5262-5272), with balls replaced by parabolic
cylinders for Theorem 8.12 (AKM 19812-19814). The parabolic analogue of (3.7) is (8.30)
(AKM 19612-19620): for an `A`-caloric `u` on `Q_R`, `‖∇ᵏ∂ₜˡ u‖_{L^∞(Q_{R/2})} ≤ C R^{-(k+2l)} ‖u‖`.

The proofs of (3.47) and (3.48) use (3.7) through (3.25) and (3.27) (AKM 5585-5616), which apply
it to the elements of `Ā_k`. `caloricPoly_pointwise_bound` is (3.7) in this form: for an `A`-caloric
polynomial `p`, `A` constant symmetric with `1 ≤ A ≤ Λ`, every derivative of `p` of order `m` in the
directions `eᵢ = (eᵢ, 0)`, `e_t = (0, 1)` (`spaceTimeBasis`) is bounded on `Q_{R/2}` by
`C_m R^{-w} ‖p‖_{L̲²(Q_R)}`, with `w` the parabolic weight of the directions.

Proof:
* `p` is a weak solution on `Q_R` (row T3, `isParabolicWeakSolution_subCaloricPolyParH1` applied to
  the zero solution, giving `-p`).
* At a point `q ∈ Q_{R/2}`, the library's (8.30) (`exists_caloric_cylinder_representative_smooth`)
  is applied on `Q_ρ(q)` with `ρ = R/(2√Λ)`, whose ball `B_{√Λρ}(x_q)` lies in `B_R`.
* The representative equals `-p` on the open set `B_{ρ/2}(x_q) × (t_q - ρ²/4, t_q)`, whose closure
  contains `q`. The derivatives of `p` are continuous, so the bound holds at `q`.
* Finally `∫_{Q_R} |p| ≤ |Q_R| ‖p‖_{L̲²(Q_R)}` (Cauchy–Schwarz).
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The zero function is a weak solution of `∂ₜw - ∇·(A∇w) = 0`. -/
theorem isParabolicWeakSolution_zeroParH1 (A : Mat d) (U : Set (Vec d)) (I : Set ℝ) :
    PDE.IsParabolicWeakSolution (fun _ => A) U I (zeroParH1 U I) := by
  intro φ
  have h0 : PDE.parWeakIntegrand (fun _ => A) (zeroParH1 U I) φ.toFun = fun _ => 0 := by
    funext z
    simp [PDE.parWeakIntegrand, zeroParH1, PDE.matVecMul, PDE.vecDot]
  rw [h0]
  exact ⟨integrableOn_zero, integral_zero _ _⟩

theorem euclideanNorm_add_le_cp (a b : Vec d) :
    euclideanNorm (a + b) ≤ euclideanNorm a + euclideanNorm b := by
  simp only [euclideanNorm_eq_euclideanSpace_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem mem_ball_self' (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ ball x r := by
  show euclideanNorm (x - x) < r
  simpa [euclideanNorm_eq_euclideanSpace_norm] using hr

theorem parabolicWeight_le_two_mul {m : ℕ} (ι : Fin m → Option (Fin d)) :
    parabolicWeight ι ≤ 2 * m := by
  unfold parabolicWeight
  calc ∑ l, (ι l).elim 2 (fun _ => 1) ≤ ∑ _l : Fin m, 2 :=
        Finset.sum_le_sum fun l _ => by rcases ι l with _ | i <;> simp
    _ = 2 * m := by simp [mul_comm]

/-- `∫_{Q_R} |f| ≤ |Q_R| ‖f‖_{L̲²(Q_R)}` for a continuous `f`. -/
theorem setIntegral_abs_le_volume_mul_scalarRms_cyl {f : Vec d × ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 0 < R) :
    ∫ z in parabolicCylinder d R, |f z| ≤
      volume.real (parabolicCylinder d R) * scalarRms volume (parabolicCylinder d R) f := by
  have hfin : volume (parabolicCylinder d R) ≠ ⊤ := (volume_ball_prod_Ioc_lt_top R _ _).ne
  have hL2 : MemLp f 2 (volume.restrict (parabolicCylinder d R)) :=
    memLp_ball_prod_Ioc_of_continuous hf R _ _
  have hav := setAverage_abs_le_scalarRms hfin hL2
  have hpos := volume_real_parabolicCylinder_pos (d := d) hR
  rw [setAverage_eq, smul_eq_mul] at hav
  calc ∫ z in parabolicCylinder d R, |f z|
      = volume.real (parabolicCylinder d R) *
          ((volume.real (parabolicCylinder d R))⁻¹ * ∫ z in parabolicCylinder d R, |f z|) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hav hpos.le

/-- **The parabolic (3.7) for caloric polynomials** (AKM 5262-5272 with cylinders; (8.30),
AKM 19612-19620). For `A` constant symmetric with `1 ≤ A ≤ Λ` and an `A`-caloric polynomial `p`,
every derivative of order `m` in the directions `ι` is bounded on `Q_{R/2}` by
`C_m R^{-w(ι)} ‖p‖_{L̲²(Q_R)}`, `w(ι)` the parabolic weight. -/
theorem caloricPoly_pointwise_bound (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ (k : ℕ) (p : Vec d × ℝ → ℝ), p ∈ caloricPolys A k →
    ∀ R : ℝ, 0 < R → ∀ (m : ℕ) (ι : Fin m → Option (Fin d)),
      ∀ q ∈ parabolicCylinder d (R / 2),
        |iteratedFDeriv ℝ m p q (fun l => spaceTimeBasis (ι l))| ≤
          C m / R ^ parabolicWeight ι * scalarRms volume (parabolicCylinder d R) p := by
  obtain ⟨C, hC, hrep⟩ := exists_caloric_cylinder_representative_smooth d hΛ
  set s : ℝ := 2 * Real.sqrt Λ with hs
  have hsq1 : 1 ≤ Real.sqrt Λ := Real.one_le_sqrt.mpr hΛ
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  set V₁ : ℝ := volume.real (parabolicCylinder d 1) with hV₁
  have hV₁0 : 0 < V₁ := volume_real_parabolicCylinder_pos one_pos
  refine ⟨fun m => C m * s ^ (d + 2 + 2 * m) * V₁, fun m => by
    have := hC m; positivity, ?_⟩
  intro A hAs hb k p hp R hR m ι q hq
  obtain ⟨⟨P, -, hPe⟩, hres⟩ := hp
  have hpP : p = evalSpaceTime P := funext hPe
  subst hpP
  obtain ⟨xq, tq⟩ := q
  obtain ⟨hxq, htq⟩ := hq
  have hxq' : euclideanNorm (xq - 0) < R / 2 := hxq
  rw [sub_zero] at hxq'
  have htq1 : -(R / 2) ^ 2 < tq := htq.1
  have htq2 : tq ≤ 0 := htq.2
  -- `p` as a weak solution on `Q_R`
  set w := subCaloricPolyParH1 (zeroParH1 (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0)) P with hw
  have hwsol : PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0) w :=
    isParabolicWeakSolution_subCaloricPolyParH1 _ hres (isParabolicWeakSolution_zeroParH1 A _ _)
  have hwfun : ∀ z, w.toFun z = -evalSpaceTime P z := fun z => by
    simp [hw, subCaloricPolyParH1, zeroParH1]
  -- the cylinder `Q_ρ(q)`, `ρ = R / s`
  set ρ : ℝ := R / s with hρ
  have hρ0 : 0 < ρ := div_pos hR hs0
  have hρR : ρ ≤ R / 2 := by
    rw [hρ]; exact div_le_div_of_nonneg_left hR.le two_pos (by rw [hs]; linarith)
  have hsρ : Real.sqrt Λ * ρ = R / 2 := by
    rw [hρ, hs]; field_simp
  have hball : ball xq (Real.sqrt Λ * ρ) ⊆ ball (0 : Vec d) R := by
    intro y hy
    have hy' : euclideanNorm (y - xq) < R / 2 := by rw [← hsρ]; exact hy
    show euclideanNorm (y - 0) < R
    have := euclideanNorm_add_le_cp (y - xq) xq
    rw [sub_add_cancel] at this
    rw [sub_zero]; linarith
  have hIoc : Ioc (tq - ρ ^ 2) tq ⊆ Ioc (-R ^ 2) 0 := by
    intro t ht
    have hρ2 : ρ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hρ0.le hρR 2
    refine ⟨?_, ht.2.trans htq2⟩
    have := ht.1
    nlinarith
  obtain ⟨W, hWae, hWs, hWb⟩ := hrep A hAs hb (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0)
    (measurableSet_ball 0 R) measurableSet_Ioc w hwsol xq tq ρ hρ0 hball hIoc
  -- the open set `O` where `W = -p`
  set O : Set (Vec d × ℝ) := ball xq (ρ / 2) ×ˢ Ioo (tq - (ρ / 2) ^ 2) tq with hO
  have hOo : IsOpen O := (isOpen_ball xq _).prod isOpen_Ioo
  set N : Set (Vec d × ℝ) :=
    ball xq (9 / 16 * ρ) ×ˢ Ioo (tq - 5 / 16 * ρ ^ 2) (tq + ρ ^ 2 / 16) with hN
  have hON : O ⊆ N := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · have hy' : euclideanNorm (y - xq) < ρ / 2 := hy
      show euclideanNorm (y - xq) < 9 / 16 * ρ
      linarith
    · have := ht.1; nlinarith
    · have := ht.2; nlinarith [sq_nonneg ρ, hρ0]
  have hOQ : O ⊆ ball xq (ρ / 2) ×ˢ Ioc (tq - (ρ / 2) ^ 2) tq :=
    prod_mono subset_rfl Ioo_subset_Ioc_self
  have hpcont : Continuous (evalSpaceTime P) := continuous_evalSpaceTime P
  have hEq : EqOn W (fun z => -evalSpaceTime P z) O := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d × ℝ))) ?_ hOo
      (hWs.continuousOn.mono hON) hpcont.neg.continuousOn
    have h1 := ae_restrict_of_ae_restrict_of_subset hOQ hWae
    filter_upwards [h1] with z hz
    rw [hz, hwfun]
  -- the bound on `O`
  set B : ℝ := C m / ρ ^ (d + 2 + parabolicWeight ι) *
    ∫ z in ball xq (Real.sqrt Λ * ρ) ×ˢ Ioc (tq - ρ ^ 2) tq, |w.toFun z| with hB
  have hbdO : ∀ z ∈ O,
      |iteratedFDeriv ℝ m (evalSpaceTime P) z (fun l => spaceTimeBasis (ι l))| ≤ B := by
    intro z hz
    have hev : W =ᶠ[𝓝 z] (fun z => -evalSpaceTime P z) :=
      Filter.eventuallyEq_of_mem (hOo.mem_nhds hz) hEq
    have hD := (hev.iteratedFDeriv ℝ m).eq_of_nhds
    have hb := hWb m ι z (hON hz)
    rw [hD] at hb
    have hneg : (fun z => -evalSpaceTime P z) = -(evalSpaceTime P) := rfl
    rw [hneg, iteratedFDeriv_neg_apply, neg_apply, abs_neg] at hb
    exact hb
  -- passing to `q` by continuity
  have hcontD : Continuous fun z =>
      |iteratedFDeriv ℝ m (evalSpaceTime P) z (fun l => spaceTimeBasis (ι l))| :=
    ((continuous_eval_const (fun l => spaceTimeBasis (ι l))).comp
      ((contDiff_evalSpaceTime (n := ∞) P).continuous_iteratedFDeriv
        (by exact_mod_cast le_top))).abs
  have hqO : ((xq, tq) : Vec d × ℝ) ∈ closure O := by
    rw [hO, closure_prod_eq]
    refine ⟨subset_closure (mem_ball_self' xq (by positivity)), ?_⟩
    rw [closure_Ioo (by nlinarith : tq - (ρ / 2) ^ 2 ≠ tq)]
    exact ⟨by nlinarith, le_rfl⟩
  have hq : |iteratedFDeriv ℝ m (evalSpaceTime P) (xq, tq) (fun l => spaceTimeBasis (ι l))| ≤ B :=
    closure_minimal (s := O)
      (t := {z | |iteratedFDeriv ℝ m (evalSpaceTime P) z (fun l => spaceTimeBasis (ι l))| ≤ B})
      hbdO (isClosed_le hcontD continuous_const) hqO
  refine hq.trans ?_
  -- `∫ |w| ≤ |Q_R| ‖p‖`, and the constants
  have hS : ball xq (Real.sqrt Λ * ρ) ×ˢ Ioc (tq - ρ ^ 2) tq ⊆ parabolicCylinder d R :=
    prod_mono hball hIoc
  have hint : ∫ z in ball xq (Real.sqrt Λ * ρ) ×ˢ Ioc (tq - ρ ^ 2) tq, |w.toFun z| ≤
      volume.real (parabolicCylinder d R) *
        scalarRms volume (parabolicCylinder d R) (evalSpaceTime P) := by
    have hfun : (fun z => |w.toFun z|) = fun z => |evalSpaceTime P z| := by
      funext z; rw [hwfun, abs_neg]
    rw [hfun]
    refine (setIntegral_mono_set ?_ (Eventually.of_forall fun _ => abs_nonneg _)
      hS.eventuallyLE).trans (setIntegral_abs_le_volume_mul_scalarRms_cyl hpcont hR)
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2) 0)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top R _ _).ne
    exact ((memLp_ball_prod_Ioc_of_continuous hpcont R (-R ^ 2) 0).integrable one_le_two).abs
  have hvol : volume.real (parabolicCylinder d R) = R ^ (d + 2) * V₁ := by
    rw [hV₁, ← volume_real_parabolicCylinder_mul hR, mul_one]
  have hrms0 : 0 ≤ scalarRms volume (parabolicCylinder d R) (evalSpaceTime P) :=
    Real.sqrt_nonneg _
  have hwι := parabolicWeight_le_two_mul ι
  set wι := parabolicWeight ι with hwιdef
  have hCm := hC m
  calc B ≤ C m / ρ ^ (d + 2 + wι) *
        (R ^ (d + 2) * V₁ * scalarRms volume (parabolicCylinder d R) (evalSpaceTime P)) := by
        rw [hB, ← hvol]
        exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C m * s ^ (d + 2 + wι) * V₁ / R ^ wι *
          scalarRms volume (parabolicCylinder d R) (evalSpaceTime P) := by
        rw [hρ, div_pow, pow_add R (d + 2) wι]
        field_simp
    _ ≤ C m * s ^ (d + 2 + 2 * m) * V₁ / R ^ wι *
          scalarRms volume (parabolicCylinder d R) (evalSpaceTime P) := by
        gcongr

end QSH
