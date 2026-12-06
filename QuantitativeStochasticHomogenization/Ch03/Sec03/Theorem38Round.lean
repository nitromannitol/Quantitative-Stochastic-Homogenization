import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Lattice
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate

/-!
# Theorem 3.8 for `k = 1`: from lattice centres to arbitrary centres

The deterministic rounding step. If `x` lies within `c` of a centre `v` and `R ≥ c`, then
`B_R(x) ⊆ B_{R+c}(v)` and `B_{R+c}(v) ⊆ B_{R+2c}(x)`. The estimate of Theorem 3.8 `(i)₁` or `(ii)₁`
on `B_{R+c}(v)` therefore gives the same estimate on `B_R(x)` with a larger constant: the
`L̲²` norms of the solution are compared by the volume ratios of nested balls, and those of the
affine function `p` by its growth estimate `scalarRms_poly_growth`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem ball_subset_ball_add_of_euclideanNorm_le {x v : Vec d} {c R : ℝ}
    (h : euclideanNorm (x - v) ≤ c) : ball x R ⊆ ball v (R + c) := by
  intro y hy
  have hy' : euclideanNorm (y - x) < R := hy
  show euclideanNorm (y - v) < R + c
  have e : y - v = (y - x) + (x - v) := by abel
  rw [e]
  exact lt_of_le_of_lt (euclideanNorm_add_le _ _) (add_lt_add_of_lt_of_le hy' h)

theorem memLp_ball_of_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a k) (v : Vec d) (ρ : ℝ) :
    MemLp u 2 (volume.restrict (ball v ρ)) := by
  have hsub : ball v ρ ⊆ ball 0 (ρ + euclideanNorm v) :=
    ball_subset_ball_add_of_euclideanNorm_le (by simp)
  by_cases h : 0 < ρ + euclideanNorm v
  · exact (hu.1 _ h).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  · have : ball (0 : Vec d) (ρ + euclideanNorm v) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have hy' : euclideanNorm (y - 0) < ρ + euclideanNorm v := hy
      exact absurd (lt_of_le_of_lt (euclideanNorm_nonneg _) hy') h
    have h0 : ball v ρ = ∅ := Set.subset_eq_empty (this ▸ hsub) rfl
    rw [h0]
    simp

theorem memLp_ball_of_mem_harmonicPolys {A : Mat d} {k : ℕ} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A k) (v : Vec d) (ρ : ℝ) :
    MemLp p 2 (volume.restrict (ball v ρ)) := by
  obtain ⟨⟨P, -, hPe⟩, -⟩ := hp
  have hp' : p = fun x => MvPolynomial.eval x P := funext hPe
  subst hp'
  have hsub : ball v ρ ⊆ ball 0 (ρ + euclideanNorm v) :=
    ball_subset_ball_add_of_euclideanNorm_le (by simp)
  exact (memLp_eval_ball P _).mono_measure (Measure.restrict_mono hsub le_rfl)

/-- The rounding step for `(i)₁` and `(ii)₁`: an estimate of the form
`‖u - p‖ ≤ C ρ^{-δ} ‖p‖` on `B_{R+c}(v)` gives the same estimate on `B_R(x)` with the constant
`K C`, for `|x - v| ≤ c ≤ R`. -/
theorem scalarRms_ball_round_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ} {A : Mat d}
    {u p : Vec d → ℝ} {x v : Vec d} {c R δ C : ℝ}, u ∈ solutionGrowthSpace a 1 →
    p ∈ harmonicPolys A 1 → 0 ≤ δ → 0 ≤ C → euclideanNorm (x - v) ≤ c → c ≤ R → 0 < R →
    scalarRms volume (ball v (R + c)) (fun y => u y - p y) ≤
      C * (R + c) ^ (-δ) * scalarRms volume (ball v (R + c)) p →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      K * C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) 1
  refine ⟨2 ^ d * (3 * C₁), by positivity, ?_⟩
  intro a A u p x v c R δ C hu hp hδ hC hxv hcR hR0 h
  have hc0 : 0 ≤ c := (euclideanNorm_nonneg _).trans hxv
  have hρR : R ≤ R + c := by linarith
  have hρ0 : 0 < R + c := by linarith
  have hmemU : MemLp (fun y => u y - p y) 2 (volume.restrict (ball v (R + c))) :=
    (memLp_ball_of_mem_solutionGrowthSpace hu v _).sub (memLp_ball_of_mem_harmonicPolys hp v _)
  have S1 := scalarRms_ball_le_of_subset hR0
    (ball_subset_ball_add_of_euclideanNorm_le (R := R) hxv) hmemU
  have hvx : euclideanNorm (v - x) ≤ c := by rwa [euclideanNorm_sub_comm]
  have S3 := scalarRms_ball_le_of_subset hρ0
    (ball_subset_ball_add_of_euclideanNorm_le (R := R + c) hvx)
    (memLp_ball_of_mem_harmonicPolys hp x (R + c + c))
  obtain ⟨⟨Pq, hdeg, hPq⟩, -⟩ := comp_add_mem_harmonicPolys hp x
  have hq : ∀ r, scalarRms volume (ball x r) p =
      scalarRms volume (ball 0 r) (fun y => MvPolynomial.eval y Pq) := fun r => by
    rw [← scalarRms_translate_ball x r p]
    congr 1
    funext y
    exact hPq y
  have S4 := hgr Pq hdeg R (R + c + c) hR0 (by linarith)
  rw [← hq, ← hq] at S4
  -- numerical bounds
  set N := scalarRms volume (ball x R) p with hN
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set M := scalarRms volume (ball v (R + c)) p with hM
  have hM0 : 0 ≤ M := scalarRms_nonneg _ _
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  have a1 : Real.sqrt ((R + c) ^ d / R ^ d) ≤ Real.sqrt (2 ^ d) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hρ0.le hR0.le)
      ((div_le_iff₀ hR0).2 (by linarith)) d
  have a2 : Real.sqrt ((R + c + c) ^ d / (R + c) ^ d) ≤ Real.sqrt (2 ^ d) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) hρ0.le)
      ((div_le_iff₀ hρ0).2 (by linarith)) d
  have a3 : (R + c + c) / R ≤ 3 := (div_le_iff₀ hR0).2 (by linarith)
  have a4 : (R + c) ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hρR (by linarith)
  have hs : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt h2
  have hsq0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hM1 : M ≤ Real.sqrt (2 ^ d) * (C₁ * 3 * N) := by
    refine S3.trans ?_
    refine mul_le_mul a2 (S4.trans ?_) (scalarRms_nonneg _ _) hsq0
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hC₁) hN0
  have hrp0 : 0 ≤ R ^ (-δ) := (Real.rpow_pos_of_pos hR0 _).le
  calc scalarRms volume (ball x R) (fun y => u y - p y)
      ≤ Real.sqrt ((R + c) ^ d / R ^ d) * (C * (R + c) ^ (-δ) * M) := S1.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (2 ^ d) * (C * R ^ (-δ) * (Real.sqrt (2 ^ d) * (C₁ * 3 * N))) := by
        refine mul_le_mul a1 ?_ (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hρ0 _).le) hM0)
          hsq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left a4 hC) hM1 hM0 (mul_nonneg hC hrp0)
    _ = (Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d)) * (C * R ^ (-δ) * (C₁ * 3 * N)) := by ring
    _ = 2 ^ d * (3 * C₁) * C * R ^ (-δ) * N := by rw [hs]; ring

/-- **Theorem 3.8 `(i)₁` at every centre `x ∈ ℝ^d`**: the scale `X a x` is jointly measurable, it is
`O_s(C_X)` for every centre `x`, and, almost surely, for every centre `x`, every `u ∈ A_1` is
close to an `Ā_1` element on all the balls `B_R(x)` with `R ≥ X a x`. The scale at `x` is
`2 max(X_0 ∘ T_k, √d)`, with `k` the lattice point nearest to `x`. -/
theorem theorem_3_8_i_one_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ, hδ0, hδ1, C₀, CX₀, hC₀, hCX₀, h⟩ := theorem_3_8_i_one hd hΛ hs hsd
  obtain ⟨K, hK, hround⟩ := scalarRms_ball_round_le (d := d) (Λ := Λ)
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by have hmx : 0 < max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hWm : Measurable fun a => max (X₀ a) (Real.sqrt d) := hX₀.1.max measurable_const
  refine ⟨fun a x => 2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) (Real.sqrt d),
    ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d) :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d)) fun k =>
        (hWm.comp (measurable_translateCoefficient (latticeShift k))).const_mul 2
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => Real.sqrt d) s
        (Real.sqrt d / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max hX₀ h2).comp_measurePreserving (hTmp (latticeRound x))).const_mul
      two_pos
  · have := (hX1 (translate (latticeShift (latticeRound x)) a)).trans (le_max_left _ (Real.sqrt d))
    show 1 ≤ 2 * _
    linarith
  · have hall : ∀ᵐ a ∂P, ∀ k : LatticeIndex d, ∀ u ∈ solutionGrowthSpace
        (translate (latticeShift k) a) 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
        ∀ R : ℝ, X₀ (translate (latticeShift k) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun k => (hTmp k).quasiMeasurePreserving.ae hae
    filter_upwards [hall] with a ha x u hu
    set k := latticeRound x with hk
    set v := latticeShift k with hv
    obtain ⟨p', hp', hbd⟩ := ha k _ (comp_add_mem_solutionGrowthSpace hu v)
    have hp : (fun y => p' (-v + y)) ∈ harmonicPolys (homogenizedMatrix P) 1 :=
      comp_add_mem_harmonicPolys hp' _
    refine ⟨fun y => p' (-v + y), hp, fun R hR => ?_⟩
    have hR' : 2 * max (X₀ (translate v a)) (Real.sqrt d) ≤ R := hR
    have hm1 := le_max_left (X₀ (translate v a)) (Real.sqrt d)
    have hm2 := le_max_right (X₀ (translate v a)) (Real.sqrt d)
    have hxv : euclideanNorm (x - v) ≤ Real.sqrt d := euclideanNorm_sub_latticeRound_le x
    have h1 := hbd (R + Real.sqrt d) (by linarith)
    have e1 : ∀ f : Vec d → ℝ, scalarRms volume (ball v (R + Real.sqrt d)) f =
        scalarRms volume (ball 0 (R + Real.sqrt d)) (fun y => f (v + y)) := fun f =>
      (scalarRms_translate_ball v _ f).symm
    refine hround hu hp hδ0.le hC₀ hxv (by linarith) (by linarith) ?_
    rw [e1, e1 (fun y => p' (-v + y))]
    convert h1 using 3 <;> simp

private theorem comp_neg_add_mem_solutionGrowthSpace' {a : CoefficientField d Λ} {v : Vec d}
    {u' : Vec d → ℝ} (h : u' ∈ solutionGrowthSpace (translate v a) 1) :
    (fun y => u' (-v + y)) ∈ solutionGrowthSpace a 1 := by
  refine (comp_add_mem_solutionGrowthSpace_iff a 1 v _).1 ?_
  convert h using 2
  simp

/-- **Theorem 3.8 `(ii)₁` at every centre `x ∈ ℝ^d`**, with the same scale as in
`theorem_3_8_i_one_at`. -/
theorem theorem_3_8_ii_one_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) 1, ∃ u ∈ solutionGrowthSpace a 1,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ, hδ0, hδ1, C₀, CX₀, hC₀, hCX₀, h⟩ := theorem_3_8_ii_one hd hΛ hs hsd
  obtain ⟨K, hK, hround⟩ := scalarRms_ball_round_le (d := d) (Λ := Λ)
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by have hmx : 0 < max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hWm : Measurable fun a => max (X₀ a) (Real.sqrt d) := hX₀.1.max measurable_const
  refine ⟨fun a x => 2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) (Real.sqrt d),
    ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d) :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d)) fun k =>
        (hWm.comp (measurable_translateCoefficient (latticeShift k))).const_mul 2
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => Real.sqrt d) s
        (Real.sqrt d / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max hX₀ h2).comp_measurePreserving (hTmp (latticeRound x))).const_mul
      two_pos
  · have := (hX1 (translate (latticeShift (latticeRound x)) a)).trans (le_max_left _ (Real.sqrt d))
    show 1 ≤ 2 * _
    linarith
  · have hall : ∀ᵐ a ∂P, ∀ k : LatticeIndex d,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) 1,
        ∃ u ∈ solutionGrowthSpace (translate (latticeShift k) a) 1,
        ∀ R : ℝ, X₀ (translate (latticeShift k) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun k => (hTmp k).quasiMeasurePreserving.ae hae
    filter_upwards [hall] with a ha x p hp
    set k := latticeRound x with hk
    set v := latticeShift k with hv
    obtain ⟨u', hu', hbd⟩ := ha k _ (comp_add_mem_harmonicPolys hp v)
    have hu : (fun y => u' (-v + y)) ∈ solutionGrowthSpace a 1 :=
      comp_neg_add_mem_solutionGrowthSpace' hu'
    refine ⟨fun y => u' (-v + y), hu, fun R hR => ?_⟩
    have hR' : 2 * max (X₀ (translate v a)) (Real.sqrt d) ≤ R := hR
    have hm1 := le_max_left (X₀ (translate v a)) (Real.sqrt d)
    have hm2 := le_max_right (X₀ (translate v a)) (Real.sqrt d)
    have hxv : euclideanNorm (x - v) ≤ Real.sqrt d := euclideanNorm_sub_latticeRound_le x
    have h1 := hbd (R + Real.sqrt d) (by linarith)
    have e1 : ∀ f : Vec d → ℝ, scalarRms volume (ball v (R + Real.sqrt d)) f =
        scalarRms volume (ball 0 (R + Real.sqrt d)) (fun y => f (v + y)) := fun f =>
      (scalarRms_translate_ball v _ f).symm
    refine hround hu hp hδ0.le hC₀ hxv (by linarith) (by linarith) ?_
    rw [e1, e1 p]
    convert h1 using 3 <;> simp

end QSH
