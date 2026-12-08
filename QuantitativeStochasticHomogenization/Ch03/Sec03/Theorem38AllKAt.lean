import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllKAtRound

/-!
# Theorem 3.8 `(i)_k`–`(iii)_k` at every centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 with Remark 3.13 (stationary extension of `X_s`), for every `k`.

The statements at the origin (`theorem_3_8`) are moved to the centre `x ∈ ℝ^d` as for `k = 1`
(`theorem_3_8_i_one_at`, `theorem_3_8_ii_one_at`, `theorem_3_8_iii_one_at`): with `v` the lattice
point nearest to `x`, the estimate at the origin for the translated field `T_v a` is the estimate on
the balls centred at `v` (the law is invariant under `T_v`), and the deterministic rounding steps
of `Theorem38AllKAtRound.lean` pass from `v` to `x`, `|x - v| ≤ √d`. The scale at `x` is a
multiple of a maximum of `X(T_v a)` and a constant: it is jointly measurable in `(a, x)` and
`O_s(C)` at every centre. `theorem_3_8_at` carries the three statements on one scale per `k`. The
exponent, the constants and the scale depend on `k`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem 3.8 `(i)_k` at every centre `x ∈ ℝ^d`** (Remark 3.13): the scale `X a x` is jointly
measurable, it is `O_s(C_X)` at every centre `x`, and, almost surely, for every centre `x`, every
`u ∈ A_k` is close to an `Ā_k` element on all the balls `B_R(x)` with `R ≥ X a x`. The scale at
`x` is `2 max(X_0 ∘ T_v, √d)`, with `v` the lattice point nearest to `x`. -/
theorem theorem_3_8_i_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ, hδ0, hδ1, C₀, CX₀, hC₀, hCX₀, h⟩ := (theorem_3_8 hd hΛ hs hsd k).1
  obtain ⟨K, hK, hround⟩ := scalarRms_ball_round_le_of_deg (d := d) (Λ := Λ) k
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by have hmx : 0 < max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hWm : Measurable fun a => max (X₀ a) (Real.sqrt d) := hX₀.1.max measurable_const
  refine ⟨fun a x => 2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) (Real.sqrt d),
    ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d) :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d)) fun z =>
        (hWm.comp (measurable_translateCoefficient (latticeShift z))).const_mul 2
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => Real.sqrt d) s
        (Real.sqrt d / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max hX₀ h2).comp_measurePreserving (hTmp (latticeRound x))).const_mul
      two_pos
  · have := (hX1 (translate (latticeShift (latticeRound x)) a)).trans (le_max_left _ (Real.sqrt d))
    show 1 ≤ 2 * _
    linarith
  · have hall : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ u ∈ solutionGrowthSpace
        (translate (latticeShift z) a) k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X₀ (translate (latticeShift z) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae
    filter_upwards [hall] with a ha x u hu
    set v := latticeShift (latticeRound x) with hv
    obtain ⟨p', hp', hbd⟩ := ha (latticeRound x) _ (comp_add_mem_solutionGrowthSpace hu v)
    have hp : (fun y => p' (-v + y)) ∈ harmonicPolys (homogenizedMatrix P) k :=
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

/-- **Theorem 3.8 `(ii)_k` at every centre `x ∈ ℝ^d`** (Remark 3.13), with the scale
`2 max(X_0 ∘ T_v, √d)` of `theorem_3_8_i_at`, `X_0` the scale of `(ii)_k` at the origin. -/
theorem theorem_3_8_ii_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ, hδ0, hδ1, C₀, CX₀, hC₀, hCX₀, h⟩ := (theorem_3_8 hd hΛ hs hsd k).2.1
  obtain ⟨K, hK, hround⟩ := scalarRms_ball_round_le_of_deg (d := d) (Λ := Λ) k
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by have hmx : 0 < max CX₀ (Real.sqrt d / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hWm : Measurable fun a => max (X₀ a) (Real.sqrt d) := hX₀.1.max measurable_const
  refine ⟨fun a x => 2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) (Real.sqrt d),
    ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d) :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          2 * max (X₀ (translate (latticeShift q.2) q.1)) (Real.sqrt d)) fun z =>
        (hWm.comp (measurable_translateCoefficient (latticeShift z))).const_mul 2
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => Real.sqrt d) s
        (Real.sqrt d / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max hX₀ h2).comp_measurePreserving (hTmp (latticeRound x))).const_mul
      two_pos
  · have := (hX1 (translate (latticeShift (latticeRound x)) a)).trans (le_max_left _ (Real.sqrt d))
    show 1 ≤ 2 * _
    linarith
  · have hall : ∀ᵐ a ∂P, ∀ z : LatticeIndex d,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∃ u ∈ solutionGrowthSpace (translate (latticeShift z) a) k,
        ∀ R : ℝ, X₀ (translate (latticeShift z) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae
    filter_upwards [hall] with a ha x p hp
    set v := latticeShift (latticeRound x) with hv
    obtain ⟨u', hu', hbd⟩ := ha (latticeRound x) _ (comp_add_mem_harmonicPolys hp v)
    have hu : (fun y => u' (-v + y)) ∈ solutionGrowthSpace a k :=
      comp_neg_add_mem_solutionGrowthSpace_translate hu'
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
    convert h1 using 3
    simp

/-- **Theorem 3.8 `(iii)_k` at every centre `x ∈ ℝ^d`**: the scale `X a x` is jointly measurable, it
is `O_s(C_X)` for every centre `x`, and, almost surely, for every centre `x`, every solution `u` in
a ball `B_R(x)` with `R ≥ X a x` is approximated by an element of `A_k` on the balls `B_r(x)`,
`X a x ≤ r ≤ R`. With `v` the lattice point nearest to `x`, the scale is
`4 max(X_{(i)}(T_v a), X_{(iii)}(T_v a), √d, (2C)^{1/δ})`, and the estimate follows from those at
the centre `v` (Remark 3.13). -/
theorem theorem_3_8_iii_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ R : ℝ, X a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
          ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a x ≤ r → r ≤ R →
            scalarRms volume (ball x r) (fun y => u y - φ y) ≤
              C * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  obtain ⟨δ, hδ0, -, C₁, CX₁, hC₁, hCX₁, hi⟩ := (theorem_3_8 hd hΛ hs hsd k).1
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii⟩ := (theorem_3_8 hd hΛ hs hsd k).2.2
  obtain ⟨K, hK, hround⟩ := scalarRms_iii_round_of_deg (d := d) (Λ := Λ) k
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (Real.sqrt d) ((2 * C₁) ^ δ⁻¹) := ⟨_, rfl⟩
  have hcs : Real.sqrt d ≤ c₀ := hc₀ ▸ le_max_left _ _
  have hcd : (2 * C₁) ^ δ⁻¹ ≤ c₀ := hc₀ ▸ le_max_right _ _
  have hc₀0 : 0 < c₀ := hc0.trans_le hcs
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨K * (1 + C₃), 4 * (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK (by linarith),
    by have hmx : 0 < max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹) :=
         lt_max_of_lt_right (div_pos hc₀0 hl)
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₁, hX₁, hX₁1, hae₁⟩ := hi P hP
  obtain ⟨X₃, hX₃, hX₃1, hae₃⟩ := hiii P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hWm : Measurable fun a => max (max (X₁ a) (X₃ a)) c₀ :=
    (hX₁.1.max hX₃.1).max measurable_const
  refine ⟨fun a x => 4 * max (max (X₁ (translate (latticeShift (latticeRound x)) a))
      (X₃ (translate (latticeShift (latticeRound x)) a))) c₀, ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        4 * max (max (X₁ (translate (latticeShift q.2) q.1))
          (X₃ (translate (latticeShift q.2) q.1))) c₀ :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          4 * max (max (X₁ (translate (latticeShift q.2) q.1))
            (X₃ (translate (latticeShift q.2) q.1))) c₀) fun z =>
        (hWm.comp (measurable_translateCoefficient (latticeShift z))).const_mul 4
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => c₀) s (c₀ / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc₀0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max (osBound_max hX₁ hX₃) h2).comp_measurePreserving
      (hTmp (latticeRound x))).const_mul (by norm_num)
  · have := (hX₁1 (translate (latticeShift (latticeRound x)) a)).trans
      ((le_max_left _ (X₃ (translate (latticeShift (latticeRound x)) a))).trans
        (le_max_left _ c₀))
    show 1 ≤ 4 * _
    linarith
  · have hall₁ : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ u ∈ solutionGrowthSpace
        (translate (latticeShift z) a) k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X₁ (translate (latticeShift z) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₁ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae₁
    have hall₃ : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ R : ℝ, X₃ (translate (latticeShift z) a) ≤ R →
        ∀ u, IsSolutionBall (translate (latticeShift z) a) R u →
        ∃ φ ∈ solutionGrowthSpace (translate (latticeShift z) a) k, ∀ r : ℝ,
          X₃ (translate (latticeShift z) a) ≤ r → r ≤ R →
          scalarRms volume (ball 0 r) (fun y => u y - φ y) ≤
            C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u :=
      ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae₃
    filter_upwards [hall₁, hall₃] with a ha₁ ha₃ x R hR u hu
    set v := latticeShift (latticeRound x) with hv
    have hR' : 4 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ R := hR
    have hm1 := le_max_left (X₁ (translate v a)) (X₃ (translate v a))
    have hm3 := le_max_right (X₁ (translate v a)) (X₃ (translate v a))
    have hmm := le_max_left (max (X₁ (translate v a)) (X₃ (translate v a))) c₀
    have hmc := le_max_right (max (X₁ (translate v a)) (X₃ (translate v a))) c₀
    have hX₁0 := hX₁1 (translate v a)
    have hxv : euclideanNorm (x - v) ≤ Real.sqrt d := euclideanNorm_sub_latticeRound_le x
    have hρ3 : 3 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ R - Real.sqrt d := by
      linarith
    obtain ⟨φ', hφ', hbd⟩ := ha₃ (latticeRound x) (R - Real.sqrt d) (by linarith)
      (fun y => u (v + y)) ((isSolutionBall_translate_iff a v _ u).2
        (hu.mono (ball_sub_subset_ball_of_euclideanNorm_le hxv)))
    obtain ⟨q, hq, hcl⟩ := ha₁ (latticeRound x) φ' hφ'
    refine ⟨fun y => φ' (-v + y), comp_neg_add_mem_solutionGrowthSpace_translate hφ',
      fun r hr hrR => ?_⟩
    have hr' : 4 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ r := hr
    have hsmall : C₁ * (R - Real.sqrt d) ^ (-δ) ≤ 1 / 2 :=
      mul_rpow_neg_le_half_of_le hC₁ hδ0 (by linarith) (by linarith)
    exact hround hu hφ' hq hδ0.le hC₁ hC₃ hsmall hc0 hxv (by linarith) hrR (by linarith)
      (by linarith) (fun t ht => hcl t (by linarith)) (fun t ht1 ht2 => hbd t ht1 ht2)

/-- Enlarging the constant and lowering the exponent in `C R^{-δ} N`, for `R ≥ 1`. -/
private theorem mul_rpow_neg_mul_le_of_le {C₁ C δ₁ δ R N : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C)
    (hδ : δ ≤ δ₁) (hR : 1 ≤ R) (hN : 0 ≤ N) : C₁ * R ^ (-δ₁) * N ≤ C * R ^ (-δ) * N := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul hC
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity) (hC₁.trans hC)) hN

/-- **Theorem 3.8 at every centre, for every `k`** (Remark 3.13): for each `k` there is one scale
field `X a x`, jointly measurable in `(a, x)` and `O_s(C_X)` at every centre `x`, such that, almost
surely, for every centre `x`, the statements `(i)_k`, `(ii)_k` and `(iii)_k` of Theorem 3.8 hold on
the balls centred at `x` with radii above `X a x`. It is the maximum of the scales of
`theorem_3_8_i_at`, `theorem_3_8_ii_at` and `theorem_3_8_iii_at`. -/
theorem theorem_3_8_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
        (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
        (∀ R : ℝ, X a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
          ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a x ≤ r → r ≤ R →
            scalarRms volume (ball x r) (fun y => u y - φ y) ≤
              C * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u) := by
  obtain ⟨δ₁, hδ₁0, hδ₁1, C₁, CX₁, hC₁, hCX₁, h₁⟩ := theorem_3_8_i_at hd hΛ hs hsd k
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, h₂⟩ := theorem_3_8_ii_at hd hΛ hs hsd k
  obtain ⟨C₃, CX₃, hC₃, hCX₃, h₃⟩ := theorem_3_8_iii_at hd hΛ hs hsd k
  have hC₁C : C₁ ≤ max (max C₁ C₂) C₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂C : C₂ ≤ max (max C₁ C₂) C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃C : C₃ ≤ max (max C₁ C₂) C₃ := le_max_right _ _
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, (min_le_left _ _).trans hδ₁1, max (max C₁ C₂) C₃,
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX₃, hC₁.trans hC₁C,
    by have : 0 < max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX₃ := lt_max_of_lt_right hCX₃
       positivity, fun P hP => ?_⟩
  obtain ⟨X₁, hm₁, hos₁, hX₁, hae₁⟩ := h₁ P hP
  obtain ⟨X₂, hm₂, hos₂, -, hae₂⟩ := h₂ P hP
  obtain ⟨X₃, hm₃, hos₃, -, hae₃⟩ := h₃ P hP
  refine ⟨fun a x => max (max (X₁ a x) (X₂ a x)) (X₃ a x), (hm₁.max hm₂).max hm₃,
    fun x => osBound_max (osBound_max (hos₁ x) (hos₂ x)) (hos₃ x),
    fun a x => (hX₁ a x).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  filter_upwards [hae₁, hae₂, hae₃] with a ha₁ ha₂ ha₃ x
  have hl₁ : X₁ a x ≤ max (max (X₁ a x) (X₂ a x)) (X₃ a x) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hl₂ : X₂ a x ≤ max (max (X₁ a x) (X₂ a x)) (X₃ a x) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hl₃ : X₃ a x ≤ max (max (X₁ a x) (X₂ a x)) (X₃ a x) := le_max_right _ _
  have h1 : 1 ≤ max (max (X₁ a x) (X₂ a x)) (X₃ a x) := (hX₁ a x).trans hl₁
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hb⟩ := ha₁ x u hu
    exact ⟨p, hp, fun R hR => (hb R (hl₁.trans hR)).trans (mul_rpow_neg_mul_le_of_le hC₁ hC₁C
      (min_le_left _ _) (h1.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨u, hu, hb⟩ := ha₂ x p hp
    exact ⟨u, hu, fun R hR => (hb R (hl₂.trans hR)).trans (mul_rpow_neg_mul_le_of_le hC₂ hC₂C
      (min_le_right _ _) (h1.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨φ, hφ, hb⟩ := ha₃ x R (hl₃.trans hR) u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb r (hl₃.trans hr) hrR).trans ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le one_pos (h1.trans hr)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃C
      (pow_nonneg (div_nonneg hr0.le (hr0.le.trans hrR)) _)) (scalarRms_nonneg _ _)

end QSH
