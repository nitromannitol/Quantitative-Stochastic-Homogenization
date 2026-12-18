import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Lattice
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec03.LatticeRound

/-!
# Remark 3.13: the stationary extension of the scale; Theorem 3.8 `(i)₁`, `(ii)₁` at every centre

Departure from the printed proof (erratum E-3.13-lattice): AKM Remark 3.13 (3.84 and the next paragraph) takes the
infimum over y ∈ ℝ^d; X̃_s must be F-measurable ((3.77), (0.12)) and a B×F-measurable stationary
field (Definition 3.14), and an infimum over uncountably many y of X_s(T_y a) has no printed
measurability ('find y' also presumes attainment); the infimum is over y ∈ ℤ^d (countable,
attained).

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Remark 3.13. For a scale `X_s` at the origin, `X_s(y) := X_s(T_y a)`, and
`X̃_s(x) := 2 + inf_{y ∈ ℤ^d} (2|y - x| + X_s(y))` (`stationaryScale`). As in the book: `X̃_s` is
`2`-Lipschitz in `x` (3.84) (`abs_stationaryScale_sub_le`); `X̃_s(x) ≤ 2 + 2√d + X_s(⌊x⌉)`, so
`X̃_s` satisfies the `O_s` bound (3.77) with a larger constant (`osBound_stationaryScale`, by the
`ℤ^d`-stationarity of the law); it is jointly measurable (`measurable_stationaryScale`). To obtain
the statements of Theorem 3.8 at the centre `x`, fix `x` and choose `y ∈ ℤ^d` with
`2|y - x| + X_s(y) + 1 ≤ X̃_s(x)` (`exists_centre_stationaryScale`); then `r ≥ X̃_s(x)` implies
`r ≥ 2|x - y|` and `r ≥ X_s(y)`, so `B_r(x) ⊆ B_{2r}(y)` and `B_r(y) ⊆ B_{2r}(x)`, and the
statement at `y` (the statement at the origin for `T_y a`, a law-preserving translation) gives the
statement at `x` with the factor `2^d` (`scalarRms_ball_le_of_nearby_centre`). This is done for
`(i)_k` and `(ii)_k` (`ae_i_at_stationaryScale`, `ae_ii_at_stationaryScale`), and for `k = 1`
gives `theorem_3_8_i_one_at` and `theorem_3_8_ii_one_at`.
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

/-- **The comparison of centres for `(i)_k` and `(ii)_k`** (Remark 3.13): an estimate of the form
`‖u - p‖ ≤ C ρ^{-δ} ‖p‖` on `B_{R+c}(v)` gives the same estimate on `B_R(x)` with the constant
`K C`, for `|x - v| ≤ c ≤ R`. It is used with `c = R`: `B_R(x) ⊆ B_{2R}(v)` and
`B_{2R}(v) ⊆ B_{3R}(x)`, with the volume factor `2^{d/2} ≤ 2^d` of the book and the growth of the
polynomial `p` between `B_R(x)` and `B_{3R}(x)`. -/
theorem scalarRms_ball_le_of_nearby_centre (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ}
    {A : Mat d} {u p : Vec d → ℝ} {x v : Vec d} {c R δ C : ℝ}, u ∈ solutionGrowthSpace a k →
    p ∈ harmonicPolys A k → 0 ≤ δ → 0 ≤ C → euclideanNorm (x - v) ≤ c → c ≤ R → 0 < R →
    scalarRms volume (ball v (R + c)) (fun y => u y - p y) ≤
      C * (R + c) ^ (-δ) * scalarRms volume (ball v (R + c)) p →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      K * C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) k
  refine ⟨2 ^ d * (3 ^ k * C₁), by positivity, ?_⟩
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
  have a3 : ((R + c + c) / R) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (div_nonneg (by linarith) hR0.le) ((div_le_iff₀ hR0).2 (by linarith)) k
  have a4 : (R + c) ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hρR (by linarith)
  have hs : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt h2
  have hsq0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hM1 : M ≤ Real.sqrt (2 ^ d) * (C₁ * 3 ^ k * N) := by
    refine S3.trans ?_
    refine mul_le_mul a2 (S4.trans ?_) (scalarRms_nonneg _ _) hsq0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hC₁) hN0
  have hrp0 : 0 ≤ R ^ (-δ) := (Real.rpow_pos_of_pos hR0 _).le
  calc scalarRms volume (ball x R) (fun y => u y - p y)
      ≤ Real.sqrt ((R + c) ^ d / R ^ d) * (C * (R + c) ^ (-δ) * M) := S1.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (2 ^ d) * (C * R ^ (-δ) * (Real.sqrt (2 ^ d) * (C₁ * 3 ^ k * N))) := by
        refine mul_le_mul a1 ?_ (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hρ0 _).le) hM0)
          hsq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left a4 hC) hM1 hM0 (mul_nonneg hC hrp0)
    _ = (Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d)) * (C * R ^ (-δ) * (C₁ * 3 ^ k * N)) := by ring
    _ = 2 ^ d * (3 ^ k * C₁) * C * R ^ (-δ) * N := by rw [hs]; ring

/-! ## The stationary extension of a scale (Remark 3.13) -/

/-- Departure from the printed proof (erratum E-3.13-lattice): AKM Remark 3.13 (3.84 and the next paragraph) takes
the infimum over y ∈ ℝ^d; X̃_s must be F-measurable ((3.77), (0.12)) and a B×F-measurable
stationary field (Definition 3.14), and an infimum over uncountably many y of X_s(T_y a) has no
printed measurability ('find y' also presumes attainment); the infimum is over y ∈ ℤ^d
(countable, attained).

**The stationary extension of the scale `X_s` (Remark 3.13)**:
`X̃_s(a, x) = 2 + inf_{y ∈ ℤ^d} (2|y - x| + X_s(T_y a))`. -/
def stationaryScale (X₀ : CoefficientField d Λ → ℝ) (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  2 + ⨅ z : LatticeIndex d,
    (2 * euclideanNorm (x - latticeShift z) + X₀ (translate (latticeShift z) a))

section StationaryScale

variable {X₀ : CoefficientField d Λ → ℝ}

private theorem bddBelow_stationaryScale (h0 : ∀ a, 0 ≤ X₀ a) (a : CoefficientField d Λ)
    (x : Vec d) : BddBelow (Set.range fun z : LatticeIndex d =>
      2 * euclideanNorm (x - latticeShift z) + X₀ (translate (latticeShift z) a)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := h0 (translate (latticeShift z) a)
  have h2 := euclideanNorm_nonneg (x - latticeShift z)
  dsimp only
  linarith

/-- `X̃_s(x) ≤ 2 + 2|x - y| + X_s(y)` for every `y ∈ ℤ^d`. -/
theorem stationaryScale_le (h0 : ∀ a, 0 ≤ X₀ a) (a : CoefficientField d Λ) (x : Vec d)
    (z : LatticeIndex d) : stationaryScale X₀ a x ≤
      2 + 2 * euclideanNorm (x - latticeShift z) + X₀ (translate (latticeShift z) a) := by
  have h := ciInf_le (bddBelow_stationaryScale h0 a x) z
  unfold stationaryScale
  linarith

theorem two_le_stationaryScale (h0 : ∀ a, 0 ≤ X₀ a) (a : CoefficientField d Λ) (x : Vec d) :
    2 ≤ stationaryScale X₀ a x := by
  have h : 0 ≤ ⨅ z : LatticeIndex d,
      (2 * euclideanNorm (x - latticeShift z) + X₀ (translate (latticeShift z) a)) :=
    le_ciInf fun z => by
      have h1 := h0 (translate (latticeShift z) a)
      have h2 := euclideanNorm_nonneg (x - latticeShift z)
      linarith
  unfold stationaryScale
  linarith

/-- **(3.84)**: `x ↦ X̃_s(x)` is `2`-Lipschitz. -/
theorem abs_stationaryScale_sub_le (h0 : ∀ a, 0 ≤ X₀ a) (a : CoefficientField d Λ)
    (x y : Vec d) :
    |stationaryScale X₀ a x - stationaryScale X₀ a y| ≤ 2 * euclideanNorm (x - y) := by
  have key : ∀ x y : Vec d,
      stationaryScale X₀ a x ≤ stationaryScale X₀ a y + 2 * euclideanNorm (x - y) := by
    intro x y
    have : (⨅ z : LatticeIndex d, (2 * euclideanNorm (x - latticeShift z) +
          X₀ (translate (latticeShift z) a))) - 2 * euclideanNorm (x - y) ≤
        ⨅ z : LatticeIndex d,
          (2 * euclideanNorm (y - latticeShift z) + X₀ (translate (latticeShift z) a)) := by
      refine le_ciInf fun z => ?_
      have h1 := ciInf_le (bddBelow_stationaryScale h0 a x) z
      have h2 := euclideanNorm_add_le (x - y) (y - latticeShift z)
      rw [sub_add_sub_cancel] at h2
      linarith
    unfold stationaryScale
    linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith [key x y], by linarith [key y x, euclideanNorm_sub_comm x y]⟩

private theorem continuous_euclideanNorm_sub_const' (v : Vec d) :
    Continuous fun x : Vec d => euclideanNorm (x - v) := by
  have h : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact h.comp (continuous_id.sub continuous_const)

/-- `X̃_s` is jointly measurable in `(a, x)`: a countable infimum. -/
theorem measurable_stationaryScale (hm : Measurable X₀) :
    Measurable (Function.uncurry (stationaryScale X₀)) := by
  have hz : ∀ z : LatticeIndex d, Measurable fun q : CoefficientField d Λ × Vec d =>
      2 * euclideanNorm (q.2 - latticeShift z) + X₀ (translate (latticeShift z) q.1) := fun z =>
    (((continuous_euclideanNorm_sub_const' (latticeShift z)).measurable.comp
      measurable_snd).const_mul 2).add
      ((hm.comp (measurable_translateCoefficient _)).comp measurable_fst)
  exact measurable_const.add (Measurable.iInf hz)

/-- **The choice of the centre** (Remark 3.13, "find `y`"): there is `y ∈ ℤ^d` with
`2|x - y| + X_s(y) + 1 ≤ X̃_s(x)`. -/
theorem exists_centre_stationaryScale (a : CoefficientField d Λ) (x : Vec d) :
    ∃ z : LatticeIndex d, 2 * euclideanNorm (x - latticeShift z) +
      X₀ (translate (latticeShift z) a) + 1 ≤ stationaryScale X₀ a x := by
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ z : LatticeIndex d,
    (2 * euclideanNorm (x - latticeShift z) + X₀ (translate (latticeShift z) a))))
  refine ⟨z, ?_⟩
  unfold stationaryScale
  linarith

/-- **The `O_s` bound (3.77) for `X̃_s(x)`**: `X̃_s(x) ≤ 2 + 2√d + X_s(T_{⌊x⌉} a)`, and the law is
invariant under `T_{⌊x⌉}`. -/
theorem osBound_stationaryScale {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {s CX : ℝ} (hs : 0 < s) (hX : OsBound P X₀ s CX) (h0 : ∀ a, 0 ≤ X₀ a) (x : Vec d) :
    OsBound P (fun a => stationaryScale X₀ a x) s
      (2 * (2 ^ s⁻¹ * max CX ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹))) := by
  have : IsProbabilityMeasure P := hP.1
  have hc0 : 0 < 2 + 2 * Real.sqrt d := by positivity
  have hT : MeasurePreserving (translate (latticeShift (latticeRound x))) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 _⟩
  have h2 : OsBound P (fun _ : CoefficientField d Λ => 2 + 2 * Real.sqrt d) s
      ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hc0 (Filter.Eventually.of_forall fun _ => le_rfl)
  refine (((osBound_max hX h2).comp_measurePreserving hT).const_mul two_pos).of_le
    (measurable_stationaryScale hX.1).of_uncurry_right fun a => ?_
  have hk := stationaryScale_le h0 a x (latticeRound x)
  have hr := euclideanNorm_sub_latticeRound_le x
  have hm1 := le_max_left (X₀ (translate (latticeShift (latticeRound x)) a))
    (2 + 2 * Real.sqrt d)
  have hm2 := le_max_right (X₀ (translate (latticeShift (latticeRound x)) a))
    (2 + 2 * Real.sqrt d)
  show stationaryScale X₀ a x ≤
    2 * max (X₀ (translate (latticeShift (latticeRound x)) a)) (2 + 2 * Real.sqrt d)
  linarith

end StationaryScale

/-- Translating back an element of `A_k` for `T_v a` gives an element of `A_k` for `a`. -/
theorem comp_neg_add_mem_solutionGrowthSpace_translate {a : CoefficientField d Λ} {v : Vec d}
    {k : ℕ} {u' : Vec d → ℝ} (h : u' ∈ solutionGrowthSpace (translate v a) k) :
    (fun y => u' (-v + y)) ∈ solutionGrowthSpace a k := by
  refine (comp_add_mem_solutionGrowthSpace_iff a k v _).1 ?_
  convert h using 2
  simp

/-! ## `(i)_k` and `(ii)_k` at every centre -/

/-- **`(i)_k` at every centre from `(i)_k` at the origin** (Remark 3.13): if, almost surely, every
`u ∈ A_k` is `(i)_k`-close to some `p ∈ Ā_k` on the balls `B_R`, `R ≥ X₁`, then almost surely, for
every centre `x`, every `u ∈ A_k` is close to some `p ∈ Ā_k` on the balls `B_R(x)`, `R ≥ X̃_s(x)`,
with `X̃_s` the stationary extension of any `X_s ≥ X₁`. -/
theorem ae_i_at_stationaryScale (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : Measure (CoefficientField d Λ)}, LawHypotheses P →
    ∀ {A : Mat d} {X₁ X₀ : CoefficientField d Λ → ℝ} {δ C₀ : ℝ}, 0 ≤ δ → 0 ≤ C₀ →
    (∀ a, X₁ a ≤ X₀ a) → (∀ a, 0 ≤ X₀ a) →
    (∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ R : ℝ, X₁ a ≤ R →
      scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
        C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
    ∀ᵐ a ∂P, ∀ x : Vec d, ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k,
      ∀ R : ℝ, stationaryScale X₀ a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
        K * C₀ * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨K, hK, hcmp⟩ := scalarRms_ball_le_of_nearby_centre (d := d) (Λ := Λ) k
  refine ⟨K, hK, fun {P} hP {A X₁ X₀ δ C₀} hδ hC₀ hle h0 hae => ?_⟩
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hall : ∀ᵐ a ∂P, ∀ z : LatticeIndex d,
      ∀ u ∈ solutionGrowthSpace (translate (latticeShift z) a) k, ∃ p ∈ harmonicPolys A k,
        ∀ R : ℝ, X₁ (translate (latticeShift z) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
    ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae
  filter_upwards [hall] with a ha x u hu
  obtain ⟨z, hz⟩ := exists_centre_stationaryScale a x
  set v := latticeShift z with hv
  obtain ⟨p', hp', hbd⟩ := ha z _ (comp_add_mem_solutionGrowthSpace hu v)
  have hp : (fun y => p' (-v + y)) ∈ harmonicPolys A k := comp_add_mem_harmonicPolys hp' _
  refine ⟨fun y => p' (-v + y), hp, fun R hR => ?_⟩
  have hX0 := h0 (translate v a)
  have hX1 := hle (translate v a)
  have hn := euclideanNorm_nonneg (x - v)
  have hxv : euclideanNorm (x - v) ≤ R := by linarith
  have h1 := hbd (R + R) (by linarith)
  have e1 : ∀ f : Vec d → ℝ, scalarRms volume (ball v (R + R)) f =
      scalarRms volume (ball 0 (R + R)) (fun y => f (v + y)) := fun f =>
    (scalarRms_translate_ball v _ f).symm
  refine hcmp hu hp hδ hC₀ hxv le_rfl (by linarith) ?_
  rw [e1, e1 (fun y => p' (-v + y))]
  convert h1 using 3 <;> simp

/-- **`(ii)_k` at every centre from `(ii)_k` at the origin** (Remark 3.13), with the stationary
extension `X̃_s` of any `X_s ≥ X₂`. -/
theorem ae_ii_at_stationaryScale (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : Measure (CoefficientField d Λ)}, LawHypotheses P →
    ∀ {A : Mat d} {X₂ X₀ : CoefficientField d Λ → ℝ} {δ C₀ : ℝ}, 0 ≤ δ → 0 ≤ C₀ →
    (∀ a, X₂ a ≤ X₀ a) → (∀ a, 0 ≤ X₀ a) →
    (∀ᵐ a ∂P, ∀ p ∈ harmonicPolys A k, ∃ u ∈ solutionGrowthSpace a k, ∀ R : ℝ, X₂ a ≤ R →
      scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
        C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
    ∀ᵐ a ∂P, ∀ x : Vec d, ∀ p ∈ harmonicPolys A k, ∃ u ∈ solutionGrowthSpace a k,
      ∀ R : ℝ, stationaryScale X₀ a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
        K * C₀ * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨K, hK, hcmp⟩ := scalarRms_ball_le_of_nearby_centre (d := d) (Λ := Λ) k
  refine ⟨K, hK, fun {P} hP {A X₂ X₀ δ C₀} hδ hC₀ hle h0 hae => ?_⟩
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hall : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ p ∈ harmonicPolys A k,
      ∃ u ∈ solutionGrowthSpace (translate (latticeShift z) a) k,
        ∀ R : ℝ, X₂ (translate (latticeShift z) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
    ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae
  filter_upwards [hall] with a ha x p hp
  obtain ⟨z, hz⟩ := exists_centre_stationaryScale a x
  set v := latticeShift z with hv
  obtain ⟨u', hu', hbd⟩ := ha z _ (comp_add_mem_harmonicPolys hp v)
  have hu : (fun y => u' (-v + y)) ∈ solutionGrowthSpace a k :=
    comp_neg_add_mem_solutionGrowthSpace_translate hu'
  refine ⟨fun y => u' (-v + y), hu, fun R hR => ?_⟩
  have hX0 := h0 (translate v a)
  have hX1 := hle (translate v a)
  have hn := euclideanNorm_nonneg (x - v)
  have hxv : euclideanNorm (x - v) ≤ R := by linarith
  have h1 := hbd (R + R) (by linarith)
  have e1 : ∀ f : Vec d → ℝ, scalarRms volume (ball v (R + R)) f =
      scalarRms volume (ball 0 (R + R)) (fun y => f (v + y)) := fun f =>
    (scalarRms_translate_ball v _ f).symm
  refine hcmp hu hp hδ hC₀ hxv le_rfl (by linarith) ?_
  rw [e1, e1 p]
  convert h1 using 3
  simp

/-- **Theorem 3.8 `(i)₁` at every centre `x ∈ ℝ^d`** (Remark 3.13): the scale `X a x` is jointly
measurable, it is `O_s(C_X)` for every centre `x`, and, almost surely, for every centre `x`, every
`u ∈ A_1` is close to an `Ā_1` element on all the balls `B_R(x)` with `R ≥ X a x`. The scale is
the stationary extension `X̃_s` (`stationaryScale`) of the scale `X_s` of `(i)₁` at the origin. -/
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
  obtain ⟨K, hK, hat⟩ := ae_i_at_stationaryScale (d := d) (Λ := Λ) 1
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => zero_le_one.trans (hX1 a)
  exact ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x),
    hat hP hδ0.le hC₀ (fun _ => le_rfl) h0 hae⟩

/-- **Theorem 3.8 `(ii)₁` at every centre `x ∈ ℝ^d`** (Remark 3.13), with the stationary extension
of the scale of `(ii)₁` at the origin. -/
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
  obtain ⟨K, hK, hat⟩ := ae_ii_at_stationaryScale (d := d) (Λ := Λ) 1
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  refine ⟨δ, hδ0, hδ1, K * C₀,
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)), mul_nonneg hK hC₀,
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => zero_le_one.trans (hX1 a)
  exact ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x),
    hat hP hδ0.le hC₀ (fun _ => le_rfl) h0 hae⟩

end QSH
