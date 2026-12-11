import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleSliceAe

/-!
# Proposition E.1, (E.9): the mixed derivative `∇_y∇ₓP`

`gradYX u t x y`: the row `i` is the measurable representative (`repGrad`, mollifier limits) of
the weak `y`-gradient of `∇ₓP(t, x, ·)ᵢ`. Weak gradients on the balls `B_N` glue to a weak
gradient on `ℝ^d`, which `repGrad` represents (`hasWeakGradient_univ_repGrad`); weak gradients are
unique (`ae_eq_of_hasWeakGradient`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ}

/-- **Weak gradients are unique** on an open set. -/
theorem ae_eq_of_hasWeakGradient {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    {H H' : Vec d → Vec d} (h : HasWeakGradient U f H) (h' : HasWeakGradient U f H') :
    ∀ᵐ y, y ∈ U → H y = H' y := by
  have hi : ∀ i : Fin d, ∀ᵐ y, y ∈ U → H y i - H' y i = 0 := by
    intro i
    obtain ⟨-, h2, h3⟩ := h i
    obtain ⟨-, h2', h3'⟩ := h' i
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h2.sub h2') fun g hg hgc hgU => ?_
    have hgt : IsSpatialTest U g := ⟨hg, hgc, hgU⟩
    have e := (h3 g hgt).symm.trans (h3' g hgt)
    have hI : ∀ {k : Vec d → ℝ}, LocallyIntegrableOn k U →
        Integrable (fun x => k x * g x) ∧ ∫ x, k x * g x = ∫ x in tsupport g, k x * g x :=
      fun hk => integrable_mul_of_integrableOn hgc.isCompact
        (hk.integrableOn_compact_subset hgU hgc.isCompact) hg.continuous subset_rfl
    have hg0 : ∀ x ∉ U, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hgU h)
    have eU : ∀ {k : Vec d → ℝ}, ∫ x in U, k x * g x = ∫ x, k x * g x := fun {k} =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hg0 x hx, mul_zero]
    rw [eU, eU, neg_inj] at e
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub ((hI h2).1.congr (Eventually.of_forall fun x => mul_comm _ _))
      ((hI h2').1.congr (Eventually.of_forall fun x => mul_comm _ _))]
    simp only [mul_comm (g _)]
    rw [e, sub_self]
  filter_upwards [ae_all_iff.2 hi] with y hy hyU
  funext i
  exact sub_eq_zero.1 (hy i hyU)

/-- A compact set lies in a ball `B_N` centred at `0`. -/
theorem exists_nat_subset_ball {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ ball (0 : Vec d) N := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn euclideanNorm_continuous.continuousOn
  refine ⟨⌈C⌉₊ + 1, fun y hy => ?_⟩
  show euclideanNorm (y - 0) < ((⌈C⌉₊ + 1 : ℕ) : ℝ)
  have h1 := hC y hy
  rw [Real.norm_eq_abs] at h1
  rw [sub_zero, Nat.cast_add, Nat.cast_one]
  linarith [le_abs_self (euclideanNorm y), Nat.le_ceil C]

/-- Each point of `ℝ^d` lies in a ball `B_N` centred at `0`. -/
theorem exists_nat_mem_ball (y : Vec d) : ∃ N : ℕ, y ∈ ball (0 : Vec d) N := by
  obtain ⟨N, hN⟩ := exists_nat_subset_ball (isCompact_singleton (x := y))
  exact ⟨N, hN rfl⟩

/-- **Weak gradients on the balls `B_N` give the weak gradient `repGrad f` on `ℝ^d`.** -/
theorem hasWeakGradient_univ_repGrad {f : Vec d → ℝ}
    (h : ∀ N : ℕ, ∃ H : Vec d → Vec d, HasWeakGradient (ball (0 : Vec d) N) f H) :
    HasWeakGradient univ f (repGrad f) := by
  choose H hH using h
  have hball : ∀ N : ℕ, IsOpen (ball (0 : Vec d) N) := fun N => isOpen_ball 0 _
  -- the gradients agree on the common balls
  have huniq : ∀ m N : ℕ, ∀ᵐ y, y ∈ ball (0 : Vec d) m → y ∈ ball (0 : Vec d) N →
      H m y = H N y := by
    intro m N
    have hsub1 : ball (0 : Vec d) (min (m : ℝ) N) ⊆ ball 0 m := ball_mono' 0 (min_le_left _ _)
    have hsub2 : ball (0 : Vec d) (min (m : ℝ) N) ⊆ ball 0 N := ball_mono' 0 (min_le_right _ _)
    filter_upwards [ae_eq_of_hasWeakGradient (isOpen_ball 0 _) ((hH m).mono hsub1)
      ((hH N).mono hsub2)] with y hy hym hyN
    exact hy (show euclideanNorm (y - 0) < min (m : ℝ) N from lt_min hym hyN)
  -- the glued gradient
  let idx : Vec d → ℕ := fun y => Classical.choose (exists_nat_mem_ball y)
  have hidx : ∀ y, y ∈ ball (0 : Vec d) (idx y) := fun y =>
    Classical.choose_spec (exists_nat_mem_ball y)
  let Hg : Vec d → Vec d := fun y => H (idx y) y
  have hHg : ∀ N : ℕ, ∀ᵐ y, y ∈ ball (0 : Vec d) N → Hg y = H N y := by
    intro N
    filter_upwards [ae_all_iff.2 fun m => huniq m N] with y hy hyN
    exact hy (idx y) (hidx y) hyN
  have hHgr : ∀ N : ℕ, Hg =ᵐ[volume.restrict (ball (0 : Vec d) N)] H N := fun N =>
    (ae_restrict_iff' (measurableSet_ball 0 _)).2 (hHg N)
  have hW : HasWeakGradient univ f Hg := by
    intro i
    refine ⟨fun y _ => ?_, fun y _ => ?_, fun φ hφ => ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_mem_ball y
      have h1 := (hH N i).1 y hN
      rw [nhdsWithin_eq_nhds.2 ((hball N).mem_nhds hN)] at h1
      rwa [nhdsWithin_univ]
    · obtain ⟨N, hN⟩ := exists_nat_mem_ball y
      obtain ⟨s, hs, hsI⟩ := (hH N i).2.1 y hN
      rw [nhdsWithin_eq_nhds.2 ((hball N).mem_nhds hN)] at hs
      refine ⟨s ∩ ball 0 N, ?_, ?_⟩
      · rw [nhdsWithin_univ]
        exact Filter.inter_mem hs ((hball N).mem_nhds hN)
      · refine (hsI.mono_set inter_subset_left).congr_fun_ae ?_
        refine (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hHgr N)).mono
          fun z hz => ?_
        simp only
        rw [hz]
    · obtain ⟨hφs, hφc, -⟩ := hφ
      obtain ⟨N, hN⟩ := exists_nat_subset_ball hφc.isCompact
      have hw := (hH N i).2.2 φ ⟨hφs, hφc, hN⟩
      have hφ0 : ∀ x ∉ ball (0 : Vec d) N, φ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hN h)
      have hd0 : ∀ x ∉ ball (0 : Vec d) N, coordinateDerivative i φ x = 0 := fun x hx =>
        coordinateDerivative_eq_zero (fun h => hx (hN h)) i
      have e1 : ∫ x, f x * coordinateDerivative i φ x =
          ∫ x in ball (0 : Vec d) N, f x * coordinateDerivative i φ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hd0 x hx, mul_zero]).symm
      have e2 : ∫ x, Hg x i * φ x = ∫ x in ball (0 : Vec d) N, Hg x i * φ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ0 x hx, mul_zero]).symm
      simp only [Measure.restrict_univ]
      rw [e1, e2, hw]
      congr 1
      refine setIntegral_congr_ae (measurableSet_ball 0 _) ?_
      filter_upwards [hHg N] with x hx hxN
      rw [hx hxN]
  have hae := repGrad_ae_eq hW
  exact hasWeakGradient_congr_ae isOpen_univ hW (Eventually.of_forall fun _ => rfl)
    (by rw [Measure.restrict_univ]; exact hae.mono fun y hy => hy.symm)

variable {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- The mixed derivative `∇_y∇ₓP(t, x, y)`: the row `i` is the representative of the weak
`y`-gradient of `∂_{x_i}P(t, x, ·)`. -/
def gradYX (u : Vec d → Vec d × ℝ → ℝ) (t : ℝ) (x y : Vec d) : Mat d :=
  fun i => repGrad (fun w => gradX u t x w i) y

/-- `∇_y∇ₓP` is measurable. -/
theorem measurable_gradYX (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i j : Fin d) :
    Measurable (fun p : ℝ × Vec d × Vec d => gradYX u p.1 p.2.1 p.2.2 i j) := by
  have hF : Measurable (fun r : (ℝ × Vec d × Vec d) × Vec d => gradX u r.1.1 r.1.2.1 r.2 i) :=
    (measurable_pi_apply i).comp (measurable_gradY_comp hE
      (f := fun r : (ℝ × Vec d × Vec d) × Vec d => (r.1.1, r.2, r.1.2.1)) (by fun_prop))
  exact (measurable_pi_apply j).comp (measurable_repGrad
    (F := fun q : ℝ × Vec d × Vec d => fun w => gradX u q.1 q.2.1 w i)
    (g := fun q : ℝ × Vec d × Vec d => q.2.2) hF measurable_snd.snd)

end PropositionE1

end QSH
