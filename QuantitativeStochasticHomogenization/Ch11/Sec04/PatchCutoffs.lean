import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleBound
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleConstants
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryCutoff
import QuantitativeStochasticHomogenization.Ch11.Sec04.CubePartition
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap

/-!
# The cutoffs `θₙ` of the two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 4. For a bounded set `U` and `0 < ρ ≤ r` the product
`θₙ = η ψ(· - ρ n)` of the boundary cutoff `η` at scale `r` (`QSH.exists_boundaryCutoff`) and the
partition of unity `ψ` at scale `ρ` (`QSH.exists_cubePartition`) is smooth, supported in the box
of half-width `ρ` around `ρ n` and at distance `2 r` from `Uᶜ`; the finitely many nonzero `θₙ` sum
to `η`, their first and second derivatives are at most `C / ρ` and `(C / ρ)²`, and at most `3 ^ d`
of them are nonzero at a point.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma coordinateDerivative_comp_sub_const (i : Fin d) (f : Vec d → ℝ) (a x : Vec d) :
    coordinateDerivative i (fun y => f (y - a)) x = coordinateDerivative i f (x - a) := by
  unfold coordinateDerivative
  rw [fderiv_comp_sub]

/-- **The cutoffs of the two-scale expansion** (Step 4 of the proof of Theorem 11.10): for a
bounded `U` and `0 < ρ ≤ r`, the products `θₙ = η ψ(· - ρ n)` of a boundary cutoff `η` at scale
`r` and a partition of unity at scale `ρ` are smooth, supported in the box of half-width `ρ`
around `ρ n` and at distance `2r` from `Uᶜ`, sum to `η`, have first and second derivatives
bounded by `C/ρ` and `(C/ρ)²`, and at most `3^d` of them are nonzero at each point. -/
theorem exists_patchCutoffs (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ r ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ η : Vec d → ℝ, (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 3 * r < Metric.infDist x Uᶜ → η x = 1) ∧
        ∃ (S : Finset (Fin d → ℤ)) (θ : (Fin d → ℤ) → Vec d → ℝ),
          (∀ n, ContDiff ℝ (⊤ : ℕ∞) (θ n)) ∧ (∀ n, HasCompactSupport (θ n)) ∧
          (∀ n, ∀ x ∈ tsupport (θ n),
            (∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ) ∧ 2 * r ≤ Metric.infDist x Uᶜ) ∧
          (∀ n x, 0 ≤ θ n x) ∧ (∀ x, ∑ n ∈ S, θ n x = η x) ∧ (∀ n, n ∉ S → θ n = 0) ∧
          (∀ n i x, |coordinateDerivative i (θ n) x| ≤ C / ρ) ∧
          (∀ n i j x, |coordinateDerivative j (coordinateDerivative i (θ n)) x| ≤ (C / ρ) ^ 2) ∧
          (∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ 3 ^ d) := by
  classical
  obtain ⟨C₁, hC₁, hη⟩ := exists_boundaryCutoff d
  obtain ⟨C₂, hC₂, hψ⟩ := exists_cubePartition d
  refine ⟨1 + C₁ + C₂, by positivity, fun U hU r ρ hρ hρr => ?_⟩
  have hr : 0 < r := hρ.trans_le hρr
  obtain ⟨η, hηs, hηc, hη01, hη1, hηsupp, hη1d, hη2d⟩ := hη U hU r hr
  obtain ⟨ψ, hψs, hψc, hψ01, hψsupp, hψsum, hψ1d, hψ2d⟩ := hψ ρ hρ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hdiv1 : ∀ c : ℝ, c / ρ = c * q := fun c => by rw [hq, div_eq_mul_inv]
  have hdiv2 : ∀ c : ℝ, c / ρ ^ 2 = c * q ^ 2 := fun c => by rw [hq, div_eq_mul_inv, inv_pow]
  have hη1q : ∀ i x, |coordinateDerivative i η x| ≤ C₁ * q := fun i x =>
    (hη1d i x).trans (by
      rw [← hdiv1]; exact div_le_div_of_nonneg_left hC₁.le hρ hρr)
  have hη2q : ∀ i j x, |coordinateDerivative j (coordinateDerivative i η) x| ≤ C₁ * q ^ 2 :=
    fun i j x => (hη2d i j x).trans (by
      rw [← hdiv2]
      exact div_le_div_of_nonneg_left hC₁.le (by positivity) (pow_le_pow_left₀ hρ.le hρr 2))
  have hψ1q : ∀ i x, |coordinateDerivative i ψ x| ≤ C₂ * q := fun i x => by
    rw [← hdiv1]; exact hψ1d i x
  have hψ2q : ∀ i j x, |coordinateDerivative j (coordinateDerivative i ψ) x| ≤ C₂ * q ^ 2 :=
    fun i j x => by rw [← hdiv2]; exact hψ2d i j x
  have hηabs : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hη01 x).1], (hη01 x).2⟩
  have hψabs : ∀ x, |ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hψ01 x).1], (hψ01 x).2⟩
  have pm : ∀ {A B a b : ℝ}, |A| ≤ a → |B| ≤ b → 0 ≤ a → |A * B| ≤ a * b :=
    fun hA hB ha => by rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ha
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ tsupport η, ∀ i, |x i| ≤ M := by
    have hcomp : IsCompact (tsupport η) := hηc
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hcomp.isBounded
    exact ⟨M, fun x hx i => by
      have := (norm_le_pi_norm x i).trans (hM x hx)
      rwa [Real.norm_eq_abs] at this⟩
  set a : (Fin d → ℤ) → Vec d := fun n => ρ • (fun i => (n i : ℝ)) with ha
  have hai : ∀ n i x, (x - a n) i = x i - ρ * (n i : ℝ) := fun n i x => by
    simp [ha]
  set N : ℤ := ⌈(M + ρ) / ρ⌉ with hN
  set S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N) N with hS
  have hsup : ∀ n x, η x * ψ (x - a n) ≠ 0 →
      x ∈ tsupport η ∧ ∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ := by
    intro n x hx
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul hx), fun i => ?_⟩
    have := hψsupp _ (subset_tsupport _ (right_ne_zero_of_mul hx)) i
    rwa [hai] at this
  have hmemS : ∀ n x, η x * ψ (x - a n) ≠ 0 → n ∈ S := by
    intro n x hx
    obtain ⟨hxη, hxn⟩ := hsup n x hx
    rw [hS, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    obtain ⟨h1, h2⟩ := abs_le.1 (hM x hxη i)
    obtain ⟨h3, h4⟩ := abs_le.1 (hxn i)
    have hup : (n i : ℝ) ≤ N := ((le_div_iff₀ hρ).2 (by linarith)).trans (Int.le_ceil _)
    have hlo : ((-n i : ℤ) : ℝ) ≤ N := by
      push_cast
      exact ((le_div_iff₀ hρ).2 (by linarith)).trans (Int.le_ceil _)
    constructor
    · have : -n i ≤ N := by exact_mod_cast hlo
      omega
    · exact_mod_cast hup
  have hψn : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ (x - a n)) := fun n =>
    hψs.comp (contDiff_id.sub contDiff_const)
  have hd1 : ∀ n i x, coordinateDerivative i (fun y => η y * ψ (y - a n)) x =
      coordinateDerivative i η x * ψ (x - a n) +
        η x * coordinateDerivative i ψ (x - a n) := fun n i x => by
    rw [TwoScale.coordinateDerivative_mul_of_contDiff hηs (hψn n),
      coordinateDerivative_comp_sub_const]
  refine ⟨η, hη01, hη1, S, fun n x => η x * ψ (x - a n), fun n => hηs.mul (hψn n),
    fun n => hηc.mul_right (f' := fun x => ψ (x - a n)), ?_, fun n x =>
      mul_nonneg (hη01 x).1 (hψ01 _).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    have hcl : IsClosed {x : Vec d | ∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    have hsub : tsupport (fun x => η x * ψ (x - a n)) ⊆
        {x | x ∈ tsupport η ∧ ∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ} :=
      closure_minimal (fun y hy => hsup n y hy) ((isClosed_tsupport _).inter hcl)
    obtain ⟨h1, h2⟩ := hsub hx
    exact ⟨h2, hηsupp x h1⟩
  · intro x
    by_cases hx : η x = 0
    · simp [hx]
    · rw [← Finset.mul_sum, hψsum x S (fun n hn => hmemS n x (mul_ne_zero hx hn)), mul_one]
  · intro n hn
    funext x
    by_contra h
    exact hn (hmemS n x h)
  · intro n i x
    show |coordinateDerivative i (fun y => η y * ψ (y - a n)) x| ≤ _
    rw [hd1, hdiv1]
    have h1 := pm (hη1q i x) (hψabs (x - a n)) (by positivity)
    have h2 := pm (hηabs x) (hψ1q i (x - a n)) (by positivity)
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    rw [abs_le]
    constructor <;> nlinarith
  · intro n i j x
    show |coordinateDerivative j (coordinateDerivative i (fun y => η y * ψ (y - a n))) x| ≤ _
    have hfun : coordinateDerivative i (fun y => η y * ψ (y - a n)) = fun y =>
        coordinateDerivative i η y * ψ (y - a n) + η y * coordinateDerivative i ψ (y - a n) :=
      funext fun y => hd1 n i y
    have hP : ContDiff ℝ (⊤ : ℕ∞) fun y => coordinateDerivative i η y * ψ (y - a n) :=
      (contDiff_coordinateDerivative hηs i).mul (hψn n)
    have hQ : ContDiff ℝ (⊤ : ℕ∞) fun y => η y * coordinateDerivative i ψ (y - a n) :=
      hηs.mul ((contDiff_coordinateDerivative hψs i).comp (contDiff_id.sub contDiff_const))
    have hQ' : ContDiff ℝ (⊤ : ℕ∞) fun y => coordinateDerivative i ψ (y - a n) :=
      (contDiff_coordinateDerivative hψs i).comp (contDiff_id.sub contDiff_const)
    rw [hfun, TwoScale.coordinateDerivative_add_of_contDiff hP hQ,
      TwoScale.coordinateDerivative_mul_of_contDiff (contDiff_coordinateDerivative hηs i) (hψn n),
      TwoScale.coordinateDerivative_mul_of_contDiff hηs hQ',
      coordinateDerivative_comp_sub_const j ψ (a n) x,
      coordinateDerivative_comp_sub_const j (coordinateDerivative i ψ) (a n) x]
    have t1 := pm (hη2q i j x) (hψabs (x - a n)) (by positivity)
    have t2 := pm (hη1q i x) (hψ1q j (x - a n)) (by positivity)
    have t3 := pm (hη1q j x) (hψ1q i (x - a n)) (by positivity)
    have t4 := pm (hηabs x) (hψ2q i j (x - a n)) (by positivity)
    obtain ⟨t1a, t1b⟩ := abs_le.1 t1
    obtain ⟨t2a, t2b⟩ := abs_le.1 t2
    obtain ⟨t3a, t3b⟩ := abs_le.1 t3
    obtain ⟨t4a, t4b⟩ := abs_le.1 t4
    have h0 : 0 ≤ q ^ 2 * (1 + C₁ ^ 2 + C₂ ^ 2 + C₁ + C₂) := by positivity
    rw [hdiv1, abs_le]
    constructor <;> nlinarith
  · intro x
    refine le_trans (Finset.card_le_card fun n hn => ?_) (card_filter_abs_sub_le_le hρ x S)
    obtain ⟨hnS, hne⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨hnS, (hsup n x hne).2⟩

end QSH
