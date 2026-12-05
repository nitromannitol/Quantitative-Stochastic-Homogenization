import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers

/-!
# Covering the half ball by small balls

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 11.14: the covering step of the half-ball Meyers estimate, as an abstract lemma.

If the normalized `L^q` norms of `|g|` on all the balls `B_{R/16}(c)` with `|c| < 5R/8` are at
most `M`, then the normalized `L^q` norm of `|g|` on `B_{R/2}` is at most `N M`, where `N` depends
only on the dimension (`exists_eLpMeanNormOn_halfBall_le_of_smallBalls`). The half ball is covered
by the balls `B_{R/16}(c)` with `c` in a lattice of step `R/(16 √d)`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The number of lattice points used to cover the half ball. -/
private def coverCard (d : ℕ) : ℝ := ((2 * (⌈8 * Real.sqrt d⌉₊ + 1) + 1 : ℕ) : ℝ) ^ d

private lemma one_le_coverCard (d : ℕ) : 1 ≤ coverCard d :=
  one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * (⌈8 * Real.sqrt d⌉₊ + 1) + 1))

/-- A point of the lattice of step `R / (16 √d)`. -/
private def latticePt (d : ℕ) (R : ℝ) (k : Fin d → ℤ) : Vec d :=
  fun i => R / (16 * Real.sqrt d) * (k i : ℝ)

private lemma euclideanNorm_symm_sub (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Every point of `B_{R/2}` is within `R/16` of a point of the box of lattice points. -/
private lemma exists_latticePt_near (hd : 0 < d) {R : ℝ} (hR : 0 < R) {y : Vec d}
    (hy : euclideanNorm y < R / 2) :
    ∃ k : Fin d → ℤ, (∀ i, k i ∈ Finset.Icc (-((⌈8 * Real.sqrt d⌉₊ + 1 : ℕ) : ℤ))
        ((⌈8 * Real.sqrt d⌉₊ + 1 : ℕ) : ℤ)) ∧ euclideanNorm (y - latticePt d R k) < R / 16 := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = R / (16 * Real.sqrt d) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  refine ⟨fun i => round (y i / h), fun i => ?_, ?_⟩
  · have h1 := abs_sub_round (y i / h)
    have hyi : |y i| < R / 2 := (abs_coord_le_euclideanNorm y i).trans_lt hy
    have ht : |y i / h| < 8 * Real.sqrt d := by
      rw [abs_div, abs_of_pos hh0, div_lt_iff₀ hh0, hh]
      have : 8 * Real.sqrt d * (R / (16 * Real.sqrt d)) = R / 2 := by field_simp; ring
      linarith
    have hr : |((round (y i / h) : ℤ) : ℝ)| < ((⌈8 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) := by
      have h2 : |((round (y i / h) : ℤ) : ℝ)| ≤ |y i / h| + 1 / 2 := by
        have := abs_sub (y i / h) (y i / h - (round (y i / h) : ℝ))
        rw [sub_sub_cancel] at this
        linarith
      have h3 : 8 * Real.sqrt d ≤ (⌈8 * Real.sqrt d⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    rw [Finset.mem_Icc]
    rw [abs_lt] at hr
    constructor <;> [exact_mod_cast hr.1.le; exact_mod_cast hr.2.le]
  · have hk1 : ∀ i, |(y - latticePt d R fun i => round (y i / h)) i| ≤ h / 2 := fun i => by
      have h1 := abs_sub_round (y i / h)
      have e : (y - latticePt d R fun i => round (y i / h)) i =
          h * (y i / h - (round (y i / h) : ℝ)) := by
        simp only [latticePt, Pi.sub_apply, ← hh]; field_simp
      rw [e, abs_mul, abs_of_pos hh0]
      nlinarith
    have h1 := euclideanNorm_le_sqrt_mul_of_abs_le hk1
    have e : Real.sqrt d * (h / 2) = R / 32 := by rw [hh]; field_simp; ring
    linarith

/-- The half ball is covered by at most `coverCard d` balls `B_{R/16}(c)` with `|c| < 5R/8`. -/
private lemma exists_finset_cover (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    ∃ C : Finset (Vec d), (∀ c ∈ C, euclideanNorm c < 5 * R / 8) ∧
      ball (0 : Vec d) (R / 2) ⊆ ⋃ c ∈ C, ball c (R / 16) ∧ (C.card : ℝ) ≤ coverCard d := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin d → ℤ), I = (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-((⌈8 * Real.sqrt d⌉₊ + 1 : ℕ) : ℤ)) ((⌈8 * Real.sqrt d⌉₊ + 1 : ℕ) : ℤ)).filter
        (fun k => euclideanNorm (latticePt d R k) < 5 * R / 8) := ⟨_, rfl⟩
  refine ⟨I.image (latticePt d R), fun c hc => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    rw [hI] at hk
    exact (Finset.mem_filter.1 hk).2
  · have hy' : euclideanNorm y < R / 2 := mem_ball_zero_iff'.1 hy
    obtain ⟨k, hkL, hyc⟩ := exists_latticePt_near hd hR hy'
    have hcn : euclideanNorm (latticePt d R k) < 5 * R / 8 := by
      have := euclideanNorm_add_le' y (latticePt d R k - y)
      rw [add_sub_cancel, euclideanNorm_symm_sub (latticePt d R k) y] at this
      linarith
    have hkI : k ∈ I := by rw [hI]; exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hkL, hcn⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hkI))
      (show y ∈ ball (latticePt d R k) (R / 16) from hyc)
  · have h1 : I.card ≤ (2 * (⌈8 * Real.sqrt d⌉₊ + 1) + 1) ^ d := by
      rw [hI]
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    refine (Nat.cast_le.2 (Finset.card_image_le.trans h1)).trans (le_of_eq ?_)
    simp [coverCard]

/-- A function with finite normalized `L^q` norm on a ball is a.e. strongly measurable there. -/
private lemma aestronglyMeasurable_restrict_ball_of_eLpMeanNormOn_le {f : Vec d → ℝ} {c : Vec d}
    {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : PDE.eLpMeanNormOn (ball c r) p f ≤ M) :
    AEStronglyMeasurable f (volume.restrict (ball c r)) := by
  have h1 : AEStronglyMeasurable f (PDE.normalizedVolumeOn (ball c r)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (p := p) (ne_top_of_le_ne_top hM h)
  have h2 : volume.restrict (ball c r) = volume (ball c r) • PDE.normalizedVolumeOn (ball c r) := by
    rw [PDE.normalizedVolumeOn, smul_smul, ENNReal.mul_inv_cancel (volume_ball_ne_zero' c hr)
      (volume_ball_ne_top' c r), one_smul]
  rw [h2]
  exact h1.smul_measure _

/-- The `L^q` integral over a small ball, from the bound on its normalized norm. -/
private lemma lintegral_ball_le_of_eLpMeanNormOn_le {f : Vec d → ℝ} {c : Vec d} {r q M : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hf : AEStronglyMeasurable f (volume.restrict (ball c r)))
    (h : PDE.eLpMeanNormOn (ball c r) (ENNReal.ofReal q) f ≤ ENNReal.ofReal M) :
    ∫⁻ x in ball c r, ‖f x‖ₑ ^ q ≤ volume (ball (0 : Vec d) r) * ENNReal.ofReal M ^ q := by
  have e := eLpMeanNormOn_rpow_eq hq hf
  have e2 : ∫⁻ x in ball c r, ‖f x‖ₑ ^ q =
      volume (ball c r) * PDE.eLpMeanNormOn (ball c r) (ENNReal.ofReal q) f ^ q := by
    rw [e, ← mul_assoc, ENNReal.mul_inv_cancel (volume_ball_ne_zero' c hr)
      (volume_ball_ne_top' c r), one_mul]
  rw [e2, volume_ball_eq_zero_center c r]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow h hq.le) _

/-- The ratio of the volumes of `B_{R/16}` and `B_{R/2}` is at most one. -/
private lemma inv_volume_halfBall_mul_le {R : ℝ} (hR : 0 < R) :
    (volume (ball (0 : Vec d) (R / 2)))⁻¹ * volume (ball (0 : Vec d) (R / 16)) ≤ 1 := by
  have hv2 : volume (ball (0 : Vec d) (R / 2)) =
      ENNReal.ofReal (8 ^ d) * volume (ball (0 : Vec d) (R / 16)) := by
    rw [show R / 2 = 8 * (R / 16) by ring, volume_ball_mul 0 (by norm_num) (by positivity)]
  have hv16 := volume_ball_ne_zero' (0 : Vec d) (by positivity : (0 : ℝ) < R / 16)
  have hv16t := volume_ball_ne_top' (0 : Vec d) (R / 16)
  rw [hv2, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel hv16 hv16t, mul_one]
  exact ENNReal.inv_le_one.2 (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num)))

/-- From the bound on the `L^q` integral over `B_{R/2}` to the normalized norm. -/
private lemma eLpMeanNormOn_halfBall_le_of_lintegral_le {f : Vec d → ℝ} {R q N M : ℝ} (hR : 0 < R)
    (hq : 1 ≤ q) (hN : 1 ≤ N)
    (hf : AEStronglyMeasurable f (volume.restrict (ball (0 : Vec d) (R / 2))))
    (hsum : ∫⁻ x in ball (0 : Vec d) (R / 2), ‖f x‖ₑ ^ q ≤
      ENNReal.ofReal N * (volume (ball (0 : Vec d) (R / 16)) * ENNReal.ofReal M ^ q)) :
    PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) (ENNReal.ofReal q) f ≤ ENNReal.ofReal (N * M) := by
  have hq0 : 0 < q := by linarith
  have hpow : PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) (ENNReal.ofReal q) f ^ q ≤
      ENNReal.ofReal (N * M) ^ q := by
    rw [eLpMeanNormOn_rpow_eq hq0 hf]
    calc _ ≤ (volume (ball (0 : Vec d) (R / 2)))⁻¹ *
          (ENNReal.ofReal N * (volume (ball (0 : Vec d) (R / 16)) * ENNReal.ofReal M ^ q)) :=
          mul_le_mul_right hsum _
      _ = ENNReal.ofReal N * (((volume (ball (0 : Vec d) (R / 2)))⁻¹ *
          volume (ball (0 : Vec d) (R / 16))) * ENNReal.ofReal M ^ q) := by ring
      _ ≤ ENNReal.ofReal N * (1 * ENNReal.ofReal M ^ q) :=
          mul_le_mul_right (mul_le_mul_left (inv_volume_halfBall_mul_le hR) _) _
      _ ≤ ENNReal.ofReal N ^ q * ENNReal.ofReal M ^ q := by
          rw [one_mul]
          refine mul_le_mul_left ?_ _
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal N := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hN
          calc ENNReal.ofReal N = ENNReal.ofReal N ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 hq
      _ = _ := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  exact (ENNReal.rpow_le_rpow_iff hq0).1 hpow

/-- **Covering the half ball by small balls**: if the normalized `L^q` norms of `|g|` on all the
balls `B_{R/16}(c)` with `|c| < 5R/8` are at most `M`, then the normalized `L^q` norm of `|g|` on
`B_{R/2}` is at most `N M`, with `N` depending only on `d`. -/
theorem exists_eLpMeanNormOn_halfBall_le_of_smallBalls [NeZero d] :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (q : ℝ), 1 ≤ q → ∀ (R : ℝ), 0 < R → ∀ (g : Vec d → Vec d) (M : ℝ),
      0 ≤ M →
      (∀ c : Vec d, euclideanNorm c < 5 * R / 8 →
        PDE.eLpMeanNormOn (ball c (R / 16)) (ENNReal.ofReal q)
          (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal M) →
      PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) (ENNReal.ofReal q)
        (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal (N * M) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨coverCard d, (one_le_coverCard d).trans' zero_le_one, fun q hq R hR g M _ hsm => ?_⟩
  obtain ⟨C, hCn, hcov, hcard⟩ := exists_finset_cover hd hR
  have hq0 : 0 < q := by linarith
  have hmeas : ∀ c ∈ C, AEStronglyMeasurable (fun x => euclideanNorm (g x))
      (volume.restrict (ball c (R / 16))) := fun c hc =>
    aestronglyMeasurable_restrict_ball_of_eLpMeanNormOn_le (by positivity) ENNReal.ofReal_ne_top
      (hsm c (hCn c hc))
  have hmeas2 : AEStronglyMeasurable (fun x => euclideanNorm (g x))
      (volume.restrict (ball (0 : Vec d) (R / 2))) := by
    have h1 : AEStronglyMeasurable (fun x => euclideanNorm (g x))
        (volume.restrict (⋃ c ∈ C, ball c (R / 16))) := by
      rw [← Set.iUnion_subtype (fun c => c ∈ C) (fun c => ball c.1 (R / 16)),
        aestronglyMeasurable_iUnion_iff]
      exact fun c => hmeas c.1 c.2
    exact h1.mono_measure (Measure.restrict_mono hcov le_rfl)
  refine eLpMeanNormOn_halfBall_le_of_lintegral_le hR hq (one_le_coverCard d) hmeas2 ?_
  calc _ ≤ ∫⁻ x in ⋃ c ∈ C, ball c (R / 16), ‖euclideanNorm (g x)‖ₑ ^ q :=
        lintegral_mono_set hcov
    _ ≤ ∑ c ∈ C, ∫⁻ x in ball c (R / 16), ‖euclideanNorm (g x)‖ₑ ^ q :=
        lintegral_biUnion_finset_le _ _ _
    _ ≤ ∑ _c ∈ C, volume (ball (0 : Vec d) (R / 16)) * ENNReal.ofReal M ^ q :=
        Finset.sum_le_sum fun c hc => lintegral_ball_le_of_eLpMeanNormOn_le (by positivity) hq0
          (hmeas c hc) (hsm c (hCn c hc))
    _ = C.card * (volume (ball (0 : Vec d) (R / 16)) * ENNReal.ofReal M ^ q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard

end QSH
