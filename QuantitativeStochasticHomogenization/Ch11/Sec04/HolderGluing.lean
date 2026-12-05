import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Gluing local Hölder representatives

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of (11.75): if every point `x` of a set `U` has a representative
of `g` on the ball `B_δ(x)` that is bounded by `M` around `q` and Hölder continuous with
exponent `β` and constant `H`, then `g` has a single representative on `U` which is bounded by
`M` around `q` and Hölder continuous with exponent `β` and constant
`max H (2 M (2 / δ)^β)`.

The local representatives are continuous, so two of them that agree almost everywhere on a ball
agree everywhere there; this makes the glued function `y ↦ G_y y` locally equal to each `G_x`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_eq_norm (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change x i * x i = ‖x i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, pow_two]

private theorem euclideanNorm_sub_le_aux (u v : Vec d) :
    euclideanNorm (u - v) ≤ euclideanNorm u + euclideanNorm v := by
  simp only [euclideanNorm_eq_norm]
  exact norm_sub_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

private theorem euclideanNorm_add_le_aux (u v : Vec d) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v := by
  simp only [euclideanNorm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

private theorem euclideanNorm_sub_comm_aux (u v : Vec d) :
    euclideanNorm (u - v) = euclideanNorm (v - u) := by
  simp only [euclideanNorm_eq_norm]
  exact norm_sub_rev (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

private theorem euclideanNorm_nonneg_aux (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

private theorem euclideanNorm_zero_aux : euclideanNorm (0 : Vec d) = 0 := by
  rw [euclideanNorm_eq_norm]
  simp

private theorem euclideanNorm_pos_aux {x : Vec d} (hx : x ≠ 0) : 0 < euclideanNorm x := by
  rw [euclideanNorm_eq_norm]
  exact norm_pos_iff.2 (by simpa using hx)

private theorem continuous_euclideanNorm_aux : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem isOpen_ball_aux (x : Vec d) (r : ℝ) :
    IsOpen {y : Vec d | euclideanNorm (y - x) < r} :=
  isOpen_lt (continuous_euclideanNorm_aux.comp (continuous_id.sub continuous_const))
    continuous_const

/-- Two functions that are Hölder continuous on a set `W` and agree almost everywhere on `W`
agree everywhere on `W`, provided every point of `W` has a Euclidean ball around it inside `W`. -/
private theorem eq_of_ae_eq_of_holder {W : Set (Vec d)} {H β : ℝ} (hβ : 0 < β)
    (hW : ∀ z ∈ W, ∃ ρ > 0, ∀ y, euclideanNorm (y - z) < ρ → y ∈ W)
    {F₁ F₂ : Vec d → Vec d}
    (h₁ : ∀ y ∈ W, ∀ z ∈ W, euclideanNorm (F₁ y - F₁ z) ≤ H * euclideanNorm (y - z) ^ β)
    (h₂ : ∀ y ∈ W, ∀ z ∈ W, euclideanNorm (F₂ y - F₂ z) ≤ H * euclideanNorm (y - z) ^ β)
    (hae : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ W → F₁ y = F₂ y) :
    ∀ z ∈ W, F₁ z = F₂ z := by
  intro z hz
  by_contra hne
  obtain ⟨ρ, hρ, hρW⟩ := hW z hz
  have hε : 0 < euclideanNorm (F₁ z - F₂ z) := euclideanNorm_pos_aux (sub_ne_zero.2 hne)
  set ε := euclideanNorm (F₁ z - F₂ z) with hεdef
  have hHpos : 0 < |H| + 1 := by positivity
  set κ : ℝ := ε / (3 * (|H| + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  set r : ℝ := min ρ (κ ^ (1 / β)) with hr
  have hrpos : 0 < r := lt_min hρ (Real.rpow_pos_of_pos hκpos _)
  have hball : ∀ y, euclideanNorm (y - z) < r →
      euclideanNorm (F₁ y - F₁ z) < ε / 3 ∧ euclideanNorm (F₂ y - F₂ z) < ε / 3 := by
    intro y hy
    have hyW : y ∈ W := hρW y (lt_of_lt_of_le hy (min_le_left _ _))
    have hpow : euclideanNorm (y - z) ^ β ≤ κ := by
      calc euclideanNorm (y - z) ^ β ≤ (κ ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow (euclideanNorm_nonneg_aux _)
              (le_trans hy.le (min_le_right _ _)) hβ.le
        _ = κ := by
            rw [← Real.rpow_mul hκpos.le, one_div, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    have hkey : |H| * euclideanNorm (y - z) ^ β < ε / 3 := by
      have hnn : 0 ≤ euclideanNorm (y - z) ^ β :=
        Real.rpow_nonneg (euclideanNorm_nonneg_aux _) _
      calc |H| * euclideanNorm (y - z) ^ β ≤ |H| * κ :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ < (|H| + 1) * κ := by nlinarith
        _ = ε / 3 := by rw [hκ]; field_simp
    have hHle : ∀ t : ℝ, 0 ≤ t → H * t ≤ |H| * t := fun t ht =>
      mul_le_mul_of_nonneg_right (le_abs_self H) ht
    have hnn : 0 ≤ euclideanNorm (y - z) ^ β := Real.rpow_nonneg (euclideanNorm_nonneg_aux _) _
    exact ⟨lt_of_le_of_lt ((h₁ y hyW z hz).trans (hHle _ hnn)) hkey,
      lt_of_le_of_lt ((h₂ y hyW z hz).trans (hHle _ hnn)) hkey⟩
  have hdiff : ∀ y, euclideanNorm (y - z) < r → F₁ y ≠ F₂ y := by
    intro y hy heq
    obtain ⟨ha, hb⟩ := hball y hy
    have h1 : F₁ z - F₂ z = (F₁ z - F₁ y) + (F₂ y - F₂ z) := by
      rw [← heq]; abel
    have h2 : ε ≤ euclideanNorm (F₁ z - F₁ y) + euclideanNorm (F₂ y - F₂ z) := by
      rw [hεdef, h1]
      exact euclideanNorm_add_le_aux _ _
    rw [euclideanNorm_sub_comm_aux (F₁ z) (F₁ y)] at h2
    linarith
  have hnull : volume {y : Vec d | euclideanNorm (y - z) < r} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyb
    exact hdiff y hyb (hy (hρW y (lt_of_lt_of_le hyb (min_le_left _ _))))
  have hmem : z ∈ {y : Vec d | euclideanNorm (y - z) < r} := by
    show euclideanNorm (z - z) < r
    rw [sub_self, euclideanNorm_zero_aux]
    exact hrpos
  exact (((isOpen_ball_aux z r).measure_pos volume ⟨z, hmem⟩).ne') hnull

/-- Local Hölder representatives on the balls `B_δ(x)`, `x ∈ U`, glue to a single representative
on `U`: if each ball carries a representative of `g` bounded by `M` around `q` and Hölder
continuous with exponent `β` and constant `H`, then `g` has a representative on `U` bounded by
`M` around `q` and Hölder continuous with exponent `β` and constant
`max H (2 M (2 / δ)^β)`. -/
theorem exists_holder_of_local {U : Set (Vec d)} {δ β H M : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    {g : Vec d → Vec d} (q : Vec d)
    (hloc : ∀ x ∈ U, ∃ G : Vec d → Vec d, (∀ᵐ y ∂volume, y ∈ ball x δ → G y = g y) ∧
      (∀ y ∈ ball x δ, euclideanNorm (G y - q) ≤ M) ∧
      ∀ y ∈ ball x δ, ∀ z ∈ ball x δ,
        euclideanNorm (G y - G z) ≤ H * euclideanNorm (y - z) ^ β) :
    ∃ G : Vec d → Vec d, (∀ᵐ y ∂volume, y ∈ U → G y = g y) ∧
      (∀ y ∈ U, euclideanNorm (G y - q) ≤ M) ∧
      ∀ y ∈ U, ∀ z ∈ U,
        euclideanNorm (G y - G z) ≤ max H (2 * M * (2 / δ) ^ β) * euclideanNorm (y - z) ^ β := by
  have hloc' : ∀ x : Vec d, ∃ G : Vec d → Vec d, x ∈ U →
      ((∀ᵐ y ∂volume, y ∈ ball x δ → G y = g y) ∧
      (∀ y ∈ ball x δ, euclideanNorm (G y - q) ≤ M) ∧
      ∀ y ∈ ball x δ, ∀ z ∈ ball x δ,
        euclideanNorm (G y - G z) ≤ H * euclideanNorm (y - z) ^ β) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨G, hG⟩ := hloc x hx
      exact ⟨G, fun _ => hG⟩
    · exact ⟨g, fun h => absurd h hx⟩
  choose Gc hGc using hloc'
  have hself : ∀ x : Vec d, x ∈ ball x δ := fun x => by
    show euclideanNorm (x - x) < δ
    rw [sub_self, euclideanNorm_zero_aux]
    exact hδ
  have hkey : ∀ x ∈ U, ∀ y ∈ U, y ∈ ball x δ → Gc y y = Gc x y := by
    intro x hx y hy hxy
    obtain ⟨hax, -, hHx⟩ := hGc x hx
    obtain ⟨hay, -, hHy⟩ := hGc y hy
    have hW : ∀ z ∈ ball x δ ∩ ball y δ, ∃ ρ > 0, ∀ w, euclideanNorm (w - z) < ρ →
        w ∈ ball x δ ∩ ball y δ := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      change euclideanNorm (z - x) < δ at hz1
      change euclideanNorm (z - y) < δ at hz2
      refine ⟨min (δ - euclideanNorm (z - x)) (δ - euclideanNorm (z - y)),
        lt_min (by linarith) (by linarith), fun w hw => ⟨?_, ?_⟩⟩
      · have h1 := euclideanNorm_add_le_aux (w - z) (z - x)
        have h2 := lt_of_lt_of_le hw (min_le_left _ _)
        rw [sub_add_sub_cancel] at h1
        change euclideanNorm (w - x) < δ
        linarith
      · have h1 := euclideanNorm_add_le_aux (w - z) (z - y)
        have h2 := lt_of_lt_of_le hw (min_le_right _ _)
        rw [sub_add_sub_cancel] at h1
        change euclideanNorm (w - y) < δ
        linarith
    have hae : ∀ᵐ w ∂(volume : Measure (Vec d)), w ∈ ball x δ ∩ ball y δ → Gc y w = Gc x w := by
      filter_upwards [hax, hay] with w h1 h2 hw
      rw [h2 hw.2, h1 hw.1]
    exact eq_of_ae_eq_of_holder (H := H) hβ hW
      (fun a ha b hb => hHy a ha.2 b hb.2) (fun a ha b hb => hHx a ha.1 b hb.1) hae y
      ⟨hxy, hself y⟩
  have hM : ∀ y ∈ U, euclideanNorm (Gc y y - q) ≤ M := fun y hy =>
    (hGc y hy).2.1 y (hself y)
  refine ⟨fun y => Gc y y, ?_, hM, ?_⟩
  · obtain ⟨c, hcU, hc, hUc⟩ : ∃ t, t ⊆ U ∧ Set.Countable t ∧ U ⊆ closure t :=
      (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
    have hcount : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ x ∈ c, y ∈ ball x (δ / 2) → y ∈ U →
        Gc y y = g y := by
      rw [ae_ball_iff hc]
      intro x hx
      filter_upwards [(hGc x (hcU hx)).1] with y hy hyb hyU
      have hyx : y ∈ ball x δ := by
        change euclideanNorm (y - x) < δ
        change euclideanNorm (y - x) < δ / 2 at hyb
        linarith
      rw [hkey x (hcU hx) y hyU hyx]
      exact hy hyx
    filter_upwards [hcount] with y hy hyU
    obtain ⟨x, hxy, hxc⟩ := mem_closure_iff.1 (hUc hyU) _
      (isOpen_ball_aux y (δ / 2)) (show y ∈ {w : Vec d | euclideanNorm (w - y) < δ / 2} by
        show euclideanNorm (y - y) < δ / 2
        rw [sub_self, euclideanNorm_zero_aux]
        linarith)
    refine hy x hxc ?_ hyU
    change euclideanNorm (y - x) < δ / 2
    rw [euclideanNorm_sub_comm_aux]
    exact hxy
  · intro y hy z hz
    have hnn : 0 ≤ euclideanNorm (y - z) ^ β := Real.rpow_nonneg (euclideanNorm_nonneg_aux _) _
    have hM0 : 0 ≤ M := (euclideanNorm_nonneg_aux _).trans (hM y hy)
    by_cases hnear : euclideanNorm (y - z) < δ / 2
    · have hzy : z ∈ ball y δ := by
        change euclideanNorm (z - y) < δ
        rw [euclideanNorm_sub_comm_aux]
        linarith
      show euclideanNorm (Gc y y - Gc z z) ≤ _
      rw [hkey y hy z hz hzy]
      exact ((hGc y hy).2.2 y (hself y) z hzy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    · push Not at hnear
      have h1 : 1 ≤ 2 / δ * euclideanNorm (y - z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have h2 : 1 ≤ (2 / δ * euclideanNorm (y - z)) ^ β := Real.one_le_rpow h1 hβ.le
      rw [Real.mul_rpow (by positivity) (euclideanNorm_nonneg_aux _)] at h2
      have h3 : euclideanNorm (Gc y y - Gc z z) ≤ 2 * M := by
        have e : Gc y y - Gc z z = (Gc y y - q) - (Gc z z - q) := by abel
        rw [e]
        have := euclideanNorm_sub_le_aux (Gc y y - q) (Gc z z - q)
        linarith [hM y hy, hM z hz]
      calc euclideanNorm (Gc y y - Gc z z) ≤ 2 * M := h3
        _ ≤ 2 * M * ((2 / δ) ^ β * euclideanNorm (y - z) ^ β) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = (2 * M * (2 / δ) ^ β) * euclideanNorm (y - z) ^ β := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

end QSH
