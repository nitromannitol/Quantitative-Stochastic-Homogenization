import QuantitativeStochasticHomogenization.Ch11.Sec04.TwoScalePatch
import QuantitativeStochasticHomogenization.Ch11.Sec04.OverlapTerm
import QuantitativeStochasticHomogenization.Ch11.Sec04.HoelderTerm
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryTerm
import QuantitativeStochasticHomogenization.Ch11.Sec04.CorrectorTerm
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap

/-!
# The two-scale estimate at a fixed scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Steps 4–8 at the scale `ε`.

The patch estimate `QSH.exists_twoScale_patch_le` is applied with the slopes `pₙ = G(ρ n)`,
`ρ = 3ᵏ ε`, taken from a Hölder representative `G` of `∇u` at distance `> r` from `∂U`. Its five
error terms are bounded by the Hölder term, the overlap term, the boundary term and the
corrector term, the latter four in the form of the earlier modules of this section.

* `QSH.exists_fixedScale_le`: the resulting bound on the `Ĥ⁻¹(U)` norms of `∇uᵋ - ∇u` and
  `D_pL(∇uᵋ, ·/ε) - D L̄(∇u)` in terms of the Hölder modulus, the boundary layer, the deviations
  `Dₙ` of the patches and the normalized `Ĥ⁻¹` errors `eₙ` of the minimizers.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_le_sqrt_mul_aux {v : Vec d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l, |v l| ≤ M) : euclideanNorm v ≤ Real.sqrt d * M := by
  have hsq : euclideanSq v ≤ d * M ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, M ^ 2 := Finset.sum_le_sum fun l _ => by
          have := h l
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * M ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * M := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

/-- The Hölder bound for the slopes at two lattice-scale-close points far from the boundary. -/
private theorem norm_sub_le_holder {U : Set (Vec d)} {G : Vec d → Vec d} {A β r ρ : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
      euclideanNorm (G x - G y) ≤ A * (euclideanNorm (x - y) / r) ^ β)
    {x y : Vec d} (hx : r < Metric.infDist x Uᶜ) (hy : r < Metric.infDist y Uᶜ)
    (hxy : ∀ i, |x i - y i| ≤ 2 * ρ) :
    euclideanNorm (G x - G y) ≤ 2 * Real.sqrt d * (A * (ρ / r) ^ β) := by
  have h1 : euclideanNorm (x - y) ≤ Real.sqrt d * (2 * ρ) :=
    euclideanNorm_le_sqrt_mul_aux (by positivity) fun l => by simpa using hxy l
  have hs : 1 ≤ 2 * Real.sqrt d := by
    have : (1 : ℝ) ≤ Real.sqrt d := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hd
    linarith
  calc euclideanNorm (G x - G y) ≤ A * (euclideanNorm (x - y) / r) ^ β := hH x y hx hy
    _ ≤ A * ((2 * Real.sqrt d) * (ρ / r)) ^ β := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (div_nonneg (euclideanNorm_nonneg _) hr.le) ?_ hβ) hA
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hr]
        linarith
    _ = A * ((2 * Real.sqrt d) ^ β * (ρ / r) ^ β) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ A * ((2 * Real.sqrt d) * (ρ / r) ^ β) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hA
        calc (2 * Real.sqrt d) ^ β ≤ (2 * Real.sqrt d) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs hβ1
          _ = 2 * Real.sqrt d := Real.rpow_one _
    _ = 2 * Real.sqrt d * (A * (ρ / r) ^ β) := by ring

/-- The Hölder bound at the scale `√d ρ` is at most `√d` times the bound at the scale `ρ`. -/
private theorem holder_scale_le {A β r ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hr : 0 < r)
    (hA : 0 ≤ A) (hβ1 : β ≤ 1) :
    A * (Real.sqrt d * ρ / r) ^ β ≤ 2 * Real.sqrt d * (A * (ρ / r) ^ β) := by
  have hs : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have h1 : (Real.sqrt d) ^ β ≤ Real.sqrt d :=
    calc (Real.sqrt d) ^ β ≤ (Real.sqrt d) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs hβ1
      _ = Real.sqrt d := Real.rpow_one _
  calc A * (Real.sqrt d * ρ / r) ^ β = A * ((Real.sqrt d) ^ β * (ρ / r) ^ β) := by
        rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ A * (Real.sqrt d * (ρ / r) ^ β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hA
    _ ≤ 2 * Real.sqrt d * (A * (ρ / r) ^ β) := by
        have : 0 ≤ Real.sqrt d * (A * (ρ / r) ^ β) := by positivity
        nlinarith

/-- At most `5 ^ d` lattice points are at distance at most `2` from a given one. -/
private theorem card_filter_near_le (S : Finset (LatticeIndex d)) (n : LatticeIndex d) :
    (S.filter (fun m => ∀ i, |n i - m i| ≤ 2)).card ≤ 5 ^ d := by
  classical
  refine (Finset.card_le_card (t := Fintype.piFinset fun i : Fin d => Finset.Icc (n i - 2)
    (n i + 2)) fun m hm => ?_).trans ?_
  · rw [Fintype.mem_piFinset]
    intro i
    have := abs_le.1 ((Finset.mem_filter.1 hm).2 i)
    rw [Finset.mem_Icc]
    omega
  · rw [Fintype.card_piFinset]
    simp only [Int.card_Icc]
    have h5 : ∀ x : Fin d, (n x + 2 + 1 - (n x - 2)).toNat = 5 := fun x => by omega
    simp [h5]

/-- The number of lattice points `n` with `|ρ nᵢ| ≤ 1/2` is at most `(2 / ρ)^d`. -/
private theorem card_mul_pow_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (S : Finset (LatticeIndex d))
    (hS : ∀ n ∈ S, ∀ i, |ρ * (n i : ℝ)| ≤ 1 / 2) : (S.card : ℝ) * ρ ^ d ≤ 2 ^ d := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊1 / (2 * ρ)⌋ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Int.floor_nonneg.2 (by positivity)
  have hNle : (N : ℝ) ≤ 1 / (2 * ρ) := hN ▸ Int.floor_le _
  have hsub : S ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (-N) N := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hh := hS n hn i
    have e := abs_mul ρ (n i : ℝ)
    rw [abs_of_pos hρ] at e
    rw [e] at hh
    have h2 : |(n i : ℝ)| ≤ 1 / (2 * ρ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h3 := abs_le.1 h2
    rw [hN]
    exact ⟨by
      rw [neg_le]
      exact Int.le_floor.2 (by push_cast; linarith), Int.le_floor.2 h3.2⟩
  have hc : (S.card : ℝ) ≤ (2 / ρ) ^ d := by
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h1
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ((N + 1 - -N).toNat : ℝ) ≤ 2 / ρ := by
      have : (((N + 1 - -N).toNat : ℤ) : ℝ) = 2 * N + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      have h3 : ((N + 1 - -N).toNat : ℝ) = (((N + 1 - -N).toNat : ℤ) : ℝ) := by norm_cast
      rw [h3, this]
      have : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
      have e : 2 * (1 / (2 * ρ)) = 1 / ρ := by field_simp
      have e2 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
      linarith
    calc (S.card : ℝ) ≤ (((N + 1 - -N).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (2 / ρ) ^ d := by
          push_cast
          exact pow_le_pow_left₀ (by positivity) h2 d
  calc (S.card : ℝ) * ρ ^ d ≤ (2 / ρ) ^ d * ρ ^ d :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hρ.ne']

private theorem volume_patch_eq (k : ℕ) (m : LatticeIndex d) :
    volume {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} =
      volume (triadicCube d (k + 2)) :=
  (measurePreserving_sub_right volume (latticeShift ((3 ^ k : ℤ) • m))).measure_preimage
    (isOpen_triadicCube (k + 2)).measurableSet.nullMeasurableSet

/-- The `Ĥ⁻¹` norm of the flux error of a patch minimizer is finite. -/
private theorem vectorHat_flux_ne_top {Λ K : ℝ} {L : Lagrangian d Λ K} {k : ℕ}
    {m : LatticeIndex d} {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}
      p v g) (c : Vec d) :
    vectorHatNegativeSobolevNorm
      {y | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}
      (fun y => L.flux (g y) y - c) ≠ ⊤ := by
  have hQt : volume {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} ≠
      ⊤ := by
    rw [volume_patch_eq]
    exact volume_triadicCube_ne_top d _
  have hQ0 : volume {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} ≠
      0 := by
    rw [volume_patch_eq]
    exact volume_triadicCube_ne_zero d _
  have : IsFiniteMeasure (volume.restrict
      {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}) :=
    isFiniteMeasure_restrict.mpr hQt
  have hg : MemLp g 2 (volume.restrict
      {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}) := by
    have := hv.1.2.1
    convert this.add (memLp_const p) using 1
    funext x
    simp
  have hF : MemLp (fun y => L.flux (g y) y - c) 2 (volume.restrict
      {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}) :=
    (L.memLp_flux_comp hQt hg).sub (memLp_const c)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (vectorHatNegativeSobolevNorm_le_rms hQ0 hQt hF)

/-- The sum of the overlap bounds over neighbouring patches. -/
private theorem overlap_sum_le (S : Finset (LatticeIndex d)) (Λ V Y : ℝ) (hV : 0 ≤ V)
    (p : LatticeIndex d → Vec d) (D : LatticeIndex d → ℝ) (hD0 : ∀ n ∈ S, 0 ≤ D n)
    (hp : ∀ n ∈ S, ∀ m ∈ S, (∀ i, |n i - m i| ≤ 2) → euclideanSq (p m - p n) ≤ Y ^ 2) :
    ∑ n ∈ S, ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
        3 ^ d * (8 * Λ * V * euclideanSq (p m - p n) + 32 * V * D n) ≤
      3 ^ d * 5 ^ d * V * (8 * |Λ| * (S.card * Y ^ 2) + 32 * ∑ n ∈ S, D n) := by
  classical
  have hpt : ∀ n ∈ S, ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
      3 ^ d * (8 * Λ * V * euclideanSq (p m - p n) + 32 * V * D n) ≤
      5 ^ d * (3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n)) := by
    intro n hn
    have hnn : 0 ≤ 3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n) := by
      have := hD0 n hn
      positivity
    calc ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
          3 ^ d * (8 * Λ * V * euclideanSq (p m - p n) + 32 * V * D n)
        ≤ ∑ _m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
            3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hmS, hnm⟩ := Finset.mem_filter.1 hm
          have h1 := hp n hn m hmS hnm
          have h0 := euclideanSq_nonneg (p m - p n)
          have h2 : Λ * euclideanSq (p m - p n) ≤ |Λ| * Y ^ 2 :=
            calc Λ * euclideanSq (p m - p n) ≤ |Λ| * euclideanSq (p m - p n) :=
                  mul_le_mul_of_nonneg_right (le_abs_self Λ) h0
              _ ≤ |Λ| * Y ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg Λ)
          have h3 : 0 ≤ (3 : ℝ) ^ d := by positivity
          have : 8 * Λ * V * euclideanSq (p m - p n) + 32 * V * D n ≤
              V * (8 * |Λ| * Y ^ 2 + 32 * D n) := by nlinarith
          calc 3 ^ d * (8 * Λ * V * euclideanSq (p m - p n) + 32 * V * D n)
              ≤ 3 ^ d * (V * (8 * |Λ| * Y ^ 2 + 32 * D n)) :=
                mul_le_mul_of_nonneg_left this h3
            _ = _ := by ring
      _ = (S.filter (fun m => ∀ i, |n i - m i| ≤ 2)).card *
            (3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 ^ d * (3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_near_le S n) hnn
  calc _ ≤ ∑ n ∈ S, 5 ^ d * (3 ^ d * V * (8 * |Λ| * Y ^ 2 + 32 * D n)) :=
        Finset.sum_le_sum hpt
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

/-- The overlap term in terms of the Hölder modulus `Y` and the deviations. -/
private theorem overlap_sqrt_le {Λ ε ρ Vv Y Zs Zi Sc X : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (hZs : 0 ≤ Zs) (hZsi : Zs ≤ Zi) (hSc : Sc * ρ ^ d ≤ 2 ^ d)
    (hεV : ε ^ d * Vv = (9 * ρ) ^ d)
    (hX : X ≤ ε ^ d * (3 ^ d * 5 ^ d * Vv * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs))) :
    Real.sqrt X ≤ Real.sqrt (135 ^ d * (8 * |Λ| * 2 ^ d + 32)) *
      (Y + Real.sqrt (ρ ^ d * Zi)) := by
  have hz : 0 ≤ ρ ^ d * Zi := mul_nonneg (by positivity) (hZs.trans hZsi)
  have h135 : (135 : ℝ) ^ d = 9 ^ d * 3 ^ d * 5 ^ d := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have e : ε ^ d * (3 ^ d * 5 ^ d * Vv * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs)) =
      135 ^ d * (ρ ^ d * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs)) := by
    have : ε ^ d * (3 ^ d * 5 ^ d * Vv * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs)) =
        (ε ^ d * Vv) * (3 ^ d * 5 ^ d) * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs) := by ring
    rw [this, hεV, mul_pow, h135]
    ring
  have h1 : ρ ^ d * (8 * |Λ| * (Sc * Y ^ 2) + 32 * Zs) ≤
      8 * |Λ| * 2 ^ d * Y ^ 2 + 32 * (ρ ^ d * Zi) := by
    have a1 : 8 * |Λ| * Y ^ 2 * (Sc * ρ ^ d) ≤ 8 * |Λ| * Y ^ 2 * 2 ^ d :=
      mul_le_mul_of_nonneg_left hSc (by positivity)
    have a2 : ρ ^ d * Zs ≤ ρ ^ d * Zi := mul_le_mul_of_nonneg_left hZsi (by positivity)
    nlinarith
  have h2 : X ≤ (135 ^ d * (8 * |Λ| * 2 ^ d + 32)) * (Y ^ 2 + ρ ^ d * Zi) := by
    have hb : 0 ≤ 8 * |Λ| * 2 ^ d := by positivity
    have ha : (0 : ℝ) ≤ 135 ^ d := by positivity
    have hy : 0 ≤ Y ^ 2 := sq_nonneg Y
    nlinarith [mul_nonneg ha (mul_nonneg hb hz), mul_nonneg ha hy,
      mul_le_mul_of_nonneg_left h1 ha]
  refine (Real.sqrt_le_sqrt h2).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg (ρ ^ d * Zi)]

/-- The square root of the boundary term. -/
private theorem sqrt_boundary_le {C K E R V J I : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hR : 0 ≤ R) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hJ : 0 ≤ J)
    (h : I ≤ C * ((K + E + K + R) ^ 2 * V + J)) :
    Real.sqrt I ≤ Real.sqrt C * (2 * ((K + E) * Real.sqrt V) + R + Real.sqrt J) := by
  have hsV : Real.sqrt V ≤ 1 := Real.sqrt_le_one.2 hV1
  have hsV0 := Real.sqrt_nonneg V
  have hY : (K + E + K + R) * Real.sqrt V ≤ 2 * ((K + E) * Real.sqrt V) + R := by
    nlinarith [mul_nonneg hR (sub_nonneg.2 hsV), mul_nonneg hK hsV0]
  have hY0 : 0 ≤ (K + E + K + R) * Real.sqrt V := by positivity
  have e : (K + E + K + R) ^ 2 * V = ((K + E + K + R) * Real.sqrt V) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV0]
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul hC, e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hJ, Real.sqrt_nonneg J]


/-- The final linear combination of the bounds on the four terms. -/
private theorem combine_aux {cc sN sC sd M H a1 a3 a4 a5 P Q R S' : ℝ}
    (hM : M = 4 * cc + (1 + sN + sC) * (2 * sd) + sN + 3 * sC) (hcc : 0 ≤ cc) (hsN : 0 ≤ sN)
    (hsC : 0 ≤ sC) (hsd : 0 ≤ sd) (ha1 : 0 ≤ a1) (hH : 0 ≤ H) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (ha5 : 0 ≤ a5) (hP : P ≤ 4 * cc * a5) (hQ : Q ≤ 2 * sd * H)
    (hR : R ≤ sN * (2 * sd * H + a4)) (hS : S' ≤ sC * (2 * a1 + 2 * sd * H + a3)) :
    P + Q + R + S' ≤ M * (a1 + H + a3 + a4 + a5) := by
  subst hM
  nlinarith [mul_nonneg hsN hsd, mul_nonneg hsC hsd, mul_nonneg (mul_nonneg hsN hsd) hH,
    mul_nonneg (mul_nonneg hsC hsd) hH, mul_nonneg hsN ha4, mul_nonneg hsC ha1,
    mul_nonneg hsC ha3, mul_nonneg hcc ha5, mul_nonneg hsd hH, mul_nonneg hsN ha1,
    mul_nonneg hsN ha3, mul_nonneg hsN ha5, mul_nonneg hsC ha4, mul_nonneg hsC ha5,
    mul_nonneg hsd ha1, mul_nonneg hsd ha3, mul_nonneg hsd ha4, mul_nonneg hsd ha5,
    mul_nonneg hsN hH, mul_nonneg hsC hH, mul_nonneg hcc ha1, mul_nonneg hcc hH,
    mul_nonneg hcc ha3, mul_nonneg hcc ha4]

/-- The factor `(1 + ρ⁻¹)²` turns `ρ^{d/2 + 1}` into `ρ^{d/2 - 1}`. -/
private theorem corrector_factor_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (1 + ρ⁻¹) ^ 2 * ρ ^ ((d : ℝ) / 2 + 1) ≤ 4 * ρ ^ ((d : ℝ) / 2 - 1) := by
  have h1 : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.2 hρ1
  have h2 : (1 + ρ⁻¹) ^ 2 ≤ 4 * (ρ ^ 2)⁻¹ := by
    have : (1 + ρ⁻¹) ^ 2 ≤ (2 * ρ⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (1 + ρ⁻¹) ^ 2 ≤ (2 * ρ⁻¹) ^ 2 := this
      _ = 4 * (ρ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; norm_num
  have h3 : ρ ^ ((d : ℝ) / 2 + 1) = ρ ^ ((d : ℝ) / 2 - 1) * ρ ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hρ]
    ring_nf
  rw [h3]
  calc (1 + ρ⁻¹) ^ 2 * (ρ ^ ((d : ℝ) / 2 - 1) * ρ ^ 2)
      ≤ 4 * (ρ ^ 2)⁻¹ * (ρ ^ ((d : ℝ) / 2 - 1) * ρ ^ 2) := by
        gcongr
    _ = 4 * ρ ^ ((d : ℝ) / 2 - 1) := by field_simp

/-- **The two-scale estimate at a fixed scale** (Steps 4–8 of the proof of Theorem 11.10): let
`G` be a representative of `∇u` at distance `> r` from `∂U` with Hölder bound
`A (|x - y| / r)^β`, let `ρ = 3^k ε ≤ r / 4`, and take as patch slopes `pₙ = G(ρ n)` with unit-scale
minimizers `vf n pₙ` on `3^k n + □_{k+2}`. If the normalized `Ĥ⁻¹` errors of these minimizers are
at most `eₙ` and the deviations `|μ - L̄|` at slope `pₙ` on the neighbouring patches and their cells
are at most `Dₙ`, then the `Ĥ⁻¹(U)` norms of `∇uᵋ - ∇u` and `D_pL(∇uᵋ, ·/ε) - D L̄(∇u)` are at
most `C |U|^{-1/2}` times
`(K + |D L̄(0)|) |U_{4r}|^{1/2} + A (ρ/r)^β + ‖∇u‖_{L²(U_{4r})} + (ρ^d Σ Dₙ)^{1/2}
  + ρ^{d/2 - 1} Σ eₙ`, where `U_{4r}` is the boundary layer of width `4r`. -/
theorem exists_fixedScale_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (P : Measure (Lagrangian d Λ K)),
      LagrangianLawHypotheses P → ∀ (L : Lagrangian d Λ K) (U : Set (Vec d)), IsOpen U →
      U ⊆ triadicCube d 0 → volume U ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) → H1 U u g →
      HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ (k : ℕ) (r : ℝ), 4 * ((3 : ℝ) ^ k * ε) ≤ r → r ≤ 1 →
      ∀ (G : Vec d → Vec d) (A β : ℝ), 0 ≤ A → 0 ≤ β → β ≤ 1 →
      (∀ᵐ x ∂volume, r < Metric.infDist x Uᶜ → G x = g x) →
      (∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
        euclideanNorm (G x - G y) ≤ A * (euclideanNorm (x - y) / r) ^ β) →
      ∀ (vf : LatticeIndex d → Vec d → Vec d → ℝ)
        (gf : LatticeIndex d → Vec d → Vec d → Vec d),
      (∀ n p, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        p (vf n p) (gf n p)) →
      ∀ (I : Finset (LatticeIndex d)) (e D : LatticeIndex d → ℝ),
      (∀ n : LatticeIndex d,
        r < Metric.infDist (((3 : ℝ) ^ k * ε) • latticeShift n) Uᶜ → n ∈ I) →
      (∀ n ∈ I, 0 ≤ e n ∧ 0 ≤ D n) →
      (∀ n ∈ I, ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
        (vectorHatNegativeSobolevNorm
            {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun y => gf n (G (((3 : ℝ) ^ k * ε) • latticeShift n)) y -
              G (((3 : ℝ) ^ k * ε) • latticeShift n)) +
          vectorHatNegativeSobolevNorm
            {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun y => L.flux (gf n (G (((3 : ℝ) ^ k * ε) • latticeShift n)) y) y -
              effFlux P (G (((3 : ℝ) ^ k * ε) • latticeShift n)))) ≤
        ENNReal.ofReal (e n)) →
      (∀ n ∈ I, ∀ m : LatticeIndex d, (∀ i, |n i - m i| ≤ 2) →
        (∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈
          partitionCube k 2 j} (G (((3 : ℝ) ^ k * ε) • latticeShift n)) -
            effLagrangian P (G (((3 : ℝ) ^ k * ε) • latticeShift n))| ≤ D n) ∧
        |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)}
            (G (((3 : ℝ) ^ k * ε) • latticeShift n)) -
          effLagrangian P (G (((3 : ℝ) ^ k * ε) • latticeShift n))| ≤ D n) →
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U
            (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
        ENNReal.ofReal (C * (volume U).toReal ^ ((-1 : ℝ) / 2) *
          ((K + euclideanNorm (effFlux P 0)) *
              Real.sqrt (volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})) +
            A * ((3 : ℝ) ^ k * ε / r) ^ β +
            Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}, euclideanSq (g x)) +
            Real.sqrt (((3 : ℝ) ^ k * ε) ^ d * ∑ n ∈ I, D n) +
            ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 - 1) * ∑ n ∈ I, e n)) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C₁, hC₁, hpatch⟩ := exists_twoScale_patch_le (d := d) Λ
  obtain ⟨Cc, hCc, hcor⟩ := exists_corrector_term_le (d := d)
  obtain ⟨C₅, hC₅, hbd⟩ := exists_boundary_term_le (d := d) Λ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 135 ^ d * (8 * |Λ| * 2 ^ d + 32) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * Cc + (1 + Real.sqrt N + Real.sqrt C₅) * (2 * Real.sqrt d) +
      Real.sqrt N + 3 * Real.sqrt C₅ := ⟨_, rfl⟩
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hs5 : 0 < Real.sqrt C₅ := Real.sqrt_pos.2 hC₅
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨C₁ * M, by positivity, ?_⟩
  intro K hK P hP L U hUo hUc hU0 ε hε uε u gε g hdiff hu hsolε hsolg k r hkr hr1 G A β hA hβ hβ1
    hae hH vf gf hvf I e D hI heD hbe hD
  have hρ : 0 < (3 : ℝ) ^ k * ε := by positivity
  have hr : 0 < r := by linarith
  have hρ1 : (3 : ℝ) ^ k * ε ≤ 1 := by linarith
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hUc)
  have hUvol : volume.real U ≤ 1 := by
    have := measureReal_mono hUc (volume_triadicCube_ne_top d 0)
    rwa [volumeReal_triadicCube, pow_zero, one_pow] at this
  have hWvol : volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}) ≤ 1 :=
    (measureReal_mono Set.inter_subset_left hUt).trans hUvol
  -- the patch slopes and the finiteness of the patch flux errors
  set pf : LatticeIndex d → Vec d := fun n => G (((3 : ℝ) ^ k * ε) • latticeShift n) with hpf
  set b : LatticeIndex d → ℝ := fun n => (vectorHatNegativeSobolevNorm
    {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
    (fun y => L.flux (gf n (pf n) y) y - effFlux P (pf n))).toReal with hb
  have hvn : ∀ n, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
      (pf n) (vf n (pf n)) (gf n (pf n)) := fun n => hvf n (pf n)
  have hb' : ∀ n, vectorHatNegativeSobolevNorm
      {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
      (fun y => L.flux (gf n (pf n) y) y - effFlux P (pf n)) ≤ ENNReal.ofReal (b n) :=
    fun n => (ENNReal.ofReal_toReal (vectorHat_flux_ne_top (hvn n) _)).ge
  obtain ⟨η, S, θ, hη01, hη1, hθsupp, hθ0, hθsum, hSne, hnS, hθN, key⟩ :=
    hpatch K hK P hP L U hUo hUc hU0 ε hε uε u gε g hdiff hu hsolε hsolg k r (by linarith) pf
      (fun n => vf n (pf n)) (fun n => gf n (pf n)) hvn b (fun n => ENNReal.toReal_nonneg) hb'
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the active cutoffs
  have hθs : ∀ n x, θ n x ≠ 0 →
      (∀ i, |x i - ((3 : ℝ) ^ k * ε) * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε) ∧
        2 * r ≤ Metric.infDist x Uᶜ := fun n x hx => hθsupp n x (subset_tsupport _ hx)
  have hθ1 : ∀ x, ∑ n ∈ S, θ n x ≤ 1 := fun x => by
    rw [hθsum x]
    exact (hη01 x).2
  have hhol := hoelder_term_le hUt (g := g) (G := G) hρ (by linarith) hA hβ hae hH S θ hθ0 hθ1 hθs
  have hSdist : ∀ n ∈ S, r < Metric.infDist (((3 : ℝ) ^ k * ε) • latticeShift n) Uᶜ :=
    fun n hn => by
      obtain ⟨x, hx⟩ := hSne n hn
      exact hhol.1 n x hx
  have hSI : ∀ n ∈ S, n ∈ I := fun n hn => hI n (hSdist n hn)
  have hSbox : ∀ n ∈ S, ∀ x : Vec d, (∀ i, |x i - ((3 : ℝ) ^ k * ε) * (n i : ℝ)| ≤
      (3 : ℝ) ^ k * ε) → r < Metric.infDist x Uᶜ := by
    intro n hn x hx
    obtain ⟨x₀, hx₀⟩ := hSne n hn
    obtain ⟨hb0, h2⟩ := hθs n x₀ hx₀
    have hdist : dist x₀ x ≤ 2 * ((3 : ℝ) ^ k * ε) :=
      (dist_pi_le_iff (by positivity)).2 fun i => by
        rw [Real.dist_eq]
        have h1 := abs_le.1 (hb0 i)
        have h3 := abs_le.1 (hx i)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have := Metric.infDist_le_infDist_add_dist (x := x₀) (y := x) (s := Uᶜ)
    linarith
  set Y : ℝ := 2 * Real.sqrt d * (A * ((3 ^ k * ε) / r) ^ β) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hHc : ∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
      (∀ i, |x i - y i| ≤ 2 * ((3 : ℝ) ^ k * ε)) → euclideanNorm (G x - G y) ≤ Y :=
    fun x y hx hy hxy => norm_sub_le_holder hd hρ hr hA hβ hβ1 hH hx hy hxy
  -- the Hölder term
  have hT2 : Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - pf n)) ≤ Y := by
    calc Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - pf n))
        ≤ Real.sqrt (volume.real U *
            (A * (Real.sqrt d * ((3 : ℝ) ^ k * ε) / r) ^ β) ^ 2) := Real.sqrt_le_sqrt hhol.2
      _ ≤ Real.sqrt ((A * (Real.sqrt d * ((3 : ℝ) ^ k * ε) / r) ^ β) ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_left (sq_nonneg _) hUvol)
      _ = A * (Real.sqrt d * ((3 : ℝ) ^ k * ε) / r) ^ β := Real.sqrt_sq (by positivity)
      _ ≤ Y := holder_scale_le hd hρ hr hA hβ1
  -- the overlap term
  have hθ1' : ∀ n x, θ n x ≤ 1 := fun n x => by
    by_cases hn : n ∈ S
    · exact (Finset.single_le_sum (f := fun n => θ n x) (fun m _ => hθ0 m x) hn).trans (hθ1 x)
    · simp [hnS n hn]
  have hD' : ∀ n ∈ S, ∀ m ∈ S, (∀ i, |n i - m i| ≤ 2) →
      (∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈
        partitionCube k 2 j} (pf n) - effLagrangian P (pf n)| ≤ D n) ∧
      |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} (pf n) -
        effLagrangian P (pf n)| ≤ D n := fun n hn m _ hnm => hD n (hSI n hn) m hnm
  have hov := setIntegral_overlap_term_le (P := P) U hε k S θ hθ0 hθ1'
    (fun n x hx => (hθs n x hx).1) pf (fun n => vf n (pf n)) (fun n => gf n (pf n)) hvn D hD'
  have hsum := overlap_sum_le S Λ (volume.real (triadicCube d (k + 2))) Y measureReal_nonneg pf D
    (fun n hn => (heD n (hSI n hn)).2) (fun n hn m hm hnm => by
      rw [euclideanSq_eq_euclideanNorm_sq]
      refine pow_le_pow_left₀ (euclideanNorm_nonneg _) (hHc _ _ (hSdist m hm) (hSdist n hn)
        fun i => ?_) 2
      have h1 : (((3 : ℝ) ^ k * ε) • latticeShift m) i -
          (((3 : ℝ) ^ k * ε) • latticeShift n) i = ((3 : ℝ) ^ k * ε) * ((m i : ℝ) - n i) := by
        simp [latticeShift, mul_sub]
      rw [h1, abs_mul, abs_of_pos hρ]
      have h2 : |((m i : ℝ) - n i)| ≤ 2 := by
        rw [abs_sub_comm]
        exact_mod_cast hnm i
      nlinarith)
  have hSc := card_mul_pow_le hρ hρ1 S (fun n hn i => by
    have hmem : ((3 : ℝ) ^ k * ε) • latticeShift n ∈ U := by
      by_contra h
      have := Metric.infDist_zero_of_mem (show ((3 : ℝ) ^ k * ε) • latticeShift n ∈ Uᶜ from h)
      linarith [hSdist n hn]
    have := mem_triadicCube_iff.1 (hUc hmem) i
    simp only [latticeShift, Pi.smul_apply, smul_eq_mul, pow_zero] at this
    exact this.le)
  have hεV : ε ^ d * volume.real (triadicCube d (k + 2)) = (9 * ((3 : ℝ) ^ k * ε)) ^ d := by
    rw [volumeReal_triadicCube, ← mul_pow]
    congr 1
    ring
  have hT3 := overlap_sqrt_le (Λ := Λ) (ε := ε) (Vv := volume.real (triadicCube d (k + 2)))
    (Zs := ∑ n ∈ S, D n) (Zi := ∑ n ∈ I, D n) (Sc := S.card) hρ hY0
    (Finset.sum_nonneg fun n hn => (heD n (hSI n hn)).2)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => hSI n hn)
      fun n hn _ => (heD n hn).2) hSc hεV
    (hov.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg hε.le d)))
  rw [← hN] at hT3
  -- the boundary term
  have hpR : ∀ n ∈ S, ∀ᵐ x ∂volume, (∀ i, |x i - ((3 : ℝ) ^ k * ε) * (n i : ℝ)| ≤
      (3 : ℝ) ^ k * ε) → euclideanNorm (pf n) ≤ euclideanNorm (g x) + Y := by
    intro n hn
    filter_upwards [hae] with x hx hbx
    have hxd := hSbox n hn x hbx
    have h1 := hHc (((3 : ℝ) ^ k * ε) • latticeShift n) x (hSdist n hn) hxd fun i => by
      have h2 : (((3 : ℝ) ^ k * ε) • latticeShift n) i - x i =
          -(x i - ((3 : ℝ) ^ k * ε) * (n i : ℝ)) := by
        simp [latticeShift]
      rw [h2, abs_neg]
      linarith [hbx i]
    rw [hx hxd] at h1
    have h3 := euclideanNorm_add_le (g x) (pf n - g x)
    rw [add_sub_cancel] at h3
    linarith
  have hbd' := hbd K (by linarith) L U hUo.measurableSet hUt ε hε k r (by linarith) S θ η hθ0
    hθsum hη01 hη1 (fun n x hx => hθs n x hx) pf (fun n => vf n (pf n)) (fun n => gf n (pf n))
    hvn (K + euclideanNorm (effFlux P 0)) Y
    (add_nonneg (by linarith) (euclideanNorm_nonneg _)) hY0 g hu.2.1 hpR
  have hT5 := sqrt_boundary_le hC₅.le (by linarith) (euclideanNorm_nonneg (effFlux P 0)) hY0
    measureReal_nonneg hWvol (integral_nonneg fun x => euclideanSq_nonneg _) hbd'
  -- the corrector terms
  have hbS : ∀ n ∈ S, 0 ≤ b n ∧ b n ≤ (3 : ℝ) ^ (k + 2) * e n := by
    intro n hn
    have hc : (0 : ℝ) < (3 : ℝ) ^ (k + 2) := by positivity
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h2 := (mul_le_mul' le_rfl le_add_self).trans (hbe n (hSI n hn))
    have h3 : vectorHatNegativeSobolevNorm
        {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (fun y => L.flux (gf n (pf n) y) y - effFlux P (pf n)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (k + 2) * e n) := by
      have h1 := mul_le_mul' (le_refl (ENNReal.ofReal ((3 : ℝ) ^ (k + 2)))) h2
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
        one_mul, ← ENNReal.ofReal_mul hc.le] at h1
      exact h1
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc.le (heD n (hSI n hn)).1) h3
  have hcorr := hcor L ε hε k S pf (fun n => vf n (pf n)) (fun n => gf n (pf n))
    (fun n _ => hvn n) e b hbS (fun n hn =>
      (mul_le_mul' le_rfl le_self_add).trans (hbe n (hSI n hn)))
  have hSe : ∑ n ∈ S, e n ≤ ∑ n ∈ I, e n :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => hSI n hn) fun n hn _ => (heD n hn).1
  have hP1 : (1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 * (Real.sqrt (∑ n ∈ S, ε ^ (d + 2) *
      ∫ y in {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)},
        (vf n (pf n) y - dot (pf n) y) ^ 2) +
      Real.sqrt (∑ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal * b n ^ 2)) ≤
      4 * Cc * (((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 - 1) * ∑ n ∈ I, e n) := by
    have hf := corrector_factor_le (d := d) hρ hρ1
    have hSe0 : 0 ≤ ∑ n ∈ S, e n := Finset.sum_nonneg fun n hn => (heD n (hSI n hn)).1
    calc _ ≤ (1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 *
          (Cc * ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 + 1) * ∑ n ∈ S, e n) :=
          mul_le_mul_of_nonneg_left hcorr (by positivity)
      _ = Cc * ((1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 * ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 + 1)) *
            ∑ n ∈ S, e n := by ring
      _ ≤ Cc * (4 * ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 - 1)) * ∑ n ∈ I, e n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf hCc.le) hSe (by positivity) (by positivity)
      _ = _ := by ring
  -- the assembly
  have ha1 : 0 ≤ (K + euclideanNorm (effFlux P 0)) *
      Real.sqrt (volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})) :=
    mul_nonneg (by have := euclideanNorm_nonneg (effFlux P 0); linarith) (Real.sqrt_nonneg _)
  have ha3 : 0 ≤ Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}, euclideanSq (g x)) :=
    Real.sqrt_nonneg _
  have ha4 : 0 ≤ Real.sqrt (((3 : ℝ) ^ k * ε) ^ d * ∑ n ∈ I, D n) := Real.sqrt_nonneg _
  have ha5 : 0 ≤ ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 - 1) * ∑ n ∈ I, e n :=
    mul_nonneg (Real.rpow_nonneg hρ.le _) (Finset.sum_nonneg fun n hn => (heD n hn).1)
  have ha2 : 0 ≤ A * ((3 ^ k * ε) / r) ^ β := by positivity
  have hX : (1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 * (Real.sqrt (∑ n ∈ S, ε ^ (d + 2) *
      ∫ y in {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)},
        (vf n (pf n) y - dot (pf n) y) ^ 2) +
      Real.sqrt (∑ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal * b n ^ 2)) +
      Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - pf n)) +
      Real.sqrt (∫ x in U, ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x *
        euclideanSq (gf m (pf m) (ε⁻¹ • x) - gf n (pf n) (ε⁻¹ • x))) +
      Real.sqrt (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
        (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
          ∑ n ∈ S, θ n x * (euclideanNorm (gf n (pf n) (ε⁻¹ • x)) + euclideanNorm (pf n))) ^ 2)
      ≤ M * ((K + euclideanNorm (effFlux P 0)) *
              Real.sqrt (volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r})) +
            A * ((3 : ℝ) ^ k * ε / r) ^ β +
            Real.sqrt (∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}, euclideanSq (g x)) +
            Real.sqrt (((3 : ℝ) ^ k * ε) ^ d * ∑ n ∈ I, D n) +
            ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 - 1) * ∑ n ∈ I, e n) := by
    rw [hY] at hT2 hT3 hT5
    exact combine_aux hM hCc.le hsN.le hs5.le hsd.le ha1 ha2 ha3 ha4 ha5 hP1 hT2 hT3 hT5
  have hW : 0 ≤ (volume U).toReal ^ ((-1 : ℝ) / 2) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc _ ≤ C₁ * (volume U).toReal ^ ((-1 : ℝ) / 2) * (M * _) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by ring

end QSH
