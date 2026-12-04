import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientComponentBallBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxLogarithmicTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientRms

/-!
# Stretched-exponential bounds for flux-corrector gradients

The local scalar estimates imply normalized gradient bounds on fixed balls.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

private theorem affine_log_bound {A B C U X L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hU : U ≤ X)
    (hX : 1 ≤ X) (hL : 0 ≤ L) :
    A * U + B * U * L + C ≤ (A + B + C + 1) * X * (1 + L) := by
  have h₁ := mul_nonneg hA (sub_nonneg.mpr hU)
  have h₂ := mul_nonneg (mul_nonneg hB hL) (sub_nonneg.mpr hU)
  have h₃ := mul_nonneg hC (sub_nonneg.mpr hX)
  have hX0 : 0 ≤ X := by linarith
  have h₄ := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hA hX0)
    (mul_nonneg hC hX0)) hX0) hL
  nlinarith

/-- For every unit slope, a common stretched-exponential random variable controls
all normalized flux-corrector gradient entries on a fixed ball. -/
theorem exists_fluxCorrector_gradient_ball_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ W : CoefficientField d K → ℝ,
          (∀ a, 0 ≤ W a) ∧ OsBound P W (2 + δ) C ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ i j : Fin d,
              vectorRms volume (ball 0 ((n : ℝ) + 1)) (S.grad a i j) ≤ W a := by
  obtain ⟨ε, C, Kg, κ, A, Cab, T, C₀, C₁, hε, hC, hKg, hκ, hA, hCab, hT,
    hC₀, hC₁, hcomp⟩ := exists_fluxCorrector_gradient_component_ball_bound d hd K hK n
  let ρ : ℝ := (n : ℝ) + 1
  have hρ : 1 ≤ ρ := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  let q : ℝ := 2 + ε / 2
  let v₁ : ℝ := (volume (ball (0 : Vec d) ρ)).toReal ^ (1 / 2 : ℝ)
  let v₂ : ℝ := (volume (ball (0 : Vec d) (ρ + 1))).toReal ^ (1 / 2 : ℝ)
  let α : ℝ := 2 * (2 * v₂ + C₀ * (Kg * ρ ^ d) * v₁)
  let β : ℝ := 2 * C₁ * (Kg * ρ ^ d) * v₁
  let γ : ℝ := 2 * (C₁ / κ * A) * v₁
  let M : ℝ := (α + β + γ + 1) * (K + Cab + 1)
  let V : ℝ := v₁⁻¹ * d
  let D : ℝ := (2 * Real.exp 1 - 1) ^ q⁻¹ * C
  let E : ℝ := 1 / Real.log 2 ^ q⁻¹
  let T₀ : ℝ := ρ / Real.log 2 ^ (d : ℝ)⁻¹ + T
  let F : ℝ := (2 * C + 2 / Real.log 2 ^ (2 + ε)⁻¹) *
    ((2 / ((d : ℝ) * (1 / q - 1 / (2 + ε)))) *
      T₀ ^ ((d : ℝ) * (1 / q - 1 / (2 + ε))))
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hqp : q < 2 + ε := by dsimp [q]; linarith
  have hv₁ : 0 ≤ v₁ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hv₂ : 0 ≤ v₂ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hv₁pos : 0 < v₁ := by
    dsimp [v₁]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρpos) (volume_ball_ne_top' 0 ρ)) _
  have hV : 0 < V := by
    dsimp [V]
    exact mul_pos (inv_pos.mpr hv₁pos) (by exact_mod_cast (show 0 < d by omega))
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  have hD : 0 < D := by
    dsimp [D]
    have : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact mul_pos (Real.rpow_pos_of_pos this _) hC
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 < F := by
    dsimp [F]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hp : 0 < 1 / q - 1 / (2 + ε) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hq hqp)
    positivity
  refine ⟨ε / 2, V * M * (D + E + F), by linarith,
    mul_pos (mul_pos hV hM) (add_pos (add_pos hD hE) hF), ?_⟩
  intro P hP
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨Y, R, hY, hR, hRo, hcomp⟩ := hcomp P hP
  let Ypos : CoefficientField d K → ℝ := fun a => max (Y a) 0
  have hYpos : OsBound P Ypos (2 + ε) C := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    simpa only [Ypos, max_assoc, max_self] using hY.2.2.2
  have hYpos0 : ∀ a, 0 ≤ Ypos a := fun a => le_max_right _ _
  have hYq : OsBound P Ypos q D := hYpos.mono_exponent hq hqp.le
  have hone : OsBound P (fun _ : CoefficientField d K => (1 : ℝ)) q E :=
    osBound_of_le_const measurable_const hq zero_lt_one (Eventually.of_forall fun _ => le_rfl)
  have hbase : OsBound P (fun a => 1 + Ypos a) q (D + E) := by
    simpa only [add_comm] using osBound_add hYq hone hq1
  let R₀ : CoefficientField d K → ℝ := fun a => max ρ (R a)
  have hR₀ : ∀ a, 1 ≤ R₀ a := fun a => hρ.trans (le_max_left _ _)
  have hρo : OsBound P (fun _ : CoefficientField d K => ρ) d
      (ρ / Real.log 2 ^ (d : ℝ)⁻¹) :=
    osBound_of_le_const measurable_const (zero_lt_one.trans_le hd1) hρpos
      (Eventually.of_forall fun _ => le_rfl)
  have hR₀o : OsBound P R₀ d T₀ := by
    refine (osBound_add hρo hRo hd1).of_le (measurable_const.max hRo.1) ?_
    intro a
    exact max_le (le_add_of_nonneg_right (zero_le_one.trans (hR a)))
      (le_add_of_nonneg_left (zero_le_one.trans hρ))
  have hlog : OsBound P (fun a => (1 + Ypos a) * Real.log (R₀ a ^ 2)) q F := by
    simpa only [F, one_mul, one_add_one_eq_two, add_comm] using
      (hYpos.affine_mul_log_sq hR₀o hYpos0 hR₀ (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) ≤ 1 by norm_num) (by linarith : 1 ≤ 2 + ε) hq hqp)
  let W : CoefficientField d K → ℝ := fun a => V * M *
    ((1 + Ypos a) + (1 + Ypos a) * Real.log (R₀ a ^ 2))
  have hlog0 (a) : 0 ≤ Real.log (R₀ a ^ 2) :=
    Real.log_nonneg (one_le_pow₀ (hR₀ a))
  have hW0 : ∀ a, 0 ≤ W a := by
    intro a
    have hy := hYpos0 a
    have hl := hlog0 a
    dsimp [W]
    positivity
  have hWo : OsBound P W q (V * M * (D + E + F)) :=
    (osBound_add hbase hlog hq1).const_mul (mul_pos hV hM)
  refine ⟨W, hW0, hWo, ?_⟩
  intro e he φ S
  filter_upwards [hcomp e he φ S, S.locally_square_integrable] with a ha hlocal
  have hYeq : Ypos a = Y a := max_eq_left ha.1
  have hU : K * (1 + Y a) + Cab ≤ (K + Cab + 1) * (1 + Ypos a) := by
    rw [hYeq]
    nlinarith [mul_nonneg hCab ha.1]
  have hX : 1 ≤ (K + Cab + 1) * (1 + Ypos a) := by
    have := mul_nonneg (show 0 ≤ K + Cab from by linarith) (hYpos0 a)
    nlinarith
  have hreal : 2 * (2 * (v₂ * (K * (1 + Y a) + Cab)) +
      (C₀ * (Kg * ρ ^ d * (K * (1 + Y a) + Cab))) * v₁ +
      (C₁ * (Kg * ρ ^ d * (K * (1 + Y a) + Cab)) * Real.log (R₀ a ^ 2)) * v₁ +
      (C₁ / κ * A) * v₁) ≤ M * ((1 + Ypos a) +
        (1 + Ypos a) * Real.log (R₀ a ^ 2)) := by
    convert affine_log_bound hα hβ hγ hU hX (hlog0 a) using 1 <;>
      dsimp only [α, β, γ, M] <;> ring
  have hv₁eq : volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) = ENNReal.ofReal v₁ := by
    dsimp [v₁]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  have hv₂eq : volume (ball (0 : Vec d) (ρ + 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal v₂ := by
    dsimp [v₂]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (volume_ball_ne_top' 0 (ρ + 1))]
  have hU0 : 0 ≤ K * (1 + Y a) + Cab := by
    have hy := ha.1
    have hk : 0 < K := by linarith
    positivity
  have hscalar0 : 0 ≤ M * ((1 + Ypos a) +
      (1 + Ypos a) * Real.log (R₀ a ^ 2)) := by
    have hone : 0 ≤ 1 + Ypos a := add_nonneg zero_le_one (hYpos0 a)
    exact mul_nonneg hM.le (add_nonneg hone (mul_nonneg hone (hlog0 a)))
  intro i j
  have hcoord : ∀ k, eLpNorm (fun x => S.grad a i j x k) 2
      (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal
        (M * ((1 + Ypos a) + (1 + Ypos a) * Real.log (R₀ a ^ 2))) := by
    intro k
    refine (ha.2 i j k).trans ?_
    rw [hv₁eq, hv₂eq]
    simp only [← ENNReal.ofReal_ofNat 2]
    have hl := hlog0 a
    rw [← ENNReal.ofReal_mul hv₂, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * (Kg * ρ ^ d * (K * (1 + Y a) + Cab))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * (Kg * ρ ^ d * (K * (1 + Y a) + Cab)) *
        Real.log (R₀ a ^ 2)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ / κ * A),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hvec := vectorRms_le_of_eLpNorm_coord_le
    (volume_ball_ne_zero' 0 hρpos) (volume_ball_ne_top' 0 ρ) hscalar0
    (fun k => ((hlocal ρ hρpos i j).2).eval k) hcoord
  calc
    vectorRms volume (ball 0 ((n : ℝ) + 1)) (S.grad a i j) ≤
        v₁⁻¹ * ((d : ℝ) * (M * ((1 + Ypos a) +
          (1 + Ypos a) * Real.log (R₀ a ^ 2)))) := hvec
    _ = W a := by dsimp [W, V]; ring

end QSH
