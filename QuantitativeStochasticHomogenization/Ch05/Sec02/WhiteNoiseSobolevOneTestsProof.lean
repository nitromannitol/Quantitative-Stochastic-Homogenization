import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneEval

/-!
# Proposition 5.14 on `W^{α,1}` tests: the law and the row theorem

The law of `E W f = mollifiedEval W f` for `f ∈ W^{α,1}(ℝ^d)` with compact support is the limit
of the Gaussian laws of `W(ζ_{1/(n+1)} ∗ f)` (`IsWhiteNoiseLaw`), by dominated convergence of the
characteristic functions, with `‖ζ_{1/(n+1)} ∗ f‖_{L²} → ‖f‖_{L²}` (`memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub`). This replaces Step 1's
dyadic `W_n`, which the library's construction does not provide as approximations of the sampled
`W` (difference of form). The row theorem `whiteNoiseSobolevOneTests` takes one law `P` from the
ball majorants in every dimension (`ballMajorants_law`) and the evaluation `mollifiedEval` on the same
almost sure event.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

private theorem integral_sq_eq_toReal_sq {ψ : Vec d → ℝ} (hψ : MemLp ψ 2 volume) :
    ∫ y, ψ y ^ 2 = (eLpNorm ψ 2 volume).toReal ^ 2 := by
  have h : ∫ y, ‖ψ y‖ ^ (2 : ℝ) = ∫ y, ψ y ^ 2 :=
    integral_congr_ae (.of_forall fun y => by
      dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  rw [hψ.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, h, ← one_div,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- **`‖ζ_{1/(n+1)} ∗ f‖²_{L²} → ‖f‖²_{L²}`** for `f ∈ W^{α,1}(ℝ^d)` with compact support. -/
theorem tendsto_integral_sq_mollifiedTest {α : ℝ} (hα : (d : ℝ) / 2 < α) {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => ∫ y, mollifiedTest (1 / ((n : ℝ) + 1)) f y ^ 2) atTop
      (𝓝 (∫ y, f y ^ 2)) := by
  obtain ⟨hf2, hL2⟩ := memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub hα hg hfc
    (fun n => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  set φ : ℕ → NoiseTest d := fun n => mollifiedTest (1 / ((n : ℝ) + 1)) f
  have hφ2 : ∀ n, MemLp (φ n : Vec d → ℝ) 2 volume := fun n =>
    (φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hup : ∀ n, eLpNorm (φ n : Vec d → ℝ) 2 volume ≤ eLpNorm f 2 volume +
      eLpNorm (fun x => φ n x - f x) 2 volume := fun n =>
    calc eLpNorm (φ n : Vec d → ℝ) 2 volume = eLpNorm (f + fun x => φ n x - f x) 2 volume :=
          congrArg (eLpNorm · 2 volume) (funext fun x => by simp)
      _ ≤ _ := eLpNorm_add_le one_le_two
  have hlo : ∀ n, eLpNorm f 2 volume ≤ eLpNorm (φ n : Vec d → ℝ) 2 volume +
      eLpNorm (fun x => φ n x - f x) 2 volume := fun n =>
    calc eLpNorm f 2 volume = eLpNorm ((φ n : Vec d → ℝ) - fun x => φ n x - f x) 2 volume :=
          congrArg (eLpNorm · 2 volume) (funext fun x => by simp)
      _ ≤ _ := eLpNorm_sub_le one_le_two
  have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hL2 (Or.inl hf2.ne)
  have h2 := (tendsto_const_nhds (x := eLpNorm f 2 volume)).add hL2
  rw [tsub_zero] at h1
  rw [add_zero] at h2
  have ha := tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun n => tsub_le_iff_right.2 (hlo n)) hup
  have h := ((ENNReal.tendsto_toReal hf2.ne).comp ha).pow 2
  rw [← integral_sq_eq_toReal_sq hf2] at h
  exact h.congr fun n => (integral_sq_eq_toReal_sq (hφ2 n)).symm

/-- **The law of `E W f`** for `f ∈ W^{α,1}(ℝ^d)` with compact support: a centered Gaussian with
variance `‖f‖²_{L²}`, as the limit of the laws of `W(ζ_{1/(n+1)} ∗ f)`. -/
theorem integral_exp_mollifiedEval {α : ℝ} (hα : (d : ℝ) / 2 < α)
    {P : Measure (NoiseSample d × (ℕ → ℝ))} (hP : IsWhiteNoiseLaw (P.map Prod.fst))
    (hM : ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d), tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
        |w.1 f| ≤ w.2 R)
    {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g)
    (hfc : HasCompactSupport f) (r : ℝ) :
    (∫ w, Complex.exp (Complex.I * (r : ℂ) * (mollifiedEval w.1 f : ℂ)) ∂P) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Vec d, (f y) ^ 2) : ℂ) := by
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hP.1
  set F : ℝ → ℂ := fun x => Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))
  have hF : Continuous F := by fun_prop
  have hF1 : ∀ x, ‖F x‖ = 1 := fun x => by
    simp only [F]
    rw [show Complex.I * (r : ℂ) * (x : ℂ) = ((r * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set φ : ℕ → NoiseTest d := fun n => mollifiedTest (1 / ((n : ℝ) + 1)) f
  have hm : ∀ n, Measurable fun w : NoiseSample d × (ℕ → ℝ) => F (w.1 (φ n)) := fun n =>
    hF.measurable.comp ((measurable_noiseSample_eval (φ n)).comp measurable_fst)
  have hlim : Tendsto (fun n => ∫ w, F (w.1 (φ n)) ∂P) atTop
      (𝓝 (∫ w, F (mollifiedEval w.1 f) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hm n).aestronglyMeasurable)
      (integrable_const 1) (fun n => .of_forall fun w => (hF1 _).le) (by
        filter_upwards [hM] with w hw
        exact (hF.tendsto _).comp (tendsto_mollifiedEval hw hg hfc))
  refine tendsto_nhds_unique hlim (((by fun_prop : Continuous fun t : ℝ =>
    Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * t) : ℂ)).tendsto _).comp
      (tendsto_integral_sq_mollifiedTest hα hg hfc) |>.congr fun n => ?_)
  rw [Function.comp_apply, ← hP.2 (φ n) r]
  exact integral_map measurable_fst.aemeasurable (hF.measurable.comp
    (measurable_noiseSample_eval (φ n))).aestronglyMeasurable

/-- **Proposition 5.14 on `W^{α,1}` tests with compact support** (p. 201), the
statement `WhiteNoiseSobolevOneTests`.

Filled gap (Proposition 5.14: the printed variance ‖f‖²_{L²} needs f ∈ L² for f ∈ W^{α,1}(ℝ^d)
with compact support, α > d/2, not shown in the print. Here, for smooth g in B_{R+1},
‖g‖²_{L²} = E[W(g)²] ≤ E[M_R²]·‖g‖²_{W^{α,1}} by the white-noise law and the ball majorants, and
f ∈ L² follows by mollification.) -/
theorem whiteNoiseSobolevOneTests : WhiteNoiseSobolevOneTests := by
  intro d α hα
  obtain ⟨C, hC, P, hP, hos, -, hM⟩ := ballMajorants_law α hα
  refine ⟨C, hC, P, hP, hos, mollifiedEval, ?_, fun f g hg hfc r =>
    integral_exp_mollifiedEval hα hP hM hg hfc r⟩
  filter_upwards [hM] with w hw
  exact whiteNoiseEvaluation_of_ballBounds hw

end QSH.WhiteNoise
