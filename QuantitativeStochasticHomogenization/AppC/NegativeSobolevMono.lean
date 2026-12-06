import QuantitativeStochasticHomogenization.AppC.TheoremC7

/-!
# Monotonicity of the normalized dual norm in the domain

For measurable sets `A ⊆ B` with `0 < |A|` and `|B| < ∞`, a test of `A` is a test of `B`
(`restrictTests`), and its normalized test norm on `B` is at most that on `A`
(`sobolevOneTestNorm_le_of_subset`): the means over `B` are smaller, because the test vanishes
off `A` and `|A| ≤ |B|`, and `|B|^{-1/d} ≤ |A|^{-1/d}`. Hence the normalized dual norm of the
restriction of `h` to the tests of `A` is at most `(|B|/|A|)` times the dual norm of `h` on `B`
(`negativeSobolevNorm_restrict_le`, and `negativeSobolevOneNorm_le_of_subset` for `h = f + ∇·F`),
the factor `|B|/|A|` being the ratio of the normalizations `⨍_A` and `⨍_B` of the pairing.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A test of `A ⊆ B` is a test of `B`. -/
def restrictTests {A B : Set (Vec d)} (hAB : A ⊆ B) :
    PDE.WeakTestFunction A →ₗ[ℝ] PDE.WeakTestFunction B where
  toFun φ := ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAB⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictTests_toFun {A B : Set (Vec d)} (hAB : A ⊆ B) (φ : PDE.WeakTestFunction A) :
    (restrictTests hAB φ).toFun = φ.toFun := rfl

/-- For a test of `A ⊆ B`, the normalized test norm on `B` is at most that on `A`. -/
theorem sobolevOneTestNorm_le_of_subset {A B : Set (Vec d)} (hAB : A ⊆ B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA0 : volume A ≠ 0) (hBt : volume B ≠ ⊤)
    (q : ℝ≥0∞) {ψ : Vec d → ℝ} (hψ : IsSpatialTest A ψ) :
    sobolevOneTestNorm q B ψ ≤ sobolevOneTestNorm q A ψ := by
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono hAB)
  have hApos : 0 < (volume A).toReal := ENNReal.toReal_pos hA0 hAt
  have hle : (volume A).toReal ≤ (volume B).toReal :=
    ENNReal.toReal_mono hBt (measure_mono hAB)
  have hd0 : -(1 : ℝ) / d ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this
  have hψ0 : ∀ x ∈ B \ A, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx.2 (hψ.2.2 h)
  have hD0 : ∀ i, ∀ x ∈ B \ A, coordinateDerivative i ψ x = 0 := by
    intro i x hx
    by_contra hne
    have hf : fderiv ℝ ψ x ≠ 0 := fun h0 => hne (by simp [coordinateDerivative, h0])
    exact hx.2 (hψ.2.2 (support_fderiv_subset (𝕜 := ℝ) hf))
  have hmeas : ∀ f : Vec d → ℝ, (∀ x ∈ B \ A, f x = 0) → MemLp f q (volume.restrict A) →
      (PDE.eLpMeanNormOn B q f).toReal ≤ (PDE.eLpMeanNormOn A q f).toReal :=
    fun f hf0 hmem => ENNReal.toReal_mono (eLpMeanNormOn_ne_top hA0 hmem)
      (eLpMeanNormOn_le_of_eq_zero_off hAB hAm hBm hBt hf0 q)
  have hψmem : MemLp ψ q (volume.restrict A) :=
    (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1).restrict A
  unfold sobolevOneTestNorm
  refine add_le_add (mul_le_mul (Real.rpow_le_rpow_of_nonpos hApos hle hd0)
    (hmeas ψ hψ0 hψmem) ENNReal.toReal_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Finset.sum_le_sum fun i _ => ?_)
  exact hmeas _ (hD0 i) ((memLp_coordinateDerivative_of_isSpatialTest hψ i q volume).restrict A)

/-- **Monotonicity of the normalized dual norm.** For measurable `A ⊆ B` with `0 < |A|`,
`|B| < ∞` and a distribution `h` on `B`, the norm of its restriction to the tests of `A` is at
most `(|B|/|A|)` times its norm on `B`. -/
theorem negativeSobolevNorm_restrict_le {A B : Set (Vec d)} (hAB : A ⊆ B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA0 : volume A ≠ 0) (hBt : volume B ≠ ⊤)
    (p : ℝ) (h : PDE.WeakTestFunction B →ₗ[ℝ] ℝ) :
    negativeSobolevNorm p A (h ∘ₗ restrictTests hAB) ≤
      ENNReal.ofReal (volume.real B / volume.real A) * negativeSobolevNorm p B h := by
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono hAB)
  have hApos : 0 < volume.real A := ENNReal.toReal_pos hA0 hAt
  have hBpos : 0 < volume.real B :=
    lt_of_lt_of_le hApos (ENNReal.toReal_mono hBt (measure_mono hAB))
  refine iSup_le fun ψ => ?_
  obtain ⟨ψ, hT⟩ := ψ
  have hψ : IsSpatialTest A ψ.toFun := ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩
  have hT' : sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) B (restrictTests hAB ψ).toFun ≤ 1 :=
    (sobolevOneTestNorm_le_of_subset hAB hAm hBm hA0 hBt _ hψ).trans hT
  have hle : ENNReal.ofReal |(volume.real B)⁻¹ * h (restrictTests hAB ψ)| ≤
      negativeSobolevNorm p B h :=
    le_iSup (fun χ : {χ : PDE.WeakTestFunction B //
      sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) B χ.toFun ≤ 1} =>
        ENNReal.ofReal |(volume.real B)⁻¹ * h χ.1|) ⟨restrictTests hAB ψ, hT'⟩
  have e : |(volume.real A)⁻¹ * h (restrictTests hAB ψ)| =
      volume.real B / volume.real A * |(volume.real B)⁻¹ * h (restrictTests hAB ψ)| := by
    have key : (volume.real A)⁻¹ * h (restrictTests hAB ψ) = volume.real B / volume.real A *
        ((volume.real B)⁻¹ * h (restrictTests hAB ψ)) := by
      field_simp
    rw [key, abs_mul, abs_of_pos (div_pos hBpos hApos)]
  change ENNReal.ofReal |(volume.real A)⁻¹ * h (restrictTests hAB ψ)| ≤ _
  rw [e, ENNReal.ofReal_mul (div_pos hBpos hApos).le]
  exact mul_le_mul' le_rfl hle

/-- **Monotonicity of the normalized dual norm of `h = f + ∇·F`**: for measurable `A ⊆ B` with
`0 < |A|` and `|B| < ∞`, `‖h‖_{W̲^{-1,p}(A)} ≤ (|B|/|A|) ‖h‖_{W̲^{-1,p}(B)}`. -/
theorem negativeSobolevOneNorm_le_of_subset {A B : Set (Vec d)} (hAB : A ⊆ B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA0 : volume A ≠ 0) (hBt : volume B ≠ ⊤)
    (p : ℝ) (f : Vec d → ℝ) (F : Vec d → Vec d) :
    negativeSobolevOneNorm p A f F ≤
      ENNReal.ofReal (volume.real B / volume.real A) * negativeSobolevOneNorm p B f F := by
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono hAB)
  have hApos : 0 < volume.real A := ENNReal.toReal_pos hA0 hAt
  have hBpos : 0 < volume.real B :=
    lt_of_lt_of_le hApos (ENNReal.toReal_mono hBt (measure_mono hAB))
  refine iSup_le fun ψ => ?_
  obtain ⟨ψ, htest, hT⟩ := ψ
  have htestB : IsSpatialTest B ψ := ⟨htest.1, htest.2.1, htest.2.2.trans hAB⟩
  have hT' : sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) B ψ ≤ 1 :=
    (sobolevOneTestNorm_le_of_subset hAB hAm hBm hA0 hBt _ htest).trans hT
  have hle : ENNReal.ofReal |distributionPairing B f F ψ| ≤ negativeSobolevOneNorm p B f F :=
    le_iSup (fun χ : {χ : Vec d → ℝ // IsSpatialTest B χ ∧
      sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) B χ ≤ 1} =>
        ENNReal.ofReal |distributionPairing B f F χ.1|) ⟨ψ, htestB, hT'⟩
  have hψ0 : ∀ x ∈ B \ A, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx.2 (htest.2.2 h)
  have hD0 : ∀ i, ∀ x ∈ B \ A, coordinateDerivative i ψ x = 0 := by
    intro i x hx
    by_contra hne
    have hf : fderiv ℝ ψ x ≠ 0 := fun h0 => hne (by simp [coordinateDerivative, h0])
    exact hx.2 (htest.2.2 (support_fderiv_subset (𝕜 := ℝ) hf))
  have hint : ∫ x in B, (f x * ψ x - dot (F x) (gradient ψ x)) =
      ∫ x in A, (f x * ψ x - dot (F x) (gradient ψ x)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBm hAB fun x hx => ?_
    have hg : gradient ψ x = 0 := funext fun i => hD0 i x hx
    simp [hψ0 x hx, hg, dot]
  have e : |distributionPairing A f F ψ| = volume.real B / volume.real A *
      |distributionPairing B f F ψ| := by
    have key : distributionPairing A f F ψ = volume.real B / volume.real A *
        distributionPairing B f F ψ := by
      simp only [distributionPairing, setAverage_eq, smul_eq_mul, hint]
      field_simp
    rw [key, abs_mul, abs_of_pos (div_pos hBpos hApos)]
  change ENNReal.ofReal |distributionPairing A f F ψ| ≤ _
  rw [e, ENNReal.ofReal_mul (div_pos hBpos hApos).le]
  exact mul_le_mul' le_rfl hle

end QSH
