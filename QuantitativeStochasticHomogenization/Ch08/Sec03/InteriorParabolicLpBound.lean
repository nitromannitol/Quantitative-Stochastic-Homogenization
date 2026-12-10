import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationDifference
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import EllipticRegularity.Parabolic.LocalMax.SliceSobolev

/-!
# An interior `L^{2+4/d}` bound for parabolic solutions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, proof of Theorem 8.7 (AKM.txt 19589, the proof of Proposition 3.2 transposed). That
proof applies Theorem 8.3 to the data `f = u - (u)_{Q_R}`, whose `W^{1,2+δ}_par` norm contains the
`L^{2+δ}` norm of `f` itself.

**Filled gap.** The printed elliptic proof (AKM.txt 5434–5455) bounds only `∇u` in `L^{2+δ}`, by the
interior Meyers estimate (3.14). The library's elliptic `proposition_3_2` bounds `f` by
Sobolev–Poincaré. Here the parabolic counterpart is the parabolic Sobolev embedding: for a weak
solution `u` of `∂ₜu - ∇·(a∇u) = 0` in `B_1 × I` with `(-1, 0] ⊆ I` and every constant `c`,
`∫_{Q_{1/2}} |u - c|^{2(d+2)/d} ≤ C (∫_{Q_1} (u - c)²)^{(d+2)/d}` with `C(d, Λ)`.

Proof:

1. `B_{1/2}` is covered by balls `B_{1/8}(z)`, `|z| ≤ 1/2` (`exists_finset_ball_cover_half`), and
   `(-1/4, 0]` by the four intervals `(t_k - 1/16, t_k]`, `t_k = -k/16`.
2. On each piece the energy inequality of Lemma 8.1 on `Q_{1/2}(z, t_k) ⊆ Q_1`
   (`parabolicCaccioppoli_energy_cylinderAt`) bounds `sup_t ∫_{B_{1/4}(z)} (u - c)²` and
   `∫∫_{B_{1/4}(z)} |∇u|²` by `C ∫_{Q_1} (u - c)²`.
3. With a cutoff `χ` equal to one on `B_{1/8}(z)` and supported in `B_{1/4}(z)`, the parabolic
   Gagliardo–Nirenberg inequality of the regularity library
   (`slice_cutoff_comp_gagliardo_nirenberg`) gives
   `∫∫ |χ(u - c)|^{2(d+2)/d} ≤ C S^{2/d} D` with the bounds `S`, `D` of step 2.
-/

namespace QSH

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- The spatial gradient of a function of the space variable alone. -/
theorem parSpaceGrad_comp_fst {χ : Vec d → ℝ} (hχ : Differentiable ℝ χ) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun w => χ w.1) z = gradient χ z.1 := by
  funext i
  have h := ((hχ z.1).hasFDerivAt.comp z hasFDerivAt_fst).fderiv
  simp only [PDE.parSpaceGrad, gradient, coordinateDerivative]
  rw [show (fun w : Vec d × ℝ => χ w.1) = χ ∘ Prod.fst from rfl, h]
  rfl

/-- A nonnegative differentiable function has zero gradient where it vanishes. -/
theorem gradient_eq_zero_of_nonneg_of_eq_zero {χ : Vec d → ℝ} (hχ0 : ∀ y, 0 ≤ χ y) {x : Vec d}
    (hx : χ x = 0) : gradient χ x = 0 := by
  have hmin : IsLocalMin χ x := Eventually.of_forall fun y => by rw [hx]; exact hχ0 y
  funext i
  simp [gradient, coordinateDerivative, hmin.fderiv_eq_zero]

/-- The pointwise bound for the gradient of `χ (u - c)`:
`|χ∇u + (u - c)∇χ|² ≤ 2|∇u|² + 2A(u - c)²` when `0 ≤ χ ≤ 1` and `|∇χ|² ≤ A`. -/
theorem vecNormSq_cutoffCompGrad_sub_le {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (c : ℝ) {χ : Vec d → ℝ} (hχ : Differentiable ℝ χ)
    (hχb : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {A : ℝ} (hA : ∀ y, euclideanSq (gradient χ y) ≤ A)
    (w : Vec d × ℝ) :
    PDE.vecNormSq (PDE.Parabolic.LocalMax.cutoffCompGrad u (fun v => v - c) (fun w => χ w.1) w) ≤
      2 * euclideanSq (u.grad w) + 2 * A * (u.toFun w - c) ^ 2 := by
  have hderiv : deriv (fun v : ℝ => v - c) (u.toFun w) = 1 := by simp
  simp only [PDE.Parabolic.LocalMax.cutoffCompGrad, hderiv, one_mul,
    parSpaceGrad_comp_fst hχ w]
  refine (PDE.vecNormSq_add_le _ _).trans ?_
  rw [PDE.vecNormSq_smul, PDE.vecNormSq_smul]
  have h1 : χ w.1 ^ 2 ≤ 1 := pow_le_one₀ (hχb w.1).1 (hχb w.1).2
  have hg : 0 ≤ PDE.vecNormSq (u.grad w) := PDE.vecNormSq_nonneg _
  have hc : 0 ≤ (u.toFun w - c) ^ 2 := sq_nonneg _
  have h2 : χ w.1 ^ 2 * PDE.vecNormSq (u.grad w) ≤ euclideanSq (u.grad w) :=
    mul_le_of_le_one_left hg h1
  have h3 : (u.toFun w - c) ^ 2 * PDE.vecNormSq (gradient χ w.1) ≤ A * (u.toFun w - c) ^ 2 := by
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA w.1) hc
  linarith

/-- Filled gap: (AKM.txt 5434–5455, 19589) **interior `L^{2+4/d}` bound**, the parabolic Sobolev
embedding in the proof of Theorem 8.7 (see the module docstring): for a weak solution of
`∂ₜu - ∇·(a∇u) = 0` in `B_1 × I` with `(-1, 0] ⊆ I` and every constant `c`, `(u - c)²` is
integrable on `Q_1` and `∫_{Q_{1/2}} |u - c|^{2(d+2)/d} ≤ C (∫_{Q_1} (u - c)²)^{(d+2)/d}` with
`C(d, Λ)`. -/
theorem interior_parabolic_lp_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (I : Set ℝ), MeasurableSet I →
      Ioc (-1) 0 ⊆ I → ∀ u : PDE.ParH1Function (ball (0 : Vec d) 1) I,
      IsParabolicSolution a (ball 0 1) I u (fun _ => 0) → ∀ c : ℝ,
      IntegrableOn (fun z => (u.toFun z - c) ^ 2) (parabolicCylinder d 1) ∧
      ∫⁻ z in parabolicCylinder d (1 / 2),
          ENNReal.ofReal |u.toFun z - c| ^ (2 * ((d : ℝ) + 2) / d) ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (∫ z in parabolicCylinder d 1, (u.toFun z - c) ^ 2) ^
            (((d : ℝ) + 2) / d) := by
  obtain ⟨Cc, hCc, hcac⟩ := parabolicCaccioppoli_energy_cylinderAt (d := d) hΛ hd
  obtain ⟨CG, hCG, hGN⟩ := PDE.Parabolic.LocalMax.slice_cutoff_comp_gagliardo_nirenberg d hd
  obtain ⟨Dχ, hDχ, hcut⟩ := exists_ball_cutoff d
  obtain ⟨tc, htc, hcov⟩ := exists_finset_ball_cover_half (d := d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Cc * ((1 / 4 : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (Dχ / (1 / 4)) ^ 2 := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = Fintype.card (tc × Fin 4) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ,
      C₀ = N * CG.toReal * K ^ (2 / (d : ℝ)) * (2 * K + 2 * A) := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; positivity
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro a I hIm hI u hu c
  have hBo : ∀ (x : Vec d) {r : ℝ}, 0 < r → IsOpen (ball x r) := fun x r hr => by
    rw [ball_eq_euclideanBall x hr]; exact PDE.isOpen_euclideanBall x r
  have hBm : ∀ (x : Vec d) {r : ℝ}, 0 < r → MeasurableSet (ball x r) := fun x r hr =>
    (hBo x hr).measurableSet
  have hF0 : ∀ (V : Set (Vec d × ℝ)) (i : Fin d),
      MemLp (fun w => (fun _ => (0 : Vec d)) w i) 2 (volume.restrict V) := fun V i => by
    simp
  have hQm : MeasurableSet (parabolicCylinder d 1) := (hBm 0 one_pos).prod measurableSet_Ioc
  -- `(u - c)²` is integrable on `Q_1`
  have hQ1int : IntegrableOn (fun z => (u.toFun z - c) ^ 2) (parabolicCylinder d 1) := by
    have h := (hcac a (ball 0 1) I hIm u (fun _ => 0) hu 0 0 (1 / 2) (by norm_num)
      (by norm_num) (fun t ht => hI ⟨by norm_num at ht ⊢; linarith [ht.1], by
        norm_num at ht ⊢; linarith [ht.2]⟩) (hF0 _) c 0 (by norm_num)).2.2.1
    have he : parabolicCylinderAt (0 : Vec d) 0 (2 * (1 / 2)) = parabolicCylinder d 1 := by
      norm_num [parabolicCylinderAt, parabolicCylinder]
    rwa [he] at h
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ z in parabolicCylinder d 1, (u.toFun z - c) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hMdef]
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact setIntegral_nonneg hQm fun _ _ => sq_nonneg _
  have hU : IsOpen (ball (0 : Vec d) 1) := hBo 0 one_pos
  have hUf : volume (ball (0 : Vec d) 1) ≠ ⊤ := volume_ball_ne_top' 0 1
  set q : ℝ := 2 * ((d : ℝ) + 2) / d with hq
  /- the bound on one piece `B_{1/8}(z) × (t_k - 1/16, t_k]` -/
  have hpiece : ∀ z : Vec d, euclideanNorm z ≤ 1 / 2 → ∀ k : Fin 4,
      ∫⁻ w in ball z (1 / 8) ×ˢ Ioc (-((k : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((k : ℕ) : ℝ) / 16),
          ENNReal.ofReal |u.toFun w - c| ^ q ≤
        CG * ENNReal.ofReal (K * M) ^ (2 / (d : ℝ)) *
          ENNReal.ofReal ((2 * K + 2 * A) * M) := by
    intro z hz k
    have hk3 : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    set tk : ℝ := -((k : ℕ) : ℝ) / 16 with htk
    set J : Set ℝ := Ioc (tk - (1 / 4) ^ 2) tk with hJ
    have hsubB : ∀ {r : ℝ}, r ≤ 1 / 2 → ball z r ⊆ ball 0 1 := fun hr y hy => by
      show euclideanNorm (y - 0) < 1
      have hy' : euclideanNorm (y - z) < _ := hy
      have := euclideanNorm_add_le (y - z) z
      rw [sub_add_cancel] at this
      rw [sub_zero]; linarith
    have hJI : J ⊆ I := fun t ht => hI ⟨by linarith [ht.1, htk, hk3, hk0], by
      linarith [ht.2, htk, hk0]⟩
    have hcz := hcac a (ball 0 1) I hIm u (fun _ => 0) hu z tk (1 / 4) (by norm_num)
      (hsubB (by norm_num)) (fun t ht => hI ⟨by rw [htk] at ht; norm_num at ht; linarith [ht.1],
        by rw [htk] at ht; linarith [ht.2]⟩) (hF0 _) c
    have hQz : parabolicCylinderAt z tk (2 * (1 / 4)) ⊆ parabolicCylinder d 1 := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      refine ⟨hsubB (by norm_num) hy, ?_, ?_⟩
      · rw [htk] at ht; norm_num at ht ⊢; linarith [ht.1]
      · rw [htk] at ht; linarith [ht.2]
    have hQzM : ∫ w in parabolicCylinderAt z tk (2 * (1 / 4)), (u.toFun w - c) ^ 2 ≤ M := by
      rw [hMdef]
      exact setIntegral_mono_set hQ1int (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hQz)
    have h0F : ∫ w in parabolicCylinderAt z tk (2 * (1 / 4)),
        euclideanSq ((fun _ => (0 : Vec d)) w) = 0 := by simp [euclideanSq, dot]
    -- the slice bound and the gradient bound of Step 2
    have hslice : ∀ s ∈ J, IntegrableOn (fun y => (u.toFun (y, s) - c) ^ 2) (ball z (1 / 4)) ∧
        ∫ y in ball z (1 / 4), (u.toFun (y, s) - c) ^ 2 ≤ K * M := by
      intro s hs
      obtain ⟨hA1, hB1, -, -, hb⟩ := hcz s hs
      refine ⟨hA1, ?_⟩
      have hg0 : 0 ≤ ∫ w in ball z (1 / 4) ×ˢ Ioc (tk - (1 / 4) ^ 2) s,
          euclideanSq (u.grad w) :=
        setIntegral_nonneg ((hBm z (by norm_num)).prod measurableSet_Ioc) fun w _ =>
          euclideanSq_nonneg' _
      rw [h0F, hKdef] at *
      nlinarith [mul_le_mul_of_nonneg_left hQzM
        (by positivity : (0 : ℝ) ≤ Cc * ((1 / 4 : ℝ) ^ 2)⁻¹)]
    have hgrad : IntegrableOn (fun w => euclideanSq (u.grad w)) (ball z (1 / 4) ×ˢ J) ∧
        ∫ w in ball z (1 / 4) ×ˢ J, euclideanSq (u.grad w) ≤ K * M := by
      obtain ⟨hA1, hB1, -, -, hb⟩ := hcz tk ⟨by norm_num, le_rfl⟩
      refine ⟨hB1, ?_⟩
      rw [hJ]
      have hs0 : 0 ≤ ∫ y in ball z (1 / 4), (u.toFun (y, tk) - c) ^ 2 :=
        setIntegral_nonneg (hBm z (by norm_num)) fun _ _ => sq_nonneg _
      rw [h0F, hKdef] at *
      nlinarith [mul_le_mul_of_nonneg_left hQzM
        (by positivity : (0 : ℝ) ≤ Cc * ((1 / 4 : ℝ) ^ 2)⁻¹)]
    have hBJQ : ball z (1 / 4) ×ˢ J ⊆ parabolicCylinderAt z tk (2 * (1 / 4)) := by
      rintro ⟨y, t⟩ ⟨hy, h1, h2⟩
      refine ⟨?_, ?_, h2⟩
      · show euclideanNorm (y - z) < 2 * (1 / 4)
        have : euclideanNorm (y - z) < 1 / 4 := hy
        linarith
      · linarith [h1]
    have hsqJ : IntegrableOn (fun w => (u.toFun w - c) ^ 2) (ball z (1 / 4) ×ˢ J) :=
      hQ1int.mono_set (hBJQ.trans hQz)
    have hsqJM : ∫ w in ball z (1 / 4) ×ˢ J, (u.toFun w - c) ^ 2 ≤ M := by
      rw [hMdef]
      exact setIntegral_mono_set hQ1int (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall fun w hw => hQz (hBJQ hw))
    -- the cutoff
    obtain ⟨χ, hχ, hχc, hχb, hχ1, hχ0, hχD⟩ := hcut z (1 / 4) (by norm_num)
    have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
    have hgradχ : ∀ y, euclideanSq (gradient χ y) ≤ A := fun y => by rw [hAdef]; exact hχD y
    have hχout : ∀ y, y ∉ ball z (1 / 4) → χ y = 0 ∧ gradient χ y = 0 := fun y hy =>
      ⟨hχ0 y hy, gradient_eq_zero_of_nonneg_of_eq_zero (fun x => (hχb x).1) (hχ0 y hy)⟩
    have hKx : tsupport χ ⊆ ball 0 1 := by
      have hcl : IsClosed {y : Vec d | euclideanNorm (y - z) ≤ 1 / 4} :=
        isClosed_le (continuous_euclideanNorm_of_vec.comp (continuous_id.sub continuous_const))
          continuous_const
      have hsupp : tsupport χ ⊆ {y : Vec d | euclideanNorm (y - z) ≤ 1 / 4} :=
        closure_minimal (fun y hy => by
          by_contra h
          exact hy (hχ0 y fun hb => h (show euclideanNorm (y - z) ≤ 1 / 4 from
            le_of_lt (show euclideanNorm (y - z) < 1 / 4 from hb)))) hcl
      refine hsupp.trans fun y hy => ?_
      show euclideanNorm (y - 0) < 1
      have hy' : euclideanNorm (y - z) ≤ 1 / 4 := hy
      have := euclideanNorm_add_le (y - z) z
      rw [sub_add_cancel] at this
      rw [sub_zero]; linarith
    have hS : ∀ᵐ t ∂(volume.restrict J), ∫⁻ x in ball (0 : Vec d) 1,
        ENNReal.ofReal (((fun w : Vec d × ℝ => χ w.1) (x, t) *
          (fun v => v - c) (u.toFun (x, t))) ^ 2) ≤ ENNReal.ofReal (K * M) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      obtain ⟨hi, hb⟩ := hslice t ht
      calc ∫⁻ x in ball (0 : Vec d) 1, ENNReal.ofReal ((χ x * (u.toFun (x, t) - c)) ^ 2)
          ≤ ∫⁻ x, (ball z (1 / 4)).indicator
              (fun x => ENNReal.ofReal ((u.toFun (x, t) - c) ^ 2)) x := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
            by_cases hx : x ∈ ball z (1 / 4)
            · rw [indicator_of_mem hx]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _)
                (pow_le_one₀ (hχb x).1 (hχb x).2)
            · simp [(hχout x hx).1]
        _ = ∫⁻ x in ball z (1 / 4), ENNReal.ofReal ((u.toFun (x, t) - c) ^ 2) :=
            lintegral_indicator (hBm z (by norm_num)) _
        _ = ENNReal.ofReal (∫ x in ball z (1 / 4), (u.toFun (x, t) - c) ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal (K * M) := ENNReal.ofReal_le_ofReal hb
    have hD : ∫⁻ w in ball (0 : Vec d) 1 ×ˢ J, ENNReal.ofReal (PDE.vecNormSq
        (PDE.Parabolic.LocalMax.cutoffCompGrad u (fun v => v - c) (fun w => χ w.1) w)) ≤
        ENNReal.ofReal ((2 * K + 2 * A) * M) := by
      have hBJ : MeasurableSet (ball z (1 / 4) ×ˢ J) :=
        (hBm z (by norm_num)).prod measurableSet_Ioc
      have hint : IntegrableOn (fun w => 2 * euclideanSq (u.grad w) +
          2 * A * (u.toFun w - c) ^ 2) (ball z (1 / 4) ×ˢ J) :=
        (hgrad.1.const_mul 2).add (hsqJ.const_mul (2 * A))
      calc ∫⁻ w in ball (0 : Vec d) 1 ×ˢ J, ENNReal.ofReal (PDE.vecNormSq
            (PDE.Parabolic.LocalMax.cutoffCompGrad u (fun v => v - c) (fun w => χ w.1) w))
          ≤ ∫⁻ w in ball (0 : Vec d) 1 ×ˢ J, (ball z (1 / 4) ×ˢ J).indicator
              (fun w => ENNReal.ofReal (2 * euclideanSq (u.grad w) +
                2 * A * (u.toFun w - c) ^ 2)) w := by
            refine setLIntegral_mono' ((hBm 0 one_pos).prod measurableSet_Ioc) fun w hw => ?_
            by_cases hx : w.1 ∈ ball z (1 / 4)
            · rw [indicator_of_mem (show w ∈ ball z (1 / 4) ×ˢ J from ⟨hx, hw.2⟩)]
              exact ENNReal.ofReal_le_ofReal
                (vecNormSq_cutoffCompGrad_sub_le u c hχd hχb hgradχ w)
            · have h0 : PDE.Parabolic.LocalMax.cutoffCompGrad u (fun v => v - c)
                  (fun w => χ w.1) w = 0 := by
                simp [PDE.Parabolic.LocalMax.cutoffCompGrad, parSpaceGrad_comp_fst hχd w,
                  (hχout w.1 hx).1, (hχout w.1 hx).2]
              simp [h0, PDE.vecNormSq, PDE.vecDot]
        _ ≤ ∫⁻ w, (ball z (1 / 4) ×ˢ J).indicator
              (fun w => ENNReal.ofReal (2 * euclideanSq (u.grad w) +
                2 * A * (u.toFun w - c) ^ 2)) w := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (∫ w in ball z (1 / 4) ×ˢ J, (2 * euclideanSq (u.grad w) +
              2 * A * (u.toFun w - c) ^ 2)) := by
            rw [lintegral_indicator hBJ, ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun w => by
                have := euclideanSq_nonneg' (u.grad w)
                positivity)]
        _ ≤ ENNReal.ofReal ((2 * K + 2 * A) * M) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (hgrad.1.const_mul 2) (hsqJ.const_mul (2 * A)), integral_const_mul,
              integral_const_mul]
            nlinarith [hgrad.2, hsqJM, mul_le_mul_of_nonneg_left hsqJM (by positivity :
              (0 : ℝ) ≤ 2 * A)]
    have hGNz := hGN hU hUf measurableSet_Ioc hJI u (fun v => v - c)
      (contDiff_id.sub contDiff_const) 1 zero_le_one (fun s => by simp) (fun w => χ w.1)
      (hχ.comp contDiff_fst) (tsupport χ) hχc.isCompact hKx
      (fun x t hx => image_eq_zero_of_notMem_tsupport hx) _ _ hS hD
    refine le_trans ?_ hGNz
    calc ∫⁻ w in ball z (1 / 8) ×ˢ J, ENNReal.ofReal |u.toFun w - c| ^ q
        = ∫⁻ w in ball z (1 / 8) ×ˢ J,
            ENNReal.ofReal |(fun w : Vec d × ℝ => χ w.1) w * (fun v => v - c) (u.toFun w)| ^
              q := by
          refine setLIntegral_congr_fun ((hBm z (by norm_num)).prod measurableSet_Ioc)
            fun w hw => ?_
          have h1 : χ w.1 = 1 := hχ1 w.1 (by
            have : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
            rw [this]; exact hw.1)
          simp only [h1, one_mul]
      _ ≤ ∫⁻ w in ball (0 : Vec d) 1 ×ˢ J,
            ENNReal.ofReal |(fun w : Vec d × ℝ => χ w.1) w * (fun v => v - c) (u.toFun w)| ^
              q :=
          lintegral_mono_set (prod_mono (hsubB (by norm_num)) subset_rfl)
  refine ⟨hQ1int, ?_⟩
  /- Step 1: the cover -/
  have hcovQ : parabolicCylinder d (1 / 2) ⊆ ⋃ p : tc × Fin 4, ball (p.1 : Vec d) (1 / 8) ×ˢ
      Ioc (-((p.2 : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((p.2 : ℕ) : ℝ) / 16) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    have ht1 : -(1 / 4 : ℝ) < t := by have := ht.1; norm_num at this; linarith
    have ht2 : t ≤ 0 := ht.2
    have hk : ∃ k : Fin 4, -((k : ℕ) : ℝ) / 16 - (1 / 4) ^ 2 < t ∧ t ≤ -((k : ℕ) : ℝ) / 16 := by
      by_cases h0 : -(1 / 16 : ℝ) < t
      · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
      by_cases h1 : -(2 / 16 : ℝ) < t
      · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
      by_cases h2 : -(3 / 16 : ℝ) < t
      · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
      · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩
    obtain ⟨k, hk1, hk2⟩ := hk
    exact mem_iUnion.2 ⟨(i, k), hi, hk1, hk2⟩
  have hsum : ∀ p : tc × Fin 4, ∫⁻ w in ball (p.1 : Vec d) (1 / 8) ×ˢ
      Ioc (-((p.2 : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((p.2 : ℕ) : ℝ) / 16),
        ENNReal.ofReal |u.toFun w - c| ^ q ≤
      CG * ENNReal.ofReal (K * M) ^ (2 / (d : ℝ)) * ENNReal.ofReal ((2 * K + 2 * A) * M) :=
    fun p => hpiece p.1 (htc _ p.1.2) p.2
  /- Steps 2-3 summed, and the constant -/
  have hcol : (N : ℝ≥0∞) * (CG * ENNReal.ofReal (K * M) ^ (2 / (d : ℝ)) *
      ENNReal.ofReal ((2 * K + 2 * A) * M)) =
      ENNReal.ofReal C₀ * ENNReal.ofReal M ^ (((d : ℝ) + 2) / d) := by
    have h2d : (0 : ℝ) ≤ 2 / d := by positivity
    have hexp : ((d : ℝ) + 2) / d = 2 / d + 1 := by field_simp; ring
    rw [ENNReal.ofReal_mul hK, ENNReal.mul_rpow_of_nonneg _ _ h2d,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * K + 2 * A), hexp,
      ENNReal.rpow_add_of_nonneg _ _ h2d zero_le_one, ENNReal.rpow_one, hC₀def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hCG, ← ENNReal.ofReal_rpow_of_nonneg hK h2d]
    ring
  calc ∫⁻ z in parabolicCylinder d (1 / 2), ENNReal.ofReal |u.toFun z - c| ^ q
      ≤ ∫⁻ z in ⋃ p : tc × Fin 4, ball (p.1 : Vec d) (1 / 8) ×ˢ
          Ioc (-((p.2 : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((p.2 : ℕ) : ℝ) / 16),
            ENNReal.ofReal |u.toFun z - c| ^ q := lintegral_mono_set hcovQ
    _ ≤ ∑' p : tc × Fin 4, ∫⁻ z in ball (p.1 : Vec d) (1 / 8) ×ˢ
          Ioc (-((p.2 : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((p.2 : ℕ) : ℝ) / 16),
            ENNReal.ofReal |u.toFun z - c| ^ q := lintegral_iUnion_le _ _
    _ = ∑ p : tc × Fin 4, ∫⁻ z in ball (p.1 : Vec d) (1 / 8) ×ˢ
          Ioc (-((p.2 : ℕ) : ℝ) / 16 - (1 / 4) ^ 2) (-((p.2 : ℕ) : ℝ) / 16),
            ENNReal.ofReal |u.toFun z - c| ^ q := tsum_fintype _
    _ ≤ ∑ _p : tc × Fin 4, CG * ENNReal.ofReal (K * M) ^ (2 / (d : ℝ)) *
          ENNReal.ofReal ((2 * K + 2 * A) * M) := Finset.sum_le_sum fun p _ => hsum p
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal M ^ (((d : ℝ) + 2) / d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef, hcol]
    _ ≤ ENNReal.ofReal (C₀ + 1) * ENNReal.ofReal M ^ (((d : ℝ) + 2) / d) := by
          gcongr; linarith

end QSH
