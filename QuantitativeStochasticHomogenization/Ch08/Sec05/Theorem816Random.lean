import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem816Mixed
import QuantitativeStochasticHomogenization.Ch07.Sec01.LipschitzScale

/-!
# Theorem 8.16, the printed random form

Armstrong–Kuusi–Mourrat, Theorem 8.16 (AKM 20072-20090), with the random scale `X_s` of
exponent `s ∈ (0, d)`. The statement `theorem_8_16_random_statement` was approved by lc-coord2
on 13 Dec (sc-k816r).

The proof follows the print (AKM 20262-20276: Theorem 3.3 and (8.59)). The deterministic part,
(8.55)-(8.57) above any scale where the Lipschitz estimate of Theorem 3.3 holds at every
centre, is `theorem_8_16`. The random scale is the scale of Remark 3.13 with (3.84), which
exists by `lipschitzScale_exists`. For almost every `a`, the Lipschitz estimate holds above
`X(a, ·)`, and `theorem_8_16` applies to the Green function data of `a`.
-/

open MeasureTheory

namespace QSH

/-- **Theorem 8.16** (8.55)-(8.57), the printed random form (AKM 20072-20090): almost surely
the bounds hold with the scale of Remark 3.13 of exponent `s ∈ (0, d)`. -/
theorem theorem_8_16_random : theorem_8_16_random_statement := by
  intro d Λ s hd hΛ hs hsd
  obtain ⟨CX, CL, hCX, hCL, hX⟩ := lipschitzScale_exists d Λ s hd hΛ hs hsd
  refine ⟨CX, CL, hCX, hCL, hX, fun α₁ K γ KH hα₁ hK hγ hKH => ?_⟩
  obtain ⟨C, hC, h⟩ := theorem_8_16 d Λ α₁ K γ KH CL hd hΛ.le hα₁ hK hγ hKH hCL
  refine ⟨C, hC, fun Pr _ X hXs P DxP DyP DDP DG DDG h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  filter_upwards [hXs.2.2.2.2] with a ha
  exact h a (P a) (DxP a) (DyP a) (DDP a) (DG a) (DDG a) (X a) (h1 a) (h2 a) (h3 a) (h4 a)
    (h5 a) (h6 a) (h7 a) (h8 a) (hXs.2.2.1 a) ha

end QSH
