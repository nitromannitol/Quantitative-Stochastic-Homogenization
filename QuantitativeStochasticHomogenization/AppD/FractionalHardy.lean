import QuantitativeStochasticHomogenization.AppD.FractionalHardyGeometry

/-!
# The fractional Hardy inequality on `B₁` for `βq < 1` (card c52c)

FILL (library, D6-frac repair (i)); see AppD/FractionalZeroExtension.lean. For `x ∈ B₁` near
`∂B₁`, with `δ = 1 - |x|`, the average of `|h|^q` is taken over the ball
`E_x = B(c_x, Lδ/2)`, `c_x = x - Lδ x/|x|` (`hardyCenter`), which lies deeper in `B₁`.
The results: `lintegral_hardyPreimage_le`, `ofReal_rpow_mul_le_average`,
`ofReal_rpow_mul_hardyWeight_le`, `lintegral_hardy_returning_le`, `lintegral_hardy_weight_le`
(the Hardy inequality, `βq < 1`) and `fractionalSeminorm_rpow_le_of_test_of_lt_one` (the zero
extension for tests).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The center `c_x = x - L(1 - |x|) x/|x|` of the averaging ball of `x`. -/
def hardyCenter (L : ℝ) (x : Vec d) : Vec d :=
  (1 - L * (1 - euclideanNorm x) / euclideanNorm x) • x

private theorem euclideanNorm_nonneg_fh (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem euclideanNorm_add_le_fh (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

private theorem euclideanNorm_sub_le_fh (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have := euclideanNorm_add_le_fh (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

private theorem euclideanNorm_sub_comm_fh (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) :=
  PDE.vecEuclideanNorm_sub_comm x y

/-- `|x| ≤ |y| + |x - y|`. -/
private theorem euclideanNorm_le_add_fh (x y : Vec d) :
    euclideanNorm x ≤ euclideanNorm y + euclideanNorm (x - y) := by
  have := euclideanNorm_add_le_fh y (x - y)
  rwa [add_sub_cancel] at this

/-- **The geometry of the averaging ball** `E_x = B(c_x, Lδ/2)`, `δ = 1 - |x|`, for `L ≥ 2` and
`(L + 1)δ ≤ 1/2`: every `y ∈ E_x` satisfies
(1) `|x - y| < 3Lδ/2`; (2) `(L/2 + 1)δ < 1 - |y| < (3L/2 + 1)δ`; (3) `|y| > 0` and
`x ∈ hardyCone (y/|y|) (12 (1 - |y|))`. -/
theorem hardyCenter_facts {L : ℝ} (hL : 2 ≤ L) {x : Vec d} (hx : euclideanNorm x < 1)
    (hsmall : (L + 1) * (1 - euclideanNorm x) ≤ 1 / 2) {y : Vec d}
    (hy : euclideanNorm (y - hardyCenter L x) < L * (1 - euclideanNorm x) / 2) :
    euclideanNorm (x - y) < 3 / 2 * L * (1 - euclideanNorm x) ∧
      (L / 2 + 1) * (1 - euclideanNorm x) < 1 - euclideanNorm y ∧
      1 - euclideanNorm y < (3 / 2 * L + 1) * (1 - euclideanNorm x) ∧
      0 < euclideanNorm y ∧
      x ∈ hardyCone ((euclideanNorm y)⁻¹ • y) (12 * (1 - euclideanNorm y)) := by
  set n := euclideanNorm x with hn
  set δ := 1 - n with hδ
  have hδ0 : 0 < δ := by linarith
  have hn2 : 1 / 2 ≤ n := by nlinarith
  have hn0 : 0 < n := by linarith
  have hLδ : L * δ ≤ n := by nlinarith
  -- `x - c_x = (Lδ/n) x`, `|x - c_x| = Lδ`, `|c_x| = n - Lδ`
  have hxc : x - hardyCenter L x = (L * δ / n) • x := by
    rw [hardyCenter, sub_smul, one_smul, sub_sub_cancel]
  have hxc' : euclideanNorm (x - hardyCenter L x) = L * δ := by
    rw [hxc, euclideanNorm_smul_abs, abs_of_nonneg (by positivity), ← hn]
    field_simp
  have hc : euclideanNorm (hardyCenter L x) = n - L * δ := by
    rw [hardyCenter, euclideanNorm_smul_abs, ← hn, abs_of_nonneg]
    · field_simp
      rfl
    · rw [sub_nonneg, div_le_one hn0]
      exact hLδ
  -- (1)
  have h1 : euclideanNorm (x - y) < 3 / 2 * L * δ := by
    have := euclideanNorm_sub_le_fh x (hardyCenter L x) y
    rw [euclideanNorm_sub_comm_fh (hardyCenter L x) y, hxc'] at this
    linarith
  -- (2)
  have hyup : euclideanNorm y < n - L * δ + L * δ / 2 := by
    have := euclideanNorm_le_add_fh y (hardyCenter L x)
    linarith
  have hylow : n - L * δ - L * δ / 2 < euclideanNorm y := by
    have := euclideanNorm_le_add_fh (hardyCenter L x) y
    rw [euclideanNorm_sub_comm_fh] at this
    linarith
  have h2 : (L / 2 + 1) * δ < 1 - euclideanNorm y := by
    have : δ = 1 - n := rfl
    nlinarith
  have h3 : 1 - euclideanNorm y < (3 / 2 * L + 1) * δ := by
    have : δ = 1 - n := rfl
    nlinarith
  have hy0 : 0 < euclideanNorm y := by nlinarith
  refine ⟨h1, h2, h3, hy0, ?_⟩
  -- (3): `|x - n ŷ| ≤ |x - y| + |y - n ŷ| = |x - y| + ||y| - n| ≤ 2|x - y|`
  set m := euclideanNorm y with hm
  show euclideanNorm (x - n • (m⁻¹ • y)) ≤ 12 * (1 - m) * n
  have hyy : euclideanNorm (y - n • (m⁻¹ • y)) = |m - n| := by
    rw [smul_smul, show y - (n * m⁻¹) • y = (1 - n * m⁻¹) • y by rw [sub_smul, one_smul],
      euclideanNorm_smul_abs, ← hm]
    rw [show (1 - n * m⁻¹) = (m - n) / m by field_simp, abs_div, abs_of_pos hy0]
    field_simp
  have hmn : |m - n| ≤ euclideanNorm (x - y) := by
    rw [abs_le]
    constructor
    · have := euclideanNorm_le_add_fh x y
      linarith
    · have := euclideanNorm_le_add_fh y x
      rw [euclideanNorm_sub_comm_fh] at this
      linarith
  have := euclideanNorm_sub_le_fh x y (n • (m⁻¹ • y))
  rw [hyy] at this
  have hmδ : L * δ < 2 * (1 - m) := by nlinarith
  nlinarith


/-- `b^d - a^d ≤ d (b - a)` for `0 ≤ a ≤ b ≤ 1`. -/
theorem pow_sub_pow_le_mul_sub_of_le_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ n : ℕ, b ^ n - a ^ n ≤ n * (b - a)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_le_mul_sub_of_le_one ha hab hb n
    have hX : 0 ≤ b ^ n - a ^ n := sub_nonneg.2 (pow_le_pow_left₀ ha hab n)
    have han : a ^ n ≤ 1 := pow_le_one₀ ha (hab.trans hb)
    have e : b ^ (n + 1) - a ^ (n + 1) = b * (b ^ n - a ^ n) + a ^ n * (b - a) := by ring
    rw [e]
    push_cast
    nlinarith [mul_le_of_le_one_left hX hb, mul_le_of_le_one_left (sub_nonneg.2 hab) han]

/-- The points `x` near `∂B₁` whose averaging ball contains `y`. -/
def hardyPreimage (L : ℝ) (y : Vec d) : Set (Vec d) :=
  {x | euclideanNorm x < 1 ∧ (L + 1) * (1 - euclideanNorm x) ≤ 1 / 32 ∧
    euclideanNorm (y - hardyCenter L x) < L * (1 - euclideanNorm x) / 2}

/-- **The returning term, for fixed `y`**: `∫_{x : y ∈ E_x} (1 - |x|)^{-(d+s)} dx ≤
d 2^d 12^{d-1} (2L)^{d+s} (2/L) (1 - |y|)^{-s} |B₁|` (`L ≥ 2`, `s > 0`). The points `x` lie in a
shell of thickness `≤ 2(1 - |y|)/L` and in the cone of aperture `12(1 - |y|)` around `y/|y|`. -/
theorem lintegral_hardyPreimage_le (hd : 1 ≤ d) {L : ℝ} (hL : 2 ≤ L) {s : ℝ} (hs : 0 < s)
    (y : Vec d) :
    ∫⁻ x in hardyPreimage L y, ENNReal.ofReal ((1 - euclideanNorm x) ^ (-((d : ℝ) + s))) ≤
      ENNReal.ofReal (d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L) *
        (1 - euclideanNorm y) ^ (-s)) * volume (ball (0 : Vec d) 1) := by
  rcases (hardyPreimage L y).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  set m := euclideanNorm y with hm
  obtain ⟨-, -, -, hm0, -⟩ := hardyCenter_facts hL hx0.1 (by linarith [hx0.2.1]) hx0.2.2
  obtain ⟨-, h2, h3, -, -⟩ := hardyCenter_facts hL hx0.1 (by linarith [hx0.2.1]) hx0.2.2
  have hδ0 : 0 < 1 - euclideanNorm x0 := by linarith [hx0.1]
  have hm1 : 0 < 1 - m := by nlinarith
  have hm2 : 1 - m < 3 / 64 := by nlinarith [hx0.2.1]
  set η := 12 * (1 - m) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη]; linarith
  set a := 1 - (1 - m) / (L / 2 + 1) with ha
  set b := 1 - (1 - m) / (3 / 2 * L + 1) with hb
  have hL0 : 0 < L := by linarith
  have hda : (1 - m) / (L / 2 + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hab : a ≤ b := by
    rw [ha, hb, sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_left hm1.le (by positivity) (by linarith)
  have hb1 : b ≤ 1 := by rw [hb, sub_le_self_iff]; positivity
  have hba : b - a ≤ 2 * (1 - m) / L := by
    have : b - a ≤ (1 - m) / (L / 2 + 1) := by rw [ha, hb]; linarith [show 0 ≤ (1 - m) / (3 / 2 * L + 1) by positivity]
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) hL0]
    nlinarith
  set u : Vec d := m⁻¹ • y with hu
  have hu1 : euclideanNorm u = 1 := by
    rw [hu, euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hm0), ← hm, inv_mul_cancel₀ hm0.ne']
  have hsub : hardyPreimage L y ⊆ hardyCone u η ∩ {x | a ≤ euclideanNorm x ∧ euclideanNorm x < b} := by
    intro x hx
    obtain ⟨-, k2, k3, -, k5⟩ := hardyCenter_facts hL hx.1 (by linarith [hx.2.1]) hx.2.2
    refine ⟨k5, ?_, ?_⟩
    · rw [ha]
      have : 1 - euclideanNorm x < (1 - m) / (L / 2 + 1) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · rw [hb]
      have : (1 - m) / (3 / 2 * L + 1) < 1 - euclideanNorm x := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hpt : ∀ x ∈ hardyPreimage L y, ENNReal.ofReal ((1 - euclideanNorm x) ^ (-((d : ℝ) + s))) ≤
      ENNReal.ofReal (((1 - m) / (2 * L)) ^ (-((d : ℝ) + s))) := by
    intro x hx
    obtain ⟨-, -, k3, -, -⟩ := hardyCenter_facts hL hx.1 (by linarith [hx.2.1]) hx.2.2
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc ∫⁻ x in hardyPreimage L y, ENNReal.ofReal ((1 - euclideanNorm x) ^ (-((d : ℝ) + s)))
      ≤ ∫⁻ _ in hardyPreimage L y, ENNReal.ofReal (((1 - m) / (2 * L)) ^ (-((d : ℝ) + s))) :=
        setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal (((1 - m) / (2 * L)) ^ (-((d : ℝ) + s))) * volume (hardyPreimage L y) :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (((1 - m) / (2 * L)) ^ (-((d : ℝ) + s))) *
          (ENNReal.ofReal (b ^ d - a ^ d) * ENNReal.ofReal (2 ^ d * η ^ (d - 1)) *
            volume (ball (0 : Vec d) 1)) := by
        gcongr
        exact (measure_mono hsub).trans (volume_hardyCone_shell_le hd hu1 hη0 hη1 ha0 hab)
    _ ≤ ENNReal.ofReal (((1 - m) / (2 * L)) ^ (-((d : ℝ) + s))) *
          (ENNReal.ofReal (d * (2 * (1 - m) / L)) * ENNReal.ofReal (2 ^ d * η ^ (d - 1)) *
            volume (ball (0 : Vec d) 1)) := by
        gcongr
        exact (pow_sub_pow_le_mul_sub_of_le_one ha0.le hab hb1 d).trans
          (mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg d))
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hq : ((1 - m) / (2 * L)) ^ (-((d : ℝ) + s)) =
            (2 * L) ^ ((d : ℝ) + s) * (1 - m) ^ (-((d : ℝ) + s)) := by
          rw [Real.div_rpow hm1.le (by positivity), Real.rpow_neg hm1.le,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * L)]
          field_simp
        have hη' : η ^ (d - 1) = 12 ^ (d - 1) * (1 - m) ^ (d - 1) := by rw [hη, mul_pow]
        have hpow : (1 - m) ^ (-((d : ℝ) + s)) * (1 - m) * (1 - m) ^ (d - 1) = (1 - m) ^ (-s) := by
          obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
          rw [Nat.add_sub_cancel, ← Real.rpow_natCast (1 - m) n, mul_assoc,
            ← Real.rpow_one_add' hm1.le (by positivity), ← Real.rpow_add hm1]
          push_cast; ring_nf
        rw [hq, hη']
        calc (2 * L) ^ ((d : ℝ) + s) * (1 - m) ^ (-((d : ℝ) + s)) * (d * (2 * (1 - m) / L)) *
              (2 ^ d * (12 ^ (d - 1) * (1 - m) ^ (d - 1)))
            = d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L) *
                ((1 - m) ^ (-((d : ℝ) + s)) * (1 - m) * (1 - m) ^ (d - 1)) := by ring
          _ = _ := by rw [hpow]


private theorem volume_ball_eq_fh (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall z hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos z hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

private theorem volume_ball_ne_top_fh : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_ball_ne_zero_fh : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

/-- `|a|^q ≤ 2^{q-1} (|a - b|^q + |b|^q)` in `ℝ≥0∞` (`q ≥ 1`). -/
private theorem ofReal_abs_rpow_le_fh {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    ENNReal.ofReal (|a| ^ q) ≤
      ENNReal.ofReal (2 ^ (q - 1)) * (ENNReal.ofReal (|a - b| ^ q) + ENNReal.ofReal (|b| ^ q)) := by
  have hq0 : 0 ≤ q := by linarith
  have htri : ENNReal.ofReal |a| ≤ ENNReal.ofReal |a - b| + ENNReal.ofReal |b| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      have := abs_add_le (a - b) b
      rwa [sub_add_cancel] at this)
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_ofNat]
  exact (ENNReal.rpow_le_rpow htri hq0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)

/-- The weight of the average over `E_x`: `W(x) = (2/L)^d (1 - |x|)^{-(d+s)} / |B₁|`, so that
`|E_x| W(x) = (1 - |x|)^{-s}`. -/
def hardyWeight (L s : ℝ) (x : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / L) ^ d * (1 - euclideanNorm x) ^ (-((d : ℝ) + s))) *
    (volume (ball (0 : Vec d) 1))⁻¹

/-- **The average over `E_x`** (P1): for `x` with `δ = 1 - |x| > 0` and `L > 0`,
`|h(x)|^q δ^{-s} ≤ 2^{q-1} ∫_{E_x} (|h(x) - h(y)|^q + |h(y)|^q) W(x) dy`. -/
theorem ofReal_rpow_mul_le_average {L s q : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (h : Vec d → ℝ)
    {x : Vec d} (hx : euclideanNorm x < 1) :
    ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≤
      ENNReal.ofReal (2 ^ (q - 1)) *
        ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2),
          (ENNReal.ofReal (|h x - h y| ^ q) + ENNReal.ofReal (|h y| ^ q)) * hardyWeight L s x := by
  set δ := 1 - euclideanNorm x with hδ
  have hδ0 : 0 < δ := by linarith
  set E := ball (hardyCenter L x) (L * δ / 2) with hE
  set ω := volume (ball (0 : Vec d) 1) with hω
  have hW : hardyWeight L s x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 volume_ball_ne_zero_fh)
  have hvol : volume E * hardyWeight L s x = ENNReal.ofReal (δ ^ (-s)) := by
    rw [hE, volume_ball_eq_fh _ (by positivity), hardyWeight, ← hω, ← hδ]
    calc ENNReal.ofReal ((L * δ / 2) ^ d) * ω *
          (ENNReal.ofReal ((2 / L) ^ d * δ ^ (-((d : ℝ) + s))) * ω⁻¹)
        = ENNReal.ofReal ((L * δ / 2) ^ d) *
            ENNReal.ofReal ((2 / L) ^ d * δ ^ (-((d : ℝ) + s))) * (ω * ω⁻¹) := by ring
      _ = ENNReal.ofReal (δ ^ (-s)) := by
        rw [ENNReal.mul_inv_cancel volume_ball_ne_zero_fh volume_ball_ne_top_fh, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← mul_assoc, ← mul_pow, show L * δ / 2 * (2 / L) = δ by field_simp,
          ← Real.rpow_natCast, ← Real.rpow_add hδ0]
        congr 1
        ring
  calc ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal (δ ^ (-s))
      = (∫⁻ _ in E, ENNReal.ofReal (|h x| ^ q)) * hardyWeight L s x := by
        rw [setLIntegral_const, mul_assoc, hvol]
    _ ≤ (∫⁻ y in E, ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal (|h x - h y| ^ q) + ENNReal.ofReal (|h y| ^ q))) * hardyWeight L s x := by
        gcongr with y
        exact ofReal_abs_rpow_le_fh hq (h x) (h y)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc,
          ← lintegral_mul_const' _ _ hW]

/-- **The difference term** (P2): for `x` with `(L + 1)(1 - |x|) ≤ 1/2`, `L ≥ 2`, `s ≥ 0`, and
`y ∈ E_x`: `|h(x) - h(y)|^q W(x) ≤ 3^d (3L/2)^s |B₁|^{-1} |h(x) - h(y)|^q / |x - y|^{d+s}`. -/
theorem ofReal_rpow_mul_hardyWeight_le {L s q : ℝ} (hL : 2 ≤ L) (hs : 0 ≤ s) (hq : 0 < q)
    (h : Vec d → ℝ) {x : Vec d} (hx : euclideanNorm x < 1)
    (hsmall : (L + 1) * (1 - euclideanNorm x) ≤ 1 / 2) {y : Vec d}
    (hy : y ∈ ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2)) :
    ENNReal.ofReal (|h x - h y| ^ q) * hardyWeight L s x ≤
      ENNReal.ofReal (3 ^ d * (3 / 2 * L) ^ s) * (volume (ball (0 : Vec d) 1))⁻¹ *
        ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + s)) := by
  obtain ⟨h1, -, -, -, -⟩ := hardyCenter_facts hL hx hsmall hy
  set δ := 1 - euclideanNorm x with hδ
  have hδ0 : 0 < δ := by linarith
  have hL0 : 0 < L := by linarith
  set r := euclideanNorm (x - y) with hr
  rcases (Real.sqrt_nonneg _ : (0 : ℝ) ≤ r).eq_or_lt with hr0 | hr0
  · -- `x = y`
    have hxy : x = y := sub_eq_zero.1 (PDE.vecEuclideanNorm_eq_zero_iff.1 hr0.symm)
    rw [hxy, sub_self, abs_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  suffices hreal : |h x - h y| ^ q * ((2 / L) ^ d * δ ^ (-((d : ℝ) + s))) ≤
      3 ^ d * (3 / 2 * L) ^ s * (|h x - h y| ^ q / r ^ ((d : ℝ) + s)) by
    rw [hardyWeight, ← hδ]
    calc ENNReal.ofReal (|h x - h y| ^ q) *
          (ENNReal.ofReal ((2 / L) ^ d * δ ^ (-((d : ℝ) + s))) * (volume (ball (0 : Vec d) 1))⁻¹)
        = ENNReal.ofReal (|h x - h y| ^ q * ((2 / L) ^ d * δ ^ (-((d : ℝ) + s)))) *
            (volume (ball (0 : Vec d) 1))⁻¹ := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |h x - h y| ^ q), mul_assoc]
      _ ≤ ENNReal.ofReal (3 ^ d * (3 / 2 * L) ^ s * (|h x - h y| ^ q / r ^ ((d : ℝ) + s))) *
            (volume (ball (0 : Vec d) 1))⁻¹ := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 ^ d * (3 / 2 * L) ^ s)]; ring
  have hR : r ^ ((d : ℝ) + s) ≤ (3 / 2 * L * δ) ^ ((d : ℝ) + s) :=
    Real.rpow_le_rpow hr0.le h1.le (by positivity)
  have hrpos : 0 < r ^ ((d : ℝ) + s) := Real.rpow_pos_of_pos hr0 _
  have key : (2 / L) ^ d * δ ^ (-((d : ℝ) + s)) * (3 / 2 * L * δ) ^ ((d : ℝ) + s) =
      3 ^ d * (3 / 2 * L) ^ s := by
    rw [Real.mul_rpow (by positivity) hδ0.le, Real.rpow_add (by positivity),
      Real.rpow_natCast, Real.rpow_neg hδ0.le]
    field_simp
    rw [← mul_pow, show 2 / L * (L * 3 / 2) = 3 by field_simp]
  calc |h x - h y| ^ q * ((2 / L) ^ d * δ ^ (-((d : ℝ) + s)))
      = |h x - h y| ^ q / r ^ ((d : ℝ) + s) * (r ^ ((d : ℝ) + s) *
          ((2 / L) ^ d * δ ^ (-((d : ℝ) + s)))) := by field_simp
    _ ≤ |h x - h y| ^ q / r ^ ((d : ℝ) + s) * ((3 / 2 * L * δ) ^ ((d : ℝ) + s) *
          ((2 / L) ^ d * δ ^ (-((d : ℝ) + s)))) := by gcongr
    _ = 3 ^ d * (3 / 2 * L) ^ s * (|h x - h y| ^ q / r ^ ((d : ℝ) + s)) := by
        rw [← key]; ring


/-- The region near `∂B₁` where the average over `E_x` is used. -/
def hardyNear (L : ℝ) : Set (Vec d) :=
  {x | euclideanNorm x < 1 ∧ (L + 1) * (1 - euclideanNorm x) ≤ 1 / 32}

private theorem measurable_euclideanNorm_fh : Measurable (euclideanNorm : Vec d → ℝ) := by
  have : Continuous (euclideanNorm : Vec d → ℝ) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact this.measurable

private theorem measurable_hardyCenter (L : ℝ) : Measurable (hardyCenter (d := d) L) := by
  unfold hardyCenter
  exact ((measurable_const.sub ((measurable_const.mul
    (measurable_const.sub measurable_euclideanNorm_fh)).div measurable_euclideanNorm_fh))).smul
    measurable_id

private theorem measurable_hardyWeight (L s : ℝ) : Measurable (hardyWeight (d := d) L s) := by
  unfold hardyWeight
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
    ((measurable_const.sub measurable_euclideanNorm_fh).pow_const _))).mul_const _

private theorem measurableSet_hardyNear (L : ℝ) : MeasurableSet (hardyNear (d := d) L) :=
  (measurableSet_lt measurable_euclideanNorm_fh measurable_const).inter
    (measurableSet_le (measurable_const.mul (measurable_const.sub measurable_euclideanNorm_fh))
      measurable_const)

private theorem measurableSet_hardyPair (L : ℝ) :
    MeasurableSet {p : Vec d × Vec d | p.1 ∈ hardyPreimage L p.2} := by
  have h1 : Measurable fun p : Vec d × Vec d => euclideanNorm p.1 :=
    measurable_euclideanNorm_fh.comp measurable_fst
  have heq : {p : Vec d × Vec d | p.1 ∈ hardyPreimage L p.2} =
      ({p : Vec d × Vec d | euclideanNorm p.1 < 1} ∩
        {p | (L + 1) * (1 - euclideanNorm p.1) ≤ 1 / 32}) ∩
        {p | euclideanNorm (p.2 - hardyCenter L p.1) < L * (1 - euclideanNorm p.1) / 2} := by
    ext p
    simp only [hardyPreimage, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((measurableSet_lt (f := fun p : Vec d × Vec d => euclideanNorm p.1)
    (g := fun _ => (1 : ℝ)) h1 measurable_const).inter
    (measurableSet_le (f := fun p : Vec d × Vec d => (L + 1) * (1 - euclideanNorm p.1))
      (g := fun _ => (1 / 32 : ℝ)) (measurable_const.mul (measurable_const.sub h1))
      measurable_const)).inter
    (measurableSet_lt (f := fun p : Vec d × Vec d => euclideanNorm (p.2 - hardyCenter L p.1))
      (g := fun p : Vec d × Vec d => L * (1 - euclideanNorm p.1) / 2)
      (measurable_euclideanNorm_fh.comp (measurable_snd.sub
        ((measurable_hardyCenter L).comp measurable_fst)))
      ((measurable_const.mul (measurable_const.sub h1)).div_const _))

/-- **The returning term** (P3), by Tonelli and `lintegral_hardyPreimage_le`:
`∫_{near} ∫_{E_x} |h(y)|^q W(x) dy dx ≤ (2/L)^d K_L ∫_{B₁} |h(y)|^q (1 - |y|)^{-s} dy`,
`K_L = d 2^d 12^{d-1} (2L)^{d+s} (2/L)`. -/
theorem lintegral_hardy_returning_le (hd : 1 ≤ d) {L s q : ℝ} (hL : 2 ≤ L) (hs : 0 < s)
    {h : Vec d → ℝ} (hh : Measurable h) :
    ∫⁻ x in hardyNear L, ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2),
        ENNReal.ofReal (|h y| ^ q) * hardyWeight L s x ≤
      ENNReal.ofReal ((2 / L) ^ d * (d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L))) *
        ∫⁻ y in originBall d 1,
          ENNReal.ofReal (|h y| ^ q) * ENNReal.ofReal ((1 - euclideanNorm y) ^ (-s)) := by
  set K : ℝ := d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L) with hK
  have hL0 : 0 < L := by linarith
  have hK0 : 0 ≤ K := by positivity
  set g : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (|h y| ^ q) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hh.abs.pow_const q)
  set S := {p : Vec d × Vec d | p.1 ∈ hardyPreimage L p.2} with hS
  set Ψ : Vec d × Vec d → ℝ≥0∞ := S.indicator fun p => g p.2 * hardyWeight L s p.1 with hΨ
  have hΨm : Measurable Ψ := ((hgm.comp measurable_snd).mul
    ((measurable_hardyWeight L s).comp measurable_fst)).indicator (measurableSet_hardyPair L)
  have hball : ∀ x : Vec d,
      MeasurableSet (ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2)) :=
    fun x => measurableSet_lt (measurable_euclideanNorm_fh.comp (measurable_id.sub_const _))
      measurable_const
  -- the left side as `∫∫ Ψ`
  have hleft : ∫⁻ x in hardyNear L, ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2),
      g y * hardyWeight L s x = ∫⁻ x, ∫⁻ y, Ψ (x, y) := by
    rw [← lintegral_indicator (measurableSet_hardyNear L)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ hardyNear L
    · rw [indicator_of_mem hx, ← lintegral_indicator (hball x)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2)
      · rw [indicator_of_mem hy, hΨ, indicator_of_mem (show (x, y) ∈ S from ⟨hx.1, hx.2, hy⟩)]
      · rw [indicator_of_notMem hy, hΨ, indicator_of_notMem (fun hS' => hy hS'.2.2)]
    · rw [indicator_of_notMem hx]
      symm
      exact (lintegral_congr fun y =>
        indicator_of_notMem (fun hS' : (x, y) ∈ S => hx ⟨hS'.1, hS'.2.1⟩) _).trans lintegral_zero
  have hpt : ∀ y, ∫⁻ x, Ψ (x, y) ≤ (originBall d 1).indicator (fun y =>
      ENNReal.ofReal ((2 / L) ^ d * K) * (g y * ENNReal.ofReal ((1 - euclideanNorm y) ^ (-s)))) y := by
    intro y
    have hPm : MeasurableSet (hardyPreimage L y) :=
      (measurableSet_hardyPair L).preimage (measurable_id.prodMk measurable_const)
    have heq : ∫⁻ x, Ψ (x, y) = ∫⁻ x in hardyPreimage L y, g y * hardyWeight L s x := by
      rw [← lintegral_indicator hPm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ hardyPreimage L y
      · rw [indicator_of_mem hx, hΨ, indicator_of_mem (show (x, y) ∈ S from hx)]
      · rw [indicator_of_notMem hx, hΨ, indicator_of_notMem (show (x, y) ∉ S from hx)]
    rw [heq]
    by_cases hy : y ∈ originBall d 1
    · rw [indicator_of_mem hy, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hW : ∫⁻ x in hardyPreimage L y, hardyWeight L s x ≤
          ENNReal.ofReal ((2 / L) ^ d) * ENNReal.ofReal (K * (1 - euclideanNorm y) ^ (-s)) := by
        have hfun : (fun x : Vec d => hardyWeight L s x) = fun x : Vec d =>
            ENNReal.ofReal ((2 / L) ^ d) *
            ENNReal.ofReal ((1 - euclideanNorm x) ^ (-((d : ℝ) + s))) *
              (volume (ball (0 : Vec d) 1))⁻¹ := by
          funext x
          rw [hardyWeight, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 / L) ^ d)]
        rw [hfun, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 volume_ball_ne_zero_fh),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal ((2 / L) ^ d) * (∫⁻ x in hardyPreimage L y,
              ENNReal.ofReal ((1 - euclideanNorm x) ^ (-((d : ℝ) + s)))) *
                (volume (ball (0 : Vec d) 1))⁻¹
            ≤ ENNReal.ofReal ((2 / L) ^ d) * (ENNReal.ofReal (K * (1 - euclideanNorm y) ^ (-s)) *
                volume (ball (0 : Vec d) 1)) * (volume (ball (0 : Vec d) 1))⁻¹ := by
              gcongr
              exact lintegral_hardyPreimage_le hd hL hs y
          _ = _ := by
              rw [mul_assoc, mul_assoc,
                ENNReal.mul_inv_cancel volume_ball_ne_zero_fh volume_ball_ne_top_fh, mul_one]
      calc g y * ∫⁻ x in hardyPreimage L y, hardyWeight L s x
          ≤ g y * (ENNReal.ofReal ((2 / L) ^ d) *
              ENNReal.ofReal (K * (1 - euclideanNorm y) ^ (-s))) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 / L) ^ d),
              ENNReal.ofReal_mul hK0]
            ring
    · have hempty : hardyPreimage L y = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun x hx => hy ?_
        obtain ⟨-, k2, -, -, -⟩ := hardyCenter_facts hL hx.1 (by linarith [hx.2.1]) hx.2.2
        have : 0 < 1 - euclideanNorm x := by linarith [hx.1]
        show euclideanNorm y < 1
        nlinarith
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure, indicator_of_notMem hy]
  rw [hleft, lintegral_lintegral_swap (show AEMeasurable (Function.uncurry fun x y => Ψ (x, y))
    ((volume : Measure (Vec d)).prod volume) from hΨm.aemeasurable)]
  calc ∫⁻ y, ∫⁻ x, Ψ (x, y)
      ≤ ∫⁻ y, (originBall d 1).indicator (fun y => ENNReal.ofReal ((2 / L) ^ d * K) *
          (g y * ENNReal.ofReal ((1 - euclideanNorm y) ^ (-s)))) y := lintegral_mono hpt
    _ = ∫⁻ y in originBall d 1, ENNReal.ofReal ((2 / L) ^ d * K) *
          (g y * ENNReal.ofReal ((1 - euclideanNorm y) ^ (-s))) :=
        lintegral_indicator (measurableSet_lt measurable_euclideanNorm_fh measurable_const) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-- The choice of `L`: `M L^{s-1} ≤ 1/2` for some `L ≥ 2` (`s < 1`). -/
private theorem exists_hardy_scale {s M : ℝ} (hs : s < 1) (hM : 0 ≤ M) :
    ∃ L : ℝ, 2 ≤ L ∧ M * L ^ (s - 1) ≤ 1 / 2 := by
  refine ⟨max 2 ((2 * M) ^ (1 - s)⁻¹), le_max_left _ _, ?_⟩
  set L := max 2 ((2 * M) ^ (1 - s)⁻¹) with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le two_pos (le_max_left _ _)
  have h1s : 0 < 1 - s := by linarith
  have hpow : 2 * M ≤ L ^ (1 - s) := by
    calc 2 * M = ((2 * M) ^ (1 - s)⁻¹) ^ (1 - s) :=
          (Real.rpow_inv_rpow (by positivity) h1s.ne').symm
      _ ≤ L ^ (1 - s) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) h1s.le
  have hneg : L ^ (s - 1) = (L ^ (1 - s))⁻¹ := by
    rw [← Real.rpow_neg hL0.le]
    ring_nf
  have hLp : 0 < L ^ (1 - s) := Real.rpow_pos_of_pos hL0 _
  rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hLp]
  linarith

/-- The constant of the returning term as `M L^{s-1}`. -/
private theorem hardy_returning_const_eq {L s q : ℝ} (hL : 0 < L) :
    2 ^ (q - 1) * ((2 / L) ^ d *
        (d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L))) =
      2 ^ (q - 1) * d * 2 ^ d * 12 ^ (d - 1) * 4 ^ d * 2 ^ s * 2 * L ^ (s - 1) := by
  rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.mul_rpow (by norm_num) hL.le,
    Real.rpow_sub_one hL.ne', show (4 : ℝ) ^ d = (2 / L) ^ d * (2 * L) ^ d by
      rw [← mul_pow]; congr 1; field_simp; ring]
  field_simp

/-- **The fractional Hardy inequality on `B₁` for `βq < 1`** (card c52c, library FILL for
Remark D.6, D6-frac repair (i)): there is `C(d, β, q) < ∞` such that, for `h` measurable with
`∫_{B₁} |h|^q (1 - |x|)^{-βq} < ∞`,
`∫_{B₁} |h|^q (1 - |x|)^{-βq} ≤ C (∫_{B₁} |h|^q + ∫_{B₁} ∫_{B₁} |h(x) - h(y)|^q / |x - y|^{d+βq})`.
The finiteness assumption holds for `h ∈ C_c^∞(B₁)` (the weight is bounded on its support); it is
used to absorb the returning term. -/
theorem lintegral_hardy_weight_le (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β) (hq : 1 < q)
    (hβq : β * q < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, Measurable h →
      ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) *
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) ≠ ⊤ →
      ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) *
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          ∫⁻ x in originBall d 1, ∫⁻ y in originBall d 1,
            ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) := by
  set s := β * q with hsdef
  have hs0 : 0 < s := by positivity
  have hq0 : 0 < q := by linarith
  set M : ℝ := 2 ^ (q - 1) * d * 2 ^ d * 12 ^ (d - 1) * 4 ^ d * 2 ^ s * 2 with hM
  obtain ⟨L, hL, hLM⟩ := exists_hardy_scale hβq (show 0 ≤ M by positivity)
  have hL0 : 0 < L := by linarith
  set K : ℝ := d * 2 ^ d * 12 ^ (d - 1) * (2 * L) ^ ((d : ℝ) + s) * (2 / L) with hK
  have hκ : 2 ^ (q - 1) * ((2 / L) ^ d * K) ≤ 1 / 2 := by
    rw [hK, hardy_returning_const_eq hL0]
    exact hLM
  set ω := volume (ball (0 : Vec d) 1) with hω
  set A : ℝ≥0∞ := ENNReal.ofReal (2 ^ (q - 1)) with hA
  set c1 : ℝ≥0∞ := ENNReal.ofReal (3 ^ d * (3 / 2 * L) ^ s) * ω⁻¹ with hc1
  set cf : ℝ≥0∞ := ENNReal.ofReal ((32 * (L + 1)) ^ s) with hcf
  have hc1t : c1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 volume_ball_ne_zero_fh)
  refine ⟨2 * (A * c1 + cf), ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc1t, ENNReal.ofReal_ne_top⟩),
    fun h hh hI => ?_⟩
  set B := originBall d 1 with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_euclideanNorm_fh measurable_const
  set N := hardyNear (d := d) L with hN
  have hNm : MeasurableSet N := measurableSet_hardyNear L
  have hNB : N ⊆ B := fun x hx => hx.1
  set Φ : Vec d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) with hΦ
  set I := ∫⁻ x in B, Φ x with hIdef
  set H := ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) with hH
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + s)) with hF
  set G := ∫⁻ x in B, ∫⁻ y in B, F x y with hG
  have hFm : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((hh.comp measurable_fst).sub (hh.comp measurable_snd)).abs.pow_const q).div
      ((measurable_euclideanNorm_fh.comp (measurable_fst.sub measurable_snd)).pow_const _)
  -- split `B = N ∪ (B \ N)`
  have hsplit : I = (∫⁻ x in N, Φ x) + ∫⁻ x in B \ N, Φ x := by
    rw [hIdef, ← lintegral_inter_add_sdiff _ B hNm, inter_eq_right.2 hNB]
  -- far from the boundary
  have hfar : ∫⁻ x in B \ N, Φ x ≤ cf * H := by
    calc ∫⁻ x in B \ N, Φ x ≤ ∫⁻ x in B \ N, cf * ENNReal.ofReal (|h x| ^ q) := by
          refine setLIntegral_mono' (hBm.diff hNm) fun x hx => ?_
          have hx1 : euclideanNorm x < 1 := hx.1
          have hx2 : 1 / 32 < (L + 1) * (1 - euclideanNorm x) := by
            by_contra hc
            exact hx.2 ⟨hx1, not_lt.1 hc⟩
          have hδ0 : 0 < 1 - euclideanNorm x := by linarith
          show ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≤ _
          rw [mul_comm cf]
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
          refine Real.rpow_le_rpow (by positivity) ?_ hs0.le
          rw [inv_le_iff_one_le_mul₀' hδ0]
          linarith
      _ ≤ cf * H := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_mono_set sdiff_subset
  -- near the boundary
  set a2 : Vec d → ℝ≥0∞ := fun x =>
    ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2),
      ENNReal.ofReal (|h y| ^ q) * hardyWeight L s x with ha2
  set b1 : Vec d → ℝ≥0∞ := fun x => c1 * ∫⁻ y in B, F x y with hb1
  have hb1m : Measurable b1 := (hFm.lintegral_prod_right' (ν := volume.restrict B)).const_mul _
  have hnear_pt : ∀ x ∈ N, Φ x ≤ A * (b1 x + a2 x) := by
    intro x hx
    have hx1 : euclideanNorm x < 1 := hx.1
    have hsm : (L + 1) * (1 - euclideanNorm x) ≤ 1 / 2 := by linarith [hx.2]
    have hball : MeasurableSet (ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2)) :=
      measurableSet_lt (measurable_euclideanNorm_fh.comp (measurable_id.sub_const _))
        measurable_const
    refine (ofReal_rpow_mul_le_average hL0 hq.le h hx1).trans ?_
    gcongr
    simp_rw [add_mul]
    rw [lintegral_add_left (f := fun y => ENNReal.ofReal (|h x - h y| ^ q) * hardyWeight L s x)
      ((ENNReal.measurable_ofReal.comp ((measurable_const.sub hh).abs.pow_const q)).mul_const _)]
    gcongr
    calc ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2),
          ENNReal.ofReal (|h x - h y| ^ q) * hardyWeight L s x
        ≤ ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2), c1 * F x y :=
          setLIntegral_mono' hball fun y hy =>
            ofReal_rpow_mul_hardyWeight_le hL hs0.le hq0 h hx1 hsm hy
      _ = c1 * ∫⁻ y in ball (hardyCenter L x) (L * (1 - euclideanNorm x) / 2), F x y :=
          lintegral_const_mul' _ _ hc1t
      _ ≤ b1 x := by
          refine mul_le_mul' le_rfl (lintegral_mono_set fun y hy => ?_)
          obtain ⟨-, k2, -, -, -⟩ := hardyCenter_facts hL hx1 hsm hy
          have : 0 < 1 - euclideanNorm x := by linarith
          show euclideanNorm y < 1
          nlinarith
  have hnear : ∫⁻ x in N, Φ x ≤
      A * (c1 * G + ENNReal.ofReal ((2 / L) ^ d * K) * I) := by
    calc ∫⁻ x in N, Φ x ≤ ∫⁻ x in N, A * (b1 x + a2 x) := setLIntegral_mono' hNm hnear_pt
      _ = A * ((∫⁻ x in N, b1 x) + ∫⁻ x in N, a2 x) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hb1m]
      _ ≤ A * (c1 * G + ENNReal.ofReal ((2 / L) ^ d * K) * I) := by
          gcongr
          · calc ∫⁻ x in N, b1 x ≤ ∫⁻ x in B, b1 x := lintegral_mono_set hNB
              _ = c1 * G := lintegral_const_mul' _ _ hc1t
          · exact lintegral_hardy_returning_le hd hL hs0 hh
  -- absorption
  have hmain : I ≤ I / 2 + (A * c1 * G + cf * H) := by
    have hκ' : A * ENNReal.ofReal ((2 / L) ^ d * K) ≤ 2⁻¹ := by
      rw [hA, ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (2 ^ (q - 1) * ((2 / L) ^ d * K)) ≤ ENNReal.ofReal (1 / 2) :=
            ENNReal.ofReal_le_ofReal hκ
        _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc I = (∫⁻ x in N, Φ x) + ∫⁻ x in B \ N, Φ x := hsplit
      _ ≤ A * (c1 * G + ENNReal.ofReal ((2 / L) ^ d * K) * I) + cf * H := add_le_add hnear hfar
      _ = A * ENNReal.ofReal ((2 / L) ^ d * K) * I + (A * c1 * G + cf * H) := by ring
      _ ≤ 2⁻¹ * I + (A * c1 * G + cf * H) := by gcongr
      _ = I / 2 + (A * c1 * G + cf * H) := by rw [ENNReal.div_eq_inv_mul]
  have hI2 : I / 2 ≠ ⊤ := ENNReal.div_ne_top hI (by norm_num)
  have hhalf : I / 2 ≤ A * c1 * G + cf * H := by
    have h' : I / 2 + I / 2 ≤ I / 2 + (A * c1 * G + cf * H) := by
      rw [ENNReal.add_halves]
      exact hmain
    exact (ENNReal.add_le_add_iff_left hI2).1 h'
  calc I = I / 2 + I / 2 := (ENNReal.add_halves I).symm
    _ ≤ (A * c1 * G + cf * H) + (A * c1 * G + cf * H) := add_le_add hhalf hhalf
    _ = 2 * (A * c1 * G + cf * H) := (two_mul _).symm
    _ ≤ 2 * ((A * c1 + cf) * G + (A * c1 + cf) * H) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = 2 * (A * c1 + cf) * (H + G) := by ring


/-- For a test `h ∈ C_c^∞(B₁)` the weighted integral `∫_{B₁} |h|^q (1 - |x|)^{-s}` is finite
(`|h| ≤ M` and `|x| ≤ r < 1` on `tsupport h`). -/
theorem lintegral_hardy_weight_ne_top_of_test {h : Vec d → ℝ}
    (hh : IsSpatialTest (originBall d 1) h) {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) *
        ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hh.1.continuous.bounded_above_of_compact_support hh.2.1
  have hK : IsCompact (tsupport h) := hh.2.1
  have hcont : Continuous (euclideanNorm : Vec d → ℝ) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hBfin : volume (originBall d 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top volume_ball_ne_top_fh (measure_mono fun x hx => ?_)
    show euclideanNorm (x - 0) < 1
    rw [sub_zero]
    exact hx
  rcases (tsupport h).eq_empty_or_nonempty with he | hne
  · have h0 : ∀ x, h x = 0 := fun x =>
      image_eq_zero_of_notMem_tsupport (by rw [he]; exact notMem_empty x)
    simp only [h0, abs_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul,
      lintegral_zero]
    exact ENNReal.zero_ne_top
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  set r := euclideanNorm x0 with hr
  have hr1 : r < 1 := hh.2.2 hx0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0)
  have hpt : ∀ x, ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≤
      ENNReal.ofReal (M ^ q * (1 - r) ^ (-s)) := by
    intro x
    by_cases hx : x ∈ tsupport h
    · have hxr : euclideanNorm x ≤ r := hmax hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (by
        have : 0 < 1 - euclideanNorm x := by linarith
        positivity) (by positivity))
      · exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM x) hq.le
      · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, Real.zero_rpow hq.ne',
        ENNReal.ofReal_zero, zero_mul]
      exact bot_le
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono measurable_const fun x _ => hpt x)
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin

/-- **The zero extension from `B₁` for `βq < 1`** (card c52, part (i); library FILL for Remark D.6,
D6-frac repair (i)): for `β ∈ (0, 1)`, `q > 1`, `βq < 1` there is `C(d, β, q) < ∞` with
`[h]^q_{W^{β,q}(ℝ^d)} ≤ C (‖h‖^q_{L^q(B₁)} + [h]^q_{W^{β,q}(B₁)})` for every `h ∈ C_c^∞(B₁)`.
Proof: `fractionalSeminorm_rpow_le_of_support` (c52a) and `lintegral_hardy_weight_le`. -/
theorem fractionalSeminorm_rpow_le_of_test_of_lt_one (hd : 1 ≤ d) {β q : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hq : 1 < q) (hβq : β * q < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      fractionalSeminorm β q h ^ q ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          fractionalSeminormOn β (ENNReal.ofReal q) (originBall d 1) h ^ q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C0, hC0, hHardy⟩ := lintegral_hardy_weight_le hd hβ0 hq hβq
  set c : ℝ≥0∞ := volume (ball (0 : Vec d) 1) *
    ENNReal.ofReal (2 * 2 ^ d / (1 - (2 : ℝ) ^ (-(β * q)))) with hc
  set e : ℝ≥0∞ := (ENNReal.ofReal (1 - β))⁻¹ with he
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top volume_ball_ne_top_fh ENNReal.ofReal_ne_top
  have he0 : ENNReal.ofReal (1 - β) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have het : e ≠ ⊤ := ENNReal.inv_ne_top.2 he0
  refine ⟨1 + c * C0 * (1 + e), ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hct hC0) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, het⟩)⟩,
    fun h hh => ?_⟩
  have hhm : Measurable h := hh.1.continuous.measurable
  have h0 : ∀ x ∉ originBall d 1, h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hh.2.2 hx')
  set B := originBall d 1 with hB
  set H := ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) with hH
  set S := fractionalSeminormOn β (ENNReal.ofReal q) B h ^ q with hS
  set G := ∫⁻ x in B, ∫⁻ y in B,
    ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) with hG
  have hSG : S = ENNReal.ofReal (1 - β) * G := by
    rw [hS, fractionalSeminormOn, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le,
      one_div, ENNReal.rpow_inv_rpow hq0.ne']
  have hGS : G = e * S := by
    rw [hSG, he, ← mul_assoc, ENNReal.inv_mul_cancel he0 ENNReal.ofReal_ne_top, one_mul]
  have hI := hHardy h hhm (lintegral_hardy_weight_ne_top_of_test hh hq0 (by positivity))
  calc fractionalSeminorm β q h ^ q
      ≤ S + c * ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) *
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) := by
        have := fractionalSeminorm_rpow_le_of_support hβ0 hq hhm h0
        rwa [← hc] at this
    _ ≤ S + c * (C0 * (H + G)) := by gcongr
    _ = S + c * C0 * (H + e * S) := by rw [hGS]; ring
    _ ≤ (1 + c * C0 * (1 + e)) * (H + S) := by
        have : (1 + c * C0 * (1 + e)) * (H + S) =
            (S + c * C0 * (H + e * S)) + (H + c * C0 * S + c * C0 * e * H) := by ring
        rw [this]
        exact le_self_add

end QSH
