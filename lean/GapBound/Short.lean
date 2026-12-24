import GapBound.Integrals

/-!
# Short form: from the logarithmic inequality to `g ≤ q ln²(1/q)`

Real analysis of one variable. `t` is the solution of `t eᵗ = 8/q` (scalar) or `3.2/q` (light).
-/

open Real

noncomputable section

namespace GapBound

/-- `g_m = (q/2) t (t+2)`, Eq. (closed). -/
def gm (q t : ℝ) : ℝ := q / 2 * t * (t + 2)

/-- Existence and uniqueness of `t`. -/
theorem exists_unique_t {A q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    ∃! t : ℝ, 0 < t ∧ t * exp t = A / q := by
  have hAq : 0 < A / q := div_pos hA hq
  have hc : ContinuousOn (fun t : ℝ => t * exp t) (Set.Icc 0 (A / q)) := by fun_prop
  have hmem : A / q ∈ Set.Icc ((fun t : ℝ => t * exp t) 0) ((fun t : ℝ => t * exp t) (A / q)) := by
    refine ⟨by simpa using hAq.le, ?_⟩
    have := one_le_exp hAq.le
    show A / q ≤ A / q * exp (A / q)
    nlinarith
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hAq.le hc hmem
  have h' : t * exp t = A / q := h
  have ht0 : 0 < t := by
    rcases ht.1.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at h'; linarith
  refine ⟨t, ⟨ht0, h'⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · have := mul_lt_mul'' hst (exp_lt_exp.2 hst) hs.le (exp_pos s).le
    linarith
  · exact hst
  · have := mul_lt_mul'' hst (exp_lt_exp.2 hst) ht0.le (exp_pos t).le
    linarith

/-- With `2d = (1-x) g_m = q t` the logarithm in Eq. (short) is `t`. -/
theorem log_eq_t {A q t : ℝ} (hq : 0 < q) (ht : 0 < t) (h : t * exp t = A / q) :
    log (A / (q * t)) = t := by
  have hA : A = q * t * exp t := by field_simp at h; linarith
  rw [hA, mul_div_cancel_left₀ _ (by positivity), log_exp]

/-- Eq. (short) for all `x` gives Eq. (closed), scalar case. The strict form of the
hypothesis is not needed when the inequality is known at the width `g` itself. -/
theorem closed_of_short {q g t : ℝ} (hq : 0 < q) (ht : 0 < t) (h : t * exp t = 8 / q)
    (hshort : ∀ x, 0 < x → x < 1 → x * g ≤ q / 2 * log (8 / ((1 - x) * g)) ^ 2) :
    g ≤ gm q t := by
  rcases le_or_gt g (q * t) with h1 | h1
  · refine h1.trans ?_
    unfold gm; nlinarith [mul_pos hq (mul_pos ht ht)]
  · have hqt : 0 < q * t := mul_pos hq ht
    have hg : 0 < g := hqt.trans h1
    have h2 := hshort (1 - q * t / g) (by rw [sub_pos, div_lt_one hg]; exact h1)
      (by have := div_pos hqt hg; linarith)
    have h3 : (1 - (1 - q * t / g)) * g = q * t := by field_simp; ring
    have h4 : (1 - q * t / g) * g = g - q * t := by field_simp
    rw [h3, log_eq_t hq ht h, h4] at h2
    unfold gm; nlinarith

/-- `ln(1/q) = t + ln t - ln A` for the solution of `t eᵗ = A/q`. -/
theorem log_inv_eq {A q t : ℝ} (hA : 0 < A) (hq : 0 < q) (ht : 0 < t) (h : t * exp t = A / q) :
    log (1 / q) = t + log t - log A := by
  have h1 : 1 / q = t * exp t / A := by rw [h]; field_simp
  rw [h1, log_div (by positivity) hA.ne', log_mul ht.ne' (exp_pos t).ne', log_exp]
  ring

/-- `ln 8 = 3 ln 2`. -/
theorem log_eight : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num

/-- `ln 3.2 = 4 ln 2 - ln 5`. -/
theorem log_three_two : log 3.2 = 4 * log 2 - log 5 := by
  rw [show (3.2 : ℝ) = 2 ^ 4 / 5 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  norm_num

/-- `ln 3.6 = ln 2 + 2 ln 3 - ln 5`. -/
theorem log_three_six : log 3.6 = log 2 + 2 * log 3 - log 5 := by
  rw [show (3.6 : ℝ) = 2 * 3 ^ 2 / 5 by norm_num, log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), log_pow]
  norm_num

/-- `ln 0.4 = ln 2 - ln 5`. -/
theorem log_zero_four : log 0.4 = log 2 - log 5 := by
  rw [show (0.4 : ℝ) = 2 / 5 by norm_num, log_div (by norm_num) (by norm_num)]

/-- `q ln²(1/q)` increases with `q` as long as `q ≤ e⁻²`. -/
theorem mul_log_sq_mono {q q₀ : ℝ} (hq : 0 < q) (hqq : q ≤ q₀) (h2 : 2 ≤ log (1 / q₀)) :
    q * log (1 / q) ^ 2 ≤ q₀ * log (1 / q₀) ^ 2 := by
  have hq₀ : 0 < q₀ := hq.trans_le hqq
  obtain ⟨M, hM⟩ : ∃ M, M = log (1 / q₀) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = log (1 / q) - M := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx, hM, sub_nonneg]
    exact log_le_log (by positivity) (one_div_le_one_div_of_le hq hqq)
  have hq1 : q = q₀ * exp (-x) := by
    rw [hx, hM, one_div, one_div, log_inv, log_inv,
      show -(-log q - -log q₀) = log q - log q₀ by ring, exp_sub, exp_log hq, exp_log hq₀]
    field_simp
  have hL : log (1 / q) = M + x := by rw [hx]; ring
  rw [hL, ← hM]
  rw [← hM] at h2
  have h3 : 1 + x + x ^ 2 / 2 ≤ exp x := quadratic_le_exp_of_nonneg hx0
  have h4 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have h5 : (M + x) ^ 2 ≤ M ^ 2 * exp x := by
    have hMM : 4 ≤ M ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg M),
      mul_nonneg hx0 (mul_nonneg (by linarith : (0 : ℝ) ≤ M) (by linarith : (0 : ℝ) ≤ M - 2)),
      mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ M ^ 2 - 4)]
  calc q * (M + x) ^ 2 ≤ q * (M ^ 2 * exp x) := by gcongr
    _ = q₀ * M ^ 2 * (exp (-x) * exp x) := by rw [hq1]; ring
    _ = q₀ * M ^ 2 := by rw [h4, mul_one]

/-- `t(t+2)/2 < ln²(1/q)`, so that `g_m < q ln²(1/q)`, for `0 < q ≤ 0.02`.
With `ln(1/q) = t + ln t - ln 8` and `t ≥ 4.48`; the ratio is 0.9514 at `q = 0.02`. -/
theorem gm_lt_law {q t : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (ht : 0 < t)
    (h : t * exp t = 8 / q) : gm q t < q * log (1 / q) ^ 2 := by
  have hA : (400 : ℝ) ≤ 8 / q := by rw [le_div_iff₀ hq]; linarith
  have ht1 : 4.48 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : (4.48 : ℝ) < log (800 / 9) := by
      rw [show (800 / 9 : ℝ) = 2 ^ 5 * 5 ^ 2 / 3 ^ 2 by norm_num, log_div (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow]
      have := log_two_gt_d9; have := log_five_gt_d9; have := log_three_lt_d9
      norm_num; linarith
    have h2 : exp t < 800 / 9 := by
      rw [← lt_log_iff_exp_lt (by norm_num)]; linarith
    have := mul_lt_mul'' hlt h2 ht.le (exp_pos t).le
    linarith
  have hlog : 1.4755 < log t := by
    refine lt_of_lt_of_le ?_ (log_le_log (by norm_num : (0 : ℝ) < 4.374) (by linarith))
    rw [show (4.374 : ℝ) = 3 ^ 7 / (2 ^ 2 * 5 ^ 3) by norm_num, log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow]
    have := log_two_lt_d9; have := log_five_lt_d9; have := log_three_gt_d9
    norm_num; linarith
  have hL := log_inv_eq (by norm_num) hq ht h
  rw [log_eight] at hL
  have hL1 : 0.7072 * (t + 1) < log (1 / q) := by
    have := log_two_lt_d9
    linarith
  have hsq : (0.7072 * (t + 1)) ^ 2 < log (1 / q) ^ 2 :=
    pow_lt_pow_left₀ hL1 (by positivity) (by norm_num)
  have : t * (t + 2) / 2 < log (1 / q) ^ 2 := by nlinarith
  unfold gm
  nlinarith

/-- `g_m ≤ 1` for `q ≤ 0.02`, needed to use `g_m` as the width of a window. -/
theorem gm_le_one {q t : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (ht : 0 < t)
    (h : t * exp t = 8 / q) : gm q t ≤ 1 := by
  refine (gm_lt_law hq hq' ht h).le.trans ?_
  have hL : 0 ≤ log (1 / q) := log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  have h1 := quadratic_le_exp_of_nonneg (x := log (1 / q) / 2) (by linarith)
  have h2 : exp (log (1 / q) / 2) ^ 2 = 1 / q := by
    rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (log (1 / q) / 2) = log (1 / q) by push_cast; ring,
      exp_log (by positivity)]
  have h3 : log (1 / q) ≤ 1 + log (1 / q) / 2 + (log (1 / q) / 2) ^ 2 / 2 := by
    nlinarith [sq_nonneg (log (1 / q) - 2)]
  have h4 : log (1 / q) ^ 2 ≤ 1 / q := by
    exact (pow_le_pow_left₀ hL (h3.trans h1) 2).trans_eq h2
  calc q * log (1 / q) ^ 2 ≤ q * (1 / q) := by gcongr
    _ = 1 := by field_simp

/-- Eq. (lclosed) from Eq. (lshort) at `2d = qt`; `δ = 1 - ρ`. -/
theorem lclosed_of_lshort {q g t δ : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (hg : 0 < g)
    (hδ : δ ≤ 2.5 * q)
    (hshort : g ≤ q * t + δ * (1 + g / 2) + q / 2 * t ^ 2) :
    g ≤ (2.5 * q + q / 2 * t * (t + 2)) / (1 - 1.25 * q) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hδ (by linarith : (0 : ℝ) ≤ 1 + g / 2)]

/-- The right-hand side of Eq. (lclosed) is smaller than `0.9 q ln²(1/q)` for `q ≤ 0.02`
(0.891 at `q = 0.02`). -/
theorem lclosed_lt_law {q t : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (ht : 0 < t)
    (h : t * exp t = 3.2 / q) :
    (2.5 * q + q / 2 * t * (t + 2)) / (1 - 1.25 * q) < 0.9 * (q * log (1 / q) ^ 2) := by
  have hA : (160 : ℝ) ≤ 3.2 / q := by rw [le_div_iff₀ hq]; linarith
  have ht1 : 3.75 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : (3.75 : ℝ) < log (128 / 3) := by
      rw [show (128 / 3 : ℝ) = 2 ^ 7 / 3 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
      have := log_two_gt_d9; have := log_three_lt_d9
      norm_num; linarith
    have h2 : exp t < 128 / 3 := by
      rw [← lt_log_iff_exp_lt (by norm_num)]; linarith
    have := mul_lt_mul'' hlt h2 ht.le (exp_pos t).le
    linarith
  have hlog : log 3 + log 5 - 2 * log 2 ≤ log t := by
    refine le_of_eq_of_le ?_ (log_le_log (by norm_num : (0 : ℝ) < 3.75) ht1)
    rw [show (3.75 : ℝ) = 3 * 5 / 2 ^ 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have hL := log_inv_eq (by norm_num) hq ht h
  rw [log_three_two] at hL
  have hL1 : t + 0.1586 < log (1 / q) := by
    have := log_two_lt_d9; have := log_five_gt_d9; have := log_three_gt_d9
    linarith
  have hsq : (t + 0.1586) ^ 2 < log (1 / q) ^ 2 :=
    pow_lt_pow_left₀ hL1 (by positivity) (by norm_num)
  have h1 : 2.5 + t * (t + 2) / 2 < 0.8775 * log (1 / q) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  have h2 : 0.8775 * log (1 / q) ^ 2 ≤ 0.9 * log (1 / q) ^ 2 * (1 - 1.25 * q) := by
    nlinarith [sq_nonneg (log (1 / q))]
  nlinarith

/-! ## Without the numerically checked condition

The next statements use only the proved bounds `Iin_le`, `Iout_le_uniform`. The free parameter is
`d = 5q/2`. The factor lost against the supplement restricts the constant 1 to `q ≤ 0.01`
(scalar) and `q ≤ 0.008` (light); up to `q = 0.02` the constant is 1.2. -/

/-- `ln²(9/d) + ln²((1+w/2)/d) + 4π²/3`. -/
def bracket (w d : ℝ) : ℝ := log (9 / d) ^ 2 + log ((1 + w / 2) / d) ^ 2 + 4 * π ^ 2 / 3

/-- `4π²/3 < 13.16`. -/
theorem four_pi_sq_div_three_lt : 4 * π ^ 2 / 3 < 13.16 := by
  nlinarith [pi_lt_d6, pi_pos]

/-- With `d = 5q/2`: `ln(9/d) = ln(1/q) + ln 3.6 < ln(1/q) + 1.281`. -/
theorem log_nine_div {q : ℝ} (hq : 0 < q) :
    log (9 / (5 / 2 * q)) < log (1 / q) + 1.281 := by
  rw [show 9 / (5 / 2 * q) = 1 / q * 3.6 by field_simp; norm_num,
    log_mul (by positivity) (by norm_num), log_three_six]
  have := log_two_lt_d9; have := log_five_gt_d9; have := log_three_lt_d9
  linarith

/-- With `d = 5q/2`: `ln(y/d) ≤ ln(1/q) + ln 0.4 + y - 1`. -/
theorem log_div_le {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    log (y / (5 / 2 * q)) ≤ log (1 / q) - 0.9162 + (y - 1) := by
  rw [show y / (5 / 2 * q) = 1 / q * 0.4 * y by field_simp; norm_num,
    log_mul (by positivity) hy.ne', log_mul (by positivity) (by norm_num), log_zero_four]
  have := log_two_lt_d9; have := log_five_gt_d9; have := log_le_sub_one_of_pos hy
  linarith

/-- `ln(1/q₀) ≤ ln(1/q)` for `q ≤ q₀`. -/
theorem log_inv_anti {q q₀ : ℝ} (hq : 0 < q) (hqq : q ≤ q₀) : log (1 / q₀) ≤ log (1 / q) :=
  log_le_log (by have := hq.trans_le hqq; positivity) (one_div_le_one_div_of_le hq hqq)

/-- `ln 100`. -/
theorem log_inv_01 : 4.6051 < log (1 / 0.01) ∧ log (1 / 0.01) < 4.6052 := by
  rw [show (1 / 0.01 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, log_pow]
  have := log_two_lt_d9; have := log_five_gt_d9; have := log_two_gt_d9; have := log_five_lt_d9
  constructor <;> norm_num <;> linarith

/-- `ln 50`. -/
theorem log_inv_02 : 3.912 < log (1 / 0.02) ∧ log (1 / 0.02) < 3.9121 := by
  rw [show (1 / 0.02 : ℝ) = 2 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  have := log_two_lt_d9; have := log_five_gt_d9; have := log_two_gt_d9; have := log_five_lt_d9
  constructor <;> norm_num <;> linarith

/-- `ln 125`. -/
theorem log_inv_008 : 4.8283 < log (1 / 0.008) ∧ log (1 / 0.008) < 4.8284 := by
  rw [show (1 / 0.008 : ℝ) = 5 ^ 3 by norm_num, log_pow]
  have := log_five_gt_d9; have := log_five_lt_d9
  constructor <;> norm_num <;> linarith

/-- The bracket in terms of `L = ln(1/q)`. -/
theorem bracket_lt {q w L : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hL : L = log (1 / q))
    (hq1 : 5 / 2 * q ≤ 1) :
    bracket w (5 / 2 * q) < (L + 1.281) ^ 2 + (L - 0.9162 + w / 2) ^ 2 + 13.16 := by
  have h1 := log_nine_div hq
  have h2 := log_div_le hq (by linarith : 0 < 1 + w / 2)
  have h3 : 0 ≤ log (9 / (5 / 2 * q)) :=
    log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h4 : 0 ≤ log ((1 + w / 2) / (5 / 2 * q)) :=
    log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h5 := four_pi_sq_div_three_lt
  rw [← hL] at h1 h2
  have h6 := pow_lt_pow_left₀ h1 h3 (n := 2) (by norm_num)
  have h7 := pow_le_pow_left₀ h4 h2 2
  have h8 : (L - 0.9162 + (1 + w / 2 - 1)) ^ 2 = (L - 0.9162 + w / 2) ^ 2 := by ring
  unfold bracket
  linarith

/-- Scalar, constant 1. Left/right at `q = 0.01`: closing width 0.9686 of the target. -/
theorem closing_scalar {q w : ℝ} (hq : 0 < q) (hq' : q ≤ 0.01) (hw : w = q * log (1 / q) ^ 2) :
    w ≤ 1 ∧ 5 / 2 * q < w / 2 ∧
    (1 + w ^ 2 / 90) * (q / 4) * bracket w (5 / 2 * q) < w - 2 * (5 / 2 * q) := by
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / q) := ⟨_, rfl⟩
  have hL0 : 4.6051 ≤ L := by rw [hL]; linarith [log_inv_01.1, log_inv_anti hq hq']
  have hm := mul_log_sq_mono hq hq' (by linarith [log_inv_01.1])
  have hsq : log (1 / 0.01) ^ 2 < 4.6052 ^ 2 :=
    pow_lt_pow_left₀ log_inv_01.2 (by linarith [log_inv_01.1]) (by norm_num)
  rw [← hL] at hw hm
  have hw1 : w ≤ 0.2125 := by rw [hw]; norm_num at hsq hm ⊢; linarith
  have hLL : 4.6051 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL0 2
  have hw0 : 0 < w := by rw [hw]; have : 0 < L := by linarith
                         positivity
  refine ⟨by linarith, by rw [hw]; nlinarith, ?_⟩
  have hb := bracket_lt hq hw0.le hL (by linarith)
  have hb1 : (L - 0.9162 + w / 2) ^ 2 ≤ (L - 0.9162 + 0.2125 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hw2 : 1 + w ^ 2 / 90 ≤ 1.0016 := by nlinarith
  have hB0 : 0 ≤ bracket w (5 / 2 * q) := by unfold bracket; positivity
  have key : 1.0016 / 4 * ((L + 1.281) ^ 2 + (L - 0.9162 + 0.2125 / 2) ^ 2 + 13.16) < L ^ 2 - 5 := by
    nlinarith
  calc (1 + w ^ 2 / 90) * (q / 4) * bracket w (5 / 2 * q)
      ≤ 1.0016 * (q / 4) * bracket w (5 / 2 * q) := by gcongr
    _ = q * (1.0016 / 4 * bracket w (5 / 2 * q)) := by ring
    _ < q * (L ^ 2 - 5) := by
        refine mul_lt_mul_of_pos_left ?_ hq
        linarith
    _ = w - 2 * (5 / 2 * q) := by rw [hw]; ring

/-- Scalar, constant 1.2, up to `q = 0.02`. -/
theorem closing_scalar' {q w : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02)
    (hw : w = 1.2 * (q * log (1 / q) ^ 2)) :
    w ≤ 1 ∧ 5 / 2 * q < w / 2 ∧
    (1 + w ^ 2 / 90) * (q / 4) * bracket w (5 / 2 * q) < w - 2 * (5 / 2 * q) := by
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / q) := ⟨_, rfl⟩
  have hL0 : 3.912 ≤ L := by rw [hL]; linarith [log_inv_02.1, log_inv_anti hq hq']
  have hm := mul_log_sq_mono hq hq' (by linarith [log_inv_02.1])
  have hsq : log (1 / 0.02) ^ 2 < 3.9121 ^ 2 :=
    pow_lt_pow_left₀ log_inv_02.2 (by linarith [log_inv_02.1]) (by norm_num)
  rw [← hL] at hw hm
  have hw1 : w ≤ 0.3674 := by rw [hw]; norm_num at hsq hm ⊢; linarith
  have hLL : 3.912 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL0 2
  have hw0 : 0 < w := by rw [hw]; have : 0 < L := by linarith
                         positivity
  refine ⟨by linarith, by rw [hw]; nlinarith, ?_⟩
  have hb := bracket_lt hq hw0.le hL (by linarith)
  have hb1 : (L - 0.9162 + w / 2) ^ 2 ≤ (L - 0.9162 + 0.3674 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hw2 : 1 + w ^ 2 / 90 ≤ 1.0016 := by nlinarith
  have hB0 : 0 ≤ bracket w (5 / 2 * q) := by unfold bracket; positivity
  have key : 1.0016 / 4 * ((L + 1.281) ^ 2 + (L - 0.9162 + 0.3674 / 2) ^ 2 + 13.16) < 1.2 * L ^ 2 - 5 := by
    nlinarith
  calc (1 + w ^ 2 / 90) * (q / 4) * bracket w (5 / 2 * q)
      ≤ 1.0016 * (q / 4) * bracket w (5 / 2 * q) := by gcongr
    _ = q * (1.0016 / 4 * bracket w (5 / 2 * q)) := by ring
    _ < q * (1.2 * L ^ 2 - 5) := by
        refine mul_lt_mul_of_pos_left ?_ hq
        linarith
    _ = w - 2 * (5 / 2 * q) := by rw [hw]; ring

/-- Light, for a window of width `w` and `δ = 1-ρ`: with `a = 1-w/2`, `β = ρ(1+w/2)`,
`e = a+d`, `f = β-d` one has `e < f`, and the count is violated. -/
def LightClosing (q w δ d : ℝ) : Prop :=
  let a := 1 - w / 2
  let β := (1 - δ) * (1 + w / 2)
  0 < d ∧ d ≤ 1 / 20 ∧ w ≤ 1 ∧ a + d ≤ 1 ∧ a + d < β - d ∧
  q / 4 * (a ^ 2 * (log (9 / d) ^ 2 + 4 * π ^ 2 / 3) + (β - d) ^ 2 * log (β / d) ^ 2)
    < √(a + d) * (β - d - (a + d))

/-- The inequality of `light_poly` for `q` follows from the one for a smaller `q'`. -/
theorem light_poly_mono {L w q q' s c : ℝ} (hqq : q' ≤ q) (hq : q ≤ 0.02) (hL : 1 ≤ L)
    (hw : 0 ≤ w) (hpos : 0 ≤ c * L ^ 2 - 7.5 - 1.25 * w)
    (h : (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16)
      + ((1 + w / 2 - 5 * q') * (L - 0.9162 + (w / 2 - 2.5 * q'))) ^ 2
      < 4 * ((1 - s * w + 1.25 * q') * (c * L ^ 2 - 7.5 - 1.25 * w))) :
    (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16)
      + ((1 + w / 2 - 5 * q) * (L - 0.9162 + (w / 2 - 2.5 * q))) ^ 2
      < 4 * ((1 - s * w + 1.25 * q) * (c * L ^ 2 - 7.5 - 1.25 * w)) := by
  have h1 : 0 ≤ 1 + w / 2 - 5 * q := by linarith
  have h2 : 0 ≤ L - 0.9162 + (w / 2 - 2.5 * q) := by linarith
  have h1' : 0 ≤ 1 + w / 2 - 5 * q' := by linarith
  have h3 : ((1 + w / 2 - 5 * q) * (L - 0.9162 + (w / 2 - 2.5 * q))) ^ 2
      ≤ ((1 + w / 2 - 5 * q') * (L - 0.9162 + (w / 2 - 2.5 * q'))) ^ 2 := by gcongr
  have h4 : (1 - s * w + 1.25 * q') * (c * L ^ 2 - 7.5 - 1.25 * w)
      ≤ (1 - s * w + 1.25 * q) * (c * L ^ 2 - 7.5 - 1.25 * w) := by gcongr
  linarith

/-- The polynomial inequality behind `closing_light`, in `L = ln(1/q)`, `w`, `q`. -/
theorem light_poly {L w q : ℝ} (hL : 4.8283 ≤ L) (hq : 0 ≤ q) (hq1 : 0.008 * (1 - (L - 4.8283)) ≤ q)
    (hq2 : q ≤ 0.02) (hw : w = 1 * (q * L ^ 2)) (hw1 : w ≤ 0.1866) :
    (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16)
      + ((1 + w / 2 - 5 * q) * (L - 0.9162 + (w / 2 - 2.5 * q))) ^ 2
      < 4 * ((1 - 0.2563 * w + 1.25 * q) * (1 * L ^ 2 - 7.5 - 1.25 * w)) := by
  have hLL : 4.8283 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hpos : 0 ≤ 1 * L ^ 2 - 7.5 - 1.25 * w := by linarith
  rcases le_or_gt L (4.8283 + 0.3) with hx | hx
  · obtain ⟨x, rfl⟩ : ∃ x, L = 4.8283 + x := ⟨L - 4.8283, by ring⟩
    obtain ⟨u, hu⟩ : ∃ u, w = 0.1866 - u := ⟨0.1866 - w, by ring⟩
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 0.3 := by linarith
    have hu0 : 0 ≤ u := by linarith
    have hux : u ≤ 0.37 * x + 0.0002 := by
      have : 0.008 * (1 - x) * 4.8283 ^ 2 ≤ q * (4.8283 + x) ^ 2 :=
        mul_le_mul (by linarith) hLL (by norm_num) hq
      linarith
    have hu1 : u ≤ 0.12 := by linarith
    refine light_poly_mono (q' := 0.008 * (1 - x)) (by linarith) hq2 (by linarith) hw0 hpos ?_
    rw [hu]
    have a1 : u ^ 2 ≤ 0.12 * u := by nlinarith
    have a2 : u ^ 2 * x ≤ 0.12 * u * 0.3 := by gcongr
    have a3 : u ^ 2 * x ^ 2 ≤ 0.12 * u * 0.3 ^ 2 := by gcongr
    have a4 : u ^ 4 ≤ (0.12 * u) ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; gcongr
    have a5 : x ^ 3 ≤ 0.09 * x := by
      rw [show x ^ 3 = x ^ 2 * x by ring]; gcongr; nlinarith
    have a6 : x ^ 4 ≤ 0.09 * x * 0.3 := by
      rw [show x ^ 4 = x ^ 3 * x by ring]; gcongr
    have b1 : 0 ≤ u ^ 3 * x := by positivity
    have b2 : 0 ≤ u ^ 3 := by positivity
    have b3 : 0 ≤ u * x ^ 3 := by positivity
    have b4 : 0 ≤ u * x ^ 2 := by positivity
    have b5 : 0 ≤ u * x := by positivity
    have b6 : 0 ≤ x ^ 2 := by positivity
    linarith
  · obtain ⟨x, rfl⟩ : ∃ x, L = 4.8283 + 0.3 + x := ⟨L - 4.8283 - 0.3, by ring⟩
    have hx0 : 0 ≤ x := by linarith
    have hw2 : w ≤ 0.3674 := by linarith
    refine light_poly_mono (q' := 0) hq hq2 (by linarith) hw0 hpos ?_
    have a1 : w ^ 2 ≤ 0.3674 * w := by nlinarith
    have a2 : w ^ 3 ≤ 0.3674 ^ 2 * w := by
      rw [show w ^ 3 = w ^ 2 * w by ring]; gcongr
    have a3 : w ^ 4 ≤ 0.3674 ^ 3 * w := by
      rw [show w ^ 4 = w ^ 3 * w by ring]; gcongr
    have b1 : w * x ≤ 0.3674 * x := by gcongr
    have b2 : w ^ 2 * x ≤ 0.3674 ^ 2 * x := by gcongr
    have b3 : w ^ 3 * x ≤ 0.3674 ^ 3 * x := by gcongr
    have c1 : w * x ^ 2 ≤ 0.3674 * x ^ 2 := by gcongr
    have c2 : w ^ 2 * x ^ 2 ≤ 0.3674 ^ 2 * x ^ 2 := by gcongr
    have c3 : 0 ≤ x ^ 2 := by positivity
    linarith

/-- The polynomial inequality behind `closing_light'`, in `L = ln(1/q)`, `w`, `q`. -/
theorem light_poly' {L w q : ℝ} (hL : 3.912 ≤ L) (hq : 0 ≤ q) (hq1 : 0.02 * (1 - (L - 3.912)) ≤ q)
    (hq2 : q ≤ 0.02) (hw : w = 1.2 * (q * L ^ 2)) (hw1 : w ≤ 0.3674) :
    (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16)
      + ((1 + w / 2 - 5 * q) * (L - 0.9162 + (w / 2 - 2.5 * q))) ^ 2
      < 4 * ((1 - 0.2629 * w + 1.25 * q) * (1.2 * L ^ 2 - 7.5 - 1.25 * w)) := by
  have hLL : 3.912 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hpos : 0 ≤ 1.2 * L ^ 2 - 7.5 - 1.25 * w := by linarith
  rcases le_or_gt L (3.912 + 0.3) with hx | hx
  · obtain ⟨x, rfl⟩ : ∃ x, L = 3.912 + x := ⟨L - 3.912, by ring⟩
    obtain ⟨u, hu⟩ : ∃ u, w = 0.3674 - u := ⟨0.3674 - w, by ring⟩
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 0.3 := by linarith
    have hu0 : 0 ≤ u := by linarith
    have hux : u ≤ 0.37 * x + 0.0002 := by
      have : 0.02 * (1 - x) * 3.912 ^ 2 ≤ q * (3.912 + x) ^ 2 :=
        mul_le_mul (by linarith) hLL (by norm_num) hq
      linarith
    have hu1 : u ≤ 0.12 := by linarith
    refine light_poly_mono (q' := 0.02 * (1 - x)) (by linarith) hq2 (by linarith) hw0 hpos ?_
    rw [hu]
    have a1 : u ^ 2 ≤ 0.12 * u := by nlinarith
    have a2 : u ^ 2 * x ≤ 0.12 * u * 0.3 := by gcongr
    have a3 : u ^ 2 * x ^ 2 ≤ 0.12 * u * 0.3 ^ 2 := by gcongr
    have a4 : u ^ 4 ≤ (0.12 * u) ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; gcongr
    have a5 : x ^ 3 ≤ 0.09 * x := by
      rw [show x ^ 3 = x ^ 2 * x by ring]; gcongr; nlinarith
    have a6 : x ^ 4 ≤ 0.09 * x * 0.3 := by
      rw [show x ^ 4 = x ^ 3 * x by ring]; gcongr
    have b1 : 0 ≤ u ^ 3 * x := by positivity
    have b2 : 0 ≤ u ^ 3 := by positivity
    have b3 : 0 ≤ u * x ^ 3 := by positivity
    have b4 : 0 ≤ u * x ^ 2 := by positivity
    have b5 : 0 ≤ u * x := by positivity
    have b6 : 0 ≤ x ^ 2 := by positivity
    linarith
  · obtain ⟨x, rfl⟩ : ∃ x, L = 3.912 + 0.3 + x := ⟨L - 3.912 - 0.3, by ring⟩
    have hx0 : 0 ≤ x := by linarith
    have hw2 : w ≤ 0.3674 := by linarith
    refine light_poly_mono (q' := 0) hq hq2 (by linarith) hw0 hpos ?_
    have a1 : w ^ 2 ≤ 0.3674 * w := by nlinarith
    have a2 : w ^ 3 ≤ 0.3674 ^ 2 * w := by
      rw [show w ^ 3 = w ^ 2 * w by ring]; gcongr
    have a3 : w ^ 4 ≤ 0.3674 ^ 3 * w := by
      rw [show w ^ 4 = w ^ 3 * w by ring]; gcongr
    have b1 : w * x ≤ 0.3674 * x := by gcongr
    have b2 : w ^ 2 * x ≤ 0.3674 ^ 2 * x := by gcongr
    have b3 : w ^ 3 * x ≤ 0.3674 ^ 3 * x := by gcongr
    have c1 : w * x ^ 2 ≤ 0.3674 * x ^ 2 := by gcongr
    have c2 : w ^ 2 * x ^ 2 ≤ 0.3674 ^ 2 * x ^ 2 := by gcongr
    have c3 : 0 ≤ x ^ 2 := by positivity
    linarith

/-- Change of the second logarithmic term with `δ`. -/
theorem second_log_sq {r L f l y : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 0.06) (hL : 3.9 ≤ L)
    (hf1 : f ≤ 1.2) (hl : 0 ≤ l) (hl1 : l ≤ L - 0.7) (hy : 0 ≤ y) (h : y ≤ (f + r) * (l + r)) :
    y ^ 2 ≤ (f * l) ^ 2 + 3 * r * L ^ 2 := by
  have h2 : (f + r) * (l + r) ≤ f * l + r * (L + 0.6) := by
    have : r * (l + f + r) ≤ r * (L + 0.6) := mul_le_mul_of_nonneg_left (by linarith) hr
    linarith
  have h4 := pow_le_pow_left₀ hy (h.trans h2) 2
  have h5 : f * l ≤ 1.2 * (L - 0.7) := mul_le_mul hf1 hl1 hl (by norm_num)
  have h7 : f * l * (L + 0.6) ≤ 1.2 * (L - 0.7) * (L + 0.6) := by gcongr
  have h8 : r * (L + 0.6) ^ 2 ≤ 0.06 * (L + 0.6) ^ 2 := by gcongr
  have h6 : 2 * (f * l) * (L + 0.6) + r * (L + 0.6) ^ 2 ≤ 3 * L ^ 2 := by nlinarith
  calc _ ≤ (f * l + r * (L + 0.6)) ^ 2 := h4
    _ = (f * l) ^ 2 + r * (2 * (f * l) * (L + 0.6) + r * (L + 0.6) ^ 2) := by ring
    _ ≤ (f * l) ^ 2 + r * (3 * L ^ 2) := by gcongr
    _ = _ := by ring

/-- Reduction of `LightClosing` to an inequality in `L`, `w`, `q`; the worst case is `δ = 5q/2`. -/
theorem lightClosing_of {q w δ L c s W : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 2.5 * q) (hL : L = log (1 / q)) (hL0 : 3.9 ≤ L) (hc : 1 ≤ c)
    (hw : w = c * (q * L ^ 2)) (hw1 : w ≤ W) (hW : W ≤ 0.3674) (hs : 1 / 4 ≤ s) (hs' : s ≤ 0.27)
    (hsW : s ^ 2 * W ≤ 2 * s - 1 / 2)
    (key : (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16)
      + ((1 + w / 2 - 5 * q) * (L - 0.9162 + (w / 2 - 2.5 * q))) ^ 2
      < 4 * ((1 - s * w + 1.25 * q) * (c * L ^ 2 - 7.5 - 1.25 * w))) :
    LightClosing q w δ (5 / 2 * q) := by
  have hLL : 15.21 ≤ L ^ 2 := by nlinarith
  have hqL0 : 15.21 * q ≤ q * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLL hq.le
    linarith
  have hqLw : q * L ^ 2 ≤ w := by
    rw [hw]; exact le_mul_of_one_le_left (by positivity) hc
  have hwq : 15.21 * q ≤ w := hqL0.trans hqLw
  have hw0 : 0 < w := by linarith
  have hqL : q * L ^ 2 ≤ 0.3674 := by linarith
  have hδw : δ * w ≤ 2.5 * q * w := by gcongr
  have hqw : q * w ≤ q * 0.3674 := by gcongr; linarith
  have hδw0 : 0 ≤ δ * w := by positivity
  -- lower bound of the square root
  have hroot : 1 - s * w + 1.25 * q ≤ √(1 - w / 2 + 5 / 2 * q) := by
    apply le_sqrt_of_sq_le
    have h1 : 0 ≤ s * w - 1.25 * q := by
      have := mul_le_mul_of_nonneg_right hs hw0.le
      linarith
    have h2 : (s * w - 1.25 * q) ^ 2 ≤ (s * w) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
    have h3 : (s * w) ^ 2 ≤ (2 * s - 1 / 2) * w := by
      calc (s * w) ^ 2 = s ^ 2 * w * w := by ring
        _ ≤ s ^ 2 * W * w := by gcongr
        _ ≤ _ := by gcongr
    have h4 : (1 - s * w + 1.25 * q) ^ 2
        = 1 - 2 * (s * w - 1.25 * q) + (s * w - 1.25 * q) ^ 2 := by ring
    linarith
  have hsw : s * w ≤ 0.27 * 0.3674 := mul_le_mul hs' (hw1.trans hW) hw0.le (by norm_num)
  have hs0 : 0.9 ≤ 1 - s * w + 1.25 * q := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 - s * w + 1.25 * q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 - δ) * (1 + w / 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (2.5 * q - δ) * (1 + w / 2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg (by linarith) (by linarith)
  have hβ1 : β = 1 + w / 2 - 2.5 * q - 1.25 * (q * w) + r := by rw [hβ, hr]; ring
  have hβ2 : β ≤ 1 + w / 2 := by
    rw [hβ]; exact mul_le_of_le_one_left (by linarith) (by linarith)
  have hqw0 : 0 < q * w := by positivity
  have hβ0 : 0.9 ≤ β := by linarith
  -- the second logarithm
  have hl := log_div_le hq (by linarith : 0 < β)
  rw [← hL] at hl
  have hl0 : 0 ≤ log (β / (5 / 2 * q)) :=
    log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, f₀ = 1 + w / 2 - 5 * q := ⟨_, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = L - 0.9162 + (w / 2 - 2.5 * q) := ⟨_, rfl⟩
  have hf₀' : 0 < f₀ ∧ f₀ ≤ 1.2 := by constructor <;> linarith
  have hr1 : r ≤ 0.06 := by
    rw [hr]
    calc _ ≤ (0.05 : ℝ) * 1.2 := by
          apply mul_le_mul <;> linarith
      _ = 0.06 := by norm_num
  have hl₀' : 0 < l₀ ∧ l₀ ≤ L - 0.7 := by constructor <;> linarith
  have hsecond : ((β - 5 / 2 * q) * log (β / (5 / 2 * q))) ^ 2 ≤ (f₀ * l₀) ^ 2 + 3 * r * L ^ 2 := by
    refine second_log_sq hr0 hr1 (by linarith) hf₀'.2 hl₀'.1.le hl₀'.2
      (mul_nonneg (by linarith) hl0) ?_
    exact mul_le_mul (by linarith) (by linarith) hl0 (by linarith)
  -- the first logarithm
  have hn := log_nine_div hq
  rw [← hL] at hn
  have hn0 : 0 ≤ log (9 / (5 / 2 * q)) :=
    log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hn1 := pow_le_pow_left₀ hn0 hn.le 2
  have hpi := four_pi_sq_div_three_lt
  have hfirst : (1 - w / 2) ^ 2 * (log (9 / (5 / 2 * q)) ^ 2 + 4 * π ^ 2 / 3)
      ≤ (1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16) := by gcongr
  -- the width that is left
  have hwidth : β - 5 / 2 * q - (1 - w / 2 + 5 / 2 * q)
      = q * (c * L ^ 2 - 7.5 - 1.25 * w) + r := by rw [hβ1, hw]; ring
  have hpos : 0 < c * L ^ 2 - 7.5 - 1.25 * w := by
    have : L ^ 2 ≤ c * L ^ 2 := le_mul_of_one_le_left (by positivity) hc
    linarith
  have hwpos : 0 < q * (c * L ^ 2 - 7.5 - 1.25 * w) := mul_pos hq hpos
  unfold LightClosing
  simp only [← hβ]
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [hwidth]
  rw [← hf₀, ← hl₀, ← hσ] at key
  rw [← hσ] at hroot hs0
  calc q / 4 * ((1 - w / 2) ^ 2 * (log (9 / (5 / 2 * q)) ^ 2 + 4 * π ^ 2 / 3)
        + (β - 5 / 2 * q) ^ 2 * log (β / (5 / 2 * q)) ^ 2)
      ≤ q / 4 * ((1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16) + ((f₀ * l₀) ^ 2 + 3 * r * L ^ 2)) := by
        rw [← mul_pow]; gcongr
    _ = q / 4 * ((1 - w / 2) ^ 2 * ((L + 1.281) ^ 2 + 13.16) + (f₀ * l₀) ^ 2)
        + 3 / 4 * r * (q * L ^ 2) := by ring
    _ < q / 4 * (4 * (σ * (c * L ^ 2 - 7.5 - 1.25 * w))) + σ * r := by
        refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left key (by positivity)) ?_
        rw [mul_comm σ r, mul_comm (3 / 4) r, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hr0
    _ = σ * (q * (c * L ^ 2 - 7.5 - 1.25 * w) + r) := by ring
    _ ≤ _ := by gcongr

/-- Light, constant 1, `q ≤ 0.008`. -/
theorem closing_light {q w δ : ℝ} (hq : 0 < q) (hq' : q ≤ 0.008) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2.5 * q)
    (hw : w = q * log (1 / q) ^ 2) : LightClosing q w δ (5 / 2 * q) := by
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / q) := ⟨_, rfl⟩
  have hL0 : 4.8283 ≤ L := by rw [hL]; linarith [log_inv_008.1, log_inv_anti hq hq']
  have hm := mul_log_sq_mono hq hq' (by linarith [log_inv_008.1])
  have hsq : log (1 / 0.008) ^ 2 < 4.8284 ^ 2 :=
    pow_lt_pow_left₀ log_inv_008.2 (by linarith [log_inv_008.1]) (by norm_num)
  have hq1 : 0.008 * (1 - (L - 4.8283)) ≤ q := by
    have h1 := add_one_le_exp (log (1 / 0.008) - L)
    rw [exp_sub, exp_log (by norm_num), hL, exp_log (by positivity), ← hL] at h1
    have h2 : 1 / 0.008 / (1 / q) = q / 0.008 := by field_simp
    rw [h2, le_div_iff₀ (by norm_num)] at h1
    linarith [log_inv_008.1]
  rw [← hL] at hw hm
  have hw' : w = 1 * (q * L ^ 2) := by rw [hw]; ring
  have hw1 : w ≤ 0.1866 := by rw [hw]; norm_num at hsq hm ⊢; linarith
  exact lightClosing_of hq (by linarith) hδ hδ' hL (by linarith) (by norm_num) hw' hw1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (light_poly hL0 hq.le hq1 (by linarith) hw' hw1)

/-- Light, constant 1.2, `q ≤ 0.02`. -/
theorem closing_light' {q w δ : ℝ} (hq : 0 < q) (hq' : q ≤ 0.02) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2.5 * q)
    (hw : w = 1.2 * (q * log (1 / q) ^ 2)) : LightClosing q w δ (5 / 2 * q) := by
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / q) := ⟨_, rfl⟩
  have hL0 : 3.912 ≤ L := by rw [hL]; linarith [log_inv_02.1, log_inv_anti hq hq']
  have hm := mul_log_sq_mono hq hq' (by linarith [log_inv_02.1])
  have hsq : log (1 / 0.02) ^ 2 < 3.9121 ^ 2 :=
    pow_lt_pow_left₀ log_inv_02.2 (by linarith [log_inv_02.1]) (by norm_num)
  have hq1 : 0.02 * (1 - (L - 3.912)) ≤ q := by
    have h1 := add_one_le_exp (log (1 / 0.02) - L)
    rw [exp_sub, exp_log (by norm_num), hL, exp_log (by positivity), ← hL] at h1
    have h2 : 1 / 0.02 / (1 / q) = q / 0.02 := by field_simp
    rw [h2, le_div_iff₀ (by norm_num)] at h1
    linarith [log_inv_02.1]
  rw [← hL] at hw hm
  have hw' : w = 1.2 * (q * L ^ 2) := by rw [hw]
  have hw1 : w ≤ 0.3674 := by rw [hw]; norm_num at hsq hm ⊢; linarith
  exact lightClosing_of hq (by linarith) hδ hδ' hL (by linarith) (by norm_num) hw' hw1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (light_poly' hL0 hq.le hq1 (by linarith) hw' hw1)

end GapBound
