import GapBound.Defs

/-!
# The integrals: bounds of `I_in`, `I_out`, `C`, and of `N₀(f) - N₀(e)`
-/

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

namespace GapBound

/-- Fundamental theorem of calculus for a nonnegative derivative, in `ℝ≥0∞`. -/
private theorem lintegral_deriv_eq {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hc : ContinuousOn F (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x) (h0 : ∀ x ∈ Ioo p q, 0 ≤ F' x) :
    ∫⁻ x in Ioo p q, ENNReal.ofReal (F' x) = ENNReal.ofReal (F q - F p) := by
  have hi : IntegrableOn F' (Ioc p q) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hi' : IntegrableOn F' (Ioo p q) := hi.mono_set Ioo_subset_Ioc_self
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).2 hi),
    intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hi'
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h0))]

private theorem measurableSet_strip (G : ℝ) : MeasurableSet (strip G) := by
  unfold strip
  have h1 : Measurable fun x : ℝ × ℝ => √x.1 := measurable_fst.sqrt
  have h2 : Measurable fun x : ℝ × ℝ => √x.2 := measurable_snd.sqrt
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le (continuous_abs.measurable.comp (h1.sub h2)) measurable_const).inter
        (measurableSet_le measurable_const (h1.add h2))))

/-- `I_in ≤ ln²(b/(b-f))`. -/
theorem Iin_le {b f : ℝ} (hf : 0 ≤ f) (hfb : f < b) (G : ℝ) :
    Iin b f G ≤ ENNReal.ofReal (log (b / (b - f)) ^ 2) := by
  have hb : 0 < b := hf.trans_lt hfb
  have h1 : ∫⁻ u in Ico 0 f, ENNReal.ofReal (1 / (b - u)) = ENNReal.ofReal (log (b / (b - f))) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    rw [lintegral_deriv_eq (F := fun u => -log (b - u)) hf]
    · congr 1
      rw [log_div hb.ne' (by linarith)]; simp; ring
    · refine ContinuousOn.neg (ContinuousOn.log (by fun_prop) ?_)
      intro x hx; have := hx.2; linarith
    · intro x hx
      have : b - x ≠ 0 := by have := hx.2; linarith
      have h : HasDerivAt (fun u => -log (b - u)) (-(-1 / (b - x))) x :=
        (((hasDerivAt_id x).const_sub b).log this).neg
      rwa [neg_div, neg_neg] at h
    · intro x hx
      have : 0 < b - x := by have := hx.2; linarith
      positivity
  have hsub : strip G ∩ {x | x.1 < f ∧ x.2 < f} ⊆ Ico 0 f ×ˢ Ico 0 f := by
    rintro x ⟨⟨h1, h2, _⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  unfold Iin
  calc _ ≤ ∫⁻ x in Ico 0 f ×ˢ Ico 0 f, ENNReal.ofReal (1 / ((b - x.1) * (b - x.2))) :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in Ico 0 f ×ˢ Ico 0 f, ENNReal.ofReal (1 / (b - x.1)) * ENNReal.ofReal (1 / (b - x.2)) := by
        refine setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) ?_
        rintro x ⟨hx, _⟩
        have : 0 < b - x.1 := by have := hx.2; linarith
        simp only
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [one_div_mul_one_div]
    _ = ENNReal.ofReal (log (b / (b - f)) ^ 2) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_mul (f := fun u : ℝ => ENNReal.ofReal (1 / (b - u)))
            (g := fun u : ℝ => ENNReal.ofReal (1 / (b - u))), h1,
          ← ENNReal.ofReal_mul, sq]
        · exact log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
        · exact (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (1 / (b - u))).aemeasurable
        · exact (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (1 / (b - u))).aemeasurable

/-- `y/(y²-a)^{1/2}` does not increase with `y` for `a ≥ 0`. -/
theorem div_sqrt_antitone {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x) (hxa : a < x ^ 2)
    (hxy : x ≤ y) : y / √(y ^ 2 - a) ≤ x / √(x ^ 2 - a) := by
  have hxy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
  have h1 : 0 < x ^ 2 - a := by linarith
  have h2 : 0 < y ^ 2 - a := by linarith
  rw [div_le_div_iff₀ (sqrt_pos.2 h2) (sqrt_pos.2 h1)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt h1.le, sq_sqrt h2.le]
  nlinarith

/-- `X(s) = R'/R` with `R = (s²-a)^{1/2}`, `R' = ((s-G)²-a)^{1/2}`. -/
def Xratio (a G s : ℝ) : ℝ := √((s - G) ^ 2 - a) / √(s ^ 2 - a)

/-- `dR/R ≤ dX/(1-X)` along `s`; `dR/ds = s/R`, so `(dR/ds)/R = s/(s²-a)`. -/
theorem dR_le_dX {a G s : ℝ} (ha : 0 ≤ a) (hG : 0 < G) (hs : G < s) (hsa : a < (s - G) ^ 2) :
    0 < Xratio a G s ∧ Xratio a G s < 1 ∧
    ∃ X' : ℝ, HasDerivAt (Xratio a G) X' s ∧ s / (s ^ 2 - a) ≤ X' / (1 - Xratio a G s) := by
  have h1 : 0 < (s - G) ^ 2 - a := by linarith
  have hlt : (s - G) ^ 2 < s ^ 2 := by nlinarith
  have h2 : 0 < s ^ 2 - a := by linarith
  have hX1 : Xratio a G s < 1 := by
    unfold Xratio
    rw [div_lt_one (sqrt_pos.2 h2)]
    exact sqrt_lt_sqrt h1.le (by linarith)
  refine ⟨by unfold Xratio; positivity, hX1, ?_⟩
  have d1 : HasDerivAt (fun s => (s - G) ^ 2 - a) (2 * (s - G)) s := by
    simpa using (((hasDerivAt_id s).sub_const G).pow 2).sub_const a
  have d2 : HasDerivAt (fun s => s ^ 2 - a) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).sub_const a
  refine ⟨_, (d1.sqrt h1.ne').div (d2.sqrt h2.ne') (sqrt_pos.2 h2).ne', ?_⟩
  have key := div_sqrt_antitone ha (sub_pos.2 hs) hsa (by linarith : s - G ≤ s)
  rw [le_div_iff₀ (by linarith)]
  unfold Xratio
  set R := √(s ^ 2 - a) with hR
  set R' := √((s - G) ^ 2 - a) with hR'
  have hRp : 0 < R := sqrt_pos.2 h2
  have hRp' : 0 < R' := sqrt_pos.2 h1
  have e : s ^ 2 - a = R ^ 2 := (sq_sqrt h2.le).symm
  rw [e]
  have : (2 * (s - G) / (2 * R') * R - R' * (2 * s / (2 * R))) / R ^ 2 - s / R ^ 2 * (1 - R' / R)
      = ((s - G) / R' - s / R) / R := by
    field_simp; ring
  have h3 : 0 ≤ ((s - G) / R' - s / R) / R := div_nonneg (by linarith) hRp.le
  linarith

private theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]; norm_num

private theorem Dfac_eq {e f : ℝ} (he : 0 ≤ e) (hef : e < f) :
    Dfac e f = 2 * (√f ^ 2 + √f * √e + √e ^ 2) / (3 * (√f + √e)) := by
  have h1 : √e < √f := sqrt_lt_sqrt he hef
  have h0 := sqrt_nonneg e
  unfold Dfac
  rw [rpow_three_halves he, rpow_three_halves (he.trans hef.le)]
  have hf : f - e = (√f - √e) * (√f + √e) := by
    ring_nf; rw [sq_sqrt he, sq_sqrt (he.trans hef.le)]
  rw [hf]
  have h2 : √f - √e ≠ 0 := by linarith
  have h3 : √f + √e ≠ 0 := by linarith
  field_simp; ring

/-- `𝒟 ≥ 1/(1+g²/90)` for the symmetric choice `e = 1-y`, `f = 1+y`, `0 < y ≤ g/2 ≤ 1/2`. -/
theorem Dfac_ge {g y : ℝ} (hg : g ≤ 1) (hy : 0 < y) (hyg : y ≤ g / 2) :
    1 / (1 + g ^ 2 / 90) ≤ Dfac (1 - y) (1 + y) := by
  have hy2 : y ≤ 1 / 2 := by linarith
  rw [Dfac_eq (by linarith) (by linarith)]
  have hr : √(1 - y) ^ 2 = 1 - y := sq_sqrt (by linarith)
  have hp : √(1 + y) ^ 2 = 1 + y := sq_sqrt (by linarith)
  have hr0 : 0 < √(1 - y) := sqrt_pos.2 (by linarith)
  have hp0 : 0 < √(1 + y) := sqrt_pos.2 (by linarith)
  set r := √(1 - y)
  set p := √(1 + y)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = p + r := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hm : p * r = σ ^ 2 / 2 - 1 := by rw [hσ]; nlinarith
  have hm2 : (σ ^ 2 / 2 - 1) ^ 2 = 1 - y ^ 2 := by rw [← hm, mul_pow, hr, hp]; ring
  have hmpos : 0 < σ ^ 2 / 2 - 1 := by rw [← hm]; positivity
  have hmlo : 0.866 ≤ σ ^ 2 / 2 - 1 := by nlinarith
  have hσlo : 1.9318 ≤ σ := by nlinarith
  have hσhi : σ ≤ 2 := by
    have : σ ^ 2 / 2 - 1 ≤ 1 := by nlinarith
    nlinarith
  have hQ : 0 ≤ 45 - 45 * σ + 2 * σ ^ 2 + σ ^ 3 + σ ^ 4 + σ ^ 5 / 2 := by
    obtain ⟨t, ht⟩ : ∃ t, σ = 1.9318 + t := ⟨σ - 1.9318, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    rw [ht]; ring_nf; nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3, pow_nonneg ht0 4, pow_nonneg ht0 5]
  have hP : 0 ≤ 90 - 135 * σ + 49 * σ ^ 2 + σ ^ 4 - σ ^ 6 / 2 := by
    have := mul_nonneg (sub_nonneg.2 hσhi) hQ
    nlinarith
  rw [← hσ, hm, hr, hp]
  calc 1 / (1 + g ^ 2 / 90) ≤ 1 / (1 + 2 * y ^ 2 / 45) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ _ := by
        have : y ^ 2 = 1 - (σ ^ 2 / 2 - 1) ^ 2 := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity), this]
        nlinarith

private theorem N0_sub_eq {e f : ℝ} (hef : e < f) : N0 f - N0 e = (f - e) * Dfac e f / (4 * π ^ 2) := by
  have : f - e ≠ 0 := by linarith
  unfold N0 Dfac
  field_simp; ring

/-- `N₀(f)-N₀(e) ≥ (g-2d)/(4π²(1+g²/90))` with `e = 1-g/2+d`, `f = 1+g/2-d`. -/
theorem N0_diff_ge {g d : ℝ} (hg : g ≤ 1) (hd : 0 < d) (hdg : d < g / 2) :
    (g - 2 * d) / (4 * π ^ 2 * (1 + g ^ 2 / 90)) ≤ N0 (1 + g / 2 - d) - N0 (1 - g / 2 + d) := by
  have h := Dfac_ge (y := g / 2 - d) hg (by linarith) (by linarith)
  rw [N0_sub_eq (by linarith), show 1 - g / 2 + d = 1 - (g / 2 - d) by ring,
    show 1 + g / 2 - d = 1 + (g / 2 - d) by ring,
    show 1 + (g / 2 - d) - (1 - (g / 2 - d)) = g - 2 * d by ring]
  calc _ = (g - 2 * d) * (1 / (1 + g ^ 2 / 90)) / (4 * π ^ 2) := by field_simp
    _ ≤ _ := by
      have : 0 ≤ g - 2 * d := by linarith
      gcongr

/-- For light, where `e` and `f` are not symmetric: `𝒟 ≥ √e`. -/
theorem Dfac_ge_sqrt {e f : ℝ} (he : 0 ≤ e) (hef : e < f) : √e ≤ Dfac e f := by
  rw [Dfac_eq he hef]
  have h1 : √e < √f := sqrt_lt_sqrt he hef
  have h0 := sqrt_nonneg e
  rw [le_div_iff₀ (by linarith)]
  nlinarith

private theorem cosSqUV_le_one {G : ℝ} (hG : 0 ≤ G) {x : ℝ × ℝ} (hx : x ∈ strip G) : cosSqUV G x ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold cosSqUV
  refine div_le_one_of_le₀ ?_ (by positivity)
  have e1 := sq_sqrt h1
  have e2 := sq_sqrt h2
  have p1 := sqrt_nonneg x.1
  have p2 := sqrt_nonneg x.2
  have h5 := abs_le.1 h3
  have h6 : (√x.1 - √x.2) ^ 2 ≤ G ^ 2 := by nlinarith
  have h7 : G ^ 2 ≤ (√x.1 + √x.2) ^ 2 := by nlinarith
  rw [show 4 * x.1 * x.2 = (2 * √x.1 * √x.2) ^ 2 by rw [mul_pow, mul_pow, e1, e2]; ring]
  exact sq_le_sq' (by nlinarith) (by nlinarith)

private theorem cosSqUV_nonneg (G : ℝ) {x : ℝ × ℝ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) : 0 ≤ cosSqUV G x := by
  unfold cosSqUV; positivity

private theorem strip_nonneg {G : ℝ} {x : ℝ × ℝ} (hx : x ∈ strip G) : 0 ≤ G :=
  (abs_nonneg _).trans hx.2.2.1

private theorem measurableSet_out (e G : ℝ) : MeasurableSet (strip G ∩ {x | e ≤ x.1 ∧ e ≤ x.2}) :=
  (measurableSet_strip G).inter ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd))

private theorem measurableSet_in (f G : ℝ) : MeasurableSet (strip G ∩ {x | x.1 < f ∧ x.2 < f}) :=
  (measurableSet_strip G).inter ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_const))

/-- For light: `1 + cos²θ ≤ 2`. -/
theorem IoutE_le {a e : ℝ} (_ha : 0 ≤ a) (hae : a < e) (G : ℝ) : IoutE a e G ≤ 2 * Iout a e G := by
  unfold IoutE Iout
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' (measurableSet_out e G) ?_
  rintro x ⟨hx, h1, h2⟩
  have hc := cosSqUV_le_one (strip_nonneg hx) hx
  have h1' : 0 < x.1 - a := by linarith
  have h2' : 0 < x.2 - a := by linarith
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div]
  gcongr
  linarith

/-- For light: `p² p'² (1+cos²θ) ≤ 2 f²`. -/
theorem IinH_le {β f : ℝ} (hf : 0 ≤ f) (hfβ : f < β) (G : ℝ) :
    IinH β f G ≤ ENNReal.ofReal (2 * f ^ 2) * Iin β f G := by
  unfold IinH Iin
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_in f G) ?_
  rintro x ⟨hx, h1, h2⟩
  have hc := cosSqUV_le_one (strip_nonneg hx) hx
  have h1' : 0 < β - x.1 := by linarith
  have h2' : 0 < β - x.2 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div]
  have h3 : x.1 * x.2 ≤ f ^ 2 := by
    rw [sq]; exact mul_le_mul h1.le h2.le hx.2.1 hf
  have h4 : 0 ≤ x.1 * x.2 := mul_nonneg hx.1 hx.2.1
  have h5 := cosSqUV_nonneg G hx.1 hx.2.1
  have h6 : x.1 * x.2 * (1 + cosSqUV G x) ≤ 2 * f ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right h6 (by positivity)

/-- `∫₀¹ Xⁿ ln(1/X) dX = 1/(n+1)²`. -/
private theorem lintegral_pow_mul_log (n : ℕ) :
    ∫⁻ X in Ioo (0 : ℝ) 1, ENNReal.ofReal (X ^ n * log (1 / X))
      = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [lintegral_deriv_eq
    (F := fun X => -(X ^ n * (X * log X)) / (n + 1) + X ^ (n + 1) / ((n : ℝ) + 1) ^ 2) zero_le_one]
  · simp
  · have := continuous_mul_log
    exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun X : ℝ => X ^ (n + 1) * log X)
        (((n + 1 : ℕ) : ℝ) * x ^ n * log x + x ^ (n + 1) * x⁻¹) x := by
      exact (hasDerivAt_pow (n + 1) x).mul (hasDerivAt_log hx0)
    have h2 : HasDerivAt (fun X : ℝ => X ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have h3 := (h1.neg.div_const ((n : ℝ) + 1)).add (h2.div_const (((n : ℝ) + 1) ^ 2))
    have e1 : (fun X : ℝ => -(X ^ n * (X * log X)) / ((n : ℝ) + 1) + X ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
        = fun X : ℝ => -(X ^ (n + 1) * log X) / ((n : ℝ) + 1) + X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      funext X; ring
    rw [e1]
    refine h3.congr_deriv ?_
    rw [one_div, log_inv]
    push_cast
    field_simp
    ring
  · intro x hx
    have : 0 ≤ log (1 / x) := log_nonneg (by rw [le_div_iff₀ hx.1]; linarith [hx.2])
    have := hx.1.le
    positivity

/-- `8 ∫₀¹ ln(1/X)/(1-X) dX = 4π²/3`. -/
theorem lintegral_log_div :
    ∫⁻ X in Ioo (0 : ℝ) 1, ENNReal.ofReal (8 * (log (1 / X) / (1 - X)))
      = ENNReal.ofReal (4 * π ^ 2 / 3) := by
  have hs : HasSum (fun n : ℕ => 8 * (1 / ((n : ℝ) + 1) ^ 2)) (4 * π ^ 2 / 3) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left 8
    simp only [Nat.cast_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton] at h
    convert h using 1
    norm_num; ring
  calc _ = ∫⁻ X in Ioo (0 : ℝ) 1, ∑' n : ℕ,
        ENNReal.ofReal 8 * ENNReal.ofReal (X ^ n * log (1 / X)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo ?_
        intro x hx
        have hl : 0 ≤ log (1 / x) := log_nonneg (by rw [le_div_iff₀ hx.1]; linarith [hx.2])
        have hg := ((hasSum_geometric_of_lt_one hx.1.le hx.2).mul_right (log (1 / x))).mul_left 8
        have h0 : ∀ n : ℕ, 0 ≤ 8 * (x ^ n * log (1 / x)) := fun n => by
          have := hx.1.le
          positivity
        simp only [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 hg.summable, hg.tsum_eq]
        congr 1; ring
    _ = ∑' n : ℕ, ENNReal.ofReal (8 * (1 / ((n : ℝ) + 1) ^ 2)) := by
        rw [lintegral_tsum]
        · congr 1; funext n
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pow_mul_log,
            ← ENNReal.ofReal_mul (by norm_num)]
        · intro n
          exact (by fun_prop : Measurable fun X : ℝ =>
            ENNReal.ofReal 8 * ENNReal.ofReal (X ^ n * log (1 / X))).aemeasurable
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]

/-- The remainder `C ≤ 4π²/3`; `dh(s) = 2s/(s²-a) ds`,
`h(s) - h(s-G) = ln[(s²-a)/((s-G)²-a)]`. -/
theorem C_le {a e G : ℝ} (ha : 0 ≤ a) (hae : a < e) (hG : 0 < G) :
    ∫⁻ s in Ioi (√e + G), ENNReal.ofReal
        (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / ((s - G) ^ 2 - a)))
      ≤ ENNReal.ofReal (4 * π ^ 2 / 3) := by
  have he0 : 0 ≤ e := ha.trans hae.le
  have hsqe := sqrt_nonneg e
  have hS : ∀ s ∈ Ioi (√e + G), G < s ∧ a < (s - G) ^ 2 := by
    intro s hs
    have hs' : √e + G < s := hs
    have h1 := sq_sqrt he0
    exact ⟨by linarith, by nlinarith⟩
  have hd : ∀ s ∈ Ioi (√e + G), 0 < Xratio a G s ∧ Xratio a G s < 1 ∧
      HasDerivAt (Xratio a G) (deriv (Xratio a G) s) s ∧
      s / (s ^ 2 - a) ≤ deriv (Xratio a G) s / (1 - Xratio a G s) := by
    intro s hs
    obtain ⟨h0, h1, X', h2, h3⟩ := dR_le_dX ha hG (hS s hs).1 (hS s hs).2
    rw [h2.deriv]; exact ⟨h0, h1, h2, h3⟩
  have hpos : ∀ s ∈ Ioi (√e + G), 0 < s ∧ 0 < s ^ 2 - a ∧ 0 < (s - G) ^ 2 - a := by
    intro s hs
    obtain ⟨h1, h2⟩ := hS s hs
    exact ⟨by linarith, by nlinarith, by linarith⟩
  have hdpos : ∀ s ∈ Ioi (√e + G), 0 < deriv (Xratio a G) s := by
    intro s hs
    obtain ⟨h0, h1, _, h3⟩ := hd s hs
    obtain ⟨p1, p2, _⟩ := hpos s hs
    have h4 : 0 < deriv (Xratio a G) s / (1 - Xratio a G s) := (div_pos p1 p2).trans_le h3
    exact (div_pos_iff_of_pos_right (by linarith)).1 h4
  have hinj : InjOn (Xratio a G) (Ioi (√e + G)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_).injOn
    · exact fun s hs => (hd s hs).2.2.1.continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact hdpos
  calc _ ≤ ∫⁻ s in Ioi (√e + G), ENNReal.ofReal |deriv (Xratio a G) s| *
        ENNReal.ofReal (8 * (log (1 / Xratio a G s) / (1 - Xratio a G s))) := by
        refine setLIntegral_mono' measurableSet_Ioi ?_
        intro s hs
        obtain ⟨h0, h1, _, h3⟩ := hd s hs
        obtain ⟨p1, p2, p3⟩ := hpos s hs
        have hD := hdpos s hs
        rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hD]
        refine ENNReal.ofReal_le_ofReal ?_
        have hl : log ((s ^ 2 - a) / ((s - G) ^ 2 - a)) = 2 * log (1 / Xratio a G s) := by
          unfold Xratio
          rw [one_div_div, ← sqrt_div p2.le, log_sqrt (by positivity)]; ring
        have hl0 : 0 ≤ log (1 / Xratio a G s) :=
          log_nonneg (by rw [le_div_iff₀ h0]; linarith)
        rw [hl]
        calc _ = 8 * log (1 / Xratio a G s) * (s / (s ^ 2 - a)) := by ring
          _ ≤ 8 * log (1 / Xratio a G s) * (deriv (Xratio a G) s / (1 - Xratio a G s)) := by gcongr
          _ = _ := by ring
    _ = ∫⁻ X in Xratio a G '' Ioi (√e + G), ENNReal.ofReal (8 * (log (1 / X) / (1 - X))) :=
        (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
          (fun s hs => (hd s hs).2.2.1.hasDerivWithinAt) hinj
          (fun X => ENNReal.ofReal (8 * (log (1 / X) / (1 - X))))).symm
    _ ≤ ∫⁻ X in Ioo (0 : ℝ) 1, ENNReal.ofReal (8 * (log (1 / X) / (1 - X))) := by
        refine lintegral_mono_set ?_
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨(hd s hs).1, (hd s hs).2.1⟩
    _ = _ := lintegral_log_div

/-- Lower limit of `v = p'²` at fixed `s = √u` on the strip, for `v ≤ u`. -/
private def vLow (e G s : ℝ) : ℝ := max e ((s - G) ^ 2)

/-- The part `v ≤ u` of the domain of `I_out`, after the integration over `v`; by symmetry
it counts twice. The condition `G ≤ √u + √v` gives `u ≥ G²/4`. -/
private theorem Iout_le_u {a e G : ℝ} (hae : a < e) :
    Iout a e G ≤ 2 * ∫⁻ u in Ici (max e (G ^ 2 / 4)),
      ENNReal.ofReal (1 / (u - a) * log ((u - a) / (vLow e G √u - a))) := by
  set B : Set (ℝ × ℝ) := {x | max e (G ^ 2 / 4) ≤ x.1 ∧ vLow e G √x.1 ≤ x.2 ∧ x.2 ≤ x.1} with hB
  set φ : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / ((x.1 - a) * (x.2 - a))) with hφ
  have hφm : Measurable φ := by fun_prop
  have hvm : Measurable fun x : ℝ × ℝ => vLow e G √x.1 := by unfold vLow; fun_prop
  have hBm : MeasurableSet B := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le hvm measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  have key : ∀ u v : ℝ, (u, v) ∈ strip G → e ≤ u → e ≤ v → v ≤ u → (u, v) ∈ B := by
    rintro u v ⟨h1, h2, h3, h4⟩ hu hv hvu
    simp only at h1 h2 h3 h4
    have e1 := sq_sqrt h1
    have e2 := sq_sqrt h2
    have p1 := sqrt_nonneg u
    have p2 := sqrt_nonneg v
    have h5 := abs_le.1 h3
    have h6 : √v ≤ √u := sqrt_le_sqrt hvu
    have hG0 : 0 ≤ G := (abs_nonneg _).trans h3
    refine ⟨max_le hu (by simp only; nlinarith), max_le hv (by simp only; nlinarith), hvu⟩
  have hsub : strip G ∩ {x | e ≤ x.1 ∧ e ≤ x.2} ⊆ B ∪ Prod.swap ⁻¹' B := by
    rintro ⟨u, v⟩ ⟨hx, hu, hv⟩
    rcases le_total v u with h | h
    · exact Or.inl (key u v hx hu hv h)
    · refine Or.inr (key v u ⟨hx.2.1, hx.1, ?_, ?_⟩ hv hu h)
      · have := hx.2.2.1; rwa [abs_sub_comm] at this
      · have := hx.2.2.2; rwa [add_comm] at this
  have hswap : ∫⁻ x in Prod.swap ⁻¹' B, φ x = ∫⁻ x in B, φ x := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage hBm hφm
    rw [← Measure.volume_eq_prod] at h
    rw [← h]
    refine lintegral_congr fun x => ?_
    simp only [hφ, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hfub : ∫⁻ x in B, φ x ≤ ∫⁻ u in Ici (max e (G ^ 2 / 4)),
      ENNReal.ofReal (1 / (u - a) * log ((u - a) / (vLow e G √u - a))) := by
    rw [← lintegral_indicator hBm, Measure.volume_eq_prod,
      lintegral_prod _ (hφm.indicator hBm).aemeasurable, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Ici (max e (G ^ 2 / 4))
    · rw [indicator_of_mem hu]
      have hua : 0 < u - a := by have := (le_max_left _ _).trans (show max e _ ≤ u from hu); linarith
      have hLa : 0 < vLow e G √u - a := by
        have : e ≤ vLow e G √u := le_max_left _ _
        linarith
      have h1 : ∀ v, B.indicator φ (u, v) = (Icc (vLow e G √u) u).indicator
          (fun v => ENNReal.ofReal (1 / (u - a)) * ENNReal.ofReal (1 / (v - a))) v := by
        intro v
        by_cases hv : v ∈ Icc (vLow e G √u) u
        · rw [indicator_of_mem hv, indicator_of_mem (show (u, v) ∈ B from ⟨hu, hv⟩),
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
        · rw [indicator_of_notMem hv, indicator_of_notMem (show (u, v) ∉ B from fun h => hv h.2)]
      simp_rw [h1]
      rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by positivity)]
      gcongr
      rcases le_total (vLow e G √u) u with h | h
      · rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
        refine (lintegral_deriv_eq (F := fun v => log (v - a)) h ?_ ?_ ?_).trans_le ?_
        · refine ContinuousOn.log (by fun_prop) ?_
          intro x hx; have := hx.1; linarith
        · intro x hx
          exact ((hasDerivAt_id x).sub_const a).log
            (by have := hx.1; simp only [id]; linarith)
        · intro x hx
          have : 0 < x - a := by have := hx.1; linarith
          positivity
        · rw [log_div hua.ne' hLa.ne']
      · refine (setLIntegral_measure_zero _ _ ?_).trans_le (zero_le)
        refine measure_mono_null (Icc_subset_Icc_right h) ?_
        simp
    · rw [indicator_of_notMem hu]
      have : ∀ v, B.indicator φ (u, v) = 0 := fun v =>
        indicator_of_notMem (show (u, v) ∉ B from fun h => hu h.1) _
      simp [this]
  unfold Iout
  calc _ ≤ ∫⁻ x in B ∪ Prod.swap ⁻¹' B, φ x := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = 2 * ∫⁻ x in B, φ x := by rw [hswap, two_mul]
    _ ≤ _ := by gcongr

/-- The same with `s = √u`: `I_out ≤ 2 ∫ dh(s) ln[(s²-a)/(v_low(s)-a)]`. -/
private theorem Iout_le_s {a e G : ℝ} (hae : a < e) (he0 : 0 ≤ e) (hG : 0 < G) :
    Iout a e G ≤ ∫⁻ s in Ici (max √e (G / 2)),
      ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (vLow e G s - a))) := by
  refine (Iout_le_u hae).trans ?_
  have hc : 0 < max √e (G / 2) := lt_max_of_lt_right (by linarith)
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ici (max √e (G / 2))) := by
    intro x hx y hy hxy
    exact (pow_left_inj₀ (hc.le.trans hx) (hc.le.trans hy) two_ne_zero).1 hxy
  have hsub : Ici (max e (G ^ 2 / 4)) ⊆ (fun s : ℝ => s ^ 2) '' Ici (max √e (G / 2)) := by
    intro u hu
    have h1 : e ≤ u := (le_max_left _ _).trans hu
    have h2 : G ^ 2 / 4 ≤ u := (le_max_right _ _).trans hu
    refine ⟨√u, max_le (sqrt_le_sqrt h1) (le_sqrt_of_sq_le (by linarith)), sq_sqrt (he0.trans h1)⟩
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (f' := fun s => 2 * s) (fun s _ => by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt) hinj]
  refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
  have hs0 : 0 < s := hc.trans_le hs
  rw [sqrt_sq hs0.le, abs_of_pos (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- A smaller lower limit `t` of `v` makes the integrand larger. -/
private theorem integrand_mono {a e G s t : ℝ} (ht : a < t) (htv : t ≤ vLow e G s) (hs : 0 ≤ s)
    (hsa : a < s ^ 2) :
    ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (vLow e G s - a))) ≤
    ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (t - a))) := by
  have h1 : 0 < s ^ 2 - a := by linarith
  have h2 : 0 < t - a := by linarith
  have h3 : 0 < vLow e G s - a := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

/-- `I_out` up to `C`: the part `s < √e + G` remains. -/
private theorem Iout_le_split {a e G : ℝ} (ha : 0 ≤ a) (hae : a < e) (hG : 0 < G) :
    Iout a e G ≤ (∫⁻ s in Ioo (max √e (G / 2)) (√e + G),
      ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (vLow e G s - a))))
      + ENNReal.ofReal (4 * π ^ 2 / 3) := by
  have he0 : 0 ≤ e := ha.trans hae.le
  refine (Iout_le_s hae he0 hG).trans ?_
  rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := max √e (G / 2))).symm]
  have hsub : Ioi (max √e (G / 2)) ⊆ Ioc (max √e (G / 2)) (√e + G) ∪ Ioi (√e + G) := by
    intro s hs
    rcases le_or_gt s (√e + G) with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr h
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := max √e (G / 2)) (b := √e + G)).symm]
  refine add_le_add le_rfl (le_trans ?_ (C_le ha hae hG))
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have hs' : √e + G < s := hs
  have h0 := sqrt_nonneg e
  have h1 := sq_sqrt he0
  exact integrand_mono (by nlinarith) (le_max_right _ _) (by linarith) (by nlinarith)

/-- `2∫ dh(s) h(s) = h(s₂)² - h(s₁)²`, `h(s) = ln[(s²-a)/(e-a)]`. -/
private theorem lintegral_h {a e s₁ s₂ : ℝ} (hae : a < e) (_he0 : 0 ≤ e) (h1 : √e ≤ s₁) (h12 : s₁ ≤ s₂) :
    ∫⁻ s in Ioo s₁ s₂, ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (e - a)))
      = ENNReal.ofReal (log ((s₂ ^ 2 - a) / (e - a)) ^ 2 - log ((s₁ ^ 2 - a) / (e - a)) ^ 2) := by
  have hse := sqrt_nonneg e
  have hd : 0 < e - a := by linarith
  have hp : ∀ s, s₁ ≤ s → e ≤ s ^ 2 := fun s hs => (sqrt_le_left (by linarith)).1 (h1.trans hs)
  refine lintegral_deriv_eq (F := fun s => log ((s ^ 2 - a) / (e - a)) ^ 2) h12 ?_ ?_ ?_
  · refine ContinuousOn.pow (ContinuousOn.log (by fun_prop) ?_) 2
    intro x hx
    have := hp x hx.1
    exact (div_pos (by linarith) hd).ne'
  · intro x hx
    have := hp x hx.1.le
    have h2 : 0 < x ^ 2 - a := by linarith
    have h3 : HasDerivAt (fun s => (s ^ 2 - a) / (e - a)) (2 * x / (e - a)) x := by
      simpa using ((hasDerivAt_pow 2 x).sub_const a).div_const (e - a)
    refine ((h3.log (div_pos h2 hd).ne').pow 2).congr_deriv ?_
    rw [div_div_div_cancel_right₀ hd.ne']
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · intro x hx
    have := hp x hx.1.le
    have h2 : 0 < x ^ 2 - a := by linarith
    have h3 : 0 ≤ log ((x ^ 2 - a) / (e - a)) := log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    have : 0 ≤ x := by linarith [hx.1]
    positivity

/-- `I_out ≤ h(√e+G)² + 4π²/3`, `h(s) = ln[(s²-a)/(e-a)]`. -/
theorem Iout_le {a e G : ℝ} (ha : 0 ≤ a) (hae : a < e) (hG : 0 < G) :
    Iout a e G ≤ ENNReal.ofReal (log (((√e + G) ^ 2 - a) / (e - a)) ^ 2 + 4 * π ^ 2 / 3) := by
  have he0 : 0 ≤ e := ha.trans hae.le
  have hse := sqrt_nonneg e
  refine (Iout_le_split ha hae hG).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  refine add_le_add ?_ le_rfl
  calc _ ≤ ∫⁻ s in Ioo √e (√e + G),
        ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (e - a))) := by
        refine (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_).trans
          (lintegral_mono_set (Ioo_subset_Ioo_left (le_max_left _ _)))
        have h1 : √e < s := (le_max_left _ _).trans_lt hs.1
        have h2 := sq_sqrt he0
        exact integrand_mono hae (le_max_left _ _) (by linarith) (by nlinarith)
    _ = _ := by
        rw [lintegral_h hae he0 le_rfl (by linarith), sq_sqrt he0, div_self (by linarith)]
        simp

private theorem log_le_of_pow {x : ℝ} (hx : 0 < x) (n m : ℕ) (hn : 0 < n) (h : x ^ n ≤ 2 ^ m) :
    log x ≤ m / n * 0.6931471808 := by
  have h1 := log_le_log (by positivity) h
  rw [log_pow, log_pow] at h1
  have h2 := log_two_lt_d9
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  nlinarith

private theorem le_log_of_pow {x : ℝ} (n m : ℕ) (hn : 0 < n) (h : 2 ^ m ≤ x ^ n) :
    m / n * 0.6931471803 ≤ log x := by
  have h1 := log_le_log (by positivity) h
  rw [log_pow, log_pow] at h1
  have h2 := log_two_gt_d9
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  nlinarith

set_option exponentiation.threshold 400 in
/-- `ln 180 ≥ 5.18`. -/
private theorem log_180 : 5.18 ≤ log 180 := by
  have := le_log_of_pow (x := 180) 40 299 (by norm_num) (by norm_num)
  norm_num at this; linarith

/-- One cell `[g₁, g₂]` of the check for `2.15 ≤ G ≤ 10` at `e - a = 1/20`. -/
private theorem cell {G g₁ g₂ p q : ℝ} (h1 : g₁ ≤ G) (h2 : G ≤ g₂) (hg : 2.15 ≤ g₁) (hq : 0 ≤ q)
    (hp : log (20 * (g₂ ^ 2 + 2 * g₂ + 1 / 20)) ≤ p) (hq' : q ≤ log (20 * (g₁ ^ 2 / 4 - 1)))
    (hpq : p ^ 2 - q ^ 2 ≤ 26.8) :
    log (20 * (G ^ 2 + 2 * G + 1 / 20)) ^ 2 - log (20 * (G ^ 2 / 4 - 1)) ^ 2 ≤ 26.8 := by
  have a1 : log (20 * (G ^ 2 + 2 * G + 1 / 20)) ≤ p :=
    (log_le_log (by nlinarith) (by nlinarith)).trans hp
  have a2 : q ≤ log (20 * (G ^ 2 / 4 - 1)) := hq'.trans (log_le_log (by nlinarith) (by nlinarith))
  have a3 : 0 ≤ log (20 * (G ^ 2 + 2 * G + 1 / 20)) := log_nonneg (by nlinarith)
  nlinarith

/-- The check for `2.15 ≤ G ≤ 10` at `e - a = 1/20`, in 10 cells. -/
private theorem cells {G : ℝ} (h1 : 2.15 ≤ G) (h2 : G ≤ 10) :
    log (20 * (G ^ 2 + 2 * G + 1 / 20)) ^ 2 - log (20 * (G ^ 2 / 4 - 1)) ^ 2 ≤ 26.8 := by
  rcases le_or_gt G (9/4) with h | h
  · refine cell (g₁ := 43/20) (g₂ := 9/4) (p := 5.268) (q := 1.109) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((9/4 : ℝ) ^ 2 + 2 * (9/4) + 1 / 20)) (by norm_num) 20 152 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((43/20 : ℝ) ^ 2 / 4 - 1)) 20 32 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (49/20) with h | h
  · refine cell (g₁ := 9/4) (g₂ := 49/20) (p := 5.407) (q := 1.663) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((49/20 : ℝ) ^ 2 + 2 * (49/20) + 1 / 20)) (by norm_num) 20 156 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((9/4 : ℝ) ^ 2 / 4 - 1)) 20 48 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (57/20) with h | h
  · refine cell (g₁ := 49/20) (g₂ := 57/20) (p := 5.65) (q := 2.287) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((57/20 : ℝ) ^ 2 + 2 * (57/20) + 1 / 20)) (by norm_num) 20 163 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((49/20 : ℝ) ^ 2 / 4 - 1)) 20 66 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (7/2) with h | h
  · refine cell (g₁ := 57/20) (g₂ := 7/2) (p := 5.962) (q := 3.015) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((7/2 : ℝ) ^ 2 + 2 * (7/2) + 1 / 20)) (by norm_num) 20 172 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((57/20 : ℝ) ^ 2 / 4 - 1)) 20 87 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (22/5) with h | h
  · refine cell (g₁ := 7/2) (g₂ := 22/5) (p := 6.343) (q := 3.708) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((22/5 : ℝ) ^ 2 + 2 * (22/5) + 1 / 20)) (by norm_num) 20 183 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((7/2 : ℝ) ^ 2 / 4 - 1)) 20 107 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (11/2) with h | h
  · refine cell (g₁ := 22/5) (g₂ := 11/2) (p := 6.724) (q := 4.332) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((11/2 : ℝ) ^ 2 + 2 * (11/2) + 1 / 20)) (by norm_num) 20 194 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((22/5 : ℝ) ^ 2 / 4 - 1)) 20 125 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (67/10) with h | h
  · refine cell (g₁ := 11/2) (g₂ := 67/10) (p := 7.071) (q := 4.852) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((67/10 : ℝ) ^ 2 + 2 * (67/10) + 1 / 20)) (by norm_num) 20 204 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((11/2 : ℝ) ^ 2 / 4 - 1)) 20 140 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (8) with h | h
  · refine cell (g₁ := 67/10) (g₂ := 8) (p := 7.383) (q := 5.302) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((8 : ℝ) ^ 2 + 2 * (8) + 1 / 20)) (by norm_num) 20 213 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((67/10 : ℝ) ^ 2 / 4 - 1)) 20 153 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  rcases le_or_gt G (93/10) with h | h
  · refine cell (g₁ := 8) (g₂ := 93/10) (p := 7.66) (q := 5.683) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((93/10 : ℝ) ^ 2 + 2 * (93/10) + 1 / 20)) (by norm_num) 20 221 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((8 : ℝ) ^ 2 / 4 - 1)) 20 164 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this
  · refine cell (g₁ := 93/10) (g₂ := 10) (p := 7.798) (q := 5.995) (by linarith) (by linarith) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num)
    · have := log_le_of_pow (x := 20 * ((10 : ℝ) ^ 2 + 2 * (10) + 1 / 20)) (by norm_num) 20 225 (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    · have := le_log_of_pow (x := 20 * ((93/10 : ℝ) ^ 2 / 4 - 1)) 20 173 (by norm_num) (by norm_num)
      refine le_trans (by norm_num) this

/-- The part `s < √e + G` for `2.15 ≤ G ≤ 10` in terms of `M = ln(9/d) ≥ ln 180`. -/
private theorem mid_range {G d : ℝ} (h1 : 2.15 ≤ G) (h2 : G ≤ 10) (hd : 0 < d) (hd' : d ≤ 1 / 20) :
    log ((G ^ 2 + 2 * G + 1 / 20) / d) ^ 2 - log ((G ^ 2 / 4 - 1) / d) ^ 2 ≤ log (9 / d) ^ 2 := by
  have hP : 0 < G ^ 2 + 2 * G + 1 / 20 := by positivity
  have hQ : 0 < G ^ 2 / 4 - 1 := by nlinarith
  have hc := cells h1 h2
  have h180 := log_180
  have hM : log 180 ≤ log (9 / d) :=
    log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
  have hr : log (20 * (G ^ 2 + 2 * G + 1 / 20)) - log (20 * (G ^ 2 / 4 - 1)) ≤ log 180 := by
    rw [← log_div (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e1 : log 180 = log 9 + log 20 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [log_mul (by norm_num) hP.ne', log_mul (by norm_num) hQ.ne'] at hc hr
  have e2 : log (9 / d) = log 9 - log d := log_div (by norm_num) hd.ne'
  rw [e2] at hM ⊢
  rw [log_div hP.ne' hd.ne', log_div hQ.ne' hd.ne']
  set P := log (G ^ 2 + 2 * G + 1 / 20)
  set Q := log (G ^ 2 / 4 - 1)
  set D := log d
  obtain ⟨x, hx⟩ : ∃ x, D = -log 20 - x := ⟨-log 20 - D, by ring⟩
  have hx0 : 0 ≤ x := by linarith
  rw [hx]
  have h3 : 0 ≤ x * (log 180 - (P - Q)) := mul_nonneg hx0 (by linarith)
  have h4 : (5.18 : ℝ) ^ 2 ≤ log 180 ^ 2 := pow_le_pow_left₀ (by norm_num) h180 2
  rw [e1] at h3 h4
  nlinarith

/-- The part `s < G - 3/2` for large `G`: there `(s-G)² - a ≥ (5/9)(s-G)²`, and
`∫ ln[s/(G-s)] ds` is elementary. -/
private theorem far_left {a e G : ℝ} (ha : 0 ≤ a) (hae : a < e) (he : e ≤ 1) (hG : 10 ≤ G) :
    ∫⁻ s in Ioo (G / 2) (G - 3 / 2),
      ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (vLow e G s - a)))
      ≤ ENNReal.ofReal 14.05 := by
  have hl : 0 ≤ log (9 / 5 : ℝ) := log_nonneg (by norm_num)
  have h2 := log_two_lt_d9
  have h18 : log (9 / 5 : ℝ) ≤ 0.59 := by
    have := log_le_of_pow (x := 9 / 5) (by norm_num) 20 17 (by norm_num) (by norm_num)
    norm_num at this; linarith
  have hlogs : ∀ s ∈ Icc (G / 2) (G - 3 / 2), 0 ≤ log s - log (G - s) := by
    intro s hs
    exact sub_nonneg.2 (log_le_log (by linarith [hs.2]) (by linarith [hs.1]))
  calc _ ≤ ∫⁻ s in Ioo (G / 2) (G - 3 / 2),
        ENNReal.ofReal (25 / (3 * G) * (log (9 / 5) + 2 * (log s - log (G - s)))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hs1 := hs.1
        have hs2 := hs.2
        have hs0 : 0 < s := by linarith
        have hGs : 3 / 2 < G - s := by linarith
        have hsq : 25 < s ^ 2 := by nlinarith
        have hGs2 : 9 / 4 < (s - G) ^ 2 := by nlinarith
        have hsa : 0 < s ^ 2 - a := by linarith
        have hv : 0 < (s - G) ^ 2 - a := by linarith
        refine (integrand_mono (t := (s - G) ^ 2) (by linarith) (le_max_right _ _) hs0.le
          (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
        have b1 : 2 * (2 * s / (s ^ 2 - a)) ≤ 25 / (3 * G) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hsa (by positivity)]
          nlinarith
        have b2 : log ((s ^ 2 - a) / ((s - G) ^ 2 - a)) ≤
            log (9 / 5) + 2 * (log s - log (G - s)) := by
          have : log (9 / 5) + 2 * (log s - log (G - s)) = log (9 / 5 * (s ^ 2 / (G - s) ^ 2)) := by
            have hGs0 : G - s ≠ 0 := by linarith
            rw [log_mul (by norm_num) (by positivity),
              log_div (x := s ^ 2) (by positivity) (by positivity), log_pow, log_pow]
            push_cast; ring
          rw [this]
          refine log_le_log (by positivity) ?_
          rw [← mul_div_assoc, div_le_div_iff₀ hv (by positivity)]
          have c1 : (G - s) ^ 2 = (s - G) ^ 2 := by ring
          rw [c1]
          have c2 : (s - G) ^ 2 ≤ 9 / 5 * ((s - G) ^ 2 - a) := by linarith
          calc _ ≤ s ^ 2 * (s - G) ^ 2 := by gcongr; linarith
            _ ≤ s ^ 2 * (9 / 5 * ((s - G) ^ 2 - a)) := by gcongr
            _ = _ := by ring
        have b3 := hlogs s ⟨hs1.le, hs2.le⟩
        calc _ ≤ 2 * (2 * s / (s ^ 2 - a)) * (log (9 / 5) + 2 * (log s - log (G - s))) := by
              gcongr
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal
        (25 / (3 * G) * (log (9 / 5) * (G - 3 / 2) + 2 * ((G - 3 / 2) * log (G - 3 / 2) +
            (G - (G - 3 / 2)) * log (G - (G - 3 / 2))))
          - 25 / (3 * G) * (log (9 / 5) * (G / 2) + 2 * ((G / 2) * log (G / 2) +
            (G - G / 2) * log (G - G / 2)))) := by
        refine lintegral_deriv_eq (F := fun s => 25 / (3 * G) * (log (9 / 5) * s +
          2 * (s * log s + (G - s) * log (G - s)))) (by linarith) ?_ ?_ ?_
        · have := continuous_mul_log
          have h3 : Continuous fun s : ℝ => (G - s) * log (G - s) :=
            this.comp (by fun_prop : Continuous fun s : ℝ => G - s)
          exact Continuous.continuousOn (by fun_prop)
        · intro s hs
          have hs1 := hs.1
          have hs2 := hs.2
          have d1 := hasDerivAt_mul_log (show s ≠ 0 by linarith)
          have d2 : HasDerivAt (fun s => (G - s) * log (G - s)) ((log (G - s) + 1) * (-1)) s :=
            (hasDerivAt_mul_log (show G - s ≠ 0 by linarith)).comp s
              ((hasDerivAt_id s).const_sub G)
          refine ((((hasDerivAt_id s).const_mul (log (9 / 5))).add
            ((d1.add d2).const_mul 2)).const_mul (25 / (3 * G))).congr_deriv ?_
          ring
        · intro s hs
          have := hlogs s ⟨hs.1.le, hs.2.le⟩
          have : 0 < G := by linarith
          positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hG0 : 0 < G := by linarith
        have k1 : log (G - 3 / 2) ≤ log G := log_le_log (by linarith) (by linarith)
        have k2 : log (G - (G - 3 / 2)) ≤ log G := log_le_log (by linarith) (by linarith)
        have k3 : log (G / 2) = log G - log 2 := log_div hG0.ne' (by norm_num)
        have k4 : G - G / 2 = G / 2 := by ring
        rw [k4, k3, ← mul_sub]
        have k5 : (G - 3 / 2) * log (G - 3 / 2) ≤ (G - 3 / 2) * log G := by
          gcongr; linarith
        have k6 : (G - (G - 3 / 2)) * log (G - (G - 3 / 2)) ≤ (G - (G - 3 / 2)) * log G := by
          gcongr; linarith
        calc _ ≤ 25 / (3 * G) * (log (9 / 5) * (G / 2) + 2 * (G * log 2)) := by
              gcongr
              nlinarith
          _ = 25 / 3 * (log (9 / 5) / 2 + 2 * log 2) := by field_simp
          _ ≤ _ := by linarith

/-- The logarithm at the upper limit for `G ≥ 10`, by the tangent at `G = 10`. -/
private theorem large_G {G d : ℝ} (hG : 10 ≤ G) (hd : 0 < d) (hd' : d ≤ 1 / 20) :
    14.05 + (log ((G ^ 2 + 2 * G + 1 / 20) / d) ^ 2 - log (((G - 3 / 2) ^ 2 - 1) / d) ^ 2)
      ≤ log (9 / d) ^ 2 := by
  have hG0 : 0 < G := by linarith
  have hP : 0 < G ^ 2 + 2 * G + 1 / 20 := by positivity
  have hQ : 0 < (G - 3 / 2) ^ 2 - 1 := by nlinarith
  have h180 := log_180
  have hM : log 180 ≤ log (9 / d) :=
    log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
  set M := log (9 / d) with hMdef
  have hPM : log ((G ^ 2 + 2 * G + 1 / 20) / d) = M + log ((G ^ 2 + 2 * G + 1 / 20) / 9) := by
    rw [hMdef, ← log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hQ0 : 0 ≤ log (((G - 3 / 2) ^ 2 - 1) / d) :=
    log_nonneg (by rw [le_div_iff₀ hd]; nlinarith)
  -- the difference of the logarithms
  have hk : log ((G ^ 2 + 2 * G + 1 / 20) / d) - log (((G - 3 / 2) ^ 2 - 1) / d) ≤ 6.86 / G := by
    rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_div_div_cancel_right₀ hd.ne', div_sub_one hQ.ne', div_le_div_iff₀ hQ hG0]
    nlinarith
  have hk0 : 0 ≤ log ((G ^ 2 + 2 * G + 1 / 20) / d) - log (((G - 3 / 2) ^ 2 - 1) / d) := by
    refine sub_nonneg.2 (log_le_log (by positivity) ?_)
    gcongr; nlinarith
  -- the size of the larger one
  have ht : log ((G ^ 2 + 2 * G + 1 / 20) / 9) ≤ 0.8 + 0.182 * G := by
    have h1 : log ((G ^ 2 + 2 * G + 1 / 20) / 9) ≤ log ((121 / 9) * ((G + 1) / 11) ^ 2) :=
      log_le_log (by positivity) (by ring_nf; nlinarith)
    rw [log_mul (by norm_num) (by positivity), log_pow] at h1
    have h2 := log_le_sub_one_of_pos (show 0 < (G + 1) / 11 by positivity)
    have h3 := log_le_of_pow (x := 121 / 9) (by norm_num) 20 75 (by norm_num) (by norm_num)
    norm_num at h3
    push_cast at h1
    linarith
  set P := log ((G ^ 2 + 2 * G + 1 / 20) / d)
  set Q := log (((G - 3 / 2) ^ 2 - 1) / d)
  have hP1 : P ≤ M + 0.8 + 0.182 * G := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h5 : P ^ 2 - Q ^ 2 ≤ 6.86 / G * (2 * (M + 0.8 + 0.182 * G)) := by
    calc P ^ 2 - Q ^ 2 = (P - Q) * (P + Q) := by ring
      _ ≤ _ := by gcongr; linarith
  have h6 : 6.86 / G * (2 * (M + 0.8 + 0.182 * G)) ≤ 1.372 * (M + 0.8) + 2.5 := by
    have : 6.86 / G * (2 * (M + 0.8 + 0.182 * G)) = 13.72 * (M + 0.8) / G + 13.72 * 0.182 := by
      field_simp; ring
    rw [this]
    have : 13.72 * (M + 0.8) / G ≤ 1.372 * (M + 0.8) := by
      rw [div_le_iff₀ hG0]; nlinarith
    linarith
  nlinarith

/-- A bound that does not depend on `G`. It is not in the supplement and replaces there the
numerical check of Eq. (const). For `G ≤ 2.15` it follows from `Iout_le`, because
`(√e+G)² - a = G² + 2√e G + (e-a)`. For larger `G` the condition `G ≤ √u + √v` is used, which gives
`s ≥ G/2`; for `G ≥ 10` also `√v ≥ G - s` in the part `s < G - 3/2`. -/
theorem Iout_le_uniform {a e G : ℝ} (ha : 1 / 2 ≤ a) (hae : a < e) (he : e ≤ 1)
    (hd : e - a ≤ 1 / 20) (hG : 0 < G) :
    Iout a e G ≤ ENNReal.ofReal (log (9 / (e - a)) ^ 2 + 4 * π ^ 2 / 3) := by
  have ha0 : 0 ≤ a := by linarith
  have he0 : 0 ≤ e := by linarith
  have hd0 : 0 < e - a := by linarith
  have hsq := sq_sqrt he0
  have hs0 := sqrt_nonneg e
  have hs1 : √e ≤ 1 := sqrt_le_one.2 he
  have hup : (√e + G) ^ 2 - a ≤ G ^ 2 + 2 * G + 1 / 20 := by nlinarith
  have hup0 : e - a ≤ (√e + G) ^ 2 - a := by nlinarith
  rcases le_or_gt G 2.15 with h | h
  · refine (Iout_le ha0 hae hG).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ log (((√e + G) ^ 2 - a) / (e - a)) :=
      log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
    have : ((√e + G) ^ 2 - a) / (e - a) ≤ 9 / (e - a) := by
      gcongr; nlinarith
    have : 0 < ((√e + G) ^ 2 - a) / (e - a) := div_pos (by linarith) hd0
    gcongr
  refine (Iout_le_split ha0 hae hG).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  refine add_le_add ?_ le_rfl
  rw [max_eq_right (by linarith)]
  -- the part from `s₁` to `√e + G`, with the lower limit `v ≥ e` only
  have hpart : ∀ s₁ L : ℝ, 1 ≤ s₁ → s₁ ≤ √e + G → e - a ≤ L → L ≤ s₁ ^ 2 - 1 →
      ∫⁻ s in Ioo s₁ (√e + G),
        ENNReal.ofReal (2 * (2 * s / (s ^ 2 - a)) * log ((s ^ 2 - a) / (vLow e G s - a)))
      ≤ ENNReal.ofReal (log ((G ^ 2 + 2 * G + 1 / 20) / (e - a)) ^ 2 - log (L / (e - a)) ^ 2) := by
    intro s₁ L h1 h2 h3 h4
    refine (setLIntegral_mono' measurableSet_Ioo fun s hs => integrand_mono (t := e) hae
      (le_max_left _ _) (by linarith [hs.1]) (by nlinarith [hs.1])).trans ?_
    rw [lintegral_h hae he0 (hs1.trans h1) h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : 0 ≤ log (((√e + G) ^ 2 - a) / (e - a)) :=
      log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
    have b2 : 0 ≤ log (L / (e - a)) := log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
    have b3 : log (((√e + G) ^ 2 - a) / (e - a)) ≤ log ((G ^ 2 + 2 * G + 1 / 20) / (e - a)) :=
      log_le_log (div_pos (by linarith) hd0) (by gcongr)
    have b4 : log (L / (e - a)) ≤ log ((s₁ ^ 2 - a) / (e - a)) :=
      log_le_log (div_pos (by linarith) hd0) (by gcongr; linarith)
    have := pow_le_pow_left₀ b1 b3 2
    have := pow_le_pow_left₀ b2 b4 2
    linarith
  rcases le_or_gt G 10 with h' | h'
  · refine (hpart (G / 2) (G ^ 2 / 4 - 1) (by linarith) (by linarith) (by nlinarith)
      (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mid_range h.le h' hd0 hd
  · have hsub : Ioo (G / 2) (√e + G) ⊆ Ioc (G / 2) (G - 3 / 2) ∪ Ioo (G - 3 / 2) (√e + G) := by
      intro s hs
      rcases le_or_gt s (G - 3 / 2) with h1 | h1
      · exact Or.inl ⟨hs.1, h1⟩
      · exact Or.inr ⟨h1, hs.2⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := G / 2) (b := G - 3 / 2)).symm]
    refine (add_le_add (far_left ha0 hae he h'.le) (hpart (G - 3 / 2) ((G - 3 / 2) ^ 2 - 1)
      (by linarith) (by linarith) (by nlinarith) le_rfl)).trans ?_
    have hl := large_G h'.le hd0 hd
    have hnn : 0 ≤ log ((G ^ 2 + 2 * G + 1 / 20) / (e - a)) ^ 2 -
        log (((G - 3 / 2) ^ 2 - 1) / (e - a)) ^ 2 := by
      refine sub_nonneg.2 (pow_le_pow_left₀ (log_nonneg ?_) (log_le_log ?_ ?_) 2)
      · rw [le_div_iff₀ hd0]; nlinarith
      · exact div_pos (by nlinarith) hd0
      · gcongr; nlinarith
    rw [← ENNReal.ofReal_add (by norm_num) hnn]
    exact ENNReal.ofReal_le_ofReal hl

end GapBound
