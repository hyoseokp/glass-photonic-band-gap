import GapBound.Light
import GapBound.Short

/-!
# Upper bound on the width of a complete gap

`scalar_gap_law`, `light_gap_law`: `g ≤ q ln²(1/q)` without a numerically checked condition, for
`q ≤ 0.01` and `q ≤ 0.008`. `scalar_gap_law_of_const`, `light_gap_law_of_const`: the statements of
the supplement up to `q = 0.02`, with Eq. (const) and Eq. (lconst) as explicit hypotheses.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace GapBound

variable {Λ : AddSubgroup E3} [DiscreteTopology Λ] {D : Set E3} {J : E3 → Type*}

/-- `ν(a,b)`: states per volume with energies in the open interval `(a,b)`. -/
def dos (D : Set E3) (E : ∀ k, J k → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, numLevels (E k) (Set.Ioo a b)

/-- `(1-g/2, 1+g/2)` is a gap: no Bloch vector has a level in it. -/
def IsGap (E : ∀ k, J k → ℝ) (g : ℝ) : Prop :=
  ∀ k, ∀ j, E k j ∉ Set.Ioo (1 - g / 2) (1 + g / 2)

omit [DiscreteTopology Λ] in
/-- In a gap `ν(a,b) = 0`. -/
theorem dos_eq_zero {E : ∀ k, J k → ℝ} {g : ℝ} (h : IsGap E g) :
    dos D E (1 - g / 2) (1 + g / 2) = 0 := by
  have h0 : ∀ k, numLevels (E k) (Set.Ioo (1 - g / 2) (1 + g / 2)) = 0 := by
    intro k
    have : {j | E k j ∈ Set.Ioo (1 - g / 2) (1 + g / 2)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj => h k j hj
    rw [numLevels, this]; simp
  simp [dos, h0]

/-- Levels below `b`: those up to `a` and those between `a` and `b`. -/
theorem numLevels_Iio_le {I : Type*} (E : I → ℝ) (a b : ℝ) :
    numLevels E (Set.Iio b) ≤ numLevels E (Set.Iic a) + numLevels E (Set.Ioo a b) := by
  unfold numLevels
  have hsub : {j | E j ∈ Set.Iio b} ⊆ {j | E j ∈ Set.Iic a} ∪ {j | E j ∈ Set.Ioo a b} := by
    intro j hj
    rcases le_or_gt (E j) a with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj⟩
  exact_mod_cast (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)

theorem N0_nonneg {E : ℝ} (hE : 0 ≤ E) : 0 ≤ N0 E := by unfold N0; positivity

/-- `N₀(f) - N₀(e) = (f-e) 𝒟/4π²`. -/
theorem N0_sub {e f : ℝ} (hef : e < f) : N0 f - N0 e = (f - e) * Dfac e f / (4 * π ^ 2) := by
  have : f - e ≠ 0 := (sub_pos.2 hef).ne'
  unfold N0 Dfac
  field_simp
  ring

omit [DiscreteTopology Λ] in
theorem measurable_kin (K : Λ) : Measurable fun k => kin k K := by unfold kin; fun_prop

theorem measurable_numPW (e : ℝ) : Measurable fun k => numPW (kin (Λ := Λ) k) e := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have h1 : ∀ k : E3, numPW (kin (Λ := Λ) k) e
      = ∑' K : Λ, {p : E3 | ‖p‖ ^ 2 < e}.indicator (fun _ => (1 : ℝ≥0∞)) (k + (K : E3)) := by
    intro k
    rw [numPW, ← ENNReal.tsum_set_one, tsum_subtype {K : Λ | kin k K < e} (fun _ => (1 : ℝ≥0∞))]
    rfl
  have hs : MeasurableSet {p : E3 | ‖p‖ ^ 2 < e} := measurableSet_lt (by fun_prop) measurable_const
  simp only [h1]
  exact Measurable.tsum fun K => (measurable_const.indicator hs).comp (measurable_add_const _)

theorem measurable_sumOut (w : Λ → ℂ) (a e : ℝ) :
    Measurable fun k => sumOut (kin (Λ := Λ) k) w a e := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hk := measurable_kin (Λ := Λ)
  refine Measurable.tsum fun K => Measurable.tsum fun K' => Measurable.ite
    ((measurableSet_le measurable_const (hk K)).inter (measurableSet_le measurable_const (hk K')))
    (ENNReal.measurable_ofReal.comp (measurable_const.div
      (((hk K).sub_const a).mul ((hk K').sub_const a)))) measurable_const

theorem measurable_sumOutE (ζ : Λ → ℂ) (a e : ℝ) : Measurable fun k => sumOutE k ζ a e := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hk := measurable_kin (Λ := Λ)
  refine Measurable.tsum fun K => Measurable.tsum fun K' => Measurable.ite
    ((measurableSet_le measurable_const (hk K)).inter (measurableSet_le measurable_const (hk K')))
    ?_ measurable_const
  unfold cosSq kin; fun_prop

theorem measurable_sumIn (w : Λ → ℂ) (b f : ℝ) :
    Measurable fun k => sumIn (kin (Λ := Λ) k) w b f := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hk := measurable_kin (Λ := Λ)
  refine Measurable.tsum fun K => Measurable.tsum fun K' => Measurable.ite
    ((measurableSet_lt (hk K) measurable_const).inter (measurableSet_lt (hk K') measurable_const))
    ?_ measurable_const
  unfold kin; fun_prop

theorem measurable_sumInH (η : Λ → ℂ) (β f : ℝ) : Measurable fun k => sumInH k η β f := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hk := measurable_kin (Λ := Λ)
  refine Measurable.tsum fun K => Measurable.tsum fun K' => Measurable.ite
    ((measurableSet_lt (hk K) measurable_const).inter (measurableSet_lt (hk K') measurable_const))
    ?_ measurable_const
  unfold cosSq kin; fun_prop

theorem ofReal_sub_le {x y : ℝ} {s : ℝ≥0∞} (hy : 0 ≤ y)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal y + s) : ENNReal.ofReal (x - y) ≤ s := by
  rw [ENNReal.ofReal_sub x hy]; exact tsub_le_iff_left.2 h

/-- The sums over `m_G/|G|` converge: only finitely many `G` have `|G| < 1`. -/
theorem summable_div_norm {m : Λ → ℝ} (h0 : ∀ G, 0 ≤ m G) (hm : Summable m) :
    Summable fun G : Λ => m G / ‖(G : E3)‖ := by
  refine Summable.of_norm_bounded_eventually hm ?_
  refine (finite_kin_lt (Λ := Λ) 0 1).subset fun G hG => ?_
  by_contra h
  have h1 : 1 ≤ ‖(G : E3)‖ := by
    have : ¬ ‖(0 : E3) + (G : E3)‖ ^ 2 < 1 := h
    rw [zero_add, not_lt] at this
    nlinarith [norm_nonneg (G : E3)]
  refine hG ?_
  change ‖m G / ‖(G : E3)‖‖ ≤ m G
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h0 G) (norm_nonneg _))]
  exact div_le_self (h0 G) h1

omit [DiscreteTopology Λ] in
/-- From the inequality with extended sums to real numbers. -/
theorem real_of_tsum {x : ℝ} {m B : Λ → ℝ} (h0 : ∀ G, 0 ≤ m G) (hB : ∀ G, 0 ≤ B G)
    (hs : Summable fun G : Λ => m G / ‖(G : E3)‖ * B G)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal (1 / (16 * π ^ 2)) *
      ∑' G : Λ, ENNReal.ofReal (m G / ‖(G : E3)‖ * B G)) :
    x ≤ 1 / (16 * π ^ 2) * ∑' G : Λ, m G / ‖(G : E3)‖ * B G := by
  have hn : ∀ G : Λ, 0 ≤ m G / ‖(G : E3)‖ * B G := fun G =>
    mul_nonneg (div_nonneg (h0 G) (norm_nonneg _)) (hB G)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs, ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (tsum_nonneg hn))).1 h

/-- If the bracket is smaller than `K` for every `G ≠ 0`, the sum is smaller than `qK`. -/
theorem tsum_lt_of_lt {m B : Λ → ℝ} {K : ℝ} (h0 : ∀ G, 0 ≤ m G) (hm : Summable m)
    (hq : 0 < qSum m) (hB : ∀ G, 0 ≤ B G) (hK : ∀ G : Λ, (G : E3) ≠ 0 → B G < K) :
    (Summable fun G : Λ => m G / ‖(G : E3)‖ * B G) ∧
      ∑' G : Λ, m G / ‖(G : E3)‖ * B G < qSum m * K := by
  have hs := summable_div_norm h0 hm
  have hn : ∀ G : Λ, 0 ≤ m G / ‖(G : E3)‖ := fun G => div_nonneg (h0 G) (norm_nonneg _)
  have hle : ∀ G : Λ, m G / ‖(G : E3)‖ * B G ≤ m G / ‖(G : E3)‖ * K := by
    intro G
    by_cases hG : (G : E3) = 0
    · simp [hG]
    · exact mul_le_mul_of_nonneg_left (hK G hG).le (hn G)
  have hsB : Summable fun G : Λ => m G / ‖(G : E3)‖ * B G :=
    Summable.of_nonneg_of_le (fun G => mul_nonneg (hn G) (hB G)) hle (hs.mul_right K)
  refine ⟨hsB, ?_⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G : Λ, 0 < m G / ‖(G : E3)‖ := by
    by_contra h
    push Not at h
    exact hq.not_ge (tsum_nonpos h)
  have hG₀' : (G₀ : E3) ≠ 0 := by
    intro h; simp [h] at hG₀
  rw [qSum, ← tsum_mul_right]
  exact hsB.tsum_lt_tsum hle (mul_lt_mul_of_pos_left (hK G₀ hG₀') hG₀) (hs.mul_right K)

/-! ## Scalar waves -/

/-- Eq. (scount). -/
theorem scalar_count (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {a b e f : ℝ}
    (ha : 0 ≤ a) (_hab : a < b) (hae : a < e) (hf : 0 ≤ f) (hfb : f < b) :
    ENNReal.ofReal (N0 f) ≤ ENNReal.ofReal (N0 e) + dos D (fun k => (S k).E) a b
      + ∑' G : Λ, ENNReal.ofReal (‖W.w G‖ ^ 2) * (Fout a e G + Fin' b f G) := by
  have h := lintegral_mono (μ := volume.restrict D) fun k =>
    counting_joined (a := a) (b := b) (kin (Λ := Λ) k) W (S k) hae hfb (finite_kin_lt k f)
  have hI : ∫⁻ k in D, (numPW (kin (Λ := Λ) k) e + numLevels (S k).E (Set.Ioo a b)
        + (sumOut (kin (Λ := Λ) k) W.w a e + sumIn (kin (Λ := Λ) k) W.w b f))
      ≤ (∫⁻ k in D, numPW (kin (Λ := Λ) k) e) + (∫⁻ k in D, numLevels (S k).E (Set.Ioo a b))
        + ((∫⁻ k in D, sumOut (kin (Λ := Λ) k) W.w a e) + ∫⁻ k in D, sumIn (kin (Λ := Λ) k) W.w b f) := by
    rw [← lintegral_add_left (measurable_sumOut W.w a e),
      ← lintegral_add_left (measurable_numPW e), ← lintegral_add_right' _ ?_]
    exact ((measurable_sumOut W.w a e).add (measurable_sumIn W.w b f)).aemeasurable
  rw [← average_numPW hD hf, ← average_numPW hD (ha.trans hae.le)]
  simp only [mul_add]
  rw [tsum_add, ← average_sumOut hD W a e, ← average_sumIn hD W b f, dos, ← mul_add,
    ← mul_add, ← mul_add]
  gcongr
  exact h.trans hI

/-- Eq. (scount) for a gap of width `w`, with any bound `B` of `I_out + I_in`. -/
theorem scalar_gap_sum (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {w d : ℝ} (hw : w ≤ 1) (hd : 0 < d)
    (hdw : d < w / 2) (hgap : IsGap (fun k => (S k).E) w) (B : Λ → ℝ)
    (hB : ∀ G : Λ, (G : E3) ≠ 0 → Iout (1 - w / 2) (1 - w / 2 + d) ‖(G : E3)‖
      + Iin (1 + w / 2) (1 + w / 2 - d) ‖(G : E3)‖ ≤ ENNReal.ofReal (B G)) :
    ENNReal.ofReal (N0 (1 + w / 2 - d) - N0 (1 - w / 2 + d))
      ≤ ENNReal.ofReal (1 / (16 * π ^ 2)) *
        ∑' G : Λ, ENNReal.ofReal (‖W.w G‖ ^ 2 / ‖(G : E3)‖ * B G) := by
  have h := scalar_count hD W S (a := 1 - w / 2) (b := 1 + w / 2) (e := 1 - w / 2 + d)
    (f := 1 + w / 2 - d) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [dos_eq_zero hgap, add_zero] at h
  refine (ofReal_sub_le (N0_nonneg (by linarith)) h).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun G => ?_
  by_cases hG : (G : E3) = 0
  · have : G = 0 := Subtype.ext hG
    simp [this, W.w_zero]
  have hg : 0 < ‖(G : E3)‖ := norm_pos_iff.2 hG
  rw [Fout_eq _ _ _ hG, Fin_eq _ _ _ hG, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right (hB G hG) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Eq. (analytic): the inequality with exact constants for every `0 < d < g/2`, `g ≤ 1`. -/
theorem scalar_analytic (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {g d : ℝ} (hg : g ≤ 1) (hd : 0 < d)
    (hdg : d < g / 2) (hgap : IsGap (fun k => (S k).E) g) :
    ENNReal.ofReal (g - 2 * d) ≤ ENNReal.ofReal ((1 + g ^ 2 / 90) / 4) *
      ∑' G : Λ, ENNReal.ofReal (‖W.w G‖ ^ 2 / ‖(G : E3)‖ *
        (log ((1 + ‖(G : E3)‖) ^ 2 / d) ^ 2 + log ((1 + g / 2) / d) ^ 2 + 4 * π ^ 2 / 3)) := by
  have h := scalar_gap_sum hD W S hg hd hdg hgap
    (fun G => log ((1 + ‖(G : E3)‖) ^ 2 / d) ^ 2 + log ((1 + g / 2) / d) ^ 2 + 4 * π ^ 2 / 3)
    (fun G hG => by
      have hG' : 0 < ‖(G : E3)‖ := norm_pos_iff.2 hG
      have h1 := Iout_le (a := 1 - g / 2) (e := 1 - g / 2 + d) (by linarith) (by linarith) hG'
      have h2 := Iin_le (b := 1 + g / 2) (f := 1 + g / 2 - d) (by linarith) (by linarith) ‖(G : E3)‖
      rw [show 1 - g / 2 + d - (1 - g / 2) = d by ring] at h1
      rw [show 1 + g / 2 - (1 + g / 2 - d) = d by ring] at h2
      refine (add_le_add h1 h2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have he0 : (0 : ℝ) ≤ 1 - g / 2 + d := by linarith
      have hs0 := sqrt_nonneg (1 - g / 2 + d)
      have hs1 : √(1 - g / 2 + d) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have hsq := Real.sq_sqrt he0
      have l1 : 1 ≤ ((√(1 - g / 2 + d) + ‖(G : E3)‖) ^ 2 - (1 - g / 2)) / d := by
        rw [le_div_iff₀ hd]; nlinarith [mul_nonneg hs0 hG'.le, sq_nonneg ‖(G : E3)‖]
      have l2 : ((√(1 - g / 2 + d) + ‖(G : E3)‖) ^ 2 - (1 - g / 2)) / d
          ≤ (1 + ‖(G : E3)‖) ^ 2 / d := by
        refine div_le_div_of_nonneg_right ?_ hd.le
        have := pow_le_pow_left₀ (by positivity : 0 ≤ √(1 - g / 2 + d) + ‖(G : E3)‖)
          (add_le_add_left hs1 ‖(G : E3)‖) 2
        linarith
      have l3 := pow_le_pow_left₀ (log_nonneg l1) (log_le_log (by linarith) l2) 2
      linarith)
  have h1 := (ENNReal.ofReal_le_ofReal (N0_diff_ge hg hd hdg)).trans h
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (4 * π ^ 2 * (1 + g ^ 2 / 90)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h2
  convert h2 using 2
  · field_simp
  · congr 1; field_simp; ring

/-- The same with a bound that is uniform in `G`; only `q` enters. -/
theorem scalar_window (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {w d : ℝ} (hw : w ≤ 1) (hd : 0 < d)
    (hd20 : d ≤ 1 / 20) (hdw : d < w / 2) (hgap : IsGap (fun k => (S k).E) w) :
    w - 2 * d ≤ (1 + w ^ 2 / 90) * (qSum (fun G : Λ => ‖W.w G‖ ^ 2) / 4) * bracket w d := by
  have hs := summable_div_norm (fun G : Λ => by positivity) W.summable_sq
  have hb0 : 0 ≤ bracket w d := by unfold bracket; positivity
  have h := real_of_tsum (fun G : Λ => by positivity) (fun _ => hb0) (hs.mul_right _)
    (scalar_gap_sum hD W S hw hd hdw hgap (fun _ => bracket w d) (fun G hG => by
      have hG' : 0 < ‖(G : E3)‖ := norm_pos_iff.2 hG
      have h1 := Iout_le_uniform (a := 1 - w / 2) (e := 1 - w / 2 + d) (by linarith) (by linarith)
        (by linarith) (by linarith) hG'
      have h2 := Iin_le (b := 1 + w / 2) (f := 1 + w / 2 - d) (by linarith) (by linarith) ‖(G : E3)‖
      rw [show 1 - w / 2 + d - (1 - w / 2) = d by ring] at h1
      rw [show 1 + w / 2 - (1 + w / 2 - d) = d by ring] at h2
      refine (add_le_add h1 h2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by unfold bracket; linarith)))
  rw [tsum_mul_right] at h
  have h1 := (N0_diff_ge hw hd hdw).trans h
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans_eq ?_
  unfold qSum
  field_simp
  ring

/-- A gap contains every narrower window with the same center. -/
theorem IsGap.mono {E : ∀ k, J k → ℝ} {g w : ℝ} (h : IsGap E g) (hw : w ≤ g) : IsGap E w :=
  fun k j hj => h k j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- **Scalar waves.** `g ≤ q ln²(1/q)` for `0 < q ≤ 0.01`. -/
theorem scalar_gap_law (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {q g : ℝ}
    (hqdef : q = qSum (fun G : Λ => ‖W.w G‖ ^ 2)) (hq : 0 < q) (hq' : q ≤ 0.01)
    (hgap : IsGap (fun k => (S k).E) g) : g ≤ q * log (1 / q) ^ 2 := by
  by_contra hlt
  obtain ⟨h1, h2, h3⟩ := closing_scalar hq hq' rfl
  have h4 := scalar_window hD W S h1 (by positivity) (by linarith) h2 (hgap.mono (not_le.mp hlt).le)
  rw [← hqdef] at h4
  exact absurd h3 (not_lt.mpr h4)

/-- **Scalar waves.** `g ≤ 1.2 q ln²(1/q)` for `0 < q ≤ 0.02`. -/
theorem scalar_gap_law' (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {q g : ℝ}
    (hqdef : q = qSum (fun G : Λ => ‖W.w G‖ ^ 2)) (hq : 0 < q) (hq' : q ≤ 0.02)
    (hgap : IsGap (fun k => (S k).E) g) : g ≤ 1.2 * (q * log (1 / q) ^ 2) := by
  by_contra hlt
  obtain ⟨h1, h2, h3⟩ := closing_scalar' hq hq' rfl
  have h4 := scalar_window hD W S h1 (by positivity) (by linarith) h2 (hgap.mono (not_le.mp hlt).le)
  rw [← hqdef] at h4
  exact absurd h3 (not_lt.mpr h4)

/-- Eq. (const) with the sign `<` at the width `w` and the distance `d`, for all `|G| > 0`.
The supplement checks it numerically at `w = g_m`, `d = qt/2`. -/
def ConstCondition (w d : ℝ) : Prop :=
  ∀ G : ℝ, 0 < G → Iout (1 - w / 2) (1 - w / 2 + d) G + Iin (1 + w / 2) (1 + w / 2 - d) G
    < ENNReal.ofReal (2 * Dfac (1 - w / 2 + d) (1 + w / 2 - d) * log (8 / (2 * d)) ^ 2)

/-- Eq. (closed) under Eq. (const). -/
theorem scalar_gap_closed_of_const (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {q g t : ℝ}
    (hqdef : q = qSum (fun G : Λ => ‖W.w G‖ ^ 2)) (hq : 0 < q) (hq' : q ≤ 0.02)
    (ht : 0 < t) (htq : t * exp t = 8 / q)
    (hconst : ConstCondition (gm q t) (q * t / 2))
    (hgap : IsGap (fun k => (S k).E) g) : g ≤ gm q t := by
  by_contra hlt
  have hw := gm_le_one hq hq' ht htq
  have hqt : 0 < q * t := mul_pos hq ht
  have hgm : gm q t = q * t + q * t ^ 2 / 2 := by unfold gm; ring
  have hqt2 : 0 < q * t ^ 2 := by positivity
  have hlog : log (8 / (2 * (q * t / 2))) = t := by
    rw [show 2 * (q * t / 2) = q * t by ring]; exact log_eq_t hq ht htq
  unfold ConstCondition at hconst
  rw [hlog] at hconst
  generalize hwd : gm q t = w at *
  have hef : 1 - w / 2 + q * t / 2 < 1 + w / 2 - q * t / 2 := by linarith
  generalize hDD : Dfac (1 - w / 2 + q * t / 2) (1 + w / 2 - q * t / 2) = DD at *
  have hbd : ∀ G : Λ, (G : E3) ≠ 0 → _ := fun G hG => hconst ‖(G : E3)‖ (norm_pos_iff.2 hG)
  obtain ⟨hs, hlt2⟩ := tsum_lt_of_lt (K := 2 * DD * t ^ 2) (fun G : Λ => by positivity)
    W.summable_sq (hqdef ▸ hq)
    (B := fun G : Λ => (Iout (1 - w / 2) (1 - w / 2 + q * t / 2) ‖(G : E3)‖
      + Iin (1 + w / 2) (1 + w / 2 - q * t / 2) ‖(G : E3)‖).toReal)
    (fun G => ENNReal.toReal_nonneg)
    (fun G hG => (ENNReal.lt_ofReal_iff_toReal_lt (hbd G hG).ne_top).1 (hbd G hG))
  have h := real_of_tsum (fun G : Λ => by positivity) (fun G => ENNReal.toReal_nonneg) hs
    (scalar_gap_sum hD W S hw (by positivity) (by linarith) (hgap.mono (not_le.mp hlt).le) _
      (fun G hG => (ENNReal.ofReal_toReal (hbd G hG).ne_top).ge))
  rw [N0_sub hef, hDD] at h
  rw [← hqdef] at hlt2
  have h3 := h.trans_lt (mul_lt_mul_of_pos_left hlt2 (by positivity))
  refine h3.ne ?_
  rw [hgm]
  field_simp
  ring

/-- Eq. (slaw) of the supplement up to `q = 0.02`, under Eq. (const). -/
theorem scalar_gap_law_of_const (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {q g t : ℝ}
    (hqdef : q = qSum (fun G : Λ => ‖W.w G‖ ^ 2)) (hq : 0 < q) (hq' : q ≤ 0.02)
    (ht : 0 < t) (htq : t * exp t = 8 / q)
    (hconst : ConstCondition (gm q t) (q * t / 2))
    (hgap : IsGap (fun k => (S k).E) g) : g ≤ q * log (1 / q) ^ 2 :=
  (scalar_gap_closed_of_const hD W S hqdef hq hq' ht htq hconst hgap).trans
    (gm_lt_law hq hq' ht htq).le

omit [DiscreteTopology Λ] in
/-- Elementary bound `g ≤ 2c`. -/
theorem scalar_elementary (W : Potential Λ) (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k))
    {g : ℝ} (hg : 0 < g) (hgap : IsGap (fun k => (S k).E) g) : g ≤ 2 * √(cSq W.w) := by
  refine elementary_bound (kin (EuclideanSpace.single 0 1)) W (S _) hg 0 ?_ (hgap _)
  simp [kin]

/-! ## Light -/

/-- Eq. (lcount). -/
theorem light_count (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {a b e f : ℝ}
    (ha : 0 ≤ a) (_hab : a < b) (hae : a < e) (hf : 0 ≤ f) (hfb : f < M.ρ * b) :
    ENNReal.ofReal (2 * N0 f) ≤ ENNReal.ofReal (2 * N0 e) + dos D (fun k => (S k).μ) a b
      + (∑' G : Λ, ENNReal.ofReal (‖M.ζ G‖ ^ 2 * a ^ 2) * FoutE a e G
        + ∑' G : Λ, ENNReal.ofReal (‖M.η G‖ ^ 2) * FinH (M.ρ * b) f G) := by
  have h : ∀ᵐ k ∂volume.restrict D, 2 * numPW (kin (Λ := Λ) k) f
      ≤ 2 * numPW (kin (Λ := Λ) k) e + numLevels (S k).μ (Set.Ioo a b)
        + (sumOutE k M.ζ a e + sumInH k M.η (M.ρ * b) f) := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero (Λ := Λ))] with k hk
    have h1 := light_counting_below M k hk (S k) ha hae
    have h2 := light_counting_above M k hk (S k) hf hfb
    calc 2 * numPW (kin (Λ := Λ) k) f
        ≤ numLevels (S k).μ (Set.Iio b) + sumInH k M.η (M.ρ * b) f := h2
      _ ≤ ((2 * numPW (kin (Λ := Λ) k) e + sumOutE k M.ζ a e) + numLevels (S k).μ (Set.Ioo a b))
            + sumInH k M.η (M.ρ * b) f := by
          gcongr; exact (numLevels_Iio_le _ a b).trans (by gcongr)
      _ = _ := by ring
  have h' := lintegral_mono_ae h
  have hI : ∫⁻ k in D, (2 * numPW (kin (Λ := Λ) k) e + numLevels (S k).μ (Set.Ioo a b)
        + (sumOutE k M.ζ a e + sumInH k M.η (M.ρ * b) f))
      ≤ 2 * (∫⁻ k in D, numPW (kin (Λ := Λ) k) e) + (∫⁻ k in D, numLevels (S k).μ (Set.Ioo a b))
        + ((∫⁻ k in D, sumOutE k M.ζ a e) + ∫⁻ k in D, sumInH k M.η (M.ρ * b) f) := by
    rw [← lintegral_const_mul _ (measurable_numPW e), ← lintegral_add_left (measurable_sumOutE M.ζ a e),
      ← lintegral_add_left ((measurable_numPW e).const_mul 2), ← lintegral_add_right' _ ?_]
    exact ((measurable_sumOutE M.ζ a e).add (measurable_sumInH M.η _ f)).aemeasurable
  rw [lintegral_const_mul _ (measurable_numPW f)] at h'
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ← average_numPW hD hf,
    ← average_numPW hD (ha.trans hae.le), ← average_sumOutE hD M hae, ← average_sumInH hD M hfb, dos,
    ENNReal.ofReal_ofNat]
  calc _ = ENNReal.ofReal (1 / (2 * π) ^ 3) * (2 * ∫⁻ k in D, numPW (kin (Λ := Λ) k) f) := by ring
    _ ≤ _ := mul_le_mul_right (h'.trans hI) _
    _ = _ := by ring

/-- Eq. (lcount) for a gap of width `w`, with any bound `B` of `a² I_out^{(e)} + I_in^{(h)}`. -/
theorem light_gap_sum (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {w d : ℝ} (hw0 : 0 < w) (hw : w ≤ 1) (hd : 0 < d)
    (hf : 0 ≤ M.ρ * (1 + w / 2) - d) (hgap : IsGap (fun k => (S k).μ) w) (B : Λ → ℝ)
    (hB : ∀ G : Λ, (G : E3) ≠ 0 →
      ENNReal.ofReal ((1 - w / 2) ^ 2) * IoutE (1 - w / 2) (1 - w / 2 + d) ‖(G : E3)‖
      + IinH (M.ρ * (1 + w / 2)) (M.ρ * (1 + w / 2) - d) ‖(G : E3)‖ ≤ ENNReal.ofReal (B G)) :
    ENNReal.ofReal (2 * N0 (M.ρ * (1 + w / 2) - d) - 2 * N0 (1 - w / 2 + d))
      ≤ ENNReal.ofReal (1 / (16 * π ^ 2)) *
        ∑' G : Λ, ENNReal.ofReal (M.m G / ‖(G : E3)‖ * B G) := by
  have h := light_count hD M S (a := 1 - w / 2) (b := 1 + w / 2) (e := 1 - w / 2 + d)
    (f := M.ρ * (1 + w / 2) - d) (by linarith) (by linarith) (by linarith) hf (by linarith)
  rw [dos_eq_zero hgap, add_zero] at h
  refine (ofReal_sub_le (mul_nonneg zero_le_two (N0_nonneg (by linarith))) h).trans ?_
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun G => ?_
  by_cases hG : (G : E3) = 0
  · have : G = 0 := Subtype.ext hG
    simp [this, M.ζ_zero, M.η_zero]
  have hg : 0 < ‖(G : E3)‖ := norm_pos_iff.2 hG
  have hm := M.m_nonneg G
  rw [FoutE_eq _ _ _ hG, FinH_eq _ _ _ hG]
  calc _ ≤ ENNReal.ofReal (M.m G * (1 - w / 2) ^ 2) * (ENNReal.ofReal (1 / (16 * π ^ 2 * ‖(G : E3)‖)) *
            IoutE (1 - w / 2) (1 - w / 2 + d) ‖(G : E3)‖)
          + ENNReal.ofReal (M.m G) * (ENNReal.ofReal (1 / (16 * π ^ 2 * ‖(G : E3)‖)) *
            IinH (M.ρ * (1 + w / 2)) (M.ρ * (1 + w / 2) - d) ‖(G : E3)‖) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ENNReal.ofReal (M.m G) * ENNReal.ofReal (1 / (16 * π ^ 2 * ‖(G : E3)‖)) *
          (ENNReal.ofReal ((1 - w / 2) ^ 2) * IoutE (1 - w / 2) (1 - w / 2 + d) ‖(G : E3)‖
            + IinH (M.ρ * (1 + w / 2)) (M.ρ * (1 + w / 2) - d) ‖(G : E3)‖) := by
        rw [ENNReal.ofReal_mul hm]; ring
    _ ≤ _ := mul_le_mul_right (hB G hG) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The count at a window of width `w`, with bounds uniform in `G`. -/
theorem light_window (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {w : ℝ} (hgap : IsGap (fun k => (S k).μ) w) (d : ℝ) :
    ¬ LightClosing (qSum M.m) w (1 - M.ρ) d := by
  rintro ⟨hd, hd20, hw, he1, hef, hlt⟩
  rw [sub_sub_cancel] at hef hlt
  have hρ := rho_le_one M
  have hβ1 : M.ρ * (1 + w / 2) - (1 - w / 2) > 2 * d := by linarith
  have hw0 : 0 < w := by
    by_contra hw0
    nlinarith [M.ρ_pos, mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 (not_lt.1 hw0))]
  have hf : 0 ≤ M.ρ * (1 + w / 2) - d := by linarith
  have ha : 0 ≤ 1 - w / 2 := by linarith
  generalize hβ : M.ρ * (1 + w / 2) = β at *
  have hs := summable_div_norm M.m_nonneg M.m_summable
  have hB0 : 0 ≤ 2 * ((1 - w / 2) ^ 2 * (log (9 / d) ^ 2 + 4 * π ^ 2 / 3)
      + (β - d) ^ 2 * log (β / d) ^ 2) := by positivity
  have hsum := light_gap_sum hD M S hw0 hw hd (hβ ▸ hf) hgap
    (fun _ => 2 * ((1 - w / 2) ^ 2 * (log (9 / d) ^ 2 + 4 * π ^ 2 / 3)
      + (β - d) ^ 2 * log (β / d) ^ 2)) (fun G hG => by
      have hG' : 0 < ‖(G : E3)‖ := norm_pos_iff.2 hG
      have h1 := Iout_le_uniform (a := 1 - w / 2) (e := 1 - w / 2 + d) (by linarith) (by linarith)
        (by linarith) (by linarith) hG'
      have h2 := Iin_le (b := β) (f := β - d) hf (by linarith) ‖(G : E3)‖
      have h3 := IoutE_le (a := 1 - w / 2) (e := 1 - w / 2 + d) ha (by linarith) ‖(G : E3)‖
      have h4 := IinH_le (β := β) (f := β - d) hf (by linarith) ‖(G : E3)‖
      rw [show 1 - w / 2 + d - (1 - w / 2) = d by ring] at h1
      rw [sub_sub_cancel] at h2
      rw [hβ]
      calc _ ≤ ENNReal.ofReal ((1 - w / 2) ^ 2)
              * (2 * ENNReal.ofReal (log (9 / d) ^ 2 + 4 * π ^ 2 / 3))
            + ENNReal.ofReal (2 * (β - d) ^ 2) * ENNReal.ofReal (log (β / d) ^ 2) :=
            add_le_add (mul_le_mul_right (h3.trans (mul_le_mul_right h1 _)) _)
              (h4.trans (mul_le_mul_right h2 _))
        _ = _ := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring)
  have h := real_of_tsum M.m_nonneg (fun _ => hB0) (hs.mul_right _) hsum
  rw [hβ, tsum_mul_right, ← mul_sub, N0_sub hef] at h
  have h5 := mul_le_mul_of_nonneg_left (Dfac_ge_sqrt (by linarith : 0 ≤ 1 - w / 2 + d) hef)
    (sub_nonneg.2 hef.le)
  rw [← qSum] at h
  have h6 : (β - d - (1 - w / 2 + d)) * Dfac (1 - w / 2 + d) (β - d)
      ≤ qSum M.m / 4 * ((1 - w / 2) ^ 2 * (log (9 / d) ^ 2 + 4 * π ^ 2 / 3)
        + (β - d) ^ 2 * log (β / d) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * π ^ 2)
    refine (Eq.le ?_).trans (this.trans_eq ?_)
    · field_simp
      ring
    · field_simp
      ring
  linarith

/-- **Light.** `g ≤ q ln²(1/q)`, `g` the relative width in `ω²`, for `0 < q ≤ 0.008` and
`∑ m_G ≤ 2.5 q`, i.e. `⟨k₀/|G|⟩ ≥ 0.4`. -/
theorem light_gap_law (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {q g : ℝ} (hqdef : q = qSum M.m) (hq : 0 < q)
    (hq' : q ≤ 0.008) (hmean : ∑' G : Λ, M.m G ≤ 2.5 * q)
    (hgap : IsGap (fun k => (S k).μ) g) : g ≤ q * log (1 / q) ^ 2 := by
  by_contra hlt
  refine light_window hD M S (hgap.mono (not_le.mp hlt).le) (5 / 2 * q) ?_
  rw [← hqdef]
  exact closing_light hq hq' (by linarith [rho_le_one M]) ((one_sub_rho_le_m M).trans hmean) rfl

/-- **Light.** `g ≤ 1.2 q ln²(1/q)` for `0 < q ≤ 0.02`. -/
theorem light_gap_law' (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {q g : ℝ} (hqdef : q = qSum M.m) (hq : 0 < q)
    (hq' : q ≤ 0.02) (hmean : ∑' G : Λ, M.m G ≤ 2.5 * q)
    (hgap : IsGap (fun k => (S k).μ) g) : g ≤ 1.2 * (q * log (1 / q) ^ 2) := by
  by_contra hlt
  refine light_window hD M S (hgap.mono (not_le.mp hlt).le) (5 / 2 * q) ?_
  rw [← hqdef]
  exact closing_light' hq hq' (by linarith [rho_le_one M]) ((one_sub_rho_le_m M).trans hmean) rfl

/-- Eq. (lconst) with the sign `<`; `δ = 1-ρ`. -/
def LightConstCondition (w δ d : ℝ) : Prop :=
  let a := 1 - w / 2
  let β := (1 - δ) * (1 + w / 2)
  ∀ G : ℝ, 0 < G → ENNReal.ofReal (a ^ 2) * IoutE a (a + d) G + IinH β (β - d) G
    < ENNReal.ofReal (4 * Dfac (a + d) (β - d) * log (3.2 / (2 * d)) ^ 2)

/-- The width at which Eq. (lshort) is an equality for `2d = qt`. -/
def gl (q t δ : ℝ) : ℝ := (δ + q / 2 * t * (t + 2)) / (1 - δ / 2)

/-- The statement of the supplement for light up to `q = 0.02`, under Eq. (lconst). -/
theorem light_gap_law_of_const (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {q g t : ℝ} (hqdef : q = qSum M.m) (hq : 0 < q)
    (hq' : q ≤ 0.02) (hmean : ∑' G : Λ, M.m G ≤ 2.5 * q)
    (ht : 0 < t) (htq : t * exp t = 3.2 / q)
    (hconst : LightConstCondition (gl q t (1 - M.ρ)) (1 - M.ρ) (q * t / 2))
    (hgap : IsGap (fun k => (S k).μ) g) : g ≤ 0.9 * (q * log (1 / q) ^ 2) := by
  have hρ := rho_le_one M
  have hδ : 1 - M.ρ ≤ 2.5 * q := (one_sub_rho_le_m M).trans hmean
  have hqt : 0 < q * t := mul_pos hq ht
  have hqt2 : 0 < q * t ^ 2 := by positivity
  have hnum : 0 < q / 2 * t * (t + 2) := by positivity
  have hle : gl q t (1 - M.ρ) ≤ (2.5 * q + q / 2 * t * (t + 2)) / (1 - 1.25 * q) := by
    unfold gl
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hlaw := lclosed_lt_law hq hq' ht htq
  by_contra hlt
  have hw : gl q t (1 - M.ρ) ≤ 1 := by
    have h2 := mul_log_sq_mono hq hq' (by linarith [log_inv_02.1])
    have h3 : (0.02 : ℝ) * log (1 / 0.02) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by linarith [log_inv_02.1]) log_inv_02.2.le 2
      linarith
    linarith [h2.trans h3]
  have hw0 : 0 < gl q t (1 - M.ρ) := by
    unfold gl; exact div_pos (by linarith) (by linarith)
  have hgl : gl q t (1 - M.ρ) * (1 - (1 - M.ρ) / 2) = (1 - M.ρ) + q / 2 * t * (t + 2) := by
    unfold gl; exact div_mul_cancel₀ _ (by linarith [M.ρ_pos])
  have hgap' : IsGap (fun k => (S k).μ) (gl q t (1 - M.ρ)) := hgap.mono (by linarith)
  have hlog : log (3.2 / (2 * (q * t / 2))) = t := by
    rw [show 2 * (q * t / 2) = q * t by ring]; exact log_eq_t hq ht htq
  simp only [LightConstCondition, hlog, sub_sub_cancel] at hconst
  generalize gl q t (1 - M.ρ) = w at *
  have hdiff : M.ρ * (1 + w / 2) - q * t / 2 - (1 - w / 2 + q * t / 2) = q * t ^ 2 / 2 := by
    linarith
  have hef : 1 - w / 2 + q * t / 2 < M.ρ * (1 + w / 2) - q * t / 2 := by linarith
  generalize hDD : Dfac (1 - w / 2 + q * t / 2) (M.ρ * (1 + w / 2) - q * t / 2) = DD at *
  have hbd : ∀ G : Λ, (G : E3) ≠ 0 → _ := fun G hG => hconst ‖(G : E3)‖ (norm_pos_iff.2 hG)
  obtain ⟨hs, hlt2⟩ := tsum_lt_of_lt (K := 4 * DD * t ^ 2) M.m_nonneg M.m_summable (hqdef ▸ hq)
    (B := fun G : Λ => (ENNReal.ofReal ((1 - w / 2) ^ 2)
        * IoutE (1 - w / 2) (1 - w / 2 + q * t / 2) ‖(G : E3)‖
      + IinH (M.ρ * (1 + w / 2)) (M.ρ * (1 + w / 2) - q * t / 2) ‖(G : E3)‖).toReal)
    (fun G => ENNReal.toReal_nonneg)
    (fun G hG => (ENNReal.lt_ofReal_iff_toReal_lt (hbd G hG).ne_top).1 (hbd G hG))
  have h := real_of_tsum M.m_nonneg (fun G => ENNReal.toReal_nonneg) hs
    (light_gap_sum hD M S hw0 hw (by positivity) (by linarith) hgap' _
      (fun G hG => (ENNReal.ofReal_toReal (hbd G hG).ne_top).ge))
  rw [← mul_sub, N0_sub hef, hDD, hdiff] at h
  rw [← hqdef] at hlt2
  have h3 := h.trans_lt (mul_lt_mul_of_pos_left hlt2 (by positivity))
  refine h3.ne ?_
  field_simp
  ring

/-! ## The theorems joined -/

/-- **Upper bound on the width of a complete gap, scalar waves**, for `0 < q ≤ 0.02`: constant 1.2,
constant 1 if `q ≤ 0.01`, and in addition the elementary bound `2c`. No numerically checked condition enters. -/
theorem scalar_gap_bound (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ)
    (S : ∀ k, BlochStates (kin (Λ := Λ) k) W.w (J k)) {q g : ℝ}
    (hqdef : q = qSum (fun G : Λ => ‖W.w G‖ ^ 2)) (hq : 0 < q) (hq' : q ≤ 0.02) (hg : 0 < g)
    (hgap : IsGap (fun k => (S k).E) g) :
    g ≤ min ((if q ≤ 0.01 then 1 else 1.2) * (q * log (1 / q) ^ 2)) (2 * √(cSq W.w)) := by
  refine le_min ?_ (scalar_elementary W S hg hgap)
  split_ifs with h
  · rw [one_mul]; exact scalar_gap_law hD W S hqdef hq h hgap
  · exact scalar_gap_law' hD W S hqdef hq hq' hgap

/-- **Upper bound on the width of a complete gap, light**, for `0 < q ≤ 0.02` and
`∑ m_G ≤ 2.5 q`: constant 1.2, and constant 1 if `q ≤ 0.008`. No numerically checked condition enters. -/
theorem light_gap_bound (hD : IsAddFundamentalDomain Λ D volume) (M : Dielectric Λ)
    (S : ∀ k, LightModes M k (J k)) {q g : ℝ} (hqdef : q = qSum M.m) (hq : 0 < q)
    (hq' : q ≤ 0.02) (hmean : ∑' G : Λ, M.m G ≤ 2.5 * q)
    (hgap : IsGap (fun k => (S k).μ) g) :
    g ≤ (if q ≤ 0.008 then 1 else 1.2) * (q * log (1 / q) ^ 2) := by
  split_ifs with h
  · rw [one_mul]; exact light_gap_law hD M S hqdef hq h hmean hgap
  · exact light_gap_law' hD M S hqdef hq hq' hmean hgap

end GapBound
