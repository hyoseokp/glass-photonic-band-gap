import GapBound.Counting

/-!
# Average over the Brillouin zone and the variables `u, v`

`D` is any fundamental domain of the reciprocal lattice `Λ` (the zone).
-/

open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace GapBound

variable {Λ : AddSubgroup E3} [DiscreteTopology Λ] {D : Set E3}

/-- Finitely many plane waves have `p² < f`. -/
theorem finite_kin_lt (k : E3) (f : ℝ) : {K : Λ | kin k K < f}.Finite := by
  have h1 : (Metric.closedBall (-k) √f ∩ (Λ : Set E3)).Finite :=
    Metric.finite_isBounded_inter_isClosed (isDiscrete_iff_discreteTopology.2 ‹_›)
      Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
  refine (h1.preimage (f := fun K : Λ => (K : E3)) Subtype.val_injective.injOn).subset ?_
  intro K hK
  refine ⟨?_, K.2⟩
  rw [mem_closedBall_iff_norm, sub_neg_eq_add, add_comm]
  exact Real.le_sqrt_of_sq_le (le_of_lt hK)

/-- `∫_zone ∑_K h(k+K) = ∫ h` for measurable `h`. -/
theorem zone_lintegral (hD : IsAddFundamentalDomain Λ D volume)
    (h : E3 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ k in D, ∑' K : Λ, h (k + (K : E3)) = ∫⁻ p, h p := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  rw [lintegral_tsum (f := fun (K : Λ) k => h (k + (K : E3)))
      (fun K => (hh.comp (measurable_add_const (K : E3))).aemeasurable),
    hD.lintegral_eq_tsum'' h]
  exact tsum_congr fun K => by simp [AddSubgroup.vadd_def, add_comm]

/-- Average of a double sum over plane waves: `∑_K ∑_K'` becomes `∑_G ∫ d³p`. -/
theorem average_double (hD : IsAddFundamentalDomain Λ D volume)
    (c : Λ → ℝ≥0∞) (hc : ∀ G, c (-G) = c G) (Φ : E3 → E3 → ℝ≥0∞)
    (hΦ : ∀ G, Measurable fun p => Φ p (p + G)) :
    ∫⁻ k in D, ∑' K : Λ, ∑' K' : Λ, c (K - K') * Φ (k + (K : E3)) (k + (K' : E3))
      = ∑' G : Λ, c G * ∫⁻ p, Φ p (p + (G : E3)) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have e : ∀ k : E3, ∑' K : Λ, ∑' K' : Λ, c (K - K') * Φ (k + (K : E3)) (k + (K' : E3))
      = ∑' G : Λ, ∑' K : Λ, c G * Φ (k + (K : E3)) (k + (K : E3) + (G : E3)) := by
    intro k
    conv_rhs => rw [tsum_comm]
    refine tsum_congr fun K => ?_
    rw [← (Equiv.addLeft K).tsum_eq]
    refine tsum_congr fun G => ?_
    simp only [Equiv.coe_addLeft, sub_add_cancel_left, hc, AddSubgroup.coe_add, add_assoc]
  simp only [e]
  have hm : ∀ G : Λ, Measurable fun p : E3 => c G * Φ p (p + (G : E3)) :=
    fun G => (hΦ G).const_mul _
  rw [lintegral_tsum (f := fun (G : Λ) (k : E3) =>
    ∑' K : Λ, c G * Φ (k + (K : E3)) (k + (K : E3) + (G : E3))) (fun G => (Measurable.tsum fun (K : Λ) =>
    (hm G).comp (measurable_add_const (K : E3))).aemeasurable)]
  refine tsum_congr fun G => ?_
  rw [zone_lintegral hD (fun p => c G * Φ p (p + (G : E3))) (hm G),
    lintegral_const_mul _ (hΦ G)]

theorem ite_eq_indicator {X : Type*} (s : Set X) (g : X → ℝ≥0∞) (pt : X) (P : Prop) [Decidable P]
    (hP : P ↔ pt ∈ s) (x c y : ℝ) (hc : 0 ≤ c) (hy : g pt = ENNReal.ofReal y) (hx : x = c * y) :
    (if P then ENNReal.ofReal x else 0) = ENNReal.ofReal c * s.indicator g pt := by
  by_cases h : P
  · rw [ite_eq_left h, Set.indicator_of_mem (hP.1 h), hy, hx, ENNReal.ofReal_mul hc]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun h' => h (hP.2 h')), mul_zero]

/-- `average_double` with a restriction `s` on the pairs of wave vectors. -/
theorem average_double_restrict (hD : IsAddFundamentalDomain Λ D volume) (c : Λ → ℝ≥0∞) (hc : ∀ G, c (-G) = c G)
    (s : Set (E3 × E3)) (hs : MeasurableSet s) (g : E3 × E3 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ k in D, ∑' K : Λ, ∑' K' : Λ, c (K - K') * s.indicator g (k + (K : E3), k + (K' : E3))
      = ∑' G : Λ, c G * ∫⁻ p in {p : E3 | (p, p + (G : E3)) ∈ s}, g (p, p + (G : E3)) := by
  rw [average_double hD c hc (fun p p' => s.indicator g (p, p'))
    (fun G => (hg.indicator hs).comp (by fun_prop : Measurable fun p : E3 => (p, p + G)))]
  refine tsum_congr fun G => ?_
  have hs' : MeasurableSet {p : E3 | (p, p + (G : E3)) ∈ s} :=
    hs.preimage (by fun_prop : Measurable fun p : E3 => (p, p + (G : E3)))
  rw [← lintegral_indicator hs']
  rfl

/-- Average of `N_k(e)`: the free states per volume. -/
theorem average_numPW (hD : IsAddFundamentalDomain Λ D volume) {e : ℝ} (he : 0 ≤ e) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, numPW (kin (Λ := Λ) k) e
      = ENNReal.ofReal (N0 e) := by
  have hs : MeasurableSet {p : E3 | ‖p‖ ^ 2 < e} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h1 : ∀ k : E3, numPW (kin (Λ := Λ) k) e
      = ∑' K : Λ, {p : E3 | ‖p‖ ^ 2 < e}.indicator (fun _ => (1 : ℝ≥0∞)) (k + (K : E3)) := by
    intro k
    rw [numPW, ← ENNReal.tsum_set_one, tsum_subtype {K : Λ | kin k K < e} (fun _ => (1 : ℝ≥0∞))]
    rfl
  have hball : {p : E3 | ‖p‖ ^ 2 < e} = Metric.ball 0 √e := by
    ext p
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg p)]; rfl
  simp only [h1]
  rw [zone_lintegral hD _ (measurable_const.indicator hs), lintegral_indicator hs,
    setLIntegral_const, one_mul, hball, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (sqrt_nonneg e), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : e ^ (3 / 2 : ℝ) = √e ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul he]; norm_num
  rw [N0, h3]
  field_simp
  ring

theorem average_sumOut (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ) (a e : ℝ) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, sumOut (kin (Λ := Λ) k) W.w a e
      = ∑' G : Λ, ENNReal.ofReal (‖W.w G‖ ^ 2) * Fout a e G := by
  have hs : MeasurableSet {x : E3 × E3 | e ≤ ‖x.1‖ ^ 2 ∧ e ≤ ‖x.2‖ ^ 2} :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun x : E3 × E3 => ‖x.1‖ ^ 2)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun x : E3 × E3 => ‖x.2‖ ^ 2))
  have hg : Measurable fun x : E3 × E3 => ENNReal.ofReal
      (1 / ((‖x.1‖ ^ 2 - a) * (‖x.2‖ ^ 2 - a))) := by fun_prop
  have h := average_double_restrict hD (fun G => ENNReal.ofReal (‖W.w G‖ ^ 2))
    (fun G => by simp [W.w_neg]) _ hs _ hg
  have e1 : ∀ k : E3, sumOut (kin (Λ := Λ) k) W.w a e = _ := fun k =>
    tsum_congr fun K => tsum_congr fun K' =>
      ite_eq_indicator {x : E3 × E3 | e ≤ ‖x.1‖ ^ 2 ∧ e ≤ ‖x.2‖ ^ 2}
        (fun x => ENNReal.ofReal (1 / ((‖x.1‖ ^ 2 - a) * (‖x.2‖ ^ 2 - a))))
        (k + (K : E3), k + (K' : E3)) _ Iff.rfl _ (‖W.w (K - K')‖ ^ 2) _ (by positivity) rfl
        (by simp only [kin]; ring)
  simp only [e1]
  rw [h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun G => ?_
  rw [mul_left_comm]
  simp only [Fout, Set.mem_ofPred_eq]

theorem average_sumIn (hD : IsAddFundamentalDomain Λ D volume) (W : Potential Λ) (b f : ℝ) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, sumIn (kin (Λ := Λ) k) W.w b f
      = ∑' G : Λ, ENNReal.ofReal (‖W.w G‖ ^ 2) * Fin' b f G := by
  have hs : MeasurableSet {x : E3 × E3 | ‖x.1‖ ^ 2 < f ∧ ‖x.2‖ ^ 2 < f} :=
    (measurableSet_lt (by fun_prop : Measurable fun x : E3 × E3 => ‖x.1‖ ^ 2) measurable_const).inter
      (measurableSet_lt (by fun_prop : Measurable fun x : E3 × E3 => ‖x.2‖ ^ 2) measurable_const)
  have hg : Measurable fun x : E3 × E3 => ENNReal.ofReal
      (1 / ((b - ‖x.1‖ ^ 2) * (b - ‖x.2‖ ^ 2))) := by fun_prop
  have h := average_double_restrict hD (fun G => ENNReal.ofReal (‖W.w G‖ ^ 2))
    (fun G => by simp [W.w_neg]) _ hs _ hg
  have e1 : ∀ k : E3, sumIn (kin (Λ := Λ) k) W.w b f = _ := fun k =>
    tsum_congr fun K => tsum_congr fun K' =>
      ite_eq_indicator {x : E3 × E3 | ‖x.1‖ ^ 2 < f ∧ ‖x.2‖ ^ 2 < f}
        (fun x => ENNReal.ofReal (1 / ((b - ‖x.1‖ ^ 2) * (b - ‖x.2‖ ^ 2))))
        (k + (K : E3), k + (K' : E3)) _ Iff.rfl _ (‖W.w (K - K')‖ ^ 2) _ (by positivity) rfl
        (by simp only [kin]; ring)
  simp only [e1]
  rw [h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun G => ?_
  rw [mul_left_comm]
  simp only [Fin', Set.mem_ofPred_eq]

/-! ## The variables `u = p²`, `v = |p+G|²` -/

/-- Integration over a plane in polar coordinates: `dx dy = π dw`, `w = x²+y²`. -/
theorem lintegral_plane (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ℝ × ℝ, f (y.1 ^ 2 + y.2 ^ 2) = ENNReal.ofReal π * ∫⁻ w in Ici (0 : ℝ), f w := by
  have himg : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext w
    refine ⟨?_, fun hw => ⟨√w, Real.sqrt_pos.2 hw, Real.sq_sqrt (le_of_lt hw)⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact pow_pos (show (0 : ℝ) < r from hr) 2
  have hsub : ∫⁻ w in Ioi (0 : ℝ), f w
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r| * f (r ^ 2) := by
    conv_lhs => rw [← himg]
    refine lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun r _ => by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt) ?_ f
    intro r hr s hs h
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hs) two_ne_zero).1 h
  have hm : Measurable fun r : ℝ => ENNReal.ofReal r * f (r ^ 2) :=
    ENNReal.measurable_ofReal.mul (hf.comp (by fun_prop))
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have e1 : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • f ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)
      = ENNReal.ofReal p.1 * f (p.1 ^ 2) := by
    intro p
    have : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [sin_sq_add_cos_sq p.2]
    simp only [polarCoord_symm_apply, smul_eq_mul, this]
  simp only [e1]
  rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 ^ 2))
    (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, hsub, mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith [pi_pos]),
    ← ENNReal.ofReal_mul pi_pos.le, abs_of_pos (by linarith)]
  congr 2
  ring

/-- The strip as a condition on `z = p·G/|G|`: `z² ≤ u` with `v = u + 2z|G| + |G|²`. -/
theorem mem_strip_iff {g : ℝ} (hg : 0 < g) (x : ℝ × ℝ) :
    x ∈ strip g ↔ (x.2 - x.1 - g ^ 2) ^ 2 ≤ 4 * g ^ 2 * x.1 := by
  obtain ⟨u, v⟩ := x
  simp only [strip, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hv, h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    have e1 := Real.sq_sqrt hu
    have e2 := Real.sq_sqrt hv
    have hU := sqrt_nonneg u
    have hV := sqrt_nonneg v
    generalize √u = U at *
    generalize √v = V at *
    subst e1 e2
    have a1 : V ^ 2 ≤ (U + g) ^ 2 := pow_le_pow_left₀ hV (by linarith) 2
    have a2 : (U - g) ^ 2 ≤ V ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have := abs_le_of_sq_le_sq' (a := V ^ 2 - U ^ 2 - g ^ 2) (b := 2 * g * U)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
  · intro h
    have hu : 0 ≤ u := by
      have : 0 ≤ 4 * g ^ 2 * u := (sq_nonneg _).trans h
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have hU := sqrt_nonneg u
    have e1 := Real.sq_sqrt hu
    have hb : |v - u - g ^ 2| ≤ 2 * g * √u := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, e1]; linarith
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have a1 : v ≤ (√u + g) ^ 2 := by nlinarith
    have a2 : (√u - g) ^ 2 ≤ v := by nlinarith
    have hv : 0 ≤ v := (sq_nonneg _).trans a2
    have c1 : √v ≤ √u + g := Real.sqrt_le_iff.2 ⟨by positivity, a1⟩
    have c2 : |√u - g| ≤ √v := Real.abs_le_sqrt a2
    obtain ⟨c3, c4⟩ := abs_le.1 c2
    exact ⟨hu, hv, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- Substitution `v = 2gz + c` on the line. -/
theorem lintegral_line {g : ℝ} (hg : 0 < g) (c : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ z : ℝ, F (2 * g * z + c) = ENNReal.ofReal (1 / (2 * g)) * ∫⁻ v : ℝ, F v := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun z : ℝ => 2 * g * z + c)
    (f' := fun _ => 2 * g) MeasurableSet.univ
    (fun z _ => (((hasDerivAt_id z).const_mul (2 * g)).add_const c).hasDerivWithinAt.congr_deriv
      (mul_one _))
    (fun x _ y _ hxy => by
      have : 2 * g * x = 2 * g * y := by simpa using hxy
      exact mul_left_cancel₀ (by positivity) this) F
  have himg : (fun z : ℝ => 2 * g * z + c) '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact fun v => ⟨(v - c) / (2 * g), by field_simp; ring⟩
  rw [himg] at h
  simp only [Measure.restrict_univ] at h
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]

/-- `d³p = π du dv / (2|G|)` on the strip: for every measurable function of `p²` and `|p+G|²`.
Proof: split `p` into the component along `G` and the plane across it, polar coordinates in the
plane, then two linear substitutions. -/
theorem lintegral_uv (G : E3) (hG : G ≠ 0) (Φ : ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ p : E3, Φ (‖p‖ ^ 2, ‖p + G‖ ^ 2)
      = ENNReal.ofReal (π / (2 * ‖G‖)) * ∫⁻ x in strip ‖G‖, Φ x := by
  have hg : 0 < ‖G‖ := norm_pos_iff.2 hG
  -- an orthonormal basis with the first vector along `G`
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
    (ι := Fin 3) (by simp) (v := fun _ => ‖G‖⁻¹ • G) (s := {0})
    (by
      refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      simp [norm_smul, hg.ne'])
  have hb0 : b 0 = ‖G‖⁻¹ • G := hb 0 rfl
  -- the integrand in the coordinates `z = x 0`, `w = (x 1)² + (x 2)²`
  let Ψ : ℝ → ℝ → ℝ≥0∞ := fun z w => Φ (z ^ 2 + w, z ^ 2 + w + 2 * z * ‖G‖ + ‖G‖ ^ 2)
  have hΨ : Measurable (Function.uncurry Ψ) := hΦ.comp (by fun_prop)
  have hp : ∀ p : E3, Φ (‖p‖ ^ 2, ‖p + G‖ ^ 2)
      = Ψ (b.repr p 0) ((b.repr p 1) ^ 2 + (b.repr p 2) ^ 2) := by
    intro p
    have e1 : ‖p‖ ^ 2 = b.repr p 0 ^ 2 + (b.repr p 1 ^ 2 + b.repr p 2 ^ 2) := by
      rw [← b.repr.norm_map p, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have e2 : inner ℝ p G = b.repr p 0 * ‖G‖ := by
      rw [b.repr_apply_apply, hb0, real_inner_smul_left, real_inner_comm]
      field_simp
    have e3 : ‖p + G‖ ^ 2 = ‖p‖ ^ 2 + 2 * b.repr p 0 * ‖G‖ + ‖G‖ ^ 2 := by
      rw [norm_add_sq_real, e2]; ring
    simp only [Ψ]
    rw [e3, e1]
  simp only [hp]
  have s1 := (b.repr.measurePreserving).lintegral_comp_emb b.repr.toMeasurableEquiv.measurableEmbedding
    (fun x : E3 => Ψ (x 0) (x 1 ^ 2 + x 2 ^ 2))
  have s2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun x : Fin 3 → ℝ => Ψ (x 0) (x 1 ^ 2 + x 2 ^ 2))
  have s3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun x : ℝ × (Fin 2 → ℝ) => Ψ x.1 (x.2 0 ^ 2 + x.2 1 ^ 2))
  have s4 : ∀ z : ℝ, _ := fun z => (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun y : ℝ × ℝ => Ψ z (y.1 ^ 2 + y.2 ^ 2))
  have hset : MeasurableSet {x : ℝ × ℝ | (x.2 - x.1 - ‖G‖ ^ 2) ^ 2 ≤ 4 * ‖G‖ ^ 2 * x.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hstrip : strip ‖G‖ = {x : ℝ × ℝ | (x.2 - x.1 - ‖G‖ ^ 2) ^ 2 ≤ 4 * ‖G‖ ^ 2 * x.1} :=
    Set.ext fun x => mem_strip_iff hg x
  have hF : Measurable ((strip ‖G‖).indicator Φ) := hΦ.indicator (hstrip ▸ hset)
  calc ∫⁻ p : E3, Ψ (b.repr p 0) ((b.repr p 1) ^ 2 + (b.repr p 2) ^ 2)
      = ∫⁻ x : E3, Ψ (x 0) (x 1 ^ 2 + x 2 ^ 2) := s1
    _ = ∫⁻ x : Fin 3 → ℝ, Ψ (x 0) (x 1 ^ 2 + x 2 ^ 2) := s2
    _ = ∫⁻ x : ℝ × (Fin 2 → ℝ), Ψ x.1 (x.2 0 ^ 2 + x.2 1 ^ 2) := s3
    _ = ∫⁻ z : ℝ, ∫⁻ y : Fin 2 → ℝ, Ψ z (y 0 ^ 2 + y 1 ^ 2) := by
        rw [Measure.volume_eq_prod, lintegral_prod
          (fun x : ℝ × (Fin 2 → ℝ) => Ψ x.1 (x.2 0 ^ 2 + x.2 1 ^ 2)) (hΨ.comp (by fun_prop :
          Measurable fun x : ℝ × (Fin 2 → ℝ) => (x.1, x.2 0 ^ 2 + x.2 1 ^ 2))).aemeasurable]
    _ = ∫⁻ z : ℝ, ∫⁻ y : ℝ × ℝ, Ψ z (y.1 ^ 2 + y.2 ^ 2) := lintegral_congr fun z => s4 z
    _ = ∫⁻ z : ℝ, ENNReal.ofReal π * ∫⁻ w in Ici (0 : ℝ), Ψ z w :=
        lintegral_congr fun z => lintegral_plane (Ψ z) (hΨ.comp measurable_prodMk_left)
    _ = ENNReal.ofReal π * ∫⁻ z : ℝ, ∫⁻ w in Ici (0 : ℝ), Ψ z w :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal π * ∫⁻ z : ℝ, ∫⁻ u : ℝ,
          (strip ‖G‖).indicator Φ (u, 2 * ‖G‖ * z + (u + ‖G‖ ^ 2)) := by
        congr 1
        refine lintegral_congr fun z => ?_
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_sub_right_eq_self _ (z ^ 2)]
        refine lintegral_congr fun u => ?_
        have hiff : u - z ^ 2 ∈ Ici (0 : ℝ) ↔ (u, 2 * ‖G‖ * z + (u + ‖G‖ ^ 2)) ∈ strip ‖G‖ := by
          rw [mem_strip_iff hg, mem_Ici, sub_nonneg]
          have : (2 * ‖G‖ * z + (u + ‖G‖ ^ 2) - u - ‖G‖ ^ 2) ^ 2 = 4 * ‖G‖ ^ 2 * z ^ 2 := by ring
          simp only [this]
          exact (mul_le_mul_iff_right₀ (by positivity)).symm
        by_cases hu : u - z ^ 2 ∈ Ici (0 : ℝ)
        · rw [indicator_of_mem hu, indicator_of_mem (hiff.1 hu)]
          simp only [Ψ]
          congr 2 <;> ring
        · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hiff.2 h))]
    _ = ENNReal.ofReal π * ∫⁻ u : ℝ, ∫⁻ z : ℝ,
          (strip ‖G‖).indicator Φ (u, 2 * ‖G‖ * z + (u + ‖G‖ ^ 2)) := by
        rw [lintegral_lintegral_swap]
        exact (hF.comp (by fun_prop : Measurable fun x : ℝ × ℝ =>
          (x.2, 2 * ‖G‖ * x.1 + (x.2 + ‖G‖ ^ 2)))).aemeasurable
    _ = ENNReal.ofReal π * ∫⁻ u : ℝ, ENNReal.ofReal (1 / (2 * ‖G‖)) *
          ∫⁻ v : ℝ, (strip ‖G‖).indicator Φ (u, v) := by
        congr 1
        exact lintegral_congr fun u =>
          lintegral_line hg _ fun v => (strip ‖G‖).indicator Φ (u, v)
    _ = ENNReal.ofReal (π / (2 * ‖G‖)) * ∫⁻ x in strip ‖G‖, Φ x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul pi_pos.le, mul_one_div, ← lintegral_indicator (hstrip ▸ hset),
          Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]

/-- `F = I/(16π²|G|)` for any integrand that depends on `u, v` only. -/
theorem F_eq_I (G : E3) (hG : G ≠ 0) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (Φ : ℝ × ℝ → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) *
        ∫⁻ p in {p : E3 | (‖p‖ ^ 2, ‖p + G‖ ^ 2) ∈ s}, Φ (‖p‖ ^ 2, ‖p + G‖ ^ 2)
      = ENNReal.ofReal (1 / (16 * π ^ 2 * ‖G‖)) * ∫⁻ x in strip ‖G‖ ∩ s, Φ x := by
  have hg : 0 < ‖G‖ := norm_pos_iff.2 hG
  have hm : Measurable fun p : E3 => (‖p‖ ^ 2, ‖p + G‖ ^ 2) := by fun_prop
  have h := lintegral_uv G hG (s.indicator Φ) (hΦ.indicator hs)
  have hs' : MeasurableSet {p : E3 | (‖p‖ ^ 2, ‖p + G‖ ^ 2) ∈ s} := hm hs
  rw [← lintegral_indicator hs']
  calc _ = ENNReal.ofReal (1 / (2 * π) ^ 3) *
        ∫⁻ p : E3, s.indicator Φ (‖p‖ ^ 2, ‖p + G‖ ^ 2) := by rfl
    _ = _ := by
      rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), setLIntegral_indicator hs,
        inter_comm s]
      congr 2
      field_simp
      ring

theorem measurableSet_outUV (e : ℝ) : MeasurableSet {x : ℝ × ℝ | e ≤ x.1 ∧ e ≤ x.2} :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)

theorem measurableSet_inUV (f : ℝ) : MeasurableSet {x : ℝ × ℝ | x.1 < f ∧ x.2 < f} :=
  (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_const)

/-- `F = I/(16π²|G|)`. -/
theorem Fout_eq (a e : ℝ) (G : E3) (hG : G ≠ 0) :
    Fout a e G = ENNReal.ofReal (1 / (16 * π ^ 2 * ‖G‖)) * Iout a e ‖G‖ :=
  F_eq_I G hG _ (measurableSet_outUV e)
    (fun x => ENNReal.ofReal (1 / ((x.1 - a) * (x.2 - a)))) (by fun_prop)

theorem Fin_eq (b f : ℝ) (G : E3) (hG : G ≠ 0) :
    Fin' b f G = ENNReal.ofReal (1 / (16 * π ^ 2 * ‖G‖)) * Iin b f ‖G‖ :=
  F_eq_I G hG _ (measurableSet_inUV f)
    (fun x => ENNReal.ofReal (1 / ((b - x.1) * (b - x.2)))) (by fun_prop)

/-- `cos² θ` depends on `p²` and `|p+G|²` only. -/
theorem cosSq_eq (p G : E3) : cosSq p (p + G) = cosSqUV ‖G‖ (‖p‖ ^ 2, ‖p + G‖ ^ 2) := by
  have h1 : ‖p‖ ^ 2 + ‖p + G‖ ^ 2 - ‖G‖ ^ 2 = 2 * inner ℝ p (p + G) := by
    rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]; ring
  simp only [cosSq, cosSqUV]
  rw [h1, mul_pow, show (4 : ℝ) * ‖p‖ ^ 2 * ‖p + G‖ ^ 2 = 2 ^ 2 * (‖p‖ ^ 2 * ‖p + G‖ ^ 2) by ring,
    mul_div_mul_left _ _ (by norm_num)]

theorem FoutE_eq (a e : ℝ) (G : E3) (hG : G ≠ 0) :
    FoutE a e G = ENNReal.ofReal (1 / (16 * π ^ 2 * ‖G‖)) * IoutE a e ‖G‖ := by
  unfold FoutE
  simp only [cosSq_eq]
  exact F_eq_I G hG _ (measurableSet_outUV e)
    (fun x => ENNReal.ofReal ((1 + cosSqUV ‖G‖ x) / ((x.1 - a) * (x.2 - a))))
    (by unfold cosSqUV; fun_prop)

theorem FinH_eq (β f : ℝ) (G : E3) (hG : G ≠ 0) :
    FinH β f G = ENNReal.ofReal (1 / (16 * π ^ 2 * ‖G‖)) * IinH β f ‖G‖ := by
  unfold FinH
  simp only [cosSq_eq]
  exact F_eq_I G hG _ (measurableSet_inUV f)
    (fun x => ENNReal.ofReal (x.1 * x.2 * (1 + cosSqUV ‖G‖ x) / ((β - x.1) * (β - x.2))))
    (by unfold cosSqUV; fun_prop)

end GapBound
