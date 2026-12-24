import GapBound.Defs

/-!
# Counting at one Bloch vector, Eqs. (below) and (above)

The Hilbert space is `ℓ²(Λ)`, `Λ` the (infinite) reciprocal lattice. `T` is diagonal, `W` is the
convolution with `w`. No truncation to finitely many plane waves is made.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate

noncomputable section

namespace GapBound

variable {Λ J : Type*} [AddCommGroup Λ]

/-- The levels and Bloch states of `H = T + W` at one Bloch vector: a complete orthonormal system
of eigenvectors of finite kinetic energy, with finitely many levels below any energy.
For a periodic square integrable potential in three dimensions such a system exists
(discrete spectrum of the Bloch Hamiltonian); this is the only fact on `H` taken from outside. -/
structure BlochStates (T : Λ → ℝ) (w : Λ → ℂ) (J : Type*) where
  state : HilbertBasis J ℂ (L2 Λ)
  E : J → ℝ
  finite_below : ∀ a, {j | E j ≤ a}.Finite
  kinetic : ∀ j, Summable fun K => T K * ‖state j K‖ ^ 2
  eigen : ∀ j K, (T K : ℂ) * state j K + ∑' K', w (K - K') * state j K' = (E j : ℂ) * state j K

/-- Right-hand side of Eq. (below). -/
def sumOut (T : Λ → ℝ) (w : Λ → ℂ) (a e : ℝ) : ℝ≥0∞ :=
  ∑' K, ∑' K', if e ≤ T K ∧ e ≤ T K' then
    ENNReal.ofReal (‖w (K - K')‖ ^ 2 / ((T K - a) * (T K' - a))) else 0

/-- Right-hand side of Eq. (above). -/
def sumIn (T : Λ → ℝ) (w : Λ → ℂ) (b f : ℝ) : ℝ≥0∞ :=
  ∑' K, ∑' K', if T K < f ∧ T K' < f then
    ENNReal.ofReal (‖w (K - K')‖ ^ 2 / ((b - T K) * (b - T K'))) else 0

theorem l2_memlp {ι : Type*} {x : ι → ℂ} (h : Summable fun i => ‖x i‖ ^ 2) :
    Memℓp x 2 := by
  apply memℓp_gen
  simpa using h

theorem l2_hasSum_inner {ι : Type*} (f g : L2 ι) :
    HasSum (fun i => conj (f i) * g i) (inner ℂ f g) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) f g
  simpa [RCLike.inner_apply, mul_comm] using h

theorem l2_hasSum_sq {ι : Type*} (f : L2 ι) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa using h

theorem l2_sum_apply {ι κ : Type*} (s : Finset κ) (c : κ → ℂ) (f : κ → L2 ι) (i : ι) :
    (∑ k ∈ s, c k • f k : L2 ι) i = ∑ k ∈ s, c k * f k i := by
  simp

/-- Birman-Schwinger step: if `⟨φ,φ⟩ ≤ |⟨φ,Aφ⟩|` on a space `S`, then `dim S ≤ ∑ |A_ij|²`.
Proof: for an orthonormal basis `χ` of `S`, `1 ≤ ‖Aχ_n‖²`, and Bessel's inequality for each row
of `A` bounds `∑_n ‖Aχ_n‖²`. If the double sum is infinite nothing is to be shown. -/
theorem finrank_le_hilbertSchmidt {ι : Type*} (A : ι → ι → ℂ) (S : Submodule ℂ (L2 ι))
    [FiniteDimensional ℂ S]
    (h : ∀ φ ∈ S, ‖φ‖ ^ 2 ≤ ‖∑' i, conj (φ i) * ∑' j, A i j * φ j‖) :
    (Module.finrank ℂ S : ℝ≥0∞) ≤ ∑' i, ∑' j, ENNReal.ofReal (‖A i j‖ ^ 2) := by
  by_cases hfin : ∑' i, ∑' j, ENNReal.ofReal (‖A i j‖ ^ 2) = ⊤
  · rw [hfin]; exact le_top
  have hrow : ∀ i, Summable fun j => ‖A i j‖ ^ 2 := fun i => by
    have h1 := ENNReal.summable_toReal (ne_top_of_tsum_ne_top hfin i)
    simpa [ENNReal.toReal_ofReal] using h1
  -- the rows of `A` as vectors
  let r : ι → L2 ι := fun i => ⟨fun j => conj (A i j), l2_memlp (by simpa using hrow i)⟩
  have hr : ∀ i (φ : L2 ι), ∑' j, A i j * φ j = inner ℂ (r i) φ := fun i φ => by
    rw [← (l2_hasSum_inner (r i) φ).tsum_eq]
    simp [r]
  have hrn : ∀ i, ENNReal.ofReal (‖r i‖ ^ 2) = ∑' j, ENNReal.ofReal (‖A i j‖ ^ 2) := fun i => by
    rw [← (l2_hasSum_sq (r i)).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (l2_hasSum_sq (r i)).summable]
    simp [r]
  let χ := stdOrthonormalBasis ℂ S
  have hχ : Orthonormal ℂ (fun n => (χ n : L2 ι)) :=
    χ.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have hrs : Summable fun i => ‖r i‖ ^ 2 := by
    have h1 := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (‖r i‖ ^ 2))
      (by simpa only [hrn] using hfin)
    simpa [ENNReal.toReal_ofReal] using h1
  -- `1 ≤ ‖A χ_n‖²`
  have hone : ∀ n, 1 ≤ ∑' i, ENNReal.ofReal (‖inner ℂ (r i) (χ n : L2 ι)‖ ^ 2) := fun n => by
    set φ : L2 ι := (χ n : L2 ι)
    have hφ : ‖φ‖ = 1 := hχ.1 n
    have hys : Summable fun i => ‖inner ℂ (r i) φ‖ ^ 2 := by
      refine hrs.of_nonneg_of_le (fun _ => by positivity) fun i => ?_
      have := norm_inner_le_norm (𝕜 := ℂ) (r i) φ
      rw [hφ, mul_one] at this
      gcongr
    let y : L2 ι := ⟨fun i => inner ℂ (r i) φ, l2_memlp hys⟩
    have h1 := h φ (χ n).2
    simp only [hr] at h1
    have h2 : ∑' i, conj (φ i) * inner ℂ (r i) φ = inner ℂ φ y := (l2_hasSum_inner φ y).tsum_eq
    rw [h2, hφ] at h1
    have h3 := norm_inner_le_norm (𝕜 := ℂ) φ y
    rw [hφ] at h3
    have h4 : 1 ≤ ‖y‖ ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hys, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rwa [← (l2_hasSum_sq y).tsum_eq] at h4
  calc (Module.finrank ℂ S : ℝ≥0∞) = ∑ _n : Fin (Module.finrank ℂ S), 1 := by simp
    _ ≤ ∑ n, ∑' i, ENNReal.ofReal (‖inner ℂ (r i) (χ n : L2 ι)‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => hone n
    _ = ∑' i, ∑ n, ENNReal.ofReal (‖inner ℂ (r i) (χ n : L2 ι)‖ ^ 2) :=
        (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ ≤ ∑' i, ∑' j, ENNReal.ofReal (‖A i j‖ ^ 2) := by
        refine tsum_le_tsum fun i => ?_
        rw [← hrn, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        apply ENNReal.ofReal_le_ofReal
        simpa only [norm_inner_symm (r i)] using
          hχ.sum_inner_products_le (r i) (s := Finset.univ)

/-- Dimension count followed by the Birman-Schwinger step: a space of dimension `#α` with `#κ`
linear conditions `C`, mapped into `ℓ²` by `c ↦ ∑ c_n D_n`. -/
theorem card_le_of_conditions {ι α κ : Type*} [Fintype α] [Fintype κ] (A : ι → ι → ℂ)
    (D : α → L2 ι) (C : (α → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hinj : ∀ c, C c = 0 → ∑ n, c n • D n = 0 → c = 0)
    (h : ∀ c, C c = 0 → ‖∑ n, c n • D n‖ ^ 2 ≤
      ‖∑' i, conj ((∑ n, c n • D n : L2 ι) i) * ∑' j, A i j * (∑ n, c n • D n : L2 ι) j‖) :
    (Fintype.card α : ℝ≥0∞) ≤ Fintype.card κ + ∑' i, ∑' j, ENNReal.ofReal (‖A i j‖ ^ 2) := by
  classical
  let M : LinearMap.ker C →ₗ[ℂ] L2 ι :=
    (Fintype.linearCombination ℂ D).comp (LinearMap.ker C).subtype
  have hM : ∀ c, M c = ∑ n, (c : α → ℂ) n • D n := fun c => by
    simp [M, Fintype.linearCombination_apply]
  have hMi : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext (hinj c c.2 (by rw [← hM, hc]))
  have h1 := finrank_le_hilbertSchmidt A (LinearMap.range M) (by
    rintro _ ⟨c, rfl⟩
    rw [hM]
    exact h c c.2)
  rw [LinearMap.finrank_range_of_inj hMi] at h1
  have h2 := C.finrank_range_add_finrank_ker
  have h3 : Module.finrank ℂ (LinearMap.range C) ≤ Fintype.card κ := by
    simpa using Submodule.finrank_le (LinearMap.range C)
  have h4 : Fintype.card α ≤ Fintype.card κ + Module.finrank ℂ (LinearMap.ker C) := by
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  calc (Fintype.card α : ℝ≥0∞)
      ≤ (Fintype.card κ + Module.finrank ℂ (LinearMap.ker C) : ℕ) := by exact_mod_cast h4
    _ ≤ _ := by push_cast; gcongr

theorem encard_cast {α : Type*} (s : Set α) [Fintype s] :
    ((s.encard : ℕ∞) : ℝ≥0∞) = Fintype.card s := by
  rw [Set.encard, ENat.card_eq_coe_fintype_card]; rfl

/-- `W` applied to the plane wave `K`: the family `K' ↦ W_{K'-K}`. -/
def col (W : Potential Λ) (K : Λ) : L2 Λ :=
  ⟨fun K' => W.w (K' - K), l2_memlp ((Equiv.subRight K).summable_iff.mpr W.summable_sq)⟩

theorem col_apply (W : Potential Λ) (K K' : Λ) : col W K K' = W.w (K' - K) := rfl

theorem conj_w (W : Potential Λ) (K K' : Λ) : conj (W.w (K' - K)) = W.w (K - K') := by
  rw [← W.w_neg, neg_sub]

/-- `(Wψ)_K = ⟨W e_K, ψ⟩`, because `W` is real. -/
theorem conv_eq_inner (W : Potential Λ) (K : Λ) (ψ : L2 Λ) :
    ∑' K', W.w (K - K') * ψ K' = inner ℂ (col W K) ψ := by
  rw [← (l2_hasSum_inner (col W K) ψ).tsum_eq]
  simp only [col_apply, conj_w]

/-- The eigenvalue equation in the form `⟨W e_K, φ_j⟩ = (E_j - T_K) φ_j(K)`. -/
theorem inner_col_state {T : Λ → ℝ} {W : Potential Λ} (S : BlochStates T W.w J) (j : J) (K : Λ) :
    inner ℂ (col W K) (S.state j) = ((S.E j : ℂ) - T K) * S.state j K := by
  have h := S.eigen j K
  rw [conv_eq_inner] at h
  linear_combination h

/-- Eq. (below): `n_k(a) - N_k(e) ≤ ∑_{p²,p'² ≥ e} |W_{p-p'}|²/((p²-a)(p'²-a))`. -/
theorem counting_below (T : Λ → ℝ) (W : Potential Λ) (S : BlochStates T W.w J) {a e : ℝ}
    (hae : a < e) :
    numLevels S.E (Set.Iic a) ≤ numPW T e + sumOut T W.w a e := by
  classical
  by_cases hP : {K | T K < e}.Finite
  swap
  · have : numPW T e = ⊤ := by
      unfold numPW; rw [Set.Infinite.encard_eq hP]; rfl
    rw [this, top_add]; exact le_top
  have : Fintype {K | T K < e} := hP.fintype
  have : Fintype {j | S.E j ∈ Set.Iic a} := (S.finite_below a).fintype
  let A : Λ → Λ → ℂ := fun K K' => if e ≤ T K ∧ e ≤ T K' then
    W.w (K - K') / ((√(T K - a) : ℂ) * (√(T K' - a) : ℂ)) else 0
  -- `D_j = (T - a)^{1/2} φ_j`
  let D : {j | S.E j ∈ Set.Iic a} → L2 Λ := fun j =>
    ⟨fun K => (√(T K - a) : ℂ) * S.state j K, l2_memlp (by
      have h1 := ((S.kinetic j).abs).add ((l2_hasSum_sq (S.state j)).summable.mul_left |a|)
      refine h1.of_nonneg_of_le (fun _ => by positivity) fun K => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg ‖S.state j K‖), ← add_mul]
      gcongr
      rcases le_total 0 (T K - a) with h | h
      · rw [Real.sq_sqrt h]
        linarith [le_abs_self (T K), neg_abs_le a]
      · rw [Real.sqrt_eq_zero_of_nonpos h, zero_pow two_ne_zero]; positivity)⟩
  let C : ({j | S.E j ∈ Set.Iic a} → ℂ) →ₗ[ℂ] ({K | T K < e} → ℂ) :=
    { toFun := fun c K => ∑ j, c j * S.state j K
      map_add' := fun c c' => by ext K; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun z c => by ext K; simp [Finset.mul_sum, mul_assoc] }
  have hψ0 : ∀ c, C c = 0 → ∀ K, T K < e → (∑ j, c j • S.state j : L2 Λ) K = 0 := fun c hc K hK => by
    rw [l2_sum_apply]
    exact congrFun hc ⟨K, hK⟩
  have hφ : ∀ (c : {j | S.E j ∈ Set.Iic a} → ℂ) K, (∑ j, c j • D j : L2 Λ) K =
      (√(T K - a) : ℂ) * (∑ j, c j • S.state j : L2 Λ) K := fun c K => by
    rw [l2_sum_apply, l2_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j * ((√(T K - a) : ℂ) * S.state j K) = _
    ring
  have hs0 : ∀ K, e ≤ T K → (√(T K - a) : ℂ) ≠ 0 := fun K hK => by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
  have hon : Orthonormal ℂ fun j : {j | S.E j ∈ Set.Iic a} => S.state j :=
    S.state.orthonormal.comp _ Subtype.val_injective
  have key := card_le_of_conditions A D C ?_ ?_
  · unfold numLevels numPW sumOut
    rw [encard_cast, encard_cast]
    refine key.trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun K => tsum_congr fun K' => ?_
    by_cases h : e ≤ T K ∧ e ≤ T K'
    · simp only [A, ite_eq_left h]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, div_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by linarith [h.1]),
        Real.sq_sqrt (by linarith [h.2])]
    · simp [A, ite_eq_right h]
  · -- `ψ ↦ (T - a)^{1/2} ψ` is one to one
    intro c hc h0
    have hz : (∑ j, c j • S.state j : L2 Λ) = 0 := by
      ext K
      rcases lt_or_ge (T K) e with hK | hK
      · simpa using hψ0 c hc K hK
      · have h1 := hφ c K
        rw [h0] at h1
        have h2 : (√(T K - a) : ℂ) * (∑ j, c j • S.state j : L2 Λ) K = 0 := by
          rw [← h1]; rfl
        simpa using (mul_eq_zero.mp h2).resolve_left (hs0 K hK)
    funext j
    exact Fintype.linearIndependent_iff.mp hon.linearIndependent c hz j
  · intro c hc
    set ψ : L2 Λ := ∑ j, c j • S.state j with hψ
    set φ : L2 Λ := ∑ j, c j • D j with hφd
    have hφ : ∀ K, φ K = (√(T K - a) : ℂ) * ψ K := hφ c
    let η : L2 Λ := ∑ j, (c j * S.E j) • S.state j
    have hcol : ∀ K, inner ℂ (col W K) ψ = η K - T K * ψ K := fun K => by
      rw [hψ, inner_sum, l2_sum_apply, l2_sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_col_state]; ring
    have hterm : ∀ K, conj (φ K) * ∑' K', A K K' * φ K' =
        conj (ψ K) * η K - a * (conj (ψ K) * ψ K) - conj (φ K) * φ K := fun K => by
      rcases lt_or_ge (T K) e with hK | hK
      · have h1 : φ K = 0 := by rw [hφ K, hψ0 c hc K hK, mul_zero]
        have h2 : ψ K = 0 := hψ0 c hc K hK
        simp [h1, h2]
      · have h1 : ∀ K', A K K' * φ K' = (√(T K - a) : ℂ)⁻¹ * (W.w (K - K') * ψ K') := fun K' => by
          rw [hφ K']
          rcases lt_or_ge (T K') e with hK' | hK'
          · rw [hψ0 c hc K' hK']; simp
          · simp only [A, ite_eq_left (And.intro hK hK')]
            have := hs0 K hK
            have := hs0 K' hK'
            field_simp
        rw [tsum_congr h1, tsum_mul_left, conv_eq_inner, hcol, hφ K]
        have h2 : (√(T K - a) : ℂ) * √(T K - a) = T K - a := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
        have h3 := hs0 K hK
        rw [map_mul, Complex.conj_ofReal]
        have h4 : (√(T K - a) : ℂ) * conj (ψ K) * ((√(T K - a) : ℂ)⁻¹ * (η K - T K * ψ K)) =
            conj (ψ K) * (η K - T K * ψ K) := by field_simp
        rw [h4]
        linear_combination (conj (ψ K) * ψ K) * h2
    have hsum : ∑' K, conj (φ K) * ∑' K', A K K' * φ K' =
        inner ℂ ψ η - a * inner ℂ ψ ψ - inner ℂ φ φ := by
      rw [tsum_congr hterm]
      exact (((l2_hasSum_inner ψ η).sub ((l2_hasSum_inner ψ ψ).mul_left _)).sub
        (l2_hasSum_inner φ φ)).tsum_eq
    have h1 : inner ℂ ψ η = ((∑ j : {j | S.E j ∈ Set.Iic a}, S.E j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hψ, hon.inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.conj_mul']; ring
    have h2 : inner ℂ ψ ψ = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hψ, hon.inner_sum]
      push_cast
      exact Finset.sum_congr rfl fun j _ => Complex.conj_mul' _
    have h3 : ∑ j : {j | S.E j ∈ Set.Iic a}, S.E j * ‖c j‖ ^ 2 ≤ a * ∑ j, ‖c j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun (j : {j | S.E j ∈ Set.Iic a}) _ => mul_le_mul_of_nonneg_right (show S.E j ≤ a from j.2) (by positivity)
    rw [hsum, h1, h2, inner_self_eq_norm_sq_to_K]
    have h4 : (((∑ j : {j | S.E j ∈ Set.Iic a}, S.E j * ‖c j‖ ^ 2 : ℝ) : ℂ) - a * ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) -
        ((‖φ‖ : ℂ)) ^ 2) =
        ((∑ j : {j | S.E j ∈ Set.Iic a}, S.E j * ‖c j‖ ^ 2 - a * ∑ j, ‖c j‖ ^ 2 - ‖φ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    refine le_trans ?_ (le_of_eq (congrArg norm h4.symm))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg ‖φ‖])]
    linarith

/-- Eq. (above): `N_k(f) - n'_k(b) ≤ ∑_{p²,p'² < f} |W_{p-p'}|²/((b-p²)(b-p'²))`. -/
theorem counting_above (T : Λ → ℝ) (W : Potential Λ) (S : BlochStates T W.w J) {b f : ℝ}
    (hfb : f < b) (hf : {K | T K < f}.Finite) :
    numPW T f ≤ numLevels S.E (Set.Iio b) + sumIn T W.w b f := by
  classical
  have : Fintype {K | T K < f} := hf.fintype
  have hbfin : {j | S.E j ∈ Set.Iio b}.Finite :=
    (S.finite_below b).subset fun j hj => le_of_lt (show S.E j < b from hj)
  have : Fintype {j | S.E j ∈ Set.Iio b} := hbfin.fintype
  let A : Λ → Λ → ℂ := fun K K' => if T K < f ∧ T K' < f then
    W.w (K - K') / ((√(b - T K) : ℂ) * (√(b - T K') : ℂ)) else 0
  let pw : Λ → L2 Λ := fun K => lp.single 2 K (1 : ℂ)
  have hpw : ∀ K K', pw K K' = if K' = K then 1 else 0 := fun K K' => by
    simp [pw, lp.single_apply, Pi.single_apply]
  have hpwi : ∀ K (x : L2 Λ), inner ℂ x (pw K) = conj (x K) := fun K x => by
    rw [← (l2_hasSum_inner x (pw K)).tsum_eq, tsum_eq_single K]
    · simp [hpw]
    · intro K' h; simp [hpw, h]
  let D : {K | T K < f} → L2 Λ := fun K => (√(b - T K) : ℂ) • pw K
  let C : ({K | T K < f} → ℂ) →ₗ[ℂ] ({j | S.E j ∈ Set.Iio b} → ℂ) :=
    { toFun := fun c j => inner ℂ (S.state j) (∑ K, c K • pw K)
      map_add' := fun c c' => by ext j; simp [add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun z c => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        rw [← Finset.smul_sum, inner_smul_right] }
  have hsum_in : ∀ (c : {K | T K < f} → ℂ) (K : {K | T K < f}),
      (∑ K, c K • pw K : L2 Λ) K = c K := fun c K => by
    rw [l2_sum_apply, Finset.sum_eq_single K]
    · simp [hpw]
    · intro K' _ h
      rw [hpw, ite_eq_right (fun h' => h (Subtype.ext h'.symm)), mul_zero]
    · simp
  have hsum_out : ∀ (c : {K | T K < f} → ℂ) (K : Λ), ¬ T K < f →
      (∑ K, c K • pw K : L2 Λ) K = 0 := fun c K hK => by
    rw [l2_sum_apply]
    refine Finset.sum_eq_zero fun K' _ => ?_
    rw [hpw, ite_eq_right (fun h' => hK (by rw [h']; exact K'.2)), mul_zero]
  have hD : ∀ c : {K | T K < f} → ℂ, (∑ K, c K • D K : L2 Λ) =
      ∑ K : {K | T K < f}, (c K * (√(b - T K) : ℂ)) • pw K := fun c =>
    Finset.sum_congr rfl fun K _ => by rw [mul_smul]
  have hφ : ∀ (c : {K | T K < f} → ℂ) K, (∑ K, c K • D K : L2 Λ) K =
      (√(b - T K) : ℂ) * (∑ K, c K • pw K : L2 Λ) K := fun c K => by
    rw [hD]
    by_cases hK : T K < f
    · rw [hsum_in _ ⟨K, hK⟩, hsum_in _ ⟨K, hK⟩]; ring
    · rw [hsum_out _ K hK, hsum_out _ K hK, mul_zero]
  have hs0 : ∀ K, T K < f → (√(b - T K) : ℂ) ≠ 0 := fun K hK => by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
  have key := card_le_of_conditions A D C ?_ ?_
  · unfold numLevels numPW sumIn
    rw [encard_cast, encard_cast]
    refine key.trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun K => tsum_congr fun K' => ?_
    by_cases h : T K < f ∧ T K' < f
    · simp only [A, ite_eq_left h]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, div_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by linarith [h.1]),
        Real.sq_sqrt (by linarith [h.2])]
    · simp [A, ite_eq_right h]
  · intro c _ h0
    funext K
    have h1 := hφ c K
    rw [h0, hsum_in c K] at h1
    exact (mul_eq_zero.mp (h1.symm.trans rfl)).resolve_left (hs0 K K.2)
  · intro c hc
    set ψ : L2 Λ := ∑ K, c K • pw K with hψ
    set φ : L2 Λ := ∑ K, c K • D K with hφd
    have hφ : ∀ K, φ K = (√(b - T K) : ℂ) * ψ K := hφ c
    -- `η = H ψ`
    let η : L2 Λ := ∑ K : {K | T K < f}, c K • ((T K : ℂ) • pw K + col W K)
    have hη : ∀ K, η K = T K * ψ K + inner ℂ (col W K) ψ := fun K => by
      rw [hψ, inner_sum, l2_sum_apply, l2_sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K' _ => ?_
      rw [inner_smul_right, hpwi, col_apply, conj_w]
      change c K' * ((T K' : ℂ) * pw K' K + W.w (K - K')) = _
      rw [hpw]
      by_cases h : K = K'
      · simp [h]; ring
      · simp [h]
    have hterm : ∀ K, conj (φ K) * ∑' K', A K K' * φ K' =
        conj (ψ K) * η K - b * (conj (ψ K) * ψ K) + conj (φ K) * φ K := fun K => by
      by_cases hK : T K < f
      swap
      · have h2 : ψ K = 0 := hsum_out c K hK
        have h1 : φ K = 0 := by rw [hφ K, h2, mul_zero]
        simp [h1, h2]
      · have h1 : ∀ K', A K K' * φ K' = (√(b - T K) : ℂ)⁻¹ * (W.w (K - K') * ψ K') := fun K' => by
          rw [hφ K']
          by_cases hK' : T K' < f
          swap
          · rw [hsum_out c K' hK']; simp
          · simp only [A, ite_eq_left (And.intro hK hK')]
            have := hs0 K hK
            have := hs0 K' hK'
            field_simp
        rw [tsum_congr h1, tsum_mul_left, conv_eq_inner, hη, hφ K]
        have h2 : (√(b - T K) : ℂ) * √(b - T K) = b - T K := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
        have h3 := hs0 K hK
        rw [map_mul, Complex.conj_ofReal]
        have h4 : (√(b - T K) : ℂ) * conj (ψ K) * ((√(b - T K) : ℂ)⁻¹ * inner ℂ (col W K) ψ) =
            conj (ψ K) * inner ℂ (col W K) ψ := by field_simp
        rw [h4]
        linear_combination -(conj (ψ K) * ψ K) * h2
    have hsum : ∑' K, conj (φ K) * ∑' K', A K K' * φ K' =
        inner ℂ ψ η - b * inner ℂ ψ ψ + inner ℂ φ φ := by
      rw [tsum_congr hterm]
      exact (((l2_hasSum_inner ψ η).sub ((l2_hasSum_inner ψ ψ).mul_left _)).add
        (l2_hasSum_inner φ φ)).tsum_eq
    -- `⟨φ_j, H ψ⟩ = E_j ⟨φ_j, ψ⟩`
    have hE : ∀ j, inner ℂ (S.state j) η = S.E j * inner ℂ (S.state j) ψ := fun j => by
      rw [hψ, inner_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right, hpwi,
        ← inner_conj_symm, inner_col_state]
      simp only [map_mul, map_sub, Complex.conj_ofReal]
      ring
    have h1 : HasSum (fun j => (S.E j - b) * ‖inner ℂ (S.state j) ψ‖ ^ 2)
        (inner ℂ ψ η - b * inner ℂ ψ ψ).re := by
      have h := Complex.hasSum_re ((S.state.hasSum_inner_mul_inner ψ η).sub
        ((S.state.hasSum_inner_mul_inner ψ ψ).mul_left (b : ℂ)))
      convert h using 2 with j
      rw [hE, ← inner_conj_symm ψ]
      have h5 := Complex.conj_mul' (inner ℂ (S.state j) ψ)
      have h6 : conj (inner ℂ (S.state j) ψ) * (S.E j * inner ℂ (S.state j) ψ) -
          b * (conj (inner ℂ (S.state j) ψ) * inner ℂ (S.state j) ψ) =
          (((S.E j - b) * ‖inner ℂ (S.state j) ψ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination ((S.E j : ℂ) - b) * h5
      rw [h6, Complex.ofReal_re]
    have h2 : 0 ≤ (inner ℂ ψ η - b * inner ℂ ψ ψ).re := by
      refine h1.nonneg fun j => ?_
      by_cases hj : S.E j < b
      · have : inner ℂ (S.state j) ψ = 0 := congrFun hc ⟨j, hj⟩
        simp [this]
      · exact mul_nonneg (by linarith) (by positivity)
    rw [hsum]
    refine le_trans ?_ (Complex.re_le_norm _)
    have h3 : (inner ℂ φ φ).re = ‖φ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.add_re, h3]
    linarith

/-- The two inequalities joined. -/
theorem counting_joined (T : Λ → ℝ) (W : Potential Λ) (S : BlochStates T W.w J) {a b e f : ℝ}
    (hae : a < e) (hfb : f < b) (hf : {K | T K < f}.Finite) :
    numPW T f ≤ numPW T e + numLevels S.E (Set.Ioo a b) + (sumOut T W.w a e + sumIn T W.w b f) := by
  have h1 := counting_below T W S hae
  have h2 := counting_above T W S hfb hf
  have h3 : numLevels S.E (Set.Iio b) ≤ numLevels S.E (Set.Iic a) + numLevels S.E (Set.Ioo a b) := by
    unfold numLevels
    have hsub : {j | S.E j ∈ Set.Iio b} ⊆ {j | S.E j ∈ Set.Iic a} ∪ {j | S.E j ∈ Set.Ioo a b} := by
      intro j hj
      rcases le_or_gt (S.E j) a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hj⟩
    exact_mod_cast (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
  calc numPW T f ≤ numLevels S.E (Set.Iio b) + sumIn T W.w b f := h2
    _ ≤ ((numPW T e + sumOut T W.w a e) + numLevels S.E (Set.Ioo a b)) + sumIn T W.w b f := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- Step of the elementary bound: a plane wave with `T K₀ = 1` has `‖(H-1)ψ‖² = c²`, and a gap
`(1-g/2, 1+g/2)` gives `‖(H-1)ψ‖ ≥ g/2`. -/
theorem elementary_bound (T : Λ → ℝ) (W : Potential Λ) (S : BlochStates T W.w J) {g : ℝ}
    (hg : 0 < g) (K₀ : Λ) (hK : T K₀ = 1) (hgap : ∀ j, S.E j ∉ Set.Ioo (1 - g / 2) (1 + g / 2)) :
    g ≤ 2 * √(cSq W.w) := by
  classical
  -- `(H - 1)` applied to the plane wave `K₀` is `W e_{K₀}`, of square norm `c²`
  have hc : HasSum (fun j => ‖inner ℂ (S.state j) (col W K₀)‖ ^ 2) (‖col W K₀‖ ^ 2) := by
    have h := Complex.hasSum_re (S.state.hasSum_inner_mul_inner (col W K₀) (col W K₀))
    rw [inner_self_eq_norm_sq_to_K] at h
    convert h using 2 with j
    · rw [← inner_conj_symm (col W K₀), Complex.conj_mul']; norm_cast
    · norm_cast
  have hcc : ‖col W K₀‖ ^ 2 = cSq W.w := by
    rw [← (l2_hasSum_sq (col W K₀)).tsum_eq]
    exact (Equiv.subRight K₀).tsum_eq fun G => ‖W.w G‖ ^ 2
  let ψ : L2 Λ := lp.single 2 K₀ (1 : ℂ)
  have hψi : ∀ x : L2 Λ, inner ℂ x ψ = conj (x K₀) := fun x => by
    rw [← (l2_hasSum_inner x ψ).tsum_eq, tsum_eq_single K₀]
    · simp [ψ]
    · intro K' h; simp [ψ, lp.single_apply, h]
  have h1 : HasSum (fun j => ‖S.state j K₀‖ ^ 2) 1 := by
    have h := Complex.hasSum_re (S.state.hasSum_inner_mul_inner ψ ψ)
    have h0 : inner ℂ ψ ψ = 1 := by rw [hψi]; simp [ψ]
    rw [h0] at h
    convert h using 2 with j
    rw [← inner_conj_symm ψ, hψi, Complex.conj_mul', RCLike.norm_conj]; norm_cast
  have h2 : (g / 2) ^ 2 * 1 ≤ cSq W.w := by
    rw [← hcc]
    refine hasSum_le (fun j => ?_) (h1.mul_left _) hc
    rw [norm_inner_symm, inner_col_state, hK, norm_mul, mul_pow]
    gcongr
    have h3 : ((S.E j : ℂ) - (1 : ℝ)) = ((S.E j - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs]
    have h4 := hgap j
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h4
    rcases h4 with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h5 : g / 2 ≤ √(cSq W.w) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

end GapBound
