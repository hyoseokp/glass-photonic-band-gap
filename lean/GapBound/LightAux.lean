import GapBound.Counting

/-!
# Vector fields in Fourier space: tools for the light part

Operators that act on each plane wave separately (`blockOp`), scalar products as sums over plane
waves, and the Birman-Schwinger step of `Counting.lean` with polarizations.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace GapBound

/-- Vector fields with a fixed Bloch vector: components `(K, i)`, `i` a Cartesian component. -/
abbrev VField (Λ : Type*) := L2 (Λ × Fin 3)

variable {Λ : Type*}

theorem summable_sq (x : VField Λ) : Summable fun n => ‖x n‖ ^ 2 := by
  have h := (lp.memℓp x).summable (by norm_num)
  simpa using h

theorem memL2_of_summable {ι : Type*} {f : ι → ℂ} (h : Summable fun n => ‖f n‖ ^ 2) :
    Memℓp (E := fun _ : ι => ℂ) f 2 := by
  apply memℓp_gen
  simpa using h

theorem summable_sq_comp (x : VField Λ) (i : Fin 3) : Summable fun K => ‖x (K, i)‖ ^ 2 :=
  (summable_sq x).comp_injective (i := fun K : Λ => (K, i)) fun a b h => by simpa using h

theorem summable_prod_fin {f : Λ × Fin 3 → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ i, Summable fun K => f (K, i)) : Summable f := by
  rw [← (Equiv.prodComm (Fin 3) Λ).summable_iff]
  refine (summable_prod_of_nonneg (fun n => h0 _)).2 ⟨fun i => h i, ?_⟩
  exact (hasSum_fintype _).summable

/-- `(M x)(K, i) = ∑_l M_K(i, l) x(K, l)` for uniformly bounded matrices `M_K`. -/
def blockOp (M : Λ → Fin 3 → Fin 3 → ℂ) (C : ℝ) (hM : ∀ K i j, ‖M K i j‖ ≤ C) :
    VField Λ →ₗ[ℂ] VField Λ where
  toFun x := ⟨fun n => ∑ l, M n.1 n.2 l * x (n.1, l), by
    apply memL2_of_summable
    apply summable_prod_fin (fun _ => by positivity)
    intro i
    have hs : Summable fun K => 3 * C ^ 2 * ∑ l, ‖x (K, l)‖ ^ 2 :=
      (summable_sum fun l _ => summable_sq_comp x l).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun K => ?_) hs
    have h1 : ‖∑ l, M K i l * x (K, l)‖ ≤ ∑ l, C * ‖x (K, l)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM K i l) (norm_nonneg _))
    calc ‖∑ l, M K i l * x (K, l)‖ ^ 2 ≤ (∑ l, C * ‖x (K, l)‖) ^ 2 := by gcongr
      _ ≤ _ := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (C * (‖x (K, 0)‖ - ‖x (K, 1)‖)),
          sq_nonneg (C * (‖x (K, 0)‖ - ‖x (K, 2)‖)), sq_nonneg (C * (‖x (K, 1)‖ - ‖x (K, 2)‖))]⟩
  map_add' x y := by
    ext n; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext n; simp [Finset.mul_sum, mul_left_comm]

theorem blockOp_apply (M : Λ → Fin 3 → Fin 3 → ℂ) (C : ℝ) (hM : ∀ K i j, ‖M K i j‖ ≤ C)
    (x : VField Λ) (K : Λ) (i : Fin 3) :
    blockOp M C hM x (K, i) = ∑ l, M K i l * x (K, l) := rfl

/-- `⟨x,y⟩ = ∑_K x_K^* · y_K`. -/
theorem hasSum_inner_vf (x y : VField Λ) :
    HasSum (fun K => ∑ i, conj (x (K, i)) * y (K, i)) ⟪x, y⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) x y
  have h2 := h.prod_fiberwise (g := fun K => ∑ i, ⟪x (K, i), y (K, i)⟫_ℂ)
    (fun K => hasSum_fintype _)
  simpa [RCLike.inner_apply, mul_comm] using h2

theorem hasSum_norm_vf (x : VField Λ) :
    HasSum (fun K => ∑ i, ‖x (K, i)‖ ^ 2) (‖x‖ ^ 2) := by
  have h := hasSum_inner_vf x x
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 := Complex.hasSum_re h
  convert h2 using 1
  · funext K
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · norm_cast

/-- Convolution kernel with vertices: the inner sum of the Birman-Schwinger form. -/
theorem kernel_apply [AddCommGroup Λ] (κ : Λ → ℂ) (hκ : Summable fun G => ‖κ G‖ ^ 2)
    (Op : VField Λ →L[ℂ] VField Λ)
    (hOp : ∀ x K i, Op x (K, i) = ∑' K', κ (K - K') * x (K', i))
    (G : Λ → Fin 3 → Fin 3 → ℂ) (C : ℝ) (hG : ∀ K i j, ‖G K i j‖ ≤ C) (φ : VField Λ)
    (K : Λ) (i : Fin 3) :
    ∑' m : Λ × Fin 3, (κ (K - m.1) * ∑ l, conj (G K l i) * G m.1 l m.2) * φ m
      = ∑ l, conj (G K l i) * Op (blockOp G C hG φ) (K, l) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hG K 0 0)
  have hκ' : Summable fun K' => ‖κ (K - K')‖ ^ 2 :=
    hκ.comp_injective (i := fun K' => K - K') fun a b h => by simpa using h
  have hb : ∀ x : VField Λ, ∀ l, Summable fun K' => κ (K - K') * x (K', l) := by
    intro x l
    refine Summable.of_norm_bounded (hκ'.add (summable_sq_comp x l)) fun K' => ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖κ (K - K')‖ - ‖x (K', l)‖), sq_nonneg (‖κ (K - K')‖),
      sq_nonneg ‖x (K', l)‖]
  have hsum : Summable fun m : Λ × Fin 3 =>
      (κ (K - m.1) * ∑ l, conj (G K l i) * G m.1 l m.2) * φ m := by
    apply Summable.of_norm
    apply summable_prod_fin (fun _ => norm_nonneg _)
    intro j
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun K' => ?_)
      ((hb φ j).norm.mul_left (3 * C ^ 2))
    have h1 : ‖∑ l, conj (G K l i) * G K' l j‖ ≤ 3 * C ^ 2 := by
      calc _ ≤ ∑ l : Fin 3, C * C := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
            rw [norm_mul, RCLike.norm_conj]
            exact mul_le_mul (hG _ _ _) (hG _ _ _) (norm_nonneg _) hC)
        _ = _ := by simp; ring
    calc _ = ‖∑ l, conj (G K l i) * G K' l j‖ * ‖κ (K - K') * φ (K', j)‖ := by
          simp only [norm_mul]; ring
      _ ≤ _ := by gcongr
  rw [hsum.tsum_prod' (fun K' => (hasSum_fintype _).summable)]
  simp only [tsum_fintype, hOp, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun l _ => (hb _ l).mul_left _)]
  refine tsum_congr fun K' => ?_
  simp only [blockOp_apply, Fin.sum_univ_three]
  ring

/-- Birman-Schwinger step with polarizations. If `⟨φ,φ⟩ ≤ Re⟨Gφ, Op Gφ⟩` on a space `S`, `Op` the
multiplication by the function with Fourier coefficients `κ`, then `dim S` is at most the sum of the
squares of the matrix elements of `G^* Op G`. -/
theorem finrank_le_vertex [AddCommGroup Λ] (κ : Λ → ℂ) (hκ : Summable fun G => ‖κ G‖ ^ 2)
    (Op : VField Λ →L[ℂ] VField Λ)
    (hOp : ∀ x K i, Op x (K, i) = ∑' K', κ (K - K') * x (K', i))
    (G : Λ → Fin 3 → Fin 3 → ℂ) (C : ℝ) (hG : ∀ K i j, ‖G K i j‖ ≤ C)
    (S : Submodule ℂ (VField Λ)) [FiniteDimensional ℂ S]
    (h : ∀ φ ∈ S, ‖φ‖ ^ 2 ≤ (⟪blockOp G C hG φ, Op (blockOp G C hG φ)⟫_ℂ).re) :
    (Module.finrank ℂ S : ℝ≥0∞) ≤ ∑' K, ∑' K', ENNReal.ofReal
      (‖κ (K - K')‖ ^ 2 * ∑ i, ∑ j, ‖∑ l, conj (G K l i) * G K' l j‖ ^ 2) := by
  have key := finrank_le_hilbertSchmidt
    (fun n m : Λ × Fin 3 => κ (n.1 - m.1) * ∑ l, conj (G n.1 l n.2) * G m.1 l m.2) S ?_
  · refine key.trans (le_of_eq ?_)
    rw [tsum_prod']
    refine tsum_congr fun K => ?_
    simp only [tsum_prod', tsum_fintype]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun K' => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, mul_pow]
  · intro φ hφ
    refine (h φ hφ).trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
    congr 1
    have hG' : ∀ K i j, ‖(fun K i j => conj (G K j i)) K i j‖ ≤ C := fun K i j => by
      simpa using hG K j i
    set w := Op (blockOp G C hG φ)
    have e1 : ∀ n : Λ × Fin 3, ∑' m : Λ × Fin 3,
        (κ (n.1 - m.1) * ∑ l, conj (G n.1 l n.2) * G m.1 l m.2) * φ m
          = blockOp (fun K i j => conj (G K j i)) C hG' w n := fun n =>
      kernel_apply κ hκ Op hOp G C hG φ n.1 n.2
    simp only [e1]
    have h2 := lp.hasSum_inner (𝕜 := ℂ) φ (blockOp (fun K i j => conj (G K j i)) C hG' w)
    have h3 := hasSum_inner_vf φ (blockOp (fun K i j => conj (G K j i)) C hG' w)
    have h4 : ∑' n, conj (φ n) * blockOp (fun K i j => conj (G K j i)) C hG' w n
        = ⟪φ, blockOp (fun K i j => conj (G K j i)) C hG' w⟫_ℂ := by
      rw [← h2.tsum_eq]
      exact tsum_congr fun n => by simp [RCLike.inner_apply, mul_comm]
    rw [h4]
    refine (hasSum_inner_vf (blockOp G C hG φ) w).unique ?_
    convert h3 using 1
    funext K
    simp only [blockOp_apply, Fin.sum_univ_three, map_add, map_mul]
    ring

end GapBound
