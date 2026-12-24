import GapBound.Average
import GapBound.LightAux

/-!
# The parts special to light

Fields are families of Fourier components indexed by `(K, i)`, `K` in the reciprocal lattice and
`i` a Cartesian component. `μ = (ω/ω₀)²`.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace GapBound

/-- `∇ ×` on the plane wave with wave vector `p`: `v ↦ i p × v`. -/
def curlAt (p : E3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Complex.I • crossProduct (fun i => ((p i : ℝ) : ℂ)) v

/-- The medium: `ζ = ε/ε̄ - 1`, `η = ε_h/ε - 1`, `ρ = ε_h/ε̄`, given by their Fourier coefficients
and by the (bounded) multiplication operators `Z`, `N` on vector fields. For real periodic `ε`
with `0 < ε_min ≤ ε ≤ ε_max` all fields of the structure hold. -/
structure Dielectric (Λ : Type*) [AddCommGroup Λ] where
  ζ : Λ → ℂ
  η : Λ → ℂ
  ρ : ℝ
  ρ_pos : 0 < ρ
  ζ_zero : ζ 0 = 0
  η_zero : η 0 = 0
  ζ_neg : ∀ G, ζ (-G) = conj (ζ G)
  η_neg : ∀ G, η (-G) = conj (η G)
  ζ_sq : Summable fun G => ‖ζ G‖ ^ 2
  η_sq : Summable fun G => ‖η G‖ ^ 2
  Z : VField Λ →L[ℂ] VField Λ
  N : VField Λ →L[ℂ] VField Λ
  Z_apply : ∀ x K i, Z x (K, i) = ∑' K', ζ (K - K') * x (K', i)
  N_apply : ∀ x K i, N x (K, i) = ∑' K', η (K - K') * x (K', i)
  /-- `1 + ζ = ε/ε̄` is real and positive. -/
  symm : ∀ x y, ⟪x + Z x, y⟫_ℂ = ⟪x, y + Z y⟫_ℂ
  pos : ∀ x, 0 ≤ (⟪x, x + Z x⟫_ℂ).re
  /-- `(1+η)(1+ζ) = ρ`. -/
  inv : ∀ x, (x + Z x) + N (x + Z x) = (ρ : ℂ) • x

/-- `m_G = max(|ζ_G|², |η_G|²)`. -/
def Dielectric.m {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) (G : Λ) : ℝ :=
  max (‖M.ζ G‖ ^ 2) (‖M.η G‖ ^ 2)

namespace Dielectric

variable {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ)

/-- `1 + ζ` as an operator. -/
def B : VField Λ →L[ℂ] VField Λ := ContinuousLinearMap.id ℂ _ + M.Z

/-- `1 + η` as an operator. -/
def C : VField Λ →L[ℂ] VField Λ := ContinuousLinearMap.id ℂ _ + M.N

theorem B_apply (x : VField Λ) : M.B x = x + M.Z x := rfl
theorem C_apply (x : VField Λ) : M.C x = x + M.N x := rfl
theorem B_symm (x y : VField Λ) : ⟪M.B x, y⟫_ℂ = ⟪x, M.B y⟫_ℂ := M.symm x y
theorem B_pos (x : VField Λ) : 0 ≤ (⟪x, M.B x⟫_ℂ).re := M.pos x
theorem CB (x : VField Λ) : M.C (M.B x) = (M.ρ : ℂ) • x := M.inv x

theorem ρ_ne : (M.ρ : ℂ) ≠ 0 := by exact_mod_cast M.ρ_pos.ne'

/-- `(1+ζ)(1+η) = ρ` in the other order. -/
theorem BC (x : VField Λ) : M.B (M.C x) = (M.ρ : ℂ) • x := by
  -- `B C^† = ρ` is the adjoint of `C B = ρ`
  have h1 : ∀ y, M.B ((M.C).adjoint y) = (M.ρ : ℂ) • y := by
    intro y
    refine ext_inner_right ℂ fun z => ?_
    rw [M.B_symm, ContinuousLinearMap.adjoint_inner_left, M.CB, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  have h2 : ∀ y, (M.C).adjoint y = M.C y := by
    intro y
    have h := M.CB ((M.C).adjoint y)
    rw [h1, map_smul] at h
    exact (smul_right_injective _ M.ρ_ne h).symm
  rw [← h2, h1]

theorem C_symm (x y : VField Λ) : ⟪M.C x, y⟫_ℂ = ⟪x, M.C y⟫_ℂ := by
  have h : ⟪M.B (M.C x), M.C y⟫_ℂ = ⟪M.C x, M.B (M.C y)⟫_ℂ := M.B_symm _ _
  rw [M.BC, M.BC, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  exact (mul_left_cancel₀ M.ρ_ne h).symm

theorem C_pos (x : VField Λ) : 0 ≤ (⟪x, M.C x⟫_ℂ).re := by
  have h := M.B_pos (M.C x)
  rw [M.BC, inner_smul_right, Complex.re_ofReal_mul, M.C_symm] at h
  exact nonneg_of_mul_nonneg_right h M.ρ_pos

/-- The constant unit field along the first axis. -/
def unit : VField Λ := by
  classical exact lp.single 2 ((0 : Λ), (0 : Fin 3)) (1 : ℂ)

theorem unit_apply_zero : (unit : VField Λ) (0, 0) = 1 := by
  classical simp [unit]

theorem unit_apply_ne (n : Λ × Fin 3) (h : n ≠ (0, 0)) : (unit : VField Λ) n = 0 := by
  classical simp [unit, h]

theorem conv_unit (κ : Λ → ℂ) (K : Λ) (i : Fin 3) :
    ∑' K', κ (K - K') * (unit : VField Λ) (K', i) = if i = 0 then κ K else 0 := by
  rw [tsum_eq_single 0 (fun K' h => by rw [unit_apply_ne _ (by simp [h]), mul_zero])]
  split_ifs with h
  · subst h; rw [unit_apply_zero]; simp
  · rw [unit_apply_ne _ (by simp [h]), mul_zero]

theorem inner_unit (x : VField Λ) : ⟪unit, x⟫_ℂ = x (0, 0) := by
  classical
  rw [unit, lp.inner_single_left]; simp

end Dielectric

theorem conj_ζη {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    ((1 - M.ρ : ℝ) : ℂ) = -∑' G, conj (M.η G) * M.ζ G := by
  have h := congrArg (fun x : VField Λ => x (0, 0)) (M.CB Dielectric.unit)
  simp only [M.C_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Dielectric.unit_apply_zero, M.N_apply] at h
  have e : ∀ K' : Λ, M.B Dielectric.unit (K', (0 : Fin 3))
      = (Dielectric.unit : VField Λ) (K', 0) + M.ζ K' := by
    intro K'
    rw [M.B_apply, FunLike.coe_add, Pi.add_apply, M.Z_apply, Dielectric.conv_unit, ite_eq_left rfl]
  have e2 : ∀ K' : Λ, M.η (0 - K') * M.B Dielectric.unit (K', (0 : Fin 3))
      = conj (M.η K') * M.ζ K' := by
    intro K'
    rw [e, zero_sub, M.η_neg]
    by_cases hK : K' = 0
    · subst hK; simp [M.η_zero]
    · rw [Dielectric.unit_apply_ne _ (by simp [hK]), zero_add]
  rw [e, Dielectric.unit_apply_zero, M.ζ_zero] at h
  simp only [e2] at h
  push_cast
  linear_combination h

theorem Dielectric.m_nonneg {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) (G : Λ) : 0 ≤ M.m G :=
  le_max_of_le_left (by positivity)

theorem Dielectric.m_summable {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) : Summable M.m :=
  Summable.of_nonneg_of_le M.m_nonneg
    (fun G => max_le (by linarith [sq_nonneg ‖M.η G‖]) (by linarith [sq_nonneg ‖M.ζ G‖]))
    (M.ζ_sq.add M.η_sq)

theorem summable_ζη {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    Summable fun G => ‖M.ζ G‖ * ‖M.η G‖ :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun G => by nlinarith [sq_nonneg (‖M.ζ G‖ - ‖M.η G‖), sq_nonneg ‖M.ζ G‖, sq_nonneg ‖M.η G‖])
    (M.ζ_sq.add M.η_sq)

theorem one_sub_rho_le_tsum {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    1 - M.ρ ≤ ∑' G, ‖M.ζ G‖ * ‖M.η G‖ := by
  have h := congrArg norm (conj_ζη M)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
  refine (le_abs_self _).trans (h.le.trans ?_)
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simpa [mul_comm] using summable_ζη M
  · exact tsum_congr fun G => by simp [mul_comm]

/-- `1 - ρ = -⟨ζη⟩`. -/
theorem one_sub_rho {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    ((1 - M.ρ : ℝ) : ℂ) = -∑' G, conj (M.ζ G) * M.η G := by
  have h := congrArg conj (conj_ζη M)
  rw [Complex.conj_ofReal, map_neg, Complex.conj_tsum] at h
  rw [h]
  congr 1
  exact tsum_congr fun G => by simp [mul_comm]

/-- `1 - ρ ≤ c_e c_i`. -/
theorem one_sub_rho_le {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    1 - M.ρ ≤ √(cSq M.ζ) * √(cSq M.η) := by
  refine (one_sub_rho_le_tsum M).trans ?_
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) (f := fun G => ‖M.ζ G‖)
    (g := fun G => ‖M.η G‖) (by constructor <;> norm_num) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (by simpa using M.ζ_sq) (by simpa using M.η_sq)
  simpa [cSq, Real.sqrt_eq_rpow] using h

/-- `1 - ρ ≤ ∑ m_G`. -/
theorem one_sub_rho_le_m {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) :
    1 - M.ρ ≤ ∑' G, M.m G := by
  refine (one_sub_rho_le_tsum M).trans ((summable_ζη M).tsum_le_tsum (fun G => ?_) M.m_summable)
  have h1 : ‖M.ζ G‖ ^ 2 ≤ M.m G := le_max_left _ _
  have h2 : ‖M.η G‖ ^ 2 ≤ M.m G := le_max_right _ _
  nlinarith [sq_nonneg (‖M.ζ G‖ - ‖M.η G‖)]

/-- `ρ ≤ 1`. It follows from `(1+η)(1+ζ) = ρ`, positivity and the zero means. -/
theorem rho_le_one {Λ : Type*} [AddCommGroup Λ] (M : Dielectric Λ) : M.ρ ≤ 1 := by
  let u : VField Λ := Dielectric.unit
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [Dielectric.inner_unit, Dielectric.unit_apply_zero]
  have huB : ⟪u, M.B u⟫_ℂ = 1 := by
    rw [Dielectric.inner_unit, M.B_apply, FunLike.coe_add, Pi.add_apply, M.Z_apply,
      Dielectric.conv_unit, Dielectric.unit_apply_zero]
    simp [M.ζ_zero]
  have huC : ⟪M.C u, u⟫_ℂ = 1 := by
    rw [M.C_symm, Dielectric.inner_unit, M.C_apply, FunLike.coe_add, Pi.add_apply, M.N_apply,
      Dielectric.conv_unit, Dielectric.unit_apply_zero]
    simp [M.η_zero]
  have hCB : ⟪M.C u, M.B u⟫_ℂ = M.ρ := by
    rw [M.C_symm, M.CB, inner_smul_right, huu, mul_one]
  have h := M.B_pos (M.C u - (M.ρ : ℂ) • u)
  rw [map_sub, map_smul, M.BC, ← smul_sub, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_left, huC, hCB, huu, huB, Complex.conj_ofReal,
    Complex.re_ofReal_mul] at h
  have h2 : ((1 : ℂ) - M.ρ - (M.ρ * 1 - M.ρ * 1)).re = 1 - M.ρ := by simp
  rw [h2] at h
  linarith [nonneg_of_mul_nonneg_right h M.ρ_pos]

/-- The sign of `X`: if the longitudinal part `l` satisfies the longitudinal equation
`⟨l, (1+ζ)(t+l)⟩ = 0`, then `⟨e,(1+ζ)e⟩ = ⟨t,ℳt⟩ ≤ ⟨t,(1+ζ)t⟩`. The difference is
`⟨l,(1+ζ)l⟩ = ⟨t,Xt⟩ ≥ 0`, so that the inverse in the Schur complement does not have to be formed. -/
theorem schur_sign {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : H →ₗ[ℂ] H)
    (hsymm : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hpos : ∀ x, 0 ≤ (⟪x, B x⟫_ℂ).re) (t l : H)
    (hl : ⟪l, B (t + l)⟫_ℂ = 0) :
    (⟪t + l, B (t + l)⟫_ℂ).re = (⟪t, B t⟫_ℂ).re - (⟪l, B l⟫_ℂ).re ∧
    (⟪t + l, B (t + l)⟫_ℂ).re ≤ (⟪t, B t⟫_ℂ).re := by
  have key : (⟪t + l, B (t + l)⟫_ℂ).re = (⟪t, B t⟫_ℂ).re - (⟪l, B l⟫_ℂ).re := by
    have h1 : ⟪l, B t⟫_ℂ = -⟪l, B l⟫_ℂ := by
      rw [map_add, inner_add_right] at hl; exact eq_neg_of_add_eq_zero_left hl
    have h2 : (⟪t, B l⟫_ℂ).re = (⟪l, B t⟫_ℂ).re := by
      rw [← hsymm t l, ← inner_conj_symm, Complex.conj_re]
    rw [inner_add_left, hl, add_zero, map_add, inner_add_right, Complex.add_re, h2, h1,
      Complex.neg_re]
    ring
  exact ⟨key, by linarith [hpos l]⟩

/-- Projection on the plane across `p`. -/
def projT (p : E3) (i j : Fin 3) : ℝ := (if i = j then 1 else 0) - p i * p j / ‖p‖ ^ 2

/-- Matrix of `v ↦ p × v`. -/
def crossMat (p : E3) (i j : Fin 3) : ℝ := crossProduct (fun l => p l) (Pi.single j 1) i

theorem norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem inner_E3 (p p' : E3) : inner ℝ p p' = p 0 * p' 0 + p 1 * p' 1 + p 2 * p' 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem projT_symm (p : E3) (i j : Fin 3) : projT p i j = projT p j i := by
  simp only [projT, eq_comm (a := i), mul_comm (p i)]

theorem crossMat_mul (p p' : E3) (i j : Fin 3) :
    ∑ l, crossMat p l i * crossMat p' l j
      = (if i = j then 1 else 0) * (p 0 * p' 0 + p 1 * p' 1 + p 2 * p' 2) - p' i * p j := by
  fin_cases i <;> fin_cases j <;> simp [crossMat, cross_apply, Fin.sum_univ_three] <;> ring

/-- Polarization sum `∑ (s·s')² = 1 + cos² θ`. -/
theorem polarization_sum (p p' : E3) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    ∑ i, ∑ j, (∑ l, projT p i l * projT p' l j) ^ 2 = 1 + cosSq p p' := by
  have h : ∀ q : E3, q ≠ 0 → q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := fun q hq => by
    rw [← norm_sq_E3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hq)
  have h1 := h p hp
  have h2 := h p' hp'
  have key : ∀ i j, ∑ l, projT p i l * projT p' l j
      = (if i = j then 1 else 0) - p i * p j / ‖p‖ ^ 2 - p' i * p' j / ‖p'‖ ^ 2
        + p i * p' j * (p 0 * p' 0 + p 1 * p' 1 + p 2 * p' 2) / (‖p‖ ^ 2 * ‖p'‖ ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [projT, Fin.sum_univ_three] <;> ring
  simp only [key, cosSq, norm_sq_E3, inner_E3, Fin.sum_univ_three]
  simp only [Fin.isValue, ite_true, show ((0 : Fin 3) = 1) = False by simp,
    show ((0 : Fin 3) = 2) = False by simp, show ((1 : Fin 3) = 0) = False by simp,
    show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 0) = False by simp,
    show ((2 : Fin 3) = 1) = False by simp, ite_false]
  field_simp
  ring

/-- The same for the polarization vectors turned by 90°, with the factor `p² p'²`. -/
theorem polarization_sum_turned (p p' : E3) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    ∑ i, ∑ j, (∑ l, crossMat p l i * crossMat p' l j) ^ 2
      = ‖p‖ ^ 2 * ‖p'‖ ^ 2 * (1 + cosSq p p') := by
  have h1 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have h2 : ‖p'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hp')
  have h3 : ‖p‖ ^ 2 * ‖p'‖ ^ 2 * (1 + cosSq p p') = ‖p‖ ^ 2 * ‖p'‖ ^ 2 + (inner ℝ p p') ^ 2 := by
    rw [cosSq]; field_simp
  rw [h3]
  simp_rw [crossMat_mul]
  simp only [norm_sq_E3, inner_E3, Fin.sum_univ_three]
  simp
  ring

/-! ## The curl of a plane wave -/

theorem curlAt_eq (p : E3) (v : Fin 3 → ℂ) (i : Fin 3) :
    curlAt p v i = ∑ l, Complex.I * (crossMat p i l : ℂ) * v l := by
  fin_cases i <;> simp [curlAt, crossMat, cross_apply, Fin.sum_univ_three] <;> ring

theorem curlAt_herm (p : E3) (u v : Fin 3 → ℂ) :
    ∑ i, conj (u i) * curlAt p v i = ∑ i, conj (curlAt p u i) * v i := by
  simp [curlAt, cross_apply, Fin.sum_univ_three]
  ring

theorem dot_curlAt (p : E3) (v : Fin 3 → ℂ) : ∑ i, ((p i : ℝ) : ℂ) * curlAt p v i = 0 := by
  simp [curlAt, cross_apply, Fin.sum_univ_three]
  ring

theorem curlAt_curlAt (p : E3) (v : Fin 3 → ℂ) (i : Fin 3) :
    curlAt p (curlAt p v) i = ((‖p‖ ^ 2 : ℝ) : ℂ) * v i - p i * ∑ l, ((p l : ℝ) : ℂ) * v l := by
  rw [norm_sq_E3]
  fin_cases i <;> simp [curlAt, cross_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- The square of the curl of a transverse wave. -/
theorem normSq_curlAt (p : E3) (v : Fin 3 → ℂ) (hv : ∑ l, ((p l : ℝ) : ℂ) * v l = 0) :
    ∑ i, ‖curlAt p v i‖ ^ 2 = ‖p‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h : ((∑ i, ‖curlAt p v i‖ ^ 2 : ℝ) : ℂ) = ((‖p‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ w : Fin 3 → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = ∑ i, conj (w i) * w i := fun w => by
      push_cast
      exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
    rw [e, ← curlAt_herm, Complex.ofReal_mul, e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [curlAt_curlAt, hv]; ring
  exact_mod_cast h

/-- The part of `v` across `p`. -/
theorem projT_apply (p : E3) (v : Fin 3 → ℂ) (i : Fin 3) :
    ∑ l, (projT p i l : ℂ) * v l = v i - p i * (∑ l, ((p l : ℝ) : ℂ) * v l) / (‖p‖ ^ 2 : ℝ) := by
  fin_cases i <;> simp [projT, Fin.sum_univ_three] <;> ring

theorem curlAt_projT (p : E3) (v : Fin 3 → ℂ) :
    curlAt p (fun i => ∑ l, (projT p i l : ℂ) * v l) = curlAt p v := by
  funext i
  simp only [projT_apply]
  fin_cases i <;> simp [curlAt, cross_apply, Fin.sum_univ_three] <;> ring

theorem dot_projT (p : E3) (hp : p ≠ 0) (v : Fin 3 → ℂ) :
    ∑ i, ((p i : ℝ) : ℂ) * (∑ l, (projT p i l : ℂ) * v l) = 0 := by
  have h : ((‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have h2 : ((‖p‖ ^ 2 : ℝ) : ℂ) = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by
    rw [norm_sq_E3]; push_cast; ring
  simp_rw [projT_apply]
  simp only [Fin.sum_univ_three]
  field_simp
  rw [h2]; ring

theorem abs_apply_le (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  simpa using PiLp.norm_apply_le p i

theorem abs_crossMat_le (p : E3) (i j : Fin 3) : |crossMat p i j| ≤ ‖p‖ := by
  have := abs_apply_le p 0
  have := abs_apply_le p 1
  have := abs_apply_le p 2
  fin_cases i <;> fin_cases j <;> simp [crossMat, cross_apply] <;> assumption

theorem abs_projT_le (p : E3) (i j : Fin 3) : |projT p i j| ≤ 2 := by
  have h1 : |p i * p j / ‖p‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)]
    refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [sq]; exact mul_le_mul (abs_apply_le p i) (abs_apply_le p j) (abs_nonneg _) (norm_nonneg _)
  have h2 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  unfold projT
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  exact abs_le.2 ⟨by split_ifs at h4 ⊢ <;> linarith, by split_ifs at h4 ⊢ <;> linarith⟩

/-- The two polarizations of the plane wave `p`. -/
def plane (p : E3) : Submodule ℂ (Fin 3 → ℂ) :=
  LinearMap.ker (∑ i, ((p i : ℝ) : ℂ) • (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))

theorem mem_plane (p : E3) (v : Fin 3 → ℂ) :
    v ∈ plane p ↔ ∑ i, ((p i : ℝ) : ℂ) * v i = 0 := by
  simp [plane, LinearMap.sum_apply]

theorem finrank_plane (p : E3) (hp : p ≠ 0) : Module.finrank ℂ (plane p) = 2 := by
  set φ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := ∑ i, ((p i : ℝ) : ℂ) • LinearMap.proj i with hφ
  have hne : φ ≠ 0 := by
    intro h
    apply hp
    ext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [hφ, LinearMap.sum_apply, Pi.single_apply] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne)] at h1
  simp at h1
  change Module.finrank ℂ (LinearMap.ker φ) = 2
  omega

variable {Λ : AddSubgroup E3} {J : Type*}

/-- The modes with `μ > 0` at the Bloch vector `k` (`∇×∇×e = μ(1+ζ)e`, `h = ∇×e`), normalized
such that the magnetic fields are a complete orthonormal system of the transverse fields
(at `k = 0` without the constant field, which has zero frequency).
Existence (compact resolvent) is the fact taken from outside. The equation
`∇×(1+η)∇×h = ρμh` follows from `ampere` and `Dielectric.inv`. -/
structure LightModes (M : Dielectric Λ) (k : E3) (J : Type*) where
  e : J → VField Λ
  h : J → VField Λ
  μ : J → ℝ
  μ_pos : ∀ j, 0 < μ j
  finite_below : ∀ a, {j | μ j ≤ a}.Finite
  faraday : ∀ j (K : Λ), curlAt (k + (K : E3)) (fun i => e j (K, i)) = fun i => h j (K, i)
  ampere : ∀ j (K : Λ), curlAt (k + (K : E3)) (fun i => h j (K, i))
    = fun i => (μ j : ℂ) * (e j (K, i) + M.Z (e j) (K, i))
  orthonormal : Orthonormal ℂ h
  complete : ∀ x : VField Λ, (∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * x (K, i) = 0) →
    (∀ K : Λ, k + (K : E3) = 0 → ∀ i, x (K, i) = 0) → (∀ j, ⟪h j, x⟫_ℂ = 0) → x = 0

namespace LightModes

variable {M : Dielectric Λ} {k : E3} (S : LightModes M k J)

theorem h_transverse (j : J) (K : Λ) : ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * S.h j (K, i) = 0 := by
  have h := dot_curlAt (k + (K : E3)) (fun i => S.e j (K, i))
  rwa [S.faraday] at h

/-- `⟨x, ∇×h_j⟩ = μ_j ⟨x,(1+ζ)e_j⟩ = ⟨∇×x, h_j⟩`. -/
theorem inner_B_e (j : J) (x y : VField Λ)
    (hy : ∀ K : Λ, curlAt (k + (K : E3)) (fun i => x (K, i)) = fun i => y (K, i)) :
    (S.μ j : ℂ) * ⟪x, M.B (S.e j)⟫_ℂ = ⟪y, S.h j⟫_ℂ := by
  refine ((hasSum_inner_vf x (M.B (S.e j))).mul_left _).unique ?_
  convert hasSum_inner_vf y (S.h j) using 1
  funext K
  have h := curlAt_herm (k + (K : E3)) (fun i => x (K, i)) (fun i => S.h j (K, i))
  rw [hy, S.ampere] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.B_apply, FunLike.coe_add, Pi.add_apply]; ring

/-- `⟨e_i,(1+ζ)e_j⟩ = δ_ij/μ_j`. -/
theorem inner_e_B_e [DecidableEq J] (i j : J) :
    ⟪S.e i, M.B (S.e j)⟫_ℂ = if i = j then ((S.μ j)⁻¹ : ℂ) else 0 := by
  have hμ : (S.μ j : ℂ) ≠ 0 := by exact_mod_cast (S.μ_pos j).ne'
  have h := S.inner_B_e j (S.e i) (S.h i) (S.faraday i)
  rw [orthonormal_iff_ite.1 S.orthonormal i j] at h
  apply mul_left_cancel₀ hμ
  rw [h]; split_ifs <;> simp [hμ]

/-- Parseval's equation for transverse fields. -/
theorem parseval (hk : ∀ K : Λ, k + (K : E3) ≠ 0) (x : VField Λ)
    (hT : ∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * x (K, i) = 0) :
    HasSum (fun j => ‖⟪S.h j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hs : Summable fun j => ⟪S.h j, x⟫_ℂ • S.h j := by
    have := (S.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable
      (fun j => ⟪S.h j, x⟫_ℂ)).2 (S.orthonormal.inner_products_summable x)
    simpa [LinearIsometry.toSpanSingleton_apply] using this
  have hz : ∀ j, ⟪S.h j, ∑' j', ⟪S.h j', x⟫_ℂ • S.h j'⟫_ℂ = ⟪S.h j, x⟫_ℂ := by
    classical
    intro j
    have h1 := (hs.hasSum.mapL (innerSL ℂ (S.h j))).tsum_eq
    simp only [innerSL_apply_apply] at h1
    rw [← h1, tsum_eq_single j]
    · rw [inner_smul_right, orthonormal_iff_ite.1 S.orthonormal]; simp
    · intro j' hj
      rw [inner_smul_right, orthonormal_iff_ite.1 S.orthonormal, ite_eq_right hj.symm, mul_zero]
  have ev : ∀ n : Λ × Fin 3, (∑' j', ⟪S.h j', x⟫_ℂ • S.h j') n
      = ∑' j', ⟪S.h j', x⟫_ℂ * S.h j' n := by
    intro n
    have h1 := (hs.hasSum.mapL (lp.evalCLM ℂ (fun _ : Λ × Fin 3 => ℂ) 2 n)).tsum_eq
    exact h1.symm
  have evs : ∀ n : Λ × Fin 3, Summable fun j' => ⟪S.h j', x⟫_ℂ * S.h j' n := fun n =>
    (hs.hasSum.mapL (lp.evalCLM ℂ (fun _ : Λ × Fin 3 => ℂ) 2 n)).summable
  have h0 : x - ∑' j', ⟪S.h j', x⟫_ℂ • S.h j' = 0 := by
    apply S.complete
    · intro K
      simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hT K, ev,
        ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun i _ => (evs (K, i)).mul_left _), zero_sub, neg_eq_zero]
      convert tsum_zero with j'
      have := S.h_transverse j' K
      calc _ = ⟪S.h j', x⟫_ℂ * ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * S.h j' (K, i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · exact fun K hK => absurd hK (hk K)
    · intro j; rw [inner_sub_right, hz, sub_self]
  have h1 := hs.hasSum.mapL (innerSL ℂ x)
  rw [← sub_eq_zero.1 h0] at h1
  have h2 := Complex.hasSum_re h1
  convert h2 using 1
  · funext j
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [← inner_conj_symm x (S.h j), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]; norm_cast

end LightModes

/-- Right-hand side below the gap. -/
def sumOutE (k : E3) (ζ : Λ → ℂ) (a e : ℝ) : ℝ≥0∞ :=
  ∑' K : Λ, ∑' K' : Λ, if e ≤ kin k K ∧ e ≤ kin k K' then
    ENNReal.ofReal (a ^ 2 * ‖ζ (K - K')‖ ^ 2 * (1 + cosSq (k + (K : E3)) (k + (K' : E3))) /
      ((kin k K - a) * (kin k K' - a))) else 0

/-- Right-hand side above the gap, `β = ρ b`. -/
def sumInH (k : E3) (η : Λ → ℂ) (β f : ℝ) : ℝ≥0∞ :=
  ∑' K : Λ, ∑' K' : Λ, if kin k K < f ∧ kin k K' < f then
    ENNReal.ofReal (‖η (K - K')‖ ^ 2 * (kin k K * kin k K' *
      (1 + cosSq (k + (K : E3)) (k + (K' : E3)))) / ((β - kin k K) * (β - kin k K'))) else 0

theorem vf_sum_apply {ι Λ : Type*} (s : Finset ι) (f : ι → VField Λ) (n : Λ × Fin 3) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  rw [FunLike.coe_sum, Finset.sum_apply]

/-- Dimension count: `dim V ≤ dim W + dim Φ(ker L)` if `Φ` is injective on `ker L`. -/
theorem finrank_le_add {V W X : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
    (L : V →ₗ[ℂ] W) (Φ : V →ₗ[ℂ] X) (h : ∀ c, L c = 0 → Φ c = 0 → c = 0) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W
      + Module.finrank ℂ (LinearMap.range (Φ ∘ₗ (LinearMap.ker L).subtype)) := by
  have hinj : Function.Injective (Φ ∘ₗ (LinearMap.ker L).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, hc⟩ h0
    exact Subtype.ext (h c hc h0)
  rw [LinearMap.finrank_range_of_inj hinj, ← LinearMap.finrank_range_add_finrank_ker L]
  gcongr
  exact Submodule.finrank_le _

theorem kin_pos (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0) (K : Λ) : 0 < kin k K :=
  pow_pos (norm_pos_iff.2 (hk K)) 2

/-- Vertex of the kernel below the gap: `√a P_T (p²-a)^{-1/2}` for `p² ≥ e`. -/
def vertE (k : E3) (a e : ℝ) (K : Λ) (i j : Fin 3) : ℂ :=
  if e ≤ kin k K then ((√a / √(kin k K - a) * projT (k + (K : E3)) i j : ℝ) : ℂ) else 0

/-- `(p²-a)^{1/2} p^{-2} ∇×` for `p² ≥ e`; it takes `h` to `(p²-a)^{1/2} t`. -/
def ampE (k : E3) (a e : ℝ) (K : Λ) (i j : Fin 3) : ℂ :=
  if e ≤ kin k K then
    ((√(kin k K - a) / kin k K : ℝ) : ℂ) * (Complex.I * (crossMat (k + (K : E3)) i j : ℂ)) else 0

theorem vertE_le (k : E3) {a e : ℝ} (hae : a < e) (K : Λ) (i j : Fin 3) :
    ‖vertE k a e K i j‖ ≤ √a / √(e - a) * 2 := by
  have h0 : 0 < √(e - a) := Real.sqrt_pos.2 (sub_pos.2 hae)
  unfold vertE
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have := abs_projT_le (k + (K : E3)) i j
    gcongr
  · simp; positivity

theorem ampE_le (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0) {a e : ℝ} (ha : 0 ≤ a) (K : Λ)
    (i j : Fin 3) : ‖ampE k a e K i j‖ ≤ 1 := by
  have hT := kin_pos k hk K
  unfold ampE
  split_ifs with h
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := abs_crossMat_le (k + (K : E3)) i j
    have h2 : √(kin k K - a) ≤ ‖k + (K : E3)‖ :=
      Real.sqrt_le_iff.2 ⟨norm_nonneg _, by unfold kin; linarith⟩
    rw [div_mul_eq_mul_div, div_le_one hT]
    calc _ ≤ ‖k + (K : E3)‖ * ‖k + (K : E3)‖ := by gcongr
      _ = kin k K := by unfold kin; ring
  · simp

/-- The inequality `⟨t,(T-a)t⟩ ≤ a⟨t,ζt⟩` for a field `E` whose curl `h` has no component with
`p² < e`, if `(1+ζ)E` is transverse and `⟨h,h⟩ ≤ a⟨E,(1+ζ)E⟩`. In terms of `φ = (T-a)^{1/2} t`. -/
theorem below_form (M : Dielectric Λ) (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0) {a e : ℝ}
    (ha : 0 ≤ a) (hae : a < e) (E h : VField Λ)
    (hE : ∀ K : Λ, curlAt (k + (K : E3)) (fun i => E (K, i)) = fun i => h (K, i))
    (hB : ∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * M.B E (K, i) = 0)
    (hen : ‖h‖ ^ 2 ≤ a * (⟪E, M.B E⟫_ℂ).re)
    (hcut : ∀ K : Λ, kin k K < e → ∀ i, h (K, i) = 0) (φ t' : VField Λ)
    (hφ' : φ = blockOp (ampE k a e) 1 (ampE_le k hk ha) h)
    (ht₀ : t' = blockOp (vertE k a e) _ (vertE_le k hae) φ) :
    ‖φ‖ ^ 2 ≤ (⟪t', M.Z t'⟫_ℂ).re ∧ (φ = 0 → h = 0) := by
  obtain ⟨t, tE⟩ : ∃ t : VField Λ, ∀ (K : Λ) i,
      t (K, i) = ∑ l, (projT (k + (K : E3)) i l : ℂ) * E (K, l) :=
    ⟨blockOp (fun (K : Λ) i j => (projT (k + (K : E3)) i j : ℂ)) 2 (fun K i j => by
      rw [Complex.norm_real]; exact abs_projT_le _ i j) E, fun _ _ => rfl⟩
  have tT : ∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * t (K, i) = 0 := fun K => by
    simp only [tE]; exact dot_projT _ (hk K) _
  have ct : ∀ K : Λ, curlAt (k + (K : E3)) (fun i => t (K, i)) = fun i => h (K, i) := fun K => by
    simp only [tE]; rw [← hE]; exact curlAt_projT _ _
  have nh : ∀ K : Λ, ∑ i, ‖h (K, i)‖ ^ 2 = kin k K * ∑ i, ‖t (K, i)‖ ^ 2 := fun K => by
    rw [kin, ← normSq_curlAt _ _ (tT K), ct]
  have t0 : ∀ K : Λ, kin k K < e → ∀ i, t (K, i) = 0 := by
    intro K hK i
    have h1 := nh K
    simp only [hcut K hK, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (kin_pos k hk K).ne'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 i
      (Finset.mem_univ i)
    simpa using h3
  have hφ : ∀ (K : Λ) i, φ (K, i) = (√(kin k K - a) : ℂ) * t (K, i) := by
    intro K i
    rw [hφ', blockOp_apply]
    by_cases hK : e ≤ kin k K
    · have hT : (kin k K : ℂ) ≠ 0 := by exact_mod_cast (kin_pos k hk K).ne'
      have h1 := curlAt_curlAt (k + (K : E3)) (fun i => t (K, i)) i
      rw [ct, tT, mul_zero, sub_zero, curlAt_eq] at h1
      simp only [ampE, ite_eq_left hK, mul_assoc] at h1 ⊢
      rw [← Finset.mul_sum, h1]
      rw [show ‖k + (K : E3)‖ ^ 2 = kin k K from rfl]
      push_cast; field_simp
    · rw [t0 K (not_le.1 hK)]
      simp [ampE, ite_eq_right hK]
  have ht' : t' = (√a : ℂ) • t := by
    ext ⟨K, i⟩
    rw [ht₀, blockOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hK : e ≤ kin k K
    · have h0 : (√(kin k K - a) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
      have h1 := projT_apply (k + (K : E3)) (fun i => t (K, i)) i
      rw [tT, mul_zero, zero_div, sub_zero] at h1
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hφ, vertE, ite_eq_left hK]
      push_cast; field_simp
    · rw [t0 K (not_le.1 hK)]
      simp [vertE, ite_eq_right hK]
  have nφ : ‖φ‖ ^ 2 = ‖h‖ ^ 2 - a * ‖t‖ ^ 2 := by
    refine (hasSum_norm_vf φ).unique ?_
    convert (hasSum_norm_vf h).sub ((hasSum_norm_vf t).mul_left a) using 1
    funext K
    rw [nh, ← sub_mul]
    by_cases hK : e ≤ kin k K
    · simp only [hφ, norm_mul, mul_pow, Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (show 0 ≤ kin k K - a by linarith)]
    · simp [hφ, t0 K (not_le.1 hK)]
  constructor
  · have hl : ⟪E - t, M.B (t + (E - t))⟫_ℂ = 0 := by
      rw [add_sub_cancel]
      refine (hasSum_inner_vf (E - t) (M.B E)).unique ?_
      convert hasSum_zero with K
      have e1 : ∀ i, conj ((E - t) (K, i)) * M.B E (K, i)
          = conj ((∑ l, (((k + (K : E3)) l : ℝ) : ℂ) * E (K, l)) / (‖k + (K : E3)‖ ^ 2 : ℝ))
            * ((((k + (K : E3)) i : ℝ) : ℂ) * M.B E (K, i)) := by
        intro i
        rw [FunLike.coe_sub, Pi.sub_apply, tE, projT_apply (k + (K : E3)) (fun l => E (K, l)) i,
          sub_sub_cancel, mul_div_assoc, map_mul, Complex.conj_ofReal]
        ring
      simp only [e1]
      rw [← Finset.mul_sum, hB, mul_zero]
    have hs := (schur_sign M.B.toLinearMap M.B_symm M.B_pos t (E - t) hl).2
    rw [add_sub_cancel] at hs
    change (⟪E, M.B E⟫_ℂ).re ≤ (⟪t, M.B t⟫_ℂ).re at hs
    rw [M.B_apply t, inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K] at hs
    have h1 : (((‖t‖ : ℂ)) ^ 2).re = ‖t‖ ^ 2 := by norm_cast
    have h2 : (⟪t', M.Z t'⟫_ℂ).re = a * (⟪t, M.Z t⟫_ℂ).re := by
      rw [ht', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt ha, Complex.re_ofReal_mul]
    rw [nφ, h2]
    have h3 := mul_le_mul_of_nonneg_left hs ha
    have h4 : (RCLike.ofReal ‖t‖ : ℂ) = (‖t‖ : ℂ) := rfl
    rw [h4, h1] at h3
    linarith
  · intro h0
    have h1 : t = 0 := by
      ext ⟨K, i⟩
      by_cases hK : e ≤ kin k K
      · have h2 := hφ K i
        rw [h0] at h2
        have h3 : (√(kin k K - a) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
        exact (mul_eq_zero.1 h2.symm).resolve_left h3
      · exact t0 K (not_le.1 hK) i
    rw [h0, h1] at nφ
    simpa using nφ.symm

/-- The square of the kernel below the gap, summed over the polarizations. -/
theorem vertE_sq (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0) (ζ : Λ → ℂ) {a e : ℝ} (ha : 0 ≤ a)
    (hae : a < e) (K K' : Λ) :
    ENNReal.ofReal (‖ζ (K - K')‖ ^ 2 *
        ∑ i, ∑ j, ‖∑ l, conj (vertE k a e K l i) * vertE k a e K' l j‖ ^ 2)
      = if e ≤ kin k K ∧ e ≤ kin k K' then
        ENNReal.ofReal (a ^ 2 * ‖ζ (K - K')‖ ^ 2 * (1 + cosSq (k + (K : E3)) (k + (K' : E3))) /
          ((kin k K - a) * (kin k K' - a))) else 0 := by
  by_cases h : e ≤ kin k K ∧ e ≤ kin k K'
  · rw [ite_eq_left h]
    congr 1
    have h1 : 0 < kin k K - a := by linarith [h.1]
    have h2 : 0 < kin k K' - a := by linarith [h.2]
    have e1 : ∀ i j, ‖∑ l, conj (vertE k a e K l i) * vertE k a e K' l j‖ ^ 2
        = a ^ 2 / ((kin k K - a) * (kin k K' - a)) *
          (∑ l, projT (k + (K : E3)) i l * projT (k + (K' : E3)) l j) ^ 2 := by
      intro i j
      have e2 : ∑ l, conj (vertE k a e K l i) * vertE k a e K' l j
          = ((√a / √(kin k K - a) * (√a / √(kin k K' - a)) *
            ∑ l, projT (k + (K : E3)) i l * projT (k + (K' : E3)) l j : ℝ) : ℂ) := by
        rw [Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [vertE, vertE, ite_eq_left h.1, ite_eq_left h.2, Complex.conj_ofReal, projT_symm _ l i]
        push_cast; ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [mul_pow, div_pow, Real.sq_sqrt ha, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
      field_simp
    simp only [e1, ← Finset.mul_sum]
    rw [polarization_sum _ _ (hk K) (hk K')]
    ring
  · rw [ite_eq_right h]
    have e1 : ∀ i j l, conj (vertE k a e K l i) * vertE k a e K' l j = 0 := by
      intro i j l
      rcases not_and_or.1 h with h | h <;> simp [vertE, h]
    simp [e1]

/-- Below the gap: `n_k(a) - 2 N_k(e) ≤ …`. -/
theorem light_counting_below (M : Dielectric Λ) (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0)
    (S : LightModes M k J) {a e : ℝ} (ha : 0 ≤ a) (hae : a < e) :
    numLevels S.μ (Set.Iic a) ≤ 2 * numPW (kin (Λ := Λ) k) e + sumOutE k M.ζ a e := by
  classical
  by_cases hK : {K : Λ | kin k K < e}.Finite
  swap
  · have : numPW (kin (Λ := Λ) k) e = ⊤ := by
      rw [numPW, Set.Infinite.encard_eq hK]; rfl
    rw [this]; simp
  have hF : {j | S.μ j ≤ a}.Finite := S.finite_below a
  have := hF.fintype
  have := hK.fintype
  let hm : ({j | S.μ j ≤ a} → ℂ) →ₗ[ℂ] VField Λ :=
    Fintype.linearCombination ℂ (fun j : {j | S.μ j ≤ a} => S.h j)
  have hm_apply : ∀ c, hm c = ∑ j, c j • S.h j := fun c => Fintype.linearCombination_apply ..
  have hmT : ∀ c (K : Λ), ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * hm c (K, i) = 0 := by
    intro c K
    have e1 : ∀ i, (((k + (K : E3)) i : ℝ) : ℂ) * hm c (K, i)
        = ∑ j, c j * ((((k + (K : E3)) i : ℝ) : ℂ) * S.h j (K, i)) := by
      intro i
      rw [hm_apply, vf_sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp only [e1]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, S.h_transverse, mul_zero]
  let L : ({j | S.μ j ≤ a} → ℂ) →ₗ[ℂ] ((K : {K : Λ | kin k K < e}) → plane (k + ((K : Λ) : E3))) :=
    LinearMap.pi fun K => LinearMap.codRestrict _
      (LinearMap.pi fun i => (lp.evalCLM ℂ (fun _ : Λ × Fin 3 => ℂ) 2 ((K : Λ), i)).toLinearMap ∘ₗ hm)
      (fun c => (mem_plane _ _).2 (hmT c K))
  have hL : ∀ c, L c = 0 → ∀ K : Λ, kin k K < e → ∀ i, hm c (K, i) = 0 := by
    intro c hc K hKe i
    have h1 := congrArg Subtype.val (congrFun hc ⟨K, hKe⟩)
    exact congrFun h1 i
  let Φ := blockOp (ampE k a e) 1 (ampE_le k hk ha) ∘ₗ hm
  have main : ∀ c, L c = 0 → ‖Φ c‖ ^ 2 ≤
      (⟪blockOp (vertE k a e) _ (vertE_le k hae) (Φ c),
        M.Z (blockOp (vertE k a e) _ (vertE_le k hae) (Φ c))⟫_ℂ).re ∧ (Φ c = 0 → hm c = 0) := by
    intro c hc
    set E : VField Λ := ∑ j, c j • S.e j with hEdef
    have hBE : M.B E = ∑ j, c j • M.B (S.e j) := by simp [hEdef]
    refine below_form M k hk ha hae E (hm c) ?_ ?_ ?_ (hL c hc) (Φ c) _ rfl rfl
    · intro K
      funext i
      have hS : ∀ j : J, S.h j (K, i)
          = ∑ l, Complex.I * (crossMat (k + (K : E3)) i l : ℂ) * S.e j (K, l) := fun j => by
        rw [← curlAt_eq (k + (K : E3)) (fun l => S.e j (K, l)) i, S.faraday]
      rw [hm_apply, vf_sum_apply, curlAt_eq]
      simp only [hEdef, vf_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hS]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · intro K
      have e1 : ∀ i, (((k + (K : E3)) i : ℝ) : ℂ) * M.B E (K, i)
          = ∑ j : {j | S.μ j ≤ a}, c j * (S.μ j : ℂ)⁻¹ * ((((k + (K : E3)) i : ℝ) : ℂ) *
              curlAt (k + (K : E3)) (fun i => S.h j (K, i)) i) := by
        intro i
        rw [hBE, vf_sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hμ : (S.μ j : ℂ) ≠ 0 := by exact_mod_cast (S.μ_pos j).ne'
        rw [S.ampere, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, M.B_apply, FunLike.coe_add,
          Pi.add_apply]
        field_simp
      simp only [e1]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, dot_curlAt, mul_zero]
    · have n1 : ‖hm c‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
        have h1 := (S.orthonormal.comp _ Subtype.val_injective).inner_sum c c Finset.univ
        have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hm c)
        rw [hm_apply] at h2 ⊢
        rw [show (∑ j, c j • S.h j) = ∑ j, c j • (S.h ∘ Subtype.val) j from rfl] at h2 ⊢
        rw [h1] at h2
        simp only [Complex.conj_mul'] at h2
        exact Complex.ofReal_injective (by push_cast; exact h2.symm)
      have n2 : ⟪E, M.B E⟫_ℂ = ((∑ j : {j | S.μ j ≤ a}, (S.μ j)⁻¹ * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hBE, hEdef]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, S.inner_e_B_e]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, ← Complex.conj_mul']; ring
        · intro j' _ hj'
          rw [ite_eq_right (fun h => hj' (Subtype.ext h))]; ring
        · exact fun h => absurd (Finset.mem_univ j) h
      rw [n1, n2, Complex.ofReal_re, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hμ := S.μ_pos j
      have hj : S.μ j ≤ a := j.2
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [← div_eq_mul_inv, one_le_div hμ]; exact hj
  have hinj : ∀ c, L c = 0 → Φ c = 0 → c = 0 := by
    intro c hc h0
    have h1 := (main c hc).2 h0
    rw [hm_apply] at h1
    funext j
    exact Fintype.linearIndependent_iff.1
      (S.orthonormal.linearIndependent.comp _ Subtype.val_injective) c h1 j
  have hcount := finrank_le_add L Φ hinj
  have hvert := finrank_le_vertex M.ζ M.ζ_sq M.Z M.Z_apply (vertE k a e) _ (vertE_le k hae)
    (LinearMap.range (Φ ∘ₗ (LinearMap.ker L).subtype)) (by
      rintro _ ⟨⟨c, hc⟩, rfl⟩
      exact (main c hc).1)
  simp only [vertE_sq k hk M.ζ ha hae] at hvert
  have hW : Module.finrank ℂ ((K : {K : Λ | kin k K < e}) → plane (k + ((K : Λ) : E3)))
      = 2 * Fintype.card {K : Λ | kin k K < e} := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_plane _ (hk _), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hW, Module.finrank_fintype_fun_eq_card] at hcount
  have c1 : numLevels S.μ (Set.Iic a) = (Fintype.card {j | S.μ j ≤ a} : ℝ≥0∞) := by
    change (({j | S.μ j ≤ a}.encard : ℕ∞) : ℝ≥0∞) = _
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]; rfl
  have c2 : numPW (kin (Λ := Λ) k) e = (Fintype.card {K : Λ | kin k K < e} : ℝ≥0∞) := by
    rw [numPW, Set.encard_eq_coe_toFinset_card, Set.toFinset_card]; rfl
  rw [c1, c2]
  calc (Fintype.card {j | S.μ j ≤ a} : ℝ≥0∞) ≤ _ := Nat.cast_le.2 hcount
    _ ≤ _ := by push_cast; exact add_le_add le_rfl hvert

/-- On transverse `x` that is orthogonal to the modes below `b` and has a square summable curl `y`:
`⟨∇×x, (1+η)∇×x⟩ ≥ ρ b ⟨x,x⟩`. (Bessel's inequality for the fields `√μ_j (1+ζ)e_j`, orthogonal in
the form of `1+η`.) This is the inequality for the quadratic form of `∇×(1+η)∇×`; `(1+η)∇×x` need not
have a square summable curl. -/
theorem magnetic_form_ge (M : Dielectric Λ) (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0)
    (S : LightModes M k J) {b : ℝ} (x y : VField Λ)
    (hT : ∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * x (K, i) = 0)
    (hy : ∀ K : Λ, curlAt (k + (K : E3)) (fun i => x (K, i)) = fun i => y (K, i))
    (horth : ∀ j, S.μ j < b → ⟪S.h j, x⟫_ℂ = 0) :
    M.ρ * b * ‖x‖ ^ 2 ≤ (⟪y, y + M.N y⟫_ℂ).re := by
  classical
  have hP := (S.parseval hk x hT).mul_left (M.ρ * b)
  rw [← hP.tsum_eq]
  refine hP.summable.tsum_le_of_sum_le fun s => ?_
  -- `v = ∑_{j ∈ s} ⟨h_j,x⟩ μ_j e_j`, compared with `y` in the form of `1+η`
  set c : J → ℂ := fun j => ⟪S.h j, x⟫_ℂ with hc
  set v : VField Λ := ∑ j ∈ s, (c j * S.μ j) • S.e j with hv
  have e1 : ∀ j, ⟪S.e j, y⟫_ℂ = c j := by
    intro j
    refine (hasSum_inner_vf (S.e j) y).unique ?_
    convert hasSum_inner_vf (S.h j) x using 1
    funext K
    have h := curlAt_herm (k + (K : E3)) (fun i => S.e j (K, i)) (fun i => x (K, i))
    rwa [hy, S.faraday] at h
  have e2 : ⟪v, y⟫_ℂ = ((∑ j ∈ s, S.μ j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, e1, map_mul, Complex.conj_ofReal, ← Complex.conj_mul']; ring
  have e3 : ⟪v, M.B v⟫_ℂ = ((∑ j ∈ s, S.μ j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hv, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      S.inner_e_B_e]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hμ : (S.μ j : ℂ) ≠ 0 := by exact_mod_cast (S.μ_pos j).ne'
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, map_mul, Complex.conj_ofReal, ← Complex.conj_mul']; field_simp
    · intro j' _ hj'; rw [ite_eq_right hj']; ring
    · exact fun h => absurd hj h
  have h := M.C_pos (y - M.B v)
  have e4 : ⟪y, v⟫_ℂ = ((∑ j ∈ s, S.μ j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, e2, Complex.conj_ofReal]
  rw [map_sub, M.CB, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_right, e4, M.B_symm v, M.BC, inner_smul_right, e2, M.B_symm v v, e3, sub_self,
    sub_zero, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, M.C_apply] at h
  refine le_trans ?_ (sub_nonneg.1 h)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ M.ρ_pos.le
  by_cases hj : S.μ j < b
  · simp [hc, horth j hj]
  · exact mul_le_mul_of_nonneg_right (not_lt.1 hj) (sq_nonneg _)

/-- Vertex of the kernel above the gap: `∇× (β-p²)^{-1/2}` for `p² < f`. -/
def vertH (k : E3) (β f : ℝ) (K : Λ) (i j : Fin 3) : ℂ :=
  if kin k K < f then
    ((1 / √(β - kin k K) : ℝ) : ℂ) * (Complex.I * (crossMat (k + (K : E3)) i j : ℂ)) else 0

/-- `(β-p²)^{1/2}` for `p² < f`. -/
def ampH (k : E3) (β f : ℝ) (K : Λ) (i j : Fin 3) : ℂ :=
  if kin k K < f then (if i = j then (√(β - kin k K) : ℂ) else 0) else 0

theorem vertH_le (k : E3) {β f : ℝ} (hfβ : f < β) (K : Λ) (i j : Fin 3) :
    ‖vertH k β f K i j‖ ≤ 1 / √(β - f) * √f := by
  have h0 : 0 < √(β - f) := Real.sqrt_pos.2 (sub_pos.2 hfβ)
  unfold vertH
  split_ifs with h
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |crossMat (k + (K : E3)) i j| ≤ √f :=
      (abs_crossMat_le _ i j).trans (Real.le_sqrt_of_sq_le h.le)
    gcongr
  · simp; positivity

theorem ampH_le (k : E3) (β f : ℝ) (K : Λ) (i j : Fin 3) : ‖ampH k β f K i j‖ ≤ √β := by
  unfold ampH
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by unfold kin; linarith [sq_nonneg ‖k + (K : E3)‖])
  · simp
  · simp

/-- The inequality `⟨h,(ρb-T)h⟩ ≤ ⟨∇×h,η∇×h⟩` for transverse `x` with components only at `p² < f`
that is orthogonal to the modes below `b`. In terms of `φ = (ρb-T)^{1/2} x`. -/
theorem above_form (M : Dielectric Λ) (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0)
    (S : LightModes M k J) {b f : ℝ} (hfb : f < M.ρ * b) (x : VField Λ)
    (hT : ∀ K : Λ, ∑ i, (((k + (K : E3)) i : ℝ) : ℂ) * x (K, i) = 0)
    (hcut : ∀ K : Λ, ¬ kin k K < f → ∀ i, x (K, i) = 0)
    (horth : ∀ j, S.μ j < b → ⟪S.h j, x⟫_ℂ = 0) :
    let φ := blockOp (ampH k (M.ρ * b) f) _ (ampH_le k (M.ρ * b) f) x
    let y := blockOp (vertH k (M.ρ * b) f) _ (vertH_le k hfb) φ
    ‖φ‖ ^ 2 ≤ (⟪y, M.N y⟫_ℂ).re ∧ (φ = 0 → x = 0) := by
  intro φ y
  set β := M.ρ * b with hβ
  have hφ : ∀ (K : Λ) i, φ (K, i) = (√(β - kin k K) : ℂ) * x (K, i) := by
    intro K i
    change ∑ l, ampH k β f K i l * x (K, l) = _
    by_cases hK : kin k K < f
    · simp [ampH, hK]
    · simp [ampH, hK, hcut K hK]
  have hs0 : ∀ K : Λ, kin k K < f → (√(β - kin k K) : ℂ) ≠ 0 := fun K hK => by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hy : ∀ K : Λ, curlAt (k + (K : E3)) (fun i => x (K, i)) = fun i => y (K, i) := by
    intro K
    funext i
    change _ = ∑ l, vertH k β f K i l * φ (K, l)
    rw [curlAt_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hK : kin k K < f
    · have := hs0 K hK
      rw [hφ, vertH, ite_eq_left hK]
      push_cast; field_simp
    · simp [hcut K hK, hφ]
  have ny : ∀ K : Λ, ∑ i, ‖y (K, i)‖ ^ 2 = kin k K * ∑ i, ‖x (K, i)‖ ^ 2 := fun K => by
    rw [kin, ← normSq_curlAt _ _ (hT K), hy]
  have nφ : ‖φ‖ ^ 2 = β * ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    refine (hasSum_norm_vf φ).unique ?_
    convert ((hasSum_norm_vf x).mul_left β).sub (hasSum_norm_vf y) using 1
    funext K
    rw [ny, ← sub_mul]
    by_cases hK : kin k K < f
    · simp only [hφ, norm_mul, mul_pow, Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (show 0 ≤ β - kin k K by linarith)]
    · simp [hφ, hcut K hK]
  constructor
  · have h := magnetic_form_ge M k hk S x y hT hy horth
    rw [inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K] at h
    have h1 : ((RCLike.ofReal ‖y‖ : ℂ) ^ 2).re = ‖y‖ ^ 2 := by
      change ((‖y‖ : ℂ) ^ 2).re = _; norm_cast
    rw [h1] at h
    rw [nφ]; linarith
  · intro h0
    ext ⟨K, i⟩
    by_cases hK : kin k K < f
    · have h2 := hφ K i
      rw [h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (hs0 K hK)
    · exact hcut K hK i

/-- The square of the kernel above the gap, summed over the polarizations. -/
theorem vertH_sq (k : E3) (hk : ∀ K : Λ, k + (K : E3) ≠ 0) (η : Λ → ℂ) {β f : ℝ} (hfβ : f < β)
    (K K' : Λ) :
    ENNReal.ofReal (‖η (K - K')‖ ^ 2 *
        ∑ i, ∑ j, ‖∑ l, conj (vertH k β f K l i) * vertH k β f K' l j‖ ^ 2)
      = if kin k K < f ∧ kin k K' < f then
        ENNReal.ofReal (‖η (K - K')‖ ^ 2 * (kin k K * kin k K' *
          (1 + cosSq (k + (K : E3)) (k + (K' : E3)))) / ((β - kin k K) * (β - kin k K'))) else 0 := by
  by_cases h : kin k K < f ∧ kin k K' < f
  · rw [ite_eq_left h]
    congr 1
    have h1 : 0 < β - kin k K := by linarith [h.1]
    have h2 : 0 < β - kin k K' := by linarith [h.2]
    have e1 : ∀ i j, ‖∑ l, conj (vertH k β f K l i) * vertH k β f K' l j‖ ^ 2
        = 1 / ((β - kin k K) * (β - kin k K')) *
          (∑ l, crossMat (k + (K : E3)) l i * crossMat (k + (K' : E3)) l j) ^ 2 := by
      intro i j
      have e2 : ∑ l, conj (vertH k β f K l i) * vertH k β f K' l j
          = ((1 / √(β - kin k K) * (1 / √(β - kin k K')) *
            ∑ l, crossMat (k + (K : E3)) l i * crossMat (k + (K' : E3)) l j : ℝ) : ℂ) := by
        rw [Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [vertH, vertH, ite_eq_left h.1, ite_eq_left h.2]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [mul_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
      field_simp
    simp only [e1, ← Finset.mul_sum]
    rw [polarization_sum_turned _ _ (hk K) (hk K')]
    simp only [kin]
    ring
  · rw [ite_eq_right h]
    have e1 : ∀ i j l, conj (vertH k β f K l i) * vertH k β f K' l j = 0 := by
      intro i j l
      rcases not_and_or.1 h with h | h <;> simp [vertH, h]
    simp [e1]

/-- The transverse field with given polarizations at finitely many plane waves. -/
def ofPlanes (k : E3) (f : ℝ) (hK : {K : Λ | kin k K < f}.Finite) :
    ((K : {K : Λ | kin k K < f}) → plane (k + ((K : Λ) : E3))) →ₗ[ℂ] VField Λ where
  toFun w := ⟨fun n => if h : kin k n.1 < f then (w ⟨n.1, h⟩ : Fin 3 → ℂ) n.2 else 0, by
    apply memL2_of_summable
    refine summable_of_hasFiniteSupport ((hK.prod (Set.finite_univ (α := Fin 3))).subset ?_)
    intro n hn
    refine ⟨?_, Set.mem_univ _⟩
    by_contra h
    exact hn (by simp [show ¬ kin k n.1 < f from h])⟩
  map_add' v w := by
    ext n
    by_cases h : kin k n.1 < f <;> simp [h]
  map_smul' c w := by
    ext n
    by_cases h : kin k n.1 < f <;> simp [h]

theorem ofPlanes_apply (k : E3) (f : ℝ) (hK : {K : Λ | kin k K < f}.Finite) (w) (K : Λ) (i : Fin 3) :
    ofPlanes k f hK w (K, i) = if h : kin k K < f then (w ⟨K, h⟩ : Fin 3 → ℂ) i else 0 := rfl

/-- Above the gap: `2 N_k(f) - n'_k(b) ≤ …`, `f < ρ b`. -/
theorem light_counting_above [DiscreteTopology Λ] (M : Dielectric Λ) (k : E3)
    (hk : ∀ K : Λ, k + (K : E3) ≠ 0) (S : LightModes M k J) {b f : ℝ} (_hf : 0 ≤ f)
    (hfb : f < M.ρ * b) :
    2 * numPW (kin (Λ := Λ) k) f ≤ numLevels S.μ (Set.Iio b) + sumInH k M.η (M.ρ * b) f := by
  classical
  have hK : {K : Λ | kin k K < f}.Finite := finite_kin_lt k f
  have hF : {j | S.μ j < b}.Finite := (S.finite_below b).subset fun j (h : S.μ j < b) => h.le
  have := hF.fintype
  have := hK.fintype
  let L : ((K : {K : Λ | kin k K < f}) → plane (k + ((K : Λ) : E3))) →ₗ[ℂ] ({j | S.μ j < b} → ℂ) :=
    LinearMap.pi fun j => (innerSL ℂ (S.h j)).toLinearMap ∘ₗ ofPlanes k f hK
  let Φ := blockOp (ampH k (M.ρ * b) f) _ (ampH_le k (M.ρ * b) f) ∘ₗ ofPlanes k f hK
  have main : ∀ w, L w = 0 → ‖Φ w‖ ^ 2 ≤
      (⟪blockOp (vertH k (M.ρ * b) f) _ (vertH_le k hfb) (Φ w),
        M.N (blockOp (vertH k (M.ρ * b) f) _ (vertH_le k hfb) (Φ w))⟫_ℂ).re ∧
        (Φ w = 0 → ofPlanes k f hK w = 0) := by
    intro w hw
    refine above_form M k hk S hfb (ofPlanes k f hK w) ?_ ?_ ?_
    · intro K
      simp only [ofPlanes_apply]
      by_cases h : kin k K < f
      · simp only [h, dite_true]
        exact (mem_plane _ _).1 (w ⟨K, h⟩).2
      · simp [h]
    · intro K h i
      simp [ofPlanes_apply, h]
    · exact fun j hj => congrFun hw ⟨j, hj⟩
  have hinj : ∀ w, L w = 0 → Φ w = 0 → w = 0 := by
    intro w hw h0
    have h1 := (main w hw).2 h0
    funext K
    apply Subtype.ext
    funext i
    have h2 := ofPlanes_apply k f hK w K i
    rw [h1, dite_eq_left (show kin k (K : Λ) < f from K.2)] at h2
    exact h2.symm
  have hcount := finrank_le_add L Φ hinj
  have hvert := finrank_le_vertex M.η M.η_sq M.N M.N_apply (vertH k (M.ρ * b) f) _ (vertH_le k hfb)
    (LinearMap.range (Φ ∘ₗ (LinearMap.ker L).subtype)) (by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      exact (main w hw).1)
  simp only [vertH_sq k hk M.η hfb] at hvert
  have hW : Module.finrank ℂ ((K : {K : Λ | kin k K < f}) → plane (k + ((K : Λ) : E3)))
      = 2 * Fintype.card {K : Λ | kin k K < f} := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_plane _ (hk _), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hW, Module.finrank_fintype_fun_eq_card] at hcount
  have c1 : numLevels S.μ (Set.Iio b) = (Fintype.card {j | S.μ j < b} : ℝ≥0∞) := by
    change (({j | S.μ j < b}.encard : ℕ∞) : ℝ≥0∞) = _
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]; rfl
  have c2 : numPW (kin (Λ := Λ) k) f = (Fintype.card {K : Λ | kin k K < f} : ℝ≥0∞) := by
    rw [numPW, Set.encard_eq_coe_toFinset_card, Set.toFinset_card]; rfl
  rw [c1, c2]
  calc 2 * (Fintype.card {K : Λ | kin k K < f} : ℝ≥0∞)
      = ((2 * Fintype.card {K : Λ | kin k K < f} : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ _ := Nat.cast_le.2 hcount
    _ ≤ _ := by push_cast; exact add_le_add le_rfl hvert

/-- The Bloch vectors with `k + K = 0` for some `K` do not matter in the average. -/
theorem ae_ne_zero [DiscreteTopology Λ] : ∀ᵐ k : E3, ∀ K : Λ, k + (K : E3) ≠ 0 := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  rw [ae_all_iff]
  intro K
  have h : ∀ᵐ k : E3, k ≠ -(K : E3) := by simp [ae_iff]
  filter_upwards [h] with k hk h0
  exact hk (eq_neg_of_add_eq_zero_left h0)

theorem cosSq_nonneg (p p' : E3) : 0 ≤ cosSq p p' := by unfold cosSq; positivity

theorem average_sumOutE [DiscreteTopology Λ] {D : Set E3} (hD : IsAddFundamentalDomain Λ D volume)
    (M : Dielectric Λ) {a e : ℝ} (_hae : a < e) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, sumOutE k M.ζ a e
      = ∑' G : Λ, ENNReal.ofReal (‖M.ζ G‖ ^ 2 * a ^ 2) * FoutE a e G := by
  have hs : MeasurableSet {x : E3 × E3 | e ≤ ‖x.1‖ ^ 2 ∧ e ≤ ‖x.2‖ ^ 2} :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun x : E3 × E3 => ‖x.1‖ ^ 2)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun x : E3 × E3 => ‖x.2‖ ^ 2))
  have hg : Measurable fun x : E3 × E3 => ENNReal.ofReal
      ((1 + cosSq x.1 x.2) / ((‖x.1‖ ^ 2 - a) * (‖x.2‖ ^ 2 - a))) := by
    unfold cosSq; fun_prop
  have h := average_double_restrict hD (fun G => ENNReal.ofReal (‖M.ζ G‖ ^ 2 * a ^ 2))
    (fun G => by simp [M.ζ_neg]) _ hs _ hg
  have e1 : ∀ k : E3, sumOutE k M.ζ a e = _ := fun k =>
    tsum_congr fun K => tsum_congr fun K' =>
      ite_eq_indicator {x : E3 × E3 | e ≤ ‖x.1‖ ^ 2 ∧ e ≤ ‖x.2‖ ^ 2}
        (fun x => ENNReal.ofReal ((1 + cosSq x.1 x.2) / ((‖x.1‖ ^ 2 - a) * (‖x.2‖ ^ 2 - a))))
        (k + (K : E3), k + (K' : E3)) _ Iff.rfl _ (‖M.ζ (K - K')‖ ^ 2 * a ^ 2) _ (by positivity) rfl
        (by simp only [kin]; ring)
  simp only [e1]
  rw [h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun G => ?_
  rw [mul_left_comm]
  simp only [FoutE, Set.mem_ofPred_eq]

theorem average_sumInH [DiscreteTopology Λ] {D : Set E3} (hD : IsAddFundamentalDomain Λ D volume)
    (M : Dielectric Λ) {β f : ℝ} (_hfβ : f < β) :
    ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ k in D, sumInH k M.η β f
      = ∑' G : Λ, ENNReal.ofReal (‖M.η G‖ ^ 2) * FinH β f G := by
  have hs : MeasurableSet {x : E3 × E3 | ‖x.1‖ ^ 2 < f ∧ ‖x.2‖ ^ 2 < f} :=
    (measurableSet_lt (by fun_prop : Measurable fun x : E3 × E3 => ‖x.1‖ ^ 2) measurable_const).inter
      (measurableSet_lt (by fun_prop : Measurable fun x : E3 × E3 => ‖x.2‖ ^ 2) measurable_const)
  have hg : Measurable fun x : E3 × E3 => ENNReal.ofReal
      (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 * (1 + cosSq x.1 x.2) / ((β - ‖x.1‖ ^ 2) * (β - ‖x.2‖ ^ 2))) := by
    unfold cosSq; fun_prop
  have h := average_double_restrict hD (fun G => ENNReal.ofReal (‖M.η G‖ ^ 2))
    (fun G => by simp [M.η_neg]) _ hs _ hg
  have e1 : ∀ k : E3, sumInH k M.η β f = _ := fun k =>
    tsum_congr fun K => tsum_congr fun K' =>
      ite_eq_indicator {x : E3 × E3 | ‖x.1‖ ^ 2 < f ∧ ‖x.2‖ ^ 2 < f}
        (fun x => ENNReal.ofReal
          (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 * (1 + cosSq x.1 x.2) / ((β - ‖x.1‖ ^ 2) * (β - ‖x.2‖ ^ 2))))
        (k + (K : E3), k + (K' : E3)) _ Iff.rfl _ (‖M.η (K - K')‖ ^ 2) _ (by positivity) rfl
        (by simp only [kin]; ring)
  simp only [e1]
  rw [h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun G => ?_
  rw [mul_left_comm]
  simp only [FinH, Set.mem_ofPred_eq]

end GapBound
