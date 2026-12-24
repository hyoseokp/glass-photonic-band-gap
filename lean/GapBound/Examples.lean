import GapBound.Main

/-!
# The hypotheses can be fulfilled

`BlochStates`, `Dielectric` and `LightModes` are assumed in the theorems. Here they are constructed
for the empty lattice, `W = 0`, and for the uniform medium. This shows that the structures are not
contradictory, in particular for Bloch vectors with `k + K = 0`. It does not replace the existence
theorem for a general medium.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace GapBound

variable {Λ : AddSubgroup E3}

/-- `W = 0`. -/
def zeroPotential (Λ : AddSubgroup E3) : Potential Λ where
  w := fun _ => 0
  w_zero := rfl
  w_neg := by simp
  summable_sq := by simp

open Classical in
theorem free_state_apply (j K : Λ) :
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 Λ)) : HilbertBasis Λ ℂ (L2 Λ)) j K
      = if K = j then 1 else 0 := by
  rw [← HilbertBasis.repr_symm_single]
  change (lp.single 2 j (1 : ℂ) : L2 Λ) K = _
  by_cases h : K = j
  · subst h; simp
  · simp [h]

open Classical in
/-- For `W = 0` the plane waves are the Bloch states and `|k+K|²` the levels. -/
def freeStates [DiscreteTopology Λ] (k : E3) :
    BlochStates (kin (Λ := Λ) k) (zeroPotential Λ).w Λ where
  state := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 Λ))
  E := kin k
  finite_below := fun a => (finite_kin_lt k (a + 1)).subset fun K (hK : kin k K ≤ a) =>
    show kin k K < a + 1 by linarith
  kinetic := fun j => summable_of_ne_finset_zero (s := {j}) fun K hK => by
    have h : K ≠ j := by simpa using hK
    rw [free_state_apply, ite_eq_right h]; simp
  eigen := fun j K => by
    rw [free_state_apply]
    by_cases h : K = j
    · subst h; simp [zeroPotential]
    · simp [zeroPotential, h]

/-- The uniform medium, `ζ = η = 0`, `ρ = 1`. -/
def uniform (Λ : AddSubgroup E3) : Dielectric Λ where
  ζ := fun _ => 0
  η := fun _ => 0
  ρ := 1
  ρ_pos := one_pos
  ζ_zero := rfl
  η_zero := rfl
  ζ_neg := by simp
  η_neg := by simp
  ζ_sq := by simp
  η_sq := by simp
  Z := 0
  N := 0
  Z_apply := by simp
  N_apply := by simp
  symm := by simp
  pos := fun x => by
    have : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    change 0 ≤ (⟪x, x + 0⟫_ℂ).re
    rw [add_zero, this]; positivity
  inv := by simp

/-- Two real polarization vectors across `p ≠ 0`. -/
theorem exists_polarization (p : E3) (hp : p ≠ 0) : ∃ u : Fin 2 → Fin 3 → ℂ,
    (∀ s t, ∑ i, conj (u s i) * u t i = if s = t then 1 else 0) ∧
    (∀ s, ∑ i, ((p i : ℝ) : ℂ) * u s i = 0) ∧
    ∀ v : Fin 3 → ℂ, ∑ i, ((p i : ℝ) : ℂ) * v i = 0 → (∀ s, ∑ i, conj (u s i) * v i = 0) →
      v = 0 := by
  have hg : 0 < ‖p‖ := norm_pos_iff.2 hp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
    (ι := Fin 3) (by simp) (v := fun _ => ‖p‖⁻¹ • p) (s := {0})
    (by
      refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      simp [norm_smul, hg.ne'])
  have hp0 : p = ‖p‖ • b 0 := by rw [hb 0 rfl, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hin : ∀ x y : E3, inner ℝ x y = ∑ i, x i * y i := fun x y => by
    rw [inner_E3, Fin.sum_univ_three]
  have horth : ∀ s t, ∑ i, b s i * b t i = if s = t then 1 else 0 := fun s t => by
    rw [← hin]; exact orthonormal_iff_ite.1 b.orthonormal s t
  refine ⟨fun s i => ((b s.succ i : ℝ) : ℂ), fun s t => ?_, fun s => ?_, fun v h0 h1 => ?_⟩
  · have h := horth s.succ t.succ
    simp only [Fin.succ_inj] at h
    have h' := congrArg Complex.ofReal h
    simp only [Complex.conj_ofReal]
    rw [Complex.ofReal_sum] at h'
    simp only [Complex.ofReal_mul] at h'
    rw [h']; split_ifs <;> simp
  · have h : ∑ i, p i * b s.succ i = 0 := by
      rw [← hin, hp0, real_inner_smul_left, orthonormal_iff_ite.1 b.orthonormal,
        ite_eq_right (Fin.succ_ne_zero s).symm, mul_zero]
    have h' := congrArg Complex.ofReal h
    rw [Complex.ofReal_sum] at h'
    simpa only [Complex.ofReal_mul, Complex.ofReal_zero] using h'
  · -- real and imaginary part of `v` are orthogonal to the whole basis
    have key : ∀ x : E3, (∀ s, ∑ i, b s i * x i = 0) → x = 0 := fun x hx => by
      refine b.repr.injective (PiLp.ext fun s => ?_)
      rw [map_zero, b.repr_apply_apply, hin]; exact hx s
    have hall : ∀ s, ∑ i, ((b s i : ℝ) : ℂ) * v i = 0 := by
      intro s
      refine Fin.cases ?_ (fun t => by simpa only [Complex.conj_ofReal] using h1 t) s
      have h2 : ∑ i, ((p i : ℝ) : ℂ) * v i = (‖p‖ : ℂ) * ∑ i, ((b 0 i : ℝ) : ℂ) * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hp0]
        simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
      rw [h2] at h0
      exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hg.ne')
    have hre := key (WithLp.toLp 2 fun i => (v i).re) fun s => by
      simpa [Fin.sum_univ_three] using congrArg Complex.re (hall s)
    have him := key (WithLp.toLp 2 fun i => (v i).im) fun s => by
      simpa [Fin.sum_univ_three] using congrArg Complex.im (hall s)
    ext i
    refine Complex.ext ?_ ?_
    · simpa using congrArg (fun x : E3 => x i) hre
    · simpa using congrArg (fun x : E3 => x i) him

open Classical in
/-- A field with the single wave vector `K`. -/
def pol (K : Λ) (v : Fin 3 → ℂ) : VField Λ := ∑ i, lp.single 2 (K, i) (v i)

theorem pol_apply_self (K : Λ) (v : Fin 3 → ℂ) (i : Fin 3) : pol K v (K, i) = v i := by
  classical
  rw [pol, vf_sum_apply]
  simp [Pi.single_apply]

theorem pol_apply_ne {K K' : Λ} (h : K' ≠ K) (v : Fin 3 → ℂ) (i : Fin 3) : pol K v (K', i) = 0 := by
  classical
  rw [pol, vf_sum_apply]
  simp [h]

theorem inner_pol (K : Λ) (v : Fin 3 → ℂ) (x : VField Λ) :
    ⟪pol K v, x⟫_ℂ = ∑ i, conj (v i) * x (K, i) := by
  classical
  rw [pol, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [lp.inner_single_left]; simp [mul_comm]

/-- The modes of the uniform medium: two polarizations for each `p = k + K ≠ 0`, `μ = p²`. -/
theorem uniform_modes [DiscreteTopology Λ] (k : E3) :
    Nonempty (LightModes (uniform Λ) k ({K : Λ // k + (K : E3) ≠ 0} × Fin 2)) := by
  classical
  choose u hu1 hu2 hu3 using fun K : {K : Λ // k + (K : E3) ≠ 0} => exists_polarization _ K.2
  have hpos : ∀ K : {K : Λ // k + (K : E3) ≠ 0}, 0 < kin k K.1 := fun K =>
    pow_pos (norm_pos_iff.2 K.2) 2
  have hne : ∀ K : {K : Λ // k + (K : E3) ≠ 0}, (kin k K.1 : ℂ) ≠ 0 := fun K => by
    exact_mod_cast (hpos K).ne'
  have hc0 : ∀ p : E3, curlAt p (fun _ => 0) = fun _ => 0 := fun p => by
    ext i; rw [curlAt_eq]; simp
  have hcc : ∀ (K : {K : Λ // k + (K : E3) ≠ 0}) (s : Fin 2),
      curlAt (k + (K.1 : E3)) (curlAt (k + (K.1 : E3)) (u K s)) = fun i => (kin k K.1 : ℂ) * u K s i := by
    intro K s
    ext i
    rw [curlAt_curlAt, hu2 K s]
    simp [kin]
  have hsm : ∀ (p : E3) (c : ℂ) (v : Fin 3 → ℂ),
      curlAt p (fun i => c * v i) = fun i => c * curlAt p v i := by
    intro p c v
    ext i
    simp only [curlAt_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨{
    e := fun j => pol j.1.1 fun i => (kin k j.1.1 : ℂ)⁻¹ * curlAt (k + (j.1.1 : E3)) (u j.1 j.2) i
    h := fun j => pol j.1.1 (u j.1 j.2)
    μ := fun j => kin k j.1.1
    μ_pos := fun j => hpos j.1
    finite_below := fun a => ?_
    faraday := fun j K => ?_
    ampere := fun j K => ?_
    orthonormal := ?_
    complete := fun x hx hx0 hxh => ?_ }⟩
  · have h1 := (finite_kin_lt (Λ := Λ) k (a + 1)).preimage
      (f := fun K : {K : Λ // k + (K : E3) ≠ 0} => K.1) Subtype.val_injective.injOn
    refine (h1.prod (Set.finite_univ (α := Fin 2))).subset fun j hj => ⟨?_, trivial⟩
    exact lt_of_le_of_lt (show kin k j.1.1 ≤ a from hj) (lt_add_one a)
  · by_cases hK : K = j.1.1
    · subst hK
      simp only [pol_apply_self]
      rw [hsm, hcc]
      ext i
      rw [inv_mul_cancel_left₀ (hne j.1)]
    · simp only [pol_apply_ne hK]; exact hc0 _
  · by_cases hK : K = j.1.1
    · subst hK
      simp only [pol_apply_self]
      ext i
      simp [uniform, mul_inv_cancel_left₀ (hne j.1)]
    · simp only [pol_apply_ne hK]
      rw [hc0]
      simp [uniform]
  · rw [orthonormal_iff_ite]
    rintro ⟨K, s⟩ ⟨K', t⟩
    rw [inner_pol]
    by_cases hK : K = K'
    · subst hK
      simp only [pol_apply_self, hu1, Prod.mk.injEq, true_and]
    · have h1 : K.1 ≠ K'.1 := fun h => hK (Subtype.ext h)
      simp [pol_apply_ne h1, hK]
  · ext ⟨K, i⟩
    by_cases hK : k + (K : E3) = 0
    · simpa using hx0 K hK i
    · have h1 := hu3 ⟨K, hK⟩ (fun i => x (K, i)) (hx K) fun s => by
        have := hxh (⟨K, hK⟩, s)
        rwa [inner_pol] at this
      simpa using congrFun h1 i

end GapBound
