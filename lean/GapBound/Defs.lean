import Mathlib

/-!
# Objects of the supplement

Units: energies from the mean potential in units of `k₀²`, lengths in units of `1/k₀`.
All sums and integrals of nonnegative terms take values in `ℝ≥0∞`, so that no convergence has to
be assumed: an inequality with a divergent right-hand side is true but empty.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate

noncomputable section

namespace GapBound

/-- Wave vectors and positions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Square-summable families of Fourier coefficients. -/
abbrev L2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-! ## Medium: the scalar potential -/

/-- Fourier coefficients `W_G` of the real, square integrable, periodic potential
`W = (V - ⟨V⟩)/k₀²`; the mean is removed, `W_0 = 0`. -/
structure Potential (Λ : Type*) [AddCommGroup Λ] where
  w : Λ → ℂ
  w_zero : w 0 = 0
  w_neg : ∀ G, w (-G) = conj (w G)
  summable_sq : Summable fun G => ‖w G‖ ^ 2

/-- `c² = ∑ |W_G|²`. -/
def cSq {Λ : Type*} (w : Λ → ℂ) : ℝ := ∑' G, ‖w G‖ ^ 2

/-- `q = ∑ m_G / |G|`. The term `G = 0` is zero because `x / 0 = 0`. -/
def qSum {Λ : AddSubgroup E3} (m : Λ → ℝ) : ℝ := ∑' G : Λ, m G / ‖(G : E3)‖

/-- Kinetic energy `T_K = |k + K|²` of the plane wave `p = k + K`. -/
def kin {Λ : AddSubgroup E3} (k : E3) (K : Λ) : ℝ := ‖k + (K : E3)‖ ^ 2

/-! ## Counting functions -/

/-- `N_k(e)`: number of plane waves with `p² < e`. -/
def numPW {Λ : Type*} (T : Λ → ℝ) (e : ℝ) : ℝ≥0∞ := (({K | T K < e}.encard : ℕ∞) : ℝ≥0∞)

/-- Number of levels in a set of energies. -/
def numLevels {J : Type*} (E : J → ℝ) (s : Set ℝ) : ℝ≥0∞ := (({j | E j ∈ s}.encard : ℕ∞) : ℝ≥0∞)

/-- `N₀(E) = E^{3/2}/(6π²)`, free states per volume. -/
def N0 (E : ℝ) : ℝ := E ^ (3 / 2 : ℝ) / (6 * π ^ 2)

/-- `𝒟 = 2 (f^{3/2} - e^{3/2}) / (3 (f - e))`. -/
def Dfac (e f : ℝ) : ℝ := 2 * (f ^ (3 / 2 : ℝ) - e ^ (3 / 2 : ℝ)) / (3 * (f - e))

/-! ## Momentum integrals `F` -/

/-- `F_out(G)` of the supplement. -/
def Fout (a e : ℝ) (G : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ p in {p : E3 | e ≤ ‖p‖ ^ 2 ∧ e ≤ ‖p + G‖ ^ 2},
    ENNReal.ofReal (1 / ((‖p‖ ^ 2 - a) * (‖p + G‖ ^ 2 - a)))

/-- `F_in(G)` of the supplement. -/
def Fin' (b f : ℝ) (G : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ p in {p : E3 | ‖p‖ ^ 2 < f ∧ ‖p + G‖ ^ 2 < f},
    ENNReal.ofReal (1 / ((b - ‖p‖ ^ 2) * (b - ‖p + G‖ ^ 2)))

/-- `cos² θ`, `θ` the angle between two wave vectors. -/
def cosSq (p p' : E3) : ℝ := (inner ℝ p p') ^ 2 / (‖p‖ ^ 2 * ‖p'‖ ^ 2)

/-- `F_out^{(e)}(G)` for light. -/
def FoutE (a e : ℝ) (G : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ p in {p : E3 | e ≤ ‖p‖ ^ 2 ∧ e ≤ ‖p + G‖ ^ 2},
    ENNReal.ofReal ((1 + cosSq p (p + G)) / ((‖p‖ ^ 2 - a) * (‖p + G‖ ^ 2 - a)))

/-- `F_in^{(h)}(G)` for light; `β = ρ b`. -/
def FinH (β f : ℝ) (G : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * π) ^ 3) * ∫⁻ p in {p : E3 | ‖p‖ ^ 2 < f ∧ ‖p + G‖ ^ 2 < f},
    ENNReal.ofReal (‖p‖ ^ 2 * ‖p + G‖ ^ 2 * (1 + cosSq p (p + G)) /
      ((β - ‖p‖ ^ 2) * (β - ‖p + G‖ ^ 2)))

/-! ## The integrals `I` in the variables `u = p²`, `v = |p + G|²` -/

/-- The strip `|√u - √v| ≤ G ≤ √u + √v`, `u, v ≥ 0`; here `G > 0` is a length. -/
def strip (G : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ |√x.1 - √x.2| ≤ G ∧ G ≤ √x.1 + √x.2}

/-- `I_out`. -/
def Iout (a e G : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in strip G ∩ {x | e ≤ x.1 ∧ e ≤ x.2}, ENNReal.ofReal (1 / ((x.1 - a) * (x.2 - a)))

/-- `I_in`. -/
def Iin (b f G : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in strip G ∩ {x | x.1 < f ∧ x.2 < f}, ENNReal.ofReal (1 / ((b - x.1) * (b - x.2)))

/-- `cos² θ` in the variables `u, v`: `2 p·(p+G) = u + v - G²`. -/
def cosSqUV (G : ℝ) (x : ℝ × ℝ) : ℝ := (x.1 + x.2 - G ^ 2) ^ 2 / (4 * x.1 * x.2)

/-- `I_out^{(e)}`. -/
def IoutE (a e G : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in strip G ∩ {x | e ≤ x.1 ∧ e ≤ x.2},
    ENNReal.ofReal ((1 + cosSqUV G x) / ((x.1 - a) * (x.2 - a)))

/-- `I_in^{(h)}`, `β = ρ b`. -/
def IinH (β f G : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in strip G ∩ {x | x.1 < f ∧ x.2 < f},
    ENNReal.ofReal (x.1 * x.2 * (1 + cosSqUV G x) / ((β - x.1) * (β - x.2)))

end GapBound
