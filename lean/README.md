# GapBound

Lean 4 proof of the upper bound on the width of a complete band gap from the article
"Complete photonic band gap in silica glass" (Supplemental Material, sections "Upper bound on the
gap width: scalar waves" and "Upper bound on the gap width: light").

Units are those of the supplement: `k₀ = 1`, the gap is the interval `(1-g/2, 1+g/2)` in energy
(scalar waves) or in `μ = (ω/ω₀)²` (light).

## Result

* `scalar_gap_bound`: with `q = ∑ |W_G|²/|G|` and `0 < q ≤ 0.02`, a gap has `g ≤ C q ln²(1/q)`,
  with `C = 1` for `q ≤ 0.01` and `C = 1.2` up to `0.02`. In addition `g ≤ 2c`.
* `light_gap_bound`: with `q = ∑ m_G/|G|`, `0 < q ≤ 0.02` and `∑ m_G ≤ 2.5 q`, a gap has
  `g ≤ C q ln²(1/q)`, with `C = 1` for `q ≤ 0.008` and `C = 1.2` up to `0.02`.

These two theorems do not use a numerical check. The supplement states `C = 1` for all `q ≤ 0.02`. That
range rests on Eqs. (const) and (lconst), which the supplement checks numerically on a grid. Here
these equations are explicit hypotheses of the theorems whose names end in `_of_const`. The hypotheses are
stated for all `|G| > 0`; the grid of the supplement covers `|G| ≤ 8` (scalar waves) and `|G| ≤ 6` (light),
13 values of `q` and three values of `1-ρ`.

The step that replaces the numerical check is `Iout_le_uniform`, a bound of `I_out` that holds for all `G`.
It is not in the supplement.

## Statements

"Proved" means proved from the definitions and the assumptions A1 to A3 below, where these enter.

| Supplement | Lean name | Status |
|---|---|---|
| Eq. (below), levels below the gap | `counting_below` | proved (A1) |
| Eq. (above), levels above the gap | `counting_above` | proved (A1) |
| Average over the zone | `average_numPW`, `average_sumOut`, `average_sumIn` | proved |
| Eq. (scount) | `scalar_count` | proved (A1) |
| `d³p = π du dv/(2\|G\|)`, `F = I/(16π²\|G\|)` | `lintegral_uv`, `Fout_eq`, `Fin_eq` | proved |
| `I_in ≤ ln²[b/(b-f)]` | `Iin_le` | proved |
| `I_out ≤ h(√e+\|G\|)² + C`, `C ≤ 4π²/3` | `Iout_le`, `C_le`, `lintegral_log_div` | proved |
| `N₀(f)-N₀(e) ≥ (g-2d)/[4π²(1+g²/90)]`, `g ≤ 1` | `N0_diff_ge` | proved |
| Eq. (analytic) | `scalar_analytic` | proved (A1) |
| Eq. (const), at the width `g_m` | `ConstCondition` | **assumed** where used |
| Eq. (closed) | `scalar_gap_closed_of_const` | proved from Eq. (const) (A1) |
| `g_m < q ln²(1/q)`, `q ≤ 0.02` | `gm_lt_law` | proved |
| Eq. (slaw), `q ≤ 0.02` | `scalar_gap_law_of_const` | proved from Eq. (const) (A1) |
| Eq. (slaw), `q ≤ 0.01` | `scalar_gap_law` | proved (A1) |
| `g ≤ 1.2 q ln²(1/q)`, `q ≤ 0.02` (not in the supplement) | `scalar_gap_law'` | proved (A1) |
| Elementary bound `g ≤ 2c`, scalar waves | `scalar_elementary` | proved (A1) |
| `1-ρ = -⟨ζη⟩ ≤ c_e c_i`, `1-ρ ≤ ∑ m_G`, `ρ ≤ 1` | `one_sub_rho`, `one_sub_rho_le`, `one_sub_rho_le_m`, `rho_le_one` | proved (A3) |
| Sign of the longitudinal term `X` | `schur_sign` | proved |
| Sum over polarizations `1 + cos²θ` | `polarization_sum`, `polarization_sum_turned` | proved |
| Light, below the gap | `light_counting_below` | proved (A2, A3) |
| Light, above the gap | `magnetic_form_ge`, `light_counting_above` | proved (A2, A3) |
| Eq. (lcount) | `light_count` | proved (A2, A3) |
| Eq. (lconst), at the width where Eq. (lshort) is an equality | `LightConstCondition` | **assumed** where used |
| Eq. (lclosed) from Eq. (lshort); its right-hand side `< 0.9 q ln²(1/q)` | `lclosed_of_lshort`, `lclosed_lt_law` | proved |
| Eq. (slaw) for light, `q ≤ 0.02`, constant 0.9 | `light_gap_law_of_const` | proved from Eq. (lconst) (A2, A3) |
| Eq. (slaw) for light, `q ≤ 0.008` | `light_gap_law` | proved (A2, A3) |
| `g ≤ 1.2 q ln²(1/q)` for light, `q ≤ 0.02` (not in the supplement) | `light_gap_law'` | proved (A2, A3) |

## What is assumed

* **A1, `BlochStates`.** For every Bloch vector there is a complete orthonormal system of Bloch states of
  finite kinetic energy, with finitely many levels below any energy. This is standard theory.
* **A2, `LightModes`.** The same for the modes of Maxwell's equations with `μ > 0`, complete in the
  transverse fields.
* **A3, `Dielectric`.** The medium is given by the Fourier coefficients of `ζ` and `η` and by the bounded
  operators of multiplication with them; `1+ζ` is symmetric and positive and `(1+η)(1+ζ) = ρ`.
* The potential (`Potential`) is given by its Fourier coefficients: `W_0 = 0`, `W_{-G}` is the complex
  conjugate of `W_G`, and `∑ |W_G|²` is finite.

A1 to A3 are hypotheses, not axioms. `Examples.lean` constructs them for `W = 0` and for the uniform medium, so
they are not contradictory. In both examples `q = 0`. For a general medium they are not constructed.

## What is not formalized

* The existence of Bloch states and modes, and the construction of `Potential` and `Dielectric` from functions
  `V(r)` and `ε(r)`.
* The numerical checks of Eqs. (const) and (lconst). Without them the constant 1 is not proved for
  `0.01 < q ≤ 0.02` (scalar waves) and `0.008 < q ≤ 0.02` (light).
* Eq. (const) with the remark on small `q` and large `|G|`, and the limits `c → 0` and `q → 0`.
* The scalar wave equation with the weight `1+ζ`.
* The elementary bound for light, Eq. (elem).
* The conversion from `g` to the relative width in frequency, hence Eq. (1) of the Letter in its final form. The
  supplement covers the conversion (a factor of at most 1.0022 at `q = 0.008`) with the constant 0.9 of
  `light_gap_law_of_const`. The constant 1 of `light_gap_law` leaves no room for this factor.
* The reduction to units with `k₀ = 1`, and Eqs. (short) and (lshort) for a general `d`.
* The bounds listed for the crystals. Their `q` (0.062 to 0.095) lies above 0.02, so that only Eq. (lcount),
  `light_count`, applies to them. Its numerical evaluation is not part of this project.
* The relation to the mean free path, and all other sections of the supplement.

## Remarks on the supplement

No inequality in the two sections was found to be wrong. One point of wording: above the gap for light, a
finite sum of plane waves is in general not in the domain of `∇×(1+η)∇×` when `ε` is discontinuous. The
inequality holds for the quadratic form, and this is what `magnetic_form_ge` states.

The proof differs from the text in three places. It works on the infinite reciprocal lattice. It replaces the
min-max principle by an orthonormal basis and Bessel's inequality. In the theorems without a
numerical condition it uses `2d = 5q` and `Iout_le_uniform`.

## Files

`Defs` definitions, `Counting` one Bloch vector, `Average` zone average and variables `u, v`, `Integrals`
bounds of the integrals, `Short` inequalities in one variable, `LightAux` and `Light` the parts special to light,
`Main` final theorems, `Examples` the assumptions can be fulfilled, `Axioms` list of axioms.

## Build

Install [elan](https://github.com/leanprover/elan), then in this folder

    lake exe cache get
    lake build

The versions are fixed in `lean-toolchain` (Lean 4.37.1) and `lake-manifest.json` (Mathlib v4.37.1). After the
download of the compiled Mathlib the build takes a few minutes. It prints the axioms of the main theorems;
only `propext`, `Classical.choice` and `Quot.sound` may appear. There is no `sorry` and no additional axiom.
The output of a build of the files of this project is in `build.log`.
