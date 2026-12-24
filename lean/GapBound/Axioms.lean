import GapBound.Examples

/-!
# Axioms used by the main theorems

Each line must list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of
Lean and Mathlib.
-/

namespace GapBound

-- the joined theorems
#print axioms scalar_gap_bound
#print axioms light_gap_bound

-- scalar waves
#print axioms counting_below
#print axioms counting_above
#print axioms average_numPW
#print axioms average_sumOut
#print axioms average_sumIn
#print axioms scalar_count
#print axioms lintegral_uv
#print axioms Fout_eq
#print axioms Fin_eq
#print axioms Iin_le
#print axioms Iout_le
#print axioms lintegral_log_div
#print axioms C_le
#print axioms N0_diff_ge
#print axioms scalar_analytic
#print axioms Iout_le_uniform
#print axioms scalar_window
#print axioms scalar_gap_law
#print axioms scalar_gap_law'
#print axioms scalar_gap_closed_of_const
#print axioms gm_lt_law
#print axioms scalar_gap_law_of_const
#print axioms scalar_elementary

-- light
#print axioms one_sub_rho
#print axioms one_sub_rho_le
#print axioms rho_le_one
#print axioms schur_sign
#print axioms polarization_sum
#print axioms polarization_sum_turned
#print axioms light_counting_below
#print axioms magnetic_form_ge
#print axioms light_counting_above
#print axioms average_sumOutE
#print axioms average_sumInH
#print axioms light_count
#print axioms light_window
#print axioms light_gap_law
#print axioms light_gap_law'
#print axioms lclosed_of_lshort
#print axioms lclosed_lt_law
#print axioms light_gap_law_of_const

-- the assumed structures can be fulfilled
#print axioms freeStates
#print axioms uniform
#print axioms uniform_modes

end GapBound
