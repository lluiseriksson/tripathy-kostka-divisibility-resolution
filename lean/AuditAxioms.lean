import TripathyDivisibility

open TripathyDivisibility

#print axioms pow2_sub2_mod4
#print axioms pow2_sub2_not_dvd_pow2
#print axioms tauMem_invol
#print axioms tauMem_no_fixed_point
#print axioms doubled_mod2_eq_zero
#print axioms monE12_length
#print axioms monE13_length
#print axioms monE123_length
#print axioms alpha_prefix_eq
#print axioms alpha_fixed_point
#print axioms alpha_iter_fixed
#print axioms alpha_final_one
#print axioms alpha_all_r_eq_one
#print axioms beta_prefix_eq
#print axioms beta_fixed_point
#print axioms beta_iter_fixed
#print axioms beta_final_one
#print axioms beta_all_r_eq_one
#print axioms primary_T4_eq
#print axioms primary_T4_mod4
#print axioms primary_T4_not_dvd4
#print axioms deficit_pos
#print axioms conj5_unique_col
#print axioms conj5_even_pow_neg_one
#print axioms conj5_not_dvd_one
#print axioms conj5_p3_witness_val
#print axioms conj5_p3_witness_not_dvd

def main : IO Unit :=
  IO.println "AuditAxioms: 27 declarations audited."
