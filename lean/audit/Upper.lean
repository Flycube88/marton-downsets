import Marton.Sharp

/-! Reproduce the types and kernel dependency check for the upper bound. -/
open Marton
#print Marton.FixedProjection
#print Marton.FixedDimension
#print Marton.SharpEntropy
#check fixed_projection
#check downset_fixed_dimension
#check downset_sharp_entropy
#check downset_sharp_upper
#check downset_sharp_real
#print axioms Marton.Cert.covered_small
#print axioms Marton.Cert.covered_boost
#print axioms Marton.Cert.Covered.sound
#print axioms Marton.scalar_estimate
#print axioms Marton.boost_estimate
#print axioms Marton.fixed_projection
#print axioms Marton.downset_fixed_dimension
#print axioms Marton.downset_sharp_entropy
#print axioms Marton.downset_sharp_upper
#print axioms Marton.downset_cover_integer
#print axioms Marton.downset_sharp_real
