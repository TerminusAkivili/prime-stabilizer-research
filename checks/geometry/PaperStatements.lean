import ATGPrime
import ATGComposite

/- These queries record the geometry hypotheses and the specialization
to the two papers. The main six-paper query remains usable separately. -/

-- Hypotheses and conventions
#print Planar.Geometry.Ordinary
#print Planar.Geometry.AngleLaw
#print Planar.Geometry.CodeFormula
#print Planar.Geometry.width
#print Planar.Geometry.gaussian
#print Planar.Geometry.Labels
#print Planar.Geometry.Board.Local

-- Derivation of the finite rules
#check Planar.Geometry.Ordinary.spectrum
#check Planar.Geometry.quadrature
#check Planar.Geometry.cut_ranks
#check Planar.Geometry.codes
#check Planar.Geometry.correlation

-- Paper 1
#check Planar.Geometry.prime_products
#check Planar.Geometry.cubic_upper
#check Planar.Geometry.cubic_lower
#check Planar.Geometry.cubic_three_upper
#check Planar.Geometry.exact_blocks
#check Planar.Geometry.strange_lower
#check Planar.Geometry.exact_residue
#check Planar.Geometry.approx_residue

-- Paper 2
#check Planar.Geometry.exact_abelian
#check Planar.Geometry.abelian_products
