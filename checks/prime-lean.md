# The odd-prime paper in Lean

[PDF](../papers/01-odd-prime.pdf) · [Printed types](statements.txt) · [Query source](PaperStatements.lean) · [Manuscript](../manuscripts/prime/body.tex) · [Planar hypotheses](geometry/statements.txt) · [From the plane](../code/ATGPrime.lean) · [Finite rules](../code/PaperPrime.lean) · [Rebuild script](../formal/script/parallel_audit.py)

## Statements

All powers of 2 in the table refer to the normalized states in the paper. A finite register is a finite vector space over the prime field. Functions into the complex numbers represent unnormalized vectors. The squared norm is `RankTransfer.mass`. The coefficient attached to each ray may be absorbed into its representative.

| Paper | Main declaration(s) | Scope |
| --- | --- | --- |
| 1.1 | [Planar.pure_products](../code/PrimeMain.lean) | Both inequalities. The same positive constant works for every finite family, including empty families, of normalized pure states on possibly different registers. The test vector is arbitrary on the full joint space. |
| 1.2 | [Planar.cubic_fidelity, exact_rank](../code/PrimeExact.lean), [cubic_three](../code/PaperPrime.lean) | The two maxima and the improved qutrit rate. The closed formulas are in [PrimeAnchor](../code/PrimeAnchor.lean). |
| 1.3 | [RegisterPath.normalized_extraction](../code/ExtractionInstrument.lean) | The machine precedes the universal input quantifier. The count is 2p²(p−2). All accepted outputs are scalar multiples of the cubic state. Total acceptance is positive on each pure nonstabilizer and uniformly positive on compact subsets of that set. |
| 1.4 | [Planar.exact_from_cubics, exact_products](../code/PrimeExact.lean) | Joint rank, with the cardinality of the set of nonstabilizer factors. No correlation assumption. |
| 2.1 | [PrimeWitness.shear_law](../code/Prime.lean), [Planar.shear_price_eq](../code/ShearEquality.lean) | Composition and both cases of the price. |
| 3.1 | [Planar.shear_criterion](../code/PrimeCriterion.lean), [cubic_in_bits](../code/PaperPrime.lean) | The test fraction has a natural numerator and positive denominator. The remaining parameters may be real. |
| 3.2 | [Planar.grouped_supports](../code/PrimeSupport.lean) | Each nonzero difference separately, with overhead m+1. Includes nonpositive saving. |
| 3.3 | [Planar.omitted_shears](../code/PrimeSupport.lean), [discarded_terms](../code/PrimeDiscard.lean) | An individual code, before averaging over the code. The exponent uses the unrounded parameter. The error is bounded in squared norm after multiplication by the mass of the wire tensor. |
| 4.1 | [Planar.residue_fidelity, residue_rank](../code/PaperPrime.lean) | Rates 22/10000 and 1/100. Neither uses the shear price. |
| 4.2 | [Planar.Switch.valid](../code/PlanarFive.lean) | Includes the scalar identity off the marked set and the mean squared action on every vector. |
| 4.3 | [Planar.common_fidelity](../code/PaperPrime.lean) | Rate 1/200 for every odd prime. |
| 5.1 | [AffinePhase.reduce_block](../code/BlockReduction.lean), [PauliLine.of_ray, to_ray](../code/PauliLine.lean) | A finite choice of sections for any nonzero nonstabilizer. |
| 5.2 | [DirectFilter.remove_point, reject](../code/RemovingPoint.lean) | One common frequency and shifts keep both designated entries and delete the requested point. |
| 6.1 | [Weyl.compare, alpha_eq_one](../code/WeylCompare.lean) | The factor is sin²(π/p)/16. The optimum over rays is attained. |
| 6.2 | [Weyl.compression](../code/DecoderCompress.lean) | A complete finite instrument independent of the input, a dimension cutoff depending only on p, and probability at least 1/6. |
| 6.3 | [Qutrit.strange_rank](../code/PrimeStrange.lean) | For every copy count and every error in [0,1), with exponent 874/1000000. This concerns the rank lower bound. The separate Strange conversion paper asks a different question. |

## From planar systems to the comparison

The declarations in the table expose useful intermediate assumptions. [ATGPrime](../code/ATGPrime.lean) proves the corresponding rank and fidelity bounds with the geometric inputs of Section 2. Read [the definitions](geometry/statements.txt#L1-L97) before the [specializations](geometry/statements.txt#L114-L151). The [proof audit](../REVIEW.md#odd) locates the external results in the reference edition.

1. [Ordinary](../code/GeoOrdinary.lean) assigns a nonnegative value to each finite planar tensor. The local map, tensor product, diagonal and direct sum laws are fields of this structure. The theorem takes a nonempty family of these structures. [The Gaussian normalization](../code/GeoNormal.lean), [width](../code/GeoWidth.lean), [the metric formulas](../code/GeoPerimeter.lean) and [the charts](../code/GeoSystem.lean) derive the finite spectral rules, including triangles and transport between endpoints. The proof of `exact_residue` uses only this first input.
2. [CodeFormula](../code/GeoGaussian.lean) gives a Gaussian integral of logarithmic flattening ranks for four-site additive codes. Lean proves the [rank calculation](../code/GeoRank.lean) and [rectangle quadrature](../code/GeoQuadrature.lean). It then derives [the graph rule](../code/GeoSystem.lean) used to price a shear. The code formula itself remains an assumption for these rates.
3. [AngleLaw](../code/GeoAngle.lean) bounds the cost of a product of wires at strictly positive squared cosine, for the same family of ordinary systems. [Correlation](../code/GeoCorrelation.lean) derives the normalized wire estimate used in the finite comparison. The modular construction behind the angle law is external.

[Planar.assemble](../code/PlanarComplete.lean) constructs the comparison scheme. The product theorem `prime_products` and the fidelity bound `approx_residue` use inputs 1 and 3. The shear bounds `cubic_lower` and `exact_blocks` use 1 and 2. The stronger approximate bounds `cubic_upper`, `cubic_three_upper` and `strange_lower` use all three. Theorem 1.3, Section 5 and Lemmas 6.1 and 6.2 use no geometry. Scanning kernel axioms alone cannot discharge the explicit hypotheses.

## Two physical implementations

The [additional queries](circuits/PaperStatements.lean) give [both statements](circuits/statements.txt) in the common circuit language. For Theorem 1.3, [transfer](../code/PrimeSend.lean) realizes each nonzero plan up to a nonzero scalar as a record of a stabilizer schedule. A plan with zero kernel is rejected. [extraction_circuit](../code/PrimeInstrument.lean) first draws the plan independently of the unknown input. The proof retains positivity on every nonstabilizer and a uniform lower bound on each compact set of them. The two implementations need not have the same record probabilities.

For Lemma 6.2, [the unitary test](../code/PrimeUnitary.lean) identifies the coherent change of coordinates as a Clifford, and [physical_read](../code/PrimeMeasurement.lean) reads out one coordinate. The mixture keeps both [the independent random choice and the full transcript](../code/PrimeMixture.lean). [compression_circuit](../code/PrimeCompression.lean) proves the cutoff and the bound 1/6 for this implementation. These are existence results at any finite size with no efficiency guarantee.

## Operational and quantitative details

[PauliLine.Ray](../code/PauliLine.lean) requires a nonzero vector whose joint Pauli eigenspace is one-dimensional. Its affine quadratic description is proved in both directions for odd primes. [PrimeRank](../code/PrimeRank.lean) uses the least natural number of summands. The zero-vector convention and nonemptiness of the sets of candidate ranks are handled explicitly. The fidelity formula in Lean takes a unit first argument.

The complete measurement maps in [FidelityGate](../code/FidelityGate.lean) have Gaussian kernels and the column Gram identity. The proof extends both the norm identity and preservation of stabilizer decompositions to spectators. [FidelityBranch](../code/FidelityBranch.lean) constructs the Gaussian kernels of the extraction paths. [FidelityTwirl](../code/FidelityTwirl.lean) completes a nonzero path using shifts and characters. The transfer argument sums unnormalized squared overlaps across the entire record set. No upper bound on conditional approximation error at a rare record is assumed. Zero-mass records contribute zero.

The compression argument uses an affine coordinate chart of directions in the prime vector space. The one-step error is summable in the number of remaining sites. [PrimeProductRate](../code/PrimeProductRate.lean) amplifies a single factor until its fourth moment is at most one half. For a contraction θ strictly between zero and one, a valid constant is −log(θ) sin²(π/p) / (16(1+log 2)). Repetition removes the rounding overhead before different factors are tensored. The copy count chosen in this argument may depend on a factor. The constant may not.

Some intermediate proofs use different constructions from those in the text. The circuit realizes the shear directly and uses the same two damage coordinates for tests and retained triples. It does not need independent permutations of slots. A weighted cover replaces the fixed-size cover. The general criterion clears a rational denominator along an unbounded subsequence. The fixed-code lemma separately handles floor rounding at every positive length. The product argument in Section 6 follows this order of amplification. The compression proof uses the alternative set of directions described above. The [certificate generator](../formal/script/lean_rates.py) chooses rational points and witnesses. The inequalities, including the tails of the series used for them, are checked in Lean. The numerical search and the optional tables for primes below 10,000 do not enter the theorem statements.
