# The odd-prime paper in Lean

[PDF](../papers/01-odd-prime.pdf) · [Printed types](statements.txt) · [Query source](PaperStatements.lean) · [Manuscript](../manuscripts/prime/body.tex) · [Lean entry point](../code/PaperPrime.lean) · [Rebuild script](../formal/script/parallel_audit.py)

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

## Geometry retained as hypotheses

The scope is conditional exactly as in Section 2. The interfaces use the finite configurations needed in the proofs. The logical hypotheses are visible in the Lean theorem types. A check of axiom dependencies alone cannot establish them.

* Item 1 supplies a nonempty family of [Spectrum](../code/PlanarPair.lean) values. The nonnegative chart value represents the exponential of cost divided by the width at that scale. [FourChart](../code/PlanarFour.lean) and [ThreeChart](../code/TriChart.lean) package the rules for sums, products, local maps and diagonal wires, including sending four indices from the centre. [Atlas.relay](../code/PlanarAtlas.lean) transports the endpoints by wires. The two triangle charts can be contracted at their common centre.
* Item 2 enters as [Graphs](../code/PlanarComplete.lean) on additive permutation graphs. [GraphRule](../code/PlanarCut.lean) specifies the rectangular cut formula with the Gaussian weights already evaluated. The metric equations determine those weights by `rectangle_quadrature`. The projection counts for the shear are proved. This interface takes the specialized integral rule as input. It does not formalize Gaussian integration or the general code theorem.
* Item 3 enters as [WireCorrelation](../code/PlanarAtlas.lean). A common upper bound on the chart values relative to the wire controls the squared cosine with that wire. This formulation avoids taking a logarithm at zero. The family is the same one on which all the upper bounds hold.

[Planar.assemble](../code/PlanarComplete.lean) builds the comparison scheme. The numerical conclusions take no comparison scheme, extraction rate, or successful-code hypothesis from the caller. For 1.1, items 1 and 3 suffice. For 1.3 and Sections 5 and 6 up through Lemma 6.2, no geometry is used. The statement about exact rank in 4.1 needs only item 1.

## Operational and quantitative details

[PauliLine.Ray](../code/PauliLine.lean) requires a nonzero vector whose joint Pauli eigenspace is one-dimensional. Its affine quadratic description is proved in both directions for odd primes. [PrimeRank](../code/PrimeRank.lean) uses the least natural number of summands. The zero-vector convention and nonemptiness of the sets of candidate ranks are handled explicitly. The fidelity formula in Lean takes a unit first argument.

The complete measurement maps in [FidelityGate](../code/FidelityGate.lean) have Gaussian kernels and the column Gram identity. The proof extends both the norm identity and preservation of stabilizer decompositions to spectators. [FidelityBranch](../code/FidelityBranch.lean) constructs the Gaussian kernels of the extraction paths. [FidelityTwirl](../code/FidelityTwirl.lean) completes a nonzero path using shifts and characters. The transfer argument sums unnormalized squared overlaps across the entire record set. No upper bound on conditional approximation error at a rare record is assumed. Zero-mass records contribute zero.

The compression argument uses an affine coordinate chart of directions in the prime vector space. The one-step error is summable in the number of remaining sites. [PrimeProductRate](../code/PrimeProductRate.lean) amplifies a single factor until its fourth moment is at most one half. For a contraction θ strictly between zero and one, a valid constant is −log(θ) sin²(π/p) / (16(1+log 2)). Repetition removes the rounding overhead before different factors are tensored. The copy count chosen in this argument may depend on a factor. The constant may not.

Some intermediate proofs use different constructions from those in the text. The circuit realizes the shear directly and uses the same two damage coordinates for tests and retained triples. It does not need independent permutations of slots. A weighted cover replaces the fixed-size cover. The general criterion clears a rational denominator along an unbounded subsequence. The fixed-code lemma separately handles floor rounding at every positive length. The product argument in Section 6 follows this order of amplification. The compression proof uses the alternative set of directions described above. The [certificate generator](../formal/script/lean_rates.py) chooses rational points and witnesses. The inequalities, including the tails of the series used for them, are checked in Lean. The numerical search and the optional tables for primes below 10,000 do not enter the theorem statements.
