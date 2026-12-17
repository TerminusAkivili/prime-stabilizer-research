# Finite abelian systems in Lean

[PDF](../papers/02-composite.pdf) · [Printed types](statements.txt) · [Query source](PaperStatements.lean) · [Manuscript](../manuscripts/composite/body.tex) · [Lean entry point](../code/PaperComposite.lean) · [Clean build and dependency check](../formal/script/parallel_audit.py)

## Statements

The namespace is `AbelPauli`. A register is any finite additive abelian group X. An amplitude vector is a function from X to the complex numbers. Unit mass means that the sum of squared moduli is one. The translation convention evaluates the input at x+a. Reversing the shift and changing a scalar representative leaves the Pauli rays and outcome spaces unchanged.

| Paper | Declarations | Scope |
| --- | --- | --- |
| 1.1 | [one_copy_full](../code/AbelOne.lean), [Route.safe, Route.power, one_copy](../code/AbelRoute.lean) | One finite menu per group. An input can choose its own successful entry. Each entry is a sequence of prime-order measurements, logical decoders and a final change of coordinates. Nonzero probability, divisibility of the output prime and preservation on entangled inputs are proved. |
| 5.1 | [physical_conversion, scores_eq, can_iff](../code/AbelRealize.lean), [uniform_conversion](../code/AbelUniform.lean) | For every integer d ≥ 2 and every γ > 0, one positive constant works for all finite groups killed by d, with no order bound. The supremum ranges over positive copy counts and full instruments with the output cap. |
| 5.2 | [Channel.records, Channel.mean](../code/AbelRecords.lean) | Both inequalities, with the denominator moved to the left. The output group depends on the record. Integer division, unused copies, independent repetition and the complete expectation are included. |
| 5.3 | [Draw.one_measurement, Draw.logical](../code/AbelOneStep.lean), [Draw.variance_exact](../code/AbelVariance.lean), [push_alpha](../code/AbelLogical.lean) | Uniform nonzero label and uniform outcome for any elementary isotropic subgroup and commuting lift. The constant is p+2p³. Impossible records have zero logical statistic. An actual decoder realizes the statistic on every nonzero record. |
| 6.1 | [large_sector](../code/AbelUniform.lean), [make_tests](../code/AbelTests.lean) | A uniform finite modulus for the implication in the paper. Given the lower-exponent induction hypothesis and fixed positive thresholds on the gap and a sector probability, the conversion rate has a strictly positive lower bound. |
| 7.1 | [exact_products](../code/AbelExact.lean) | Assumes only the exact inequality in (7.1) for the prime divisors of d. The exponent is B / (200 s max Kₚ), with s the number of distinct prime divisors. |
| 7.2 | [approx_products, ProductEstimates](../code/AbelApprox.lean) | Assumes only the fidelity inequality in (7.1). The positive constant precedes the quantifiers over the index set, all register sizes and groups, all inputs, the joint approximant and its error. The result includes the bound for every nearby vector and for the minimum approximate rank. |

## Operational model

[Duality](../code/AbelDual.lean), [modes](../code/AbelMode.lean), [commuting lifts](../code/AbelLift.lean) and [the projector calculus](../code/AbelProject.lean) use the full character group and work for nonfree subgroups. [AbelCritical](../code/AbelCritical.lean) and [AbelReduce](../code/AbelReduce.lean) rule out the irreducible alternatives in the one-copy argument. [AbelDecoder](../code/AbelDecoder.lean) uses a physical change of coordinates and restriction to a coset. [AbelAffine](../code/AbelAffine.lean) treats logical labels in both directions. The map extending a branch to spectators is part of [Safe](../code/AbelSafe.lean).

The [circuit syntax](../code/AbelChannel.lean) has finite intermediate systems and records, Clifford transformations, stabilizer preparation, measurement, classical randomness, spectator wires, repetition and adaptation. [Exec.sound](../code/AbelExec.lean) derives the full Gram identity and the spectator condition from this syntax. A [Protocol](../code/AbelOutputs.lean) gives the output count on each record, a cap, the cubic-product promise on the specified input and the exponential moment including every record. A scalar wire means that everything was measured. [Can.realize](../code/AbelRealize.lean) compiles the inductive conversion rules to such a protocol. The reverse direction and equality of the two score sets are also proved. The zero vector has a harmless normalization convention only where the Born weight is zero.

[AbelPrime](../code/AbelPrime.lean) connects the prime ray definitions and the odd-prime filters. [AbelSix](../code/AbelSix.lean) gives a direct six-qubit filter. The copy counts are 6 and 2p²(p−2), respectively. The [Bell readout](../code/AbelReward.lean) embeds a nonzero spectator-preserving linear map into a complete physical instrument with a known positive scaling. [Bounded size](../code/AbelBounded.lean) uses compactness and a finite family of group laws.

## Proof choices

* The induction parameter at exponent e is a bound on the order of eX. This includes a bounded extra summand. [The quotient](../code/AbelReader.lean) reads nX modulo pnX when e=pn. [The section estimate](../code/AbelSize.lean) applies after additional affine equations, including a previous sequence of measurements.
* [The large-sector tests](../code/AbelTriple.lean) use three copies for every p. The permutations of (x,x,y) have equal weight. Their affine combination (2x−y,y,y) has probability at most P(y)². [The mean bound](../code/AbelTriMean.lean) sums all retained records. It allows their individual probabilities to tend to zero.
* [The self-duality and pair identities](../code/AbelMoyal.lean) start with amplitudes. [The Fourier expansion](../code/AbelRandom.lean) uses the actual eigenprojectors. [The stopped experiment](../code/AbelStopping.lean) samples the original subgroup with all its directions. Redundant measurements are allowed. Either the number of possible joint sectors drops or a surviving branch multiplies the likelihood ratio by p. [The depth](../code/AbelProgress.lean) therefore drops at every active step. [The full leaf law](../code/AbelLeaves.lean) keeps physical probabilities and the reference likelihood distinct. Its selected mass is at least 2ε/27 under the stated small-collision and budget hypotheses. [AbelDescent](../code/AbelDescent.lean) constructs all descent data and performs strong induction on e.
* [The rank](../code/AbelRank.lean) is a minimum over complex decompositions. The tensor factors of the approximant may be entangled. [Contraction against an arbitrary unit vector](../code/AbelContract.lean) uses the coprime splitting of each stabilizer. [Mixed prime outputs](../code/AbelReserve.lean) are bounded at discount log(2)/(5000s). [Transport](../code/AbelTransport.lean) sums the entire instrument without dividing by small conditional probabilities. [Regrouping](../code/AbelAsymptotic.lean) uses common multiples of the copy counts and lets the score loss go to zero.

## External inputs

Neither the one-copy nor the conversion theorem requires a rank estimate or a planar hypothesis. [ExactInput and ApproxInput](../code/AbelPrimes.lean) state the two distinct hypotheses of Section 7 using normalized cubic states. [PaperComposite](../code/PaperComposite.lean) proves both estimates from the planar hypotheses in the first paper. Its declarations `planar_exact_products` and `planar_approx_products` cover every integer d ≥ 2. The exact case uses only the spectral input. The fidelity case also uses the wire correlation input. No shear price or separate assumption at p = 2 is needed.

## The binary calculation

The odd-prime cases use the first paper's residue estimates. For p = 2 the [square of a stabilizer amplitude](../code/BinarySquare.lean) is proportional to a character on the support. The [three-copy identity](../code/BinaryTriple.lean) expresses the product of three amplitudes through one copy of the state and a [sum over its Pauli modes](../code/BinarySignal.lean). The [three local ports](../code/BinaryPorts.lean) give a code over the binary field. Applying the code bound and cancelling one copy gives [the triangle bound](../code/BinaryTriangle.lean) without division by two in the field. The case of zero chart value is treated separately.

[BinaryPhase](../code/BinaryPhase.lean) checks vanishing third differences. [BinaryWave](../code/BinaryWave.lean), [BinaryPath](../code/BinaryPath.lean) and [BinaryPair](../code/BinaryPair.lean) carry the full Pauli dictionary through the two wings of the circuit. [BinarySwap](../code/BinarySwap.lean) proves the swap price and the event probability one half. The [exact](../code/RateExactDiff2.lean) and [fidelity](../code/RateDiff2.lean) rate certificates yield the [normalized binary inequalities](../code/BinaryRank.lean) at every copy count.

```sh
PROOF_ROOTS=PaperComposite PROOF_JOBS=4 python3 formal/script/parallel_audit.py /path/to/mathlib formal/lean code
```
