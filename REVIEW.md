# Proof audit

**Version 1.3.0, 17 December 2026 (UTC).** This review records which claims were checked, which assumptions remain explicit and where two calculations could share an error. AI carried out the review and the separate computational passes. There has been no independent human verification or peer review.

Start with [the 41 numbered results](checks/RESULTS.md) and the [statements printed by Lean](checks/statements.txt). The two further sets of queries expose [the geometric hypotheses](checks/geometry/statements.txt) and [physical realizations of two odd-prime constructions](checks/circuits/statements.txt). The proofs use the stated mathematical models. A kernel check does not certify the interpretation of those models, the match to every sentence in the manuscripts or the originality of the arguments.

<a id="odd"></a>
## 1. Odd primes

[Paper](papers/01-odd-prime.pdf) · [argument](manuscripts/prime/body.tex) · [finite rate checks](formal/script/rate_margins.py)

The target is a product of arbitrary pure blocks over one odd prime p. A summand in the approximant may entangle all sites. Fidelity denotes squared overlap after normalization. The rates below are in bits per cubic state, whereas the product theorem uses the natural exponential.

### Which geometry enters?

Section 2 uses the [December 11 edition of *Arithmetic tensor geometry*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) at revision `d8a83e95`. The title page is dated December 9. The SHA-256 digest of the reference PDF is `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68`. Theorem 1.1 is on page 2, Theorem 4.2 on page 10, Theorem 5.8 on page 16, Theorem 8.3 on page 31 and Theorem A.1 on page 92. Here are the three inputs in the order of Section 2.

1. A nonempty family of ordinary spectral systems on the entire plane, with the local map, tensor product, diagonal and sum laws. The cited sources are the first part of Theorem 1.1 and Theorem 4.2. Ordinary planar theory already provides this ingredient, as explained in [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), Theorems 1.1 and 5.3.
2. The Gaussian cut formula on finite additive codes, Theorem A.1. The shear price uses this formula.
3. The lower bound on cost from correlation with a product of wires over the complex numbers, Theorem 8.3 with k = 2 using the modular flat of Theorem 5.8. It allows complex coefficients of arbitrary size. The construction of this flat has not been independently verified here.

| Statement | Inputs retained | Claimed exponent or conclusion |
| --- | --- | --- |
| Theorem 4.1, exact | 1 | 1/100 |
| Theorem 1.2, exact with the shear | 1, 2 | max{1/(10p), 1/100} |
| Theorem 4.1, approximate | 1, 3 | 0.0022 |
| Theorem 1.2 and Corollary 4.3, approximate | 1, 2, 3 | max{1/(64p), 1/200}, with 0.007 available at p = 3 |
| Theorem 1.1 | 1, 3 | An implicit positive constant times the sum of stabilizer infidelities. |
| Corollary 6.3 | 1, 2, 3 | Explicit Strange exponent 0.000874. |
| Theorem 1.3 | None | A size-independent copy bound 2p²(p−2). Success is positive for each nonstabilizer and uniformly positive on compact subsets at fixed size |

The uniform exact argument has no coherent approximation step. The claim about fidelity of a general approximant is where arithmetic tensor geometry is essential to this proof. No unconditional exponential approximation result is asserted here.

### From the finite rules to the two rank bounds

* [PauliLine](code/PauliLine.lean) proves the characterization of a common eigenline by affine support and quadratic phase. [Postselect.extraction](code/UniformMenu.lean) constructs a finite menu independent of the input, counts copies in the [branch grammar](code/BranchSyntax.lean), proves every output proportional to the cubic vector, and proves that some output is nonzero for every nonzero nonstabilizer. The intermediate paths are unnormalized.
* [RegisterPath](code/RegisterPath.lean) specifies normalized preparations, affine shifts, phases and projections. [RegisterCompile](code/RegisterCompile.lean) realizes every path up to a nonzero scalar in this operation set. [RegisterGram](code/RegisterGram.lean) retains the rejected vectors and [RegisterLinear](code/RegisterLinear.lean) extends the Gram identity to arbitrary joint inputs. [RegisterPath.normalized_extraction](code/ExtractionInstrument.lean) gives one uniform randomized machine with the specified copy count, safety for every plan, positive success probability at every nonstabilizer and a compact minimum. The companion results `instrument` and `accounting` prove completeness and the sum of the success and rejection probabilities. This proves the extraction statement in the declared finite-register gate model. A second construction [realizes the extraction](code/PrimeInstrument.lean) in the common [stabilizer schedule language](code/AbelSchedule.lean). It implements each live plan by a record of a Bell measurement up to a nonzero scalar, so the success weights can change. The second implementation still has a positive minimum on each compact set of normalized nonstabilizers. [The compression circuit](code/PrimeCompression.lean) records the initial random choice and the subsequent schedule. It retains the cutoff and probability 1/6 in Lemma 6.2.
* [The shear](code/GaussShear.lean) and [the five-state construction](code/GaussFive.lean) implement the maps in the comparison. [The switch](code/PlanarFive.lean) includes both the ideal action and the bound on corrupted inputs. [The assembly](code/PlanarComplete.lean) constructs the comparison scheme from the spectral data, circuit and estimates. No successful random code or auxiliary comparison scheme is required by [the final inequalities](code/PrimeExact.lean).
* [The rational criteria](code/PrimeCriterion.lean), [the finite witnesses](formal/script/lean_rates.py) and [the range proof](code/PrimeAnchor.lean) give the numerical estimates. The optional tables below 10,000 are independent of the proof. The [planar construction](code/GeoSystem.lean) derives the finite rules from ordinary systems. It uses [Gaussian normalization](code/GeoNormal.lean) and [width formulas](code/GeoPerimeter.lean). The [rank calculation](code/GeoGaussian.lean) and [rectangle integral](code/GeoQuadrature.lean) derive the graph prices conditional on the code formula. The [cosine bound for the wire targets](code/GeoCorrelation.lean) follows from the angle law. The three external inputs themselves are explicit in [the final statements](code/ATGPrime.lean).
* [Compression](code/DecoderCompress.lean) takes place before the input quantifier. [The rate argument](code/PrimeProductRate.lean) amplifies each nonstabilizer separately until the fourth moment is at most one half. On joint registers [the product theorem](code/PrimeMain.lean) allows any finite family of input blocks, arbitrary complex approximants and all errors in [0,1). A single large factor contributes at most one to the infidelity sum.

**Correction in Section 4.** With A₀ = (10a+1)/9 the mean increment, after multiplication by 5(1+a), is (k−3e)(7A₀−1)/6. Nonpositivity for every mark type requires a ≥ 1/35. The earlier argument allowed a = 1/100, which gives 13/540 at k = 1 and e = 2/3. All four printed approximate residue witnesses meet the corrected condition. The exact argument omits the tests and has its own inequality. The restriction does not apply to the shear criterion.

<a id="composite"></a>
## 2. Composite dimension

[Paper](papers/02-composite.pdf) · [argument](manuscripts/composite/body.tex) · [small-system checks](code/pauli.py)

Theorem 1.1 is a one-copy projection on a finite abelian group. Its success probability may depend on the input. Theorem 5.1 is a uniform lower bound on a rate defined by the exponential moment of the number of output cubic states. The exponent of the group divides a fixed integer d. The order is not bounded. Neither conversion claim invokes a planar cost function.

At the intermediate step [ExactInput and ApproxInput](code/AbelPrimes.lean) isolate the exponents 1/200 and 1/5000 for prime divisors of d. [The finite argument](code/PaperComposite.lean) now derives both inputs at every prime. At p = 2 it uses [a three-copy identity](code/BinaryTriple.lean), [the binary triangle](code/BinaryTriangle.lean) and [a swap test](code/BinarySwap.lean). [Theorem 7.1](checks/geometry/statements.txt#L152-L156) follows from the ordinary systems alone. [Theorem 7.2](checks/geometry/statements.txt#L157-L177) adds the angle law. Neither needs the Gaussian code formula or a separate binary estimate. [Labib and Russo, Theorem 1](https://arxiv.org/pdf/2612.22763v1#page=2) already give a stronger CCZ exponent of 0.013612. The point of the binary calculation here is to treat all prime divisors with the same planar hypotheses.

* [One-copy reduction](code/AbelOne.lean) chooses a finite menu before the state. Successful paths and even the output prime can depend on that state. [Logical decoding](code/AbelDecoder.lean) treats the actual cosets. [Safety](code/AbelSafe.lean) includes an entangled spectator.
* [Regrouping](code/AbelRecords.lean) uses every record of a complete instrument. [The three-copy tests](code/AbelTriple.lean) apply to all primes. The fourth-moment estimate, [stopping law](code/AbelLeaves.lean) and [descent](code/AbelDescent.lean) supply the induction data for all finite groups killed by d. [The circuit proof](code/AbelRealize.lean) identifies the attainable scores with those of the physical model. The constant is uniform at fixed d and discount. The choice of protocol and input copy count may depend on the state.
* With s distinct prime divisors, B nonstabilizer blocks and K₂ = 6, [the exact theorem](code/AbelExact.lean) gives 2 raised to B/(200s max Kₚ). [The fidelity theorem](code/AbelApprox.lean) gives one constant depending only on d, uniform over block counts and sizes, joint approximants and errors below one. Neither result resolves the general Pauli-orbit question.

<a id="strange"></a>
## 3. Strange states

[Paper](papers/03-strange.pdf) · [proofs and hypotheses](checks/strange-lean.md) · [entry point](code/PaperStrange.lean) · [outcome replay](code/replay.py) · [phase replay](code/phase_replay.py)

Theorem 1.1 counts success in a single batch. An accepted output can be corrected using its classical record. A fixed experiment fixes its measurements before the record is known. In an adaptive experiment later measurements may depend on that record. Expected cost with recycling is a different optimization.

| Inputs | Accepted orbit | Fixed | Adaptive |
| --- | --- | --- | --- |
| 0–3 | Any equatorial nonstabilizer | 0 | 0 |
| 4 or 5 | Reflection | 3/8 | 5/8 |
| 6 | Reflection | 5/12 | 83/96 |
| 6 | One specified orientation of the new phase | 7/96 | 21/32 |
| 6 | Either orientation | 7/48 | 21/32 |
| 6 | Any equatorial nonstabilizer | 41/96 | 83/96 |

Each row optimizes a separate objective. A fixed protocol achieving 5/12 for reflection need not attain 41/96 for an unrestricted equatorial output. The ratio for a prescribed phase is (21/32)/(7/96) = 9. If either conjugate phase suffices, it is (21/32)/(7/48) = 9/2.

### What the schedule proof checks

* [The schedule](code/AbelSchedule.lean) allows unitary Cliffords, stabilizer preparations on elementary ternary registers, Pauli checks, coins and readouts. The output is one qutrit. The [refinement lemma](code/AbelPartial.lean) retains the success weight on reading out a discarded environment when the accepted marginal is pure. A final record-dependent one-qutrit Clifford is free for both models. Antiunitary conjugation is excluded.
* [The input effect](code/AbelEffect.lean) is a positive multiple of a signed code projector for each nonzero branch. [Fixed schedules](code/AbelResolution.lean) have a common unsigned check group. [Adaptive schedules](code/AbelPotential.lean) can change the next measurement after learning a result. The proof charges all their child branches to the parent together. [The decoding construction](code/AbelWinning.lean) realizes the bounds. With no fixed runtime bound, [finite truncations](code/AbelStream.lean) control eventual success for finitely branching protocols.
* [Coverage](code/TernaryCover.lean) uses verified descent on encoded quotient vectors. [Transport](code/TernaryRelation.lean) and [optimization](code/TernaryGame.lean) keep the syndrome attached to the correct node. At six copies, the original-input computation uses 1, 6, 47, 234, 545 and 274 nodes in successive ranks. The [terminal test](code/TernaryLeaf.lean) computes exact Fourier sums. [The physical optimum](code/TernaryMain.lean) and [the version with pure marginals](code/TernaryDiscard.lean) are greatest-value statements. The orbit [classification](code/TernaryClassify.lean) includes repeated spectral entries. When entries are distinct the [parity test](code/TernarySign.lean) distinguishes the two conjugates.
* Section 7 proves a [specific injection](code/TernaryInjection.lean) with probability 7/32 even for entangled data, and [density](code/TernaryAttain.lean) of the postselected phases. It leaves open optimal gate synthesis and expected cost with recycling.

### Independent checks and shared assumptions

The Wigner and Pauli programs share a list of representatives and logical coordinates. Agreement alone could miss a common omission. The original-input proof above does not use that list. [The table check](formal/script/check_strange_tables.py) compares the five TeX tables with the integer rows, directions and corrections. It does not prove the optimum. The two replay programs evaluate all 2,403 records, including null events.

The older [three-copy check](formal/lean/StrangeNoEquator.lean) uses 131,040 records. [FourOptimal](formal/lean/FourOptimal.lean) evaluates 50,760 paths on 47 representatives. [StrangeMatch](formal/lean/StrangeMatch.lean) compares 13 policies to the [4,301-node game](formal/lean/StrangeTable.lean). Those results remain available as cross-checks. The schedule upper bound has its own proof of coverage and does not identify a supplied game with the set of physical circuits.

**Correction.** For ω = exp(2πi/3) and ξ = (−3−8ω)/7, the real part is 1/7 and the sum with the complex conjugate is 2/7. [StrangePhase.infinite_order](formal/lean/StrangePhase.lean) uses the corrected trace. This correction leaves the orbit and all Born weights unchanged.

<a id="seven"></a>
## 4. Seven identical input qubits

[Paper](papers/04-seven-ccz.pdf) · [search](code/seven.cpp) · [second implementation](code/seven_independent.py) · [decoders](code/seven_structure.py)

For a normalized pure input with Bloch vector (x,y,z), put m₃ = (1−x⁶−y⁶−z⁶)/2. The maxima in [the schedule model](checks/seven-lean.md) are m₃/3 for a fixed commuting subspace and m₃/2 with feedback. The protocol must be universal. The optimization over universal protocols is pointwise. Theorem 1.2 subdivides the 119 first-axis types into 7 with the full adaptive value, 72 with both values equal to m₃/3, and 40 with zero value. The zero-input-probability degeneracy on stabilizer rays is excluded from the sharp first-choice criterion.

1. [SevenCircuit.witness](formal/lean/SevenCircuit.lean) evaluates the four signed projections on both branches for arbitrary normalized complex inputs. [SevenDecode](formal/lean/SevenDecode.lean) gives the parity correction and the CCZ amplitudes. The exhibiting protocol is separate from the upper-bound search.
2. [Herald.line](code/HepHerald.lean) derives the polynomial identity on identical inputs from the accepted pure marginal. [Necessary conditions](code/HepLink.lean) and [the physical payout](code/HepPay.lean) link this identity to the signed code calculation, including the six stabilizer zeros and rank test. [The equivalence](code/HepAttest.lean) identifies the admissible terminal codes in both directions. [SevenMomentAll](formal/lean/SevenMomentAll.lean) compares 32,768 signed words with computational coordinates.
3. The C++ and Python searches each traverse 730,830 signed trials with repetitions. Both give 373,204 nonzero projections, 10,902 rank-one occurrences, 10,644 distinct rank-one groups, 816 surviving the spectrum test and 30 permutation classes. The Lean search checks 3,432 sorted core patterns and a **further reduced** 35,190 + 9,752 = 44,942 extensions. See [SevenComplete](formal/lean/SevenComplete.lean), [SevenSectionAll](formal/lean/SevenSectionAll.lean) and [SevenPairAll](formal/lean/SevenPairAll.lean). The necessary spectrum test alone cannot certify a decoder. [SevenSliceAudit](formal/lean/SevenSliceAudit.lean) verifies one for each of the 30 classes.
4. There are 1,297 signed class entries but only 1,285 keys in the compressed potential. Each of six keys is shared by three rank-two classes with identical matrices. Each occurrence is tested. [SevenPaths](formal/lean/SevenPaths.lean) separately checks both inclusions of the relabelled signed sets. A key collision by itself never certifies a physical equivalence.
5. [The continuation construction](code/HepPlan.lean) transfers a valid policy using the actual signed sets. The [cutoff for fixed schedules](code/HepStatic.lean) and [adaptive upper bound](code/HepAdaptive.lean) include arbitrary finite stabilizer ancillas. Finite truncations bound eventual success in a finitely branching protocol. [Theorem 1.1](code/HepOptimal.lean) proves the greatest values and gives one pair of circuits working on every input. [Theorem 1.2](code/HepFirstFull.lean) treats the prescribed first measurement. The [impossibility result](code/HepPrescribed.lean) includes individual success records.

The two external searches share the representation of a signed word, the polynomial constraints and the objective. Agreement between them would not by itself justify these choices. The proof in [PaperSeven](code/PaperSeven.lean) supplies the reduction from the declared operations, the upper bounds and the witnesses. Papers 3 and 4 share that same operational model. The results give no upper bound for a larger class of physical operations or for protocols with borrowed magic.

<a id="field"></a>
## 5. Heralded conversion

[Paper](papers/05-field.pdf) · [argument](manuscripts/field/body.tex)

For qubits K = ℚ(i). For odd p it is the field generated by a primitive pth root of unity. Theorem 1.1 concerns projective amplitude ratios. In the universal model it requires membership in K with no catalyst, algebraicity with a freely chosen catalyst returned only on success and containment in a common Kroneckerian number field when return is required on every outcome. For a known source with ratios outside K only the first two substitutions of base field are asserted.

* [The three equivalences](code/SynthRows.lean) refer to a finite copy budget, one circuit and one set of accepted records. [The physical protocol](code/SynthPhysical.lean) includes arbitrary data registers. [Branch arithmetic](code/SynthBorn.lean) allows one common scalar on the matrix. [Supply](code/SynthStock.lean) and [projective evaluation](code/SynthKnown.lean) give the converse without conjugating an unknown input. The success-only dimension test uses the degree of the joint extension.
* For return on all outcomes, [necessity](code/SynthNecessary.lean) uses completeness of the instrument. [The fixed-catalyst criterion](code/ReturnCriterion.lean) tests normality on the smallest rational space with its inherited Hermitian form. The [slack construction](code/PolynomialSquares.lean) and [failure blocks](code/SynthFull.lean) implement the test. [The trace construction](code/SynthTrace.lean) and [choice of a frame](code/SynthFrame.lean) address selectable catalysts. [Preparation failure](code/SynthActual.lean) also preserves the catalyst.
* [Exact isometry synthesis](code/SynthIsometry.lean) is proved at every prime. For odd primes, the argument adapts the reflection method of [Deaconu, Sections 4–5](https://arxiv.org/abs/2612.11384v1). The proof [constructs rational reflections](code/AncRational.lean) with clean ancillary registers and [uses a Fourier register](code/AncImplementation.lean) for the cyclotomic coefficients. The final equivalences have no external synthesis premise. See [the detailed index](checks/field-lean.md).
* The target (1, ∛2) distinguishes the two return requirements. The real cube root has nonreal conjugates. The paper makes no three-row classification for arbitrary known inputs outside the base field.

<a id="deterministic"></a>
## 6. Deterministic synthesis

[Paper](papers/06-deterministic.pdf) · [argument](manuscripts/deterministic/body.tex) · [examples](code/catalyst.py)

Theorem 1.1 allows finitely many cubic states and a selectable finite pure catalyst. Its test is integrality over ℤ[1/p] of the entries of the trace-one state projector or normalized Choi projector, together with membership in a common Kroneckerian field. Testing a particular choice of global phase on a state vector would give the wrong invariant.

* [State preparation](code/ExactState.lean) is an equivalence for the full output density. [Channel implementation](code/ExactChoi.lean) allows rectangular isometries. [Reference systems](code/ExactReference.lean) include all finite auxiliary registers and off-diagonal matrix units. Necessity follows from a returned finite catalyst, even when its own entries are transcendental.
* [The trace pairing](code/RealPairing.lean) and [a symmetric lift](code/GramSymmetric.lean) give the real representations. [Hermitian completion](code/OrderIsometry.lean) corrects the isometry away from the designated subspace. [The example](code/ExactSmall.lean) verifies all 24 rows of the integer numerator of a five-column isometry, including the identity for its Gram matrix. [The all-prime construction](code/SynthIsometry.lean) implements the enlarged map.
* [The three-square criterion](code/TripleComplete.lean) and [the obstruction for one qubit](code/QuadraticLower.lean) enter the [quadratic classification](code/QuadraticEnough.lean). Both directions apply to all squarefree d greater than one. The proof does not infer the classification from a finite list.
* For squarefree d > 1 Corollary 6.1 allows deterministic preparation of the ray (1,√d) exactly when d+1 is a power of two. With heralding and return on all outcomes one borrowed qubit suffices except at d ≡ 7 modulo 8, where two are required. The deterministic minimum, when feasible, agrees. The 2,490 rows of [squarefree.csv](data/squarefree.csv) are examples and consistency checks.

## Prior work and questions still open

The search covered available preprints, problem statements and public repositories. The references below locate the closest questions and precedents. Search coverage is incomplete. These observations establish no priority.

* [Labib and Russo, Section 5](https://arxiv.org/abs/2605.28586v1) discuss qutrit approximation. Their [planar stability paper](https://arxiv.org/abs/2612.22763v1) and [Fang's qubit product argument](https://github.com/Este1ario/quantum-preprints/blob/ff6c605a0e6e316581b1fcf7ce4685d9f49cec9f/papers/blocks.pdf) are important precedents. [An earlier Strange argument](https://github.com/infinityscroll/strange-stabilizer-rank/blob/72798a4c7cf3a053cc1aba4213d8870b1f22e621/README.md) treats exact rank. [Wang's composite discussion](https://github.com/vexpaer/justsomepaper/blob/4ae64834c44eb2a1c35ea62e38bfb1f639cd5dba/papers/composite-qudit-exact-stabilizer-rank/paper.tex) and [the prime-dimensional density approach](https://github.com/rajvardhan270/qudit-stabilizer-rank/blob/196b5314ca274c8240afba81e77c3255455433bd/README.md) address related exact questions. The present route leaves optimal exponents, mixed inputs and the general Pauli-orbit problem unresolved.
* [Rizzo and Leone, Discussion](https://arxiv.org/abs/2608.13376v2) ask about higher-dimensional concentration. [The six-copy qutrit work](https://github.com/richardcharlesclarke/six-copy-qutrit-concentration/blob/587ba42cb209b4e21e28a40e954c370e731789ab/README.md) already treats p = 3. The extraction bound here does not establish the minimum copy count for every prime.
* [Prakash, Appendix A](https://arxiv.org/pdf/2003.02717v2) asks about larger projections on Strange inputs. The selected route there has joint probability 1/16 in one batch. Paper 3 counts all accepted records and permits explicit feedback. Its results stop at six inputs.
* [A56](https://openquantumproblems.com/p/A56) and [the prior eight-copy calculation](https://github.com/PhantasticUniverse/formal-research/tree/fb02f9263255822527fe6db945a3c6e1c0d3b799/papers/a56-eight-copy-ccz) concern eight copies. Paper 4 treats seven. The seven-copy theorem makes no assertion about the eight-copy optimum.
* [Amy et al.](https://arxiv.org/abs/2305.07720) study catalytic embeddings and provide the field terminology used here. The last two papers distinguish a selected success from complete return and from certainty. They leave optimization of the catalyst size for general targets open.
