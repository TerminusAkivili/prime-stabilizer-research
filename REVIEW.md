# Proof audit

**Version 1.0.0, 17 December 2026.** This is a map of the proposed arguments and the limits of the accompanying evidence. The review, including the separate computational passes, was carried out by AI. No independent human referee has certified the results.

A hypothesis in the paper is different from an input to an unfinished formalization. The former is required even to invoke the proposed theorem. The latter may have a proof on paper that still requires mathematical review. A finite search also depends on the argument that reduces the physical problem to that search. These distinctions matter in all six papers. The [statement index](checks/CLAIMS.md) has links to the source and Lean types for 64 selected declarations.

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
| Theorem 1.1 and Corollary 6.3 | As stated, 1, 2, 3 | An implicit constant times total stabilizer infidelity. The explicit Strange exponent is 0.000874. |
| Theorem 1.3 | None | Positive probability of exact extraction using 2p²(p−2) copies, uniformly in the size of a block |

The uniform exact argument has no coherent approximation step. The claim about fidelity of a general approximant is where arithmetic tensor geometry is essential to this proof. No unconditional exponential approximation result is asserted here.

### Lean and the remaining steps

* [PauliLine](code/PauliLine.lean) proves the characterization of a common eigenline by affine support and quadratic phase. [Postselect.extraction](code/UniformMenu.lean) constructs a finite menu independent of the input, counts copies in the [branch grammar](code/BranchSyntax.lean), proves every output proportional to the cubic vector, and proves that some output is nonzero for every nonzero nonstabilizer. The intermediate paths are unnormalized.
* [RegisterPath](code/RegisterPath.lean) specifies normalized preparations, affine shifts, phases and projections. [RegisterCompile](code/RegisterCompile.lean) realizes every path up to a nonzero scalar in this operation set. [RegisterGram](code/RegisterGram.lean) retains the rejected vectors and [RegisterLinear](code/RegisterLinear.lean) extends the Gram identity to arbitrary joint inputs. [RegisterPath.normalized_extraction](code/ExtractionInstrument.lean) gives one uniform randomized machine with the specified copy count, safety for every plan, positive success probability at every nonstabilizer and a compact minimum. The companion results `instrument` and `accounting` prove completeness and the sum of the success and rejection probabilities. This proves the extraction statement in the declared finite-register gate model. The identification of these primitives with the customary Clifford and Pauli operations remains a mathematical convention outside the formalization. No completeness of this restricted circuit language for arbitrary stabilizer protocols is needed for the construction.
* [Coherent.mean_square](code/Coherent.lean) and [RootMoments.bound](code/RootMoments.lean) treat phase averaging and the two root-count bounds of Lemma 4.2. They start with the specified shift law and witness expression. The gate calculation giving that expression must also be checked. [TiltRepair](formal/lean/TiltRepair.lean) proves the sharp threshold of the scalar test below.
* [Planar.anchor](code/PlanarAnchor.lean) handles a finite comparison with an explicit ensemble and inequalities on the two placements. [Amplification](code/Amplification.lean) removes the prefactor by taking powers. [CubicBound.conditional_fidelity](code/CubicBound.lean) proves a homogeneous estimate against every finite affine-quadratic decomposition on the actual cubic phase space. The extra `Planar.Scheme` input includes a plane, a constructive comparison with trial matrices, bounds for their cost and mean error, and a numerical window at every positive multiple of a step. Deriving these data from the planar hypotheses and the two circuits, including the support cover and all asymptotics, remains open in Lean. The Lean theorem alone gives none of the displayed numerical exponents.
* [RankTransfer.asymptotic_transfer](code/RankTransfer.lean) handles complete finite instruments with branchwise preservation of the allowed summands, estimates at the output and an exponential moment bound. The physical compression, the production of these instruments and their moment inequalities for all products are not formalized end to end. Corollary 1.4 additionally uses the physical rank monotonicity of a successful branch.

**Correction in Section 4.** With A₀ = (10a+1)/9 the mean increment, after multiplication by 5(1+a), is (k−3e)(7A₀−1)/6. Nonpositivity for every mark type requires a ≥ 1/35. The earlier argument allowed a = 1/100, which gives 13/540 at k = 1 and e = 2/3. All four printed approximate residue witnesses meet the corrected condition. The exact argument omits the tests and has its own inequality. The restriction does not apply to the shear criterion.

<a id="composite"></a>
## 2. Composite dimension

[Paper](papers/02-composite.pdf) · [argument](manuscripts/composite/body.tex) · [small-system checks](code/pauli.py)

Theorem 1.1 is a one-copy projection on a finite abelian group. Its success probability may depend on the input. Theorem 5.1 is a uniform lower bound on a rate defined by the exponential moment of the number of output cubic states. The exponent of the group divides a fixed integer d. The order is not bounded. Neither conversion claim invokes a planar cost function.

For Theorems 7.1 and 7.2 the independent premise is equation (7.1) for every prime dividing d. The required exact and fidelity exponents are respectively 1/200 and 1/5000. For odd primes these are weaker than the two residue estimates above. For p = 2 Section 7 gives a separate swap calculation. With s distinct prime divisors, B nonstabilizer blocks and K₂ = 6, the proposed exact bound is 2 raised to B/(200s max Kₚ). The approximate constant depends on d. Neither application resolves the Pauli-orbit question for all primes.

* [Primary](code/Primary.lean) and [DistinctPrimes](code/DistinctPrimes.lean) prove local algebraic constraints and a flat-matrix factorization for distinct primes. The classification and the spectator-preserving change of Pauli system for every finite abelian group remain paper arguments.
* [PauliMoment.step_fourth](code/PauliStep.lean) derives the fourth-moment step from finite incidence and duality data. [Stopping.survives](code/Stopping.lean) iterates a one-step inequality on finite stopped trees. [Yields](code/Yields.lean) accounts for complete records and rounding losses. [Sector.large_atom](code/LargeAtom.lean) treats the tail estimate in the large-sector argument.
* [Descent.induction](code/UniformDescent.lean), [uniform_rate and approximation](code/CompositeTransfer.lean) prove the descent and transfer with the section, stopping, metric and output data specified in their hypotheses. A full model must construct those data, the quotients, the incidence identities and the conversion instruments from the group and state. Numerical tests on small groups do not supply these missing universal statements.

<a id="strange"></a>
## 3. Strange states

[Paper](papers/03-strange.pdf) · [finite models](formal/DEEP.md) · [outcome replay](code/replay.py) · [phase replay](code/phase_replay.py)

Theorem 1.1 counts success in a single batch. An accepted output can be corrected using its classical record. A fixed experiment fixes its measurements before the record is known. In an adaptive experiment later measurements may depend on that record. Expected cost with recycling is a different optimization.

| Inputs | Accepted orbit | Fixed | Adaptive |
| --- | --- | --- | --- |
| 1–3 | Any equatorial nonstabilizer | 0 | 0 |
| 4 or 5 | Reflection | 3/8 | 5/8 |
| 6 | Reflection | 5/12 | 83/96 |
| 6 | One specified orientation of the new phase | 7/96 | 21/32 |
| 6 | Either orientation | 7/48 | 21/32 |
| 6 | Any equatorial nonstabilizer | 41/96 | 83/96 |

The rows are optimized separately. For example, the last fixed value is not the sum of the best reflection and oriented-phase values.

* [StrangeNoEquator](formal/lean/StrangeNoEquator.lean) works from complex amplitudes in the pivot model through three inputs. At three there are 364 × 3 × 40 × 3 = 131,040 records. [FourOptimal](formal/lean/FourOptimal.lean) proves the two greatest values on 47 representatives from amplitudes, with 50,760 paths and a signature check of the 364 second directions for each first weight. Transporting the whole continuation under symmetries is a separate step.
* [StrangeBorn](formal/lean/StrangeBorn.lean) verifies the replay convention. [StrangeMatch](formal/lean/StrangeMatch.lean) pairs 13 explicit policies with 18 objectives. The upper bounds in [StrangeTable](formal/lean/StrangeTable.lean) optimize on the supplied 4,301-node diagram. A greatest value on that graph cannot establish that every physical strategy appears in it.
* [StrangeClassify](formal/lean/StrangeClassify.lean) starts from a common flat basis and handles unordered spectra and orientation. [StrangeWigner](formal/lean/StrangeWigner.lean) proves a single update. The other checks include 729 local column pairs and 11,232 invertible row changes. The full orbit transport and coverage at five and six inputs, the global identification of all terminal tests and the reduction of general ancillary circuits still require the paper arguments.

**Correction.** For ω = exp(2πi/3) and ξ = (−3−8ω)/7, the real part is 1/7 and the sum with the complex conjugate is 2/7. [StrangePhase.infinite_order](formal/lean/StrangePhase.lean) uses the corrected trace. This correction leaves the orbit and all Born weights unchanged.

<a id="seven"></a>
## 4. Seven identical input qubits

[Paper](papers/04-seven-ccz.pdf) · [search](code/seven.cpp) · [second implementation](code/seven_independent.py) · [decoders](code/seven_structure.py)

For a normalized pure input with Bloch vector (x,y,z), put m₃ = (1−x⁶−y⁶−z⁶)/2. The proposed maxima are m₃/3 for a fixed commuting subspace and m₃/2 with feedback. The protocol must be universal. The optimization over universal protocols is pointwise. Theorem 1.2 subdivides the 119 first-axis types into 7 with the full adaptive value, 72 with both values equal to m₃/3, and 40 with zero value. The zero-input-probability degeneracy on stabilizer rays is excluded from the sharp first-choice criterion.

1. [SevenCircuit.witness](formal/lean/SevenCircuit.lean) evaluates the four signed projections on both branches for arbitrary normalized complex inputs. [SevenDecode](formal/lean/SevenDecode.lean) gives the parity correction and the CCZ amplitudes. The exhibiting protocol is separate from the upper-bound search.
2. [SevenNecessary.projection_to_core](formal/lean/SevenNecessary.lean) starts with a nonzero universal decoded leaf and hypotheses on its signed projections, Gram identities, preservation of norms and behavior on the six stabilizer inputs. It connects interpolation, the 63 logical Pauli tests, character sums and rank one to the allowed cores. [SevenLink](formal/lean/SevenLink.lean) goes further. From decoder isometry and Pauli matrix-element identities it derives the Gram and spectrum filters and obtains a chart for surviving trials in both enumerations. The [precise hypotheses](formal/LINK.md) still require a physical decoder and transport to the trial coordinates. [SevenMomentAll](formal/lean/SevenMomentAll.lean) compares 32,768 signed words directly with computational coordinates.
3. The C++ and Python searches each traverse 730,830 signed trials with repetitions. Both give 373,204 nonzero projections, 10,902 rank-one occurrences, 10,644 distinct rank-one groups, 816 surviving the spectrum test and 30 permutation classes. The Lean search checks 3,432 sorted core patterns and a **further reduced** 35,190 + 9,752 = 44,942 extensions. See [SevenComplete](formal/lean/SevenComplete.lean), [SevenSectionAll](formal/lean/SevenSectionAll.lean) and [SevenPairAll](formal/lean/SevenPairAll.lean). The necessary spectrum test alone cannot certify a decoder. [SevenSliceAudit](formal/lean/SevenSliceAudit.lean) verifies one for each of the 30 classes.
4. There are 1,297 signed class entries but only 1,285 keys in the compressed potential. Each of six keys is shared by three rank-two classes with identical matrices. Each occurrence is tested. [SevenPaths](formal/lean/SevenPaths.lean) separately checks both inclusions of the relabelled signed sets. A key collision by itself never certifies a physical equivalence.
5. [SevenPlaced.all_first](formal/lean/SevenPlaced.lean) and [SevenOptimum.rates and sharp](formal/lean/SevenOptimum.lean) give the maxima and the first-choice criterion in the signed flag model, without taking the earlier reduced game as an input. The reduction of arbitrary circuits with ancillas and discard, the remaining decoder hypotheses and the physical interpretation of each change of coordinates are not all formalized.

The diagram and replay checks in papers 3 and 4 share a model of signed measurement records. Different enumeration orders, exact arithmetic, direct amplitude replay and the Lean calculations test different failure modes. All can still inherit an incorrect physical normal form. [PureRefinement](formal/lean/PureRefinement.lean), [PauliReplacement](formal/lean/PauliReplacement.lean), [PauliFrame](formal/lean/PauliFrame.lean) and [PauliQutrit](formal/lean/PauliQutrit.lean) supply individual steps of that reduction.

<a id="field"></a>
## 5. Heralded conversion

[Paper](papers/05-field.pdf) · [argument](manuscripts/field/body.tex)

For qubits K = ℚ(i). For odd p it is the field generated by a primitive pth root of unity. Theorem 1.1 concerns projective amplitude ratios. In the universal model it proposes membership in K with no catalyst, algebraicity with a freely chosen catalyst returned only on success and containment in a common Kroneckerian number field when return is required on every outcome. For a known source with ratios outside K only the first two substitutions of base field are asserted.

* [FieldReturn](code/FieldReturn.lean) proves the no-catalyst, fixed-catalyst and selectable-dimension tests of Theorem 3.1 in the linear branch model. It includes padding a field basis and the degree obstruction.
* [AllOutcomes.fixed_full](code/ReturnCriterion.lean) proves the matrix equivalence underlying Theorem 4.1, with a nonzero catalyst, a target pivot equal to one and a conjugation-stable base number field. The normality test is on the smallest rational subspace with its inherited Hermitian form. [RationalProjection](code/RationalProjection.lean) and [ExtendOperators](code/ExtendOperators.lean) handle extension by zero. [PolynomialSquares](code/PolynomialSquares.lean) constructs the slack. [AllOutcomes.ring_return](code/RingPadding.lean) gives the equivalence for an exact stack over a subring containing 1/p in which denominators can be cleared by positive integers.
* [EmbeddingTest](code/EmbeddingTest.lean) supplies the compatibility test for embeddings under the stated eigenvector data. The construction of a selectable catalyst for every allowed field, the derivation of all branch hypotheses from circuits, and the supply and synthesis of the required gates for all primes remain outside the complete formal argument.

<a id="deterministic"></a>
## 6. Deterministic synthesis

[Paper](papers/06-deterministic.pdf) · [argument](manuscripts/deterministic/body.tex) · [examples](code/catalyst.py)

Theorem 1.1 allows finitely many cubic states and a selectable finite pure catalyst. Its test is integrality over ℤ[1/p] of the entries of the trace-one state projector or normalized Choi projector, together with membership in a common Kroneckerian field. Testing a particular choice of global phase on a state vector would give the wrong invariant.

* [Deterministic.product_integral](code/Deterministic.lean) treats necessity from a returned density matrix over a finite algebra. [Denominator](code/Denominator.lean) supplies the prime-power obstruction. [ThreeSquares](code/ThreeSquares.lean) proves the rational mod-eight obstruction by descent.
* [SplitSquares.strict](code/HermitianSquares.lean) and [extension](code/OrderIsometry.lean) prove the positive Hermitian decomposition and the isometric correction given a real splitting chart, an order lattice and the trace-one scalar. [CommonVector](code/CommonVector.lean) handles joint eigenvector placement. [Catalytic.channel](code/ChannelLift.lean) constructs a ring-valued isometry with the required action and reduced matrix entries from simultaneous representatives of the scaled Choi entries and the chart data.
* It remains to build all those chart and eigenvalue data from an arbitrary admissible number field, to connect physical deterministic circuits in both directions, and to formalize the full selectable-catalyst size classification. The paper invokes [Salez's theorem](https://arxiv.org/abs/1302.4423), [Deaconu, Corollary 7.3](https://arxiv.org/abs/2612.11384v1) for p ≥ 5, the small-prime synthesis arguments of paper 5 and classical sums-of-squares results. These are external to the Lean proof.
* For squarefree d > 1 the proposed Corollary 6.1 allows deterministic preparation of the ray (1,√d) exactly when d+1 is a power of two. With heralding and return on all outcomes one borrowed qubit suffices except at d ≡ 7 modulo 8, where two are required. The deterministic minimum, when feasible, agrees. The 2,490 rows of [squarefree.csv](data/squarefree.csv) are examples and consistency checks.

## Prior work and questions still open

The search covered available preprints, problem statements and public repositories. The references below locate the closest questions and precedents. Search coverage is incomplete. These observations establish no priority.

* [Labib and Russo, Section 5](https://arxiv.org/abs/2605.28586v1) discuss qutrit approximation. Their [planar stability paper](https://arxiv.org/abs/2612.22763v1) and [Fang's qubit product argument](https://github.com/Este1ario/quantum-preprints/blob/ff6c605a0e6e316581b1fcf7ce4685d9f49cec9f/papers/blocks.pdf) are important precedents. [An earlier Strange argument](https://github.com/infinityscroll/strange-stabilizer-rank/blob/72798a4c7cf3a053cc1aba4213d8870b1f22e621/README.md) treats exact rank. [Wang's composite discussion](https://github.com/vexpaer/justsomepaper/blob/4ae64834c44eb2a1c35ea62e38bfb1f639cd5dba/papers/composite-qudit-exact-stabilizer-rank/paper.tex) and [the prime-dimensional density approach](https://github.com/rajvardhan270/qudit-stabilizer-rank/blob/196b5314ca274c8240afba81e77c3255455433bd/README.md) address related exact questions. The present route leaves optimal exponents, mixed inputs and the general Pauli-orbit problem unresolved.
* [Rizzo and Leone, Discussion](https://arxiv.org/abs/2608.13376v2) ask about higher-dimensional concentration. [The six-copy qutrit work](https://github.com/richardcharlesclarke/six-copy-qutrit-concentration/blob/587ba42cb209b4e21e28a40e954c370e731789ab/README.md) already treats p = 3. The extraction bound here does not establish the minimum copy count for every prime.
* [Prakash, Appendix A](https://arxiv.org/pdf/2003.02717v2) asks about larger projections on Strange inputs. The selected route there has joint probability 1/16 in one batch. Paper 3 counts all accepted records and permits explicit feedback. Its results stop at six inputs.
* [A56](https://openquantumproblems.com/p/A56) and [the prior eight-copy calculation](https://github.com/PhantasticUniverse/formal-research/tree/fb02f9263255822527fe6db945a3c6e1c0d3b799/papers/a56-eight-copy-ccz) concern eight copies. Paper 4 treats seven. Its argument gives no classification for arbitrary lengths.
* [Amy et al.](https://arxiv.org/abs/2305.07720) study catalytic embeddings and provide the field terminology used here. The last two papers distinguish a selected success from complete return and from certainty. They leave optimization of the catalyst size for general targets open.
