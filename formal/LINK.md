# From a decoded branch to the spectrum sieve

This page records the original supplementary calculations in v1.0.0. For the subsequent proofs from physical schedules see [Strange states](../checks/strange-lean.md) and [seven qubits](../checks/seven-lean.md). The [current index](../checks/RESULTS.md) and [reproduction guide](../REPRODUCE.md#lean) cover all six papers.

The entry points are `SevenLink.core`, `rank_two` and `rank_three`.
Their common input `SevenLink.Decoded` is a degree-seven branch on
the CCZ line for nonstabilizer ratios. It includes a nonzero witness,
preservation of a Pauli eigenline on stabilizer inputs, and the
isometry and Pauli matrix element identities of a Clifford decoder.
The latter identities use complex amplitudes before the rank and
spectrum tests. They do not assert that a candidate has passed a test.

* `SevenLogical` derives the two columns and their spectra on the output
  from the universal line and six zeros. It computes the expectations
  of actual output vectors. The normalized absolute value on a
  nonidentity Pauli is zero or one half when the vector is nonzero.
* `SevenMatrix` identifies the packed moment matrix with a sum of complex
  matrix elements between symmetric weight columns. It derives the
  real Gram identities from the decoder isometry.
* `SevenProduct` and `SevenAction` prove that each encoded product
  acts as the two commuting Pauli operators in succession. This checks
  the phase as well as the permutation.
* `SevenDecoderTest` combines these identities, including the factor of
  256 for squared unnormalized moments, to obtain the integer filter.
* `SevenLink` applies the filter to both reduced enumerations and obtains
  a certified chart for every surviving decoded trial. Its core theorem
  additionally uses the signed group and preservation of the norms of
  the six input projections.

The reduction of circuits to these decoder identities and the transport
of arbitrary physical branches into the coordinates of the trials remain
separate mathematical steps. A covered sorted support alone is not a
certificate of such a transport.

To replay the six files with all their dependencies, from this directory run

```sh
bash script/verify_link.sh /path/to/mathlib
```

This rebuilds the large signed extension and moment enumerations.
