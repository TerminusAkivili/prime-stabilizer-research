# Direct amplitude and arithmetic checks

This page records the original supplementary calculations in v1.0.0. For the subsequent proofs from physical schedules see [Strange states](../checks/strange-lean.md) and [seven qubits](../checks/seven-lean.md). The [current index](../checks/RESULTS.md) and [reproduction guide](../REPRODUCE.md#lean) cover all six papers.

Run after merging these files into the same folder as SevenGame and StrangePlan.

* `SevenLinear.lean` derives the two-column expression and the real Born
  contribution from the six evaluations. It characterizes all zeros of the
  invariant on normalized input pairs.
* `SevenBits.lean` multiplies all four signed checks for both arms on all 128
  basis indices and all eight weight columns. It checks commutation, support
  after correcting each pivot result, the two decoding transforms and the
  three-site spectrum (all 64 unsigned labels).
* `SevenCircuit.witness` starts with complex product amplitudes and the four
  signed projections. The two resulting success probabilities are the two
  stated lower bounds for every normalized input. `SevenDecode.flip_first`
  treats the positive-parity frame change and `SevenDecode.ccz` proves the
  common CCZ ray formula for all pivot and free bits. The unnormalized
  Hadamard factors are retained in the decoder formula.
* `StrangePhase.infinite_order` proves the phase assertion by a trace
  recurrence modulo seven. In particular the trace is 2/7.
  `StrangeComplex` compares integer operations with complex Fourier sums.
  `StrangeBorn.certify` proves correctness of replay, including real Born
  weights and successful corrected rays, in this decoded model.
  `StrangeMatch` pairs constructive scores with reduced-game maxima for
  18 choices of input size, scheduling and target, using 13 distinct policies.
  Equality between these scores does not prove completeness of the reduction.
* `StrangeSmall` tests equal-modulus nonstabilizer outputs in all four
  bases, including the complete one- and two-input calculations.
* `script/rate_margins.py` separately checks literal margins and the two
  prime grids with Arb at 256 bits. Run with python-flint installed and pass
  the directory containing `data/` as its argument. This numerical check
  runs outside Lean.

An operational completeness proof for arbitrary stabilizer circuits, as well
as certified generation of the large orbit tables, remains outside these files.
