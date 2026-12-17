# Selected intermediate results from v1.0.0

[Proof audit](../REVIEW.md) · [Machine-readable index](claims.csv) · [Module checks](lean.csv)

For the revised papers use [the 16 odd-prime results](prime-lean.md), [the seven finite abelian results](composite-lean.md), [the two Strange results](strange-lean.md) and [the current Lean output](statements.txt). The new Strange upper bound has a separate proof from physical schedules through an original-input enumeration. The historical graph below is one of the supplementary checks.

This historical index retains the 64 selected declarations from v1.0.0. Each link points to a proof. Expand a type to see the output of Lean 4.29.1 `#check` with its default pretty-printer. Follow the definitions in the linked source for implicit parameters, conventions and the contents of structures. The item numbers refer to the individual papers. Several rows can account for different steps of one theorem. A row may cover only a lemma used in a longer argument.

1. [Odd prime dimension](#paper-1)
2. [Composite dimension](#paper-2)
3. [Strange states](#paper-3)
4. [Seven-copy CCZ](#paper-4)
5. [Heralded conversion](#paper-5)
6. [Deterministic synthesis](#paper-6)

<a id="paper-1"></a>
## 1. Odd prime dimension

[PDF](../papers/01-odd-prime.pdf) · [Scope and assumptions](../REVIEW.md#odd)

**1.1** · [`RankTransfer.asymptotic_transfer`](../code/RankTransfer.lean#L164)

Complete instruments, preservation, output estimates and a moment bound are inputs.

<details>
<summary>Lean type</summary>

```lean
RankTransfer.asymptotic_transfer {I K : Type} [Fintype I] [Fintype K] (A : Set (I → ℂ)) (x y : I → ℂ)
  (hy : RankTransfer.Decomposes A K y) (U θ : ℝ) (ht : 0 ≤ θ)
  (instruments : ∀ (n : ℕ), 0 < n → ∃ D, RankTransfer.moment D ≤ U * θ ^ n) :
  ‖RankTransfer.bracket x y‖ ^ 2 ≤ ↑(Fintype.card K) * θ * RankTransfer.mass y
```

</details>

**1.1** · [`RankTransfer.distance_bound`](../code/RankTransfer.lean#L192)

Squared-error consequence of a homogeneous overlap bound.

<details>
<summary>Lean type</summary>

```lean
RankTransfer.distance_bound {I : Type} [Fintype I] (x y : I → ℂ) (hx : RankTransfer.mass x = 1)
  (hs : 0 < RankTransfer.mass y) (b : ℝ) (h : ‖RankTransfer.bracket x y‖ ^ 2 ≤ b * RankTransfer.mass y) :
  1 - RankTransfer.distanceSq x y ≤ b
```

</details>

**1.2** · [`CubicBound.conditional_fidelity`](../code/CubicBound.lean#L95)

Requires the plane, finite trials and window in Planar.Scheme at all indicated powers.

<details>
<summary>Lean type</summary>

```lean
CubicBound.conditional_fidelity {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} (odd : 2 ≠ 0) (price : ℝ) (hp : 0 < price)
  (step : ℕ) (hs : 0 < step)
  (build : (k : ℕ) → 0 < k → Planar.Scheme (CubicBound.block p n (step * k)) (fun x => 0) (price ^ (step * k))) :
  RankTransfer.Estimate (CubicBound.rays p n) (FlatAnchor.target ZMod.stdAddChar CubicBound.poly) price⁻¹
```

</details>

**1.2** · [`Planar.exact`](../code/CodeComparison.lean#L89)

Finite exact price obstruction with specified data.

<details>
<summary>Lean type</summary>

```lean
Planar.exact {I Ω : Type} {wire : I → ℂ} {w W : ℝ} (P : Planar.Plane I Ω wire w W) (u v : Planar.Placement)
  (m ell t H r b g q D c Δ η : ℝ) (M R : I → ℂ) (nw : w = 2 * (2 * m * ell + H)) (ht : t ≤ 1) (nt : 0 ≤ t)
  (floor : r * m - ell ≤ H) (upper : H ≤ r * m) (qpos : 0 ≤ q)
  (src : Δ + 2 * ell ≤ 2 * m * ((1 - t) * r - (2 * ell + r) * v.loss - (1 + t) * g))
  (rem : Δ + u.width * c ≤ m * (u.width * (D - q * r) - 2 * (2 * ell + r) * u.loss)) (hη : 0 < η) (hmax : η ≤ 1 / 2)
  (small : w * η ≤ Δ / 2) (large : 6 * W ≤ η * Δ) (sourceCost : Planar.Fits P v η (Planar.source t H b) M)
  (resCost : Planar.Fits P u η (Planar.residual u H q m D c) R) (identity : M - R = wire) : m * g < b
```

</details>

**1.2** · [`Planar.approximate`](../code/CodeComparison.lean#L62)

Finite approximation obstruction with correlation and trial data.

<details>
<summary>Lean type</summary>

```lean
Planar.approximate {I Ω : Type} [Fintype I] {wire : I → ℂ} {w W : ℝ} {J : Type} [Fintype J] [Nonempty J]
  (P : Planar.Plane I Ω wire w W) (corr : Planar.Correlation P) (u v : Planar.Placement) (m ell t H r b g q D c Δ η : ℝ)
  (M R : J → I → ℂ) (C : J → ℝ) (nw : w = 2 * (2 * m * ell + H)) (ht : t ≤ 1) (nt : 0 ≤ t) (floor : r * m - ell ≤ H)
  (upper : H ≤ r * m) (qpos : 0 ≤ q) (src : Δ + 2 * ell ≤ 2 * m * ((1 - t) * r - (2 * ell + r) * v.loss - (1 + t) * g))
  (rem : Δ + u.width * c ≤ m * (u.width * (D - q * r) - 2 * (2 * ell + r) * u.loss)) (hη : 0 < η) (hmax : η ≤ 1 / 2)
  (small : w * η ≤ Δ / 2) (large : 6 * W ≤ η * Δ) (nz : 0 < RankTransfer.mass wire) (pos : ∀ (j : J), 0 ≤ C j)
  (sourceCost : ∀ (j : J), Planar.Fits P v η (Planar.source t H b) (M j))
  (uniform : ∀ (j : J) (k : Ω), P.trial k u η (R j) ≤ C j)
  (cost : ∑ j, C j ≤ ↑(Fintype.card J) * Real.exp (Planar.residual u H q m D c / u.width) / 4)
  (error : ∑ j, RankTransfer.distanceSq wire (M j - R j) ≤ ↑(Fintype.card J) * RankTransfer.mass wire / 8) : m * g < b
```

</details>

**1.3** · [`PauliLine.classification`](../code/PauliLine.lean#L186)

Equivalence of joint eigenlines and affine quadratic rays.

<details>
<summary>Lean type</summary>

```lean
PauliLine.classification {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V] (odd : 2 ≠ 0)
  (f : V → ℂ) : PauliLine.Ray p f ↔ AffinePhase.Stabilizer p f
```

</details>

**1.3** · [`Postselect.extraction`](../code/UniformMenu.lean#L37)

Finite unnormalized plans, copy count, safety and a nonzero plan.

<details>
<summary>Lean type</summary>

```lean
Postselect.extraction {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V] (odd : p ≠ 2)
  [Finite V] :
  Finite (Postselect.Plan p V) ∧
    (∀ (s : Postselect.Plan p V), Postselect.Branch p V (2 * p ^ 2 * (p - 2)) (Postselect.play s)) ∧
      (∀ (s : Postselect.Plan p V) (f : V → ℂ),
          ∃ c, ∀ (z : Postselect.Triple p), Postselect.play s f z = c * Postselect.cubic z) ∧
        ∀ (f : V → ℂ),
          f ≠ 0 →
            ¬PauliLine.Ray p f →
              ∃ s c, c ≠ 0 ∧ ∀ (z : Postselect.Triple p), Postselect.play s f z = c * Postselect.cubic z
```

</details>

**1.3** · [`RegisterPath.to_steps`](../code/RegisterCompile.lean#L26)

Realization of every recipe in normalized finite-register operations.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.to_steps {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  {A : Type} [AddCommGroup A] [Module (ZMod p) A] {n : ℕ} {g : (V → ℂ) → A → ℂ} (b : Postselect.Branch p V n g)
  [Fintype A] : RegisterPath.Builds p V n g
```

</details>

**1.3** · [`RegisterPath.complete`](../code/RegisterComplete.lean#L36)

Completion with rejected vectors on arbitrary pairs of product inputs.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.complete {V A : Type} [Fintype V] [Fintype A] {p : ℕ} [Fact (Nat.Prime p)] [AddCommGroup V]
  [Module (ZMod p) V] [AddCommGroup A] [Module (ZMod p) A] {n : ℕ} {g : (V → ℂ) → A → ℂ}
  (b : RegisterPath.Steps p V n g) : Nonempty (RegisterPath.Full V A n g)
```

</details>

**1.3** · [`RegisterPath.isometry`](../code/RegisterLinear.lean#L53)

Extension of the inner product identity to joint inputs.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.isometry {V A : Type} [Fintype V] [Fintype A] {n : ℕ} (H : (Fin n → V → ℂ) → A → ℂ)
  (e : ∀ (f k : Fin n → V → ℂ), RankTransfer.bracket (H f) (H k) = ∏ i, RankTransfer.bracket (f i) (k i))
  (v w : (Fin n → V) → ℂ) :
  RankTransfer.bracket ((RegisterPath.linearize H) v) ((RegisterPath.linearize H) w) = RankTransfer.bracket v w
```

</details>

**1.3** · [`RegisterPath.on_product`](../code/RegisterLinear.lean#L59)

Agreement of that linearization on all product vectors.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.on_product {V A : Type} [Fintype V] [Fintype A] {n : ℕ} (H : (Fin n → V → ℂ) → A → ℂ)
  (e : ∀ (f k : Fin n → V → ℂ), RankTransfer.bracket (H f) (H k) = ∏ i, RankTransfer.bracket (f i) (k i))
  (f : Fin n → V → ℂ) : (RegisterPath.linearize H) (RegisterPath.box f) = H f
```

</details>

**1.3** · [`RegisterPath.accounting`](../code/ExtractionInstrument.lean#L58)

Total success and rejection mass of a normalized input.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.accounting {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  (M : RegisterPath.Machine p V) (f : V → ℂ) (hf : RankTransfer.mass f = 1) :
  0 ≤ RegisterPath.probability M f ∧
    0 ≤ RegisterPath.rejected M f ∧ RegisterPath.probability M f + RegisterPath.rejected M f = 1
```

</details>

**1.3** · [`RegisterPath.normalized_extraction`](../code/ExtractionInstrument.lean#L77)

Full constructive statement in the stated register model. The Clifford interpretation of its primitive gates is external.

<details>
<summary>Lean type</summary>

```lean
RegisterPath.normalized_extraction {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Fintype V] (odd : p ≠ 2) :
  ∃ M,
    (∀ (s : Postselect.Plan p V) (f : V → ℂ),
        ∃ a, ∀ (z : Postselect.Triple p), RegisterPath.kept M s f z = a * Postselect.cubic z) ∧
      (∀ (f : V → ℂ),
          RankTransfer.mass f = 1 →
            ¬PauliLine.Ray p f → 0 < RegisterPath.probability M f ∧ RegisterPath.probability M f ≤ 1) ∧
        ∀ (S : Set (V → ℂ)),
          IsCompact S →
            (∀ f ∈ S, RankTransfer.mass f = 1 ∧ ¬PauliLine.Ray p f) →
              ∃ q, 0 < q ∧ q ≤ 1 ∧ ∀ f ∈ S, q ≤ RegisterPath.probability M f
```

</details>

**1.4** · [`RankTransfer.decomposition_copies`](../code/RankTransfer.lean#L104)

Tensor-power counting only. Physical rank monotonicity and the cubic bound are also needed.

<details>
<summary>Lean type</summary>

```lean
RankTransfer.decomposition_copies {I K : Type} [Fintype K] (A : Set (I → ℂ)) (n : ℕ) (A' : Set ((Fin n → I) → ℂ))
  (H : RankTransfer.tensorClosed A n A') (y : I → ℂ) (hy : RankTransfer.Decomposes A K y) :
  RankTransfer.Decomposes A' (Fin n → K) (RankTransfer.copies n y)
```

</details>

**3.1 and 4.1** · [`Planar.anchor`](../code/PlanarAnchor.lean#L97)

Finite obstruction. The rate construction and its asymptotics are external.

<details>
<summary>Lean type</summary>

```lean
Planar.anchor {E : Type} [Fintype E] {A : Set (E → ℂ)} {e : E} {J : Type} [Fintype J] [Nonempty J]
  (T : Amplification.Twirl A e J) (scale : ∀ (a : ℂ), ∀ y ∈ A, a • y ∈ A) (price : ℝ) (hp : 0 < price) (step : ℕ)
  (hs : 0 < step) (B : (n : ℕ) → Set ((Fin n → E) → ℂ)) (sc : ∀ (n : ℕ) (a : ℂ), ∀ y ∈ B n, a • y ∈ B n)
  (tensor : ∀ (n : ℕ), RankTransfer.tensorClosed A n (B n))
  (build : (k : ℕ) → 0 < k → Planar.Scheme (B (step * k)) (fun x => e) (price ^ (step * k))) :
  RankTransfer.Estimate A (Amplification.delta e) price⁻¹
```

</details>

**4.2** · [`Coherent.mean_square`](../code/Coherent.lean#L141)

Mean square with prescribed shift pools and witness phases.

<details>
<summary>Lean type</summary>

```lean
Coherent.mean_square.{u_1} {F : Type u_1} [Field F] [Fintype F] [DecidableEq F] (χ : AddChar F ℂ) (prim : χ.IsPrimitive)
  (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) (z : F) (mark shift : Bool) (e : F → F → F)
  (θ : F → F → F → F → F → ℂ) (hθ : ∀ (δ ε b D w : F), ‖θ δ ε b D w‖ ≤ 1) (v : F → ℂ) :
  ∑ δ ∈ RootMoments.pool F shift,
      ∑ ε ∈ RootMoments.pool F mark,
        ∑ E, ∑ ν, ∑ μ, ‖Coherent.branch χ (e δ ε) (Coherent.coeff d z δ ε (θ δ ε)) v E μ ν‖ ^ 2 ≤
    (↑(RootMoments.pool F shift).card * ↑(RootMoments.pool F mark).card * ↑(Fintype.card F) ^ 2 *
        if mark = true then 1 / 2 else 1) *
      ∑ D, ‖v D‖ ^ 2
```

</details>

**4.2** · [`RootMoments.bound`](../code/RootMoments.lean#L113)

General root count in odd characteristic.

<details>
<summary>Lean type</summary>

```lean
RootMoments.bound.{u_1} {F : Type u_1} [Field F] [Fintype F] [DecidableEq F] (odd : ringChar F ≠ 2) {d : F}
  (hd : ¬IsSquare d) (z : F) (mark shift : Bool) :
  ∑ δ ∈ RootMoments.pool F shift, ∑ ε ∈ RootMoments.pool F mark, RootMoments.count d z δ ε ≤
    (if mark = true then 2 else 4) * ↑(RootMoments.pool F shift).card * ↑(RootMoments.pool F mark).card
```

</details>

**Section 4** · [`TiltRepair.threshold`](../formal/lean/TiltRepair.lean#L27)

Necessary and sufficient threshold in the scalar sign test.

<details>
<summary>Lean type</summary>

```lean
TiltRepair.threshold (a : ℝ) :
  TiltRepair.tilt a 1 (2 / 3) ≤ 0 ∧ TiltRepair.tilt a 2 1 ≤ 0 ∧ TiltRepair.tilt a 3 1 ≤ 0 ↔ 1 / 35 ≤ a
```

</details>

**Section 4** · [`TiltRepair.old_step_fails`](../formal/lean/TiltRepair.lean#L37)

Counterexample at a = 1/100 to the earlier unrestricted step.

<details>
<summary>Lean type</summary>

```lean
TiltRepair.old_step_fails : TiltRepair.tilt (1 / 100) 1 (2 / 3) = 13 / 540 ∧ 0 < 13 / 540
```

</details>

**5.1** · [`AffinePhase.reduce_block`](../code/BlockReduction.lean#L128)

Reduction to one nonstabilizer qudit.

<details>
<summary>Lean type</summary>

```lean
AffinePhase.reduce_block {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module (ZMod p) V] (odd : 2 ≠ 0)
  (f : V → ℂ) (hn : f ≠ 0) (hm : ¬AffinePhase.Stabilizer p f) :
  ∃ i, Chirp.Magic ZMod.stdAddChar (AffinePhase.project f i)
```

</details>

**5.2** · [`DirectFilter.remove_point`](../code/RemovingPoint.lean#L38)

The spectral filtering step for one removed point.

<details>
<summary>Lean type</summary>

```lean
DirectFilter.remove_point {p : ℕ} [Fact (Nat.Prime p)] (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive) (odd : p ≠ 2)
  (f : ZMod p → ℂ) (large : p < 2 * (DirectFilter.support f).card) (hn : PrimeFourier.NonPauli χ f) (r : ZMod p)
  (hr : r ≠ 0) (hr' : r ≠ 1) :
  ∃ k t,
    k ≠ 0 ∧ DirectFilter.test χ f r k t 0 ≠ 0 ∧ DirectFilter.test χ f r k t 1 ≠ 0 ∧ DirectFilter.test χ f r k t r = 0
```

</details>


<a id="paper-2"></a>
## 2. Composite dimension

[PDF](../papers/02-composite.pdf) · [Scope and assumptions](../REVIEW.md#composite)

**1.1** · [`Primary.incompatible_powers`](../code/Primary.lean#L8)

Cyclic prime-power obstruction. Full structural classification is external.

<details>
<summary>Lean type</summary>

```lean
Primary.incompatible_powers (p r : ℕ) (hp : Nat.Prime p) (hr : 3 ≤ r) (a b : ℤ) :
  ¬↑p ^ r ∣ ↑p * ↑p - ↑p ^ 2 * a * (↑p ^ 2 * b)
```

</details>

**1.1** · [`DistinctPrimes.product`](../code/DistinctPrimes.lean#L114)

Separate-prime flat matrix calculation.

<details>
<summary>Lean type</summary>

```lean
DistinctPrimes.product {P Q : Type} [Fintype P] [Fintype Q] {m n : ℕ} (U : P → P → ℂ) (f : P → Q → ℂ)
  (unit : ∀ (s i : P), ‖U s i‖ = 1)
  (parseval : ∀ (v : P → ℂ), ∑ s, ‖∑ i, U s i * v i‖ ^ 2 = ↑(Fintype.card P) * ∑ i, ‖v i‖ ^ 2)
  (rows : ∀ (x : P), DistinctPrimes.Flat n (f x)) (cols : ∀ (y : Q), DistinctPrimes.Flat m fun x => f x y)
  (fourier : ∀ (s : P), DistinctPrimes.Flat n (DistinctPrimes.trans U f s)) (size : Fintype.card P < Fintype.card Q)
  (hp : 1 < Fintype.card P) (cop : n.Coprime m) (nz : ∃ i j, f i j ≠ 0) :
  ∃ a b, (∀ (i : P) (j : Q), f i j = a i * b j) ∧ (∃ y, a = fun x => f x y) ∧ ∃ x c, c ≠ 0 ∧ b = fun y => f x y / c
```

</details>

**5.1** · [`Descent.induction`](../code/UniformDescent.lean#L99)

Induction with structural sections and stopped experiment data.

<details>
<summary>Lean type</summary>

```lean
Descent.induction (U : ℕ → ℕ → Descent.Family) (base : ∀ (b : ℕ), Descent.Separated (U 0 b))
  (data : (n b : ℕ) → Descent.StepData (U (n + 1) b) (U n)) (n b : ℕ) : Descent.Separated (U n b)
```

</details>

**5.1** · [`Descent.uniform_rate`](../code/CompositeTransfer.lean#L31)

Quantitative rate from separation and repetition.

<details>
<summary>Lean type</summary>

```lean
Descent.uniform_rate {γ : ℝ} {U : Descent.Family} (sep : Descent.Separated U) (R : Descent.Repetition U γ) :
  ∃ c, 0 < c ∧ ∀ (s : U.S), c * U.dist s ≤ (R.Y s).value
```

</details>

**5.2** · [`Yields.regroup`](../code/Yields.lean#L142)

Record regrouping and rounding.

<details>
<summary>Lean type</summary>

```lean
Yields.regroup {γ : ℝ} (x y : Yields.Rate γ) (k : ℕ) (hk : 0 < k)
  (h : ∀ (n : ℕ) (m : ℝ), y.attainable n m → x.attainable (k * n) m) : y.value ≤ ↑k * x.value
```

</details>

**5.3** · [`PauliMoment.step_fourth`](../code/PauliStep.lean#L60)

Moment inequality under the stated incidence identities.

<details>
<summary>Lean type</summary>

```lean
PauliMoment.step_fourth {p : ℕ} [Fact (Nat.Prime p)] {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J] [Nonempty J]
  (D : ℝ) (hd : 0 < D) (b w : V → ℝ) (χ : V → V → ℂ) (char : ∀ (v x y : V), χ v (x + y) = χ v x * χ v y)
  (dual : ∀ (v : V), ∑ u, χ v u * ↑(b u) = ↑D * ↑(b v)) (skew : ∀ (u v : V), χ u v = (starRingEnd ℂ) (χ v u))
  (j : J → V) (cut : ∀ (v : V), 1 + ∑ i, χ v (j i) = (↑(Fintype.card J) + 1) * ↑(w v))
  (hb : ∀ (v : V), 0 ≤ b v ∧ b v ≤ 1) (hw : ∀ (v : V), 0 ≤ w v) (shift : ZMod p → J → V) (m : J → V → ℝ)
  (f : J × V → ZMod p → ℂ) (law : ∀ (t h : ZMod p) (i : J), shift (t + h) i = shift t i + shift h i)
  (perm : ∀ (h : ZMod p), h ≠ 0 → ∃ σ, ∀ (i : J), shift h i = j (σ i)) (mle : ∀ (i : J) (u : V), m i u ≤ 1)
  (inc : ∀ (u : V), ↑p * ∑ i, m i u ^ 2 ≤ ↑(Fintype.card J) + ↑p * ↑(Fintype.card J) * w u)
  (data : ∀ (i : J) (u : V) (t : ZMod p), ‖f (i, u) t‖ ^ 2 = m i (u + shift t i) * b (u + shift t i)) :
  ∑ z, ∑ s, (‖PrimeFourier.four ZMod.stdAddChar (f z) s‖ ^ 2) ^ 2 ≤
    ↑p * ↑(Fintype.card J) * (∑ v, b v ^ 2 + (↑p + 2 * ↑p ^ 3) * ∑ v, w v * b v)
```

</details>

**Section 5** · [`Stopping.survives`](../code/Stopping.lean#L179)

Finite stopped trees with one-step hypotheses.

<details>
<summary>Lean type</summary>

```lean
Stopping.survives {p C δ : ℝ} {x : Stopping.State} (hp : 1 < p) (hc : 0 ≤ C) (hd : 0 < δ) (ε : ℝ) (hε : 0 < ε)
  (budget : Stopping.K p C * p ^ 2 * δ ≤ ε / 2) (hx : Stopping.valid x) (unit : x.y = 1) (small : x.collision < δ)
  (gap : ε ≤ 1 - x.alpha) {r : ℝ} (run : Stopping.Experiment p C δ (2 * ε / 27) x r) : 2 * ε / 27 ≤ r
```

</details>

**6.1** · [`Sector.large_atom`](../code/LargeAtom.lean#L30)

Large-atom quantitative alternative.

<details>
<summary>Lean type</summary>

```lean
Sector.large_atom {I : Type} [Fintype I] (P : I → ℝ) (x : I) (h : ∀ (i : I), 0 ≤ P i) (tot : ∑ i, P i = 1) (a d : ℝ)
  (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 < d) (hx : 2 * a ≤ P x) (L : Finset I) (light : ∀ i ∈ L, P i < a)
  (heavy : ∀ i ∉ L, a ≤ P i) (lines : ∀ i ∈ L, Sector.lineTest (P x) (P i) (a * d)) (τ : I → I)
  (inj : Function.Injective τ) (w q special cost : I → ℝ)
  (gen : ∀ i ∈ Sector.retain L τ, a ^ 2 * P i ≤ w i ∧ w i ≤ q i ∧ 0 ≤ special i ∧ special i ≤ P (τ i) ^ 2 ∧ 0 ≤ cost i)
  (law : ∑ i ∈ Sector.retain L τ, q i ≤ 1) (cheap : ∑ i ∈ Sector.retain L τ, q i * cost i ≤ d ^ 2)
  (planes : ∀ i ∈ Sector.retain L τ, cost i < d → Sector.planeTest (w i) (q i) (special i) d) :
  a ^ 2 * ∑ i ∈ L, P i < 6 * d
```

</details>

**7.2** · [`Descent.approximation`](../code/CompositeTransfer.lean#L85)

Conditional transfer from the supplied rate and instrument data.

<details>
<summary>Lean type</summary>

```lean
Descent.approximation {γ : ℝ} {U : Descent.Family} {I J : Type} [Fintype I] [Fintype J] (R : Descent.Repetition U γ)
  (sep : Descent.Separated U) :
  ∃ c,
    0 < c ∧
      ∀ (z : J → U.S) (A : Set (I → ℂ)) (x : I → ℂ),
        (Descent.Combined A x fun j => R.Y (z j)) →
          ∀ (L : Type) [inst : Fintype L] (y : I → ℂ),
            RankTransfer.Decomposes A L y →
              ‖RankTransfer.bracket x y‖ ^ 2 ≤
                ↑(Fintype.card L) * Real.exp (-c * ∑ j, U.dist (z j)) * RankTransfer.mass y
```

</details>


<a id="paper-3"></a>
## 3. Strange states

[PDF](../papers/03-strange.pdf) · [Scope and assumptions](../REVIEW.md#strange)

**1.1** · [`StrangeNoEquator.three_inputs`](../formal/lean/StrangeNoEquator.lean#L58)

Full three-input pivot enumeration with complex output tests.

<details>
<summary>Lean type</summary>

```lean
StrangeNoEquator.three_inputs (d : StrangePlan.Axis) (s : ℕ) (e : StrangePlan.Axis) (t : ℕ) (hd : d.valid 3 = true)
  (hs : s < 3) (he : e.valid 2 = true) (ht : t < 3) :
  ¬StrangeNoEquator.equatorial (StrangeComplex.branchC 2 e t (StrangeComplex.branchC 3 d s (StrangeBorn.product 3)))
```

</details>

**1.1** · [`FourOptimal.fixed_max`](../formal/lean/FourOptimal.lean#L27)

Greatest fixed value on the specified four-input representatives.

<details>
<summary>Lean type</summary>

```lean
FourOptimal.fixed_max : IsGreatest FourBorn.fixedSet (3 / 8)
```

</details>

**1.1** · [`FourOptimal.adaptive_max`](../formal/lean/FourOptimal.lean#L36)

Greatest adaptive value on the same representatives.

<details>
<summary>Lean type</summary>

```lean
FourOptimal.adaptive_max : IsGreatest FourBorn.adaptive (5 / 8)
```

</details>

**1.1** · [`StrangeBorn.certify`](../formal/lean/StrangeBorn.lean#L92)

Exact Born mass and corrected rays in the decoded model.

<details>
<summary>Lean type</summary>

```lean
StrangeBorn.certify {g : StrangePlan.Goal} {n m : ℕ} {p : StrangePlan.Plan} (h : StrangePlan.score n g p = some m) :
  StrangeBorn.Realizes g p n (2 ^ n) (StrangeBorn.product n) (↑m / 6 ^ n)
```

</details>

**1.1** · [`StrangeTable.fixed5_optimal`](../formal/lean/StrangeTable.lean#L59)

Greatest value on the supplied fixed five-input diagram.

<details>
<summary>Lean type</summary>

```lean
StrangeTable.fixed5_optimal :
  IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.flat StrangeTable.fixed5) (2916 / 6 ^ 5) ∧
    IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.reflection StrangeTable.fixed5) (2916 / 6 ^ 5) ∧
      IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.either StrangeTable.fixed5) (0 / 6 ^ 5) ∧
        IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.xi StrangeTable.fixed5) (0 / 6 ^ 5) ∧
          IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.conjugate StrangeTable.fixed5) (0 / 6 ^ 5)
```

</details>

**1.1** · [`StrangeTable.adaptive5_optimal`](../formal/lean/StrangeTable.lean#L70)

Greatest value on the supplied adaptive five-input diagram.

<details>
<summary>Lean type</summary>

```lean
StrangeTable.adaptive5_optimal :
  IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.flat StrangeTable.adaptive5) (4860 / 6 ^ 5) ∧
    IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.reflection StrangeTable.adaptive5) (4860 / 6 ^ 5) ∧
      IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.either StrangeTable.adaptive5) (0 / 6 ^ 5) ∧
        IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.xi StrangeTable.adaptive5) (0 / 6 ^ 5) ∧
          IsGreatest (StrangeGame.Chances 5 StrangePlan.Goal.conjugate StrangeTable.adaptive5) (0 / 6 ^ 5)
```

</details>

**1.1** · [`StrangeTable.fixed6_optimal`](../formal/lean/StrangeTable.lean#L81)

Greatest value on the supplied fixed six-input diagram.

<details>
<summary>Lean type</summary>

```lean
StrangeTable.fixed6_optimal :
  IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.flat StrangeTable.fixed6) (19926 / 6 ^ 6) ∧
    IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.reflection StrangeTable.fixed6) (19440 / 6 ^ 6) ∧
      IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.either StrangeTable.fixed6) (6804 / 6 ^ 6) ∧
        IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.xi StrangeTable.fixed6) (3402 / 6 ^ 6) ∧
          IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.conjugate StrangeTable.fixed6) (3402 / 6 ^ 6)
```

</details>

**1.1** · [`StrangeTable.adaptive6_optimal`](../formal/lean/StrangeTable.lean#L92)

Greatest value on the supplied adaptive six-input diagram.

<details>
<summary>Lean type</summary>

```lean
StrangeTable.adaptive6_optimal :
  IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.flat StrangeTable.adaptive6) (40338 / 6 ^ 6) ∧
    IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.reflection StrangeTable.adaptive6) (40338 / 6 ^ 6) ∧
      IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.either StrangeTable.adaptive6) (30618 / 6 ^ 6) ∧
        IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.xi StrangeTable.adaptive6) (30618 / 6 ^ 6) ∧
          IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.conjugate StrangeTable.adaptive6) (30618 / 6 ^ 6)
```

</details>

**1.1** · [`StrangeMatch.xi_adaptive_6`](../formal/lean/StrangeMatch.lean#L194)

One of eighteen pairings of a witness with a diagram bound.

<details>
<summary>Lean type</summary>

```lean
StrangeMatch.xi_adaptive_6 :
  StrangeMatch.Attained false 6 StrangePlan.Goal.xi StrangeWitness6.xi_adaptive (21 / 32) ∧
    IsGreatest (StrangeGame.Chances 6 StrangePlan.Goal.xi StrangeTable.adaptive6) (21 / 32)
```

</details>

**1.1** · [`StrangeWigner.one_update`](../formal/lean/StrangeWigner.lean#L69)

One Wigner update. Full orbit transport is external.

<details>
<summary>Lean type</summary>

```lean
StrangeWigner.one_update {V : Type} [Fintype V] (B : V → V → StrangeWigner.F)
  (W : V → StrangeWigner.F → StrangeWigner.F → ℂ) (v : V) (s : StrangeWigner.F) :
  StrangeWigner.projected B W v s = StrangeWigner.fourier B (StrangeWigner.reduced W s) v
```

</details>

**Section 1** · [`StrangePhase.infinite_order`](../formal/lean/StrangePhase.lean#L61)

Infinite order with trace 2/7.

<details>
<summary>Lean type</summary>

```lean
StrangePhase.infinite_order (n : ℕ) (hn : 0 < n) : StrangePhase.ξ ^ n ≠ 1
```

</details>

**5.1** · [`StrangeClassify.classification`](../formal/lean/StrangeClassify.lean#L85)

Classification starting in a common flat basis.

<details>
<summary>Lean type</summary>

```lean
StrangeClassify.classification {u v : StrangeCubic.T} (hu : StrangeCubic.Flat u) (hv : StrangeCubic.Flat v)
  (h : StrangeCubic.Same (StrangeCubic.spec u) (StrangeCubic.spec v)) :
  StrangeClassify.correction u v ∨ StrangeClassify.correction (StrangeClassify.flip u) v
```

</details>


<a id="paper-4"></a>
## 4. Seven-copy CCZ

[PDF](../papers/04-seven-ccz.pdf) · [Scope and assumptions](../REVIEW.md#seven)

**1.1** · [`SevenCircuit.witness`](../formal/lean/SevenCircuit.lean#L97)

Two explicit arms on arbitrary normalized inputs.

<details>
<summary>Lean type</summary>

```lean
SevenCircuit.witness (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
  SevenCircuit.bothParities false x y = SevenGame.m3 x y / 3 ∧
    SevenCircuit.bothParities false x y + SevenCircuit.bothParities true x y = SevenGame.m3 x y / 2
```

</details>

**1.1** · [`SevenDecode.ccz`](../formal/lean/SevenDecode.lean#L87)

Corrected decoder amplitudes.

<details>
<summary>Lean type</summary>

```lean
SevenDecode.ccz (b : Bool) (p : ℕ) (x y : ℂ) (i j k : ℕ) (hp : p < 4) (hi : i < 2) (hj : j < 2) (hk : k < 2) :
  SevenDecode.decode b p (SevenCircuit.projected b x y) i j k =
    (SevenLinear.F x y * x / 16 * if b = true then 4 else 8) * ↑(SevenBits.pm (i * j * k))
```

</details>

**1.1** · [`SevenNecessary.projection_to_core`](../formal/lean/SevenNecessary.lean#L35)

Core reduction with decoding and projection hypotheses.

<details>
<summary>Lean type</summary>

```lean
SevenNecessary.projection_to_core {h : SevenFlags.Labels} {c : SevenUniversal.Coeff} {m : SevenGame.M}
  (grp : SevenAxis.Group h) (bits : ∀ g ∈ h, g < 32768) (u : SevenUniversal.universal c)
  (p : SevenUniversal.preserves c) (d : SevenNecessary.decodes h c) (g : SevenLinear.gram (Finset.range 8) c m)
  {a b : ℂ} (hn : ∑ w ∈ Finset.range 8, Complex.normSq (SevenLinear.column (c w) a b) ≠ 0) :
  SevenSieve.rankOne m = true ∧
    (∀ w < 8, ∀ (x y : ℂ), SevenLinear.column (c w) x y = SevenLinear.F x y * (x * c w 1 + y * c w 2)) ∧
      ∃ x z y,
        SevenCoreReduction.selected h x z y ∧ ∃ s, s.Perm (SevenSites.sites x z y) ∧ SevenCoreReduction.coveredSeed s
```

</details>

**1.1** · [`SevenLink.spectrum`](../formal/lean/SevenLink.lean#L22)

Derivation of the spectrum test from a decoded leaf.

<details>
<summary>Lean type</summary>

```lean
SevenLink.spectrum {g : SevenFlags.Labels} {c : SevenUniversal.Coeff} (t : SevenLink.Decoded g c) :
  SevenCover.necessary g
```

</details>

**1.1** · [`SevenLink.rank_three`](../formal/lean/SevenLink.lean#L45)

Decoded trials in the rank-three enumeration.

<details>
<summary>Lean type</summary>

```lean
SevenLink.rank_three (s : SevenFlags.Labels) (hs : s ∈ SevenSieve.cores 3) :
  ∃ h,
    SevenSieve.sectionOK s h = true ∧
      ∀ g ∈ SevenSieve.test3 s h, ∀ (c : SevenUniversal.Coeff), SevenLink.Decoded g c → SevenLink.certified g
```

</details>

**1.1** · [`SevenLink.rank_two`](../formal/lean/SevenLink.lean#L50)

Decoded trials in the reduced rank-two enumeration.

<details>
<summary>Lean type</summary>

```lean
SevenLink.rank_two (q : ℕ × ℕ) (hq : q ∈ SevenPairs.indices) (g : SevenFlags.Labels) :
  g ∈ SevenPairs.trials q.1 q.2 → ∀ (c : SevenUniversal.Coeff), SevenLink.Decoded g c → SevenLink.certified g
```

</details>

**1.1** · [`SevenOptimum.rates`](../formal/lean/SevenOptimum.lean#L20)

Pointwise optima in the signed flag model. The full circuit reduction remains external.

<details>
<summary>Lean type</summary>

```lean
SevenOptimum.rates (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
  IsGreatest (SevenOptimum.allChoices SevenPlaced.changing x y) (SevenGame.m3 x y / 2) ∧
    IsGreatest (SevenOptimum.allChoices SevenPlaced.constant x y) (SevenGame.m3 x y / 3)
```

</details>

**1.2** · [`SevenPlaced.all_first`](../formal/lean/SevenPlaced.lean#L87)

All 119 types with explicit placements.

<details>
<summary>Lean type</summary>

```lean
SevenPlaced.all_first (t : SevenFirst.Counts) (ht : t ∈ SevenFirst.types) (x y : ℂ)
  (h : Complex.normSq x + Complex.normSq y = 1) :
  IsGreatest (SevenPlaced.changing t x y) (↑(SevenFirst.target t) * SevenGame.m3 x y / 96) ∧
    IsGreatest (SevenPlaced.constant t x y) (if SevenFirst.available t = true then SevenGame.m3 x y / 3 else 0)
```

</details>

**1.2** · [`SevenOptimum.sharp`](../formal/lean/SevenOptimum.lean#L43)

First-choice criterion in the signed flag model.

<details>
<summary>Lean type</summary>

```lean
SevenOptimum.sharp (t : SevenFirst.Counts) (ht : t ∈ SevenFirst.types) (x y : ℂ)
  (h : Complex.normSq x + Complex.normSq y = 1) (hn : 0 < SevenGame.m3 x y) :
  IsGreatest (SevenPlaced.changing t x y) (SevenGame.m3 x y / 2) ↔ SevenFirst.top t = true
```

</details>


<a id="paper-5"></a>
## 5. Heralded conversion

[PDF](../papers/05-field.pdf) · [Scope and assumptions](../REVIEW.md#field)

**1.1 and 3.1** · [`FieldReturn.no_catalyst`](../code/FieldReturn.lean#L198)

Linear branch model without catalyst.

<details>
<summary>Lean type</summary>

```lean
FieldReturn.no_catalyst.{u_1, u_2, u_4} (B : Type u_1) [Field B] {F : Type u_2} [Field F] [Algebra B F] {α : Type u_4}
  (target : α → F) (pivot : α) (unit : target pivot = 1) :
  FieldReturn.Returns B (fun x => 1) target ↔ ∀ (a : α), target a ∈ Set.range ⇑(algebraMap B F)
```

</details>

**1.1 and 3.1** · [`FieldReturn.selectable_catalyst`](../code/FieldReturn.lean#L180)

Linear branch model with selectable dimension and success-only return.

<details>
<summary>Lean type</summary>

```lean
FieldReturn.selectable_catalyst.{u_1, u_2, u_4} (B : Type u_1) [Field B] {F : Type u_2} [Field F] [Algebra B F]
  {α : Type u_4} (target : α → F) (pivot : α) (unit : target pivot = 1) (D : ℕ) :
  (∃ c, c ≠ 0 ∧ FieldReturn.Returns B c target) ↔
    have L := IntermediateField.adjoin B (Set.range target);
    Module.Finite B ↥L ∧ Module.finrank B ↥L ≤ D
```

</details>

**3.1** · [`FieldReturn.fixed_catalyst`](../code/FieldReturn.lean#L94)

Fixed multiplier test for return on success.

<details>
<summary>Lean type</summary>

```lean
FieldReturn.fixed_catalyst.{u_1, u_2, u_3, u_4} (B : Type u_1) [Field B] {F : Type u_2} [Field F] [Algebra B F]
  {ι : Type u_3} {α : Type u_4} [Fintype ι] (c : ι → F) (target : α → F) (pivot : α) (unit : target pivot = 1) :
  FieldReturn.Returns B c target ↔ ∀ (a : α), target a ∈ FieldReturn.multipliers (FieldReturn.coordinates B c)
```

</details>

**4.1** · [`AllOutcomes.fixed_full`](../code/ReturnCriterion.lean#L93)

Matrix equivalence over a conjugation-stable number field.

<details>
<summary>Lean type</summary>

```lean
AllOutcomes.fixed_full {ι I : Type} [Fintype ι] [Fintype I] (K : Subfield ℂ) (c : ι → ℂ) (t : I → ℂ)
  [FiniteDimensional ℚ ↥K] (hc : c ≠ 0) (cc : ∀ a ∈ K, (starRingEnd ℂ) a ∈ K) (pivot : I) (ht : t pivot = 1) :
  AllOutcomes.ScaledReturn K c t ↔ AllOutcomes.NormalTest K c t
```

</details>

**4.1** · [`AllOutcomes.ring_return`](../code/RingPadding.lean#L100)

Equivalence for a ring-valued stack with the stated denominator conditions.

<details>
<summary>Lean type</summary>

```lean
AllOutcomes.ring_return {ι I : Type} [Fintype ι] [Fintype I] (K : Subfield ℂ) (c : ι → ℂ) (t : I → ℂ) (R : Subring ℂ)
  [FiniteDimensional ℚ ↥K] (cc : ∀ a ∈ K, (starRingEnd ℂ) a ∈ K) (p : ℕ) (hp : 2 ≤ p) (inv : (↑p)⁻¹ ∈ R)
  (sub : ∀ x ∈ R, x ∈ K) (clear : ∀ a ∈ K, ∃ d, 0 < d ∧ ↑d * a ∈ R) (hc : c ≠ 0) (pivot : I) (ht : t pivot = 1) :
  AllOutcomes.IntegralReturn K c t R ↔ AllOutcomes.NormalTest K c t
```

</details>

**Section 6** · [`AllOutcomes.compatible`](../code/EmbeddingTest.lean#L26)

Conjugation compatibility from the eigenvector data.

<details>
<summary>Lean type</summary>

```lean
AllOutcomes.compatible {K : Type} [Field K] [Algebra K ℂ] {I : Type} [Fintype I] (σ : K →+* ℂ) (c : I → ℂ) (nz : c ≠ 0)
  (A B : I → I → K) (a b : K) (e : ∀ (i : I), ∑ j, A i j • c j = a • c i) (f : ∀ (i : I), ∑ j, B i j • c j = b • c i)
  (adj : ∀ (i j : I), σ (B i j) = (starRingEnd ℂ) (σ (A j i))) : σ b = (starRingEnd ℂ) (σ a)
```

</details>


<a id="paper-6"></a>
## 6. Deterministic synthesis

[PDF](../papers/06-deterministic.pdf) · [Scope and assumptions](../REVIEW.md#deterministic)

**1.1** · [`Deterministic.product_integral`](../code/Deterministic.lean#L56)

Necessity of integrality in the finite algebra model.

<details>
<summary>Lean type</summary>

```lean
Deterministic.product_integral.{u_1, u_2, u_3, u_4} (D : Type u_1) (R : Type u_2) [CommRing D] [CommRing R]
  [Algebra D R] [Algebra R ℂ] [Algebra D ℂ] [IsScalarTower D R ℂ] [Module.Finite D R] {ι : Type u_3} {κ : Type u_4}
  [Fintype ι] (c : ι → ℂ) (hc : c ≠ 0) (ψ : κ → ℂ) (H : Deterministic.ProductReturn R c ψ) (a : κ × κ) :
  IsIntegral D (Deterministic.density ψ a)
```

</details>

**1.1** · [`Catalytic.channel`](../code/ChannelLift.lean#L39)

Channel isometry given simultaneous representatives and splitting data.

<details>
<summary>Lean type</summary>

```lean
Catalytic.channel {k n m : Type} [Fintype k] [Fintype n] [Fintype m] (R : Subring ℂ) [DecidableEq n] [DecidableEq k]
  {X I : Type} [Fintype I] [Fintype X] {S : Subring (X → ℂ)} {D : Subring ℝ} {p : ℕ} (U : Matrix m n ℂ)
  (iso : U.conjTranspose * U = 1) (s : ℂ) (rs : (starRingEnd ℂ) s = s) (nz : s ≠ 0) (ns : s ^ 2 = ↑(Fintype.card n))
  (T : m × m × n → n → Matrix k k ℂ) (c : k → ℂ) (hc : c ≠ 0)
  (over : ∀ (i : m × m × n) (j : n), Catalytic.inside R (T i j))
  (e :
    ∀ (i l : m) (a j : n),
      (T (i, l, a) j).mulVec c = (s * Deterministic.density (Catalytic.choi U s) ((i, j), l, a)) • c)
  (f :
    ∀ (i l : m) (a j : n),
      (T (i, l, a) j).conjTranspose.mulVec c =
        (starRingEnd ℂ) (s * Deterministic.density (Catalytic.choi U s) ((i, j), l, a)) • c)
  (E : SplitSquares.Chart D S I) (loc : SplitSquares.Local D p) (φ : ↥S →+* Matrix (n × k) (n × k) ℂ)
  (star_map : ∀ (x : ↥S), φ (SplitSquares.adj E x) = (φ x).conjTranspose) (into : ∀ (x : ↥S), Catalytic.inside R (φ x))
  (d : ↥S) (real : star ↑d = ↑d) (image : φ d = (Catalytic.replace T).conjTranspose * Catalytic.replace T - 1) :
  ∃ J x V,
    Catalytic.inside R V ∧
      V.conjTranspose * V = 1 ∧
        (∀ (x : n → ℂ),
            V.mulVec (Catalytic.tensor x c) =
              Sum.elim (Catalytic.tensor ((Catalytic.withEnvironment U (Catalytic.choi U s)).mulVec x) c) 0) ∧
          (∀ (x : n → ℂ), x ≠ 0 → Catalytic.tensor x c ≠ 0) ∧
            ∀ (i l : m) (j a : n),
              ∑ t,
                  Catalytic.withEnvironment U (Catalytic.choi U s) (i, t) j *
                    (starRingEnd ℂ) (Catalytic.withEnvironment U (Catalytic.choi U s) (l, t) a) =
                U i j * (starRingEnd ℂ) (U l a)
```

</details>

**3.2** · [`SplitSquares.strict`](../code/HermitianSquares.lean#L49)

Hermitian squares with a supplied chart.

<details>
<summary>Lean type</summary>

```lean
SplitSquares.strict {X I : Type} [Fintype X] [Fintype I] {p : ℕ} {S : Subring (X → ℂ)} {D : Subring ℝ}
  (E : SplitSquares.Chart D S I) [DecidableEq I] (d : SplitSquares.Local D p) (g : X → ℂ) (mem : g ∈ S)
  (sym : star g = g) (pos : ∀ (i : X), 0 < (g i).re) : SplitSquares.Squares S g
```

</details>

**4.1** · [`SplitSquares.extension`](../code/OrderIsometry.lean#L41)

Isometric extension with chart and order data.

<details>
<summary>Lean type</summary>

```lean
SplitSquares.extension {X I : Type} [Fintype X] [Fintype I] {p : ℕ} {S : Subring (X → ℂ)} {D : Subring ℝ}
  (E : SplitSquares.Chart D S I) {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] (loc : SplitSquares.Local D p)
  (B : Matrix m n ℂ) (φ : ↥S →+* Matrix n n ℂ) (star_map : ∀ (x : ↥S), φ (SplitSquares.adj E x) = (φ x).conjTranspose)
  (d : ↥S) (real : star ↑d = ↑d) (image : φ d = B.conjTranspose * B - 1) :
  ∃ l J x q,
    have V := Deterministic.corrected B (φ (SplitSquares.unitTrace E)) (φ l) (SplitSquares.stack fun j => φ (q j));
    V.conjTranspose * V = 1 ∧ ∀ (x : n → ℂ), (B.conjTranspose * B).mulVec x = x → V.mulVec x = Sum.elim (B.mulVec x) 0
```

</details>

**5.1** · [`Catalytic.site_linear`](../code/CommonVector.lean#L74)

Placement of individual representations. Their number-theoretic construction remains external.

<details>
<summary>Lean type</summary>

```lean
Catalytic.site_linear {I : Type} [Fintype I] [DecidableEq I] (d : I → Type) [(i : I) → Fintype (d i)]
  [(i : I) → DecidableEq (d i)] (i j : I) (A : Matrix (d i) (d i) ℂ) (B : Matrix (d j) (d j) ℂ) (v : (k : I) → d k → ℂ)
  (a b ζ : ℂ) (ea : A.mulVec (v i) = a • v i) (eb : B.mulVec (v j) = b • v j) (sa : A.conjTranspose = A)
  (sb : B.conjTranspose = B) (ra : (starRingEnd ℂ) a = a) (rb : (starRingEnd ℂ) b = b) :
  have T := Catalytic.place d i A + ζ • Catalytic.place d j B;
  T.mulVec (Catalytic.product d v) = (a + ζ * b) • Catalytic.product d v ∧
    T.conjTranspose.mulVec (Catalytic.product d v) = (starRingEnd ℂ) (a + ζ * b) • Catalytic.product d v
```

</details>

**6.1** · [`Deterministic.deterministic_entry`](../code/Denominator.lean#L47)

Prime-power denominator obstruction.

<details>
<summary>Lean type</summary>

```lean
Deterministic.deterministic_entry (D : Type) [CommRing D] [Algebra D ℂ] (R : Type) [CommRing R] [Algebra D R]
  [Algebra R ℂ] [IsScalarTower D R ℂ] [Module.Finite D R] {ι κ : Type} [Fintype ι] (c : ι → ℂ) (hc : c ≠ 0) (v : κ → ℂ)
  (h : Deterministic.ProductReturn R c v) (a : κ × κ) (p n : ℕ) (hp : Nat.Prime p) (hn : 0 < n)
  (locality : ∀ (z : D), ∃ k m, (algebraMap D ℂ) z * ↑p ^ k = ↑m) (entry : Deterministic.density v a = (↑n)⁻¹) :
  ∃ k, n = p ^ k
```

</details>

**6.1** · [`Deterministic.obstruction`](../code/ThreeSquares.lean#L34)

Rational three-square obstruction. Sufficiency and minimum size in general use additional results.

<details>
<summary>Lean type</summary>

```lean
Deterministic.obstruction (d : ℤ) (hd : d % 8 = 7) (x y z : ℚ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ ↑d
```

</details>
