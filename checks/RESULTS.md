# From the papers to the Lean statements

The six tables give the PDF page and TeX source of each of the 41 numbered results. Each row links a group of queries to the types and definitions that Lean 4.29.1 prints. A row can require several declarations. The models, quantifiers and hypotheses matter even where a declaration has no extra axiom dependencies.

## Geometric hypotheses for Papers 1 and 2

The queries below start from planar systems. The numbered tables also give the intermediate versions used in the proofs. The two product bounds use a nonempty family of ordinary systems and, for fidelity, the positive-cosine inequality. The extra code formula is used in the sharper shear estimates. The repository does not construct ordinary systems or prove these external laws.

| Subject | Query | Printed output |
| --- | --- | --- |
| Hypotheses and conventions | [L8–14](geometry/PaperStatements.lean#L8-L14) | [L1–97](geometry/statements.txt#L1-L97) |
| Derivation of the finite rules | [L17–21](geometry/PaperStatements.lean#L17-L21) | [L98–113](geometry/statements.txt#L98-L113) |
| Paper 1 | [L24–31](geometry/PaperStatements.lean#L24-L31) | [L114–151](geometry/statements.txt#L114-L151) |
| Paper 2 | [L34–35](geometry/PaperStatements.lean#L34-L35) | [L152–177](geometry/statements.txt#L152-L177) |

## 1. Odd prime dimension

[PDF](../papers/01-odd-prime.pdf) · [Definitions, assumptions and proof files](prime-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Products of pure blocks | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L47) | [L13](PaperStatements.lean#L13) | [L1–14](statements.txt#L1-L14) |
| Theorem 1.2 | Cubic phase | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L81) | [L15–19](PaperStatements.lean#L15-L19) | [L15–29](statements.txt#L15-L29) |
| Theorem 1.3 | Exact concentration | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L97) | [L21–22](PaperStatements.lean#L21-L22) | [L30–43](statements.txt#L30-L43) |
| Corollary 1.4 | Exact products | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L109) | [L24–25](PaperStatements.lean#L24-L25) | [L44–51](statements.txt#L44-L51) |
| Lemma 2.1 | Shear price | [4](../papers/01-odd-prime.pdf#page=4) | [TeX](../manuscripts/prime/body.tex#L235) | [L27–28](PaperStatements.lean#L27-L28) | [L52–57](statements.txt#L52-L57) |
| Proposition 3.1 | Rate criterion | [5](../papers/01-odd-prime.pdf#page=5) | [TeX](../manuscripts/prime/body.tex#L266) | [L30–31](PaperStatements.lean#L30-L31) | [L58–69](statements.txt#L58-L69) |
| Lemma 3.2 | Grouping supports | [6](../papers/01-odd-prime.pdf#page=6) | [TeX](../manuscripts/prime/body.tex#L321) | [L33](PaperStatements.lean#L33) | [L70–78](statements.txt#L70-L78) |
| Lemma 3.3 | Discarded terms | [7](../papers/01-odd-prime.pdf#page=7) | [TeX](../manuscripts/prime/body.tex#L336) | [L35–36](PaperStatements.lean#L35-L36) | [L79–112](statements.txt#L79-L112) |
| Theorem 4.1 | Uniform cubic-state exponents | [9](../papers/01-odd-prime.pdf#page=9) | [TeX](../manuscripts/prime/body.tex#L416) | [L38–40](PaperStatements.lean#L38-L40) | [L113–127](statements.txt#L113-L127) |
| Lemma 4.2 | Mean squared action | [9](../papers/01-odd-prime.pdf#page=9) | [TeX](../manuscripts/prime/body.tex#L457) | [L42](PaperStatements.lean#L42) | [L128–129](statements.txt#L128-L129) |
| Corollary 4.3 | A common approximate exponent | [12](../papers/01-odd-prime.pdf#page=12) | [TeX](../manuscripts/prime/body.tex#L550) | [L44](PaperStatements.lean#L44) | [L130–133](statements.txt#L130-L133) |
| Lemma 5.1 | Reduction to one qudit | [13](../papers/01-odd-prime.pdf#page=13) | [TeX](../manuscripts/prime/body.tex#L580) | [L46–48](PaperStatements.lean#L46-L48) | [L134–140](statements.txt#L134-L140) |
| Lemma 5.2 | Removing a point with p copies | [13](../papers/01-odd-prime.pdf#page=13) | [TeX](../manuscripts/prime/body.tex#L593) | [L50–51](PaperStatements.lean#L50-L51) | [L141–147](statements.txt#L141-L147) |
| Lemma 6.1 | Fourth moment and distance to stabilizers | [16](../papers/01-odd-prime.pdf#page=16) | [TeX](../manuscripts/prime/body.tex#L679) | [L53–54](PaperStatements.lean#L53-L54) | [L148–151](statements.txt#L148-L151) |
| Lemma 6.2 | Compression by Pauli measurements | [16](../papers/01-odd-prime.pdf#page=16) | [TeX](../manuscripts/prime/body.tex#L691) | [L56](PaperStatements.lean#L56) | [L152–160](statements.txt#L152-L160) |
| Corollary 6.3 | Approximate rank of Strange products | [18](../papers/01-odd-prime.pdf#page=18) | [TeX](../manuscripts/prime/body.tex#L813) | [L58](PaperStatements.lean#L58) | [L161–163](statements.txt#L161-L163) |

The following queries also derive the two physical constructions in the schedule model used in Papers 3 and 4. They use no planar assumptions.

| Result | Query | Printed output |
| --- | --- | --- |
| Theorem 1.3 | [L5–8](circuits/PaperStatements.lean#L5-L8) | [L1–27](circuits/statements.txt#L1-L27) |
| Lemma 6.2 | [L11–15](circuits/PaperStatements.lean#L11-L15) | [L28–54](circuits/statements.txt#L28-L54) |

## 2. Finite abelian systems

[PDF](../papers/02-composite.pdf) · [Definitions, assumptions and proof files](composite-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | One copy | [1](../papers/02-composite.pdf#page=1) | [TeX](../manuscripts/composite/body.tex#L29) | [L62–65](PaperStatements.lean#L62-L65) | [L164–177](statements.txt#L164-L177) |
| Theorem 5.1 | Uniform conversion | [6](../papers/02-composite.pdf#page=6) | [TeX](../manuscripts/composite/body.tex#L304) | [L67–70](PaperStatements.lean#L67-L70) | [L178–192](statements.txt#L178-L192) |
| Lemma 5.2 | Repeating complete records | [6](../papers/02-composite.pdf#page=6) | [TeX](../manuscripts/composite/body.tex#L315) | [L72–73](PaperStatements.lean#L72-L73) | [L193–204](statements.txt#L193-L204) |
| Lemma 5.3 | One random measurement | [7](../papers/02-composite.pdf#page=7) | [TeX](../manuscripts/composite/body.tex#L367) | [L75–78](PaperStatements.lean#L75-L78) | [L205–226](statements.txt#L205-L226) |
| Lemma 6.1 | A large sector | [9](../papers/02-composite.pdf#page=9) | [TeX](../manuscripts/composite/body.tex#L423) | [L80–81](PaperStatements.lean#L80-L81) | [L227–243](statements.txt#L227-L243) |
| Theorem 7.1 | Exact products in all fixed dimensions | [11](../papers/02-composite.pdf#page=11) | [TeX](../manuscripts/composite/body.tex#L565) | [L83–91](PaperStatements.lean#L83-L91) | [L244–270](statements.txt#L244-L270) |
| Theorem 7.2 | Approximate products | [11](../papers/02-composite.pdf#page=11) | [TeX](../manuscripts/composite/body.tex#L576) | [L93–100](PaperStatements.lean#L93-L100) | [L271–312](statements.txt#L271-L312) |

## 3. Strange states

[PDF](../papers/03-strange.pdf) · [Definitions, assumptions and proof files](strange-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Attainable orbits and optimal probabilities | [2](../papers/03-strange.pdf#page=2) | [TeX](../manuscripts/strange/body.tex#L61) | [L104–118](PaperStatements.lean#L104-L118) | [L313–389](statements.txt#L313-L389) |
| Lemma 5.1 | Classification up to conjugation | [8](../papers/03-strange.pdf#page=8) | [TeX](../manuscripts/strange/body.tex#L452) | [L124–132](PaperStatements.lean#L124-L132) | [L408–423](statements.txt#L408-L423) |

Additional queries treat the prescribed first direction and its outcomes ([L390–407](statements.txt#L390-L407)) and the infinite order, injection, powers and density of the gate in Section 7 ([L424–441](statements.txt#L424-L441)). The value 7/32 is a construction for this gate. Its optimality is open here.

## 4. Seven identical qubits

[PDF](../papers/04-seven-ccz.pdf) · [Definitions, assumptions and proof files](seven-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Fixed and adaptive success probabilities | [1](../papers/04-seven-ccz.pdf#page=1) | [TeX](../manuscripts/seven/body.tex#L40) | [L141–161](PaperStatements.lean#L141-L161) | [L442–509](statements.txt#L442-L509) |
| Theorem 1.2 | Prescribed first Pauli measurement | [2](../papers/04-seven-ccz.pdf#page=2) | [TeX](../manuscripts/seven/body.tex#L66) | [L163–172](PaperStatements.lean#L163-L172) | [L510–557](statements.txt#L510-L557) |

## 5. Heralded conversion

[PDF](../papers/05-field.pdf) · [Definitions, assumptions and proof files](field-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Conversion tests and catalyst return | [2](../papers/05-field.pdf#page=2) | [TeX](../manuscripts/field/body.tex#L51) | [L176–185](PaperStatements.lean#L176-L185) | [L558–600](statements.txt#L558-L600) |
| Lemma 2.1 | Field of a branch | [2](../papers/05-field.pdf#page=2) | [TeX](../manuscripts/field/body.tex#L119) | [L187–190](PaperStatements.lean#L187-L190) | [L601–614](statements.txt#L601-L614) |
| Lemma 2.2 | A supply of multiplication gates | [3](../papers/05-field.pdf#page=3) | [TeX](../manuscripts/field/body.tex#L137) | [L192–196](PaperStatements.lean#L192-L196) | [L615–625](statements.txt#L615-L625) |
| Lemma 2.3 | Projective synthesis | [3](../papers/05-field.pdf#page=3) | [TeX](../manuscripts/field/body.tex#L184) | [L198–201](PaperStatements.lean#L198-L201) | [L626–639](statements.txt#L626-L639) |
| Theorem 3.1 | Postselected conversion | [4](../papers/05-field.pdf#page=4) | [TeX](../manuscripts/field/body.tex#L220) | [L203](PaperStatements.lean#L203) | [L640–647](statements.txt#L640-L647) |
| Theorem 4.1 | Specified catalyst | [5](../papers/05-field.pdf#page=5) | [TeX](../manuscripts/field/body.tex#L252) | [L205–211](PaperStatements.lean#L205-L211) | [L648–675](statements.txt#L648-L675) |
| Lemma 4.2 | Polynomial squares | [6](../papers/05-field.pdf#page=6) | [TeX](../manuscripts/field/body.tex#L292) | [L213](PaperStatements.lean#L213) | [L676–678](statements.txt#L676-L678) |

The [supplementary queries](PaperStatements.lean#L215) for Sections 5–7 cover all-prime synthesis, the choice of a catalyst, and the qubit examples. See [L679–735](statements.txt#L679-L735).

## 6. Deterministic synthesis

[PDF](../papers/06-deterministic.pdf) · [Definitions, assumptions and proof files](deterministic-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Deterministic states and isometric channels | [2](../papers/06-deterministic.pdf#page=2) | [TeX](../manuscripts/deterministic/body.tex#L54) | [L235–244](PaperStatements.lean#L235-L244) | [L736–781](statements.txt#L736-L781) |
| Lemma 3.1 | Positive definite Gram matrices | [3](../papers/06-deterministic.pdf#page=3) | [TeX](../manuscripts/deterministic/body.tex#L148) | [L246](PaperStatements.lean#L246) | [L782–783](statements.txt#L782-L783) |
| Lemma 3.2 | Hermitian squares | [3](../papers/06-deterministic.pdf#page=3) | [TeX](../manuscripts/deterministic/body.tex#L159) | [L248–249](PaperStatements.lean#L248-L249) | [L784–791](statements.txt#L784-L791) |
| Proposition 4.1 | Isometric extension over R | [4](../papers/06-deterministic.pdf#page=4) | [TeX](../manuscripts/deterministic/body.tex#L195) | [L251–255](PaperStatements.lean#L251-L255) | [L792–808](statements.txt#L792-L808) |
| Lemma 5.1 | Simultaneous normal matrices | [5](../papers/06-deterministic.pdf#page=5) | [TeX](../manuscripts/deterministic/body.tex#L271) | [L257–260](PaperStatements.lean#L257-L260) | [L809–818](statements.txt#L809-L818) |
| Proposition 5.2 | Catalytic implementation of admissible isometries | [6](../papers/06-deterministic.pdf#page=6) | [TeX](../manuscripts/deterministic/body.tex#L327) | [L262–265](PaperStatements.lean#L262-L265) | [L819–835](statements.txt#L819-L835) |
| Corollary 6.1 | Quadratic qubit targets | [7](../papers/06-deterministic.pdf#page=7) | [TeX](../manuscripts/deterministic/body.tex#L381) | [L267–275](PaperStatements.lean#L267-L275) | [L836–854](statements.txt#L836-L854) |

[Import membership and source hashes](paper-modules.csv) · [Joint audit script](../formal/script/parallel_audit.py) · [Reproduction instructions](../REPRODUCE.md)
