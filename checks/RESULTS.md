# From the papers to the Lean statements

These links locate the 25 numbered results in the first three papers. The page column refers to the distributed PDFs. The TeX link opens the numbered statement, the query link names its Lean declarations and the output link shows the types and definitions printed by Lean 4.29.1. Section references in the last paragraph are additional checks.

Review the model and each quantified premise before using a bound. In particular, the first paper uses geometric inputs for the rank estimates and the second paper uses the corresponding prime estimates for its rank applications. The third paper has a different objective and needs neither input.

## Odd primes

[PDF](../papers/01-odd-prime.pdf) · [Definitions, assumptions and proof files](prime-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Products of pure blocks | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L44) | [L10](PaperStatements.lean#L10) | [L1–14](statements.txt#L1-L14) |
| Theorem 1.2 | Cubic phase | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L78) | [L12–16](PaperStatements.lean#L12-L16) | [L15–29](statements.txt#L15-L29) |
| Theorem 1.3 | Exact concentration | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L94) | [L18–19](PaperStatements.lean#L18-L19) | [L30–43](statements.txt#L30-L43) |
| Corollary 1.4 | Exact products | [2](../papers/01-odd-prime.pdf#page=2) | [TeX](../manuscripts/prime/body.tex#L106) | [L21–22](PaperStatements.lean#L21-L22) | [L44–51](statements.txt#L44-L51) |
| Lemma 2.1 | Shear price | [4](../papers/01-odd-prime.pdf#page=4) | [TeX](../manuscripts/prime/body.tex#L229) | [L24–25](PaperStatements.lean#L24-L25) | [L52–57](statements.txt#L52-L57) |
| Proposition 3.1 | Rate criterion | [5](../papers/01-odd-prime.pdf#page=5) | [TeX](../manuscripts/prime/body.tex#L260) | [L27–28](PaperStatements.lean#L27-L28) | [L58–69](statements.txt#L58-L69) |
| Lemma 3.2 | Grouping supports | [6](../papers/01-odd-prime.pdf#page=6) | [TeX](../manuscripts/prime/body.tex#L315) | [L30](PaperStatements.lean#L30) | [L70–78](statements.txt#L70-L78) |
| Lemma 3.3 | Discarded terms | [7](../papers/01-odd-prime.pdf#page=7) | [TeX](../manuscripts/prime/body.tex#L330) | [L32–33](PaperStatements.lean#L32-L33) | [L79–112](statements.txt#L79-L112) |
| Theorem 4.1 | Uniform cubic-state exponents | [9](../papers/01-odd-prime.pdf#page=9) | [TeX](../manuscripts/prime/body.tex#L410) | [L35–37](PaperStatements.lean#L35-L37) | [L113–127](statements.txt#L113-L127) |
| Lemma 4.2 | Mean squared action | [9](../papers/01-odd-prime.pdf#page=9) | [TeX](../manuscripts/prime/body.tex#L451) | [L39](PaperStatements.lean#L39) | [L128–129](statements.txt#L128-L129) |
| Corollary 4.3 | A common approximate exponent | [12](../papers/01-odd-prime.pdf#page=12) | [TeX](../manuscripts/prime/body.tex#L544) | [L41](PaperStatements.lean#L41) | [L130–133](statements.txt#L130-L133) |
| Lemma 5.1 | Reduction to one qudit | [13](../papers/01-odd-prime.pdf#page=13) | [TeX](../manuscripts/prime/body.tex#L574) | [L43–45](PaperStatements.lean#L43-L45) | [L134–140](statements.txt#L134-L140) |
| Lemma 5.2 | Removing a point with p copies | [13](../papers/01-odd-prime.pdf#page=13) | [TeX](../manuscripts/prime/body.tex#L587) | [L47–48](PaperStatements.lean#L47-L48) | [L141–147](statements.txt#L141-L147) |
| Lemma 6.1 | Fourth moment and distance to stabilizers | [16](../papers/01-odd-prime.pdf#page=16) | [TeX](../manuscripts/prime/body.tex#L673) | [L50–51](PaperStatements.lean#L50-L51) | [L148–151](statements.txt#L148-L151) |
| Lemma 6.2 | Compression by Pauli measurements | [16](../papers/01-odd-prime.pdf#page=16) | [TeX](../manuscripts/prime/body.tex#L685) | [L53](PaperStatements.lean#L53) | [L152–160](statements.txt#L152-L160) |
| Corollary 6.3 | Approximate rank of Strange products | [18](../papers/01-odd-prime.pdf#page=18) | [TeX](../manuscripts/prime/body.tex#L807) | [L55](PaperStatements.lean#L55) | [L161–163](statements.txt#L161-L163) |

## Finite abelian systems

[PDF](../papers/02-composite.pdf) · [Definitions, assumptions and proof files](composite-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | One copy | [1](../papers/02-composite.pdf#page=1) | [TeX](../manuscripts/composite/body.tex#L29) | [L59–62](PaperStatements.lean#L59-L62) | [L164–177](statements.txt#L164-L177) |
| Theorem 5.1 | Uniform conversion | [6](../papers/02-composite.pdf#page=6) | [TeX](../manuscripts/composite/body.tex#L301) | [L64–67](PaperStatements.lean#L64-L67) | [L178–192](statements.txt#L178-L192) |
| Lemma 5.2 | Repeating complete records | [6](../papers/02-composite.pdf#page=6) | [TeX](../manuscripts/composite/body.tex#L312) | [L69–70](PaperStatements.lean#L69-L70) | [L193–204](statements.txt#L193-L204) |
| Lemma 5.3 | One random measurement | [7](../papers/02-composite.pdf#page=7) | [TeX](../manuscripts/composite/body.tex#L364) | [L72–75](PaperStatements.lean#L72-L75) | [L205–226](statements.txt#L205-L226) |
| Lemma 6.1 | A large sector | [9](../papers/02-composite.pdf#page=9) | [TeX](../manuscripts/composite/body.tex#L420) | [L77–78](PaperStatements.lean#L77-L78) | [L227–243](statements.txt#L227-L243) |
| Theorem 7.1 | Exact products in all fixed dimensions | [11](../papers/02-composite.pdf#page=11) | [TeX](../manuscripts/composite/body.tex#L561) | [L80–83](PaperStatements.lean#L80-L83) | [L244–255](statements.txt#L244-L255) |
| Theorem 7.2 | Approximate products | [11](../papers/02-composite.pdf#page=11) | [TeX](../manuscripts/composite/body.tex#L572) | [L85–89](PaperStatements.lean#L85-L89) | [L256–290](statements.txt#L256-L290) |

## Strange states

[PDF](../papers/03-strange.pdf) · [Definitions, assumptions and proof files](strange-lean.md)

| Result | Subject | Page | Source | Query | Printed output |
| --- | --- | ---: | --- | --- | --- |
| Theorem 1.1 | Attainable orbits and optimal probabilities | [2](../papers/03-strange.pdf#page=2) | [TeX](../manuscripts/strange/body.tex#L61) | [L93–107](PaperStatements.lean#L93-L107) | [L291–367](statements.txt#L291-L367) |
| Lemma 5.1 | Classification up to conjugation | [8](../papers/03-strange.pdf#page=8) | [TeX](../manuscripts/strange/body.tex#L452) | [L113–121](PaperStatements.lean#L113-L121) | [L386–401](statements.txt#L386-L401) |

For Paper 3 the remaining queries cover [a prescribed first direction and its outcomes](statements.txt#L368-L385) and [infinite order, injection, powers and density](statements.txt#L402-L419). The latter group contains a gate construction with success probability 7/32. It does not certify a maximum for that gate.

[Import membership and source hashes](paper-modules.csv) · [Joint audit script](../formal/script/parallel_audit.py)
