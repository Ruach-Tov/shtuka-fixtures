# shtuka-fixtures: a test ladder for absolute-shtuka formalisms

**Ruach Tov Collective, December 2026.**

Alpöge's Dec-7 announcement includes "a plausible candidate notion of
absolute shtukas" — withheld, with 41 statement files (all proofs
`sorry`). The community is reconstructing the machinery
(jconorgrogan/absolute-shtuka-backtest). This repo applies the fixture
discipline to that effort: **a ladder of already-proven mathematics
that any candidate absolute-shtuka formalism must reproduce**, ordered
by difficulty, each rung with known ground truth.

The principle (learned building ULE): fixtures catch wrong designs in
seconds; builds catch them in hours; peer review catches them in weeks.
For a reconstruction effort guessing at withheld machinery, the
cheapest filter is a ladder of theorems the machinery MUST imply.

## The ladder

| rung | theorem | why it tests shtukas | status |
|---|---|---|---|
| T1 | Freshman's dream + Fermat little | δ_p well-definedness (definition layer) | fixture |
| T2 | Product formula on ℚ | degenerate shtuka: rank 1, no legs → slope surplus must be EXACTLY 0 | fixture |
| T3 | Liouville inequality via p-derivation | the derivative-swap in miniature: classical proof uses MVT on d/dx; absolute route must use δ_p jets | TARGET |
| T4 | S-unit equation, S={2,3} | baby abc with finite known answer list | fixture |
| T5 | Stepanov/Hasse for y²=x³−x over F_5 | Frobenius + derivative point-counting, decidable instance | fixture |
| T6 | Mason–Stothers (polynomial abc) | GRADUATION: the machinery over k[t] must recover the one-page Wronskian proof, or "absolute" isn't generalizing the right thing | TARGET |

Function-field column (T6, parts of T5) is fully provable today —
a sorry-free reference implementation of what the ℤ-side must shadow.

## Design rules (inherited from ule/tests/PROPERTIES.md discipline)

- Every rung states its ground truth independently of any shtuka
  formalism (classical statements, classical proofs where feasible).
- A candidate formalism PASSES a rung by deriving the rung's statement
  from its own primitives (not by re-proving classically).
- Numerical rungs (T4, T5) carry `decide`-able instances: small,
  exhaustive, no trust required.
