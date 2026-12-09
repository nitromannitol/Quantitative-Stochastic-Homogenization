# Route deviations

This file lists every Lean route that differs from the printed proof of the book (Armstrong-Kuusi-Mourrat), with the
book step, the Lean route, the ruling or erratum that covers it and its status. Book lines are those of the text
extraction of AKM. Paths are relative to `QuantitativeStochasticHomogenization/`.

| result | Lean file | book step (AKM lines) | Lean route | kind | ruling / erratum id | status |
|---|---|---|---|---|---|---|
| Theorem 8.12 | `Ch08/Sec04/Statements.lean` (`theorem_8_12_statement`, `parabolicStatementI`–`III`) | the constants `C(k, d, Λ)` of `(i)_k`, `(iii)_k` (AKM 19793, 19800); the printed proof is that of Theorem 3.8 with cylinders for balls (AKM 19812-19814), which takes the constants from `r₀ := H ∨ X_s` (3.43) and the prefactor `H^{d/2}`, `H = H(s, k, d, Λ)` (AKM 5974-5984) | the constants are chosen after `s`: `C(k, s, d, Λ)` | erratum | qa-145 (E-T38c-enlarge, lc-coord 2026-12-08; for Theorem 8.12, lc-coord 2026-12-08) | marked |
