# Route deviations

Each row is a proof step where the Lean route differs from the printed proof of Armstrong–Kuusi–Mourrat because the
printed step has an error. The proof's docstring begins `ROUTE DEVIATION (erratum <id>):` and the CORRESPONDENCE row says
"route deviation, erratum <id>".

| result | Lean file | book step (AKM lines) | Lean route | kind | ruling / erratum id | status |
|---|---|---|---|---|---|---|
| Theorem 7.16, (7.58)-(7.60) | `QuantitativeStochasticHomogenization/Ch07/Sec03/Theorem716.lean` (`exists_maximal_le_t716`) | "Combining these, we therefore obtain" (7.58) and (7.59), then (7.60) (18614–18650): needs `‖F^ε‖²_{L²(U)} ≲ ‖ζ_{εX} ∗ 1_U\|F^ε\|²‖_{L^{p/2}(U)}` and `‖∇T^ε‖²_{L²(U)} + ‖ζ_{εX} ∗ 1_U\|∇T^ε\|²‖ ≲ ‖M_{εX}\|∇T^ε\|²‖_{L^{p/2}(U)}`, both failing for `εX ≫ diam U` | (7.58'), (7.59'), (7.60') in the printed grouping with the energy terms `‖F‖²_{L̲²(U)}`, `‖∇T‖²_{L̲²(U)}` kept; (7.59') for `∇v^ε = ∇(v^ε − T_ε) + DT` via `ζ_ρ ∗ f ≤ C M_ρ f`; (7.60') by `∇(u^ε − w^ε) = ∇z^ε − ∇v^ε`; then all terms to the scale `ε` (`exists_scaleComparison_of_isLipschitzDomain`), Proposition 7.17 and Lemma 7.18 as printed | erratum | 7.16-(7.58)-(7.59) (approved, lc-coord, 8 Dec 21:03Z) | done |
