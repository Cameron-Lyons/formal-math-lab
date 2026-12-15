# Equational Theories Project (finite magmas)

This directory holds machine-checked finite magma spectrum exclusions, explicit models, and structural obstructions for laws from the [Equational Theories Project](https://teorth.github.io/equational_theories/).

| Package | Law(s) and result | Build command | Main declaration(s) |
| --- | --- | --- | --- |
| [Shared order-10 SAT library](common/) | Shared 10-element magma renaming, CNF encoding, and cube-and-conquer LRAT tactic used by E670 and E677. | `lake build` | `Order10Sat.exists_normal_of`, `Order10Sat.unsat_of_cubes` |
| [Equation 670 at order 10](e670-order-10/) | Rules out 10-element models of `x = y ◇ (x ◇ ((x ◇ y) ◇ y))` (dual E2937). | `lake build` | `E670.no_model_of_order_ten` |
| [Equation 677 at orders 9 and 10](e677-e255-order-9/) | Every 9-element E677 magma satisfies E255, and no 10-element E677 magma exists. | `lake build` | `Nine.eq677_implies_eq255`, `Ten.no_model` |
| [Equation 1486 finite spectrum](e1486-order-15/) | Rules out orders 12, 14, 15 and exhibits kernel-checked models of orders 17 and 26 for `x = (y ◇ x) ◇ (x ◇ (z ◇ z))` (dual E2126). | `lake build` | `E1486.Simple.noTable`, `E1486.Order12.noTable`, `E1486.Order14.noTable`, `E1486.Order17.exists_table`, `E1486.Order26.exists_table` |
| [Equation 17260 partial results](e17260-partial-results/) | Structural `Subsingleton` obstructions and finite counting bounds for `x = (y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z)))` (dual E28740). | `lake exe cache get && lake build` | `Equation17260.subsingleton_of_surjective_square`, `Equation17260.affine_subsingleton` |

> **Resource note.** `e670-order-10`, `e677-e255-order-9`, and `e1486-order-15` replay large SAT/LRAT proofs via Lean's native evaluator. See each folder's README for runtimes and memory requirements.
