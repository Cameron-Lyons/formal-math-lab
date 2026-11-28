import Order10Sat.Encoding
import E670.Normal

/-!
# The propositional formula for Equation 670
-/

namespace E670

export Order10Sat (Lit Cl var pos neg assign assign_var csat csat_neg csat_pos csat_nil
  csat_of_mem R cellClauses rowClauses chainUnits sideClauses sat_cellClauses sat_rowClauses
  sat_chainUnits sat_sideClauses toCNF sat_toCNF)

/-- With `a = x ◇ y`, `b = a ◇ y` and `c = x ◇ b` the law says `y ◇ c = x`. -/
def lawClauses : List Cl :=
  R.flatMap fun x => R.flatMap fun y => R.flatMap fun a => R.flatMap fun b => R.flatMap fun c =>
    [[neg x y a, neg a y b, neg x b c, pos y c x],
     [neg x y a, neg a y b, neg y c x, pos x b c],
     [neg x y a, neg x b c, neg y c x, pos a y b]]

/-- Clauses that hold in every ten-element model in normal form. -/
def formula : List Cl :=
  cellClauses ++ rowClauses ++ lawClauses ++ chainUnits ++ sideClauses

theorem sat_formula {op : Op} (law : Law op) (chain : ChainRow op)
    (side : op 0 0 = 0 → ∀ x, op x x = x) : ∀ c ∈ formula, csat (assign op) c = true := by
  intro cl hc
  simp only [formula, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact sat_cellClauses op cl hc
  · exact sat_rowClauses (left_surjective law) (left_injective law) cl hc
  · simp only [lawClauses, R, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
      List.mem_finRange, true_and, or_false] at hc
    obtain ⟨x, y, a, b, c, rfl | rfl | rfl⟩ := hc <;>
      simp only [csat_neg, csat_pos, csat_nil, or_false]
    · exact law_entry law
    · exact law_entry_cancel law
    · exact law_entry_cancel₂ law
  · exact sat_chainUnits chain cl hc
  · exact sat_sideClauses side cl hc

end E670
