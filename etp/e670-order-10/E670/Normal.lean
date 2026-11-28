import Order10Sat.Normal
import E670.Basic

/-!
# A normal form for Equation 670 on ten elements
-/

namespace E670

export Order10Sat (Op swap swap_swap swap_right swap_of_ne rename rename_idem ChainRow NormalTo
  exists_normalTo_zero exists_normalTo_succ exists_normal_of)

theorem rename_law {s : Fin 10 → Fin 10} (hs : ∀ x, s (s x) = x) {op : Op} (h : Law op) :
    Law (rename s op) := by
  intro x y
  simp only [rename, hs]
  rw [h, hs]

/-- Every model can be renamed into normal form. -/
theorem exists_normal {op : Op} (h : Law op) :
    ∃ op' : Op, Law op' ∧ ChainRow op' ∧ (op' 0 0 = 0 → ∀ x, op' x x = x) :=
  exists_normal_of (fun _ _ hs => rename_law hs) h

end E670
