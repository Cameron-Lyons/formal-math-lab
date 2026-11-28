/-!
# Finite surjectivity implies injectivity

Shared basic lemma for finite magma row permutations.
-/

namespace Order10Sat

/-- A surjection of `Fin n` onto itself is injective. -/
theorem injective_of_surjective {n : Nat} {f : Fin n → Fin n} (hs : ∀ b, ∃ a, f a = b)
    {a b : Fin n} (hab : f a = f b) : a = b := by
  apply Decidable.byContradiction
  intro hne
  -- otherwise the `n - 1` arguments other than `a` would take all `n` values
  have hsub : List.finRange n ⊆ ((List.finRange n).erase a).map f := by
    intro c _
    obtain ⟨x, rfl⟩ := hs c
    by_cases hx : x = a
    · rw [hx, hab]
      exact List.mem_map_of_mem ((List.mem_erase_of_ne (Ne.symm hne)).mpr (List.mem_finRange b))
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne hx).mpr (List.mem_finRange x))
  have hlen := (List.nodup_finRange n).length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_finRange a), List.length_finRange] at hlen
  have := a.pos
  omega

end Order10Sat
