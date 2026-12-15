import Mathlib

def wishpool_target_prop : Prop := (
∀ r : ℕ, ∃ k : ℕ, 0 < k ∧
  ∃ color : Sym2 (Fin (2 ^ k + 1)) → Fin k,
    ∀ (i : Fin k) (u : Fin (2 ^ k + 1))
      (w : (SimpleGraph.fromRel
        (fun a b : Fin (2 ^ k + 1) => color s(a, b) = i)).Walk u u),
      w.IsCycle → Odd w.length → r ≤ w.length
)
