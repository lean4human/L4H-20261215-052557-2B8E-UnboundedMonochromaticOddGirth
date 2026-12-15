import Mathlib

def wishpool_target_prop : Prop := (
∀ r : ℕ, ∃ k : ℕ, 0 < k ∧
  ∃ color : Sym2 (Fin (2 ^ k + 1)) → Fin k,
    ∀ (i : Fin k) (length : ℕ),
      length ∈ (SimpleGraph.fromRel
          (fun u v : Fin (2 ^ k + 1) => color s(u, v) = i)).oddCycleLengths →
      r ≤ length
)
