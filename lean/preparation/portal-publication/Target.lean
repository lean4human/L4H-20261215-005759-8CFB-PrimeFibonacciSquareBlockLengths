import Mathlib

def fibBlock (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, Nat.fib (i + j) ^ 2

def hasBlock (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ k ∣ fibBlock i k

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, Nat.Prime p → hasBlock p
