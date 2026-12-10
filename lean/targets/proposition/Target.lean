import Mathlib.Data.Nat.Digits.Div
import Mathlib.Order.Lattice.Nat

def wishpool_target_prop : Prop :=
  ∀ m : ℕ,
    let n := 9 * m + 5
    IsLeast {k : ℕ | 0 < k ∧ n ∣ (Nat.digits 10 k).sum ∧ n ∣ (Nat.digits 10 (k ^ 2)).sum}
      (2 * 10 ^ (2 * m + 1) - 1)
