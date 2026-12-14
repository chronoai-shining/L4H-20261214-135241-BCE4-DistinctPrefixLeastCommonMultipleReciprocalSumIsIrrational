import Mathlib

def wishpool_target_prop : Prop := (
∀ (P : Finset ℕ),
  (∀ p ∈ P, Nat.Prime p) → 2 ≤ P.card →
  let a : ℕ → ℕ := Nat.nth (fun n : ℕ =>
    0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P)
  let prefixLcm : ℕ → ℕ := fun n => (Finset.range (n + 1)).lcm a
  Irrational (tsum (fun n : ℕ =>
    if n = 0 ∨ prefixLcm (n - 1) < prefixLcm n then
      (1 : ℝ) / (prefixLcm n : ℝ)
    else 0))
)
