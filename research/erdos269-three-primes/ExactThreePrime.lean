import ThreePrimeWord

open Finset

/-- Erdős's distinct-denominator series is irrational for every prime set of cardinality three. -/
theorem erdos269_distinct_three_primes :
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card = 3 →
      let a : ℕ → ℕ := Nat.nth (fun n : ℕ =>
        0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P)
      let prefixLcm : ℕ → ℕ := fun n => (Finset.range (n + 1)).lcm a
      Irrational (tsum (fun n : ℕ =>
        if n = 0 ∨ prefixLcm (n - 1) < prefixLcm n then
          (1 : ℝ) / (prefixLcm n : ℝ)
        else 0)) := by
  intro P primes three
  have nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  exact PrimeMerge.distinctSeries_irrational_of_separated_reversals primes nonempty
    (PrimeMerge.three_prime_word_has_reversals primes nonempty three)

#print axioms erdos269_distinct_three_primes
