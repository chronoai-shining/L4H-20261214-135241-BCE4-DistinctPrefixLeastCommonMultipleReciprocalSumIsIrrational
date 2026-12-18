import DistinctSeries

open Finset

private theorem predicate_pair (p q : ℕ) :
    (fun n : ℕ => 0 < n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ∈ ({p,q} : Finset ℕ)) =
      TwoLetterCantor.Smooth p q := by
  funext n
  simp [TwoLetterCantor.Smooth]

/-- Erdős's distinct-denominator series is irrational for every prime set of cardinality two. -/
theorem erdos269_distinct_two_primes :
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card = 2 →
      let a : ℕ → ℕ := Nat.nth (fun n : ℕ =>
        0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P)
      let prefixLcm : ℕ → ℕ := fun n => (Finset.range (n + 1)).lcm a
      Irrational (tsum (fun n : ℕ =>
        if n = 0 ∨ prefixLcm (n - 1) < prefixLcm n then
          (1 : ℝ) / (prefixLcm n : ℝ)
        else 0)) := by
  intro P hP hc
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
  have prove_pair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p < q) :
      let a : ℕ → ℕ := Nat.nth (fun n : ℕ =>
        0 < n ∧ ∀ r : ℕ, Nat.Prime r → r ∣ n → r ∈ ({p,q} : Finset ℕ))
      let lcm : ℕ → ℕ := fun n => (Finset.range (n + 1)).lcm a
      Irrational (∑' n : ℕ, if n = 0 ∨ lcm (n-1) < lcm n then
        (1 : ℝ) / (lcm n : ℝ) else 0) := by
    rw [predicate_pair]
    exact TwoLetterCantor.distinctSeries_irrational_of_two_primes hp hq h
  have hp := hP p (by simp)
  have hq := hP q (by simp)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact prove_pair p q hp hq h
  · have hs : ({q,p} : Finset ℕ) = {p,q} := by ext r; simp [or_comm]
    simpa only [hs] using prove_pair q p hq hp h

#print axioms erdos269_distinct_two_primes
