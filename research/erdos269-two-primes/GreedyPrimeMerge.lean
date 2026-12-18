import GeometricTails

namespace TwoLetterCantor

def advance (p q : ℕ) (position : ℕ × ℕ) : ℕ × ℕ :=
  if p^(position.1+1) ≤ q^(position.2+1) then (position.1+1, position.2)
  else (position.1, position.2+1)

def positions (p q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => advance p q (positions p q n)

def nextPrime (p q n : ℕ) : ℕ :=
  let pos := positions p q n
  if p^(pos.1+1) ≤ q^(pos.2+1) then p else q

private theorem counts_eq_positions (p q : ℕ) (hpq : p < q) (n : ℕ) :
    (prefixCount p (nextPrime p q) n, prefixCount q (nextPrime p q) n) =
      positions p q n := by
  induction n with
  | zero => simp [prefixCount,positions]
  | succ n ih =>
    have he := congrArg Prod.fst ih
    have hf := congrArg Prod.snd ih
    change prefixCount p (nextPrime p q) n = (positions p q n).1 at he
    change prefixCount q (nextPrime p q) n = (positions p q n).2 at hf
    unfold positions
    rw [show prefixCount p (nextPrime p q) (n+1) =
      prefixCount p (nextPrime p q) n + (if nextPrime p q n=p then 1 else 0) by
        simp only [prefixCount, Finset.sum_range_succ]]
    rw [show prefixCount q (nextPrime p q) (n+1) =
      prefixCount q (nextPrime p q) n + (if nextPrime p q n=q then 1 else 0) by
        simp only [prefixCount, Finset.sum_range_succ]]
    rw [he,hf]
    by_cases h : p^((positions p q n).1+1) ≤ q^((positions p q n).2+1)
    · simp [advance, nextPrime, h, hpq.ne]
    · simp [advance, nextPrime, h, hpq.ne.symm]

private theorem balance (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (n : ℕ) :
    p^(positions p q n).1 ≤ q^((positions p q n).2+1) ∧
      q^(positions p q n).2 ≤ p^((positions p q n).1+1) := by
  induction n with
  | zero => simpa [positions] using And.intro hq hp
  | succ n ih =>
    rw [positions]
    unfold advance
    by_cases h : p^((positions p q n).1+1) ≤ q^((positions p q n).2+1)
    · rw [ite_eq_left h]
      exact ⟨h, ih.2.trans (Nat.pow_le_pow_right hp (Nat.le_succ _))⟩
    · rw [ite_eq_right h]
      exact ⟨ih.1.trans (Nat.pow_le_pow_right hq (Nat.le_succ _)), (Nat.lt_of_not_ge h).le⟩

/-- The reciprocal-product series for the increasing merge of the powers of two primes is irrational. -/
theorem irrational_greedy_prime_merge (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Irrational (geometricTail (nextPrime p q) 0) := by
  apply irrational_two_prime_reciprocal_products hp hq hpq
  · intro n
    by_cases h : p^((positions p q n).1+1) ≤ q^((positions p q n).2+1)
    · simp [nextPrime, h]
    · simp [nextPrime, h]
  · intro n
    have he := counts_eq_positions p q hpq n
    exact (by simpa only [← he] using (balance p q hp.one_le hq.one_le n).1)
  · intro n
    have he := counts_eq_positions p q hpq n
    exact (by simpa only [← he] using (balance p q hp.one_le hq.one_le n).2)

end TwoLetterCantor

#print axioms TwoLetterCantor.irrational_greedy_prime_merge
