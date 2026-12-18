import PrimeMergeBalance

namespace TwoLetterCantor

theorem irrational_of_two_prime_merge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (tail : ℕ → ℝ) (base : ℕ → ℕ)
    (hbase : ∀ n, base n = p ∨ base n = q)
    (hcountP : ∀ n, p^(prefixCount p base n) ≤ q^(prefixCount q base n + 1))
    (hcountQ : ∀ n, q^(prefixCount q base n) ≤ p^(prefixCount p base n + 1))
    (htail : ∀ n, 1/((q : ℝ)-1) ≤ tail n ∧ tail n ≤ 1/((p : ℝ)-1))
    (hrec : ∀ n, tail (n+1) = (base n : ℝ) * tail n - 1) :
    Irrational (tail 0) := by
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlog (n : ℕ) : |(prefixCount p base n : ℝ)*Real.log p -
      (prefixCount q base n : ℝ)*Real.log q| ≤ max (Real.log p) (Real.log q) := by
    have ha : (p : ℝ)^(prefixCount p base n) ≤ (q : ℝ)^(prefixCount q base n+1) := by
      exact_mod_cast hcountP n
    have hb : (q : ℝ)^(prefixCount q base n) ≤ (p : ℝ)^(prefixCount p base n+1) := by
      exact_mod_cast hcountQ n
    have H := Real.log_le_log (pow_pos (by linarith : 0 < (p : ℝ)) _) ha
    have K := Real.log_le_log (pow_pos (by linarith : 0 < (q : ℝ)) _) hb
    simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at H K
    rw [abs_le]
    exact ⟨by linarith only [K, le_max_left (Real.log p) (Real.log q)],
      by linarith only [H, le_max_right (Real.log p) (Real.log q)]⟩
  have hnonperiodic := balanced_prime_word_not_periodic hp hq hpq.ne base hbase _ hlog
  rintro ⟨first,hfirst⟩
  exact hnonperiodic (periodic_of_rational_initial hp.two_le hpq tail base first
    hfirst.symm hbase htail hrec)

end TwoLetterCantor

#print axioms TwoLetterCantor.irrational_of_two_prime_merge
