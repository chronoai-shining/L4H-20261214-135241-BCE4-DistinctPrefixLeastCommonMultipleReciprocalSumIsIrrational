import LogPowerClocks

namespace PrimeMerge

noncomputable def clockPeriod (p : ℕ) : ℝ := Real.log (p : ℝ)

theorem clockPeriod_pos {p : ℕ} (hp : p.Prime) : 0 < clockPeriod p := by
  exact Real.log_pos (by exact_mod_cast hp.one_lt)

theorem log_power_value {p k : ℕ} :
    Real.log ((p^k : ℕ) : ℝ) = (k : ℝ)*clockPeriod p := by
  rw [Nat.cast_pow, Real.log_pow]
  rfl

theorem prime_label_of_power {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {p k j : ℕ} (hp : p ∈ P) (eq : p^k = event P (j+1)) :
    base primes hP j = p := by
  obtain ⟨m, hm, he⟩ := base_power primes hP j
  have primeBase := primes _ (base_mem primes hP j)
  have div : base primes hP j ∣ (base primes hP j)^m := dvd_pow_self _ hm.ne'
  rw [he, ← eq] at div
  exact (Nat.prime_dvd_prime_iff_eq primeBase (primes p hp)).mp (primeBase.dvd_of_dvd_pow div)

theorem baseIndex_for_power {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {p k : ℕ} (hp : p ∈ P) (hk : 0 < k) :
    ∃ j : ℕ, event P (j+1) = p^k ∧ base primes hP j = p := by
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := IsEvent P) (a := p^k) (Or.inr ⟨p,hp,k,hk,rfl⟩)
  change event P j = p^k at hj
  cases j with
  | zero =>
    rw [event_zero primes hP] at hj
    have h := one_lt_pow' (primes p hp).one_lt hk.ne'
    omega
  | succ j =>
    exact ⟨j,hj,prime_label_of_power primes hP hp hj.symm⟩

theorem event_log_label {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * clockPeriod (base primes hP n) = Real.log (event P (n+1) : ℝ) := by
  obtain ⟨k,hk,he⟩ := base_power primes hP n
  exact ⟨k,hk,he ▸ (log_power_value (p := base primes hP n) (k := k)).symm⟩

end PrimeMerge

#print axioms PrimeMerge.event_log_label
