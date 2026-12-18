import GeneralSeries
import SimultaneousReturn

namespace PrimeMerge

private theorem natural_log_powers_separate {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hm : 0 < m)
    (h : (m : ℝ) * Real.log p = (n : ℝ) * Real.log q) : False := by
  have he := congrArg Real.exp h
  have ppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ppos, Real.exp_log qpos] at he
  have he' : p^m = q^n := by exact_mod_cast he
  have hd : p ∣ q^n := he' ▸ dvd_pow_self _ hm.ne'
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

theorem integer_log_powers_separate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m n : ℤ} (h : (m : ℝ) * Real.log p = (n : ℝ) * Real.log q) : m = 0 ∧ n = 0 := by
  have lp := Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p : ℝ))
  have lq := Real.log_pos (by exact_mod_cast hq.one_lt : 1 < (q : ℝ))
  have never_pos {a b : ℤ} (ha : 0 < a)
      (he : (a : ℝ) * Real.log p = (b : ℝ) * Real.log q) : False := by
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    have hbR : 0 < (b : ℝ) := (mul_pos_iff_of_pos_right lq).mp
      (he ▸ mul_pos haR lp)
    have hb : 0 < b := by exact_mod_cast hbR
    have haN : 0 < a.toNat := by omega
    have haC : (a.toNat : ℝ) = (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg ha.le
    have hbC : (b.toNat : ℝ) = (b : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hb.le
    apply natural_log_powers_separate (n := b.toNat) hp hq hpq haN
    rwa [haC, hbC]
  have hm : m = 0 := by
    rcases lt_trichotomy m 0 with hh|hh|hh
    · exact (never_pos (a := -m) (b := -n) (neg_pos.mpr hh) (by push_cast; linarith)).elim
    · exact hh
    · exact (never_pos hh h).elim
  subst m
  simp only [Int.cast_zero, zero_mul, zero_eq_mul] at h
  exact ⟨rfl, by exact_mod_cast h.resolve_right lq.ne'⟩

theorem event_log_order {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    StrictMono (fun n => Real.log (event P n : ℝ)) := by
  intro n m h
  have hne : 0 < event P n := (event_smooth primes hP n).1
  exact Real.log_lt_log (by exact_mod_cast hne) (by exact_mod_cast event_mono primes hP h)

end PrimeMerge

#print axioms PrimeMerge.integer_log_powers_separate
