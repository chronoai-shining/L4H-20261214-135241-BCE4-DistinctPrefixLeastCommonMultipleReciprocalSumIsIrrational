import RationalOrigin

open Finset

namespace TwoLetterCantor

def prefixCount (p : ℕ) (base : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if base j = p then 1 else 0

theorem prefixCount_partition {p q : ℕ} (hneq : p ≠ q) (base : ℕ → ℕ)
    (hbase : ∀ j, base j = p ∨ base j = q) (n : ℕ) :
    prefixCount p base n + prefixCount q base n = n := by
  unfold prefixCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ range n, 1 := by
      apply sum_congr rfl
      intro j _
      rcases hbase j with h | h
      · simp [h, hneq]
      · simp [h, hneq.symm]
    _ = n := by simp

private theorem shifted_period (base : ℕ → ℕ) {start period : ℕ}
    (hper : ∀ n, start ≤ n → base (n+period) = base n) (offset k : ℕ) :
    base (start+offset+k*period) = base (start+offset) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]

private theorem count_period (base : ℕ → ℕ) {start period : ℕ}
    (hper : ∀ n, start ≤ n → base (n+period) = base n) (p k : ℕ) :
    prefixCount p base (start+k*period) =
      prefixCount p base start + k*(∑ j ∈ range period, if base (start+j)=p then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    unfold prefixCount at *
    rw [Nat.succ_mul, ← Nat.add_assoc, Finset.sum_range_add, ih, Nat.succ_mul, Nat.add_assoc]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [show start+k*period+j=start+j+k*period by omega, shifted_period base hper j k]

theorem balanced_prime_word_not_periodic {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hneq : p ≠ q) (base : ℕ → ℕ) (hbase : ∀ j, base j = p ∨ base j = q)
    (C : ℝ) (hb : ∀ n, |(prefixCount p base n : ℝ)*Real.log p -
      (prefixCount q base n : ℝ)*Real.log q| ≤ C) :
    ¬ ∃ start period : ℕ, 0 < period ∧ ∀ n, start ≤ n → base (n+period) = base n := by
  rintro ⟨start,period,hpos,hper⟩
  let a := ∑ j ∈ range period, if base (start+j)=p then 1 else 0
  let b := ∑ j ∈ range period, if base (start+j)=q then 1 else 0
  let drift : ℝ := (a : ℝ)*Real.log p - (b : ℝ)*Real.log q
  let initial : ℝ := (prefixCount p base start : ℝ)*Real.log p -
    (prefixCount q base start : ℝ)*Real.log q
  have hstep (k : ℕ) : |initial + (k : ℝ) * drift| ≤ C := by
    have H := hb (start+k*period)
    rw [count_period base hper p k, count_period base hper q k] at H
    change |((prefixCount p base start + k*a : ℕ) : ℝ) * Real.log p -
      ((prefixCount q base start+k*b : ℕ) : ℝ) * Real.log q| ≤ C at H
    convert H using 2
    push_cast
    unfold initial drift
    ring
  have hdrift : drift = 0 := by
    by_contra hzero
    have hposD : 0 < |drift| := abs_pos.mpr hzero
    obtain ⟨k,hk⟩ := exists_nat_gt ((C + |initial|)/|drift|)
    have hlarge : C + |initial| < (k : ℝ) * |drift| := (div_lt_iff₀ hposD).mp hk
    have hsmall : |(k : ℝ)*drift| ≤ C + |initial| := by
      calc
        _ = |(initial + (k : ℝ)*drift) - initial| := by congr 1; ring
        _ ≤ |initial + (k : ℝ)*drift| + |initial| := abs_sub _ _
        _ ≤ C + |initial| := add_le_add_left (hstep k) _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)] at hsmall
    exact (not_lt_of_ge hsmall) hlarge
  have hab : 0 < a+b := by
    have htotal := prefixCount_partition hneq base hbase (start+period)
    have hinitial := prefixCount_partition hneq base hbase start
    rw [show start+period=start+1*period by omega, count_period base hper p 1,
      count_period base hper q 1, one_mul, one_mul] at htotal
    change prefixCount p base start + a + (prefixCount q base start + b) = _ at htotal
    omega
  have hlog : Real.log ((p : ℝ)^a) = Real.log ((q : ℝ)^b) := by
    rw [Real.log_pow, Real.log_pow]
    exact sub_eq_zero.mp hdrift
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hpow : p^a = q^b := by
    have h := congrArg Real.exp hlog
    rw [Real.exp_log (pow_pos hp0 _), Real.exp_log (pow_pos hq0 _)] at h
    exact_mod_cast h
  by_cases ha : a = 0
  · have hq1 : 1 < q := hq.one_lt
    have hb0 : 0 < b := by omega
    have hn : 1 < q^b := one_lt_pow₀ hq1 hb0.ne'
    rw [ha, pow_zero] at hpow
    omega
  · have hdiv : p ∣ q^b := hpow ▸ dvd_pow_self p ha
    exact hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv))

end TwoLetterCantor

#print axioms TwoLetterCantor.balanced_prime_word_not_periodic
