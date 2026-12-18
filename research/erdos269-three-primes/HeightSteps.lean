import GeneralPrefixHeight

open Finset

namespace PrimeMerge

def PositivePower (P : Finset ℕ) (x : ℕ) : Prop :=
  ∃ p ∈ P, ∃ k : ℕ, 0 < k ∧ p^k = x

private theorem log_succ_of_not_power {p x : ℕ} (hp : 1 < p) (hx : 0 < x)
    (h : ¬ ∃ k : ℕ, 0 < k ∧ p^k = x+1) :
    Nat.log p (x+1) = Nat.log p x := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact (Nat.pow_log_le_self p hx.ne').trans (Nat.le_succ x)
  · have hnext : x < p^(Nat.log p x+1) := Nat.lt_pow_succ_log_self hp x
    by_contra! hf
    exact h ⟨Nat.log p x+1, Nat.zero_lt_succ _, by omega⟩

private theorem log_predecessor_of_power {p k x : ℕ} (hp : 1 < p) (hk : 0 < k)
    (he : p^k = x+1) :
    Nat.log p x + 1 = k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hbound : p^j ≤ x := by
    have hstep := pow_lt_pow_right₀ hp (Nat.lt_succ_self j)
    omega
  have hlt : x < p^(j+1) := by
    change p^(j+1) = x+1 at he
    omega
  rw [Nat.log_eq_of_pow_le_of_lt_pow hbound hlt]

private theorem distinct_prime_powers_ne {p q k j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q) (hk : 0 < k) : p^k ≠ q^j := by
  intro eq
  have div : p ∣ p^k := dvd_pow_self _ hk.ne'
  exact hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (eq ▸ div)))

theorem heightProduct_succ_of_not_power {P : Finset ℕ} (primes : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : 0 < x) (h : ¬ PositivePower P (x+1)) :
    heightProduct P (x+1) = heightProduct P x := by
  apply prod_congr rfl
  intro p hp
  refine congrArg (p^·) (log_succ_of_not_power (primes p hp).one_lt hx ?_)
  exact fun ⟨k,hk,he⟩ => h ⟨p,hp,k,hk,he⟩

theorem heightProduct_succ_of_power {P : Finset ℕ} (primes : ∀ q ∈ P, q.Prime)
    {x p k : ℕ} (hx : 0 < x) (hp : p ∈ P) (hk : 0 < k) (he : p^k = x+1) :
    heightProduct P (x+1) = heightProduct P x * p := by
  let qProd (x : ℕ) := ∏ q ∈ P.erase p, q^(Nat.log q x)
  have same : qProd (x+1) = qProd x := by
    apply prod_congr rfl
    intro q hm
    obtain ⟨hne,hq⟩ := mem_erase.mp hm
    apply congrArg (q^·)
    apply log_succ_of_not_power (primes q hq).one_lt hx
    rintro ⟨j,_,hj⟩
    exact distinct_prime_powers_ne (primes p hp) (primes q hq) hne.symm hk (he.trans hj.symm)
  have remove (y : ℕ) : heightProduct P y = qProd y * p^(Nat.log p y) :=
    (prod_erase_mul P (fun q => q^(Nat.log q y)) hp).symm
  have step := log_predecessor_of_power (primes p hp).one_lt hk he
  have logNext : Nat.log p (x+1) = k := by rw [← he, Nat.log_pow (primes p hp).one_lt]
  rw [remove (x+1), remove x, same, logNext, ← step, pow_succ, mul_assoc]

end PrimeMerge

#print axioms PrimeMerge.heightProduct_succ_of_power
