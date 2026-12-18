import Mathlib

open Finset

namespace PrimeMerge

def Smooth (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P

noncomputable def smoothNth (P : Finset ℕ) : ℕ → ℕ := Nat.nth (Smooth P)

noncomputable def prefixLcm (P : Finset ℕ) (n : ℕ) : ℕ := (range (n+1)).lcm (smoothNth P)

theorem smooth_pow {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (mem : p ∈ P) (k : ℕ) :
    Smooth P (p^k) := by
  refine ⟨pow_pos hp.pos k, fun r hr hd => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)]

theorem smooth_infinite {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    (Set.ofPred (Smooth P)).Infinite := by
  obtain ⟨p,hp⟩ := hP
  have hprime := primes p hp
  apply (Set.infinite_range_of_injective (pow_right_strictMono₀ hprime.one_lt).injective).mono
  rintro _ ⟨k,rfl⟩
  exact smooth_pow hprime hp k

theorem smoothNth_mono {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    StrictMono (smoothNth P) := Nat.nth_strictMono (smooth_infinite primes hP)

theorem smoothNth_mem {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (n : ℕ) :
    Smooth P (smoothNth P n) := Nat.nth_mem_of_infinite (smooth_infinite primes hP) n

private theorem factorization_power_of_distinct_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (k : ℕ) :
    (p^k).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact ne.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

def heightProduct (P : Finset ℕ) (x : ℕ) : ℕ := ∏ p ∈ P, p^(Nat.log p x)

theorem heightProduct_factorization {P : Finset ℕ}
    (primes : ∀ p ∈ P, Nat.Prime p) (x : ℕ) {q : ℕ} (hq : q.Prime) :
    (heightProduct P x).factorization q = if q ∈ P then Nat.log q x else 0 := by
  unfold heightProduct
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (primes p hp).ne_zero)]
  rw [Finset.sum_congr rfl (fun p hp => show ((p^Nat.log p x).factorization q) =
      (if p = q then Nat.log q x else 0) from ?_)]
  · simp
  · split
    · rename_i he
      subst p
      exact Nat.factorization_pow_self hq
    · exact factorization_power_of_distinct_primes (primes p hp) hq (by assumption) _

theorem prefixLcm_eq_heightProduct {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) : prefixLcm P n = heightProduct P (smoothNth P n) := by
  let a := smoothNth P
  have hm := smoothNth_mono primes hP
  have ha := smoothNth_mem primes hP
  have hL : prefixLcm P n ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun k _ => (ha k).1.ne'
  have hprod : heightProduct P (a n) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p hp => pow_ne_zero _ (primes p hp).ne_zero
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    apply (Nat.factorization_prime_le_iff_dvd (ha k).1.ne' hprod).mp
    intro q hq
    rw [heightProduct_factorization primes _ hq]
    by_cases hqP : q ∈ P
    · rw [ite_eq_left hqP]
      have hlo : a k ≤ a n := hm.monotone (by simpa using hk)
      have hdvd := (hq.pow_dvd_iff_le_factorization (ha k).1.ne').mpr
        (le_refl (a k).factorization q)
      exact Nat.le_log_of_pow_le hq.one_lt ((Nat.le_of_dvd (ha k).1 hdvd).trans hlo)
    · rw [ite_eq_right hqP, Nat.factorization_eq_zero_of_not_dvd (fun h => hqP ((ha k).2 q hq h))]
  · apply (Nat.factorization_prime_le_iff_dvd hprod hL).mp
    intro q hq
    rw [heightProduct_factorization primes _ hq]
    by_cases hqP : q ∈ P
    · rw [ite_eq_left hqP]
      obtain ⟨k,hk⟩ := Nat.subset_range_nth (p := Smooth P) (smooth_pow hq hqP (Nat.log q (a n)))
      change a k = q^(Nat.log q (a n)) at hk
      have hkn : a k ≤ a n := by rw [hk]; exact Nat.pow_log_le_self _ (ha n).1.ne'
      have hd : a k ∣ prefixLcm P n :=
        Finset.dvd_lcm (mem_range.mpr (Nat.lt_succ_of_le (hm.le_iff_le.mp hkn)))
      rw [hk] at hd
      exact (hq.pow_dvd_iff_le_factorization hL).mp hd
    · simp [hqP]

end PrimeMerge

#print axioms PrimeMerge.prefixLcm_eq_heightProduct
