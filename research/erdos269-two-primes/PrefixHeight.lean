import Mathlib

namespace TwoLetterCantor

open Finset

def Smooth (p q n : ℕ) : Prop :=
  0 < n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = q

noncomputable def smoothNth (p q : ℕ) : ℕ → ℕ := Nat.nth (Smooth p q)
noncomputable def prefixLcm (p q n : ℕ) : ℕ := (range (n+1)).lcm (smoothNth p q)

theorem smooth_pow_left {p q : ℕ} (hp : p.Prime) (k : ℕ) : Smooth p q (p^k) := by
  refine ⟨pow_pos hp.pos _, ?_⟩
  intro r hr hd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd))

theorem smooth_pow_right {p q : ℕ} (hq : q.Prime) (k : ℕ) : Smooth p q (q^k) := by
  refine ⟨pow_pos hq.pos _, ?_⟩
  intro r hr hd
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd))

theorem smooth_infinite {p q : ℕ} (hp : p.Prime) : (Set.ofPred (Smooth p q)).Infinite := by
  apply (Set.infinite_range_of_injective (pow_right_strictMono₀ hp.one_lt).injective).mono
  rintro _ ⟨k,rfl⟩
  exact smooth_pow_left hp k

theorem smoothNth_mono {p q : ℕ} (hp : p.Prime) : StrictMono (smoothNth p q) :=
  Nat.nth_strictMono (smooth_infinite hp)

theorem smoothNth_mem {p q : ℕ} (hp : p.Prime) (n : ℕ) : Smooth p q (smoothNth p q n) :=
  Nat.nth_mem_of_infinite (smooth_infinite hp) n

theorem prefixLcm_height {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {n i j : ℕ} (hpi : p^i ≤ smoothNth p q n) (hqi : q^j ≤ smoothNth p q n)
    (hps : smoothNth p q n < p^(i+1)) (hqs : smoothNth p q n < q^(j+1)) :
    prefixLcm p q n = p^i * q^j := by
  let a := smoothNth p q
  have hmn := smoothNth_mono (q := q) hp
  have hit {x : ℕ} (hs : Smooth p q x) (hx : x ≤ a n) :
      ∃ k ∈ range (n+1), a k = x := by
    obtain ⟨k,hk⟩ := Nat.subset_range_nth (p := Smooth p q) hs
    change a k = x at hk
    have hkn : a k ≤ a n := by rwa [hk]
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le (hmn.le_iff_le.mp hkn)), hk⟩
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    have hk' : a k ≤ a n := hmn.monotone (Nat.le_of_lt_succ (mem_range.mp hk))
    have hs := smoothNth_mem (q := q) hp k
    have hpBound : (a k).factorization p ≤ i := by
      by_contra! h
      have hd := (hp.pow_dvd_iff_le_factorization hs.1.ne').mpr (Nat.succ_le_of_lt h)
      exact (not_le_of_gt (hk'.trans_lt hps)) (Nat.le_of_dvd hs.1 hd)
    have hqBound : (a k).factorization q ≤ j := by
      by_contra! h
      have hd := (hq.pow_dvd_iff_le_factorization hs.1.ne').mpr (Nat.succ_le_of_lt h)
      exact (not_le_of_gt (hk'.trans_lt hqs)) (Nat.le_of_dvd hs.1 hd)
    apply (Nat.factorization_prime_le_iff_dvd hs.1.ne' (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hq.ne_zero))).mp
    intro r hr
    by_cases hz : (a k).factorization r = 0
    · rw [hz]
      exact Nat.zero_le _
    · rcases hs.2 r hr (Nat.dvd_of_factorization_pos hz) with rfl | rfl
      · exact hpBound.trans ((hp.pow_dvd_iff_le_factorization
          (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))).mp (dvd_mul_right _ _))
      · exact hqBound.trans ((hq.pow_dvd_iff_le_factorization
          (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))).mp (dvd_mul_left _ _))
  · obtain ⟨u,hu,hue⟩ := hit (smooth_pow_left hp i) hpi
    obtain ⟨v,hv,hve⟩ := hit (smooth_pow_right hq j) hqi
    have hpu : p^i ∣ prefixLcm p q n := hue ▸ Finset.dvd_lcm hu
    have hqv : q^j ∣ prefixLcm p q n := hve ▸ Finset.dvd_lcm hv
    exact ((hp.coprime_iff_not_dvd.mpr (by simpa [Nat.prime_dvd_prime_iff_eq hp hq] using hpq)).pow i j).mul_dvd_of_dvd_of_dvd hpu hqv

end TwoLetterCantor

#print axioms TwoLetterCantor.prefixLcm_height
