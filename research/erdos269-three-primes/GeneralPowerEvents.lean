import HeightSteps

open Finset

namespace PrimeMerge

def IsEvent (P : Finset ℕ) (x : ℕ) : Prop := x = 1 ∨ PositivePower P x

noncomputable def event (P : Finset ℕ) : ℕ → ℕ := Nat.nth (IsEvent P)
noncomputable def eventIndex (P : Finset ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.count (Smooth P) (event P n)

private theorem events_infinite {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) : (Set.ofPred (IsEvent P)).Infinite := by
  obtain ⟨p,hp⟩ := hP
  apply (Set.infinite_range_of_injective (pow_right_strictMono₀ (primes p hp).one_lt).injective).mono
  rintro _ ⟨k,rfl⟩
  cases k with
  | zero => exact Or.inl (pow_zero _)
  | succ k => exact Or.inr ⟨p,hp,k+1,Nat.zero_lt_succ _,rfl⟩

theorem event_mono {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    StrictMono (event P) := Nat.nth_strictMono (events_infinite primes hP)

theorem event_mem {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) : IsEvent P (event P n) :=
  Nat.nth_mem_of_infinite (events_infinite primes hP) n

theorem event_smooth {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) : Smooth P (event P n) := by
  rcases event_mem primes hP n with h | ⟨p,hp,k,_,h⟩
  · rw [h]
    exact ⟨by decide, fun r h hd => (h.not_dvd_one hd).elim⟩
  · rw [← h]
    exact smooth_pow (primes p hp) hp k

theorem event_zero {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) : event P 0 = 1 := by
  have hpos := (event_smooth primes hP 0).1
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := IsEvent P) (Or.inl (rfl : 1 = 1))
  change event P j = 1 at hj
  have hle := (event_mono primes hP).monotone (Nat.zero_le j)
  omega

theorem smoothNth_eventIndex {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) : smoothNth P (eventIndex P n) = event P n := by
  classical
  exact Nat.nth_count (event_smooth primes hP n)

theorem eventIndex_mono {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    StrictMono (eventIndex P) := by
  intro i j hij
  apply (smoothNth_mono primes hP).lt_iff_lt.mp
  simp only [smoothNth_eventIndex primes hP]
  exact event_mono primes hP hij

theorem no_event_between {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {n x : ℕ} (h1 : event P n < x) (h2 : x < event P (n+1)) : ¬ IsEvent P x := by
  intro hx
  obtain ⟨k,hk⟩ := Nat.subset_range_nth (p := IsEvent P) hx
  change event P k = x at hk
  have hm := event_mono primes hP
  have h1' := hm.lt_iff_lt.mp (hk ▸ h1)
  have h2' := hm.lt_iff_lt.mp (hk ▸ h2)
  omega

theorem event_succ_is_power {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    (n : ℕ) : PositivePower P (event P (n+1)) := by
  have h := event_mono primes hP (show 0 < n+1 by omega)
  rw [event_zero primes hP] at h
  exact (event_mem primes hP (n+1)).resolve_left h.ne'

noncomputable def base {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) : ℕ := (event_succ_is_power primes hP n).choose

theorem base_mem {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (n : ℕ) :
    base primes hP n ∈ P := (event_succ_is_power primes hP n).choose_spec.1

theorem base_power {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ base primes hP n ^ k = event P (n+1) :=
  (event_succ_is_power primes hP n).choose_spec.2

end PrimeMerge
