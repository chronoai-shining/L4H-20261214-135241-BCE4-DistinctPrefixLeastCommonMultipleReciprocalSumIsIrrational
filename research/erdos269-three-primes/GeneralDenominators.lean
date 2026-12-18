import GeneralPowerEvents

open Finset

namespace PrimeMerge

private theorem height_constant {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (no : ∀ x, a < x → x ≤ b → ¬ PositivePower P x) :
    heightProduct P b = heightProduct P a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    rw [heightProduct_succ_of_not_power primes (ha.trans_le hak) (no (k+1) (by omega) le_rfl)]
    exact ih (fun x h1 h2 => no x h1 (h2.trans (Nat.le_succ _)))

theorem height_at_event_succ {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) :
    heightProduct P (event P (n+1)) = heightProduct P (event P n) * base primes hP n := by
  let prev := event P n
  let next := event P (n+1)
  have hpos : 0 < prev := (event_smooth primes hP n).1
  have hlt : prev < next := event_mono primes hP (Nat.lt_succ_self n)
  have hn : next-1+1 = next := by omega
  have hconst : heightProduct P (next-1) = heightProduct P prev := by
    apply height_constant primes hpos (by omega)
    intro x h1 h2 hpower
    exact no_event_between primes hP h1 (show x < next by omega) (Or.inr hpower)
  obtain ⟨k,hk,hpow⟩ := base_power primes hP n
  calc
    heightProduct P next = heightProduct P (next-1) * base primes hP n := by
      have he := heightProduct_succ_of_power primes (by omega : 0 < next-1)
        (base_mem primes hP n) hk (hn.symm ▸ hpow)
      rwa [hn] at he
    _ = _ := by rw [hconst]

theorem height_between_events {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {n x : ℕ} (hl : event P n ≤ x) (hu : x < event P (n+1)) :
    heightProduct P x = heightProduct P (event P n) := by
  apply height_constant primes (event_smooth primes hP n).1 hl
  intro y h1 h2 hy
  exact no_event_between primes hP h1 (h2.trans_lt hu) (Or.inr hy)

theorem exists_event_interval {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {x : ℕ} (hx : 0 < x) : ∃ m : ℕ, event P m ≤ x ∧ x < event P (m+1) := by
  classical
  have hm := event_mono primes hP
  have h : ∃ k : ℕ, x < event P k := ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self _) hm.le_apply⟩
  have hspec := Nat.find_spec h
  have hpos : 0 < Nat.find h := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, event_zero primes hP] at hspec
    omega
  obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨m, Nat.le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [he] at hspec

theorem eventIndex_zero {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    eventIndex P 0 = 0 := by
  classical
  simp [eventIndex, event_zero primes hP, Nat.count_succ, Smooth]

theorem height_pos {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (x : ℕ) :
    0 < heightProduct P x := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (primes p hp).pos _

theorem at_event {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (m : ℕ) :
    prefixLcm P (eventIndex P m) = heightProduct P (event P m) := by
  rw [prefixLcm_eq_heightProduct primes hP, smoothNth_eventIndex primes hP]

theorem first_occurrence_iff_event {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    (n : ℕ) :
    (n = 0 ∨ prefixLcm P (n-1) < prefixLcm P n) ↔ n ∈ Set.range (eventIndex P) := by
  have hmono := smoothNth_mono primes hP
  have hi := eventIndex_mono primes hP
  obtain ⟨m, hl, hu⟩ := exists_event_interval primes hP (smoothNth_mem primes hP n).1
  have he : prefixLcm P n = heightProduct P (event P m) := by
    rw [prefixLcm_eq_heightProduct primes hP, height_between_events primes hP hl hu]
  constructor
  · rintro (rfl | hg)
    · exact ⟨0,eventIndex_zero primes hP⟩
    · by_contra hn
      have hnl : eventIndex P m ≤ n := hmono.le_iff_le.mp (by simpa only [smoothNth_eventIndex primes hP])
      have hne : eventIndex P m ≠ n := fun eq => hn ⟨m,eq⟩
      have hpast : event P m ≤ smoothNth P (n-1) := by
        rw [← smoothNth_eventIndex primes hP]
        exact hmono.monotone (by omega)
      have hfuture : smoothNth P (n-1) < event P (m+1) :=
        (hmono.monotone (Nat.sub_le n 1)).trans_lt hu
      rw [prefixLcm_eq_heightProduct primes hP (n-1), height_between_events primes hP hpast hfuture, he] at hg
      exact lt_irrefl _ hg
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Or.inl (eventIndex_zero primes hP)
    | succ i =>
      right
      have hlt : eventIndex P i < eventIndex P (i+1) := hi (Nat.lt_succ_self i)
      have hpast : event P i ≤ smoothNth P (eventIndex P (i+1)-1) := by
        rw [← smoothNth_eventIndex primes hP]
        exact hmono.monotone (by omega)
      have hfuture : smoothNth P (eventIndex P (i+1)-1) < event P (i+1) := by
        rw [← smoothNth_eventIndex primes hP]
        exact hmono (by omega)
      rw [prefixLcm_eq_heightProduct primes hP _, height_between_events primes hP hpast hfuture,
        at_event primes hP, height_at_event_succ primes hP]
      exact lt_mul_of_one_lt_right (height_pos primes _) ((primes _ (base_mem primes hP _)).one_lt)

end PrimeMerge

#print axioms PrimeMerge.height_at_event_succ
#print axioms PrimeMerge.first_occurrence_iff_event
