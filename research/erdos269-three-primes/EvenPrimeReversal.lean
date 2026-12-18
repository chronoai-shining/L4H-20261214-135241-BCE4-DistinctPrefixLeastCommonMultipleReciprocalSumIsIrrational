import ScaledTails

namespace PrimeMerge

/-- The affine offset for a block acting by the maps z ↦ p*z−D. -/
def blockOffset : List ℕ → ℕ
  | [] => 0
  | _ :: tail => tail.prod + blockOffset tail

private theorem odd_product_mod_two (l : List ℕ) (ho : ∀ p ∈ l, p % 2 = 1) :
    l.prod % 2 = 1 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_mod, ho a (by simp), ih (fun p hp => ho p (by simp [hp]))]

private theorem odd_block_offset_mod_two (l : List ℕ) (ho : ∀ p ∈ l, p % 2 = 1) :
    blockOffset l % 2 = l.length % 2 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have htail : ∀ p ∈ l, p % 2 = 1 := fun p hp => ho p (by simp [hp])
    simp only [blockOffset, List.length_cons]
    rw [Nat.add_mod]
    rw [odd_product_mod_two l htail, ih htail]
    omega

private theorem prod_even_mod_two (l : List ℕ) (he : 2 ∈ l) : l.prod % 2 = 0 := by
  have dvd : 2 ∣ l.prod := List.dvd_prod he
  exact Nat.mod_eq_zero_of_dvd dvd

private theorem split_offset_mod_two (before after : List ℕ)
    (ho : ∀ p ∈ after, p % 2 = 1) :
    blockOffset (before ++ 2 :: after) % 2 = (after.length + 1) % 2 := by
  induction before with
  | nil =>
    simp only [List.nil_append, blockOffset]
    rw [Nat.add_mod]
    rw [odd_product_mod_two after ho, odd_block_offset_mod_two after ho]
    omega
  | cons a before ih =>
    have he : 2 ∈ before ++ 2 :: after := by simp
    simp only [List.cons_append, blockOffset]
    rw [Nat.add_mod]
    rw [prod_even_mod_two _ he, zero_add]
    simpa [Nat.mod_mod] using ih

theorem reversal_offset_ne_of_even_length_of_two (before after : List ℕ)
    (hl : Even (before ++ 2 :: after).length)
    (hb : ∀ p ∈ before, p % 2 = 1)
    (ha : ∀ p ∈ after, p % 2 = 1) :
    blockOffset (before ++ 2 :: after) ≠ blockOffset (before ++ 2 :: after).reverse := by
  intro heq
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at heq
  have h := congrArg (fun n : ℕ => n % 2) heq
  rw [split_offset_mod_two before after ha,
      split_offset_mod_two after.reverse before.reverse (by simpa using hb),
      List.length_reverse] at h
  obtain ⟨k, hk⟩ := hl
  simp only [List.length_append, List.length_cons] at hk
  omega

private theorem state_after_block (word : ℕ → ℕ) (z : ℕ → ℤ) (d : ℤ)
    (step : ∀ n, z (n+1) = (word n : ℤ) * z n - d)
    (l : List ℕ) (i : ℕ)
    (entry : ∀ k : Fin l.length, word (i+k.val) = l[k.val]) :
    z (i+l.length) = (l.prod : ℤ) * z i - (blockOffset l : ℤ) * d := by
  induction l generalizing i with
  | nil => simp [blockOffset]
  | cons a l ih =>
    have hhead := entry ⟨0,by simp⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at hhead
    have htail (k : Fin l.length) : word (i+1+k.val) = l[k.val] := by
      have h := entry ⟨k.val+1, by simp [k.isLt]⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1, List.getElem_cons_succ] using h
    simp only [List.length_cons, List.prod_cons, blockOffset, Nat.cast_add, Nat.cast_mul]
    rw [show i + (l.length + 1) = i+1+l.length by omega, ih (i+1) htail, step i, hhead]
    ring

def HasDistinctSeparatedBlocks (word : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ i j : ℕ, ∃ l r : List ℕ,
    l.length = r.length ∧ l.prod = r.prod ∧ blockOffset l ≠ blockOffset r ∧
    (∀ k < m, word (i+k) = word (j+k)) ∧
    (∀ k : Fin l.length, word (i+m+k.val) = l[k.val]) ∧
    (∀ k : Fin r.length, word (j+m+k.val) = r[k.val]) ∧
    (∀ k < m, word (i+m+l.length+k) = word (j+m+r.length+k))

theorem irrational_of_distinct_separated_blocks (word : ℕ → ℕ)
    (base : ∀ n, 2 ≤ word n) (blocks : HasDistinctSeparatedBlocks word)
    (tail : ℕ → ℝ) (bounded : ∀ n, 0 ≤ tail n ∧ tail n ≤ 1)
    (step : ∀ n, tail (n+1) = (word n : ℝ) * tail n - 1) :
    Irrational (tail 0) := by
  rintro ⟨r,hr⟩
  obtain ⟨d,hd,z,hbound,hstep⟩ := scaled_tails_of_rational word tail bounded step r hr.symm
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt d (by decide : 1 < (2 : ℤ))
  obtain ⟨i,j,l,r,_,hprod,hoff,hprev,hi,hj,hnext⟩ := blocks m
  have initial := (eq_after_long_match word z d base hstep hbound hm hprev).2
  have final := (eq_after_long_match word z d base hstep hbound hm hnext).1
  rw [state_after_block word z d hstep l (i+m) hi,
    state_after_block word z d hstep r (j+m) hj, initial, hprod] at final
  have eq : ((blockOffset r : ℤ) - blockOffset l) * d = 0 := by
    linear_combination final
  have hne : (blockOffset r : ℤ) - blockOffset l ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hoff.symm)
  exact (mul_ne_zero hne hd.ne') eq

end PrimeMerge

#print axioms PrimeMerge.reversal_offset_ne_of_even_length_of_two

#print axioms PrimeMerge.irrational_of_distinct_separated_blocks
