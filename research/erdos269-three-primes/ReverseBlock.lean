import Mathlib

/-- Sum of the reciprocals of the nonempty running products of a finite word. -/
def reciprocalBlock : List ℚ → ℚ
  | [] => 0
  | a :: tail => (1 + reciprocalBlock tail) / a

theorem reciprocalBlock_three_reverse_sub {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    reciprocalBlock [a,b,c] - reciprocalBlock [c,b,a] =
      (c-a)*(b+1)/(a*b*c) := by
  simp only [reciprocalBlock]
  field_simp
  ring

theorem reciprocalBlock_three_reverse_ne {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hac : a ≠ c) :
    reciprocalBlock [a,b,c] ≠ reciprocalBlock [c,b,a] := by
  apply sub_ne_zero.mp
  rw [reciprocalBlock_three_reverse_sub ha.ne' hb.ne' hc.ne']
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hac)) (by positivity))
    (by positivity)

/-- Opposite orders of four distinct primes can give the same block sum. -/
theorem reciprocalBlock_four_reverse_collision :
    reciprocalBlock [53,3,13,43] = reciprocalBlock [43,13,3,53] := by
  norm_num [reciprocalBlock]

#print axioms reciprocalBlock_three_reverse_ne
#print axioms reciprocalBlock_four_reverse_collision
