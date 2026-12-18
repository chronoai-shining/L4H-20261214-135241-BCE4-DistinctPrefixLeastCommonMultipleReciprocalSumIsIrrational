import StableClockOrder

open Finset

namespace PrimeMerge

def unshifted {I : Type*} (period : I → ℝ) (x : ℤ × I) : ℝ :=
  (x.1 : ℝ) * period x.2

def shifted {I : Type*} (period delta : I → ℝ) (x : ℤ × I) : ℝ :=
  unshifted period x + delta x.2

theorem choose_window_boundary {I : Type*} [Finite I] (period : I → ℝ) (R : ℝ) :
    ∃ T : ℝ, R < T ∧ ∀ x : ℤ × I, unshifted period x ≠ T ∧ unshifted period x ≠ -T := by
  let f : ℤ × I → ℝ := unshifted period
  have dense : Dense (Set.range f)ᶜ := (Set.countable_range f).dense_compl (𝕜 := ℝ)
  obtain ⟨T,hT,hnot⟩ := dense.inter_open_nonempty (Set.Ioi R) isOpen_Ioi ⟨R+1, by simp⟩
  refine ⟨T,hT,fun x => ⟨fun h => hnot ⟨x,h⟩,fun h => hnot ?_⟩⟩
  refine ⟨(-x.1,x.2),?_⟩
  change unshifted period (-x.1,x.2) = T
  simp only [unshifted, Int.cast_neg] at h ⊢
  nlinarith

theorem finite_window_stability {I : Type*} [Fintype I]
    (period : I → ℝ) (K : ℕ) {T : ℝ}
    (boundary : ∀ x : ℤ × I, unshifted period x ≠ T ∧ unshifted period x ≠ -T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ delta : I → ℝ, (∀ i, |delta i| < ε) →
      (∀ x : ℤ × I, |x.1| ≤ (K : ℤ) →
        ((-T < shifted period delta x ∧ shifted period delta x < T) ↔
        (-T < unshifted period x ∧ unshifted period x < T))) ∧
      (∀ x y : ℤ × I, |x.1| ≤ (K : ℤ) → |y.1| ≤ (K : ℤ) →
        unshifted period x < unshifted period y → shifted period delta x < shifted period delta y) := by
  classical
  let points := (Icc (-(K : ℤ)) (K : ℤ)).product (univ : Finset I)
  have inside (x : ℤ × I) (hx : |x.1| ≤ (K : ℤ)) : x ∈ points := by
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hx), mem_univ _⟩
  let u : (↑points ⊕ Bool) → ℝ := Sum.elim (fun x => unshifted period x.val)
    (fun b => if b then T else -T)
  obtain ⟨ε,hε,hkeep⟩ := exists_order_tolerance u
  refine ⟨ε,hε,fun delta hd => ?_⟩
  let movement : (↑points ⊕ Bool) → ℝ := Sum.elim (fun x => delta x.val.2) (fun _ => 0)
  have hm (i : ↑points ⊕ Bool) : |movement i| < ε := by
    cases i with
    | inl x => exact hd _
    | inr x => simpa [movement] using hε
  constructor
  · intro x hx
    let X : ↑points ⊕ Bool := Sum.inl ⟨x,inside x hx⟩
    let L : ↑points ⊕ Bool := Sum.inr false
    let R : ↑points ⊕ Bool := Sum.inr true
    have hL := hkeep movement hm L X
    have hL' := hkeep movement hm X L
    have hR := hkeep movement hm X R
    have hR' := hkeep movement hm R X
    change -T < unshifted period x → -T + 0 < shifted period delta x at hL
    change unshifted period x < -T → shifted period delta x < -T + 0 at hL'
    change unshifted period x < T → shifted period delta x < T + 0 at hR
    change T < unshifted period x → T + 0 < shifted period delta x at hR'
    simp only [add_zero] at hL hL' hR hR'
    refine ⟨fun ⟨ha,hb⟩ => ⟨?_,?_⟩, fun ⟨ha,hb⟩ => ⟨hL ha,hR hb⟩⟩
    · contrapose! ha
      exact (hL' (lt_of_le_of_ne ha (boundary x).2)).le
    · contrapose! hb
      exact (hR' (lt_of_le_of_ne hb (boundary x).1.symm)).le
  · intro x y hx hy hxy
    exact hkeep movement hm (Sum.inl ⟨x,inside x hx⟩) (Sum.inl ⟨y,inside y hy⟩) hxy

end PrimeMerge

#print axioms PrimeMerge.finite_window_stability
