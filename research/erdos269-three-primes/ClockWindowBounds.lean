import WindowRealization

open Finset

namespace PrimeMerge

theorem uniform_nat_bound {I : Type*} [Fintype I] (u : I → ℝ) :
    ∃ K : ℕ, ∀ i, u i < K := by
  classical
  have small (i : I) : ∃ k : ℕ, u i < k := exists_nat_gt (u i)
  choose bound hbound using small
  refine ⟨(univ : Finset I).sup bound, fun i => (hbound i).trans_le ?_⟩
  exact_mod_cast Finset.le_sup (f := bound) (mem_univ i)

theorem clock_window_bounds {I : Type*} [Fintype I] (period : I → ℝ)
    (positive : ∀ i, 0 < period i) (T : ℝ) :
    ∃ K : ℕ, ∀ (delta : I → ℝ), (∀ i, |delta i| ≤ 1) →
      ∀ x : ℤ × I, -T < shifted period delta x → shifted period delta x < T →
      |x.1| ≤ (K : ℤ) := by
  obtain ⟨K,hK⟩ := uniform_nat_bound fun i => (T+1)/(period i)
  refine ⟨K,fun delta hdelta x hl hr => ?_⟩
  have hbound : |unshifted period x| ≤ T+1 := by
    have d := abs_le.mp (hdelta x.2)
    unfold shifted at hl hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  suffices hh : |(x.1 : ℝ)| ≤ (K : ℝ) by exact_mod_cast hh
  have hp := positive x.2
  have cutoff := (div_lt_iff₀ hp).mp (hK x.2)
  have identity : |unshifted period x| = |(x.1 : ℝ)| * period x.2 := by
    rw [unshifted,abs_mul,abs_of_pos hp]
  rw [identity] at hbound
  exact (mul_le_mul_iff_left₀ hp).mp (hbound.trans cutoff.le)

theorem clock_window_tolerance {I : Type*} [Fintype I] (period : I → ℝ)
    (positive : ∀ i, 0 < period i) {T : ℝ}
    (boundary : ∀ x : ℤ × I, unshifted period x ≠ T ∧ unshifted period x ≠ -T) :
    ∃ K : ℕ, ∃ ε : ℝ, 0 < ε ∧
      (∀ x : ℤ × I, -T < unshifted period x → unshifted period x < T → |x.1| ≤ (K : ℤ)) ∧
      ∀ delta : I → ℝ, (∀ i, |delta i| < ε) →
        (∀ x : ℤ × I,
          ((-T < shifted period delta x ∧ shifted period delta x < T) ↔
            (-T < unshifted period x ∧ unshifted period x < T))) ∧
        (∀ x y : ℤ × I, |x.1| ≤ (K : ℤ) → |y.1| ≤ (K : ℤ) →
          unshifted period x < unshifted period y → shifted period delta x < shifted period delta y) := by
  obtain ⟨K,cutoff⟩ := clock_window_bounds period positive T
  obtain ⟨η,hη,stable⟩ := finite_window_stability period K boundary
  have core (x : ℤ × I) (hl : -T < unshifted period x) (hr : unshifted period x < T) :
      |x.1| ≤ (K : ℤ) := by
    apply cutoff (fun _ => 0) (by simp) x
    · simpa [shifted] using hl
    · simpa [shifted] using hr
  refine ⟨K,min 1 η,lt_min (by norm_num) hη,core,fun delta close => ?_⟩
  obtain ⟨window,order⟩ := stable delta (fun i => (close i).trans_le (min_le_right _ _))
  refine ⟨fun x => ?_,order⟩
  constructor
  · rintro ⟨hl,hr⟩
    have hk := cutoff delta (fun i => (close i).le.trans (min_le_left _ _)) x hl hr
    exact (window x hk).mp ⟨hl,hr⟩
  · rintro ⟨hl,hr⟩
    exact (window x (core x hl hr)).mpr ⟨hl,hr⟩

theorem finite_windowKeys (P : Finset ℕ) {T : ℝ} {K : ℕ}
    (bound : ∀ x : ℤ × P, -T < unshifted (periods P) x →
      unshifted (periods P) x < T → |x.1| ≤ (K : ℤ)) : Finite (WindowKeys P T) := by
  classical
  let s := (Icc (-(K : ℤ)) (K : ℤ)).product (univ : Finset P)
  let f : WindowKeys P T → ↑s := fun x =>
    ⟨x.val,mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (bound x.val x.property.1 x.property.2)),mem_univ _⟩⟩
  exact Finite.of_injective f (by intro a b h; exact Subtype.ext (congrArg (fun t : ↑s => t.val) h))

end PrimeMerge

#print axioms PrimeMerge.clock_window_tolerance
