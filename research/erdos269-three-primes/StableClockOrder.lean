import ClockPhases
import LogPowerClocks

open Finset

namespace PrimeMerge

theorem exists_order_tolerance {I : Type*} [Fintype I] (u : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : I → ℝ, (∀ i, |d i| < ε) →
      ∀ i j, u i < u j → u i + d i < u j + d j := by
  classical
  let gaps := ((univ : Finset (I × I)).filter (fun z => u z.1 < u z.2)).image
    (fun z => u z.2 - u z.1)
  by_cases hg : gaps.Nonempty
  · have gapPos : ∀ g ∈ gaps, 0 < g := by
      intro g hg
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hg
      exact sub_pos.mpr (mem_filter.mp hij).2
    let minimum := gaps.min' hg
    have minPos : 0 < minimum := gapPos _ (min'_mem _ _)
    refine ⟨minimum/2,by positivity,fun d hd i j hij => ?_⟩
    have low := (abs_lt.mp (hd i)).2
    have high := (abs_lt.mp (hd j)).1
    have hm : minimum ≤ u j-u i :=
      min'_le _ _ (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩)
    linarith
  · refine ⟨1,by norm_num,fun d _ i j hij => ?_⟩
    exact (hg ⟨u j-u i,mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩⟩).elim

theorem late_clock_reflection_preserves_reversed_order {I : Type*} [Fintype I]
    (period : I → ℝ) (positive : ∀ i, 0 < period i) (center bound : ℕ)
    (earlier : I → ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, bound ≤ n ∧ ∃ later : I → ℤ,
      (∀ i, |((later i : ℝ)*period i-n) + ((earlier i : ℝ)*period i-center)| < δ) ∧
      (∀ i j, (earlier i : ℝ)*period i < (earlier j : ℝ)*period j →
        (later j : ℝ)*period j < (later i : ℝ)*period i) := by
  let old (i : I) : ℝ := (earlier i : ℝ)*period i-center
  obtain ⟨ε,hε,hstable⟩ := exists_order_tolerance (fun i => -old i)
  obtain ⟨n,hn,later,close⟩ := arbitrarily_late_reflected_clock_alignment
    period positive center bound earlier (lt_min hδ hε)
  refine ⟨n,hn,later,fun i => (close i).trans_le (min_le_left _ _),fun i j hij => ?_⟩
  let err (i : I) : ℝ := (later i : ℝ)*period i-n + old i
  have he (i : I) : |err i| < ε := (close i).trans_le (min_le_right _ _)
  have ho : -old j < -old i := by unfold old; linarith
  have hh := hstable err he j i ho
  dsimp [err] at hh
  linarith

end PrimeMerge

#print axioms PrimeMerge.late_clock_reflection_preserves_reversed_order
