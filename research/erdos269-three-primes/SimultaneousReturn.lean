import Mathlib

open Filter Topology

namespace PrimeMerge

theorem arbitrarily_large_simultaneous_return {I : Type*} [Finite I]
    (rate : I → ℝ) (bound : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, bound ≤ n ∧ ∀ i : I, ∃ k : ℤ, |(n : ℝ) * rate i - k| < ε := by
  classical
  let x (n : ℕ) (i : I) := Int.fract ((n : ℝ)*rate i)
  have compact : IsCompact (Set.pi Set.univ (fun _ : I => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have inBox (n : ℕ) : x n ∈ Set.pi Set.univ (fun _ : I => Set.Icc (0 : ℝ) 1) := by
    intro i _
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨a, _, f, hmono, hf⟩ := compact.isSeqCompact inBox
  have close (i : I) : ∀ᶠ n in atTop, |x (f n) i - a i| < ε/2 := by
    have coord := tendsto_pi_nhds.mp hf i
    simpa only [Function.comp_apply, Real.dist_eq] using
      (Metric.tendsto_atTop.mp coord (ε/2) (by positivity)
        |> fun ⟨N, hn⟩ => eventually_atTop.mpr ⟨N, hn⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr close)
  let u := f N
  let v := f (N+bound)
  have hdiff : u + bound ≤ v := by
    have inc (k : ℕ) : f N + k ≤ f (N+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hh : f (N+k) < f (N+(k+1)) := hmono (by omega)
        omega
    exact inc bound
  refine ⟨v-u, by omega, fun i => ?_⟩
  let k : ℤ := ⌊(v : ℝ)*rate i⌋ - ⌊(u : ℝ)*rate i⌋
  refine ⟨k, ?_⟩
  have he : ((v-u : ℕ) : ℝ) * rate i - (k : ℝ) = x v i - x u i := by
    rw [Nat.cast_sub (show u ≤ v by omega)]
    simp only [k, x, Int.cast_sub, Int.fract]
    ring
  rw [he]
  have eq : x v i - x u i = (x v i-a i) - (x u i-a i) := by ring
  rw [eq]
  apply (abs_sub _ _).trans_lt
  have h₁ := hN (N+bound) (Nat.le_add_right N bound) i
  have h₂ := hN N le_rfl i
  linarith

end PrimeMerge

#print axioms PrimeMerge.arbitrarily_large_simultaneous_return
