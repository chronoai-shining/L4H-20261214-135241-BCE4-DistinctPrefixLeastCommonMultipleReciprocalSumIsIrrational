# Irrationality of the distinct prefix-LCM series

The Lean theorem `erdos269_distinct_three_primes` proves irrationality for every prime set of cardinality three using the admitted definitions. The distinct-denominator result is attributed to Erdős's 1973 letter, published in *The Fibonacci Quarterly* 12 (1974), p. 335. [Erdős Problem 269](https://www.erdosproblems.com/269) · [Frozen Lean statement](https://github.com/lean4human/L4H-20261214-135241-BCE4-DistinctPrefixLeastCommonMultipleReciprocalSumIsIrrational/blob/a343f0bb891b0bad4cf44e7d43765ec8bc2736fd/lean/targets/proposition/Target.lean)

Each new prime power multiplies the preceding prefix LCM by its prime. Removing the initial term 1 leaves a sum of reciprocals of running products in the word formed by merging positive prime powers. The Lean reindexing applies to all nonempty finite prime sets.

For three primes, take logarithms. The three progressions of positive multiples of the logarithms have a common limiting alignment at their origins. Distinct prime powers forbid any other coincidences. Compactness of the cube gives arbitrarily late simultaneous approximations to the origins. A second approximation produces reflected offsets, giving two finite stretches with identical letters before and after three consecutive letters whose orders are reversed. This works with margins of any prescribed length.

Under rationality, normalized tails have integer numerators in a fixed bounded interval. The recurrence multiplies a difference by at least two each time both stretches use the same next prime. Long identical margins therefore force the same state before and after the reversed blocks. For the orders `a,b,c` and `c,b,a`, the two recurrences give a difference of `(a-c)(b+1)D` for common denominator `D`. This is nonzero.

Four distinct primes can have equal finite reciprocal-product sums in reverse order. Lean verifies the example `53,3,13,43` in `ReverseBlock.lean`. The problem forum also discusses a separate three-prime obstruction for the series that counts every prefix. [Forum discussion](https://www.erdosproblems.com/forum/thread/269)

## Even cardinality with 2 in the prime set

The theorem `erdos269_distinct_even_prime_sets_containing_two` proves irrationality of the same series for every even-cardinality prime set containing 2. The window argument gives reversed central blocks of any size with the same surrounding words. The two blocks have the same product. The affine recurrence offset is the sum of the suffix products, including the empty suffix and excluding the whole block. Every suffix containing 2 is even. The number of odd suffixes changes parity under reversal because the block length is even and there is exactly one even prime. The distinct offsets contradict equality of the states immediately before and after the two blocks.

The full statement also covers prime sets of even cardinality that omit 2 and odd-cardinality sets of size at least five. Those cases remain open in this formalization.

## Replay

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the topic root, with the pinned environment built, run

```sh
topic_root="$PWD"
paths="$(cd lean/environment && lake env printenv LEAN_PATH)"
cd "$topic_root/research/erdos269-three-primes"
export LEAN_PATH="$PWD:$paths"
for name in GeneralPrefixHeight HeightSteps GeneralPowerEvents GeneralDenominators ScaledTails GeneralSeries SimultaneousReturn LogPowerClocks ClockPhases StableClockOrder PhaseWindows ClockRanking WindowWords PowerLabels WindowRealization ClockWindowBounds WindowMargins ThreePrimeWord ExactThreePrime ReverseBlock EvenPrimeReversal GeneralReversedWindow ExactEvenPrimesContainingTwo
do
  elan run leanprover/lean4:v4.35.0 lean --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit
done
```

The final audit lists `propext`, `Classical.choice` and `Quot.sound`. The original research materials in this directory are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
