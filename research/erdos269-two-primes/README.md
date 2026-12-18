# The distinct prefix-LCM series for two primes

Erdős reports the irrationality of the series over distinct prefix least common multiples in his 1973 letter, published in *The Fibonacci Quarterly* 12 (1974), p. 335. The theorem `erdos269_distinct_two_primes` uses the Lean4Human target's smooth-number enumeration, running LCM and first-occurrence filter for every prime set of cardinality two. The admitted theorem allows any finite prime set of cardinality at least two. [Problem and source history](https://www.erdosproblems.com/269) · [Frozen statement](https://github.com/lean4human/L4H-20261214-135241-BCE4-DistinctPrefixLeastCommonMultipleReciprocalSumIsIrrational/blob/a343f0bb891b0bad4cf44e7d43765ec8bc2736fd/lean/targets/proposition/Target.lean)

For two primes, each change in the prefix LCM occurs when the enumeration reaches the next power of one of the primes. Each change multiplies the previous LCM by that prime. After removing the initial term 1, the series is therefore a sum of reciprocals of running products along the increasing merge of the prime powers.

If this sum were rational, its normalized tails would be rational numbers with a common denominator in a fixed bounded interval. The two possible next primes give disjoint tail intervals, so equal tails force equal subsequent primes. The finite set of tail values would give an eventually periodic word. The greedy merge keeps the difference of the two cumulative logarithms bounded. A periodic block would therefore give equality between positive powers of distinct primes, which is impossible.

The separate Conjectures.io receipt verifies irrationality for the series that counts every prefix, including repeated denominators. [Conjectures.io receipt](https://conjectures.io/results/c16c51a8-730f-4a9c-8f3c-b6d417249936)

## Replay

Use the topic's Lean 4.35.0 environment with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, with that environment built, run

```sh
topic_root="$PWD"
paths="$(cd lean/environment && lake env printenv LEAN_PATH)"
cd "$topic_root/research/erdos269-two-primes"
export LEAN_PATH="$PWD:$paths"
for name in TwoLetterCantor RationalOrigin PrimeMergeBalance TwoPrimeIrrational GeometricTails GreedyPrimeMerge PrefixHeight PowerEvents DistinctSeries ExactTwoPrime
do
  elan run leanprover/lean4:v4.35.0 lean --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit
done
```

The final audit lists `propext`, `Classical.choice` and `Quot.sound`. The original research materials in this directory are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
