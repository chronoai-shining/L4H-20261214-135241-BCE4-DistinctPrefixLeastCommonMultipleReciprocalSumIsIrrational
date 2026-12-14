# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 269 variant on the irrationality of the sum of reciprocals of distinct prefix least common multiples

## Original statement

    For every finite set $P$ of primes with $|P|\ge 2$, let $a_1<a_2<\cdots$ enumerate all positive integers whose prime divisors belong to $P$. For each $n\ge 1$, set $L_n=\operatorname{lcm}(a_1,\ldots,a_n)$. Let $D=\{L_n:n\ge 1\}$ be the set of distinct prefix least common multiples.
    
    The real series
    $$\sum_{d\in D}\frac{1}{d}$$
    has irrational sum. Each value in $D$ contributes a single term, at its first occurrence in the sequence of prefix least common multiples.

## Source or original work

    Paul Erdős, Letter to the Editor, The Fibonacci Quarterly 12 (1974), no. 4, p. 335. In the letter dated January 1, 1973, Erdős reports the result in the closing paragraph. The finite-set size condition follows the related 1988 restatement of the main conjecture on p. 106.

## Definitions and assumptions

    The enumeration starts at $a_1=1$ because $1$ has no prime divisors. The first prefix gives $L_1=1$, so the term $1/L_1=1$ is included. Each $L_n$ is the least common multiple in the natural numbers of a nonempty prefix.
