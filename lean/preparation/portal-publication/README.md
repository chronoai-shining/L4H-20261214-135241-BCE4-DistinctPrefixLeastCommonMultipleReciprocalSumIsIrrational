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

## Source attribution

Authors: Paul Erdős

Location: The Fibonacci Quarterly, vol. 12, no. 4 (1974), p. 335. In the letter dated January 1, 1973, use the primed series and its counting rule after “All I can show is that”.

Paul Erdős reported the irrationality of the series taken over distinct prefix least common multiples in his 1973 letter, published in 1974. The letter gives the statement and its counting rule. A complete written proof remains to be located.

Previous manuscript commit: `bf06761eaec509c8429651ec881822bf3d4ca02f`

## 中文题名

Erdős 第 269 题变体（不同前缀最小公倍数的倒数和为无理数）

## 中文题面

给定任意有限素数集 $P$，假设 $|P|\ge 2$。令 $a_1<a_2<\cdots$ 严格递增地枚举所有素因子均属于 $P$ 的正整数。对每个 $n\ge 1$，设 $L_n=\operatorname{lcm}(a_1,\ldots,a_n)$。令 $D=\{L_n:n\ge 1\}$ 为所有不同的前缀最小公倍数构成的集合。

实数级数
$$\sum_{d\in D}\frac{1}{d}$$
的和是无理数。$D$ 中每个值只贡献一项，在该值首次作为前缀最小公倍数出现时计入。

## 中文假设

枚举从 $a_1=1$ 开始，因为 $1$ 没有素因子。第一个前缀给出 $L_1=1$，因此计入 $1/L_1=1$ 这一项。每个 $L_n$ 都是在自然数中对一个非空前缀取最小公倍数。

## 中文来源说明

Paul Erdős，《致编辑的信》，The Fibonacci Quarterly 第 12 卷第 4 期（1974 年），第 335 页。Erdős 在署于 1973 年 1 月 1 日的信件末段报告该结果。有限素数集的大小条件沿用 1988 年第 106 页对相关主猜想的重述。

## Mathematical value

The proposition fixes the prime-set hypotheses and counts a reciprocal at the first occurrence of each prefix least common multiple. A machine-checked proof would verify the reported irrationality for every admissible finite set of primes.

## 中文价值说明

命题固定素数集的条件，并在每个前缀最小公倍数首次出现时计入其倒数。机器核验的证明可验证原文对所有符合条件的有限素数集所报告的无理性。
