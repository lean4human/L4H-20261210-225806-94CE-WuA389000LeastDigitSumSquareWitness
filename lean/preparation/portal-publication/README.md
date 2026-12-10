# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wu’s conjecture on the least simultaneous digit-sum witness (OEIS A389000)

## Original statement

    Prove that for every nonnegative integer $m$,
    $$
    a(9m+5)=2\cdot 10^{2m+1}-1.
    $$

## Source or original work

    Chai Wah Wu, OEIS A389000, FORMULA, conjecture dated October 1, 2025. The sequence entry credits Arjun Maneesh Agarwal as its author.

## Definitions and assumptions

    For each nonnegative integer $x$, let $s_{10}(x)$ be the sum of its decimal digits. For each positive integer $n$, let $a(n)$ be the least positive integer $k$ for which both $n\mid s_{10}(k)$ and $n\mid s_{10}(k^2)$. If no such $k$ exists, set $a(n)=-1$.
