# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, Equation (38) on Fishburn permutations avoiding 321

## Original statement

    Write a permutation of $[n]=\{1,\ldots,n\}$ as $\pi_1\cdots\pi_n$. It is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if it has no subsequence of the same length and relative order as that pattern. Let $F_n(321,1243)$ be the set of Fishburn permutations avoiding both $321$ and $1243$, and let $F_n(321,2134)$ be the set of Fishburn permutations avoiding both $321$ and $2134$.
    
    Egge conjectured that for every integer $n\ge 2$,
    
    $$|F_n(321,1243)|=|F_n(321,2134)|=n^2-3n+4.$$

## Source or original work

    Eric S. Egge, Pattern-Avoiding Fishburn Permutations and Ascent Sequences, arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.17, equation (38), p. 39. Definitions in §1, pp. 1 and 3. Du and Zhang proved the two formulas in Theorems 2.1 and 2.4.

## Definitions and assumptions

    The length $n$ is an integer with $n\ge 2$. Both classes consist of permutations of $\{1,\ldots,n\}$ satisfying the Fishburn condition. Classical occurrences may use nonconsecutive positions.
