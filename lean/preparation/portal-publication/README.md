# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Characterization of extension-critical prefix-normal words

## Original statement

    Which prefix-normal binary words cease to be prefix normal when a $1$ is appended? The explicit characterization to establish is the following. Given a binary word $w$ and $t\ge 0$, put $n=|w|+t$ and let $w$ have $m$ ones at zero-based positions $a_0<\cdots<a_{m-1}$. Define $B(w)=\max(\{0\}\cup\{a_i+a_{m-i}:1\le i<m\})$.
    
    Then $w0^t$ is extension-critical if and only if $a_i+a_j\le a_{i+j}$ for all $i,j\ge0$ with $i+j<m$, and either $m=0$ and $n>0$, or $n<B(w)$. For a nonempty word ending in $1$ with superadditive one positions, this gives exactly the critical trailing zero lengths $0\le t<B(w)-|w|$.

## Source or original work

    Duncan Adamson, Moritz Dudey, Pamela Fleischmann and Annika Huch, Word Chain Generators for Prefix Normal Words, arXiv:2508.19619v1, 27 August 2025. §3, PDF p. 14, paragraph immediately after Lemma 22. “And what are the characteristics of words where this is not possible?” The preceding sentence refers to appending 1 while preserving prefix normality.

## Definitions and assumptions

    Words are finite over $\{0,1\}$ and may be empty. A word is prefix normal when every contiguous factor has at most as many ones as the prefix of the same length. A word $u$ is extension-critical when $u$ is prefix normal and $u1$ fails prefix normality. The notation $0^t$ means $t$ consecutive zeros. If $m=0$, the position inequalities are vacuous. If $m<2$, $B(w)=0$.
