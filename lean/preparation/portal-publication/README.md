# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Least counterexample length for the quantum MacWilliams extension property

## Original statement

    For each prime power $q$, determine the least positive length $n$ at which the quantum MacWilliams extension property fails for the coordinate group $\operatorname{Sp}(2,q)$ in Mahmoud's definition.
    
    A counterexample at length $n$ consists of two trace-symplectically self-orthogonal additive codes $C,D\leq A_q^n$ and an additive bijection $f:C\to D$ that satisfies $\operatorname{wt}(f(u))=\operatorname{wt}(u)$ for every $u\in C$ and has no monomial extension as defined below. All such codes are eligible, including codes with identically zero coordinates.
    
    Prove the following explicit answer for $q=p^m$, with $p$ prime and $m\geq 1$.
    $$
    n_{\min}(p^m)=
    \begin{cases}
    1 & \text{if } m>1,\\
    3 & \text{if } m=1 \text{ and } p\in\{2,3\},\\
    2 & \text{if } m=1 \text{ and } p\geq 5.
    \end{cases}
    $$
    Each claimed least length requires a counterexample at that length and extension for every eligible isometry at every shorter positive length.

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, arXiv preprint, 2026. Page twelve, the opening question in item two of the open problems subsection of the discussion.

## Definitions and assumptions

    Write $q=p^m$, where $p$ is prime and $m\geq 1$, and put $A_q=\mathbb F_q^2$. Additive codes are $\mathbb F_p$-linear subspaces of $A_q^n$. For $u=((a_i,b_i))_{i=1}^n$ and $v=((a_i',b_i'))_{i=1}^n$, the trace-symplectic pairing is
    $$
    \langle u,v\rangle=\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}\!\left(\sum_{i=1}^n(a_i b_i'-a_i'b_i)\right).
    $$
    A code is self-orthogonal when that pairing vanishes for every pair of its words. The Hamming weight $\operatorname{wt}(u)$ is the number of nonzero coordinates of $u$.
    
    A monomial extension of $f$ consists of a permutation $\pi$ of the $n$ coordinates and matrices $\tau_i\in\operatorname{SL}(2,\mathbb F_q)=\operatorname{Sp}(2,q)$ for all $i$, with $(f(u))_i=\tau_i u_{\pi^{-1}(i)}$ for every $u\in C$ and every coordinate $i$.
