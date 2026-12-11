# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Braun–Etzion–Vardy conjecture on the largest complement domain

## Original statement

    Let $\mathcal P_q(n)$ be the set of all linear subspaces of $\mathbb F_q^n$. For the standard coordinate dot product, write
    $$
    X^\perp=\left\{y\in\mathbb F_q^n:\sum_{i=1}^n x_i y_i=0\ \text{for every }x\in X\right\},
    \qquad
    \mathcal V_q(n)=\{X\in\mathcal P_q(n): X\cap X^\perp=\{0\}\}.
    $$
    Is it true for every prime power $q$ and every dimension $n$ that $\mathcal V_q(n)$ has maximum cardinality among subsets of $\mathcal P_q(n)$ admitting a complement? The conjecture asserts that $\mathcal V_q(n)$ admits a complement and that $|\mathcal U|\leq |\mathcal V_q(n)|$ for every $\mathcal U\subseteq\mathcal P_q(n)$ admitting a complement. The authors prove that a complement exists on $\mathcal V_q(n)$ in Theorem Five.

## Source or original work

    Michael Braun, Tuvi Etzion and Alexander Vardy, Linearity and Complements in Projective Space, first arXiv version, Section Five, third open problem, printed page fifteen. The authors also state the conjecture in Section Two on printed page five.

## Definitions and assumptions

    Here $q$ is any prime power and $n$ is a nonnegative integer. Write $d_S(X,Y)=\dim X+\dim Y-2\dim(X\cap Y)$ for the subspace distance and $\mathcal U_k=\{X\in\mathcal U:\dim X=k\}$. A complement on $\mathcal U$ is a function $f:\mathcal U\to\mathcal U$ satisfying all four conditions.
    1. $X\cap f(X)=\{0\}$ and $X+f(X)=\mathbb F_q^n$ for every $X\in\mathcal U$.
    2. For every integer $0\leq k\leq n$, the restriction of $f$ is a bijection from $\mathcal U_k$ onto $\mathcal U_{n-k}$.
    3. $f(f(X))=X$ for every $X\in\mathcal U$.
    4. $d_S(f(X),f(Y))=d_S(X,Y)$ for every $X,Y\in\mathcal U$.
