# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rather's Problem 1 on independence polynomials of three-prime zero-divisor graphs

## Original statement

    Prove that $I(G,x)$ is unimodal and log-concave. Show that there is an integer $m$ with $0\le m\le d$ such that 
    
    $$a_0\le\cdots\le a_m\ge\cdots\ge a_d,$$
    
    and that $a_k^2\ge a_{k-1}a_{k+1}$ for every $1\le k<d$.

## Source or original work

    Bilal Ahmad Rather, Combinatorial and analytic aspects of independence polynomials of zero divisor graphs, arXiv:2606.04789v1 (3 June 2026). §4, p. 24 (printed and PDF), Problem 1, the last paragraph on the page.

## Definitions and assumptions

    Let $p<q<r$ be primes and set $R=\mathbb{Z}/(pqr)\mathbb{Z}$. Let $G=\Gamma(R)$ be the simple graph whose vertices are the nonzero elements $u\in R$ with $uv=0$ for some nonzero $v\in R$. Two distinct vertices are adjacent exactly when their product in $R$ is zero. For each $k$, let $a_k$ count the independent sets of $k$ vertices in $G$. If $d$ is the independence number of $G$, the independence polynomial is $I(G,x)=\sum_{k=0}^{d} a_k x^k$.
