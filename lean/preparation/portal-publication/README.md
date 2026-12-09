# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ayyer–Singla’s partition function formula for squarefree moduli

## Original statement

    Let $K$ be the set of prime divisors of $m$. For $S\subseteq K$, put
    $$
    m_S=\prod_{p\in S}p,\qquad u_S=\prod_{p\in S}(p-1),\qquad
    L_S(X)=m_S-u_S+u_S X,\qquad g_S=\gcd(m_S,u_S).
    $$
    Ayyer and Singla observed that the partition function, their term for the least common denominator of the stationary probabilities, seems to be $\prod_{\varnothing\ne S\subseteq K}L_S(X)$. The product includes $S=K$ when $K$ is nonempty.
    
    Determine the least common denominator under the rational and integer coefficient conventions. Show that the monic least common denominator over $\mathbb Q[X]$ is
    $$
    D_{\mathbb Q}(X)=\prod_{\varnothing\ne S\subseteq K}\frac{L_S(X)}{u_S}
    $$
    and that the positive-leading least common denominator over $\mathbb Z[X]$ is
    $$
    D_{\mathbb Z}(X)=g_K\prod_{\varnothing\ne S\subseteq K}\frac{L_S(X)}{g_S}.
    $$
    For $A=\mathbb Q$ or $\mathbb Z$, this means that $D_A$ clears the stationary probabilities over $A$ and divides every other polynomial in $A[X]$ that clears them. In particular, the printed product gives the rational least common denominator up to a nonzero rational factor. For $m=1$, both products are empty and both denominators are $1$.

## Source or original work

    Arvind Ayyer and Pooja Singla, Random motion on finite rings, I: commutative rings, arXiv:1605.05089v4 (2019), DOI 10.1007/s10468-019-09864-w. §7, p. 23 (PDF p. 23), first full paragraph, the squarefree empirical observation and its unnumbered product display.

## Definitions and assumptions

    Let $m$ be a positive squarefree integer, $R=\mathbb Z/m\mathbb Z$, and $0<\alpha\le 1$. From $y\in R$ the chain adds a uniform element of $R$ with probability $\alpha$, or multiplies by a uniform element of $R$ with probability $1-\alpha$. Its transition probability is
    $$
    P_\alpha(y,x)=\frac{\alpha\,|\{r\in R:y+r=x\}|}{m}
    +\frac{(1-\alpha)\,|\{r\in R:yr=x\}|}{m}.
    $$
    The unique stationary probability vector $\pi_\alpha$ has nonnegative entries, $\sum_{x\in R}\pi_\alpha(x)=1$, and $\pi_\alpha(x)=\sum_{y\in R}\pi_\alpha(y)P_\alpha(y,x)$ for all $x\in R$. A polynomial $D\in A[X]$ clears the probabilities over $A$ if for each $x\in R$ there is a single $N_x\in A[X]$ with $D(\alpha)\pi_\alpha(x)=N_x(\alpha)$ throughout $0<\alpha\le 1$.
