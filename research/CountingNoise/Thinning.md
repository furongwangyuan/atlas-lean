# Mean and variance after binomial thinning

Suppose each of $X$ counted items is retained independently with probability $p\in[0,1]$. Given $X=n$, the generating polynomial of the retained count is $(1-p+pz)^n$. Averaging over $n$ gives the affine substitution

$$
 (T_p f)(z)=f(1+p(z-1)).
$$

[Thinning.lean](Thinning.lean#L26-L69) studies the substitution for any complex $p$ and any $f$ analytic at one. Assume $f(1)\ne0$ when using normalized coefficients. The map inside $f$ fixes one, so a local generating series near one suffices. The value at one is preserved.

## The two coefficients

Write $m=f'(1)/f(1)$ and $v=(f''(1)+f'(1))/f(1)-m^2$. Differentiating in a neighborhood of one, then evaluating at one, gives

$$
 (T_p f)'(1)=pf'(1),\qquad (T_p f)''(1)=p^2 f''(1).
$$

The neighborhood identity justifies the second differentiation. Substitution into the definitions yields the [transformed coefficients](Thinning.lean#L75-L114)

$$
 m_p=pm,\qquad v_p=p^2v+p(1-p)m,\qquad v_p-m_p=p^2(v-m).
$$

For $L_p(s)=\operatorname{Log}((T_pf)(e^s)/f(1))$ the principal logarithm is taken near its argument one. Applying the [imported local theorem](../../library/MathlibExt/Combinatorics/Enumerative/AnalyticMeanVarianceLocal.lean) gives $L_p(0)=0$, $L_p'(0)=m_p$ and $L_p''(0)=v_p$.

[The real moment statement](Thinning.lean#L129-L163) assumes measurable natural-valued variables with local generating series equal to $f$ and $T_pf$, respectively. It identifies their actual expectations and variances using the imported theorem twice. The variables may live on different probability spaces. The independent retention experiment explains the substitution analytically. The formal moment statement starts from the two local series identities.

## Composition and recovery

Applying the substitution twice multiplies the parameters, $T_p T_q=T_{pq}$. At $p=1$ nothing changes. At $p=0$ the output is constant and all information beyond $f(1)$ is lost. For known $p\ne0$, [inverting the coefficients](Thinning.lean#L117-L126) gives

$$
 m=\frac{m_p}{p},\qquad
 v=\frac{v_p-(1-p)m_p}{p^2}.
$$

The algebraic inverse is $T_{1/p}$. Recovering a probability law requires compatibility of the observed law with thinning. For example, applying $T_2$ to $z$ gives $2z-1$, whose constant coefficient is negative.

## A finite check

Take $\Pr(X=0)=2/3$ and $\Pr(X=3)=1/3$. The input mean is one and the variance is two. At $p=1/2$,

$$
 T_{1/2}\left(\frac{2+z^3}{3}\right)
 =\frac{17+3z+3z^2+z^3}{24}.
$$

Direct summation gives mean $1/2$ and variance $3/4$. The transformed variance exceeds $p^2v$ by $1/4$, the contribution from random retention.

Run `python3 -IB thinning.py` in this directory. The [exact replay](thinning.py) enumerates binary retention outcomes and independently expands the polynomial by the binomial theorem. It also checks all 70 laws on counts zero through four with masses in multiples of $1/4$, at five retention probabilities. The checks include 350 transformations, 280 inversions and 1,750 compositions using rational arithmetic.
