# Choosing modes when the coefficients can also change

With a fixed number of modes the smallest squared error comes from
retaining the leading odd modes with their original coefficients.
Choosing later modes and refitting their amplitudes cannot recover
the information lost by removing an earlier mode. The same calculation
puts a quantitative limit on how many modes can be missing from a
near-optimal fit.

## From signed coefficients to a single approximation problem

Let $k_j=(2j+1)\pi/2$ and $j\ge0$. The [beam theorem](../../library/PhyslibExt/Elasticity/ParabolicSineCoefficients.lean#L95-L97)
and [pluck theorem](../../library/PhyslibExt/ClassicalMechanics/WaveEquation/MidpointPluck.lean#L151-L160)
are stated with different length conventions. [Coefficients.lean](Coefficients.lean)
expresses both in terms of $k_j$. At mode $2j+1$ the coefficients satisfy

$$
 b_j=-\frac{1}{10k_j^3},\qquad c_j=\frac{\sin k_j}{5k_j^2}
     =-2k_j\sin k_j\, b_j .
$$

All positive even modes vanish. On the left half of the string,
multiplying the slope of the retained displacement by ten gives a cosine
polynomial. The target is one. At beam coordinate $(1-y)/2$, multiplying
the curvature by five gives the same polynomial. [Physical.lean](Physical.lean)
treats the reflections and the integrals on both full intervals.

For a finite index set $S$ and arbitrary real weights $a_j$ put

$$
 L(S,a)=\int_0^1\left(1-\sum_{j\in S}a_j\cos(k_j y)\right)^2\,dy,\qquad
 a_j^*=\frac{2\sin k_j}{k_j}.
$$

The [Gram matrix](Profile.lean#L170-L184) is half the identity and
the integral of $\cos(k_jy)$ is $a_j^*/2$. Expanding and completing
one square per retained coefficient gives the [loss formula](Loss.lean)

$$
 L(S,a)=1-\frac{8}{\pi^2}\sum_{j\in S}\frac1{(2j+1)^2}
        +\frac12\sum_{j\in S}(a_j-a_j^*)^2 .
$$

The last term vanishes exactly for agreement on $S$. Coefficients outside
the support have no effect. The factor $1/2$ comes from integrating the
squared cosine on the half string. This derivation uses only finite sums.

## Exact penalty for a wrong support

Let $P_m=\{0,\ldots,m-1\}$ and $T_m=\sum_{j\ge m}(2j+1)^{-2}$.
For $|S|=m$ and $|S\setminus P_m|\ge k$,
[the support theorem](Best.md) gives

$$
 L(S,a)\ge
 \frac8{\pi^2}(T_m+D_{m,k})+\frac12\sum_{j\in S}(a_j-a_j^*)^2,\qquad
 D_{m,k}=T_{m-k}-2T_m+T_{m+k}.
$$

The first term is exact for $S=P_{m-k}\cup\{m,\ldots,m+k-1\}$.
Equality in the displayed inequality requires precisely this support.
To attain the minimum over both support and coefficients, use $a_j^*$
on this support. A measured loss strictly below the first term certifies
fewer than $k$ replacements. The [joint proof](Coupling.lean#L65-L107)
covers arbitrary weights, zero retained modes and complete replacement.

For example, suppose a two-mode fit has lost at least one of the first two
odd modes. Its best possible support uses physical modes 1 and 5. The loss
is at least $1-(8/\pi^2)(1+1/25)$. A smaller error proves that the fit
retained both modes 1 and 3. This conclusion uses the cosine family above
and squared error. It makes no minimax claim for freely fitted displacement
amplitudes.

## Numerical checks

[energy.py](energy.py) evaluates the physical derivatives at two quadrature
resolutions for 25 cutoffs, splitting the integral at the string corner.
It separately recovers coefficients by quadrature, perturbs them and
tests 163 supports on the first eight odd modes. The optimal support after
subtracting the coefficient penalty occurs in 15 cases. The script uses
fixed random seeds and checks the numerical tolerances explicitly.
[check_best.py](check_best.py) verifies the support inequalities and
equality cases using exact fractions.
