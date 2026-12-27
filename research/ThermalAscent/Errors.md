# Sharp inverse error bounds for three radius measurements

The [inverse model](Inversion.md) gives two useful constants for measurement
errors. The change in the first increment $u$ is at most $8/5$ times the
largest change in the three observations. The corresponding factor for the
initial fourth power $I$ is $13/5$. **Every distinct pair of admissible data
sets satisfies both inequalities strictly.** A single family approaches both
bounds, even while the change in the data tends to zero.

Here the observations are fourth powers of radii at three equally spaced
times after a known release. Both sets use the same times. For the first
write

$$
 (p,q,r)=(I+u,\ I+(z+1)u,\ I+z^2u),\qquad I\ge0,\quad u>0,\quad 2\le z\le3.
$$

The transformed frequency is $z=1+2\cos\theta$. Its lower endpoint places
the last sample at the end of ascent, and its upper endpoint includes
uniform fluid. Write $p',q',r'$ for the second set with parameters
$J,v,w$. In this note $w$ denotes a second dimensionless frequency parameter. Use $\Delta p=p'-p$ and similarly for the other readings.
Let $\varepsilon=\max(|\Delta p|,|\Delta q|,|\Delta r|)$.

## What knowing the two transformed frequencies buys

At given values of $z,w$, the exact joint bounds are

$$
 |v-u|\le C(z,w)\varepsilon,\qquad
 |J-I|\le (1+C(z,w))\varepsilon,
$$

$$
 C(z,w)=
 \begin{cases}
 \displaystyle\frac{2(z+w)}{1+zw} & z\ne w,\\[5pt]
 \displaystyle\frac{2}{z^2-1} & z=w.
 \end{cases}
$$

Both factors are attained by the same two data sets for each fixed pair.
For example, the following readings have $z=2$ in the first set.

| $w$ | $(p,q,r)$ | $(p',q',r')$ | $\varepsilon$ | $\lvert v-u\rvert/\varepsilon$ | $\lvert J-I\rvert/\varepsilon$ |
| ---: | --- | --- | ---: | ---: | ---: |
| $2$ | $(3,9,12)$ | $(6,8,9)$ | $3$ | $2/3$ | $5/3$ |
| $3$ | $(8,24,32)$ | $(23/2,41/2,71/2)$ | $7/2$ | $10/7$ | $17/7$ |

If each data set lies within $\rho$ of the same reported readings in
fourth-power units, use $\varepsilon\le2\rho$. A bound on radius itself
must first be converted to bounds on fourth powers. The claim assumes
both triples are admissible, so it does not specify how to fit inconsistent
data.

### Finite differences

Apply the linear expression $(1-z-w)p+(z+w)q-r$ to either data set.
The coefficient of $I$ or $J$ vanishes. The coefficient of the increment
at parameter $t$ is $1+(z+w)t-t^2$, which equals $1+zw$ at both $z$ and
$w$. Subtraction gives the exact identities

$$
 \begin{aligned}
 (1+zw)(v-u)&=(1-z-w)\Delta p+(z+w)\Delta q-\Delta r,\\
 (1+zw)(J-I)&=(zw+z+w)\Delta p-(z+w)\Delta q+\Delta r.
 \end{aligned}
$$

The triangle inequality gives the stated factors for distinct parameters.
When $z=w$, the change vector lies in a plane. In particular
$(z^2-1)(v-u)=\Delta r-\Delta p$, so the first and last readings
alone give the smaller factor $2/(z^2-1)$. Also $J-I=\Delta p-(v-u)$.

### Equality examples

Suppose first that $z<w$. Choose

$$
 I=0,\quad u=w^2-1,\quad v=z^2-1,\quad
 d=\frac{(w-z)(1+zw)}2,\quad J=u-v+d.
$$

Here $u>v>0$, $J>0$ and the changes are $(d,-d,d)$. Indeed both triples
have the same value of $r-p$, and the change in $q-p$ is $-2d$.
Thus $\varepsilon=d$ and $(u-v)/d=2(z+w)/(1+zw)$. Interchange the data
sets if $w<z$.

For $z=w$, use $I=0$, $u=3$, $v=1$, $d=z^2-1$ and $J=d+2$.
The changes are $(d,d-2z,-d)$. Since $d\ge z$, the middle change is
within the same error budget. These data attain both diagonal factors.
Adding a common positive constant to $I$ and $J$ shifts all six readings
equally, so equality is also possible with two positive launch radii.

The discontinuity at equal parameters reflects a change in the allowed
directions of measurement error. For $z=w$ the middle change follows from
the other two. For arbitrarily close but distinct parameters the alternating
changes above are possible, at arbitrarily small scale.

## Uniform sharpness and the zero-volume endpoint

On the diagonal $C\le2/3$. Elsewhere the positive difference

$$
 8(1+zw)-10(z+w)=8(z-2)(w-2)+6(z+w-4)>0
$$

shows $C<8/5$. Strict inequalities against the uniform constants now follow
for every $\varepsilon>0$. If $\varepsilon=0$ both reconstructions coincide.

To see why the constants cannot decrease, fix the first readings at
$(1,3,4)$, with $z=2$, $I=0$, $u=1$. Set $w=2+t$ for $0<t<1$ and divide
the distinct-parameter example by $w^2-1$. The new readings are
$(1+d,3-d,4+d)$ with

$$
 d=\frac{t(5+2t)}{2(w^2-1)},\qquad
 v=\frac{3}{w^2-1},\qquad J=1-v+d.
$$

Then $0<d<t$ and

$$
 \frac{1-v}{d}=\frac{2(4+t)}{5+2t}
 =\frac85-\frac{6t}{5(5+2t)},\qquad
 \frac{J}{d}=1+\frac{1-v}{d}.
$$

The two limits give $8/5$ and $13/5$. The change in launch **radius**
here is $J^{1/4}$, asymptotic to $(13d/5)^{1/4}$. Thus even local
bounds at the zero-volume release cannot replace the fourth root by a
larger exponent with a fixed constant.

## Formal scope

[Errors.lean](Errors.lean) imports [Inversion.lean](Inversion.lean).
It proves the secant identities, the pairwise and uniform bounds, the
strict inequality for every fixed parameter pair, the alternating
construction, simultaneous attainment and arbitrarily small perturbations
of the fixed first triple. The conversion back to radius, the common
positive shift and the interpretation of the diagonal jump are analytical
consequences described here.
