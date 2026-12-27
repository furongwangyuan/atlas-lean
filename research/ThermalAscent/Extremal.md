# Why the amplitude error constant is sharp

The [three-reading reconstruction](Inversion.md) determines the amplitude
$K$ from the first increment of the fourth power of radius. For a sampling
interval $\Delta$ the recovered quantity is

$$
 \Delta^2 K = u W(z),\qquad
 W(z)=\frac{1}{\operatorname{sinc}^2(\frac12\arccos((z-1)/2))}.
$$

Here $z\in[2,3]$, $\operatorname{sinc}(x)=\sin(x)/x$ for $x\ne0$ and
$\operatorname{sinc}(0)=1$. Two admissible triples of fourth powers have
the form

$$
 (I+u,I+(z+1)u,I+z^2u),\qquad
 (J+v,J+(w+1)v,J+w^2v),
$$

with $I,J\ge0$ and $u,v>0$. Write $d$ for the largest absolute change
in the three readings. The [upper bound](Amplitude.lean) uses the
[weight estimates](Curvature.lean). We show how to approach its constant

$$
 C_*=\frac{2\pi^2}{45}+\frac{4\pi}{5\sqrt3}
$$

with arbitrarily small errors about a single fixed triple. Every pair
with $d>0$ satisfies the uniform bound strictly.

## Equality for each fixed pair of parameters

For $z<w$, the coefficient multiplying $d$ is

$$
 C(z,w)=\frac{2(z+w)W(z)+2(z^2-1)(W(z)-W(w))/(w-z)}{1+zw}.
$$

Indeed the [increment bounds](Errors.md) and the weighted secant bound
give $|u-v|\le 2(z+w)d/(1+zw)$ and $v(w-z)\le2(z^2-1)d/(1+zw)$.
The weight is positive and nonincreasing, so applying these bounds to
$(u-v)W(z)+v(W(z)-W(w))$ gives the claim.

Both inequalities are equalities with compatible signs for

$$
 I=0,\quad u=w^2-1,\quad v=z^2-1,\quad
 d=\frac{(w-z)(1+zw)}{2},\quad J=u-v+d .
$$

The observations change by $(d,-d,d)$. Since $u>v$, the first contribution
to $uW(z)-vW(w)$ is strictly positive. The second is nonnegative. Hence
the absolute difference divided by $d$ is exactly $C(z,w)$. For instance
$z=2,w=3$ gives $(16\pi^2/9-6)/7$.

For $z=w$ the amplitude changes by $W(z)$ times the change in $u$.
The optimal diagonal factor is therefore $2W(z)/(z^2-1)$, attained by
the same pair as in the [equal-parameter example](Errors.md). This
distinction matters when taking a limit through distinct parameters.

## The limiting family

Set $z=2$ and $2<w<3$. Divide both triples by $w^2-1$. The first becomes
$(1,3,4)$, the second $(1+\varepsilon,3-\varepsilon,4+\varepsilon)$,
where

$$
 \varepsilon=\frac{(w-2)(1+2w)}{2(w^2-1)},\qquad 0<\varepsilon<w-2.
$$

The first increment of the second triple is now $3/(w^2-1)$. The
amplitude error and the measurement change scale by the same positive
number. Their ratio stays equal to $C(2,w)$.

The endpoint weight and derivative are
$W(2)=\pi^2/9$ and $-W'(2)=2\pi/(3\sqrt3)-\pi^2/9$. Consequently

$$
 \lim_{w\downarrow 2} C(2,w)=\frac85 W(2)+\frac65(-W'(2))=C_*.
$$

Given any $C<C_*$ and any tolerance $\eta>0$, choose $w$ close enough
to two that $C(2,w)>C$ and $w-2<\eta$. This gives two admissible triples
with $0<\varepsilon<\eta$ and amplitude error exceeding $C\varepsilon$.
The same ratio applies after adding a common positive constant to all
six readings. That shift changes only $I$ and $J$, so the sharp constant
also applies when both release radii must be positive.

[Extremal.lean](Extremal.lean) verifies the two equality constructions,
the limiting coefficient and the counterexample to every smaller constant
near $(1,3,4)$. The common positive shift is an analytical consequence
of the model equations.
