# What two drawdowns determine

With a known positive pumping rate, two exact drawdowns identify a unique positive pair of storativity and transmissivity whenever the readings are strictly ordered by squared distance over elapsed time. If the uncertainty intervals touch and still allow at least one pair with $b<a$, compatible transmissivities have no finite upper bound. For example, $A=[1,2]$ and $B=[2,3]$ touch but force $b\ge a$, so there is no fit. This distinction is invisible in a calculation that only fits the central values.

## Geometry and assumptions

Use the confined aquifer similarity solution defined in [Basic.lean](../../library/PhyslibExt/EarthScience/Theis/Basic.lean). The rate $Q$, radii $r,R$ and elapsed times $t,s$ are all positive. Both readings come from the same constant-rate test. Write

$$
 u=\frac{r^2S}{4Tt}, \qquad
 k=\frac{R^2t}{r^2s}, \qquad
 a=\frac{QW(u)}{4\pi T}, \qquad
 b=\frac{QW(ku)}{4\pi T}.
$$

Label the readings so that $k>1$. This permits different times, different radii or both. At $k=1$ the readings must coincide, leaving only one independent constraint. Rate, geometry and elapsed times are held fixed throughout the interval analysis. All inverse statements concern this idealized model.

## Exact identification

The [ratio theorem](Ratio.md) makes $G_k(u)=W(ku)/W(u)$ a strictly decreasing bijection from the positive axis onto $(0,1)$. Thus there is a fit exactly when $0<b<a$. Solve $G_k(u)=b/a$ and set

$$
 T=\frac{QW(u)}{4\pi a},\qquad S=\frac{4Ttu}{r^2}.
$$

[Measurements.lean](Measurements.lean) proves both substitution and uniqueness. The coordinate $u$ fixes the shape, while $a$ fixes the amplitude. With just $a$, any positive $u$ gives a fit and different $u$ give different parameter pairs. The [one-reading analysis](Envelope.md) gives a sharp upper bound on $S$. With unknown $Q$, multiplying $Q,S,T$ by the same positive factor leaves both readings unchanged. The theorem `rate_scaling` shows that this describes every solution at the new rate.

## Independent intervals

Let $A=[a_-,a_+]$ and $B=[b_-,b_+]$ be closed positive intervals. Every combination in $A\times B$ is allowed. For a proposed $u>0$ write $q=G_k(u)$. The exact test in [Bands.lean](Bands.lean) is

$$
 \frac{b_-}{a_+}\le q\le \frac{b_+}{a_-}.
$$

For sufficiency take $a=\max(a_-,b_-/q)$ and $b=aq$. The two inequalities guarantee membership in the box, and the reconstruction above supplies the physical pair. Necessity follows immediately from $b=aq$.

| Reading box | Feasible coordinates | Transmissivity extrema |
| --- | --- | --- |
| $b_-\ge a_+$ | Empty | No solution |
| $b_+<a_-$ | $[G_k^{-1}(b_+/a_-),G_k^{-1}(b_-/a_+)]$ | Minimum at $(a_+,b_-)$, maximum at $(a_-,b_+)$ |
| $b_-<a_+$ and $a_-\le b_+$ | $(0,G_k^{-1}(b_-/a_+)]$ | Same minimum, no finite upper bound |

Increasing $a$ and decreasing $b$ reduces $q$, raises $u$ and decreases $W(u)/a$. This explains both extrema. In the last row, $u$ can approach zero while $a$ remains bounded above. Since $W(u)$ diverges, $T$ has no finite upper bound. These are extrema for $T$. The product $uW(u)$ has an interior maximum, so a corner rule for $S$ would need a separate argument.

An interval bound in log ratio gives a uniform **absolute** error bound for $u$ by [Conditioning.lean](Conditioning.lean). An absolute bound on a very small coordinate still permits large relative errors and a large uncertainty in $T$.

## A reproducible example

Choose consistent units with $r=t=s=1$, $R=2$, $Q=4\pi$. Hence $k=4$, $T=W(u)/a$ and $S=4uT$. The numbers below are rounded, with complete outward bounds printed by [calibration.py](calibration.py).

| $a$ | $b$ | $u$ | $T$ | $S$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 0.04839080 | 1.24952074 | 0.24186124 |
| 2.1 | 0.9 | 0.07755536 | 0.97886894 | 0.30366614 |
| 1.9 | 1.1 | 0.02552480 | 1.64013255 | 0.16745623 |
| 2 | 1.98 | $3.49397\times10^{-61}$ | 69.31471806 | $9.68734\times10^{-59}$ |

For $A=[1.9,2.1]$, $B=[0.9,1.1]$ the second and third rows give the two sharp $T$ extrema. With $A=[2,3]$, $B=[1,2]$, hold $a=2$ and let $u$ decrease. The script encloses $T$ near 6.61915 at $u=10^{-6}$ and near 110.23548 at $u=10^{-96}$, with both predicted second readings still in $B$. The theorem proves unboundedness without extrapolating these examples.

### Numerical method

Run `python3 -IB calibration.py` in this directory. The script reuses only the rational Taylor and logarithm enclosures from [storage.py](storage.py), independently of the decimal series used in [ratio.py](ratio.py). It integrates to 64, encloses the omitted tail by $e^{-64}/64$ and compares $W(4u)$ against $qW(u)$ using exact fractions. It refuses to make an ambiguous sign decision. Each inverse starts with a power-of-two bracket and takes 58 bisections. Monotonicity bounds $W$ on that bracket, then positive interval arithmetic bounds $T$ and $S$. Ten inversions have relative bracket widths below $10^{-16}$. The program also checks the two forward equations for interval inclusion and tests all comparable pairs in a nine-point grid.

The input readings are synthetic. No field data, statistical error model or estimation of pumping history enters this example.
