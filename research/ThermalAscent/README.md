# Recovering a thermal's ascent from three radius measurements

Three equally spaced measurements suffice to test the ascent model,
recover the launch radius and distinguish a uniformly mixed fluid from
one with stable stratification. Near uniform conditions a change in the
measurements can have a large effect on the inferred frequency. Its
square has a sharper stability guarantee.

This study combines the [stratified ascent law](../../library/PhyslibExt/EarthScience/SphericalThermal.lean)
and the [uniform speed law](../../library/PhyslibExt/EarthScience/ThermalSpeed.lean)
from [ATLAS #61770](https://github.com/facebookresearch/atlas-lean/pull/61770)
and [#61775](https://github.com/facebookresearch/atlas-lean/pull/61775).
It extends those idealized laws to finite launch radius and makes the
effective inertia a parameter. All example measurements are synthetic.
The results depend on the assumed entrainment and buoyancy balances.

## Can the measurements come from one thermal?

Suppose the release time is known, the initial momentum is zero and
the last observation is at or before the first turn. Write $p,q,r$
for the **fourth powers of the radii** at $\Delta,2\Delta,3\Delta$ after
release. For $\Delta>0$, put $d=q-p$ and $e=r-p$. A solution exists
if and only if

$$
 p>0,\qquad d>0,\qquad \tfrac32d\le e\le\tfrac83d,\qquad d^2\le pr.
$$

For instance, $(1,3,4)$ just reaches the turn and corresponds to zero
launch radius. The triple $(1,4,6)$ meets the ratio test but fails the
last inequality, since $9>6$. It would require a negative fourth power
at launch.

For consistent data, set $s=e/d$, $z=(s+\sqrt{s^2+4})/2$, $u=d/z$ and
$\theta=\arccos((z-1)/2)$. The full radius profile is

$$
 R(t)^4=I+Kt^2\operatorname{sinc}^2(\omega t/2),\qquad
 I=p-u,\quad \omega=\theta/\Delta,\quad
 K=\frac{u}{\Delta^2\operatorname{sinc}^2(\theta/2)}.
$$

Here $\operatorname{sinc}(0)=1$. The endpoint $z=3$ corresponds to uniform
fluid. Given shape factor $\mu$, entrainment $a$ and effective inertia
$\gamma$, all positive, the buoyancy frequency is $N=\sqrt\gamma\,\omega$
and the integrated buoyancy at release is $B=3\mu^2\gamma K/(2a)$.
Without that calibration the measurements determine combinations of
the coefficients.

The [balance derivation](Balance.md) and [observation test](Observations.md)
link the differential equations to the [inverse formulas](Inversion.md).
[Existence and uniqueness](Existence.lean) include a launch at zero
volume, for which the speed is singular as $t$ decreases to zero.

### Computing small residuals

Keep the original readings as integers, fractions or decimal strings.
Rounding the readings can change whether the data are feasible.
For example, let $p=10^{10}+j$, $q=3p+10^5$ and $r=4p+400001$.
Then $pr-d^2=j$ for $j=-1,0,1$. Direct binary64 arithmetic gives
zero in all three cases. The [exact solver](inversion.py) distinguishes
an impossible launch, a zero launch and a positive launch.

Use $u(u+e)=d^2$ and $z=d/u$ to obtain

$$
 I=\frac{pr-d^2}{r+u},\qquad
 h=3-z=\frac{8d-3e}{3d+u},\qquad
 \theta=2\arcsin(\sqrt h/2).
$$

After calling `inverse`, use `decimal_value(I)` and `phase(z)` for
numerical estimates. The conversion uses the conjugate to avoid
subtracting nearly equal numbers. Subtract bounds in the same
quadratic field before conversion to retain a narrow width. Keep
comparisons exact when deciding feasibility or endpoint order.

## What if the measurements have uncertainty?

For two consistent triples let $\varepsilon$ be the largest absolute
change in a fourth-power reading, and $d_*$ the smaller of the two
positive gaps between the first and second readings. With the same
sample spacing the following bounds have optimal uniform constants.

| Recovered quantity | Upper bound on the absolute change | Argument |
| --- | --- | --- |
| First increment $u$ | $8\varepsilon/5$ | [Finite differences](Errors.md) |
| Launch fourth power $I$ | $13\varepsilon/5$ | [Alternating perturbations](Errors.lean) |
| Squared phase $\theta^2$ | $24\varepsilon/(5d_*)$ | [Angular stability](Angular.md) |
| Scaled amplitude $K\Delta^2$ | $(2\pi^2/45+4\pi/(5\sqrt3))\varepsilon$ | [Weight estimate](Curvature.md) and [sharpness](Extremal.md) |

[The calibrated bound](Amplitude.lean#L172-L187) converts the amplitude
estimate into an error bound for $B$. The estimates compare two feasible
records. For arbitrary independent measurement intervals first convert
radius endpoints to fourth powers and test whether any record is feasible.

The [projection formulas](Projections.md) give exact marginal ranges
including endpoint rules. If the box is feasible and all three intervals
share a point, the increment can approach zero while remaining positive.
Both frequency endpoints remain attainable. The infimum of the amplitude
is zero and is never attained.
See the [increment and amplitude construction](ProjectionProof.md) and
[launch projection](Initial.md). Separate marginal choices can be
incompatible with one another.

## How does stratification affect the peak speed?

For the same inertia, stratification lowers the speed at each common
positive time during ascent. At positive launch radius it also lowers
the maximum speed. The two source laws use different inertia factors.
Keeping those conventions allows a reversal. With $\gamma_U/\gamma_S=3/2$,
the maxima agree for a dimensionless release parameter between
0.565640014997 and 0.565640014998.

For a small positive release parameter $\delta$, the peak cosine
$c_*$ can round to one. The [trajectory check](finite.py) solves
$b^2+(2+4\delta)b=4\delta$ for $b=1-c_*$ and uses the half-angle
formula. For $\delta=2^{-60}$ this gives a peak phase of about
$1.86265\times10^{-9}$ radians.

The [finite-radius comparison](Finite.md) explains the convention and
time scales. The [peak bounds](Peak.md) give a quantitative test of
distance from the maximum. [Limit.lean](Limit.lean) applies both ATLAS
laws in the zero-volume case. The [common-time theorem](Comparison.lean)
and [comparison of maxima](Crossover.lean) answer different questions.

## Reproduce the checks

Use this branch with its pinned Lean toolchain, Lake dependencies and
Python 3.11 or later. From the repository root run

```sh
python3 -IB research/ThermalAscent/verify.py
python3 -IB research/ThermalAscent/checks.py
python3 -IB research/ThermalAscent/finite.py
python3 -IB research/ThermalAscent/inversion.py
python3 -IB research/ThermalAscent/projections.py
python3 -IB research/ThermalAscent/polygon.py
```

[The Lean driver](verify.py) builds the two input modules and their
tests, checks the individual supplements with warnings treated as errors
and repeats every listed axiom report after importing them together.
The numerical checks use only the Python standard library. They include
1,024 scale checks, 5,103 exact peak comparisons, numerical integration
of 240 trajectories and interval tests on 3,375 boxes. The projection test
covers 5,704 slices of the 1,196 feasible boxes. A separate [polygon
check](polygon.py) clips 23,769 slices for a second data set with 3,380
cases. These calculations cross-check the derivations.

The notes distinguish Lean theorems from analytical consequences such as
unit conversions and some extra restrictions on the release. This
AI-assisted study lives on the contributor's fork and has its own test
driver. It leaves both original library contributions unchanged.
