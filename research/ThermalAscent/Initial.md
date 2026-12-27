# Which launch radii can fit three readings?

[Initial.lean](Initial.lean) proves the launch bounds from
[Projections.md](Projections.md) in `ThermalInversion.Box`. Write
$x\le y$ for the feasible endpoints of $z$, $H_*=\min_i H_i$ for the
smallest upper reading and $I=R_{\rm init}^4$. For a feasible box,
`initial_range_iff` gives the exact test

$$
  I_-(x)\le I\le I_+(y),\qquad I<H_*.
$$

The fourth root gives the initial radius. The strict inequality removes a
zero-increment endpoint. The theorem `initial_global_iff` includes the
feasibility test, so it also applies to empty and singleton boxes.

At fixed $z$, the allowed increments at a proposed $I$ have upper bound
$\min_j (H_j-I)/a_j$. This is positive precisely when $I<H_*$. Eliminating
the increment gives `initial_iff` for the closed slice and `fits_initial_iff`
for physical records. Both launch bounds increase weakly with $z$.
If a proposed value lies below $I_-(y)$, continuity of the lower boundary
supplies an intermediate frequency. Otherwise it can be realized at $y$.

The pair $(I_-(x),u_+(x))$ always fits. The opposite pair
$(I_+(y),u_-(y))$ fits exactly when $u_-(y)>0$. Even a change of frequency
cannot recover the excluded upper launch value, by `reach_upper_global_iff`.

Under a positive-radius prior, some record survives exactly when
$I_+(y)>0$. The endpoint $z=x$ survives precisely when $I_+(x)>0$.
Attaining the original maximum increment or scaled amplitude requires
$I_-(x)>0$ and this condition suffices. The last two theorems prove this
across all frequencies. The closure argument for unchanged numerical
bounds under this prior is given separately in [Projections.md](Projections.md).

## Independent finite checks

Run `python3 -IB polygon.py` with `projections.py` and `inversion.py`
beside it. The check clips the rectangle of the first two readings
against the constraints on their difference, launch and third reading.
It tests strict inequalities on the resulting faces, including degenerate
segments and points. A separate expansion of $\arcsin(t)/t$ gives rational
amplitude brackets after squaring.

The run checks 3,375 boxes from the endpoint set
$\{0,1/3,1,2,5\}$ and five additional examples. It covers 23,769 slices,
4,386 edge records and 4,164 rational amplitude brackets. The checks use
the shared quadratic arithmetic for irrational endpoints.
