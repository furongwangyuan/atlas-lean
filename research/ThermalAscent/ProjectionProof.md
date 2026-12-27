# Exact increment and amplitude ranges in Lean

[Projections.lean](Projections.lean) proves the marginal formulas for the
first increment $u$ and scaled amplitude $A=K\Delta^2$ in
[the projection analysis](Projections.md). It imports [Inversion.lean](Inversion.lean)
for the feasible frequency interval and [Curvature.lean](Curvature.lean)
for positivity and monotonicity of $W$.

Write $[x,y]$ for the feasible interval of $z$. If the strict tests fail
or $x>y$, neither marginal admits a value. Otherwise the exact tests are

$$
 u>0,\qquad u_-(y)\le u\le u_+(x)
$$

and

$$
 A>0,\qquad u_-(y)W(y)\le A\le u_+(x)W(x).
$$

The theorems `increment_range_iff` and `amplitude_range_iff` prove both
directions. In particular they include singletons and correctly exclude
zero. The theorem `lowerU_zero_iff` identifies the open case by a common
point in the three reading intervals.

## Constructing an intermediate target

There is an alternative to interpolating all three observations.
Use $f=1$ for the increment and $f=W$ for the scaled amplitude. For a
positive target $a$ between the stated bounds, compare it with
$u_+(y)f(y)$.

- If $a\le u_+(y)f(y)$, select $z=y$ and take $u=a/f(y)$.
  The fixed-frequency test `fits_iff` supplies a compatible launch size.
- Otherwise use the intermediate value theorem on the continuous function
  $z\mapsto u_+(z)f(z)$ on $[x,y]$. It reaches $a$ at some feasible $z$.
  The record in `upper_pair` realizes that value.

At each feasible $z$, `upper_pair` chooses $u_+(z)$ and the smallest
launch coordinate compatible with that increment. The opposite
`lower_pair` chooses $u_-(z)$ and the largest compatible launch coordinate
in the closed slice. The second record belongs to the physical model
exactly when its increment is positive. This distinction matters when
the three intervals overlap.

The results here allow initial fourth power $I\ge0$. The positive-launch
restriction and unit conversions in the analysis require separate
arguments.
