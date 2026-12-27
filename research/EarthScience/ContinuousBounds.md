# Finite bounds for an unrestricted common grid

Use the [joint objective](JointLimit.md) for $S=1$, $B=1/100$, $u=10$
and evaluations at $5,20,40$. The error is the sum of the three absolute
transmission errors. We seek a lower bound valid for **all** choices of
$n-1$ interior cuts, together with a feasible upper bound. A finite search
over selected cuts alone gives only the latter.

[continuous_bounds.py](continuous_bounds.py) computes both bounds by
ordered segmentation, using real-valued formulas enclosed by outward
integer rounding. The proof is analytic. The code has no Lean certificate.

## The objective is a Jensen gap

Write $Y=e^{-10K}$, let $\mu$ be its distribution, and set
$F(y)=y^2+y^4-\sqrt y$ on $[0,1]$. This function is continuous and
strictly convex, with a finite derivative at every $y>0$. In a bin of
mass $m$ and first moment $h$, the model replaces $Y$ by $h/m$.
The error at 5 is the prediction minus the truth. The signs reverse
at 20 and 40. Thus the objective for any partition $\mathcal P$ is

$$
 C(\mathcal P)=C_0-\sum_{I\in\mathcal P} m_I F(h_I/m_I),
 \qquad C_0=\int F\,d\mu=T(20)+T(40)-T(5).
$$

A zero-mass term is taken to be zero. Every positive-length interval has
positive mass, so its mean lies strictly inside it.

## Two discrete distributions

Choose an auxiliary mesh $0=y_0<\cdots<y_M=1$. For any discrete
distribution $\rho$ let $V_n(\rho)$ be the largest value of
$\sum m_I F(h_I/m_I)$ over segmentations of its ordered atoms into $n$
nonempty consecutive groups. We assume $1\le n\le M$.

* The centroid distribution $\rho_-$ puts the full mass of each fine
  interval at its mean. Grouping these atoms is equivalent to choosing
  cuts from the mesh. Thus $C_0-V_n(\rho_-)$ is achievable.
* The endpoint distribution $\rho_+$ spreads $y\in[a,b]$ to $a,b$
  with probabilities $(b-y)/(b-a)$ and $(y-a)/(b-a)$. For a fine cell
  of mass $m$ and moment $h$, the left endpoint receives $(bm-h)/(b-a)$
  and the right receives $(h-am)/(b-a)$. Combine weights at shared
  endpoints. This rule preserves the mean and increases the integral
  of every convex function by the chord inequality.

These constructions give the enclosure

$$
 \boxed{C_0-V_n(\rho_+)\le\inf_{\#\mathcal P=n} C(\mathcal P)
 \le C_0-V_n(\rho_-)}.
$$

To prove the lower bound, take any partition of the continuous law.
At each bin mean $c_i>0$ take the supporting line
$L_i(y)=F(c_i)+F'(c_i)(y-c_i)$. The integral of this line on its own
bin equals that bin's mass times $F(c_i)$. The maximum $G$ of the lines
is convex and lies below $F$. Therefore

$$
 \sum m_i F(c_i)\le\int G\,d\mu\le\int G\,d\rho_+.
$$

Choose the first maximizing line in slope order at ties. Its index
cannot decrease with $y$, since the difference of a steeper and a
shallower line is increasing. The atoms thus form at most $n$ consecutive
groups. On each such group, the integral of the chosen line is at most
the group's mass times $F$ at the group mean. Splitting any group into
two never decreases this sum by convexity. This proves
$\int G\,d\rho_+\le V_n(\rho_+)$. An endpoint atom at zero causes no
problem. Every supporting line was taken at a mean of the continuous law.

## Ordered optimization

Number the atoms from 1 to $N$ in increasing order. Let $W(i,j)$ be
the negative score of atoms $i+1,\ldots,j$. In terms of their mass and
first moment,

$$
 W(i,j)=-m F(h/m)=\sqrt{mh}-\frac{h^2}{m}-\frac{h^4}{m^3}.
$$

The minimum score for the first $j$ atoms in $s$ groups obeys

$$
 D_s(j)=\min_{s-1\le i<j}\{D_{s-1}(i)+W(i,j)\},
 \qquad D_0(0)=0,
$$

with infeasible states excluded. The final minimum is $-V_n$.
The script retains a path realizing an upper bound, including every
selected cut in the centroid calculation.

For $a<b<c<d$ one has the Monge inequality

$$
 W(a,c)+W(b,d)\le W(a,d)+W(b,c).
$$

Indeed, split the range into consecutive nonempty blocks $A,B,C$.
Write $r$ for the mean of $A\cup B$ and $s$ for that of $B\cup C$.
The means of $A\cup B\cup C$ and $B$ both lie in $[r,s]$. The chord
of $F$ over this interval majorizes $F$ and is exact at $r,s$. The pair
$(A\cup B,B\cup C)$ has the same total mass and first moment as the
pair $(A\cup B\cup C,B)$, counting $B$ twice. Applying the chord bound
to the latter pair and negating gives the inequality. When $r=s$ all
means coincide. This argument permits an atom at zero.

Adding the row terms $D_{s-1}(i)$ preserves the inequality. If the first
minimizing predecessor were to decrease between two columns, the two
predecessors would be feasible in both. The Monge inequality would make
the smaller one a minimizer in the earlier column as well, contradicting
the first-minimizer convention.

## Interval control

[Enclosure arithmetic](enclosures.md) supplies bounds on each fine mass
and moment. For each prefix, intersect the forward sum with the total
minus the suffix. Both describe the same exact quantity. The code checks
that every segment has a positive lower mass bound and a nonnegative
lower moment bound before division. The formula for $W$ uses integer
square roots and directed integer divisions, with no floating point.

Divide-and-conquer search uses monotonicity of the **exact** first
minimizers. At a middle column consider every predecessor in the inherited
range. Let $H$ be the smallest upper endpoint of their interval scores.
Any exact minimizer has lower endpoint at most $H$. The left recursion
retains indices through the last such candidate. The right recursion
starts at the first such candidate. Rounding ties can widen the search
but cannot remove the exact first minimizer. The algorithm makes no Monge
assumption for the rounded scores. The small instance also repeats the
entire search without monotonicity pruning.

## Reproduction

Run from this directory with Python assertions enabled.

```
python3 -IB continuous_bounds.py
python3 -IB continuous_bounds.py 4096 64
```

The first command includes an eight-bin check against exhaustive
predecessor scans and a 64-bin calculation with mesh parameter 1024.
The arguments of the second command specify the mesh parameter and bin
count. The mesh uses $x=i/M$ and $y=x^4$ with $x=e^{-5k/2}$.
Interior cuts within $1/2048$ of $x=1$ are omitted to keep the error
function arguments within the stated enclosure domain. The last cell
retains all their mass. A list of increasing $x$ numerators specifies
a feasible partition, in reverse absorption order.

## Results with 64 common bins

The bounds below use the mathematical objective over the entire
continuous band. The auxiliary mesh specifies the two discrete laws.
None of the lower bounds restricts the continuous optimization to mesh
cuts. The right column is a conservative upper bound on the feasible
partition's excess relative to the global minimum.

| Mesh | Number of fine cells | Lower bound | Feasible upper bound | Relative excess at most |
| --- | ---: | ---: | ---: | ---: |
| Uniform parameter 1024 | 1024 | 0.0000963710089 | 0.0001066696293 | 10.687% |
| Uniform parameter 4096 | 4095 | 0.0001052885972 | 0.0001059358611 | 0.615% |
| Uniform parameter 16384 | 16377 | 0.0001058370323 | 0.0001058775730 | 0.03831% |
| Guided, 256 subdivisions | 16366 | 0.0001058702769 | 0.0001058750721 | 0.00453% |

The [guided mesh](guided_mesh.py) chooses 64 coarse cells using the
centroid optimization at 1024. It then divides each into 256 intervals
of equal width in $x$ before dropping the same near-one interior nodes
as above. It recomputes both discrete laws and optimizes the full mesh.
The final cuts need not include the coarse cuts. The auxiliary grids
are finite constructions. Keeping the omitted neighborhood fixed would
not by itself prove convergence for arbitrarily fine meshes.

[Replaying the two finest feasible grids](replay_cuts.py) evaluates
the 63 cuts directly from their printed rational coordinates. The guided
grid improves the sum by approximately $2.50091\times10^{-9}$ while
increasing the error at 20 by approximately $4.53845\times10^{-9}$.
Optimizing the sum allows this tradeoff. On the guided grid the signed
errors (prediction minus truth) are approximately $+0.00003861281449$,
$-0.00002177518062$ and $-0.00004548707697$ at 5, 20 and 40.

Run the two longer searches or check just the two upper bounds with the
third command below. The [stress tests](segmentation_checks.py) compare
integer enclosures with an independent rational oracle on short ordered
laws, including inputs with overlapping cost intervals.

```
python3 -IB continuous_bounds.py 16384 64
python3 -IB guided_mesh.py 256
python3 -IB replay_cuts.py
python3 -IB segmentation_checks.py
```
