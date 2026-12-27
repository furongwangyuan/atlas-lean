# Exact mean and variance constraints for integer counts

Let $X$ take nonnegative integer values with finite support. For a
prescribed mean $m>0$, put $n=\lfloor m\rfloor$ and $f=m-n$. The
possible variances are exactly

$$
\boxed{v\in[f(1-f),\infty)}.
$$

Every admissible pair can be realized using at most three counts. For
example, when $m=3/2$ a variance of $1/5$ is impossible even though it
is positive. The smallest possible variance is $1/4$.

## Why there is a lower bound

For every integer $j\ge0$, the polynomial $(X-j)(X-j-1)$ is
nonnegative on the count lattice. Its expectation gives the exact gap

$$
v-(m-j)(j+1-m)=\mathbb E[(X-j)(X-j-1)].
$$

Equality holds precisely when each count with positive weight belongs
to $\{j,j+1\}$. Taking $j=n$ gives the stated floor. The law assigning
weights $1-f$ and $f$ at $n$ and $n+1$ has mean $m$ and attains that
floor, so this bound is at least as strong as every other integer
choice. For an integer mean the minimum is zero, achieved by the
constant count.

Equivalently, the second factorial moment must satisfy

$$
\mathbb E[X(X-1)]=v-m+m^2\ \ge\ 2jm-j(j+1)
\quad\text{for every }j\in\mathbb N.
$$

The construction below proves these simultaneous inequalities are also
sufficient.

## A three-count construction

Assume $v\ge f(1-f)$ and set

$$
q=\frac{m^2+v}{m},\qquad k=\lfloor q\rfloor.
$$

The inequality at $j=0$ gives $v\ge m(1-m)$, so $q\ge1$ and $k\ge1$.
Use the probabilities

$$
p_k=\frac{m(k+1-q)}k,\qquad
p_{k+1}=\frac{m(q-k)}{k+1},\qquad
p_0=1-p_k-p_{k+1}.
$$

The first two are nonnegative by the choice of $k$. The bound at $j=k$
gives

$$
p_0=\frac{v-(m-k)(k+1-m)}{k(k+1)}\ge0.
$$

The weights sum to one, and the first two raw moments are $m$ and
$mq=m^2+v$. This proves sufficiency without a search over candidate
supports.

The assumption $m>0$ matters. At mean zero nonnegativity forces every
positive weight onto zero, so the only possible variance is zero.

## When three counts are necessary

For $m=3/2$ and $v=1/2$, the construction gives probabilities
$1/8,1/4,5/8$ at $0,1,2$. A two-count law on $i<m<j$ has variance
$(m-i)(j-m)$. Here $i$ could only be zero or one, which would require
$j=11/6$ or $j=5/2$, respectively. Neither is an integer. Thus three
counts are sometimes necessary.

| Mean | Variance | Exact law or obstruction |
| ---: | ---: | --- |
| $3/2$ | $1/5$ | Below the minimum $1/4$ |
| $3/2$ | $1/4$ | $p_1=p_2=1/2$ |
| $3/2$ | $1/2$ | $p_0=1/8,\ p_1=1/4,\ p_2=5/8$ |
| $3/2$ | $15$ | $p_0=153/176,\ p_{11}=3/44,\ p_{12}=1/16$ |
| $3$ | $0$ | $p_3=1$ |

## Verification

[Lattice.lean](Lattice.lean) uses finite lists of count and weight
pairs. The sums allow repeated counts and zero weights. `Realizes`
checks nonnegative weights, total mass, mean and centered variance.
`Feasible` asserts that such a list exists.

| Result in `CountingLattice` | Theorems |
| --- | --- |
| Integer polynomial and equality condition | `gap`, `bound`, `bound_eq_iff` |
| Adjacent law and strongest integer bound | `adjacent_realizes`, `minimum_attained`, `lower_maximal` |
| Explicit construction | `three_point_realizes` |
| Equivalent positive-mean criteria | `feasible_iff`, `feasible_iff_fraction`, `feasible_iff_all` |

The zero-mean observation and the example requiring three counts are
elementary consequences explained above. Run `python3 -IB lattice.py`
for exact rational checks. The script verifies 4,995 positive-mean
frequency tables with one to nine observations on counts zero through
five. It reconstructs 1,850 target moment pairs and rejects 370 pairs
just below the minimum.
