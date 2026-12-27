# How close is the next shared grid?

For $S=1$, $B=1/100$ and a fit at $u=10$, use **one** partition at all
three evaluation amounts $v=5,20,40$. The objective is the sum of the three
absolute errors in whole-band transmission. The first three partitions are
unique for both finite candidate sets tested below.

Run `python3 -IB runner_up.py` from this directory. The
[optional check](runner_up.py) uses the same candidate and interval
construction as [shared_example.py](shared_example.py). It independently
ranks paths by solving from the last bin backwards. The script also checks
the winning cuts and the guaranteed lead from the forward solver.

## Candidate set and cost

For $n$ bins take the union of two uniform grids in $e^{-wk}$, with
$w=5/2$ and $w=10$, and three [quantile grids](QuantileGrid.md), one for
each evaluation amount. Each grid contributes $n-1$ interior cuts. The
uniform grids coincide when $(j/n)^4=i/n$ for $0<i,j<n$. For $n=16$
or $64$, divisibility of $j^4$ by $n^3$ forces $j=n/2$, giving $i=n/16$.
The remaining cuts have strictly separated enclosures. This gives
**74** distinct interior candidates at 16 bins and **314** at 64 bins.

For one cell write $g$ for its mass, $h$ for its transmitted mass at 10
and $z=h/g$. Its frozen contribution at $v$ is $g z^{v/10}$. By the
[comparison on either side of the fit](MultiAmount.md), the prediction
is too high at 5 and too low at 20 and 40. Thus the objective is

$$
-T(5)+T(20)+T(40)+\sum_{\text{cells}}g(\sqrt z-z^2-z^4).
$$

The first three terms are common to every path. Omitting them preserves
the order and makes the difference of two scores exactly the difference
of their objectives. The signed cell costs can be negative.

## Reverse search and strict certification

Number the interior cuts from one in increasing $k$ order. Add a start
vertex at zero and an end vertex for infinity. Each partition is a path
of exactly $n$ edges with strictly increasing vertices. For an edge $i<j$
let $\ell_{ij}$ be the lower endpoint of the
[integer enclosure](enclosures.md) for its signed cost. Starting with zero
at the end vertex for zero edges, compute
$$
B_s(i)=\min_{j>i}\big(\ell_{ij}+B_{s-1}(j)\big)
$$
over feasible continuations. Retain one minimizing next vertex per state.

After recovering the first path, collect all prefixes of the paths already
chosen. Every remaining path has a unique first edge leaving this tree of
prefixes. At each prefix try every such edge and complete it with its least
cost suffix. A later visit to a shared vertex is allowed because the full
prefix already differs. The least candidate is therefore the next distinct
path in lower-endpoint order. Repeat until four paths are available.
A separate exhaustive test on small signed graphs includes exact ties.

Let $[L_i,U_i]$ be the score interval of path $i$ in that order. The code
checks $U_i<L_{i+1}$ for $i=1,2,3$. Since $L_{i+1}$ bounds every remaining
path from below, this proves the first three positions for the true costs.
The fourth path supplies a bound only. The actual gap above position $i$
lies in $[L_{i+1}-U_i,U_{i+1}-L_i]$ for $i=1,2$.

## Results

Each alternative below differs from the **winner** by replacing one cut.
Positions and candidate ranks are one-based. The gap column compares to
the **immediately preceding** partition.

| Bins | Place | Position | Replacement | Gap over previous place |
|---:|---:|---:|---:|---:|
| 16 | 2 | 10 | 48 → 49 | $[2.049796673292,2.049796673293]\times10^{-7}$ |
| 16 | 3 | 15 | 73 → 74 | $[7.676792114683,7.676792114684]\times10^{-7}$ |
| 64 | 2 | 29 | 124 → 125 | $[6.770308693,6.770308694]\times10^{-10}$ |
| 64 | 3 | 11 | 42 → 41 | $[2.440490564,2.440490565]\times10^{-10}$ |

At 64 bins the best objective lies in
$[0.0001081333122859703,0.0001081333122859704]$. The runner-up replaces
the $v=20$ design median with cut $27/64$ along the uniform $w=10$ grid,
namely $k=\log(64/37)/10$. The strictly positive gap is below $10^{-9}$.
All statements concern these finite candidate sets. The
[continuum limit](JointLimit.md) allows freely chosen interval boundaries.
