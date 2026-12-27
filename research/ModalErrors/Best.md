# How much does replacing odd modes cost?

A support $S$ consists of $m$ distinct indices $j\ge 0$, representing
the odd physical mode numbers $2j+1$. Let

$$
  a_j=\frac{1}{(2j+1)^2},\qquad
  W(S)=\sum_{j\in S}a_j,\qquad
  P_m=\{j:0\le j<m\}.
$$

[Best.lean](Best.lean) proves that $P_m$ uniquely maximizes $W$.
It also quantifies the loss for any number of replacements. In any
squared derivative norm where the retained contribution is $C W(S)$
for a fixed $C>0$, multiply the loss by $C$. The same support then
minimizes the omitted squared norm.

## Sharp replacement penalty

Fix $0\le k\le m$. If at least $k$ selected indices lie outside $P_m$,
then

$$
 W(P_m)-W(S)\ \ge\
 D_{m,k}=\sum_{j=0}^{k-1}(a_{m-k+j}-a_{m+j})
       =T_{m-k}-2T_m+T_{m+k},
$$

where $T_m$ is the omitted weight from [Tail.lean](Tail.lean).
Equality holds precisely for

$$
 S=P_{m-k}\cup\{j:m\le j<m+k\}.
$$

The proof compares the discarded and added indices. For exactly $k$
replacements, the low and high parts have fixed sizes. Strict decrease of
$a_j$ forces each part to start at its smallest permitted index. Each
further replacement costs $a_{m-k-1}-a_{m+k}>0$ when $k<m$, which proves
the claim for a lower bound on the replacement count as well.

For example, with four selected modes and at least two replacements,
the best physical modes are $1,3,9,11$. The smallest loss is
$1/25+1/49-1/81-1/121=477824/12006225$. A smaller loss certifies that
at least three of the original four modes remain.

## Using the result

In `OddTail`, `prefix_optimal` gives uniqueness at fixed size and
`at_least_shortfall` gives the sharp inequality with its equality case.
`penalty_finite` evaluates it using only $k$ rational differences.
For $m\ge1$, `penalty_linear` gives the simpler estimate
$D_{m,k}\ge k(a_{m-1}-a_m)$. The theorem `replacement_certificate`
converts a strict upper bound on loss to a bound on the number replaced.
All formulas include $k=0$ and $k=m$, with empty sums equal to zero.
