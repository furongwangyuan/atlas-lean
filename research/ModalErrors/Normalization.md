# Total and omitted odd-mode weights

Let $m$ count retained positive odd modes, so the first omitted mode is
$2m+1$. Define

$$
  S_m=\sum_{j=0}^{m-1}\frac{1}{(2j+1)^2},\qquad
  T_m=\sum_{j=0}^{\infty}\frac{1}{(2(j+m)+1)^2}.
$$

[Normalization.lean](Normalization.lean) uses the summability and finite
split from [Tail.lean](Tail.lean). Mathlib's `hasSum_zeta_two` gives the
full inverse-square sum $\pi^2/6$. Its even terms contribute exactly one
quarter as much. The term at index zero is zero under Lean's division
convention and does not affect either sum. Splitting by parity gives

$$
  T_0=\frac{\pi^2}{8},\qquad
  S_m+T_m=\frac{\pi^2}{8},\qquad
  \frac{8S_m}{\pi^2}+\frac{8T_m}{\pi^2}=1.
$$

For a string of length two with midpoint height $1/10$, the odd
wavenumbers are $k_j=(2j+1)\pi/2$. At the midpoint each retained mode
contributes $1/(5k_j^2)$. The identity `OddTail.scaled_residual` therefore
converts any bound on $T_m$ to an absolute displacement bound,

$$
  \frac{1}{10}-\sum_{j=0}^{m-1}\frac{1}{5k_j^2}
  =\frac{4}{5\pi^2}\,T_m.
$$

The identity also holds at $m=0$. The relative midpoint error is
$8T_m/\pi^2$. The location of the maximum error over the string requires
a separate spatial argument.
