# Numerical spreading and damping in passive scalar advection

On the integer line the error of a monotone linear step on $x^2$ gives the exact
**increase in the spatial variance of a tracer packet**. It also determines
the leading loss of long waves. At a specific finite wavelength the entire
stencil matters. We give a sharp wavelength range in which adjacent
interpolation retains the most amplitude, then show how the ranking reverses.

## Conventions and units

Consider $u_t+a(t)u_x=0$ on a uniform one-dimensional grid of spacing $h>0$.
Step $i$ lasts $\Delta t_i>0$ and has mean velocity $a_i$ over that interval.
Use the [Godunov barrier's offset convention](https://github.com/facebookresearch/atlas-lean/blob/6962a748487daa9a6e47a9c14fb3e1cced229a83/library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean#L48-L77),

$$
 (\mathcal T_i u)_j=\sum_m c_{i,m}u_{j+m},\qquad
 \nu_i=a_i\Delta t_i/h,\qquad
 \mu_i=\sum_m m c_{i,m}=-\nu_i=k_i+t_i .
$$

We use the full integer line or a periodic grid of $N\ge1$ cells. On both
grids we prescribe nonnegative coefficients on a finite integer stencil.
They sum to one and are independent of position and tracer data. We impose
the first moment above, with $k_i=\lfloor\mu_i\rfloor$ and $0\le t_i<1$.
All moments and stencil spans use the original integer offsets. Only the
data index $j+m$ wraps modulo $N$ on a periodic grid.

On the line, preserving nondecreasing sequences forces each coefficient to
be nonnegative. For the step $u_j=\mathbf 1_{\{j\ge r\}}$, the difference
$(\mathcal T_i u)_0-(\mathcal T_i u)_{-1}$ equals $c_{i,r}$. On a periodic
grid every globally nondecreasing sequence is constant. Even requiring
$\mathcal T_i u\le\mathcal T_i v$ whenever $u\le v$ tests only the **sum**
of weights in each residue class. A unit pulse isolates that sum. For
example, weights $3/2,-1/2$ at offsets $0,3$ give the identity on three
cells despite the negative coefficient.

Let $X_i$ have probabilities $c_{i,m}$. Write $V_i$ for its variance in cell
units and $M_i$ for the mass outside $k_i,k_i+1$. The [sharp lattice bound](Quantitative.md)
gives $V_i\ge t_i(1-t_i)+2M_i$. On the line the error on $x^2$ is exactly
$h^2V_i$ since $E[(x+hX_i)^2]=(x-a_i\Delta t_i)^2+h^2 V_i$.
Wrapping a finite list of squares changes the data. At unit spacing,
average offsets $-1,0$ at cell zero. The line gives $1/2$ while the
periodic repetition of $(0,1,4)$ gives $2$. Relative to the polynomial
target $(-1/2)^2$, the differences are $1/4$ and $7/4$, respectively.

## What the diffusivity measures

On the full integer line, normalize nonnegative cell masses of finite,
positive total mass and finite second moment. Give cell $j$ position $jh$.
The update sends mass from $j$ to $j-m$ with weight $c_{i,m}$. Its position
increment is $-hX_i$, independent of the old position. Thus the centroid moves
by $a_i\Delta t_i$ and the position variance increases by $h^2V_i$.
This is an exact grid statistic. It measures spreading of the discrete impulse
response. Resampling a translated continuous profile can itself change its
cell-center variance.

A continuum diffusion term $\kappa u_{xx}$ contributes $2\kappa$ per unit
time to the position variance, by two integrations by parts for a normalized
smooth packet with vanishing boundary terms. Matching that rate defines

$$
 \kappa_i=\frac{h^2 V_i}{2\Delta t_i}
 \ \ge\ \frac{h^2}{2\Delta t_i}\big[t_i(1-t_i)+2M_i\big].
$$

For $h$ in metres and time in seconds this has units m²/s. It is a measure of
numerical spreading. The same coefficient appears in a local Taylor estimate.
For samples of a $C^3$ profile $f$ put $y=jh-a_i\Delta t_i$. Expanding at $y$
and using the zero centered first moment gives

$$
 (\mathcal T_i f)_j-f(y)=\kappa_i\Delta t_i f''(y)+R_i,\qquad
 |R_i|\le\frac{h^3}{6}\sup |f'''|\,E|X_i-\mu_i|^3 .
$$

Take the supremum over the unwrapped span of the sampled points. For
periodic data this estimate uses a $C^3$ periodic extension of the profile.
Accuracy of the second-derivative approximation depends on the remainder.

For a packet on the line over $T=\sum_i\Delta t_i$, the
[variance addition rule](Composition.md) yields

$$
 \sigma_T^2-\sigma_0^2=h^2\sum_i V_i=2T\bar\kappa,\qquad
 \bar\kappa=\frac{\sum_i\Delta t_i\,\kappa_i}{T}.
$$

Use a **time-weighted mean** when step lengths differ. A reversal of velocity
can cancel displacement while leaving all variance increments nonnegative.
Their sum vanishes exactly when each step is a deterministic integer shift.
The formulas here use a fixed mesh and translation-invariant updates. Changes
in mesh, spatially varying speeds and data-dependent limiters need their own
analysis.

### An illustrative packet

Take $h=100$ m and $a=0.5$ m/s. For $|\nu_i|\le1$ the adjacent rule reads the
upstream neighbor with probability $p_i=|\nu_i|$, otherwise staying in the
same cell. Thus $V_i=p_i(1-p_i)$ and $\kappa_i=|a|h(1-p_i)/2$.
Apply three successive steps to a unit pulse at cell zero.

| Duration (s) | $p_i$ | Variance added (m²) | $\kappa_i$ (m²/s) |
| ---: | ---: | ---: | ---: |
| 50 | $1/4$ | 1875 | 18.75 |
| 100 | $1/2$ | 2500 | 12.50 |
| 150 | $3/4$ | 1875 | 6.25 |

The final masses at cells $0,1,2,3$ are $(3,13,13,3)/32$. The centroid is
150 m and the variance is 6250 m², giving $\bar\kappa=125/12$ m²/s.
The unweighted average would give $25/2$ m²/s. Reversing the velocity reflects
the packet and leaves its variance unchanged.

## A different variance for a periodic scalar

For a periodic scalar define the concentration variance by averaging
$|u_j-\bar u|^2$ over a period. Write $\langle\cdot\rangle_j$ for this average
and suppress the step index. The mean is preserved. Expanding the square
shows that the decrease in concentration variance is

$$
 \langle |u_j|^2-|(\mathcal T u)_j|^2\rangle_j
 =\frac12\sum_{m,r} c_m c_r
    \langle |u_{j+m}-u_{j+r}|^2\rangle_j\ge0 .
$$

The impulse can therefore broaden in space while concentration variations
decrease. Position moments use an unwrapped grid. The periodic calculation
concerns variations of the field.

On the infinite grid use physical wavenumber $\xi$ with $\theta=h\xi$ in
$[-\pi,\pi]$. A grid of period $N$ samples this symbol only at phases
with $N\theta\in2\pi\mathbb Z$.
A Fourier mode $e^{\mathrm i j\theta}$ is multiplied by $G(\theta)=E[e^{\mathrm i X\theta}]$, whereas
exact advection multiplies it by $e^{\mathrm i \mu\theta}$. With an independent copy
$X'$ of the offset, the fraction of mode energy lost is

$$
 \mathcal L=1-|G|^2
  =E[1-\cos((X-X')\theta)]
  =V\theta^2+O(\theta^4).
$$

The expansion follows from finite support and $E[(X-X')^2]=2V$.
For example, equal weights at $0,3$ have $V=9/4$ but leave all three-cell
data unchanged. The loss is zero at $\theta=\pm 2\pi/3$ and $1/2$ at
$\theta=\pi/2$, a phase unavailable on this grid.

The limit below concerns the continuous symbol. At fixed $N$ and $h$,
the permitted nonzero wavenumbers stay a positive distance from zero.
For a fixed finite sequence of the prescribed convolution steps, the gains
multiply. Hence the diffusivity inferred from log amplitude satisfies

$$
 \lim_{\xi\to0}
 \frac{-\log|\prod_i G_i(h\xi)|}{T\xi^2}=\bar\kappa .
$$

At a zero of a gain, the mode disappears and no finite logarithmic rate
exists. At the opposite extreme, $|G|=1$ exactly when the active phase
factors agree, as seen from the nonnegative terms in $\mathcal L$.
Their common phase need not be the right one.

## A sharp wavelength range

Let $D$ be the largest active offset minus the smallest, counting only
positive weights. A first bound uses the variance directly. For
$D|\theta|\le2\pi$,

$$
 \operatorname{sinc}^2(D\theta/2)\,V\theta^2\le\mathcal L\le V\theta^2 .
$$

Indeed $1-\cos y=(y^2/2)\operatorname{sinc}^2(y/2)$, with
$\operatorname{sinc}(x)=\sin(x)/x$ extended by one at zero. This function
decreases from one to zero on $[0,\pi]$ since $x\cos x-\sin x$ starts at
zero and has derivative $-x\sin x$. The upper bound holds at every frequency.

**Half-turn theorem.** Suppose $0<|\theta|\le\pi$ and $D|\theta|\le\pi$.
Equivalently the wavelength is at least twice the physical stencil span $Dh$
within the resolved frequency band. Then

$$
 \boxed{\mathcal L\ge 4\sin^2(\theta/2)\left[t(1-t)+\min(t,1-t)\,M\right].}
$$

At the prescribed mean, the adjacent rule with weights $1-t,t$ at $k,k+1$
uniquely minimizes loss in this range. Its loss is $4t(1-t)\sin^2(\theta/2)$.
At an integer mean it reduces to an exact shift. The bound limits retained
energy as $M$ increases. It does not order arbitrary stencils by $M$.

To prove the claim put $v=|\theta|$. For $1\le j\le D$,

$$
 \cos((j-1)v)-\cos(jv)
 =2\sin((2j-1)v/2)\sin(v/2)\ge 1-\cos v,
$$

because the first sine has argument between $v/2$ and $\pi-v/2$.
Summing gives $1-\cos(rv)\ge |r|(1-\cos v)$ for integers $|r|\le D$.
Apply this to $X-X'$ and average over $X'$ first,

$$
 \mathcal L\ge (1-\cos v)E|X-X'|
 \ge(1-\cos v)E|X-\mu| .
$$

Put $b_{\ell}=E[(k-X)_+]$ and $b_r=E[(X-k-1)_+]$, where $y_+=\max(y,0)$.
The mean condition gives $P(X\ge k+1)=t+b_{\ell}-b_r$. Therefore

$$
 \tfrac12 E|X-\mu|=E[(X-\mu)_+]
 =t(1-t)+(1-t)b_{\ell}+tb_r .
$$

The integer lattice gives $b_{\ell}+b_r\ge M$, proving the inequality. At $0<t<1$
any off-pair mass increases the lower bound strictly above the adjacent loss.
At $t=0$ a nondeterministic offset with mean $k$ must have $b_{\ell}>0$.
If the wavelength condition holds at every step, multiplying the gains shows
that adjacent interpolation at every step maximizes retained amplitude.

### Why the constants cannot be improved

Take $0<p\le1/2$ and mean $-p$. Compare weights $p,1-p$ at $-1,0$ with
weights $p/2,1-p/2$ at $-2,0$. The wider rule has $t=1-p$ and $M=p/2$.
At $\theta=\pi/2$ it attains the boxed bound, with loss $2p-p^2$.
Reflection gives the case $t=p$. Thus the coefficient of $M$ is sharp
for each fixed $0<t<1$ across this wavelength range.

For these rules the loss ratio at $0<\theta\le\pi$ is

$$
 \frac{\mathcal L_{\rm wide}}{\mathcal L_{\rm adjacent}}
 =\frac{2-p}{1-p}\cos^2(\theta/2).
$$

Choose $\cos\theta=-p$. The ratio is $1-p/2<1$, while $D\theta=2\theta$
tends to $\pi$ from above as $p$ tends to zero. No larger universal cutoff
in $D|\theta|$ guarantees the adjacent rule loses the least energy.

### An undamped wave can even have the right phase

At $\nu=1/2$ place equal weights at $(-1-L)/2$ and $(-1+L)/2$ for an odd
integer $L\ge5$. Here $L$ denotes the stencil diameter. The variance is
$L^2/4$ compared with $1/4$ for the adjacent pair. Dividing the gains by the
exact advection factor gives $\cos(L\theta/2)$ for the wider rule and
$\cos(\theta/2)$ for the adjacent rule.

| Phase per cell | Wider rule relative to exact transport |
| --- | --- |
| $\pi/L$ | Zero amplitude |
| $2\pi/L$ | Unit amplitude with opposite phase |
| $4\pi/L$ | Exact amplitude and phase |

At $L=5$ the offsets are $-3,2$. This rule transports a wave of wavelength
$2.5h$ exactly despite **25 times the minimum spatial variance**. Even an
equal mixture of this rule and adjacent interpolation, with consecutive
offsets now present, retains more amplitude than the adjacent rule at
$4\pi/L$ and less at $\pi/L$. No fixed-stencil long-wave expansion is
violated by increasing $L$ while decreasing $\theta$ at the same rate.

## Shorter steps at fixed mesh

For adjacent interpolation at constant nonzero $a$ with all $p_i\le1$,

$$
 \bar\kappa=\frac{|a|h}{2}
 \left(1-\frac{|a|}{h}\frac{\sum_i\Delta t_i^2}{T}\right).
$$

At fixed $h,T$ this tends to $|a|h/2$ as the largest step tends to zero.
The limiting finite-wave response can also be calculated. Set
$\Lambda=|a|T/h$ and $z=e^{-\mathrm i\operatorname{sgn}(a)\theta}-1$. Then

$$
 \prod_i G_i(\theta)=\prod_i(1+p_i z)\longrightarrow\exp(\Lambda z).
$$

Indeed $\sum_i p_i=\Lambda$ and $\sum_i p_i^2\le\Lambda\max_i p_i\to0$,
so the quadratic remainders in $\log(1+p_i z)$ vanish in sum. This is the
gain of a Poisson number of one-cell jumps, as follows by expanding the
exponential. Its energy ratio is $\exp[-2\Lambda(1-\cos\theta)]$.
For fixed nonzero $\theta$ the limiting diffusivity inferred from log
amplitude is $(|a|h/2)\operatorname{sinc}^2(\theta/2)$.

In the 300 s example a four-cell wave has $\theta=\pi/2$. The original
three steps retain $25/128$ of its fluctuation energy, since each step retains
$(1-p_i)^2+p_i^2$. With 100 equal steps over the same time the ratio is
$(19409/20000)^{100}$, between 0.049809 and 0.049810. The short-step limit
$e^{-3}$ lies between 0.049787 and 0.049788.
Keeping the mesh fixed is essential. Refining $h$ at constant nonzero $|\nu|\le1$
and fixed velocity gives $\kappa=O(h)$ for the adjacent rule. These examples
illustrate the discretization and make no estimate of physical mixing.

## Checks

[Quantitative.lean](Quantitative.lean) establishes the one-step variance
bound. [Wave.lean](Wave.lean) proves the cosine comparison, the pairwise
energy identity, the half-turn inequality with its off-pair penalty and a
strict reversal for every larger cutoff. This note proves uniqueness at the
minimum and sharpness of the penalty coefficient, and derives the physical
interpretation and remaining wavelength estimates.

Run `python3 -IB advection.py`. The [standard-library script](advection.py)
checks the three-cell examples and transports a pulse and a periodic wave
in both directions. It tests the half-turn inequalities at rational cosines,
verifies the counterexamples by exact phase identities and bounds the
limiting exponential using the alternating series for $e^{-1}$.
