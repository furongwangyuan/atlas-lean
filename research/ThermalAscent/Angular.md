# A sharp finite bound for the recovered angle

A radius record can be close to the uniform-fluid profile yet give an
appreciable change in the estimated frequency. The squared frequency
behaves better. Here the bound holds for **any two admissible records**,
including zero frequency, by a finite difference argument.

Use the [three-sample model](Inversion.md) at a common sampling interval
$\Delta$. For the two triples of fourth powers $(p,q,r)$ and $(P,Q,R)$,
write $z,w\in[2,3]$ for their transformed frequencies and put

$$
 \theta(z)=\arccos((z-1)/2),\quad S(z)=z-1/z,\quad
 d_*=\min(q-p,Q-P),\quad
 \delta=\max(|P-p|,|Q-q|,|R-r|).
$$

Both gaps are positive. Let $D=|\theta(z)^2-\theta(w)^2|$.
The sharp uniform estimate is

$$
 D\le\frac{24}{5}\frac{\delta}{d_*},\qquad
 |\theta(z)-\theta(w)|\le\sqrt{\frac{24}{5}\frac{\delta}{d_*}}.
$$

The physical oscillator frequency is $\omega=\theta/\Delta$.
The corresponding bounds for its square and its value use factors
$1/\Delta^2$ and $1/\Delta$, respectively.

## Exact coefficient for a fixed pair

Order the records so $z<w$. When $z=w$ both angular errors vanish.
For distinct parameters the best constant in $D\,d_*\le C\delta$ is

$$
 C(z,w)=\frac{2w(z^2-1)(\theta(z)^2-\theta(w)^2)}
                    {(w-z)(1+zw)} < \frac{24}{5}.
$$

First, $r-p=S(z)(q-p)$ and $R-P=S(w)(Q-P)$, so

$$
 \begin{aligned}
 (S(w)-S(z))(Q-P)
  &=(R-r)-S(z)(Q-q)+(S(z)-1)(P-p)\\
  &\le 2S(z)\delta.
 \end{aligned}
$$

Use $S(z)>1$ and $S(w)-S(z)=(w-z)(1+zw)/(zw)>0$.
Multiplying by $D$ and using $d_*\le Q-P$ gives the displayed coefficient.

For attainment choose the [alternating perturbation](Errors.lean).
Put $u=w^2-1$, $v=z^2-1$ and $d=(w-z)(1+zw)/2$. The first record has
initial fourth power zero and increment $u$. It equals
$(p,q,r)=(u,(z+1)u,z^2u)$. The second has initial fourth power
$u-v+d$ and increment $v$. It equals $(p+d,q-d,r+d)$.
Thus $\delta=d$, $d_*=Q-P=w(z^2-1)$ and both inequalities are equalities.
Adding the same positive constant to every reading increases the initial
fourth powers equally and preserves all errors and gaps. The same sharp
coefficient therefore holds if both initial radii must be positive.

## Trigonometric estimate without an endpoint derivative

Write $x=\theta(z)$ and $y=\theta(w)$, so $0\le y\le x\le\pi/3$.
Put $a=(x+y)/2$ and $b=(x-y)/2$. For $0\le t\le\pi/3$ the inequality
$\tan(t/2)\ge t/2$ yields $\sin t\ge t\cos^2(t/2)$. The cosine addition
formula gives $\cos(a/2)\cos(b/2)\ge\cos((a+b)/2)\ge0$. Hence

$$
 w-z=4\sin a\sin b
 \ge 4ab\cos^2(x/2)
 = (x^2-y^2)\frac{z+1}{4}.
$$

It follows that $C(z,w)\le 8w(z-1)/(1+zw)$. The gap from $24/5$ is
strict because $3(1+zw)-5w(z-1)=(3-w)+2w(3-z)>0$.
There is no nonzero perturbation attaining the uniform coefficient.

## Approaching the uniform-fluid endpoint

Set $w=3$ so $\theta(w)=0$. From $\cos x\ge 1-x^2/2$ one has
$x^2\ge 3-z$, hence

$$
 C(z,3)\ge\frac{6(z^2-1)}{1+3z}\longrightarrow\frac{24}{5}
 \quad\text{as } z\uparrow3.
$$

For a proposed coefficient $c<24/5$ take
$z=\max(2,3-(24/5-c)/4)$. The lower bound exceeds $c$ since

$$
 6(z^2-1) - (24/5-4(3-z))(1+3z) = (3-z)(6z+2/5)>0.
$$

The same examples show why the square-root rate for the angle is optimal.
Along this family $\delta\to0$, $d_*\to24$ and $D=|\theta(z)-\theta(3)|^2$.

## Scope of the proof

[Angular.lean](Angular.lean) verifies the cosine and slope estimates, the
uniform squared-angle and angle bounds, the fixed-pair bound, attainment,
strict separation from $24/5$ for each distinct pair and a counterexample
for every smaller uniform constant. It imports the witness from
[Errors.lean](Errors.lean), which in turn imports [Inversion.lean](Inversion.lean).
The common translation to strictly positive initial radii, conversion to
physical frequency units and limiting rate interpretation above are
analytical consequences.
