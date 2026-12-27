# A sharp Lipschitz bound for the amplitude correction

For $2\le z\le3$ put $x=\tfrac12\arccos((z-1)/2)$ and
$W(z)=1/\operatorname{sinc}^2(x)$ with $\operatorname{sinc}(0)=1$.
The amplitude in the [inverse model](Inversion.md) satisfies
$\Delta^2 K=uW(z)$. For $2\le z\le w\le3$,
[Curvature.lean](Curvature.lean#L259-L294) proves

$$
 0\le W(z)-W(w)\le L(w-z),\qquad
 L=\frac{2\pi}{3\sqrt3}-\frac{\pi^2}{9}.
$$

The endpoint derivative is $W'(2)=-L$, so the constant cannot be
decreased. Also $W(2)=\pi^2/9$ and $W(3)=1$.

## Proof by differentiation in the half phase

Write $h=3-z=4\sin^2x$ and $g(x)=\sin x-x\cos x$. For $0<x\le\pi/6$,

$$
 \frac{dW}{dh}=
 \frac{x}{\sin x}\,
 \frac{g(x)}{\sin^3x}\,
 \frac{1}{4\cos x}.
$$

All three factors are nonnegative and nondecreasing. First,
$g(x)\ge0$ follows from $\cos x\le\operatorname{sinc}x$ and
$(x/\sin x)'=g(x)/\sin^2x$. For the middle factor,
[direct differentiation](Curvature.lean#L88-L136) gives

$$
 \left(\frac{g(x)}{\sin^3x}\right)'=\frac{A(x)}{\sin^4x},\qquad
 A(x)=x(\sin^2x+3\cos^2x)-3\sin x\cos x.
$$

Here $A(0)=0$ and $A'(x)=4\sin x\,g(x)\ge0$. The final factor increases
because $\cos x$ decreases and remains positive. At $\pi/6$ their
product is $L$.

Both $W$ and $Lh-W$ have nonnegative derivatives with respect to $x$
on the open interval. They extend continuously to $x=0$. This
[comparison in $x$](Curvature.lean#L211-L257) proves the bound including
uniform fluid, where $dh/dx=0$. At $x=\pi/6$ that derivative is positive,
so the inverse differential gives the claimed derivative at $z=2$.
