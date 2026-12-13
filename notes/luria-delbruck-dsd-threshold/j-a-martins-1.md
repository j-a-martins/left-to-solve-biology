# Complete monotonicity of the canonical mode thresholds

**Status.** A computer-assisted mathematical proof for independent review, not a Lean verification or an experimental result. The qualitative [problem](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold) has a proposed [formal solution](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/6). The [public handoff linked from PR 392](https://github.com/dhirabhishek/left-to-solve-biology/blob/aa1ff7266776ad48a9c5f82d9e9932029637ff1a/CANCER-HANDOFF.md#shape-of-the-critical-values-in-the-canonical-sequence) reports finite-order estimates and explicitly leaves all orders open. Here the proposed extension is an all-orders statement with the optimal Cauchy-kernel coefficient. The auxiliary finite-order argument in Appendix A is not needed beyond its analytic-root and coefficient sections and an elementary collocation lemma.

## Statement

For $m\ge2$ let $G(m)$ be the strictly positive solution of
$$
\psi_g(m-1)=\psi_g(m),\qquad \psi_g(x)=x(x^{-g}-(x+1)^{-g}).
$$
Thus the zero-based sequence is $\gamma_i=G(i+2)$. There exists a continuous $h$ with
$$
G(m)=\int_0^\infty e^{-mt}h(t)\,dt,\qquad
h(0)=1/2,\qquad h(t)>1/2\quad(t>0).
$$

It follows that $G(m)-1/(2m)$ has strictly alternating derivatives and strictly alternating forward differences of **all orders** and arbitrary positive increments. For every $r\ge1$ and any two strictly increasing lists of nonnegative real nodes, the kernel
$$
\left[G(m+x_i+y_j)-\frac{1}{2(m+x_i+y_j)}\right]_{i,j=1}^r
$$
has strictly positive determinant. In particular, for identical node lists, the threshold matrix strictly dominates one half the Cauchy matrix in quadratic-form order. The coefficient $1/2$ cannot be increased since $mG(m)\longrightarrow 1/2$.

## 1. The branch at infinity and small transform arguments

Use the equation
$$
F(z,g)=(1-z)^{1-g}+(1+z)^{-g}-2+z=0,\qquad z=1/m.
$$
The analytic-root and exact-coefficient sections of README.md, implemented by **verify.py**, give a branch $G(s)=\sum_{n\ge1}c_n s^{-n}$ holomorphic at infinity and on $|s|\ge3/2$ (continuation through the boundary by simplicity). They show
$$
c_1=1/2,\qquad c_2=1/12,\qquad c_1,\ldots,c_{1024}>0,\qquad |c_n|\le(3/2)^n.
$$
The exact $c_2$ follows by substitution in $H=F/(gz^2)=g-(g+1)z/2+(g+1)^2(g+2)z^2/12+O(z^3)$. For clarity, $H$ here uses the coefficient $(g+1)(g+2)(2g+2)/24$ at $z^2$, not a bound.

Define the entire function
$$
h(t)=\sum_{n\ge1}\frac{c_n t^{n-1}}{(n-1)!}.
$$
Termwise Laplace integration is justified by $|h(t)|\le(3/2)e^{3t/2}$ for $t\ge0$. For $0<t\le200$ the absolute tail after $n=1024$ is at most
$$
\frac{t}{200}\cdot\frac32\frac{300^{1024}}{1024!}\frac{1}{1-300/1025}
<\frac{t}{400}<c_2t .
$$
The first factor uses $(t/200)^{n-1}\le t/200$. Hence $h(t)>1/2$ there. It remains to prove this on the unbounded interval.

## 2. Analytic continuation to a slit half-plane

Write $\sigma=9/10$. For $\operatorname{Re}s\ge\sigma$, $|s|\le3/2$, off the cut $[\sigma,1]$, put
$$
z=1/s,\quad w=1-z,\quad L=-\log w,\quad M=\log(2-w),\quad a=M/L.
$$
Use principal logarithms with one-sided boundary values. In the upper half-plane $L=u-iv$ with $0\le v\le\pi$. Since
$$
|w|^2=1-(2\operatorname{Re}s-1)/|s|^2\le29/45,
$$
we have $u>1/5$ (for example $e^{2/5}<3/2$ by its Taylor series). Also $\operatorname{Re}(2-w)>1$. In the variable $T=(1-g)L$ the equation becomes
$$
\Phi(L,T)=e^{-T}+e^{aT-M}-1-w=0.
$$
Introduce the rational center, all decimals exact,
$$
p(L)=\frac{1.03640L+0.11055L^2+0.05819L^3}
{1+0.69345L+0.15500L^2+0.08396L^3}.
$$
Write $E=e^{-p}$, $J=e^{ap-M}$. The finite disk certificate **diskproof.py**, detailed below, verifies that the denominator does not vanish, $|p|\le1.9$, $|a|\le1$, and
$$
|E+J-1-w|+\frac{|E|+|J||a|^2}{180}
<\frac{|aJ-E|}{10}. \tag{1}
$$
This is also verified on the upper lip; conjugation gives the lower half. At $|T-p|=1/10$ the nonlinear Taylor remainder of $\Phi$ after its linear term has modulus at most $(|E|+|J||a|^2)/180$ because $e^{1/10}\le10/9$. Rouché's theorem applied to $(aJ-E)(T-p)$ gives one simple zero in each such disk. The strict inequality and uniqueness make the zero a holomorphic function of the parameter wherever $L$ is holomorphic; the root disks vary continuously so local branches agree. We have $|T|\le2$, whence $|G|=|1-T/L|\le11$ in this region.

At $s=3/2$, $L=\log3$ and the verifier checks $1/10<p(L)<L-1/10$. The unique root is real by conjugation, and $0<1-T/L<1$, so it agrees with the exterior germ: the strict-convexity proof in Appendix A requires only $s-1>0$, not $s\ge2$, and the positive root lies inside the exterior branch's unit disk. The two germs agree by simplicity. They continue to agree along the connected arc $|s|=3/2$, $\operatorname{Re}s\ge\sigma$: equality extends locally by uniqueness and is closed by continuity. This glues the inside and outside branches to a bounded analytic continuation on the slit region. The outside branch satisfies $|G|<1$.

## 3. Sign and size on the cut

For $\sigma<x<1$ at the upper boundary, $w<0$ and $L=\log(x/(1-x))-i\pi$. Since $|T|\le2$, $|G-1|\le2/\pi<1$. If $G$ were real, the imaginary part of $e^{(G-1)L}$ would force $G-1$ to be an integer. The only possibility $G=1$ fails because $F(z,1)=z^2/(1+z)>0$. Thus $\operatorname{Im}G(x+i0)$ never vanishes there. The same disk certificate gives
$$
\operatorname{Im}G(x+i0)<-1/20\quad\text{for }\ 97/100\le x\le98/100.
$$
Continuity now gives negative imaginary part on the entire upper lip.

## 4. Inverse Laplace density for large arguments

Put $B(s)=G(s)-1/(2s)$. For $|s|\ge3$ the coefficient bound gives $|B(s)|\le(9/2)|s|^{-2}$. Consequently for $t>0$
$$
h(t)-1/2=\frac{1}{2\pi i}\int_{3-i\infty}^{3+i\infty}e^{st}B(s)\,ds.
$$
Indeed, the absolutely integrated series starts at $s^{-2}$; close each term to the left and take its residue at zero. Shift the contour to $\operatorname{Re}s=\sigma$, going around the cut. The horizontal segments vanish by the same quadratic decay, and the short circular arcs at the cut endpoints vanish by boundedness. The two lip values are conjugate, so
$$
h(t)-1/2=
\frac{1}{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty}e^{st}B(s)\,ds
-\frac1\pi\int_{\sigma}^{1}e^{xt}\operatorname{Im}G(x+i0)\,dx .
$$
The vertical integral uses the respective one-sided limits at height zero. Its absolute value is at most $13 e^{\sigma t}$: for $|\operatorname{Im}s|\le3$ use $|B|\le12$, and outside this segment use $(9/2)|\operatorname{Im}s|^{-2}$, giving $(72+3)/(2\pi)<13$. The cut contribution is positive and is at least $e^{0.97t}/8000$ using Section 3 and $\pi<4$. For $t\ge200$ this exceeds $13e^{0.9t}$ since $e^{14}>13\cdot8000$. This completes the proof of the strict lower bound on $h$.

## 5. Consequences

The original sequence has an explicit Hausdorff moment representation. Substitute $y=e^{-t}$:
$$
\gamma_i=\int_0^1 y^i\,[y h(-\log y)]\,dy.
$$
The residual sequence $\gamma_i-1/(2(i+2))$ has density $y(h(-\log y)-1/2)$, strictly positive for $0<y<1$.

The proof also extends to real $m>1$. The cut formula and boundedness give $h(t)=O(e^t)$, hence the integral is analytic on $\operatorname{Re}m>1$ and agrees with the continued $G$ there by the identity theorem. For real $m>1$ the integral is positive, solves $F=0$, and so gives the unique positive root by the same strict-convexity argument (which only needs $m-1>0$).

Differentiate the integral or take successive signed forward differences: a derivative of signed order $k$ inserts $t^k$, and each signed difference of positive step $b$ inserts $1-e^{-bt}$. All factors are strictly positive for $t>0$. Use $h(t)-1/2$ for the residual kernel.

For the determinant, expand by permutations and apply Fubini with weight $e^{-mt}(h(t)-1/2)dt$. Symmetrizing the variables gives the integral over $0<t_1<\cdots<t_r$ of
$$
\det[e^{-x_i t_j}]\,\det[e^{-y_i t_j}]
\prod_{j=1}^r e^{-m t_j}(h(t_j)-1/2)\,dt_j.
$$
Both determinants have sign $(-1)^{r(r-1)/2}$ and are nonzero: reverse the orders of the exponential rates to make them increasing, then all initial Wronskians are positive by the Vandermonde formula, and use the elementary collocation argument in Appendix A. This gives strict positivity and proves the quadratic-form comparison by Sylvester's criterion.

## 6. Audit trail for the disk certificate

Run **python3 verify.py** and **python3 diskproof.py** with Python 3.8 or newer; only the standard library is needed. The first uses exact rational and integer interval checks. The second uses integer complex disks at scale $S=10^{15}$: a triple $(a,b,r)$ contains the complex disk of center $(a+ib)/S$ and radius $r/S$.

* Norms are rounded outward by integer square root. Products use the radii bound $|x|r_y+|y|r_x+r_xr_y$; inversion uses $r/(|x|(|x|-r))$. Each truncating complex operation allows three units of last place, covering the square-root-of-two center truncation and the radius truncation. All division tests exclude zero denominators.
* Exponentials use degree 18 at the center divided by 64, remainder at most $3/19!<1/S$, then six squarings. Input variation with radius $r<1$ adds at most $|e^{x_0}|r/(1-r)$. For $M$ use $\log2-\sum_{j=1}^{48}(w_0/2)^j/j$, with $|w_0|\le0.9$. The tail is below $1/S$ and variation adds at most $r/(2-|w_0|-r)$. The enclosure of $\log 2$ is checked via $2\operatorname{atanh}(1/3)$.
* For $u\in[1/5,32]$, $-v\in[-\pi,0]$, cover with squares of side $0.4$, enclosing each in a disk. A square is discarded only if $|z|<2/3$ or $9|z|^2>10\operatorname{Re}z$ throughout, excluding the domain. Otherwise check (1) directly or bound the residual by its center value plus the disk radius times a bound on the derivative
$$
(aJ-E)p'(L)+J\big((M'-a)p(L)/L-M'\big)+w,\qquad M'=w/(2-w).
$$
If undecided, subdivide into four squares; failure at depth 12 raises an error. Observed: 359 discarded, 276 direct, 1,805 derivative checks, maximum depth 5.
* For $u\ge32$ use $q=1/L$, $|q|\le1/32$, $|w|<10^{-13}$. Divide numerator and denominator of $p$ by $L^3$ and evaluate $p=\log 2+(p-\log 2)$ after collecting the numerator of the difference, to reduce overestimation. The far check uses the stronger bound with $|J|$ instead of $|J||a|^2$.
* For the cut subinterval use $\log(x/(1-x))\in[3.4,4]$. The 60 disks centered at $3.405+0.01j-3.141i$ for $j=0,\ldots,59$ with radius $0.006$ cover the relevant line, since $3.14<\pi<22/7$. Enclose $1-(p(L)+\delta)/L$ with $|\delta|\le0.1$.

These finite checks certify the numerical inequalities, not the analytic argument or any claim of priority. No all-order positivity of the individual Taylor coefficients is assumed.

---

## Appendix A. Analytic root, coefficient certificate, and collocation

A computer-assisted mathematical extension for the [canonical sequence](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold). This is not a Lean submission or an experimental finding. The [existing solution proposal](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/6) addresses the qualitative mode statement. A [public prior note](https://github.com/dhirabhishek/left-to-solve-biology/blob/aa1ff7266776ad48a9c5f82d9e9932029637ff1a/CANCER-HANDOFF.md#shape-of-the-critical-values-in-the-canonical-sequence) gives alternating finite differences through order 32 for increments at least one, and positive definite symmetric matrices through size 17 for gaps at least one. We adapt the same normalized equation but use a complex disk estimate, coefficient enclosures, and derivative matrices to remove both spacing restrictions.

### Claim

Let $\psi_g(x)=x(x^{-g}-(x+1)^{-g})$, and let $G(m)$ be the unique strictly positive root of $\psi_g(m-1)=\psi_g(m)$ for real $m\ge2$. The problem's zero-based sequence is $\gamma_i=G(i+2)$.

For every $0\le\lambda\le0.499999$, put $f(m)=G(m)-\lambda/m$.

1. For $0\le k\le78$, $(-1)^k f^{(k)}(m)>0$. Consequently the signed forward differences of $f$ of the same orders are strictly positive for **arbitrary positive increments**, not just integers or increments at least one.
2. For $1\le r\le32$ and any two strictly increasing lists of nonnegative real numbers $x_1,\ldots,x_r$ and $y_1,\ldots,y_r$,
$$
\det[f(m+x_i+y_j)]_{i,j=1}^r>0 .
$$
In particular, for identical node lists, the matrix of $G$ strictly dominates $0.499999$ times the corresponding Cauchy matrix in quadratic-form order.

This argument alone does not give all orders. The companion ALL_ORDERS.md adds analytic continuation and inversion to address all orders separately; its proof does not depend on the finite-order tail or Laguerre estimates here.

### Analytic root and a uniform coefficient bound

For $z=1/m$ use the normalized equation
$$
F(z,g)=(1-z)^{1-g}+(1+z)^{-g}-2+z=0.
$$
This is $m^{g-1}$ times the difference of the two $\psi$ values. For real $m\ge2$, $F(z,0)=0$ and $F$ is strictly convex in $g$. Its derivative at zero is negative: writing $n=m-1$ gives $mF_g(z,0)=n\log(1+1/n)-(n+1)\log(1+1/(n+1))<0$ because $x\log(1+1/x)$ is strictly increasing on $x>0$. Also $F(z,1)=z^2/(1+z)>0$. This gives the unique positive root in $(0,1)$.

For complex $|z|<1$ take the logarithms continued from $z=0$. Remove the trivial root by defining $H=F/(gz^2)$ with removable singularities filled in. Write $(v)_k=v(v+1)\cdots(v+k-1)$, with $(v)_0=1$. The binomial series has coefficient of $z^{j-2}$ in $H$ equal to
$$
\frac{(g+1)_{j-2}}{j!}
\begin{cases}
2g+j-2,& j\ {\rm even},\\
-j,& j\ {\rm odd}.
\end{cases}
$$
In particular $H(0,g)=g$. Pair neighbors by multiplying by $1+z$:
$$
(1+z)H=g+\frac{g-1}{2}z+
\sum_{j\ge4}\frac{(g-1)(g+1)_{j-3}}{j!}
\begin{cases}
2g+3j-4,& j\ {\rm even},\\
j,& j\ {\rm odd}
\end{cases}
z^{j-2}.
$$

On $|g|=1$ let $s=|1-g|/2$. For $j\ge4$ the modulus of the coefficient just displayed equals
$$
2s\prod_{\ell=1}^{j-3}
\sqrt{1-\frac{4\ell s^2}{(\ell+1)^2}}
\begin{cases}
\displaystyle \frac{3j-2}{j(j-1)}
\sqrt{1-\frac{8(3j-4)s^2}{(3j-2)^2}}, & j\ {\rm even},\\
1/(j-1),& j\ {\rm odd}.
\end{cases}
$$
It is at most 2. At $R=2/3$, split $s\in[0,1]$ into 128 equal intervals. Use each interval's upper endpoint for the factor $s$ outside the roots and its lower endpoint inside the roots. Round each square root upwards to a multiple of $10^{-7}$ using integer square root. Sum through $j=30$, including the bound $sR$ on the linear term, and add $2R^{29}/(1-R)$ for the tail. The attached verifier gives
$$
|(1+z)H-g|<0.932197<1\qquad (|g|=1,\ |z|\le R).
$$
By Rouché's theorem there is exactly one zero in $|g|<1$ counted with multiplicity; thus it is simple. The implicit function theorem and uniqueness give a holomorphic branch $g(z)=\sum_{n\ge1}c_nz^n$ on the disk, with $g(0)=0$. Cauchy's bound gives $|c_n|\le(3/2)^n$. The unique positive real root above shows $G(m)=g(1/m)$ for $m\ge2$.

### Exact finite checks

The accompanying standard-library Python verifier checks $c_1,\dots,c_{1024}>0$ by integer interval arithmetic. Here is why the check suffices. The series for $H$ starts with $g-(g+1)z/2+\cdots$, so $c_1=1/2$. Given the first $n-1$ coefficients, $n\ge2$, set the remaining coefficients provisionally to zero, obtaining the polynomial $p$. Then
$$
c_n=-2[z^{n+3}]F(z,p(z)).
$$
Indeed $F=gz^2H$ and $H(z,g(z))=0$, so $H(z,p(z))=-c_n z^n+O(z^{n+1})$ since $H_g(0,0)=1$. This proves the formula without dividing numerically by a small number.

To implement it, write $A=-p\log(1-z)$, $B=-p\log(1+z)$, $U=\exp A$, $V=\exp B$. Compute $A_j$ by summing $c_i/(j-i)$ over $1\le i<n$, $i<j$, and $B_j$ by including the signs $(-1)^{j-i}$. For $T=A,B$ and $W=\exp T$,
$$
W_j=T_j+\frac1j\sum_{i=2}^{j-2} i T_i W_{j-i},
$$
using $T_0=T_1=W_1=0$ and $W_0=1$. Only indices $n+1,n+2,n+3$ need recomputation, and the provisional coefficient sought is $U_{n+3}+V_{n+3}-U_{n+2}$. After finding $c_n$, the values at index $n+1$ change by $+c_n$ for $A,U$ and $-c_n$ for $B,V$; these corrected values are final.

Every pair of integers $(x,e)$ encloses $(x\pm e)/S$ for the same scale $S$. To divide an integer center and radius by a positive integer $b$, use $\lfloor x/b\rfloor$ and $\lfloor e/b\rfloor+2$. For multiplication before rescaling, use center $xy$ and radius $|x|f+|y|e+ef$ for the product of $(x,e)$ and $(y,f)$. Tests require strictly positive lower endpoints. No floating-point decision is used.

### Derivatives

Set $N=1024$. In $(-1)^k f^{(k)}$ the first term contributes at least $10^{-6}k!m^{-k-1}$. The other checked terms contribute positively. After division by $k!m^{-k-1}$ the absolute tail is at most
$$
2\sum_{n>N}(3/4)^n\binom{n+k-1}{k}
\ \le\
\frac{2(3/4)^{N+1}\binom{N+78}{78}}{1-\tfrac34(1+78/(N+1))}<10^{-6}.
$$
The ratio bound uses $k\le78$ and $n\ge N+1$. Uniform convergence locally at $m\ge2$ justifies differentiation term by term. Integrating a signed derivative over a box of side lengths given by the increments proves the forward-difference claim.

### Mixed derivatives and the spacing-free determinant bound

For any $1\le r\le32$ consider the matrix $[(-1)^{i+j} f^{(i+j)}(m)]_{0\le i,j<r}$. A term $m^{-n}$ in the series gives the quadratic form, at the vector of coefficients of a polynomial $P$ of degree $<r$,
$$
\int_0^\infty e^{-mx}\frac{x^{n-1}}{(n-1)!}P(x)^2\,dx .
$$
The first term therefore dominates $10^{-6}$ times the form for $n=1$, and the other checked terms are positive. After rescaling $u=mx$, write $Q(u)=P(u/m)$. The polynomials $L_i(u)=\sum_{a=0}^i(-1)^a\binom ia u^a/a!$ are orthonormal for $e^{-u}du$ on $[0,\infty)$: integrating the product of two generating functions $(1-t)^{-1}\exp(-ut/(1-t))$ with parameters $s,t$ near zero gives $(1-st)^{-1}$. Thus Cauchy–Schwarz gives
$$
Q(u)^2\le\left(\int_0^\infty e^{-v}Q(v)^2\,dv\right)\sum_{i=0}^{31} L_i(u)^2.
$$
For $q=n-1$ define the integer
$$
B(q)=\sum_{i=0}^{31}\sum_{a,b=0}^i
\binom ia\binom ib\binom{q+a+b}a\binom{q+b}b .
$$
Expanding the squares and taking absolute values shows that $B(q)$ bounds the integral of $e^{-u}u^q/q!$ times the sum of squares. Each summand's ratio on incrementing $q$ is $1+(a+b)/(q+1)\le1+62/(q+1)$. Hence the absolute tail divided by the $n=1$ form is at most
$$
2\sum_{n>N}(3/4)^n B(n-1)
\ \le\
\frac{2(3/4)^{N+1}B(N)}
{1-\tfrac34(1+62/(N+1))}<10^{-6}.
$$
This proves strict positive definiteness of the mixed-derivative matrices. Conjugating by $\operatorname{diag}((-1)^i)$ removes the signs, preserving positive definiteness.

Finally, functions $v_1,\ldots,v_r$ with strictly positive initial Wronskians have strictly positive collocation determinants at ordered distinct nodes. To see it, divide each row by the positive $v_1$ at that node, and subtract consecutive rows from bottom to top. Expand along the first column. The remaining determinant is the integral, over the successive node intervals, of a collocation determinant for $(v_j/v_1)'$, $2\le j\le r$. Its initial Wronskians of size $k$ equal the original ones of size $k+1$ divided by $v_1^{k+1}$, by the product rule and expansion along the constant column. Induction proves strict positivity since the integration points are strictly ordered in the interior.

Apply this argument first in $y$ to the functions $f^{(i)}(m+x+y)$, $0\le i<r$, at fixed $x$. Their initial Wronskians are the positive mixed-derivative determinants just obtained. The resulting collocation determinants, transposed, are precisely the initial Wronskians in $x$ for the functions $f(m+x+y_j)$. Apply the argument again in $x$ to conclude. When the two lists coincide, Sylvester's criterion gives the claimed strict quadratic-form bound.

### Reproduction

Run **python3 verify.py** under Python 3.8 or newer. The finite checks are not a formalization of the analytic steps. The first ten enclosures are printed only as a cross-check; the proof uses the one-sided integer tests, not the printed approximations.

## Appendix B. Standalone checkers

Save the first block as `verify.py` and the second as `diskproof.py`; run each with Python 3.

```python
"""Finite integer and rational checks for the threshold-shape bounds."""
from fractions import Fraction as Q
from math import comb, isqrt

N, K, d = 1024, 78, 32

def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sqrt_up(x):
    scale = 10**7
    return Q(1+isqrt(x.numerator*scale**2//x.denominator), scale)


def rouche():
    bins, J, r = 128, 30, Q(2, 3)
    worst = 0
    for b in range(bins):
        s, t = Q(b, bins), Q(b+1, bins)
        bound = t*r
        prod = 1
        for j in range(4, J+1):
            l = j-3
            prod *= sqrt_up(1-4*l*s*s/(l+1)**2)
            factor = (Q(1, j-1) if j%2 else
                      Q(3*j-2, j*(j-1))*sqrt_up(1-8*(3*j-4)*s*s/(3*j-2)**2))
            bound += 2*t*prod*factor*r**(j-2)
        bound += 2*r**(J-1)/(1-r)
        worst = max(worst, bound)
    check(worst < Q(932197,10**6), 'Rouche bound')
    print('Rouche upper bound, millionths:', 1+int(worst*10**6), flush=True)


def coefficients(L):
    # A pair (v,e) encloses [(v-e)/S, (v+e)/S].
    S = 1 << (4*L+64)
    c = [(0, 0), (S//2, 0)]
    A, B, U, V = [[(0, 0)]*(L+4) for _ in range(4)]
    U[0] = V[0] = (S, 0)
    A[2] = U[2] = c[1]
    B[2] = V[2] = (-S//2, 0)

    def update(j, T, W):
        u, v = T[j]
        p, q = 0, 0
        for i in range(2,j-1):
            x,e = T[i]
            y,f = W[j-i]
            p += i*x*y
            q += i*(abs(x)*f+abs(y)*e+e*f)
        W[j] = (u+p//(j*S), v+q//(j*S)+2)

    for n in range(2,L+1):
        # Higher coefficients of g are provisionally zero.
        for j in range(n+1,n+4):
            a, b, e = 0, 0, 0
            for i in range(1,n):
                x,f = c[i]
                k = j-i
                term = x//k
                a += term
                b += -term if k%2 else term
                e += f//k+2
            A[j], B[j] = (a,e), (b,e)
            update(j, A, U)
            update(j, B, V)
        x = -2*(U[n+3][0]+V[n+3][0]-U[n+2][0])
        e = 2*(U[n+3][1]+V[n+3][1]+U[n+2][1])
        check(x>e, 'coefficient '+str(n))
        c.append((x,e))
        for T,sign in ((A,1),(U,1),(B,-1),(V,-1)):
            y,f = T[n+1]
            T[n+1] = (y+sign*x,f+e)
    print('Positive coefficients:', L, 'upper bound on final radius: 2^', c[-1][1].bit_length()-(4*L+64))
    print('First ten intervals, outward endpoints in 1e-12 units:',
          [((x-e)*10**12//S, -((e-x)*10**12//S)) for x,e in c[1:11]])


def tails():
    factor = 2*Q(3,4)**(N+1)
    def bound(order, first_sum):
        ratio = Q(3*(N+1+order), 4*(N+1))
        check(ratio<1, 'geometric ratio')
        upper = factor*first_sum/(1-ratio)
        check(upper<Q(1,10**6), 'geometric tail')
        return 1+int(upper*10**12)
    print('Derivative tail upper bound, trillionths:', bound(K,comb(N+K,K)))
    total = sum(comb(i,a)*comb(i,b)*comb(N+a+b,a)*comb(N+b,b)
                for i in range(d) for a in range(i+1) for b in range(i+1))
    print('Quadratic form tail upper bound, trillionths:', bound(2*d-2,total))


if __name__ == '__main__':
    rouche()
    tails()
    coefficients(N)
```

```python
"""Rigorous Rouché check in the slit half-plane. Python integer disks."""
from math import isqrt, factorial
from fractions import Fraction as Q

S = 10**15
def chk(bool_, desc='failed inequality'):
    if not bool_: raise ArithmeticError(desc)

class Disk:
    __slots__=('a','b','r','mu')
    def __init__(self,a,b=0,r=0):
        self.a,self.b,self.r=a,b,r
        self.mu=isqrt(a*a+b*b)
    def lo(self): return max(0,self.mu-self.r)
    def hi(self): return self.mu+1+self.r
    def mid(self): return Disk(self.a,self.b)
    def __neg__(self):return Disk(-self.a,-self.b,self.r)
    def __add__(x,y):return Disk(x.a+y.a,x.b+y.b,x.r+y.r)
    def __sub__(x,y):return Disk(x.a-y.a,x.b-y.b,x.r+y.r)
    def __mul__(x,y):
        rad=((x.mu+1)*y.r+x.r*y.hi())//S+3
        return Disk((x.a*y.a-x.b*y.b)//S,(x.a*y.b+x.b*y.a)//S,rad)
    def inv(x):
        if not x.lo(): raise ZeroDivisionError
        den=x.a*x.a+x.b*x.b
        return Disk(x.a*S*S//den,-x.b*S*S//den,
                    x.r*S*S//(x.mu*x.lo())+3)
    def __truediv__(x,y):return x*y.inv()
    def div(x,k):
        return Disk(x.a//k,x.b//k,x.r//k+3)
    def wide(x,r):return Disk(x.a,x.b,x.r+r)

one = Disk(S)
two = Disk(2*S)
log2 = Disk(693147180559945,0,1)

def exp(x):
    # Taylor in x/64, enclosing the discarded terms by 3/19!
    if x.r>=S or x.hi()>64*S: raise ZeroDivisionError
    v=x.mid().div(64)
    e=one
    for j in range(18,0,-1):
        e=one+(v*e).div(j)
    e=e.wide(1)
    for _ in range(6):e=e*e
    return e.wide(e.hi()*x.r//(S-x.r)+1)

def log_two_minus(w):
    # At w0 center: log(2-w0)=log(2)-sum((w0/2)^k/k).
    if w.mu+1>9*S//10 or w.hi()>=2*S: raise ZeroDivisionError
    v=w.mid().div(2)
    a=Disk(0)
    for j in range(48,0,-1):
        a=v*(one.div(j)+a)
    return (log2-a).wide(2 + w.r*S//(2*S-w.hi()))

A,B,C = (Disk(i*(S//100000)) for i in [103640,11055,5819])
D,E,F = (Disk(i*(S//100000)) for i in [69345,15500,8396])
def ratio(l):
    n1=A+l*(B+l*C)
    n=l*n1
    d1=D+l*(E+l*F)
    d=one+l*d1
    return n/d

def evaluate(l):
    w=exp(-l)
    m=log_two_minus(w)
    t=ratio(l)
    a=m/l
    e=exp(-t)
    f=exp(a*t-m)
    return w,m,t,a,e,f

def certify(l):
    try:
        w=exp(-l)
        z=one-w
        if 3*z.hi()<2*S or 9*z.lo()**2>10*S*(z.a+z.r):
            return 0
        w,m,t,a,e,f=evaluate(l)
        if t.hi()>19*S//10 or a.hi()>S: return -1
        # Absolute bound for the t-nonlinear terms on radius 1/10.
        rem = (e.hi()+f.hi()*a.hi()**2//(S*S)+1)//180+1
        dt = a*f-e
        slack = dt.lo()//10-rem
        if slack<=0:return -1
        # Enclose the residual at the center rational function.
        if (e+f-one-w).hi()<slack:return 1
        # Sharper: evaluate at the point and bound variation by derivatives.
        tc = (A+l*(B+B+l*(C+C+C))-t*(D+l*(E+E+l*(F+F+F))))/(one+l*(D+l*(E+l*F)))
        md=w/(two-w)
        dl=dt*tc+f*((md-a)*t/l-md)+w
        w0,m0,t0,a0,e0,f0=evaluate(l.mid())
        val=(e0+f0-one-w0).hi()+dl.hi()*l.r//S+1
        if val<slack:return 2
    except ZeroDivisionError: pass
    return -1

def compact():
    # Rectangles of initial width 0.4. The union covers [0.2,32] x [-pi,0].
    count=[0,0,0]
    depth=0
    def visit(a,b,h,k):
        nonlocal depth
        val=certify(Disk(a,b,isqrt(2*h*h)+1))
        if val>=0:
            count[val]+=1
            depth=max(depth,k)
            return
        if k>=12:raise ArithmeticError(('undecided',a,b,h))
        u=(h+1)//2
        for da in (-u,u):
            for db in (-u,u):
                visit(a+da,b+db,u,k+1)
    for i in range(80):
        for j in range(8):
            visit((2*i+2)*S//5,-(2*j+1)*S//5,S//5,0)
    print('Compact boxes by check:',count,'max depth:',depth)

def side():
    chk(3*S<factorial(19))
    chk(Q(9,20)**49/(1-Q(9,20))<Q(1,S))
    ln=2*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(20))
    chk(Q(log2.a-1,S)<ln<ln+Q(3,3**41)<Q(log2.a+1,S))
    # Uniform half-plane part u>=32, q=1/L, |q|<=1/32.
    q=Disk(0,0,S//32)
    w=Disk(0,0,100)    # e^-32 < 10^-13
    chk(sum(Q(32**j,factorial(j)) for j in range(40))>10**13)
    m=log_two_minus(w)
    t=log2+(C-F*log2+q*(B-E*log2+q*(A-D*log2-q*log2)))/(F+q*(E+q*(D+q)))
    a=m*q
    e=exp(-t); f=exp(a*t-m)
    chk(t.hi()<19*S//10 and a.hi()<S)
    chk(180*(e+f-one-w).hi()+e.hi()+f.hi()<18*(a*f-e).lo(),'far half-plane')
    # Real-axis gluing point L=log(3); 1.09 < log 3 < 1.10.
    l=Disk(1095*S//1000,0,5*S//1000)
    chk(exp(l.mid()-Disk(5*S//1000)).hi()<3*S<exp(l.mid()+Disk(5*S//1000)).lo())
    t=ratio(l)
    chk(t.a-t.r>S//10 and t.a+t.r+S//10<l.lo(),'gluing')
    # Upper lip of m in [.97,.98] corresponds to 3.4<=u<=4 and v=pi.
    chk(exp(Disk(34*S//10)).hi()*3<97*S and exp(Disk(4*S)).lo()>49*S)
    for j in range(60):
        l=Disk((3405+10*j)*S//1000,-3141*S//1000,6*S//1000)
        g=one-ratio(l).wide(S//10)/l
        chk(g.b+g.r<-S//20,'jump')
    chk(Q(3,2)*Q(300**1024,factorial(1024))/(1-Q(300,1025))<Q(1,2))
    chk(exp(Disk(14*S)).lo()>13*8000*S,'contour dominance')
    print('Far half-plane, gluing, cut and density checks passed.')

if __name__=='__main__':
    side()
    compact()
```
