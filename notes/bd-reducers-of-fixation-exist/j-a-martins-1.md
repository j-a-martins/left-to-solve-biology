# The complete fitness sign diagram for two equal-cross pairs

**Supplementary mathematical note.** This treats two arbitrary nonnegative chord weights, including the one-chord diamond. It classifies the gap throughout the fitness axis, rather than only testing whether a graph is a strict reducer. The proof uses a finite Markov chain and an exact polynomial identity. It makes no claim to priority, acceptance or biological prediction.

## Statement

Take four sites in two pairs. All four edges between pairs have weight one. The two edges within pairs have weights \(w,v\ge0\), either of which may vanish. Under birth–death updating with mutant fitness \(r>0\), resident fitness one, and uniform initial placement of one mutant, let

\[
G(r)=\frac{r^3}{(1+r)(1+r^2)}-\Phi(r),
\]

where \(\Phi\) is the fixation probability on this graph. Set
\[
p=1/(w+2),\quad q=1/(v+2),\quad z=p+q,\quad u=(p-q)^2.
\]
Thus \(0<p,q\le 1/2\), \(0<z\le1\), \(0\le u<1/4\), \(u<z^2\), \(u\le(1-z)^2\). These last three bounds and the range of \(z\) are also sufficient, by \(p,q=(z\pm\sqrt u)/2\).

If \(u=0\), the gap vanishes identically; this includes both chords absent. Otherwise define
\[
J=1+z-2u,\quad L=\frac{2+3z-z^2-u}{J},\qquad
A=(1-4u)(6u-8z^2+3z+2),\quad h=-2J(9u+7z^2-4),\quad
D=\frac{hL-A}{7}.
\]
The following rules give the complete sign diagram.

1. \(G(1)=0\). If \(A=h=0\), then \(G\equiv0\). For unequal weights this occurs precisely at \(z=14/19,\ u=8/361\), equivalently \(\{p,q\}=\{(7+\sqrt2)/19,(7-\sqrt2)/19\}\).
2. If \(AD<0\), there is a unique \(r_*>0\) solving
   \[
   A(r_*-1)(7r_*^2+1)+h[7r_*^2+(7-L)r_*+L]=0.
   \]
   Then \(\operatorname{sgn}G(r)=\operatorname{sgn}[A(r-1)(r-r_*)]\). The root is below, at or above one according as \(Ah\) is positive, zero or negative. It is simple in the bracketed cubic; if it coincides with neutrality, the gap has a double zero.
3. Otherwise, excluding the identity case, the sign is \(\operatorname{sgn}[A(r-1)]\) if \(A\ne0\), and \(\operatorname{sgn}[h(r-1)]\) if \(A=0\). \(D=0\) alone is a boundary at zero fitness, not another positive crossing.

In particular, away from equality there is **at most one non-neutral positive crossing**. On \(h=0\) (the conic \(4p^2-pq+4q^2=1\)),
\[
A=(1-4u)(2z+1)(14-19z)/3.
\]
This gives strict reduction for \(z<14/19\), strict increase for \(z>14/19\), and exact equality at \(z=14/19\), always excluding the equal-weight case. On this conic, \(u=(4-7z^2)/9\) and for \(u>0\) the admissible range is \(5/8\le z<2/\sqrt7\): the lower endpoint is the one-chord weight-six graph, and the upper endpoint would have equal chords.

## Exact identity

The two mutant counts \((i,j)\in\{0,1,2\}^2\) give seven nonabsorbing states after deleting \((0,0)\) and \((2,2)\). The within-pair swaps preserve all transition probabilities. Cancel the common total fitness in each first-step equation. The four type-change rates, ordered by gain and loss in the first and then second pair, are

\[
r(2-i)[i(1-2p)+jq],\quad i[(2-i)(1-2p)+(2-j)q],
\]
\[
r(2-j)[j(1-2q)+ip],\quad j[(2-j)(1-2q)+(2-i)p].
\]

Build \(M\) with the exit-rate sum on its diagonal and negatives of transition rates to other transient states off-diagonal. Let \(b\) list the rates to full fixation. Write \(e\) for the column indicator of the two states with \(i+j=1\), \(U=\det M\) and
\[
V=\det\begin{pmatrix}M&b\\-e^\top&0\end{pmatrix}.
\]
The graph is connected even if both chords are absent. At every physical parameter point a sequence of positive-rate steps reaches absorption from every nonabsorbing state. The embedded finite jump chain is transient: there are a common finite step bound and positive lower probability for absorption within that bound. Its transient matrix \(R\) satisfies \(\rho(R)<1\). After extracting positive row sums, \(M\) has factor \(I-R\); \(\det(I-tR)\) stays nonzero for \(0\le t\le1\) and starts at one, so **\(U>0\)**. By the Schur complement and equal mass of the singleton states, \(\Phi=V/(2U)\).

Put \(d(r)=7r^2+(7-L)r+L\) and \(7P=A(r-1)(7r^2+1)+hd(r)\). The polynomial identity is
\[
2r^3U-(1+r)(1+r^2)V=16r^3u(r-1)(r+1)P.
\]
Dividing by \(2U(1+r)(1+r^2)>0\) proves the claimed sign reduction. The right-hand side is polynomial: \(hL=-2(9u+7z^2-4)(2+3z-z^2-u)\). The identity was obtained by symbolic elimination and independently tested by exact integer determinant interpolation in the companion verifier.

Each of the seven rate rows is at most linear in each of \(p,q,r\) separately. The border row is constant. Thus the left side has degree at most \((7,7,10)\) in \((p,q,r)\), and the right side at most \((6,6,8)\). The verifier scales the seven rate rows by 20 and checks the identity at \(p,q\in\{1/20,\dots,8/20\}\), \(r\in\{1,\dots,11\}\), 704 exact points. Successive univariate interpolation proves the identity everywhere, including the omitted physical boundaries. The checker uses only Python's standard library. Save the standalone Python block below and run it without optimization. An independently implemented 14-state labelled chain also checks the sign at 1,000 exact parameter points, including zero and equal chords; those additional points test the stochastic interpretation, not the polynomial degree argument.

## The monotonicity step

We have \(J>0\). Also
\[
J(L-2)=z(1-z)+3u\ge0,\qquad J(3-L)=1+z^2-5u\ge0.
\]
For the latter bound, use \(u\le z^2\) if \(z\le1/2\) and \(u\le(1-z)^2\) otherwise. The residuals are \(1-4z^2\) and \((2z-1)(4-2z)\). Thus \(2\le L\le3\), and \(d(r)>0\).

Set \(T(r)=(r-1)(7r^2+1)/d(r)\). Direct differentiation gives
\[
\frac{d(r)^2T'(r)}7
=7r^4+8r^3+(2r-1)^2+2(3-L)r(r-1)^2>0.
\]
Consequently \(7P/d=A T+h\) is strictly monotone when \(A\ne0\), constant otherwise. At \(r\downarrow0\) its limit is \(7D/L\); at \(r=1\) it equals \(h\); at infinity \(T(r)\sim r\). This proves the classification, including equality cases. On the conic the displayed factorization of \(A\) follows by substitution. For the range on that conic, \(u<z^2\) forces \(z>1/2\) and \(u\le(1-z)^2\) then forces \(z\ge5/8\).

## One chord and prior scope

For \(v=0\), \(q=1/2,\ p=1/(w+2)\). Direct substitution gives \(P=4P_{\rm one}/(w+2)^4\), where
\[
P_{\rm one}=(w+1)(3w^2+w-12)r^3-(2w^3+3w^2+23w+36)r^2
+(w^3+2w^2-25w-36)r-w^2-9w-12.
\]
The constant coefficient is negative. The leading coefficient changes sign at \(a=(\sqrt{145}-1)/6\), so a positive root exists exactly when \(w>a\); it equals one only at \(w=6\). The extra crossing decreases strictly with \(w\): for fixed \(r>0\), the cubic \(P_{\rm one}\) in \(w\) has positive leading coefficient \(r(3r^2-2r+1)\), negative linear and constant coefficients, hence just one positive root. As \(w\downarrow a\), this root tends to infinity, and as \(w\to\infty\), it tends to zero. Moreover, \(w r_*\to1\), since \(P_{\rm one}(w,c/w)/w^2\to c-1\) for every fixed \(c>0\). The case \(w=0\) is separately covered by \(u=0\). Exchanging pairs covers \(w=0,v>0\).

[The challenge](https://lefttosolve.com/biology/p/bd-reducers-of-fixation-exist) concerns existence. [PR #17](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/17) supplies a witness. [PR #164](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/164) already classifies strict reducers for exactly these equal cross edges, by a seven-state determinant and the necessary conic. [PR #284](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/284) allows split cross weights and classifies signs on its tangent locus; outside it, its stated result gives a change of sign at neutrality. Its symbols specialize to \(x=2p,\ y=2q,\ t=1/2,\ g=(9u+7z^2-4)/4\). The refinement here is the **complete off-conic sign rule and positive-crossing count** in the equal-cross family. Neither the existence result nor the tangent-locus classification should be submitted as new. This note does not assume the same crossing bound for split cross weights.

## Standalone exact checker

```python
from fractions import Fraction as F

def det(M):
    M=[a[:] for a in M]
    n=len(M)
    prev=1
    for j in range(n-1):
        a=M[j][j]
        assert a>0
        for i in range(j+1,n):
            for k in range(j+1,n):
                M[i][k], rem=divmod(a*M[i][k]-M[i][j]*M[j][k],prev)
                assert rem==0
        prev=a
    return M[-1][-1]

def check(x,y,r):
    K=20
    S=[(i,j) for i in range(3) for j in range(3) if 0<i+j<4]
    T=[[0]*8 for _ in S]
    for k,(i,j) in enumerate(S):
        rates=[((i+1,j),r*(2-i)*(i*(K-2*x)+j*y)),
               ((i-1,j),i*((2-i)*(K-2*x)+(2-j)*y)),
               ((i,j+1),r*(2-j)*(j*(K-2*y)+i*x)),
               ((i,j-1),j*((2-j)*(K-2*y)+(2-i)*x))]
        for s,a in rates:
            T[k][k]+=a
            if s in S: T[k][S.index(s)]-=a
            if s==(2,2): T[k][-1]+=a
    U=det([row[:7] for row in T])
    V=det(T+[[-int(i+j==1) for i,j in S]+[0]])
    assert U>0 and V>0
    z,u=F(x+y,K),F((x-y)**2,K*K)
    A=(1-4*u)*(6*u-8*z*z+3*z+2)
    J=1+z-2*u
    B=-u-z*z+3*z+2
    P7=A*(r-1)*(7*r*r+1)-2*(9*u+7*z*z-4)*(7*J*r*(r+1)+B*(1-r))
    assert 7*(2*r**3*U-(r+1)*(r*r+1)*V) == K**7*16*r**3*u*(r*r-1)*P7

for x in range(1,9):
    for y in range(1,9):
        for r in range(1,12):
            check(x,y,r)
print("704 exact determinant identities, degree bound (7,7,10).")

# Independent full-state sign tests.
def fixation(K, x, y, r):
    # This is the row-normalized edge matrix scaled by K, labelled vertices.
    W = [[0,K-2*x,x,x],[K-2*x,0,x,x],
         [y,y,0,K-2*y],[y,y,K-2*y,0]]
    mat = [[0]*15 for _ in range(14)]
    for S in range(1,15):
        for u, row in enumerate(W):
            for v, weight in enumerate(row):
                old, new = (S>>v)&1, (S>>u)&1
                if old == new or weight == 0: continue
                q = weight*(r.numerator if new else r.denominator)
                T = (S | (1<<v)) if new else (S & ~(1<<v))
                mat[S-1][S-1] += q
                if T == 15: mat[S-1][-1] += q
                elif T: mat[S-1][T-1] -= q
    a = det([row[:-1] for row in mat])
    b = det(mat+[[-int(S.bit_count()==1) for S in range(1,15)]+[0]])
    return F(b,4*a)

def formula_sign(K,x,y,r):
    p,q = F(x,K),F(y,K)
    z,u = p+q,(p-q)**2
    J = 1+z-2*u
    L = (2+3*z-z*z-u)/J
    A = (1-4*u)*(6*u-8*z*z+3*z+2)
    h = -2*J*(9*u+7*z*z-4)
    d = 7*r*r+(7-L)*r+L
    return sign(u*(r-1)*(A*(r-1)*(7*r*r+1)+h*d))

def sign(x):
    return int(x>0)-int(x<0)

checked = 0
for x in range(1,11):
    for y in range(1,11):
        for r in map(F,['1/32','1/4','1/2','9/10','1','11/10','3/2','2','4','32']):
            checked += 1
            g = F(r**3,(1+r)*(1+r*r))-fixation(20,x,y,r)
            assert sign(g)==formula_sign(20,x,y,r), (x,y,r)
print(checked, "labelled-chain exact sign checks, including zero and equal chords.")
```
