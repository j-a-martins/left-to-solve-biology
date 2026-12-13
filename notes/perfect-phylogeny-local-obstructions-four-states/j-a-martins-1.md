# Gluing a connected outside incidence in perfect phylogeny

**Supplementary mathematical result · 13 December 2026 · routed compression.** Pure finite combinatorics. No empirical data are needed. This is a proposed reduction, not a resolution of the four-state locality problem, an accepted challenge submission, or a priority claim.

**Claim.** Suppose a nonempty finite matrix of complete, unordered characters is incompatible but deletion of any one column or any one row makes it compatible. Write $m$ for the number of columns, $q_i$ for the number of observed states in column $i$, and $N$ for the number of rows. Let $r\ge 2$ bound each $q_i$ from above. For $m\ge4$, the uniform bound is
$$
N\le 2+(m-1)(r-2).
$$
More precisely, if deleting any column preserves distinctness of the rows (automatic for $m>r$), then, for at least one column $j$,
$$
N\ \le\ 2+\sum_{i\ne j}(q_i-2).
$$
Otherwise, for a column $i$ whose deletion causes a collision, $q_i\ge m$ and $N\le 2q_i$. In the four-state case $N\le 2m$; for $m=6$ and $r=4$ the upper bound is **12**. An arbitrary column-minimal counterexample can first be made row-minimal by deleting rows; this is a bound on such representatives, not on all matrices with redundant rows.

**Prior work.** P. Wu and Q. Peng, [Five-character witnesses for four-state perfect phylogeny](https://doi.org/10.5281/zenodo.24711094), 1 December 2026, preprint and supplementary notes *ConnectedPairs.md*, *RESULTS.md*, *ThreeColumnComponents.md*, give the state-tree decomposition, connected-pair criterion, separator argument, projection bounds, and an 11–13 row interval for the six-column case. Their lower bound here uses exhaustive enumeration, which is **not** reproduced or assumed in the proof of the upper bound below. The step proposed here is the **connected outside gluing lemma** and the resulting count. Conditional on their finite lower bound only, the six-column search reduces to 11 or 12 rows. Excluding even both sizes would not rule out larger numbers of columns.

**Related challenge work.** [Open PR #336](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/336), building on npnelson's singleton coverage argument (desk note 2400), already obtains the 12-taxon cutoff for six four-state columns by a different route and reports finite checks there. It and [open PR #312](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312) propose the broader result \(f(4)=5\); neither is merged at this writing. The 12-taxon cutoff itself is not claimed as new here. Our contribution is the general analytic row bound, the state-sensitive bound, and the connected-outside proof independent of the cited finite searches.

## 1. Definitions and elementary reductions

A display is a tree with the rows at its leaves in which, for each column, the minimal subtrees joining the leaves of distinct states are vertex-disjoint. One may extend each column's state subtrees to a partition of the vertices into connected regions by repeatedly annexing adjacent unassigned vertices. Contract the regions separately for each column $C$ to obtain a tree $T_C$ on its states. Each tree edge induces a split (bipartition) of the row set by its two sides.

We use the following facts, recording proofs to specify the conventions.

**Split criterion.** A family is compatible exactly when one can choose state trees whose edge splits are pairwise compatible: for two splits at least one of the four side intersections is empty. Necessity follows from edges of a common tree. Conversely, root the row set at one distinguished row and take from each split the side excluding this row. These sets are nested or disjoint. Adding singleton sets and the whole row set, and joining each proper set to its smallest strict superset, yields a tree displaying the splits. Each two states of a given column are separated by a split of their state tree; hence their hulls are disjoint.

One may also recover each **prescribed** state tree from this common tree. Pick one representing edge for each distinct split. For a particular column contract all edges except those representing its state-tree splits. All leaves of each state collapse together; different states remain distinct, and the number of vertices is precisely the number of states. Distances between labelled vertices count the state-tree splits separating their labels, so the resulting labelled tree is the prescribed tree. This also handles a state at a non-leaf vertex and a split shared by several columns.

**Incidence.** Let $R(J)$ be the set of distinct row tuples projected to the columns $J$. For $X\notin J$, let $I(J,X)$ be the simple bipartite graph on $R(J)$ and the observed $X$-states, with an edge for every distinct observed combination. Write $I(C,X)$ for the one-column case. If $J\cup\{X\}$ is compatible, then $I(J,X)$ is a forest. Indeed each tuple is a character state in its own right: its hull lies in the intersection of its coordinate regions, and distinct tuples have disjoint hulls. For two displayed characters the incidence graph is acyclic: their two families of disjoint connected regions have a bipartite intersection graph. Root the display tree; remove a region whose closest vertex to the root has greatest depth. Every remaining intersecting region contains this closest vertex, so at most one region of the opposite family can meet the removed one. Repeat. Observed incidence is a subgraph. Consequently
$$
|R(J\cup\{X\})|=|R(J)|+q_X-c(J,X),
$$
where $c$ counts components, assuming compatibility. Under refinement of $J$ the component count cannot decrease: collapsing refined tuples back to coarser ones sends each component to a connected subgraph, covering the old graph.

**Connected-pair criterion.** Suppose $I(C,X)$ is a tree. For a state $x$ of $X$ let $S_C(x)$ denote its observed $C$-neighbors. The two prescribed state trees have compatible splits if and only if every $S_C(x)$ induces a connected subtree of $T_C$, and conversely every $X$-neighborhood is connected in $T_X$.

For necessity, recover the prescribed trees from a common split display as above. Subdivide any edge changing both states so just one state changes per edge. Contract unchanged edges. There are $q_C+q_X-2$ changes and thus $q_C+q_X-1$ vertices. All $q_C+q_X-1$ observed pairs are represented, so no additional pairs or repetitions occur. Each fixed-$x$ region is connected and projects to a connected $S_C(x)$. For sufficiency make the observed pairs vertices, joining pairs in each fixed-coordinate fiber by the prescribed induced subtree on the other coordinate. This graph is connected by incidence connectivity. The edge count is twice the number of observed pairs minus $q_C+q_X$, one less than the number of vertices. Thus it is a tree. Each coordinate has connected fibers; on contraction the remaining adjacencies are in the prescribed state tree and connect all states, so they give that tree. Duplicate rows attach at their pair vertex.

## 2. Connected outside gluing lemma

Make a graph $D$ on the columns, joining columns precisely if their pair incidence is disconnected. In a column-minimal incompatible family with $m\ge4$, every pair and triple is compatible. Thus across distinct components of $D$ every incidence graph is a tree. For a component $A$, its local problem is to choose state trees on $A$ satisfying (i) mutual split compatibility within $A$, and (ii) **all** unary demands that $S_C(x)$ be connected, for every $C\in A$ and every state $x$ of every column $X\notin A$. The connected-pair criterion and split criterion imply that at least one component has an infeasible local problem. Fix such a component $A$.

**Lemma.** For every $X\notin A$, $I(A,X)$ cannot be a tree. In particular, if $A\cup\{X\}$ is proper, this incidence is disconnected.

**Proof.** Suppose instead that $H=I(A,X)$ is a tree. Its tuple vertices are $P=R(A)$. Start with a display after deleting $X$, and let $T_C$ be the resulting state trees for $C\in A$. They have compatible splits and satisfy every outside unary demand other than those supplied by $X$.

**Local restriction.** At each $x$ of $X$, put $P_x=N_H(x)$ and $S_C(x)=\{p_C:p\in P_x\}$. For each $C$ choose a tree $T_{C,x}$ on $S=S_C(x)$ with two properties:

1. Each edge split on $S$ is the restriction to $S$ of a split of $T_C$. Consequently the local state trees have mutually compatible splits within $P_x$ (restrict the original taxon splits to rows carrying $x$ and remove duplicate tuples).
2. For every $U=S_C(y)$ supplied by another outside column $Y\ne X$, $U\cap S$ is connected or empty in $T_{C,x}$.

**A fixed gate for every deleted label.** In the incidence tree $I(C,X)$ remove the vertex $x$. Each remaining component contains exactly one neighbor of $x$, i.e., one label from $S$. For $d\notin S$ let $s(d)$ be that label in the component of $d$. Every prior demand $U$ containing $d$ and meeting $S$ also contains $s(d)$.

To prove this, choose a display of the proper triple $C,X,Y$ supplying $U$. Its $C$-tree $W$ connects $U$ and every $S_C(z)$ by the connected-pair criterion. Distinct slices $S_C(z)$ meet in at most one label, since a two-label overlap would yield a four-cycle. The induced subtrees $W[S_C(z)]$ therefore have disjoint edge sets. Their total number of edges is
$$
\sum_z (|S_C(z)|-1)=|E(I(C,X))|-q_X=q_C-1,
$$
so they cover $W$. Every edge in a slice other than $x$ stays within a single component of $I(C,X)-x$; the edges in the $x$-slice only join labels of $S$. Thus a $W$-path from $d$ to any label in $S$ must pass through $s(d)$. If $d\in U$ and $U$ meets $S$, the path to any label in $U\cap S$ stays within $U$, proving the assertion. Importantly, the gate is determined by $I(C,X)$, independently of the witness $W$ or supplier $Y$.

Ignore the old demands disjoint from $S$. Now remove the labels outside $S$ one by one. Maintain that every nonignored demand stays connected on the remaining labels, initially true of $T_C$. To remove $d$, set $s=s(d)$. Contract the first edge of the current path from $d$ toward $s$, keeping the neighbor's label and deleting $d$. Every nonignored demand containing $d$ also contains $s$ and hence that neighbor by the inductive invariant. Its image is therefore exactly its restriction to the remaining labels and is connected. Demands not containing $d$ stay connected as well. This works at every step because no retained label was removed and membership among surviving labels was not changed. Each surviving edge split is the corresponding original split restricted to the surviving labels. This proves (1) and (2). Arbitrary contraction, for instance of the center of a star, would not suffice.

**Reassembly.** For each $C$ take the union of the local trees on their original state labels to obtain $T_C^*$. It is connected because $I(C,X)$ is connected. By the same slice count used in the gate argument the edge sets are disjoint and their sizes sum to $q_C-1$. Thus the union is a tree. In particular all demands supplied by $X$ hold.

The new trees are mutually split-compatible on all tuples, not just within a fiber. For an edge of $T_C^*$ belonging to piece $x$, mark each tuple $p$ by the side containing $p_C$. If two tuple vertices are neighbors of the same $z\ne x$ in $H$, their marks agree: their $C$-labels are joined by a path in $T_{C,z}$ avoiding that edge. Thus each component of $H-x$ has constant mark, represented by its unique tuple adjacent to $x$. Two edges from the same piece have compatible splits because all observed side combinations occur already in $P_x$. For edges from different pieces $x,z$, take the side at $x$ opposite the mark of the component toward $z$, and the side at $z$ opposite the mark toward $x$. These two sides are disjoint by uniqueness of paths in $H$. This proves global compatibility, including for rows with the same $A$-tuple.

For a previous demand $U=S_C(y)$ with supplier $Y\notin A$ and $Y\ne X$, use a display of the triple $C,X,Y$. Its $C$-tree $W$ connects $U$ and every $S_C(x)$. Every edge of $W$ belongs to some $W[S_C(x)]$ by the gate argument. Along a $W$-path inside $U$, consecutive labels therefore lie together in some $U\cap S_C(x)$. By (2) they remain connected within $U$ in the new tree. Thus $T_C^*$ meets every unary demand. This contradicts infeasibility and proves the lemma.

## 3. Row counts

The separator argument below adapts Wu and Peng, supplementary *RESULTS.md*, with an extra row count for a short path. Duplicate full rows are impossible: a copy can be reattached as a sibling of the original in a display after deletion. Suppose two distinct rows $u,v$ differ only in column $i$, with respective states $a,b$. Construct a graph on the $i$-states, joining two whenever they occur with a common state of another column different from its background (the state common to $u,v$). If $a,b$ are connected, choose a simple path of $k\le q_i-1$ links and one supporting column per link. Retain these columns and $i$; retain $u,v$ and two witnessing rows per link. In any display of this submatrix, the path from $u$ to $v$ remains in every background state. Choose an edge along it where the $i$-state changes. No $i$-region crosses the edge, and no nonbackground region can cross it. Therefore no link of the auxiliary path can connect states on different sides, a contradiction. This submatrix is itself incompatible. By row and column minimality it must use all rows and columns. Thus $m\le k+1\le q_i$ and $N\le 2+2k\le 2q_i$. The uniform bound follows in this case since $r\ge m\ge4$ and
$$
2+(m-1)(r-2)-2r=(m-3)(r-2)-2\ge0.
$$

If $a,b$ are disconnected, partition all rows by the component of their $i$-state. For each part add a single anchor row from $\{u,v\}$ outside the part. A compatible display of this augmented part exists if it is a proper subset; if it is the entire matrix, the outside part consists solely of the anchor and is a singleton with a unique $i$-state. In this last case subdivide the pendant edge to the other background row in a display after deleting the anchor and attach the anchor at the subdivision vertex. This only duplicates the background leaf for all other columns, and the new $i$-state occupies the new leaf alone. Otherwise identify the anchor leaves of all the part displays, remove their anchor labels and retain the other leaves. No nonbackground state or $i$-state is shared between parts. Any background state spanning parts is connected via the common attachment point, as every anchor exhibited it. This gives a display of all rows, a contradiction. Thus a projection collision forces the connected case handled above.

It remains to consider the case without projection collisions. For a connected proper set of $s$ columns in $D$, take any tree order with each later column adjacent to some earlier one. The first contributes $q_i$ tuples and each further column adds at most $q_i-2$ by the incidence count and refinement. When $D$ is connected, delete a noncut vertex $j$ and apply this to the remainder. Otherwise choose a locally infeasible component $A$, omit any outside $j$, start from $A$ and append all columns other than $j$ in any order. Each such addition costs at most $q_i-2$ by the gluing lemma and refinement. The resulting projection has $N$ tuples, giving the asserted bound.

## Independent checks

The argument was reviewed against the cited source and separately checked by another agent. The finite checker below is diagnostic, not a proof of the bound or a replay of the prior lower-bound search. At limit 10 it checked 24,408 routed gates, 8,305 admissible compressions, 6,418 unary reassemblies, and 1,520,882 state-tree assemblies. Save it as `check_gates.py` and run `python3 -I check_gates.py 10`.

```python
"""Independent finite stress checks for connected-outside-final.md.
Pure combinatorics. Python 3.10+ standard library, no data files.
Not an exhaustive search for obstructions; no Wu–Peng enumerations are replayed.
"""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import sys

def fs(xs=()): return frozenset(xs)

@lru_cache(None)
def trees(V):
    """Undirected labelled trees, up to 4 vertices, as edge sets."""
    E = tuple(combinations(sorted(V), 2))
    ans=[]
    for edges in combinations(E, len(V)-1):
        if reach(edges, min(V)) == V:
            ans.append(fs(edges))
    return tuple(ans)

def reach(edges, v):
    ans = {v}
    while True:
        other = ans.copy()
        for a,b in edges:
            if a in ans or b in ans: other.update((a,b))
        if other == ans: return fs(ans)
        ans = other

def connected(tree,S):
    return not S or sum(1 for a,b in tree if a in S and b in S)==len(S)-1

@lru_cache(None)
def cuts(tree):
    return tuple((e,reach(tree-{e},e[0])) for e in tree)

def subsets(V,lo=1,hi=None):
    if hi is None: hi=len(V)
    return (fs(S) for k in range(lo,hi+1) for S in combinations(sorted(V),k))

def common_gate(V,S,U):
    return all(any(all((d not in u) or not (u&S) or s in u for u in U) for s in S)
               for d in V-S)

def compressed(V,T,S,U):
    """Enumerate all orders and choices allowed by the constructive proof."""
    relevant = tuple(u for u in U if u&S)
    seen=set()
    out=set()
    def recurse(L,tr):
        if (L,tr) in seen: return
        seen.add((L,tr))
        assert tr in trees(L)
        assert all(connected(tr,u&L) for u in relevant)
        if L==S:
            out.add(tr)
            return
        for d in L-S:
            eligible = [s for s in S if all(d not in u or s in u for u in relevant)]
            assert eligible
            for s in eligible:
                ns=[b if a==d else a for a,b in tr if d in (a,b)
                    and s not in reach(tr-{(a,b)},d)]
                assert len(ns)==1
                n=ns[0]
                new=fs(tuple(sorted((n if a==d else a,n if b==d else b))) for a,b in tr
                       if set((a,b)) != {n,d})
                recurse(L-{d},new)
    recurse(V,T)
    assert out
    orig={A&S for e,A in cuts(T)}
    for t in out:
        assert all(A in orig or S-A in orig for e,A in cuts(t))
        assert all(connected(t,u&S) for u in U)
    return tuple(out)

def hyperedges(n,kmax):
    """All labelled connected incidence trees, ignoring singleton fibers.
    Generates by attaching a fresh hyperedge to one previous vertex.
    """
    V=fs(range(n))
    if n==1: return {(V,)}
    result=set()
    def extend(covered,E):
        if len(covered)==n:
            result.add(tuple(sorted(E,key=lambda s:tuple(sorted(s)))))
            return
        if len(E)==kmax: return
        for a in covered:
            for new in subsets(V-covered):
                extend(covered|new,E+(new|{a},))
    # Root at vertex 0; first incident edge may always be chosen there.
    extend(fs({0}),())
    return result

def unary():
    c=Counter()
    for n in range(1,5):
        V=fs(range(n))
        assert len(trees(V))==(1 if n==1 else n**(n-2))
        Hs=hyperedges(n,4)
        for T in trees(V):
            old=[u for u in subsets(V,2,n-1) if connected(T,u)]
            for bits in range(1<<len(old)):
                U=tuple(u for i,u in enumerate(old) if bits>>i&1)
                alternatives={}
                for S in subsets(V):
                    if not common_gate(V,S,U):
                        c['no common gate']+=1
                        continue
                    alternatives[S]=compressed(V,T,S,U)
                    c['allowed compression inputs']+=1
                    c['distinct compressed outputs per input']+=len(alternatives[S])
                for H in Hs:
                    # Check existence of a possibly different W per prior demand.
                    if not all(any(connected(W,u) and all(connected(W,S) for S in H)
                                   for W in trees(V)) for u in U): continue
                    # Gate s(d): component of d after removing the X-vertex of S.
                    for S in H:
                        for d in V-S:
                            comp = {d}
                            while True:
                                bigger = comp.union(*(B for B in H if B!=S and B&comp))
                                if comp==bigger: break
                                comp = bigger
                            gate, = comp&S
                            assert all(gate in u for u in U if d in u and S&u)
                            c['routed gate checks']+=1
                        assert S in alternatives
                    c['reassembly inputs']+=1
                    for local in product(*(alternatives[S] for S in H)):
                        new=fs().union(*local)
                        assert new in trees(V)
                        assert all(connected(new,u) for u in U)
                        assert all(connected(new,S) for S in H)
                        c['reassemblies']+=1
    print('Unary checks:',dict(c),flush=True)

def types(n,kmax):
    """One representative of each unlabeled bipartite incidence tree.
    Avoid permutation enumeration by bipartite rooted-tree encoding.
    """
    reps={}
    def add(H):
        adj=[[] for _ in range(n+len(H))]
        for i,S in enumerate(H,n):
            for v in S:
                adj[v].append(i); adj[i].append(v)
        def enc(v,p):
            return ('P' if v<n else 'X')+'('+''.join(sorted(enc(w,v) for w in adj[v] if w!=p))+')'
        code=min(enc(v,None) for v in range(n))
        reps[code]=H
    def grow(k,H):
        if k==n:
            add(H);return
        if len(H)==kmax: return
        for v in range(k):
            for t in range(1,n-k+1):
                grow(k+t,H+(fs(range(k,k+t))|{v},))
    grow(1,())
    return tuple(reps.values())

def partitions(n):
    def go(t):
        if len(t)==n:
            yield t; return
        for a in range(min(4,max(t)+2)):
            yield from go(t+(a,))
    yield from go((0,))

def compatible(A,B,all_):
    return not(A&B and A-B and B-A and all_-(A|B))

def gluing(limit):
    c=Counter()
    for n in range(2,limit+1):
        P=fs(range(n))
        reps=types(n,4)
        for H in reps:
            c['incidence shapes']+=1
            marks=set()
            for f in partitions(n):
                V=fs(f)
                Ss=tuple(fs(f[v] for v in B) for B in H)
                # Quotient connected by construction; require tree size.
                if sum(len(S)-1 for S in Ss)!=len(V)-1: continue
                c['legal state projections']+=1
                for local in product(*(trees(S) for S in Ss)):
                    union=fs().union(*local)
                    assert union in trees(V)
                    c['state-tree assemblies']+=1
                    for e,A in cuts(union):
                        i,=[j for j,T in enumerate(local) if e in T]
                        L=fs(v for v in P if f[v] in A)
                        # Verify that this global split really restricts to the local split.
                        B=reach(local[i]-{e},e[0])
                        assert L&H[i]==fs(v for v in H[i] if f[v] in B)
                        if 0 not in L: L=P-L
                        marks.add((i,L))
            for (i,L),(j,R) in combinations(marks,2):
                glob=compatible(L,R,P)
                loc=i!=j or compatible(L&H[i],R&H[i],H[i])
                assert loc==glob,(P,H,i,L,j,R)
                c['same-fiber comparisons' if i==j else 'different-fiber comparisons']+=1
        print('Tuple vertices:',n,'shapes:',len(reps),flush=True)
    print('Gluing checks:',dict(c),flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled.')
    unary()
    gluing(int(sys.argv[1]) if len(sys.argv)>1 else 7)
    print('PASS')

```

---

## Supplement: bypassing projection collisions in the connected-outside bound

**Additional state-sensitive bound for review.** This note concerns the *unordered multistate* perfect-phylogeny problem of the companion connected-outside note, **not** the directed 1-Dollo problem. It uses the companion's split, pair-incidence, connected-outside, and separator lemmas. The separator is adapted from Wu and Peng, [Five-character witnesses for four-state perfect phylogeny](https://doi.org/10.5281/zenodo.24711094), supplementary *RESULTS.md*. No priority claim is made.

Let M be incompatible, minimal under deletion of either one row or one column, with m ≥ 4 columns. Let N denote the number of rows and q_i the observed states of column i. Every q_i ≥ 2, since a constant column cannot be essential. Then, without any condition on the largest q_i,

    N ≤ 2 + sum over i≠j of (q_i−2) for some column j.                    (1)

Call i **colliding** if deleting it makes two distinct rows identical. Any noncolliding omission j that allows the incidence count of the companion proof gives (1) directly. We show why such an omission suffices when there is just one collision, and give a separate numerical bound for multiple collisions.

### Structural facts about a collision

Fix a colliding i and anchor rows u,v agreeing in every other column. Their common values in these other columns are the backgrounds. On the i-states join two vertices if some nonbackground value of an outside column is observed with both vertices. The separator proof implies a path between the anchors' i-states. Choose a **shortest** path p₀,…,pₖ and one witnessing column and value for each link. For each link choose two witness rows, one at each endpoint, exhibiting that value.

The two anchors and chosen witnesses, restricted to i and the chosen columns, are already incompatible by the separator proof. Thus they use **all** rows and columns. Every i-state occurs on the path (so k+1=q_i), and every i-state occurs in one or two rows. Indeed, each internal state has two incident links and each end has one link and one anchor.

Each selected link's chosen nonbackground value occurs on **exactly its two witness rows**. No third i-state can carry it, since this would shortcut the shortest path. Nor is there an alternative row at either endpoint carrying it: at an internal vertex with two rows, one is used for each link. If either could replace the other for the selected link, the same incompatibility would persist after deleting one row. At an end the other row is the anchor, which has only background values.

Let b be the number of binary columns. The collision column has q_i ≥ m by column minimality, so every binary column supplies a link. If a link is supplied by a binary column B, at least one endpoint must have just one row; otherwise both endpoints also exhibit B's background in their second row, giving a forbidden four-cycle in the pair incidence I(i,B). A one-row endpoint cannot serve two distinct binary columns: normalized to background zero, their common witness row gives 11, the two outer witnesses give 10 and 01 by exclusivity, and the anchors give 00. This too is a forbidden cycle. Consequently

    b ≤ number of one-row i-states = 2q_i−N.                              (2)

### At least two colliding columns

Choose colliding i,h with q_i ≤ q_h. If b>0, omit a binary column j. The right side in (1) is at least

    q_i+q_h−2 + (m−2−b) ≥ 2q_i−b ≥ N,

since each nonbinary column other than i,h contributes at least one and m ≥ 4.

If b=0, omit any j other than i,h. The right side is at least q_i+q_h−1 because at least one other nonbinary column remains. We have N ≤ 2 min(q_i,q_h). Equality N=q_i+q_h would force every state of both columns to occur twice. The pair incidence is a forest. If a pair is repeated, it exhausts both states, forming an isolated edge. Removing these components leaves only degree-two vertices, impossible in a nonempty finite forest. Yet the two i-collision anchor rows have distinct i-states and a shared h-state, so at least one non-isolated component must occur. This proves N ≤ q_i+q_h−1.

### Exactly one colliding column i

Use the graph D connecting columns whose incidence is disconnected. If D is connected, choose a noncut vertex other than i (there are at least two), and count on the remaining connected projection. If D is disconnected, take an infeasible local component A as in the companion note. If any outside column j is different from i, omit it and use connected-outside gluing and refinement to count the other columns. In both cases the projection has N distinct tuples.

The only outstanding case is A = all columns except i, with i isolated in D. Thus I(i,C) is a tree for every C∈A. Take two different noncut vertices j,h of D[A]. For t∈{j,h}, put

    H_t = I(A ∖ {t}, i).

This is a forest because the projection omits t. If either H_t is disconnected, count first on the connected set A ∖ {t}, then add i at cost at most q_i−2. Since t is noncolliding this gives (1). We show the two forests cannot both be trees.

An elementary observation: a closed walk in a bipartite tree starting and ending on the left and visiting distinct right vertices has a constant left label. Each tree edge used by a closed walk must be crossed an even number of times; the two steps at a visited right vertex must therefore retrace each other.

Suppose both H_t are trees. For a selected link supplied by column Y, choose t∈{j,h} different from Y. Its two witness rows have identical tuples on A ∖ {t}. Otherwise the simple path in H_t between their distinct tuple vertices would project under the Y-coordinate to a closed walk in the tree I(Y,i) with distinct i-states. By the observation, every tuple on that path has the link's same Y-value. Already the first two adjacent tuple vertices along that path then give two distinct rows at **one** i-state carrying the link's Y-value, contradicting exclusivity.

Now choose a column C different from i,j,h, possible since m≥4. Every link's two witness rows agree on C by the preceding paragraph, regardless of which t was used. Start at the background C-value, go to p₀, traverse the i-state path via these shared C-labels, and return from pₖ to the background C-value. This is a closed walk in I(C,i) with distinct i-states. The observation forces every one of its C-labels to equal the background. As anchors and selected witnesses exhaust all rows, C is constant, a contradiction.

Together with the collision-free argument of the companion note this proves (1). The uniform bound N ≤ 2+(m−1)(r−2) for q_i ≤ r follows immediately.


The following diagnostic enumerates normalized four-column shortest-path collision witnesses at four observed states in the collision column. It passed on 7,696 generated forms, including all 397 simultaneously row- and column-critical cases in that enumeration. This is not a search of arbitrary state counts or arbitrary matrices.

```python
"""Finite check for unordered perfect phylogeny, not the directed 1-Dollo model.

Normalized four-column shortest-path collision witnesses with q_i=4.  The
other columns are unrestricted.  Counts are generated labelled normal forms,
not isomorphism classes.
"""
from functools import cache
from itertools import combinations, product
@cache
def trees(u):
    """Independent oracle: enumerate all rooted binary trees, unordered children."""
    if u.bit_count() == 1:
        return (frozenset([u]),)
    out = []
    left = (u - 1) & u
    while left:
        if left & (u & -u):
            for f in trees(left):
                for g in trees(u ^ left):
                    out.append(f | g | {u})
        left = (left - 1) & u
    return tuple(out)


def is_forest(c, d):
    adj = {}
    for a,b in set(zip(c,d)):
        adj.setdefault((0,a),set()).add((1,b))
        adj.setdefault((1,b),set()).add((0,a))
    while adj:
        leaf = next((v for v in adj if len(adj[v]) <= 1),None)
        if leaf is None:
            return False
        for w in adj.pop(leaf):
            adj[w].discard(leaf)
    return True


def options(axis, left, right):
    """0=anchor background, 1=chosen exclusive colour; others canonically numbered."""
    n = len(axis)
    fixed = {0:0, n-1:0, left:1, right:1}
    def gen(c):
        i = len(c)
        if i == n:
            if is_forest(axis,c):
                yield c
            return
        colors = (fixed[i],) if i in fixed else (0,*range(2,max((*c,1))+2))
        for a in colors:
            if a and any(b==a and abs(axis[i]-axis[j])>1 for j,b in enumerate(c)):
                continue
            yield from gen(c+(a,))
    return tuple(gen(()))


@cache
def all_splits(n):
    """All unrooted binary trees on n leaves: attach leaf n-1 above a rooted tree."""
    u = (1 << n) - 1
    cuts = [0] * (u+1)
    fam = trees((1 << (n-1))-1)
    for k,f in enumerate(fam):
        bit = 1 << k
        for c in f:
            cuts[c] |= bit
            cuts[u^c] |= bit
    return (1 << len(fam))-1, cuts


@cache
def separate(n,a,b):
    _, cuts = all_splits(n)
    out = 0
    for s,trees_with_s in enumerate(cuts):
        if not (a & ~s or b & s):
            out |= trees_with_s
    return out


@cache
def displays(c):
    n = len(c)
    blocks = [sum(1<<j for j,x in enumerate(c) if x==v) for v in sorted(set(c))]
    ok, _ = all_splits(n)
    for a,b in combinations(blocks,2):
        ok &= separate(n,a,b)
    return ok


def projection_ok(cols):
    masks = [displays(c) for c in cols]
    if masks[0]&masks[1]&masks[2]&masks[3]:
        return False
    if not all(a&b&c for a,b,c in combinations(masks,3)):
        return False
    for j in range(len(cols[0])):
        ok = displays(cols[0][:j] + cols[0][j+1:])
        for c in cols[1:]:
            ok &= displays(c[:j]+c[j+1:])
        if not ok:
            return False
    return True


def classify(cols):
    rows = tuple(zip(*cols))
    n = len(rows)
    q = [len(set(c)) for c in cols]
    coll = [i for i in range(4) if len({r[:i]+r[i+1:] for r in rows}) < n]
    assert 0 in coll
    binary = q.count(2)
    for i in coll:
        assert max(cols[i].count(x) for x in set(cols[i])) <= 2
        assert binary <= 2*q[i]-n
    for i,j in combinations(coll,2):
        assert n <= q[i]+q[j]-1
    bound = max(2 + sum(x-2 for j,x in enumerate(q) if j!=i) for i in range(4))
    assert n <= bound
    return len(coll),bound-n


def run():
    from collections import Counter
    counts = Counter()
    for b,c in product((1,2),repeat=2):
        axis = (0,0) + (1,)*b + (2,)*c + (3,3)
        ends = [(1,2),(b+1,b+2),(b+c+1,b+c+2)]
        choices = [options(axis,*e) for e in ends]
        for abc in product(*choices):
            counts['generated'] += 1
            if not all(is_forest(x,y) for x,y in combinations(abc,2)):
                continue
            counts['pair-compatible'] += 1
            cols = (axis,*abc)
            if not projection_ok(cols):
                continue
            counts['critical'] += 1
            ncoll,slack = classify(cols)
            counts['colliders='+str(ncoll)] += 1
            counts['slack='+str(slack)] += 1
    for label,num in sorted(counts.items()):
        print(label,num)
    assert counts['critical'] > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; do not use -O.')
    run()

```
