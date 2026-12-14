# A row-splitting criterion for complete 1-Dollo matrices

**Status, 13 December 2026.** A supplementary mathematical proof and synthetic reproducibility check. This is **not** a priority claim for polynomial-time recognition, a Lean proof, an accepted challenge result, or a claim that the reduction below has never appeared elsewhere. No clinical or biological records were used. The distinct point to check is that **after a successful cut test one can forget the cut and all its forced clades, and solve two ordinary row restrictions independently**.

## Scope and related results

The [Left to Solve task](https://lefttosolve.com/biology/p/persistent-phylogeny-1-dollo-complexity) asks for the complexity of recognition. I use the precise parent-pointer convention proposed in [statement PR 69](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/69). On a complete rectangular Boolean matrix with m ≥ 1 indexed rows and n ≥ 0 columns, seek a finite rooted tree:

- the root state is all zero;
- edges can leave the state unchanged or change multiple coordinates;
- each coordinate changes 0→1 **exactly once globally**, and 1→0 **at most once globally**;
- the leaf states are exactly the input rows. One leaf per indexed row can be required without changing the decision.

An empty list of rows or a ragged list is rejected. A nonempty list of empty rows is accepted. Missing entries, uncertain observations, fixed branching structures, and optimization of loss counts are outside this model.

The argument builds on the forced-clade and graft ideas in [PR 340](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/340) and [the December 2026 preprint, in particular Lemmas 3 and 5, Theorem 6 and Algorithm 1](https://hexagonmath.org/pdf/2612.01566v1). The latter grows a retained hierarchy by sibling unions. [PR 481](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/481) gives a Lean recognition argument via deletion of **columns**, separately noting the gap to a verified multi-stack Turing machine and its polynomial step bound. These are manuscripts or proposals, not a basis for claiming acceptance by the project. The argument here is at the ordinary mathematical algorithm level; it does not fill the formal machine-proof gap.

## Representation and boundary cases

Let X be the set of row indices. Write each column as its support T ⊆ X. Two sets cross if they meet and neither contains the other. A hierarchy F contains X, all singletons and no crossing pair of nonempty sets. A nonempty T is covered when T = A ∖ B with A ∈ F and B either an empty set or a proper subclade of A. Treat the empty support as covered by convention.

A tree gives such a hierarchy by taking descendant leaf sets; the leaves below a gain, excluding those below its loss, are the support. Conversely, make each clade other than X a child of its least strict superset, attach a zero root above X, and place each nonempty column's gain at its A edge and its loss, if any, at its B edge. For all empty columns together, insert one extra vertex between the zero root and X, gain those columns there and lose them at X. Thus an empty column really does acquire one gain and one loss, even with one row. A parent-before-child enumeration gives the stated pointer convention. No special topology is needed for zero-width matrices.

Repeated supports may share the same cover, since different coordinates can change on the same edges. Repeated leaf states may be replicated by attaching unchanged leaves. Redundant copies may instead be dropped by intersecting the hierarchy with the retained row set. More generally, restricting to any nonempty Y ⊆ X preserves feasibility: intersect each clade with Y and discard empty sets; differences commute with this operation. If a column becomes empty, use the same extra-vertex construction on the restricted instance. If two projected supports coincide, their duplicated labels can be reinstated. These observations concern **feasibility**, not preservation of the original event placements.

## A one-demand closure test

Start with a nonempty seed D ⊆ X. Whenever a required clade C crosses a support T, require both

    A = C ∪ T,       B = C ∖ T.

In any hierarchy containing C and covering T these are the **only** possible gain and loss clades of T. Indeed the gain intersects C and extends outside it, hence contains C. The loss intersects C but misses some of C, so must lie within C. The displayed identities follow. Define H by closing the seed under these rules, adjoining X and all singletons (which trigger no rule). Call D passing if H is laminar. Passing alone is not a YES decision.

The following queue test does not compare any two clades directly.

    queue := [D]; demand[each column] := unset
    while queue is not empty:
        C := pop(queue)
        for each support T crossing C:
            p := (C ∪ T, C ∖ T)
            if demand[T] is set and differs from p: return FAIL
            if demand[T] is unset:
                demand[T] := p
                enqueue both sets of p
    return PASS

**Why this tests exactly laminarity.** If the closure is laminar, two demands on T cannot differ by the uniqueness above, since the first demand already covers T in the closure. Conversely, suppose the queue finishes without conflict. Every triggered demand was enqueued on first occurrence, so its sets together with the seed and trivial clades give the closure. Consider inserting A and B generated by C into the family of earlier insertions, assumed laminar. Let E be any earlier clade.

- If E crosses T, its demand is the same as C's because every queued clade is eventually examined. Therefore B ⊆ E ⊆ A.
- If E ⊆ T, it is inside A and misses B. If T ⊆ E, then E meets C and extends outside C, so C ⊆ E and both new clades lie inside E.
- If E misses T, it either misses C or is contained in C (it cannot contain C). It therefore misses A and B or lies inside B.

Thus no first crossing can arise, since B ⊂ A. This proves equivalence even though intermediate queues on failing instances need not be laminar. Repeated supports can be indexed separately. With n columns there are at most 1 + 2n queue entries, allowing duplicates. Only two forced pairs for one column, with their derivations from the seed, are needed to explain a failure.

## Main lemma: split, solve, forget

For a passing D with 2 ≤ |D| < |X| and **any** r ∈ D, define Z = (X ∖ D) ∪ {r}. Then

    feasible(X)  iff  feasible(D) and feasible(Z),

where each right-hand side uses all original columns projected onto the indicated rows, **without any prescribed clades**.

The forward implication is restriction. For the reverse direction, let F and G be arbitrary witnessing hierarchies on D and Z. Define π : X → Z by sending every point of D to r and fixing the outside. Join F with all preimages of clades of G under π. These form one hierarchy: each exterior clade either contains D or misses D. Every support T compatible with D is covered. For T ⊆ D use F; for T disjoint from D or containing D use that T is the preimage of T ∩ Z. Every support crossing D already has a cover in H.

It remains to ensure these two sources of covers can coexist. Temporarily ignore every support that crosses **any** member of H; each such support has its forced cover in H. Every remaining support is covered by the joined hierarchy and is compatible with every member of H. Insert the clades E of H one at a time by the following graft on the current hierarchy K. Choose e ∈ E and let ρ collapse E to e while fixing the outside. Replace K by

    {C ∩ E : C ∈ K} ∪ {ρ⁻¹(C) : C ∈ K}, omitting empty sets.

This is a hierarchy containing E. Its inside and outside parts are separately laminar, and each outside part contains E or misses it. Every prior clade compatible with E survives: use the intersection for a subclade and the preimage for a containing or disjoint clade. Covers of supports compatible with E survive by exactly the same two operations on their gain/loss clades. Consequently all previously inserted members of H survive, as do all non-ignored covers. At the end H is present, and supplies the ignored covers. This proves the equivalence. In particular, the projected witnesses need not make consistent choices of gain/loss placements across the cut.

## Consequences

1. **Greedy row deletion.** With at least two rows, test all unordered pairs until one passes. Delete either endpoint, discard all obligations, and repeat on the smaller ordinary matrix. This is sound because a two-row matrix is always feasible. With two rows the whole pair passes trivially. If no pair passes, reject: a feasible hierarchy can be refined to a binary hierarchy by grouping siblings, preserving all old clades and covers. A deepest internal node then gives a two-leaf clade, whose closure must pass. One row is a YES base case. For reconstruction, repeat the joins and grafts in reverse, recalculating the successful closures if needed.
2. **Batch version.** Passing edges survive the deletion of other rows. A crossing after restriction is also a crossing before restriction for the original sets, and the two forced sets project to the same forced sets. Inductively the new closure is contained in the projected old closure, hence laminar. In the graph joining all passing pairs, retain one chosen row per connected component. A spanning tree rooted at that row permits successive deletions in postorder. This proves the simultaneous reduction, **not** that all passing pairs can be clades of one hierarchy. Failed tests must not be cached indiscriminately after row deletion.
3. **Negative certificate.** A NO instance has a row subset Y, |Y| ≥ 2, on which every pair fails: take the terminal set of the greedy procedure. Conversely any such Y excludes feasibility by restriction and the binary-tree argument. The verifier may simply run the bounded queue once per pair on Y; the supplied witness is an m-bit row mask. For explanatory traces, each failed queue can supply its first conflicting column and both demands, with their derivation paths. No prior accepted choices have to be trusted.
4. **Stronger minimality.** In any row-minimal NO instance, *every* proper nonsingleton seed fails. Otherwise the two proper restrictions in the lemma would both be feasible.

For example, on four rows the supports {1,2}, {1,3}, {2,4}, {3,4} yield no passing pair. For seed {1,2}, the first two relevant unions force clades {1,2,3} and {1,2,4}, which cross. For seed {1,4}, supports {1,2} and {1,3} force {1,2,4} and {1,3,4}. Symmetry covers the other four pairs. Duplicating row 1 gives a five-row NO instance on which the duplicate pair passes: **one successful seed does not certify feasibility**.

## Cost and finite verification

There are fewer than m³ pair trials, each scanning n columns for at most 1 + 2n queued sets. This is O(m³ n(n+1)) operations on m-bit sets, plus reading and projecting the matrix. Each operation has an elementary polynomial implementation on bit strings; even scanning the whole list for each table access adds only a polynomial factor. For zero-width input simply accept after shape validation. This is a polynomial decision bound, not a speed improvement over other algorithms. The simple Python constructor is a reference implementation with recursive calls, not a verified machine or a large-instance benchmark.

Run **Python 3.10+**, with assertions enabled:

    python3 -I verify.py

The checker compares unrestricted closure against the distinct-demand condition. Independently of either, it enumerates all unordered rooted binary trees to test feasibility of the original and restricted matrices. It packs truth values across all support families into integers; a bit is one family. Empty, singleton, full and co-singleton supports are omitted from this exhaustive enumeration: they are always coverable, and a crossing with a co-singleton forces only X and a singleton. Duplicates and permutations have no effect. Thus only sizes 2 and 3 matter at five rows. All row labels remain distinct as indices.

- At five rows: 105 trees, 2²⁰ = 1,048,576 families, 35,496 feasible and 1,013,080 infeasible. Of the latter, 400 nevertheless admit a passing pair.
- The five-row run used 26,214,400 seed/family checks for the demand equivalence and 73,400,320 seed/representative/family checks of the **conditional** splitting identity. No discrepancies.
- The scalar queue, its reconstruction and its NO row certificates were exercised separately on all 64 four-row families, 4,096 sampled five-row families and 3,000 synthetic six- or seven-row cases with fixed seeds. YES witnesses were converted to zero-rooted trees and checked for exactly one gain, at most one loss and the leaf-state multiset. The script also checks empty/ragged inputs and all-zero and zero-width columns.

The exhaustive result is a **finite diagnostic** of the lemmas, not an exhaustive run of every implementation path and not the proof for arbitrary m. The exact replay log is included below.

## Standalone verifier

Save this block as `verify.py`.

```python
"""Finite, synthetic checks for the single-clade splitting lemma. No dependencies."""
from collections import Counter
from functools import cache
from itertools import combinations
from random import Random


def atoms(u):
    while u:
        a = u & -u
        yield a
        u ^= a


def cross(d, t):
    return bool((d & t) and (d & ~t) and (t & ~d))


def closure(seed, cols):
    """Single-demand queue. No clade-pair compatibility tests."""
    q = [seed]
    forced = {}
    for d in q:
        for t in cols:
            if not cross(d, t):
                continue
            ab = (d | t, d & ~t)
            if t not in forced:
                forced[t] = ab
                q.extend(ab)
            elif forced[t] != ab:
                return None
    return set(q)


def graft(family, d):
    """Restrict to d, and separately expand its representative in the quotient."""
    a = d & -d
    return ({c & d for c in family} |
            {(c & ~d) | (d if c & a else 0) for c in family}) - {0}


def solve(u, cols):
    """YES: hierarchy. NO: a remaining set with no admissible pair."""
    if u.bit_count() == 1:
        return {u}, None
    for a, b in combinations(atoms(u), 2):
        seed = a | b
        h = closure(seed, cols)
        if h is None:
            continue
        v = u ^ a
        f, obstruction = solve(v, tuple(t & v for t in cols))
        if f is None:
            return f, obstruction
        f = {a, b} | {c | (a if c & b else 0) for c in f}
        for d in sorted(h):
            f = graft(f, d)
        return f, None
    return None, u


def decide_matrix(rows):
    """Domain is List (List Bool). Empty or ragged input has no witness."""
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        return False
    if not all(type(bit) is bool for row in rows for bit in row):
        raise TypeError("expected Boolean entries")
    u = (1 << len(rows)) - 1
    ts = tuple(sum(1 << i for i,b in enumerate(col) if b) for col in zip(*rows))
    return solve(u, ts)[0] is not None


def labels(u, ts, family):
    """Turn a hierarchy into a parent-pointer tree with exactly one gain per column."""
    zero = tuple(False for t in ts)
    parents = [0]
    states = [zero]
    if 0 in ts:
        parents.append(0)
        states.append(tuple(t == 0 for t in ts))
    stem = len(states) - 1
    ordered = sorted(family, key=lambda a: (-a.bit_count(),a))
    covers_chosen = {}
    for t in ts:
        if t:
            g = next(c for c in ordered if not (t & ~c)
                     and (c == t or (c & ~t) in family))
            covers_chosen[t] = g, g & ~t
        else:
            covers_chosen[t] = 0, 0
    index = {}
    for d in ordered:
        p = stem if d == u else index[min((c for c in index if not (d & ~c)),
                                         key=int.bit_count)]
        index[d] = len(states)
        parents.append(p)
        states.append(tuple(not (d & ~covers_chosen[t][0])
                            and bool(d & ~covers_chosen[t][1]) for t in ts))
    return parents, states


def verify_tree(u, ts, f):
    p, states = labels(u, ts, f)
    assert not any(states[0])
    assert all(0 <= p[i] < i for i in range(1,len(p)))
    for bits in zip(*states):
        assert sum(bits[i] and not bits[p[i]] for i in range(1,len(p))) == 1
        assert sum(not bits[i] and bits[p[i]] for i in range(1,len(p))) <= 1
    leaves = set(range(len(p))) - set(p[1:])
    assert Counter(states[i] for i in leaves) == Counter(
        tuple(bool(a & t) for t in ts) for a in atoms(u))


def covers(family):
    # A missing loss is allowed. The empty support uses a gain followed by a loss.
    return family | {a & ~b for a in family for b in family if b & ~a == 0}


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


def truth_var(k, i):
    """Bit f is set iff family number f has column i; k = number of variables."""
    if k < 3:
        return sum(1 << f for f in range(1 << k) if f & (1 << i))
    if i < 3:
        return int.from_bytes(bytes([(0xaa, 0xcc, 0xf0)[i]]) * (1 << (k-3)), 'little')
    n = 1 << (i-3)
    return int.from_bytes((bytes(n) + b'\xff' * n) * (1 << (k-i-1)), 'little')


def exhaustive(m):
    """Each bit of a Python big integer represents a different set of supports."""
    u = (1 << m) - 1
    cols = [t for t in range(1, u) if 2 <= t.bit_count() <= m-2]
    k = len(cols)
    nf = 1 << k
    full = (1 << nf) - 1
    present = {t: truth_var(k, i) for i, t in enumerate(cols)}
    for t, p in present.items():
        assert p.bit_count() == nf // 2

    @cache
    def feasible(y):
        yes = 0
        for tree in trees(y):
            possible = covers(tree)
            excluded = 0
            for t, p in present.items():
                if t & y not in possible:
                    excluded |= p
            yes |= full ^ excluded
        return yes

    exact = feasible(u)
    seeds = [d for d in range(1, u) if d.bit_count() >= 2]
    transitions = [(d,t,d|t,d & ~t) for d in seeds for t in cols if cross(d,t)]
    clade_crossings = [(d,e) for d,e in combinations(seeds,2) if cross(d,e)]
    can_peel = 0
    check_count = 0
    for seed in seeds:
        # Unrestricted forward-chaining oracle, even on conflicting families.
        reach = [0] * (u + 1)
        reach[seed] = full
        while True:
            changed = False
            for d,t,a,b in transitions:
                activated = reach[d] & present[t]
                for child in (a,b):
                    new = reach[child] | activated
                    if new != reach[child]:
                        reach[child] = new
                        changed = True
            if not changed:
                break
        bad_clade = 0
        for d,e in clade_crossings:
            bad_clade |= reach[d] & reach[e]
        bad_demand = 0
        for t,p in present.items():
            demands = {}
            for d,tt,a,b in transitions:
                if tt == t:
                    demands[a,b] = demands.get((a,b),0) | reach[d]
            seen = 0
            for reached in demands.values():
                bad_demand |= seen & reached & p
                seen |= reached
        assert bad_clade == bad_demand
        accept = full ^ bad_clade
        if seed.bit_count() == 2:
            can_peel |= accept
        for r in atoms(seed):
            split = feasible(seed) & feasible((u ^ seed) | r)
            assert not (accept & (exact ^ split))
            check_count += nf
    if m == 2:
        can_peel = full
    assert not (exact & ~can_peel)
    print(f'{m} rows, {len(trees(u))} trees, {nf} families: {exact.bit_count()} YES, '
          f'{nf-exact.bit_count()} NO, {nf-can_peel.bit_count()} without a passing pair; '
          f'{len(seeds)*nf} demand checks, {check_count} split checks.')

    # Spot-check actual queue and constructor, not only the bit-sliced theorem.
    rng = Random(10000 + m)
    sample = range(nf) if nf <= 4096 else rng.sample(range(nf),4096)
    for j in sample:
        # Also exercise harmless columns, including empty and repeated supports.
        ts = [t for i,t in enumerate(cols) if j & (1 << i)]
        ts += [u, 0, u, *atoms(u), *(u ^ a for a in atoms(u))]
        rng.shuffle(ts)
        verify(u, ts, (exact >> j) & 1)
    print(f'  {len(sample)} concrete constructor and certificate checks passed.')


def verify(u, ts, expected):
    f, y = solve(u, tuple(ts))
    assert bool(f is not None) == bool(expected)
    if f is not None:
        verify_tree(u, ts, f)
        assert set(ts) <= covers(f)
        assert set(atoms(u)) | {u} <= f
        assert all(not cross(d,e) for d,e in combinations(f,2))
    else:
        assert y.bit_count() >= 2
        for a,b in combinations(atoms(y),2):
            assert closure(a|b, tuple(t & y for t in ts)) is None


def random_checks(m, n):
    rng = Random(20000 + m)
    u = (1 << m) - 1
    oracle = tuple(covers(f) for f in trees(u))
    yes = 0
    for i in range(n):
        if i % 2:
            ts = rng.choices(sorted(rng.choice(oracle)),k=20)
        else:
            ts = rng.choices(range(u+1),k=rng.randint(1,25))
        required = set(ts)
        expected = any(required <= covered for covered in oracle)
        verify(u, ts, expected)
        yes += expected
    print(f'{m} rows: {n} additional constructor/certificate checks ({yes} YES; {n-yes} NO).')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; do not use -O.')
    assert not decide_matrix([])
    assert not decide_matrix([[],[True]])
    assert decide_matrix([[],[]])
    assert decide_matrix([[False],[False]])
    assert not decide_matrix([[True, True, False, False],
                              [True, False, True, False],
                              [False, True, False, True],
                              [False, False, True, True]])
    for m in range(1,6):
        u = (1 << m) - 1
        for ts in [(), (0,), (0,0,u,u)]:
            verify(u, ts, True)
    assert [len(trees((1<<m)-1)) for m in range(1,8)] == [1,1,3,15,105,945,10395]
    for m in range(2,6):
        exhaustive(m)
    random_checks(6,2500)
    random_checks(7,500)
```

## Verified output

```text
2 rows, 1 trees, 1 families: 1 YES, 0 NO, 0 without a passing pair; 0 demand checks, 0 split checks.
  1 concrete constructor and certificate checks passed.
3 rows, 3 trees, 1 families: 1 YES, 0 NO, 0 without a passing pair; 3 demand checks, 6 split checks.
  1 concrete constructor and certificate checks passed.
4 rows, 15 trees, 64 families: 54 YES, 10 NO, 10 without a passing pair; 640 demand checks, 1536 split checks.
  64 concrete constructor and certificate checks passed.
5 rows, 105 trees, 1048576 families: 35496 YES, 1013080 NO, 1012680 without a passing pair; 26214400 demand checks, 73400320 split checks.
  4096 concrete constructor and certificate checks passed.
6 rows: 2500 additional constructor/certificate checks (1584 YES; 916 NO).
7 rows: 500 additional constructor/certificate checks (310 YES; 190 NO).
```

---

## Small critical matrices


A matrix is **critical** when it is NO but every single row or column deletion is YES. Use unordered distinct nontrivial supports, up to row permutations but not column complement (the root is fixed). The exhaustive four- and five-row checks report 3 and 1,919 labelled critical families in 1 and 26 orbits. By hereditary feasibility and deletion to a minimal NO restriction, these 27 representatives characterize NO through five rows, not for larger inputs.

Replay: save the original verifier as `verify.py` and the next block as `obstruction_check.py` beside it. Run `python3 obstruction_check.py` with assertions enabled and no isolated mode so the adjacent import works. Row-only and column-only minimal counts refer to the reduced universe of nontrivial supports; the simultaneous counts identify critical families.

```python
"""Enumerate minimal infeasible matrices on 4 and 5 rows up to row relabelling."""
from collections import Counter
from itertools import permutations

from verify import trees, covers, atoms, truth_var, solve, closure


def minimal(m):
    u = (1 << m) - 1
    cols = [t for t in range(1, u) if 2 <= t.bit_count() <= m-2]
    k = len(cols)
    nf = 1 << k
    full = (1 << nf) - 1
    present = {t: truth_var(k, i) for i, t in enumerate(cols)}

    def feasible(y):
        yes = 0
        for tree in trees(y):
            possible = covers(tree)
            excluded = 0
            for t, p in present.items():
                if t & y not in possible:
                    excluded |= p
            yes |= full ^ excluded
        return yes

    exact = feasible(u)
    no = full ^ exact
    row_min = no
    for a in atoms(u):
        row_min &= feasible(u ^ a)
    col_min = no
    for i, t in enumerate(cols):
        # If t is present, feasible after deletion means that the bit for
        # family (f - 2**i) is set in exact. Shift it to position f.
        col_min &= (full ^ present[t]) | (exact << (1 << i))
    both = row_min & col_min
    print(f'{m} rows: row-minimal {row_min.bit_count()}, '
          f'column-minimal {col_min.bit_count()}, both {both.bit_count()}.')
    families = []
    while both:
        j = (both & -both).bit_length() - 1
        families.append(tuple(t for i, t in enumerate(cols) if j & (1 << i)))
        both ^= 1 << j
    maps = [{s: sum(p[a.bit_length()-1] for a in atoms(s)) for s in cols}
            for p in permutations(atoms(u))]
    orbits = Counter(min(tuple(sorted(p[t] for t in f)) for p in maps)
                     for f in families)
    print(f'{len(orbits)} orbits: {dict(sorted(Counter(map(len,orbits)).items()))} '
          '(columns : orbits).')
    assert (len(families), len(orbits)) == {4: (3,1), 5: (1919,26)}[m]
    print('Orbit size | Positive supports, by row index')
    for f, n in sorted(orbits.items(), key=lambda z: (len(z[0]), z[0])):
        assert len({tuple(sorted(p[t] for t in f)) for p in maps}) == n
        assert solve(u, f)[0] is None
        for d in range(1, u):
            if d.bit_count() >= 2:
                assert closure(d, f) is None
        for i in range(len(f)):
            assert solve(u, f[:i] + f[i+1:])[0] is not None
        for a in atoms(u):
            assert solve(u ^ a, tuple(t & ~a for t in f))[0] is not None
        print(f'{n:10} |', ', '.join(''.join(str(a.bit_length()) for a in atoms(s))
                                       for s in f))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; do not use -O.')
    minimal(4)
    minimal(5)

```

```text
4 rows: row-minimal 10, column-minimal 3, both 3.
1 orbits: {4: 1} (columns : orbits).
Orbit size | Positive supports, by row index
         3 | 12, 13, 24, 34
5 rows: row-minimal 56134, column-minimal 2129, both 1919.
26 orbits: {4: 4, 5: 22} (columns : orbits).
Orbit size | Positive supports, by row index
         5 | 12, 13, 14, 15
        60 | 12, 13, 14, 235
        30 | 12, 13, 234, 235
        60 | 12, 134, 135, 245
        60 | 12, 13, 23, 14, 25
       120 | 12, 13, 23, 14, 125
        60 | 12, 13, 23, 124, 135
       120 | 12, 13, 14, 25, 135
        60 | 12, 13, 14, 125, 135
       120 | 12, 13, 24, 134, 125
       120 | 12, 13, 24, 134, 235
        12 | 12, 13, 24, 35, 45
        60 | 12, 13, 24, 35, 145
       120 | 12, 13, 24, 135, 145
        60 | 12, 13, 24, 135, 245
        60 | 12, 13, 124, 134, 235
        60 | 12, 13, 124, 135, 45
        60 | 12, 13, 124, 135, 145
       120 | 12, 13, 124, 135, 245
       120 | 12, 13, 124, 145, 345
       120 | 12, 123, 124, 34, 135
        60 | 12, 123, 124, 135, 245
        60 | 12, 123, 34, 134, 245
       120 | 12, 123, 134, 145, 245
        60 | 123, 124, 134, 125, 235
        12 | 123, 124, 135, 245, 345

```

---

## Critical complete 1-Dollo matrices through six rows


This extends the finite check to six rows and gives a separate three-column characterization for arbitrarily many rows. It is not a recognition-priority or verified machine-time claim.

### 1. Statement

Use the fixed-zero-root feasibility and criticality conventions above, following [#69](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/69). Empty columns use a common gain/loss stem, binary refinement preserves clades, and restrictions to nonempty sets of rows preserve legality.

| Rows | Columns | Row-labelled families | Orbits under row permutations |
|---:|---:|---:|---:|
| 4 | 4 | 3 | 1 |
| 5 | 4 | 155 | 4 |
| 5 | 5 | 1,764 | 22 |
| 6 | 3 | 120 | 1 |
| 6 | 4 | 4,650 | 13 |
| 6 | 5 | 55,080 | 95 |
| 6 | 6 | 17,640 | 33 |

There are **142 orbits on exactly six rows** and **169 through six rows**. For a nonempty rectangular matrix with at most six rows, infeasibility is equivalent to containing one of these 169 representatives after row and column restriction and relabelling. The forward implication follows by repeatedly deleting while infeasibility survives. The converse is heredity of feasibility.

### 2. A noncomputational corollary: three columns

For exactly three columns and arbitrary positive row count, the matrix is infeasible **if and only if** its rows include all six of

    100   010   001   110   101   011.

For necessity of rejecting that pattern, the three gain clades intersect pairwise by the three doubletons. Hence they form a nested chain. Choose an innermost coordinate c; call the others a and b. Every row carrying c is below both other gains. The loss of a must contain the c-only row and the bc row but not the ac row. The loss of b must contain the c-only row and the ac row but not the bc row. These loss clades would cross, impossible.

Conversely, a missing nonconstant row can, after permuting coordinates, be taken to be 100 or 110. Here are explicit state trees covering every other possible row:

- Missing 100: use the chain 000 → 010 → 011 → 111, then branch from 111 to 110 and separately to 101 → 001.
- Missing 110: use the chain 000 → 100 → 101 → 111 → 011, then branch from 011 to 001 and separately to 010.

Each coordinate is gained once and lost at most once. Attach unchanged leaves to observe internal states. Restrict to the requested rows and duplicate observations as needed. Empty coordinates have already been addressed. Fewer than three columns are always feasible, e.g. by padding with zeros and dropping the unused coordinates. This proof uses neither enumeration nor a numerical conjecture.

### 3. Complete census without enumerating 2⁵⁰ families

There are 50 nontrivial supports on six labelled rows. For each of the 945 unordered rooted binary trees let M be the mask of nontrivial supports it covers. Discard masks strictly contained in another. The 720 maximal masks belong to four row-permutation orbits:

| Mask size | Number of labelled maximal masks |
|---:|---:|
| 10 | 90 |
| 14 | 180 |
| 16 | 90 |
| 18 | 360 |

**One-deletion cover lemma.** Every critical family, up to row permutation, has the form H ∪ {t}, where H is contained in one of these four representative masks S and t lies outside S. Indeed, delete any t. The remainder is covered by a binary tree and hence by some maximal mask; that mask cannot contain t. Transport this pair by a single row permutation to the representative. This argument works at arbitrary sizes; the four-mask count is specific to six rows.

In `census.py`, for each representative S and each t outside it, one truth-vector bit represents a subset H of S. Feasibility tests for H ∪ {t} are ORs over tree masks containing t. On deleting a row the test instead uses projected supports against trees on the remaining rows. For every other column i in H, feasibility of its deletion is a truth-vector lookup shifted by 2ⁱ positions, with i the local zero-based index in S. Deleting t is feasible by design. Thus the exhaustive finite check covers only

    40·2¹⁰ + 36·2¹⁴ + 34·2¹⁶ + 32·2¹⁸ = 11,247,616

subset slots. Slots can overlap. They are **not** 11,247,616 distinct matrices. To identify isomorphisms the program orders rows by the multiset of sizes of their incident supports, tries every permutation within each tie and takes the least encoded family. This profile is invariant under relabelling, and equal final encodings give an explicit isomorphism. The multiplicity of the least encoding is the stabilizer order.

### 4. Independent enumeration by anchored transversals

The second program, `audit.py`, shares no Python code with the first. Its legality oracle is the fixed-fork criterion of [PR 262](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/262). At a fork with children A and B, a support V passes if it misses the fork, is globally confined to A or to B, or fills at least one child. To see the converse, take the least clade G containing a nonempty V. If the zeros in G are nonempty, take their least enclosing clade L. If L contains any positive, it has zeros in both children. If L=G, both children also contain positives by minimality of G; if L is smaller, some positive lies outside L. Either way the fork at L fails. So passing all forks gives a clade of zeros removable from G. The forward implication follows by placing the single loss below the gain. A subset recursion on the row labels combines all child masks with these local fork masks.

For each size t = 2, 3, 4 fix one distinguished support a on the first t labels. Work over **all labelled** maximal masks S omitting a. For H ⊆ S to become infeasible upon adding a, it must meet each set S ∖ W for W a maximal mask containing a. Otherwise W covers H ∪ {a}. Enumerate the inclusion-minimal hitting sets of these differences, adding one requirement at a time: keep previous transversals that hit it, extend the misses by one element and suppress extensions containing a kept transversal. Two different misses cannot give strictly nested extensions, since each adds exactly one new element from the requirement. Minimality under deleting a is automatic. Finally test every row deletion against the independent fork masks.

The audit finds 10,602, 4,836 and 9,630 critical families containing the anchored support of size 2, 3 and 4 respectively. For families of k columns the labelled count is the sum of those size-specific anchored counts at k, each multiplied by the number of possible anchors of its size, divided by k. As a stronger check, the auditor expands every supplied representative under **all** row permutations, verifies orbit sizes and disjointness, and compares the complete anchored sets, not just totals. All agree.

### 5. Scope and replay

Neither 169 nor six is a universal cutoff. For any length ℓ ≥ 4, take the ℓ edge pairs of a simple cycle on ℓ rows as supports. A binary witness would have a two-leaf clade {x,y}. If x,y are adjacent, their two exterior neighbors are distinct; if not, use the two neighbors of x. In either case two crossing supports force distinct, crossing three-leaf gain clades containing {x,y}: a support crossing a clade C has unique gain C ∪ T, because its loss must lie inside C. This is impossible. Deleting an edge leaves a path, covered by nested suffixes of its vertex order (each adjacent pair is a suffix minus a smaller suffix). Deleting a row leaves a path plus singleton supports. Thus arbitrarily large critical matrices exist, consistent with the pair-support analysis in PR 262.

Run Python 3.10+ without optimization; only the standard library is needed:

    python3 -I census.py > catalogue.txt
    python3 -I audit.py < catalogue.txt

Each catalogue line contains m, orbit size, then the sorted decimal support masks with bit 0 denoting row 1. The first six-row line, for example, is `6 120 25 42 52`, encoding exactly the obstruction in §2. The 169-line catalogue's SHA-256 with UTF-8 and LF line endings is `9d2ce99111f82e1951d381bdcf9e4e24d50110f379ddd050bd694695656f57b6`. The finite statement is computational, not a Lean theorem. The unbounded three-column and cycle arguments are direct proofs.

#### Standalone `census.py`

```python
"""Small critical 1-Dollo families without a 2^50 search. Pure combinatorics."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import factorial
from itertools import combinations
from hashlib import sha256
import sys

def atoms(u):
    while u:
        a = u & -u
        yield a
        u ^= a


def covers(family):
    # A missing loss is allowed. The empty support uses a gain followed by a loss.
    return family | {a & ~b for a in family for b in family if b & ~a == 0}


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


def truth_var(k, i):
    """Bit f is set iff family number f has column i; k = number of variables."""
    if k < 3:
        return sum(1 << f for f in range(1 << k) if f & (1 << i))
    if i < 3:
        return int.from_bytes(bytes([(0xaa, 0xcc, 0xf0)[i]]) * (1 << (k-3)), 'little')
    n = 1 << (i-3)
    return int.from_bytes((bytes(n) + b'\xff' * n) * (1 << (k-i-1)), 'little')


def canonical(f,m):
    """Align rows by their profile; permute only ties and compute stabilizer."""
    buckets=defaultdict(list)
    for i in range(m):
        profile=tuple(sorted(t.bit_count() for t in f if t & (1 << i)))
        buckets[profile].append(1 << i)
    parts=[]
    j=0
    for p in sorted(buckets):
        k=len(buckets[p])
        parts.append([dict(zip(buckets[p],a)) for a in permutations([1 << i for i in range(j,j+k)])])
        j += k
    best=None
    for assignment in product(*parts):
        renaming={a:b for sub in assignment for a,b in sub.items()}
        image=tuple(sorted(sum(renaming[a] for a in atoms(t)) for t in f))
        if best is None or image < best:
            best=image
            multiplicity=1
        elif image == best:
            multiplicity+=1
    return best, factorial(m)//multiplicity


def masks(cols, y):
    return {frozenset(t for t in cols if t & y in can) for tree in trees(y)
            for can in [covers(tree)]}


def critical_candidates(s, cols, ok, restricted):
    """One support t outside s and any subset of s. Test all subsets in parallel."""
    s=tuple(sorted(s))
    k=len(s)
    full=(1 << (1 << k)) - 1
    bits=[truth_var(k,i) for i in range(k)]
    @cache
    def allowed(forbidden):
        bad=0
        for i in forbidden:
            bad |= bits[i]
        return full ^ bad

    def tables(collection):
        out={t:0 for t in set(cols)-set(s)}
        for w in collection:
            accepts=allowed(tuple(i for i,v in enumerate(s) if v not in w))
            for t in w:
                if t in out:
                    out[t] |= accepts
        return out
    yes=tables(ok)
    rowyes=[tables(r) for r in restricted]
    for t in sorted(yes):
        candidate=full ^ yes[t]
        # Removing the distinguished t is guaranteed feasible. For every other
        # support i, either it is absent or the deletion must be feasible.
        for i,bi in enumerate(bits):
            candidate &= (full ^ bi) | (yes[t] << (1 << i))
        for y in rowyes:
            candidate &= y[t]
        while candidate:
            b=candidate & -candidate
            j=b.bit_length()-1
            yield tuple(sorted([t]+[v for i,v in enumerate(s) if j & (1<<i)]))
            candidate ^= b


def run(m):
    u=(1 << m) - 1
    cols=tuple(t for t in range(1,u) if 2 <= t.bit_count() <= m-2)
    ok=masks(cols,u)
    restricted=[masks(cols,u ^ a) for a in atoms(u)]
    maximal={w for w in ok if not any(w < v for v in ok)}
    representatives=sorted(set(canonical(w,m)[0] for w in maximal))
    print('m',m,'trees',len(trees(u)),'unique masks',len(ok),'maximal',len(maximal),
          'representatives',Counter(map(len,representatives)),file=sys.stderr)
    total=0
    labelled=set()
    for s in representatives:
        total+=(len(cols)-len(s)) * (1<<len(s))
        before=len(labelled)
        labelled.update(critical_candidates(s,cols,ok,restricted))
        print('  size',len(s),'candidates new',len(labelled)-before,file=sys.stderr)
    print('raw subset slots',total,'candidates',len(labelled),file=sys.stderr)
    orbits=dict(canonical(f,m) for f in labelled)
    print('orbits',len(orbits),'labelled',sum(orbits.values()),file=sys.stderr)
    return orbits

def report(m, orbits):
    by_size=Counter(map(len,orbits))
    totals=Counter()
    for f,n in orbits.items():
        totals[len(f)] += n
    print('critical (columns, orbits, labelled):',
          [(k,by_size[k],totals[k]) for k in sorted(by_size)],file=sys.stderr)
    expected={4:(1,3),5:(26,1919),6:(142,77490)}
    assert (len(orbits),sum(orbits.values())) == expected[m]
    return ''.join(f"{m} {n} "+' '.join(map(str,f))+'\n'
                   for f,n in sorted(orbits.items(),key=lambda z:(len(z[0]),z[0])))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; do not use -O.')
    catalogue=''.join(report(m,run(m)) for m in (4,5,6))
    print('SHA256, UTF-8 LF:',sha256(catalogue.encode('utf-8')).hexdigest(),file=sys.stderr)
    sys.stdout.write(catalogue)


```

#### Standalone `audit.py`

```python
"""Independent audit: allowed-fork DP, anchored support and transversal enumeration."""
from functools import cache
from itertools import permutations
from collections import Counter
from math import comb
import sys


def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b


def undominated(sets):
    kept = []
    for s in sorted(set(sets),key=int.bit_count):
        if all(a & s != a for a in kept):
            kept.append(s)
    return kept


def legal_sets(m):
    u = (1<<m)-1
    cols = [t for t in range(1,u) if 2 <= t.bit_count() <= m-2]
    all_cols = sum(1 << t for t in cols)

    def fork_masks(y):
        @cache
        def rec(w):
            if w.bit_count()==1:
                return {all_cols}
            out=set()
            a=(w-1)&w
            while a:
                b=w ^ a
                if a < b:
                    accepts=0
                    for t in cols:
                        v=t&y
                        if (not v&w or not v&~a or not v&~b or
                            not a&~v or not b&~v):
                            accepts |= 1<<t
                    out.update(l&r&accepts for l in rec(a) for r in rec(b))
                a=(a-1)&w
            return out
        return [s^all_cols for s in undominated(all_cols^x for x in rec(y))]
    legal=fork_masks(u)
    restricted=[fork_masks(u^a) for a in bits(u)]
    return cols,all_cols,legal,restricted


def transversals(targets):
    """Incremental minimal hitting sets, without enumerating all subsets."""
    partial=[0]
    for e in targets:
        keep=[x for x in partial if x&e]
        miss=[x for x in partial if not x&e]
        if miss:
            for a in bits(e):
                # Only a kept transversal meeting e exactly at a can subsume
                # an extension by a of a previously missing transversal.
                blocked=[y^a for y in partial if y&e==a]
                for x in miss:
                    if not any(z&x==z for z in blocked):
                        keep.append(x|a)
        partial=keep
    return partial


def anchored(m):
    cols,allcols,legal,restricted=legal_sets(m)
    print('independent DP maximal masks',len(legal),Counter(x.bit_count() for x in legal))
    # A row-deletion test is an AND of membership-bitsets of smaller tree masks.
    witnesses=[{1<<t:sum(1<<j for j,s in enumerate(r) if s&(1<<t)) for t in cols}
               for r in restricted]
    def rowmin(x):
        for table in witnesses:
            possible=-1
            for b in bits(x):
                possible &= table[b]
                if not possible:
                    return False
        return True

    accepted={}
    totals=Counter()
    for t in range(2,m-1):
        a=1<<((1<<t)-1)
        W=[s for s in legal if s&a]
        candidates=set()
        for S in legal:
            if S&a:
                continue
            targets=undominated(S&~w for w in W)
            if targets[0]==0:
                continue
            for h in transversals(targets):
                candidates.add(h|a)
        checked={x for x in candidates if rowmin(x)}
        print('anchor',t,'minimal NO',len(candidates),'critical',len(checked),
              sorted(Counter(x.bit_count() for x in checked).items()),flush=True)
        for x in checked:
            totals[x.bit_count()] += comb(m,t)
        accepted[t]=checked
    assert all(n % k==0 for k,n in totals.items())
    print('labelled by size',sorted((k,n//k) for k,n in totals.items()))
    return accepted


def verify_catalogue(m,reference,reps):
    expect={t:set() for t in reference}
    perms=[]
    for p in permutations(range(m)):
        perms.append([1 << sum(1<<p[j] for j in range(m) if a & (1<<j)) for a in range(1<<m)])
    seen=set()
    for n,*f in reps:
        labelled={sum(p[a] for a in f) for p in perms}
        assert len(labelled)==n and seen.isdisjoint(labelled)
        seen |= labelled
        for t,anchored_set in expect.items():
            anchored_set.update(x for x in labelled if x & 1<<((1<<t)-1))
    assert reference==expect
    print('Full anchored sets match all',len(reps),'orbits and',len(seen),'labelled families.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; do not use -O.')
    entries={4:[],5:[],6:[]}
    for line in sys.stdin:
        m,n,*ts=map(int,line.split())
        assert m in entries and n>0 and ts==sorted(set(ts)) and ts
        assert all(0<t<1<<m and 2<=t.bit_count()<=m-2 for t in ts)
        entries[m].append((n,*ts))
    for m in entries:
        verify_catalogue(m,anchored(m),entries[m])

```

---

## Better error correction can prefer the wrong 1-Dollo topology

**Supplementary mathematical stress test.** This is a four-leaf abstract example, not a result about an assay, a clinical pipeline, or patient outcomes. It isolates one failure mode of the minimum unweighted number of corrections on the 1-Dollo compatibility model. [Satas, Myers and Shah, WABI 2026](https://doi.org/10.4230/LIPIcs.WABI.2026.23) establish the analogous kind of inconsistency for binary perfect phylogeny **without losses**. The combinatorial setting here permits one gain and at most one loss per column; see [Wicke and Fischer](https://arxiv.org/abs/1802.02520) and [PR #537](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/537). No priority claim is made.

### Population comparison

Let $T=(a,(b,(c,d)))$ be the true rooted binary tree. Every nonempty support except $ac,ad$ is legal on $T$: the allowed nontrivial supports are clades or differences of two nested clades. Assign mass $t$ to each of the 13 legal nonempty supports and add mass $1-13t$ to $abd$, with $0<t<1/13$. A rival $S=(c,(b,(a,d)))$ instead forbids $ac,cd$. Both combs have the same number of legal supports. A balanced four-leaf tree has fewer; a comb retaining its two legal pair supports retains all its legal supports. All rooted binary combs are specified by their two forbidden pairs, which meet at the outside leaf and have a unique remaining leaf. Thus the **noiseless** support of the given distribution identifies $T$ uniquely.

Independently change each true 1 to 0 with probability $\alpha>0$ and each true 0 to 1 with probability $\beta\ge0$, with $\lambda=1-\alpha-\beta>0$. Write $p_{ij}$ for the observed probability of pair $ij$. Under distance-to-nearest-legal-support loss each forbidden pair costs exactly one flip and all other nonempty observations cost zero. If an empty observation is disallowed it adds the same cost for all trees. Thus the population cost difference between $T$ and $S$ is $p_{ad}-p_{cd}$.

A mass $t$ on **all** nonempty supports would give the same base probability for every observed pair by symmetry. Subtract the contributions from $ac,ad$, then add the extra mass from $abd$. Let $f_2,f_1,f_0$ denote the chance of observing a particular pair from a hidden pair with the indicated size of intersection. Let $g_1$ be the chance from hidden $abd$ for an observed pair contained in $abd$, and $g_0$ for one containing $c$. The subtracted coefficient and the added coefficient are:

| Observed pair | Subtracted coefficient | Added coefficient |
|---|---:|---:|
| $ab$ | $2f_1$ | $g_1$ |
| $ad$ | $f_1+f_2$ | $g_1$ |
| $bd$ | $f_0+f_1$ | $g_1$ |
| $ac$ | $f_1+f_2$ | $g_0$ |
| $bc$ | $f_0+f_1$ | $g_0$ |
| $cd$ | $2f_1$ | $g_0$ |

For $\beta>0$ one has $f_2>f_1>f_0$; for $\beta=0$, $f_2>f_1=f_0=0$. Also $g_1>g_0$. Thus $ac$ is the cheapest forbidden pair, and the next cheapest is $ad$ or $cd$ (with $bc$ also tied with $cd$ if $\beta=0$). Each can be paired with $ac$ as the two forbidden supports of a comb. A balanced tree is strictly worse than a comb extending its support language: every observed pair has positive probability, even when $\beta=0$, because the fully marked hidden column has positive mass and $\alpha>0$.

Direct multiplication gives
$$
p_{ad}-p_{cd}=\lambda(1-\alpha)
\big[\alpha(1-13t)-(1-\beta)t\big].
$$
For $\beta>0$, the unique population cost winner is the **wrong** $S$ if
$t<\alpha/(13\alpha+1-\beta)$ and the true $T$ if above it. At equality the two tie. If $\beta=0$ a second wrong comb ties with $S$ below threshold and at the threshold. In particular, increasing sample size does not repair the hard-correction objective: for i.i.d. columns, empirical average costs converge to these population costs and any strictly worse topology is eventually ruled out. This is not a claim that all 1-Dollo inference methods fail.

### Positive control and what to measure

If the bit error channel is known, the same example has an identifiable population solution under a correctly specified marginal likelihood, retaining all observations including all-zero columns. The two-state channel is invertible because its determinant is $\lambda>0$, and so is its fourfold product. A candidate topology can match the joint observed distribution exactly only if it can match the unique latent distribution, which has full support on the true tree's legal nonempty supports. No other tree can. The expected log-likelihood comparison follows by nonnegativity of KL divergence; for each other fixed topology its feasible distributions form a compact simplex image, so absence of an exact match is not rescued by a limiting sequence. This is a **positive control**, not a guarantee under unknown error rates, dependent observations, or model misspecification.

The example motivates testing topology recovery, calibration or abstention under error-rate misspecification, and exact comparison to competing reconstructions; a lower correction count is not evidence that the underlying history is more accurate. Any application would require a separately defined validation design and independent data. We make no clinical recommendation.

### Exact diagnostics

The accompanying standard-library script enumerates all 15 rooted binary labelled four-leaf trees, checks noiseless identification, and compares exact expected Hamming correction costs with rational arithmetic on both sides of and at the threshold. These 12 population settings check the implementation against the proof; they do not substitute for the analytic phase comparison.


Save the block as `check_population_switch.py` and run `python3 -I check_population_switch.py`.

```python
"""Exact four-leaf abstract 1-Dollo population-cost cross-check."""
from fractions import Fraction as F
from functools import lru_cache

@lru_cache(None)
def trees(u):
    if u.bit_count()==1: return (frozenset([u]),)
    out=[]
    left=(u-1)&u
    while left:
        if left & (u&-u):
            out.extend(a|b|{u} for a in trees(left) for b in trees(u^left))
        left=(left-1)&u
    return tuple(out)

def legal(T):
    return {0}|set(T)|{a^b for a in T for b in T if b&a==b}

def probability(h,o,alpha,beta):
    P=F(1)
    for i in [1,2,4,8]:
        P*=((1-alpha if o&i else alpha) if h&i
            else (beta if o&i else 1-beta))
    return P

def run():
    T=frozenset([1,2,4,8,12,14,15])
    S=frozenset([1,2,4,8,9,11,15])
    assert legal(T) ^ legal(S) == {9,12}
    catalogue=trees(15)
    assert len(catalogue)==15 and all(len(legal(k))<=14 for k in catalogue)
    assert [k for k in catalogue if legal(T)<=legal(k)]==[T]
    for alpha,beta in [(F(1,10),F(1,100)),(F(1,2),F(1,5)),(F(1,25),F(1,4)),(F(1,8),F(0))]:
        crit=alpha/(13*alpha+1-beta)
        for t in (crit/2,crit,(crit+F(1,13))/2):
            law={v:sum((t+(1-13*t if h==11 else 0))*probability(h,v,alpha,beta)
                       for h in legal(T)-{0}) for v in range(16)}
            assert sum(law.values())==1
            def risk(k):
                return sum(law[v]*min((v^h).bit_count() for h in legal(k)) for v in range(16))
            assert risk(T)-risk(S)==(1-alpha-beta)*(1-alpha)*(alpha*(1-13*t)-(1-beta)*t)
            all_r={k:risk(k) for k in catalogue}
            winners={k for k in catalogue if all_r[k]==min(all_r.values())}
            if t>crit: assert winners=={T}
            if t<crit: assert S in winners and T not in winners and len(winners)==(1 if beta else 2)
            if t==crit: assert {T,S}<=winners and len(winners)==(2 if beta else 3)
    print("All 15 labelled trees checked in 12 exact population experiments; phase and identifiability checks passed.")

if __name__=='__main__': run()

```


## Supplement: a population identifiability control with unknown common error rates

The preceding counterexample concerns a hard-correction objective. This section tests a different question: can rates and topology be determined from the *population law* without an external estimate of either rate? Here is a sufficient condition for the abstract one-gain/at-most-one-loss model; it is not an assertion that the condition holds in sequencing datasets.

Let `T` be a rooted binary tree on `n ≥ 4` labelled leaves. A legal nonempty support is a clade, or an ancestor clade minus a proper descendant clade, with a possible gain above the root as in the quartet example. Assume the latent distribution has positive mass on every legal nonempty support, zero mass elsewhere, and in particular no latent empty support. Retain every observed support, including observed all-zero outcomes. Assume conditionally independent bit errors with common false-negative rate `a` and false-positive rate `b`, both nonnegative with `a+b<1`. Then the observed law identifies both rates and the rooted tree. There is no need to invert the full joint distribution.

1. For the observed count polynomial `F(z) = E[z^|Y|]`, conditioning on a latent support of size `k` gives the term `(a+(1-a)z)^k (1-b+bz)^(n-k)`. All terms vanish at `r=-a/(1-a)` because `k≥1`, and the second factor there is `(1-a-b)/(1-a)>0`. Both factors are positive on `(r,0]` if that interval is nonempty, so `r` is the largest real nonpositive root. Thus `a=-r/(1-r)`. The root is simple because the total latent singleton mass is positive.
2. Factor the channel as independent pure false positives at rate `rho=b/(1-a)`, followed by independent dropout at rate `a`. Invert only the second channel at first, as explained below. Write `q_i,q_ij` for the resulting exactly-singleton and exactly-pair probabilities in the **full law**, with latent counterparts `p_i,p_ij`. The latent marginal of a quartet may contain an empty support even though the full law does not. With no latent empty support the full-law probabilities satisfy `q_i=(1-rho)^(n-1)p_i` and `q_ij=(1-rho)^(n-2)[p_ij+rho(p_i+p_j)]`. The minimum of `q_ij/(q_i+q_j)` over all pairs is `rho/(1-rho)`: denominators are positive, and a missing latent pair exists because any pair prohibited in the restriction to some quartet is prohibited as a full support. This identifies `b`.
3. With both rates identified, invert the full channel on each four-coordinate marginal. Restricting a clade difference to four leaves yields a clade difference, a clade, or the empty support. Every legal nonempty quartet support lifts to a legal support of the whole tree: take the original-tree LCAs of the retained clades, which are nested when the retained clades are nested. Positivity therefore makes the recovered quartet support exact. A balanced quartet has exactly two legal pairs, its two cherries. A comb has four legal pairs; the two excluded pairs share the outer leaf and their other endpoints are exactly the cherry. This identifies every rooted quartet, hence every rooted triple and the full rooted tree.

**Which marginals suffice?** The preceding rate computation does not need the full law tabulated, but its full-law singleton and pair probabilities cannot in general be obtained from ordinary four-coordinate marginals alone. They can instead be obtained from observed probabilities for sets of outcomes with exactly one or two distinguished coordinates set to one and all remaining coordinates counted, via the univariate polynomials `E[1{Y_i=1} z^(|Y|-1)]` and `E[1{Y_i=Y_j=1} z^(|Y|-2)]`, together with `F`. Equivalently, if `G` is the observed multivariate probability generating polynomial, the dropout inversion is `G_Q(u)=G((u-a)/(1-a))` coordinatewise; its singleton and pair coefficients are the corresponding first and mixed second derivatives of `G` at the diagonal point `r`, divided respectively by `1-a` and `(1-a)^2`. Computing these diagonal derivatives from full observed masks does not enumerate the `2^n` possible masks. The sufficient inputs are therefore the count polynomial, these first and second diagonal derivatives, and the four-coordinate marginals.

**Checks and scope.** An independent exact-integer replay checked the polynomial root and pair-ratio identity in 720 designs (all 15 labelled quartets and 105 labelled five-leaf trees, each at six error settings including zero and near-singular rates). Independent tree enumeration checked 14,715 quartet restrictions across all labelled four-, five-, and six-leaf trees and 15 distinct quartet pair signatures. These checks complement the proof; they do not establish numerical stability. Rare singleton or quartet supports, nearly singular error channels, filtering observed zero columns, variable error rates, or violations of the support assumption can invalidate practical recovery. A finite sample should not turn weak support evidence into a forced decision. Compare [SPhyR](https://doi.org/10.1093/bioinformatics/bty589) for a noisy Dollo optimization objective, [SiFit](https://doi.org/10.1186/s13059-017-1311-2) for joint inference of trees and error rates under a finite-sites model, and [Wicke and Fischer](https://arxiv.org/abs/1802.02520) for identification by noiseless persistence statuses. The claim here is the stated sufficient condition and algebraic recovery, not the general novelty of estimating error rates or the validation of a clinical method.



## Supplement: a conservative quartet test with an error-rate interval

There is a complementary option when full latent support cannot be assumed but both unknown error rates are in a prespecified rectangle and their true sum is less than one. For two distinct pairs `I={i,d}` and `J={j,d}` sharing leaf `d`, use the fourth leaf `k` and form `g(u,v)=(Y_i-Y_j)(Y_d-v)(1-u-Y_k)` at nominal false-negative rate `u` and false-positive rate `v`. At the true rates `a,b`, conditional independence gives `E[g(a,b)]=(1-a-b)^3 (P(X=I)-P(X=J))`. The expectation and the sample mean are bilinear in the nominal rates, so strict positivity at all four corners certifies positivity at the true rates. This is inference about exactly those two latent support patterns, not their marginal co-occurrence.

For `m` i.i.d. observed columns, accept either direction of a comparison only when the corresponding signed sample mean exceeds `sqrt(2 log(24/delta)/m)` at all four corners. There are 12 unordered adjacent comparisons, each with two directions; `g∈[-1,1]`, so Hoeffding plus a union bound at the fixed true rates gives simultaneous false-sign probability at most `delta` (conditional on the fixed rectangle containing the true rates). An accepted direction proves the higher-probability pair has nonzero mass. Rule out only topologies incompatible with such a pair and report unresolved if multiple candidates remain. This is a conservative finite-sample certificate, not a practical sample-size claim. Dependent columns, an invalid error-rate rectangle, or rate heterogeneity are outside the guarantee.

**Positive control on the hard-correction example.** Use the true comb `(a,(b,(c,d)))`, with mass `t` on each of its 13 nonempty legal supports plus `1-13t` extra on `abd`, with `0<t<1/13`. At any symmetric true error rate `e<1/2`, four contrasts `ab>ad, bd>ad, cd>ac, bc>ac` have strictly positive population margins at every corner of the entire rectangle `[0,1/2]^2`. To see this, their expectations in order are `t(1-2e)` times `A,A+C,A,A+C`, where `A=(1-e-u)(1-e-v)` and `C=(e-u)(e-v)`. These expressions follow by conditioning on each latent support; the uniform nonempty law and the extra atom on `abd` cancel in each difference. The minimum corner for either expression is at least `(1/2-e)^2` before multiplication by `t(1-2e)`. The confirmed pairs `ab,bd,cd,bc` leave exactly that one labelled topology. In particular this recovers the true tree in population in the earlier case with `e=0.1,t=0.01`, even though hard correction prefers the wrong tree. An independent exact-integer replay checked 160 corner identities and the unique survivor among all 15 rooted quartet topologies. The contrast is a construction for this example and a test for falsifying candidate topologies more generally, not a promise of recovery on unrestricted data.

Both supplements use only abstract binary trees and synthetic laws. Algebra and exact replay were developed and independently checked with separate OpenAI agents under Jaime Martins’s direction. No origin, acceptance, or priority claim is made for the general tools used in the proofs.


### Why retaining observed zero columns matters

The unknown-error rates result above does not extend to an observed law conditioned on having at least one 1. In fact, two distinct fully supported rooted quartets can give **identical** conditional laws with the same known false-positive rate and arbitrarily close but distinct false-negative rates.

Here is an exact family. Let `0 < d ≤ 1/10`; use unnormalised latent masses `p` on the comb forbidding `ac,ad` as follows: each singleton has mass `(243−408d+73d²+80d³)/4`; the pairs `ab,bc,bd` have mass 1 and `cd` has mass `d`; `abc,abd` have masses 2 and 3; `acd,bcd,abcd` have mass 1. All other masses are zero. Pass these weights through independent pure dropout `d` to obtain weights `R`. Define a second latent law by normalising `q_J=R_J−R_empty(−1/9)^|J|`. The empty weight cancels. Directly, `R_empty=81(1−d)^2 d(3+d)`; among pair weights, exactly `R_ac=R_cd=R_empty/81`, and the others are larger. All odd-cardinality weights stay positive; the four-leaf weight `(1−d)^4−R_empty/6561` is positive throughout the stated interval. Thus `q` has full nonempty support on the different comb forbidding `ac,cd`.

Apply the common rates `(a,b)=(.1,.1)` to `q`. That bit channel sends the signed vector `(1,−1/9)` to `(8/9,0)`, hence the subtracted tensor contributes only to the all-zero observation. Applied instead to `R`, this channel composes with the dropout step to give rates `(.1+.8d,.1)` on `p`. The unnormalised observed weights therefore agree at every nonzero mask; normalising and then conditioning on a nonzero mask gives identical data distributions. An independent exact replay checked all 15 retained masks and the support of both laws at five rational values from `d=1/10` through `d=1/10^12`. No increase in sample size can distinguish these two explanations using only those retained masks. The conservative contrast test is separate: on this example the common conditional law cannot certify either of the two differing topologies against the other under a rate box that contains both.


### Which roots can be ruled out from positive patterns alone?

This is a distinct identification problem. Even if every legal nonempty support of the true tree `T` has been witnessed, a candidate `U` may put zero mass on some of *its* legal supports. The requirement is then containment `L(T) ⊆ L(U)`, rather than the equality of languages obtained by requiring full latent support on both models. For a rooted binary tree on at least four labelled leaves, all strict supersets are exactly the rerootings onto either of the two pendant edges of each **cherry that is a child of the root**. The resulting number of strict candidates is zero, two, or four.

* Both orientations of every nontrivial edge split of the underlying unrooted tree persist on `T`. By [Wicke and Fischer, Corollary 3](https://arxiv.org/pdf/1802.02520), they can both persist on `U` only if they describe an unrooted edge split of `U`. The unrooted trees therefore coincide.
* Suppose `U` is rerooted inside one of the original root sides `A` with at least three leaves. Choose any three leaves of `A` with at least one on each side of the new root edge, and one leaf `b` outside `A`. On this quartet, `T` is a comb with `b` as its outer leaf, but the root of `U` does not isolate `b` because both sides of that root meet `A`. The four legal pairs of the `T` comb all lift to patterns of `T` by the clade-lifting argument above. A balanced quartet contains only two pairs; a different comb contains a different four-pair set. Thus this rerooting violates containment.
* The only edges left are pendant edges within a root-child cherry `{a,b}`. If the other root side is `B`, rerooting gives, for example, `(a,(b,B))`. The old cherry set is still legal as the full clade minus `B`; subtracting a singleton from the old cherry yields a singleton, and the only old strict ancestor clade from which the cherry could be subtracted was the full clade, yielding `B`. All other old clades and nested differences remain legal. This containment is strict: the new clade `{b} ∪ B` minus one top-level child clade of `B` gives a pattern mixing `b` with a nonempty proper subset of `B`. In the old tree such a pattern would require one removed clade containing both `a` and part of `B`, which is impossible without removing the whole tree.

Independent enumeration compared all ordered pairs of rooted binary trees on 4, 5 and 6 labelled leaves (904,275 comparisons). The counts of trees with any strict competitor were 3/15, 30/105 and 225/945. Wicke and Fischer’s tree-reconstruction theorem also uses nonpersistence information; the result here describes precisely the ambiguity of positive-only containment.


### Zero filtering: which externally known error rate helps?

The ambiguity after removing observed zeros is asymmetric. **Knowing the false-negative rate** restores the original population theorem under its other assumptions. If `G(z)` is the count generating polynomial conditioned on a nonzero observation, then `F(z)=p_0+(1-p_0)G(z)`, where `p_0=P(Y=0)`. The known false-negative rate gives `r=-a/(1-a)`. Since `F(r)=0`, recover `p_0=-G(r)/(1-G(r))` and rebuild the unconditional law before applying the preceding identification steps. This is a population identity, not a numerically stable estimator claim.

**Knowing a strictly positive false-positive rate** does not give a corresponding guarantee. Fix any `0<b<1` and a lower false-negative rate `0≤u<1-b`. The two-comb ambiguity above extends to rates `u` and `u+(1-u-b)d` for every `0<d≤1/10`. Put `h=b/(1-u)∈(0,1)`, and replace the total singleton weight in the earlier construction by `(1-d)^2(3+d)/h^2 − 3d − 8d² − d³`, which is positive. Let `R` be the original masses after pure dropout `d`; subtract `R_empty(-h)^|J|` from each `R_J`. Now `R_empty=(1-d)^2d(3+d)/h²`, precisely the two pair weights `ac,cd` equal `R_empty h²`, and the other pair weights are larger. The four-leaf weight after subtraction is `(1-d)^2[(1-d)^2-h²d(3+d)]>0`; odd masses stay positive. The lower-rate bit channel maps the signed vector `(1,-h)` to a multiple of the zero-state vector, so the two observed laws again differ only by a rescaling and the excluded zero outcome. Their nonzero laws coincide. An independent exact replay checked 18 designs spanning very small and near-maximal false-positive rates, all 15 retained masks each.

The boundary case **known false-positive rate zero** is different. If distinct false-negative rates fitted the same zero-truncated law, the higher-rate channel would factor into the lower-rate channel after a nontrivial pure dropout. Inverting the lower-rate channel leaves an arbitrary multiple of the empty atom but does not change proportionality of the nonempty weights. Nontrivial pure dropout gives positive weight to every nonempty support from the all-ones latent atom, including the forbidden pairs of any candidate tree. This contradicts legality. Thus the false-negative rate is unique on this boundary, and the known-false-negative argument applies.


### Finite samples: a lower bound even with known error rates

Identification in the infinite-data limit does not give a sample-size guarantee. Consider the two rooted combs that forbid respectively `ac,ad` and `ac,cd`. In each model, put mass `t` on every one of its 13 legal nonempty supports and divide the remaining mass `1−13t` equally between the common supports `d` and `acd`. Use independent symmetric bit-error rate `e`, known to the estimator, and retain every observation. These are fully supported synthetic alternatives from the identifiable regime. Their latent difference is only which of `ad,cd` receives the extra legal-pair mass. Their observed one-column total variation is `t(1−2e)` for `0≤e<1/2`: the two exceptional masks differ on two coordinates, where the difference is nonzero only between the two opposite one-hot outputs.

Let `P,Q` be the observed one-column laws and `A=Σ_y sqrt(P(y)Q(y))` their affinity. For `m` independent columns the affinity is `A^m` by multiplication. Applying Cauchy–Schwarz to the sum of `|sqrt(P^m)−sqrt(Q^m)|·(sqrt(P^m)+sqrt(Q^m))` gives total variation at most `sqrt(1−A^(2m))`. An algorithm whose **unconditional** probability of giving the correct root is at least 95% for each model, counting an unresolved answer as not correct, would require total variation at least .90 (consider the event of returning the first tree). Therefore `A^(2m)>.19` rules out such an algorithm, not just the preceding contrast procedure.

| Known bit error `e` | Mass `t` per legal support | Number of i.i.d. columns ruled out for 95% correct under both models |
|---:|---:|---:|
| 0.10 | 0.010 | at most 4,983 |
| 0.10 | 0.003 | at most 53,950 |
| 0.20 | 0.010 | at most 15,301 |

The cutoffs are certified by enclosing each square root between adjacent multiples of `10^-20` and comparing the resulting integer powers. Here is a standalone Python replay (standard library only):

```python
from math import isqrt
S = 10**20
Z = 2000 * 10**4

def observed(forbidden, t_num, error_num):
    p = []
    for y in range(16):
        total = 0
        for x in range(1, 16):
            if x in forbidden:
                continue
            weight = 2*t_num + ((1000 - 13*t_num) if x in (8,13) else 0)
            k = (x ^ y).bit_count()
            total += weight * error_num**k * (10-error_num)**(4-k)
        p.append(total)
    assert sum(p) == Z
    return p

for e,t,m in ((1,10,4983),(1,3,53950),(2,10,15301)):
    p,q = observed((5,9),t,e), observed((5,12),t,e)
    lower = sum(isqrt(x*y*S*S//(Z*Z)) for x,y in zip(p,q))
    upper = lower + 16
    assert 100*lower**(2*m) > 19*S**(2*m)
    assert 100*upper**(2*(m+1)) < 19*S**(2*(m+1))
```

The upper enclosure only locates where this **bound** stops excluding 95% correct; it does not say that recovery is achievable with one more column. Counts refer to independent draws from these specific synthetic laws, not clinical samples, reads, or effective observations in a real dataset. Standard two-hypothesis testing machinery is used here as a positive-control benchmark for the 1-Dollo supplements, not claimed as a new statistical method.


### Pure-deletion mixtures: the mean and variance of the error rate are not enough

This is a test of the common-rate assumption, not a claim about a measurement technology. Suppose each independent column draws a latent survival probability `R∈(0,1)` from the same distribution independently of its latent support. Within that column, true ones survive independently given `R`, and there are no false positives. Discard observed zero columns. Even knowing **the exact finite set of possible survival rates and their first two moments** does not in general identify the rooted quartet under full latent support.

Choose any five distinct rates in an open subinterval of `(0,1)`, and let `ν` put equal mass on them. A second law `μ` on these same rates can have moments `m_k(μ)=d_k m_k(ν)` for `k=0,…,4`, with `(d_0,d_1,d_2,d_3,d_4)=(1,1,1,1+ε,1+5ε/2)`: solve the invertible five-by-five Vandermonde system for the weights. At `ε=0` all weights are positive, so they remain positive for sufficiently small `ε>0`. These laws agree on the mean and variance and can be arbitrarily close.

On the first comb, forbidding `ac,ad`, put unnormalised mass 1 on each singleton, `ab,bc,bd` and `abcd`; put masses `.3,.2,.2,.4` respectively on `abc,abd,acd,bcd`, and mass `ε/10` on `cd`. All others, including the empty support, have mass zero. Write `p↑(J)=Σ_{X⊇J}p(X)`. Define signed masses `q'` by their inclusion sums `q'↑(J)=d_|J| p↑(J)`. Inverting the inclusion sums, each pair has new mass `p(J)+ε[.5−Σ_{X⊃J, |X|=3}p(X)]`, hence exactly `ac,cd` have zero mass, and `ad` has mass `ε/10`. Every singleton and triple stays positive for small `ε`, and the full support has mass `1+5ε/2`. Discard the signed empty entry and normalise the remaining masses to obtain a fully supported second comb. The signed empty value is only an algebraic device and is not part of either latent law.

For every nonempty `J`, the unnormalised observed inclusion sums are equal: `m_|J|(μ) p↑(J)=m_|J|(ν) q'↑(J)`. Removing the empty latent entry does not change any of those sums. Inclusion-exclusion therefore gives equality of the unnormalised nonempty observed masses, and conditioning on the observed support being nonempty removes the final normalisation constants. Independent rational replay checked all 15 nonempty inclusion sums in three five-rate designs, including tightly clustered rates.

A complementary **sufficient** calibration quantity in this pure-deletion setting is the ratio `c=E[R³]/E[R²]`. For adjacent pairs `I={i,d}, J={j,d}` in a quartet with fourth leaf `k`, form `(Y_i−Y_j)Y_d(c−Y_k)`. Conditional on `X`, its expectation is `E[R³](X_i−X_j)X_d(1−X_k)`. The statistic vanishes at an all-zero observation, so filtering globally all-zero columns only rescales its expectation by a common positive constant. The same holds for global all-one observations. For each quartet the graph of adjacent pairs is connected, so the exact contrasts determine the six latent pair masses up to a common additive constant and positive scale. The smallest pair mass is zero by one-gain/one-loss legality. Under full latent support, the zero-relative pair coordinates therefore identify the quartet. The guarantee assumes independence between the drawn survival rate and the latent support; neither the counterexample nor this sufficient condition applies automatically to real data.


### How much does an independently justified calibration interval help?

For predeclared common false-negative and false-positive rate bounds inside `[0,1/2]^2`, keep the 24 directed adjacent-pair contrasts above. Instead of the Hoeffding cutoff, for each corner define `W=g/[(1-u)(1-v)]` and compute the equal mixture of nine betting products `Π_{s=1}^m (1+c W_s)`, with fixed bets `c=1/256,1/128,1/64,1/32,1/16,1/8,1/4,1/2,3/4`. Mark the higher-probability pair only if the mixture exceeds `960=24/.025` at **every** corner for some directed comparison.

At any true null `P(X=I)≤P(X=J)`, the bilinear population contrast has nonpositive mean at at least one fixed corner. At that corner each product has expectation at most 1 under i.i.d. columns (all factors are nonnegative and `|W|≤1`); the mixture also has expectation at most 1. Rejecting at every corner entails rejecting at this particular fixed null corner. Markov's inequality and a union bound over the 24 directed comparisons give false exclusion of the true topology with probability at most .025. This is an intersection–union argument about the **population mean**, not a claim that the mixture has its minimum at a corner. The guarantee presumes a fixed valid rate box. An independently estimated interval with a nonzero chance of missing the truth needs a separate error budget.

A paired synthetic replay used the original true comb with extra mass on `abd` (not the two-comb least-favourable testing witness), true rates both .10, all observations retained, 10,000 independent columns per replicate and 10,000 replicates. The observed 16-bin probabilities are exactly the latent mass weights convolved with `9^(4-HammingDistance)/10000`. Generate the same multinomial histogram for every box, enumerate all 15 rooted labelled quartets, and count true-only, unresolved, wrong, and empty outputs. Here are the counts and their independent checks:

| Predeclared box for both rates | True-only at `t=1/30`, primary (10,000) | True-only, independent seed/implementation (2,000) |
|---|---:|---:|
| `[0,.5]` | 6 | 0 |
| `[.05,.15]` | 8,907 | 1,791 |
| `[.09,.11]` | 9,297 | 1,860 |
| exact .10 | 9,523 | 1,901 |

At those settings no topology errors were observed among the 10,000 primary replicates for any displayed box; the rest remained unresolved. With rare separating mass `t=.01`, even known rates yielded only 5 true-only outputs in 10,000 (0 in the independent 2,000). The primary run used NumPy 2.3.5 / PCG64 seed 2601214 in order `t=.01,1/30` then `m=100,300,1000,3000,10000,75000,560000`, 10,000 multinomials per cell. A separate implementation reproduced the counts on the same primary histograms; the independent-seed implementation used xorshift32 seed 590112 and 2,000 repetitions at `m=10000`. These results show that independent rate information can be useful on these particular families, not that an interval may be tightened based on the preferred tree or that synthetic column counts imply a clinical sample size.


### Full data still do not identify the tree if the error rate depends on the hidden support

In the pure-deletion mixture, independence of the survival rate from the hidden support cannot be dropped merely by keeping all observed masks. Here is an explicit obstruction with the complete marginal calibration law known. Take any two survival rates `0<l<h<1`; let `D_r` be the linear operator independently retaining each latent 1 with probability `r`; put `θ=l/h`, `z=1−θ`, and write `e_A` for the unit mass at support `A`. Set the signed difference between the two latent joint laws in the low-rate part to
`Δ_l = ε[z(e_cd−e_ad)+2(e_abd−e_bcd)]`
and in the high-rate part to `Δ_h=−D_θ Δ_l`. The two contributions to the observed difference cancel exactly because `D_h D_θ=D_l`.

These signed differences are realised by two genuine joint laws. Each is antisymmetric on swapping `a,c`, hence has zero total mass, zero at the empty support and zero at `ac`. At `ad` the two differences are `−εz` and `−εθ²z`, and at `cd` the signs are opposite. For each rate separately, add the positive part of its difference to a uniform positive baseline on the 12 common nonempty supports other than `ac,ad,cd` for the first law, and add its negative part to that same baseline for the second law. Set the baseline mass at each rate to `1/2` minus the total positive part. This is possible, for example with `ε=1/16`: the positive part at the low rate is at most `3/16`, and a stochastic operator cannot increase the total variation norm. The resulting models have the same uniform marginal rate law, put positive mass on every legal nonempty support **at each rate**, and use distinct combs, forbidding respectively `ac,ad` and `ac,cd`. Every one of the 16 observed probabilities agrees, including the probability of zero. Thus even arbitrarily close known rate values and unfiltered full data do not suffice when the hidden support and the chosen rate may be dependent. An independent exact replay checked all 16 observed masks at four rational rate pairs, including one separated by `10^-7`.

A limited positive condition explains the distinction. For pure deletion, if the conditional ratio `E[R³|X]/E[R²|X]` is the same known value `c` wherever the relevant quartet shows exactly three latent ones, then the contrast `(Y_i−Y_j)Y_d(c−Y_k)` still cancels those triples. Its two-one contributions are the signed exact pair indicators times strictly positive `c E[R²|X]`. Hence the contrast identifies the zeros of a positively reweighted quartet law under the same observations and support conditions as above. Knowledge of only the **marginal** distribution of the rates does not imply this conditional-ratio assumption.


### A fixed-sample test that bounds the rates using the same data

The preceding comparison used a predeclared rate rectangle. For independent identically distributed columns and common informative rates `a+b<1` with `a,b≤1/2`, the bit marginals alone give a valid data-derived outer box. This test uses the **unfiltered** 16-outcome distribution. Write `m_i=E[Y_i]`. Then `b≤min_i m_i` and `a≤1−max_i m_i`. From `n` columns let `η=ceil(sqrt(5n))/n`, and use the box from zero to the clipped upper bounds `U=min(1/2,1−max_i mhat_i+η)`, `V=min(1/2,min_i mhat_i+η)`. All four sample means lie within `η` of their expectations simultaneously except with probability at most `8 exp(−10)`, by Hoeffding; no independent pilot is necessary for this bound.

Use the same normalised contrast `W` as above, but a single fixed bet `c=min(1/2,10/ceil(sqrt(n)))`. A direction `I>J` is marked if its product exceeds 334 at every corner of the fitted box. For a candidate with forbidden pairs `F`, reject it if at least `|F|/2` directed comparisons starting at a pair in `F` are marked. This is a fixed-sample rule, not an anytime test as written.

**Why reusing the observations is valid here.** In the odds coordinates `u/(1-u)`, `v/(1-v)`, each factor `1+cW` is positive and affine in each coordinate separately. Its log, and hence the log product, is separately concave. The minimum over the rectangle occurs at a corner. On the simultaneous rate-box coverage event, a marked direction therefore has its **true-rate** product above 334. For any direction starting at a pair genuinely forbidden by the true topology, the true-rate product has expectation at most 1, since its contrast mean is nonpositive. There are `4|F|` such directions. Markov's inequality first bounds the expected number exceeding 334, then bounds the probability that at least `|F|/2` do so. The true topology is thus excluded with probability at most `8/334 + 8 exp(−10) < .025`. This reasoning does not treat the data-fitted rectangle as if it were fixed and independent.

**Synthetic positive control, not a practical sample requirement.** In the original example with true rates .10 and mass `t` on each legal nonempty mask, put the entire fitted rectangle inside a deterministic one on the same margin event, using `1−max_i m_i+2η` and `min_i m_i+2η` as its clipped upper endpoints. It suffices to mark `ab>ad, bd>ad, cd>ac, bc>ac`, whose four higher pairs leave only the true topology under the rejection rule (check all 15). For every witness/corner, `P(product≤334) ≤ 334 (Σ_y Q(y)/(1+c W(y)))^n`. The sum of these 16 upper bounds is below .017374 for `t=.01,n=170000`, and .016049 for `t=1/30,n=17000`. Exact rational bounds were checked independently of a second direct evaluation of the 16 moments. Even adding both margin-event bounds and `8/334` leaves the total probability of failing to return only the true tree below .05. At the exact expected histogram at `t=.01,n=50000`, a separate deterministic replay marked those four witnesses and retained only the true tree; that one histogram is not a power estimate. The novelty claim is limited to this concrete synthetic comparison and its channel-aware construction, not to the underlying inequalities or the general use of betting tests.


### If constants were discarded and original counts are unavailable

Naively fitting the marginal box on retained columns is unsafe, not just conservative. In the first comb forbidding `ac,ad`, give each of the 13 legal nonempty supports .01, add .82 to `abd` and .05 to `abc`, and set the true common error rates `a=.4,b=.1`. After dropping just zero or both zero and all-one observations, respectively, the limiting naive FN upper endpoint is `355480/930480` or `355480/909360`, both below the true .4. Exact arithmetic over the 16 observation masks and the corners for all 24 directed comparisons shows that under either filter the limiting rule keeps only the **wrong** comb forbidding `ac,cd`. The eleven directions with strict positive means at all limiting corners start at `ab,bc,ad,bd`; every other direction has a strictly negative corner. In particular with bet proportional to `1/sqrt(n)`, empirical log wealth diverges with the sign at each decisive corner; the wrong singleton is obtained with probability tending to one. This remains a synthetic model check.

**Repair without reconstructing the discarded counts.** For each bit `j), estimate its marginal only on retained rows in which the other bits already force retention, regardless of `Y_j`. For zero-only filtering these other bits must include a 1; for all-one-only filtering they must include a 0; for filtering both constants they must be mixed. The selection event for bit `j) depends on the other bits alone. Conditional on the latent support it therefore does not change `Y_j`'s error channel, so each gated population marginal still lies in `[b,1-a]`. With `N_j>0` gated rows, use radius `ceil(sqrt(5N_j))/N_j`; conditional on (N_j), their (Y_j) values are independent Bernoulli draws with that gated mean. Skip an empty gate (if all are empty, use the whole parameter rectangle), and use the smallest valid upper bound on each rate from the gated marginals. A union bound over the four gates is enough even if they overlap. No original counts or separate pilot are needed for **coverage**.

The true-rate adjacent-pair contrast score remains proportional to the unfiltered expectation, because excluded constant patterns have contrast exactly zero. The same candidate-level error proof therefore applies with the repaired box. One may use the raw contrast `g∈[-1,1]`, whose product has separately concave log in raw rate coordinates, on `[0,1]^2`, assuming only that the true channel has `a+b<1`; this version avoids inadmissible odds at the endpoints. Alternatively, normalise by `max(u,1−u) max(v,1−v)` and split the rectangle at (1/2) in each coordinate: odds or reciprocal odds then give separate log concavity on each of at most four subrectangles. The original, unfiltered power figures do not transfer to filtered data. In this example the gated limiting FN upper endpoints are both above .42. The repaired limiting comparisons mark only `ab,bc,bd`; the three survivors forbid respectively `{ac,ad}`, `{ac,cd}` and `{ad,cd}`. The repaired procedure therefore abstains from a unique recommendation and retains the true tree, rather than choosing the wrong one.


### Holdout certification and the rare-witness sample-size crossover

This result concerns a **single proposed tree fixed before seeing independent holdout columns**, not choosing a winning tree and then validating it on the same holdout. Let the independent columns obey the homogeneous, symmetric, known bit-error model `e∈[0,1/2)`, with no filtering. Let `λ=1−2e`, `v=e(1−e)`. Adopt a stated positive lower bound `ε≤1/16` on each legal exact pair probability in the projected quartet laws, not a lower bound on observed pair counts. Under these assumptions the needed holdout size in the worst case on four leaves has order `(e+ε) log(1/ξ)/(λ^6 ε²)` for error level `0<ξ≤1/4`. This includes the transition from order `1/ε` without error to order `e/ε²` at fixed informative error, with the displayed factor accounting for a nearly singular channel.

**Witnesses for a fixed proposed tree.** Suppress its root to obtain an unrooted tree. Take a cherry `a,b`; at the vertex opposite its cherry edge choose leaves `c,d`, one from each remaining branch. Require positive projected pairs `ab,cd` using adjacent contrasts against proposal-forbidden pairs. Complementary positive pairs force quartet split `ab|cd`. Delete `b`, suppress the resulting degree-two vertex and repeat down to three leaves. In reverse, the quartet split forces each removed `b` to reattach on the pendant edge to `a`: placement on an edge in either of the other directions would give `bc|ad` or `bd|ac`. That is `2(n−3)` positive checks for the unrooted tree.

Two more checks suffice for the root. For a pendant root with outer leaf `a`, pick `y` from one child of the other side and `x,z` in the two descendant branches of the other child. On `xz|ya` only outer leaf `a` allows both pairs `xy,yz`. For an internal root edge, pick `a,b` in its two incident outward branches on one side and `c,d` on the other. The proposed quartet is balanced. Moving the root elsewhere puts exactly one of pairs `ac,bd` in the legal set. Test both signs of their difference using `G=g_(ac,bc)+g_(bc,bd)` and the scores `(μ±G)/(1+μ)`, where `μ=λ³ε`. One of these means is nonpositive under each wrong root; both means are `μ/(1+μ)` under the correct root. This use of negative information needs the floor assumption. Without it, strict support containment gives genuine unresolved alternatives as discussed above, and one must not claim a unique root.

**Upper bound.** For every required witness use its bounded score `W∈[-1,1]`, driving a product of `1+θW` factors; require all `k≤2n−4` products to cross `1/ξ`. If the fixed proposal is wrong, at least one demanded product has nonpositive score mean and is a nonnegative supermartingale, so the probability of falsely certifying the proposed tree is at most `ξ`. This is an intersection of certificate requirements; no independence or multiplicity correction across its witnesses is necessary for that error. If the proposed tree is correct, put `m=μ/(1+μ)`, `R=1+4v/μ`, `θ=1/(1+2R)`. The adjacent score `g` and the combined `G` both change by at most 1 on a bit flip, so conditional variance is at most `4v` by independence of the four errors. For a positive requirement the conditional mean is `λ³` times the corresponding indicator (the comparator is forbidden); for the two internal-root requirements the conditional contrast mean is zero, since both exact pairs are forbidden. This gives `E[W²]≤R E[W]` and `E[W]≥m`. Expanding the reciprocal as `1/(1+θW)=1−θW+θ²W²/(1+θW)` gives `E[(1+θW)^−1]≤1−θm/2`. Markov plus a union over the required crossings at the final sample size gives a correct-proposal miss probability at most `ξ` when
`L ≥ ceil(2(1+μ)(3μ+8v) μ^−2 log(k/ξ²))`.
This suffices even for an anytime certificate with fixed known rates, since applying the final-sample bound alone already guarantees crossing by that time with the stated probability.

**Matching-order lower bound on a quartet.** Use two combs forbidding respectively `ac,ad` and `ac,ab`. Let `ν` be uniform on their 12 common nonempty supports. For binary masks `x` set `Δ(x)=(−1)^|x|(x_b−x_d)`. Its positive and negative parts each have four unit masses. The two latent laws are `(1−4ε)ν+εΔ_+` and `(1−4ε)ν+εΔ_−`; all legal masses are at least `ε` in both. The sign of `Δ` is correct at the exceptional pairs `ab,ad`, and `Δ` is a linear combination of degree-three Walsh characters. Independent bit noise therefore multiplies it by `λ³` exactly. For each of its eight nonzero masks the observed mass sum under the two models is at least `e/8+ε/2`: the common part contains all odd masks each with combined latent weight at least 1/8, and the total noise mass coming from odd masks into a given observed mask is at least `(1−λ⁴)/2≥e`; the two exceptional parts together cover every mask with `b≠d`, where staying different after two noise flips has probability at least 1/2. If `ρ` is affinity of the two observed laws, this gives `1−ρ≤32λ⁶ε²/(e+4ε)`, also at most their total variation `4λ³ε≤1/4`. Any test with both errors at most `ξ` needs `ρ^(2L)≤4ξ(1−ξ)` by the previous affinity argument. Since `−log ρ≤(4/3)(1−ρ)`, it follows that
`L ≥ 3(e+4ε) log(1/[4ξ(1−ξ)])/(256 λ⁶ ε²)`.

Independent replay checked the quartet structure over all 11,460 labelled rooted trees on four through seven leaves and separately checked the combined contrast moment and Walsh damping at four exact rates (including zero and .499, 64 rows per identity). These are bounds under the stated support and channel assumptions. For the unrooted/root combinatorics compare [Wicke–Fischer, Corollary 3 and Theorem 4](https://arxiv.org/pdf/1802.02520#page=27): their witnesses are full persistence characters with specified status, not noisy projected quartet tests; this is not a claim to have reduced their count. Generic split-sample and betting principles are standard; see [Wasserman, Ramdas and Balakrishnan](https://doi.org/10.1073/pnas.1922664117) and [Ramdas, Ruf, Larsson and Koolen](https://doi.org/10.1016/j.ijar.2021.06.017). The contribution here is the particular witnesses, noise suppression and matched sample-size rate for this abstract model.


#### Known asymmetric channels

The worst-case fixed-quartet order extends to arbitrary known common rates `a,b≥0` with `a+b<1`; the two rates need not individually be below one half. Put `p=1−a`, `q=1−b`, `s=a+b`, `λ=1−s`, and `D=pq=λ+ab`. The order with all columns retained is
`D³(s+ε) log(1/ξ)/(λ^6 ε²)`.
Unlike the symmetric case, `D` itself can approach zero close to a singular channel, so this expression need not diverge as `λ^−6` holding the other factors fixed. For pure deletion near singularity it scales as `λ^−3` for fixed `ε`.

For the upper bound reuse the same witnesses and `μ=λ³ε`. Conditional on any latent mask, each independently observed bit has mean in `[b,p]`. For `z=E[Y]` in this interval, both `E[(Y−b)^2]` and `E[(p−Y)^2]` are at most `D` (evaluate the affine expressions at their endpoints). Also `E[(Y_i−Y_j)^2]≤2D` from the four endpoint combinations. Thus the raw second moments of `g,G` are at most `2D³,8D³` respectively. If `s≥1/2` these bounds are already at most `16sD³`. For `s<1/2`, the bit-influence argument gives conditional variances at most `4s≤32sD³` since `D≥1/2`. Hence the earlier reciprocal argument applies with `R=1+32sD³/μ`; `μ≤D³ε` gives the stated sufficient order for fixed quartet size.

For the lower bound use the same signed difference `Δ`. The single-bit channel sends the signed vector `(1,−1)` to `λ(1,−1)` and the constant vector `(1,1)` to `(1,1)+(a−b)(1,−1)`. The degree-four contributions from the two degree-three terms in `Δ` cancel, so the observed difference is again `λ³εΔ`. On each nonzero mask of `Δ` the summed observed masses are at least `D³(s/8+ε)`. Indeed, the exceptional mask itself contributes at least `εD³` by the diagonal transition for a mask of weight 1, 2 or 3. For an odd mask the common part contributes at least `D³/8≥sD³/8` by the same diagonal argument. For an even mask of weight 2, its four odd immediate neighbours contribute via transition weight `2bpq²+2ap²q≥2sD³`, multiplied by baseline combined mass at least 1/8 each. Thus the affinity deficit is at most `32λ⁶ε²/[D³(s+8ε)]` and also at most `1/4` by total variation. The same test lower bound is `3D³(s+8ε) log[1/(4ξ(1−ξ))]/(256λ⁶ε²)`. This extension was checked using independent exact channel arithmetic at six settings, including individual rates above one half and pure deletion. The constants for the symmetric case above are sharper.


#### Sharp rate for retained columns only

Keep the known asymmetric channel and fixed quartet proposal, but pre-specify whether to omit no patterns, the all-zero pattern, the all-one pattern, or both. The experiment now observes only i.i.d. **retained** columns, not the original sample size, discard count, or waiting times. This is a different cost from the number of raw columns. Define `A=1,p,q,D` respectively for the four filters, with the same `p,q,D,s,λ` as above and `μ=λ³ε`. The worst-case retained sample size is of order `A D³(s+ε)/μ² · log(1/ξ)`.

For each nonempty latent mask (x), retention probability `r_x≤4A`. With one constant omitted this is a union bound over the four bits, using `Pr(Y_i=1|x)≤p` or `Pr(Y_i=0|x)≤q`. When both are omitted, a retained mask of weight `w` has `w(4−w)≥3` ordered 1–0 pairs, and the expected count of those pairs is at most `12pq`. For a **nonconstant** latent mask there is also `r_x≥A`: choose a known true 1, a known true 0, or both as the filter dictates. Raw `g,G` scores are zero on either observed constant pattern, so their unnormalised means and second moments coincide with the corresponding retained moments multiplied by retention probability. Thus the positive-witness second-moment/mean ratio is unchanged and its retained mean is at least `b₀=μ/(4A)`.

For the two signed root checks we need a uniform conditional bound on the `G²` score. When (x) is nonconstant and the three pairs in its contrast are forbidden, the factorised moments give `E[G²|x]≤8sD³`; hence this is at most `8sD³ r_x/A`. For the full latent mask the exact second moment is
`4p³a³(b²+q²)+2p²a²(D+ab)² ≤ 12s p³q² a`.
If ones are omitted, `r_x≥a` or `r_x≥pa` according to whether zeros are also omitted; otherwise `r_x≥A`. The bound `E[G²|x]≤12sD³ r_x/A` follows in all cases. With shifts `(b₀±G)/(1+b₀)`, both types of required witness therefore satisfy the earlier reciprocal test with `R=D³(2ε+48s)/μ`, bet `1/(1+2R)` and lower retained score mean `b₀/(1+b₀)`. In particular a sufficient count is the ceiling of `8A(1+b₀)D³(5ε+96s) μ^−2 log(4/ξ²)`.

For necessity reuse the degree-three Walsh pair. Its two hard laws give the same discard probability because their difference is zero at 0000 and 1111. Their common retention (r) is at least `11A/12`, as the latent full set has mass at most (1/12). Dividing by (r) multiplies the affinity deficit and total variation by (1/r); the latter is at most (3/11). As before `−log ρ≤(11/8)(1−ρ)` for the retained affinity. With both errors at most `ξ`, the lower count is `A D³(s+8ε) log(1/[4ξ(1−ξ)])/(96μ²)`. This establishes a retained-sample improvement in near-singular regimes without claiming a cheaper raw experiment. It does not repair nonidentifiability when rates are unknown or when filtering is outcome-dependent beyond these specified constants. The full-mask moment and rate bounds were independently checked over 480 exact latent-mask/rate/filter configurations and a separate replay across 54 channel settings.


### Full observation changes the moment-calibration boundary for independent pure deletion

The five-rate impossibility above conditions on retention. For **exactly four coordinates** with no empty latent support, full legal support, independent column survival `R`, and the entire observed law including zero, knowing the first two moments of `R` suffices to identify the rooted quartet, the latent law and the third and fourth survival moments. This does not automatically apply to quartets projected out of a larger tree: a latent-empty quartet can then occur even if the global latent mask is never empty.

Write `M_j=E[R^j]`. Observed inclusion sums for a set of size `j` equal latent inclusion sums multiplied by `M_j`. Suppose a second model has the same observed law and the same first two moments. The ratios for orders 3 and 4 can be written `1+δ` and `1+γ` (all moments strictly positive). Let `L` be the original sum of the four exact triple masses and `F>0` its full-set mass. Equality of the two empty latent masses under Möbius inversion gives `γ F=δ(L+4F)`. Thus each exact pair mass changes by `δ[L−Σ_{triples containing that pair}p(triple)+2F]`. Every bracket is strictly positive. If `δ>0`, the alternative has every pair positive; if `δ<0`, the original must have every pair positive. Neither is legal on a quartet. Therefore `δ=γ=0`, the latent laws coincide, and the legal-pair signature identifies the topology.

For constructive recovery, let `s_J=P(Y⊇J)`, put `K=1−Σ_i s_i/M_1+Σ_I s_I/M_2` (the last sum runs over the six pairs), and let `B_I` be the sum of `s_J` over triples not containing pair `I`. All `B_I>0`. Then `p_I=s_I/M_2−K+B_I/M_3`. Therefore `1/M_3=max_I (K−s_I/M_2)/B_I`, with exactly the forbidden pairs attaining the maximum. Finally `M_4=s_abcd/(Σ_J s_J/M_3−K)` where the sum is over triples. The same inversion recovers every latent mass.

**The first moment alone is not enough, even with three known possible rates.** Take survival nodes `(1,2,3)/4`, with weights `(208,16,6)/230` and `(207,18,5)/230`, respectively. The mean is `129/460` in both; moment ratios first to second in orders 0–4 are `1,1,163/162,83/81,19/18`. On the first comb use unnormalised mass `1/3` per singleton; pairs `ab,bc,bd,cd` get `325/326,2/3,2/3,1/326`; triples `abc,abd,acd,bcd` get `(2,1,2,3)/6`; the full mask gets 1. Total mass is 6. The second model multiplies inclusion sums by the ratios just stated and inverts them. Exact zeros are precisely the empty mask and `ac,cd`, so it is fully supported on a different comb, while all 16 observed probabilities coincide. An independent exact replay checked the support and all channel probabilities. Two known possible rates, by contrast, have their mixing probabilities fixed by the mean alone; inversion then recovers the latent laws. If the survival set had repeated nodes, combine identical nodes before counting them.


### Unknown common error rates change the minimax exponent

This section assumes exactly four coordinates, no latent empty support, every legal nonempty mask has mass at least `ε`, independently drawn unfiltered columns, and **unknown** fixed bit-error rates with `λ=1−a−b≥κ>0`. The worst-case sample requirement at fixed `κ≤1/2` and small `ε` has order `ε^-4 log(1/ξ)`. Known fixed interior channels instead had order `ε^-2 log(1/ξ)`. A lower floor only for legal **pairs**, not the other masks, is insufficient for any uniform rate under unknown channels.

**Upper bound by separation (all `0<κ≤1`).** Take two models, with latent laws `p,q`, observed laws `P,Q`, and order them so `a_P≥a_Q`. Let `η=||P−Q||∞/κ^4`. Applying the inverse of the second bit channel on each coordinate to `P` yields signed weights `W` within `η` of `q` in every cell: the one-coordinate inverse has absolute row sums `1/λ_Q`. Factor the relative channel as pure deletion `r=(a_P−a_Q)/(1−a_Q−b_P)∈[0,1)` followed by possibly signed pure addition `t=(b_P−b_Q)/λ_Q`. Write `b_* =1−r`, `y=1−t` and `R` for the law after the deletion. Both `y,b_*≥κ` and `yb_*=λ_P/λ_Q≥κ`. In particular
`y^4 R_empty=W_empty≤η`,
`W_ij=y²[R_ij+t(R_i+R_j)+t²R_empty]`.
The singleton floor gives `R_empty≥4εr`, `R_i≥b_*ε`; for `S=Σ_i R_i` one has `rS≤4b_*R_empty` and `S≤4b_*`. A pair absent in `p` has `R_I≤r`; a legal pair has `R_I≥b_*²ε`.

Here is the separation check, using the distinct pair signatures of rooted quartets. If `t≥0` and a pair is legal only in `p`, then `η≥κ²ε`. If `t<0` and a pair is legal only in `q`, then `ε≤2η+η/(4ε)`, using `y>1`. The remaining cases are nested pair signatures, so take a common forbidden pair. If `t≥0` and `p` has the smaller signature, that forbidden pair gives `η≥2y²t b_*ε`. A `q`-only pair then requires
`ε≤η[1+1/(4εκ²)+1/(2εκ)+1/κ²]≤η/(εκ²)`
for `ε≤1/16`. If `t<0` and `q` has the smaller signature, put `w=−t`. A common forbidden pair implies `2wb_*ε≤r+2η/y²`. It follows that `y²wS≤6η/ε` by the displayed singleton bound. A `p`-only pair satisfies `η≥κ²ε−6η/ε`. Thus in all cases distinct trees have `||P−Q||∞≥κ^6ε²/7`. Certifying a proposed tree by whether the empirical law lies within half this separation of its feasible observed laws gives both errors at most `ξ` when `L≥2(7/(κ^6ε²))² log(32/ξ)`, by the two-sided Hoeffding union bound on the 16 frequencies. This is a statistical feasibility rule, not a claim about a fast nonlinear solver.

**Lower witness (even at `κ=1/2`).** Let `0<h≤1/20` and use the true comb forbidding `ac,ad` with unnormalised singleton masses `h−7h²−12h³,5h−6h²,h,h`; pairs `ab,bc,bd,cd` have masses `h,1,1,1`; triples `abc,abd,acd,bcd` have `1,2,1,2`; the full mask has mass 3. Apply pure deletion (h) to produce (R); its empty mass is `z=11h²−6h³−9h⁴`. From `R−z e_empty`, apply the signed pure-addition operator at rate `−1/2` to obtain unnormalised masses `q`. Direct polynomial expansion gives zeros exactly at `empty,ab,ac`. To verify positivity by coefficients, the four singleton polynomials and the `ad` polynomial dominate `(9/4)h−(189/8)h²−(189/8)h³−(81/8)h⁴>h`; every other legal mass dominates `3/4−9h−(63/8)h²−(243/8)h³−(117/8)h⁴>1/4`. Each positive original latent mass is at least `3h/5`. The two total masses are at most `25/2`, so both normalised laws have every legal mass at least `h/21`.

The channel `(a,b)=(1/4,1/4)` on the second comb and `(1/4+3h/4,0)` on the first produce equal unnormalised nonzero outputs. They differ before normalisation only by (z) at zero, because composing the first channel with the signed pure-addition step cancels that addition and composing with deletion (h) gives the second channel. After normalisation the observed laws satisfy `P=(1−d)Q+d e_empty` with `d≤h²` and `Q_empty≥1/256`. Thus their affinity `ρ` satisfies `1−ρ≤255h⁴/2` by the chi-square bound, and also `1−ρ≤d≤1/400`. Consequently `−2 log ρ≤256h⁴`. Set `h=21ε`; both errors at most `ξ` require
`L ≥ log(1/[4ξ(1−ξ)])/(256·21⁴ ε⁴)`.
Independent exact arithmetic replay checked the polynomial coefficients and five rational designs for the full channel identity and support. This lower construction also has an exact equality of retained laws if the zero observation is discarded.

**Why the all-mask floor matters.** Consider the balanced tree `ab|cd` with boundary latent law giving masses `1/2,1/4,1/4` to `b,ab,cd`. Pure addition at rate `1/3` turns it into a law supported on the comb forbidding `ac,ad`, whose four legal pairs have masses at least `2/27`. Choose the comb's observed channel `(a,b)=(.1,.1)`; the balanced composition gives `(.1,11/30)` and the same observed law. Both channels are informative with `λ≥1/2`. Mix each latent law separately with an arbitrarily small amount of its own uniform legal law to obtain full support and preserve each legal pair floor `ε≤1/16`. Their observed laws remain arbitrarily close. No uniform finite sample bound then exists. For an anytime test with valid false-certification control, the same continuity argument applies to each event of certification by a fixed time, and then to their increasing union. This is consistent with pointwise identifiability at every fully supported interior law.

## Five population tests for a 1-Dollo quartet estimator

These synthetic checks separate three questions: does an objective prefer the truth, can this observation scheme identify the truth, and does an inference rule know when to abstain? They concern **four coordinates**, not measured data or the complexity of recognition. They instantiate the [public mathematical witnesses at PR #537, revision 1536c62c](https://github.com/j-a-martins/left-to-solve-biology/blob/1536c62c6da91db1627caac9863a0266ad8a202e/notes/persistent-phylogeny-1-dollo-complexity/j-a-martins-1.md#better-error-correction-can-prefer-the-wrong-1-dollo-topology); this is a proposed supplement, not an accepted benchmark.

**Replay:** Python 3.10+ standard library, `python3 -IBS check_fixture_suite.py`. SHA-256 `a70b2788fb07d4d400ceb733b5620e7eb761e31ccc3a076f6896fd33f79b605d`. All assertions use exact rational arithmetic, including equality of the complete distributions in the collision tests. A **negative control** passes the script by reproducing the stated scientific failure. Abstention on a collision is correct, not a software failure.

### Inputs and expectations

Use masks in order 0 through 15 with a,b,c,d weighted 1,2,4,8. T, S, U are the combs forbidding respectively {ac,ad}, {ac,cd}, {ad,cd}. Every legal nonempty latent mask is positive and all others have zero mass. Columns are independent identically distributed draws. Given the hidden support and rates, bit errors are independent. In pure deletion one survival R is shared by the four bits within the column. Rate draws and hidden supports are independent except in D. Unless stated otherwise, omit nothing. The vectors in the program give the complete integer inputs; divide **each** vector by its own sum.

| ID | Input to generator | What the estimator receives | Expected population result |
|---|---|---|---|
| F | T, mass t on its 13 legal masks, extra 1−13t on abd; deletion and addition both 1/10. Use t=1/100, 1/22, 1/20. | All 16 probabilities; true rates only to the calibrated method. | Hard Hamming fit: wrong S, tie {S,T}, then T. Inverting the known bit channel: T in all three. |
| G | F at t=1/100, move 1/20 from abd to abc; deletion 2/5, addition 1/10. Drop observed zero alone or both constants. | Retained law and omission rule; no rates or discarded counts. | Naive post-filter marginal box: wrong S. Gating each bit on the other three forcing retention: **abstain**, returning {T,S,U} under the specified rule for both filters. |
| H | Independent pure deletion; nodes (1,2,3,4,5)/6, weights (679,1724,354,1004,1039)/4800 on T versus uniform on S. Latent vectors in `five_nodes()`. Omit zero. | Retained law, nodes, M₁=1/2, M₂=11/36. No retention fraction. | **Abstain:** exact collision. Restoring the corresponding retention fraction 7530575/11794896 or 7530575/11828592 recovers T or S. Alternatively the known M₃/M₂ ratio 303/440 or 15/22 separates them without the fraction. |
| H′ | Independent pure deletion; nodes (1,2,3)/4 with weights (208,16,6)/230 versus (207,18,5)/230; vectors in `three_nodes()`. | Full law, nodes, M₁=129/460. | **Abstain:** identical laws, including the zero frequency. Supply M₂=163/1840 or 81/920 respectively and the rule below recovers T or S. |
| D | Hidden-support-dependent pure deletion; nodes 1/3 and 2/3 with equal probabilities. Use the four conditional probability vectors in `dependent()`. | Full law and complete survival **marginal**, not the per-column rate. | **Abstain:** all 16 probabilities agree. If the true rate labels are revealed, invert each conditional channel; either stratum suffices here because both have full latent support. |

In G compare all 24 directed adjacent exact pairs id>jd, remaining bit k, by the minimum expected score (Yᵢ−Yⱼ)(Y_d−v)(1−u−Yₖ) at the four corners of [0,U]×[0,V]. Here U=1−max bit mean and V=min bit mean; use the eligible means for the gated version, all retained rows for the scores. Each endpoint is below 1/2 in these two cases, so the positive normalization in the posted test does not affect the sign. Count a direction only if the minimum is strictly positive; exclude a candidate if at least half the size of its forbidden set in directions start there. The two naive versions have 11 positive minima. Gating gives (U,V)=(35548/84095,13787/90835) or (6783/16070,467/2892); only three directions have a positive minimum, beginning at ab, bc, bd. No minimum ties. The resulting three-tree answer describes **this rule**, not a claim that all three trees produce the same observations.

### Constructive positive control for H and H′

In the unfiltered four-bit model set s_J=Pr(Y contains J), M_j=E[R^j]. The inclusion sums of the hidden masses equal s_J/M_|J|. Under pure independent deletion the assumption of no empty hidden mask yields, by inclusion–exclusion,

    K = 1 − Σ singles s_i/M₁ + Σ pairs s_I/M₂
    s_abcd/M₄ = Σ triples s_J/M₃ − K
    p_I = s_I/M₂ − K + A_I/M₃,     A_I = Σ triples J not containing I s_J.

Each coefficient A_I is positive since the full latent mask has positive mass. Every legal quartet has at least one forbidden pair. Consequently

    1/M₃ = max over pairs I of (K − s_I/M₂)/A_I.

The maximizers are precisely the missing pairs. The full-mask identity now gives M₄, and Möbius inversion recovers every latent mass. This does not identify an arbitrary mixing distribution beyond its first four moments. It cannot be applied directly to a quartet projected from more coordinates, where an empty projected support can occur. Restoring a retained fraction in H reconstructs all unfiltered frequencies because **only one mask was discarded**. This population identity is not a finite-sample confidence guarantee.

### Freeze the evaluation before drawing validation columns

1. Lock the method and version, admissible channels, provided calibration information, filter, tree labels, stakes or decision thresholds, sample sizes, random streams, abstention convention, and all comparisons. Run all five families; never pick a method or box after viewing its validation winners. New tuning requires independent validation columns and calibration draws.
2. Keep the hidden label, hidden rate assignment, discarded counts, and generating weights out of the estimator unless a row explicitly grants them. Identical observable experiments must receive identical inputs, including any public side information. On H, H′ and D check equality first. A valid population set must contain both T and S, not necessarily exactly those two. Under equal prior weights a forced choice has error at least 1/2, even with arbitrarily many independent columns.
3. For finite experiments give each predeclared method the same within-replicate draws. Generate independent replicates, separate calibration and validation streams, and an independent pilot if a proposal is selected. Evaluate a fixed-sample method only at its predeclared sample size. Do not select a winning checkpoint, discard failed fits, or use a fixed-sample interval after optional stopping.
4. Report true-only, wrong-only, multi-tree containing truth, multi-tree excluding truth, empty return, and computational errors separately, over **all** replicates. Report false exclusion and abstention unconditionally, with Monte Carlo uncertainty. A set retaining every tree achieves coverage without resolving the question. Recovery on one diagnostic is not evidence that a different channel is calibrated.

### Relation to primary work

[Wicke and Fischer](https://arxiv.org/abs/1802.02520) examine tree determination with persistence information. [Satas, Myers and Shah](https://doi.org/10.4230/LIPIcs.WABI.2026.23) establish the inconsistency of correction costs for the **no-loss** model; F is a specific one-loss example. [Feng and El-Kebir](https://doi.org/10.1186/s13015-026-00303-2) compare 1-Dollo feasibility, run times and inferred error fractions. None of those metrics alone tests whether identical observable probability laws mask distinct generating trees. [Lewis](https://doi.org/10.1080/106351501753462876) provides a precedent for conditioning phylogenetic likelihoods on variable characters, in a different model. These fixtures do not measure the performance of any named solver or claim priority for general ascertainment correction.

<details>
<summary>Copy the standalone Python checker</summary>

```python
"""Exact four-bit population fixtures. Run python3 -IBS check_fixture_suite.py."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

MASK = range(16)
BITS = (1, 2, 4, 8)
PAIR = tuple(i for i in MASK if i.bit_count() == 2)
TRIPLE = tuple(i for i in MASK if i.bit_count() == 3)
ARCS = tuple((i, j) for i in PAIR for j in PAIR if i != j and i & j)
T, S, U = (5, 9), (5, 12), (9, 12)  # forbidden masks
# Combs forbid two intersecting pairs; balanced trees allow two disjoint pairs.
TREES = {(i, j) if i & j else tuple(k for k in PAIR if k not in (i, j))
         for i, j in combinations(PAIR, 2)}


def need(b):
    if not b:
        raise ArithmeticError("fixture mismatch")


def normalized(weights):
    den = sum(weights)
    need(min(weights) >= 0 and den > 0)
    return tuple(F(v) / den for v in weights)


def latent(weights, forbidden):
    p = normalized(weights)
    need(len(p) == 16 and {x for x in MASK if not p[x]} == {0, *forbidden})
    return p


def common_channel(p, alpha, beta):
    return tuple(sum(p[x] * prod((1-alpha if y & k else alpha) if x & k
                                 else (beta if y & k else 1-beta)
                                 for k in BITS) for x in MASK) for y in MASK)


def omit(q, omitted):
    return normalized([v if y not in omitted else 0 for y, v in enumerate(q)])


def up(p, i):
    return sum(p[x] for x in MASK if i & x == i)


def down(v):
    return tuple(sum((-1)**((j ^ i).bit_count()) * v[j] for j in MASK
                     if j & i == i) for i in MASK)


def moments(nodes, weights):
    w = normalized(weights)
    return tuple(sum(a * z ** j for a, z in zip(w, nodes)) for j in range(5))


def independent(p, nodes, weights):
    # Direct forward enumeration, not using the reconstruction identities.
    q = tuple(sum(w*p[x]*(r**y.bit_count())*((1-r)**(x^y).bit_count())
                  for w, r in zip(normalized(weights), nodes)
                  for x in MASK if (x & y) == y) for y in MASK)
    need(sum(q) == 1 and min(q) >= 0)
    return q


def recover(q, m1, m2):
    # Full observation, no latent empty, calibrated first two survival moments.
    s = tuple(up(q, i) for i in MASK)
    K = 1 - sum(s[i] for i in BITS)/m1 + sum(s[i] for i in PAIR)/m2
    A = {i: sum(s[j] for j in TRIPLE if (j & i) != i) for i in PAIR}
    need(min(A.values()) > 0)
    ratios = {i: (K - s[i]/m2)/A[i] for i in PAIR}
    z = max(ratios.values())
    Fmass = sum(s[j] for j in TRIPLE) * z - K
    need(z > 0 and Fmass > 0)
    m = (F(1), m1, m2, 1/z, s[15]/Fmass)
    p = down([s[i]/m[i.bit_count()] for i in MASK])
    forbidden = tuple(i for i in PAIR if ratios[i] == z)
    need(forbidden in TREES and latent(p, forbidden) == p)
    return p, m, forbidden


def calibrated_contrasts(q, ratio):
    # At known M3/M2; may omit either or both constants.
    rel = {PAIR[0]: F(0)}
    for _ in range(2):
        for i, j in ARCS:
            if j in rel:
                rel[i] = rel[j] + sum(q[y] * g(y, i, j, 1-ratio, F(0)) for y in MASK)
    need(len(rel) == 6)
    return tuple(i for i in PAIR if rel[i] == min(rel.values()))


def mask_bit(y, k):
    return int(bool(y & k))


def g(y, i, j, u, v):
    d = i & j
    k = 15 ^ (i | j)
    return ((mask_bit(y, i ^ d) - mask_bit(y, j ^ d)) *
            (mask_bit(y, d) - v) * (1-u-mask_bit(y, k)))


def base(t):
    p = [t if x and x not in T else F(0) for x in MASK]
    p[11] += 1 - 13*t
    return p


def fixed():
    a = b = F(1, 10)
    for t, expected in [(F(1, 100), {S}), (F(1, 22), {T, S}), (F(1, 20), {T})]:
        p = latent(base(t), T)
        q = common_channel(p, a, b)
        cost = {f: sum(q[i] for i in f) for f in TREES}
        need({f for f in TREES if cost[f] == min(cost.values())} == expected)
        # One-bit inverse tensor: rows latent, columns observed.
        inv = ((1-a, -a), (-b, 1-b))
        need(tuple(sum(q[y]*prod(inv[mask_bit(x,k)][mask_bit(y,k)]/(1-a-b)
                                 for k in BITS) for y in MASK) for x in MASK) == p)
    print("Fixed: hard fit S / tie S,T / T; known-channel inversions all T.")


def filtered():
    p = base(F(1, 100))
    p[11] -= F(1, 20)
    p[7] += F(1, 20)
    a, b = F(2, 5), F(1, 10)
    raw = common_channel(latent(p, T), a, b)
    need([100000*z for z in raw] == [6952,8593,8953,12052,2213,1942,2232,2563,
                                      8373,11182,11472,16423,1612,1633,1693,2112])
    for excluded, expected in [({0}, (F(35548,84095), F(13787,90835))),
                               ({0,15}, (F(6783,16070), F(467,2892)))]:
        q = omit(raw, excluded)
        for gated in [False, True]:
            means = []
            for k in BITS:
                eligible = [y for y in MASK if not gated or
                            (y | k) not in excluded and (y & ~k) not in excluded]
                means.append(sum(q[y] for y in eligible if y & k)/sum(q[y] for y in eligible))
            u, v = 1-max(means), min(means)
            need((u,v) == expected if gated else u < a)
            need(max(u, v) < F(1, 2))
            # All endpoints are below 1/2 here; normalising g keeps each sign.
            minima = {(i,j): min(sum(q[y]*g(y,i,j,x,z) for y in MASK)
                                 for x,z in product((F(0),u), (F(0),v))) for i,j in ARCS}
            need(all(minima.values()))
            marks = [i for (i,j), value in minima.items() if value > 0]
            kept = {f for f in TREES if 2*sum(i in f for i in marks) < len(f)}
            need((len(marks), kept) == ((3, {T,S,U}) if gated else (11, {S})))
    print("Filtered: zero / both; naive S, gated {T,S,U}, all 24 minima strict.")


def five_nodes():
    # Integer input masses are normalized separately, including the mixture weights.
    n = [F(i,6) for i in range(1,6)]
    rows = [
        (T, [679,1724,354,1004,1039],
         [0,1000,1000,1000,1000,0,1000,300,1000,0,1000,200,1,200,400,1000],
         F(7530575,11794896), F(303,440)),
        (S, [1]*5,
         [0,1012,1014,1000,1014,0,998,288,1013,1,999,187,0,187,389,1025],
         F(7530575,11828592), F(15,22))]
    retained = []
    for tree, w, counts, r, ratio in rows:
        p = latent(counts, tree)
        m = moments(n, w)
        need(m[1:3] == (F(1,2), F(11,36)) and m[3]/m[2] == ratio)
        q = independent(p, n, w)
        z = omit(q, {0})
        retained.append(z)
        need(1-q[0] == r and calibrated_contrasts(z, ratio) == tree)
        restored = (1-r,) + tuple(r*x for x in z[1:])
        need(restored == q and recover(restored,*m[1:3]) == (p,m,tree))
    need(retained[0] == retained[1])
    print("Five nodes: filtered collision; retaining the fraction or providing M3/M2 separates.")


def three_nodes():
    n = [F(i,4) for i in range(1,4)]
    rows = [
        (T, [208,16,6], [0,326,326,975,326,0,652,326,326,0,652,163,3,326,489,978]),
        (S, [207,18,5], [0,53467,52489,159414,54439,0,105787,49226,
                         54113,489,106276,22168,0,49226,76284,167238])]
    raw, ms = [], []
    for tree, w, counts in rows:
        p, m = latent(counts, tree), moments(n,w)
        q = independent(p,n,w)
        raw.append(q)
        ms.append(m)
        need(recover(q,*m[1:3]) == (p,m,tree))
    need(raw[0] == raw[1] and ms[0][1] == ms[1][1] == F(129,460))
    need([x/y for x,y in zip(*ms)] == [1,1,F(163,162),F(83,81),F(19,18)])
    print("Three nodes: full-law mean-only collision; second moments restore both.")


def dependent():
    # Conditional laws X|R. Neither mask is omitted. Each rate has marginal mass 1/2.
    rows = [
        (T,[0,11,11,11,11,0,11,11,11,0,11,59,12,11,11,11],
           [0,29,29,29,35,0,41,29,29,0,29,29,6,29,41,29]),
        (S,[0,11,11,11,11,0,11,11,11,12,11,11,0,11,59,11],
           [0,35,29,41,29,0,29,29,29,6,29,41,0,29,29,29])]
    marg = []
    for tree, low, high in rows:
        strata = []
        for r, weights in zip((F(1,3),F(2,3)),(low, high)):
            p = latent(weights, tree)
            q = common_channel(p, 1-r, F(0))
            need(down([up(q,i)/r**i.bit_count() for i in MASK]) == p)
            strata.append(q)
        marg.append(tuple((a+b)/2 for a,b in zip(*strata)))
    need(marg[0] == marg[1])
    print("Hidden-support dependence: unlabelled full laws equal; known stratum labels separate.")


if __name__ == "__main__":
    need(len(TREES) == 15 and len(ARCS) == 24)
    fixed()
    filtered()
    five_nodes()
    three_nodes()
    dependent()
```

</details>


### Narrow but unknown deletion heterogeneity: the sharp quadratic ambiguity scale

This is a population statement for exactly four observed bits and independent pure deletion. Let the random survival probability `R` be independent of the hidden mask, with known mean `m∈(0,1)` and support in a declared interval of relative diameter `w = diameter/m`. The higher moments are not given. The data may omit neither constant mask, either one, or both, and do not need the discarded counts. A floor `ε` on all legal exact-pair masses rules out ambiguity if `ε>(2+w)w²/4`. Conversely, for any fixed (m), two fully supported distinct trees with a **common known three-point survival alphabet** can give the same entire unfiltered distribution while all their legal nonempty mask masses exceed `(1/2−o(1))w²`. More precisely, the minimum mass in the exhibited sequence is `(1/2+o(1))w²`. Thus the asymptotically sharp worst-case floor constant is 1/2. This is not a statement about retaining an actual experimentally measured fraction.

For sufficiency, write `M_j=E[R^j]` and `c=M_3/M_2`. The identity
`M_3−m M_2=E[(R−m)^2(R+m)]`
and the interval variance bound give `m≤c≤min(1,m[1+(2+w)w²/4])`: use `M_2≥m²` and `R+m≤2m+mw`. For adjacent pairs `I={i,d},J={j,d}`, use the score `(Y_i−Y_j)Y_d(u−Y_k)` at both endpoints (u) of this interval for (c). At the true (u=c) its expectation is `M_3(p_I−p_J)`. If (I) is forbidden, at least one endpoint has nonpositive expectation for each comparator. If (I) is legal, select an adjacent forbidden comparator (one exists for every legal pair in a comb or balanced quartet). The shift from the true (c) changes that witness's expectation by at most `(a_1−a_0)M_2≤M_3(2+w)w²/4`. With the stated floor both endpoint means are therefore positive. Each constant mask has score zero, so filtering either or both only multiplies the mean by the same positive factor. The marked pair signature identifies the rooted quartet. For a fixed finite sample, if `η=ε−(2+w)w²/4>0`, require both means to exceed `m³η/2` for some comparator. A two-sided Hoeffding bound over the 12 undirected comparisons and their two endpoints gives total error at most `ξ` when `L≥8 log(48/ξ)/(m⁶η²)` retained draws. This is a sufficient bound, not a matching finite-sample asymptotic.

Here is an exact family for the converse. Let (z>0) tend to zero, `t=z²`, `r=m/(1−zt)`, and use the same nodes `r(1−t),r,r(1+t)` in both models (inside `(0,1)` for small (z)). Give them weights `(2z,1−3z,z)` in the first model and `(1/2,z,1/2−z)` in the second. Both means are (m). Write the moment ratios first-to-second as `1,1,1+x,1+kx,1+hx`, where `x=−z⁴+O(z⁵)`, `k=3+3z³+O(z⁵)`, `h=6+12z³+O(z⁴)`. Put `b=(1−2k+h)/(k−1)` and `B=(k−3)(1+3bz/2)+(4k−6−h)z`. In the first, balanced, law take unnormalised mass (z) on each singleton, `B/2` on each of `ab,cd`, `bz/2` on each of `abc,abd,acd`, 1 on `bcd`, (z) on the full mask, zero elsewhere. The second law multiplies latent inclusion sums by the ratios and inverts. The choice of (B) makes its empty weight zero; the choice of (b) makes exactly `ac,ad` zero among its pairs. The new `bc,bd` masses equal `−(k−1)x(1−bz/2)∼2z⁴`. The retained positive pair masses `ab,cd` are asymptotic to `3z³/2`; singletons, the three small triples and the full mask are of order (z), with the remaining triple tending to 1. Both totals coincide and tend to 1. Independent symbolic inversion checked all 16 signed coefficients and leading orders. The observed inclusion sums agree by construction, hence so do all 16 observed frequencies and every defined constant-filtered law. Since `w=2z²/(1−z³)`, the minimum nonzero latent mass is `(1/2+o(1))w²`.

## Fixed validation experiment with independent calibration

A single synthetic 1-Dollo comb was evaluated with **both constant observations omitted**. For 4,096 independently generated replicates, the rule returned the true tree alone 4,069 times and retained it alongside rivals 27 times. The undecided sets had three members in 25 runs and seven in two runs. There were no false exclusions, no wrong singletons, no empty sets, no computation failures and no misses of the true rate pair by the control box. The two-sided 95% Wilson interval for false exclusion is 0–0.09370% in this simulation. It measures Monte Carlo uncertainty for this case; zero observed errors is not a zero-error guarantee.

### Scope of the test

The independent deletion and addition calibration samples each contained 10,000 synthetic Bernoulli observations, in addition to the 10,000 retained validation columns per replicate. Validation did not see the true rates, control labels for the retained columns or any discarded counts. The decisions used one fixed threshold at one fixed horizon. The protocol is a local pre-draw lock, not a third-party preregistration. The same channel and latent law were known from earlier population studies. No competing method was selected on these draws. The model-based false-exclusion bound (8/360 + 4 exp(−8) < .025) in the lock is distinct from this descriptive simulation.

### Reproduction

In the same directory, with unmodified UTF-8 files and LF line endings, use Python 3.12 and NumPy 2.3.5:

    python3 -IB holdout_finite.py
    python3 -IB replay_holdout_finite.py

SHA-256:

    5af9010a6eb929e22567d7f1099e03cb3c1f2dda9432e279328e6625e5b6a83a  HOLDOUT-LOCK.md
    d75b98e8ed96e990e3b110a41a2f37fbb1b82415ec2fd8c65aba2fcfa461c558  holdout_finite.py
    bc1c8178269afff9c313ed36233d81a253e611fff9b980d60ff60ed0e3603a28  replay_holdout_finite.py
    88e9be5731a30d14e7a89859ea89c9d576c05eec1e34f20c55e4ed3553a32427  generated draws, per lock
    fc2af3062fc31f0388152bca8afa9e15e0eff14ac4816e79557762750c7224dc  survivor matrix, uint8 row-major

The primary calculation uses pseudo-random samples from the specified probability vectors converted to float64. Given the sampled integer counts, it certifies each of the 393,216 corner comparisons (4,096 × 24 × 4) using the degree-16 Taylor polynomial of log(1+x) for |x|≤0.1, exact rational arithmetic and a separately bounded expansion of log(360). The smallest absolute threshold gap was 2,271,179,795 in units of 10⁻¹⁴ versus a rounding and truncation bound of 20,002 in those units. An independently implemented replay constructs the observation law by four successive bit channels, enumerates trees from recursive bipartitions and evaluates 24 directions by direct log1p summation. It agrees on all 61,440 tree decisions. This is a second calculation on the same simulated observations, not a second independent experiment.

<details>
<summary>Copy HOLDOUT-LOCK.md</summary>

```markdown
# Frozen finite holdout specification

One independent synthetic diagnostic. No observations, estimates or checkpoint weights were used to select this protocol from this experiment. Prior fixed-channel examples motivated the benchmark. The deterministic population suite and this sampling study are different tests.

- Four binary coordinates with masks a,b,c,d=1,2,4,8. T forbids ac,ad. Put 1/30 on each of its 13 legal nonempty supports and add 17/30 on abd. In each original i.i.d. column the true common deletion and addition rates are both 1/10. Errors are independent given the latent bits. Drop observed constants 0 and 15 and sample 10,000 retained columns per replicate, without access to the discarded counts.
- Neither rate is disclosed to the rule. Use 10,000 Bernoulli deletion-control and 10,000 Bernoulli addition-control observations, each independent of the retained sample and of each other and governed by the same true rates; clip each empirical rate ±1/50 to [0,1]. No recalibration using retained observations; no search for a proposal.
- For each of 24 ordered adjacent pair comparisons I=id, J=jd, k remaining, use raw score g=(Y_i−Y_j)(Y_d−v)(1−u−Y_k) and fixed stake 1/10. Mark when the product of 1+g/10 exceeds 360 at all four calibration-box corners; an uncertain numerical comparison never marks. Reject each of the 15 trees with forbidden pair set F if at least |F|/2 marked directions start in F. Evaluate the survivor set exactly once, at 10,000 retained columns. No method ranking, optional stopping, checkpoint averaging or tuning after these results.
- Primary diagnostic: unconditional probability the true tree is excluded, conservatively charging computation failures as exclusions. Report the two-sided 95% Wilson interval as a descriptive Monte Carlo uncertainty estimate, not the mathematical bound. Secondary outcomes over all 4,096 independent replicates: true singleton, wrong singleton, multiple containing truth, multiple excluding truth, empty, computation error, and empirical calibration-box misses. Report all, including zeros.
- Reproducibility: Python 3.12, NumPy 2.3.5, Generator(PCG64(seed)). Draw one vector of 4,096 binomial counts for each of the two independent calibrations, seeds 42017001 and 42017002 (deletion, addition). Draw one (4096,16) array by multinomial at n=10,000 with seed 42017003, probabilities formed by converting each exact conditional mask probability separately to float64 in mask order. No other draws. Keep one fixed digest of these three arrays, in that order, little-endian contiguous signed 64-bit integers. Do not retry for different results.
- Predicted guarantee, not an empirical pass target: both true rates are in the box except with probability ≤4 exp(−8). For any fixed empirical table the log product is concave in either nominal rate separately, so a marked direction exceeds threshold at the true rates on that event. A true forbidden starting pair gives a nonpositive expected score at the true rates (omitted constant scores vanish), hence unconditional expected product ≤1. Counting at most 4|F| tested directions from F, Markov gives false exclusion ≤8/360+4 exp(−8)<0.025. No inference conditional on seeing a singleton and no uniform power prediction.
```

</details>

<details>
<summary>Copy holdout_finite.py</summary>

```python
"""One predeclared synthetic check. See HOLDOUT-LOCK.md. Python 3.12, NumPy 2.3.5."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import lcm, sqrt
from pathlib import Path
import numpy as np


def need(x):
    if not x:
        raise ArithmeticError("fixture consistency check failed")


LOCK = "5af9010a6eb929e22567d7f1099e03cb3c1f2dda9432e279328e6625e5b6a83a"
N, B, WIDTH = 10000, 4096, 200
BITS = (1, 2, 4, 8)
PAIRS = (3, 5, 6, 9, 10, 12)
ARCS = [(i,j) for i in PAIRS for j in PAIRS if i != j and i & j]
TREES = [(i,j) if i & j else tuple(k for k in PAIRS if k not in (i,j))
         for i,j in combinations(PAIRS,2)]
TRUTH = (5,9)
SCALE, D, TERMS = 10**14, 10*N*N, 16
LCM = lcm(*range(1, TERMS+1))
COEFF = [(LCM//j) * (-1)**(j+1) * D**(TERMS-j) for j in range(TERMS, 0, -1)]


def retained():
    # Weight is 1 or 18 on every nonempty legal mask other than ac and ad;
    # all elementary channel transitions have common denominator 10**4.
    nums = [sum((1 + 17*(x == 11))*9**(4-(x^y).bit_count())
                for x in range(1,16) if x not in TRUTH) for y in range(16)]
    need(sum(nums) == 30*10000)
    nums[0] = nums[15] = 0
    return np.asarray([float(Q(n,sum(nums))) for n in nums], dtype=np.float64)


def draws():
    rng = lambda seed: np.random.Generator(np.random.PCG64(seed))
    a = rng(42017001).binomial(N,0.1,size=B)
    b = rng(42017002).binomial(N,0.1,size=B)
    m = rng(42017003).multinomial(N,retained(),size=B)
    need(m.shape == (B,16) and (m[:,(0,15)] == 0).all() and (m.sum(1)==N).all())
    digest = sha256()
    for data in (a,b,m):
        digest.update(np.asarray(data, dtype="<i8", order="C").tobytes())
    return a,b,m,digest.hexdigest()


@lru_cache(None)
def logfactor(z):
    # z is a Python integer, |z/D| <= .1. Alternating polynomial with
    # absolute Taylor remainder <= .1**17/(17*.9) < 1/SCALE. Returning
    # floor of the scaled polynomial incurs < 2 integer units total error.
    need(abs(z) <= D//10)
    r = 0
    for c in COEFF:
        r = (r*z + c)
    return r*z*SCALE//(LCM*D**TERMS)


def log360():
    # log 360 = 8 log 2 + log(45/32), using t=(x-1)/(x+1).
    def expansion(t):
        value = sum(2*t**k/k for k in range(1,60,2))
        tail = 2*t**61/(61*(1-t*t))
        return value, tail
    a,u = expansion(Q(1,3))
    b,v = expansion(Q(13,77))
    need((8*u+v)*SCALE < 1)
    return int((8*a+b)*SCALE)


def survivors(a,b,m):
    # For each direction, order the eight nonzero mask positions by
    # sign of the first factor, observed shared bit, and remaining bit.
    categories = list(product((1,-1), (0,1), (0,1)))
    cells = []
    for i,j in ARCS:
        d,k = i&j, 15^(i|j)
        cells.append([((i if s==1 else j)^d) | x*d | y*k for s,x,y in categories])
    counts = m[:,np.array(cells)]
    need(counts.shape == (B,24,8))
    threshold = log360()
    active = np.ones((B,24), dtype=bool)
    smallest = 2**62
    for sign_a, sign_b in product((-1,1), repeat=2):
        u,v = np.clip(a+sign_a*WIDTH,0,N),np.clip(b+sign_b*WIDTH,0,N)
        coeff = np.array([[logfactor(s*(x*N-int(vv))*((1-y)*N-int(uu)))
                           for s,x,y in categories] for uu,vv in zip(u,v)],dtype=np.int64)
        need(int(np.abs(coeff).max())*N+threshold < 2**63)
        diff = (counts*coeff[:,None,:]).sum(axis=2)-threshold
        smallest = min(smallest,int(np.abs(diff).min()))
        active &= diff > 2*(N+1)
    # No indeterminate corner in the test. The gap bound scales with n.
    need(smallest > 2*(N+1))
    keep = np.array([2*active[:, [i in f for i,j in ARCS]].sum(1) < len(f)
                     for f in TREES]).T
    return keep,smallest


def wilson(k):
    z = 1.959963984540054
    p = k/B
    m = (p+z*z/(2*B))/(1+z*z/B)
    r = z*sqrt((p*(1-p)+z*z/(4*B))/B)/(1+z*z/B)
    return max(0.,m-r),min(1.,m+r)


def main():
    need(sha256(Path(__file__).with_name("HOLDOUT-LOCK.md").read_bytes()).hexdigest()==LOCK)
    need(len(TREES)==len(set(TREES))==15 and len(ARCS)==24)
    a,b,m,digest = draws()
    keep,gap = survivors(a,b,m)
    n = keep.sum(1)
    truth = keep[:,TREES.index(TRUTH)]
    categories = [((n==1)&truth), ((n==1)&~truth), ((n>1)&truth),
                  ((n>1)&~truth), (n==0)]
    counts = [int(x.sum()) for x in categories]
    need(sum(counts)==B and all(sum(x)==1 for x in zip(*categories)))
    excluded = int((~truth).sum())
    misses = int(((np.abs(a-1000)>WIDTH)|(np.abs(b-1000)>WIDTH)).sum())
    print("Protocol SHA-256:",LOCK)
    print("NumPy",np.__version__,"draws SHA-256:",digest)
    print("True only, wrong only, multiple with truth, multiple without truth, empty, computation error:",counts+[0])
    print("Box misses:",misses,"/",B)
    print("False exclusions:",excluded,"/",B,"Wilson 95%:",wilson(excluded))
    print("Smallest abs log gap * 1e14:",gap,"vs certified error bound:",2*(N+1))


if __name__=="__main__":
    main()
```

</details>

<details>
<summary>Copy replay_holdout_finite.py</summary>

```python
"""Alternative check of the locked experiment. Uses no score code from holdout_finite.py."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import runpy
import numpy as np


def need(x):
    if not x:
        raise ArithmeticError("independent holdout replay mismatch")


@lru_cache(None)
def trees(t):
    if t & (t-1)==0:
        return [{t}]
    out=[]
    for i in range(1,t):
        if i < (t^i) and i & t == i:
            out.extend(a | b | {t} for a in trees(i) for b in trees(t^i))
    return out


def replay():
    p = [Q(1,30) if i not in (0,5,9) else Q(0) for i in range(16)]
    p[11] += Q(17,30)
    for k in (8,4,2,1):
        p = [Q(9,10)*p[i]+Q(1,10)*p[i^k] for i in range(16)]
    p[0] = p[15] = 0
    p = np.array([float(x/sum(p)) for x in p])
    a,b = [np.random.default_rng(s).binomial(10000,0.1,4096)
           for s in (42017001,42017002)]
    m = np.random.default_rng(42017003).multinomial(10000,p,4096)
    digest = sha256(b''.join(x.astype('<i8').tobytes() for x in (a,b,m))).hexdigest()
    need(digest=="88e9be5731a30d14e7a89859ea89c9d576c05eec1e34f20c55e4ed3553a32427")
    y = ((np.arange(16)[:,None]>>np.arange(4)[None,:])&1)[None,:,:]
    calls = {}
    gap = 999
    for i,j,h,k in permutations(range(4)):
        marked = np.ones(4096, dtype=bool)
        for sign1 in (-1,1):
            for sign2 in (-1,1):
                u = np.clip(a/1e4+sign1*.02,0,1)[:,None]
                v = np.clip(b/1e4+sign2*.02,0,1)[:,None]
                g = (y[:,:,i]-y[:,:,j])*(y[:,:,h]-v)*(1-u-y[:,:,k])
                logval = (m*np.log1p(g*.1)).sum(axis=1)-np.log(360)
                gap = min(gap,np.abs(logval).min())
                marked &= logval > 0
        calls[((1<<i)|(1<<h),(1<<j)|(1<<h))] = marked
    keep = {}
    for tr in trees(15):
        lang = tr|{i^j for i in tr for j in tr if i!=j and i&j==i}
        f = tuple(sorted(set(range(1,16))-lang))
        keep[f] = sum(v for (i,j),v in calls.items() if i in f)*2 < len(f)
    need(len(keep)==15 and len(calls)==24)
    return keep, gap, a,b,m


if __name__=="__main__":
    keep, gap, a,b,m = replay()
    ref = Path(__file__).with_name("holdout_finite.py")
    need(sha256(ref.read_bytes()).hexdigest()=="d75b98e8ed96e990e3b110a41a2f37fbb1b82415ec2fd8c65aba2fcfa461c558")
    s = runpy.run_path(str(ref))
    k = np.stack([keep[f] for f in s['TREES']],axis=1)
    need(np.array_equal(k,s['survivors'](a,b,m)[0]))
    sig = sha256(k.astype('u1').tobytes()).hexdigest()
    need(sig=="fc2af3062fc31f0388152bca8afa9e15e0eff14ac4816e79557762750c7224dc")
    need(keep[(5,9)].all() and (k.sum(axis=1)==1).sum()==4069)
    print("All",k.size,"tree decisions independently match; min log gap",gap)
    print("Survivor cardinalities",np.unique(k.sum(axis=1), return_counts=True))
    print("SHA256 uint8 survivors",sig)
```

</details>


## Which constant observation was removed matters

For independent pure deletion on a fully supported quartet, let `w` be the width of the common survival interval divided by its fixed interior mean `m`. The table gives the leading **largest minimum legal exact-pair mass** compatible with two trees giving identical observed laws, asymptotically as `w→0`. “Zero” and “one” mean the observed constant masks, not hidden states. Retained probabilities do not include the removed counts.

| Calibrated moments | Omitted observations | Rooted topology ambiguity | Unrooted split ambiguity |
|---|---|---:|---:|
| Mean | None, zero only, or one only | `w²/2` | `w²/8` |
| Mean | Both | `w²/2` | `w²/4` |
| Mean and second moment | None | None | None |
| Mean and second moment | Zero only | `w³/16` | `w³/40` |
| Mean and second moment | Both | `w³/16` | `w³/32` |
| Mean and second moment | One only | `a₀w⁴/[64(√a₀+√2)²]` | `a₀w⁴/[128(√(a₀+1/2)+√2)²]` |

Here `a₀=(1−m)^−2−1`. The constants are worst-case over eligible shared calibration moments and interval locations at fixed mean; this is not a finite-sample error rate. The omitted-1111-only case in the last row requires five or more shared survival nodes when the interval is sufficiently narrow; the examples use exactly five. The proof and exact synthetic verifier for the table were reviewed separately, and the two scripts reproduced 105 and 32 exact checks on the root replay. Details follow.

<details>
<summary>Proof: mean and second moment across observation designs</summary>

# Rare-pair ambiguity: the unrooted split, two calibrated moments and omitted constants

**Supplement to WIDTH.md.** The setting is an abstract rooted binary quartet. A legal nonempty mask is a clade or a clade minus one proper subclade, with the full set a clade. A latent mask $X$ has every legal nonempty mask positive, no others. A column-specific survival $R\in(0,1)$ is independent of $X$. Present bits survive independently given $X,R$; absent bits remain absent. The observed four-bit law may be conditioned on omitting specified constant masks, without retaining their frequencies. The statements concern exact distributions, not empirical recovery from data.

Fix $0<m<1$. Two models share the same mean $m=ER$, a known common containing interval of diameter at most $wm$, and, in the two-moment setting, the same $ER^2$. Define the ambiguity boundary as the supremum of the smaller of the two minimum legal **exact-pair** masses among models with identical observation laws but different answers. The answer may be the rooted topology or just the unrooted split. The supremum is worst-case over the shared interval, calibrated moments other than the fixed mean, and all allowed distributions. Thus “known variance” does not mean a fixed nonzero variance while the interval shrinks.

## Result

Each nonzero entry is the leading term of the boundary, with relative error tending to zero as $w\downarrow0$. “Zero” means omit observed 0000, “one” omit observed 1111. The raw mean-only rooted result is from WIDTH.md and included for comparison.

| Known | Omit | Different rooted topologies | Different unrooted splits |
|---|---|---:|---:|
| Mean | Neither, zero only or one only | $w^2/2$ | $w^2/8$ |
| Mean | Both | $w^2/2$ | $w^2/4$ |
| Mean and variance | Neither | No ambiguity | No ambiguity |
| Mean and variance | Zero only | $w^3/16$ | $w^3/40$ |
| Mean and variance | Both | $w^3/16$ | $w^3/32$ |

Mean and variance with **only 1111 omitted** is treated separately below. The other exclusions are not interchangeable. In particular removing 1111 *in addition* to 0000 does not change the leading worst-case rooted ambiguity but increases the leading split ambiguity. Lower examples use the same known nodes on both sides: three nodes for mean only, four nodes for two moments. These node counts are minimal for ambiguity in the respective settings, since $j+1$ distinct known nodes with moments of orders $0,\ldots,j$ give an invertible Vandermonde system.

### 1. Rooted upper bound with two known moments

Write $M_j=ER^j$. The interval midpoint is $b$, its half length $h\le wm/2$. For $h>0$,
$
 R^3 = 3bR^2-3b^2R+b^3+\tfrac34 h^2(R-b)
       + \tfrac14 h^3 T_3((R-b)/h),
 \qquad T_3(y)=4y^3-3y .
$
As $|T_3|\le1$ on $[-1,1]$, the unknown $M_3$ lies in a known interval of length at most $(wm)^3/16$. If $h=0$ the moments are known. Divide by the known positive $M_2$, and clip to $[0,1]$, to enclose $A=M_3/M_2$.

For adjacent pairs $I=ik,J=jk$ and remaining label $\ell$, the score $g_a=(Y_i-Y_j)Y_k(a-Y_\ell)$ has unfiltered mean
$
 M_3(\pi_I-\pi_J)+(a-A)M_2 E[(X_i-X_j)X_k],
$
where $\pi_I$ is the latent pair mass. Both constants score zero, so retention preserves signs and magnifies absolute means. A forbidden start has at least one nonpositive endpoint mean against each neighbor. Each legal start has an adjacent forbidden comparator: balanced quartets admit exactly the complementary cherries; combs forbid the two pairs from the outer leaf to the cherry, as follows by listing clades. Thus if every legal pair has mass at least $\varepsilon>w^3/16$, each legal start admits a comparison with **both** endpoint means at least $\gamma=m^3(\varepsilon-w^3/16)>0$ using $M_3\ge m^3$. Mark exactly those starts. These signatures specify all 15 rooted quartets. The associated fixed-sample rule with both empirical means above $\gamma/2$ has error at most $48\exp(-L\gamma^2/8)$ on $L$ i.i.d. retained columns, by Hoeffding over 12 undirected comparisons, two endpoints and two tails.

With raw observations and known first two moments there is a stronger identity. Write $s_J=\Pr(Y\supseteq J)$, $K=1-\sum_i s_i/M_1+\sum_{|I|=2}s_I/M_2$, and $C_I=\sum_{|J|=3,\ I\not\subseteq J}s_J$. Inclusion-exclusion using the absent latent zero mask yields
$
 \pi_I=s_I/M_2-K+C_I/M_3.
$
Every $C_I>0$ by full support, and at least one pair is forbidden. Consequently $1/M_3=\max_I (K-s_I/M_2)/C_I$; the maximizers are precisely the missing pairs. This also applies when the raw law can be reconstructed from known discarded masses. The full-support hypothesis in this paragraph matters.

### 2. A common upper bound for changes of split

Write $P,Q$ for the normalized latent laws, $\mu,\nu$ for the two mixing laws, $M_j,N_j$ for their moments, $D_j=M_j/N_j$. Write
$
 a=D_3-D_2,\qquad K_* =D_4-2D_3+D_2.
$
Orient the two models so $a\ge0$, which is possible by reciprocating the $D_j$. In the following, $p$ denotes the exponent, $A_*$ the leading bound on $a$, and $b_*$ the proportionality in $K_*$:
$
\begin{array}{c|ccc}
 &p&A_*&b_*\\\hline
 \text{mean only}&2&w^2/2&1/2\\
 \text{two moments}&3&w^3/16&2
\end{array}
\qquad
 0\le a\le A_*+O(w^{p+1}),\quad K_*=b_*a+O(w^{p+1}).
 \tag{1}
$
Indeed with only the mean shared, $D_j=1+\binom{j}{2}u+O(w^3)$ for $j\le4$, where $u=(\operatorname{Var}_\mu R-\operatorname{Var}_\nu R)/m^2$ has absolute value at most $w^2/4$. With two moments shared $D_2=1$; the cubic bound gives $a\le w^3/16$, and $D_4-1=4a+O(w^4)$ by expansion about $m$. All errors are uniform at fixed $m$, since $|R-m|\le wm$.

Let $V^\uparrow_J=\sum_{I\supseteq J}V_I$. The raw observed inclusion sums are $M_{|J|}P^\uparrow_J$ and $N_{|J|}Q^\uparrow_J$. If retained laws coincide, all retained raw weights in the second model are $c>0$ times those in the first. Let $\eta$ be the second raw all-ones weight divided by $c$, minus the first. It is zero when all-ones is observed. For every nonempty $J$,
$
 Q^\uparrow_J/c=D_{|J|}P^\uparrow_J+\eta/N_{|J|}.
$
Hence for each pair $I$ with $T_I$ the total $P$-weight of triples containing $I$, and $F=P_{abcd}$,
$
 Q_I/c=D_2P_I-aT_I+K_*F+C,\qquad
 C=\eta H_2,\quad H_2=1/N_2-2/N_3+1/N_4.
 \tag{2}
$
Here $H_2\to(1-m)^2/m^4>0$.

Each quartet signature contains exactly one complementary pair of legal pairs. Its partition is the unrooted split. Distinct splits therefore force at least one loss $I$ ($P_I>0=Q_I$) and one gain $J$ ($Q_J>0=P_J$). Applying (2) to $I,J$ gives $|C|=O(w^p)$, hence $\eta=O(w^p)$. Inverting inclusion sums on nonempty masks yields $Q/c=P+O(w^p)$ there. Summing and using no latent empty mass gives $c=1+O(w^p)$. This also justifies the normalisation when both constants are omitted.

If both constants are omitted, subtract the two pair equations:
$
 Q_J/c+D_2P_I=a(T_I-T_J)\le a .
$
Thus the smaller legal-pair floor $\varepsilon$ is at most $A_*/2+O(w^{p+1})$.

If 1111 is retained, $C=0$. The gain and loss equations give
$
 \varepsilon\le a\min\{b_*F,\ 1-(1+b_*)F\}+O(w^{p+1})
 \le A_* b_* /(1+2b_*)+O(w^{p+1}).
 \tag{3}
$
This covers the raw and zero-only split bounds. If **only 1111 is omitted and only the mean is known**, the inclusion transform also holds at empty, with $D_0=N_0=1$. Put $H_0=\sum_{j=0}^4(-1)^j\binom4j/N_j\to(1-m)^4/m^4>0$. The empty-mass equation is
$
 0=u\sum_{|I|=2}P_I+O(w^3)+\eta H_0 .
$
Indeed the second-order terms for triples and the full mask cancel. Since $a=2u+O(w^3)$, $\eta\le O(w^3)$ and thus $C\le O(w^3)$. Write $V=K_*F+C$. The gain and loss equations imply
$
 \varepsilon\le V+O(w^3)\le aF/2+O(w^3),\qquad
 2\varepsilon\le a(1-F)+O(w^3).
$
Optimizing gives $w^2/8+O(w^3)$, as in (3).

### 3. Sharp common alphabets

For each lower bound all displayed weights are unnormalised until the last step. Let $z>0$ tend to zero. At fixed $m$ all nodes lie strictly in $(0,1)$ for sufficiently small $z$.

**Mean only.** Reverse the two mixing laws of WIDTH.md: use $t=z^2$, $r=m/(1-zt)$, nodes $r(1-t),r,r(1+t)$ and respective weights
$
 \mu=(1/2,z,1/2-z),\qquad \nu=(2z,1-3z,z).
$
The mean is $m$, $w=2z^2/(1-z^3)$, and $x=D_2-1=(1-4z)t^2 r^2/N_2\sim z^4$. Direct finite differences give
$
 k=(D_3-1)/x=3rN_2/N_3=3+3z^3+O(z^4),\qquad
 h=(D_4-1)/x=(6+t^2)r^2N_2/N_4=6+12z^3+O(z^4).
$
Thus $a\sim2z^4\sim A_*$, $K_*/a\to1/2$.

**Two moments.** Take $w=z$, $R=m(1+wy/2)$, $y=(-1,-1/2,1/2,1)$. Mix weight $1-z$ on $(0,2,0,1)/3$ for $\mu$, or $(1,0,2,0)/3$ for $\nu$, with weight $z$ on the uniform law in both. All four nodes are shared with positive weights. The first two moments agree, $M_3-N_3=(1-z)m^3 w^3/16$ and $M_4-N_4=4m(M_3-N_3)$. Thus $a\sim A_*$, $K_*/a\to2$. Both parametrisations cover every sufficiently small positive $w$.

### 4. Sharp split constructions

Use comb $P$ forbidding $ac,ad$ and comb $Q$ forbidding $bd,cd$. The splits are $ab\mid cd$ and $ad\mid bc$, respectively. Assign $P$ weight $z$ on each singleton and each of $abc,abd,acd$, and weight 1 on $bcd$. Put its two forbidden pairs and empty at zero. Choose the full weight $F$ and shift $C$ by
$
 (F,C)=
 \begin{cases}
 (1/(2b_*),0), &\text{for the raw or one-constant witnesses below},\\
 (z,a/2-K_*z), &\text{for the sharper both-omitted witnesses}.
 \end{cases}
$
Set
$
 P_{bd}=P_{cd}=\frac{a(1+z)-K_*F-C}{D_2}\sim a/2 .
$
Normally let $P_{ab}=P_{bc}=z$. The only exception is the **raw mean-only construction** (which also covers either individual omission). Here set
$
 B=(k-3)(1+3z)+(4k-6-h)=3z^3+O(z^4),\qquad
 P_{ab}=P_{bc}=B/2-P_{bd}>0 .
$

Take $\eta=C/H_2$, and define $Q$ on nonempty masks by inverting
$
 Q^\uparrow_J=D_{|J|}P^\uparrow_J+\eta/N_{|J|}
 \quad (J\ne\varnothing).
$
Set the latent empty weight to zero. The observed weights on all nonempty masks agree before normalization except that the full weight increases by $\eta$. Indeed their inclusion sums differ by this same constant on every nonempty set. For the raw mean-only construction, $\eta=0$ and totals agree as well: extending the inversion to $J=\varnothing$ gives
$
 Q_\varnothing=x\{B+(3-k)(1+3z)+(6-4k+h)\}=0.
$
In each construction the desired retained laws therefore coincide after normalising and conditioning.

Formula (2), now with unnormalised weights and $c=1$, yields $Q_{bd}=Q_{cd}=0$ and $Q_{ac}=Q_{ad}=K_*F+C-2az\sim a/2$. Every other nonempty weight differs from its original positive value by $O(a)$, negligible even against $B/2-P_{bd}$ in the raw witness. The two totals tend to $1+1/(2b_*)$ for the first choice, and to 1 for the second. Hence the smaller floor is asymptotic to $A_* b_* /(1+2b_*)$ and $A_*/2$, respectively. For two moments the first choice needs 0000 omitted, as required by the table.

### 5. Sharp rooted construction with two moments

Reverse the two four-node laws above, so $a=D_3-1\sim-w^3/16$ and $b=K_*/a\to2$. Take balanced $P$ with weight $z$ on each singleton, $ab,cd,abcd$, weight $bz/2$ on $abc,abd,acd$, weight 1 on $bcd$ and all other weights zero. Define $Q$ from nonempty inclusion sums as above with $\eta=0$, setting the empty input to zero. Then $Q_{ac}=Q_{ad}=0$, $Q_{bc}=Q_{bd}=-a(1-bz/2)\sim w^3/16$. Other nonempty weights are positive by an $O(w^3)$ perturbation. Both totals tend to one. The two observed laws agree after omitting 0000, whether or not 1111 is also omitted. The root changes while the unrooted split stays fixed.

### Replay

Run **python3 -IBS check_width_moments.py** (standard library). All 15 signatures are obtained from clades. For the lower bounds, five width parameters and three fixed means are checked by exact forward channel updates, including equality of the normalized retained laws and the required support changes. These finite checks illustrate the analytic limits; they are not an extrapolation proof.

</details>

<details>
<summary>Proof: only the all-one mask omitted</summary>

# Why dropping only 1111 costs fourth order

**Remaining cell of WIDTH_MOMENTS.md.** Here a column has four bits, latent support $X$ and an independent random survival probability $R\in(0,1)$. Given $X,R$, each present bit survives independently with probability $R$; no absent bit is added. Every legal **nonempty** support on a rooted binary quartet has positive mass and no other support is possible. Legal means a clade, or a clade minus one proper subclade, counting the full set as a clade. The first two moments of $R$ are known. Condition on not seeing 1111, without keeping the fraction discarded. In particular **0000 is still observed**.

Fix $0<m=ER<1$. Two models must share both moments and a containing interval of diameter at most $wm$. Allow the common second moment and interval to vary with $w$. Among pairs with identical conditional observed laws, let $B_{\rm root}$ be the supremum of the smaller of the two minimum legal exact-pair masses when the rooted topologies differ. Define $B_{\rm split}$ similarly, requiring different unrooted splits. Then with $a_0=(1-m)^{-2}-1$,

$$
\lim_{w\downarrow0}\frac{B_{\rm root}}{w^4}=
 \frac{a_0}{64(\sqrt{a_0}+\sqrt2)^2},\qquad
\lim_{w\downarrow0}\frac{B_{\rm split}}{w^4}=
 \frac{a_0}{128(\sqrt{a_0+1/2}+\sqrt2)^2}.
$$

Five shared, known survival values suffice for these sharp examples. With at most four shared known values there is **no** ambiguity for sufficiently small $w$ at fixed $m$. In contrast, retaining both constants gives identification for arbitrary survival laws with these moments; dropping 0000 alone permits ambiguity of order $w^3$. These are statements about the specified four-bit distributions, not empirical recovery or biological data.

## 1. The empty-mask constraint

Write $P,Q$ for the two normalized latent laws, $\mu,\nu$ for the mixing laws, $M_j,N_j$ for their moments, $D_j=M_j/N_j$. Orient them so that $u=D_3-1\ge0$. Put $v=D_4-1$, $\Delta=v-4u$. For any vector $V$ write $V^\uparrow_J=\sum_{I\supseteq J} V_I$. The raw observed inclusion sums are $M_{|J|}P^\uparrow_J$ and $N_{|J|}Q^\uparrow_J$.

The second raw observed vector is $c>0$ times the first except possibly at 1111. Thus for **all** $J$, including empty,

$$
 Q^\uparrow_J/c=D_{|J|}P^\uparrow_J+\tau/N_{|J|}.
$$

The shift $\tau$ is the excess full-mask probability after dividing by $c$. Let $H$ have inclusion sums $H^\uparrow_J=1/N_{|J|}$, and write $H_j$ for its value at any mask of size $j$. Then $H_0\to(1-m)^4/m^4>0$ and $H_2\to(1-m)^2/m^4$, by expanding the inverse inclusion transform at the constant channel. Set $a=H_2/H_0-1\to a_0>0$.

Write $L$ for the total exact triple mass in $P$, $F$ for its full mass and $C_I$ for the sum of its two triple masses **not** containing pair $I$. Inverting the inclusion sums and using $P_\varnothing=Q_\varnothing=0$ gives

$$
 0=-uL+\Delta F+\tau H_0,\qquad
 Q_I/c-P_I=u(C_I+aL+2F)-a\Delta F.
 \tag{1}
$$

Directly, before substituting the empty equation the pair shift is $-u(L-C_I+2F)+vF+\tau H_2$.

Each rooted quartet has a missing exact pair: a comb $(a,(b,(c,d)))$ forbids $ac,ad$, and a balanced tree permits just its two cherry pairs, up to relabeling. These signatures distinguish all 15 rooted trees. If $u=0$ every pair shifts by the same amount, which must be zero because neither tree has all pairs. Hence an ambiguity requires $u>0$. Write

$$
 d=a\Delta F/u-aL-2F,\qquad Q_I/c-P_I=u(C_I-d).
$$

A missing pair on each side forces $0\le d\le L$. Thus $\Delta>0$ and

$$
 u=\frac{a F\Delta}{aL+2F+d}\le a\Delta/2.
 \tag{2}
$$

## 2. Why the unknown cubic moment cannot move freely

Let $Z=(R/m-1)/w$. Its common containing interval has length at most one, contains zero, and $|Z|\le1$. Let $\delta_j=E_\mu Z^j-E_\nu Z^j$ and $n_j=N_j/m^j$. Then $n_j=1+O(w^2)$ for fixed $j$, $\delta_0=\delta_1=\delta_2=0$, and exactly

$$
 u=w^3\delta_3/n_3,\qquad
 \Delta=w^4\delta_4/n_4+4u(n_3/n_4-1).
 \tag{3}
$$

Initially $u=O(w^3)$, so $\Delta=O(w^4)$. Equation (2) forces $u=O(w^4)$ and hence $\delta_3=O(w)$. All error terms are uniform at fixed $m$.

For an interval of length one centered at $t$ covering the two offset laws, the polynomial
$(Z-t)^4-(Z-t)^2/4+1/128$ has absolute value at most $1/128$ on it (the rescaled fourth Chebyshev polynomial). Therefore $|\delta_4-4t\delta_3|\le1/64$. Equations (2)–(3) give

$$
 0<\Delta\le w^4/64+O(w^5),\qquad
 c=1+O(w^4).
 \tag{4}
$$

For the second assertion use $\tau=(uL-\Delta F)/H_0=O(w^4)$ and $1/c=1+\tau$.

If the two laws together use at most four offsets, take a monic quartic vanishing on them, padding the root list by zeros as needed. Its expected difference gives $\delta_4=(\sum_i z_i)\delta_3$ for these roots. Thus $|\Delta|=O(wu)$ by (3), contradicting (2) when $w$ is small enough.

## 3. Upper constants

Write $\varepsilon$ for the minimum positive pair mass over the two laws. Whenever the rooted topologies differ at least one pair is exclusive to one side. By (1)–(2) its mass is at most $\max(1,c)uL$. Different splits force an exclusive pair on **each** side, since each signature contains a unique complementary pair of legal pairs. Thus for a different split $\varepsilon\le\max(1,c)u\min(d,L-d)$. The function $\min(d,L-d)/(aL+2F+d)$ on $[0,L]$ is largest at $d=L/2$. Consequently,

$$
 \varepsilon_{\rm root}\le\max(1,c)\Delta\,\frac{aFL}{aL+2F},
 \qquad
 \varepsilon_{\rm split}\le\max(1,c)\Delta\,\frac{aFL}{2((a+1/2)L+2F)}.
$$

For $F+L\le1$ and $s>0$, $FL/(sL+2F)\le1/(\sqrt s+\sqrt2)^2$, with equality at $F+L=1$, $F/L=\sqrt{s/2}$. This follows by expanding $(F+L)(sL+2F)-FL(\sqrt s+\sqrt2)^2=(\sqrt s L-\sqrt2 F)^2$. Substituting (4) proves both upper bounds.

## 4. Five-node construction attaining the bounds

For every sufficiently small $w>0$ put $z=\sqrt w$, $b=1/\sqrt8$ and let $Z$ take values $(-1/2,-b,0,b,1/2)$, so $R=m(1+wZ)$ stays in $(0,1)$. Define

$$
 A=(2b^2,0,1-4b^2,0,2b^2),\quad B=(0,1/2,0,1/2,0),\quad
 J=(-1,1/(2b),0,-1/(2b),1).
$$

Set $\nu=z A+(1-z)B$, $\mu=(1-z)A+zB+sJ$. Both have offset mean zero and second moment $b^2$. The odd perturbation has zero total, zero first, second and fourth moments and third moment $t_*=1/4-b^2$. Thus $\delta_3=st_*$ and $\delta_4=h=(1-2z)b^2t_*\to1/64$. The values $a,n_3,n_4$ depend only on $\nu$, already fixed.

Use **unnormalized** latent weights until the last step. Take $L=1$, and choose $(F,d)=(\sqrt{a_0/2},2z)$ for the root example or $(\sqrt{(a_0+1/2)/2},1/2)$ for the split example. Make (2) exact by setting

$$
 u=\frac{aFh w^4}{n_4(a+2F+d)+4aF(n_4-n_3)},\qquad
 s=\frac{u n_3}{t_* w^3}.
$$

This solves (3) and (2) jointly. For small $w$, $u>0$, $s=O(w)=o(z)$, so all five weights are strictly positive in both laws.

Assign each singleton weight $z$, the full mask weight $F$ and the empty mask zero. The following complete the definition of $P$.

- **Change of root.** Use the balanced tree $ab\mid cd$. The triple $acd$ has weight $1-3z$ and the other three have $z$ each. Put $P_{ab}=P_{cd}=z$, the four other pairs zero. Then $C_{ac}=C_{ad}=2z=d$ and $C_{bc}=C_{bd}=1-2z$.
- **Change of split.** Use the comb forbidding $ac,ad$. The triple $bcd$ has weight $1-3z$ and the other three have $z$ each. Put $P_{ab}=P_{bd}=z$, $P_{bc}=P_{cd}=u(1/2-2z)$; $P_{ac}=P_{ad}=0$. Then $C_{bc}=C_{cd}=2z$ and $C_{ac}=C_{ad}=1-2z$.

In both cases set $\tau=(uL-\Delta F)/H_0$ and define $Q$ by inverting $Q^\uparrow_J=D_{|J|}P^\uparrow_J+\tau/N_{|J|}$, including the empty index. Equation (1) holds with $c=1$ for these unnormalized vectors. In the first example $Q$ forbids $ac,ad$ and adds $bc,bd$ at weight $u(1-4z)$. In the second it forbids $bc,cd$ and adds $ac,ad$ at weight $u(1/2-2z)$, changing the split from $ab\mid cd$ to $ac\mid bd$. Every other positive weight changes by $O(w^4)=o(z)$ under the fixed finite inverse transform. Both vectors therefore have precisely the claimed full legal supports.

The two unnormalized observed laws differ only by $\tau$ at 1111, so normalizing and omitting 1111 gives the exact same conditional law. The latent totals converge to $1+F$. The smaller floor is asymptotic to $u/(1+F)$ for the root and $u/[2(1+F)]$ for the split. Using (2), $\Delta\sim w^4/64$ and the chosen values of $F,d$ attains both constants.

## Exact checks

Run **python3 -IBS check_one_filter.py** (standard library). It uses rational lower approximations to $b$ and $F$ in the construction and recomputes all dependent quantities. For four means and four widths on each of the two examples it checks support positivity, the first two moments, the inverse shift, equality after omission of 1111, and inequality before omission by exact arithmetic and direct forward probabilities. Only the displayed convergence diagnostics use floating point. The proof, not a finite fit, gives the limits.

</details>

<details>
<summary>Copy check_width_moments.py</summary>

```python
"""Exact finite replays for the moment/omission boundary (Python 3.10+)."""
from fractions import Fraction as F
from itertools import permutations

MASKS = range(16)
BITS = (1, 2, 4, 8)
PAIRS = tuple(i for i in MASKS if i.bit_count() == 2)
TRIPLES = tuple(i for i in MASKS if i.bit_count() == 3)
BALANCED = frozenset((5, 6, 9, 10))
LEFT = frozenset((5, 9))
RIGHT = frozenset((10, 12))
RAW = ()
ZERO = (0,)
ONES = (15,)
BOTH = (0, 15)


def need(condition):
    if not condition:
        raise ArithmeticError("moment-boundary fixture failed")


def normalise(v):
    need(min(v) >= 0 and sum(v) > 0)
    return tuple(F(x)/sum(v) for x in v)


def restrict(v, omitted):
    return normalise([v[i] for i in MASKS if i not in omitted])


def check_trees():
    table = {}
    for a, b, c, d in permutations(BITS):
        for inner in ((a+b, c+d), (b+c+d, c+d)):
            clades = frozenset((0, 15, *BITS, *inner))
            allowed = {u-v for u in clades for v in clades if not (v & ~u)}
            f = frozenset(set(MASKS) - allowed)
            need(f.issubset(PAIRS))
            splits = {min(i, 15-i) for i in PAIRS if i not in f and 15-i not in f}
            need(splits == {min(a+b, c+d)})
            for i in set(PAIRS)-f:
                need(any(i & j for j in f))
            need(table.setdefault(f, splits) == splits)
    need(len(table) == 15)
    for f in table:
        for h in table:
            if table[f] != table[h]:
                need(f-h and h-f)
    need(table[LEFT] == table[BALANCED] != table[RIGHT])
    return table


def forward(p, nodes, weights):
    # Direct per-coordinate channel updates, without using the inverse formula.
    law = [F(0)]*16
    for r, mass in zip(nodes, weights):
        current = list(p)
        for k in BITS:
            for i in MASKS:
                if i & k:
                    current[i-k] += (1-r)*current[i]
                    current[i] *= r
        for i in MASKS:
            law[i] += current[i]*mass
    need(sum(law) == sum(p) and min(law) >= 0)
    return law


def survival(m, z, order, swap=False):
    if order == 1:
        t = z**2
        r = m/(1-z*t)
        nodes = (r*(1-t), r, r*(1+t))
        high = (F(1,2), z, F(1,2)-z)
        low = (2*z, 1-3*z, z)
    else:
        nodes = tuple(m*(1+z*y/2) for y in (-1, F(-1,2), F(1,2), 1))
        high = tuple((1-z)*F(u,3)+z/4 for u in (0,2,0,1))
        low = tuple((1-z)*F(u,3)+z/4 for u in (1,0,2,0))
    need(0 < min(nodes) <= max(nodes) < 1 and min(high+low)>0)
    need(sum(high) == sum(low) == 1)
    mu, nu = (low, high) if swap else (high, low)
    def moments(v):
        return [sum(a*r**j for a,r in zip(v,nodes)) for j in range(5)]
    M, N = moments(mu), moments(nu)
    need(M[1] == N[1] == m and M[order] == N[order])
    w = (max(nodes)-min(nodes))/m
    D = [u/v for u,v in zip(M,N)]
    if order == 1:
        need(D[2]-1 == (1-4*z)*z**4*r**2/N[2])
        need(D[3]-1 == (D[2]-1)*3*r*N[2]/N[3])
        need(D[4]-1 == (D[2]-1)*(6+z**4)*r**2*N[2]/N[4])
    else:
        need(abs(M[3]-N[3]) == (1-z)*m**3*w**3/16)
        need(M[4]-N[4] == 4*m*(M[3]-N[3]))
        center = sum(nodes[::3])/2
        half = (nodes[-1]-nodes[0])/2
        for v in (M,N):
            quadratic = 3*center*v[2]-3*center**2*v[1]+center**3
            quadratic += 3*half**2*(v[1]-center)/4
            need(abs(v[3]-quadratic) <= (m*w)**3/32)
    return nodes,mu,nu,N,D,w


def transformed(P,D,N,eta=F(0)):
    # Upward sums followed by the inverse transform, ignoring the empty input.
    Q = [D[i.bit_count()]*sum(P[j] for j in MASKS if j & i == i)
         + eta/N[i.bit_count()] for i in MASKS]
    for k in BITS:
        for i in MASKS:
            if not (i & k):
                Q[i] -= Q[i+k]
    return Q


def verify(P,Q,nodes,mu,nu,eta,omitted,f,g):
    if omitted in (RAW, ONES):
        need(Q[0] == 0 and sum(P) == sum(Q))
    Q[0] = F(0)
    for law,forbidden in ((P,f),(Q,g)):
        need({i for i in MASKS if law[i] <= 0} == set(forbidden) | {0})
        need(all(law[i]==0 for i in set(forbidden) | {0}))
    raw_p,raw_q = forward(P,nodes,mu),forward(Q,nodes,nu)
    need(raw_p[1:15] == raw_q[1:15] and raw_q[15]-raw_p[15] == eta)
    need(restrict(raw_p,omitted) == restrict(raw_q,omitted))
    return min(law[i] for law in (normalise(P),normalise(Q)) for i in PAIRS if law[i])


def split(m,z,order,omitted):
    nodes,mu,nu,N,D,w = survival(m,z,order)
    a = D[3]-D[2]
    kap = D[4]-2*D[3]+D[2]
    need(a > 0 and kap > 0)
    P = [F(0)]*16
    for i in (*BITS,7,11,13):
        P[i] = z
    P[14] = F(1)
    P[15] = z if omitted==BOTH else F(1, 1 if order==1 else 4)
    C = a/2 - kap*P[15] if omitted==BOTH else F(0)
    P[10] = P[12] = (a*(1+z) - kap*P[15] - C)/D[2]
    if order == 1 and omitted != BOTH:
        k,h = [(D[j]-1)/(D[2]-1) for j in (3,4)]
        B = (k-3)*(1+3*z)+(4*k-6-h)
        P[3] = P[6] = B/2 - P[10]
    else:
        P[3] = P[6] = z
    L = 1/N[2] - 2/N[3] + 1/N[4]
    eta = C/L
    need(L>0 and (omitted != BOTH or eta>0))
    Q = transformed(P,D,N,eta)
    need(Q[5] == Q[9] == kap*P[15]+C-2*a*z)
    need(Q[10] == Q[12] == 0)
    val = verify(P,Q,nodes,mu,nu,eta,omitted,LEFT,RIGHT)
    need(val == min(P[10]/sum(P),Q[5]/sum(Q)))
    return val/w**(order+1)


def root(m,z):
    nodes,mu,nu,N,D,w = survival(m,z,2,True)
    a = D[3]-1
    b = (D[4]-1)/a - 2
    P = [F(0)]*16
    for i in (*BITS,3,12,15):
        P[i] = z
    P[7] = P[11] = P[13] = b*z/2
    P[14] = F(1)
    Q = transformed(P,D,N)
    need(Q[5] == Q[9] == 0 and Q[6] == Q[10] == -a*(1-b*z/2))
    val = verify(P,Q,nodes,mu,nu,F(0),ZERO,BALANCED,LEFT)
    need(val == Q[6]/sum(Q))
    return val/w**3


if __name__ == "__main__":
    check_trees()
    means = F(1,10), F(1,2), F(9,10)
    print("z : mean split raw; mean split both; two-moment root zero;"
          " two-moment split zero; two-moment split both")
    for denominator in (32,100,1000,10000,10**6):
        z = F(1,denominator)
        values = []
        for m in means:
            raw = split(m,z,1,RAW)
            need(split(m,z,1,ZERO) == split(m,z,1,ONES) == raw)
            row = (raw,split(m,z,1,BOTH),root(m,z),split(m,z,2,ZERO),split(m,z,2,BOTH))
            if denominator == 10**6:
                limits = (F(1,8), F(1,4), F(1,16), F(1,40), F(1,32))
                need(all(abs(v-l) < F(1,10000) for v,l in zip(row,limits)))
            values.append(row)
        print(f"1/{denominator}: " + " ".join(f"{float(v):.8f}" for v in values[1]))
    print("All 15 signatures and 105 rational channel/filter checks passed.")
```

</details>

<details>
<summary>Copy check_one_filter.py</summary>

```python
"""Sharp quartic collision with only 1111 deleted. Exact arithmetic, stdlib 3.10+."""
from fractions import Fraction as Q
from math import isqrt

MASK = range(16)
BITS = (1, 2, 4, 8)
PAIRS = (3, 5, 6, 9, 10, 12)


def require(b):
    if not b:
        raise ArithmeticError("one-filter check failed")


def normalise(p):
    require(min(p) >= 0 and sum(p) > 0)
    return tuple(Q(x, sum(p)) for x in p)


def sqrt_floor(x, D):
    return Q(isqrt((x.numerator * D * D) // x.denominator), D)


def moments(nodes, weights):
    return [sum(r**j * p for r,p in zip(nodes,weights)) for j in range(5)]


def forward(p, nodes, weights):
    # Direct summation over rates, latent masks and retained bits.
    out = [sum(w*p[x]*(r**y.bit_count())*((1-r)**(x^y).bit_count())
               for r,w in zip(nodes,weights) for x in MASK if y & x == y) for y in MASK]
    require(sum(out)==1 and min(out) >= 0)
    return out


def invert_up(v):
    out = list(v)
    for k in BITS:
        for i in MASK:
            if not (i & k):
                out[i] -= out[i|k]
    return out


def certificate(m, index, split):
    # Rational approximants of two limiting positive square roots.
    z = Q(1,index)
    w = z*z
    b = sqrt_floor(Q(1,8), index*index)
    t = Q(1,4)-b*b
    a0 = (1-m)**(-2)-1
    F = sqrt_floor((a0+Q(split,2))/2, index*index)
    d = Q(1,2) if split else 2*z
    require(0 < b < Q(1,2) and F>0 and z<Q(1,4))
    offsets = (-Q(1,2),-b,Q(0),b,Q(1,2))
    nodes = [m*(1+w*x) for x in offsets]
    require(0 < min(nodes) < max(nodes) < 1 and max(nodes)-min(nodes)==w*m)
    hi = [2*b*b, 0, 1-4*b*b, 0, 2*b*b]
    lo = [0, Q(1,2), 0, Q(1,2), 0]
    nu = [z*h+(1-z)*l for h,l in zip(hi,lo)]
    N = moments(nodes,nu)
    n3, n4 = N[3]/m**3,N[4]/m**4
    H = invert_up([1/N[j.bit_count()] for j in MASK])
    require(H[0]>0 and all(H[i]==H[3] for i in PAIRS))
    a = H[3]/H[0]-1
    require(a>0)
    h = (1-2*z)*b*b*t
    u = a*F*h*w**4 / (n4*(a+2*F+d) + 4*a*F*(n4-n3))
    s = u*n3/(t*w**3)
    odd = [-1,1/(2*b),0,-1/(2*b),1]
    mu = [(1-z)*j + z*k + s*e for j,k,e in zip(hi,lo,odd)]
    M = moments(nodes,mu)
    require(min(mu+nu)>0 and M[:3]==N[:3] and M[0]==1 and M[1]==m)
    require(M[3]/N[3]-1==u>0)
    v = M[4]/N[4]-1
    require((v-4*u)*a*F == u*(a+2*F+d))
    require(moments(offsets,mu)[4]-moments(offsets,nu)[4] == h)
    p = [Q(0)]*16
    for bit in BITS:
        p[bit]=p[15^bit]=z
    p[15]=F
    p[14 if split else 13]=1-3*z
    if split:
        p[3]=p[10]=z
        p[6]=p[12]=u*(d-2*z)
        f1,f2 = {5,9},{6,12}
    else:
        p[3]=p[12]=z
        f1,f2 = {5,6,9,10},{5,9}
    up = [sum(p[j] for j in MASK if j&i==i) for i in MASK]
    ratios = [x/y for x,y in zip(M,N)]
    R = invert_up([ratios[i.bit_count()]*up[i] for i in MASK])
    q = [x-R[0]*h0/H[0] for x,h0 in zip(R,H)]
    for i in PAIRS:
        C = sum(p[15^k] for k in BITS if i&k)
        require(q[i]-p[i]==u*(C-d))
    p,q = normalise(p),normalise(q)
    require({i for i in MASK if p[i]==0}==f1|{0})
    require({i for i in MASK if q[i]==0}==f2|{0})
    split1 = {i for i in PAIRS if i not in f1 and (15^i) not in f1}
    split2 = {i for i in PAIRS if i not in f2 and (15^i) not in f2}
    require(len(split1)==len(split2)==2 and (split1!=split2)==split)
    y1=forward(p,nodes,mu)
    y2=forward(q,nodes,nu)
    require(y1[15]!=y2[15] and normalise(y1[:15])==normalise(y2[:15]))
    floor = min(r[i] for r in (p,q) for i in PAIRS if r[i])
    return floor/w**4


def main():
    for m in (Q(1,5),Q(1,2),Q(3,4),Q(9,10)):
        a0=(1-m)**(-2)-1
        for split in (False,True):
            vals=[certificate(m,k,split) for k in (64,256,1024,4096)]
            lim=float(a0)/(64*(1+int(split))*(float(a0+Q(split,2))**.5+2**.5)**2)
            print(m, "split" if split else "root",
                  [round(float(v),10) for v in vals],"limit",round(lim,10))
    print("32 collisions: exact first two moments, full support and 15-mask conditional laws.")


if __name__=="__main__":
    main()
```

</details>


### More leaves can remove the rare-singleton obstacle: seven-coordinate validation

Consider `n≥9` labelled coordinates. The latent law puts mass only on legal masks of a rooted binary tree (a clade, a clade minus one of its subclades, or empty). Unlike the four-coordinate result above, **the global empty mask may have mass**, and there is no floor on global singleton weights. Require instead that every legal exact-two mask of every projected quartet has probability at least `ε`. Assume full unfiltered, i.i.d. columns and an informative common unknown bit-error channel with `λ=1−a−b≥κ>0`. Then distinct rooted trees under these assumptions give observed laws whose maximum seven-coordinate marginal total variation is at least
`δ=κ^11 ε³/32`.
Here maximising over exactly seven coordinates also controls all smaller marginals. This bound is a sufficient separation result, not a tight exponent claim or a practical sample guarantee.

**Support markers.** For the first tree, choose a cherry `k,l` whose parent is not the root, `i` in the sibling subtree of the cherry subtree, and `j` in the opposite root side. The projected exact pair `ij` on these four labels is legal by gaining at the root and losing the cherry, so the three-coordinate event `i,j present; k absent` has probability at least `ε`. Every legal mask with that event is full outside the cherry: its gain must include both root sides, and its loss containing `k` cannot include `i`. Thus there is a disjoint quartet on which this event forces all bits to be one. For the other marker, choose a minimal clade `D` of size at least three, so `|D|=3` or `4`, with cherry `i,j` inside it. Pick `k` in its other child branch and `l` in the sibling of `D`. The projected pair `ij` is legal by gaining the cherry. Every legal support with `i present; k,l absent` must lie within `D`: a gain containing its parent would need one loss excluding both `k` and `l` while preserving `i`, impossible by the hierarchy. Therefore a disjoint quartet outside `D∪{l}` is forced empty. Such a quartet exists for `n≥9`.

**Compare two unknown channels.** Let `Δ` be the maximum observed seven-coordinate distance for models `P,Q`. For an exact pattern, form its score by multiplying `Y_i−b` on prescribed ones and `1−a−Y_j` on prescribed zeros, at the nominated channel. At the true channel, its conditional expectation is `λ^k` times the latent exact-pattern indicator, with `k` factors. Use a first-model three-bit marker scored at its own channel and, on the disjoint quartet, the score of any second-model forbidden pair at the second channel. Under the second model the expectation of the product is zero (conditional independence and a forbidden exact pair). Under the first model the marker selects a latent full or empty quartet, so the expectations, respectively, are bounded below by
`κ³ ε (1−a_P−b_Q)² (a_P−a_Q)²`,
`κ³ ε (1−a_Q−b_P)² (b_P−b_Q)²`.
Reverse the two models if needed; the two cross-channel factors sum to at least `2κ`. All product scores have absolute value at most one. Hence for `h=max(|a_P−a_Q|,|b_P−b_Q|)` one obtains `2Δ≥κ^5 ε h²`.

Distinct rooted trees differ on some rooted quartet. Take a pair legal in one and forbidden in the other, and an adjacent pair forbidden in the first. The adjacent contrast's true-channel means then differ by at least `κ³ε`. Changing its two rate inputs changes its value pointwise by at most `2h`, so `κ³ε≤2Δ+2h`. If `2Δ≥κ³ε/2` separation follows directly; otherwise `h≥κ³ε/4`, yielding the stated `δ`.

**Fixed-tree verification, not a tree-search algorithm.** For a nominated tree, list its polynomially many legal masks. At fixed rates the law of each observed marginal is linear in latent weights, and the projected-pair floor is a set of linear inequalities. Use a grid of rate pairs of mesh `O(δ)` with a sufficiently small absolute constant; rounding down preserves the informativeness constraint and changes any seven-bit marginal TV by at most seven times the mesh. Thus a linear feasibility test with TV slack at each of `O(δ^-2)` grid points implements a fixed-tree confidence decision in polynomial time in `n` and `1/δ` (large constants and exponent; no enumeration over tree proposals). A simultaneous empirical error at most `δ/4` yields fair separation; a union bound over the `C(n,7)` marginals and their `2^128` events suffices with `L≥ceil[8δ^-2 log(2^128 C(n,7)/ξ)]` raw independent columns. This uses the same columns across margins, not independence of margins. It does not apply to a dataset where the constant columns were removed.

The structural marker and score checks were independently validated: exhaustive replay of 1,785 unlabelled rooted shapes from 9 to 13 leaves and 432 exact score tables, plus a separate root replay of 400 comb, balanced and randomly split trees through 24 leaves covering 38,526 legal masks. Do not compare this sufficient statistical bound with measured biological sample sizes.


#### Eight coordinates also handle unknown retention of constants

Under the same assumptions, allow the experiment to keep every nonconstant column but retain a 000…0 or 111…1 column with its own fixed probability in `[0,1]`, independently across columns given the observed mask. That probability can be unknown and can differ between models; the number discarded is not observed. Then the same separation `δ=κ^11ε³/32` applies to the **retained** eight-coordinate marginals. This includes omitting either or both constants. It is not a claim for a filter affecting nonconstant columns or for the smaller quartet examples.

To see this, enlarge each structural three-bit marker to its four leaves and use its legal projected exact pair `I`, with adjacent forbidden comparator `J` on those leaves. The local adjacent contrast at the marker-model rates has conditional mean `λ³` times the indicator of (I) on any legal mask, since (J) is forbidden there. That exact pair forces the same disjoint quartet to be full or empty as above. Multiply by the forbidden exact-pair score of the other model on the disjoint quartet. This product is zero on both observed global constants, so its retained expectation is just its unfiltered expectation divided by the corresponding retention probability. Thus the positive lower bound cannot decrease and the other model still has zero mean. The final adjacent quartet contrast for topology discrimination also vanishes on the constants. The eight-coordinate score and its constant-deletion invariance were independently checked in 40 exact rational cases, retaining the structural marker checks from the preceding proof.

For fixed-rate verification with unknown constant-retention probabilities, let `v_X` denote each latent weight divided by the overall retention probability. Introduce two variables `c_0,c_1`, the respective discarded constant masses on that same scale. The inequalities `0≤c_b≤Σ_X v_X P(Y=b^n|X)` and equality `Σ_Xv_X−c_0−c_1=1` impose precisely the possible filtering. For any marginal its retained predicted histogram is the scaled raw mixture minus each `c_b` at the corresponding constant projected mask; every projected pair floor remains linear in `v` as `Σ_exact v≥εΣ_Xv_X`. Thus the fixed-rate step is again a linear feasibility test. Retention is at least `κ²ε` because on one legal projected pair one true one and one true zero can both be retained as their latent values. A rate grid rounded down with mesh `δεκ²/(16n)` changes full unfiltered TV by at most `n` times the mesh, and changes conditional TV by at most twice that number divided by the retention floor when compared with the same filtering. This makes the fixed-tree LP scheme polynomial also without observed counts of discarded constants. No optimality claim for its complexity or sample bound is made.


## Unknown bit errors: six-coordinate separation and sharp rarity cost

**Statistical supplement, 14 December 2026.** This sharpens the [earlier seven- and eight-coordinate bounds](#more-leaves-can-remove-the-rare-singleton-obstacle-seven-coordinate-validation) without changing the recognition problem or its status. The question is whether a different rooted tree, with **different unknown error rates**, can explain almost the same retained observations. The difficulty depends on which rare events are guaranteed to occur.

For $n\ge9$ use independent, identically distributed latent columns on a labelled rooted binary tree: each support is empty, a clade, or a clade minus one proper subclade. Before noise, each legal **exact pair (exactly two ones) on every induced quartet** has probability at least $\varepsilon$. Conditional on a column, each bit independently undergoes deletion with the same unknown probability $\alpha$ or addition with the same unknown probability $\beta$, where $\lambda=1-\alpha-\beta\ge\kappa>0$. Retain all nonconstant observed columns. An all-zero or all-one observation may be kept with its own unknown fixed probability, independently across columns. There are no discarded counts. Filtering is global: **do not filter the projections a second time**.

Let $h$ be the maximum absolute difference between the two models' deletion or addition rates. Let $\Delta_6$ be the largest total variation distance between their retained six-coordinate marginals. The main inequalities are

$$
 2\Delta_6\ge\kappa^5\varepsilon h,
 \qquad \Delta_6\ge\kappa^8\varepsilon^2/5
 \quad\text{for distinct rooted trees in the second inequality.}
$$

For fixed $n\ge9$, $\kappa=1/2$ and $0<\xi\le1/4$, the worst-case retained sample order for rooted identification is $\Theta_n(\varepsilon^{-4}\log(1/\xi))$ as $\varepsilon$ decreases. The same order holds for worst-proposal validation. Positivity on every legal full word, without a common lower bound on those words, does not remove the hard example. For the **particular strictly nested tree pairs** in the lower bound, imposing a floor on the legal exact pairs in five-leaf projections instead yields order $\varepsilon^{-2}\log(1/\xi)$. This contrast is not a theorem about every pair of trees under the five-leaf assumption.

**Reading guide.**

1. [Rate markers](#rate-markers): an eight-coordinate proof with a simple local cancellation; the markers are used again in the reconstruction algorithm.
2. [Six-coordinate bound](#six-coordinate-bound): the stronger separation theorem. Marker selection uses nine leaves, but each expectation uses only two six-coordinate tables.
3. [Fixed-size obstruction](#fixed-size-obstruction): a nested pair, an almost legal thinning, and a matching lower exponent. The constants are not matched in $n$ or $\kappa$.
4. [Nested languages](#nested-languages): exactly which tree languages nest, and why one more informative event changes this comparison.
5. [One local fit](#one-local-fit): an independent reconstruction corollary. One **nine-coordinate histogram** suffices to calibrate common rates, followed by quartets through an anchor leaf. The no-linear-program method uses the simpler rate markers, not a claim that its inputs are only six-coordinate tables.
6. [Finite certificates](#finite-certificates): five separately extractable, standard-library Python checks. The analytic arguments are necessary; the scripts do not certify the entire proof.

**Relation to earlier work.** [Wicke and Fischer](https://arxiv.org/abs/1802.02520) study persistent characters and tree determination from persistence information. [Han and Molloy](https://doi.org/10.1186/s13015-023-00248-w) prove quartet-based consistency for an unrooted target under an error and missingness model. [Bristy and Schwartz](https://doi.org/10.1093/bioadv/vbag264) study how many mutations are needed for clonal-tree reconstruction and subsampling. [Feng and El-Kebir](https://doi.org/10.1186/s13015-026-00303-2) develop combinatorial 1-Dollo inference with error correction, while [Satas, Myers and Shah](https://doi.org/10.4230/LIPIcs.WABI.2026.23) give a statistical inconsistency result for error-correction objectives in perfect phylogenies. The point of comparison here is a different, explicitly delimited experiment: a distribution over allowed masks with a quartet probability floor, two uncalibrated common error rates, and selective retention of the two observed constants. No priority or software-performance claim is intended.

There is no guarantee here for changing error rates across bits or columns, correlated errors, selective loss of nonconstant columns, or violation of the floor. These are mathematical sampling bounds, not estimates for patient data. Neither the minimum number of leaves nor the minimum marginal order is established.

### Rate markers

**Unknown bit errors after global constant-column filtering: a linear separation bound**

**Result.** On $n\ge9$ labelled leaves, eight-coordinate marginals of the retained observations suffice for uniform rooted 1-Dollo validation under a projected pair floor. Both error rates may be unknown. A difference of two overlapping quartet scores cancels two nuisance terms: the unobserved frequency of globally constant columns and the contribution from a latent bit not fixed by the marker. No latent empty-mask exclusion is required.

#### Assumptions and statement

The latent support $X$ on a rooted binary tree is empty, a clade, or a clade minus one proper subclade. The whole set counts as a clade. On every quartet, each legal projected **exact pair** has probability at least $\varepsilon>0$, before observation and filtering. Other masses need not have a floor. Given $X$, observe independent bits $Y_i$ with common deletion probability $\alpha$, addition probability $\beta$, and $\lambda=1-\alpha-\beta\ge\kappa>0$. Retain every nonconstant observation; the two globally constant observations may each be retained with any fixed probability in $[0,1]$, possibly unknown. Columns are i.i.d., with independent retention across columns. No discarded counts or waiting times are used.

Let $P,Q$ be two explanations, with their own trees, latent laws, error rates and retention probabilities. Set
$$
 h=\max(|\alpha_P-\alpha_Q|,|\beta_P-\beta_Q|),\qquad
 \Delta=\max_{|S|=8}\operatorname{TV}(P_{Y_S\mid\mathrm{ret}},Q_{Y_S\mid\mathrm{ret}}).
$$
Then
$$
 2\Delta\ge\kappa^6\varepsilon h,\qquad
 \Delta\ge\delta:=\kappa^9\varepsilon^2/5
       \quad\text{if the rooted trees differ}.                         \tag{1}
$$
This identifies the two error rates and the tree, not necessarily all retention probabilities and latent masses. Nine is a sufficient size, not a claimed threshold. The fixed-tree test below needs $O(\kappa^{-18}\varepsilon^{-4}(\log n+\log(1/\xi)))$ retained columns for error at most $\xi$. The matching lower bound in [Fixed-size obstruction](#fixed-size-obstruction) concerns the power of $1/\varepsilon$ at fixed $n,\kappa=1/2$, not the dependence on $n$ or $\kappa$.

#### 1. A three-bit marker and two overlapping quartets

Restricting a clade difference gives a clade difference, a clade or the empty set on the induced rooted tree. Conversely clades and nested clades lift via their least common ancestors. Thus the legal quartet patterns depend only on the induced quartet. Listing clades and nested differences shows a balanced quartet permits just its cherries among pairs; the comb $(a,(b,(c,d)))$ forbids exactly $ac,ad$. In particular a quartet permits at most four pairs and every legal pair has a forbidden neighbour sharing one leaf.

On the tree of $P$, choose a three-leaf set $M$ and an exact event $U=\{X\cap M=H\}$. Choose four leaves $F$ disjoint from $M$, and $k$ outside $M\cup F$. Form $C$ from $k$ and three leaves of $F$. The choices below depend on the rival tree $Q$. They use eight leaves in all.

**Deletion witness.** We need $U$ to force all of $F$ present, with $\Pr_P(U,\ k\notin X)\ge\varepsilon$, and $Q$ to forbid on $C$ some pair $I$ not containing $k$.

The following finite structural lemma is proved by exhaustive enumeration in Section 4. On any nine-leaf tree there is a quartet $C$ with **two distinct choices of $k\in C$**, each having its own $M,H,F$ as above, such that:

* $H$ is a pair on $M$, and every legal word realizing $U$ contains $F\supset C\setminus\{k\}$;
* some legal word realizes $U$ with $k$ absent.

The latter property makes $H$ a legal projected exact pair on $M\cup\{k\}$, giving the probability floor. The two triples $C\setminus\{k\}$ cover $3+3-1=5$ pairs since they share exactly one pair. The rival permits at most four, so one triple contains the required forbidden $I$. For $n>9$ apply the lemma to any induced nine-leaf tree. This restricts **latent** supports, not the filtering rule.

**Addition witness.** We need $U$ to force all of $F$ absent, with $\Pr_P(U,\ k\in X)\ge\varepsilon$, and $Q$ to forbid on $C$ a pair $I$ containing $k$.

Take a minimal clade $D$ of size at least three. Its two children each have at most two leaves, so $3\le|D|\le4$. Choose a cherry $i,k$ there, another leaf $j\in D$, and $l$ in the sibling subtree of $D$. On $M=\{i,j,l\}$ use $H=\{i\}$. Any gain containing $i$ but not contained in $D$ includes its parent. A single loss removing $j,l$ would then also remove $i$. Therefore $U$ forces the gain inside $D$; take any four leaves $F$ outside $D\cup\{l\}$. The cherry pair $ik$ on $M\cup\{k\}$ gives the floor.

On the rival five-leaf tree on $F\cup\{k\}$, some quartet containing $k$ has a forbidden pair incident to it. For a $2+3$ root split select a balanced $2+2$ containing $k$. For a $1+4$ split with $k$ the singleton, use $k$ and any three others. Otherwise use the inner four, except if $k$ is second in their comb. In that exception the five-leaf tree is $(z,(b,(k,(c,d))))$; deleting $d$ puts $k$ in a cherry of the comb and $zk$ is forbidden.

#### 2. The cancellation

For a nominal law $R$ define the exact-pattern score
$$
 Z_{S,J}^{R}(Y)=\prod_{i\in J}(Y_i-\beta_R)
                \prod_{j\in S\setminus J}(1-\alpha_R-Y_j).
$$
Under $R$, before filtering and conditional on $X$, its mean is $\lambda_R^{|S|}\mathbf1_{\{X\cap S=J\}}$. Choose either witness above, and any pair $J$ forbidden on $F$ by $Q$. Use
$$
 T=Z_{M,H}^{P}\bigl(Z_{C,I}^{Q}-Z_{F,J}^{Q}\bigr).
$$
The two quartet terms **overlap** and need not be independent: they are subtracted, not multiplied. Only the marker and their union are disjoint. Both quartet terms agree on globally constant observations, so filtering merely divides the raw mean of $T$ by retention probability. This is positive, since on one legal projected pair one specified present and one specified absent bit survive jointly with probability at least $\kappa^2$.

In fact $|T|\le1$. For $u=\max(\beta_Q,1-\beta_Q)$, $v=\max(\alpha_Q,1-\alpha_Q)$, each quartet score lies between
$-\max\{u(1-u)v^2,u^2v(1-v)\}$ and $u^2v^2$. A negative product has opposite signs in one of the two groups of like factors. The interval length is at most $\max(uv^2,u^2v)\le1$, and the marker has magnitude at most one.

Under $Q$, conditional on $X$ before filtering, both forbidden quartet terms have mean zero, so $E_{Q,\mathrm{ret}} T=0$. Under $P$ the marker selects $U$ with multiplier $\lambda_P^3$. Write
$$
 A=1-\alpha_P-\beta_Q,\quad B=1-\alpha_Q-\beta_P,\quad
 d_\alpha=\alpha_P-\alpha_Q,\quad d_\beta=\beta_P-\beta_Q .
$$
On $U$ the quartet difference has the following conditional means under $P$ before filtering:

* **Deletion:** if $k$ is present both means are $A^2d_\alpha^2$. If absent the difference is $A^2d_\alpha B-A^2 d_\alpha^2=\lambda_P A^2d_\alpha$.
* **Addition:** if $k$ is absent both means are $B^2d_\beta^2$. If present the difference is $A d_\beta B^2-B^2d_\beta^2=\lambda_P B^2d_\beta$.

Thus the absolute retained mean under $P$ is at least $\kappa^4\varepsilon A^2|d_\alpha|$ or $\kappa^4\varepsilon B^2|d_\beta|$, respectively. Use the larger discrepancy. Since $A+B=\lambda_P+\lambda_Q\ge2\kappa$, reverse the two laws and rebuild the witness if necessary so the applicable cross factor is at least $\kappa$. This gives the first part of (1) for all channel discrepancies, including one-sided errors.

Distinct rooted trees differ on some quartet pair set. Such sets identify rooted quartets, hence rooted triples, and a subset is a clade exactly when all triples of two members and one outsider group the two members. For the reverse implication take a nonclade's two members in different child branches of its least common ancestor and an outsider below it. Choose a quartet pair $ik$ legal on $P$ but forbidden on $Q$, reversing roles if needed, and an adjacent $jk$ forbidden on $P$. With fourth leaf $l$ use
$$
 g_R=(Y_i-Y_j)(Y_k-\beta_R)(1-\alpha_R-Y_l).
$$
Its raw conditional mean under $R$ is $\lambda_R^3$ times the difference of the exact pair indicators $ik-jk$. It vanishes on both constants, so $E_{P,\mathrm{ret}}g_P\ge\kappa^3\varepsilon$ and $E_{Q,\mathrm{ret}}g_Q\le0$. As $|g_R|\le1$ and $|g_P-g_Q|\le2h$, we obtain $\kappa^3\varepsilon\le2\Delta+2h$. The first bound now gives
$\Delta\ge\kappa^9\varepsilon^2/(4+2\kappa^6\varepsilon)\ge\delta$, since $\varepsilon\le1/2$.

#### 3. Sample versus computational dependence

For a preselected tree, test once using
$$
 L\ge\left\lceil8\delta^{-2}\log\bigl(2^{256}\tbinom n8/\xi\bigr)\right\rceil
$$
fresh retained columns. With probability at least $1-\xi$, every empirical eight-bit marginal has TV error strictly below $\delta/4$. Indeed TV is the largest one-sided event excess and there are $2^{256}$ events per marginal; use one-sided Hoeffding and a union bound. Accept if some feasible model on the proposed tree has every predicted retained marginal within TV $\delta/2$ of its empirical counterpart. The separation and triangle inequality exclude every wrong tree on this good event.

For a finite search round both true rates down on a grid with step $1/\lceil16n/(\delta\kappa^2\varepsilon)\rceil$. The determinant constraint is preserved. The full observation TV changes by at most $n$ times mesh by coupling, and conditioning with the same retention rule increases this bound by at most twice the reciprocal of original retention, which is at least $\kappa^2\varepsilon$. Thus all retained marginals change by at most $\delta/8$, so a true proposal still passes.

At each grid point, let $B_x$ be the raw observation law given legal word $x$. Use nonnegative scaled weights $v_x=p_x/r$ where $r$ is retention, and omitted masses $c_b$ in that scale:
$$
 0\le c_b\le\sum_x v_x B_x(b^n),\quad b=0,1;\qquad
 \sum_x v_x-c_0-c_1=1.
$$
For known omission fractions fix each $c_b$ at that fraction of its upper bound. Every projected pair floor becomes $\sum_{x:x\cap C=I}v_x\ge\varepsilon\sum_x v_x$. Predicted retained cell masses are
$$
 \sum_x v_x B_x(Y_S=y)-\sum_{b=0,1}c_b\mathbf1_{\{y=b^{|S|}\}} .
$$
Constrain absolute deviations from empirical cells to sum to at most $\delta$ per marginal using linear auxiliaries. Normalize $p_x=v_x/\sum v_x$ and take omitted fractions equal to the ratios of $c_b$ to their upper bounds (zero when undefined) to recover an actual feasible model. With $O(n^2)$ candidate words from nested clades plus the optional empty word, these grid and linear-program steps are polynomial in $n,1/\kappa,1/\varepsilon$ and rational input bit lengths for a **fixed** proposal. They do not search all tree topologies. This is a conservative bound, not a practical runtime claim; feasible floors may themselves vary with $n$.

#### 4. Finite proof and replay

Run **python3 -IBS check_nine.py**, Python 3.10+, standard library. The finite deletion lemma is computer-assisted, not a random simulation:

1. Starting with one leaf, combine every pair of rooted shapes of complementary sizes, placing the smaller child first and using recursive tuple order for equal sizes. Induction on root decomposition covers each unordered rooted binary shape exactly once. Traverse each representative to label its leaves. Arbitrary relabelling carries every support, marker and forced pattern bijectively; the rival tree is unrestricted. As a separate count, each shape contributes $9!/|\operatorname{Aut}(T)|$ labellings. Multiply child automorphism counts, doubling exactly at identical child shapes. The 46 shapes give 2,027,025 labelled trees in total, equal to $15!!$.
2. Enumerate all clades and nested differences, including the empty difference. For each three-set $M$ and pair $H$ there, intersect the supports meeting $M$ exactly in $H$ and remove $M$ to get the forced-present set. An outside $k$ not in that intersection can be absent. Record each $C$ formed by $k$ and a triple of the forced-present set when a fourth forced-present leaf exists. Stop only upon finding two different $k$'s on the same $C$. A separate loop rechecks both witnesses directly against all words. Every shape passes.
3. The checker also verifies 90 quartet/two-triple and 525 five-leaf/distinguished-singleton cases. Direct integer channel contraction checks 1,296 difference-score tables including both orientations, one-sided errors and negative cross factors. The identities for arbitrary rates are proved above. No population, patient or experimental performance conclusion is implied by the mathematical observation model.

### Six-coordinate bound

**Six-coordinate separation with a nine-leaf structural certificate**

**Claim.** Under exactly the hypotheses of [Rate markers](#rate-markers) (unknown common independent deletion/addition rates within each law; all nonconstant observations retained; globally constant observations retained with arbitrary fixed probabilities; latent masks empty, clades, or differences of nested clades; every legal projected exact quartet pair has pre-error mass at least $\varepsilon$), let
$$
 \Delta_6=\max_{|S|=6}\operatorname{TV}(P_{Y_S\mid\mathrm{ret}},Q_{Y_S\mid\mathrm{ret}}),
 \quad h=\max(|\alpha_P-\alpha_Q|,|\beta_P-\beta_Q|).
$$
For $n\ge9$ and $\lambda_R=1-\alpha_R-\beta_R\ge\kappa>0$ in both laws,
$$
  2\Delta_6\ge\kappa^5\varepsilon h,\qquad
  \Delta_6\ge\frac{\kappa^8\varepsilon^2}{4+2\kappa^5\varepsilon}
            \ge\frac{\kappa^8\varepsilon^2}{5}\ \text{for distinct rooted trees}.
$$
The nine leaves are used to choose witnesses; **only six-coordinate marginal tables** enter the bound. We do not assert that six is necessary. The gain comes from an exact two-leaf marker or a three-leaf marker paired with a cherry contrast. No estimate of the omitted count is assumed.

#### Scores and a finite structural fact

Write $A=1-\alpha_P-\beta_Q,\ B=1-\alpha_Q-\beta_P,\ d_\alpha=\alpha_P-\alpha_Q,\ d_\beta=\beta_P-\beta_Q$. For $H\subseteq M$, write
$$
 Z^R_{M,H}(Y)=\prod_{u\in H}(Y_u-\beta_R)\prod_{v\in M\setminus H}(1-\alpha_R-Y_v).
$$
Under the generating law $R$, its raw conditional expectation given $X$ is $\lambda_R^{|M|}\mathbf1_{\{X\cap M=H\}}$.
Each factor has magnitude at most one; **any product of such single-coordinate factors, even with mixed nominal rates, has range width at most one**. For values of the same sign this is immediate. For opposite signs some factor changes sign; its two magnitudes sum to one, bounding the sum of the magnitudes of the products. Thus two six-coordinate product expectations under the retained laws differ by at most $\Delta_6$ per product.

Fix any nine leaves in the tree of $P$; denote the induced tree by $T$, and the corresponding rival tree by $U$. All subsequent choices and implications concern legal words on these nine leaves only. Restriction and lifting of nested clades give precisely the induced language, as in [Rate markers](#rate-markers). Write $E$ for the exact marker event $X\cap M=H$. The following finite assertions hold for every ordered pair of trees $T,U$.

* **D.** Some marker of size three with $|H|=2$ forces three other leaves $J$ all present. An additional leaf $k$ can be absent on $E$, and $k$ belongs to a cherry in the restriction of $U$ to $C=J\cup\{k\}$.
* **A.** At least one of the following holds:
  * **A3:** the analogue of D with $|H|=1$, $J$ all absent and $k$ possibly present;
  * **A2:** a marker $M=\{i,j\},H=\{i\}$ forces four other leaves $F$ to have one common bit $v$, not necessarily fixed. A further leaf $k$ satisfies $X_k\ge v$ on $E$, and some word on $E$ has $X_k=1,v=0$.

In D and A3 the distinguished event (respectively $E,X_k=0$ and $E,X_k=1$) specifies a legal exact pair on $M\cup\{k\}$. In A2, take any $f\in F$. The event $E,X_k=1,v=0$ is equivalent, on the legal language, to the exact pair $ik$ on $M\cup\{k,f\}$. Each distinguished event therefore has probability at least $\varepsilon$, although no larger exact word is given a floor.

#### Verification of the finite fact

Run **python3 -IBS check_six.py** (Python 3.10+, standard library). The proof does not sample trees. Starting with one leaf, graft a new leaf as sibling to every possible clade, including the root, and canonically sort children. Removing one leaf and suppressing its parent reverses this construction. Thus all rooted shapes occur; set deduplication leaves 46 at size nine. Their independent orbit sum $9!/|\operatorname{Aut}(T)|$, summed over shapes, is 2,027,025. Arbitrary relabelling preserves all witnesses. The checker lists all clades and nested differences including the empty word and checks implications on the full language, not one chosen distribution.

For D or A3, record all $(J,k)$ meeting the marker conditions before testing the rival cherry. A rival clade $D'$ creates a witnessing cherry precisely when $k\in D'$ and $|J\cap D'|=1$ for some recorded pair. Indeed the restricted clade then has size two and contains $k$; conversely such a cherry lifts to a clade of the rival. Count rival trees avoiding all those clades on every nonempty subset $S$ of the nine labels. Set $f(S)=0$ if $S$ is prohibited, $f(S)=1$ for a singleton, otherwise sum $f(A)f(B)$ over all unordered nontrivial bipartitions of $S$. By root decomposition this counts exactly the avoiding trees. With no prohibitions the full count is 2,027,025. A zero count proves the marker works against **every** rival, not just against the same shape.

For D, all 46 counts are zero. For A3, 32 counts are zero. A2 is independent of the rival and holds for 45 shapes. The A2/A3 overlap is 31, so every shape is covered. The checker also verifies the quartet and five-leaf structural steps below.

#### Separation proof

For D and A3, let $i$ be the cherry mate of $k$ on $U|C$. There is $z\in J\setminus\{i\}$ for which $iz,kz$ are both forbidden on this quartet: choose the outermost leaf of a comb, or either opposite leaf on a balanced quartet. Denote the last leaf by $l$. Use
$$
  T_3=Z^P_{M,H}(Y)(Y_i-Y_k)(Y_z-\beta_Q)(1-\alpha_Q-Y_l).
$$
Although this uses seven positions in the union, expanding $Y_i-Y_k$ gives two products each on six; $Y_i$ itself is an allowed factor at nominal $\beta=0$. Consequently the difference between its two retained expectations has magnitude at most $2\Delta_6$. The entire score, not necessarily each summand, vanishes on both global observed constants.

Under $Q$, conditional on $X$ before retention, the three contrast factors have mean product $\lambda_Q^3$ times the difference of the exact pair indicators $iz-kz$, hence zero. The marker is disjoint and conditionally independent. Under $P$, conditioning likewise, the three contrast factors give
$$
  \lambda_P(X_i-X_k)(d_\beta+\lambda_P X_z)(B-\lambda_P X_l).
$$
Multiplication by the marker contributes $\lambda_P^3\mathbf1_E$. Thus in D the raw expectation equals $\lambda_P^4 A d_\alpha\Pr_P(E,X_k=0)$; in A3 it is $-\lambda_P^4 B d_\beta\Pr_P(E,X_k=1)$. Dividing by the positive retention probability only increases absolute magnitude. Positivity follows from a legal quartet pair occurring with positive mass and a specified present and absent bit both being observed correctly with probability at least $\kappa^2$.

For A2, on the five-leaf set $F\cup\{k\}$ of the rival tree, choose $C$ comprising $k$ and three leaves of $F$ with a forbidden pair $I$ incident to $k$. Such a choice always exists: on a $2+3$ split take a balanced quartet containing $k$; on a $1+4$ split an outer $k$ works with any triple, otherwise take the inner four unless $k$ is second in their comb, when deleting a terminal cherry leaf instead puts $k$ in a cherry. Let $J'$ be any rival-forbidden pair on $F$. Use
$$
   T_2= Z^P_{M,H}(Y)\big(Z^Q_{C,I}(Y)-Z^Q_{F,J'}(Y)\big).
$$
Again this is a difference of two six-coordinate products, equals zero at both globally constant observations, and has raw conditional expectation zero under $Q$. Under $P$ on $E$, if $X_k=v$, the quartet-pattern means cancel: all four latent bits agree in each quartet. Otherwise **only** $X_k=1,v=0$ is possible, and their difference is
$A d_\beta B^2-B^2d_\beta^2=\lambda_P B^2 d_\beta$.
The raw score expectation is therefore $\lambda_P^3B^2d_\beta\Pr_P(E,X_k=1,v=0)$. The order condition $X_k\ge v$ is essential here.

Use the type of witness associated with the larger of $|d_\alpha|,|d_\beta|$. Since $A+B=\lambda_P+\lambda_Q\ge2\kappa$, exchange the roles of the two laws **before choosing** the witness if necessary to make $A\ge\kappa$ for D or $B\ge\kappa$ for A3/A2. All three formulas give $2\Delta_6\ge\kappa^5\varepsilon h$.

Finally different rooted trees have different rooted quartet signatures. On a differing quartet take $iz$ legal under $P$ and forbidden under $Q$, exchanging roles if necessary, and $kz$ forbidden under $P$ adjacent to $iz$. Every legal pair has such a neighbour by the comb and balanced lists. The marker-free contrast $(Y_i-Y_k)(Y_z-\beta_R)(1-\alpha_R-Y_l)$ has retained expectation at least $\kappa^3\varepsilon$ in $P$ at $R=P$, and at most zero in $Q$ at $R=Q$. It is bounded by one and changes pointwise by at most $2h$. Thus $\kappa^3\varepsilon\le2\Delta_6+2h$, giving the stated tree bound since $\varepsilon\le1/2$.

**Statistical consequence.** The fixed-proposal feasibility test of [Rate markers](#rate-markers) now uses six-coordinate tables, $\delta=\kappa^8\varepsilon^2/5$, and $L\ge\lceil8\delta^{-2}\log(2^{64}\binom n6/\xi)\rceil$ fresh retained columns. A one-sided Hoeffding bound on every event in every marginal makes its empirical TV error below $\delta/4$ with probability at least $1-\xi$. Accept a model within $\delta/2$ on every such table. The same rate-grid rounding and fixed-rate linear program work with this $\delta$. This matches the fourth power of $1/\varepsilon$ in [Fixed-size obstruction](#fixed-size-obstruction) at fixed $n\ge9,\kappa=1/2$; it does not establish optimal dependence on $n$, on $\kappa$, or minimality of the marginal order.

### Fixed-size obstruction

**A matching fourth-power lower bound for fixed larger trees with unknown errors**

**Statistical experiment.** Each latent support is a nonempty clade or a clade minus one proper subclade of a rooted binary tree on $n\ge4$ labelled leaves. Require probability at least $\varepsilon$ on **each legal projected exact pair in each quartet**, not necessarily on every full-tree support. Conditional observations use a common unknown deletion rate $\alpha$ and addition rate $\beta$, independently on all bits, with $\lambda=1-\alpha-\beta\ge1/2$. Columns are i.i.d. Keep every observed nonconstant column. Each of the two global constants may be retained with any fixed probability in $[0,1]$, independently across columns. The observer sees retained columns only, not numbers rejected or waiting times.

For a fixed proposed tree require false certification probability at most $0<\xi\le1/4$ under each wrong law and certification by retained column $L$ with probability at least $1-\xi$ under each correct law. No extra information about the generating law is available. The following lower bound holds even with full positive latent support and the **same known retention rule** under both hypotheses. It also applies to mandatory identification with either error at most $\xi$.

Let $Z$ be any rooted binary tree on the other $n-2$ leaves, with two new labels $a,b$. Set
$$
 B=((a,b),Z),\qquad C=(a,(b,Z)).
$$
Let $m$ be the number of legal nonempty supports on $B$. For the fixed proposal $B$ and $0<\varepsilon\le1/(8m)$,
$$
 L\ \ge\ \frac{\log(1/[4\xi(1-\xi)])}
                    {144\,5^n\,m^2 n^2\,\varepsilon^4}.             \tag{1}
$$
Together with the separation for $n\ge9$ in [Rate markers](#rate-markers) and its six-coordinate strengthening in [Six-coordinate bound](#six-coordinate-bound), this gives worst-proposal sample order $\Theta_n(\varepsilon^{-4}\log(1/\xi))$ for each fixed such $n$, as $\varepsilon$ decreases. The statement does not match dependence on $n$; in particular (1) loses an exponential factor. It is not an all-legal-mask floor lower bound or a clinical sample recommendation.

#### Nested supports and an almost legal thinning

The legal supports of $B$ are contained in those of $C$: the only lost clade $ab$ is still legal as the whole tree minus $Z$, its proper nonempty differences are singletons, and subtracting it from the root gives the clade $Z$. The two trees have identical induced quartets unless both $a,b$ are selected. On $a,b,c,d$, $c,d\in Z$, the respective quartets are $((a,b),(c,d))$ and $(a,(b,(c,d)))$, so the only additional projected pairs on $C$ are $bc,bd$. Each legal quartet pair lifts to a legal full-tree word by lifting nested clades via their least common ancestors.

Let $x_*=\{b\}\cup Z$, using $Z$ also for its leaf set. Give every legal nonempty word on $B$ mass $2\varepsilon$ and add $1-2m\varepsilon$ to $x_*$, legal by losing $a$ from the whole tree. Call this law $p$. Thin each present bit independently at deletion probability $t=2\varepsilon$, obtaining a law $f$. Since $m\ge n$ by the singletons, $1-nt\ge3/4$. Without any deletion, every $B$-word retains at least $3\varepsilon/2$ mass. For every $k\in Z$, deleting only $k$ from the extra $x_*$ component contributes at least
$$
 (1-2m\varepsilon)t(1-t)^{n-2}\ge9\varepsilon/8
$$
to $\{b\}\cup(Z\setminus\{k\})$, legal on $C$ by loss of $k$ from its $b\cup Z$ clade. Taking $k=d$ or $k=c$ supplies every additional projected pair just listed.

Every single deletion from $x_*$ is legal on $C$, since deleting $b$ gives $Z$ too. Hence the mass $d$ of $f$ outside the legal **nonempty** $C$-words satisfies
$$
 0<d\le\binom{n-1}{2}t^2 + (2m\varepsilon)nt
       \le6mn\varepsilon^2\le3/32 .
$$
For the extra $x_*$ component a violation requires at least two deletions; for the background, at least one. The empty mask has positive mass after thinning. Move all of this illegal mass $d$ uniformly onto the legal nonempty $C$-words, obtaining $q$. No legal mass decreased. Thus both laws are fully supported on their own nonempty languages, satisfy every projected pair floor, and $\operatorname{TV}(f,q)=d$.

#### Two interior channels and the cost of testing

For the single-bit channel $K(\alpha,\beta)=\left(\begin{smallmatrix}1-\beta&\alpha\\\beta&1-\alpha\end{smallmatrix}\right)$, take
$$
 G=K(1/5,1/5),\qquad F=G K(t,0)=K(1/5+3t/5,1/5).
$$
Both determinants are at least $1/2$ since $t\le1/(4m)\le1/16$. Observe $p$ through $F$ and $q$ through $G$. The raw laws $P=F^{\otimes n}p=G^{\otimes n}f,\ Q=G^{\otimes n}q$ have TV at most $d$ and every cell at least $5^{-n}$. Consequently their affinity $\rho=\sum_y\sqrt{P_y Q_y}$ satisfies
$$
 1-\rho=\frac12\sum_y\frac{(P_y-Q_y)^2}{(\sqrt{P_y}+\sqrt{Q_y})^2}
 \le 5^n d^2/4 .
$$
The positive and negative parts of $P-Q$ each have mass at most $d$, so their total squared norm is at most $2d^2$.

Let $w_y$ be the common probability of retaining $y$, and $r,s$ the two total retention probabilities. Both are at least $8/25$: conditional on any input to $G^{\otimes n}$, the first two output bits differ with probability at least $2(1/5)(4/5)$. For retained affinity $\rho_*$,
$$
 2\sqrt{rs}\,(1-\rho_*)
 \le(\sqrt r-\sqrt s)^2+2\sqrt{rs}\,(1-\rho_*)
 =\sum_y w_y(\sqrt{P_y}-\sqrt{Q_y})^2\le2(1-\rho).
$$
Thus $1-\rho_*\le 5^n d^2$. Also $1-\rho_*\le\operatorname{TV}_*\le d/\max(r,s)\le75/256<1/2$: if $r\ge s$, sum the positive parts of $w_y(P_y/r-Q_y/s)$, bounded by $w_y(P_y-Q_y)_+/r$, and reverse roles otherwise. Hence
$$
 -2\log\rho_*\le4(1-\rho_*)\le144\,5^n m^2 n^2\varepsilon^4 .
$$
Certification by $L$ must separate the two product laws in TV by at least $1-2\xi$. Cauchy–Schwarz bounds this by $\sqrt{1-\rho_*^{2L}}$, yielding (1). This is a lower bound on a retained-column horizon, not on expected stopping time.

**Replay.** Run **python3 -IBS check_nested_lower.py** with Python 3.10+ and the standard library. Integer arithmetic checks all unlabelled shapes of $Z$ for $4\le n\le10$ and two representatives for $n=13$, two floor choices per shape and five retention rules. The general construction and Hellinger inequalities are analytic; the checks do not extrapolate from a simulation.

### Nested languages

**Strictly nested tree languages: the fourth-power obstruction needs a weak floor**

**Scope.** Let $L(T)$ be the nonempty clades and nonempty differences of nested clades of a labelled rooted binary tree $T$. The whole leaf set is a clade. The experiment is that of [Fixed-size obstruction](#fixed-size-obstruction): common unknown bit-deletion and bit-addition probabilities $\alpha,\beta$ within a law, independent bit errors given the latent mask, $\lambda=1-\alpha-\beta\ge\kappa>0$, i.i.d. columns. Keep every nonconstant observation; independently retain each global constant with any fixed probability, possibly unknown and unequal. Only retained observations are used.

For any **fixed pair** of trees with $L(B)\subsetneq L(C)$ on $n\ge5$ leaves, suppose every legal exact pair on each **five-leaf** latent projection has mass at least $\varepsilon$. This holds in particular if each legal full-tree word has mass at least $\varepsilon$. Two bounded scores involving the same five coordinates separate $B$ from $C$ by $\kappa^3\varepsilon$, uniformly in the unknown channels and constant retention rules. At fixed $n$, $0<\kappa<1$ the worst-case retained sample order for this pair is $\Theta_{n,\kappa}(\varepsilon^{-2}\log(1/\xi))$ for $0<\xi\le1/4$ as $\varepsilon$ decreases. The result is **not** an upper bound for nonnested pairs or for all-tree inference.

#### Which languages can nest?

For $n\ge4$, strict inclusion holds exactly for

$$
 B=((a,b),Z),\qquad C=(a,(b,Z)),
$$

up to labelling, where $Z$ is the same rooted binary tree on the other leaves.

To prove necessity, restriction of a clade to selected leaves is empty or a clade on the induced rooted tree; proper nested differences restrict accordingly. Conversely, lift any nonempty restricted clade to its least common ancestor on the full tree (a singleton lifts to its own leaf). A proper nested pair lifts to a proper nested pair since the two least common ancestors are comparable and have distinct restrictions. Thus full-language inclusion implies inclusion of legal exact pairs on every quartet.

On a balanced quartet just the two cherries are legal pairs; on a comb $(a,(b,(c,d)))$ every pair except $ac,ad$ is legal. In either signature the unique complementary pair of legal pairs gives the unrooted split, and a comb signature determines the rooted comb uniquely. Hence all unrooted quartet splits agree. They determine the unrooted binary tree: two leaves form a cherry exactly if every quartet containing them groups them together. For noncherries one may choose outside leaves off the two distinct internal vertices adjacent to the endpoints of their path. Delete one leaf of a common cherry, apply induction, and reinsert as its sibling (three leaves give the unique base).

The two roots must subdivide distinct edges $e,f$ of this same unrooted tree. Delete $e$ and let $A$ be the side containing $f$. It has at least two leaves. If it has at least three, the endpoint $v$ of $e$ on this side has two forward branches. Choose one leaf beyond $f$ viewed from $v$, one in the other forward branch at $v$, a third distinct leaf anywhere in $A$, and one leaf $b_0$ across $e$. Both $e$ and $f$ separate selected leaves, and $v$ remains degree three in the selected subtree. The first root projects onto the pendant edge of $b_0$, giving a comb with $b_0$ outermost. The second root cannot project onto that edge: $f$ lies strictly on the other side of the surviving vertex $v$. The first comb signature cannot be contained in a different signature, a contradiction. Thus $A$ has two leaves and $f$ is one of their pendant edges, as claimed.

Conversely, when moving from $B$ to $C$ only the clade $ab$ is lost. It remains legal as the full set minus $Z$; its nonempty proper differences are singletons; subtracting it from the root gives $Z$. All other old supports stay legal. A quartet on $a,b$ and two leaves from $Z$ acquires two additional legal pairs, giving strictness by the restriction and lifting argument.

#### An observable five-bit witness

Choose three leaves in $Z$, relabelled so the induced rooted triple is $(k,(i,j))$. For $t=0,1$ use

$$
 g_t(Y)=(Y_b-Y_a)(Y_k-Y_i)(t-Y_j).
$$

Both scores have absolute value at most one and vanish on the global observed constants. On $B$, any legal mask with $X_a\ne X_b$ has all of $Z$ absent or all present: a gain inside the cherry cannot include $Z$, and a gain at the root separating the cherry must lose one of its leaves. Thus both expected scores are zero by conditional independence.

On $C$, evaluate the affine score at the unknown $t=1-\alpha_C$. Its raw conditional mean is

$$
 \lambda_C^3(X_b-X_a)(X_k-X_i)(1-X_j).
$$

If $X_a=1,X_b=0$ then all of $Z$ is present or absent (the loss is $b$ or the clade $b\cup Z$). If $X_a=0,X_b=1$ and the triple is mixed, the missing triple leaves are the restriction of a single lost clade in $Z$. A negative contribution would require $X_i=1,X_j=X_k=0$, i.e. the nonclade $jk$ as the missing pair. A positive contribution occurs exactly at $X\cap\{a,b,i,j,k\}=\{b,k\}$. This is legal: gain $b\cup Z$ and lose the clade of the least common ancestor of $i,j$. Its probability is at least $\varepsilon$ under the stated floor. The argument would also allow latent empty mass.

Conditioning on retention divides each raw mean by its law's retention probability, because the scores vanish on both global constants. Consequently the affine combination $(1-\alpha_C)E_Cg_1+\alpha_C E_Cg_0$ is at least $\kappa^3\varepsilon$ and **one of the two observable endpoint means** is at least as large. No rate estimate or data-dependent choice of the five leaves is necessary. The five-coordinate retained laws therefore have total variation distance at least $\kappa^3\varepsilon/2$.

Choose $C$ if either sample mean is at least $\kappa^3\varepsilon/2$, otherwise choose $B$. The one-sided Hoeffding inequality and a union bound suffice for both errors to be at most $\xi$ once

$$
 L\ge \left\lceil 8\kappa^{-6}\varepsilon^{-2}\log(2/\xi) \right\rceil .
$$

#### Matching lower bound for this fixed pair

Let $r=|L(C)\setminus L(B)|$, $m=|L(C)|$, $p$ uniform on $L(B)$ and $q$ equal to $(1-r\varepsilon)p$ plus mass $\varepsilon$ on each of the $r$ added words. For $\varepsilon\le1/m$ every legal full word has mass at least $\varepsilon$ in its own law. Take common addition and deletion probability $e=(1-\kappa)/4$ and any **common** retention rule of the specified type. Write $h=2e(1-e)>0$. The raw laws $P,Q$ have every cell at least $e^n$, TV at most $r\varepsilon$, and retention probabilities $s,t$ at least $h$ (the first two observed bits differ with at least this probability).

Writing $\rho=\sum_y\sqrt{P_yQ_y}$, the positive and negative parts of $P-Q$ each sum to at most $r\varepsilon$, so

$$
 1-\rho\le\frac{\sum_y(P_y-Q_y)^2}{8e^n}\le\frac{r^2\varepsilon^2}{4e^n}.
$$

For retained affinity $\rho_*$, weighting squared square-root differences by the common retention probabilities gives $(\sqrt s-\sqrt t)^2+2\sqrt{st}(1-\rho_*)\le2(1-\rho)$. Thus $1-\rho_*\le r^2\varepsilon^2/(4he^n)$, less than $1/2$ for sufficiently small $\varepsilon$ at fixed $n,\kappa$. The product-law TV bound $1-2\xi\le\sqrt{1-\rho_*^{2L}}$ for a successful test now implies

$$
 L\ge\frac{he^n}{r^2\varepsilon^2}\log\frac{1}{4\xi(1-\xi)},
$$

using $-2\log\rho_*\le4(1-\rho_*)$. No sharp dependence on $n$ is claimed.

**Why this matters.** [Fixed-size obstruction](#fixed-size-obstruction) requires a floor only on legal *quartet* pairs. Its construction need not give order-$\varepsilon$ mass to the five-leaf marker here. A floor on that one extra projected event already precludes its fourth-power difficulty for the specified nested comparison. The argument says nothing about a universal five-leaf recovery rule for nonnested pairs.

### One local fit

**One local calibration suffices to reconstruct the full rooted tree**

**Corollary of the marker lemma and rate bound in [Rate markers](#rate-markers).** There is no need to fit a candidate topology on all $n$ leaves. Calibrate the two common rates on one fixed nine-leaf subset, then recover all rooted triples using quartets through one anchor. Two calibration choices are given below. The first directly uses the separation theorem. The second avoids both linear programming and topology search.

#### Model and guarantee

Take $n\ge9$ labelled leaves. The latent support is empty, a clade, or a clade minus one proper subclade of a rooted binary tree. Every legal projected exact pair on every quartet has latent probability at least $\varepsilon>0$. Conditional on the latent support, observe independent bits with unknown common deletion and addition probabilities $\alpha,\beta\ge0$, with $\lambda=1-\alpha-\beta\ge\kappa>0$. Retain every nonconstant observation. The two global constants may each be retained with an unknown fixed probability in $[0,1]$. Columns are i.i.d. and retention is independent across columns. There are no observed discarded counts or waiting times.

Choose any fixed nine leaves $S$ and an anchor leaf before looking at data. Put $\mu=\kappa^3\varepsilon$, $m=\binom{n-1}3$. Choose the calibration method before sampling:

* Method A (local model fit): $t=\kappa^9\varepsilon^2/64$.
* Method B (score constraints): $t=\kappa^9\varepsilon^2/256$.

It suffices to use
$$
 L\ \ge\ \left\lceil\max\left\{
 \frac{\log(2^{513}/\xi)}{2t^2},\quad
 \frac{32}{\mu^2}\log\frac{48m}{\xi}
 \right\}\right\rceil
$$
fresh retained columns for unconditional probability of exact tree recovery at least $1-\xi$, $0<\xi<1$. Abort or abstain on any undefined or inconsistent reconstruction; abstention counts as failure. No split sample is required. The term of order $\varepsilon^{-4}$ is paid only once; the term involving $\log n$ has order $\varepsilon^{-2}$. This is a sufficient sample bound; the admissible floor may itself depend on $n$.

#### Why one local law is valid

Project the latent support onto $S$. Clades restrict to induced clades or the empty set, and differences of nested clades remain legal or empty. The quartet pair floors within $S$ are unchanged. A projected empty outcome is allowed. It is essential not to impose its absence.

Before filtering, the projected noisy law $B$ is therefore a nine-leaf law with the same bit rates. If a nine-bit outcome is nonconstant it is certainly retained. Each local constant $b^9$ has effective retention $\tau_b=\Pr(\text{global retention}\mid Y_S=b^9)$, taking any value if the conditioning event has probability zero. Thus the retained local law is exactly $B(y)\tau_y/\sum_z B(z)\tau_z$, with $\tau_y=1$ for nonconstants. This is a statement about the **marginal observation law**, not a claim of independence from the hidden support after conditioning. The global retention decision is not applied a second time.

Let $E$ be the event that the empirical retained law on $S$ has TV error strictly below $t$. The largest one-sided excess over $2^{512}$ events equals TV, so one-sided Hoeffding gives $\Pr(E^c)\le2^{512}\exp(-2Lt^2)\le\xi/2$.

#### A. A direct finite model fit

Search the labelled rooted trees on these nine leaves only (2,027,025 possibilities), and a grid for each rate of step $1/\lceil18/(t\kappa^2\varepsilon)\rceil$, enforcing nonnegative rates of sum at most $1-\kappa$. Seek any feasible model within retained nine-bit TV $2t$ of the empirical law. At fixed rates and tree this is a linear program:

* Let $B_x$ be the raw observation law given legal word $x$, including the empty word. Use nonnegative $v_x=p_x/r$ with latent weights $p_x$ and retention probability $r$. For omissions set $0\le c_b\le\sum_x v_xB_x(b^9)$, $b=0,1$, and $\sum_xv_x-c_0-c_1=1$.
* Each latent projected pair floor becomes $\sum_{x:x\cap C=I}v_x\ge\varepsilon\sum_xv_x$. The predicted retained law is $\sum_xv_xB_x(y)-\sum_b c_b\mathbf1_{\{y=b^9\}}$. Constrain total absolute error at most $4t$ with linear auxiliaries.
* Conversely normalize $p_x=v_x/\sum v_x$ and take omitted fractions equal to the ratios of $c_b$ to their upper bounds (zero when undefined). These realize the fitted law.

The true local retention is at least $\kappa^2\varepsilon$ by preserving one present and one absent bit of a legal projected pair. Rounding both rates down preserves the determinant bound and changes raw nine-bit TV by at most nine times mesh via coupling. With the same local $\tau_b$, conditioning increases this bound by at most twice the reciprocal of the original retention: the numerator event and the denominator each change by at most the raw TV. Hence the retained TV change is at most $t$. The rounded true model passes on $E$.

Any passing fit has TV distance at most $3t$ from truth, hence so do its eight-bit marginals. By the first inequality of (1) in [Rate markers](#rate-markers) the fitted error $h=\max(|a-\alpha|,|b-\beta|)$ satisfies
$$
 h\le6t/(\kappa^6\varepsilon)=3\mu/32<\mu/8.
$$
Here and below $a,b$ denote the fitted deletion and addition rates.

#### B. A fit without a topology search

On $S$, consider rates $a,b$ on a grid with step $1/\lceil8/t\rceil$, again nonnegative with sum at most $1-\kappa$. For a quartet $C$ and pair $I$ use
$$
 V_{C,I}=\prod_{i\in I}(Y_i-b)\prod_{j\in C\setminus I}(1-a-Y_j).
$$
For adjacent quartets $C,F$ (three common leaves) and a pair $J$ in $F$, compute
$$
 D(C,I;F,J)=\max_{M}\sum_{y\in\{0,1\}^3}
 \left|\widehat E[\mathbf1_{\{Y_M=y\}}(V_{C,I}-V_{F,J})]\right|
$$
over three-sets $M\subseteq S\setminus(C\cup F)$. Call a pair $I$ **good** on $C$ if for every adjacent $F$ there is a $J$ with $D(C,I;F,J)\le3t$. Retain a rate pair only when:

1. every quartet has at least two good pairs;
2. for each five-set and each distinguished leaf in it, some quartet in that five-set has a good pair containing that leaf.

Choose a retained rate pair minimizing $a+b$, breaking ties arbitrarily. Good pairs are auxiliary constraints, not declarations of forbidden status.

**Feasibility.** At true rates, if $I,J$ are forbidden on the true respective quartets, both quartet scores have zero conditional mean given the latent support before filtering. Their difference vanishes on observed constants, so it also has retained mean zero multiplied by any function of the disjoint $Y_M$. For each fixed $M$ the sum of absolute values above is the supremum of the signed expectation over such multipliers bounded by one. The difference of quartet scores has magnitude at most one: two scores of like sign differ by at most one; for opposite signs, align their two positive-designated factors and their two negative-designated factors. Some corresponding factors have opposite signs, with magnitudes summing to one, and all remaining factors have magnitude at most one. This argument also covers zeros.

Thus on $E$, empirical error for each signed expectation is at most $2t$. Rounding both true rates down changes each quartet product by at most four times mesh, hence their difference by at most $t$. All truly forbidden pairs are good at the rounded rates. The two requirements follow from the quartet and five-leaf rival lemmas of [Rate markers](#rate-markers). In particular the chosen $a+b\le\alpha+\beta$.

**Accuracy.** Use the true deletion markers of [Rate markers](#rate-markers). On their common $C$, their two triples cover five of the six possible pairs. At least one good pair $I$ lies in a triple by condition 1. For its corresponding $F$ choose the $J$ in the definition of good. For the true addition marker, use condition 2 on its $F\cup\{k\}$ to select a good pair $I$ containing $k$, then choose its $J$ on $F$. No consistency of the good pairs with one putative topology is needed.

For either choice multiply the difference by the true three-bit exact-pattern score $Z_{M,H}$ of the marker, a function of $Y_M$ bounded by one. Its empirical absolute expectation is at most $3t$; here this means the absolute value of the empirical mean, not the mean absolute value. Hence its population retained mean has magnitude at most $5t$ on $E$. The cancellation identities of [Rate markers](#rate-markers) under the **true law only** use just the incidences of $k$ in $C,I$ and the fact that $J$ is a pair. With $A=1-\alpha-b,\ B=1-a-\beta$, they give
$$
 \kappa^4\varepsilon A^2|\alpha-a|\le5t,\qquad
 \kappa^4\varepsilon B^2|\beta-b|\le5t.
$$
Because $a+b\le\alpha+\beta$, at least one of $A,B$ is at least $\lambda\ge\kappa$. If it is $A$, then $|\alpha-a|\le5t/(\kappa^6\varepsilon)<\kappa/2$ and $B=\lambda+\alpha-a\ge\kappa/2$; interchange roles otherwise. Therefore
$$
 h\le20t/(\kappa^6\varepsilon)=5\mu/64<\mu/8.
$$

#### Global recovery using the same data

Examine the $m$ quartets through the fixed anchor. Every rooted triple occurs in one of them. For each pair $ik$ use all adjacent comparisons to $jk$, writing $l$ for the remaining leaf:
$$
 g_{ik,jk}(a,b)=(Y_i-Y_j)(Y_k-b)(1-a-Y_l).
$$
At true rates its raw mean is $\lambda^3$ times the difference of the projected exact pair probabilities. Its retained mean is the raw mean divided by global retention, since it vanishes on both global constants. A forbidden pair has no positive true comparison. Every legal pair has an adjacent forbidden competitor, giving mean at least $\mu$.

There are 12 unordered adjacent comparisons per quartet and reversal changes the sign. For the scores at the **fixed true rates** Hoeffding for $[-1,1]$ gives absolute empirical error below $\mu/4$ for all of them except with probability at most $24m\exp(-L\mu^2/32)\le\xi/2$. At every observation the fitted-rate score differs from its true-rate value by at most $2h<\mu/4$ on $E$. These events can be intersected without any independence assumption. Thus declaring $ik$ legal iff some fitted empirical contrast exceeds $\mu/2$ reconstructs all these quartet pair sets with probability at least $1-\xi$.

The pair sets determine rooted quartets: a balanced quartet permits its cherries and a comb forbids its two outer-leaf/cherry pairs. Extract all rooted triples by deletion. The leaf set below the least common ancestor of $i,j$ is exactly
$$
 \{i,j\}\cup\{k\notin\{i,j\}:\text{the triple does not group }i,j\}.
$$
Indeed an outsider gives $ij\mid k$, whereas an insider lies in one of the two child branches and groups with its member. These sets plus all singleton leaves yield precisely the clades; link each to its minimal strict superset. Reject invalid or inconsistent signatures or clade families.

The local search has fixed dimension independent of $n$. Method B needs $O(t^{-2})$ rate candidates, each a finite nine-leaf calculation using the histogram; Method A uses the stated grid and linear programs instead. Global scores take $O(Ln^3)$ direct updates. These bounds are polynomial in input size and reciprocal margins for rational inputs, not claims of practical running times. Only one simple choice of constants is given.

**Replay.** Run **python3 -IBS check_one_fit.py** and **python3 -IBS check_nine.py** using Python 3.10+ and the standard library. The former checks local retention and scoring identities plus reconstruction from anchor quartets. The latter proves the finite marker lemma. The coverage argument and grid bounds are analytic.

### Finite certificates

Save the five Python blocks below under the indicated filenames in one directory. The original section filenames in checker docstrings refer to the corresponding sections above. The following optional extraction command takes the complete note as its argument and writes **only** these five files to a new directory. It does not run them. Review each file before running it with **python3 -IBS** on Python 3.10 or later.

```sh
python3 -IBS - j-a-martins-1.md <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text(encoding='utf-8')
names = {'check_nine.py', 'check_six.py', 'check_nested_lower.py',
         'check_nested_scope.py', 'check_one_fit.py'}
blocks = re.findall(r'^#### Calibration replay: (check_\w+\.py)\n\n```python\n(.*?)^```$', s, re.M | re.S)
if len(blocks) != len(names) or {k for k, _ in blocks} != names:
    raise ValueError('missing or repeated calibration certificate')
folder = Path('calibration-replay')
folder.mkdir()
for name, code in blocks:
    (folder / name).write_bytes(code.encode('utf-8'))
PY
```

A clean replay should report the following:

| File | Finite check |
|---|---|
| check_nine.py | 46 shapes, 2,027,025 labelled trees by orbit count; 90 quartet and 525 five-leaf cases; 1,296 exact score tables. |
| check_six.py | 46 shapes pass deletion; addition holds via 45 two-marker shapes and 32 three-marker shapes, 31 in both. The subset recurrence counts all 2,027,025 labelled rivals before exclusions. |
| check_nested_lower.py | 98 latent-law pairs, 16,414 quartets and 490 retention comparisons. |
| check_nested_scope.py | 15, 105, 945 and 10,395 labelled trees for sizes four to seven, with 12, 60, 450 and 4,410 strict ordered inclusions; 1,716 score checks. |
| check_one_fit.py | 1,714 tree/anchor reconstructions, 400 projection/filter/rounding cases, and a population fixture accepting the true rate pair and rejecting the specified wrong pair. This is not a finite-sample implementation benchmark. |

#### Calibration replay: check_nine.py

```python
"""Exact finite part of NINE.md. Python 3.10+, standard library."""
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod


def need(condition):
    if not condition:
        raise ArithmeticError("nine-leaf certificate failed")


def bits(x):
    while x:
        a = x & -x
        yield a
        x ^= a


@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple((a, b) for k in range(1, n//2+1)
                 for a in shapes(k) for b in shapes(n-k)
                 if 2*k != n or a <= b)


def aut(t):
    if not t:
        return 1
    a, b = t
    return aut(a)*aut(b)*(2 if a == b else 1)


def clades(t, labels):
    labels = iter(labels)
    result = set()

    def visit(node):
        if not node:
            s = next(labels)
        else:
            s = visit(node[0]) | visit(node[1])
        result.add(s)
        return s

    visit(t)
    return frozenset(result)


def legal(cl):
    return cl | {a ^ b for a in cl for b in cl if a & b == b}


def search(words, root):
    # M=three marker leaves, I=required pair on M.
    # common=all outside leaves forced present whenever X meets I on M.
    first = {}
    for m in map(sum, combinations(bits(root), 3)):
        for i in map(sum, combinations(bits(m), 2)):
            common = root ^ m
            for x in words:
                if x & m == i:
                    common &= x
            if common.bit_count() < 4:
                continue
            for k in bits(root & ~(m | common)):
                for t in map(sum, combinations(bits(common), 3)):
                    c = t | k
                    f = t | min(bits(common ^ t))
                    old = first.setdefault(c, (m, i, k, f))
                    if old[2] != k:
                        return c, old, (m, i, k, f)
    raise ArithmeticError("missing deletion markers")


def structural():
    n = 9
    root = (1 << n)-1
    family = shapes(n)
    need(len(family) == len(set(family)) == 46)
    total = 0
    for tree in family:
        need(factorial(n) % aut(tree) == 0)
        total += factorial(n)//aut(tree)
        words = legal(clades(tree, bits(root)))
        need(0 in words)
        c, first, second = search(words, root)
        need(c.bit_count() == 4 and first[2] != second[2])
        # Replay each witness directly on every legal word.
        for m, i, k, f in (first, second):
            need(m.bit_count() == 3 and i.bit_count() == 2 and i & m == i)
            need(f.bit_count() == 4 and not m & (f | k) and not k & f)
            need(k.bit_count() == 1 and k & c and (c ^ k) & f == c ^ k)
            matches = [x for x in words if x & m == i]
            need(any(not x & k for x in matches))
            need(all(x & f == f for x in matches))
    need(total == prod(range(1, 2*n-2, 2)))
    print(len(family), "shapes;", total, "labelled trees by orbit count; deletion markers passed")


def labelled(n):
    labels = [1 << j for j in range(n)]
    result = {clades(t, p) for t in shapes(n) for p in permutations(labels)}
    need(len(result) == prod(range(1, 2*n-2, 2)))
    return result


def rivals():
    pairs = set(map(sum, combinations(bits(15), 2)))
    triples = tuple(map(sum, combinations(bits(15), 3)))
    signatures = set()
    checked = 0
    for cl in labelled(4):
        present = pairs & legal(cl)
        missing = pairs - present
        signatures.add(frozenset(present))
        need(all(any((i & j).bit_count() == 1 for j in missing) for i in present))
        for a, b in combinations(triples, 2):
            need(any(j & a == j or j & b == j for j in missing))
            checked += 1
    need(len(signatures) == 15 and checked == 90)
    print(checked, "quartet/two-triple cases: passed")
    checked = 0
    for cl in labelled(5):
        words = legal(cl)
        for a in bits(31):
            need(any(all((x & (a | sum(t))) != (a | z) for x in words)
                     for t in combinations(bits(31 ^ a), 3) for z in t))
            checked += 1
    need(checked == 525)
    print(checked, "five-leaf/distinguished-singleton cases: passed")


def tensor(values, a, b, d):
    # Unnormalised conditional expectation over all 256 raw observations.
    v = values
    for j in range(8):
        bit = 1 << j
        v = [(a if x & bit else d-b) * v[x & ~bit] +
             (d-a if x & bit else b) * v[x | bit] for x in range(256)]
    return v


@cache
def score(m, i, a, b, d):
    return tuple(prod(((d if y & t else 0)-b if i & t else
                       (0 if y & t else d)-a) for t in bits(m)) for y in range(256))


def check_scores():
    # M=bits 0:2, k=bit 3, F=bits 4:7. C replaces the last bit of F by k.
    m, k, f, c = 7, 8, 240, 120
    d = 10
    channels = [(0, 0), (0, 3), (3, 0), (3, 4), (2, 7), (8, 1)]
    count = 0
    for (a, b), (u, v) in product(channels, repeat=2):
        for i in map(sum, combinations(bits(c), 2)):
            deletion = not i & k
            pair = 3 if deletion else 1
            marker = score(m, pair, a, b, d)
            cross = (d-a-v)**2*(a-u) if deletion else (d-u-b)**2*(b-v)
            for j in map(sum, combinations(bits(f), 2)):
                q1, q2 = score(c, i, u, v, d), score(f, j, u, v, d)
                values = [g*(x-y) for g, x, y in zip(marker, q1, q2)]
                need(values[0] == values[-1] == 0)
                need(max(map(abs, values)) <= d**7)
                p, q = tensor(values, a, b, d), tensor(values, u, v, d)
                for x in range(256):
                    if x & c != i and x & f != j:
                        need(q[x] == 0)
                    if x & m != pair:
                        need(p[x] == 0)
                    elif x & f == (f if deletion else 0):
                        fires = bool(x & k) != deletion
                        need(p[x] == d**8*(d-a-b)**4*cross*int(fires))
                count += 1
    need(count == 1296)
    print(count, "eight-bit difference-score tables: passed")


if __name__ == "__main__":
    structural()
    rivals()
    check_scores()
```

#### Calibration replay: check_six.py

```python
"""Finite proof of the six-coordinate structural lemma; no external data."""
from functools import lru_cache
from itertools import combinations
from math import prod

def need(ok):
    if not ok:
        raise ArithmeticError("independent marker audit failed")


# Attach a fresh leaf above each node, including the root, and re-canonicalize.
@lru_cache(None)
def graft(t):
    out={tuple(sorted(((),t)))}
    if t:
        for i in (0,1):
            for u in graft(t[i]):
                out.add(tuple(sorted((u,t[1-i]))))
    return frozenset(out)


def cluster_words(t):
    leaves=[]
    def all_below(node):
        if not node:
            leaves.append(1<<len(leaves))
            b=leaves[-1]
            return b,{b}
        a,s=all_below(node[0])
        b,r=all_below(node[1])
        return a+b,s|r|{a+b}
    full,cl=all_below(t)
    need(len(cl)==2*len(leaves)-1)
    # Every candidate lower clade must lie strictly inside the upper clade.
    out=cl|{0}
    for x in cl:
        for z in cl:
            if z!=x and x|z==x:
                out.add(x-z)
    return leaves,tuple(out)



def verify(t):
    leaves,words=cluster_words(t)
    full=sum(leaves)
    need(len(leaves)==9 and len(words)==len(set(words)) and 0 in words)
    # Build every marker witness by direct comparison of all legal words.
    triples={True:set(),False:set()}
    for M in map(sum, combinations(leaves,3)):
        for u in leaves:
            if not u&M:continue
            for delete,H in ((True,M-u),(False,u)):
                rows=[x for x in words if x&M==H]
                need(rows)
                solid=[z for z in leaves if not z&M and all(bool(z&x)==delete for x in rows)]
                for k in leaves:
                    if k&M or k in solid or not any(bool(k&x)!=delete for x in rows):continue
                    # H plus k absent (deletion) or present (addition) is an exact legal pair.
                    mask=M|k
                    pair=H if delete else H|k
                    need(pair.bit_count()==2 and any(x&mask==pair for x in words))
                    for J in map(sum,combinations(solid,3)):
                        triples[delete].add((J,k))

    # Two-marker addition alternative; all four F bits agree, with X_k >= X_F.
    two=False
    for i in leaves:
        for j in leaves:
            if i==j:continue
            rows=[x for x in words if x&(i|j)==i]
            for F in map(sum,combinations([z for z in leaves if z not in (i,j)],4)):
                if not all(x&F in (0,F) for x in rows):continue
                for k in leaves:
                    if k&(F|i|j):continue
                    if any(x&F and not x&k for x in rows):continue
                    if not any(x&k and not x&F for x in rows):continue
                    f=F&-F
                    need(any(x&(i|j|k|f)==i|k for x in words))
                    two=True
    # Count surviving labelled rival trees by subset; no assumed rival shape.
    def remaining(patterns):
        dp=[0]*(1+full)
        for D in range(1,full+1):
            if D&(D-1)==0:
                dp[D]=1
                continue
            if any(D&k and (D&J).bit_count()==1 for J,k in patterns):continue
            a=(D-1)&D
            while a:
                b=D^a
                if a<b:dp[D]+=dp[a]*dp[b]
                a=(a-1)&D
        return dp[full]
    need(remaining(())==2027025)
    need(remaining(triples[True])==0)
    three=remaining(triples[False])==0
    need(two or three)
    return int(two),int(three),int(two and three)


def rivals():
    # Exhaustively check the quartet cherry and five-leaf existence steps.
    shapes={()}
    for n in range(2,6):
        shapes=set().union(*(graft(t) for t in shapes))
        if n<4:continue
        cases=0
        for t in shapes:
            leaves,words=cluster_words(t)
            for k in leaves:
                if n==4:
                    def cherries(t,a):
                        if not t:return []
                        if not t[0] and not t[1]:return [(a,a*2)]
                        size=len(cluster_words(t[0])[0])
                        return cherries(t[0],a)+cherries(t[1],a<<size)
                    for i,j in cherries(t,1):
                        if k!=i and k!=j: continue
                        need(any(not (z&(i|j)) and (i|z) not in words and (j|z) not in words for z in leaves))
                else:
                    f=sum(leaves)-k
                    need(any(not any(x&f==pair for x in words)
                             for pair in map(sum,combinations([x for x in leaves if x!=k],2))))
                    need(any(not any(x&(t3|k)==i|k for x in words)
                             for t3 in map(sum,combinations([x for x in leaves if x!=k],3))
                             for i in leaves if i&t3))
                cases+=1
        print(n,'leaves:',cases,'shape/designated-leaf cases')


def main():
    shapes={()}
    for n in range(2,10):
        shapes=set().union(*(graft(t) for t in shapes))
    need(len(shapes)==46)
    def aut(t):
        if not t:return 1
        return aut(t[0])*aut(t[1])*(1+(t[0]==t[1]))
    need(sum(prod(range(1,10))//aut(t) for t in shapes)==2027025)
    counts=tuple(map(sum,zip(*(verify(t) for t in sorted(shapes)))))
    need(counts==(45,32,31))
    print('46 shapes passed for deletion and addition; 2027025 labelled rivals per shape')
    print('addition two-marker, three-marker, both:',counts)
    rivals()


if __name__=='__main__':
    main()

```

#### Calibration replay: check_nested_lower.py

```python
"""Exact synthetic checks for NESTED-LOWER.md. No external data."""
from functools import cache
from itertools import combinations
from math import comb


def need(condition):
    if not condition:
        raise ArithmeticError("nested-pair lower-bound check failed")


@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple((a, b) for k in range(1, n//2+1)
                 for a in shapes(k) for b in shapes(n-k)
                 if 2*k != n or a <= b)


def words(t):
    i = 0
    clades = set()

    def visit(s):
        nonlocal i
        if s:
            mask = visit(s[0]) | visit(s[1])
        else:
            mask = 1 << i
            i += 1
        clades.add(mask)
        return mask

    visit(t)
    return clades | {x ^ y for x in clades for y in clades if x != y and x & y == y}


def apply_channel(w, n, d, a, b):
    for t in range(n):
        bit = 1 << t
        w = [((b if x & bit else d-b)*w[x & ~bit] +
              (d-a if x & bit else a)*w[x | bit]) for x in range(1 << n)]
    return w


def pair_masses(v, language, m):
    out = {}
    for x in language:
        pair = x & m
        if pair.bit_count() == 2:
            out[pair] = out.get(pair, 0) + v[x]
    return out


def check(n, z, factor):
    bwords = words((((), ()), z))
    cwords = words(((), ((), z)))
    root = (1 << n)-1
    xstar = root ^ 1
    leaves = tuple(1 << j for j in range(n))
    m, k = len(bwords), len(cwords)
    need(m >= n and bwords < cwords and xstar in bwords)
    need(all(xstar ^ i in cwords for i in leaves[1:]))
    # epsilon=1/H; r=2/H. Unnormalised latent denominator H.
    H = factor*m
    need(H >= 8*m and 2*(3*H-6) >= 5*H)
    w = [2*int(x in bwords) + (H-2*m)*(x == xstar) for x in range(root+1)]
    need(sum(w) == H)
    f = apply_channel(w, n, H, 2, 0)
    denom = H**(n+1)
    need(sum(f) == denom)
    need(all(2*H*f[x] >= 3*denom for x in bwords))
    need(all(8*H*f[xstar ^ i] >= 9*denom for i in leaves[1:]))
    bad = sum(v for x, v in enumerate(f) if x not in cwords)
    need(0 < bad*H**2 <= 6*m*n*denom and 32*bad <= 3*denom)
    w2 = [k*v+bad if x in cwords else 0 for x, v in enumerate(f)]
    need(sum(w2) == k*denom and all(w2[x] > 0 for x in cwords))
    extra = 0
    for selected in combinations(leaves, 4):
        mask = sum(selected)
        left, right = pair_masses(w, bwords, mask), pair_masses(w2, cwords, mask)
        need(min(left.values()) >= 2 and H*min(right.values()) >= k*denom)
        add = right.keys() - left.keys()
        expected = {2 | x for x in selected if x > 2} if mask & 3 == 3 else set()
        need(add == expected)
        extra += len(add)
    need(extra == 2*comb(n-2, 2))

    # F=G K(2/H,0); use a common observation denominator k*denom*5**n.
    P = [k*u for u in apply_channel(w, n, 5*H, H+6, H)]
    Q = apply_channel(w2, n, 5, 1, 1)
    need(P == [k*u for u in apply_channel(f, n, 5, 1, 1)])
    obs = k*denom*5**n
    need(sum(P) == sum(Q) == obs and min(min(P), min(Q)) >= k*denom)
    need(sum(abs(a-b) for a, b in zip(P, Q))*denom <= 2*bad*obs)
    for t0, t1 in ((9, 9), (9, 0), (0, 9), (0, 0), (4, 7)):
        def keep(v):
            return [t0*v[0], *(9*x for x in v[1:-1]), t1*v[-1]]
        A, B = keep(P), keep(Q)
        s, t = sum(A), sum(B)
        need(25*min(s, t) >= 8*9*obs)
        l1 = sum(abs(t*a-s*b) for a, b in zip(A, B))
        need(8*denom*l1 <= 2*25*bad*s*t and 256*l1 <= 2*75*s*t)
    return comb(n, 4)


if __name__ == "__main__":
    cases = tests = 0
    for n in (*range(4, 11), 13):
        trees = shapes(n-2)
        if n == 13:
            trees = (trees[0], trees[-1])
        for z in trees:
            for scale in (8, 23):
                tests += check(n, z, scale)
                cases += 1
    print(cases, "latent-law pairs;", tests, "quartets;", 5*cases,
          "retention comparisons: passed")
```

#### Calibration replay: check_nested_scope.py

```python
"""Exact small checks for NESTED-SCOPE.md; general classification is analytic."""
from functools import cache
from itertools import combinations, permutations
from math import prod


def need(ok):
    if not ok:
        raise ArithmeticError("nested-scope cross-check failed")


@cache
def trees(mask):
    if mask.bit_count()==1:
        return (frozenset((mask,)),)
    return tuple(left|right|{mask} for x in range(1,mask)
                 if x&mask==x and x<(mask^x)
                 for left in trees(x) for right in trees(mask^x))


@cache
def language(clades):
    return clades | {a^b for a in clades for b in clades if a!=b and a&b==b}


def small(n):
    full=2**n-1
    leaf=[1<<i for i in range(n)]
    all_trees=trees(full)
    order={t:i for i,t in enumerate(all_trees)}
    need(len(order)==len(all_trees)==prod(range(1,2*n-2,2)))
    # Invert the whole word/tree incidence table and intersect its bitsets.
    lang=[language(c) for c in all_trees]
    need(len(set(lang))==len(lang))
    bitrow=[0]*(full+1)
    for i,L in enumerate(lang):
        bit=1<<i
        for z in L:
            bitrow[z]|=bit
    strict=set()
    for i,L in enumerate(lang):
        candidates=(1<<len(lang))-1
        for z in L:
            candidates &= bitrow[z]
        candidates^=1<<i
        while candidates:
            bit=candidates&-candidates
            j=bit.bit_length()-1
            need(L<lang[j])
            strict.add((i,j))
            candidates^=bit
    count=0
    for a,b in permutations(leaf,2):
        for Z in trees(full^a^b):
            B=order[Z|{a,b,a|b,full}]
            C=order[Z|{a,b,full^a,full}]
            strict.remove((B,C))
            for tri in combinations([l for l in leaf if l not in (a,b)],3):
                t=sum(tri)
                clades={x&t for x in Z}
                cherry,={x for x in clades if x.bit_count()==2}
                k=t^cherry
                i,j=sorted(set(tri)-{k})
                mask=t|a|b
                for idx in (B,C):
                    projected={x&mask for x in lang[idx]}-{0}
                    induced=frozenset(x&mask for x in all_trees[idx])-{0}
                    need(projected==language(induced))
                    need(((b|k) in projected)==(idx==C))
                    for x in projected:
                        v=(int(bool(x&b))-int(bool(x&a)))*(int(bool(x&k))-int(bool(x&i)))
                        if idx==B:
                            need(v==0)
                        need(v*int(not x&j)==int(x==b|k))
                count+=1
    need(not strict)
    return len(all_trees),n*(n-1)*len(trees((1<<(n-2))-1)),count


def score_test():
    # a,b,i,j,k = 1,2,4,8,16. Exhaustive raw observations, all masks.
    base=frozenset((1,2,4,8,16,12,28,31))
    B=language(base|{3})
    C=language(base|{30})
    D=12
    count=0
    for alpha in range(D):
        for beta in range(D-alpha):
            lam=D-alpha-beta
            for x in C|{0}:
                prob=[]
                for y in range(32):
                    mass=1
                    for bit in (1,2,4,8,16):
                        one=D-alpha if x&bit else beta
                        mass*=one if y&bit else D-one
                    prob.append(mass)
                need(sum(prob)==D**5)
                def score(y,t):
                    return ((int(bool(y&2))-int(bool(y&1)))*
                            (int(bool(y&16))-int(bool(y&4)))*(t-int(bool(y&8))))
                a,b=[sum(p*score(y,t) for y,p in enumerate(prob)) for t in (0,1)]
                need(all(score(y,t)==0 for y in (0,31) for t in (0,1)))
                if x in B:
                    need(a==b==0)
                need(alpha*a+(D-alpha)*b==D**3*lam**3*int(x==18))
                count+=1
    return count


if __name__=="__main__":
    for n in range(4,8):
        print("n =",n,"trees, strict ordered inclusions, triple audits =",small(n))
    print("latent-mask/channel score checks:",score_test())
```

#### Calibration replay: check_one_fit.py

```python
"""Independent finite audit for ONE-FIT.md. Python 3.10+, no imports from siblings."""
from functools import cache
from itertools import combinations


def need(ok):
    if not ok:
        raise ArithmeticError("one-fit audit failed")


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def subsets(x, k):
    return map(sum, combinations(bits(x), k))


@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple((a, b) for k in range(1, n//2+1)
                 for a in shapes(k) for b in shapes(n-k)
                 if 2*k != n or a <= b)


def clades(t):
    result = set()
    counter = 0

    def visit(z):
        nonlocal counter
        if not z:
            counter += 1
            m = 1 << (counter-1)
        else:
            m = visit(z[0]) | visit(z[1])
        result.add(m)
        return m

    visit(t)
    return result


def legal(cl):
    return cl | {x ^ y for x in cl for y in cl if x & y == y}


def recover(cl, anchor):
    root = max(cl)
    words = legal(cl)
    triples = {}
    for rest in subsets(root ^ anchor, 3):
        c = rest | anchor
        valid = {x & c for x in words if (x & c).bit_count() == 2}
        bad = set(subsets(c, 2)) - valid
        need(len(valid) in (2, 4))
        marked = {i for i in subsets(c, 2) if any(
            (i & j).bit_count() == 1 and i in valid and j in bad
            for j in subsets(c, 2))}
        need(valid == marked)
        for t in subsets(c, 3):
            if len(valid) == 2:
                group, = [x for x in valid if x & t == x]
            else:
                a, b = tuple(bad)
                outer, cherry = a & b, a ^ b
                group = cherry if cherry & t == cherry else t ^ outer
            need(group.bit_count() == 2 and group & t == group)
            need(triples.setdefault(t, group) == group)
    need(set(triples) == set(subsets(root, 3)))
    recovered = set(bits(root))
    for pair in subsets(root, 2):
        recovered.add(pair | sum(i for i in bits(root ^ pair)
                                 if triples[pair | i] != pair))
    need(recovered == cl)


def reconstruction():
    count = 0
    for n in range(4, 11):
        for t in shapes(n):
            cl = clades(t)
            for anchor in bits((1 << n)-1):
                recover(cl, anchor)
                count += 1
    print(count, "tree/anchor recoveries passed")


def channel(w, n, d, a, b):
    v = list(w)
    for i in range(n):
        bit = 1 << i
        v = [(b if y & bit else d-b)*v[y & ~bit] +
             (d-a if y & bit else a)*v[y | bit] for y in range(1 << n)]
    return v


def project(v, omitted):
    # Compress the omitted bit out of a full ten-bit vector.
    lo = omitted-1
    return [v[(y & lo) | ((y & ~lo) << 1)] +
            v[(y & lo) | ((y & ~lo) << 1) | omitted] for y in range(512)]


def projection_and_rounding():
    cases = 0
    fixture = None
    for t in (shapes(10)[0], shapes(10)[-1]):
        full = legal(clades(t))
        w = [1 + (x*37) % 53 if x in full else 0 for x in range(1024)]
        for d, a, b in ((10, 2, 1), (9, 0, 4), (13, 8, 0), (7, 0, 0)):
            raw = channel(w, 10, d, a, b)
            for omitted in bits(1023):
                p = project(w, omitted)
                nine = project(raw, omitted)
                need(nine == [d*k for k in channel(p, 9, d, a, b)])
                grid = 1024
                fitted = channel(p, 9, grid, a*grid//d, b*grid//d)
                for k0, k1 in ((9, 9), (0, 0), (9, 0), (0, 9), (4, 2)):
                    retained = project([k0*raw[0], *(9*x for x in raw[1:-1]),
                                        k1*raw[-1]], omitted)
                    need(retained[1:-1] == [9*x for x in nine[1:-1]])
                    need(0 <= retained[0] <= 9*nine[0])
                    need(0 <= retained[-1] <= 9*nine[-1])
                    # Give the fitted local model the same effective retentions.
                    scale = 9*nine[0]*nine[-1]
                    B = [k*scale for k in fitted]
                    B[0] = fitted[0]*retained[0]*nine[-1]
                    B[-1] = fitted[-1]*retained[-1]*nine[0]
                    r, s = sum(retained), sum(B)
                    need(min(r, s) > 0)
                    l1 = sum(abs(s*x-r*y) for x, y in zip(retained, B))
                    need(l1*grid <= 36*s*9*sum(nine))
                    cases += 1
                    if fixture is None and (k0, k1) == (4, 2) and omitted == 512:
                        fixture = p, retained, d, a, b
    print(cases, "local projection, effective filtering and rounding cases passed")
    return fixture


def test_rate(fixture, truth):
    # Exact zero-tolerance version of the moment screening predicate.
    p, retained, d, a, b = fixture
    if not truth:
        a, b = 0, 0
    groups = tuple(subsets(511, 4))
    moments = {}
    for c in groups:
        for i in subsets(c, 2):
            values = []
            for y, wt in enumerate(retained):
                val = wt
                for bit in bits(c):
                    x = d*int(bool(y & bit))
                    val *= x-b if i & bit else d-a-x
                values.append(val)
            for m in subsets(511 ^ c, 3):
                row = [0]*512
                for y, val in enumerate(values):
                    row[y & m] += val
                moments[c, i, m] = tuple(row[z] for z in range(512) if z & m == z)

    good = {c: set() for c in groups}
    for c in groups:
        for i in subsets(c, 2):
            for f in groups:
                if (c & f).bit_count() != 3:
                    continue
                markers = tuple(subsets(511 ^ (c | f), 3))
                if not any(all(moments[c, i, m] == moments[f, j, m] for m in markers)
                           for j in subsets(f, 2)):
                    break
            else:
                good[c].add(i)
        if truth:
            forbidden = set(subsets(c, 2)) - {x & c for x, w in enumerate(p) if w}
            need(forbidden <= good[c])
    all_two = min(map(len, good.values())) >= 2
    all_five = all(any(i & k for c in subsets(five, 4) for i in good[c])
                   for five in subsets(511, 5) for k in bits(five))
    need((all_two and all_five) == truth)
    print("Exact moment constraints:", (a, b, d), "pass" if truth else "rejected")


if __name__ == "__main__":
    reconstruction()
    fixture = projection_and_rounding()
    test_rate(fixture, True)
    test_rate(fixture, False)
```


## Observation assumptions and rooted tree recovery

**Statistical supplement, 14 December 2026.** How much information is lost if the observation errors can be dependent, or if an error calibration is only approximate? Three results answer different versions of that question. All concern i.i.d. synthetic columns under the rooted binary 1-Dollo mask model; all moment and frequency assumptions refer to the law **before** filtering. Only the two global observed constants can be discarded. A local projection is never filtered a second time.

1. **[Unknown rates on seven labels](#unknown-rates-on-seven-labels).** Give each legal exact pair (two ones and all other selected bits zero) probability at least $\varepsilon$ on every **four- and five-label** projection. For $n\ge7$, conditional four-wise independence suffices even if the two common bit-error rates are unknown. A difference of rooted trees forces a difference of at least $\kappa^4\varepsilon/16$ in total variation on some retained **four-label** table, where $1-\alpha-\beta\ge\kappa>0$. This yields an inverse-square sample cost at fixed $n$ and $0<\kappa<1$. Six labels can fail when the latent empty mask is allowed and the two observed constants are discarded. Four is a sufficient independence order here; this does **not** prove it necessary.
2. **[Known rates and the independence boundary](#known-rates-and-the-independence-boundary).** With known rates, the quartet floor alone suffices under conditional three-wise independence. Pairwise independence alone fails even for one fixed, known error distribution with full support. Within each counterexample, both competing trees use the same additive error law. This is a worst-case threshold for the independence assumption, not a claim that all pairwise models fail.
3. **[Robust abstention with fixed calibration](#robust-abstention-with-fixed-calibration).** For a fixed reference channel and predeclared bounds on conditional error moments, a finite rule controls the unconditional probability of a wrong answer and can abstain. Two exact collisions delimit the tolerance scale in different regimes: order $\varepsilon$ for third-moment deviations at one interior reference with exact lower moments, versus order $\varepsilon^2$ when first-moment deviations are allowed at a noiseless reference and only retained columns are observed. These are not guarantees for rates fitted on the same data.

The first result strengthens the **frequency assumption** relative to the [quartet-only bound](#unknown-bit-errors-six-coordinate-separation-and-sharp-rarity-cost) while weakening conditional independence. The previous [fourth-power lower bound](#fixed-size-obstruction) under a quartet-only floor is therefore consistent with the inverse-square result here. None of the three results requires observing rejected counts. None addresses unknown selection of nonconstant observations or establishes a clinical error model. The original combinatorial recognition question is unchanged. [Replay instructions](#observation-replay) and standalone checks follow the proofs.

### Unknown rates on seven labels

**Four-bit recovery under unknown errors: a seven-label threshold**

**Result.** In the synthetic rooted 1-Dollo model below, give each legal
exact pair on every **four- and five-label projection** pre-error mass at
least $\varepsilon>0$. For $n\ge7$, different rooted binary trees satisfy
$$
 \Delta_4:=\max_{|D|=4}
 \mathrm{TV}(P_{Y_D\mid\mathrm{ret}}, Q_{Y_D\mid\mathrm{ret}})
 \ \ge\ \delta:=\kappa^4\varepsilon/16.
$$
The errors can be unknown, different between explanations, and only
**conditionally four-wise independent**. No rejected counts are needed.
A finite procedure recovers the whole tree, not just a yes/no answer for a
fixed proposal. At fixed $n\ge7$ and $0<\kappa<1$, the worst-case retained
sample order is $\Theta_{n,\kappa}(\varepsilon^{-2}\log(1/\xi))$ as
$\varepsilon$ decreases, for error $0<\xi\le1/4$.

Seven is sharp as a universal size threshold **when the latent empty mask is
allowed and both observed constants can be discarded**. The six-label
collision below survives even a known common retention fraction and known
$\lambda$. It does not establish sharpness for a model excluding latent
empty masks. Four is *sufficient* for the observed marginal order and
conditional independence, not asserted minimal.

#### Model

On a labelled rooted binary tree the legal masks are empty, a clade, or a
clade minus a proper subclade. The whole tree is a clade. For any selected
labels the projected language equals the language of the induced rooted
tree: intersect clades and discard duplicates, or lift restricted clades to
their least common ancestors. A proper nested pair lifts to a proper nested
pair. In particular an **exact pair** on $C$ means $X\cap C=I$ for a
specified two-set $I$, with all other labels *in* $C$ absent and all labels
*outside* $C$ unrestricted. An all-legal-nonempty-full-word floor implies
both projected floors. Other legal words need not have positive mass.

Given the entire latent mask $X$, any at most four observed bits are
independent with $\Pr(Y_i=1\mid X)=\beta+\lambda X_i$,
$\lambda=1-\alpha-\beta\ge\kappa>0$, for common deletion and addition
probabilities $\alpha,\beta$ within a law. Across i.i.d. columns retain
every nonconstant observation and independently keep each global constant
with any fixed probability, possibly different for the two constants and
between laws. No local constant removal is performed. Each law has
retention $r\ge\varepsilon\kappa^2$: take one legal quartet pair and
correctly observe one present and one absent bit.

#### A bounded sign certificate

Consider six selected labels. Use a nonempty matching with $d$ edges and
one selector $s_v$ on each unmatched vertex, each chosen from
$$
 1,\quad Y-\beta_P,\quad Y-\beta_Q,\quad
 1-\alpha_P-Y,\quad 1-\alpha_Q-Y.
$$
For $j$ selectors other than 1 the score
$$
 g(Y)=\prod_{(u,v)} (Y_u-Y_v)\prod_{v\ \mathrm{unmatched}}s_v(Y_v)
$$
is used only if its degree $k=d+j\le4$. Expanding the differences gives $2^d$ terms,
each a product on at most four distinct coordinates. Therefore the raw
conditional mean factors into means of the original factors, *without*
needing independence on six bits. In particular the matching contributes
$\lambda_R^d\prod(X_u-X_v)$ under law $R=P,Q$. The score vanishes on
both global constants, so its retained mean is its raw mean divided by $r$.

Each expanded term has oscillation at most one. Its factors have absolute
value at most one; if the term has opposite signs at two words, some factor
changes sign there and its two magnitudes sum to one. Thus
$$
 |E_{P\mid\mathrm{ret}}g-E_{Q\mid\mathrm{ret}}g|
       \le 2^d \Delta_4 .
$$
The selectors may use the two unknown channels in this *separation*
argument; the recovery rule below does not know either channel.

Exchange laws if necessary so $u=\alpha_P-\alpha_Q\ge0$. Put
$v=\beta_P-\beta_Q$, $A=1-\alpha_P-\beta_Q=\lambda_P+v=\lambda_Q-u$,
$B=1-\alpha_Q-\beta_P=\lambda_P+u=\lambda_Q-v$. In particular $B\ge\kappa$.
The means of each selector at latent bits $(0,1)$ are:

| selector | $P$ | $Q$ |
|---|---|---|
| $1$ | $(1,1)$ | $(1,1)$ |
| $Y-\beta_P$ | $(0,\lambda_P)$ | $(-v,B)$ |
| $Y-\beta_Q$ | $(v,A)$ | $(0,\lambda_Q)$ |
| $1-\alpha_P-Y$ | $(\lambda_P,0)$ | $(A,-u)$ |
| $1-\alpha_Q-Y$ | $(B,u)$ | $(\lambda_Q,0)$ |

Codes $+1,-1$ denote weak signs (possibly zero); $+2,-2$ guarantee that
sign with magnitude at least $\kappa/2$. Zero in the selector table is
exact. The following conservative codes exhaust all channels. In the
third and fourth regimes $u=\lambda_Q-A$ and $-v=\lambda_P-A$ are strong.

| regime | codes $(u,v,A,B)$ | distinct ordered six-tree pairs not certified |
|---|---|---:|
| $v\ge0$ | $(1,1,2,2)$ | 900 |
| $v<0,\ A\ge\kappa/2$ | $(1,-1,2,2)$ | 3870 |
| $0\le A<\kappa/2$ | $(2,-2,1,2)$ | 1170 |
| $A<0$ | $(2,-2,-1,2)$ | 0 |

A six-tree pair is **certified** if a score has one weak sign on all
legal latent words of the first tree and the opposite weak sign on all
legal words of the second, for the raw conditional means. In addition,
on at least one side some word must meet both requirements:

1. Every matching difference is nonzero and every used selector has a
   strong code.
2. This word is the **unique legal six-bit extension** of an exact pair
   on four or five of the six labels.

Its probability is at least $\varepsilon$ on that side. All same-side
contributions have its sign and the other side cannot cancel the gap.
Combining the bounds and using $r\le1$ gives
$$
 2^d\Delta_4\ge\kappa^d(\kappa/2)^j\varepsilon,\qquad
 \Delta_4\ge(\kappa/2)^k\varepsilon\ge\kappa^4\varepsilon/16.
$$

#### Finite lemma and replay

**Lemma.** For each of the four regimes, every distinct pair of rooted
binary trees on seven labels has either a certified six-label restriction
or the seven-label certificate below.

This is a computer-assisted finite proof. Run **python3 -IBS check_seven_four.py** (Python 3.10+, standard library). It uses integer
bitsets and no floating-point decisions.

1. Recursively enumerate unordered nontrivial bipartitions at the root,
   and combine every left and right subtree. Root decomposition gives
   each labelled tree exactly once. Child-sorted parenthesizations with
   leaf labels erased give one representative per shape. There are
   945 trees and 6 shapes on six labels, 10,395 trees and 11 shapes on
   seven labels.
2. Enumerate $15(5^4-4^4)+45\cdot5^2+15=6675$ matching/selector choices
   per regime: with one matched edge exclude four active selectors. Orienting each matched edge by index loses nothing:
   reversing it flips both signs. For each law and choice store bitsets of
   the 64 latent words with positive code, negative code, or all factors
   strong. Zero products need no sign. Independently mark words forced by
   a four- or five-label exact pair, checking uniqueness over the whole
   legal language, not just the support of an example distribution.
3. For each first-tree shape test every labelled rival. For each score
   allowing one sign on the first language, ban that sign on the rival;
   if the first tree lacks a strong forced word, require one on the rival.
   Expand the unresolved distinct pairs by all simultaneous permutations
   of the six labels. The table counts these ordered pairs, not orbits;
   **unresolved does not mean indistinguishable**.
4. For each seven-label first-tree shape and all distinct labelled rivals
   ($11\cdot10{,}394$ comparisons per regime), delete each label in turn
   and renumber the rest. All comparisons except six in the second regime
   have a differing restriction outside the unresolved list. Each of
   those six has the reverse-comb form below. Simultaneous relabelling
   preserves languages, matchings up to a global sign, and forced words.

##### Closing the reverse-comb cases

Index the seven leaves $0,\ldots,6$. The first tree is a comb in this
order from outermost to innermost. Optionally replace the split between the
outermost leaf and the rest with the split between the outermost **two**,
as a cherry, and the remaining comb. The second tree is the reverse comb
with the same independent option. All remaining pairs are simultaneous
relabellings of these four templates, as verified by the checker. Here
$v<0$ and $A\ge\kappa/2$. Use
$$
 g=(Y_2-Y_5)(Y_6-\beta_Q)
 \big[(Y_0-\beta_P)(1-\alpha_P-Y_1)
       -(Y_3-\beta_P)(1-\alpha_P-Y_4)\big].
$$
This is a sum of four signed products on four coordinates. Its absolute
retained mean difference is at most $4\Delta_4$. As above it vanishes
on constants and its raw conditional mean can be evaluated termwise.
Use mask indices $\sum_i2^iX_i$.

* Under $P$ the raw conditional mean is
  $\lambda_P^3(v+\lambda_P X_6)H$ where
  $H=(X_2-X_5)[X_0(1-X_1)-X_3(1-X_4)]$.
  Over the first language $H=1$ at 104, $H=-1$ at 12, 15 and optionally
  14, and vanishes elsewhere. Each negative case has $X_6=0$, hence gives
  a nonnegative contribution. Word 104 is forced by the exact pair
  $\{3,5\}$ on $\{2,3,4,5\}$ and has $X_6=1$.
* Under $Q$ the first two factors contribute
  $\lambda_Q^2(X_2-X_5)X_6$. The only active words are 95, 96, 112, 120
  and 123. The two ordered pairs of bracket bits agree except at 112
  and 120. In these two cases $X_2-X_5=-1$ and the conditional bracket
  is respectively $(-v)A-(-v)(-u)$ or $(-v)A-B(-u)$, both nonnegative.

These word lists are checked directly on all four templates. The mean
under $Q$ is nonpositive; that under $P$ is at least
$\lambda_P^3 A\varepsilon\ge\kappa^4\varepsilon/2$. This gives
$\Delta_4\ge\kappa^4\varepsilon/8$ here. The score was discovered by a
sparse linear search requiring coefficientwise signs in the nonnegative
parameters $u,-v,A$ on the remaining pairs. The proof uses only the
displayed factored score and exact word checks, not an optimizer.

For larger trees choose seven labels containing a differing rooted triple.
Such a triple exists: for any pair $i,j$ its least common ancestor's clade
is the pair together with precisely those other labels $k$ for which the
rooted triple is *not* $ij\mid k$. These clades and the singletons
determine the tree. The seven-label lemma then gives the asserted gap.

#### Recovery from retained columns

One-sided Hoeffding on all events of all four-label marginals makes each
empirical TV error strictly below $\delta/4$ with probability at least
$1-\xi$ once
$$
 L\ge\left\lceil 8\delta^{-2}\log(2^{16}\tbinom n4/\xi)\right\rceil .
$$
Here is an explicit local procedure, avoiding a search over all $n$-trees.

On each seven-set test each rooted candidate and each grid point
$\alpha,\beta\ge0,\ \alpha+\beta\le1-\kappa$ with mesh
$1/\lceil20/(\delta\varepsilon\kappa^2)\rceil$. At fixed rates use
nonnegative weights $w_x$ on the legal seven-bit masks with
$1\le W=\sum w_x\le1/(\varepsilon\kappa^2)$, and nonnegative constant
corrections $c_0,c_1$ with $W-c_0-c_1=1$. Enforce every legal exact-pair
floor on four- and five-subsets as $\sum_{x:x\cap C=I}w_x\ge\varepsilon W$.
For every four-subset $D$ of the seven-set form the **signed** table
$$
 q_D(y)=\sum_x w_x K_D(y\mid x)
          -\sum_{b=0,1}c_b\mathbf1_{\{y=b^4\}},
$$
where $K_D$ is the product bit channel restricted to $D$. Require its
absolute deviations from the empirical table to sum to at most $\delta$
per table. This is a linear program using absolute-value auxiliaries.

The true local tree has a feasible grid point: use its projected latent
weights divided by global retention $r$ and the two globally omitted
probabilities divided by $r$ as corrections. At true rates the predicted
tables then equal the population retained marginals. Round both rates
down, preserving the determinant constraint and leaving weights and
corrections unchanged. Each table moves by at most four times mesh times
$W$ in half-$\ell_1$ by product coupling, at most $\delta/4$.

Conversely, even the signed relaxation cannot admit a wrong tree on the
good event. Each table has total mass one. For each term in the expansion
of $g$ use any four-table containing its coordinates; all lower projections
agree by construction. The constant corrections cancel in the sum because
$g$ vanishes on both constants. The resulting score is $W$ times its raw
mean for the normalized weights, with $W\ge1$. The same sign proof and
oscillation bound therefore separate these tables from the true ones by
at least $\delta$ in maximum half-$\ell_1$, whereas feasibility gives
at most $3\delta/4$. No claim that all feasible signed tables arise from
a genuine global law is needed.

Use the unique admitted tree on each seven-set to recover the rooted
triples and assemble clades as above; abstain on ambiguity, missing
solutions or inconsistency. At rational inputs this is polynomial in
$n,1/\varepsilon,1/\kappa$ and input bit lengths (constant-size local LPs,
fixed seven-set enumeration). This is not a practical runtime estimate.

#### Lower bound and the two different floors

For fixed $n$ take any different trees, apply the same independent
symmetric error $e=(1-\kappa)/4>0$ and retain everything. On each tree
put mass $\varepsilon$ at every nonempty legal word and the remaining
mass on the same singleton; let $M$ be the larger nonempty language size.
For $\varepsilon\le1/M$ this gives the two floors and observed
$\mathrm{TV}\le M\varepsilon$ with every observed cell at least $e^n$.
The affinity $\rho=\sum_y\sqrt{P_yQ_y}$ satisfies
$1-\rho\le \sum_y(P_y-Q_y)^2/(8e^n)\le M^2\varepsilon^2/(4e^n)$.
For small enough $\varepsilon$, $-2\log\rho\le4(1-\rho)$.
A successful test must have
$1-2\xi\le\mathrm{TV}(P^{\otimes L},Q^{\otimes L})
\le\sqrt{1-\rho^{2L}}$ by Cauchy–Schwarz. This implies
$L\ge e^n\log(1/[4\xi(1-\xi)])/(M^2\varepsilon^2)$.
The lower bound is for the worst case over allowed retention rules.

* **Only four-label floors.** The nearly legal thinning construction in
  [Fixed-size obstruction](#fixed-size-obstruction) requires order $\varepsilon^{-4}\log(1/\xi)$ already
  at $\kappa=1/2$, even with fully independent errors. The additional
  order-$\varepsilon$ five-label events here are substantive.
* **Only five-label floors.** Take $(Z,((a,b),c))$ and $(Z,((a,c),b))$
  with the same remaining subtree $Z$, $|Z|\ge2$. The two three-leaf
  subtrees each permit all seven nonempty words there. The only language
  difference comes from subtracting a proper clade from the root:
  the exclusive words are the complements of $ab$ and $ac$, respectively.
  Neither can be gained below the root. Both contain at least three
  positives on every five-set. Thus every legal exact five-label pair
  lifts to the nonempty language intersection. Uniform mass on that
  intersection of size $m$ satisfies a $1/m$ five-pair floor on both
  trees, with identical observations even without errors. If strict
  positivity on all legal nonempty words is required instead, mix that
  common law with mass $t\le1/2$ on the respective exclusive word. The
  five-pair floor is still at least $1/(2m)$ while raw TV is $t$ and
  $L$-column TV is at most $Lt$. There is no uniform finite horizon.

#### Why six labels do not suffice in general

Use bit values $a,b,c,d,e,f=1,2,4,8,16,32$ and trees
$$
 T=(((a,b),(c,d)),(e,f)),\qquad U=(((a,b),(e,f)),(c,d)).
$$
For each tree in **increasing order of legal mask indices including 0**,
the following positive integer weights each sum to 1372:

    T: 27 21 21 93 9 6 9 6 151 16 16 77 9 8 9 8 153 252 16 16 204 8 8 229
    U: 229 16 16 124 8 8 204 57 8 16 21 8 16 21 205 6 6 187 9 9 153 9 9 27

Extend by zero outside each language to vectors $p,q$. The two projected
floors hold for $\varepsilon=6/1372$. Use independent errors
$(\alpha,\beta)=(2/10,1/10)$ and $(1/10,2/10)$, respectively. For the
integer channel matrices with rows observed, columns latent,
$$
 A=\begin{pmatrix}9&2\\1&8\end{pmatrix},\qquad
 B=\begin{pmatrix}8&1\\2&9\end{pmatrix},
$$
direct multiplication in the checker gives
$$
 A^{\otimes6}p-B^{\otimes6}q=29400000(e_{63}-e_0).
$$
Both raw vectors have denominator 1,372,000,000 after normalization.
On discarding both constants the 62 retained coordinates agree, and even
their common unnormalized sum is 1,272,680,234. Thus knowing the pooled
discard count cannot resolve these rooted trees. Separate discarded
zero and one counts would distinguish this witness. These two trees have
the same unrooted topology; this is not an unrooted impossibility.

The weights were found by imposing the 62 linear equalities, using
symmetries within each cherry and seeking positive integer kernel vectors;
the replay needs no optimizer.

### Known rates and the independence boundary

**How much within-column independence is necessary?**

Consider a rooted binary labelled tree. A legal nonempty mask is a clade or a clade minus a strictly smaller clade. Columns are independent and identically distributed. In each induced quartet, every legal exact pair has positive probability before observation error. Each noisy bit has conditional deletion rate $\alpha$ and addition rate $\beta$, with $\lambda=1-\alpha-\beta>0$. All observed nonconstants are retained; each global observed constant can be kept independently with a fixed, possibly unknown, probability.

**Sharp boundary for known rates.** Conditional three-wise independence of the output bits given the entire latent mask suffices to identify the rooted tree. Conditional pairwise independence does not, even with nine leaves, $\alpha=\beta=1/4$, and a **single known, input-independent, fully supported additive error distribution** common to both hypotheses. Both latent laws below have positive mass on every legal nonempty mask. The collision is exact before filtering, so even counts of rejected columns under the same filter cannot repair it.

This is a worst-case statement, not an assertion that all dependent channels fail. It concerns a simultaneous noise law across coordinates, not a loss of independence between columns. It does not establish the minimum order for **unknown** rates.

#### Sufficiency with known rates

For distinct $i,j,k,l$, the score
$$
 g=(Y_i-Y_j)(Y_k-\beta)(1-\alpha-Y_l)
$$
is a difference of two degree-three products. Its conditional expectation given the latent mask is $\lambda^3$ times the difference between the indicators of exact quartet pairs $ik$ and $jk$. Only conditional three-wise independence is used. At either global observed constant the score is zero, so its retained mean is the raw mean divided by the positive retention probability.

A balanced quartet $((a,b),(c,d))$ permits pairs $ab,cd$; a comb $(a,(b,(c,d)))$ permits $ab,bc,bd,cd$. Every legal pair has an adjacent forbidden pair, and a forbidden pair never beats an adjacent pair in expectation. Thus positive comparisons recover the permitted set. This determines the quartet: for a comb the unique vertex of degree one is the outer leaf and the unique vertex of degree three is the second leaf. The rooted quartets determine every rooted triple, hence the tree: the leaves under the least common ancestor of $i,j$ are $i,j$ and precisely those other $k$ for which the triple does not group $i,j$ together. These statements require at least four leaves. The score's absolute value is at most one; a legal versus forbidden comparison has retained mean at least $\lambda^3\varepsilon$ if $\varepsilon$ is a common positive floor on legal projected pairs.

#### A change invisible to pairwise measurements

On a disjoint leaf set $Z$ take any rooted binary tree, denoted by the same symbol. Write juxtaposition for unions and define
$$
 B=(((a,b),c),Z),\qquad C=((a,(b,c)),Z).
$$
The two legal languages differ only in $cZ$ (exclusive to $B$) and $aZ$ (exclusive to $C$). Indeed the only changed clades are $ab$ and $bc$, all nonempty subsets of $abc$ are legal on either side, and subtracting the changed clade from the full root produces exactly the two exceptions.

Using point masses on disjoint blocks $\{a,c\},\{b\},Z$, define the signed measure
$$
 v=(\delta_a-\delta_c)\otimes(\delta_\varnothing-\delta_b)
       \otimes(\delta_Z-\delta_\varnothing).
$$
Its positive atoms are $aZ,ab,c,bcZ$, and its negative atoms are $a,abZ,cZ,bc$. Let $m$ be the size of the nonempty language of $B$ and $\eta=1/(2m-1)$. Give $p$ mass $\eta$ on $cZ$ and $2\eta$ on each common word. Then $q=p+\eta v$ gives zero mass to $cZ$, mass $\eta$ to $aZ$, and mass at least $\eta$ to every common word. These are probability laws with full nonempty support on their respective trees. Every legal projected pair has mass at least $\eta$, because nested clades on a restricted tree lift to nested clades on the full tree via their least common ancestors.

For $S$ a subset of labels, write $\chi_S(x)=(-1)^{|S\cap x|}$. The coefficient $\sum_x v_x\chi_S(x)$ is nonzero exactly when $S$ contains **one of $a,c$, the label $b$, and an odd number of labels in $Z$**. This follows immediately by multiplying the three block differences. In particular the two latent laws agree on every one- and two-coordinate marginal.

#### One fixed, full-support error channel at nine leaves

Let $|Z|=6$. Set $Y=X\mathbin{\mathrm{xor}}N$ with the mask $N$ independent of $X$, and $s_i=(-1)^{N_i}$. A biased sign below means $+1$ with probability $3/4$, so mean $1/2$. Draw one of the following regimes for each column. Conditional on the regime, the two blocks are independent.

| Regime | Signs on $a,b,c$ | Signs on $Z$ |
|---|---|---|
| Probability $2/7$ | With probability $5/6$ use one common biased sign; otherwise use three independent biased signs. | With probability $1/4$ use six independent fair signs; otherwise choose uniformly among the vectors with sum zero. |
| Probability $5/7$ | Uniform on $+++, -++, +-+, ++-$. | Choose sign sum $2,4,6$ with probabilities $3/80,66/80,11/80$ respectively, then choose uniformly at that sum. |

The first regime alone gives every error mask positive probability. The three left-hand signs have mean $1/2$ in both regimes and distinct-pair product means $7/8,0$, respectively. The six right-hand signs have means $0,7/10$ and distinct-pair product means $-3/20,41/100$: for a uniformly permuted sign vector with sum $s$, the latter is $(s^2-6)/30$. Mixing yields mean $1/2$ for every sign and product mean $1/4$ for every distinct pair, including cross-block pairs. Thus all errors are pairwise independent Bernoulli$(1/4)$, conditionally as well as marginally.

For every coefficient in the support of $v$, the noise moment $\mathbb E\prod_{i\in S}s_i$ vanishes in both regimes. In the first regime the right-hand block is invariant under simultaneous sign reversal and the selected number is odd. In the second regime the selected two left-hand signs have product mean zero. Since $\chi_S(X\mathbin{\mathrm{xor}}N)=\chi_S(X)\chi_S(N)$, all output coefficients agree. The characters form a basis on the binary cube (their mutual inner products under the uniform measure are zero), so the output laws coincide. No test can have both errors below $1/2$ at any horizon.

**For arbitrary $n\ge4$, allowing smaller $\lambda$.** Use the same trees and signed change, and assign each sign vector mass
$$
 2^{-n}\left(1+\lambda\sum_i s_i+\lambda^2\sum_{i<j}s_i s_j\right),
 \qquad 0<\lambda<1/\sqrt n .
$$
The parenthesis equals $\big((1+\lambda\sum_i s_i)^2+1-n\lambda^2\big)/2>0$. Orthogonality gives total mass one, the first two moments $\lambda,\lambda^2$, and zero moments of every higher order, hence the same collision at $\alpha=\beta=(1-\lambda)/2$. This last formula alone does **not** give the nine-leaf $\lambda=1/2$ example.

**Replay.** Run **python3 -IBS check_independence.py** with Python 3.10+ and the standard library. The checker enumerates the six unlabelled shapes on six leaves, tests all projected quartet floors, checks every pairwise error probability, and compares every raw output cell by exact XOR convolution, independently of the Walsh argument. The arbitrary-size extension above is analytic.

### Robust abstention with fixed calibration

**Calibrated reference rates: a robust abstention rule and two sharp tolerance orders**

Consider i.i.d. binary columns on a labelled rooted binary tree, $n\ge4$. Each latent support $X$ is empty, a clade or a clade minus a proper subclade. Every legal exact pair on every induced quartet has latent probability at least $\varepsilon>0$. Keep every observed nonconstant column. The two global observed constants may each be kept independently with an unknown fixed probability. The data are $L$ retained columns; no rejected counts are used.

The calibration inputs are **fixed before looking at the data**: reference deletion and addition rates $\alpha,\beta$, $\lambda=1-\alpha-\beta>0$, the floor $\varepsilon$, and the error envelope below. These are assumptions, not estimated guarantees. All error constraints apply **before filtering, conditional on the entire mask $X$**. No independence among coordinates is otherwise assumed.

#### 1. A bias bound using at most three-coordinate moments

Write $m_u=\beta+\lambda u$ for $u=0,1$, and $R_i=Y_i-m_{X_i}$. Suppose that, for each set $S$ of one, two or three distinct indices,
$$
 \left|\mathbb E\left[\prod_{i\in S}R_i\mid X\right]\right|\le\eta_{|S|}.
$$
For adjacent quartet pairs $ik,jk$ with fourth leaf $l$, put
$$
 g_{ij;k,l}=(Y_i-Y_j)(Y_k-\beta)(1-\alpha-Y_l),\quad
 M=\max(\beta,1-\beta)\max(\alpha,1-\alpha).
$$
Then $|g|\le M$. With $d=X_i-X_j,\ u=X_k,\ v=1-X_l,\ D=R_i-R_j$, the exact expansion is
$$
 g-\lambda^3duv=
 \lambda^2(Duv+dR_kv-duR_l)
 +\lambda(DR_kv-DuR_l-dR_kR_l)-DR_kR_l.
$$
The raw conditional mean therefore differs from $\lambda^3duv$ by at most
$$
 b=4\lambda^2\eta_1+5\lambda\eta_2+2\eta_3.             \tag{1}
$$
Here $duv$ is the signed difference of the two exact latent pair indicators on the quartet. No four-bit error moment enters.

**Alternative input.** If every conditional three-bit law is within total variation $\tau$ of its reference product law, use $b=2M\tau$ instead. Indeed, split $Y_i-Y_j=(Y_i-1/2)-(Y_j-1/2)$; each of the two products has range width at most $M$. The reference product gives the same ideal mean. This is a different assumption from bounds only on selected moments.

#### 2. Filtering: a lower bound that does not require a rejected count

For $u,v\in\{0,1\}$ let $d_{uv}=m_u+m_v-2m_um_v$ and set
$$
 D_{uv}=\big[d_{uv}-(|1-2m_u|+|1-2m_v|)\eta_1-2\eta_2\big]_+.
$$
For the TV alternative take $D_{uv}=[d_{uv}-\tau]_+$. These are lower bounds on the conditional probability of observed disagreement for two bits with latent values $u,v$, by expanding $Y_i+Y_j-2Y_iY_j$, or by marginalization.

Three observed bits are mixed precisely when two of the three pairs disagree. Thus the conditional mixed probability is at least
$$
 \rho_1=D_{01}+\tfrac12\min(D_{00},D_{11})
 \quad\text{on a mixed latent triple},\qquad
 \rho_0=\min(\rho_1,\tfrac32D_{00},\tfrac32D_{11})
 \quad\text{on any triple}.
$$
Any fixed triple extends to a quartet. Each of the at least two legal exact quartet pairs makes that triple mixed, on disjoint events of probability at least $\varepsilon$ each. A mixed observed triple guarantees retention, so the global retention probability $r$ satisfies
$$
 r\ge\rho:=\rho_0+2\varepsilon(\rho_1-\rho_0).              \tag{2}
$$
The score $g$ vanishes on both global observed constants. Its retained expectation is its raw mean **divided by $r$**, not its raw mean.

#### 3. A simultaneous rule, including nested rivals

Take a predetermined family of $q$ quartets covering all rooted triples, for example all $\binom{n-1}3$ quartets through one anchor. For a single quartet test take $q=1$. Let $s=\lambda^3\varepsilon$. Abstain if $\rho=0$ or $b\ge s$. Otherwise, for each exact pair $I$ on each quartet let $\widehat V_I$ be the largest empirical mean of $g$ comparing $I$ against an adjacent pair, always with $I$ positive. Set
$$
 t=M\sqrt{2\log(24q/\xi)/L},\qquad 0<\xi<1.
$$
Keep a candidate quartet signature only if **both** conditions hold:
* for every pair it permits, $\widehat V_I\ge s-b-t$;
* for every pair it forbids, $\widehat V_I\le b/\rho+t$.

A balanced quartet $((a,b),(c,d))$ permits $ab,cd$. A comb $(a,(b,(c,d)))$ permits $ab,bc,bd,cd$. Check each of the 15 labelled signatures. If any quartet lacks a unique surviving signature, or the signatures are inconsistent, abstain. Otherwise output their rooted tree. One can reconstruct via triples: the descendants of the least common ancestor of $i,j$ are $i,j$ and all other $k$ for which the triple does not group $i,j$. Check the resulting clades and quartet signatures.

**Guarantee.** Every legal pair has an adjacent forbidden pair, so its population maximum is at least $(s-b)/r\ge s-b$. Every forbidden pair has maximum at most $b/r\le b/\rho$. One-sided Hoeffding over 24 directed comparisons per quartet gives simultaneous absolute error at most $t$ with probability at least $1-\xi$, since the reverse comparisons supply the other tails. On this event the true signatures all survive. Thus the probability of any erroneous output is at most $\xi$, **not** a conditional error guarantee given non-abstention. Moreover if
$$
                       s-b-b/\rho>2t,                       \tag{3}
$$
all wrong signatures are excluded on this event. Merely checking positive wins would not exclude a rival whose permitted pair set strictly contains the true one. Failure of (3) is not a proof of nonidentifiability.

#### 4. How large a violation can the guarantee tolerate?

The following two lower constructions use nonempty full legal support with each word of mass at least $\varepsilon$. Thus they also satisfy the projected floor: clades on a restriction lift by choosing the least common ancestors of their labels, and strict nesting is preserved. The orders below are for fixed $n$, small $\varepsilon$, and enough observations to make $t$ smaller than half the displayed population gap. They are not sharp constants.

##### A. Interior calibration, exact one- and two-bit laws

At $\alpha=\beta=1/4,\ \eta_1=\eta_2=0$, (2) gives $\rho\ge9/16$. If $\eta_3\le\varepsilon/64$, (3)'s left side is at least $11\varepsilon/288$. Conversely, a conditional third-moment allowance $\eta_3=\varepsilon/4$ already permits an exact collision. Each alternative has input-independent, fully supported additive XOR error with those exact one- and two-bit marginals. The **two joint error laws can differ** inside the same calibration envelope.

Take $B=(((a,b),c),Z), C=((a,(b,c)),Z)$ for any rooted tree on the remaining leaves $Z$, identifying sets by juxtaposition. The exclusive words are $cZ$ and $aZ$: all nonempty subsets of $abc$ are legal in both, and subtracting the only changed clade from the full root gives those exceptions. Let
$$
 v=\delta_{aZ}+\delta_{ab}+\delta_c+\delta_{bcZ}
    -\delta_a-\delta_{abZ}-\delta_{cZ}-\delta_{bc}.
$$
Give $p$ mass $\varepsilon$ on $cZ$, $2\varepsilon$ on every common word, and put the remaining mass on the full word. Set $q=p+\varepsilon v$. They are full laws on their respective nonempty languages. Use $0<\varepsilon\le4^{-n}/4$.

For a signed measure $p$ let $\widehat p(S)=\sum_xp_x(-1)^{|S\cap x|}$. Every $|\widehat p(S)|\ge1/2$, since the mass off the full word is at most $2^{n+1}\varepsilon\le1/4$. The signed change factors over $\{a,c\},\{b\},Z$ as $(\delta_a-\delta_c)\otimes(\delta_\varnothing-\delta_b)\otimes(\delta_Z-\delta_\varnothing)$. Thus $\widehat v=0$ through degree two, and all magnitudes are at most eight. For $q$ use independent flips of probability $1/4$, with noise law $\widehat G(S)=2^{-|S|}$. For $p$ use
$$
                    \widehat F(S)=\widehat G(S)\widehat q(S)/\widehat p(S).
$$
The spectra of $F,G$ agree through degree two and differ by at most $2\varepsilon$ elsewhere. By inverse Walsh transform, every atom of $F$ is at least $4^{-n}-2\varepsilon>0$; total mass is one. First and second marginal laws are unchanged. For a triple the centered residual product mean has magnitude at most $2\varepsilon/8$: write $R_i=-(-1)^{X_i}((-1)^{N_i}-1/2)/2$ for error mask $N$. Lower-degree terms coincide with the product reference. Equivalently each triple differs from the reference by TV at most $\varepsilon$, by inversion on just that triple. The two raw laws agree exactly since XOR convolution multiplies spectra. Even observing all columns cannot resolve this ambiguity. The worst-case tolerable third-moment error is therefore of order $\varepsilon$ for this interior calibration.

##### B. A noiseless reference allowing small first-moment errors

At $\alpha=\beta=0$, if all $\eta_j\le\varepsilon^2/44$, then $b\le\varepsilon^2/4$, $\rho\ge2\varepsilon(1-\varepsilon^2/11)$, and the population gap in (3) exceeds $\varepsilon/2$ for $0<\varepsilon\le1/2$. In contrast to A, a violation of order $\varepsilon^2$ suffices for exact ambiguity **with one common error channel** if constants are discarded.

Take $B=((a,b),Z)$ and $C=(a,(b,Z))$ with $n\ge4$. Every $B$-word is legal on $C$: the missing clade $ab$ is the full set minus $Z$, its smaller differences are singletons and its complement is $Z$. The inclusion is strict, since on any quartet $a,b,c,d$ with $c,d\in Z$ the comb adds $bc,bd$. Let $m$ count common nonconstant words and $k>0$ count $C$-exclusive words. Assume $\varepsilon\le 1/[2(m+k+1)]$.

Give $p$ mass $\varepsilon$ on each common nonconstant word and the remainder on the full word. Give $q$ mass $\varepsilon$ on each exclusive word and on the full word, spreading the rest uniformly on the $m$ common nonconstants. Use the same channel for both: identity except that the full word changes to **each** exclusive word with probability
$$
               \theta=\frac{m\varepsilon^2}{1-(m+k+1)\varepsilon+mk\varepsilon^2}.
$$
Total change probability is $k\theta\le2mk\varepsilon^2\le1/8$. Even the full conditional TV error from the reference, and hence all three moment errors, are bounded by this. The raw nonconstant probabilities are proportional: on common words the ratio $P/Q$ is $c=m\varepsilon/[1-(k+1)\varepsilon]$; on exclusive words it is $(1-m\varepsilon)\theta/(\varepsilon+\varepsilon\theta)=c$. Discarding both constants therefore gives identical retained laws. Rejection counts are not observed. This construction allows first-moment errors, not exact noiseless per-bit means, which would force no error at all.

#### 5. Falsifiable synthetic control

Run **python3 -IBS check_robust_moments.py** with Python 3.10+ and the standard library. The positive control is a uniform balanced four-leaf law over its 11 nonempty legal masks, $\varepsilon=1/16$, independent reference flips of probability $1/4$, with the error mass at each $N$ perturbed by $(-1)^{|N\cap\{a,b,c\}|}/(16\cdot1024)$. This preserves pairwise calibration and gives $\eta_3=1/8192$. With $t=1/512$, (3) holds. The checker must recover exactly the balanced signature on raw and filtered population tables, and verifies the score bias on all conditional rows. This is deterministic exact arithmetic, not a simulated success rate. For actual i.i.d. synthetic observations, $L=2^{20}$ gives $t<1/512$ at $\xi=1/20$ on one quartet.

The negative controls check both collisions by direct probability comparisons, not only by restating the moment argument. These tests neither validate a real observation channel nor infer a real tree. If the calibration envelope, projection floor or filtering assumption lacks independent support, the coverage statement has no established application.

### Observation replay

Python 3.10+ and the standard library suffice. Copy each of the three Python blocks below to its indicated filename, or use this extraction command from a directory containing the complete note. It creates a **new** directory and does not execute the extracted files. Review each one before running it with **python3 -IBS**. Standalone section names in the source comments refer to the proofs above.

```sh
python3 -IBS - j-a-martins-1.md <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text(encoding='utf-8')
names = {'check_seven_four.py', 'check_independence.py', 'check_robust_moments.py'}
pattern = r'^#### Observation replay: (check_\w+\.py)\n\n```python\n(.*?)^```$'
blocks = re.findall(pattern, s, re.M | re.S)
if len(blocks) != len(names) or {k for k, _ in blocks} != names:
    raise ValueError('missing or repeated observation certificate')
folder = Path('observation-replay')
folder.mkdir()
for name, code in blocks:
    (folder / name).write_bytes(code.encode('utf-8'))
PY
```

A clean replay should give:

| File | What to check |
|---|---|
| check_seven_four.py | 62 equal nonconstant cells on six labels; 900, 3,870, 1,170, 0 unresolved ordered six-pairs under the four regimes. For seven labels, 114,334 shape/label comparisons per regime, with 0, 6, 0, 0 requiring the additional reverse-comb score. |
| check_independence.py | 512 positive noise atoms and 36 independent pairs; all 3,072 raw output cells agree across six tree pairs. |
| check_robust_moments.py | 384 conditional score comparisons, 224 moment checks, unique recovery under five retention rules; seven interior and fourteen boundary collisions at sizes four through ten. |

The first replay is part of a finite proof. The later two verify exact synthetic witnesses; they do not substitute for the probability bounds or the analytic extensions.

#### Observation replay: check_seven_four.py

```python
"""Degree-four finite sign certificate on seven labels and exact six-label collision.

Python 3.10+, standard library. No numerical tolerances, solvers, or data.
Run as: python3 -IBS check_seven_four.py
"""
from functools import cache
from itertools import permutations, product
from math import prod


def check(condition):
    if not condition:
        raise AssertionError("inconsistent certificate")


@cache
def trees(mask):
    """All rooted binary trees as frozensets of clade bit masks."""
    if mask.bit_count() == 1:
        return (frozenset([mask]),)
    return tuple(left | right | {mask}
                 for side in range(1, mask)
                 if side & mask == side and side < (mask ^ side)
                 for left in trees(side) for right in trees(mask ^ side))


def shape(t):
    def visit(clade):
        if clade.bit_count() == 1:
            return "*"
        # The numerically greatest proper subclade is maximal by inclusion.
        child = max(x for x in t if x != clade and x & clade == x)
        return "(" + "".join(sorted((visit(child), visit(clade ^ child)))) + ")"
    return visit(max(t))


def language(t):
    # Includes empty (equal clades), even if the full law forbids it.
    return t | {a ^ b for a in t for b in t if a & b == b}


def packed(masks):
    return sum(1 << x for x in set(masks))


def forced(legal):
    """Six-bit words forced by the value of an exact pair on 4 or 5 bits."""
    result = set()
    for keep in range(64):
        if keep.bit_count() not in (4, 5):
            continue
        for x in legal:
            pair = x & keep
            if pair.bit_count() == 2 and all(
                    y == x or y & keep != pair for y in legal):
                result.add(x)
    return packed(result)


def matchings(bits, free=()):
    if not bits:
        yield (), free
        return
    yield from matchings(bits[1:], free + bits[:1])
    for j in range(1, len(bits)):
        for previous, remainder in matchings(bits[1:j] + bits[j+1:], free):
            yield ((bits[0], bits[j]),) + previous, remainder


def certificates(da, db, a, b):
    """Bitsets (positive, negative, strong) for each law.

    +1/-1 mean allowed weak signs, and +2/-2 guarantee strength.
    """
    selectors = (
        ((2, 2), (2, 2)),        # no selector
        ((0, 2), (-db, b)),      # Y - beta_P
        ((db, a), (0, 2)),       # Y - beta_Q
        ((2, 0), (a, -da)),      # 1 - alpha_P - Y
        ((b, da), (2, 0)),       # 1 - alpha_Q - Y
    )
    all_words = (1 << 64) - 1
    bits = tuple(1 << i for i in range(6))
    ones = {i: packed(x for x in range(64) if x & i) for i in bits}
    for pairs, rest in matchings(bits):
        if not pairs:
            continue
        positive, negative = all_words, 0
        for i, j in pairs:
            plus, minus = ones[i] & ~ones[j], ones[j] & ~ones[i]
            positive, negative = ((positive & plus) | (negative & minus),
                                  (positive & minus) | (negative & plus))
        for choices in product(selectors, repeat=len(rest)):
            degree = len(pairs) + sum(x != selectors[0] for x in choices)
            if degree > 4:
                continue
            certificate = []
            for law in range(2):
                p, n, s = positive, negative, positive | negative
                for bit, choice in zip(rest, choices):
                    x, y = choice[law]
                    one, zero = ones[bit], all_words ^ ones[bit]
                    plus = (zero if x > 0 else 0) | (one if y > 0 else 0)
                    minus = (zero if x < 0 else 0) | (one if y < 0 else 0)
                    strong = ((zero if abs(x) == 2 else 0) |
                              (one if abs(y) == 2 else 0))
                    p, n = (p & plus) | (n & minus), (p & minus) | (n & plus)
                    s &= strong
                check(s and not (s & ~(p | n)) and not (p & n))
                certificate.extend((p, n, s))
            yield tuple(certificate)


def rename(t, perm):
    return packed(sum(1 << j for i, j in enumerate(perm) if x & (1 << i))
                  for x in t)


@cache
def restrictions(t):
    """Delete each label and compress the higher bit indices by one."""
    return tuple(packed({(x & ((1 << j) - 1)) | ((x >> (j + 1)) << j)
                         for x in t} - {0}) for j in range(7))


def unresolved(six, representatives, regime):
    certs = list(certificates(*regime))
    check(len(certs) == 15 * (5**4 - 4**4) + 45 * 5**2 + 15)
    data = {t: (packed(language(t)), forced(language(t))) for t in six}
    missing = []
    for t in representatives:
        legal, witnesses = data[t]
        choices = set()
        for pp, pn, ps, qp, qn, qs in certs:
            # ban is the forbidden sign on Q. If P already has a forced
            # strong word, Q need not have one. Otherwise require it on Q.
            demand = None if witnesses & ps else qs
            if not legal & pn:
                choices.add((qp, demand))
            if not legal & pp:
                choices.add((qn, demand))
        for u, (other, marked) in data.items():
            if u != t and not any(not (other & ban) and
                                  (need is None or marked & need)
                                  for ban, need in choices):
                missing.append((t, u))
    return {(rename(t, perm), rename(u, perm))
            for perm in permutations(range(6)) for t, u in missing}


def comb(order, root_cherry):
    t = {1 << i for i in order}
    t.update(sum(1 << i for i in order[j:]) for j in range(6))
    if root_cherry:
        t.remove(127 ^ (1 << order[0]))
        t.add((1 << order[0]) | (1 << order[1]))
    return frozenset(t)


def reverse_certificate(seven):
    """Check the extra degree-four sign proof on all four templates."""
    valid = set(seven)
    for c in (False, True):
        left = comb(tuple(range(7)), c)
        right = comb(tuple(reversed(range(7))), c)
        check(left in valid and right in valid)
        nonzero = {}
        for word in language(left):
            x = [(word >> i) & 1 for i in range(7)]
            value = (x[2] - x[5]) * (x[0]*(1-x[1]) - x[3]*(1-x[4]))
            if value:
                nonzero[word] = value
        expected = {104: 1, 12: -1, 15: -1}
        if not c:
            expected[14] = -1
        check(nonzero == expected)
        check({x for x in language(left) if x & 60 == 40} == {104})
        active = set()
        for word in language(right):
            x = [(word >> i) & 1 for i in range(7)]
            if x[6] and x[2] != x[5]:
                active.add(word)
                if word in (112, 120):
                    check(x[2] - x[5] == -1 and x[:2] == [0, 0] and x[4])
                else:
                    check(x[:2] == x[3:5])
        check(active == {95, 96, 112, 120, 123})
    orbit = {(comb(p, c), comb(p[::-1], e))
             for p in permutations(range(7))
             for c, e in product((False, True), repeat=2)}
    check(len(orbit) == 11340)
    return orbit


def exhaust():
    six, seven = trees(63), trees(127)
    reps6 = tuple({shape(t): t for t in six}.values())
    reps7 = tuple({shape(t): t for t in seven}.values())
    check(len(set(six)) == len(six) == 945 and len(reps6) == 6)
    check(len(set(seven)) == len(seven) == 10395 and len(reps7) == 11)
    check({x for t in seven for x in restrictions(t)} ==
          {packed(t) for t in six})
    orbit = reverse_certificate(seven)
    for regime, expected, extra in [
            ((1, 1, 2, 2), 900, 0), ((1, -1, 2, 2), 3870, 6),
            ((2, -2, 1, 2), 1170, 0), ((2, -2, -1, 2), 0, 0)]:
        missed = unresolved(six, reps6, regime)
        check(len(missed) == expected)
        number = rescued = 0
        for t in reps7:
            for u in seven:
                if u != t:
                    if not any(x != y and (x, y) not in missed
                               for x, y in zip(restrictions(t), restrictions(u))):
                        check(regime == (1, -1, 2, 2) and (t, u) in orbit)
                        rescued += 1
                    number += 1
        check(number == 11 * 10394 and rescued == extra)
        print(regime, "unresolved six-label ordered pairs:", len(missed),
              "certified seven-label comparisons:", number, "rescued:", rescued)


def channel(a, b, weights):
    """Integer channel tensor application by direct summation."""
    matrix = ((10 - b, a), (b, 10 - a))
    return [sum(w * prod(matrix[(y >> i) & 1][(x >> i) & 1]
                         for i in range(6)) for x, w in weights.items())
            for y in range(64)]


def collision():
    base = {1, 2, 4, 8, 16, 32, 3, 12, 48, 63}
    t, u = frozenset(base | {15}), frozenset(base | {51})
    check(t != u and t in trees(63) and u in trees(63))
    p = dict(zip(sorted(language(t)),
                 [27, 21, 21, 93, 9, 6, 9, 6, 151, 16, 16, 77, 9,
                  8, 9, 8, 153, 252, 16, 16, 204, 8, 8, 229], strict=True))
    q = dict(zip(sorted(language(u)),
                 [229, 16, 16, 124, 8, 8, 204, 57, 8, 16, 21, 8, 16,
                  21, 205, 6, 6, 187, 9, 9, 153, 9, 9, 27], strict=True))
    check(sum(p.values()) == sum(q.values()) == 1372)
    check(min(p.values()) == min(q.values()) == 6)
    r, s = channel(2, 1, p), channel(1, 2, q)
    check(sum(r) == sum(s) == 1372000000)
    check([x - y for x, y in zip(r, s)] == [-29400000] + 62 * [0] + [29400000])
    check(sum(r[1:-1]) == sum(s[1:-1]) == 1272680234)
    print("Six-label collision: 62 equal retained coordinates, common retention.")


if __name__ == "__main__":
    collision()
    exhaust()
```

#### Observation replay: check_independence.py

```python
"""Exact finite obstruction for INDEPENDENCE.md; Python 3.10+, no external data."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, lcm

def need(test):
    if not test:
        raise ArithmeticError("conditional independence check failed")

@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple((x, y) for k in range(1, n//2+1)
                 for x in shapes(k) for y in shapes(n-k)
                 if k*2 != n or x <= y)

def language(t):
    clades = set()
    bits = iter(1 << k for k in range(9))

    def down(t):
        u = next(bits) if not t else down(t[0]) | down(t[1])
        clades.add(u)
        return u

    need(down(t) == 511)
    return clades | {x-y for x in clades for y in clades if x != y and x & y == y}

def error_distribution():
    raw = []
    for n in range(512):
        i = (n & 7).bit_count()  # minus signs in the left block
        j = (n >> 3).bit_count()
        common = {0: F(3, 4), 3: F(1, 4)}.get(i, 0)
        left1 = F(5, 6)*common + F(1, 6)*F(3**(3-i), 4**3)
        right1 = F(1, 4*64) + F(3, 4*comb(6, 3))*(j == 3)
        left2 = F(int(i <= 1), 4)
        right2 = F({0: 11, 1: 66, 2: 3}.get(j, 0), 80*comb(6, j))
        raw.append(F(2, 7)*left1*right1 + F(5, 7)*left2*right2)

    den = lcm(*(z.denominator for z in raw))
    w = [int(den*z) for z in raw]
    need(min(w) > 0 and sum(w) == den)
    for i, j in combinations(range(9), 2):
        mask = 1 << i | 1 << j
        for pattern in (0, 1 << i, 1 << j, mask):
            value = sum(v for n, v in enumerate(w) if n & mask == pattern)
            need(16*value == 3**(2-pattern.bit_count())*den)
    # Not three-wise independent: the marginal on a,b and one outside bit
    # has zero third sign moment, versus 1/8 under independent flips.
    need(sum((-1)**((n & 11).bit_count())*v for n, v in enumerate(w)) == 0)
    return w

def check(z, noise):
    a, b, c, Z = 1, 2, 4, 504
    B = language(((((), ()), ()), z))
    C = language((((), ((), ())), z))
    need(B-C == {c | Z} and C-B == {a | Z})
    p = [int(x in B) + int(x in B & C) for x in range(512)]
    q = p.copy()
    for x in (a | Z, a | b, c, b | c | Z):
        q[x] += 1
    for x in (a, a | b | Z, c | Z, b | c):
        q[x] -= 1
    den = 2*len(B)-1
    for law, support in ((p, B), (q, C)):
        need(sum(law) == den and min(law) >= 0)
        need({x for x, v in enumerate(law) if v} == support)
        for quartet in combinations(range(9), 4):
            mask = sum(1 << j for j in quartet)
            legal = {x & mask for x in support if (x & mask).bit_count() == 2}
            need(len(legal) in (2, 4))
            need(all(sum(law[x] for x in support if x & mask == target) >= 1
                     for target in legal))

    for i, j in combinations(range(9), 2):
        mask = 1 << i | 1 << j
        for pattern in (0, 1 << i, 1 << j, mask):
            need(sum(p[x]-q[x] for x in B | C if x & mask == pattern) == 0)
    P = [sum(p[x]*noise[x ^ y] for x in B) for y in range(512)]
    Q = [sum(q[x]*noise[x ^ y] for x in C) for y in range(512)]
    need(P == Q and min(P) > 0 and sum(P) == den*sum(noise))
    return den

if __name__ == "__main__":
    trees = shapes(6)
    need(len(trees) == 6)
    noise = error_distribution()
    denominators = sorted(check(z, noise) for z in trees)
    print("512 positive error masks; all 36 pairwise laws independent at flip rate 1/4")
    print("6 tree pairs; 1512 legal projected quartet checks; 3072 raw output cells agree")
    print("Latent mass floor denominators:", denominators)
```

#### Observation replay: check_robust_moments.py

```python
"""Exact finite controls for ROBUST-MOMENTS.md; synthetic binary tables only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial, lcm, prod

def need(ok):
    if not ok:
        raise ArithmeticError("robustness control failed")

def words(tree):
    clades = set()
    def down(t):
        if isinstance(t, int):
            mask = t
        else:
            mask = down(t[0]) | down(t[1])
        clades.add(mask)
        return mask
    down(tree)
    return clades | {x ^ y for x in clades for y in clades if x != y and x & y == y}

def pair(w):
    return frozenset(x for x in w if x.bit_count() == 2)

def signatures():
    sig = {pair(words(t))
           for a,b,c,d in permutations((1,2,4,8))
           for t in (((a,b),(c,d)),(a,(b,(c,d))))}
    need(len(sig) == 15)
    return sig

def control():
    # Unit of probability for the perturbed four-bit XOR noise: 1/16384.
    noisy = [64*3**(4-y.bit_count()) + (-1)**((y & 7).bit_count()) for y in range(16)]
    den = sum(noisy)
    need(min(noisy) > 0 and den == 16384)
    leaves = (1,2,4,8)
    M, lam, eps, eta3, t = F(9,16), F(1,2), F(1,16), F(1,8192), F(1,512)
    b, s, rho = 2*eta3, lam**3*eps, F(19,32)
    need(s-b-b/rho > 2*t)
    # An exact upper bound on log(480) from a positive exponential partial sum.
    need(sum(F(25,4)**j/factorial(j) for j in range(20)) > 480)
    need(2*M**2*F(25,4) < 2**20*t**2)
    target = words(((1,2),(4,8)))
    need(len(target) == 11)
    data = [sum(noisy[x ^ y] for x in target) for y in range(16)]
    comparisons = {}
    for i,j,k,l in permutations(leaves):
        # Numerator of 16*g, since beta=1/4=alpha.
        g = [(int(bool(y&i))-int(bool(y&j))) *
             (4*bool(y&k)-1)*(3-4*bool(y&l)) for y in range(16)]
        need(g[0] == g[-1] == 0 and max(map(abs,g)) <= 16*M)
        for x in range(16):
            obs = F(sum(noisy[x ^ y]*g[y] for y in range(16)),16*den)
            ideal = lam**3*(int(x == i|k)-int(x == j|k))
            need(abs(obs-ideal) <= b)
        comparisons.setdefault(i|k,[]).append(g)
    need(len(comparisons) == 6 and all(len(a) == 4 for a in comparisons.values()))
    for x in range(16):
        for j in (1,2,3):
            for sel in combinations(leaves,j):
                residual = sum(noisy[x ^ y]*prod(4*bool(y&i)-1-2*bool(x&i)
                                                  for i in sel) for y in range(16))
                exact = F(abs(residual),den*4**j)
                need(exact == (eta3 if sum(sel) == 7 else 0))
    for r0,r1 in ((0,0),(0,9),(9,0),(9,9),(2,7)):
        w = [r0*data[0], *(9*z for z in data[1:-1]), r1*data[-1]]
        need(F(sum(w),9*sum(data)) >= rho)
        V = {key:max(F(sum(u*v for u,v in zip(g,w)),16*sum(w)) for g in scores)
             for key,scores in comparisons.items()}
        def fits(candidate, slack):
            return all(v >= s-b-slack if key in candidate else v <= b/rho+slack
                       for key,v in V.items())
        need([sig for sig in signatures() if fits(sig,t)] == [pair(target)])
        # At error t in either direction: true always passes, rivals always fail.
        need(fits(pair(target),0))
        need([sig for sig in signatures() if fits(sig,2*t)] == [pair(target)])
    print("Positive: 384 conditional scores, 224 residual moments, 5 filters, unique tree")

def walsh(v):
    w = list(v)
    bit = 1
    while bit < len(w):
        for x in range(len(w)):
            if x & bit:
                continue
            a,b = w[x],w[x+bit]
            w[x],w[x+bit] = a+b,a-b
        bit *= 2
    return w

def common_tree(leaves):
    if len(leaves) == 1:
        return leaves[0]
    k = len(leaves)//2
    return common_tree(leaves[:k]),common_tree(leaves[k:])

def interior(n):
    N = 2**n
    H = 4**(n+1)  # epsilon=1/H
    leaves = [1 << k for k in range(n)]
    a,b,c = leaves[:3]
    rest = common_tree(leaves[3:])
    Z = sum(leaves[3:])
    B = words((((a,b),c),rest))
    C = words(((a,(b,c)),rest))
    need(B-C == {c|Z} and C-B == {a|Z})
    p = [int(x in B)+int(x in B & C) for x in range(N)]
    p[-1] += H-sum(p)
    q = p[:]
    for x in (a|Z,a|b,c,b|c|Z):
        q[x] += 1
    for x in (a,a|b|Z,c|Z,b|c):
        q[x] -= 1
    for w,support in ((p,B),(q,C)):
        need(sum(w) == H and min(w) >= 0 and {x for x,t in enumerate(w) if t} == support)
    ph,qh = walsh(p),walsh(q)
    need(min(abs(z) for z in ph) >= H//2)
    G = [3**(n-x.bit_count()) for x in range(N)]
    Gden = sum(G)
    gh = walsh(G)
    fh = [F(gv*qv,pv) for pv,qv,gv in zip(ph,qh,gh)]
    for mask,z in enumerate(fh):
        need(abs(z-gh[mask])*H <= 2*Gden)
        if mask.bit_count() <= 2:
            need(z == gh[mask])
    base = lcm(*(z.denominator for z in fh))
    Fw = walsh([int(z*base) for z in fh])
    Fden = N*base*Gden
    need(sum(Fw) == Fden and min(Fw)*2*Gden >= Fden)
    # Verify all triple TVs and conditional centered moments using the raw masks.
    # In an additive channel changing the input only changes the residual signs.
    for triple in combinations(leaves,3):
        mask = sum(triple)
        diff = {}
        for x in range(N):
            y = x & mask
            diff[y] = diff.get(y,0) + Fw[x]*Gden-G[x]*Fden
        need(sum(abs(v) for v in diff.values())*H <= 2*Fden*Gden)
        mu = sum(t*prod(4*bool(x&bit)-1 for bit in triple) for x,t in enumerate(Fw))
        need(abs(mu)*4*H <= 64*Fden)
    # Direct convolution, independently of spectral cancellation.
    for y in range(N):
        left = sum(p[x]*Fw[x ^ y] for x in B)
        right = sum(q[x]*G[x ^ y] for x in C)
        need(left*Gden == right*Fden)

def boundary(n):
    a,b,*z = [1 << k for k in range(n)]
    Z = common_tree(z)
    B = words(((a,b),Z))
    C = words((a,(b,Z)))
    full = 2**n-1
    common,exclusive = B-{full},C-B
    m,k = len(common),len(exclusive)
    need(B < C and full in C and k)
    for h in (2,11):
        eps = F(1,h*(m+k+1))
        theta = m*eps**2/(1-(m+k+1)*eps+m*k*eps**2)
        need(0 < k*theta <= 2*m*k*eps**2 <= F(1,8))
        p = {x:eps for x in common}
        p[full] = 1-m*eps
        q = {x:(1-(k+1)*eps)/m for x in common}
        q.update({x:eps for x in exclusive | {full}})
        def observe(w):
            need(sum(w.values()) == 1 and min(w.values()) >= eps)
            v = w.copy()
            for x in exclusive:
                v[x] = w.get(x,0)+theta*w[full]
                v[full] -= theta*w[full]
            need(sum(v.values()) == 1 and min(v.values()) > 0)
            del v[full]
            return {x:z/sum(v.values()) for x,z in v.items()}
        need(observe(p) == observe(q))

if __name__ == "__main__":
    control()
    for n in range(4,11):
        interior(n)
        boundary(n)
    print("Negative: 7 interior collisions (2032 cells); 14 boundary collisions, n=4..10")
```


## What calibration and discard counts can change

**Decision comparison, 14 December 2026.** In the synthetic rooted 1-Dollo model, record what was calibrated, whether latent zero is admissible, the attempted total and, where possible, separate counts of rejected zeros and ones. The distinction between knowing two error rates and knowing their sum survives even with complete observations.

| Available information | Consequence |
|---|---|
| Both rates known | [Conditional three-wise independence suffices](#known-rates-and-the-independence-boundary) with positive legal quartet pairs. |
| Only deletion known | [Reversed combs](#unknown-addition-rate) agree on the entire raw law when latent zero is allowed. At $n\ge7$, forbidding latent zero distinguishes this pair in raw three-bit tables, but dropping both observed constants and logging only a pooled count can restore the ambiguity. |
| Only the sum known | [A different pair](#known-sum-of-the-error-rates) disagrees on an unrooted split yet has the same full raw law, with no latent zero, for every fixed $n\ge4$ and $0<1-\alpha-\beta<1$. Even separate rejection counts cannot resolve this ambiguity. |
| Approximate four-bit model | At fixed $n\ge7$ and $\kappa>0$, when both constants have retention probabilities at least $\rho$, [worst-case tolerance to raw quartet TV error](#the-value-of-a-pooled-discard-count) has order $\varepsilon(\rho+\varepsilon)$ with retained columns only, versus $\varepsilon$ with a fixed attempted total and a pooled count. |

The two exact counterexamples assume conditional three-wise independence and allow different error channels in competing explanations. Together with [four-bit recovery](#unknown-rates-on-seven-labels), they give a sharp worst-case threshold of four at $n\ge7$ **in their respective unknown-rate classes**. Here $\varepsilon$ bounds below each legal exact-pair probability on every four- and five-label projection before observation errors. The counting result instead concerns approximate four-bit models: a pooled count can prevent amplification of model error without resolving an exact ambiguity. [Exact replays](#decision-replay) follow.

### Unknown addition rate

**Four is necessary with unknown addition rates: a three-wise obstruction at every size**

**Claim.** For every fixed $n\ge4$ and every $0<\kappa<1$, two distinct
rooted binary trees admit indistinguishable observations even when:

* every legal **nonempty full word** has positive mass in its own latent
  law, hence both exact-pair floors of [the four-bit theorem](#unknown-rates-on-seven-labels) hold for some
  $\varepsilon>0$;
* the deletion rate $\alpha$ is **known and the same**, only the addition
  rate $\beta$ is unknown, and $\lambda=1-\alpha-\beta\ge\kappa$;
* conditional on the entire latent word, every three observed coordinates
  have the required independent bit-channel law. One explanation actually
  has fully independent bit errors and the other uses an input-independent
  additive XOR noise mask.

There are two versions. **With latent empty allowed**, the complete raw
output laws agree. **With latent empty forbidden**, the complete retained
laws agree after discarding both observed constants, even when a pooled
rejection count is recorded. In both versions columns are i.i.d. No
number of such observations distinguishes the two trees. Their unrooted
topology is the same.

For $n\ge7$ this and [the four-bit theorem](#unknown-rates-on-seven-labels) give a sharp worst-case conditional
independence threshold of four, for this class of unknown-rate experiments.
With [known rates](#known-rates-and-the-independence-boundary) the threshold is three. The construction
also shows an impossibility for *population tables*: even with fully
independent errors and no filtering, raw marginals of order at most three
need not identify the rooted tree if latent empty is allowed. This last
claim is about the marginals, not the entire i.i.d. product-channel data.

#### 1. Matching the moments by reversing a comb

Use labels $1,\ldots,n$. Let $P$ be the rooted comb with leaves in that
order from outermost to innermost; let $Q$ be its reverse. Legal nonempty
1-Dollo words are clades or clades minus proper subclades, the root included.
For $P$ these are all nonempty intervals $[i,j]$ and the suffixes with
one internal hole $[i,n]\setminus\{j\}$, $1\le i<j<n$. For $Q$ they are
the intervals and the prefix holes $[1,k]\setminus\{j\}$, $1<j<k\le n$.
This follows by listing the singleton and suffix or prefix clades.

We first match moments in virtual coordinates. Write
$w_i=(1+t)X_i-t$ with $t>0$ small, so a present bit is 1 and an absent
bit is $-t$. This is algebra, **not a probability channel**. Use
unnormalized weights $q$ on $Q$:

* Give every interval weight $q_{s,r}=1$ except that singletons have
  $q_{s,s}=1+\binom{n-s+1}{2}$, and the full interval has weight $4n^3$.
* Give prefix hole $(j,k)$ weight $t(k-j)$ if $k<n$, and 1 if $k=n$.
* Give empty weight 1 in the first version and 0 in the second.

Let $E_q$ mean the weighted sum **before normalization**. Set
$H(i,j,k)=E_q[w_i(1-w_j)w_k]$ for $i<j<k$. For $k<n$,
$$
 \frac{H(i,j,k)-H(i,j,k+1)}{(1+t)^2}
 =E_q[w_i(1-X_j)(X_k-X_{k+1})]
 =t(k-j)-t\left(\sum_{s=j+1}^k q_{s,k}
                      -\sum_{r=k+1}^n q_{k+1,r}\right)=0 .
$$
Indeed the only contributing prefix hole is $(j,k)$. Contributing
intervals start after $j$ and end at $k$, or start at $k+1$; in either
case $w_i=-t$. The diagonal weights give the parenthesis $k-j$.

On the forward comb a pattern $101$ at $i,j,k$ occurs exactly on suffix
holes $(s,j)$ with $s\le i$. Thus give suffix hole $(i,j)$ weight
$$
 h_{ij}=H(i,j,n)-H(i-1,j,n),\qquad H(0,j,n):=0 .
$$
For $i=1$ this tends to 1 as $t\to0$. When $2\le i<j<n$,
$$
 h_{ij}=t(1+t)^2 E_q[(X_{i-1}-X_i)(1-X_j)].
$$
In fact $X_j=0,X_n=1$ forces $X_{i-1}=X_i$ on the reverse comb.
At $t=0$ the last weighted sum equals
$$
 \sum_{s=1}^{i-1} q_{s,i-1}-\sum_{r=i}^{j-1}q_{i,r}=n+i-j>0.
$$
The terminal prefix holes contribute zero to that difference. Hence every
suffix-hole weight is strictly positive for all sufficiently small $t>0$.

Subtract these suffix-hole contributions from the desired first and
second moments $E_q w_i$ and $E_q w_i w_j$ ($i<j$), denoting residuals
by $R_{ii},R_{ij}$. Assign the interval $[i,j]$ weight
$$
 R_{ij}-R_{i-1,j}-R_{i,j+1}+R_{i-1,j+1},
$$
with out-of-range residuals zero. Summing over intervals covering $i,j$
telescopes to $R_{ij}$. At $t=0$ these weights are exactly the positive
original interval weights; by continuity they stay positive. Complete
the total weight to $\sum_x q_x$ with a provisional empty weight, which
can be signed in the second version. The resulting forward weights $p$
match all moments of orders zero through three:
$$
 E_p\prod_{i\in S} X_i=E_q\prod_{i\in S}w_i\quad (|S|\le3).
$$
For order three use $X_iX_jX_k=X_iX_k-X_i(1-X_j)X_k$ and the matched
$101$ quantities. Normalize $p,q$ by their common total from now on.
At $t=0$ they coincide, with more than half the mass at the full word
(the other interval and prefix-hole weights sum to less than $4n^3$).

#### 2. Interior bit channels and, if needed, removing latent empty

Set $e=(1-\kappa)/2$. For the nominal $P$ bit channel use
$\alpha=\beta_P=e$. For $Q$ use $\alpha=e,\ \beta_Q=e-\kappa t$.
For small $t>0$ the latter is positive, and the two success means are
respectively $e+\kappa X_i$ and $e+\kappa w_i$. The slopes are $\kappa$
and $\kappa(1+t)$. Applying independent output errors on each side
therefore matches all raw moments through order three; by inclusion and
exclusion, all raw tables on at most three bits match. Denote the full
product-channel output on $Q$ by $q^*$.

**Latent empty allowed.** The provisional $p_0$ tends to a positive
number, so $p$ already defines a probability law for small $t$.
Take as target $R=q^*$.

**Latent empty forbidden.** Here $q_0=0$ and $p_0\to0$ but $p_0$ need not
vanish. For any real $s$ let $D(s)$ be the following signed weights:

| word | weight per word |
|---|---|
| empty | $(1-s)^2(1-(n-2)s)$ |
| each singleton | $s(1-s)^2$ |
| each full-minus-one | $s^2(1-s)$ |
| full | $s^2((n-2)s-(n-3))$ |

All other weights are zero. Their sum is one and any $j$-coordinate
product moment equals $s^j$ for $j\le3$, by direct counting. Put
$s_0=-e/\kappa$, $s_1=(1-e)/\kappa$. Since $s_0<0$ and $s_1>1$,
$D_0(s_0)>0>D_0(s_1)$. Replace
$$
 p\ \longleftarrow\ p+\tau[D(s_0)-D(s_1)],
 \qquad \tau=-p_0/[D_0(s_0)-D_0(s_1)] .
$$
This eliminates the empty weight without changing total mass. The
affected nonempty words are common and have positive limiting mass,
and $\tau\to0$; all other nonempty weights stay unchanged. The resulting
$p$ is a probability law with every legal nonempty word positive.
Under the nominal $P$ channel, $e+\kappa s_0=0$ and $e+\kappa s_1=1$.
Thus the corrected low output moments match those of
$$
 R=q^*+\tau(\delta_{\varnothing}-\delta_{[n]}).
$$
For small enough $t$, this target stays positive by continuity at the
strictly positive $t=0$ output. It agrees with $q^*$ on all nonconstants,
including their total mass.

#### 3. From low moments to a complete-law collision

Write $\widehat p(S)=\sum_x p_x(-1)^{|S\cap x|}$ for the Walsh
coefficients. For small $t$, $p$ still has more than half its mass on
the full word, hence every coefficient is nonzero. Define a noise mask
law via
$$
 \widehat F(S)=\widehat R(S)/\widehat p(S).
$$
The inverse transform is a probability law for small enough $t>0$:
its mass is one from $S=\varnothing$, and at $t=0$ it is the strictly
positive product law of independent probability-$e$ flips. All finitely
many cells vary continuously. For $|S|\le3$ the matched moments imply
$\widehat F(S)=\kappa^{|S|}$, since these are the coefficients of the
nominal independent flip law. The noise bits are therefore three-wise
independent with flip probability $e$.

Draw this noise mask independently of $X$ on $P$ and output its XOR
with $X$. Conditional on every input, observations on at most three bits
have the required product law. Walsh coefficients multiply under XOR,
so the **whole** observed law is exactly $R$. On $Q$ simply retain the
product channel. The claimed raw or filtered ambiguity follows. The
additive noise law on $P$ need not equal the channel on $Q$; no
counterexample to a known common channel is intended.

#### 4. A limit of this witness: separate rejection counts can matter

For these **two reverse combs**, if the latent empty word is excluded,
raw tables through order three distinguish the trees at $n\ge7$ under
the two projected floors. This statement is specific to the pair; it
does not claim three-wise recovery for other trees.

Suppose the raw tables agree and both channels are conditionally
three-wise independent. Invert the $P$ channel on distinct-coordinate
moments. Then $P$'s latent moments equal the $Q$ moments evaluated at
$w_i=b+(a-b)X_i$, with $b=(\beta_Q-\beta_P)/\lambda_P$,
$a=(1-\alpha_Q-\beta_P)/\lambda_P$ and $a-b>0$. On $P$, $101$ at
$i<j<k$ is independent of the choice of $k$ in probability. Consequently
$E_Q[w_i(1-w_j)(X_5-X_6)]=0$ for $i<j<5$. Subtract the equations at
$(3,4),(2,4)$ and at $(1,3),(1,2)$, respectively. With
$T=(X_3-X_2)(X_5-X_6)$ this gives
$$
 E_Q[T(1-w_4)]=E_Q[T w_1]=0.
$$
Only three reverse words give $T\ne0$: interval $[3,5]$ and prefix holes
$(2,5),(3,5)$, with signs $+,+,-$. They all have $X_4=1$, and only the
interval has $X_1=0$. If $a\ne1$ then $E_Q T=0$, and $E_Q[T w_1]=0$
forces zero mass at $[3,5]$ since $a\ne b$. But this interval is forced
by exact pair $\{3,5\}$ on $\{1,2,3,5,6\}$. Hence $a=1$.

On either comb, writing $W_i=1-X_i$, the expression
$$
 \sum_{i=2}^{n-1}W_{i-1}W_iW_{i+1} -
 \sum_{i=2}^{n-2}W_iW_{i+1}
$$
is the empty-word indicator. Indeed, on a nonempty legal word the zero
runs touch an endpoint or have length one, so zero triples and interior
zero pairs have the same count. Since $1-w_i=(1-b)W_i$, equality of
moments and absence of empty words imply
$(1-b)^2(-b)\sum_{i=2}^{n-2}E_Q W_iW_{i+1}=0$. The sum is positive:
the quartet pair $\{1,2\}$ on $\{1,2,3,4\}$ is legal. Thus $b=0$,
so the channels coincide. But $(X_2-X_1)X_4(1-X_3)$ has positive
expectation under $P$ and zero under $Q$: on the quartet $1,2,3,4$ the
pair $24$ is legal only for $P$, and $14$ is forbidden for both.
This contradicts moment equality. Separate rejected-zero and rejected-one
counts would recover raw tables in the population, unlike a pooled count.

**Replay.** Run **python3 -IBS check_three_obstruction.py** with Python
3.10+ and the standard library. For $n=4,\ldots,9$ it uses
$\kappa=1/2$, $t=1/(2^{2n+8}n^2)$, and rational arithmetic. It constructs
both latent laws and the additive noise, checks the three-bit conditional
noise marginals, and independently recomputes every raw cell by direct
XOR convolution. It also checks the structural identities in §4 through
$n=13$. The all-size and all-$0<\kappa<1$ argument is analytic; no
size-independent floor or numerically sharp choice of $t$ is asserted.

### Known sum of the error rates

**Why three-coordinate calibration can miss even the unrooted split**

#### Result

For each fixed $n\ge4$ and **each given** $0<\lambda<1$, consider binary observations on $n$ labelled coordinates. A legal nonempty latent word is a clade or a larger clade minus a strictly smaller nested clade; the full set is a clade. Write $\beta=\Pr(Y_i=1\mid X_i=0)$ and $\alpha=\Pr(Y_i=0\mid X_i=1)$. Each explanation uses the same error rates at all leaves and $1-\alpha-\beta=\lambda$. Conditional on the whole input, errors on any three coordinates are independent with these rates.

There are two explanations on binary trees with **different unrooted splits** and **identical full raw observation laws**. No latent empty word, truncation or unknown count is needed. Both assign positive probability to every legal nonempty word, and nothing else. One uses ordinary independent errors, the other additive XOR errors drawn independently of the input. Individual rates can be arbitrarily close to $(e,e)$ for $e=(1-\lambda)/2$. Thus no decision procedure can separate these laws even knowing $\lambda$ exactly; any common observation-based filtering preserves equality whenever conditioning is defined. All statements are about abstract masks, not biological data.

Quantitatively, there is a free small parameter $t>0$. Minimum full legal probability is $\Theta_n(t)$ on both sides. The XOR law is within $O_{n,\lambda}(t)$ in total variation of iid rate-$e$ flips; the product side has $(\alpha,\beta)=(e+\lambda t,e-\lambda t)$. Thus for fixed $n,\lambda$ the same obstruction applies at a sufficiently small prescribed full legal floor $\varepsilon$ with departures $O_{n,\lambda}(\varepsilon)$, by taking $t$ a large enough fixed multiple of $\varepsilon$. This floor implies the corresponding floors on legal nonempty restrictions, since restricting clades and their differences to a subtree gives the restricted language (every restricted clade lifts, and strict nesting lifts by laminarity).

Even if both errors are fully independent, knowledge of all population tables of order at most three is insufficient: they agree already before the XOR modification. We do **not** claim full-law equality with both channels product, or with both individual rates known. In conjunction with the four-coordinate upper bound under the pair floors on all four- and five-coordinate restrictions for $n\ge7$, this shows the threshold is sharp there even for the unrooted decision. The present construction alone gives no four-coordinate guarantee for smaller $n$.

#### 1. Strategy and two languages

Let $m=n-3$, $A=\{a,b,c\}$, and let $Z$ be the comb $(1,(2,\dots,(m-1,m)))$, or just leaf 1 if $m=1$. Use
$$
 P=(Z,((a,b),c)),\qquad Q=(Z,(a,(b,c))).
$$
On $a,b,c$ and any $z\in Z$, the unrooted quartet splits are $ab\mid cz$ and $az\mid bc$. Each language consists of all seven pure $A$ words, all legal nonempty pure $Z$ words, and the mixed words: the full set, the full set missing one $A$ leaf, the full set missing the $A$ cherry ($ab$ or $bc$), or the full set missing one nonempty proper $Z$ clade. Indeed only a gain at the root spans both sides, and the missing part, if any, is a single proper clade on one side. Each of the three pairs inside $A$ is $A$ minus one leaf.

For unnormalized positive weights $p$ on $P$ and $q$ on $Q$, our target is
$$
 \sum_x p_x\prod_{i\in I}x_i=\sum_x q_x\prod_{i\in I}(x_i-t),
 \qquad 0\le |I|\le3. \tag{1}
$$
The shift is a linear-algebra device, not a probability on latent bits. For each $|I|\ge1$ the needed change to the inclusion moment is
$$
 \sum_{\varnothing\ne J\subseteq I}(-t)^{|J|}\,q_{I\setminus J}^{\uparrow},
 \qquad q_D^\uparrow=\sum_{x\supseteq D}q_x .
$$
We first solve the nonempty equations, then enforce equal total weight with one scalar. All weights vary analytically near zero, with only the two exclusive words vanishing as $t\to0$.

#### 2. A balancing device for the comb

First suppose $m\ge2$. We need positive pure-$Z$ weights $v$ and positive weights $s_C$ for missing proper $Z$ clades such that the one-leaf totals of each are constant $V,S$ and
$$
 v^\uparrow_{\{j,k\}}+\sum_{C\supseteq\{j,k\}}s_C=K
 \quad(j\ne k).
$$
This cancels the mixed words' varying two-leaf omissions. Give every internal proper clade weight 1; fill each leaf's remaining incidence up to $S=m$ using its singleton clade. It suffices to construct integer weights $v^*$, positive on the whole pure-$Z$ language, with equal one-leaf totals and equal pair totals $K_0$. Then put $v=(m+1)v^*-\sum_C s_C\delta_C$, $K=(m+1)K_0$. All weights stay positive since $s_C\le m$.

The comb language is precisely the intervals $[i,j]$ and the punctured suffixes $[i,m]\setminus\{j\}$ for $i<j<m$, by taking differences of suffixes and singletons. Write $u_{m-1}=0$ and $u_i=m u_{i+1}+2m^2$ backwards. Give each punctured suffix weight $h_{ij}=u_i+m-j$, with convention $h_{i,m}=0$ (no punctured suffix there). Set $H_j=\sum_{s<j}h_{sj}$ for $1\le j<m$ and $K_0=1+\sum_{i<j<m}h_{ij}$. Use these interval weights:

* $[i,j]$, $i<j<m$: $h_{ij}-h_{i,j+1}$.
* $[1,m]$: $K_0-\sum_{j>1}h_{1j}$.
* $[i,m]$, $2\le i<m$: $H_i-H_{i-1}-\sum_{j>i}h_{ij}$.

They are positive: for the last line $H_i-H_{i-1}=u_{i-1}+m-i-(i-2)$ whereas $\sum_{j>i}h_{ij}\le m u_i+m^2$. The pair $(i,m)$ has weight $K_0$ since its punctured-suffix total is $\sum_{s\le i,j>s}h_{sj}-H_i$ and the terminal intervals supply the remainder by telescoping. Replacing $m$ by $j$ with $i<j<m$ loses $\sum_{s\le i}h_{sj}$ in punctures and gains exactly that in nonterminal intervals. Finally bring each one-leaf total up to one plus the sum of weights so far, using positive singleton weights. This proves the device, including $m=2$ with no punctures.

For $m=1$ instead put unit weight on the sole $Z$ word, $V=1$, $S=0$, no $s_C$; there is no $Z$ pair.

#### 3. Matching the mixed moments

Write $\sigma=t/(1-t)$ and choose positive scalars $U>7,R,H$ as specified below. Use the following $q$:

* On pure $A$, give $abc,ab,ac,bc$ weights $1,1,2,3$, respectively. Fill singleton weights so every pure $A$ one-leaf inclusion total is $U$. The pure total is $3U-8$, and pair totals are $2,3,4$.
* On pure $Z$, use $v$, with total $V_0$.
* On mixed words, give the full word weight $H$; words missing $a,b,c$ respectively get $R,R-\sigma,R-\sigma$; the word missing $bc$ gets $\sigma$; a word missing $C\subsetneq Z$ gets $s_C$.

The mixed total is $L=H+3R-\sigma+\sum_C s_C$ and the overall total $N=L+3U-8+V_0$. Each $A$ leaf is missing with mixed mass $R$, each $Z$ leaf with mixed mass $S$. Denote the full-law $q$ one-leaf totals by $A_1=L-R+U$, $Z_1=L-S+V$; cross pair totals by $M=L-R-S$; $A$ pair totals by $J-1,J,J+1+\sigma$ for $ab,ac,bc$, respectively, with $J=L-2R+3$; and $Z$ pair totals by $\Gamma=L-2S+K$ when defined.

Set
$$
\begin{aligned}
 D&=-t(A_1+Z_1)+t^2N,\\
 dR&=D+t(J+2M)-t^2(2A_1+Z_1)+t^3N,\\
 dS&=D+t(\Gamma+2M)-t^2(A_1+2Z_1)+t^3N,\quad(m\ge2),\\
 dL&=D+dR+dS .
\end{aligned}
$$
For $m=1$ take $dS=0$. These are increments, not derivatives.

For $p$, set mixed total $L+dL$; the words missing $a,b,c$ get $R+dR-t,R+dR-t,R+dR$, respectively; the word missing $ab$ gets $t$. Change $s_C$ by $dS$ for each singleton $C$ only. Set the full word's weight by subtraction from the mixed total. All nonexclusive words remain positive by continuity at the parameters chosen below.

Cross pairs now change by $D$. For an $A$ pair $ij$ and a $Z$ leaf, the triple changes by $D-dR+d_{ij}$ where $(d_{ab},d_{ac},d_{bc})=(t,0,-\sigma)$ are joint omission changes. These are exactly the three required corrections since $\sigma=t(1+\sigma)$. For an $A$ leaf and two $Z$ leaves the change is $D-dS$ as joint $Z$ omissions did not change. The definitions above therefore give (1) for mixed sets.

#### 4. Matching pure moments and the scalar constraint

On pure $A$ change one-leaf totals by $U_1$, pair totals by $U_2-d_{ij}$, and the triple by $U_3$, where
$$
\begin{aligned}
 U_1&=-tN-dL+dR,\\
 U_2&=-2tA_1+t^2 N-dL+2dR,\\
 U_3&=-t(3J+\sigma)+3t^2 A_1-t^3N-dL+3dR-t+\sigma .
\end{aligned}
$$
Assign the triple first, then exact pairs, then singletons by subtraction. For instance, the mixed $abc$ total changes by $dL-3dR+t-\sigma$; the displayed $U_3$ compensates this and supplies the required shift. Each new pure weight differs from its original by $O(t)$.

On pure $Z$, set
$$
\begin{aligned}
 V_1&=-tN-dL+dS,\\
 V_2&=-2tZ_1+t^2 N-dL+2dS,\\
 V_3&=-3t\Gamma+3t^2 Z_1-t^3 N-dL+3dS .
\end{aligned}
$$
For $m\ge2$, add $V_1-2V_2+V_3$ to each singleton, $V_2-V_3$ to each $Z$-minus-one word, and $V_2-(m-2)(V_2-V_3)$ to the full $Z$ word. Add contributions even if their target words coincide at $m=2$. A set of $j=1,2,3$ distinct leaves is contained in $m-j$ of the minus-one words and in one singleton only for $j=1$. Thus its pure change is $V_j$ whenever it exists. The mixed change is $dL-jdS$, so (1) holds for all these moments. For $m=1$, use only $V_1$ on the sole leaf.

The remaining scalar is $g(t,R)=(\sum_x p_x-N)/t$. For $m\ge2$ its numerator is
$$
 dL+3U_1-3U_2+t-\sigma+U_3+
 mV_1-(2m-3)V_2+(m-2)V_3.
$$
It vanishes at $t=0$ for every $R$; $g$ therefore extends analytically there and is affine in $R$. Collecting first-order terms gives
$$
 g(0,R)=\left[-(m+3)N+9A_1+(4m-3)Z_1-4J-(3m-5)\Gamma-4M\right]_{t=0}
       =G-3mU+3R,
$$
where $G$ is independent of $H,U,R$, obtained by setting all three to zero in the bracket. For $m=1$, replace the pure-$Z$ contribution by $V_1$ alone and $dS=0$; the same calculation gives $g(0,R)=18-4U+2R$.

Take $U=10+|G|$ (use $G=18$ for $m=1$). The root $R_0$ of $g(0,R)=0$ is positive, independent of $H$. Choose $H$ so large the full word has more than half the total mass at $t=0,R=R_0$. Now set
$$
 R(t)=-g(t,0)/(g(t,1)-g(t,0)).
$$
The denominator tends to 3 or 2. Thus $R(t)=R_0+O(t)$, and the total weights agree exactly. For all sufficiently small $t>0$ every legal weight is strictly positive: the two exclusive weights are $t,\sigma$ and every other weight has a positive limit. Normalize both by $N$.

#### 5. From moments to equality of the entire observed law

Start with product errors on $P$ with symmetric flip probability $e$ and on $Q$ with the asymmetric rates above. The one-bit conditional means are $e+\lambda x_i$ and $e+\lambda(x_i-t)$, respectively. By (1), all observed inclusion moments through order three agree, hence so do those marginal tables. Call the product output law on $Q$ $q^*$.

Use the Walsh transform $\widehat p(I)=\sum_x p_x(-1)^{\sum_{i\in I}x_i}$ on the normalized input. Its magnitudes are bounded below by $2p_{\rm full}-1>0$ uniformly near zero. Define $F$ by
$$
 \widehat F(I)=\widehat{q^*}(I)/\widehat p(I).
$$
It has total one, and $\widehat F(I)=\lambda^{|I|}$ for $|I|\le3$ by the preceding marginal agreement. At $t=0$ the two latent laws coincide and both channels are the symmetric product, so $F$ is then iid Bernoulli-$e$. Every cell is strictly positive there. Analyticity in $t$ on this fixed finite cube keeps $F$ positive and $O_{n,\lambda}(t)$ from that product law in total variation for sufficiently small $t>0$. Thus it is an actual error law with the required three-wise independent marginals. Taking $Y=X\oplus E$ with $E\sim F$ independent of $X$ on the $P$ side gives full law $q^*$ by Walsh convolution. This proves the claim.

#### Reproducibility and limits

Run `python3 -IBS check_shift_unrooted.py` (Python 3.10+, standard library). It regenerates both languages directly from trees, checks positivity and (1) in rational arithmetic at $n=4,\dots,13$, and additionally verifies every triple-error cell and every raw joint output cell for $n=4,\dots,8$ at $\lambda=1/5,1/2,4/5$ (1,488 joint cells). No linear-program solver is needed; the general claim is the analytic argument, not extrapolation from these checks. The examples use deliberately small $t$, not estimates of realistic error, sample size or clinical prevalence. The constants are not uniform in $n$ or as $\lambda\uparrow1$.

### The value of a pooled discard count

**Logging a pooled discard count changes robustness to channel error**

**Question.** Global constant columns are filtered. Is a pooled count of
rejections useful, even without separating rejected zeros from rejected
ones? Yes, under the assumptions of [the four-bit theorem](#unknown-rates-on-seven-labels) with unknown rates. It changes the worst-case **tolerance to model error**, not just
the number of samples.

Use the same rooted binary 1-Dollo model: latent masks are empty, clades,
or clades minus proper subclades, including the root as a clade. Every
legal exact pair on every four- and five-label projection has latent
probability at least $\varepsilon>0$. All nonconstant observations are
retained. Each global constant is independently kept with its own unknown
fixed probability in $[\rho,1]$. Columns are i.i.d. Set $n\ge7$ and
$0<\kappa\le1$.

**Perturbation model.** There must exist common but unknown nominal
deletion/addition rates $\alpha,\beta$ with
$1-\alpha-\beta\ge\kappa$. On every four-set $D$, the actual **raw**
observation marginal must have TV distance at most $\eta$ from the one
obtained using that product bit channel on the same latent law. This is
implied by conditional four-table TV at most $\eta$ given each full latent
mask, or by full conditional TV at most $\eta$. No exact one-bit means are
required. The rates and actual perturbations can differ between alternative
explanations; an exception using a shared channel is noted below.

At fixed $n,\kappa$, as $\varepsilon$ decreases, the worst-case tolerable
order of $\eta$ is:

| observation scheme | tolerance order |
|---|---|
| retained columns only, constant-retention lower bound $\rho$ | $\varepsilon(\rho+\varepsilon)$ |
| fixed number of attempts with retained columns and pooled rejection count | $\varepsilon$ |

The first order is uniform over $0\le\rho\le1$, which may tend to zero.
In either row sufficiently small constant multiples allow recovery with
$O_{n,\kappa}(\varepsilon^{-2}\log(1/\xi))$ respective retained or attempted
columns. Sufficiently large multiples permit exact collisions. These are
orders, not estimated channel tolerances in any real data source.

#### Sufficient margins

Write $\delta=\kappa^4\varepsilon/16$. We use one property proved in
[the four-bit theorem](#unknown-rates-on-seven-labels): on seven labels, families of signed four-tables for different
rooted trees have maximum half-$\ell_1$ distance at least $\delta$.
Here a family consists of a nominal law multiplied by a common scalar
$W\ge1$, plus corrections on the two constants shared across its tables,
chosen so each table sums to one. The normalized latent law must satisfy
the two floors. The sign proof there applies to corrections of **either**
sign: every separating score vanishes on both constants, so its expectation
is multiplied by $W$, and the oscillation bound for differences of
mass-one signed tables is unchanged.

**Retained only.** Let $a=\max(\rho,\varepsilon\kappa^2/2)$. Assume
$\eta\le a\delta/8$. The actual retention $r\ge a$: it is at least $\rho$,
and the nominal probability of a mixed observed quartet is at least
$\varepsilon\kappa^2$ by correctly observing one present and one absent
bit of a legal quartet pair. The perturbation reduces this by at most
$\eta\le\varepsilon\kappa^2/2$. On any seven-set use $W=1/r$ and subtract
the two actual globally omitted probabilities divided by $r$ on each
four-table's corresponding constants. The resulting nominal signed tables
are within $\eta/r\le\delta/8$ of the true retained marginals: the same
corrections occur on the actual side.

**Pooled count.** Plan a fixed number $N$ of attempted columns. Append
one all-zero vector for every rejected column. No label distinguishing
rejected zeros from rejected ones is used. The empirical tables are
exactly those of the i.i.d. sample that replaces every rejection by zero;
the order of the appended rows is irrelevant. On each four-set the
population distribution of these filled observations is the actual raw
law plus $z(e_0-e_{15})$, where $z$ is the probability of an omitted
global all-one observation and $e_b$ denotes a point mass at mask $b$.
Use $a=W=1$ and apply the same correction to the nominal tables. Under
$\eta\le\delta/8$, their distance from the true filled tables is at most
$\delta/8$, **without dividing by retention**.

**Finite rule.** In either scheme use at least
$$
 \left\lceil8\delta^{-2}\log(2^{16}\tbinom n4/\xi)\right\rceil
$$
respective retained or attempted columns. As in [the four-bit theorem](#unknown-rates-on-seven-labels), one-sided
Hoeffding over all events gives empirical error below $\delta/4$ on every
four-table with probability at least $1-\xi$. On each seven-set use the
same signed-table feasibility test, with these changes:

* In the retained scheme allow $1\le W\le1/a$ and subtract shared
  nonnegative corrections of sum $W-1$. In the pooled scheme set $W=1$
  and add $z(e_0-e_{15})$ with a shared variable $0\le z\le1$.
* Use mesh $1/\lceil32/(a\delta)\rceil$ for both unknown rates; round
  both down. This costs at most four times mesh times $W$, hence at most
  $\delta/8$ per four-table. Keep the original threshold $\delta/2$ in
  half-$\ell_1$ from the empirical tables.

The correct candidate has discrepancy at most
$\delta/8+\delta/8+\delta/4=\delta/2$. Any wrong candidate passing
would be within $\delta/2+\delta/4+\delta/8<\delta$ of the unrounded
nominal signed tables for the true tree, a contradiction. Assemble rooted
triples from the local answers as in [the four-bit theorem](#unknown-rates-on-seven-labels). The pooled statement
uses a fixed attempted horizon, not an unadjusted concentration bound
at a retained-count stopping time.

#### Matching obstructions

As in [the fixed-calibration comparison](#robust-abstention-with-fixed-calibration), let $B=((a,b),Z)$ and $C=(a,(b,Z))$ on any
fixed remaining rooted tree $Z$. Every nonempty $B$-word is legal on $C$:
the lost clade $ab$ remains the full set minus $Z$, with its differences
and complement still legal. A quartet using $a,b$ and two leaves of $Z$
shows strict inclusion. Let $m$ be the number of common nonconstant words
and $k>0$ the number exclusive to $C$. Take
$0<\varepsilon\le1/[8(m+k+1)]$. In every construction use the identity
channel as nominal, and put at least $\varepsilon$ on every nonempty legal
full word, hence on each required projected pair by clade lifting.

**Shared perturbation when $0\le\rho\le1/4$.** Write
$$
 c=\max(2\rho,4m\varepsilon),\quad
 v=(1/2-k\varepsilon)/m,\quad F=1-cmv.
$$
On $B$ put $cv$ on each common nonconstant word, $F$ on the full word.
On $C$ put $v$ on each common nonconstant word, $\varepsilon$ on each
exclusive word and $1/2$ on the full word. Here $c\le1/2$, $v\ge3/(8m)$,
$cv\ge\varepsilon$, and $F\ge3/4$.

For **both** laws use identity except that a full input moves to each
exclusive word with probability
$$
 t=\frac{c\varepsilon}{F-c/2}\le2c\varepsilon.
$$
Its full conditional TV perturbation is at most
$kt\le 2kc\varepsilon\le8mk\varepsilon(\rho+\varepsilon)$, and
$kt\le k\varepsilon<1$. Keep full outputs on $B$ with probability
$c/(2F)\in[\rho,1]$ and on $C$ with probability one. Keep all other
outputs. The retained **subprobabilities** on $B$ equal those on $C$
times $c$: this holds on common words by definition, on exclusives since
$Ft=c(\varepsilon+t/2)$, and on full outputs by the chosen filter.
After normalization the distributions coincide exactly. The retention
probabilities themselves are $c$ and one. This construction needs the
filter probabilities to be allowed to differ between explanations.
For a shared filter dropping both constants, the separate near-noiseless
construction in [the fixed-calibration comparison](#robust-abstention-with-fixed-calibration) already supplies order $\varepsilon^2$
at $\rho=0$.

**Raw collision.** On each tree assign $\varepsilon$ to every nonconstant
legal nonempty word and the remaining mass to the full word. Use the
identity on $C$. On $B$ send the full input to each exclusive word with
probability $\varepsilon/(1-m\varepsilon)$ and otherwise preserve the
input. This gives **identical raw laws**, at full conditional TV error
at most $2k\varepsilon$. Retain everything. This proves the pooled-count
obstruction, and for $\rho>1/4$ also bounds the retained-only tolerance
by a constant times $\varepsilon(\rho+\varepsilon)$. The two actual
channels here differ within the common nominal envelope. Neither
construction is an impossibility claim for an exact product channel.
For fixed $0<\kappa<1$, the [known-sum construction](#known-sum-of-the-error-rates) also yields the raw order-$\varepsilon$ obstruction with exact one-, two- and three-bit conditional tables: use $\lambda=\kappa$, the two respective nominal channels, and $t$ a sufficiently large fixed multiple of $\varepsilon$.

**Replay.** Run **python3 -IBS check_retention_robust.py** with Python
3.10+ and the standard library. Rational controls on 7–9 labels check
full-word and projected floors, the exact collisions, the correction
identities with and without a denominator, and the finite grid margins.
These controls test the algebra; the universal signed separation relies
on the distinct finite certificate in [the four-bit theorem](#unknown-rates-on-seven-labels).

### Decision replay

The following Python blocks are standalone exact checks. Save each under its indicated filename, or extract them from the complete note with the command below. The extraction creates a new directory and does not execute the files. Inspect each file before running it with **python3 -IBS** on Python 3.10+.

```sh
python3 -IBS - j-a-martins-1.md <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text(encoding='utf-8')
names = {'check_three_obstruction.py', 'check_shift_unrooted.py', 'check_retention_robust.py'}
pattern = r'^#### Decision replay: (check_\w+\.py)\n\n```python\n(.*?)^```$'
blocks = re.findall(pattern, s, re.M | re.S)
if len(blocks) != len(names) or {k for k, _ in blocks} != names:
    raise ValueError('missing or repeated decision certificate')
folder = Path('decision-replay')
folder.mkdir()
for name, code in blocks:
    (folder / name).write_bytes(code.encode('utf-8'))
PY
```

| File | Checks to reproduce |
|---|---|
| check_three_obstruction.py | Six raw and six pooled-count collisions across sizes four to nine, 2,016 joint cells. Reverse-comb raw distinction identities through 13 labels. |
| check_shift_unrooted.py | Moment and support identities for sizes 4 to 13. Three determinants per size from 4 to 8, with direct XOR checks of 1,488 joint cells. |
| check_retention_robust.py | 36 shared-perturbation cases, 54 raw comparisons including repeated retention settings, 90 rational grid bounds. |

The general-size proofs do not depend on extrapolating the finite checks. For the tolerance result, the separating-score lemma is in the earlier [observation replay](#observation-replay).

#### Decision replay: check_three_obstruction.py

```python
"""Exact control for THREE-OBSTRUCTION.md. Python 3.10+, stdlib only."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, lcm


def check(condition):
    if not condition:
        raise AssertionError("inconsistent three-moment certificate")


def interval(i, j):
    return (1 << j) - (1 << (i-1))


def bit(i):
    return 1 << (i - 1)


def language(n, reverse):
    internal = ({interval(1, k) for k in range(2, n+1)} if reverse
                else {interval(k, n) for k in range(1, n)})
    clades = internal | {bit(i) for i in range(1, n+1)}
    return clades | {a ^ b for a in clades for b in clades if a & b == b}


def moments(p, n, t):
    # Unnormalized virtual moments for w=1 on ones, -t on zeros.
    return {s: sum(z * (-t)**sum(not x & bit(i) for i in s)
                   for x, z in p.items()) for k in range(4)
            for s in combinations(range(1, n+1), k)}


def latent(n, t, empty):
    full = (1 << n) - 1
    q = {interval(i, j): F(1) for i in range(1, n+1) for j in range(i, n+1)}
    for s in range(1, n+1):
        q[bit(s)] += (n-s)*(n-s+1)//2
    q[full] = F(4*n**3)
    q[0] = F(int(empty))
    for j in range(2, n):
        for k in range(j+1, n+1):
            q[interval(1, k) ^ bit(j)] = F(1) if k == n else t*(k-j)
    check(set(q) == language(n, True))
    M = moments(q, n, t)

    def H(i, j, k):
        return M[i, k] - M[i, j, k] if i else F(0)

    p = {}
    for i in range(1, n-1):
        for j in range(i+1, n):
            check(all(H(i, j, k) == H(i, j, n) for k in range(j+1, n+1)))
            p[interval(i, n) ^ bit(j)] = H(i, j, n) - H(i-1, j, n)
    R = {}
    for i in range(1, n+1):
        for j in range(i, n+1):
            R[i, j] = (M[i, j] if i < j else M[i,]) - sum(
                z for x, z in p.items() if x & bit(i) and x & bit(j))
    for i, j in R:
        p[interval(i, j)] = (R[i, j] - R.get((i-1, j), 0) -
                              R.get((i, j+1), 0) + R.get((i-1, j+1), 0))
    p[0] = M[()] - sum(p.values())
    check(set(p) == language(n, False))
    check(moments(p, n, F(0)) == M)
    return ({x: z/M[()] for x, z in p.items()},
            {x: z/M[()] for x, z in q.items()})


def exchangeable(n, z):
    p = {0: (1-z)**2*(1-(n-2)*z),
         (1 << n)-1: z**2*((n-2)*z-(n-3))}
    for j in range(1, n+1):
        p[bit(j)] = z*(1-z)**2
        p[((1 << n)-1) ^ bit(j)] = z**2*(1-z)
    check(all(value == z**len(indices)
              for indices, value in moments(p, n, F(0)).items()))
    return p


def walsh(w):
    w = list(w)
    h = 1
    while h < len(w):
        for i in range(len(w)):
            if not i & h:
                a, b = w[i], w[i+h]
                w[i], w[i+h] = a+b, a-b
        h *= 2
    return w


def ints(values):
    d = lcm(*(z.denominator for z in values))
    return [int(z*d) for z in values], d


def product_observation(q, n, alpha, beta):
    # Tensor application, one bit at a time.
    p = [q.get(i, F(0)) for i in range(1 << n)]
    for i in range(1, n+1):
        for x in range(1 << n):
            if not x & bit(i):
                a, b = p[x], p[x | bit(i)]
                p[x], p[x | bit(i)] = (1-beta)*a + alpha*b, beta*a + (1-alpha)*b
    check(sum(p) == 1 and min(p) > 0)
    return p


def replay(n, empty):
    t = F(1, 2**(2*n + 8) * n**2)
    lam, e = F(1, 2), F(1, 4)
    p, q = latent(n, t, empty)
    target = product_observation(q, n, e, e-lam*t)
    if not empty:
        a, b = exchangeable(n, -e/lam), exchangeable(n, (1-e)/lam)
        tau = -p[0]/(a[0]-b[0])
        for i in a:
            p[i] += tau*(a[i]-b[i])
        target[0] += tau
        target[-1] -= tau
        check(tau and not p[0] and not q[0])
    full = (1 << n) - 1
    for law in (p, q):
        check(sum(law.values()) == 1 and law[full] > F(1, 2))
        check(all(value > 0 for i, value in law.items() if i or empty))
    check(min(target) > 0 and sum(target) == 1)
    baseline = product_observation(p, n, e, e)
    # Low observed marginals equal via direct cell sums.
    for triple in combinations(range(n), 3):
        diff = {}
        mask = sum(1 << i for i in triple)
        for y, (a, b) in enumerate(zip(baseline, target)):
            diff[y & mask] = diff.get(y & mask, 0) + a-b
        check(all(v == 0 for v in diff.values()))
    # Construct a single input-independent additive error law via Walsh division.
    v = [p.get(x, F(0)) for x in range(1 << n)]
    fh = [a/b for a, b in zip(walsh(target), walsh(v))]
    check(all(z == lam**s.bit_count() for s, z in enumerate(fh) if s.bit_count() <= 3))
    f_int, d = ints(fh)
    f = walsh(f_int)
    scale = d*(1 << n)
    check(sum(f) == scale and min(f) > 0)
    # Independently verify three-wise independence, then every joint cell.
    for triple in combinations(range(n), 3):
        mask = sum(1 << i for i in triple)
        counts = {}
        for x, count in enumerate(f):
            counts[x & mask] = counts.get(x & mask, 0) + count
        check(len(counts) == 8)
        check(all(F(z, scale) == e**u.bit_count() * (1-e)**(3-u.bit_count())
                  for u, z in counts.items()))
    nums, den = ints(v)
    for y in range(1 << n):
        check(sum(nums[x]*f[x ^ y] for x in p) * target[y].denominator ==
              den*scale*target[y].numerator)
    return 1 << n


def separating_identities(n):
    # One-based indices. The two difference products isolate [3,5]
    # and the prefix [1,5] with the second or third bit omitted.
    hits = {}
    for mask in language(n, True) - {0}:
        x = [0] + [int(bool(mask & bit(i))) for i in range(1, n+1)]
        v = (x[3]-x[2])*(x[5]-x[6])
        if v:
            check(x[4] == 1)
            hits[mask] = v, x[1]
    check(hits == {interval(3, 5): (1, 0),
                   interval(1, 5)^bit(2): (1, 1),
                   interval(1, 5)^bit(3): (-1, 1)})
    keep = sum(bit(i) for i in (1, 2, 3, 5, 6))
    check({x for x in language(n, True) if x & keep == bit(3)|bit(5)} ==
          {interval(3, 5)})
    for reverse in (False, True):
        for mask in language(n, reverse):
            w = [0] + [int(not mask & bit(i)) for i in range(1, n+1)]
            f = (sum(w[i-1]*w[i]*w[i+1] for i in range(2, n)) -
                 sum(w[i]*w[i+1] for i in range(2, n-1)))
            check(f == int(mask == 0))


if __name__ == "__main__":
    total = sum(replay(n, empty) for n in range(4, 10) for empty in (False, True))
    print("Exact XOR lift: 6 raw and 6 pooled collisions;", total, "joint cells")
    for n in range(7, 14):
        separating_identities(n)
    print("No-empty raw distinction: structural identities at n=7..13")
```

#### Decision replay: check_shift_unrooted.py

```python
"""Exact arithmetic checks for SHIFT-UNROOTED.md (Python 3.10+)."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm


def check(ok):
    if not ok:
        raise AssertionError("failed structural control")


def bit(i):
    # One-based Z labels.
    return 1 << (i-1)


def interval(i,j):
    return (1 << j) - bit(i)


def family(tree):
    if isinstance(tree,int):
        return {tree}
    a,b=map(family,tree)
    return a|b|{max(a)|max(b)}


def legal(tree):
    C=family(tree)
    return C|{x^y for x in C for y in C if x!=y and x&y==y}


def moments(p, x):
    return sum(z for u,z in p.items() if x & u == x)


def template(m):
    Z=interval(1,m)
    tree=bit(m)
    for i in range(m-1,0,-1):
        tree=bit(i),tree
    # Positive comb law with all single-bit moments equal, all pair moments equal.
    u = {m-1:0}
    for i in range(m-2,0,-1):
        u[i] = m*u[i+1]+2*m*m
    h = {(i,j):u[i]+m-j for i in range(1,m) for j in range(i+1,m)}
    K = 1+sum(h.values())
    v = {interval(i,m)^bit(j):x for (i,j),x in h.items()}
    for i in range(1,m):
        for j in range(i+1,m):
            v[interval(i,j)] = h[i,j]-h.get((i,j+1),0)
    for i in range(1,m):
        target = K-sum(x for word,x in v.items()
                       if word&bit(i) and word&bit(m))
        v[interval(i,m)] = target
    z = sum(v.values()) + 1
    for i in range(1,m+1):
        v[bit(i)] = z-moments(v,bit(i))
    check(set(v)==legal(tree) and min(v.values())>0)
    for i,j in combinations(range(1,m+1),2):
        check(moments(v,bit(i)|bit(j))==K)
    # Mixed words missing one proper Z-clade.
    s = {x:1 for x in family(tree)-{Z} if x.bit_count()>1}
    for i in range(1,m+1):
        s[bit(i)] = m-moments(s,bit(i))
    check(all(moments(s,bit(i))==m for i in range(1,m+1)))
    v = {x:(m+1)*y-s.get(x,0) for x,y in v.items()}
    check(min(v.values())>0)
    return tree, v, s, (m+1)*K, (m+1)*z-m


def experiment(m):
    tree,zlaw,slaw,K,V = template(m) if m>1 else (1,{1:1},{},0,1)
    S=m if m>1 else 0
    a,b,c = bit(m+1),bit(m+2),bit(m+3)
    A,Z=a|b|c, interval(1,m)
    full=A|Z
    pair={(a,b):2,(a,c):3,(b,c):4}
    ap={a|b:1,a|c:2,b|c:3,A:1}
    P=legal((tree,((a,b),c)))
    Q=legal((tree,(a,(b,c))))
    check(P-Q=={full^(a|b)} and Q-P=={full^(b|c)})
    G=-(m+3)*(sum(zlaw.values())-8)+(4*m-3)*(V-m)-12-(3*m-5)*(K-2*m)+4*m
    if m==1:
        G=18
    U=10+abs(G)
    R0=m*U-F(G,3) if m>1 else 2*U-F(G,2)
    check(R0>0)
    H=10*(m*U+abs(G)+sum(zlaw.values())+sum(slaw.values())+1)
    t=F(1, 1024*H*(m+3)**4)
    sigma=t/(1-t)
    for i in (a,b,c):
        ap[i]=U-moments(ap,i)
    check(sum(ap.values())==3*U-8 and min(ap.values())>0)

    def build(R):
        q={**zlaw,**ap,full:H,full^a:R,full^b:R-sigma,full^c:R-sigma,
           full^(b|c):sigma}
        q.update({full^x:y for x,y in slaw.items()})
        L=H+3*R-sigma+sum(slaw.values())
        N=sum(q.values())
        ax=L-R+U
        zx=L-S+V
        az=L-R-S
        aa=L-2*R+3
        zz=L-2*m+K
        # Mixed pair and two mixed triple corrections.
        D=-t*(ax+zx)+t*t*N
        dr=D-(-t*(aa+2*az)+t*t*(2*ax+zx)-t**3*N)
        ds=D-(-t*(zz+2*az)+t*t*(ax+2*zx)-t**3*N)
        if m==1:
            ds=0
        dL=D+dr+ds
        p={full^a:R+dr-t,full^b:R+dr-t,full^c:R+dr,full^(a|b):t}
        p.update({full^x:y+(ds if x.bit_count()==1 else 0) for x,y in slaw.items()})
        p[full]=L+dL-sum(p.values())
        # Pure A updates by Möbius inversion.
        U1=-t*N-dL+dr
        U2=-2*t*ax+t*t*N-dL+2*dr
        U3=-t*(3*aa+sigma)+3*t*t*ax-t**3*N-dL+3*dr-t+sigma
        p[A]=1+U3
        for i,j in pair:
            d= t if (i,j)==(a,b) else -sigma if (i,j)==(b,c) else 0
            p[i|j]=pair[i,j]+U2-d-p[A]
        for i in (a,b,c):
            p[i]=U+U1-sum(z for x,z in p.items() if not x&Z and x&i)
        # Pure Z updates in the exchangeable three-coordinate basis.
        V1=-t*N-dL+ds
        V2=-2*t*zx+t*t*N-dL+2*ds
        V3=-3*t*zz+3*t*t*zx-t**3*N-dL+3*ds
        p.update(zlaw)
        if m>1:
            for i in range(1,m+1):
                p[bit(i)]+=V1-2*V2+V3
                p[Z^bit(i)]+=V2-V3
            p[Z]+=V2-(m-2)*(V2-V3)
        else:
            p[Z]+=V1
        return p,q,(sum(p.values())-N)/t

    g0=build(F(0))[-1]
    g1=build(F(1))[-1]
    check(abs(g1-g0-(3 if m>1 else 2))<1 and abs(g0-(G-(3*m if m>1 else 4)*U))<1)
    R=-g0/(g1-g0)
    p,q,g=build(R)
    check(g==0 and R>0)
    check(set(p)==P and set(q)==Q)
    check(min(p.values())>0 and min(q.values())>0)
    check(p[full]*2>sum(p.values()) and q[full]*2>sum(q.values()))
    for k in range(4):
        for chosen in combinations(range(1,m+4),k):
            mask=sum(bit(i) for i in chosen)
            left=moments(p,mask)
            right=sum(z*(1-t)**(mask&x).bit_count()*(-t)**(mask&~x).bit_count()
                      for x,z in q.items())
            check(left==right)
    return p,q,t


def walsh(w):
    w = list(w)
    h = 1
    while h < len(w):
        for i in range(len(w)):
            if not i & h:
                a, b = w[i], w[i+h]
                w[i], w[i+h] = a+b, a-b
        h *= 2
    return w


def ints(values):
    d = lcm(*(z.denominator for z in values))
    return [int(z*d) for z in values], d


def product_observation(q, n, alpha, beta):
    # Tensor application, one bit at a time.
    p = [q.get(i, F(0)) for i in range(1 << n)]
    for i in range(1, n+1):
        for x in range(1 << n):
            if not x & bit(i):
                a, b = p[x], p[x | bit(i)]
                p[x], p[x | bit(i)] = (1-beta)*a + alpha*b, beta*a + (1-alpha)*b
    check(sum(p) == 1 and min(p) > 0)
    return p


def replay(p, q, t, n, lam):
    N=sum(p.values())
    p,q=({x:F(z)/N for x,z in law.items()} for law in (p,q))
    e=(1-lam)/2
    check(e>lam*t)
    target = product_observation(q,n,e+lam*t,e-lam*t)
    baseline = product_observation(p, n, e, e)
    # Low observed marginals equal via direct cell sums.
    for triple in combinations(range(n), 3):
        diff = {}
        mask = sum(1 << i for i in triple)
        for y, (a, b) in enumerate(zip(baseline, target)):
            diff[y & mask] = diff.get(y & mask, 0) + a-b
        check(all(v == 0 for v in diff.values()))
    # Construct a single input-independent additive error law via Walsh division.
    v = [p.get(x, F(0)) for x in range(1 << n)]
    fh = [a/b for a, b in zip(walsh(target), walsh(v))]
    check(all(z == lam**s.bit_count() for s, z in enumerate(fh) if s.bit_count() <= 3))
    f_int, d = ints(fh)
    f = walsh(f_int)
    scale = d*(1 << n)
    check(sum(f) == scale and min(f) > 0)
    # Independently verify three-wise independence, then every joint cell.
    for triple in combinations(range(n), 3):
        mask = sum(1 << i for i in triple)
        counts = {}
        for x, count in enumerate(f):
            counts[x & mask] = counts.get(x & mask, 0) + count
        check(len(counts) == 8)
        check(all(F(z, scale) == e**u.bit_count() * (1-e)**(3-u.bit_count())
                  for u, z in counts.items()))
    nums, den = ints(v)
    for y in range(1 << n):
        check(sum(nums[x]*f[x ^ y] for x in p) * target[y].denominator ==
              den*scale*target[y].numerator)
    return 1 << n


if __name__=="__main__":
    total=0
    for m in range(1,11):
        p,q,t=experiment(m)
        print("n =",m+3,"legal masks", len(p),len(q),"t =",t)
        if m<=5:
            for lam in (F(1,5),F(1,2),F(4,5)):
                total+=replay(p,q,t,m+3,lam)
    print("Exact independent-XOR controls, raw cells checked:",total)
```

#### Decision replay: check_retention_robust.py

```python
"""Exact controls for RETENTION-ROBUST.md, Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil


def check(value):
    if not value:
        raise AssertionError("invalid robustness control")


def leaves(tree):
    if isinstance(tree, int):
        return {tree}
    left, right = map(leaves, tree)
    return left | right | {max(left) | max(right)}


def legal(tree):
    clades = leaves(tree)
    return clades | {x ^ y for x in clades for y in clades if y != x and y & x == y}


def shifted(p, full, exclusive, t):
    result = p.copy()
    for x in exclusive:
        result[x] = p.get(x, 0) + p[full]*t
        result[full] -= p[full]*t
    check(min(result.values()) >= 0 and sum(result.values()) == 1)
    return result


def tv(p, q):
    return sum(abs(p.get(x, 0)-q.get(x, 0)) for x in p.keys() | q.keys()) / 2


def keep(p, full, a):
    q = p.copy()
    q[full] *= a
    return q


def filled(subprob):
    return {**subprob, 0: 1 - sum(subprob.values())}


def project(p, mask):
    q = {}
    for x, z in p.items():
        q[x & mask] = q.get(x & mask, 0) + z
    return q


def validate_floor(p, legal_words, eps, subsets):
    check(set(p) == legal_words and sum(p.values()) == 1 and min(p.values()) >= eps)
    for mask in subsets:
        projected = project(p, mask)
        required = {x & mask for x in legal_words if (x & mask).bit_count() == 2}
        check(required and all(projected[y] >= eps for y in required))


def check_case(n, scale, rho):
    bits = [1 << i for i in range(n)]
    full = sum(bits)
    a, b, *z = bits
    while len(z) > 1:
        z.append((z.pop(0), z.pop(0)))
    B = legal(((a, b), z[0]))
    C = legal((a, (b, z[0])))
    check(B < C)
    common, exclusive = B - {full}, C - B
    m, k = len(common), len(exclusive)
    eps = F(1, scale * (m+k+1))
    check(eps <= F(1, 8*(m+k+1)))
    subsets = [sum(c) for j in [4, 5] for c in combinations(bits, j)]

    # Raw collision, hence also a pooled-count collision, with two kernels.
    p = {x: eps for x in common}
    p[full] = 1 - m*eps
    q = {x: eps for x in C - {full}}
    q[full] = 1 - (m+k)*eps
    validate_floor(p, B, eps, subsets)
    validate_floor(q, C, eps, subsets)
    t = eps / p[full]
    check(0 < k*t <= 2*k*eps < 1)
    check(shifted(p, full, exclusive, t) == q)
    if rho > F(1, 4):
        check(k*t <= 8*k*eps*(rho+eps))
        return 0

    # Same near-identity kernel, two unknown constant-keeping probabilities.
    c = max(2*rho, 4*m*eps)
    v = (F(1, 2) - k*eps) / m
    p = {x: c*v for x in common}
    p[full] = 1 - c*m*v
    q = {x: v for x in common}
    q.update({x: eps for x in exclusive})
    q[full] = F(1, 2)
    validate_floor(p, B, eps, subsets)
    validate_floor(q, C, eps, subsets)
    t = c*eps / (p[full] - c*q[full])
    keep_p = c*q[full] / p[full]
    check(0 < c <= F(1, 2) and rho <= keep_p <= 1)
    check(0 < k*t <= 2*k*c*eps <= 8*m*k*eps*(rho+eps))
    rp, rq = (shifted(z0, full, exclusive, t) for z0 in (p, q))
    wp, wq = keep(rp, full, keep_p), keep(rq, full, F(1))
    check(all(wp[x] == c*wq[x] for x in C))
    check(sum(wp.values()) == c and sum(wq.values()) == 1)
    check(tv(filled(wp), filled(wq)) >= 1 - c)
    # The signed corrections for filled and retained four-tables
    # leave exactly the raw perturbation, unscaled and scaled.
    for x, obs, w in [(p, rp, wp), (q, rq, wq)]:
        omitted = 1 - sum(w.values())
        model = x.copy()
        model[full] -= omitted
        model[0] = omitted
        retained = x.copy()
        retained[full] -= omitted
        for D in subsets:
            if D.bit_count() != 4:
                continue
            err = tv(project(x, D), project(obs, D))
            check(err <= k*t)
            check(tv(project(model, D), project(filled(w), D)) == err)
            r = 1 - omitted
            a0 = {key: mass/r for key, mass in retained.items()}
            a1 = {key: mass/r for key, mass in w.items()}
            check(tv(project(a0, D), project(a1, D)) == err/r)
    return 1


def margins():
    count = 0
    for kappa in (F(1), F(1, 2), F(1, 10)):
        for eps in (F(1, 32), F(1, 128), F(1, 4096)):
            for rho in (F(0), F(1, 65536), eps, F(1, 4), F(1)):
                gap = kappa**4 * eps/16
                for pooled in (False, True):
                    a = F(1) if pooled else max(rho, eps*kappa**2/2)
                    eta = a*gap/8
                    step = F(1, ceil(32/(a*gap)))
                    if not pooled:
                        check(max(rho, eps*kappa**2 - eta) >= a)
                    check(eta/a + 4*step/a + gap/4 <= gap/2)
                    check(eta/a + gap/2 + gap/4 < gap)
                    count += 1
    return count


if __name__ == "__main__":
    totals = []
    for n in range(7, 10):
        for scale in (8, 32, 256):
            for rho in (F(0), F(1, 65536), F(1, 16), F(1, 4), F(1, 2), F(1)):
                totals.append(check_case(n, scale, rho))
    print("Projection floors and common-channel retained collisions:", sum(totals))
    print("Two-kernel raw collision checks (including repeated rho cases):", len(totals))
    print("Rational grid and separation bounds:", margins())
```


## Recognition rounds and residuals

**Recognition supplement, 14 December 2026.** The question here concerns the number of simultaneous expansions or sweeps of a particular decision procedure on a complete input matrix. This is separate from [which rate is known](#which-individual-error-rate-is-known) in inference from random, possibly noisy columns. [Four replay scripts](#recognition-and-calibration-replay) are included.

### Sharp round bounds for parallel recognition

**Addendum for independent review.** This note sharpens two clocks of an existing finite-set procedure. It does **not** give a new proof of membership in P, verify a Lean term or alter a machine-time certificate. The display criterion, forcing rule, safe deletion, and equivalence of feasibility with an empty fixed core are prior work: [zxcipo753 #340](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/340), [darbybailey #4911, reviewed in #5050](https://lefttosolve.com/api/desk/board?problem=persistent-phylogeny-1-dollo-complexity), [zebramaster #481](https://github.com/zebramaster/left-to-solve-biology/blob/88cbda4b9ca7428dc0a9f8f0a24d4bb15694f02e/notes/persistent-phylogeny-1-dollo-complexity/zebramaster-1.md). See also [Mislan, Lemma 3 and Theorem 10](https://hexagonmath.org/pdf/2612.01566v1), whose reconstruction algorithm counts different operations.

[Candidate #5925, lines 1499–1527](https://github.com/zebramaster/left-to-solve-biology/blob/174c763ac6a7b40a166e810f9fcbf3903d490aa5/proofs/persistent-phylogeny-1-dollo-complexity.lean#L1499-L1527), uses $m^2+2$ guarded inner iterations per pass and the original column count in outer sweeps. Below we separate successful closure from first conflict, and prove an unchanged-component lemma for the exact residual, including negative inputs. Bounds are for these mathematical operators, not necessary work for other algorithms.

#### Definitions and results

Let $F$ consist of $c$ distinct supports on $m$ rows; $x_+=\max(0,x)$. Sets cross when they meet and neither contains the other. A family of clades is laminar if none cross. It displays $S$ if $S=A\setminus B$ for clades $B\subseteq A$, allowing the empty clade. A YES input admits one laminar display of all its supports.

In one inner round adjoin $D\cup S,D\setminus S$ for every crossing of a current clade $D$ and a support $S$, simultaneously. The least closed superset is the closure. For the pass test of $S_0$, seed with $W,W\setminus S_0$, where $W$ is the union of its intersection-connected component. Only supports inside that component matter. Discard all supports whose own closure is laminar in one simultaneous outer sweep; recompute on the remainder. The empty support passes immediately.

| Quantity | Upper bound |
|---|---|
| Inner rounds to full closure on success | $\min((m-2)_+,(c-1)_+)$ |
| Inner rounds to first conflict, hence sufficient for a Boolean decision | $\min((m-3)_+,(c-2)_+)$ |
| Strict sweeps to the empty core on YES, $c>0$ | $\min(\max(1,m-2),\max(1,c-1))$ |
| Strict sweeps to the exact nonempty core on NO | $\min(m-3,c-3)$ |

The inner counts may use the component sizes. A final no-change check is not a strict sweep. An empty family needs no work. The YES cap bounds convergence on all inputs without first knowing the answer. Repeated columns may safely inflate $c$. All four row and support bounds are individually sharp.

#### Inner clocks

In a laminar family displaying $S=A\setminus B$, crossing $D$ forces $A=D\cup S$ and $B=D\setminus S$: $A$ meets and extends beyond $D$, hence contains it; $B$ meets but cannot contain $D$, hence lies inside. Thus each strict step out of a laminar family displays at least one previously undisplayed support by adjoining its forced pair. Display persists. The seed already displays $S_0$, giving the success bound in $c$.

A support crossing just one clade $D$ adds a compatible pair. Indeed each other old clade inside $D$ lies inside the support or misses it, one strictly containing $D$ contains the support, and one disjoint from $D$ misses the support or lies inside it. Each case gives compatibility with both proposals.

Write $u\le c-1$ for the initially undisplayed count. First failure at round $u\ge2$ would require exactly one newly displayed support per step. The penultimate step thus added at most the two clades $B\subset D\subset A$ forced from one old $D$: all simultaneous triggers of that support agree by forcing in the enlarged laminar family. The last support crossed nothing before this pair appeared, or it would already be displayed. Crossing both $B,A$ would imply crossing $D$ using points in $B$ inside and outside the support and a support point outside $A$. Hence at most one crossing remains, which is harmless. For $u=1$ only the second seed clade can be crossed; $u=0$ gives closedness. This proves the shorter decision clock.

Every strict step through first failure uses a nontrivial trigger clade (size $2$ through $m-1$) crossing an undisplayed support. The trigger must be new to its snapshot, or it would already have fired. All selected triggers are distinct in the last laminar snapshot. For $m\ge2$ there are at most $m-2$: adjoin the universe and singletons, discard the empty set, and count internal vertices of the inclusion tree, each having at least two children. A first failure at positive depth $m-2$ would saturate this bound with exactly one new nontrivial clade per snapshot including the seed. Each newly firing support then crosses only that last new clade, so its proposals are individually compatible with the old family. Saturation makes any genuinely new compatible clade empty, singleton or universal; even simultaneous proposals cannot conflict. For $m<2$ nothing fires.

#### Outer clocks

On YES, retain one witnessing display throughout. In a connected component the gain clades of its supports form a connected intersection graph, hence have a largest member by laminarity. Every support whose gain covers its component passes: intersect the witness with the component union to obtain a laminar family containing its seed, closed by forcing. Apply the same largest-gain argument to any surviving component. Its union must be **strictly smaller** than its parent's or its covering support would already have passed. After at most $(m-3)_+$ sweeps all remaining components have at most three rows and pass immediately. Independently at least one support passes per nonempty YES sweep and the last two pass together.

**Unchanged-component lemma.** Consider any connected family of nonempty supports on its union $W$. If the survivors $G$ form a connected family still covering $W$, then $G$ is already fixed. Connectivity here matters: a split with unchanged total union is not the hypothesis.

Passing is upward closed among supports: if $S$ passes and $S\subsetneq U\subsetneq W$, crossing $W\setminus S$ with $U$ forces the seed of $U$; $W$ always passes. For each deleted $S\ne W$, let $H_S=W\setminus S$, let $C_S$ be its least closed family under $F$ from $W,H_S$, and choose a maximal proper member $D_S$ containing $H_S$.

1. Every proper member of $C_S$ lies inside $D_S$. Induct over generation: losses shrink; a gain meeting $D_S$ lies inside or equals $W$ by laminarity and maximality. No survivor crosses $D_S$, since its forced gain would be $W$ and the pair would certify its passing. Connectivity of $G$ supplies a survivor meeting both sides, hence strictly containing $D_S$. Upward closure implies no deleted support lies inside $D_S$.
2. Suppose some $T$ passes in $G$, choosing one maximal by inclusion. For each $S$ as above, $T$ contains $D_S$ or misses it by step 1 and upward closure in $G$. This dichotomy persists for every member of the laminar closure $Q$ of its seed under $G$: supports inside $D_S$ cannot fire, and the others respect the cut.
3. Add to $Q$ every $C_S$ for which $D_S$ lies inside some proper host $X_S\in Q$. This union is closed under $F$: every deleted support crossing a member of $Q$ meets this condition, forcing $W,H_S$; the added families are closed already. Steps 1–2 give compatibility with $Q$.
4. For two added families $C_S,C_R$, disjoint hosts suffice. Otherwise the nested hosts give a common proper host. If $H_R\subseteq D_S$, then $H_R\in C_S$ by equality or by crossing $D_S$ with $R$, so $C_R\subseteq C_S$. If $H_R$ merely meets $D_S$, either $D_S\subseteq H_R$ and use the reverse inclusion argument, or $D_S$ crosses $R$ (which contains the host exterior), forcing $D_S\cup R=W$, hence $H_R\subseteq D_S$. Swap indices if necessary. It remains that each initial loss misses the other's maximal clade. Then every proper clade generated in $C_S$ misses $D_R$: losses preserve disjointness; a proper gain uses a support inside $D_S$, hence in $G$. It meets the trigger outside $D_R$ and cannot contain $D_R$ since $H_R$ misses $D_S$. It therefore misses $D_R$ by compatibility. This proves disjointness by induction.

The union is laminar and closed under $F$ and contains the seed of $T$, contradicting survival.

A nonempty fixed component needs at least four rows and three supports by the inner clocks. This gives $c-3$ directly. Induct on rows of a connected NO input. A child covering the same rows is already fixed by the lemma. Otherwise some smaller child is NO by the prior restoration criterion and independence of disjoint components. It needs at most $m-4$ further sweeps by induction; any YES child has at most $m-4$ rows, giving the same bound. At $m=4$ a smaller NO child is impossible. Add the initial sweep. For disconnected inputs take the maximum over components; empty supports take one sweep.

#### Sharpness and replay

Write $P_i=[0,i)$ on integers. For inner success at depth $k\ge2$, take $W=P_{k+2}$, seed support $W\setminus P_2$, edges $\{j,j+1\}$ for $1\le j<k$, and $P_k\cup\{k+1\}$. In round $j<k$ the next edge crosses $P_{j+1}$ and gives $P_{j+2},P_j$; later supports have not yet fired. The last round adds the singleton $\{k\}$. For failure enlarge $W$ by $k+2$, adjust the seed support and include $P_k\cup\{k+2\}$. The last gains now cross.

For the outer clocks use digit strings as sets. Extend each base on $P_b$ to $P_m$ by adding $T_j=P_j\setminus\{j-2\}$ for $b<j\le m$.

| Base | Bare behavior | Critical pair | Depth |
|---|---|---|---|
| $01,02,12$ | All pass | $02,12$ | YES $m-2$ |
| $023,124,34$ | Only $34$ remains, then passes | $124,34$ | YES $c-1$ |
| $01,02,13,23,012$ | Only $012$ passes, cycle fixed | $13,23$ | NO $m-3$ |
| $012,035,145$ | Fixed | $035,145$ | NO $c-3$ |

With a tail only $T_m$ passes. Its seed loss is a singleton. Each lower $T_i$ starts with $D_i=\{i-2\}\cup Z$, nonempty $Z\subseteq[i,m)$. At $i\ge b+3$ cross with $T_{i-1}$ to get $A=T_{i-1}\cup Z$, then with $T_{i-2}$ to get $A\setminus T_{i-2}=\{i-4,i-2\}\cup Z$, descending by two. At $i=b+1$ the critical pair forces incompatible gains. At $b+2$ first cross with $T_{b+1}$, then the critical pair gives incompatible losses meeting in $Z$. For each base support with a tail, two other base supports force incompatible gains from its complement: they add distinct vertices of the tested support. The same checks give the bare failures. The initially passing base supports have singleton losses except $023,124$: the laminar display $P_5,14,134,1,1234,3$ contains the seed for $023$; interchange $0,1$ and $3,4$ for $124$.

**Independent finite checks.** Run **python3 -IBS check_support_clock.py** and **python3 -IBS check_outer_clock.py** with Python 3.10+ (standard library only). The first checks 119,056 arbitrary seeds and 583,473 pass trials, including 256,120 rejections in total. The second compares 81,088 families against binary hierarchy enumeration (70,483 YES, 10,605 NO), checking 769,077 individual queue versus parallel tests. Both evaluate without imposing these clocks. Sharp series are replayed through $k=32$ or $m=32$. No exhaustive claim beyond the source loops or claim of machine certification follows.

## Which individual error rate is known

**Statistical supplement, 14 December 2026.** Hold the observation assumptions fixed for a direct comparison: raw columns, no latent empty word, conditional independence on each triple, slope $1-\alpha-\beta\ge\kappa>0$, and mass at least $\varepsilon$ on every legal exact pair on every four- and five-leaf restriction. Columns are iid. The sample orders below are worst-case for **rooted** recovery, at fixed size and nondegenerate calibration, with $\log(1/\xi)$ dependence on the target error $\xi$.

| Available calibration | What triple tables guarantee in this common setting |
|---|---|
| [Deletion probability known](#known-deletion-probability) | From five leaves, order $\varepsilon^{-2}$ samples suffice, and the exponent is sharp. Four leaves can hide a different root. The five-leaf and larger guarantee needs only the quartet floor. |
| [Addition probability known](#known-addition-probability) | From nine leaves, order $\varepsilon^{-4}$ samples suffice, and the exponent is sharp. Four to eight leaves can hide a different unrooted split even in the complete observed law for fixed $0<\beta<1-\kappa$. The upper bound also allows a latent empty word and arbitrary retention of the two observed constants. |

Thus a calibration record that reports only that one rate was measured loses essential information. The first guarantee requires both raw sampling and exclusion of latent zero: see the [earlier reverse-comb obstruction](#unknown-addition-rate) when those assumptions change. The known-deletion sample lower bound uses product errors. The known-addition lower constructions use freedom above order three and do not establish the same obstruction for product errors. Neither table entry asserts a clinical finding.

### Known deletion probability

**A polygon certificate when only the deletion rate is known**

#### What changes

Let $X$ be a random **nonempty** subset of $n$ labelled leaves of a rooted binary tree. Each possible word is a clade, or a clade minus a strictly smaller clade. The root is allowed as a gain. On every quartet, every legal exact pair has probability at least $\varepsilon>0$ before observation error. We do not require positive mass on any other word. The output $Y$ has common, known deletion probability $\alpha$ and common, unknown addition probability $\beta$, with $\lambda=1-\alpha-\beta\ge\kappa>0$. Conditional on the entire input, every set of at most three bits has product errors. Use **raw, unfiltered** data, including constant outputs. These are mathematical assumptions on abstract binary strings.

**Theorem.** If $n\ge5$, any two explanations with distinct rooted trees differ on some observed triple by total variation at least
$$
                    \frac{\kappa^3\varepsilon}{2n-3}.
$$
There is a polynomial-time decoder using only affine tests in the unknown slope. With independent, identically distributed columns it suffices to take $O(n^2\kappa^{-6}\varepsilon^{-2}\log(n/\xi))$ samples for error at most $\xi$. For fixed $n$ and $0<\kappa<1$ the worst-case order in $\varepsilon,\xi$ is sharp for small $\varepsilon,\xi$. No optimal dependence on $n,\kappa$ is asserted.

**Four leaves are different.** The same separation holds for *different unrooted splits*. Root placement can fail to be identifiable under the quartet pair floor, even with independent product errors. Under the stronger floor of $\varepsilon$ on every legal nonempty word, root recovery has worst-case order $\varepsilon^{-4}\log(1/\xi)$ on four leaves.

This does not follow just by identifying both error rates. On five leaves the topology conclusion can hold while the remaining rate itself is not identifiable under the stated floor. By contrast, knowing the determinant $\lambda$ without either individual rate need not identify even the split, as in the [unrooted shift construction](#known-sum-of-the-error-rates). No claim here concerns filtered data or marginals of a larger tree on which an empty latent word can arise.

#### 1. A cubic that vanishes on the tree and has one sign on every rival

Place the leaves in a planar tree order around a convex polygon. Every clade is then an interval. Join the first and last vertices of each nonsingleton proper clade, ignoring boundary edges. These chords do not cross by laminarity. Extend them to a triangulation. Call such a diagram compatible, and denote its $n-2$ triangles by $G$ and its $n-3$ interior diagonals by $D$.

For a bit vector $W$, write $W_I=\prod_{i\in I}W_i$ and identify it with its set of ones. Consider
$$
              f(W)=\sum_{g\in G}W_g-\sum_{d\in D}W_d .
$$
For every proper subset $W$ this is nonpositive. Indeed, in the induced triangulation graph on $W$, vertices minus edges plus filled triangles equals the number of components. To see this, remove an ear vertex of the polygon recursively: its retained neighbors, if both present, are adjacent, so the alternating count and component count change together. The statement starts with a triangle. Subtracting the boundary contribution gives
$$
 f(W)=\#\text{induced components}-\#\text{runs of }W\text{ around the polygon}.
$$
Each run is connected. This includes $W=\varnothing$ with both counts zero. The excluded case $W=[n]$ has $f(W)=1$.

If $W$ is the **zero set** of a legal nonempty word on the compatible tree then $f(W)=0$. Indeed the zero set is the exterior of the gain interval together with the optional deleted subinterval. If it has two runs, the deleted interval is strictly interior to the gain and the exterior is nonempty. The chord joining the gain's endpoints separates those two runs; no triangulation edge can join them. Otherwise there is at most one run.

Call $ij$ a forbidden zero pair of a tree when the exact full word $[n]\setminus\{i,j\}$ is illegal. The only legal zero pairs are cherries and pairs containing an outer leaf (a singleton child of the root). This follows by considering a gain of size $n,n-1$ or $n-2$: skipping two leaves at the root requires a cherry; a gain of size $n-1$ misses the outer leaf and may lose one more; the complement of a clade of size $n-2$ is a cherry or includes an outer leaf. Both listed types are realizable.

**Every forbidden zero pair can be prescribed as an interior diagonal of some compatible diagram.** If the two leaves have a proper least common ancestor clade, it is not a cherry. Put them at its extremes by orienting children along their paths. If their least common ancestor is the root, both child clades have at least two leaves. Put each leaf first in its respective child interval: joining these two first vertices is an interior diagonal crossing no clade chord. Complete either construction by triangulating the remaining faces.

#### 2. What can be measured

Write $W_i=1-X_i$, $Z_i=1-\alpha-Y_i$, and $M_I=\mathbb E\prod_{i\in I}Z_i$ for two or three distinct indices. Conditional independence gives $M_I=\lambda^{|I|}\mathbb E W_I$. For any diagram set $A=\sum_{g\in G}M_g$, $B=\sum_{d\in D}M_d$. Then
$$
              A\le\lambda B,\qquad A=\lambda B\ \text{if compatible}.
$$
Nonempty input is crucial for the inequality. In particular if one compatible diagram has $B>0$, the maximum $A/B$ over diagrams with positive denominator identifies $\lambda$. This applies under positive mass on every legal singleton, but our algorithm need not maximize ratios.

Let $P,Q$ denote two explanations with $\lambda_P\ge\lambda_Q$, $c=\lambda_Q/\lambda_P$, and let $\delta$ be the maximum TV distance of their raw triple tables. Each $M_I$ differs by at most $\delta$: a product of factors in $[-1,1]$ each of oscillation at most one has oscillation at most one. For opposite product signs some factor changes sign, and its two magnitudes sum to at most one; same-sign products are immediate. Thus, for every forbidden zero pair $d$ of $P$, choosing its compatible diagram yields
$$
 (\lambda_P-\lambda_Q)M_d^Q\le(\lambda_P-\lambda_Q)B^Q
 \le (2n-5)\delta. \tag{1}
$$
The last inequality uses $A^P=\lambda_P B^P$, $A^Q\le\lambda_Q B^Q$ and the counts of triangles and diagonals.

For adjacent exact pairs $ik,jk$ on quartet $i,j,k,\ell$ define the affine score
$$
 h(s)=s(M_{j\ell}-M_{i\ell})-(M_{jk\ell}-M_{ik\ell}).
$$
At the true slope $h(\lambda)=\lambda^3[\Pr(ik)-\Pr(jk)]$, since the contrast is the expectation of $(W_j-W_i)(1-W_k)W_\ell$ times $\lambda^3$. At $s=\lambda_P$, $|h^P(s)-h^Q(s)|\le2\delta$: expand $(Z_j-Z_i)(s-Z_k)Z_\ell$ as two products and use $s-Z_k=Y_k-\beta_P$. This is the known-rate adjacent comparison rewritten to expose the unknown parameter.

A balanced quartet $((a,b),(c,d))$ permits exactly $ab,cd$; a comb $(a,(b,(c,d)))$ permits $ab,bc,bd,cd$. Thus the legal set determines the rooted quartet, and every legal pair has an adjacent forbidden pair. Distinct rooted trees differ on some quartet: the quartets give all rooted triples, and the clade at each pair's least common ancestor consists of that pair plus those third leaves for which the pair is not grouped together in the triple. A restricted legal word is allowed on the restricted tree or empty, by tracing clades. Conversely every legal nonempty restriction lifts: nested clades lift by taking their least common ancestors. Only the *global* latent empty word is excluded.

#### 3. Locating a useful quartet

Seek a differing quartet on which **each triple contains a forbidden zero pair of the full tree $P$**. If $P$ has no outer leaf, cherries are disjoint and any differing quartet works. With outer leaf $o$, the same is true of a differing quartet avoiding $o$. Otherwise for $n\ge5$ the two trees agree after deleting $o$. The other tree is obtained by regrafting $o$ below the root of that common remainder.

Choose one leaf per cherry of the remainder together with all leaves not in cherries. Both sides of its root are represented, and the list has at least $\lceil(n-1)/2\rceil$ elements. If there are three or more, choose three spanning its root split. With $o$ they give a differing quartet: $o$ is outer in $P$ but not in $Q$. No two selected leaves form a cherry, so every triple contains a forbidden zero pair as required.

On such a quartet orient an adjacent contrast with a legal pair of one tree absent from the other and a neighboring pair forbidden by the first tree. Hence its two true-slope values have opposite weak signs and one has magnitude at least the corresponding slope cubed times $\varepsilon$. Consequently
$$
 c\kappa^3\varepsilon\le
 |h^Q(\lambda_Q)-c h^P(\lambda_P)|
 \le 2c\delta+(1-c)|M_{jk\ell}^Q-M_{ik\ell}^Q|
 \le c(2n-3)\delta .
$$
For the first inequality use $\lambda_Q^3\ge\kappa^3$ and $c\le1$. For the last, each nonnegative triple moment is at most $\lambda_Q M_d^Q$ for a forbidden zero pair $d$ inside it, so (1) bounds the nuisance term by $c(2n-5)\delta$.

The only remaining case for $n\ge5$ is $P=(o,((a,b),(c,d)))$ and $Q$ regrafting $o$ onto the $cd$ side, up to renaming. For $G_0=\{o,a,c\}$ consider
$$
 \psi(X)=2W_{[5]\setminus G_0}-
             \sum_{\substack{T\subset G_0\\|T|=2}}W_{[5]\setminus T}.
$$
For nonempty $X$ it equals $(|X|-1)\mathbf 1\{X\subseteq G_0\}$. No legal $P$ word of size at least two lies inside $G_0$. But $Q$ has exact word $oc$ with mass at least $\varepsilon$: on deleting $b$ that pair is legal, and $obc$ is impossible (it spans the root and omits the nonclade $ad$). Define $J(s)$ by replacing the degree-two term by $2sM_{[5]\setminus G_0}$ and the degree-three terms by their $M$ values. Thus $J^P(\lambda_P)=0$ and $J^Q(\lambda_P)\ge J^Q(\lambda_Q)\ge\kappa^3\varepsilon$, by nonnegative pair moments. The difference is at most $5\delta$. This proves the stated bound.

To see why identifying the tree is not the same as identifying the rate at five leaves, use this $P$ and a distribution supported on words whose zero sets are empty, singletons, cherries, pairs containing $o$, or $o$ together with a cherry. Give each such word positive mass. Every legal projected quartet pair occurs: on omitting $o$ use the two cherries as positive words; on omitting any other leaf the remaining comb's exact pairs lift using its complementary cherry or a pair containing $o$. The support is closed under adding ones. Independently adding ones at a small positive rate can be absorbed into a change of $\beta$ on the same tree, as in the next section.

#### 4. Four leaves and sample orders

If two unrooted splits differ then $Q$ has a legal pair $G_0$ not legal in $P$: the only disjoint pair partition among a quartet's legal pairs is its split. Replace the preceding statistic by $W_{[4]\setminus G_0}-\sum_{i\in G_0}W_{[4]\setminus\{i\}}$, the exact-pair indicator on nonempty inputs. The identical monotonicity argument gives $3\delta\ge\kappa^3\varepsilon$.

For root placement let $P=(a,(b,(c,d)))$, $Q=((a,b),(c,d))$. Assign the $Q$ law equal masses on $b,ab,cd,abcd$. Obtain the $P$ law by independently changing each zero to one with probability $t\in(0,1)$. No forbidden $ac,ad$ appears, and all four legal pairs occur. Use product errors $(\alpha,\beta)$ on $P$ and $(\alpha,\beta+\lambda_P t)$ on $Q$. The complete raw laws coincide by composition. For any $\kappa<1$ choose $\lambda_P>\kappa$ and $t$ small, then a sufficiently small positive pair floor. Hence the quartet floor does not suffice for root identification at $n=4$.

With a floor $\varepsilon$ on **every** legal nonempty word, a compatible diagonal $d$ has $M_d^Q\ge2\lambda_Q^2\varepsilon$ by the two complementary singleton inputs. Bound $|M_{jk\ell}^Q-M_{ik\ell}^Q|\le\lambda_Q^3$ in the contrast argument and use (1). This gives
$$
             \delta\ge 2\kappa^3\varepsilon^2/(3+4\varepsilon).
$$
The order is attained: on the same $Q$ put weight $2\varepsilon$ on every legal word and the remainder on $b$. Thin zeros with $t=4\varepsilon$ as above; move the resulting two forbidden pair masses to $b$. Their total is $32(1-t)^2\varepsilon^2$. For sufficiently small $\varepsilon$, all common words retain at least $2(1-t)^3\varepsilon$, and each new legal pair gains at least $(1-t)^2t(1-20\varepsilon)$ from $b$. The raw product output laws now differ by TV at most $32\varepsilon^2$.

For fixed $0<\kappa<1$ choose a fixed interior symmetric product channel with slope strictly above $\kappa$ for these lower bounds; every raw output cell is bounded below by a positive constant for small $\varepsilon$. Thus on four leaves KL divergence is $O(\varepsilon^4)$ by the chi-square bound. For fixed $n\ge5$ take any two distinct trees, assign mass $\varepsilon$ to every legal nonempty word and place the rest on the common full word, using the same interior product channel. Raw TV is $O_n(\varepsilon)$, KL is $O_{n,\kappa}(\varepsilon^2)$. The two-hypothesis testing inequality $2\xi\ge\tfrac12\exp(-L\,\mathrm{KL})$ for $L$ iid draws gives the claimed worst-case lower orders. On four leaves minimum-distance fitting to the triple tables gives the matching upper order by finite-cell concentration. The larger-tree decoder below is constructive.

#### 5. An affine decoder, without an unknown-tree oracle

Suppose $n\ge5$. From $L$ raw iid columns form empirical moments $\widehat M$ and use hats for the corresponding functions above. Set $\tau=\kappa^3\varepsilon/(6n)$. Work on the event that every pair and triple moment has error at most $\tau$. By Hoeffding and the oscillation bound this holds with probability at least $1-\xi$ for
$$
 L\ \ge\ \frac{\log(2[\binom n2+\binom n3]/\xi)}{2\tau^2}.
$$

* Sweep $s\in[\kappa,1]$. Declare a quartet pair legal when some adjacent comparison in its favor has $\widehat h(s)>\kappa^3\varepsilon/2$. Use all open intervals and singleton breakpoints of these affine comparisons, including endpoints. On each piece reconstruct the unique tree if its quartet lists are consistent, otherwise discard. This is polynomial: infer rooted triples, construct the least-common-ancestor clades above, test nesting and binary branching, and check every quartet back against the candidate. At the true slope the error of each comparison is at most $4\tau$, so its piece reconstructs the true tree.
* For every generated tree choose one compatible diagram per forbidden zero pair containing that pair. Pool all these diagrams. There are $O(n^4)$ sweep pieces and at most $O(n^2)$ diagrams per piece.
* Retain a candidate piece only if some slope $s$ in it satisfies all the following affine inequalities. Check $\widehat M_I\ge-\tau$ and $\widehat M_g\le s\widehat M_d+2\tau$ for every triple $g$ and contained pair $d$. On every pooled diagram require $\widehat A-s\widehat B\le(2n-5)\tau$, and on the candidate's own diagrams require also the reverse inequality with the same tolerance. Require $\widehat h(s)\ge s\kappa^2\varepsilon-4\tau$ for each legal-versus-forbidden adjacent comparison and $\widehat h(s)\le4\tau$ for each comparison starting with a forbidden pair.
* For $n=5$ check every three-set $G_0$. Require $\widehat J(s)\le5\tau$ if the candidate has no legal word of size at least two inside $G_0$. Require $\widehat J(s)\ge\kappa^3\varepsilon-5\tau$ if a legal exact projected quartet pair has all its possible lifts inside $G_0$. These are constant-size language checks.

Return the unique surviving topology or abstain. Each feasibility check is an interval intersection; no search over latent laws is used. The true slope passes all checks by the moment identities.

For uniqueness, suppose different candidates survive at $s_0\ge s_1$, and write $c'=s_1/s_0$. For each forbidden zero pair $d$ of the larger-slope tree, its chosen diagram gives
$$
 (s_0-s_1)\widehat B\le2(2n-5)\tau,
 \qquad (s_0-s_1)\widehat M_d\le(5n-14)\tau .
$$
The second bound allows $-\tau$ for each of the $n-4$ other diagonals. Thus for a triple $g$ containing $d$,
$$
        -\tau\le(1-c')\widehat M_g\le(5n-12)\tau
$$
by the pair-to-triple check at $s_0$. On the useful quartet from §3 it follows that
$$
 |\widehat h(s_1)-c'\widehat h(s_0)|\le(5n-11)\tau .
$$
The opposite signs required by the adjacent checks give a lower bound $\kappa^3\varepsilon-8\tau$, a contradiction. In the five-leaf exceptional case, $\widehat J(s_1)-\widehat J(s_0)\le2\tau$ since the pair moment is at least $-\tau$, whereas the forced checks require at least $\kappa^3\varepsilon-10\tau$. Thus no wrong tree survives. This argument does not require independent samples for generating and testing diagrams: concentration was simultaneous over the underlying moments.

#### Scope and replay

[Wicke and Fischer](https://arxiv.org/abs/1802.02520) study the combinatorics of persistent characters on trees. The adjacent test here is the known-individual-rate score, but it cannot be used directly with unknown addition probability. The new step within this argument is the common one-sided inequality over triangulations coupled to an informative quartet. No priority claim is made.

Run `python3 -IBS check_known_deletion.py` with Python 3.10+ and the standard library. The checker regenerates tree languages, tests compatible prescribed diagonals and the cubic sign on every mask for each shape through nine leaves, checks the informative-quartet or exceptional alternative on ordered comparisons up to seven leaves, and verifies the four-leaf exact and approximate examples in rational arithmetic. It is a finite control, not a proof by extrapolation or a benchmark of implementation speed.

### Known addition probability

**Known addition probability: a nine-leaf threshold with three-coordinate data**

#### Statement and assumptions

Consider a rooted full binary tree on $n$ labelled leaves. A nonempty legal input is a clade (possibly the whole tree) or a clade minus a strictly smaller nested clade. The empty input is optional. Assume that **on every restriction to four or five leaves**, every legal word with exactly two ones has probability at least $\varepsilon>0$ before observation error. This is a floor on projected exact pairs, not a statement that all larger words are frequent.

Given the entire input $X$, every set of at most three output bits is independent with means $\beta+\lambda X_i$. The common addition probability $\beta$ is known, the deletion probability $\alpha$ is unknown and $\lambda=1-\alpha-\beta\ge\kappa>0$. All nonconstant outputs are retained. Each constant output may be retained with any fixed probability, possibly unknown and different between explanations. Observe independent draws from the retained law; no discard count is needed. The model does **not** assume conditional independence of larger sets.

* For $n\ge9$, two different rooted trees have maximum retained triple-table TV distance
$$
         \Delta_3\ \ge\ \delta=\kappa^6\varepsilon^2/56 .
$$
  Triple tables suffice for recovery in polynomial time for fixed error tolerances. For fixed $n,\kappa,\beta$ with $0\le\beta<1-\kappa$, the worst-case number of retained draws for rooted recovery is $\Theta_{n,\kappa,\beta}(\varepsilon^{-4}\log(1/\xi))$ for small $\varepsilon$ and error $0<\xi\le1/4$. The lower bound permits access to the **entire raw output**, uses no latent empty word and even has a floor on every legal nonempty input.
* For every $4\le n\le8$ and $0<\beta<1-\kappa$, distinct **unrooted splits** can yield identical complete raw output laws for sufficiently small floors. Again all legal nonempty inputs are present, the latent empty word is excluded and there is no filtering. The counterexamples use freedom beyond conditional three-wise independence; they do not assert a collision between two fully product channels. There is no eight-leaf impossibility claim here at $\beta=0$.

The threshold is for this observation family, not for a fully calibrated channel. When $\beta=1-\kappa$ the slope is forced and there is no nuisance parameter. For comparison, the known-deletion polygon argument uses the additional conditions of raw data and nonempty input. Even under those same conditions, **which** rate is known matters.

#### 1. Certified triple scores

A tree restriction is obtained by pruning leaves and suppressing unary vertices. A clade restricts to a clade or nothing, and any strictly nested pair of nonempty restricted clades lifts by taking the corresponding least common ancestors. Hence the projected language, after adjoining the empty word, is exactly the language of the restriction with empty word adjoined. A word on a six- or seven-leaf restriction is **marked** if it is the unique legal extension there of an exact pair on four or five of its leaves. Its projected probability is at least $\varepsilon$.

Order two explanations $P,Q$ by their slopes $\ell$ and $\ell+u$, $u\ge0$. Consider a score on six or seven labels of the form
$$
 G(Y)=\sum_{I,r} a_{I,r}\ell^r u^{4-|I|-r}\prod_{i\in I}(Y_i-\beta).
$$
Each term has sign $a_{I,r}=\pm1$, $k=|I|\in\{2,3\}$, $0\le r\le4-k$, and there are at most 28 terms, counting multiplicity. Signs sum to zero separately at each $(k,r)$, so the score vanishes on both constant outputs. The conditional expectation under $P$ and the **negative** conditional expectation under $Q$ are homogeneous polynomials of degree four in $\ell,u$. For each input $x$ only terms with $I\subseteq x$ contribute. The coefficient of $\ell^j u^{4-j}$ receives

* $a_{I,r}$ at $j=r+k$ on the $P$ side;
* $-a_{I,r}\binom{k}{h}$ at $j=r+h$, $0\le h\le k$, on the $Q$ side.

The certificate requires all five coefficients nonnegative on every legal word of their own side, and at least one coefficient at $j=3$ or $4$ positive on a marked word of either side. Thus the retained expectation gap is at least $\varepsilon\min(\ell^4,\ell^3u)$: skipping constant outputs only divides each signed contribution by a retention probability at most one. Each individual product has oscillation at most one. For opposite signs choose a factor that changed sign: its two magnitudes sum to one and the other magnitudes are at most one. Same-sign products are immediate. Therefore the gap is at most $28\Delta_3$.

**Finite combinatorial step.** Every ordered pair of distinct rooted trees on nine labels has a six- or seven-label restriction satisfying the certificate for one of the twelve templates below, up to relabelling. Here is the exhaustive argument, with integer replay in the verifier.

1. Generate every six-leaf tree by successive grafts, allowing a new root. Deleting the newest leaf recovers the predecessor uniquely. For simultaneous relabelling of an ordered pair, orient the first tree by sorting child shapes recursively, including both orientations at equal shapes. Minimize the second tree's sorted clade masks over the resulting leaf orders. This key together with the first shape is complete: exactly the leaf correspondences mapping the first tree to a fixed shape were tried, and clades determine the second tree.
2. For each template, try every permutation. Test the two sign conditions above against all legal words, including the empty word. Drop a pair only when a marked word also supplies the required positive term. This leaves 43 of 1,503 ordered six-leaf classes.
3. To lift, graft one new leaf in every position independently in the two trees of each remaining class. Require that every single-label deletion gives either identical trees or a remaining class, and deduplicate by the same key. This cannot miss an obstruction: distinct trees differ on some rooted triple, so some deletion preserves a difference. Relabel that deleted leaf last. Rooted triples determine a tree because the least-common-ancestor clade of a pair consists of that pair and the third leaves on which it is not the grouped pair.
4. At seven leaves 15 lift classes remain, 13 after applying the seventh-label template. At eight there are two lifts; at nine there are none. Larger trees restrict to a differing nine-set by retaining a differing triple. The verification requires these finite counts, not a conjecture about extrapolating them.

The templates were found by sparse linear inequalities and coverage search. No optimization or floating-point verdict is trusted. Each signed integer codes $\operatorname{sign}(a)(4\,\mathrm{mask}(I)+r)$ with zero-based bit positions. The actual certificate is the integer list together with enumeration, not an assumption that no other scores exist.

#### 2. Closing the small-gap case and estimating

For $u\ge\kappa^3\varepsilon/2$, the score bound implies $\Delta_3\ge\delta$. Otherwise choose a differing quartet. A balanced quartet $((a,b),(c,d))$ allows exactly $ab,cd$ as pairs; the comb $(a,(b,(c,d)))$ allows $ab,bc,bd,cd$. These signatures determine the rooted quartet. Take an exact pair $ik$ legal on only one side, and an adjacent pair $jk$ forbidden on that same side (such an edge exists in either signature). For the remaining label $b'$ use
$$
 h_\alpha(Y)=(Y_i-Y_j)(Y_k-\beta)(1-\alpha-Y_{b'}).
$$
At each side's own deletion rate the retained mean is $\lambda^3$ times the difference of the input pair probabilities $ik,jk$, divided by retention. The signs oppose weakly and the gap is at least $\kappa^3\varepsilon$. Using one common $\alpha$ costs at most $u$ on the other distribution. As $h_\alpha$ expands into the difference of two products on triples, $2\Delta_3\ge\kappa^3\varepsilon-u$. This suffices.

For a constructive upper bound let $L$ be the retained sample size. All empirical triple tables are within $\delta/4$ in TV with probability at least $1-\xi$ if
$$
 L\ \ge\ 8\delta^{-2}\log\!\left(2^8\binom n3/\xi\right),
$$
by one-sided Hoeffding on each event including complements.

**An affine decoder.** No grid, LP or enumeration of nine-leaf trees is needed at estimation time. Put $g=\kappa^3\varepsilon/2$, $C=28\delta$, $\tau=\delta/4$. Sweep the candidate slope $s$ over $[\kappa,1-\beta]$. Write $\widehat h_s$ for the empirical adjacent comparison with $\alpha=1-\beta-s$. On each quartet declare an edge legal if some comparison in its favor exceeds $g$. Use all open intervals and isolated breakpoints from these affine tests, including endpoints. There are $O(n^4)$ pieces. Reconstruct the unique tree from consistent rooted triples on each piece, or reject if inconsistent. Check the inferred least-common-ancestor clades for nesting and binary branching and recompute all quartet signatures. Require also
$$
 \widehat h_s\ge 2g-2\tau\quad\text{for legal versus forbidden},\qquad
 \widehat h_s\le2\tau\quad\text{for forbidden versus any}.
$$
The true slope passes on the simultaneous concentration event. Two distinct candidate trees passing at slopes $\ell,\ell+u$ must have $u\ge2g-4\tau>g$: apply the differing-quartet comparison and note that its empirical value has slope of magnitude at most one.

For each ordered pair of different generated trees choose one certified template from §1, using any differing nine-set. Select one marked side and a positive index $j=3$ or $4$ there. Let $\widehat M_I$ be the empirical mean of $\prod_{i\in I}(Y_i-\beta)$. Form the following affine functions for $0\le j\le4$, with out-of-range binomial coefficients zero:
$$
 A_j^P(s)=\sum_{r+k=j} a_{I,r}s^{3-k}\widehat M_I,\qquad
 A_j^Q(s)=-\sum_{I,r} a_{I,r}\binom{k}{j-r}s^{3-k}\widehat M_I.
$$
Here $k=|I|$ as before. For each candidate in its own role $R=P,Q$, require $A_j^R(s)\ge -\tau B_j^R(s)$, adding $s\kappa^2\varepsilon$ to the right side in its selected marked slot. The function $B$ uses absolute signs in the corresponding sum and replaces each empirical moment by one. At the true slope all population expressions equal $s^3$ times the expected certificate coefficients before observation divided by retention: constant corrections cancel separately for each $(k,r)$. This proves necessity up to the indicated tolerances, simultaneously even for data-dependent choices of trees.

If two candidates survive at $\ell,\ell+u$ in increasing order, multiply each inequality by $\ell^j u^{4-j}/s^3$ at its own slope, then sum. The left sides give the empirical score and its negative, hence cancel exactly. The tolerances sum to at most $56\tau=C/2$, since each template term contributes just $\tau\ell^r u^{4-k-r}\le\tau$ per side by the binomial theorem. But the marked contribution is at least
$$
 \varepsilon\kappa^2\ell^3\min(\ell,u)/(\ell+u)^2 > C/2 .
$$
Indeed for $u\ge\ell$ it is at least $\varepsilon\kappa^6$, and for $g\le u\le\ell$ use monotonicity of $u/(\ell+u)^2$ on that interval to get at least $C/(1+\varepsilon/2)^2>C/2$, since two disjoint pair events imply $\varepsilon\le1/2$. This contradiction proves uniqueness. Return the sole surviving topology or abstain. All feasibility checks are interval intersections and the fixed-size template search is independent of $n$; no claim of practical constants is made.

#### 3. Exact failure through eight leaves

Write $p^\uparrow(I)=\sum_{x\supseteq I}p(x)$, also for unnormalized or signed weights. On eight leaves numbered $0,\ldots,7$ take
$$
 T=(0,((1,6),(((2,5),(3,4)),7))),\qquad
 U=(0,((((1,6),7),(2,5)),(3,4))).
$$
On $0,1,2,3$ their splits are $01|23$ and $03|12$. The verifier gives integer-coefficient polynomials $p_t,q_t$ supported on all nonempty legal words of these trees. For each tree sort the distinct lexicographic keys counting a word's ones in the five groups $(1,6),(2,5),(3,4),(0),(7)$. These give 34 and 33 keys. Matrix row $j$ is the degree-$j$ coefficient for the corresponding **individual word**, not the total of its orbit. Every weight has a positive leading term of order zero or one. For $|I|\le3$ the exact identities are
$$
 q_t^\uparrow(I)=(1-t)^{|I|}p_t^\uparrow(I).
$$
In particular the totals coincide. Their limiting total is 1,758,010, with 1,028,270 at singleton $0$; the two full limiting laws agree.

For $n=4,5,6,7$ retain respectively the label lists $0123,01234,012367,0123456$. Project the weights and delete resulting empty masses $p_0(t),q_0(t)$. Add $w=(p_0(t)-q_0(t))/t$ at singleton $0$ on side $P$, and $(1-t)w$ there on $Q$. This is polynomial because the constant coefficients of the removed masses agree. It restores equal totals and preserves the moment identities. At four leaves transfer a further 16,585 from singleton $2$ to singleton $0$ on $P$, and $(1-t)$ times this on $Q$. The verifier checks coefficientwise identities, positive leading terms, equality of limiting laws and nonvanishing limiting Walsh coefficients for each size. Normalize both sides by their common total. All nonempty words are positive for sufficiently small $t>0$.

Fix $0<\beta<1-\kappa$ and $\kappa<\lambda<1-\beta$. Start with product channels of slopes $\lambda(1-t)$ on $P$ and $\lambda$ on $Q$, with the same $\beta$, and denote the output laws by $p^*,q^*$. All marginals through order three coincide by the identities, expanding products of conditional means. Hence $p^*-q^*$ vanishes on all those marginals and tends to zero cellwise. Modify the $Q$ conditional output distribution only at singleton $0$ by adding
$$
             (p^*-q^*)/\Pr_Q(X=\{0\}).
$$
The denominator has a positive limit, and the original conditional cells are all strictly positive. This gives a probability distribution for small $t$, preserves all required conditional marginals and equates the entire observed laws. There is no retention step.

A stronger special case explains the Walsh check. If $\lambda=1-2\beta>\kappa$ with $\beta>0$, choose the $Q$ channel instead as bitwise XOR with a random vector independent of the input. For $\widehat p(S)=\sum_x(-1)^{|S\cap x|}p(x)$ give that vector transforms $\widehat{p^*}(S)/\widehat{q_t}(S)$ using the normalized $q_t$. The limiting denominators are nonzero. At $t=0$ this is iid Bernoulli-$\beta$ noise, hence each probability remains positive by continuity of finite inversion. The transforms of orders at most three equal $\lambda^{|S|}$, so its noise is three-wise independent and convolution gives the same complete output law.

#### 4. A matching rooted lower bound above the threshold

Fix $n\ge9$. Let $P$ be the comb $(1,(2,(\ldots,(n-1,n))))$ and $Q$ its reverse. They differ in root placement. Their languages consist of all intervals and, respectively, suffixes $[a,n]$ with one internal position removed or prefixes $[1,b]$ with one internal position removed. This follows by taking gains at successive suffixes or prefixes and subtracting a singleton or a smaller clade. Put $F=[n]$. Give the following common unnormalized weights $v$:
$$
 v_F=4n^2,\qquad v_{F\setminus\{j\}}=j\quad(1\le j\le n),\qquad
 v_{\{1\}}=\sum_{j=2}^{n-2}(2j+1).
$$
Set $W=4n^2+\sum_{j=1}^n j$. Construct a signed derivative $D$ with
$$
                  D^\uparrow(I)=-|I|\,v^\uparrow(I)\qquad(|I|\le3).
$$
Put $-1$ on each $P$-exclusive suffix with a hole, $+1$ on each $Q$-exclusive prefix with a hole and $W-n-1-3j$ on $F\setminus\{j\}$ for $1<j<n$. For $i<j<k$ the signed mass on pattern $101$ at those labels is
$$
 -(i-1)+(n-k)+(W-n-1-3j)
 = W-i-k-3j=-2v^\uparrow(ik)+3v^\uparrow(ijk).
$$
Intervals cannot contribute to this pattern. For $i\le j$, let $R_{ij}$ be the residual target for $I=\{i,j\}$ after subtracting the assigned contributions (a singleton for $i=j$). Put on interval $[i,j]$ weight
$$
 R_{ij}-R_{i-1,j}-R_{i,j+1}+R_{i-1,j+1}
$$
with out-of-range terms zero. Telescoping gives the singleton and pair identities; the $101$ calculation gives every triple identity.

Provisionally assign a signed empty weight to make total zero. In fact it vanishes. For $z_i=1-X_i$ the cubic
$$
 f(X)=\sum_{i=2}^{n-1}z_{i-1}z_i z_{i+1}
       -\sum_{i=2}^{n-2}z_i z_{i+1}
$$
is the empty indicator on both languages with empty adjoined. Each nonempty word has zero runs touching an endpoint or of length one, whose two counts cancel; the all-zero word contributes one. By the moment identities $D(f)$ is the derivative at zero of the $v$-weighted sum of $f$ after independently deleting each one with probability $t$. On the full input the derivative is zero; on singleton $1$ it is one. Starting from $F\setminus\{j\}$, a second zero contributes $-1$ exactly when the two form an adjacent interior pair. Thus $D(f)=v_{\{1\}}-\sum_{j=2}^{n-2}(2j+1)=0$.

Let $D=D^+-D^-$ be the pointwise positive/negative decomposition and $C$ put unit weight on every common nonempty word. Take
$$
        p_t=v+t(D^-+C),\qquad q_t=v+t(D^++C).
$$
Normalize by the same total. All legal nonempty weights are at least $t$ before normalization, so $t$ a sufficiently large fixed multiple of $\varepsilon$ meets even the full-word floor for small $\varepsilon$. The derivative construction gives $q_t^\uparrow(I)=(1-t)^{|I|}p_t^\uparrow(I)+O_n(t^2)$ after normalization for $|I|\le3$.

Now take $0\le\beta<1-\kappa$, fix $\kappa<\lambda<1-\beta$, and use the two initial product channels of §3. In the raw difference $p^*-q^*$ every Walsh coefficient through order three is $O_n(t^2)$. Let $H$ be the part of the difference of **orders above three** by Walsh inversion. Its low marginals vanish, and it tends to zero cellwise since the limiting full input laws coincide. On the $Q$ side modify only the conditional output distribution at the full input by $H/\Pr_Q(X=F)$. This is valid even at $\beta=0$: the limiting full input mass is positive and its product output has strictly positive probabilities because $0<\beta+\lambda<1$. The remaining raw difference is $O_n(t^2)$ in every cell, and every limiting cell has positive probability.

Consequently the affinity $\rho=\sum_y\sqrt{p(y)q(y)}$ of the final raw laws satisfies $1-\rho=\frac12\sum_y(\sqrt{p(y)}-\sqrt{q(y)})^2=O_{n,\kappa,\beta}(t^4)$. If both testing errors from $L$ draws are at most $\xi$, then $1-2\xi\le\mathrm{TV}(p^{\otimes L},q^{\otimes L})\le\sqrt{1-\rho^{2L}}$ by Cauchy–Schwarz. Hence
$$
         L\ \ge\ \frac{\log(1/[4\xi(1-\xi)])}{-2\log\rho}.
$$
This proves the lower order for **rooted** recovery only. It is not a claim about unrooted minimax rates or fully product noise.

#### Replay and scope

Run `python3 -IBS check_fixed_beta.py` with Python 3.10+ and its standard library. The six-to-nine obstruction check and the small-size polynomial identities are finite parts of the proof. The derivative checks for nine through fifteen leaves are regression controls for the general argument. This is a mathematical distinction between calibration assumptions on abstract bit tables, not an empirical error model or a result on the computational complexity of arbitrary 1-Dollo compatibility.

## Recognition and calibration replay

Save each Python block under the indicated filename, or use this extraction command on the complete note. It creates a new directory without executing the extracted files. Inspect the files before running each with **python3 -IBS** and Python 3.10+.

```sh
python3 -IBS - j-a-martins-1.md <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text(encoding='utf-8')
names = {'check_support_clock.py', 'check_outer_clock.py',
         'check_known_deletion.py', 'check_fixed_beta.py'}
pattern = r'^#### Clocks and rates replay: (check_\w+\.py)\n\n```python\n(.*?)^```$'
blocks = re.findall(pattern, s, re.M | re.S)
if len(blocks) != len(names) or {k for k, _ in blocks} != names:
    raise ValueError('missing or repeated clock or rate certificate')
folder = Path('clocks-rates-replay')
folder.mkdir()
for name, code in blocks:
    (folder / name).write_bytes(code.encode('utf-8'))
PY
```

| File | Expected controls |
|---|---|
| check_support_clock.py | 119,056 arbitrary-seed cases, 583,473 pass trials; sharp series through depth 32. |
| check_outer_clock.py | 81,088 families and 769,077 individual comparisons; sharp series through 32 rows. |
| check_known_deletion.py | Compatible diagrams through nine leaves; 312, 5,664 and 114,334 ordered representative comparisons at five, six and seven leaves. |
| check_fixed_beta.py | Six-leaf classes 1,503 to 43; seven-leaf lifts 15 to 13; two eight-leaf lifts, none at nine. Exact small-size polynomials and derivative checks at sizes 9 to 15. |

The [recognition results](#recognition-rounds-and-residuals) use finite checks as controls for general proofs. In [known-addition inference](#known-addition-probability), the finite obstruction enumeration and polynomial identities are parts of the proof. No reference implementation of a production estimator is asserted.

#### Clocks and rates replay: check_support_clock.py

```python
"""Independent finite replay of the support clock. No imports of the candidate.
Only finite set families and Boolean masks; not a Lean kernel replay.
"""
from functools import lru_cache
from itertools import combinations


def check(test, *context):
    if not test:
        raise AssertionError(context)


def cross(d, s):
    return bool(d & s and d & ~s and s & ~d)


def lam(H):
    return all(not cross(a, b) for a, b in combinations(H, 2))


def missing(F, Q):
    return F - {a ^ b for a in Q for b in Q if b & a == b}


def nxt(F, Q):
    return Q | {y for d in Q for s in F if cross(d, s)
                for y in (d | s, d & ~s)}


def seed(F, s):
    W = s
    while True:
        old = W
        for x in F:
            if x & W:
                W |= x
        if old == W:
            return frozenset((W, W & ~s))


def sweep(F, Q):
    """Evaluate through first crossing or fixed point, never stop at the proposed cap."""
    before = missing(F, Q)
    u = len(before)
    k = 0
    isolated = all(sum(cross(d, s) for d in Q) <= 1 for s in before)
    while lam(Q):
        R = nxt(F, Q)
        if R == Q:
            check(k <= u, 'fixed', F, Q, k, u)
            return True, k, u, isolated
        after = missing(F, R)
        check(after < before, 'potential not strict', F, Q, R)
        if lam(R):
            check(len(R-Q) <= 2 * len(before-after), 'successful batch', F, Q)
            if len(before-after) == 1:
                check(all(sum(cross(d, s) for d in R) <= 1 for s in after),
                      'one fresh source did not preserve isolation', F, Q)
        Q, before = R, after
        k += 1
    check(k <= u, 'late conflict', F, Q, k, u)
    if k:
        check(k <= max(1, u-1), 'general cap', F, Q, k, u)
        if isolated:
            check(k <= max(0, u-1), 'isolated cap', F, Q, k, u)
    return False, k, u, isolated


def powers(pool, max_width=None):
    for i in range(1 + (len(pool) if max_width is None else max_width)):
        for t in combinations(pool,i):
            yield frozenset(t)


def exact_tests():
    # Compute closure directly as unions of precomputed consequences, independent
    # of sweep(), with bit i of a family indicating membership of subset mask i.
    for n in range(1,6):
        N = 1 << n
        masks = range(N)
        @lru_cache(None)
        def encode(V):
            return sum(1 << v for v in V)

        @lru_cache(None)
        def elems(q):
            return tuple(i for i in masks if q >> i & 1)

        @lru_cache(None)
        def summary(q):
            Q = elems(q)
            # Every entry matters, even a duplicate rule from two clades.
            W = encode(frozenset(a ^ b for a in Q for b in Q if b & a == b))
            one, many, out, first = 0, 0, {}, {}
            for s in masks:
                for d in Q:
                    if cross(d, s):
                        bit = 1 << s
                        many |= one & bit
                        one |= bit
                        pair = (1 << (d | s)) | (1 << (d & ~s))
                        out[s] = out.get(s, 0) | pair
                        first.setdefault(s, pair)
            return not (one & q), W, many, out, first

        def trial(f, q, ispass):
            ok, shown, many, out, first = summary(q)
            u = (f & ~shown).bit_count()
            isolated = not (many & f & ~shown)
            if ispass:
                check(ok and isolated and u < f.bit_count(), 'seed mismatch', f, q)
            k = 0
            while ok:
                r = reduced = q
                for s, extra in out.items():
                    if f >> s & 1:
                        r |= extra
                        reduced |= first[s]
                if reduced != r:
                    check(not summary(reduced)[0], 'omitted-consequences', f, q, reduced, r)
                if r == q:
                    check(k <= min(u,max(0,n-2)), 'full', n, f, q, k, u)
                    return True
                ok, newshown, many, out, first = summary(r)
                fresh = (f & newshown & ~shown).bit_count()
                check(fresh >= 1, 'drop', n, f, r, q)
                if ok:
                    check((r ^ q).bit_count() <= 2 * fresh, 'width', n, f, r, q)
                    if fresh == 1:
                        check(not (many & f & ~newshown), 'isolation', n, f, r, q)
                q, shown, k = r, newshown, k+1
            check(k <= min(u,max(0,n-3)) and k <= max(1, u-1), 'general', n, f, q, k, u)
            check(not isolated or k <= max(0, u-1), 'short', n, f, q, k, u)
            return False

        # Through three rows exhaust ALL sources and seeds, laminar or not.
        # Four rows: all families of crossing-capable subsets, all laminar
        # subfamilies as seeds enriched by either no inert masks or all of them.
        # Pass seeds: every family through four rows, then crossing-capable
        # families of up to four supports on five rows.
        arbitrary = pass_cases = rejected = 0
        active = tuple(i for i in masks if 2 <= i.bit_count() < n)
        if n <= 3:
            seeds = tuple(range(1 << N))
            fs = seeds
        elif n == 4:
            inert = frozenset(masks) - set(active)
            seeds = tuple(encode(H | extra) for H in powers(active) if lam(H)
                          for extra in (frozenset(), inert))
            fs = [encode(F) for F in powers(active)]
        else:
            seeds = fs = ()
        for f in fs:
            for q in seeds:
                rejected += not trial(f, q, False)
                arbitrary += 1
        families = powers(masks) if n <= 4 else powers(active, 4)
        for F in families:
            f = encode(F)
            for s in F:
                H = seed(F, s)
                rejected += not trial(f, encode(H), True)
                pass_cases += 1
        print(n, 'arbitrary seed tests', arbitrary, 'pass tests', pass_cases,
              'rejected total', rejected)
        for c in (summary, encode, elems):
            c.cache_clear()


def sharp():
    for k in range(2,33):
        P = lambda i: (1 << i)-1
        W,D = P(k+2),P(2)
        s=W ^ D
        F = frozenset({s, P(k) | (1 << (k+1))} | {3 << j for j in range(1,k)})
        H = frozenset((W,D))
        check(seed(F,s) == H)
        check(sweep(F,H) == (True,k,k,True),'sharp-shorter',k)
        W, D = P(k+3), P(2)
        s = W ^ D
        F = frozenset({s, P(k) | (1 << (k+1))} |
                      {3 << j for j in range(1, k)})
        G = F | {P(k) | (1 << (k+2))}
        H = frozenset((W,D))
        check(seed(F,s) == H == seed(G,s))
        check(sweep(F,H) == (True,k,k,True), 'sharp yes', k)
        check(sweep(G,H) == (False,k,k+1,True), 'sharp no', k)
    # Three-row success and four-row failure, each at depth one.
    F = frozenset((4, 6, 7))
    check(sweep(F, seed(F, 4)) == (True, 1, 2, True))
    F = frozenset((12,5,10))
    check(sweep(F,seed(F,12)) == (False,1,2,True))
    # The isolation condition at u=1 cannot simply be omitted:
    # clades {0,1} and {2,3}; support {0,2} crosses both.
    check(sweep(frozenset((5,)),frozenset((3,12))) == (False,1,1,False))
    print('Sharp success/failure families k=2..32; three one-round controls passed.')


if __name__ == '__main__':
    exact_tests()
    sharp()
```

#### Clocks and rates replay: check_outer_clock.py

```python
"""Independent sweep, support retirement and cap replay (no Lean or external code)."""
from itertools import combinations

def require(test,*values):
    if not test:
        raise AssertionError(values)

def cross(S,T):
    return S & T and S & ~T and T & ~S

def component(F,S):
    W = S
    while True:
        old = W
        for T in F:
            if T & W:
                W |= T
        if W == old:
            return W

def test(F,S,W):
    """Queue version with a single first-trigger action per source."""
    Q = {W,W & ~S}
    todo = list(Q)
    spent = {S}
    while todo:
        D = todo.pop()
        for T in F:
            if T in spent or not cross(D,T):
                continue
            for X in (D|T,D & ~T):
                if X not in Q:
                    if any(cross(X,Y) for Y in Q):
                        return False
                    Q.add(X)
                    todo.append(X)
            spent.add(T)
    require(len(Q) <= max(1,2*W.bit_count()), 'clade bound', Q)
    require(all(not cross(D,T) or
                (D|T in Q and D & ~T in Q) for D in Q for T in F),
            'nonclosed successful queue', F, S, Q)
    return True

def reference(F,S,W):
    """Complete simultaneous expansion; stop only at an actual fixed point or conflict."""
    Q = {W, W & ~S}
    while not any(cross(A,B) for A,B in combinations(Q,2)):
        R = Q | {X for D in Q for T in F if cross(D,T) for X in (D|T,D & ~T)}
        if R == Q:
            return True
        Q = R
    return False

def hierarchies(W):
    """Full binary refinements suffice after adjoining all singletons."""
    if W & (W-1) == 0:
        yield {0,W}
        return
    A = (W-1) & W
    while A:
        if A & (W & -W):
            for L in hierarchies(A):
                for R in hierarchies(W ^ A):
                    yield L | R | {W}
        A = (A-1) & W

def displays(W):
    return tuple({A ^ B for A in Q for B in Q if B & A == B}
                 for Q in hierarchies(W))

def cap(m,c):
    return min(max(1,m-2),max(1,c-1)) if c else 0

def audit(m,F,known_yes,compare=True):
    batches = []
    trials = 0
    unchanged = set()
    while F:
        W = {S:component(F,S) for S in F}
        passed = {S for S in F if test(F,S,W[S])}
        if compare:
            require(passed == {S for S in F if reference(F,S,W[S])},
                    'queue mismatch', m,F,passed)
        trials += len(F)
        require(not (unchanged & passed), 'unexpected later removal',F,unchanged,passed)
        if not passed:
            return batches, trials, F
        batches.append(passed)
        F = F - passed
        for S in F:
            V = component(F,S)
            require(V & W[S] == V, 'new row', F,S,V,W[S])
            if V == W[S]:
                require(not known_yes, 'no shrink on YES',F,S,V)
                unchanged.add(S)
    return batches, trials, F

def small():
    total = yes = trials = 0
    for m in range(1,6):
        W = (1 << m)-1
        ws = displays(W)
        pool = [s for s in range(W+1) if m<5 or 2<=s.bit_count()<m]
        groups = range(len(pool)+1) if m<5 else range(5)
        for c in groups:
            for family in combinations(pool,c):
                F = set(family)
                feasible = any(F <= X for X in ws)
                batches,k,core = audit(m,F,feasible)
                require((not core) == feasible, 'uncapped decision', m,F)
                limit = cap(m,c) if feasible else min(m-3,c-3)
                require(len(batches) <= limit, 'convergence cap',m,F,batches,core)
                trials += k
                total += 1
                yes += feasible
    print('Small-family checks:',total, 'YES:',yes, 'NO:',total-yes,
          'queue-vs-parallel trials:',trials)

def sharp():
    for b,base,tail in ((3,{3,5,6},[{3,5,6}]),(5,{13,22,24},[{13,22},{24}])):
        for m in range(b,33):
            tops = [(1<<j)-1 ^ (1<<(j-2)) for j in range(m,b,-1)]
            F = base | set(tops)
            expected = [{t} for t in tops] + tail
            batches,_,core = audit(m,F,True,compare=m<=10)
            require(not core and batches == expected and len(batches) == cap(m,len(F)),
                    'sharpness',b,m,batches)
    print('Sharp sweep families: m=3..32 (row), m=5..32 (support).')

def negative():
    for b,base,tail in ((4,{3,5,10,12},[{7}]),(6,{7,41,50},[])):
        for m in range(b,33):
            tops = [((1<<j)-1) ^ (1<<(j-2)) for j in range(m,b,-1)]
            F = base | set(tops)
            for block in tail:
                F |= block
            expected = [{t} for t in tops] + tail
            batches,_,core = audit(m,F,False,compare=m<=10)
            require(core == base and batches == expected and
                    len(batches) == min(m-3,len(F)-3), 'negative sharpness',b,m,batches,core)
    print('Sharp NO families: m=4..32 (row), m=6..32 (support).')

if __name__ == '__main__':
    small()
    sharp()
    negative()
```

#### Clocks and rates replay: check_known_deletion.py

```python
"""Exact finite core and geometric controls for KNOWN-DELETION.md. Python 3.10+."""
from functools import cache
from itertools import combinations


def check(ok):
    if not ok:
        raise AssertionError("invalid combinatorial certificate")


def graft(t, i):
    yield (t, i)
    if isinstance(t, tuple):
        x,y=t
        for u in graft(x,i):
            yield u,y
        for v in graft(y,i):
            yield x,v


def trees(n):
    t=[0]
    for i in range(1,n):
        t=[u for a in t for u in graft(a,i)]
    return t


@cache
def shape(t):
    return "*" if isinstance(t,int) else "("+"".join(sorted(map(shape,t)))+")"


@cache
def clades(t):
    if isinstance(t,int):
        return frozenset({1<<t})
    x,y=map(clades,t)
    return (x|y)|{max(x)|max(y)}


@cache
def language(t):
    C=clades(t)
    return C | {x^y for x in C for y in C if y&x==y}



def two(bits):
    return [x for x in range(bits+1) if x&bits==x and x.bit_count()==2]


@cache
def leaves(t):
    if isinstance(t,int):
        return ((1<<t,),)
    a,b=map(leaves,t)
    return tuple(v for x in a for y in b for v in (x+y,y+x))


def cross(a,b,order):
    if a&b:
        return False
    i,j=(i for i,x in enumerate(order) if x&a)
    return sum(bool(x&b) for x in order[i+1:j])==1


def polygon(t,diag):
    C=clades(t)
    n=max(C).bit_length()
    for order in leaves(t):
        boundary={order[i]|order[i-1] for i in range(n)}
        if diag in boundary:
            continue
        edges=set(boundary)
        for c in C:
            sub=[x for x in order if x&c]
            if 1<len(sub)<n:
                edges.add(sub[0]|sub[-1])
        if any(cross(diag,e,order) for e in edges):
            continue
        edges.add(diag)
        for e in two(max(C)):
            if not any(cross(e,a,order) for a in edges):
                edges.add(e)
        D=edges-boundary
        triangles={x|y|z for x,y,z in combinations(order,3)
                   if {x|y,x|z,y|z}<=edges}
        check(diag in D and len(D)==n-3 and len(triangles)==n-2)
        check(all(not cross(a,b,order) for a,b in combinations(edges,2)))
        return D,triangles
    raise AssertionError("no compatible triangulation")


def geometric(n):
    # Generate all plane shape representatives recursively, without n! labels.
    @cache
    def shapes(size,first=0):
        if size==1:
            return (first,)
        return tuple({shape((a,b)):(a,b) for k in range(1,size)
                      for a in shapes(k,first) for b in shapes(size-k,first+k)}.values())
    N=(1<<n)-1
    dcount=0
    for t in shapes(n):
        T=language(t)
        for d in two(N):
            check((N^d in T) == (d in clades(t) or any(
                (1<<i)&d and N^(1<<i) in clades(t) for i in range(n))))
            if N^d in T:
                continue
            D,G=polygon(t,d)
            for W in range(N+1):
                f=sum(W&e==e for e in G)-sum(W&e==e for e in D)
                check(f==1 if W==N else f<=0)
                if W!=N and N^W in T:
                    check(f==0)
            dcount+=1
    print(n,"labels, shapes",len(shapes(n)),"compatible prescribed diagonals",dcount)


@cache
def pairs(t,keep):
    return frozenset(x&keep for x in language(t) if (x&keep).bit_count()==2)


def isolates(t,u,N):
    # The exceptional 5-leaf case: a forced positive pair inside a
    # three-set G with no T-word of weight >=2 contained in G.
    for G in range(1,N):
        if G.bit_count()!=3:
            continue
        if any(x.bit_count()>=2 and x&G==x for x in language(t)):
            continue
        for h in range(5):
            H=N^(1<<h)
            for r in pairs(u,H):
                if all(not x&~G for x in language(u) if x&H==r):
                    return True
    return False


def marker(n):
    ts=trees(n)
    reps=tuple({shape(t):t for t in ts}.values())
    N=(1<<n)-1
    tests=[sum(1<<i for i in H) for H in combinations(range(n),4)]
    special=ordinary=0
    for t in reps:
        T=language(t)
        safe={H for H in tests if all(
            any(N^d not in T for d in two(H^(1<<i))) for i in range(n) if H&(1<<i))}
        for u in ts:
            if t==u:
                continue
            check(clades(t)!=clades(u))
            for H in safe:
                A,B=pairs(t,H),pairs(u,H)
                if A!=B:
                    X,Y=(A,B) if A-B else (B,A)
                    check(any((r^s).bit_count()==2 for r in X-Y for s in two(H) if s not in X))
                    ordinary+=1
                    break
            else:
                check(n==5 and isolates(t,u,N))
                special+=1
    check((ordinary+special,special)=={5:(312,6),6:(5664,0),7:(114334,0)}[n])
    print(n,"labels, ordered representative comparisons",ordinary+special,"exceptional",special)


def quartet():
    from fractions import Fraction as F
    from math import prod
    # a,b,c,d in bit positions 0,1,2,3.
    P=language((0,(1,(2,3))))-{0}
    Q=language(((0,1),(2,3)))-{0}
    check(P-Q=={6,10} and Q<=P)
    def thin(q,t):
        return {x:sum(w*t**(x^z).bit_count()*(1-t)**(4-x.bit_count())
                      for z,w in q.items() if z&x==z) for x in range(1,16)}
    def product(q,e,b):
        return [sum(w*prod(((1-e if y&d else e) if z&d else
                            (b if y&d else 1-b)) for d in (1,2,4,8))
                    for z,w in q.items()) for y in range(16)]
    e=F(1,4)
    q={x:F(1,4) for x in (2,3,12,15)}
    t=F(1,5)
    p=thin(q,t)
    check({x for x,w in p.items() if w}<=P)
    check(min(p[x] for x in P if x.bit_count()==2)>0)
    check(product(p,e,e)==product(q,e,e+(1-2*e)*t))
    for i in range(6,13):
        eps=F(1,2**i)
        t=4*eps
        q={x:2*eps for x in Q}
        q[2]+=1-sum(q.values())
        p=thin(q,t)
        leak=sum(p.pop(x) for x in {5,9})
        p[2]+=leak
        check(set(p)==P and sum(p.values())==1 and min(p.values())>=eps)
        check(leak==32*eps**2*(1-t)**2)
        a,b=product(p,e,e),product(q,e,e+(1-2*e)*t)
        check(sum(abs(x-y) for x,y in zip(a,b))/2<=leak)
    print("Exact four-leaf collision and seven full-floor controls passed.")


if __name__=="__main__":
    quartet()
    for n in range(4,10):
        geometric(n)
    for n in range(5,8):
        marker(n)

```

#### Clocks and rates replay: check_fixed_beta.py

```python
"""Fixed addition rate: exact three-coordinate certificates. Python 3.10+."""
from functools import cache
from itertools import permutations
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def graft(t, i):
    yield (t, i)
    if isinstance(t, tuple):
        x, y = t
        for a in graft(x, i):
            yield a, y
        for b in graft(y, i):
            yield x, b


@cache
def drop(t, i):
    if isinstance(t, int):
        return None if t == i else t
    x, y = (drop(z, i) for z in t)
    return y if x is None else x if y is None else (x, y)


@cache
def clades(t):
    if isinstance(t, int):
        return frozenset([1 << t])
    a, b = map(clades, t)
    return (a | b) | {max(a) | max(b)}


def language(t):
    c = clades(t)
    return c | {x ^ y for x in c for y in c if x & y == y}


@cache
def orders(t):
    if isinstance(t, int):
        return "*", [(t,)]
    (a, left), (b, right) = sorted(map(orders, t), key=lambda z: z[0])
    out = [x + y for x in left for y in right]
    if a == b:
        out.extend(y + x for x in left for y in right)
    return "(" + a + b + ")", out


def key(t, u):
    shape, labs = orders(t)
    return shape, min(tuple(sorted(sum(1 << j for j, i in enumerate(p)
                                      if x >> i & 1) for x in clades(u)))
                      for p in labs)


def lifts(old, n):
    out = {}
    for t, u in old.values():
        for v in graft(t, n-1):
            for w in graft(u, n-1):
                for i in range(n-1):
                    a, b = drop(v, i), drop(w, i)
                    if clades(a) != clades(b) and key(a, b) not in old:
                        break
                else:
                    out[key(v, w)] = (v, w)
    return out


# Each entry codes sign * (4 * subset mask + exponent r).
SIX = [
    [29,-53,-77,101],
    [85,-89,-101,105,-149,153,165,-169],
    [-37,-38,41,42,44,53,-56,-57,69,70,-73,-74,-76,-85,88,89],
    [41,42,44,-56,-57,-73,-74,-76,88,89,-161,-162,-164,176,177,193,194,196,-208,-209],
    [-37,-38,41,42,53,-57,69,70,-73,-74,-85,89,164,-168,-196,200],
    [-21,-22,25,26,52,53,-56,-57,69,70,-73,-74,-100,-101,104,105,149,-153,-197,201],
    [-41,-42,56,57,97,98,-112,-113,137,138,-141,-168,-193,-194,197,224],
    [13,14,-41,-42,-44,56,-69,-70,97,98,100,-112,-141,169,197,-225],
    [-21,-22,25,26,28,37,38,-41,-42,-44,85,-88,-89,-101,104,105,-148,164,208,-224],
    [13,14,-28,-57,-69,-70,84,113,-137,-138,-141,152,153,169,193,194,197,-208,-209,-225],
    [21,22,-29,-37,-38,41,42,44,45,-52,-57,-73,-74,-76,100,105,-145,-146,153,-168,-169,176,177,193,194,200,-224,-225],
]
SEVEN = [[53,-57,-101,105,153,-201,-277,325]]


def signatures(n, codes):
    terms = []
    balance = {}
    check(len(codes) <= 28)
    for code in codes:
        mask, r = divmod(abs(code), 4)
        k, a = mask.bit_count(), 1 if code > 0 else -1
        check(mask < 1 << n and k in (2, 3) and k + r <= 4)
        balance[k, r] = balance.get((k, r), 0) + a
        terms.append((mask, k, r, a))
    check(not any(balance.values()))
    neg_p, neg_q, pos_p, pos_q = [], [], [], []
    for x in range(1 << n):
        P, Q = [0]*5, [0]*5
        for mask, k, r, a in terms:
            if mask & x == mask:
                P[r+k] += a
                for h in range(k+1):
                    Q[r+h] -= a * comb(k, h)
        for z, neg, pos in [(P, neg_p, pos_p), (Q, neg_q, pos_q)]:
            if min(z) < 0:
                neg.append(x)
            if max(z[3:]) > 0:
                pos.append(x)
    return neg_p, neg_q, pos_p, pos_q


@cache
def bits(t):
    rows, marked = language(t), set()
    for keep in range(max(rows)+1):
        if keep.bit_count() not in (4, 5):
            continue
        buckets = {}
        for x in rows:
            z = x & keep
            if z.bit_count() == 2:
                buckets.setdefault(z, []).append(x)
        marked.update(b[0] for b in buckets.values() if len(b) == 1)
    return sum(1 << x for x in rows), sum(1 << x for x in marked)


def remaining(pairs, n, scores):
    # Bit x in a word table denotes the subset whose mask is x.
    tests = [signatures(n, row) for row in scores]
    left = {k: (*bits(v), *bits(w)) for k, (v, w) in pairs.items()}
    for p in permutations(range(n)):
        table = [1 << sum(1 << p[i] for i in range(n) if x >> i & 1)
                 for x in range(1 << n)]
        for test in tests:
            A, B, C, D = (sum(table[x] for x in z) for z in test)
            left = {k: v for k, v in left.items()
                    if A & v[0] or B & v[2] or not (C & v[1] or D & v[3])}
    return {k: pairs[k] for k in left}


def prove_upper():
    trees = [0]
    for i in range(1, 6):
        trees = [s for t in trees for s in graft(t, i)]
    reps = {orders(t)[0]: t for t in trees}
    check(len({clades(t) for t in trees}) == 945 and len(reps) == 6)
    r = {key(t, u): (t, u) for t in reps.values() for u in trees if clades(t) != clades(u)}
    for n, scores, pre, post in ((6, SIX, 1503, 43), (7, SEVEN, 15, 13),
                                 (8, [], 2, 2), (9, [], 0, 0)):
        if n > 6:
            r = lifts(r, n)
        print(n, "leaves:", len(r), "candidates", end="; ")
        check(len(r) == pre)
        if scores:
            r = remaining(r, n, scores)
        print(len(r), "remain")
        check(len(r) == post)


# Rows are coefficients of t^0,...,t^4; each indexed weight is PER WORD.
C = [
    [0,1028270,0,0,0,0,0,0,0,33170,0,0,0,0,99510,0,0,0,0,0,0,0,165850,33170,0,0,232190,0,0,0,99510,0,66340,0,0,1028270,0,0,0,0,0,33170,0,0,0,99510,0,0,0,0,0,0,0,165850,33170,0,0,0,0,232190,0,0,0,99510,0,66340,0],
    [33170,-5185571,33170,33170,33170,33170,33170,33170,33170,-33170,33170,66340,99510,33170,-813861,33170,33170,33170,33170,33170,33170,33170,-705529,-288225,33170,33170,-654948,66340,33170,33170,-622604,696570,-255055,796080,398040,-6114331,232190,199020,33170,232190,265360,-99510,33170,99510,33170,-1079221,199020,33170,33170,298530,132680,265360,33170,-1169909,-387735,66340,199020,199020,33170,-1417858,33170,199020,232190,-688944,33170,-321395,33170],
    [1664460,0,595714,639189,0,0,-116095,-262818,263164,0,-116095,-262818,-146723,0,525636,512789,376508,-596512,0,0,-525636,0,0,0,-149128,-70876,0,0,-149128,-70876,-149128,0,-70876,880016,-190368,4570730,0,-398040,-420905,-562544,-1261310,99510,-99510,-298530,-99510,2640603,0,-49755,338806,-918455,-343712,-1983770,-99510,2514627,964185,239296,-619925,-542732,338806,1662407,221885,-298530,-963637,1446907,-275117,620473,-49755],
    [-275489,281908,0,0,0,0,0,0,0,0,0,0,0,0,0,723656,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,515331,-591665,199020,742300,0,1726540,-33170,99510,298530,99510,-2441583,-199020,0,-777122,941320,289384,3171460,99510,-2182927,-897845,-677612,642790,488404,-777122,0,-543280,0,1230704,-1225022,450724,-542121,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-207672,0,359475,0,-354565,330354,-730590,0,-33170,-99510,-33170,780691,0,16585,405146,-321395,-78352,-1453050,-33170,672359,288225,371976,-221885,-144692,405146,-476739,288225,99510,-499257,367549,-208777,176703,16585],
]
ZERO = (0,)*8


def add(u, v, k=1):
    check(len(u) == len(v) == 8)
    return tuple(a + k*b for a, b in zip(u, v))


def thin(w, k):
    # Multiply exactly by (1-t)^k; no truncation allowed.
    for _ in range(k):
        check(w[-1] == 0)
        w = add(w, (0,)+w[:-1], -1)
    return w


def moment(a, mask):
    return tuple(sum(w[k] for x, w in a.items() if x & mask == mask)
                 for k in range(8))


def small():
    T = (0, ((1, 6), (((2, 5), (3, 4)), 7)))
    U = (0, ((((1, 6), 7), (2, 5)), (3, 4)))

    def orbit(x):
        return tuple((x & g).bit_count() for g in (66, 36, 24, 1, 128))

    def eight(t, off, count):
        R = language(t) - {0}
        keys = sorted(set(map(orbit, R)))
        check(len(keys) == count)
        return {x: tuple(r[off + keys.index(orbit(x))] for r in C) + (0,)*3 for x in R}

    def project(t, law, labels):
        keep = sum(1 << i for i in labels)
        out = {0: ZERO}
        for x, w in law.items():
            out[x & keep] = add(out.get(x & keep, ZERO), w)
        for i in range(8):
            if i not in labels:
                t = drop(t, i)
        check(set(out) == language(t))
        zero = out.pop(0)
        return out, zero

    P, Q = eight(T, 0, 34), eight(U, 34, 33)
    check(len(C) == 5 and all(len(r) == 67 for r in C))
    check(moment(P, 0)[0] == 1758010 and P[1][0] == 1028270)
    for t, wanted in [(T, {3, 12}), (U, {6, 9})]:
        pairs = {x & 15 for x in language(t) if (x & 15).bit_count() == 2}
        check({x for x in pairs if 15^x in pairs} == wanted)
    for labels in [range(4), range(5), [0, 1, 2, 3, 6, 7], range(7), range(8)]:
        p, p0 = project(T, P, labels)
        q, q0 = project(U, Q, labels)
        w = add(p0, q0, -1)
        check(w[0] == 0)
        h = w[1:] + (0,)
        p[1], q[1] = add(p[1], h), add(q[1], thin(h, 1))
        if len(labels) == 4:
            h = (16585,) + (0,)*7
            for x, c in [(1, 1), (4, -1)]:
                p[x] = add(p[x], h, c)
                q[x] = add(q[x], thin(h, 1), c)
        for a in (p, q):
            check(0 not in a and all(w[0] > 0 or (w[0] == 0 and w[1] > 0)
                                      for w in a.values()))
        check(all(p.get(x, ZERO)[0] == q.get(x, ZERO)[0] for x in p.keys() | q.keys()))
        masks = [x for x in range(256) if not x & ~sum(1 << i for i in labels)]
        for mask in masks:
            k = mask.bit_count()
            if k <= 3:
                check(moment(q, mask) == thin(moment(p, mask), k))
        margin = min(abs(sum((-1)**((x & mask).bit_count()) * w[0]
                             for x, w in q.items())) for mask in masks)
        check(margin > 0)
        print(len(labels), "leaves: unnormalized minimum absolute Walsh value", margin)


def comb_lower(n):
    # Label i uses bit i-1 in this section.
    def bit(i):
        return 1 << (i-1)

    def interval(i, j):
        return (1 << j) - bit(i)

    def combtree(order):
        t = order[-1]
        for i in reversed(order[:-1]):
            t = (i, t)
        return t

    P = language(combtree(range(n))) - {0}
    Q = language(combtree(range(n-1, -1, -1))) - {0}
    F = (1 << n)-1
    v = {F: 4*n*n, 1: sum(2*j+1 for j in range(2, n-1))}
    v.update({F ^ bit(j): j for j in range(1, n+1)})
    W = v[F] + n*(n+1)//2
    check(v[F]*2 > sum(v.values()) and v.keys() <= P & Q)
    D = {x: -1 for x in P-Q}
    D.update({x: 1 for x in Q-P})
    D.update({F ^ bit(j): W-n-1-3*j for j in range(2, n)})

    def up(a, m):
        return sum(w for x, w in a.items() if x & m == m)

    def target(m):
        return -m.bit_count()*up(v, m)

    R = {}
    for i in range(1, n+1):
        for j in range(i, n+1):
            m = bit(i) | bit(j)
            R[i, j] = target(m) - up(D, m)
    for i, j in R:
        x = interval(i, j)
        check(x in P & Q and x not in D)
        D[x] = R[i,j] - R.get((i-1,j),0) - R.get((i,j+1),0) + R.get((i-1,j+1),0)
    check(D.keys() == P | Q)
    for m in range(F+1):
        if m.bit_count() <= 3:
            check(up(D, m) == target(m))
    print(n, "leaves: common mass and derivative identities passed")


if __name__ == "__main__":
    prove_upper()
    small()
    for n in range(9, 16):
        comb_lower(n)
```


## Finite calibration and ambiguity

**Statistical supplement, 14 December 2026.** An output word and a trial measuring an error rate are different observations. In the three-wise model, replacing a known rate by an independent estimate can cost fewer trials than the tree itself needs output words. An exact [five-leaf example](#one-law-three-splits) also distinguishes missing calibration from a false independence assumption.

### What one pilot buys

Take the [individual-rate models](#which-individual-error-rate-is-known) above. The nonempty inputs on a rooted binary tree are clades or clades minus proper subclades. Given the entire input $X$, any three bits of $Y$ have product law with means $\beta+\lambda X_i$, where $\lambda=1-\alpha-\beta\ge\kappa>0$. A floor $\varepsilon$ applies to **each legal projected exact pair** on every indicated restriction before error. In addition to $L$ iid outputs, observe $M$ independent uncensored Bernoulli trials of either $\alpha$ or $\beta$, preselected and independent of the outputs. Neither individual probability nor their sum is otherwise supplied.

For fixed admissible $n$, $0<\kappa<1$, small $\varepsilon$ and error $0<\xi\le1/4$, the following are the simultaneous worst-case **orders for rooted recovery**, each count multiplied by $\log(1/\xi)$. Each is necessary even if the other count is unlimited.

| Pilot | Other assumptions | $L$ | $M$ |
|---|---|---:|---:|
| Deletion $\alpha$ | $n\ge5$, raw outputs, no empty input, quartet floors | $\varepsilon^{-2}$ | $\varepsilon^{-2}$ |
| Addition $\beta$ | $n\ge9$, empty allowed, four- and five-leaf floors, all nonconstant outputs retained, any fixed retention fractions for each global constant; $L$ counts retained draws | $\varepsilon^{-4}$ | $\varepsilon^{-2}$ |

In particular, addition calibration need not match the quadratic output separation in absolute accuracy. We give sufficient constants, not practical minima. The fourth-power lower bound is for rooting and permits dependence beyond triples.

#### 1. Intervals from calibration

Obtain a lower endpoint $b$ with true target probability in $[b,b+\zeta]$. For example, clip the calibration mean minus $\zeta/2$ to $[0,1-\kappa]$. Hoeffding gives failure probability at most $\xi/2$ for
$$
 M\ge 2\zeta^{-2}\log(4/\xi).
$$
For the respective output tolerance $\tau$, all empirical triple tables differ from population by at most $\tau$ in total variation with failure probability at most $\xi/2$ if
$$
 L\ge (2\tau^2)^{-1}\log\!\left(2^9\binom n3/\xi\right).
$$
Use one-sided Hoeffding on every event of every triple, including complements. The following arguments are deterministic on these two events.

For deletion calibration use $\tau=\kappa^3\varepsilon/(12n)$ and $\zeta=\tau/3$. Compute the centered pair and triple products at $b$ in place of $\alpha$. Each population moment changes by at most $3\zeta$ by telescoping factors of magnitude at most one. Each empirical moment at $b$ adds at most $\tau$, since its oscillation is at most one. Thus the input to the [polygon decoder](#known-deletion-probability) is within its allowed moment box $\kappa^3\varepsilon/(6n)$ at the true moments. The decoder's slope search includes the true $\lambda$; the proxy center need not be the true deletion probability.

#### 2. Addition calibration: preserve the leading slot

Use the notation and integer templates of the [fixed-addition result](#known-addition-probability). A template term has signed weight $a_{I,r}=\pm1$, $k=|I|\in\{2,3\}$ and $0\le r\le4-k$. A marked word is the only legal extension, on the template labels, of a legal exact pair on four or five labels. It therefore has input mass at least $\varepsilon$. The certificate gives two lists of nonnegative coefficients on the two trees' respective legal words, and selects one positive coefficient at index $j=3$ or $4$ on a marked word. We strengthen the selection rule:

* A mark at $j=4$ always suffices.
* A mark at $j=3$ is allowed only if for every $J$ of size at most two,
$$
                \sum_{I\supseteq J,\ r+|I|=4}a_{I,r}=0.                 \tag{1}
$$

The [pilot replay](#finite-calibration-replay) applies this stronger rule in the original exhaustive enumeration. In one-based order among the eleven six-label templates followed by the seven-label template, (1) holds for 2, 3, 4, 5, 8, 9, 10. The numbers of ordered classes before and after the strengthened checks are still $1503\to43$, $15\to13$, $2\to2$, $0\to0$ at sizes six through nine. Thus every ordered differing pair at $n\ge9$ admits a certificate. No numerical optimization is part of this replay.

Here is the reason for (1). At proxy slope $s=1-\alpha-b$ the expression
$$
   \sum_{r+k=4} a_{I,r}s^{3-k}\prod_{i\in I}(Y_i-b)
$$
is **independent of $b$** when $\alpha$ is held fixed. Substitute $Y_i-b=s-(1-\alpha-Y_i)$. All monomials of degree below three in the parenthesized variables vanish by (1); the terms left have no power of $s$. This is a pointwise identity, hence valid on the retained law without knowing retention. This expression and its negative are exactly the two index-four slots below.

#### 3. Affine tests with a calibration allowance

Set
$$
 \tau=\kappa^6\varepsilon^2/2048,\qquad
 \zeta=\kappa^7\varepsilon/16384,\qquad
 g=\kappa^3\varepsilon/2 .
$$
Sweep $s\in[\kappa,1-b]$. Test adjacent quartet pairs $ik,jk$ with the empirical average of
$$
 (Y_i-Y_j)(Y_k-b)(s+b-Y_l).
$$
At the true proxy slope $s=1-\alpha-b$, the last factor is exactly $1-\alpha-Y_l$. Replacing $b$ by the true $\beta$ in the middle factor costs at most $\zeta$. Sampling costs at most $2\tau$ because the score is the difference of two triple products. As in the fixed-addition decoder, use threshold $g$ to generate trees at the affine breakpoints and between them. Require value at least $2g-(2\tau+\zeta)$ for legal versus forbidden and at most $2\tau+\zeta$ for forbidden versus any. The true tree passes: the true centered expectation is $\lambda^3$ times the difference of the latent pair probabilities divided by retention. Distinct survivors at slopes $\ell,\ell+u$ must have $u\ge2g-2(2\tau+\zeta)>g$, using a differing quartet and the empirical score's slope of magnitude at most one.

Test each pair of distinct generated trees in both possible slope orders. Choose a strengthened certificate for each order. Let $\widehat M_I$ be the empirical average of $\prod_{i\in I}(Y_i-b)$. At each candidate's own $s$ use
$$
 A_j^P(s)=\sum_{r+k=j}a_{I,r}s^{3-k}\widehat M_I,\qquad
 A_j^Q(s)=-\sum_{I,r}a_{I,r}\binom{k}{j-r}s^{3-k}\widehat M_I ,
 \quad j=0,\ldots,4 ,
$$
where out-of-range binomials are zero. Require each slot to be nonnegative up to a tolerance obtained by summing its absolute multiplicities (including binomials) times
$$
                 \tau s^{3-k}+3\zeta .
$$
Omit the $3\zeta$ for **both** index-four slots if (1) holds. In the chosen marked slot additionally require a margin $s\kappa^2\varepsilon/2$ before tolerances. These tests are affine; return the unique surviving tree or abstain.

To see necessity, at true $\beta,\lambda$ the population slots are $\lambda^3$ times the corresponding expected certificate coefficients divided by retention; all constant corrections cancel at each $(k,r)$. In particular the marked slot is at least $\lambda^3\varepsilon\ge s\kappa^2\varepsilon/2$, since $s=\lambda+(\beta-b)\le2\lambda$. The calibration change in each term is at most $3\zeta$ by telescoping three factors, including the possible slope factor, or zero in the invariant slots by (1) after summing. The sampling bound follows from product oscillation.

For uniqueness multiply slot $j$ on each side by $\ell^j u^{4-j}/s^3$ at its own slope and sum. The left sides cancel exactly by the binomial theorem. Sampling tolerances contribute at most $56\tau$: each of at most 28 terms per side contributes $\tau\ell^r u^{4-r-k}\le\tau$. Let $v=u$ for an invariant template and $v=1$ otherwise. Calibration tolerances contribute at most
$$
                  28\cdot3\zeta(1/\kappa+8)v\le756\zeta v/\kappa .
$$
Indeed on the first side $j=r+k\ge2$: the factor is $\ell$ at $j=4$, $u$ at $j=3$, or $u^2/\ell$ at $j=2$. On the second side the factor is at most $u$ if $j\le3$ since $\ell,u\le s$, or at most one otherwise, and the binomials sum to at most eight. Invariant index-four slots have no calibration cost.

The selected margin contributes at least
$$
              D=\kappa^2\varepsilon\ell^3
              \frac{\min(\ell,v)}{2(\ell+u)^2}.
$$
For noninvariant templates the slot is necessarily four, so $D\ge\kappa^6\varepsilon/2$. For invariant templates with $u\ge\ell$ the same is true; with $u\le\ell$ we have $D\ge\kappa^3\varepsilon u/8$. Hence always $D\ge\kappa^6\varepsilon^2/16$ and $D\ge\kappa^6\varepsilon v/8$. The combined tolerance is at most
$$
          (56\cdot16/2048 +756\cdot8/16384)D <D ,
$$
a contradiction. Thus the correct topology is uniquely retained. No fitted slope is claimed to equal the true rate.

### Combining pilots in the common raw model

For the lower bounds use three pairs of alternatives from the preceding proofs. The table bounds the one-observation KL divergence in either direction up to factors depending only on $n,\kappa$. A zero is exact equality. The pooled pilot $p$ records only a mismatch on a fresh, hidden, independent fair reference bit, so $p=(\alpha+\beta)/2$.

| Alternatives | Raw | $\alpha$ | $\beta$ | $p$ |
|---|---:|---:|---:|---:|
| Distinct trees, same interior product channel | $\varepsilon^2$ | 0 | 0 | 0 |
| [Different splits, same slope](#known-sum-of-the-error-rates) | 0 | $\varepsilon^2$ | $\varepsilon^2$ | 0 |
| [Opposite combs, same addition](#known-addition-probability), $n\ge9$ | $\varepsilon^4$ | $\varepsilon^2$ | 0 | $\varepsilon^2$ |

In row one put $\varepsilon$ on each legal nonempty word, the remainder on a common singleton. In the other rows use the constructions above with shift a sufficiently large constant times $\varepsilon$ so all legal nonempty words meet the floor, and choose fixed interior limiting rates. The nonzero raw differences per cell have orders at most $\varepsilon,\varepsilon^2$ in rows one and three respectively. All changing laws have strictly positive limits, so use $\mathrm{KL}(P\Vert Q)\le\sum(P-Q)^2/Q$. Row two already works at five leaves. Each lower example uses no filtering.

For the separate arms take rows one and two for deletion, two and three for addition. If both testing errors are at most $\xi$, total KL is at least $\mathrm{kl}(1-\xi,\xi)\gtrsim\log(1/\xi)$ by grouping outcomes by the first topology. This proves the pilot and output lower bounds.

Now impose the common raw assumptions: $n\ge9$, no latent empty word and both floors. For fixed counts $L,A,B,D$ of independent outputs, deletion, addition and pooled trials, the minimax probability of failing to return the true rooted topology satisfies
$$
 \tfrac14 e^{-CE}\le R\le C'e^{-cE},\qquad
 E=\min\{\varepsilon^2 L,\varepsilon^2(A+B),\varepsilon^2(A+D)+\varepsilon^4 L\}.
$$
Constants depend only on $n,\kappa$. For the lower bound KL adds. For any pair with total KL $K$, affinity is at least $e^{-K/2}$ by Jensen, hence TV at most $\sqrt{1-e^{-K}}$ and maximum error at least $e^{-K}/4$.

For the upper bound put $z=E/\varepsilon^2$. The upper bound is trivial at $z=0$. Otherwise use deletion if $A\ge z/3$. Otherwise $B\ge2z/3$ and $\max(D,\varepsilon^2 L)\ge z/3$. If $D\ge z/3$, use deletion with estimate $2\widehat p-\widehat\beta$: both means within $\zeta_\alpha/6$ suffice for error $\zeta_\alpha/2$, where $\zeta_\alpha$ is the deletion interval width above. Otherwise use addition. In every case $L\ge z$, so the previous bounds and Hoeffding give the exponent. Choose the route by counts, not observed values.

### One law, three splits

On five leaves without empty inputs or filtering, the following three trees have **identical complete raw output laws** under conditional three-wise products. Every legal nonempty input has mass at least $1/600$; $\lambda\ge1/5$.

| Tree | Split on 0123 | $a=256\alpha$ | $b=256\beta$ | $256\lambda$ |
|---|---|---:|---:|---:|
| $(0,(1,(2,(3,4))))$ | 01 vs 23 | 104 | 96 | 56 |
| $(1,((0,2),(3,4)))$ | 02 vs 13 | 96 | 96 | 64 |
| $(2,(1,(0,(3,4))))$ | 03 vs 12 | 111 | 89 | 56 |

Divide the verifier's vectors by 670208 in increasing legal mask order, leaf 0 the low bit. For $u_i=(2y_i-1)[(128-a)x_i+(b-128)(1-x_i)]$, put
$$
 K(y\mid x)=\frac{\sum_{|I|\le3}128^{3-|I|}\prod_{i\in I}u_i}{32\cdot128^3}.
$$
Marginalization to a triple leaves its product law. Positivity is not automatic. The verifier checks every used conditional cell, every triple and all 32 mixed cells. The weights were found by linear feasibility and integer lattice reduction; no solver is needed to check them.

Without rates, forced equal-prior error is at least $2/3$. Knowing $b=96$ still leaves the first two explanations; knowing $256\lambda=56$ leaves the first and third. Knowing $a$ for each row identifies its rooted tree under the [deletion theorem](#known-deletion-probability). The verifier maximizes the ratio over pentagon fans and checks all 105 trees.

**Incompatible, not ambiguous, under conditional four-wise products**, even after refitting both common rates with $\lambda>0$. Let $v_y$ be the common output weights reduced as below, $V=\sum v_y$, $F=\{0,\ldots,4\}$ and $M_H(t)=\sum_y v_y\prod_{i\in H}(t+1-2y_i)$. At $t=1-2\alpha$, $|H|\le4$ implies $M_H=V(2\lambda)^{|H|}\Pr(X\cap H=\varnothing)$. Each absent global exact pair $p=ij$ therefore forces
$$
  2\lambda D_p=N_p,\qquad D_p=M_{F\setminus p},\qquad N_p=M_{F\setminus\{i\}}+M_{F\setminus\{j\}},
$$
since nonempty inputs inside $p$ can only be its singletons. At least five of the ten pairs are absent. A $2+3$ root split allows at most four within-child pairs and no crossing pair; a $1+4$ split allows at most four within the quartet and one more by removing a three-leaf clade. Each polynomial pair $(N,D)$ occurs at most twice, so at least three distinct forms are forced. For every three distinct forms $f,g,h$ the verifier checks that $N_fD_g-N_gD_f$ and $N_fD_h-N_hD_f$ have gcd $t$ over the rationals up to scale. But $\mathbb E Y_3=6385920/12255232>1/2$ and $\mathbb E Y_3\le1-\alpha$ force $t>0$. This is a population contradiction, not a zero-tolerance test on finite samples.

### Finite calibration replay

Python 3.10+, standard library. The switch certificate is standalone. The pilot certificate strengthens the [earlier exhaustive templates](#recognition-and-calibration-replay), with the same residual counts. Extract as follows, inspect, then run each file with `python3 -IBS`.

```sh
python3 -IBS - j-a-martins-1.md <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text(encoding='utf-8')
names = {'check_fixed_beta.py','check_noisy_calibration.py','check_switch.py'}
pat = r'^#### (?:Clocks and rates|Pilot) replay: (check_\w+\.py)\n\n```python\n(.*?)^```$'
a = [(k,v) for k,v in re.findall(pat,s,re.M|re.S) if k in names]
if len(a) != len(names) or {k for k,_ in a} != names:
    raise ValueError('missing or repeated certificate')
folder = Path('pilot-replay')
folder.mkdir()
for k,v in a:
    (folder/k).write_bytes(v.encode('utf-8'))
PY
```

#### Pilot replay: check_noisy_calibration.py

```python
"""Replay the robust calibration lemma. Needs sibling check_fixed_beta.py.
Run: python3 -IBS check_noisy_calibration.py   (standard library, 3.10+).
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_fixed_beta as cert


def invariant(row):
    """All coefficients of monomials of degree <3 in the leading slot vanish."""
    lead = []
    for code in row:
        mask, r = divmod(abs(code), 4)
        if mask.bit_count() + r == 4:
            lead.append((mask, 1 if code > 0 else -1))
    return all(sum(a for m, a in lead if m & J == J) == 0
               for J in range(128) if J.bit_count() < 3)


def leading_masks(n, row):
    """Masks contributing positively to j=4, with the sign of each side."""
    p, q = [], []
    for x in range(1 << n):
        score = 0
        for code in row:
            mask, r = divmod(abs(code), 4)
            if mask.bit_count()+r == 4 and x & mask == mask:
                score += 1 if code > 0 else -1
        if score > 0:
            p.append(x)
        if score < 0:
            q.append(x)
    return p,q


def replay():
    allowed = [i for i,row in enumerate(cert.SIX+cert.SEVEN, 1) if invariant(row)]
    cert.check(allowed == [2,3,4,5,8,9,10])
    print('Calibration-invariant leading slot on templates:', *allowed)
    ordinary = cert.signatures

    def robust(n, row):
        bad_p,bad_q,pos_p,pos_q = ordinary(n,row)
        if not invariant(row):
            p,q = leading_masks(n,row)
            cert.check(set(p) <= set(pos_p) and set(q) <= set(pos_q))
            pos_p,pos_q = p,q
        return bad_p,bad_q,pos_p,pos_q

    # Keep the exact same exhaustive graft, deletion and relabelling logic.
    # Only the marked-word acceptance criterion is strengthened.
    cert.signatures = robust
    try:
        cert.prove_upper()
    finally:
        cert.signatures = ordinary


if __name__ == '__main__':
    replay()
```

#### Pilot replay: check_switch.py

```python
"""One five-label population table. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, prod


def check(condition):
    if not condition:
        raise ArithmeticError("switch check failed")


def sub(h, k):
    return tuple(map(sum, combinations(
        (1 << i for i in range(h.bit_length()) if h >> i & 1), k)))


def trees(h):
    # Generate each rooted topology once by requiring the lowest leaf on the left.
    if not h & (h-1):
        yield frozenset([h])
    for s in range(1, h):
        if s & h == s and s & (h & -h):
            for x in trees(s):
                for y in trees(h ^ s):
                    yield x | y | {h}


def words(C):
    return sorted(C | {x ^ y for x in C for y in C if x != y and x & y == y})


def signature(C):
    return tuple(frozenset(x & h for x in words(C) if (x & h).bit_count() == 2)
                 for h in sub(31, 4))


# All nonempty legal masks, in increasing integer order; first label is bit 0.
DATA = [
    ((24, 28, 30), 104, 96,
     [120896,27584,1152,12288,2368,10752,18368,1216,1216,26816,18368,
      1216,1216,26816,61120,85696,32448,1216,150720,11776,56960]),
    ((5, 24, 29), 96, 96,
     [117656,43890,23954,6272,1421,41895,4165,39347,41895,4165,39347,
      48706,9947,62377,37338,9947,112406,24304,1176]),
    ((24, 25, 27), 111, 89,
     [83280,1202,12632,1503,11351,19880,1168,1281,5373,1210,1168,
      1281,5373,1210,41793,5373,100117,21815,164785,1570,186843])
]


def kernel(x, a, b):
    def cell(y):
        z = [(1 if y & i else -1)*(128-a if x & i else b-128) for i in sub(31, 1)]
        return sum(128**(3-k)*sum(map(prod, combinations(z, k))) for k in range(4))

    w = list(map(cell, range(32)))
    check(min(w) > 0 and sum(w) == 32*128**3)
    for D in sub(31, 3):
        for J in range(32):
            if J & D != J:
                continue
            expected = prod((256-a if x & i else b) if J & i else
                            (a if x & i else 256-b) for i in sub(D, 1))
            check(sum(w[y] for y in range(32) if y & D == J)*256**3
                  == sum(w)*expected)
    return w


def deletion_only(v, alpha):
    # An independent population decoder: every pentagon triangulation is a fan.
    z = {d: sum(w*prod(1-alpha-int(bool(y & i)) for i in sub(d, 1))
                for y, w in enumerate(v)) for k in (2, 3) for d in sub(31, k)}
    check(min(z[d] for d in sub(31, 2)) > 0)
    slope = max((z[i|j|k] + z[i|k|l] + z[i|l|m]) / (z[i|k] + z[i|l])
                for i, j, k, l, m in permutations(sub(31, 1)))
    sig = []
    for h in sub(31, 4):
        accepted = set()
        for p, q in permutations(sub(h, 2), 2):
            if p & q:
                k, l = p & q, h ^ (p | q)
                if slope*(z[(q^k)|l] - z[(p^k)|l]) > z[q|l] - z[p|l]:
                    accepted.add(p)
        sig.append(frozenset(accepted))
    fits = [t for t in trees(31) if signature(t) == tuple(sig)]
    check(len(fits) == 1)
    return fits[0], slope


def switch():
    rows = []
    check(len(set(trees(31))) == 105)
    for (extra, a, b, weights), split in zip(DATA, [(3,12), (5,10), (6,9)]):
        C = frozenset((31, *sub(31, 1), *extra))
        check(C in set(trees(31)))
        masks = words(C)
        check(len(masks) == len(weights) and sum(weights) == 670208)
        check(min(weights)*600 >= 670208 and 5*(256-a-b) >= 256)
        legal = signature(C)[0]
        check(sorted(x for x in legal if (15 ^ x) in legal) == list(split))
        v = [0]*32
        for x, mass in zip(masks, weights):
            for y, num in enumerate(kernel(x, a, b)):
                v[y] += mass*num
        rows.append(v)
    check(rows[0] == rows[1] == rows[2])
    v = rows[0]
    check(sum(v) == 670208*32*128**3 and all(x % 3670016 == 0 for x in v))
    check([b for _, _, b, _ in DATA] == [96, 96, 89])
    check([256-a-b for _, a, b, _ in DATA] == [56, 64, 56])
    for extra, a, b, _ in DATA:
        fit, slope = deletion_only(v, F(a, 256))
        check(fit == frozenset((31, *sub(31, 1), *extra)))
        check(slope == F(256-a-b, 256))
    print("One raw law; three splits; deletion-only recovery 3/3.")
    return tuple(z//3670016 for z in v)


# Coefficients in increasing order. Remove only trailing zeros and nonzero scalar factors.
def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a) * (1 if a[-1] > 0 else -1)
    return [x//g for x in a]


def pgcd(a, b):
    while b:
        while len(a) >= len(b):
            c = [0]*(len(a)-len(b)) + b
            a = primitive([u*b[-1]-w*a[-1] for u, w in zip(a,c)])
        a, b = b, a
    return a


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            c[j+k] += x*y
    return c


def moment(H, v):
    # M_H(t) = sum_y v_y prod_{i in H}(t + 1 - 2 y_i), t = 1-2 alpha.
    return [sum(w * sum(prod(-1 if y & i else 1 for i in J)
                         for J in combinations(H,len(H)-k))
                for y,w in enumerate(v)) for k in range(len(H)+1)]


def audit(v):
    F = frozenset([1,2,4,8,16])
    check(sum(v) == 12255232 and sum(w for y,w in enumerate(v) if y & 8) == 6385920)
    N,D = {},{}
    for i,j in combinations(sorted(F),2):
        N[i|j] = [a+b for a,b in zip(moment(F-{i}, v),moment(F-{j}, v))]
        D[i|j] = moment(F-{i,j}, v)
    # D,N agree on each orbit interchanging the last two labels.
    forms = sorted({(tuple(N[p]), tuple(D[p])) for p in N})
    check(len(forms) == 7 and max(sum((tuple(N[p]),tuple(D[p]))==f for p in N)
                                  for f in forms) == 2)
    def cross(f, g):
        return primitive([a-b for a,b in zip(mul(f[0],g[1]),mul(g[0],f[1]))])
    count = 0
    for f,g,h in combinations(forms,3):
        check(pgcd(cross(f,g), cross(f,h)) == [0,1])
        count += 1
    check(count == 35)
    print("Common-rate four-wise products excluded: 35 triple gcds equal t.")


if __name__ == "__main__":
    audit(switch())
```

## Latent-law recovery from raw triples

This mathematical supplement asks what must remain ambiguous after recovering a distribution, rather than forcing a tree. Let a latent word be a random subset of named leaves. Assume its positive-mass words are legal on some single rooted binary tree (the empty word, clades, and clade differences); the tree need not be supplied. The noise rates are known and common, with slope `lambda = 1-alpha-beta != 0`. We have exact raw marginals through degree three and assume conditional product marginals through degree three given the whole latent word. There is no lower bound on word probabilities.

**Result.** The latent word distribution is uniquely determined, even across candidate trees. There is an exact polynomial-time algorithm for rational data under this compatibility promise. Neither a unique tree nor a unique higher-order error law follows.

For disjoint positive and negative label sets, the product of `(Y_i-beta)/lambda` and `(1-alpha-Y_j)/lambda` on at most three distinct coordinates recovers the corresponding latent cell in expectation. Now write `m_H` for the inclusion probability on labels H; m_empty is one. On any four labels a legal tree forbids at least one exact two-positive pattern: the balanced quartet permits only its two cherries, and the comb `(a,(b,(c,d)))` permits just `ab,bc,bd,cd`. Indeed, restricting a clade to the leaves of an induced rooted tree gives a clade or empty; a clade difference restricts to one of the same legal forms. Hence every larger label set H also has an exact pair of probability zero (extend a forbidden quartet pair by zeros). For any pair p in H, its exact probability on H is `z_H(p) + (-1)^(|H|-2) m_H` by inclusion-exclusion, with z using only smaller inclusion moments. The common shift equals minus the minimum z. Induction therefore recovers every inclusion moment without knowing the tree, and then the whole law by inversion.

Only the four-label version of that shift is needed for an efficient algorithm. Enumerate words by extending a label prefix, discarding any prefix that displays a zero-probability exact quartet pair. Every remaining word is legal on the true restricted tree: otherwise let G be the smallest clade containing its positives. Its missing leaves within G are not a clade. Choose two missing leaves spanning their LCA and a positive i under that LCA. If this LCA is proper in G, choose j positive across the root split of G from i; if it is G, choose positives i,j across its two children. Any gain containing both positives covers G, while a loss removing both the chosen zeros also removes i. This gives a forbidden quartet in the true tree. There are only O(n^2) legal words in each prefix, by counting nested clade pairs. On the final survivors, solve the linear equations of degrees at most three for a normalized word law. The columns are independent even over signed measures: any signed kernel vector supported on the survivors has zero moments through order three and, for every H of size at least four, at least one exact-pair cell identically zero by true-tree legality. That zero fixes the common shift (no minimum is needed for signed measures). Thus all its moments vanish. Rational elimination has polynomial bit complexity.

Two small boundary controls: on four labels, the uniform law on the 12 legal balanced-tree words (empty included) fits that rooted tree and its four external rerootings; recovering the law does not distinguish them. Conversely the uniform law on the four cycle pairs `ab,bc,cd,da` has missing quartet pairs but fits no rooted tree. Successful moment inversion is not a test of the single-tree promise. Degree two can fail even with a fixed tree and nonempty words: in `(a,(b,(c,d)))`, hold b present and put equal mass on either parity class of a,c,d. All eight words containing b are legal. The two distributions have the same pair tables and different triple tables.

For comparison, fixed-support injectivity follows from the interpolation bound in [Moran–Rashtchian, MFCS 2016, Theorem 7](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.70). Here the zero-pair and prefix arguments handle an unknown support tree. The generic sparse-marginal bounds in [De–O'Donnell–Servedio, COLT 2021, Theorem 13](https://proceedings.mlr.press/v134/de21b/de21b.pdf#page=16) do not impose one-tree support. [Han–Molloy, Lemma 3](https://link.springer.com/article/10.1186/s13015-023-00248-w) establishes a distinct quartet contrast under asymmetric flips. No claim is made here about unknown error rates, retained-only marginals, real-data validity, or the complexity of the clean recognition problem.

## Pooled constant counts do not test the tree promise

In this synthetic example the nonempty latent law P is uniform on the 13 legal words of the comb (a,(b,(c,d))). For Q add the signed per-word amounts (0,-9,15,-21,30)/312 on Hamming weights 0 through 4. Q is a probability law, positive on all 15 nonempty words; no single tree can support it, since every rooted quartet forbids an exact pair.

Use the same symmetric one-third bit-error channel on both laws. In P discard unconditional masses (2,2)/312 at the all-zero and all-one *observed* words; in Q discard (1,3)/312. These are valid, possibly different constant-retention fractions, not fixed known fractions. Observed nonconstants are not discarded. Both retain 77/78. The difference of their unnormalized retained tables is 15/25272 times the four-bit parity sign, which has zero marginal sums through triples. Thus retained triples and a pooled count cannot tell the single-tree law from the non-tree mixture, even though the two rates are known.

A stronger version assumes conditional products only through triples: replace the common channel by K(x,y) = (16*2^(4-d)-(-1)^d)/1296, where d is the Hamming distance. It is positive, stochastic, and differs from the product channel by a parity term invisible through triples. Under this common channel the *entire* retained laws and pooled count coincide. Replay with exact integer numerators:

```python
w = int.bit_count
P = [24 if x and x not in (5,9) else 0 for x in range(16)]
Q = [p+(0,-9,15,-21,30)[w(x)] for x,p in enumerate(P)]
assert sum(P)==sum(Q)==312 and min(Q[1:])>0
for altered in (False,True):
    def retained(A, drop):
        out = []
        for y in range(16):
            raw = sum(v*(16*2**(4-w(x^y))-altered*(-1)**w(x^y))
                      for x,v in enumerate(A))
            assert raw >= 1296*drop.get(y,0)
            out.append(raw-1296*drop.get(y,0))
        assert sum(out)==308*1296
        return out
    diff = [q-p for p,q in zip(retained(P,{0:2,15:2}),
                               retained(Q,{0:1,15:3}))]
    assert diff == [(not altered)*240*(-1)**w(y) for y in range(16)]
```

**What to log.** Record the attempted total and retained total, plus how many discarded observations were all zero (the all-one count follows if these are the only discards). This restores raw triples: multiply the retained tables by the retained fraction and add each dropped mass to its own constant cell. With a nonzero pooled count, restoration from counts alone is guaranteed if only one discard type was possible. Restoring raw tables is not a finite-sample certificate or a test of the assumed error channel.

## When raw triples exclude a non-tree rival

Let P be a law on persistent words of one rooted binary tree T (clades, clade differences and optionally the empty word). Let Q be any Boolean law. Matching latent marginals through triples imply Q(empty)≥P(empty), with equality only if Q=P. In particular a nonempty rival forces equality without itself assuming a tree. This tests a different question from estimating within the promised model. Known common nonsingular error rates and conditional products through triples transfer exact raw recorded tables to latent tables; the pooled-count example above explains why this need not extend to retained-only tables.

**A cubic certificate.** At each cherry i,k in the current restricted tree choose l in its parent node's sibling subtree, charge x_i(1−x_k)(1−x_l), and delete i. Finish with the OR of the last two bits. The sum F is at least the nonempty indicator: the last positive is charged. On legal words it equals that indicator. After pruning, if i and another surviving leaf are positive while k is absent, any gain contains l and the loss deleting k but not i can delete only k, so l cannot also be absent.

For any illegal quartet with i,j positive and k,l absent, relabel so i,k lie in one child G of LCA(k,l), l in the other, j outside G. This follows by inspecting the balanced and comb quartet: every forbidden pair is a cross of two cherries or joins the outermost leaf of a comb to an innermost leaf. If i,k span G, prune G's children to i,k and then charge i; j survives, causing overcount. If i,k lie in the same child, fix u in G's other child; the two orders based on the pairs i,u and u,k catch u=0 and u=1 respectively. An illegal word displays a forbidden quartet: its missing leaves inside the LCA of its positives do not form a clade, so choose missing leaves spanning their LCA and a positive under it; complete the quartet with a second positive spanning the gain clade. Equal triple expectations of F give the empty-mass inequality. Equality excludes every illegal word and then the raw inversion above gives Q=P. Four-bit odd and even parity show why the empty mass matters.

**Sharp stability order.** For nonempty laws let δ be the largest error of an exact cell through triples. Each F costs at most (n−1)δ, so every forbidden quartet event under Q has probability at most 2(n−1)δ. At a cherry deletion, fix a mismatch orientation i positive and k absent. List the m outside bits in successive sibling levels toward the root. On a legal mismatch they form a prefix of ones. The interpolation vector (1−y₁,y₁−y₂,…,y_m) is one-hot for prefixes. Its distance from the true unit vector is at most four times the number of rises 0→1; each rise with this mismatch is a forbidden quartet. Comparing expectations of the mismatch-weighted interpolation costs at most 2mδ (differences of triple cells), plus 8(m−1)(n−1)δ for the residual. Copy k to reconstruct i by default and correct the two mismatch measures. Summing both orientations over deletions yields TV(P,Q)≤8n³δ.

For sharpness let root sides A,B have sizes a,b≥2 and full set F. Normalize by 2ab. P puts units on A−i and B−j, plus b−1 units on each F−i (i∈A) and a−1 on each F−j (j∈B). Q puts units on all cross-hole F−{i,j}, a−1 at A, b−1 at B, (a−1)(b−1) at F and one unit spread uniformly over positive singletons. Replacing the latter unit by an empty atom makes all triple moments identical by inclusion–exclusion; with singletons instead, the max cell error is 3/(2ab n). A candidate tree can permit at most n−1 of the cross-hole pairs (the omitted leaves are a cherry or include a singleton child of the root). Q is at least (ab−n+1)/(2ab) from every legal law. For balanced A,B the ratio is of order n³. This is a deterministic modulus, not a population survey, runtime claim or finite-sample minimax bound. The general facial criterion is prior work ([Montúfar 2013, Lemma 7](https://www.kybernetika.cz/content/2013/1/23/paper.pdf#page=7)); this is the tree-specific cubic witness.
