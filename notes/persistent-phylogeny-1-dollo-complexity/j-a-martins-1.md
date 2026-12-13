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

Supplement to the row-splitting note. This is a finite combinatorial computation, not a claim that such matrices exhaust obstructions of arbitrary size.

For nonempty rectangular instances, call a NO matrix **critical** if deleting any single column or any single row yields YES. A critical matrix with at least two rows has no duplicated rows or columns and no empty, singleton, full or co-singleton supports: those rows or columns could otherwise be deleted without removing infeasibility. Work with unordered sets of column supports. Row relabellings are identified, but **not** complements of columns, because the all-zero root is fixed.

The exhaustive binary-tree computation finds:

| Rows | Labelled critical families | Up to permutations of rows | By number of columns |
|---|---:|---:|---|
| 4 | 3 | 1 | one with 4 |
| 5 | 1,919 | 26 | four with 4; twenty-two with 5 |

Every input of at most five rows, with at least one row and a valid shape, is NO precisely if it contains a row-and-column restriction equivalent to one of these 27 representatives. Indeed, repeatedly remove a row or column while preserving infeasibility, which must terminate at a critical restriction. No such restriction has fewer than four rows: all supports would be trivial. Conversely, feasibility is hereditary on nonempty row and arbitrary column restrictions. The list supplies sufficient rejection tests for larger matrices, but makes no completeness claim there.

**Replay.** Run `python3 obstruction_check.py` in the same folder as `verify.py`. The output is recorded in `obstruction_data.txt`: a string such as 235 denotes a column positive exactly on rows 2, 3 and 5. The first number in each line is the number of row-labelled families in that orbit. The row-minimal and column-minimal counts in the output, unlike the simultaneous critical count, refer to the reduced universe of nontrivial supports only.

For each family, a bit records whether any enumerated binary tree covers all its supports. Parallel bit operations test whether all single-row deletions and all single-column deletions are feasible while the original is not. The latter uses a shift by 2ⁱ places in the truth vector when support i is present. For each survivor the lexicographically least list of sorted support masks over all row permutations is its canonical key. For each representative the program checks the orbit size, the scalar row-deletion test, every single deletion, and failure of every proper nonsingleton seed. No tree enumeration is needed by the scalar test.


Save the original verifier above as `verify.py` and the following block as `obstruction_check.py` in the same directory. Run `python3 obstruction_check.py` (assertions enabled, not Python isolated mode so it can import the adjacent file).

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
