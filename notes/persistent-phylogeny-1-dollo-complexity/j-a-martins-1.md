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

---

## Critical complete 1-Dollo matrices through six rows

**Supplementary finite result, 13 December 2026.** This note extends the five-row check in [PR 537](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/537). It also gives an elementary characterization for at most three columns, with **arbitrarily many rows**. It is not a priority claim for the recognition problem or a verified Turing-machine proof. All arrays are abstract Boolean matrices.

### 1. Statement

Use the proposed [PR 69](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/69) convention. A nonempty rectangular list of Boolean rows is feasible if some finite rooted tree with zero root has those leaf states, gaining each coordinate exactly once and losing it at most once in total. Unchanged edges and simultaneous changes of different coordinates are allowed. A matrix is **critical** if infeasible but feasible after deleting any one row or any one column.

A column is its positive support. A rooted tree's clades are its descendant leaf sets. A nonempty support is feasible on this tree if it is a clade, or a clade minus one proper subclade; the two boundaries are precisely the gain and optional loss. Different columns can share boundaries. This characterization and unrestricted recognition are discussed in [PR 340](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/340), [PR 481](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/481) and [the December 2026 preprint](https://hexagonmath.org/pdf/2612.01566v1). For a required empty column insert an extra vertex above the clade tree and below a zero root, gaining the empty columns there and immediately losing them on entry to the clade tree. A root stem also permits full-support gains. Branches may be resolved into binary forks without removing any clade. Projecting each clade onto any nonempty row subset preserves feasibility, since intersection commutes with set difference; newly empty columns use the same stem construction.

Repeated columns and repeated rows are never required for a critical obstruction: a repeated column can reuse its cover and a repeated row an unchanged sibling. Empty, singleton, full and co-singleton supports are always coverable and thus absent from a critical obstruction. There are no critical matrices below four rows. Count unordered families of **distinct** column supports, with row labels either fixed or identified up to permutation. Do **not** quotient by complementing columns, because the root is fixed.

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
