#!/usr/bin/env python3
"""Check the counterexample to part (b) of the Equidistribution Conjecture for peak sets.

Source of the conjecture: S. Billey, K. Burdzy, B. E. Sagan, "Permutations with given peak set",
J. Integer Sequences 16 (2013), Article 13.6.1, Conjecture 19 (arXiv:1209.0693, Conjecture 6.1).

Standard library only. All numbers are exact integers.
Usage: python3 verify.py            (the checks for n = 18, approximately one minute)
       python3 verify.py --scan N   (also test parts (a) and (b) for all n <= N and all s)

The script calculates #P(S; n) with three methods.

1. brute(n): the script makes each permutation of length n and its peak set. Used for n <= 8.
2. paper(S, n): the recursion from the proof of Theorem 1 of the paper,
   #P(S; n) = C(n, m-1) * #P(S1; m-1) * 2^(n-m) - #P(S1; n) - #P(S2; n),
   with m = max S, S1 = S - {m}, S2 = S1 + {m-1}. The Lean proof does not use this recursion.
3. dp(S, n): the recurrence on the rank of the last entry. The Lean proof uses this recurrence.
"""
import sys
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


def peak_set(p):
    """The peak set of p. The indices count from 1, as in the paper."""
    return frozenset(i + 1 for i in range(1, len(p) - 1) if p[i - 1] < p[i] > p[i + 1])


def brute(n):
    """A dictionary: peak set -> number of permutations of length n with this peak set."""
    count = {}
    for p in permutations(range(n)):
        s = peak_set(p)
        count[s] = count.get(s, 0) + 1
    return count


@lru_cache(maxsize=None)
def paper(S, n):
    """#P(S; n) by the recursion of the paper. S is a frozenset of positive integers."""
    if not S:
        return 2 ** (n - 1) if n >= 1 else 1
    m = max(S)
    if m >= n or min(S) < 2 or any(i + 1 in S for i in S):
        return 0  # S is not n-admissible
    S1 = S - {m}
    S2 = S1 | {m - 1}
    return comb(n, m - 1) * paper(S1, m - 1) * 2 ** (n - m) - paper(S1, n) - paper(S2, n)


def step(flag, U, D):
    """One step of the recurrence. The length grows from L to L + 1. flag: the index L is in S."""
    L = len(U)
    W = U if flag else D
    new_D = [0] * (L + 1)
    for j in range(L - 1, -1, -1):
        new_D[j] = new_D[j + 1] + W[j]
    new_U = [0] * (L + 1)
    if not flag:
        for j in range(L):
            new_U[j + 1] = new_U[j] + U[j] + D[j]
    return new_U, new_D


def dp(S, n):
    """#P(S; n) by the recurrence on the rank of the last entry."""
    if n == 0:
        return 0 if S else 1
    if any(i < 1 or i >= n for i in S):
        return 0
    U, D = [0], [1]
    for L in range(1, n):
        U, D = step(L in S, U, D)
    return sum(U) + sum(D)


def kappa(S, n):
    """The composition of n + 1 that corresponds to the set S."""
    b = [0] + sorted(S) + [n + 1]
    return tuple(b[i + 1] - b[i] for i in range(len(b) - 1))


def is_turan(k):
    return max(k) - min(k) <= 1


def has_form(k, q):
    """k = ((q+1)^m1, q^m2, (q+1)^m3), and as many of m1, m3 are positive as possible."""
    n = len(k)
    for m1 in range(n + 1):
        for m3 in range(n + 1 - m1):
            m2 = n - m1 - m3
            if k == (q + 1,) * m1 + (q,) * m2 + (q + 1,) * m3 and (m1 + m3 < 2 or (m1 > 0 and m3 > 0)):
                return True
    return False


def all_counts(n):
    """A dictionary s -> list of (S, #P(S; n)) for all n-admissible sets S with s elements.
    The search shares the states of the recurrence between the sets with a common start."""
    out = {}
    stack = [(1, (), [0], [1])]
    while stack:
        L, S, U, D = stack.pop()
        if L == n:
            out.setdefault(len(S), []).append((S, sum(U) + sum(D)))
            continue
        nU, nD = step(False, U, D)
        stack.append((L + 1, S, nU, nD))
        if L >= 2 and (not S or S[-1] != L - 1):
            nU, nD = step(True, U, D)
            stack.append((L + 1, S + (L,), nU, nD))
    return out


def scan(n):
    """Test parts (a) and (b) for the length n and all s with an admissible set.
    Returns a list of (s, part (a) holds, part (b) holds, maximum, maximizing compositions,
    compositions of the form that do not maximize)."""
    rows = []
    for s, items in sorted(all_counts(n).items()):
        if s == 0:
            continue
        best = max(v for _, v in items)
        q = (n + 1) // (s + 1)
        maximizers = sorted(kappa(S, n) for S, v in items if v == best)
        part_a = all(is_turan(k) for k in maximizers)
        value = {kappa(S, n): v for S, v in items}
        form = sorted(k for k in compositions_of_form(n + 1, s + 1, q))
        part_b = sorted(k for k in maximizers if is_turan(k)) == form
        losers = [k for k in form if value.get(k, 0) != best]
        rows.append((s, part_a, part_b, best, maximizers, losers))
    return rows


def compositions_of_form(total, parts, q):
    """All compositions of `total` into `parts` parts that have the form of part (b)."""
    r = total - q * parts
    out = []
    for m1 in range(r + 1):
        k = (q + 1,) * m1 + (q,) * (parts - r) + (q + 1,) * (r - m1)
        if 0 <= r <= parts and has_form(k, q) and sum(k) == total and len(k) == parts:
            out.append(k)
    return sorted(set(out))


def main():
    # 1. The three methods agree for n <= 8 and all subsets S of {0, ..., n + 1}.
    for n in range(1, 9):
        b = brute(n)
        for size in range(n + 3):
            for S in combinations(range(n + 2), size):
                S = frozenset(S)
                v = b.get(S, 0)
                assert dp(S, n) == v, (S, n)
                if 0 not in S:
                    assert paper(S, n) == v, (S, n)
    print("n <= 8: brute force, the recursion of the paper and the recurrence agree for all S")

    # 2. Examples of the paper.
    assert peak_set((1, 4, 5, 3, 2, 7, 6)) == {3, 6}
    assert brute(4)[frozenset({2})] == 8
    assert dp(frozenset({3}), 5) == 40 and dp(frozenset(), 6) == 32
    for n in range(3, 16):
        for m in range(2, n):
            assert dp(frozenset({m}), n) == (comb(n - 1, m - 1) - 1) * 2 ** (n - 2)
    print("examples of the paper: P(1453276) = {3, 6}, #P(2; 4) = 8, Theorem 6 for n <= 15")

    # 3. The three values for n = 18.
    n = 18
    expected = {(4, 7, 11, 15): 7682964258816, (4, 8, 12, 15): 7682964258816,
                (4, 8, 11, 15): 7650451128320}
    for S, v in expected.items():
        assert dp(frozenset(S), n) == v and paper(frozenset(S), n) == v
        print(f"#P({list(S)}; 18) = {v}, kappa = {kappa(S, n)}")

    # 4. The maximum over all sets with 4 elements, with two methods.
    values = {S: dp(frozenset(S), n) for S in combinations(range(1, n + 1), 4)}
    assert all(paper(frozenset(S), n) == v for S, v in values.items())
    best = max(values.values())
    maximizers = sorted(S for S, v in values.items() if v == best)
    assert best == 7682964258816 and maximizers == [(4, 7, 11, 15), (4, 8, 12, 15)]
    print(f"maximum over the {len(values)} subsets of [18] with 4 elements: {best}")
    print(f"maximizing sets: {maximizers}")
    assert all(is_turan(kappa(S, n)) for S in maximizers)
    q = (n + 1) // 5
    form = compositions_of_form(n + 1, 5, q)
    assert form == [(4, 3, 4, 4, 4), (4, 4, 3, 4, 4), (4, 4, 4, 3, 4)]
    print(f"compositions of the form of part (b): {form}")
    print("part (a) holds for n = 18, s = 4. Part (b) fails: (4, 4, 3, 4, 4) does not maximize.")

    # 5. Optional scan.
    if "--scan" in sys.argv:
        top = int(sys.argv[sys.argv.index("--scan") + 1])
        for n in range(1, top + 1):
            for s, part_a, part_b, best, maximizers, losers in scan(n):
                if not part_a or not part_b:
                    print(f"n = {n}, s = {s}: part (a) {'holds' if part_a else 'FAILS'}, "
                          f"part (b) {'holds' if part_b else 'FAILS'}, maximizers {maximizers}, "
                          f"of the form but not maximizers {losers}", flush=True)
            print(f"scan: n = {n} done", flush=True)
    print("OK")


if __name__ == "__main__":
    main()
