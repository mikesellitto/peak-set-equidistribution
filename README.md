# Part (b) of the Equidistribution Conjecture for peak sets is false

This repository gives a counterexample to part (b) of the Equidistribution Conjecture of
S. Billey, K. Burdzy and B. E. Sagan, for n = 18 and s = 4. Lean 4 checks the proof.

Part (a) of the conjecture is not refuted. The branch `family` proves one infinite family of counterexamples. See the section "An infinite family".

## The conjecture

Source: S. Billey, K. Burdzy, B. E. Sagan, "Permutations with given peak set",
Journal of Integer Sequences 16 (2013), Article 13.6.1, Conjecture 19.
The preprint is arXiv:1209.0693v1. There the same statement is Conjecture 6.1.
arXiv:1209.0693 has one version (v1, 4 September 2012). The note added in proof is only in the journal version. The journal received the paper on 3 December 2012 and the revised version on 22 May 2013.
The first sentence and the last sentence of the conjecture have small changes of wording between v1 and the journal version. Parts (a) and (b) are the same.

The paper gives these definitions.

> Let N be the nonnegative integers and, for n ∈ N, let [n] = {1, ..., n}. Consider the symmetric group S_n of all permutations π = a_1 ... a_n of [n]. Call an index i a peak of π if a_(i-1) < a_i > a_(i+1) and define the peak set of π to be P(π) = {i : i is a peak of π}.

> By way of illustration, if π = a_1 ... a_7 = 1453276 then P(π) = {3, 6} because of a_3 = 5 and a_6 = 7. [...] Also note that if π ∈ S_n then P(π) ⊆ {2, ..., n − 1}.

> [...] define P(S; n) = {π ∈ S_n : P(π) = S}. [...] So, for example, P(2; 4) = {1324, 1423, 1432, 2314, 2413, 2431, 3412, 3421}.

> [...] define a set S = {i_1 < ··· < i_s} to be n-admissible if #P(S; n) ≠ 0.

> A composition of n into k parts is a sequence of positive integers κ = (κ_1, ..., κ_k) where Σ_j κ_j = n. We also write κ = (a^(m_a), b^(m_b), ...) for the composition that starts with m_a copies of the part a, then m_b copies of the part b, and so forth. Given any set S = {i_1, ..., i_s} of [n] there is a corresponding composition κ(S) of n + 1 into s + 1 parts given by κ_j = i_j − i_(j−1) for 1 ≤ j ≤ s + 1 where we let i_0 = 0 and i_(s+1) = n + 1. This construction is bijective.

> A composition is Turán if |κ_a − κ_b| ≤ 1 for all a, b. [...] Suppose we wish to form a Turán composition of n with k parts. Apply the Division Algorithm to write n = qk + r where 0 ≤ r < k. Then the desired compositions are exactly those gotten by permuting k − r copies of the part q and r copies of the part q + 1. We will call q the quotient corresponding to the Turán composition.

The conjecture is this, in the text of the journal version.

> Conjecture 19 (Equidistribution Conjecture). If n and s are fixed positive integers, then we conjecture the following two statements.
>
> (a) If S ⊆ [n] maximizes #P(S; n) among all subsets with #S = s, then κ(S) is Turán.
>
> (b) The maximizing Turán compositions in (a) are precisely those of the form ((q + 1)^(m_1), q^(m_2), (q + 1)^(m_3)) where q is the quotient of κ(S) and as many of the multiplicities m_1 and m_3 are positive as possible. (If there is only one copy of q + 1, then one of these two multiplicities is zero and the other equals one, and if there are no copies then both multiplicities are zero.)
>
> If n is fixed and s = #S is allowed to vary, then we conjecture that the peak sets maximizing #P(S; n) over all S ⊆ [n] are the Turán compositions satisfying (b) with the maximum number of 3's.

The paper says this about the evidence.

> Note that for s = 1 this conjecture is true because of Theorem 6. It has also been verified by computer for n ≤ 13.

The journal version ends with this note.

> Note added in proof. Recently, Kasraoui [8] has proved parts (a) and (b) of the Equidistribution Conjecture.

Reference [8] is A. Kasraoui, "The most frequent peak set in a random permutation" (arXiv:1210.5869).
The section "Prior work" shows that reference [8] does not contain parts (a) and (b).

## Registration

- Palomar registered the Lean proof of the counterexample for n = 18 and s = 4 as [PALOMAR-2026-11-29-000089](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000089&version=1). The registered commit is `b68e1f5a584b6e52f03f7efeba5c9fd7bc05d953`.
- Palomar registered the Lean proof of the infinite family as [PALOMAR-2026-11-29-000132](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000132&version=1). The registered commit is `58b050d1a4d0db9ea1ec1ae8da8bf4163e63ca48`.

## The result

Let n = 18 and s = 4. Then κ(S) is a composition of 19 into 5 parts.
The Division Algorithm gives 19 = 3 · 5 + 4. Thus q = 3 and r = 4.
A Turán composition has four parts 4 and one part 3.
The compositions of the form of part (b) are these three:

- (4, 3, 4, 4, 4), with S = {4, 7, 11, 15},
- (4, 4, 3, 4, 4), with S = {4, 8, 11, 15},
- (4, 4, 4, 3, 4), with S = {4, 8, 12, 15}.

Part (b) says that these three compositions are precisely the maximizing compositions. The numbers are these:

- #P({4, 7, 11, 15}; 18) = 7682964258816,
- #P({4, 8, 12, 15}; 18) = 7682964258816,
- #P({4, 8, 11, 15}; 18) = 7650451128320.

The number 7682964258816 is the maximum of #P(S; 18) over all sets S with 4 elements.
The composition (4, 4, 3, 4, 4) has the form of part (b), and it does not maximize.
Thus part (b) is false for n = 18 and s = 4.

What fails and what does not fail:

- Part (b) fails with the reading "the set of the maximizing compositions is equal to the set of the compositions of the form". The word "precisely" gives this reading.
- The result does not depend on the phrase "as many of the multiplicities m_1 and m_3 are positive as possible". The composition (4, 4, 3, 4, 4) has m_1 = m_3 = 2. It has the form with each reading of the phrase.
- Part (a) does not fail. The two maximizing compositions (4, 3, 4, 4, 4) and (4, 4, 4, 3, 4) are Turán.
- The weaker statement "each maximizing composition has the form of part (b)" does not fail for n = 18 and s = 4.
- The last sentence of the conjecture, where s varies, is not a subject of this repository.

The reading of part (b) as an equality of sets agrees with the check of the authors.
With this reading, the program `verify.py` finds that parts (a) and (b) are true for all n ≤ 17 and all s with an admissible set.
The pair n = 18, s = 4 is the first failure.

## How the count is calculated

Let a_1 ... a_L be a sequence of L different numbers.
The rank of the last entry a_L is the number of entries that are less than a_L.
The last step is an ascent if a_(L-1) < a_L.
Fix a set S. A sequence is good if, for each index i < L, the index i is a peak of the sequence if and only if i is in S.

For a set A of L numbers, let

- U_L(j) be the number of good arrangements of A such that the last entry has rank j and the last step is an ascent,
- D_L(j) be the number of good arrangements of A such that the last entry has rank j and the last step is not an ascent.

For L = 1 we have U_1(0) = 0. We have D_1(0) = 1 if 0 is not in S, and D_1(0) = 0 if 0 is in S.
The recurrence is this, for 0 ≤ j ≤ L:

- If L is not in S, then U_(L+1)(j) = Σ_(i < j) (U_L(i) + D_L(i)) and D_(L+1)(j) = Σ_(i ≥ j) D_L(i).
- If L is in S, then U_(L+1)(j) = 0 and D_(L+1)(j) = Σ_(i ≥ j) U_L(i).

If each element of S is less than n, then #P(S; n) = Σ_j (U_n(j) + D_n(j)). If not, then #P(S; n) = 0.

Why the recurrence is correct.
Let a_1 ... a_(L+1) be an arrangement of a set A, and let x = a_(L+1).
Then a_1 ... a_L is an arrangement of the set A without x. This gives a bijection.
Let y = a_L. Let j be the rank of x in A, and let i be the rank of y in the set A without x.
Then y < x if and only if i < j.
The peaks at the indices less than L do not change when x is added.
The index L is a peak of the longer sequence if and only if the last step of the shorter sequence is an ascent and x < y.
Thus the number of arrangements depends only on the ranks, and the induction on L gives the recurrence.

The file `lean/PeakSets/Count.lean` proves this for all n and all S. The theorem is `peakCount_eq_dpCount`.

## Computed data that Lean does not check

The program `verify.py` calculated the data in this section. Lean does not check this data.

`python3 verify.py --scan 33` tested parts (a) and (b) for all n ≤ 33 and all s with an admissible set.
The file `scan-33.txt` is the output. The results are these:

- Part (a) holds in all cases.
- Part (b) fails for the 24 pairs (n, s) in the table. Part (b) holds for all other pairs.
- In each of the 24 cases, exactly two compositions maximize: the composition in the table and its reverse. These two compositions have the form of part (b).
- In each of the 24 cases, q ≥ 3 and r ≥ 4, where n + 1 = q(s + 1) + r.

| n | s | q | r | one maximizing composition | compositions of the form that do not maximize |
|---|---|---|---|---|---|
| 18 | 4 | 3 | 4 | (4, 3, 4, 4, 4) | 1 |
| 21 | 5 | 3 | 4 | (4, 3, 3, 4, 4, 4) | 1 |
| 22 | 5 | 3 | 5 | (4, 3, 4, 4, 4, 4) | 2 |
| 23 | 4 | 4 | 4 | (5, 4, 5, 5, 5) | 1 |
| 24 | 6 | 3 | 4 | (4, 3, 3, 3, 4, 4, 4) | 1 |
| 25 | 6 | 3 | 5 | (4, 3, 3, 4, 4, 4, 4) | 2 |
| 26 | 6 | 3 | 6 | (4, 3, 4, 4, 4, 4, 4) | 3 |
| 27 | 5 | 4 | 4 | (5, 4, 4, 5, 5, 5) | 1 |
| 27 | 7 | 3 | 4 | (4, 3, 3, 3, 3, 4, 4, 4) | 1 |
| 28 | 4 | 5 | 4 | (6, 5, 6, 6, 6) | 1 |
| 28 | 5 | 4 | 5 | (5, 4, 5, 5, 5, 5) | 2 |
| 28 | 7 | 3 | 5 | (4, 3, 3, 3, 4, 4, 4, 4) | 2 |
| 29 | 7 | 3 | 6 | (4, 3, 3, 4, 4, 4, 4, 4) | 3 |
| 30 | 7 | 3 | 7 | (4, 3, 4, 4, 4, 4, 4, 4) | 4 |
| 30 | 8 | 3 | 4 | (4, 3, 3, 3, 3, 3, 4, 4, 4) | 1 |
| 31 | 6 | 4 | 4 | (5, 4, 4, 4, 5, 5, 5) | 1 |
| 31 | 8 | 3 | 5 | (4, 3, 3, 3, 3, 4, 4, 4, 4) | 2 |
| 32 | 6 | 4 | 5 | (5, 4, 4, 5, 5, 5, 5) | 2 |
| 32 | 8 | 3 | 6 | (4, 3, 3, 3, 4, 4, 4, 4, 4) | 3 |
| 33 | 4 | 6 | 4 | (7, 6, 7, 7, 7) | 1 |
| 33 | 5 | 5 | 4 | (6, 5, 5, 6, 6, 6) | 1 |
| 33 | 6 | 4 | 6 | (5, 4, 5, 5, 5, 5, 5) | 3 |
| 33 | 8 | 3 | 7 | (4, 3, 3, 4, 4, 4, 4, 4, 4) | 4 |
| 33 | 9 | 3 | 4 | (4, 3, 3, 3, 3, 3, 3, 4, 4, 4) | 1 |

## What Lean proves

The definitions are in `lean/Challenge.lean` and, with the same text, in `lean/PeakSets/Defs.lean`.

```lean
def IsPeak {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ a b c : Fin n, (a : ℕ) + 1 = b ∧ (b : ℕ) + 1 = c ∧ (b : ℕ) + 1 = i ∧ π a < π b ∧ π c < π b

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : Decidable (IsPeak π i) := by
  unfold IsPeak
  infer_instance

def peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range n).filter fun i => IsPeak π i

def peakCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => peakSet π = S).card

def bounds (S : Finset ℕ) (n : ℕ) : List ℕ :=
  0 :: (S.sort (· ≤ ·) ++ [n + 1])

def kappa (S : Finset ℕ) (n : ℕ) : List ℕ :=
  List.zipWith (fun a b => b - a) (bounds S n) (bounds S n).tail

def IsTuran (κ : List ℕ) : Prop :=
  ∀ a ∈ κ, ∀ b ∈ κ, a ≤ b + 1

def IsConjecturedForm (q : ℕ) (κ : List ℕ) : Prop :=
  ∃ m₁ m₂ m₃ : ℕ,
    κ = List.replicate m₁ (q + 1) ++ List.replicate m₂ q ++ List.replicate m₃ (q + 1) ∧
    (2 ≤ m₁ + m₃ → 0 < m₁ ∧ 0 < m₃)

def IsMaximizer (S : Finset ℕ) (n : ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧
    ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 n → T.card = S.card → peakCount T n ≤ peakCount S n

def EquidistributionB (n s : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → S.card = s →
    (IsMaximizer S n ∧ IsTuran (kappa S n) ↔ IsConjecturedForm ((n + 1) / (s + 1)) (kappa S n))

def EquidistributionConjectureB : Prop :=
  ∀ n s : ℕ, 0 < n → 0 < s → EquidistributionB n s

def paperExample : Equiv.Perm (Fin 7) where
  toFun := ![0, 3, 4, 2, 1, 6, 5]
  invFun := ![0, 4, 3, 1, 2, 6, 5]
  left_inv := by decide
  right_inv := by decide
```

The theorems are these.

```lean
theorem mem_peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : i ∈ peakSet π ↔ IsPeak π i

theorem peakSet_paperExample : peakSet paperExample = {3, 6}

theorem peakCount_two_four : peakCount {2} 4 = 8

theorem peakCount_three_five : peakCount {3} 5 = 40

theorem peakCount_empty_six : peakCount ∅ 6 = 32

theorem peakCount_4_7_11_15 : peakCount {4, 7, 11, 15} 18 = 7682964258816

theorem peakCount_4_8_12_15 : peakCount {4, 8, 12, 15} 18 = 7682964258816

theorem peakCount_4_8_11_15 : peakCount {4, 8, 11, 15} 18 = 7650451128320

theorem peakCount_le_of_card_eq_four (S : Finset ℕ) (hS : S.card = 4) :
    peakCount S 18 ≤ 7682964258816

theorem kappa_4_8_11_15 : kappa {4, 8, 11, 15} 18 = [4, 4, 3, 4, 4]

theorem kappa_4_7_11_15 : kappa {4, 7, 11, 15} 18 = [4, 3, 4, 4, 4]

theorem isConjecturedForm_4_4_3_4_4 : IsConjecturedForm 3 [4, 4, 3, 4, 4]

theorem isMaximizer_4_7_11_15 : IsMaximizer {4, 7, 11, 15} 18

theorem not_isMaximizer_4_8_11_15 : ¬ IsMaximizer {4, 8, 11, 15} 18

theorem equidistributionB_18_4_false : ¬ EquidistributionB 18 4

theorem equidistributionConjectureB_false : ¬ EquidistributionConjectureB
```

Notes on the statements.

- A permutation is an `Equiv.Perm (Fin n)`. The values are 0, ..., n − 1. The paper uses the values 1, ..., n. The order is the same.
- The index `i` in `IsPeak` counts from 1, as in the paper. The elements `a`, `b`, `c` of `Fin n` are the positions i − 1, i, i + 1 of the paper.
- `IsConjecturedForm` reads the phrase "as many of the multiplicities m_1 and m_3 are positive as possible" as follows. If m_1 + m_3 ≥ 2, then m_1 > 0 and m_3 > 0.
- `EquidistributionB n s` reads the word "precisely" as an equality of two sets of compositions. The map from S to κ(S) is a bijection. Thus the statement is: for each S ⊆ [n] with s elements, S maximizes and κ(S) is Turán if and only if κ(S) has the form.
- `peakCount_le_of_card_eq_four` has no condition S ⊆ [18]. A set with an element outside {2, ..., 17} has the count 0.
- `peakSet_paperExample`, `peakCount_two_four`, `peakCount_three_five` and `peakCount_empty_six` compare the definitions with examples and theorems of the paper.
- The proofs of the numbers use the theorem `peakCount_eq_dpCount` and a calculation by the Lean kernel (`decide +kernel`). They do not use `native_decide`.
- The proof of the maximum (`lean/PeakSets/Maximum.lean`) uses a binary tree of the states of the recurrence. A branch of the tree is a sequence of answers to the question "is L in S?" for L = 1, ..., 17.
- All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. See `lean/AXIOMS.txt`.

A note on `EquidistributionConjectureB`: it contains pairs (n, s) for which no set with s elements is admissible, for example n = 3 and s = 2. For these pairs each count is 0, each set maximizes, and the statement is false for a trivial reason. The result of the first part of this repository is `equidistributionB_18_4_false`. For n = 18 and s = 4 the maximum is positive.

## How to build

Lean `v4.36.0` and Mathlib `v4.36.0`.

```
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

The build of `PeakSets/Maximum.lean` used approximately 4.5 GB of memory on our machine.

`lean/tools/gen.py` writes `Challenge.lean` and `PeakSets/Defs.lean` from one text. It also checks that each theorem statement of `Challenge.lean` occurs word for word in a proof file.

`python3 verify.py` calculates the three numbers and the maximum with two methods. It uses only the standard library.
The first method is the recursion from the proof of Theorem 1 of the paper. The Lean proof does not use this method.
The second method is the recurrence of this README.
For n ≤ 8 the program also compares the two methods with a count of all permutations.

## Not verified

- Lean does not check the data in the section "Computed data that Lean does not check".
- Lean does not prove part (a) for n = 18 and s = 4. Only `verify.py` tested part (a).
- Lean does not prove that {4, 7, 11, 15} and {4, 8, 12, 15} are the only maximizing sets. Lean proves that they maximize.
- Only one infinite family of counterexamples is proved (the branch `family`). The table shows a larger pattern. The larger pattern is not proved.
- The Lean definitions are a translation of the text of the paper. A person must read them to accept the translation.
- The comparator tool did not run on our computer. It ran in the workflow `.github/workflows/palomar-preflight.yml` on GitHub and in the check of the Palomar registry.
- `lean/formalization.yaml` was not tested against its schema.
- The authors of the paper and the author of reference [8] did not confirm the counterexample. Nobody contacted them.
- No person checked the Lean proofs line by line. AI agents wrote them. See `lean/formalization.yaml`.

## Prior work

As far as we know, the counterexample is new. We found no earlier statement that part (b) is false for a fixed s.

**The published record says the opposite.** The note added in proof of the journal version says that Kasraoui proved parts (a) and (b).
We read the arXiv version of the paper of Kasraoui (arXiv:1210.5869). Its abstract says:

> We prove a recent conjecture due to Billey, Burdzy and Sagan, which determines the sets that maximize P(S; n), where S ranges over all subsets of {1, 2, ..., n}.

Its Theorem 1.1 gives the compositions that are maximal among all compositions of the same size.
This is the last sentence of Conjecture 19, where s varies.
The paper does not state parts (a) and (b). It does not contain the word "Turán". It contains no theorem for a fixed number of peaks.
Thus the counterexample does not contradict a theorem of that paper.
Kasraoui defines a maximal composition as a composition with the largest number of permutations among all compositions of the same size. The number of parts is not fixed.
The counterexample agrees with Theorem 1.1 and Theorem 1.2 of that paper. For n = 18 the maximum over all sets S is 18!/405 = 15808330137600. The sets with this value have 5 elements. Their compositions are (3, 3, 3, 3, 3, 4) and (4, 3, 3, 3, 3, 3). The maximum over the sets with 4 elements is 7682964258816.
arXiv:1210.5869 has one version (v1, 22 October 2012). We found no journal version of that paper. We searched the arXiv listing, Crossref and OpenAlex on 2026-11-29.

One later paper describes the result of Kasraoui as a result for a fixed number of peaks. Davis, Nelson, Petersen and Tenner, "The pinnacle set of a permutation" (arXiv:1704.05494), say:

> Kasraoui [14] verified their related conjecture about which peak sets of a given cardinality maximize the number of permutations in S_n for a given n.

A second later paper is more exact. Diaz-Lopez, Harris, Insko and Perez-Lavin, "Peak sets of classical Coxeter groups" (arXiv:1505.04479), say:

> Kasraoui proved one of their open conjectures and identified the most probable peak set for a random permutation.

These searches ran on 2026-11-29.

- GitHub code search for "1209.0693". The results are a metadata file of arXiv, a copy of OEIS entry A000431 and files that are not related.
- GitHub code search for `"peak set" Turán composition`, `"peak set" "Turan composition"`, `"Equidistribution Conjecture" peak`, `"Permutations with given peak set"` and "7682964258816". No relevant result.
- GitHub search of pull requests, repositories and issues for "peak set equidistribution", "Billey Burdzy Sagan" and "peak set permutations". No result.
- Pull requests of `lefttosolve2/open-math-agents` for "1209.0693" and "Billey Burdzy Sagan". No result. The search for "peak set" gave 11 pull requests. Their titles are not related to peak sets.
- GitHub code search in `lefttosolve2/open-math-agents` for "peak set" and "Billey". No result.
- A local list of the files of open-math-agents and a local list of the files of a second proof project. No file name contains 1209.0693, 1210.5869, Billey or Kasraoui. The file names with "Burdzy", "Sagan" or "peak" are about other problems.
- The full Palomar registry (1594 entries). No entry mentions 1209.0693, Billey, Burdzy, Sagan or Kasraoui. Four entries contain the word "peak" with a different meaning.
- GitLab project search for "peak set" (47 projects, not related), "peak-set-equidistribution", "billey burdzy sagan", "peak polynomial" and "equidistribution conjecture" (no result).
- arXiv API search: `all:"peak set" AND all:Turán` (0 results), `all:"equidistribution conjecture" AND all:peak` (0), `all:"most frequent peak set"` (1, the paper of Kasraoui), `all:"peak set" AND all:maximiz*` (0), `abs:"peak set" AND abs:conjecture` (10 results, none about this conjecture by its title).
- Web search for "peak set" with "Turán composition", for "equidistribution conjecture" with "peak set" and "counterexample", and for the numbers 7682964258816 and 7650451128320. No relevant result. OEIS search for the two numbers. No result.
- Semantic Scholar list of the works that cite arXiv:1209.0693 (61 entries). OpenAlex list of the citing works (30 entries).
- Full text search for "equidistribut", "Turán", "maximiz", "most frequent", "Conjecture 19", "Conjecture 6.1", "evenly spaced" and "Kasraoui" in these citing papers: arXiv:1210.5869, 1410.8506, 1704.05494, 1505.04479, 2407.12719, 1308.6621, 1710.11033, 1708.08493, 1606.08025, 2011.14360, 1910.12818, 2306.15809, 1605.01708, 1806.05353, 1912.04933, 2508.15120, 1806.00689, 2402.10443, 2610.38237, 1902.00978, 1910.14631, 2001.07325, 2105.10388, 2301.02628, 2305.00148, 2406.19562, 2510.03580, 2001.08417, 2001.08185. No paper states that part (b) is false. No paper has a result on part (a) or part (b) for a fixed s. The papers that mention the conjecture cite the result of Kasraoui.

Limits of the searches.

- An AI agent did the searches of the literature. A second agent read the papers. We did not read each paper in full.
- These citing works were not read: "Reflected Newton Transforms and Concavity of Peak-polynomial Coefficients" (SSRN, 2026), "Factoring peak polynomials" (2015), "Descent Polynomials, Peak Polynomials and an Involution on Permutations" (2019), and the journal versions of the papers above.
- Google Scholar was not searched directly.
- Of the 10 results of the last arXiv query, only five were searched in full text.

## An infinite family

The branch `family` proves that part (b) is false for infinitely many pairs (n, s).
Let m ≥ 1, n = 3m + 15 and s = m + 3. The quotient is q = 3.

- The set `badSet m` has the composition (4, 4, 3^m, 4, 4). This composition has the form of part (b) with m₁ = 2, m₂ = m and m₃ = 2.
- The set `goodSet m` has the composition (4, 3^m, 4, 4, 4).
- `peakCount_ratio`: 89559 · #P(badSet m; n) = 89180 · #P(goodSet m; n) for each m ≥ 1.
- `peakCount_badSet_lt`: #P(badSet m; n) < #P(goodSet m; n) for each m ≥ 1.
- `not_isMaximizer_badSet`: the set `badSet m` does not maximize.
- `equidistributionB_family_false`: `¬ EquidistributionB (3 * m + 15) (m + 3)` for each m ≥ 1.
- `equidistributionB_false_infinite`: for each N there is a pair (n, s) with n ≥ N for which part (b) is false.

The case m = 1 is n = 18 and s = 4. Then `badSet 1 = {4, 8, 11, 15}` and `goodSet 1 = {4, 7, 11, 15}`. This is the case of the branch `main`.

The theorems do not say that `goodSet m` maximizes. The theorems do not refute part (a).

Limits of the family.

- Lean proves only this family. In this family the quotient is q = 3 and the remainder is r = 4, where n + 1 = q (s + 1) + r.
- A proof on paper says that part (b) is false for each pair with q = 3 and r ≥ 4. Lean does not check this proof.
- One program calculated all pairs (n, s) with n ≤ 120. In these calculations part (b) is false exactly if q ≥ 3 and r ≥ 4. A second program agrees for n ≤ 30. Lean does not check these calculations. No proof exists for q ≥ 4.

Prior work for the family.

- A. Kasraoui, "The most frequent peak set in a random permutation" (arXiv:1210.5869), has the separation property of a part equal to 3 (Lemma 5.1). Proposition 5.5 of that paper gives a product formula for the number of permutations of a composition with a block of parts equal to 3 in the middle. The relation 89559 · #P(badSet m; n) = 89180 · #P(goodSet m; n) follows from that formula in one step.
- That paper does not compare these two compositions. It does not say that part (b) is false for a fixed number of peaks.
- The new parts here are the statement that part (b) is false for infinitely many pairs (n, s), and the Lean proof. The Lean proof does not use the formula of Kasraoui. It proves the separation lemma for the dynamic program.
- On 2026-11-29 we read the titles of the 61 works that cite the paper of Billey, Burdzy and Sagan and of the 13 works that cite the paper of Kasraoui on Semantic Scholar. No title is about a fixed number of peaks. We searched GitHub code for both arXiv numbers. We found nothing relevant.

How the proof works.

1. The separation lemma (`state_sep` in `lean/PeakSets/Separation.lean`). Let p and p + 3 be consecutive peaks. Then the state of the dynamic program at the index p + 3 is a multiple of a fixed state. The factor is the number of sequences of length p + 1 whose peaks agree with S. The proof is a calculation with the dynamic program `dpCount`. The proof does not construct a bijection. Lemma 5.1 of Kasraoui (arXiv:1210.5869) gives an equivalent statement for permutations.
2. The theorem `state_chain` applies the separation lemma to m consecutive parts equal to 3. Each part gives a factor `tau L`, where 3 · `tau (L + 1)` = L (L + 1) (L + 2).
3. The theorem `peakCount_reverse` says that a set and its reverse have the same number of permutations. The proof is the bijection π ↦ π ∘ rev on permutations.
4. The steps after the last part equal to 3 give a factor that depends on m. Two more families of sets give this factor: the compositions (2, 3^j, 4, 4) and (3^j, 4). For each family, the separation lemma applies to the set and to the reverse of the set. The reverse has a last part equal to 2 or 3, and then the factor is known.
5. The Lean kernel calculates four constants: 2, 24, 12544 and 37362688. These are the numbers of permutations for the compositions (2, 2), (4, 2), (4, 4, 2) and (4, 4, 4, 2).
6. The theorem `prod_identity` compares the two products. The proof is an induction on m. The step uses the identity (3m + 18) · `tau (3m + 20)` = (3m + 21) · `tau (3m + 19)`.

Files of the branch `family`.

- `lean/ChallengeFamily.lean`: the statements. The script `lean/tools/gen_family.py` writes this file from the proof files.
- `lean/PeakSets/Separation.lean` and `lean/PeakSets/Family.lean`: the proofs. `lean/PeakSetsFamily.lean` is the root module.
- `lean/comparator-family.json`: the configuration for the comparator tool. The comparator tool did not run on this machine.
- `lean/AuditFamily.lean` and `lean/AXIOMS-family.txt`: the axioms. Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

The branch `family` does not change the files of the registered result.
