#!/usr/bin/env python3
"""Make Challenge.lean and PeakSets/Defs.lean.
The definitions are written one time here. Thus Challenge.lean and Defs.lean have the same text.
The script also checks that each theorem statement occurs word for word in the proof files.
Usage: python3 tools/gen.py   (run in the directory lean/)"""
import pathlib
here = pathlib.Path(__file__).resolve().parent.parent

HEAD = r'''/-!
# Part (b) of the Equidistribution Conjecture for peak sets is false

Source: S. Billey, K. Burdzy, B. E. Sagan, "Permutations with given peak set",
Journal of Integer Sequences 16 (2013), Article 13.6.1, Conjecture 19.
The preprint is arXiv:1209.0693v1. There the same statement is Conjecture 6.1.

The paper gives these definitions (Section 1 and Section 6).

> Let ℕ be the nonnegative integers and, for n ∈ ℕ, let [n] = {1, …, n}. Consider the symmetric
> group 𝔖ₙ of all permutations π = a₁ … aₙ of [n]. Call an index i a peak of π if
> a_{i−1} < a_i > a_{i+1} and define the peak set of π to be P(π) = {i : i is a peak of π}.

> By way of illustration, if π = a₁ … a₇ = 1453276 then P(π) = {3, 6} because of a₃ = 5 and
> a₆ = 7. […] Also note that if π ∈ 𝔖ₙ then P(π) ⊆ {2, …, n − 1}.

> […] define P(S; n) = {π ∈ 𝔖ₙ : P(π) = S}. […] So, for example,
> P(2; 4) = {1324, 1423, 1432, 2314, 2413, 2431, 3412, 3421}.

> […] define a set S = {i₁ < ⋯ < i_s} to be n-admissible if #P(S; n) ≠ 0.

> A composition of n into k parts is a sequence of positive integers κ = (κ₁, …, κ_k) where
> ∑ⱼ κⱼ = n. We also write κ = (a^{m_a}, b^{m_b}, …) for the composition that starts with m_a
> copies of the part a, then m_b copies of the part b, and so forth. Given any set
> S = {i₁, …, i_s} of [n] there is a corresponding composition κ(S) of n + 1 into s + 1 parts
> given by κⱼ = iⱼ − i_{j−1} for 1 ≤ j ≤ s + 1 where we let i₀ = 0 and i_{s+1} = n + 1.

> A composition is Turán if |κ_a − κ_b| ≤ 1 for all a, b. […] Suppose we wish to form a Turán
> composition of n with k parts. Apply the Division Algorithm to write n = qk + r where
> 0 ≤ r < k. Then the desired compositions are exactly those gotten by permuting k − r copies of
> the part q and r copies of the part q + 1. We will call q the quotient corresponding to the
> Turán composition.

The conjecture is this (text of the journal version).

> Conjecture 19 (Equidistribution Conjecture). If n and s are fixed positive integers, then we
> conjecture the following two statements.
> (a) If S ⊆ [n] maximizes #P(S; n) among all subsets with #S = s, then κ(S) is Turán.
> (b) The maximizing Turán compositions in (a) are precisely those of the form
> ((q + 1)^{m₁}, q^{m₂}, (q + 1)^{m₃}) where q is the quotient of κ(S) and as many of the
> multiplicities m₁ and m₃ are positive as possible. (If there is only one copy of q + 1, then one
> of these two multiplicities is zero and the other equals one, and if there are no copies then
> both multiplicities are zero.)
> If n is fixed and s = #S is allowed to vary, then we conjecture that the peak sets maximizing
> #P(S; n) over all S ⊆ [n] are the Turán compositions satisfying (b) with the maximum number of
> 3's.

> Note that for s = 1 this conjecture is true because of Theorem 6. It has also been verified by
> computer for n ≤ 13.

The journal version ends with this note.

> Note added in proof. Recently, Kasraoui [8] has proved parts (a) and (b) of the Equidistribution
> Conjecture.

Reference [8] is A. Kasraoui, "The most frequent peak set in a random permutation"
(arXiv:1210.5869). That paper determines the sets `S` that maximize #P(S; n) over all subsets of
[n]. This is the last sentence of the conjecture, where `s` varies. That paper does not contain a
statement for a fixed number `s` of elements. Thus the note does not agree with the content of
reference [8], and the theorems of this file do not contradict a theorem of reference [8].

This file refutes part (b) for n = 18 and s = 4. It does not refute part (a). It does not refute
the last sentence of the conjecture.

How this file states the definitions.

* A permutation of length `n` is an `Equiv.Perm (Fin n)`. The paper uses the values `1, …, n`.
  This file uses the values `0, …, n - 1`. The order of the values is the same.
* An index is a natural number in the convention of the paper. The index `i` of the paper is the
  element `i - 1` of `Fin n`. See `IsPeak`.
* `peakSet π` is the set `P(π)` of the paper. `peakCount S n` is the number `#P(S; n)`.
* `kappa S n` is the composition `κ(S)` as a list.
* `IsConjecturedForm q κ` is the form in part (b). The phrase "as many of the multiplicities m₁
  and m₃ are positive as possible" is read as follows. The number of copies of `q + 1` is
  `m₁ + m₃`. If `m₁ + m₃ ≥ 2`, then `m₁ > 0` and `m₃ > 0`. If `m₁ + m₃ = 1`, then one multiplicity
  is zero and the other multiplicity is one. If `m₁ + m₃ = 0`, then the two multiplicities are
  zero. The last two cases need no condition.
* `IsMaximizer S n` says that `S ⊆ [n]` maximizes `#P(S; n)` among all subsets of `[n]` with the
  same number of elements.
* `EquidistributionB n s` is part (b) for the fixed numbers `n` and `s`. The word "precisely" is
  read as an equality of two sets of compositions. The first set contains `κ(S)` for each
  maximizing set `S` such that `κ(S)` is Turán. The second set contains each composition of
  `n + 1` into `s + 1` parts of the form in part (b). The map `S ↦ κ(S)` is a bijection. Thus the
  equality is the statement: for each `S ⊆ [n]` with `#S = s`, the set `S` maximizes and `κ(S)`
  is Turán if and only if `κ(S)` has the form.

The counterexample does not depend on the reading of the phrase "as many … as possible". For
n = 18 and s = 4 the quotient is 3 and the composition (4, 4, 3, 4, 4) has the form with
m₁ = m₃ = 2. The set S = {4, 8, 11, 15} has κ(S) = (4, 4, 3, 4, 4). The set S does not maximize,
because #P({4, 8, 11, 15}; 18) < #P({4, 7, 11, 15}; 18).

The counterexample depends on the reading of the word "precisely". A weaker statement is: each
maximizing composition has the form of part (b). This file does not refute the weaker statement.
For n = 18 and s = 4 the two maximizing compositions (4, 3, 4, 4, 4) and (4, 4, 4, 3, 4) have the
form.
-/
'''

DEFS = r'''namespace PeakSets

/-- The index `i` is a peak of `π`. The index `i` counts from 1, as in the paper. The elements
`a`, `b`, `c` of `Fin n` are the positions `i - 1`, `i`, `i + 1` of the paper. The condition is
`a_{i-1} < a_i > a_{i+1}`. -/
def IsPeak {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ a b c : Fin n, (a : ℕ) + 1 = b ∧ (b : ℕ) + 1 = c ∧ (b : ℕ) + 1 = i ∧ π a < π b ∧ π c < π b

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : Decidable (IsPeak π i) := by
  unfold IsPeak
  infer_instance

/-- The peak set `P(π)` of the paper. Each peak `i` satisfies `i < n`. Thus the filter on
`Finset.range n` loses no peak. See `mem_peakSet`. -/
def peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range n).filter fun i => IsPeak π i

/-- `peakCount S n` is `#P(S; n)`: the number of permutations of length `n` with peak set `S`. -/
def peakCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => peakSet π = S).card

/-- The list `i₀, i₁, …, i_s, i_{s+1}` with `i₀ = 0` and `i_{s+1} = n + 1`. The numbers
`i₁ < ⋯ < i_s` are the elements of `S`. -/
def bounds (S : Finset ℕ) (n : ℕ) : List ℕ :=
  0 :: (S.sort (· ≤ ·) ++ [n + 1])

/-- The composition `κ(S)` of the paper: `κⱼ = iⱼ - i_{j-1}` for `1 ≤ j ≤ s + 1`. -/
def kappa (S : Finset ℕ) (n : ℕ) : List ℕ :=
  List.zipWith (fun a b => b - a) (bounds S n) (bounds S n).tail

/-- A composition is Turán if `|κ_a - κ_b| ≤ 1` for all `a`, `b`. -/
def IsTuran (κ : List ℕ) : Prop :=
  ∀ a ∈ κ, ∀ b ∈ κ, a ≤ b + 1

/-- The form `((q + 1)^{m₁}, q^{m₂}, (q + 1)^{m₃})` of part (b), where as many of the
multiplicities `m₁` and `m₃` are positive as possible. -/
def IsConjecturedForm (q : ℕ) (κ : List ℕ) : Prop :=
  ∃ m₁ m₂ m₃ : ℕ,
    κ = List.replicate m₁ (q + 1) ++ List.replicate m₂ q ++ List.replicate m₃ (q + 1) ∧
    (2 ≤ m₁ + m₃ → 0 < m₁ ∧ 0 < m₃)

/-- `S ⊆ [n]` maximizes `#P(S; n)` among all subsets of `[n]` with the same number of elements. -/
def IsMaximizer (S : Finset ℕ) (n : ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧
    ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 n → T.card = S.card → peakCount T n ≤ peakCount S n

/-- Part (b) of the Equidistribution Conjecture for the fixed numbers `n` and `s`. The quotient
of a Turán composition of `n + 1` into `s + 1` parts is `(n + 1) / (s + 1)`. -/
def EquidistributionB (n s : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → S.card = s →
    (IsMaximizer S n ∧ IsTuran (kappa S n) ↔ IsConjecturedForm ((n + 1) / (s + 1)) (kappa S n))

/-- Part (b) of the Equidistribution Conjecture for all positive integers `n` and `s`. -/
def EquidistributionConjectureB : Prop :=
  ∀ n s : ℕ, 0 < n → 0 < s → EquidistributionB n s

/-- The permutation `1453276` of the paper, with the values `0, …, 6`. -/
def paperExample : Equiv.Perm (Fin 7) where
  toFun := ![0, 3, 4, 2, 1, 6, 5]
  invFun := ![0, 4, 3, 1, 2, 6, 5]
  left_inv := by decide
  right_inv := by decide

end PeakSets
'''

# (file with the proof, statement)
STMTS = [
('Faithful', r'''/-- The Lean set `peakSet π` contains exactly the peaks of `π`. -/
theorem mem_peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : i ∈ peakSet π ↔ IsPeak π i'''),
('Faithful', r'''/-- The paper says that `P(π) = {3, 6}` for `π = 1453276`. -/
theorem peakSet_paperExample : peakSet paperExample = {3, 6}'''),
('Values', r'''/-- The paper lists the 8 elements of `P(2; 4)`. -/
theorem peakCount_two_four : peakCount {2} 4 = 8'''),
('Values', r'''/-- Theorem 6 of the paper gives `#P({3}; 5) = (C(4, 2) - 1) * 2 ^ 3 = 40`. -/
theorem peakCount_three_five : peakCount {3} 5 = 40'''),
('Values', r'''/-- Proposition 2 of the paper gives `#P(∅; n) = 2 ^ (n - 1)`. Here `n = 6`. -/
theorem peakCount_empty_six : peakCount ∅ 6 = 32'''),
('Values', r'''/-- `#P({4, 7, 11, 15}; 18) = 7682964258816`. -/
theorem peakCount_4_7_11_15 : peakCount {4, 7, 11, 15} 18 = 7682964258816'''),
('Values', r'''/-- `#P({4, 8, 12, 15}; 18) = 7682964258816`. -/
theorem peakCount_4_8_12_15 : peakCount {4, 8, 12, 15} 18 = 7682964258816'''),
('Values', r'''/-- `#P({4, 8, 11, 15}; 18) = 7650451128320`. -/
theorem peakCount_4_8_11_15 : peakCount {4, 8, 11, 15} 18 = 7650451128320'''),
('Maximum', r'''/-- The maximum of `#P(S; 18)` over all sets `S` with 4 elements is `7682964258816`. The
theorem `peakCount_4_7_11_15` shows that a set has this value. -/
theorem peakCount_le_of_card_eq_four (S : Finset ℕ) (hS : S.card = 4) :
    peakCount S 18 ≤ 7682964258816'''),
('Conjecture', r'''/-- `κ({4, 8, 11, 15}) = (4, 4, 3, 4, 4)` for `n = 18`. -/
theorem kappa_4_8_11_15 : kappa {4, 8, 11, 15} 18 = [4, 4, 3, 4, 4]'''),
('Conjecture', r'''/-- `κ({4, 7, 11, 15}) = (4, 3, 4, 4, 4)` for `n = 18`. -/
theorem kappa_4_7_11_15 : kappa {4, 7, 11, 15} 18 = [4, 3, 4, 4, 4]'''),
('Conjecture', r'''/-- The composition `(4, 4, 3, 4, 4)` has the form of part (b) with the quotient `3`. -/
theorem isConjecturedForm_4_4_3_4_4 : IsConjecturedForm 3 [4, 4, 3, 4, 4]'''),
('Conjecture', r'''/-- The set `{4, 7, 11, 15}` maximizes `#P(S; 18)` among the sets with 4 elements. -/
theorem isMaximizer_4_7_11_15 : IsMaximizer {4, 7, 11, 15} 18'''),
('Conjecture', r'''/-- The set `{4, 8, 11, 15}` does not maximize `#P(S; 18)` among the sets with 4 elements. -/
theorem not_isMaximizer_4_8_11_15 : ¬ IsMaximizer {4, 8, 11, 15} 18'''),
('Conjecture', r'''/-- **Part (b) of the Equidistribution Conjecture is false for `n = 18` and `s = 4`.** -/
theorem equidistributionB_18_4_false : ¬ EquidistributionB 18 4'''),
('Conjecture', r'''/-- Part (b) of the Equidistribution Conjecture is false. -/
theorem equidistributionConjectureB_false : ¬ EquidistributionConjectureB'''),
]

pre = 'module\n\npublic import Mathlib\n\n' + HEAD + '\n@[expose] public section\n\n' + DEFS
(here / 'Challenge.lean').write_text(
    pre + '\nnamespace PeakSets\n\n' +
    ''.join(s + ' := by\n  sorry\n\n' for _, s in STMTS) + 'end PeakSets\n\nend\n')
(here / 'PeakSets' / 'Defs.lean').write_text(pre + '\nend\n')

missing = []
for f, s in STMTS:
    p = here / 'PeakSets' / (f + '.lean')
    text = p.read_text() if p.exists() else ''
    if s + ' := by' not in text:
        missing.append((f, s.splitlines()[-1]))
if missing:
    for m in missing:
        print('MISSING', m)
    raise SystemExit(1)
print('ok')
