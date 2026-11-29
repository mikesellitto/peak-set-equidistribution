module

public import Mathlib

/-!
# Part (b) of the Equidistribution Conjecture for peak sets is false for infinitely many pairs

Source: S. Billey, K. Burdzy, B. E. Sagan, "Permutations with given peak set",
Journal of Integer Sequences 16 (2013), Article 13.6.1, Conjecture 19.
The preprint is arXiv:1209.0693v1. There the same statement is Conjecture 6.1.
The file `Challenge.lean` quotes the definitions and the conjecture from the paper.

Part (b) of the conjecture says this. Let `n` and `s` be fixed. The compositions `κ(S)` of the
sets `S` that maximize `#P(S; n)` among the sets with `s` elements are precisely the compositions
of the form `((q + 1)^{m₁}, q^{m₂}, (q + 1)^{m₃})`, where as many of `m₁` and `m₃` are positive as
possible.

The file `Challenge.lean` refutes part (b) for `n = 18` and `s = 4`. This file refutes part (b)
for `n = 3 * m + 15` and `s = m + 3`, for each `m ≥ 1`. The case `m = 1` is `n = 18` and `s = 4`.

The definitions `IsPeak`, `peakSet`, `peakCount`, `bounds`, `kappa`, `IsTuran`,
`IsConjecturedForm`, `IsMaximizer` and `EquidistributionB` are the definitions of
`Challenge.lean`. The text is the same.

The new definitions are two sets for each `m`.

* `badSet m` has the composition `(4, 4, 3^m, 4, 4)` for `n = 3 * m + 15`. See `kappa_badSet`.
  The quotient is `3`. The composition has the form of part (b) with `m₁ = 2`, `m₂ = m` and
  `m₃ = 2`.
* `goodSet m` has the composition `(4, 3^m, 4, 4, 4)` for `n = 3 * m + 15`. See `kappa_goodSet`.

The main theorem is `peakCount_badSet_lt`: the set `goodSet m` has more permutations than the set
`badSet m`. Thus the set `badSet m` does not maximize, and part (b) is false. The theorem
`peakCount_ratio` gives the ratio of the two numbers. The ratio is `89559 / 89180` for each `m`.

This file does not refute part (a). This file does not say that `goodSet m` maximizes.
-/

@[expose] public section

namespace PeakSets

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

/-- The set `S ⊆ [3 * m + 15]` with the composition `κ(S) = (4, 4, 3^m, 4, 4)`. The elements are
`4`, the numbers `8, 11, …, 3 * m + 8`, and `3 * m + 12`. See `kappa_badSet`. -/
def badSet (m : ℕ) : Finset ℕ :=
  (Finset.range (3 * m + 16)).filter fun i =>
    i = 4 ∨ (8 ≤ i ∧ i ≤ 3 * m + 8 ∧ i % 3 = 2) ∨ i = 3 * m + 12

/-- The set `S ⊆ [3 * m + 15]` with the composition `κ(S) = (4, 3^m, 4, 4, 4)`. The elements are
the numbers `4, 7, …, 3 * m + 4`, and `3 * m + 8`, and `3 * m + 12`. See `kappa_goodSet`. -/
def goodSet (m : ℕ) : Finset ℕ :=
  (Finset.range (3 * m + 16)).filter fun i =>
    (4 ≤ i ∧ i ≤ 3 * m + 4 ∧ i % 3 = 1) ∨ i = 3 * m + 8 ∨ i = 3 * m + 12

end PeakSets

namespace PeakSets

/-- `κ(badSet m) = (4, 4, 3^m, 4, 4)` for `n = 3 * m + 15`. -/
theorem kappa_badSet (m : ℕ) :
    kappa (badSet m) (3 * m + 15) = [4, 4] ++ List.replicate m 3 ++ [4, 4] := by
  sorry

/-- `κ(goodSet m) = (4, 3^m, 4, 4, 4)` for `n = 3 * m + 15`. -/
theorem kappa_goodSet (m : ℕ) :
    kappa (goodSet m) (3 * m + 15) = [4] ++ List.replicate m 3 ++ [4, 4, 4] := by
  sorry

/-- The set `badSet m` has `m + 3` elements. -/
theorem card_badSet (m : ℕ) : (badSet m).card = m + 3 := by
  sorry

/-- The set `goodSet m` has `m + 3` elements. -/
theorem card_goodSet (m : ℕ) : (goodSet m).card = m + 3 := by
  sorry

/-- For `m = 1` the set `badSet m` is the set `{4, 8, 11, 15}` of the case `n = 18`. -/
theorem badSet_one : badSet 1 = {4, 8, 11, 15} := by
  sorry

/-- For `m = 1` the set `goodSet m` is the set `{4, 7, 11, 15}` of the case `n = 18`. -/
theorem goodSet_one : goodSet 1 = {4, 7, 11, 15} := by
  sorry

/-- The composition `(4, 4, 3^m, 4, 4)` has the form of part (b) with the quotient `3`. Here
`m₁ = 2`, `m₂ = m` and `m₃ = 2`. -/
theorem isConjecturedForm_badSet (m : ℕ) :
    IsConjecturedForm 3 (kappa (badSet m) (3 * m + 15)) := by
  sorry

/-- The ratio of the two numbers of permutations is `89559 / 89180` for each `m ≥ 1`. -/
theorem peakCount_ratio (m : ℕ) (hm : 1 ≤ m) :
    89559 * peakCount (badSet m) (3 * m + 15) = 89180 * peakCount (goodSet m) (3 * m + 15) := by
  sorry

/-- **The set with the composition `(4, 3^m, 4, 4, 4)` has more permutations than the set with
the composition `(4, 4, 3^m, 4, 4)`.** Here `m ≥ 1` and `n = 3 * m + 15`. -/
theorem peakCount_badSet_lt (m : ℕ) (hm : 1 ≤ m) :
    peakCount (badSet m) (3 * m + 15) < peakCount (goodSet m) (3 * m + 15) := by
  sorry

/-- The set `badSet m` does not maximize `#P(S; 3 * m + 15)` among the sets with `m + 3`
elements. -/
theorem not_isMaximizer_badSet (m : ℕ) (hm : 1 ≤ m) : ¬ IsMaximizer (badSet m) (3 * m + 15) := by
  sorry

/-- **Part (b) of the Equidistribution Conjecture is false for `n = 3 * m + 15` and `s = m + 3`,
for each `m ≥ 1`.** The case `m = 1` is `n = 18` and `s = 4`. -/
theorem equidistributionB_family_false (m : ℕ) (hm : 1 ≤ m) :
    ¬ EquidistributionB (3 * m + 15) (m + 3) := by
  sorry

/-- Part (b) of the Equidistribution Conjecture is false for infinitely many pairs `(n, s)`. For
each number `N` there is a pair with `n ≥ N`. -/
theorem equidistributionB_false_infinite (N : ℕ) :
    ∃ n s : ℕ, N ≤ n ∧ 0 < s ∧ ¬ EquidistributionB n s := by
  sorry

end PeakSets

end
