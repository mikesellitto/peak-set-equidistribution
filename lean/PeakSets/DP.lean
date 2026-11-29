module

public import PeakSets.Defs

/-!
# The dynamic program

`dpCount S n` is a function that the Lean kernel can calculate. The file `Count.lean` proves that
`peakCount S n = dpCount S n`.

Let a sequence of length `L` with different entries be given. The rank of the last entry is the
number of entries that are less than the last entry. The state of the program for the length `L`
is a pair of lists `(U, D)` of length `L`.

* `U[j]` is the number of sequences such that the last entry has rank `j` and the last step is
  an ascent.
* `D[j]` is the number of sequences such that the last entry has rank `j` and the last step is
  not an ascent.

Only the sequences whose peaks at the indices `< L` agree with `S` are counted. The count is the
same for each set of `L` values.
-/

@[expose] public section

namespace PeakSets

/-- One step of the program: the length grows from `L` to `L + 1`. The flag `b` says that the
index `L` is in `S`. The index `L` is a peak of the longer sequence if and only if the old last
step is an ascent and the new last step is a descent. -/
def step (b : Bool) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ((List.range (s.1.length + 1)).map fun j =>
      if b then 0 else (s.1.take j).sum + (s.2.take j).sum,
   (List.range (s.1.length + 1)).map fun j => ((if b then s.1 else s.2).drop j).sum)

/-- The state for the sequences of length `m + 1`. -/
def state (S : Finset ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([0], [if 0 ∈ S then 0 else 1])
  | m + 1 => step (decide (m + 1 ∈ S)) (state S m)

/-- The value of the program for the set `S` and the length `n`. -/
def dpCount (S : Finset ℕ) : ℕ → ℕ
  | 0 => if S = ∅ then 1 else 0
  | m + 1 => if ∀ i ∈ S, i < m + 1 then (state S m).1.sum + (state S m).2.sum else 0

end PeakSets

end
