module

public import PeakSets.Maximum

/-!
# Part (b) of the Equidistribution Conjecture is false for `n = 18` and `s = 4`

The set `{4, 8, 11, 15}` has the composition `(4, 4, 3, 4, 4)`. This composition has the form of
part (b). The set does not maximize, because `{4, 7, 11, 15}` has a larger number of
permutations.
-/

@[expose] public section

namespace PeakSets

open Finset

theorem sort_four (a b c d : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ({a, b, c, d} : Finset ℕ).sort (· ≤ ·) = [a, b, c, d] := by
  have e1 : ({a, b, c, d} : Finset ℕ).sort (· ≤ ·) = a :: ({b, c, d} : Finset ℕ).sort (· ≤ ·) :=
    sort_insert (r := (· ≤ ·)) (by simp; omega) (by simp; omega)
  have e2 : ({b, c, d} : Finset ℕ).sort (· ≤ ·) = b :: ({c, d} : Finset ℕ).sort (· ≤ ·) :=
    sort_insert (r := (· ≤ ·)) (by simp; omega) (by simp; omega)
  have e3 : ({c, d} : Finset ℕ).sort (· ≤ ·) = c :: ({d} : Finset ℕ).sort (· ≤ ·) :=
    sort_insert (r := (· ≤ ·)) (by simp; omega) (by simp; omega)
  rw [e1, e2, e3, sort_singleton]

/-- `κ({4, 8, 11, 15}) = (4, 4, 3, 4, 4)` for `n = 18`. -/
theorem kappa_4_8_11_15 : kappa {4, 8, 11, 15} 18 = [4, 4, 3, 4, 4] := by
  rw [kappa, bounds, sort_four 4 8 11 15 (by omega) (by omega) (by omega)]
  rfl

/-- `κ({4, 7, 11, 15}) = (4, 3, 4, 4, 4)` for `n = 18`. -/
theorem kappa_4_7_11_15 : kappa {4, 7, 11, 15} 18 = [4, 3, 4, 4, 4] := by
  rw [kappa, bounds, sort_four 4 7 11 15 (by omega) (by omega) (by omega)]
  rfl

/-- The composition `(4, 4, 3, 4, 4)` has the form of part (b) with the quotient `3`. -/
theorem isConjecturedForm_4_4_3_4_4 : IsConjecturedForm 3 [4, 4, 3, 4, 4] := by
  refine ⟨2, 1, 2, rfl, fun _ => ⟨by omega, by omega⟩⟩

/-- The set `{4, 7, 11, 15}` maximizes `#P(S; 18)` among the sets with 4 elements. -/
theorem isMaximizer_4_7_11_15 : IsMaximizer {4, 7, 11, 15} 18 := by
  refine ⟨by decide, fun T _ hT => ?_⟩
  rw [peakCount_4_7_11_15]
  exact peakCount_le_of_card_eq_four T (hT.trans (by decide))

/-- The set `{4, 8, 11, 15}` does not maximize `#P(S; 18)` among the sets with 4 elements. -/
theorem not_isMaximizer_4_8_11_15 : ¬ IsMaximizer {4, 8, 11, 15} 18 := by
  intro h
  have h1 := h.2 {4, 7, 11, 15} (by decide) (by decide)
  rw [peakCount_4_7_11_15, peakCount_4_8_11_15] at h1
  omega

/-- **Part (b) of the Equidistribution Conjecture is false for `n = 18` and `s = 4`.** -/
theorem equidistributionB_18_4_false : ¬ EquidistributionB 18 4 := by
  intro h
  have h1 := (h {4, 8, 11, 15} (by decide) (by decide)).mpr
    (by rw [kappa_4_8_11_15]; exact isConjecturedForm_4_4_3_4_4)
  exact not_isMaximizer_4_8_11_15 h1.1

/-- Part (b) of the Equidistribution Conjecture is false. -/
theorem equidistributionConjectureB_false : ¬ EquidistributionConjectureB := by
  intro h
  exact equidistributionB_18_4_false (h 18 4 (by omega) (by omega))

end PeakSets

end
