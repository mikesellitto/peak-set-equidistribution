module

public import PeakSets.Count

/-!
# Values of `#P(S; n)`

Each proof rewrites `peakCount` to `dpCount` with the theorem `peakCount_eq_dpCount`. Then the
Lean kernel calculates `dpCount`.
-/

@[expose] public section

namespace PeakSets

/-- The paper lists the 8 elements of `P(2; 4)`. -/
theorem peakCount_two_four : peakCount {2} 4 = 8 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

/-- Theorem 6 of the paper gives `#P({3}; 5) = (C(4, 2) - 1) * 2 ^ 3 = 40`. -/
theorem peakCount_three_five : peakCount {3} 5 = 40 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

/-- Proposition 2 of the paper gives `#P(∅; n) = 2 ^ (n - 1)`. Here `n = 6`. -/
theorem peakCount_empty_six : peakCount ∅ 6 = 32 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

/-- `#P({4, 7, 11, 15}; 18) = 7682964258816`. -/
theorem peakCount_4_7_11_15 : peakCount {4, 7, 11, 15} 18 = 7682964258816 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

/-- `#P({4, 8, 12, 15}; 18) = 7682964258816`. -/
theorem peakCount_4_8_12_15 : peakCount {4, 8, 12, 15} 18 = 7682964258816 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

/-- `#P({4, 8, 11, 15}; 18) = 7650451128320`. -/
theorem peakCount_4_8_11_15 : peakCount {4, 8, 11, 15} 18 = 7650451128320 := by
  rw [peakCount_eq_dpCount]
  decide +kernel

end PeakSets

end
