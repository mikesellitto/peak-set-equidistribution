module

public import PeakSets.Defs

/-! Checks of the definitions against the text of the paper. -/

@[expose] public section

namespace PeakSets

open Finset

/-- The Lean set `peakSet π` contains exactly the peaks of `π`. -/
theorem mem_peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : i ∈ peakSet π ↔ IsPeak π i := by
  simp only [peakSet, mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨a, b, c, h1, h2, h3, _⟩ := h
    omega

/-- The paper says that `P(π) = {3, 6}` for `π = 1453276`. -/
theorem peakSet_paperExample : peakSet paperExample = {3, 6} := by
  decide +kernel

end PeakSets

end
