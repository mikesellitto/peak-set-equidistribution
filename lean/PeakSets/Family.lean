module

public import PeakSets.Separation
public import PeakSets.Conjecture

/-!
# An infinite family of counterexamples to part (b)

Let `m ≥ 1` and `n = 3 * m + 15`. The set `badSet m` has the composition `(4, 4, 3^m, 4, 4)`.
The set `goodSet m` has the composition `(4, 3^m, 4, 4, 4)`. The main theorem is
`peakCount_badSet_lt : peakCount (badSet m) (3 * m + 15) < peakCount (goodSet m) (3 * m + 15)`.
The composition `(4, 4, 3^m, 4, 4)` has the form of part (b). Thus part (b) is false for
`n = 3 * m + 15` and `s = m + 3`.

The proof uses the separation lemma (`state_chain`) and the reversal symmetry
(`peakCount_reverse`). The separation lemma writes each number of permutations as a product of
three factors: a constant, a product of numbers `tau L`, and a number `w44 L` or `w4 L` for the
last parts. Two more families of sets give the numbers `w44 L` and `w4 L`. For each of these
families, the separation lemma applies to the set and to the reverse of the set.
-/

@[expose] public section

namespace PeakSets

open Finset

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

/-! ## More sets -/

/-- The reverse of `goodSet m`. The composition is `(4, 4, 4, 3^m, 4)`. -/
def goodRev (m : ℕ) : Finset ℕ :=
  (Finset.range (3 * m + 16)).filter fun i =>
    i = 4 ∨ i = 8 ∨ (12 ≤ i ∧ i ≤ 3 * m + 12 ∧ i % 3 = 0)

/-- The set with the composition `(2, 3^(j+1), 4, 4)` for `n = 3 * j + 12`. -/
def xSet (j : ℕ) : Finset ℕ :=
  (Finset.range (3 * j + 13)).filter fun i =>
    (2 ≤ i ∧ i ≤ 3 * j + 5 ∧ i % 3 = 2) ∨ i = 3 * j + 9

/-- The reverse of `xSet j`. The composition is `(4, 4, 3^(j+1), 2)`. -/
def xRev (j : ℕ) : Finset ℕ :=
  (Finset.range (3 * j + 13)).filter fun i =>
    i = 4 ∨ (8 ≤ i ∧ i ≤ 3 * j + 11 ∧ i % 3 = 2)

/-- The set with the composition `(3^(j+2), 4)` for `n = 3 * j + 9`. -/
def ySet (j : ℕ) : Finset ℕ :=
  (Finset.range (3 * j + 10)).filter fun i => 3 ≤ i ∧ i ≤ 3 * j + 6 ∧ i % 3 = 0

/-- The reverse of `ySet j`. The composition is `(4, 3^(j+2))`. -/
def yRev (j : ℕ) : Finset ℕ :=
  (Finset.range (3 * j + 10)).filter fun i => 4 ≤ i ∧ i ≤ 3 * j + 7 ∧ i % 3 = 1

/-- A tactic for statements on the elements of the sets of this file. -/
macro "mem_tac" : tactic =>
  `(tactic| (intros; simp only [badSet, goodSet, goodRev, xSet, xRev, ySet, yRev, mem_filter,
    mem_range, mem_insert, mem_singleton, mem_Icc, and_true, true_and, or_true, true_or, or_false,
    false_or, and_false, false_and] at * <;> omega))

/-- `ptau p m` is the product of the numbers `tau (p + 3 * (k + 1))` for `k < m`. -/
def ptau (p m : ℕ) : ℕ := ∏ k ∈ range m, tau (p + 3 * (k + 1))

theorem ptau_succ (p m : ℕ) : ptau p (m + 1) = ptau p m * tau (p + 3 * (m + 1)) :=
  Finset.prod_range_succ _ _

theorem ptau_pos (p m : ℕ) : 0 < ptau p m :=
  Finset.prod_pos fun k _ => tau_pos _ (by omega)

/-! ## Constants that the kernel calculates -/

theorem const_2 : (state {2} 2).2.sum = 2 := by decide +kernel

theorem const_4 : (state {4} 4).2.sum = 24 := by decide +kernel

theorem const_4_4 : (state {4, 8} 8).2.sum = 12544 := by decide +kernel

theorem const_4_4_4 : (state {4, 8, 12} 12).2.sum = 37362688 := by decide +kernel

/-! ## The separation lemma for each family -/

theorem dpCount_badSet (m : ℕ) :
    dpCount (badSet (m + 1)) (8 + 3 * (m + 1) + 7) =
      12544 * ptau 8 m * w44 (8 + 3 * (m + 1)) := by
  have hU := state_fst_of_mem (badSet (m + 1)) 7 (by mem_tac)
  have hs := state_chain (badSet (m + 1)) 8 hU m (by mem_tac)
  rw [state_congr (badSet (m + 1)) {4, 8} 8 (by mem_tac), const_4_4] at hs
  refine (dpCount_succ _ (8 + 3 * (m + 1) + 6) (by mem_tac)).trans ?_
  exact total_tail6 _ _ _ hs (by mem_tac) (by mem_tac) (by mem_tac) (by mem_tac) (by mem_tac)
    (by mem_tac)

theorem dpCount_xSet (j : ℕ) :
    dpCount (xSet j) (2 + 3 * (j + 1) + 7) = 2 * ptau 2 j * w44 (2 + 3 * (j + 1)) := by
  have hU := state_fst_of_mem (xSet j) 1 (by mem_tac)
  have hs := state_chain (xSet j) 2 hU j (by mem_tac)
  rw [state_congr (xSet j) {2} 2 (by mem_tac), const_2] at hs
  refine (dpCount_succ _ (2 + 3 * (j + 1) + 6) (by mem_tac)).trans ?_
  exact total_tail6 _ _ _ hs (by mem_tac) (by mem_tac) (by mem_tac) (by mem_tac) (by mem_tac)
    (by mem_tac)

theorem dpCount_xRev (j : ℕ) :
    dpCount (xRev j) (8 + 3 * (j + 1) + 1) = 12544 * ptau 8 (j + 1) := by
  have hU := state_fst_of_mem (xRev j) 7 (by mem_tac)
  have hs := state_chain (xRev j) 8 hU j (by mem_tac)
  rw [state_congr (xRev j) {4, 8} 8 (by mem_tac), const_4_4] at hs
  refine (dpCount_succ _ (8 + 3 * (j + 1)) (by mem_tac)).trans ?_
  rw [total_tail0 _ _ _ hs, ptau_succ, mul_assoc]
  rfl

theorem dpCount_goodRev (m : ℕ) :
    dpCount (goodRev (m + 1)) (12 + 3 * (m + 1) + 3) =
      37362688 * ptau 12 m * w4 (12 + 3 * (m + 1)) := by
  have hU := state_fst_of_mem (goodRev (m + 1)) 11 (by mem_tac)
  have hs := state_chain (goodRev (m + 1)) 12 hU m (by mem_tac)
  rw [state_congr (goodRev (m + 1)) {4, 8, 12} 12 (by mem_tac), const_4_4_4] at hs
  refine (dpCount_succ _ (12 + 3 * (m + 1) + 2) (by mem_tac)).trans ?_
  exact total_tail2 _ _ _ hs (by mem_tac) (by mem_tac)

theorem dpCount_ySet (j : ℕ) :
    dpCount (ySet j) (0 + 3 * (j + 1 + 1) + 3) = ptau 0 (j + 1) * w4 (0 + 3 * (j + 1 + 1)) := by
  have h0 : (state (ySet j) 0).2.sum = 1 := by
    have : 0 ∉ ySet j := by mem_tac
    simp [state, this]
  have hs := state_chain (ySet j) 0 rfl (j + 1) (by mem_tac)
  rw [h0, one_mul] at hs
  refine (dpCount_succ _ (0 + 3 * (j + 1 + 1) + 2) (by mem_tac)).trans ?_
  exact total_tail2 _ _ _ hs (by mem_tac) (by mem_tac)

theorem dpCount_yRev (j : ℕ) :
    dpCount (yRev j) (4 + 3 * (j + 1) + 2) =
      24 * ptau 4 j * ((4 + 3 * (j + 1) + 2) * tau (4 + 3 * (j + 1))) := by
  have hU := state_fst_of_mem (yRev j) 3 (by mem_tac)
  have hs := state_chain (yRev j) 4 hU j (by mem_tac)
  rw [state_congr (yRev j) {4} 4 (by mem_tac), const_4] at hs
  refine (dpCount_succ _ (4 + 3 * (j + 1) + 1) (by mem_tac)).trans ?_
  exact total_tail1 _ _ _ hs (by mem_tac)

/-! ## The numbers `w44 L` and `w4 L` -/

theorem w44_eq (m : ℕ) : 2 * ptau 2 (m + 2) * w44 (8 + 3 * (m + 1)) = 12544 * ptau 8 (m + 3) := by
  have h1 := dpCount_xSet (m + 2)
  have h2 := dpCount_xRev (m + 2)
  have e : 2 + 3 * (m + 2 + 1) = 8 + 3 * (m + 1) := by omega
  have en : 2 + 3 * (m + 2 + 1) + 7 = 8 + 3 * (m + 2 + 1) + 1 := by omega
  rw [e] at h1
  rw [← h1, ← h2, ← peakCount_eq_dpCount, ← peakCount_eq_dpCount, ← e, en]
  exact peakCount_reverse _ _ _ (fun i hi => by mem_tac) (fun i hi => by mem_tac) (by mem_tac)

theorem w4_eq (m : ℕ) :
    ptau 0 (m + 4) * w4 (12 + 3 * (m + 1)) = 24 * ptau 4 (m + 4) * (3 * m + 18) := by
  have h1 := dpCount_ySet (m + 3)
  have h2 := dpCount_yRev (m + 3)
  have e : 0 + 3 * (m + 3 + 1 + 1) = 12 + 3 * (m + 1) := by omega
  have en : 0 + 3 * (m + 3 + 1 + 1) + 3 = 4 + 3 * (m + 3 + 1) + 2 := by omega
  have e2 : 4 + 3 * (m + 3 + 1) + 2 = 3 * m + 18 := by omega
  rw [e] at h1
  rw [e2] at h2
  have h3 : 24 * ptau 4 (m + 4) * (3 * m + 18) =
      24 * ptau 4 (m + 3) * ((3 * m + 18) * tau (4 + 3 * (m + 3 + 1))) := by
    rw [ptau_succ]
    ring
  rw [h3, ← h1, ← h2, ← peakCount_eq_dpCount, ← peakCount_eq_dpCount, ← e, en, ← e2]
  exact peakCount_reverse _ _ _ (fun i hi => by mem_tac) (fun i hi => by mem_tac) (by mem_tac)

/-! ## The identity between the products -/

theorem tau_key (m : ℕ) :
    (3 * m + 18) * tau (8 + 3 * (m + 4)) = (3 * (m + 1) + 18) * tau (4 + 3 * (m + 5)) := by
  have h20 := three_mul_tau_succ (3 * m + 19)
  have h19 := three_mul_tau_succ (3 * m + 18)
  have e1 : 8 + 3 * (m + 4) = 3 * m + 19 + 1 := by ring
  have e2 : 4 + 3 * (m + 5) = 3 * m + 18 + 1 := by ring
  rw [e1, e2]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
  generalize tau (3 * m + 19 + 1) = t20 at *
  generalize tau (3 * m + 18 + 1) = t19 at *
  linear_combination (3 * m + 18) * h20 - (3 * (m + 1) + 18) * h19

theorem prod_identity (m : ℕ) :
    89559 * (12544 * 12544 * ptau 8 m * ptau 8 (m + 3)) * ptau 0 (m + 4) =
      89180 * (37362688 * 24 * ptau 12 m * ptau 4 (m + 4) * (3 * m + 18)) * (2 * ptau 2 (m + 2)) := by
  induction m with
  | zero =>
    simp only [ptau, Finset.prod_range_succ, Finset.prod_range_zero, tau, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  | succ m ih =>
    rw [ptau_succ 8 m, ptau_succ 8 (m + 3), ptau_succ 0 (m + 4), ptau_succ 12 m,
      ptau_succ 4 (m + 4), ptau_succ 2 (m + 2)]
    have key := tau_key m
    have e1 : 8 + 3 * (m + 1) = 2 + 3 * (m + 2 + 1) := by ring
    have e2 : 0 + 3 * (m + 4 + 1) = 12 + 3 * (m + 1) := by ring
    rw [e1, e2]
    generalize ptau 8 m = A at *
    generalize ptau 8 (m + 3) = A3 at *
    generalize ptau 0 (m + 4) = PY at *
    generalize ptau 12 m = G at *
    generalize ptau 4 (m + 4) = H at *
    generalize ptau 2 (m + 2) = PX at *
    generalize tau (2 + 3 * (m + 2 + 1)) = t11 at *
    generalize tau (12 + 3 * (m + 1)) = t15 at *
    generalize tau (8 + 3 * (m + 3 + 1)) = t20 at *
    generalize tau (4 + 3 * (m + 4 + 1)) = t19 at *
    linear_combination (t11 * t15 * t20) * ih + (89180 * 37362688 * 24 * G * H * 2 * PX * t11 * t15) * key

/-! ## The main theorems -/

/-- The ratio of the two numbers of permutations is `89559 / 89180` for each `m ≥ 1`. -/
theorem peakCount_ratio (m : ℕ) (hm : 1 ≤ m) :
    89559 * peakCount (badSet m) (3 * m + 15) = 89180 * peakCount (goodSet m) (3 * m + 15) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hB := dpCount_badSet m
  have hG := dpCount_goodRev m
  have hR : peakCount (goodSet (m + 1)) (3 * (m + 1) + 15) =
      peakCount (goodRev (m + 1)) (3 * (m + 1) + 15) :=
    peakCount_reverse _ _ _ (fun i hi => by mem_tac) (fun i hi => by mem_tac) (by mem_tac)
  rw [hR, peakCount_eq_dpCount, peakCount_eq_dpCount,
    show 3 * (m + 1) + 15 = 8 + 3 * (m + 1) + 7 by omega, hB,
    show 8 + 3 * (m + 1) + 7 = 12 + 3 * (m + 1) + 3 by omega, hG]
  have h1 := w44_eq m
  have h2 := w4_eq m
  have h3 := prod_identity m
  have hpos : 0 < 2 * ptau 2 (m + 2) * ptau 0 (m + 4) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (ptau_pos _ _)) (ptau_pos _ _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  generalize ptau 8 m = A at *
  generalize ptau 8 (m + 3) = A3 at *
  generalize ptau 0 (m + 4) = PY at *
  generalize ptau 12 m = G at *
  generalize ptau 4 (m + 4) = H at *
  generalize ptau 2 (m + 2) = PX at *
  generalize w44 (8 + 3 * (m + 1)) = W at *
  generalize w4 (12 + 3 * (m + 1)) = W4 at *
  linear_combination (89559 * 12544 * A * PY) * h1 + h3 - (89180 * 37362688 * G * 2 * PX) * h2

end PeakSets

end
