module

public import PeakSets.Values

/-!
# The maximum of `#P(S; 18)` over the sets `S` with 4 elements

The state of the dynamic program after the step for the index `L` depends on `S` only through the
answer to the question "is `L` in `S`?". Thus a binary tree contains all possible states.
`treeMax` is the maximum of the final values over the tree, where a branch has at most `k`
answers "yes". The Lean kernel calculates `treeMax`.

The kernel uses much memory for a large tree. Thus the proof cuts the tree into 17 parts. The
part `j` contains the branches whose first answer "yes" is at the step `j + 1`. Each part is a
separate theorem (`leaf_0` to `leaf_16`).
-/

@[expose] public section

namespace PeakSets

open Finset

/-! ## A step function that the kernel calculates faster -/

/-- `pre acc l` is the list of the numbers `acc + (l.take j).sum` for `j = 0, …, l.length`. -/
def pre (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | t :: ts => acc :: pre (acc + t) ts

/-- `suf l` is the list of the numbers `(l.drop j).sum` for `j = 0, …, l.length`. -/
def suf : List ℕ → List ℕ
  | [] => [0]
  | w :: ws =>
    match suf ws with
    | [] => [w]
    | h :: r => (w + h) :: h :: r

/-- `zeros l` is a list of `l.length + 1` zeros. -/
def zeros : List ℕ → List ℕ
  | [] => [0]
  | _ :: l => 0 :: zeros l

/-- The same function as `step` for two lists of the same length. See `stepF_eq_step`. -/
def stepF (b : Bool) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match b, s with
  | true, (U, _) => (zeros U, suf U)
  | false, (U, D) => (List.zipWith (· + ·) (pre 0 U) (pre 0 D), suf D)

theorem pre_eq (l : List ℕ) : ∀ acc : ℕ,
    pre acc l = (List.range (l.length + 1)).map fun j => acc + (l.take j).sum := by
  induction l with
  | nil => intro acc; simp [pre]
  | cons t ts ih =>
    intro acc
    rw [pre, ih, List.length_cons, List.range_succ_eq_map (n := ts.length + 1)]
    simp [Function.comp_def, add_assoc]

theorem suf_cons (w : ℕ) (ws : List ℕ) : suf (w :: ws) = (w + (suf ws).headD 0) :: suf ws := by
  rw [suf]
  split
  · next h => rw [h]; simp
  · next h r heq => rw [heq]; simp

theorem suf_eq (l : List ℕ) :
    suf l = (List.range (l.length + 1)).map fun j => (l.drop j).sum := by
  induction l with
  | nil => simp [suf]
  | cons w ws ih =>
    rw [suf_cons, ih, List.length_cons, List.range_succ_eq_map (n := ws.length + 1)]
    simp [Function.comp_def, List.range_succ_eq_map]

theorem zeros_eq (l : List ℕ) :
    zeros l = (List.range (l.length + 1)).map fun _ => 0 := by
  induction l with
  | nil => simp [zeros]
  | cons w ws ih =>
    rw [zeros, ih, List.length_cons, List.range_succ_eq_map (n := ws.length + 1)]
    simp [Function.comp_def]

theorem zipWith_map_map (f g : ℕ → ℕ) (l : List ℕ) :
    List.zipWith (· + ·) (l.map f) (l.map g) = l.map fun j => f j + g j := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem stepF_eq_step (b : Bool) (s : List ℕ × List ℕ) (h : s.1.length = s.2.length) :
    stepF b s = step b s := by
  obtain ⟨U, D⟩ := s
  simp only at h
  cases b
  · simp only [stepF, step, pre_eq, suf_eq, ← h, zipWith_map_map, zero_add, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [stepF, step, zeros_eq, suf_eq, ↓reduceIte]

theorem state_succ (S : Finset ℕ) (m : ℕ) :
    state S (m + 1) = stepF (decide (m + 1 ∈ S)) (state S m) := by
  rw [stepF_eq_step _ _ ((state_length S m).1.trans (state_length S m).2.symm)]
  rfl

/-! ## The tree -/

/-- The maximum of the final value over all sequences of `L` steps with at most `k` steps that
have the flag `true`. -/
def treeMax : ℕ → ℕ → List ℕ × List ℕ → ℕ
  | 0, _, s => s.1.sum + s.2.sum
  | L + 1, 0, s => treeMax L 0 (stepF false s)
  | L + 1, k + 1, s => max (treeMax L (k + 1) (stepF false s)) (treeMax L k (stepF true s))

theorem state_le_treeMax (S : Finset ℕ) (L : ℕ) : ∀ m k : ℕ, #{i ∈ S | m + 1 ≤ i} ≤ k →
    (state S (m + L)).1.sum + (state S (m + L)).2.sum ≤ treeMax L k (state S m) := by
  induction L with
  | zero =>
    intro m k _
    exact le_refl _
  | succ L ih =>
    intro m k hk
    have hm : m + (L + 1) = (m + 1) + L := by omega
    rw [hm]
    by_cases hb : m + 1 ∈ S
    · have hlt : #{i ∈ S | m + 1 + 1 ≤ i} < #{i ∈ S | m + 1 ≤ i} := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨m + 1, by simp [hb], by simp⟩
        · intro i hi
          simp only [mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h := ih (m + 1) k' (by omega)
      have hs : state S (m + 1) = stepF true (state S m) := by simp [state_succ, hb]
      rw [hs] at h
      exact h.trans (le_max_right _ _)
    · have hle : #{i ∈ S | m + 1 + 1 ≤ i} ≤ #{i ∈ S | m + 1 ≤ i} := by
        apply card_le_card
        intro i hi
        simp only [mem_filter] at hi ⊢
        exact ⟨hi.1, by omega⟩
      have h := ih (m + 1) k (by omega)
      have hs : state S (m + 1) = stepF false (state S m) := by simp [state_succ, hb]
      rw [hs] at h
      cases k with
      | zero => exact h
      | succ k' => exact h.trans (le_max_left _ _)

/-- The state after `j` steps with the flag `false`. -/
def spine : ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | 0, s => s
  | j + 1, s => spine j (stepF false s)

theorem treeMax_le_of_spine (M : ℕ) (k : ℕ) : ∀ (L : ℕ) (s : List ℕ × List ℕ),
    (∀ j < L, treeMax (L - 1 - j) k (stepF true (spine j s)) ≤ M) →
    (spine L s).1.sum + (spine L s).2.sum ≤ M → treeMax L (k + 1) s ≤ M := by
  intro L
  induction L with
  | zero =>
    intro s _ h2
    exact h2
  | succ L ih =>
    intro s h1 h2
    rw [treeMax]
    apply max_le
    · apply ih (stepF false s)
      · intro j hj
        have h := h1 (j + 1) (by omega)
        have e : L + 1 - 1 - (j + 1) = L - 1 - j := by omega
        rw [e] at h
        exact h
      · exact h2
    · exact h1 0 (by omega)

theorem leaf_0 :
    treeMax 16 3 (stepF true (spine 0 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_1 :
    treeMax 15 3 (stepF true (spine 1 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_2 :
    treeMax 14 3 (stepF true (spine 2 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_3 :
    treeMax 13 3 (stepF true (spine 3 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_4 :
    treeMax 12 3 (stepF true (spine 4 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_5 :
    treeMax 11 3 (stepF true (spine 5 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_6 :
    treeMax 10 3 (stepF true (spine 6 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_7 :
    treeMax 9 3 (stepF true (spine 7 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_8 :
    treeMax 8 3 (stepF true (spine 8 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_9 :
    treeMax 7 3 (stepF true (spine 9 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_10 :
    treeMax 6 3 (stepF true (spine 10 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_11 :
    treeMax 5 3 (stepF true (spine 11 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_12 :
    treeMax 4 3 (stepF true (spine 12 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_13 :
    treeMax 3 3 (stepF true (spine 13 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_14 :
    treeMax 2 3 (stepF true (spine 14 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_15 :
    treeMax 1 3 (stepF true (spine 15 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem leaf_16 :
    treeMax 0 3 (stepF true (spine 16 ([0], [1]))) ≤ 7682964258816 := by
  decide +kernel

theorem spine_17 :
    (spine 17 ([0], [1])).1.sum + (spine 17 ([0], [1])).2.sum ≤ 7682964258816 := by
  decide +kernel

theorem treeMax_17_4 : treeMax 17 4 ([0], [1]) ≤ 7682964258816 := by
  apply treeMax_le_of_spine _ 3 17 _ _ spine_17
  intro j hj
  interval_cases j
  exacts [leaf_0, leaf_1, leaf_2, leaf_3, leaf_4, leaf_5, leaf_6, leaf_7, leaf_8, leaf_9, leaf_10, leaf_11, leaf_12, leaf_13, leaf_14, leaf_15, leaf_16]

theorem peakCount_eq_zero_of_zero_mem (S : Finset ℕ) (n : ℕ) (h : 0 ∈ S) : peakCount S n = 0 := by
  unfold peakCount
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro π _ rfl
  obtain ⟨a, b, c, _, _, h3, _⟩ := (mem_filter.mp h).2
  omega

/-- The maximum of `#P(S; 18)` over all sets `S` with 4 elements is `7682964258816`. The
theorem `peakCount_4_7_11_15` shows that a set has this value. -/
theorem peakCount_le_of_card_eq_four (S : Finset ℕ) (hS : S.card = 4) :
    peakCount S 18 ≤ 7682964258816 := by
  by_cases h0 : 0 ∈ S
  · rw [peakCount_eq_zero_of_zero_mem S 18 h0]
    exact Nat.zero_le _
  · rw [peakCount_eq_dpCount]
    rw [show dpCount S 18 =
      (if ∀ i ∈ S, i < 17 + 1 then (state S 17).1.sum + (state S 17).2.sum else 0) from rfl]
    split_ifs with h
    · have hk : #{i ∈ S | 0 + 1 ≤ i} ≤ 4 := hS ▸ card_le_card (filter_subset _ _)
      have h1 := state_le_treeMax S 17 0 4 hk
      rw [show 0 + 17 = 17 from rfl] at h1
      refine h1.trans ?_
      have hs : state S 0 = ([0], [1]) := by simp [state, h0]
      rw [hs]
      exact treeMax_17_4
    · exact Nat.zero_le _

end PeakSets

end
