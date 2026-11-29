module

public import PeakSets.Count

/-!
# The separation lemma

A part of the composition `κ(S)` that is equal to 3 separates the dynamic program. Let `p` and
`p + 3` be two consecutive peaks. Then the state of the program at the index `p + 3` is a multiple
of a fixed state `base (p + 3)`. The factor is the number of sequences of length `p + 1` whose
peaks agree with `S`. See `state_sep`. Lemma 5.1 of A. Kasraoui, "The most frequent peak set in a
random permutation" (arXiv:1210.5869) gives an equivalent statement for permutations.
Proposition 5.5 of that paper gives a product formula for a block of parts equal to 3. The
proofs in this file do not use that formula.

The theorem `state_chain` applies the separation lemma to `m + 1` consecutive parts equal to 3.
The theorem `peakCount_reverse` says that the reverse of a composition has the same number of
permutations.
-/

@[expose] public section

namespace PeakSets

open Finset

/-! ## Multiples of a state -/

/-- The state `s` with each entry multiplied by `c`. -/
def smul (c : ℕ) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (s.1.map fun x => c * x, s.2.map fun x => c * x)

/-- The sum of all entries of the state `s`. -/
def total (s : List ℕ × List ℕ) : ℕ := s.1.sum + s.2.sum

/-- The state after a peak at the index `L`, when the index `L - 3` is the peak before it. The
theorem `state_sep` shows that the true state is a multiple of this state. -/
def base (L : ℕ) : List ℕ × List ℕ := step true (List.range L, [])

/-- `tau L` is the sum of the numbers `i * (i + 1)` for `i < L`. It is the sum of the entries of
`base L`. See `total_base`. -/
def tau (L : ℕ) : ℕ := ∑ i ∈ range L, i * (i + 1)

theorem sum_map_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem sum_map_mul (c : ℕ) (l : List ℕ) : (l.map fun x => c * x).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

theorem total_smul (c : ℕ) (s : List ℕ × List ℕ) : total (smul c s) = c * total s := by
  simp [total, smul, sum_map_mul, mul_add]

theorem smul_snd_sum (c : ℕ) (s : List ℕ × List ℕ) : (smul c s).2.sum = c * s.2.sum := by
  simp [smul, sum_map_mul]

/-- The function `step b` is linear. -/
theorem step_smul (b : Bool) (c : ℕ) (s : List ℕ × List ℕ) :
    step b (smul c s) = smul c (step b s) := by
  cases b <;>
    simp [step, smul, sum_map_mul, mul_add, ← List.map_take, ← List.map_drop]

theorem step_true_fst (s : List ℕ × List ℕ) :
    (step true s).1 = List.replicate (s.1.length + 1) 0 := by
  simp [step]

theorem step_true_eq (s : List ℕ × List ℕ) : step true s = step true (s.1, []) := by
  simp [step]

/-- After a peak at the index `p + 1`, no sequence has a last step that is an ascent. -/
theorem state_fst_of_mem (S : Finset ℕ) (p : ℕ) (hp : p + 1 ∈ S) :
    (state S (p + 1)).1 = List.replicate (p + 2) 0 := by
  rw [state, step_true_fst_aux hp, step_true_fst, (state_length S p).1]
where
  step_true_fst_aux {S : Finset ℕ} {p : ℕ} (hp : p + 1 ∈ S) :
      step (decide (p + 1 ∈ S)) (state S p) = step true (state S p) := by
    simp [hp]

/-- The state at the index `k` depends only on the elements of `S` that are at most `k`. -/
theorem state_congr (S S' : Finset ℕ) (k : ℕ) (h : ∀ i ≤ k, (i ∈ S ↔ i ∈ S')) :
    state S k = state S' k := by
  induction k with
  | zero =>
    have h0 := h 0 le_rfl
    simp [state, h0]
  | succ k ih =>
    have h1 := h (k + 1) le_rfl
    rw [state, state, ih (fun i hi => h i (by omega))]
    simp [h1]

theorem dpCount_succ (S : Finset ℕ) (n : ℕ) (h : ∀ i ∈ S, i < n + 1) :
    dpCount S (n + 1) = total (state S n) := by
  rw [dpCount]
  simp only [total]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-! ## Two steps without a peak -/

/-- Let no sequence have a last step that is an ascent. After two steps without a peak, the
number of sequences whose last step is an ascent is proportional to the rank of the last
entry. -/
theorem two_false (D : List ℕ) (len : ℕ) :
    (step false (step false (List.replicate len 0, D))).1 =
      (List.range (len + 2)).map fun j => D.sum * j := by
  have h1 : step false (List.replicate len 0, D) =
      ((List.range (len + 1)).map (fun j => (D.take j).sum),
        (List.range (len + 1)).map fun j => (D.drop j).sum) := by
    simp [step]
  rw [h1]
  simp only [step, List.length_map, List.length_range, Bool.false_eq_true, ↓reduceIte]
  apply List.map_congr_left
  intro j hj
  have hj' : j < len + 2 := List.mem_range.mp hj
  rw [take_sum, take_sum, ← Finset.sum_add_distrib]
  have h2 : ∀ i ∈ range j,
      ((List.range (len + 1)).map (fun j => (D.take j).sum)).getD i 0 +
        ((List.range (len + 1)).map (fun j => (D.drop j).sum)).getD i 0 = D.sum := by
    intro i hi
    have hi' : i < len + 1 := by
      have := mem_range.mp hi
      omega
    rw [getD_map_range _ _ _ hi', getD_map_range _ _ _ hi', List.sum_take_add_sum_drop]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

/-- **The separation lemma.** Let the indices `p` and `p + 3` be consecutive peaks, or let
`p = 0` and let `3` be the first peak. Then the state at the index `p + 3` is a multiple of
`base (p + 3)`. The condition `hU` holds if `p ∈ S` or `p = 0`. -/
theorem state_sep (S : Finset ℕ) (p : ℕ) (hU : (state S p).1 = List.replicate (p + 1) 0)
    (h1 : p + 1 ∉ S) (h2 : p + 2 ∉ S) (h3 : p + 3 ∈ S) :
    state S (p + 3) = smul (state S p).2.sum (base (p + 3)) := by
  have e : state S (p + 3) = step true (step false (step false (state S p))) := by
    show step (decide (p + 3 ∈ S)) (step (decide (p + 2 ∈ S)) (step (decide (p + 1 ∈ S))
      (state S p))) = _
    simp [h1, h2, h3]
  rw [e, step_true_eq, base, ← step_smul]
  generalize state S p = s at hU
  obtain ⟨U, D⟩ := s
  simp only at hU
  subst hU
  rw [two_false]
  simp [smul, mul_comm]

/-! ## The state `base L` -/

theorem base_fst (L : ℕ) : (base L).1 = List.replicate (L + 1) 0 := by
  simp [base, step]

theorem base_snd_sum (L : ℕ) : (base L).2.sum = tau L := by
  have h : (base L).2 = (List.range (L + 1)).map fun j => ((List.range L).drop j).sum := by
    simp [base, step]
  rw [h, sum_map_range]
  have h2 : ∀ j ∈ range (L + 1), ((List.range L).drop j).sum = ∑ i ∈ Ico j L, i := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [drop_sum _ _ (by simp; omega), List.length_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (mem_Ico.mp hi).2
    simp [List.getD_eq_getElem?_getD, hi']
  rw [Finset.sum_congr rfl h2, tau]
  rw [Finset.sum_comm' (s' := fun i => range (i + 1)) (t' := range L)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · intro j i
    simp only [mem_range, mem_Ico]
    omega

theorem total_base (L : ℕ) : total (base L) = tau L := by
  rw [total, base_fst, base_snd_sum]
  simp

theorem three_mul_tau_succ (L : ℕ) : 3 * tau (L + 1) = L * (L + 1) * (L + 2) := by
  unfold tau
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem tau_pos (L : ℕ) (hL : 2 ≤ L) : 0 < tau L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h := three_mul_tau_succ k
  have h2 : 0 < k * (k + 1) * (k + 2) := by
    have : 0 < k := by omega
    positivity
  omega

/-! ## A sequence of parts equal to 3 -/

/-- Let the indices `p + 3`, `p + 6`, …, `p + 3 * (m + 1)` be consecutive peaks after the peak
`p`. Then the state at the last of these indices is a multiple of the state `base`. The factor is
a product. -/
theorem state_chain (S : Finset ℕ) (p : ℕ) (hU : (state S p).1 = List.replicate (p + 1) 0) :
    ∀ m : ℕ, (∀ k ≤ m, p + 3 * k + 1 ∉ S ∧ p + 3 * k + 2 ∉ S ∧ p + 3 * k + 3 ∈ S) →
      state S (p + 3 * (m + 1)) =
        smul ((state S p).2.sum * ∏ k ∈ range m, tau (p + 3 * (k + 1))) (base (p + 3 * (m + 1)))
  | 0, h => by
    have h0 := h 0 le_rfl
    simpa using state_sep S p hU h0.1 h0.2.1 h0.2.2
  | m + 1, h => by
    have ih := state_chain S p hU m (fun k hk => h k (by omega))
    have hm := (h m (by omega)).2.2
    obtain ⟨a, b, c⟩ := h (m + 1) le_rfl
    have hq : (state S (p + 3 * (m + 1))).1 = List.replicate (p + 3 * (m + 1) + 1) 0 := by
      have := state_fst_of_mem S (p + 3 * m + 2) hm
      exact this
    have hs := state_sep S (p + 3 * (m + 1)) hq a b c
    rw [ih, smul_snd_sum, base_snd_sum] at hs
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact hs

/-! ## The steps after the last part equal to 3 -/

theorem total_step_false (D : List ℕ) (len : ℕ) :
    total (step false (List.replicate len 0, D)) = (len + 1) * D.sum := by
  have h1 : step false (List.replicate len 0, D) =
      ((List.range (len + 1)).map (fun j => (D.take j).sum),
        (List.range (len + 1)).map fun j => (D.drop j).sum) := by
    simp [step]
  rw [h1, total, sum_map_range, sum_map_range, ← Finset.sum_add_distrib]
  simp [List.sum_take_add_sum_drop]

theorem total_step_false_base (L : ℕ) : total (step false (base L)) = (L + 2) * tau L := by
  have h : base L = (List.replicate (L + 1) 0, (base L).2) := Prod.ext (base_fst L) rfl
  rw [h, total_step_false, base_snd_sum]

/-- The sum of the entries after two steps without a peak from the state `base L`. -/
def w4 (L : ℕ) : ℕ := total (step false (step false (base L)))

/-- The sum of the entries after six steps from the state `base L`. Only the fourth step has a
peak. -/
def w44 (L : ℕ) : ℕ :=
  total (step false (step false (step true (step false (step false (step false (base L)))))))

/-- The last part of the composition is 2. -/
theorem total_tail0 (S : Finset ℕ) (L c : ℕ) (hs : state S L = smul c (base L)) :
    total (state S L) = c * tau L := by
  rw [hs, total_smul, total_base]

/-- The last part of the composition is 3. -/
theorem total_tail1 (S : Finset ℕ) (L c : ℕ) (hs : state S L = smul c (base L))
    (h1 : L + 1 ∉ S) : total (state S (L + 1)) = c * ((L + 2) * tau L) := by
  have e : state S (L + 1) = step false (state S L) := by
    show step (decide (L + 1 ∈ S)) (state S L) = _
    simp [h1]
  rw [e, hs, step_smul, total_smul, total_step_false_base]

/-- The last part of the composition is 4. -/
theorem total_tail2 (S : Finset ℕ) (L c : ℕ) (hs : state S L = smul c (base L))
    (h1 : L + 1 ∉ S) (h2 : L + 2 ∉ S) : total (state S (L + 2)) = c * w4 L := by
  have e : state S (L + 2) = step false (step false (state S L)) := by
    show step (decide (L + 2 ∈ S)) (step (decide (L + 1 ∈ S)) (state S L)) = _
    simp [h1, h2]
  rw [e, hs, step_smul, step_smul, total_smul, w4]

/-- The last two parts of the composition are 4 and 4. -/
theorem total_tail6 (S : Finset ℕ) (L c : ℕ) (hs : state S L = smul c (base L))
    (h1 : L + 1 ∉ S) (h2 : L + 2 ∉ S) (h3 : L + 3 ∉ S) (h4 : L + 4 ∈ S) (h5 : L + 5 ∉ S)
    (h6 : L + 6 ∉ S) : total (state S (L + 6)) = c * w44 L := by
  have e : state S (L + 6) = step false (step false (step true (step false (step false
      (step false (state S L)))))) := by
    show step (decide (L + 6 ∈ S)) (step (decide (L + 5 ∈ S)) (step (decide (L + 4 ∈ S))
      (step (decide (L + 3 ∈ S)) (step (decide (L + 2 ∈ S)) (step (decide (L + 1 ∈ S))
        (state S L)))))) = _
    simp [h1, h2, h3, h4, h5, h6]
  rw [e, hs, step_smul, step_smul, step_smul, step_smul, step_smul, step_smul, total_smul, w44]

/-! ## The reverse of a permutation -/

theorem isPeak_mul_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ)
    (h : IsPeak (π * Fin.revPerm) i) : IsPeak π (n + 1 - i) ∧ 1 ≤ i ∧ i ≤ n := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨⟨Fin.rev c, Fin.rev b, Fin.rev a, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simpa using h5
  · simpa using h4

theorem mul_revPerm_mul_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π * Fin.revPerm * Fin.revPerm = π := by
  ext x
  simp

theorem peakCount_reverse_le (S S' : Finset ℕ) (n : ℕ) (hS' : S' ⊆ Icc 1 n)
    (h : ∀ i, 1 ≤ i → i ≤ n → (i ∈ S ↔ n + 1 - i ∈ S')) :
    peakCount S n ≤ peakCount S' n := by
  unfold peakCount
  refine Finset.card_le_card_of_injOn (fun π => π * Fin.revPerm) ?_ ?_
  · intro π hπ
    have hπ' : peakSet π = S := by simpa using hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    ext i
    constructor
    · intro hi
      have hi' : IsPeak (π * Fin.revPerm) i := (mem_filter.mp hi).2
      obtain ⟨hp, h1, h2⟩ := isPeak_mul_revPerm π i hi'
      have hmem : n + 1 - i ∈ S := by
        rw [← hπ']
        refine mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩
        obtain ⟨a, b, c, _, _, e3, _⟩ := hp
        have := c.isLt
        omega
      have := (h (n + 1 - i) (by omega) (by omega)).mp hmem
      rwa [show n + 1 - (n + 1 - i) = i by omega] at this
    · intro hi
      have hb := mem_Icc.mp (hS' hi)
      have hmem : n + 1 - i ∈ S := by
        apply (h (n + 1 - i) (by omega) (by omega)).mpr
        rwa [show n + 1 - (n + 1 - i) = i by omega]
      rw [← hπ'] at hmem
      have hp : IsPeak π (n + 1 - i) := (mem_filter.mp hmem).2
      rw [← mul_revPerm_mul_revPerm π] at hp
      have hp2 := (isPeak_mul_revPerm (π * Fin.revPerm) (n + 1 - i) hp).1
      rw [show n + 1 - (n + 1 - i) = i by omega] at hp2
      exact mem_filter.mpr ⟨mem_range.mpr (by
        obtain ⟨a, b, c, _, _, e3, _⟩ := hp2
        have := c.isLt
        omega), hp2⟩
  · intro π _ σ _ hπσ
    exact mul_right_cancel hπσ

/-- The reverse of a set `S ⊆ [n]` is the set of the numbers `n + 1 - i` for `i ∈ S`. A set and
its reverse have the same number of permutations. -/
theorem peakCount_reverse (S S' : Finset ℕ) (n : ℕ) (hS : S ⊆ Icc 1 n) (hS' : S' ⊆ Icc 1 n)
    (h : ∀ i, 1 ≤ i → i ≤ n → (i ∈ S ↔ n + 1 - i ∈ S')) :
    peakCount S n = peakCount S' n := by
  apply le_antisymm (peakCount_reverse_le S S' n hS' h)
  apply peakCount_reverse_le S' S n hS
  intro i h1 h2
  have := h (n + 1 - i) (by omega) (by omega)
  rw [show n + 1 - (n + 1 - i) = i by omega] at this
  exact this.symm

end PeakSets

end
