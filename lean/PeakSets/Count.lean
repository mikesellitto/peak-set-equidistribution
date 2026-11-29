module

public import PeakSets.DP

/-!
# The dynamic program is correct

The main theorem is `peakCount_eq_dpCount : peakCount S n = dpCount S n`.

The proof counts injective sequences `f : Fin (m + 1) → Fin N` with a given set `A` of values.
The sequence without its last entry is an injective sequence with the set of values
`A.erase (f (Fin.last m))`. This gives a bijection. The number of sequences depends only on the
rank of the last entry in `A`, and not on the set `A`. The proof is an induction on `m`.
-/

@[expose] public section

namespace PeakSets

open Finset

/-! ## Lists -/

theorem take_sum (l : List ℕ) (j : ℕ) : (l.take j).sum = ∑ i ∈ range j, l.getD i 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j => simp [Finset.sum_range_succ', ih, add_comm]

theorem list_sum (l : List ℕ) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  rw [← take_sum, List.take_length]

theorem drop_sum (l : List ℕ) (j : ℕ) (hj : j ≤ l.length) :
    (l.drop j).sum = ∑ i ∈ Ico j l.length, l.getD i 0 := by
  have h1 := List.sum_take_add_sum_drop l j
  have h2 := take_sum l j
  have h3 := list_sum l
  have h4 := Finset.sum_range_add_sum_Ico (fun i => l.getD i 0) hj
  omega

theorem getD_map_range (g : ℕ → ℕ) (n j : ℕ) (hj : j < n) :
    ((List.range n).map g).getD j 0 = g j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem step_length (b : Bool) (s : List ℕ × List ℕ) :
    (step b s).1.length = s.1.length + 1 ∧ (step b s).2.length = s.1.length + 1 := by
  simp [step]

theorem state_length (S : Finset ℕ) (m : ℕ) :
    (state S m).1.length = m + 1 ∧ (state S m).2.length = m + 1 := by
  induction m with
  | zero => simp [state]
  | succ m ih =>
    have h := step_length (decide (m + 1 ∈ S)) (state S m)
    rw [ih.1] at h
    exact h

/-! ## Sums over ranks -/

section Rank

variable {N : ℕ}

/-- The rank of `x` in `B`: the number of elements of `B` that are less than `x`. -/
def rank (B : Finset (Fin N)) (x : Fin N) : ℕ := #{z ∈ B | z < x}

theorem rank_lt_rank {B : Finset (Fin N)} {y y' : Fin N} (hy : y ∈ B) (h : y < y') :
    rank B y < rank B y' := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [hy, h], by simp⟩
  · intro z hz
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩

theorem rank_le_rank {B : Finset (Fin N)} {y y' : Fin N} (h : y ≤ y') :
    rank B y ≤ rank B y' := by
  apply Finset.card_le_card
  intro z hz
  simp only [mem_filter] at hz ⊢
  exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩

theorem rank_lt_card {B : Finset (Fin N)} {y : Fin N} (hy : y ∈ B) : rank B y < #B := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
  exact ⟨y, hy, by simp⟩

theorem image_rank (B : Finset (Fin N)) : B.image (rank B) = range #B := by
  have hinj : Set.InjOn (rank B) B := by
    intro y hy y' hy' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd h (rank_lt_rank hy h1).ne
    · exact absurd h (rank_lt_rank hy' h1).ne'
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (rank_lt_card hy)
  · rw [card_image_of_injOn hinj, card_range]

theorem sum_rank (B : Finset (Fin N)) (φ : ℕ → ℕ) :
    ∑ y ∈ B, φ (rank B y) = ∑ i ∈ range #B, φ i := by
  have hinj : Set.InjOn (rank B) B := by
    intro y hy y' hy' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd h (rank_lt_rank hy h1).ne
    · exact absurd h (rank_lt_rank hy' h1).ne'
  rw [← image_rank, sum_image hinj]

theorem lt_iff_rank_lt {B : Finset (Fin N)} {x y : Fin N} (hy : y ∈ B) :
    y < x ↔ rank B y < rank B x := by
  constructor
  · exact rank_lt_rank hy
  · intro h
    by_contra hlt
    exact absurd (rank_le_rank (B := B) (not_lt.mp hlt)) (not_le.mpr h)

theorem sum_rank_ite (B : Finset (Fin N)) (x : Fin N) (p q : ℕ → ℕ) :
    ∑ y ∈ B, (if y < x then p (rank B y) else q (rank B y)) =
      ∑ i ∈ range #B, (if i < rank B x then p i else q i) := by
  rw [← sum_rank B (fun i => if i < rank B x then p i else q i)]
  refine sum_congr rfl fun y hy => ?_
  exact if_congr (lt_iff_rank_lt hy) rfl rfl

theorem rank_erase (A : Finset (Fin N)) (x : Fin N) : rank (A.erase x) x = rank A x := by
  unfold rank
  congr 1
  ext z
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨h'.ne, h⟩, h'⟩

theorem sum_range_ite_lt (p : ℕ → ℕ) (j n : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range n, (if i < j then p i else 0) = ∑ i ∈ range j, p i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

theorem sum_range_ite_not_lt (q : ℕ → ℕ) (j n : ℕ) :
    ∑ i ∈ range n, (if i < j then 0 else q i) = ∑ i ∈ Ico j n, q i := by
  have h : ∀ i, (if i < j then 0 else q i) = if ¬ i < j then q i else 0 := by
    intro i
    by_cases hi : i < j <;> simp [hi]
  simp only [h]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega

end Rank

/-! ## Sequences -/

section Seq

variable {N : ℕ}

/-- The index `i` is a peak of the sequence `f`. The index counts from 1. -/
def SeqPeak {m : ℕ} (f : Fin m → Fin N) (i : ℕ) : Prop :=
  ∃ a b c : Fin m, (a : ℕ) + 1 = b ∧ (b : ℕ) + 1 = c ∧ (b : ℕ) + 1 = i ∧ f a < f b ∧ f c < f b

/-- The peaks of `f` agree with `S` at all indices less than the length of `f`. -/
def Good (S : Finset ℕ) {m : ℕ} (f : Fin m → Fin N) : Prop :=
  ∀ i < m, (i ∈ S ↔ SeqPeak f i)

open Classical in
/-- The last step of `f` is an ascent. -/
noncomputable def lastUp {m : ℕ} (f : Fin (m + 1) → Fin N) : Bool :=
  decide (∃ a : Fin (m + 1), (a : ℕ) + 1 = m ∧ f a < f (Fin.last m))

theorem seqPeak_init {m : ℕ} (f : Fin (m + 1) → Fin N) {i : ℕ} (hi : i < m) :
    SeqPeak f i ↔ SeqPeak (fun j : Fin m => f j.castSucc) i := by
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5⟩
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, h1, h2, h3, h4, h5⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5⟩
    exact ⟨a.castSucc, b.castSucc, c.castSucc, h1, h2, h3, h4, h5⟩

theorem seqPeak_last {m : ℕ} (f : Fin (m + 2) → Fin N) :
    SeqPeak f (m + 1) ↔
      lastUp (fun j : Fin (m + 1) => f j.castSucc) = true ∧
        f (Fin.last (m + 1)) < f (Fin.last m).castSucc := by
  simp only [lastUp, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5⟩
    have hb : b = (Fin.last m).castSucc := Fin.ext (by simp; omega)
    have hc : c = Fin.last (m + 1) := Fin.ext (by simp; omega)
    rw [hb] at h4 h5
    rw [hc] at h5
    refine ⟨⟨⟨a, by omega⟩, ?_, h4⟩, h5⟩
    show (a : ℕ) + 1 = m
    omega
  · rintro ⟨⟨a, h1, h4⟩, h5⟩
    exact ⟨a.castSucc, (Fin.last m).castSucc, Fin.last (m + 1), by simpa using h1, by simp,
      by simp, h4, h5⟩

theorem lastUp_succ {m : ℕ} (f : Fin (m + 2) → Fin N) :
    lastUp f = decide (f (Fin.last m).castSucc < f (Fin.last (m + 1))) := by
  simp only [lastUp, decide_eq_decide]
  constructor
  · rintro ⟨a, h1, h2⟩
    have ha : a = (Fin.last m).castSucc := Fin.ext (by simp; omega)
    rw [ha] at h2
    exact h2
  · intro h
    exact ⟨(Fin.last m).castSucc, by simp, h⟩

theorem good_succ (S : Finset ℕ) {m : ℕ} (f : Fin (m + 2) → Fin N) :
    Good S f ↔ Good S (fun j : Fin (m + 1) => f j.castSucc) ∧
      (m + 1 ∈ S ↔ (lastUp (fun j : Fin (m + 1) => f j.castSucc) = true ∧
        f (Fin.last (m + 1)) < f (Fin.last m).castSucc)) := by
  unfold Good
  rw [Nat.forall_lt_succ_right, seqPeak_last]
  refine and_congr (forall₂_congr fun i hi => ?_) Iff.rfl
  rw [seqPeak_init f hi]

theorem inj_image_succ {m : ℕ} (f : Fin (m + 2) → Fin N) (A : Finset (Fin N))
    (hx : f (Fin.last (m + 1)) ∈ A) :
    (Function.Injective f ∧ univ.image f = A) ↔
      (Function.Injective (fun j : Fin (m + 1) => f j.castSucc) ∧
        univ.image (fun j : Fin (m + 1) => f j.castSucc) = A.erase (f (Fin.last (m + 1)))) := by
  have hf : (Fin.snoc (α := fun _ => Fin N) (fun j : Fin (m + 1) => f j.castSucc)
      (f (Fin.last (m + 1))) : Fin (m + 2) → Fin N) = f := Fin.snoc_init_self f
  have hinj : Function.Injective f ↔ Function.Injective (fun j : Fin (m + 1) => f j.castSucc) ∧
      f (Fin.last (m + 1)) ∉ Set.range (fun j : Fin (m + 1) => f j.castSucc) := by
    have h := Fin.snoc_injective_iff (x₀ := f (Fin.last (m + 1)))
      (x := fun j : Fin (m + 1) => f j.castSucc)
    rwa [hf] at h
  have himg : univ.image f =
      insert (f (Fin.last (m + 1))) (univ.image (fun j : Fin (m + 1) => f j.castSucc)) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert]
    rw [Fin.exists_fin_succ']
    constructor
    · rintro (⟨a, ha⟩ | h)
      · exact Or.inr ⟨a, ha⟩
      · exact Or.inl h.symm
    · rintro (h | ⟨a, ha⟩)
      · exact Or.inr h.symm
      · exact Or.inl ⟨a, ha⟩
  constructor
  · rintro ⟨hi, hA⟩
    obtain ⟨hg, hx'⟩ := hinj.mp hi
    refine ⟨hg, ?_⟩
    rw [← hA, himg, erase_insert]
    simpa using hx'
  · rintro ⟨hg, hB⟩
    have hx' : f (Fin.last (m + 1)) ∉ Set.range (fun j : Fin (m + 1) => f j.castSucc) := by
      intro h
      have h2 : f (Fin.last (m + 1)) ∈ univ.image (fun j : Fin (m + 1) => f j.castSucc) := by
        simpa using h
      rw [hB] at h2
      exact notMem_erase _ _ h2
    exact ⟨hinj.mpr ⟨hg, hx'⟩, by rw [himg, hB, insert_erase hx]⟩

open Classical in
/-- The injective sequences of length `m + 1` with the set of values `A` and the last entry `x`
whose peaks agree with `S`. -/
noncomputable def Seqs (S : Finset ℕ) (m : ℕ) (A : Finset (Fin N)) (x : Fin N) :
    Finset (Fin (m + 1) → Fin N) :=
  univ.filter fun f => (Function.Injective f ∧ univ.image f = A) ∧ f (Fin.last m) = x ∧ Good S f

open Classical in
/-- The number of sequences in `Seqs S m A x` with `lastUp f = u`. -/
noncomputable def cnt (S : Finset ℕ) (m : ℕ) (A : Finset (Fin N)) (x : Fin N) (u : Bool) : ℕ :=
  #{f ∈ Seqs S m A x | lastUp f = u}

/-- The condition on a shorter sequence with last entry `y` and flag `u'`, such that the sequence
with the new last entry `x` has the flag `u` and agrees with `S` at the index `m + 1`. -/
def Cond (S : Finset ℕ) (m : ℕ) (x y : Fin N) (u u' : Bool) : Prop :=
  decide (y < x) = u ∧ (m + 1 ∈ S ↔ (u' = true ∧ x < y))

open Classical in
theorem mem_fiber_iff (S : Finset ℕ) (m : ℕ) (A : Finset (Fin N)) (x y : Fin N) (hx : x ∈ A)
    (u : Bool) (f : Fin (m + 2) → Fin N) :
    f ∈ {f ∈ {f ∈ Seqs S (m + 1) A x | lastUp f = u} | f (Fin.last m).castSucc = y} ↔
      f (Fin.last (m + 1)) = x ∧ ((fun j : Fin (m + 1) => f j.castSucc) ∈ Seqs S m (A.erase x) y ∧
        Cond S m x y u (lastUp (fun j : Fin (m + 1) => f j.castSucc))) := by
  simp only [Seqs, mem_filter, mem_univ, true_and, Cond]
  constructor
  · rintro ⟨⟨⟨hIA, hl, hG⟩, hu⟩, hp⟩
    have hxA : f (Fin.last (m + 1)) ∈ A := by rw [hl]; exact hx
    have h1 := (inj_image_succ f A hxA).mp hIA
    rw [hl] at h1
    have h2 := (good_succ S f).mp hG
    rw [hl, hp] at h2
    rw [lastUp_succ, hp, hl] at hu
    exact ⟨hl, ⟨h1, hp, h2.1⟩, hu, h2.2⟩
  · rintro ⟨hl, ⟨h1, hp, hG⟩, hu, hS⟩
    have hp' : f (Fin.last m).castSucc = y := hp
    have hxA : f (Fin.last (m + 1)) ∈ A := by rw [hl]; exact hx
    refine ⟨⟨⟨?_, hl, ?_⟩, ?_⟩, hp'⟩
    · rw [inj_image_succ f A hxA, hl]
      exact h1
    · rw [good_succ, hl, hp']
      exact ⟨hG, hS⟩
    · rw [lastUp_succ, hp', hl]
      exact hu

open Classical in
theorem card_fiber (S : Finset ℕ) (m : ℕ) (A : Finset (Fin N)) (x y : Fin N) (hx : x ∈ A)
    (u : Bool) :
    #{f ∈ {f ∈ Seqs S (m + 1) A x | lastUp f = u} | f (Fin.last m).castSucc = y} =
      #{g ∈ Seqs S m (A.erase x) y | Cond S m x y u (lastUp g)} := by
  have hinit : ∀ g : Fin (m + 1) → Fin N,
      (fun j : Fin (m + 1) => (Fin.snoc (α := fun _ => Fin N) g x : Fin (m + 2) → Fin N)
        j.castSucc) = g := by
    intro g
    funext j
    simp
  refine Finset.card_bij' (fun f _ => fun j : Fin (m + 1) => f j.castSucc)
    (fun g _ => (Fin.snoc (α := fun _ => Fin N) g x : Fin (m + 2) → Fin N)) ?_ ?_ ?_ ?_
  · intro f hf
    exact mem_filter.mpr ((mem_fiber_iff S m A x y hx u f).mp hf).2
  · intro g hg
    rw [mem_fiber_iff S m A x y hx u]
    refine ⟨by simp, ?_⟩
    rw [hinit]
    exact mem_filter.mp hg
  · intro f hf
    have hl := ((mem_fiber_iff S m A x y hx u f).mp hf).1
    rw [← hl]
    exact Fin.snoc_init_self f
  · intro g _
    exact hinit g

open Classical in
theorem card_filter_bool {α : Type*} (T : Finset α) (b : α → Bool) (C : Bool → Prop) :
    #{t ∈ T | C (b t)} =
      (if C true then #{t ∈ T | b t = true} else 0) +
        (if C false then #{t ∈ T | b t = false} else 0) := by
  have key : ∀ t, (if C (b t) then 1 else 0) =
      (if C true then (if b t = true then 1 else 0) else 0) +
        (if C false then (if b t = false then 1 else 0) else 0) := by
    intro t
    cases hb : b t <;> by_cases h1 : C true <;> by_cases h2 : C false <;> simp [h1, h2]
  rw [card_filter]
  simp only [key]
  rw [sum_add_distrib]
  congr 1
  · by_cases h1 : C true
    · simp only [h1, ↓reduceIte, card_filter]
    · simp [h1]
  · by_cases h2 : C false
    · simp only [h2, ↓reduceIte, card_filter]
    · simp [h2]

theorem cond_sum (S : Finset ℕ) (m : ℕ) (x y : Fin N) (hne : y ≠ x) (u : Bool) (a d : ℕ)
    [Decidable (Cond S m x y u true)] [Decidable (Cond S m x y u false)] :
    (if Cond S m x y u true then a else 0) + (if Cond S m x y u false then d else 0) =
      if y < x then (if u then (if decide (m + 1 ∈ S) then 0 else a + d) else 0)
      else (if u then 0 else (if decide (m + 1 ∈ S) then a else d)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : ¬ x < y := lt_asymm h
    cases u <;> by_cases hb : m + 1 ∈ S <;> simp [Cond, h, h', hb]
  · have h' : ¬ y < x := lt_asymm h
    cases u <;> by_cases hb : m + 1 ∈ S <;> simp [Cond, h, h', hb]

open Classical in
theorem cnt_succ (S : Finset ℕ) (m : ℕ) (A : Finset (Fin N)) (x : Fin N) (hx : x ∈ A) (u : Bool) :
    cnt S (m + 1) A x u = ∑ y ∈ A.erase x,
      ((if Cond S m x y u true then cnt S m (A.erase x) y true else 0) +
        (if Cond S m x y u false then cnt S m (A.erase x) y false else 0)) := by
  unfold cnt
  rw [card_eq_sum_card_fiberwise (f := fun f => f (Fin.last m).castSucc) (t := A.erase x)]
  · refine sum_congr rfl fun y _ => ?_
    rw [card_fiber S m A x y hx u, card_filter_bool]
  · intro f hf
    have hf' := mem_coe.mp hf
    simp only [Seqs, mem_filter, mem_univ, true_and] at hf'
    obtain ⟨⟨⟨hinj, himg⟩, hl, _⟩, _⟩ := hf'
    rw [mem_coe, mem_erase]
    constructor
    · rw [← hl]
      intro h
      exact absurd (hinj h) (Fin.castSucc_lt_last _).ne
    · rw [← himg]
      exact mem_image_of_mem f (mem_univ _)

open Classical in
theorem cnt_zero (S : Finset ℕ) (x : Fin N) (u : Bool) :
    cnt S 0 {x} x u = (if u then [0] else [if 0 ∈ S then 0 else 1]).getD 0 0 := by
  have hup : ∀ f : Fin 1 → Fin N, lastUp f = false := by
    intro f
    simp only [lastUp, decide_eq_false_iff_not]
    rintro ⟨a, h, _⟩
    omega
  have hgood : ∀ f : Fin 1 → Fin N, Good S f ↔ 0 ∉ S := by
    intro f
    unfold Good
    constructor
    · intro h h0
      obtain ⟨a, b, c, _, _, h3, _⟩ := (h 0 (by omega)).mp h0
      omega
    · intro h i hi
      have hi0 : i = 0 := by omega
      subst hi0
      constructor
      · intro h0
        exact absurd h0 h
      · rintro ⟨a, b, c, _, _, h3, _⟩
        omega
  have hset : ∀ f : Fin 1 → Fin N,
      ((Function.Injective f ∧ univ.image f = {x}) ∧ f (Fin.last 0) = x ∧ Good S f) ↔
        (f = fun _ => x) ∧ 0 ∉ S := by
    intro f
    rw [hgood]
    constructor
    · rintro ⟨_, hl, h0⟩
      refine ⟨?_, h0⟩
      funext j
      rw [Subsingleton.elim j (Fin.last 0)]
      exact hl
    · rintro ⟨rfl, h0⟩
      refine ⟨⟨Function.injective_of_subsingleton _, ?_⟩, rfl, h0⟩
      ext z
      simp [eq_comm]
  have hfil : (univ.filter fun f : Fin 1 → Fin N =>
      (Function.Injective f ∧ univ.image f = {x}) ∧ f (Fin.last 0) = x ∧ Good S f) =
      if 0 ∈ S then ∅ else {fun _ => x} := by
    ext f
    rw [mem_filter]
    simp only [mem_univ, true_and]
    rw [hset f]
    by_cases h0 : 0 ∈ S <;> simp [h0]
  unfold cnt Seqs
  rw [hfil]
  cases u <;> by_cases h0 : 0 ∈ S <;> simp [h0, hup]

/-- The number of sequences depends only on the rank of the last entry. The state of the dynamic
program gives the number. -/
theorem cnt_eq (S : Finset ℕ) (m : ℕ) : ∀ (A : Finset (Fin N)) (x : Fin N), x ∈ A → #A = m + 1 →
    ∀ u : Bool, cnt S m A x u =
      (if u then (state S m).1 else (state S m).2).getD (rank A x) 0 := by
  induction m with
  | zero =>
    intro A x hx hA u
    obtain ⟨z, rfl⟩ := card_eq_one.mp hA
    have hxz : x = z := by simpa using hx
    subst hxz
    have hr : rank ({x} : Finset (Fin N)) x = 0 := by simp [rank]
    rw [cnt_zero, hr]
    cases u <;> simp [state]
  | succ m ih =>
    intro A x hx hA u
    have hB : #(A.erase x) = m + 1 := by rw [card_erase_of_mem hx, hA]; rfl
    have hlen := state_length S m
    have hj : rank A x ≤ m + 1 := by
      rw [← rank_erase, ← hB]
      exact card_le_card (filter_subset _ _)
    classical
    rw [cnt_succ S m A x hx u]
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun i => if u then (if decide (m + 1 ∈ S) then 0 else
        (state S m).1.getD i 0 + (state S m).2.getD i 0) else 0 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, q = fun i => if u then 0 else
        (if decide (m + 1 ∈ S) then (state S m).1.getD i 0 else (state S m).2.getD i 0) := ⟨_, rfl⟩
    have hstep : ∀ y ∈ A.erase x,
        ((if Cond S m x y u true then cnt S m (A.erase x) y true else 0) +
          (if Cond S m x y u false then cnt S m (A.erase x) y false else 0)) =
        if y < x then p (rank (A.erase x) y) else q (rank (A.erase x) y) := by
      intro y hy
      rw [ih (A.erase x) y hy hB true, ih (A.erase x) y hy hB false, hp, hq]
      exact cond_sum S m x y (ne_of_mem_erase hy) u _ _
    rw [sum_congr rfl hstep, sum_rank_ite (A.erase x) x p q, hB, rank_erase]
    subst hp hq
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sum_range_ite_not_lt]
      simp only [state, step]
      rw [getD_map_range _ _ _ (by omega)]
      by_cases hb : m + 1 ∈ S
      · simp only [hb, decide_true, ↓reduceIte]
        rw [drop_sum _ _ (by omega), hlen.1]
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [drop_sum _ _ (by omega), hlen.2]
    · simp only [↓reduceIte]
      rw [sum_range_ite_lt _ _ _ hj]
      simp only [state, step]
      rw [getD_map_range _ _ _ (by omega)]
      by_cases hb : m + 1 ∈ S
      · simp [hb]
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [take_sum, take_sum, sum_add_distrib]

end Seq

/-! ## Permutations -/

theorem peakSet_eq_iff {m : ℕ} (S : Finset ℕ) (π : Equiv.Perm (Fin (m + 1))) :
    peakSet π = S ↔ (∀ i ∈ S, i < m + 1) ∧ Good S (⇑π) := by
  constructor
  · rintro rfl
    constructor
    · intro i hi
      exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi
      simp only [peakSet, mem_filter, mem_range, hi, true_and]
      exact Iff.rfl
  · rintro ⟨hlt, hG⟩
    ext i
    simp only [peakSet, mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hp⟩
      exact (hG i hi).mpr hp
    · intro h
      exact ⟨hlt i h, (hG i (hlt i h)).mp h⟩

open Classical in
theorem card_good (S : Finset ℕ) (m : ℕ) :
    #{π : Equiv.Perm (Fin (m + 1)) | Good S (⇑π)} =
      (state S m).1.sum + (state S m).2.sum := by
  have h1 : #{π : Equiv.Perm (Fin (m + 1)) | Good S (⇑π)} =
      #{f : Fin (m + 1) → Fin (m + 1) | Function.Injective f ∧ Good S f} := by
    refine Finset.card_bij (fun π _ => ⇑π) ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      exact ⟨π.injective, hπ⟩
    · intro π _ σ _ h
      exact DFunLike.coe_injective h
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      refine ⟨Equiv.ofBijective f ⟨hf.1, Finite.injective_iff_surjective.mp hf.1⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact hf.2
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin (m + 1) → Fin (m + 1)),
      T = univ.filter fun f => Function.Injective f ∧ Good S f := ⟨_, rfl⟩
  have h2 : ∀ x : Fin (m + 1),
      #(T.filter fun f => f (Fin.last m) = x) = cnt S m univ x true + cnt S m univ x false := by
    intro x
    have h3 : (T.filter fun f => f (Fin.last m) = x) = Seqs S m univ x := by
      ext f
      rw [hT, Seqs, mem_filter, mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨⟨hi, hG⟩, hl⟩
        exact ⟨⟨hi, image_univ_of_surjective (Finite.injective_iff_surjective.mp hi)⟩, hl, hG⟩
      · rintro ⟨⟨hi, _⟩, hl, hG⟩
        exact ⟨⟨hi, hG⟩, hl⟩
    rw [h3]
    have h4 := card_filter_bool (Seqs S m (univ : Finset (Fin (m + 1))) x) lastUp (fun _ => True)
    simp only [↓reduceIte] at h4
    refine Eq.trans ?_ h4
    congr 1
    ext f
    simp only [mem_filter, and_true]
  rw [h1, ← hT, card_eq_sum_card_fiberwise (f := fun f => f (Fin.last m)) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  have hcard : #(univ : Finset (Fin (m + 1))) = m + 1 := by simp
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, φ = fun i => (state S m).1.getD i 0 + (state S m).2.getD i 0 :=
    ⟨_, rfl⟩
  have h5 : ∀ x ∈ (univ : Finset (Fin (m + 1))),
      #(T.filter fun f => f (Fin.last m) = x) = φ (rank univ x) := by
    intro x hx
    rw [h2, cnt_eq S m univ x hx hcard true, cnt_eq S m univ x hx hcard false, hφ]
    simp
  rw [sum_congr rfl h5, sum_rank univ φ, hcard, hφ, sum_add_distrib, list_sum, list_sum,
    (state_length S m).1, (state_length S m).2]

/-- **The dynamic program gives the number of permutations with peak set `S`.** -/
theorem peakCount_eq_dpCount (S : Finset ℕ) (n : ℕ) : peakCount S n = dpCount S n := by
  cases n with
  | zero =>
    have h : ∀ π : Equiv.Perm (Fin 0), peakSet π = ∅ := by
      intro π
      simp [peakSet]
    by_cases hS : S = ∅
    · simp [peakCount, dpCount, h, hS]
    · have hS' : ¬ (∅ : Finset ℕ) = S := fun h' => hS h'.symm
      simp [peakCount, dpCount, h, hS, hS']
  | succ m =>
    rw [show dpCount S (m + 1) =
      (if ∀ i ∈ S, i < m + 1 then (state S m).1.sum + (state S m).2.sum else 0) from rfl]
    unfold peakCount
    by_cases hlt : ∀ i ∈ S, i < m + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ← card_good]
      congr 1
      ext π
      simp only [mem_filter, mem_univ, true_and]
      rw [peakSet_eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), card_eq_zero, filter_eq_empty_iff]
      intro π _ h
      exact hlt ((peakSet_eq_iff S π).mp h).1

end PeakSets

end
