import Mathlib
import Target


theorem EF.g_eq (w : List ℕ) (i : ℕ) (hi : i < w.length) : w.getD i 0 = w[i] :=
  List.getD_eq_getElem w 0 hi

theorem EF.g_mem (w : List ℕ) (i : ℕ) (hi : i < w.length) : w.getD i 0 ∈ w := by
  rw [EF.g_eq w i hi]; exact List.getElem_mem hi

theorem EF.idx_lt (w : List ℕ) (x : ℕ) (hx : x ∈ w) : w.idxOf x < w.length :=
  List.idxOf_lt_length_of_mem hx

theorem EF.idx_get (w : List ℕ) (x : ℕ) (hx : x ∈ w) : w.getD (w.idxOf x) 0 = x := by
  rw [EF.g_eq w _ (EF.idx_lt w x hx)]
  exact List.getElem_idxOf _

theorem EF.idx_unique (w : List ℕ) (hnd : w.Nodup) (x : ℕ) (i : ℕ) (hi : i < w.length)
    (h : w.getD i 0 = x) : w.idxOf x = i := by
  have hx : x ∈ w := h ▸ EF.g_mem w i hi
  have h1 := EF.idx_lt w x hx
  have h2 := EF.idx_get w x hx
  rw [EF.g_eq w _ h1] at h2
  rw [EF.g_eq w i hi] at h
  exact hnd.getElem_inj_iff.mp (h2.trans h.symm)

theorem EF.chain (v : ℕ → ℕ) (R : ℕ) (h : ∀ r, 1 ≤ r → r < R → v r < v (r + 1)) :
    ∀ a b, 1 ≤ a → a < b → b ≤ R → v a < v b := by
  intro a b ha hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a b with hlt | hge
    · have h1 := ih hlt (by omega)
      have h2 := h b (by omega) (by omega)
      omega
    · have hab' : a = b := by omega
      subst hab'
      exact h a ha (by omega)

theorem EF.perm_facts (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 n)) :
    w.length = n ∧ w.Nodup ∧ ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ n := by
  refine ⟨?_, hp.nodup_iff.mpr (List.nodup_range' ), ?_⟩
  · rw [hp.length_eq, List.length_range']
  · intro x
    rw [hp.mem_iff, List.mem_range'_1]
    omega

theorem EF.sorted_pair (L : List ℕ) (hs : L.Pairwise (· < ·)) (a b : ℕ) (ha : a < L.length)
    (hb : b < L.length) (hab : a < b) : L[a] < L[b] :=
  (List.pairwise_iff_getElem.mp hs) a b ha hb hab

theorem EF.sorted_sublist (L l : List ℕ) (hs : L.Pairwise (· < ·)) (h : List.Sublist l L) :
    l.Pairwise (· < ·) :=
  hs.sublist h


-- position a lies in the initial segment ending at a
theorem EF.single_take (w : List ℕ) (a : ℕ) (ha : a < w.length) :
    List.Sublist [w.getD a 0] (w.take (a + 1)) := by
  rw [EF.g_eq w a ha, ← List.take_concat_get' w a ha]
  exact List.sublist_append_right _ _

theorem EF.take_take (w : List ℕ) (a b : ℕ) (h : a ≤ b) : List.Sublist (w.take a) (w.take b) :=
  (List.take_sublist_take_left h)

theorem EF.pair_at (w : List ℕ) (i j : ℕ) (hij : i < j) (hj : j < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0] w := by
  have h1 : List.Sublist [w.getD i 0] (w.take j) :=
    (EF.single_take w i (by omega)).trans (List.take_sublist_take_left (by omega))
  have h2 : [w.getD i 0, w.getD j 0] = [w.getD i 0] ++ [w.getD j 0] := rfl
  rw [h2]
  have h3 : List.Sublist ([w.getD i 0] ++ [w.getD j 0]) (w.take j ++ [w.getD j 0]) :=
    h1.append (List.Sublist.refl _)
  refine h3.trans ?_
  have hj' : j < w.length := hj
  have : w.take (j + 1) = w.take j ++ [w.getD j 0] := by
    rw [EF.g_eq w j hj, List.take_concat_get' w j hj]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.triple_at (w : List ℕ) (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0] w := by
  have h1 : List.Sublist [w.getD i 0, w.getD j 0] (w.take k) := by
    -- pair within initial segment of length k
    have hpair := EF.pair_at (w.take k) i j hij (by rw [List.length_take]; omega)
    have e1 : (w.take k).getD i 0 = w.getD i 0 := by
      rw [EF.g_eq _ i (by rw [List.length_take]; omega), EF.g_eq w i (by omega)]
      simp
    have e2 : (w.take k).getD j 0 = w.getD j 0 := by
      rw [EF.g_eq _ j (by rw [List.length_take]; omega), EF.g_eq w j (by omega)]
      simp
    rw [e1, e2] at hpair
    exact hpair
  have h2 : [w.getD i 0, w.getD j 0, w.getD k 0] = [w.getD i 0, w.getD j 0] ++ [w.getD k 0] := rfl
  rw [h2]
  have h3 := h1.append (List.Sublist.refl [w.getD k 0])
  refine h3.trans ?_
  have : w.take (k + 1) = w.take k ++ [w.getD k 0] := by
    rw [EF.g_eq w k hk, List.take_concat_get' w k hk]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.quad_at (w : List ℕ) (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : l < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] w := by
  have h1 : List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0] (w.take l) := by
    have ht := EF.triple_at (w.take l) i j k hij hjk (by rw [List.length_take]; omega)
    have e : ∀ a, a < l → (w.take l).getD a 0 = w.getD a 0 := by
      intro a ha
      rw [EF.g_eq _ a (by rw [List.length_take]; omega), EF.g_eq w a (by omega)]
      simp
    rw [e i (by omega), e j (by omega), e k (by omega)] at ht
    exact ht
  have h2 : [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] =
      [w.getD i 0, w.getD j 0, w.getD k 0] ++ [w.getD l 0] := rfl
  rw [h2]
  refine (h1.append (List.Sublist.refl [w.getD l 0])).trans ?_
  have : w.take (l + 1) = w.take l ++ [w.getD l 0] := by
    rw [EF.g_eq w l hl, List.take_concat_get' w l hl]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.extract (l w : List ℕ) (h : List.Sublist l w) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ ix, ix < l.length → f ix < w.length ∧ l[ix]? = some (w.getD (f ix) 0) := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp h
  refine ⟨f, f.strictMono, ?_⟩
  intro ix hix
  have := hf ix
  simp [List.getElem?_eq_getElem hix] at this
  have hs : some (l[ix]'hix) = w[(f ix)]? := this
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs.symm
  refine ⟨hlt, ?_⟩
  rw [EF.g_eq w (f ix) hlt]
  rw [List.getElem?_eq_getElem hix]
  simp [heq]

theorem EF.extract3 (w : List ℕ) (a b c : ℕ) (h : List.Sublist [a, b, c] w) :
    ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD i 0 = a ∧ w.getD j 0 = b ∧ w.getD k 0 = c := by
  obtain ⟨f, hf, hget⟩ := EF.extract [a, b, c] w h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  have h2 := hget 2 (by simp)
  simp at h0 h1 h2
  refine ⟨f 0, f 1, f 2, hf (by omega), hf (by omega), h2.1, ?_, ?_, ?_⟩
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.2.symm

theorem EF.extract4 (w : List ℕ) (a b c d : ℕ) (h : List.Sublist [a, b, c, d] w) :
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
      w.getD i 0 = a ∧ w.getD j 0 = b ∧ w.getD k 0 = c ∧ w.getD l 0 = d := by
  obtain ⟨f, hf, hget⟩ := EF.extract [a, b, c, d] w h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  have h2 := hget 2 (by simp)
  have h3 := hget 3 (by simp)
  simp at h0 h1 h2 h3
  refine ⟨f 0, f 1, f 2, f 3, hf (by omega), hf (by omega), hf (by omega), h3.1, ?_, ?_, ?_, ?_⟩
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.2.symm
  · exact h3.2.symm

def EF.Has321 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧
    w.getD k 0 < w.getD j 0 ∧ w.getD j 0 < w.getD i 0

def EF.Has1243 (w : List ℕ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
    w.getD i 0 < w.getD j 0 ∧ w.getD j 0 < w.getD l 0 ∧ w.getD l 0 < w.getD k 0

def EF.Has2134 (w : List ℕ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
    w.getD j 0 < w.getD i 0 ∧ w.getD i 0 < w.getD k 0 ∧ w.getD k 0 < w.getD l 0

theorem EF.occurs321_iff (w : List ℕ) : EggeFishburnEq38.occurs [3, 2, 1] w ↔ EF.Has321 w := by
  have hr : ([3, 2, 1] : List ℕ).foldr max 0 = 3 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [3, 2, 1].map v = [v 3, v 2, v 1] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, hij, hjk, hk, hi', hj', hk'⟩ := EF.extract3 w _ _ _ hsub
    refine ⟨i, j, k, hij, hjk, hk, ?_, ?_⟩
    · rw [hk', hj']; exact hmono 1 (by omega) (by omega)
    · rw [hj', hi']; exact hmono 2 (by omega) (by omega)
  · rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
    refine ⟨fun r => if r = 1 then w.getD k 0 else if r = 2 then w.getD j 0 else w.getD i 0,
      ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [3, 2, 1].map (fun r => if r = 1 then w.getD k 0 else if r = 2 then w.getD j 0 else w.getD i 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0] := by simp
      rw [e]
      exact EF.triple_at w i j k hij hjk hk

theorem EF.occurs1243_iff (w : List ℕ) : EggeFishburnEq38.occurs [1, 2, 4, 3] w ↔ EF.Has1243 w := by
  have hr : ([1, 2, 4, 3] : List ℕ).foldr max 0 = 4 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [1, 2, 4, 3].map v = [v 1, v 2, v 4, v 3] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi', hj', hk', hl'⟩ := EF.extract4 w _ _ _ _ hsub
    refine ⟨i, j, k, l, hij, hjk, hkl, hl, ?_, ?_, ?_⟩
    · rw [hi', hj']; exact hmono 1 (by omega) (by omega)
    · rw [hj', hl']; exact EF.chain v 4 hmono 2 3 (by omega) (by omega) (by omega)
    · rw [hl', hk']; exact hmono 3 (by omega) (by omega)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨fun r => if r = 1 then w.getD i 0 else if r = 2 then w.getD j 0 else
      if r = 3 then w.getD l 0 else w.getD k 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [1, 2, 4, 3].map (fun r => if r = 1 then w.getD i 0 else if r = 2 then w.getD j 0 else
          if r = 3 then w.getD l 0 else w.getD k 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] := by simp
      rw [e]
      exact EF.quad_at w i j k l hij hjk hkl hl

theorem EF.occurs2134_iff (w : List ℕ) : EggeFishburnEq38.occurs [2, 1, 3, 4] w ↔ EF.Has2134 w := by
  have hr : ([2, 1, 3, 4] : List ℕ).foldr max 0 = 4 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [2, 1, 3, 4].map v = [v 2, v 1, v 3, v 4] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi', hj', hk', hl'⟩ := EF.extract4 w _ _ _ _ hsub
    refine ⟨i, j, k, l, hij, hjk, hkl, hl, ?_, ?_, ?_⟩
    · rw [hj', hi']; exact hmono 1 (by omega) (by omega)
    · rw [hi', hk']; exact hmono 2 (by omega) (by omega)
    · rw [hk', hl']; exact hmono 3 (by omega) (by omega)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨fun r => if r = 1 then w.getD j 0 else if r = 2 then w.getD i 0 else
      if r = 3 then w.getD k 0 else w.getD l 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [2, 1, 3, 4].map (fun r => if r = 1 then w.getD j 0 else if r = 2 then w.getD i 0 else
          if r = 3 then w.getD k 0 else w.getD l 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] := by simp
      rw [e]
      exact EF.quad_at w i j k l hij hjk hkl hl


theorem EF.nodup_idx_lt (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (hlt : w.getD i 0 < w.getD j 0) : i ≠ j := by
  intro h; subst h; omega

-- Fishburn: if position i is followed by a larger entry, the predecessor of w[i] lies before i
theorem EF.fish_pred (w : List ℕ) (hf : EggeFishburnEq38.isFishburn w) (hnd : w.Nodup)
    (i : ℕ) (hi1 : i + 1 < w.length) (hasc : w.getD i 0 < w.getD (i + 1) 0)
    (j : ℕ) (hj : j < w.length) (hpred : w.getD j 0 + 1 = w.getD i 0) : j < i := by
  by_contra hcon
  push Not at hcon
  have hji : j ≠ i := by
    intro h; subst h; omega
  have hji1 : j ≠ i + 1 := by
    intro h; subst h; omega
  have : i + 1 < j := by omega
  exact hf i j this hj ⟨by omega, by omega⟩

-- 1 is in one of the first two positions
theorem EF.one_pos (n : ℕ) (w : List ℕ) (hn : 2 ≤ n) (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnEq38.isFishburn w) (h321 : ¬ EF.Has321 w) :
    w.getD 0 0 = 1 ∨ w.getD 1 0 = 1 := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have h1 : 1 ∈ w := (hmem 1).mpr (by omega)
  set p := w.idxOf 1 with hpdef
  have hplt : p < w.length := EF.idx_lt w 1 h1
  have hp1 : w.getD p 0 = 1 := EF.idx_get w 1 h1
  by_cases hc : p ≤ 1
  · interval_cases p
    · left; exact hp1
    · right; exact hp1
  · exfalso
    have hp2 : 2 ≤ p := by omega
    have h0 : 0 < w.length := by omega
    have h1' : 1 < w.length := by omega
    have hx := EF.g_mem w 0 h0
    have hy := EF.g_mem w 1 h1'
    have hx1 := (hmem _).mp hx
    have hy1 := (hmem _).mp hy
    have hxne : w.getD 0 0 ≠ 1 := by
      intro h
      have := EF.idx_unique w hnd 1 0 h0 h
      omega
    have hyne : w.getD 1 0 ≠ 1 := by
      intro h
      have := EF.idx_unique w hnd 1 1 h1' h
      omega
    rcases Nat.lt_or_ge (w.getD 1 0) (w.getD 0 0) with hlt | hge
    · apply h321
      exact ⟨0, 1, p, by omega, by omega, hplt, by omega, by omega⟩
    · have hlt : w.getD 0 0 < w.getD 1 0 := by
        have : w.getD 0 0 ≠ w.getD 1 0 := by
          intro h
          rw [EF.g_eq w 0 h0, EF.g_eq w 1 h1'] at h
          have := hnd.getElem_inj_iff.mp h
          omega
        omega
      have hxm : w.getD 0 0 - 1 ∈ w := (hmem _).mpr (by omega)
      set q := w.idxOf (w.getD 0 0 - 1) with hq
      have hqlt : q < w.length := EF.idx_lt w _ hxm
      have hqv : w.getD q 0 + 1 = w.getD 0 0 := by
        have := EF.idx_get w _ hxm
        have := EF.idx_get w _ hxm; rw [hq]; have hx2 := hx1; omega
      have hqq := EF.fish_pred w hf hnd 0 (by omega) hlt q hqlt hqv
      exact Nat.not_lt_zero q hqq

theorem EF.sorted_eq_range' : ∀ (L : List ℕ) (s : ℕ), L.Pairwise (· < ·) →
    (∀ x, x ∈ L ↔ s ≤ x ∧ x < s + L.length) → L = List.range' s L.length := by
  intro L
  induction L with
  | nil => intro s _ _; rfl
  | cons a L ih =>
    intro s hs hmem
    have ha : a = s := by
      have hain : a ∈ a :: L := by simp
      have := (hmem a).mp hain
      have hle : ∀ x ∈ L, a < x := (List.pairwise_cons.mp hs).1
      have hsin : s ∈ a :: L := (hmem s).mpr (by simp [List.length_cons])
      rcases List.mem_cons.mp hsin with h | h
      · omega
      · have := hle s h
        omega
    subst ha
    have hs' : L.Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hmem' : ∀ x, x ∈ L ↔ a + 1 ≤ x ∧ x < a + 1 + L.length := by
      intro x
      constructor
      · intro hx
        have hx' : x ∈ a :: L := List.mem_cons_of_mem _ hx
        have := (hmem x).mp hx'
        have hlt : a < x := (List.pairwise_cons.mp hs).1 x hx
        simp only [List.length_cons] at this
        omega
      · intro hx
        have hx' : x ∈ a :: L := (hmem x).mpr (by simp only [List.length_cons]; omega)
        rcases List.mem_cons.mp hx' with h | h
        · omega
        · exact h
    have := ih (a + 1) hs' hmem'
    rw [this]
    simp [List.range'_succ]

theorem EF.idx_cmp_aux (w : List ℕ) (hnd : w.Nodup) (x y : ℕ) (hx : x ∈ w) (hy : y ∈ w)
    (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (hix : w.getD i 0 = x) (hjy : w.getD j 0 = y) (hij : i < j) : w.idxOf x < w.idxOf y := by
  rw [EF.idx_unique w hnd x i hi hix, EF.idx_unique w hnd y j hj hjy]
  exact hij

-- entries of a range'
theorem EF.range'_get (s l i : ℕ) (hi : i < (List.range' s l).length) : (List.range' s l)[i] = s + i := by
  simp

theorem EF.mem_range'_iff (s l x : ℕ) : x ∈ List.range' s l ↔ s ≤ x ∧ x < s + l := by
  simp [List.mem_range'_1]

theorem EF.g_inj (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : w.getD i 0 = w.getD j 0) : i = j := by
  rw [EF.g_eq w i hi, EF.g_eq w j hj] at h
  exact hnd.getElem_inj_iff.mp h

theorem EF.idx_of_get (w : List ℕ) (hnd : w.Nodup) (i : ℕ) (hi : i < w.length) :
    w.idxOf (w.getD i 0) = i :=
  EF.idx_unique w hnd _ i hi rfl

theorem EF.idx_lt_idx (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : i < j) : w.idxOf (w.getD i 0) < w.idxOf (w.getD j 0) := by
  rw [EF.idx_of_get w hnd i hi, EF.idx_of_get w hnd j hj]; exact h

theorem EF.idx_lt_idx_rev (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : w.idxOf (w.getD i 0) < w.idxOf (w.getD j 0)) : i < j := by
  rw [EF.idx_of_get w hnd i hi, EF.idx_of_get w hnd j hj] at h; exact h

theorem EF.idx_eq_card (w : List ℕ) (hnd : w.Nodup) (x : ℕ) (hx : x ∈ w) :
    w.idxOf x = (w.toFinset.filter (fun y => w.idxOf y < w.idxOf x)).card := by
  classical
  have hcard : (w.toFinset.filter (fun y => w.idxOf y < w.idxOf x)).card =
      ((Finset.range (w.idxOf x)).image (fun i => w.getD i 0)).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hy, hlt⟩
      refine ⟨w.idxOf y, hlt, ?_⟩
      exact EF.idx_get w y hy
    · rintro ⟨i, hi, rfl⟩
      have hix : i < w.length := by
        have := EF.idx_lt w x hx
        omega
      refine ⟨EF.g_mem w i hix, ?_⟩
      rw [EF.idx_of_get w hnd i hix]
      exact hi
  rw [hcard, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hxl := EF.idx_lt w x hx
  apply EF.g_inj w hnd i j (by omega) (by omega) hij


theorem EF.idx_ne_of_ne (w : List ℕ) (x y : ℕ) (hx : x ∈ w) (hy : y ∈ w) (h : x ≠ y) :
    w.idxOf x ≠ w.idxOf y := by
  intro e
  apply h
  rw [← EF.idx_get w x hx, ← EF.idx_get w y hy, e]

-- position determined by value at that position
theorem EF.get_of_idx (w : List ℕ) (x : ℕ) (hx : x ∈ w) (i : ℕ) (h : w.idxOf x = i) :
    w.getD i 0 = x := by
  rw [← h]; exact EF.idx_get w x hx

theorem EF.A_start1 (n : ℕ) (w : List ℕ) (hn : 2 ≤ n) (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnEq38.isFishburn w)
    (h321 : ¬ EF.Has321 w) (h1243 : ¬ EF.Has1243 w) (h0 : w.getD 0 0 = 1) :
    ∃ a, 2 ≤ a ∧ a ≤ n ∧
      w = 1 :: a :: (List.range' 2 (a - 2) ++ List.range' (a + 1) (n - a)) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have h1len : 1 < w.length := by omega
  obtain ⟨a, hadef⟩ : ∃ a, a = w.getD 1 0 := ⟨_, rfl⟩
  have hamem : a ∈ w := hadef ▸ EF.g_mem w 1 h1len
  have ha := (hmem a).mp hamem
  have hane : a ≠ 1 := by
    intro h
    have := EF.g_inj w hnd 1 0 h1len (by omega) (by rw [← hadef, h, h0])
    omega
  have ha2 : 2 ≤ a := by omega
  refine ⟨a, ha2, ha.2, ?_⟩
  have hidx1 : w.idxOf 1 = 0 := EF.idx_unique w hnd 1 0 (by omega) h0
  have hidxa : w.idxOf a = 1 := EF.idx_unique w hnd a 1 h1len hadef.symm
  have hpos : ∀ x, x ∈ w → x ≠ 1 → x ≠ a → 2 ≤ w.idxOf x := by
    intro x hx hx1 hxa
    by_contra hc
    push Not at hc
    have : w.idxOf x = 0 ∨ w.idxOf x = 1 := by omega
    rcases this with h | h
    · have := EF.idx_get w x hx; rw [h] at this; omega
    · have := EF.idx_get w x hx; rw [h] at this; omega
  -- small values appear in increasing order
  have hsmall_incr : ∀ x y, 2 ≤ x → x < a → 2 ≤ y → y < a → x ∈ w → y ∈ w →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hx2 hxa hy2 hya hx hy hxy
    by_contra hc
    push Not at hc
    have hne : x ≠ y := by intro h; subst h; omega
    apply h321
    refine ⟨1, w.idxOf x, w.idxOf y, ?_, hxy, EF.idx_lt w y hy, ?_, ?_⟩
    · have := hpos x hx (by omega) (by omega); omega
    · rw [EF.idx_get w y hy, EF.idx_get w x hx]; omega
    · rw [EF.idx_get w x hx, ← hadef]; omega
  -- position 2 exists whenever a ≥ 3
  have hno_large_before_small : ∀ y, 2 ≤ y → y < a → y ∈ w →
      ∀ x, a < x → x ∈ w → w.idxOf y < w.idxOf x := by
    intro y hy2 hya hy x hax hx
    by_contra hc
    push Not at hc
    have hxy_ne : w.idxOf x ≠ w.idxOf y := EF.idx_ne_of_ne w x y hx hy (by omega)
    have hxy : w.idxOf x < w.idxOf y := by omega
    have ha3 : 3 ≤ a := by omega
    have h2len : 2 < w.length := by
      -- a-1 is a small value, at position ≥ 2, and x is after it? just use n
      have hpred0 : a - 1 ∈ w := (hmem _).mpr (by omega)
      have := EF.idx_lt w (a-1) hpred0
      have hp2 := hpos (a-1) hpred0 (by omega) (by omega)
      -- length > idx of x ≥ 2
      have hxpos := hpos x hx (by omega) (by omega)
      have := EF.idx_lt w x hx
      omega
    -- minimal position of a small value
    let S := (Finset.Ico 2 a).image (fun z => w.idxOf z)
    have hSne : S.Nonempty := by
      refine ⟨w.idxOf y, ?_⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_Ico.mpr ⟨hy2, hya⟩, rfl⟩
    let q := S.min' hSne
    have hqS : q ∈ S := Finset.min'_mem S hSne
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hqS
    have hzb := Finset.mem_Ico.mp hz
    have hzw : z ∈ w := (hmem z).mpr (by omega)
    have hqz : w.idxOf z = q := hzq
    have hq2 : 2 ≤ q := by rw [← hqz]; exact hpos z hzw (by omega) (by omega)
    have hqmin : ∀ z', 2 ≤ z' → z' < a → q ≤ w.idxOf z' := by
      intro z' h1 h2
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨z', Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
    have hq_eq : q = 2 := by
      by_contra hqne
      have hq3 : 3 ≤ q := by omega
      -- position 2 holds a large value
      have hv2 := EF.g_mem w 2 h2len
      have hv2b := (hmem _).mp hv2
      have hv2ne1 : w.getD 2 0 ≠ 1 := by
        intro h; have := EF.idx_unique w hnd 1 2 h2len h; omega
      have hv2nea : w.getD 2 0 ≠ a := by
        intro h; have := EF.idx_unique w hnd a 2 h2len h; omega
      have hv2large : a < w.getD 2 0 := by
        by_contra hle
        push Not at hle
        have hsmall : 2 ≤ w.getD 2 0 ∧ w.getD 2 0 < a := by omega
        have := hqmin (w.getD 2 0) hsmall.1 hsmall.2
        rw [EF.idx_of_get w hnd 2 h2len] at this
        omega
      -- ascent at position 1, predecessor a - 1 is small and lies at position ≥ q ≥ 3
      have hpred : a - 1 ∈ w := (hmem _).mpr (by omega)
      have hidxpred := EF.idx_lt w (a - 1) hpred
      have hfp := EF.fish_pred w hf hnd 1 (by omega) (by rw [← hadef]; omega) (w.idxOf (a-1)) hidxpred (by
        have := EF.idx_get w (a-1) hpred; omega)
      have := hqmin (a - 1) (by omega) (by omega)
      omega
    -- q = 2, so z is at position 2, a small value
    have hxpos := hpos x hx (by omega) (by omega)
    have hqltx : q < w.idxOf x := by
      have : w.idxOf x ≠ 2 := by
        intro h
        -- position 2 is z < a, but x > a
        have hx2 : w.getD 2 0 = x := by rw [← h]; exact EF.idx_get w x hx
        have hz2 : w.getD 2 0 = z := by rw [← hq_eq, ← hqz]; exact EF.idx_get w z hzw
        omega
      omega
    -- compare z and y
    rcases Nat.lt_trichotomy z y with hzy | hzy | hzy
    · -- 1, z, x, y form 1243
      apply h1243
      refine ⟨0, w.idxOf z, w.idxOf x, w.idxOf y, by rw [hidx1] at *; omega, ?_, hxy, EF.idx_lt w y hy, ?_, ?_, ?_⟩
      · rw [hqz]; omega
      · rw [h0, EF.idx_get w z hzw]; omega
      · rw [EF.idx_get w z hzw, EF.idx_get w y hy]; omega
      · rw [EF.idx_get w y hy, EF.idx_get w x hx]; omega
    · -- z = y, then q = idx y > idx x > q
      have : w.idxOf z = w.idxOf y := by rw [hzy]
      rw [hqz, hq_eq] at this; omega
    · -- y < z contradicts increasing small values
      have := hsmall_incr z y hzb.1 hzb.2 hy2 hya hzw hy (by rw [hqz]; omega)
      omega
  -- large values appear in increasing order
  have hlarge_incr : ∀ x y, a < x → a < y → x ∈ w → y ∈ w →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hax hay hx hy hxy
    by_contra hc
    push Not at hc
    have hne : x ≠ y := by intro h; subst h; omega
    apply h1243
    refine ⟨0, 1, w.idxOf x, w.idxOf y, by omega, ?_, hxy, EF.idx_lt w y hy, ?_, ?_, ?_⟩
    · have := hpos x hx (by omega) (by omega); omega
    · rw [h0, ← hadef]; omega
    · rw [← hadef, EF.idx_get w y hy]; omega
    · rw [EF.idx_get w y hy, EF.idx_get w x hx]; omega
  -- positions of small values
  have hidx_small : ∀ x, 2 ≤ x → x < a → w.idxOf x = x := by
    intro x hx2 hxa
    have hx : x ∈ w := (hmem x).mpr (by omega)
    rw [EF.idx_eq_card w hnd x hx]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
        insert 1 (insert a (Finset.Ico 2 x)) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hy1 : y = 1
        · left; exact hy1
        by_cases hya : y = a
        · right; left; exact hya
        right; right
        have hyp := hpos y hy hy1 hya
        have hylt : y < a := by
          by_contra hle
          push Not at hle
          have := hno_large_before_small x hx2 hxa hx y (by omega) hy
          omega
        have := hsmall_incr y x (by omega) hylt hx2 hxa hy hx hlt
        omega
      · intro hy
        rcases hy with rfl | rfl | hy
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; have := hpos x hx (by omega) (by omega); omega⟩
        · exact ⟨hamem, by rw [hidxa]; have := hpos x hx (by omega) (by omega); omega⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          by_contra hc
          push Not at hc
          have hne := EF.idx_ne_of_ne w x y hx hyw (by omega)
          have := hsmall_incr x y hx2 hxa (by omega) (by omega) hx hyw (by omega)
          omega
    rw [hset]
    have h1 : 1 ∉ insert a (Finset.Ico 2 x) := by simp; omega
    have h2 : a ∉ Finset.Ico 2 x := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Nat.card_Ico]
    omega
  -- positions of large values
  have hidx_large : ∀ x, a < x → x ≤ n → w.idxOf x = x - 1 := by
    intro x hax hxn
    have hx : x ∈ w := (hmem x).mpr (by omega)
    rw [EF.idx_eq_card w hnd x hx]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
        insert 1 (insert a (Finset.Ico 2 a ∪ Finset.Ico (a + 1) x)) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hy1 : y = 1
        · left; exact hy1
        by_cases hya : y = a
        · right; left; exact hya
        right; right
        by_cases hysmall : y < a
        · left; have := hpos y hy hy1 hya; omega
        · right
          have hyl : a < y := by omega
          have := hlarge_incr y x hyl hax hy hx hlt
          omega
      · intro hy
        have hpx := hpos x hx (by omega) (by omega)
        rcases hy with rfl | rfl | hy | hy
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
        · exact ⟨hamem, by rw [hidxa]; omega⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          have := hno_large_before_small y hy.1 hy.2 hyw x hax hx
          exact this
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          by_contra hc
          push Not at hc
          have hne := EF.idx_ne_of_ne w x y hx hyw (by omega)
          have := hlarge_incr x y hax (by omega) hx hyw (by omega)
          omega
    rw [hset]
    have hdisj : Disjoint (Finset.Ico 2 a) (Finset.Ico (a + 1) x) := by
      rw [Finset.disjoint_left]; intro t ht ht'
      simp only [Finset.mem_Ico] at ht ht'; omega
    have h2 : a ∉ Finset.Ico 2 a ∪ Finset.Ico (a + 1) x := by simp
    have h1 : 1 ∉ insert a (Finset.Ico 2 a ∪ Finset.Ico (a + 1) x) := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    omega
  -- assemble
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_append, List.length_range']
    omega
  · intro i hi hi'
    have hgi : w.getD i 0 = w[i] := EF.g_eq w i hi
    rw [← hgi]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · exact h0
      · exact hadef.symm
    · by_cases hia : i < a
      · have hmem_i : i ∈ w := (hmem i).mpr (by omega)
        have := hidx_small i hi2 hia
        have hv : w.getD i 0 = i := EF.get_of_idx w i hmem_i i this
        rw [hv]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 := ⟨i - 2, by omega⟩
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega)]
        simp; omega
      · have hmem_i : i + 1 ∈ w := (hmem (i+1)).mpr (by omega)
        have := hidx_large (i + 1) (by omega) (by omega)
        have hv : w.getD i 0 = i + 1 := by
          apply EF.get_of_idx w (i+1) hmem_i i
          omega
        rw [hv]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 := ⟨i - 2, by omega⟩
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; omega)]
        simp
        omega


-- placeholder


theorem EF.A_start2 (n : ℕ) (w : List ℕ) (hn : 3 ≤ n) (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnEq38.isFishburn w)
    (h321 : ¬ EF.Has321 w) (h1243 : ¬ EF.Has1243 w)
    (h0 : w.getD 0 0 = 2) (h1 : w.getD 1 0 = 1) :
    ∃ a, 3 ≤ a ∧ a ≤ n ∧
      w = 2 :: 1 :: a :: (List.range' 3 (a - 3) ++ List.range' (a + 1) (n - a)) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have h1len : 1 < w.length := by omega
  have h2len : 2 < w.length := by omega
  obtain ⟨a, hadef⟩ : ∃ a, a = w.getD 2 0 := ⟨_, rfl⟩
  have hamem : a ∈ w := hadef ▸ EF.g_mem w 2 h2len
  have ha := (hmem a).mp hamem
  have hane : a ≠ 1 ∧ a ≠ 2 := by
    constructor
    · intro h
      have := EF.g_inj w hnd 2 1 h2len h1len (by rw [← hadef, h, h1])
      omega
    · intro h
      have := EF.g_inj w hnd 2 0 h2len (by omega) (by rw [← hadef, h, h0])
      omega
  have ha3 : 3 ≤ a := by omega
  refine ⟨a, ha3, ha.2, ?_⟩
  have hidx2 : w.idxOf 2 = 0 := EF.idx_unique w hnd 2 0 (by omega) h0
  have hidx1 : w.idxOf 1 = 1 := EF.idx_unique w hnd 1 1 h1len h1
  have hidxa : w.idxOf a = 2 := EF.idx_unique w hnd a 2 h2len hadef.symm
  have hpos : ∀ x, x ∈ w → x ≠ 1 → x ≠ 2 → x ≠ a → 3 ≤ w.idxOf x := by
    intro x hx hx1 hx2 hxa
    by_contra hc
    push Not at hc
    have : w.idxOf x = 0 ∨ w.idxOf x = 1 ∨ w.idxOf x = 2 := by omega
    rcases this with h | h | h
    · have := EF.idx_get w x hx; rw [h] at this; omega
    · have := EF.idx_get w x hx; rw [h] at this; omega
    · have := EF.idx_get w x hx; rw [h] at this; omega
  have hsmall_incr : ∀ x y, 3 ≤ x → x < a → 3 ≤ y → y < a → x ∈ w → y ∈ w →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hx2 hxa hy2 hya hx hy hxy
    by_contra hc
    push Not at hc
    apply h321
    refine ⟨2, w.idxOf x, w.idxOf y, ?_, hxy, EF.idx_lt w y hy, ?_, ?_⟩
    · have := hpos x hx (by omega) (by omega) (by omega); omega
    · rw [EF.idx_get w y hy, EF.idx_get w x hx]
      have hne : x ≠ y := by intro h; subst h; omega
      omega
    · rw [EF.idx_get w x hx, ← hadef]; omega
  have hno_large_before_small : ∀ y, 3 ≤ y → y < a → y ∈ w →
      ∀ x, a < x → x ∈ w → w.idxOf y < w.idxOf x := by
    intro y hy2 hya hy x hax hx
    by_contra hc
    push Not at hc
    have hxy_ne : w.idxOf x ≠ w.idxOf y := EF.idx_ne_of_ne w x y hx hy (by omega)
    have hxy : w.idxOf x < w.idxOf y := by omega
    have ha4 : 4 ≤ a := by omega
    have h3len : 3 < w.length := by
      have hpred0 : a - 1 ∈ w := (hmem _).mpr (by omega)
      have := EF.idx_lt w (a-1) hpred0
      have hp2 := hpos (a-1) hpred0 (by omega) (by omega) (by omega)
      omega
    let S := (Finset.Ico 3 a).image (fun z => w.idxOf z)
    have hSne : S.Nonempty := by
      refine ⟨w.idxOf y, ?_⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_Ico.mpr ⟨hy2, hya⟩, rfl⟩
    let q := S.min' hSne
    have hqS : q ∈ S := Finset.min'_mem S hSne
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hqS
    have hzb := Finset.mem_Ico.mp hz
    have hzw : z ∈ w := (hmem z).mpr (by omega)
    have hqz : w.idxOf z = q := hzq
    have hq3 : 3 ≤ q := by rw [← hqz]; exact hpos z hzw (by omega) (by omega) (by omega)
    have hqmin : ∀ z', 3 ≤ z' → z' < a → q ≤ w.idxOf z' := by
      intro z' h1 h2
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨z', Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
    have hq_eq : q = 3 := by
      by_contra hqne
      have hq4 : 4 ≤ q := by omega
      have hv3 := EF.g_mem w 3 h3len
      have hv3b := (hmem _).mp hv3
      have hv3ne1 : w.getD 3 0 ≠ 1 := by
        intro h; have := EF.idx_unique w hnd 1 3 h3len h; omega
      have hv3ne2 : w.getD 3 0 ≠ 2 := by
        intro h; have := EF.idx_unique w hnd 2 3 h3len h; omega
      have hv3nea : w.getD 3 0 ≠ a := by
        intro h; have := EF.idx_unique w hnd a 3 h3len h; omega
      have hv3large : a < w.getD 3 0 := by
        by_contra hle
        push Not at hle
        have := hqmin (w.getD 3 0) (by omega) (by omega)
        rw [EF.idx_of_get w hnd 3 h3len] at this
        omega
      have hpred : a - 1 ∈ w := (hmem _).mpr (by omega)
      have hidxpred := EF.idx_lt w (a - 1) hpred
      have hfp := EF.fish_pred w hf hnd 2 (by omega) (by rw [← hadef]; omega)
        (w.idxOf (a-1)) hidxpred (by have := EF.idx_get w (a-1) hpred; omega)
      have := hqmin (a - 1) (by omega) (by omega)
      omega
    have hxpos := hpos x hx (by omega) (by omega) (by omega)
    have hqltx : q < w.idxOf x := by
      have : w.idxOf x ≠ 3 := by
        intro h
        have hx2 : w.getD 3 0 = x := by rw [← h]; exact EF.idx_get w x hx
        have hz2 : w.getD 3 0 = z := by rw [← hq_eq, ← hqz]; exact EF.idx_get w z hzw
        omega
      omega
    rcases Nat.lt_trichotomy z y with hzy | hzy | hzy
    · apply h1243
      refine ⟨0, w.idxOf z, w.idxOf x, w.idxOf y, by rw [hidx2] at *; omega, ?_, hxy,
        EF.idx_lt w y hy, ?_, ?_, ?_⟩
      · rw [hqz]; omega
      · rw [h0, EF.idx_get w z hzw]; omega
      · rw [EF.idx_get w z hzw, EF.idx_get w y hy]; omega
      · rw [EF.idx_get w y hy, EF.idx_get w x hx]; omega
    · have : w.idxOf z = w.idxOf y := by rw [hzy]
      rw [hqz, hq_eq] at this; omega
    · have := hsmall_incr z y hzb.1 hzb.2 hy2 hya hzw hy (by rw [hqz]; omega)
      omega
  have hlarge_incr : ∀ x y, a < x → a < y → x ∈ w → y ∈ w →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hax hay hx hy hxy
    by_contra hc
    push Not at hc
    apply h1243
    refine ⟨0, 2, w.idxOf x, w.idxOf y, by omega, ?_, hxy, EF.idx_lt w y hy, ?_, ?_, ?_⟩
    · have := hpos x hx (by omega) (by omega) (by omega); omega
    · rw [h0, ← hadef]; omega
    · rw [← hadef, EF.idx_get w y hy]; omega
    · rw [EF.idx_get w y hy, EF.idx_get w x hx]
      have hne : x ≠ y := by intro h; subst h; omega
      omega
  have hidx_small : ∀ x, 3 ≤ x → x < a → w.idxOf x = x := by
    intro x hx3 hxa
    have hx : x ∈ w := (hmem x).mpr (by omega)
    rw [EF.idx_eq_card w hnd x hx]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
        insert 1 (insert 2 (insert a (Finset.Ico 3 x))) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hy1 : y = 1
        · left; exact hy1
        by_cases hy2 : y = 2
        · right; left; exact hy2
        by_cases hya : y = a
        · right; right; left; exact hya
        right; right; right
        have hpx := hpos x hx (by omega) (by omega) (by omega)
        have hylt : y < a := by
          by_contra hle
          push Not at hle
          have := hno_large_before_small x hx3 hxa hx y (by omega) hy
          omega
        have := hsmall_incr y x (by omega) hylt hx3 hxa hy hx hlt
        omega
      · intro hy
        have hpx := hpos x hx (by omega) (by omega) (by omega)
        rcases hy with rfl | rfl | rfl | hy
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
        · exact ⟨(hmem 2).mpr (by omega), by rw [hidx2]; omega⟩
        · exact ⟨hamem, by rw [hidxa]; omega⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          by_contra hc
          push Not at hc
          have hne := EF.idx_ne_of_ne w x y hx hyw (by omega)
          have := hsmall_incr x y hx3 hxa (by omega) (by omega) hx hyw (by omega)
          omega
    rw [hset]
    have h1 : 1 ∉ insert 2 (insert a (Finset.Ico 3 x)) := by simp; omega
    have h2 : 2 ∉ insert a (Finset.Ico 3 x) := by simp; omega
    have h3 : a ∉ Finset.Ico 3 x := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Nat.card_Ico]
    omega
  have hidx_large : ∀ x, a < x → x ≤ n → w.idxOf x = x - 1 := by
    intro x hax hxn
    have hx : x ∈ w := (hmem x).mpr (by omega)
    rw [EF.idx_eq_card w hnd x hx]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
        insert 1 (insert 2 (insert a (Finset.Ico 3 a ∪ Finset.Ico (a + 1) x))) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hy1 : y = 1
        · left; exact hy1
        by_cases hy2 : y = 2
        · right; left; exact hy2
        by_cases hya : y = a
        · right; right; left; exact hya
        right; right; right
        by_cases hysmall : y < a
        · left; omega
        · right
          have := hlarge_incr y x (by omega) hax hy hx hlt
          omega
      · intro hy
        have hpx := hpos x hx (by omega) (by omega) (by omega)
        rcases hy with rfl | rfl | rfl | hy | hy
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
        · exact ⟨(hmem 2).mpr (by omega), by rw [hidx2]; omega⟩
        · exact ⟨hamem, by rw [hidxa]; omega⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          exact ⟨hyw, hno_large_before_small y hy.1 hy.2 hyw x hax hx⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          by_contra hc
          push Not at hc
          have hne := EF.idx_ne_of_ne w x y hx hyw (by omega)
          have := hlarge_incr x y hax (by omega) hx hyw (by omega)
          omega
    rw [hset]
    have hdisj : Disjoint (Finset.Ico 3 a) (Finset.Ico (a + 1) x) := by
      rw [Finset.disjoint_left]; intro t ht ht'
      simp only [Finset.mem_Ico] at ht ht'; omega
    have h3 : a ∉ Finset.Ico 3 a ∪ Finset.Ico (a + 1) x := by simp
    have h2 : 2 ∉ insert a (Finset.Ico 3 a ∪ Finset.Ico (a + 1) x) := by simp; omega
    have h1 : 1 ∉ insert 2 (insert a (Finset.Ico 3 a ∪ Finset.Ico (a + 1) x)) := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    omega
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_append, List.length_range']
    omega
  · intro i hi hi'
    have hgi : w.getD i 0 = w[i] := EF.g_eq w i hi
    rw [← hgi]
    rcases Nat.lt_or_ge i 3 with hi3 | hi3
    · interval_cases i
      · exact h0
      · exact h1
      · exact hadef.symm
    · by_cases hia : i < a
      · have hmem_i : i ∈ w := (hmem i).mpr (by omega)
        have := hidx_small i hi3 hia
        have hv : w.getD i 0 = i := EF.get_of_idx w i hmem_i i this
        rw [hv]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 + 1 := ⟨i - 3, by omega⟩
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega)]
        simp; omega
      · have hmem_i : i + 1 ∈ w := (hmem (i+1)).mpr (by omega)
        have := hidx_large (i + 1) (by omega) (by omega)
        have hv : w.getD i 0 = i + 1 := by
          apply EF.get_of_idx w (i+1) hmem_i i
          omega
        rw [hv]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 + 1 := ⟨i - 3, by omega⟩
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; omega)]
        simp
        omega


theorem EF.card_insert3 (P Q R : Finset ℕ) (hPQ : Disjoint P Q) (hR : ∀ t ∈ R, t ∉ P ∧ t ∉ Q)
    (x y z : ℕ) (hx : x ∉ insert y (insert z (P ∪ Q ∪ R))) (hy : y ∉ insert z (P ∪ Q ∪ R))
    (hz : z ∉ P ∪ Q ∪ R) :
    (insert x (insert y (insert z (P ∪ Q ∪ R)))).card = 3 + P.card + Q.card + R.card := by
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem hz]
  have d1 : Disjoint (P ∪ Q) R := by
    rw [Finset.disjoint_left]; intro t ht htr
    rcases Finset.mem_union.mp ht with h | h
    · exact (hR t htr).1 h
    · exact (hR t htr).2 h
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint hPQ]
  omega

-- k = n
theorem EF.A_top (n : ℕ) (w : List ℕ) (hn : 2 ≤ n) (hp : w.Perm (List.range' 1 n))
    (h321 : ¬ EF.Has321 w) (h0 : w.getD 0 0 = n) (h1 : w.getD 1 0 = 1) :
    w = n :: 1 :: List.range' 2 (n - 2) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have hincr : ∀ i j, 2 ≤ i → i < j → j < w.length → w.getD i 0 < w.getD j 0 := by
    intro i j hi hij hj
    by_contra hc
    push Not at hc
    have hne : w.getD i 0 ≠ w.getD j 0 := by
      intro h; have := EF.g_inj w hnd i j (by omega) hj h; omega
    have hgi := (hmem _).mp (EF.g_mem w i (by omega))
    have hgj := (hmem _).mp (EF.g_mem w j hj)
    have hine : w.getD i 0 ≠ n := by
      intro h; have := EF.g_inj w hnd i 0 (by omega) (by omega) (by rw [h, h0]); omega
    have hjne : w.getD j 0 ≠ n := by
      intro h; have := EF.g_inj w hnd j 0 hj (by omega) (by rw [h, h0]); omega
    apply h321
    refine ⟨0, i, j, by omega, hij, hj, by omega, by omega⟩
  -- positions: value x ≥ 2 is at position x - 1? 2 at position 2, so x at x.
  -- w = n,1,2,3,...,n-1. position i ≥ 2 has value i.
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_range']; omega
  · intro i hi hi'
    have hgi : w.getD i 0 = w[i] := EF.g_eq w i hi
    rw [← hgi]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · exact h0
      · exact h1
    · -- show w[i] = i
      have hval : w.getD i 0 = i := by
        -- count predecessors
        have hm := EF.g_mem w i hi
        have hb := (hmem _).mp hm
        have hne1 : w.getD i 0 ≠ 1 := by
          intro h; have := EF.g_inj w hnd i 1 hi (by omega) (by rw [h, h1]); omega
        have hnen : w.getD i 0 ≠ n := by
          intro h; have := EF.g_inj w hnd i 0 hi (by omega) (by rw [h, h0]); omega
        -- predecessors of position i: positions 0..i-1, namely n, 1, and values at 2..i-1
        -- use that the values at positions 2.. are increasing and ≥ 2, ≤ n-1
        -- Show all values < w[i] except those after? 
        -- Simpler: the map j ↦ w[j] for j ≥ 2 is strictly increasing, starts at ≥ 2.
        -- Let v_j = get j. v_2 < v_3 < ... and each between 2 and n-1.
        -- Number of integers in [2, n-1] is n-2, number of positions is n-2. So they are exactly 2..n-1 in order.
        -- Hence v_i = i.
        have hlow : ∀ j, 2 ≤ j → j < w.length → 2 ≤ w.getD j 0 ∧ w.getD j 0 ≤ n - 1 := by
          intro j hj hjl
          have hm := (hmem _).mp (EF.g_mem w j hjl)
          have hne1 : w.getD j 0 ≠ 1 := by
            intro h; have := EF.g_inj w hnd j 1 hjl (by omega) (by rw [h, h1]); omega
          have hnen : w.getD j 0 ≠ n := by
            intro h; have := EF.g_inj w hnd j 0 hjl (by omega) (by rw [h, h0]); omega
          omega
        -- v_j ≥ j
        have hge : ∀ d j, j = 2 + d → j < w.length → j ≤ w.getD j 0 := by
          intro d
          induction d with
          | zero =>
            intro j hj hjl
            have := hlow j (by omega) hjl
            omega
          | succ d ih =>
            intro j hj hjl
            have hprev := ih (j - 1) (by omega) (by omega)
            have hlt := hincr (j - 1) j (by omega) (by omega) hjl
            omega
        -- v_j ≤ j because the remaining positions can't fit if too big
        have hle : ∀ d j, j + d = w.length - 1 → j < w.length → 2 ≤ j → w.getD j 0 ≤ j := by
          intro d
          induction d with
          | zero =>
            intro j hj hjl hj2
            have := hlow j hj2 hjl
            omega
          | succ d ih =>
            intro j hj hjl hj2
            have hnext := ih (j + 1) (by omega) (by omega) (by omega)
            have hlt := hincr j (j + 1) hj2 (by omega) (by omega)
            omega
        have := hge (i - 2) i (by omega) hi
        have := hle (w.length - 1 - i) i (by omega) hi hi2
        omega
      rw [hval]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 := ⟨i - 2, by omega⟩
      simp only [List.getElem_cons_succ, List.getElem_range']
      omega


theorem EF.g_cons (a : ℕ) (l : List ℕ) (i : ℕ) : (a :: l).getD (i + 1) 0 = l.getD i 0 := rfl
theorem EF.g_zero (a : ℕ) (l : List ℕ) : (a :: l).getD 0 0 = a := rfl

theorem EF.perm_of_mem (n : ℕ) (w : List ℕ) (hnd : w.Nodup)
    (hm : ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ n) : w.Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_range')]
  intro x
  rw [hm, List.mem_range'_1]
  omega

theorem EF.t_len (s l i : ℕ) : ((List.range' s l).take i).length = min i l := by simp
theorem EF.d_len (s l i : ℕ) : ((List.range' s l).drop i).length = l - i := by simp

-- index access in (range' s l).take t ++ S ++ (range' s l).drop t
theorem EF.ins_get (s l t : ℕ) (S : List ℕ) (ht : t ≤ l) (i : ℕ)
    (hi : i < t + S.length + (l - t)) :
    (((List.range' s l).take t ++ S ++ (List.range' s l).drop t)).getD i 0 =
      if i < t then s + i else if i < t + S.length then S.getD (i - t) 0
      else s + (i - S.length) := by
  have htl : ((List.range' s l).take t).length = t := by simp; omega
  by_cases h1 : i < t
  · rw [if_pos h1]
    rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp
  · rw [if_neg h1]
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), htl]
    by_cases h2 : i < t + S.length
    · rw [if_pos h2]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg h2]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have hlen : i - t - S.length < ((List.range' s l).drop t).length := by simp; omega
      rw [List.getD_eq_getElem _ _ hlen]
      simp
      omega

theorem EF.range_get (s l i : ℕ) (hi : i < l) : (List.range' s l).getD i 0 = s + i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem EF.app_get_left (A B : List ℕ) (i : ℕ) (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := List.getD_append _ _ _ _ hi
theorem EF.app_get_right (A B : List ℕ) (i : ℕ) (hi : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := List.getD_append_right _ _ _ _ hi

theorem EF.range_split (s a b : ℕ) : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b :=
  List.range'_append_1.symm

theorem EF.nodup_app_range (A : List ℕ) (s l : ℕ) (hA : A.Nodup)
    (h : ∀ x ∈ A, x < s ∨ s + l ≤ x) : (A ++ List.range' s l).Nodup := by
  rw [List.nodup_append]
  refine ⟨hA, List.nodup_range', ?_⟩
  intro a ha b hb
  rw [List.mem_range'_1] at hb
  rcases h a ha with h | h <;> omega

theorem EF.mem_ins (s l t : ℕ) (S : List ℕ) (ht : t ≤ l) (x : ℕ) :
    x ∈ (List.range' s l).take t ++ S ++ (List.range' s l).drop t ↔
      x ∈ S ∨ (s ≤ x ∧ x < s + l) := by
  have e : (List.range' s l).take t ++ (List.range' s l).drop t = List.range' s l :=
    List.take_append_drop t _
  constructor
  · intro hx
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with h | h
    · right
      have := List.mem_of_mem_take h
      rwa [List.mem_range'_1] at this
    · rcases List.mem_append.mp h with h | h
      · left; exact h
      · right
        have := List.mem_of_mem_drop h
        rwa [List.mem_range'_1] at this
  · intro hx
    rw [List.append_assoc]
    rcases hx with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · have hx' : x ∈ (List.range' s l).take t ++ (List.range' s l).drop t := by
        rw [e, List.mem_range'_1]; exact h
      rcases List.mem_append.mp hx' with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h1)

theorem EF.nodup_ins (s l t : ℕ) (S : List ℕ) (ht : t ≤ l) (hS : S.Nodup)
    (h : ∀ x ∈ S, x < s ∨ s + l ≤ x) :
    ((List.range' s l).take t ++ S ++ (List.range' s l).drop t).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  have htake : ((List.range' s l).take t).Nodup := (List.nodup_range').sublist (List.take_sublist _ _)
  have hdrop : ((List.range' s l).drop t).Nodup := (List.nodup_range').sublist (List.drop_sublist _ _)
  have htk : ∀ a ∈ (List.range' s l).take t, s ≤ a ∧ a < s + t := by
    intro a ha
    rw [List.take_range'_of_length_ge ht, List.mem_range'_1] at ha
    exact ha
  have hdk : ∀ b ∈ (List.range' s l).drop t, s + t ≤ b ∧ b < s + l := by
    intro b hb
    rw [List.drop_range', List.mem_range'_1] at hb
    omega
  refine ⟨htake, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hS, hdrop, ?_⟩
    intro a ha b hb
    have hb' := hdk b hb
    rcases h a ha with h | h <;> omega
  · intro a ha b hb hne
    have ha' := htk a ha
    rcases List.mem_append.mp hb with h1 | h1
    · rcases h b h1 with h | h <;> omega
    · have hb' := hdk b h1
      omega


def EF.W1 (n a : ℕ) : List ℕ := 1 :: a :: (List.range' 2 (a - 2) ++ List.range' (a + 1) (n - a))
def EF.W2 (n a : ℕ) : List ℕ := 2 :: 1 :: a :: (List.range' 3 (a - 3) ++ List.range' (a + 1) (n - a))
def EF.Wtop (n : ℕ) : List ℕ := n :: 1 :: List.range' 2 (n - 2)
def EF.WM1 (n k t : ℕ) : List ℕ :=
  k :: 1 :: ((List.range' (k + 1) (n - k)).take t ++ List.range' 2 (k - 2) ++ (List.range' (k + 1) (n - k)).drop t)
def EF.WM2 (n k b : ℕ) : List ℕ :=
  k :: 1 :: b :: (List.range' 2 (k - 2) ++ (List.range' (k + 1) (b - k - 1) ++ List.range' (b + 1) (n - b)))

theorem EF.mem_two_ranges (x s1 l1 s2 l2 : ℕ) :
    x ∈ List.range' s1 l1 ++ List.range' s2 l2 ↔ (s1 ≤ x ∧ x < s1 + l1) ∨ (s2 ≤ x ∧ x < s2 + l2) := by
  rw [List.mem_append, List.mem_range'_1, List.mem_range'_1]

theorem EF.nodup_two_ranges (s1 l1 s2 l2 : ℕ) (h : s1 + l1 ≤ s2) :
    (List.range' s1 l1 ++ List.range' s2 l2).Nodup := by
  apply EF.nodup_app_range
  · exact List.nodup_range'
  · intro x hx
    rw [List.mem_range'_1] at hx
    left; omega

theorem EF.W1_perm (n a : ℕ) (ha : 2 ≤ a) (han : a ≤ n) : (EF.W1 n a).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.W1, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, EF.nodup_two_ranges _ _ _ _ (by omega)⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_range'_1]
      omega
    · simp only [List.mem_append, List.mem_range'_1]
      omega
  · intro x
    simp only [EF.W1, List.mem_cons, List.mem_append, List.mem_range'_1]
    omega

theorem EF.W2_perm (n a : ℕ) (ha : 3 ≤ a) (han : a ≤ n) : (EF.W2 n a).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.W2, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, EF.nodup_two_ranges _ _ _ _ (by omega)⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_range'_1]
      omega
    · simp only [List.mem_cons, List.mem_append, List.mem_range'_1]
      omega
    · simp only [List.mem_append, List.mem_range'_1]
      omega
  · intro x
    simp only [EF.W2, List.mem_cons, List.mem_append, List.mem_range'_1]
    omega

theorem EF.Wtop_perm (n : ℕ) (hn : 2 ≤ n) : (EF.Wtop n).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.Wtop, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_range'⟩
    · simp only [List.mem_cons, List.mem_range'_1]
      omega
    · simp only [List.mem_range'_1]
      omega
  · intro x
    simp only [EF.Wtop, List.mem_cons, List.mem_range'_1]
    omega

theorem EF.WM1_perm (n k t : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) :
    (EF.WM1 n k t).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.WM1, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · rw [EF.mem_ins _ _ _ _ ht] at h
        rcases h with h | h
        · rw [List.mem_range'_1] at h; omega
        · omega
    · rw [EF.mem_ins _ _ _ _ ht]
      rintro (h | h)
      · rw [List.mem_range'_1] at h; omega
      · omega
    · apply EF.nodup_ins _ _ _ _ ht List.nodup_range'
      intro x hx
      rw [List.mem_range'_1] at hx
      left; omega
  · intro x
    simp only [EF.WM1, List.mem_cons]
    rw [EF.mem_ins _ _ _ _ ht, List.mem_range'_1]
    omega

theorem EF.WM2_perm (n k b : ℕ) (hk : 3 ≤ k) (hb : k + 2 ≤ b) (hbn : b ≤ n) :
    (EF.WM2 n k b).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.WM2, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_range'_1]
      omega
    · simp only [List.mem_cons, List.mem_append, List.mem_range'_1]
      omega
    · simp only [List.mem_append, List.mem_range'_1]
      omega
    · rw [List.nodup_append]
      refine ⟨List.nodup_range', EF.nodup_two_ranges _ _ _ _ (by omega), ?_⟩
      intro x hx y hy
      rw [List.mem_range'_1] at hx
      rcases List.mem_append.mp hy with hy | hy <;> (rw [List.mem_range'_1] at hy; omega)
  · intro x
    simp only [EF.WM2, List.mem_cons, List.mem_append, List.mem_range'_1]
    omega


-- generic: entries of a list P ++ S ++ Q where P, Q are pieces of range' s l
theorem EF.W1_get (n a i : ℕ) (ha : 2 ≤ a) (han : a ≤ n) (hi : i < n) :
    (EF.W1 n a).getD i 0 =
      if i = 0 then 1 else if i = 1 then a else if i < a then i else i + 1 := by
  unfold EF.W1
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases h : i + 1 + 1 < a
    · rw [if_pos h, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ (by omega)]
      omega
    · rw [if_neg h, EF.app_get_right _ _ _ (by simp; omega)]
      simp only [List.length_range']
      rw [EF.range_get _ _ _ (by omega)]
      omega

theorem EF.W2_get (n a i : ℕ) (ha : 3 ≤ a) (han : a ≤ n) (hi : i < n) :
    (EF.W2 n a).getD i 0 =
      if i = 0 then 2 else if i = 1 then 1 else if i = 2 then a else if i < a then i else i + 1 := by
  unfold EF.W2
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h : i + 1 + 1 + 1 < a
    · rw [if_pos h, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ (by omega)]
      omega
    · rw [if_neg h, EF.app_get_right _ _ _ (by simp; omega)]
      simp only [List.length_range']
      rw [EF.range_get _ _ _ (by omega)]
      omega

theorem EF.Wtop_get (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    (EF.Wtop n).getD i 0 = if i = 0 then n else if i = 1 then 1 else i := by
  unfold EF.Wtop
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ]
    rw [if_neg (by omega), if_neg (by omega), EF.range_get _ _ _ (by omega)]
    omega

theorem EF.WM1_get (n k t i : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) (hi : i < n) :
    (EF.WM1 n k t).getD i 0 =
      if i = 0 then k else if i = 1 then 1 else
      if i - 2 < t then k + 1 + (i - 2)
      else if i - 2 < t + (k - 2) then 2 + (i - 2 - t)
      else k + 1 + (i - 2 - (k - 2)) := by
  unfold EF.WM1
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [EF.ins_get _ _ _ _ ht _ (by simp only [List.length_range']; omega)]
    simp only [List.length_range']
    have : i + 1 + 1 - 2 = i := by omega
    rw [this]
    split_ifs with c1 c2
    · rfl
    · rw [EF.range_get _ _ _ (by omega)]
    · rfl

theorem EF.WM2_get (n k b i : ℕ) (hk : 3 ≤ k) (hb : k + 2 ≤ b) (hbn : b ≤ n) (hi : i < n) :
    (EF.WM2 n k b).getD i 0 =
      if i = 0 then k else if i = 1 then 1 else if i = 2 then b else
      if i < k + 1 then i - 1
      else if i < b then i
      else i + 1 := by
  unfold EF.WM2
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h1 : i + 1 + 1 + 1 < k + 1
    · rw [if_pos h1, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ (by omega)]
      omega
    · rw [if_neg h1, EF.app_get_right _ _ _ (by simp; omega)]
      simp only [List.length_range']
      by_cases h2 : i + 1 + 1 + 1 < b
      · rw [if_pos h2, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ (by omega)]
        omega
      · rw [if_neg h2, EF.app_get_right _ _ _ (by simp; omega)]
        simp only [List.length_range']
        rw [EF.range_get _ _ _ (by omega)]
        omega


theorem EF.len_perm (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 n)) : w.length = n := by
  rw [hp.length_eq, List.length_range']

theorem EF.W1_fish (n a : ℕ) (ha : 2 ≤ a) (han : a ≤ n) : EggeFishburnEq38.isFishburn (EF.W1 n a) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.W1_perm n a ha han)] at hj
  rw [EF.W1_get n a i ha han (by omega), EF.W1_get n a j ha han hj, EF.W1_get n a (i+1) ha han (by omega)]
  grind

theorem EF.W1_no321 (n a : ℕ) (ha : 2 ≤ a) (han : a ≤ n) : ¬ EF.Has321 (EF.W1 n a) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.W1_perm n a ha han)] at hk
  simp only [EF.W1_get n a i ha han (by omega), EF.W1_get n a j ha han (by omega),
    EF.W1_get n a k ha han hk] at h1 h2
  grind

theorem EF.W1_no1243 (n a : ℕ) (ha : 2 ≤ a) (han : a ≤ n) : ¬ EF.Has1243 (EF.W1 n a) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.W1_perm n a ha han)] at hl
  simp only [EF.W1_get n a i ha han (by omega), EF.W1_get n a j ha han (by omega),
    EF.W1_get n a k ha han (by omega), EF.W1_get n a l ha han hl] at h1 h2 h3
  grind

theorem EF.W2_fish (n a : ℕ) (ha : 3 ≤ a) (han : a ≤ n) : EggeFishburnEq38.isFishburn (EF.W2 n a) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.W2_perm n a ha han)] at hj
  rw [EF.W2_get n a i ha han (by omega), EF.W2_get n a j ha han hj, EF.W2_get n a (i+1) ha han (by omega)]
  grind

theorem EF.W2_no321 (n a : ℕ) (ha : 3 ≤ a) (han : a ≤ n) : ¬ EF.Has321 (EF.W2 n a) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.W2_perm n a ha han)] at hk
  simp only [EF.W2_get n a i ha han (by omega), EF.W2_get n a j ha han (by omega),
    EF.W2_get n a k ha han hk] at h1 h2
  grind

theorem EF.W2_no1243 (n a : ℕ) (ha : 3 ≤ a) (han : a ≤ n) : ¬ EF.Has1243 (EF.W2 n a) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.W2_perm n a ha han)] at hl
  simp only [EF.W2_get n a i ha han (by omega), EF.W2_get n a j ha han (by omega),
    EF.W2_get n a k ha han (by omega), EF.W2_get n a l ha han hl] at h1 h2 h3
  grind

theorem EF.Wtop_fish (n : ℕ) (hn : 2 ≤ n) : EggeFishburnEq38.isFishburn (EF.Wtop n) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.Wtop_perm n hn)] at hj
  rw [EF.Wtop_get n i hn (by omega), EF.Wtop_get n j hn hj, EF.Wtop_get n (i+1) hn (by omega)]
  grind

theorem EF.Wtop_no321 (n : ℕ) (hn : 2 ≤ n) : ¬ EF.Has321 (EF.Wtop n) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.Wtop_perm n hn)] at hk
  simp only [EF.Wtop_get n i hn (by omega), EF.Wtop_get n j hn (by omega),
    EF.Wtop_get n k hn hk] at h1 h2
  grind

theorem EF.Wtop_no1243 (n : ℕ) (hn : 2 ≤ n) : ¬ EF.Has1243 (EF.Wtop n) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.Wtop_perm n hn)] at hl
  simp only [EF.Wtop_get n i hn (by omega), EF.Wtop_get n j hn (by omega),
    EF.Wtop_get n k hn (by omega), EF.Wtop_get n l hn hl] at h1 h2 h3
  grind

theorem EF.WM1_fish (n k t : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) :
    EggeFishburnEq38.isFishburn (EF.WM1 n k t) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.WM1_perm n k t hk hkn ht)] at hj
  rw [EF.WM1_get n k t i hk hkn ht (by omega), EF.WM1_get n k t j hk hkn ht hj,
    EF.WM1_get n k t (i+1) hk hkn ht (by omega)]
  grind

theorem EF.WM1_no321 (n k t : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) :
    ¬ EF.Has321 (EF.WM1 n k t) := by
  rintro ⟨i, j, l, hij, hjl, hl, h1, h2⟩
  rw [EF.len_perm n _ (EF.WM1_perm n k t hk hkn ht)] at hl
  simp only [EF.WM1_get n k t i hk hkn ht (by omega), EF.WM1_get n k t j hk hkn ht (by omega),
    EF.WM1_get n k t l hk hkn ht hl] at h1 h2
  grind

theorem EF.WM1_no1243 (n k t : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) :
    ¬ EF.Has1243 (EF.WM1 n k t) := by
  rintro ⟨i, j, p, l, hij, hjp, hpl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.WM1_perm n k t hk hkn ht)] at hl
  simp only [EF.WM1_get n k t i hk hkn ht (by omega), EF.WM1_get n k t j hk hkn ht (by omega),
    EF.WM1_get n k t p hk hkn ht (by omega), EF.WM1_get n k t l hk hkn ht hl] at h1 h2 h3
  grind

theorem EF.WM2_fish (n k b : ℕ) (hk : 3 ≤ k) (hb : k + 2 ≤ b) (hbn : b ≤ n) :
    EggeFishburnEq38.isFishburn (EF.WM2 n k b) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.WM2_perm n k b hk hb hbn)] at hj
  rw [EF.WM2_get n k b i hk hb hbn (by omega), EF.WM2_get n k b j hk hb hbn hj,
    EF.WM2_get n k b (i+1) hk hb hbn (by omega)]
  grind

theorem EF.WM2_no321 (n k b : ℕ) (hk : 3 ≤ k) (hb : k + 2 ≤ b) (hbn : b ≤ n) :
    ¬ EF.Has321 (EF.WM2 n k b) := by
  rintro ⟨i, j, l, hij, hjl, hl, h1, h2⟩
  rw [EF.len_perm n _ (EF.WM2_perm n k b hk hb hbn)] at hl
  have hinc : ∀ p q, 3 ≤ p → p < q → q < n →
      (EF.WM2 n k b).getD p 0 < (EF.WM2 n k b).getD q 0 := by
    intro p q hp hpq hqn
    rw [EF.WM2_get n k b p hk hb hbn (by omega), EF.WM2_get n k b q hk hb hbn hqn]
    split_ifs <;> omega
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · have hi2 : i < 2 := by omega
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [EF.WM2_get n k b 1 hk hb hbn (by omega), EF.WM2_get n k b l hk hb hbn hl] at h1
      split_ifs at h1 <;> omega
    · rw [EF.WM2_get n k b 0 hk hb hbn (by omega), EF.WM2_get n k b 2 hk hb hbn (by omega)] at h2; simp at h2
      omega
    · rw [EF.WM2_get n k b 1 hk hb hbn (by omega), EF.WM2_get n k b 2 hk hb hbn (by omega)] at h2; simp at h2
      omega
  · have := hinc j l hj3 hjl hl
    omega


theorem EF.WM2_no1243 (n k b : ℕ) (hk : 3 ≤ k) (hb : k + 2 ≤ b) (hbn : b ≤ n) :
    ¬ EF.Has1243 (EF.WM2 n k b) := by
  rintro ⟨i, j, p, l, hij, hjp, hpl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.WM2_perm n k b hk hb hbn)] at hl
  simp only [EF.WM2_get n k b i hk hb hbn (by omega), EF.WM2_get n k b j hk hb hbn (by omega),
    EF.WM2_get n k b p hk hb hbn (by omega), EF.WM2_get n k b l hk hb hbn hl] at h1 h2 h3
  grind


theorem EF.A_mid (n k : ℕ) (w : List ℕ) (hk : 3 ≤ k) (hkn : k < n)
    (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnEq38.isFishburn w)
    (h321 : ¬ EF.Has321 w) (h1243 : ¬ EF.Has1243 w)
    (h0 : w.getD 0 0 = k) (h1 : w.getD 1 0 = 1) :
    (∃ t, t ≤ n - k ∧ w = EF.WM1 n k t) ∨
    (∃ b, k + 2 ≤ b ∧ b ≤ n ∧ w = EF.WM2 n k b) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have hidxk : w.idxOf k = 0 := EF.idx_unique w hnd k 0 (by omega) h0
  have hidx1 : w.idxOf 1 = 1 := EF.idx_unique w hnd 1 1 (by omega) h1
  have hpos2 : ∀ x, x ∈ w → x ≠ k → x ≠ 1 → 2 ≤ w.idxOf x := by
    intro x hx hxk hx1
    by_contra hc
    push Not at hc
    have : w.idxOf x = 0 ∨ w.idxOf x = 1 := by omega
    rcases this with h | h
    · have := EF.idx_get w x hx; rw [h, h0] at this; exact hxk this.symm
    · have := EF.idx_get w x hx; rw [h, h1] at this; exact hx1 this.symm
  -- 1. Small values (2 ≤ x < k) appear in strictly increasing order
  have hS_incr : ∀ x y, 2 ≤ x → x < k → 2 ≤ y → y < k →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hx2 hxk hy2 hyk hxy
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    by_contra hc
    push Not at hc
    have hne : x ≠ y := by intro h; subst h; omega
    apply h321
    refine ⟨0, w.idxOf x, w.idxOf y, ?_, hxy, EF.idx_lt w y hyw, ?_, ?_⟩
    · have := hpos2 x hxw (by omega) (by omega); omega
    · rw [EF.idx_get w y hyw, EF.idx_get w x hxw]; omega
    · rw [EF.idx_get w x hxw, h0]; omega
  -- 2. No large value (k < z ≤ n) lies between two small values
  have hno_between : ∀ x y z, 2 ≤ x → x < y → y < k → k < z → z ≤ n →
      ¬ (w.idxOf x < w.idxOf z ∧ w.idxOf z < w.idxOf y) := by
    intro x y z hx2 hxy hyk hkz hzn ⟨hxz, hzy⟩
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    have hzw : z ∈ w := (hmem z).mpr (by omega)
    apply h1243
    refine ⟨1, w.idxOf x, w.idxOf z, w.idxOf y, ?_, hxz, hzy, EF.idx_lt w y hyw, ?_, ?_, ?_⟩
    · have := hpos2 x hxw (by omega) (by omega); omega
    · rw [h1, EF.idx_get w x hxw]; omega
    · rw [EF.idx_get w x hxw, EF.idx_get w y hyw]; omega
    · rw [EF.idx_get w y hyw, EF.idx_get w z hzw]; omega
  have h2w : 2 ∈ w := (hmem 2).mpr (by omega)
  have hkm1w : k - 1 ∈ w := (hmem (k - 1)).mpr (by omega)
  -- Every large value is either before 2 or after every small value
  have hL_split : ∀ z, k < z → z ≤ n →
      w.idxOf z < w.idxOf 2 ∨ ∀ x, 2 ≤ x → x < k → w.idxOf x < w.idxOf z := by
    intro z hkz hzn
    have hzw : z ∈ w := (hmem z).mpr (by omega)
    rcases Nat.lt_or_ge (w.idxOf z) (w.idxOf 2) with hlt | hge
    · left; exact hlt
    · right
      intro x hx2 hxk
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      have hne2 : w.idxOf z ≠ w.idxOf 2 := EF.idx_ne_of_ne w z 2 hzw h2w (by omega)
      have h2ltz : w.idxOf 2 < w.idxOf z := by omega
      by_cases hx_eq : x = 2
      · subst hx_eq; exact h2ltz
      · by_contra hc
        push Not at hc
        have hnex : w.idxOf z ≠ w.idxOf x := EF.idx_ne_of_ne w z x hzw hxw (by omega)
        exact hno_between 2 x z (by omega) (by omega) hxk hkz hzn ⟨h2ltz, by omega⟩
  -- Define P = large values before 2, t = |P|
  let P : Finset ℕ := (Finset.Ioc k n).filter (fun z => w.idxOf z < w.idxOf 2)
  set t := P.card with ht_def
  have ht_le : t ≤ n - k := by
    have : P.card ≤ (Finset.Ioc k n).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Ioc] at this
    exact this
  -- idx 2 = 2 + t
  have hidx2 : w.idxOf 2 = 2 + t := by
    rw [EF.idx_eq_card w hnd 2 h2w]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf 2) = insert k (insert 1 P) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, P, Finset.mem_Ioc]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hyk : y = k
        · left; exact hyk
        by_cases hy1 : y = 1
        · right; left; exact hy1
        right; right
        have hyl : k < y := by
          by_contra hle
          push Not at hle
          have := hS_incr y 2 (by omega) (by omega) (by omega) (by omega) hlt
          omega
        exact ⟨⟨hyl, hyb.2⟩, hlt⟩
      · intro hy
        have h2pos := hpos2 2 h2w (by omega) (by omega)
        rcases hy with hyk | rfl | ⟨⟨hyl, hyn⟩, hlt⟩
        · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
        · exact ⟨(hmem y).mpr (by omega), hlt⟩
    rw [hset]
    have hkP : k ∉ insert 1 P := by
      simp only [Finset.mem_insert, P, Finset.mem_filter, Finset.mem_Ioc]; omega
    have h1P : 1 ∉ P := by
      simp only [P, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [Finset.card_insert_of_notMem hkP, Finset.card_insert_of_notMem h1P]
    omega
  -- Small values x ∈ [2, k-1] have idxOf x = t + x
  have hidx_S : ∀ x, 2 ≤ x → x < k → w.idxOf x = t + x := by
    intro x hx2 hxk
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    rw [EF.idx_eq_card w hnd x hxw]
    have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
        insert k (insert 1 (P ∪ Finset.Ico 2 x)) := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
        P, Finset.mem_Ioc, Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hlt⟩
        have hyb := (hmem y).mp hy
        by_cases hyk : y = k
        · left; exact hyk
        by_cases hy1 : y = 1
        · right; left; exact hy1
        right; right
        by_cases hyl : k < y
        · left
          rcases hL_split y hyl hyb.2 with h | h
          · exact ⟨⟨hyl, hyb.2⟩, h⟩
          · have := h x hx2 hxk; omega
        · right
          have := hS_incr y x (by omega) (by omega) hx2 hxk hlt
          omega
      · intro hy
        have hxpos := hpos2 x hxw (by omega) (by omega)
        have h2le : w.idxOf 2 ≤ w.idxOf x := by
          by_cases hx_eq : x = 2
          · subst hx_eq; omega
          · by_contra hc; push Not at hc
            have := hS_incr x 2 hx2 hxk (by omega) (by omega) hc
            omega
        rcases hy with hyk | rfl | ⟨⟨hyl, hyn⟩, hlt⟩ | ⟨hy2, hyx⟩
        · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
        · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
        · exact ⟨(hmem y).mpr (by omega), by omega⟩
        · have hyw : y ∈ w := (hmem y).mpr (by omega)
          refine ⟨hyw, ?_⟩
          by_contra hc; push Not at hc
          have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
          have := hS_incr x y hx2 hxk hy2 (by omega) (by omega)
          omega
    rw [hset]
    have hdisj : Disjoint P (Finset.Ico 2 x) := by
      rw [Finset.disjoint_left]; intro z hz hz'
      simp only [P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hz hz'; omega
    have h1n : 1 ∉ P ∪ Finset.Ico 2 x := by
      simp only [Finset.mem_union, P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hkn' : k ∉ insert 1 (P ∪ Finset.Ico 2 x) := by
      simp only [Finset.mem_insert, Finset.mem_union, P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [Finset.card_insert_of_notMem hkn', Finset.card_insert_of_notMem h1n,
      Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
    omega
  -- 3. Large values in P are strictly increasing
  have hP_incr : ∀ x y, x ∈ P → y ∈ P → w.idxOf x < w.idxOf y → x < y := by
    intro x y hx hy hxy
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hx hy
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    by_contra hc; push Not at hc
    have hne : x ≠ y := by intro h; subst h; omega
    apply h321
    refine ⟨w.idxOf x, w.idxOf y, w.idxOf 2, hxy, hy.2, EF.idx_lt w 2 h2w, ?_, ?_⟩
    · rw [EF.idx_get w 2 h2w, EF.idx_get w y hyw]; omega
    · rw [EF.idx_get w y hyw, EF.idx_get w x hxw]; omega
  -- 4. Large values not in P (i.e. in Q) are strictly increasing
  have hQ_incr : ∀ x y, k < x → x ≤ n → x ∉ P → k < y → y ≤ n → y ∉ P →
      w.idxOf x < w.idxOf y → x < y := by
    intro x y hkx hxn hxP hky hyn hyP hxy
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    have h2ltx : w.idxOf 2 < w.idxOf x := by
      rcases hL_split x hkx hxn with h | h
      · exfalso; exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkx, hxn⟩, h⟩)
      · exact h 2 (by omega) (by omega)
    by_contra hc; push Not at hc
    have hne : x ≠ y := by intro h; subst h; omega
    apply h1243
    refine ⟨1, w.idxOf 2, w.idxOf x, w.idxOf y, ?_, h2ltx, hxy, EF.idx_lt w y hyw, ?_, ?_, ?_⟩
    · have := hpos2 2 h2w (by omega) (by omega); omega
    · rw [h1, EF.idx_get w 2 h2w]; omega
    · rw [EF.idx_get w 2 h2w, EF.idx_get w y hyw]; omega
    · rw [EF.idx_get w y hyw, EF.idx_get w x hxw]; omega
  -- Positions 2 .. 2+t-1 hold elements of P
  have hpos_in_P : ∀ i, 2 ≤ i → i < 2 + t → w.getD i 0 ∈ P := by
    intro i hi2 hit
    have hi : i < w.length := by omega
    have hgw := EF.g_mem w i hi
    have hgb := (hmem _).mp hgw
    have hidxg : w.idxOf (w.getD i 0) = i := EF.idx_of_get w hnd i hi
    have hne1 : w.getD i 0 ≠ 1 := by intro h; rw [h, hidx1] at hidxg; omega
    have hnek : w.getD i 0 ≠ k := by intro h; rw [h, hidxk] at hidxg; omega
    have hgt : k < w.getD i 0 := by
      by_contra hle; push Not at hle
      have := hidx_S (w.getD i 0) (by omega) (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hgb.2⟩, by omega⟩
  -- Helper: if P = Ioc k (k + t), then w = WM1 n k t
  have hWM1_of_P : P = Finset.Ioc k (k + t) → w = EF.WM1 n k t := by
    intro hPeq
    -- idx of x ∈ P is x - k + 1
    have hidx_P : ∀ x, k < x → x ≤ k + t → w.idxOf x = x - k + 1 := by
      intro x hkx hxt
      have hxP : x ∈ P := by rw [hPeq]; exact Finset.mem_Ioc.mpr ⟨hkx, hxt⟩
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      rw [EF.idx_eq_card w hnd x hxw]
      have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
          insert k (insert 1 (Finset.Ioc k (x - 1))) := by
        ext y
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Ioc]
        constructor
        · rintro ⟨hy, hlt⟩
          have hyb := (hmem y).mp hy
          by_cases hyk : y = k
          · left; exact hyk
          by_cases hy1 : y = 1
          · right; left; exact hy1
          right; right
          have hxlt2 : w.idxOf x < w.idxOf 2 := (Finset.mem_filter.mp hxP).2
          have hyP : y ∈ P := by
            have hyl : k < y := by
              by_contra hle; push Not at hle
              have := hidx_S y (by omega) (by omega); omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyl, hyb.2⟩, by omega⟩
          have := hP_incr y x hyP hxP hlt
          have hyP' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hyP).1
          omega
        · intro hy
          have hxpos := hpos2 x hxw (by omega) (by omega)
          rcases hy with hyk | rfl | ⟨hyk, hyx⟩
          · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
          · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
          · have hyw : y ∈ w := (hmem y).mpr (by omega)
            have hyP : y ∈ P := by rw [hPeq]; exact Finset.mem_Ioc.mpr ⟨hyk, by omega⟩
            refine ⟨hyw, ?_⟩
            by_contra hc; push Not at hc
            have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
            have := hP_incr x y hxP hyP (by omega)
            omega
      rw [hset]
      have h1n : 1 ∉ Finset.Ioc k (x - 1) := by simp only [Finset.mem_Ioc]; omega
      have hkn' : k ∉ insert 1 (Finset.Ioc k (x - 1)) := by simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [Finset.card_insert_of_notMem hkn', Finset.card_insert_of_notMem h1n, Nat.card_Ioc]
      omega
    -- idx of x ∈ Q (k + t < x ≤ n) is x - 1
    have hidx_Q : ∀ x, k + t < x → x ≤ n → w.idxOf x = x - 1 := by
      intro x hkxt hxn
      have hxP : x ∉ P := by rw [hPeq]; simp only [Finset.mem_Ioc]; omega
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      rw [EF.idx_eq_card w hnd x hxw]
      have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
          insert k (insert 1 (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1))) := by
        ext y
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Ico, Finset.mem_Ioc]
        constructor
        · rintro ⟨hy, hlt⟩
          have hyb := (hmem y).mp hy
          by_cases hyk : y = k
          · left; exact hyk
          by_cases hy1 : y = 1
          · right; left; exact hy1
          right; right
          by_cases hyl : y < k
          · left; omega
          · right
            by_cases hyP : y ∈ P
            · rw [hPeq] at hyP; simp only [Finset.mem_Ioc] at hyP; omega
            · have := hQ_incr y x (by omega) hyb.2 hyP (by omega) hxn hxP hlt
              omega
        · intro hy
          have hxpos := hpos2 x hxw (by omega) (by omega)
          have hS_lt_x : ∀ z, 2 ≤ z → z < k → w.idxOf z < w.idxOf x := by
            rcases hL_split x (by omega) hxn with h | h
            · exfalso; exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hxn⟩, h⟩)
            · exact h
          rcases hy with hyk | rfl | ⟨hy2, hyk⟩ | ⟨hyk, hyx⟩
          · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
          · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
          · exact ⟨(hmem y).mpr (by omega), hS_lt_x y hy2 hyk⟩
          · have hyw : y ∈ w := (hmem y).mpr (by omega)
            refine ⟨hyw, ?_⟩
            by_cases hyP : y ∈ P
            · have h1 := (Finset.mem_filter.mp hyP).2
              have h2 := hS_lt_x 2 (by omega) (by omega)
              omega
            · by_contra hc; push Not at hc
              have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
              have := hQ_incr x y (by omega) hxn hxP hyk (by omega) hyP (by omega)
              omega
      rw [hset]
      have hdisj : Disjoint (Finset.Ico 2 k) (Finset.Ioc k (x - 1)) := by
        rw [Finset.disjoint_left]; intro z hz hz'
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at hz hz'; omega
      have h1n : 1 ∉ Finset.Ico 2 k ∪ Finset.Ioc k (x - 1) := by
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
      have hkn' : k ∉ insert 1 (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [Finset.card_insert_of_notMem hkn', Finset.card_insert_of_notMem h1n,
        Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ioc]
      omega
    -- Assemble w = WM1 n k t via List.ext_getElem
    apply List.ext_getElem
    · rw [hlen, EF.len_perm n _ (EF.WM1_perm n k t hk hkn ht_le)]
    · intro i hi hi'
      rw [← EF.g_eq w i hi, ← EF.g_eq (EF.WM1 n k t) i hi']
      rw [EF.WM1_get n k t i hk hkn ht_le (by omega)]
      split_ifs with c0 c1 c2 c3
      · subst c0; exact h0
      · subst c1; exact h1
      · have hv := hidx_P (k + 1 + (i - 2)) (by omega) (by omega)
        exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
      · have hv := hidx_S (2 + (i - 2 - t)) (by omega) (by omega)
        exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
      · have hv := hidx_Q (k + 1 + (i - 2 - (k - 2))) (by omega) (by omega)
        exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
  -- Split on t = 0, t = 1, t ≥ 2
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · interval_cases t
    · -- t = 0
      left; refine ⟨0, by omega, hWM1_of_P ?_⟩
      rw [Finset.card_eq_zero.mp ht_def.symm]
      ext z; simp only [Finset.notMem_empty, Finset.mem_Ioc, false_iff]; omega
    · -- t = 1: let b = w[2]
      have h2len : 2 < w.length := by omega
      obtain ⟨b, hbdef⟩ : ∃ b, b = w.getD 2 0 := ⟨_, rfl⟩
      have hbP : b ∈ P := hbdef ▸ hpos_in_P 2 (by omega) (by omega)
      have hb_b := Finset.mem_Ioc.mp (Finset.mem_filter.mp hbP).1
      have hP_eq : P = {b} := by
        exact (Finset.card_eq_one.mp ht_def.symm).elim fun x hx => by
          rw [hx] at hbP; simp only [Finset.mem_singleton] at hbP; subst hbP; exact hx
      by_cases hbk1 : b = k + 1
      · left; refine ⟨1, by omega, hWM1_of_P ?_⟩
        rw [hP_eq, hbk1]; ext z; simp only [Finset.mem_singleton, Finset.mem_Ioc]; omega
      · right
        refine ⟨b, by omega, hb_b.2, ?_⟩
        have hidxb : w.idxOf b = 2 := EF.idx_unique w hnd b 2 h2len hbdef.symm
        -- idx of x ∈ Q: if k < x < b then idx = x + 1? wait: pos 0=k,1=1,2=b, 3..k = 2..k-1, k+1.. = k+1..b-1, b+1..n
        -- So for k < x < b: before x are k, 1, b, 2..k-1 (k-2), k+1..x-1 (x-k-1) -> total 3 + k-2 + x-k-1 = x!
        -- For b < x ≤ n: before x are k, 1, b, 2..k-1 (k-2), k+1..b-1 (b-k-1), b+1..x-1 (x-b-1) -> total x - 1!
        have hidx_Q1 : ∀ x, k < x → x < b → w.idxOf x = x := by
          intro x hkx hxb
          have hxP : x ∉ P := by rw [hP_eq]; simp; omega
          have hxw : x ∈ w := (hmem x).mpr (by omega)
          rw [EF.idx_eq_card w hnd x hxw]
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert k (insert 1 (insert b (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1)))) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
              Finset.mem_Ico, Finset.mem_Ioc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyk : y = k
              · left; exact hyk
              by_cases hy1 : y = 1
              · right; left; exact hy1
              by_cases hyb' : y = b
              · right; right; left; exact hyb'
              right; right; right
              by_cases hyl : y < k
              · left; omega
              · right
                have hyP : y ∉ P := by rw [hP_eq]; simp; omega
                have := hQ_incr y x (by omega) hyb.2 hyP hkx (by omega) hxP hlt
                omega
            · intro hy
              have hS_lt_x : ∀ z, 2 ≤ z → z < k → w.idxOf z < w.idxOf x := by
                rcases hL_split x hkx (by omega) with h | h
                · exfalso; exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkx, by omega⟩, h⟩)
                · exact h
              have h2ltx := hS_lt_x 2 (by omega) (by omega)
              rcases hy with hyk | rfl | hyb0 | ⟨hy2, hyk⟩ | ⟨hyk, hyx⟩
              · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
              · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
              · rw [hyb0]; exact ⟨(hmem b).mpr (by omega), by rw [hidxb]; omega⟩
              · exact ⟨(hmem y).mpr (by omega), hS_lt_x y hy2 hyk⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                have hyP : y ∉ P := by rw [hP_eq]; simp; omega
                refine ⟨hyw, ?_⟩
                by_contra hc; push Not at hc
                have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                have := hQ_incr x y hkx (by omega) hxP hyk (by omega) hyP (by omega)
                omega
          rw [hset]
          have hdisj : Disjoint (Finset.Ico 2 k) (Finset.Ioc k (x - 1)) := by
            rw [Finset.disjoint_left]; intro z hz hz'
            simp only [Finset.mem_Ico, Finset.mem_Ioc] at hz hz'; omega
          have hbn' : b ∉ Finset.Ico 2 k ∪ Finset.Ioc k (x - 1) := by
            simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
          have h1n : 1 ∉ insert b (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
          have hkn' : k ∉ insert 1 (insert b (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1))) := by
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
          rw [Finset.card_insert_of_notMem hkn', Finset.card_insert_of_notMem h1n,
            Finset.card_insert_of_notMem hbn', Finset.card_union_of_disjoint hdisj,
            Nat.card_Ico, Nat.card_Ioc]
          omega
        have hidx_Q2 : ∀ x, b < x → x ≤ n → w.idxOf x = x - 1 := by
          intro x hbx hxn
          have hxP : x ∉ P := by rw [hP_eq]; simp; omega
          have hxw : x ∈ w := (hmem x).mpr (by omega)
          rw [EF.idx_eq_card w hnd x hxw]
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert k (insert 1 (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1))) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union,
              Finset.mem_Ico, Finset.mem_Ioc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyk : y = k
              · left; exact hyk
              by_cases hy1 : y = 1
              · right; left; exact hy1
              right; right
              by_cases hyl : y < k
              · left; omega
              · right
                by_cases hyb' : y = b
                · omega
                · have hyP : y ∉ P := by rw [hP_eq]; simp; omega
                  have := hQ_incr y x (by omega) hyb.2 hyP (by omega) hxn hxP hlt
                  omega
            · intro hy
              have hS_lt_x : ∀ z, 2 ≤ z → z < k → w.idxOf z < w.idxOf x := by
                rcases hL_split x (by omega) hxn with h | h
                · exfalso; exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hxn⟩, h⟩)
                · exact h
              have h2ltx := hS_lt_x 2 (by omega) (by omega)
              rcases hy with hyk | rfl | ⟨hy2, hyk⟩ | ⟨hyk, hyx⟩
              · rw [hyk]; exact ⟨(hmem k).mpr (by omega), by rw [hidxk]; omega⟩
              · exact ⟨(hmem 1).mpr (by omega), by rw [hidx1]; omega⟩
              · exact ⟨(hmem y).mpr (by omega), hS_lt_x y hy2 hyk⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                by_cases hyb' : y = b
                · subst hyb'; exact ⟨hyw, by rw [hidxb]; omega⟩
                · have hyP : y ∉ P := by rw [hP_eq]; simp; omega
                  refine ⟨hyw, ?_⟩
                  by_contra hc; push Not at hc
                  have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                  have := hQ_incr x y (by omega) hxn hxP hyk (by omega) hyP (by omega)
                  omega
          rw [hset]
          have hdisj : Disjoint (Finset.Ico 2 k) (Finset.Ioc k (x - 1)) := by
            rw [Finset.disjoint_left]; intro z hz hz'
            simp only [Finset.mem_Ico, Finset.mem_Ioc] at hz hz'; omega
          have h1n : 1 ∉ Finset.Ico 2 k ∪ Finset.Ioc k (x - 1) := by
            simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
          have hkn' : k ∉ insert 1 (Finset.Ico 2 k ∪ Finset.Ioc k (x - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
          rw [Finset.card_insert_of_notMem hkn', Finset.card_insert_of_notMem h1n,
            Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ioc]
          omega
        apply List.ext_getElem
        · rw [hlen, EF.len_perm n _ (EF.WM2_perm n k b hk (by omega) hb_b.2)]
        · intro i hi hi'
          rw [← EF.g_eq w i hi, ← EF.g_eq (EF.WM2 n k b) i hi']
          rw [EF.WM2_get n k b i hk (by omega) hb_b.2 (by omega)]
          split_ifs with c0 c1 c2 c3 c4
          · subst c0; exact h0
          · subst c1; exact h1
          · subst c2; exact hbdef.symm
          · have hv := hidx_S (i - 1) (by omega) (by omega)
            exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
          · have hv := hidx_Q1 i (by omega) (by omega)
            exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
          · have hv := hidx_Q2 (i + 1) (by omega) (by omega)
            exact EF.get_of_idx w _ ((hmem _).mpr (by omega)) i (by omega)
  · -- t ≥ 2: show P = Ioc k (k + t)
    left
    refine ⟨t, ht_le, hWM1_of_P ?_⟩
    -- First show by induction on j < t - 1 that w.getD (2 + j) 0 = k + 1 + j
    have hP_prefix : ∀ j, j + 1 < t → w.getD (2 + j) 0 = k + 1 + j := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hp2 := hpos_in_P 2 (by omega) (by omega)
        have hp3 := hpos_in_P 3 (by omega) (by omega)
        have hlt : w.getD 2 0 < w.getD 3 0 := by
          apply hP_incr _ _ hp2 hp3
          rw [EF.idx_of_get w hnd 2 (by omega), EF.idx_of_get w hnd 3 (by omega)]; omega
        have h2b := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
        have hpm : w.getD 2 0 - 1 ∈ w := (hmem _).mpr (by omega)
        have hfp := EF.fish_pred w hf hnd 2 (by omega) hlt (w.idxOf (w.getD 2 0 - 1))
          (EF.idx_lt w _ hpm) (by rw [EF.idx_get w _ hpm]; omega)
        have : w.idxOf (w.getD 2 0 - 1) = 0 ∨ w.idxOf (w.getD 2 0 - 1) = 1 := by omega
        rcases this with h | h
        · have := EF.idx_get w _ hpm; rw [h, h0] at this; simp only [Nat.add_zero]; omega
        · have := EF.idx_get w _ hpm; rw [h, h1] at this; omega
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hp1 := hpos_in_P (2 + j + 1) (by omega) (by omega)
        have hp2 := hpos_in_P (2 + j + 2) (by omega) (by omega)
        have hlt : w.getD (2 + j + 1) 0 < w.getD (2 + j + 2) 0 := by
          apply hP_incr _ _ hp1 hp2
          rw [EF.idx_of_get w hnd (2 + j + 1) (by omega), EF.idx_of_get w hnd (2 + j + 2) (by omega)]
          omega
        have hgt : w.getD (2 + j) 0 < w.getD (2 + j + 1) 0 := by
          apply hP_incr _ _ (hpos_in_P (2 + j) (by omega) (by omega)) hp1
          rw [EF.idx_of_get w hnd (2 + j) (by omega), EF.idx_of_get w hnd (2 + j + 1) (by omega)]
          omega
        have hb1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
        have hpm : w.getD (2 + j + 1) 0 - 1 ∈ w := (hmem _).mpr (by omega)
        have hfp := EF.fish_pred w hf hnd (2 + j + 1) (by omega) hlt
          (w.idxOf (w.getD (2 + j + 1) 0 - 1)) (EF.idx_lt w _ hpm)
          (by rw [EF.idx_get w _ hpm]; omega)
        set q := w.idxOf (w.getD (2 + j + 1) 0 - 1)
        have hqval : w.getD q 0 = w.getD (2 + j + 1) 0 - 1 := EF.idx_get w _ hpm
        rcases Nat.lt_or_ge q 2 with hq2 | hq2
        · interval_cases q
          · rw [h0] at hqval; omega
          · rw [h1] at hqval; omega
        · -- 2 ≤ q ≤ 2 + j, so q = 2 + r with r ≤ j
          have hr : q - 2 + 1 < t := by omega
          -- Actually q - 2 ≤ j, if q - 2 < j then w[q] = k + 1 + (q-2) < k + 1 + j = w[2+j]
          -- and if q = 2 + j then w[q] = k + 1 + j
          by_cases hqj : q = 2 + j
          · rw [hqj, hprev] at hqval; have heq : 2 + (j + 1) = 2 + j + 1 := by omega
            rw [heq]; omega
          · have hqlt : q < 2 + j := by omega
            have hqltv : w.getD q 0 < w.getD (2 + j) 0 := by
              apply hP_incr _ _ (hpos_in_P q hq2 (by omega)) (hpos_in_P (2 + j) (by omega) (by omega))
              rw [EF.idx_of_get w hnd q (by omega), EF.idx_of_get w hnd (2 + j) (by omega)]
              omega
            omega
    -- Now show w.getD (2 + (t - 1)) 0 = k + t
    have hP_last : w.getD (2 + (t - 1)) 0 = k + t := by
      have hprev := hP_prefix (t - 2) (by omega)
      have hplast := hpos_in_P (2 + (t - 1)) (by omega) (by omega)
      have hgt : w.getD (2 + (t - 2)) 0 < w.getD (2 + (t - 1)) 0 := by
        apply hP_incr _ _ (hpos_in_P (2 + (t - 2)) (by omega) (by omega)) hplast
        rw [EF.idx_of_get w hnd (2 + (t - 2)) (by omega),
            EF.idx_of_get w hnd (2 + (t - 1)) (by omega)]
        omega
      by_contra hne
      have hbig : k + t < w.getD (2 + (t - 1)) 0 := by omega
      -- Then k + t ∉ P
      have hkt_not_P : k + t ∉ P := by
        intro hmemP
        have hlt2 := (Finset.mem_filter.mp hmemP).2
        set q := w.idxOf (k + t)
        have hktw : k + t ∈ w := (hmem (k + t)).mpr (by omega)
        have hq2 : 2 ≤ q := hpos2 (k + t) hktw (by omega) (by omega)
        have hqval : w.getD q 0 = k + t := EF.idx_get w (k + t) hktw
        rcases Nat.lt_or_ge q (2 + (t - 1)) with hql | hqg
        · have := hP_prefix (q - 2) (by omega)
          have heq : 2 + (q - 2) = q := by omega
          rw [heq, hqval] at this; omega
        · have : q = 2 + (t - 1) := by omega
          rw [this] at hqval; omega
      have hktw : k + t ∈ w := (hmem (k + t)).mpr (by omega)
      have hkt_after : 2 + (t - 1) < w.idxOf (k + t) := by
        rcases hL_split (k + t) (by omega) (by omega) with h | h
        · exfalso; exact hkt_not_P (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, h⟩)
        · have := h 2 (by omega) (by omega); omega
      -- (1, k+1, w[2+(t-1)], k+t) at positions (1, 2, 2+(t-1), idx (k+t)) is 1243!
      have hw2 : w.getD 2 0 = k + 1 := hP_prefix 0 (by omega)
      apply h1243
      refine ⟨1, 2, 2 + (t - 1), w.idxOf (k + t), by omega, by omega, hkt_after,
        EF.idx_lt w (k + t) hktw, ?_, ?_, ?_⟩
      · rw [h1, hw2]; omega
      · rw [hw2, EF.idx_get w (k + t) hktw]; omega
      · rw [EF.idx_get w (k + t) hktw]; omega
    -- Conclude P = Finset.Ioc k (k + t)
    have hsub : Finset.Ioc k (k + t) ⊆ P := by
      intro z hz
      simp only [Finset.mem_Ioc] at hz
      by_cases hlast : z = k + t
      · subst hlast
        rw [← hP_last]
        exact hpos_in_P (2 + (t - 1)) (by omega) (by omega)
      · have hje : w.getD (2 + (z - k - 1)) 0 = z := by
          have := hP_prefix (z - k - 1) (by omega)
          omega
        rw [← hje]
        exact hpos_in_P (2 + (z - k - 1)) (by omega) (by omega)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ioc]; omega)).symm


theorem EF.avoiders_A_iff (n : ℕ) (w : List ℕ) :
    w ∈ EggeFishburnEq38.avoiders n [[3, 2, 1], [1, 2, 4, 3]] ↔
      w.Perm (List.range' 1 n) ∧ EggeFishburnEq38.isFishburn w ∧
      ¬ EF.Has321 w ∧ ¬ EF.Has1243 w := by
  simp only [EggeFishburnEq38.avoiders, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, EF.occurs321_iff, EF.occurs1243_iff]

def EF.A_S1 (n : ℕ) : Finset (List ℕ) := (Finset.Icc 2 n).image (fun a => EF.W1 n a)
def EF.A_Stop (n : ℕ) : Finset (List ℕ) := {EF.Wtop n}
def EF.A_S2 (n : ℕ) : Finset (List ℕ) := (Finset.Icc 3 n).image (fun a => EF.W2 n a)
def EF.A_SM1 (n : ℕ) : Finset (List ℕ) :=
  ((Finset.Ico 3 n).sigma (fun k => Finset.range (n - k + 1))).image (fun p => EF.WM1 n p.1 p.2)
def EF.A_SM2 (n : ℕ) : Finset (List ℕ) :=
  ((Finset.Ico 3 n).sigma (fun k => Finset.Icc (k + 2) n)).image (fun p => EF.WM2 n p.1 p.2)

def EF.A_set (n : ℕ) : Finset (List ℕ) :=
  EF.A_S1 n ∪ EF.A_Stop n ∪ EF.A_S2 n ∪ EF.A_SM1 n ∪ EF.A_SM2 n

theorem EF.avoiders_A_eq (n : ℕ) (hn : 2 ≤ n) :
    EggeFishburnEq38.avoiders n [[3, 2, 1], [1, 2, 4, 3]] = (EF.A_set n : Set (List ℕ)) := by
  ext w
  rw [EF.avoiders_A_iff, Finset.mem_coe]
  simp only [EF.A_set, Finset.mem_union, EF.A_S1, EF.A_Stop, EF.A_S2, EF.A_SM1, EF.A_SM2,
    Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_sigma,
    Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨hp, hf, h321, h1243⟩
    rcases EF.one_pos n w hn hp hf h321 with h0 | h1
    · obtain ⟨a, ha2, han, hw⟩ := EF.A_start1 n w hn hp hf h321 h1243 h0
      left; left; left; left; exact ⟨a, ⟨ha2, han⟩, hw.symm⟩
    · obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
      set k := w.getD 0 0 with hk_def
      have hkb := (hmem k).mp (hk_def ▸ EF.g_mem w 0 (by omega))
      have hkne1 : k ≠ 1 := by
        intro h; have := EF.g_inj w hnd 0 1 (by omega) (by omega) (by rw [← hk_def, h, h1]); omega
      by_cases hkn : k = n
      · left; left; left; right
        exact EF.A_top n w hn hp h321 (by rw [← hk_def, hkn]) h1
      · by_cases hk2 : k = 2
        · have hn3 : 3 ≤ n := by omega
          obtain ⟨a, ha3, han, hw⟩ := EF.A_start2 n w hn3 hp hf h321 h1243 (by rw [← hk_def, hk2]) h1
          left; left; right; exact ⟨a, ⟨ha3, han⟩, hw.symm⟩
        · have hk3 : 3 ≤ k := by omega
          rcases EF.A_mid n k w hk3 (by omega) hp hf h321 h1243 hk_def.symm h1 with
            ⟨t, ht, hw⟩ | ⟨b, hb1, hb2, hw⟩
          · left; right; exact ⟨⟨k, t⟩, ⟨⟨hk3, by dsimp; omega⟩, by dsimp; omega⟩, hw.symm⟩
          · right; exact ⟨⟨k, b⟩, ⟨⟨hk3, by dsimp; omega⟩, ⟨hb1, hb2⟩⟩, hw.symm⟩
  · intro hw
    rcases hw with (((⟨a, ⟨ha2, han⟩, rfl⟩ | rfl) | ⟨a, ⟨ha3, han⟩, rfl⟩) |
        ⟨⟨k, t⟩, ⟨⟨hk3, hkn⟩, ht⟩, rfl⟩) | ⟨⟨k, b⟩, ⟨⟨hk3, hkn⟩, ⟨hb1, hb2⟩⟩, rfl⟩
    · exact ⟨EF.W1_perm n a ha2 han, EF.W1_fish n a ha2 han, EF.W1_no321 n a ha2 han, EF.W1_no1243 n a ha2 han⟩
    · exact ⟨EF.Wtop_perm n hn, EF.Wtop_fish n hn, EF.Wtop_no321 n hn, EF.Wtop_no1243 n hn⟩
    · exact ⟨EF.W2_perm n a ha3 han, EF.W2_fish n a ha3 han, EF.W2_no321 n a ha3 han, EF.W2_no1243 n a ha3 han⟩
    · dsimp at hk3 hkn ht
      exact ⟨EF.WM1_perm n k t hk3 hkn (by omega), EF.WM1_fish n k t hk3 hkn (by omega),
        EF.WM1_no321 n k t hk3 hkn (by omega), EF.WM1_no1243 n k t hk3 hkn (by omega)⟩
    · dsimp at hk3 hkn hb1 hb2
      exact ⟨EF.WM2_perm n k b hk3 hb1 hb2, EF.WM2_fish n k b hk3 hb1 hb2,
        EF.WM2_no321 n k b hk3 hb1 hb2, EF.WM2_no1243 n k b hk3 hb1 hb2⟩

theorem EF.WM1_idx2 (n k t : ℕ) (hk : 3 ≤ k) (hkn : k < n) (ht : t ≤ n - k) :
    (EF.WM1 n k t).idxOf 2 = 2 + t := by
  have hp := EF.WM1_perm n k t hk hkn ht
  obtain ⟨hlen, hnd, _⟩ := EF.perm_facts n _ hp
  apply EF.idx_unique _ hnd 2 (2 + t) (by omega)
  rw [EF.WM1_get n k t (2 + t) hk hkn ht (by omega)]
  split_ifs <;> omega

theorem EF.A_sum_mid (m : ℕ) :
    (∑ k ∈ Finset.Ico 3 m, (m - k + 1)) + (∑ k ∈ Finset.Ico 3 m, (m - k - 1)) =
      (m - 3) * (m - 2) := by
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ k ∈ Finset.Ico 3 m, (m - k + 1) + (m - k - 1) = 2 * (m - k) := by
    intro k hk; simp only [Finset.mem_Ico] at hk; omega
  rw [Finset.sum_congr rfl h2]
  clear h2
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge m 3 with hm | hm
    · interval_cases m <;> simp
    · rw [Finset.sum_Ico_succ_top hm]
      have hshift : ∑ k ∈ Finset.Ico 3 m, 2 * (m + 1 - k) =
          (∑ k ∈ Finset.Ico 3 m, 2 * (m - k)) + 2 * (m - 3) := by
        have : ∑ k ∈ Finset.Ico 3 m, 2 * (m + 1 - k) =
            ∑ k ∈ Finset.Ico 3 m, (2 * (m - k) + 2) := by
          apply Finset.sum_congr rfl; intro k hk; simp only [Finset.mem_Ico] at hk; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]; simp; ring
      rw [hshift, ih]
      have h1 : m + 1 - m = 1 := by omega
      have h2 : m + 1 - 3 = m - 2 := by omega
      have h3 : m + 1 - 2 = m - 1 := by omega
      have hm1 : 1 ≤ m := by omega
      have hm2 : 2 ≤ m := by omega
      rw [h1, h2, h3]
      zify [hm, hm1, hm2]
      ring

theorem EF.A_set_card (n : ℕ) (hn : 2 ≤ n) : (EF.A_set n).card = n ^ 2 + 4 - 3 * n := by
  have hS1_card : (EF.A_S1 n).card = n - 1 := by
    rw [EF.A_S1, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have := congr_arg (fun l => l.getD 1 0) hab
      rw [EF.W1_get n a 1 ha.1 ha.2 (by omega), EF.W1_get n b 1 hb.1 hb.2 (by omega)] at this
      simpa using this
  have hStop_card : (EF.A_Stop n).card = 1 := Finset.card_singleton _
  have hS2_card : (EF.A_S2 n).card = n - 2 := by
    rw [EF.A_S2, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have := congr_arg (fun l => l.getD 2 0) hab
      rw [EF.W2_get n a 2 ha.1 ha.2 (by omega), EF.W2_get n b 2 hb.1 hb.2 (by omega)] at this
      simpa using this
  have hSM1_card : (EF.A_SM1 n).card = ∑ k ∈ Finset.Ico 3 n, (n - k + 1) := by
    rw [EF.A_SM1, Finset.card_image_of_injOn, Finset.card_sigma]
    · simp
    · intro p hp q hq hpq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ico, Set.mem_Ico,
        Finset.coe_range, Set.mem_Iio] at hp hq
      have h0 := congr_arg (fun l => l.getD 0 0) hpq
      rw [EF.WM1_get n p.1 p.2 0 hp.1.1 hp.1.2 (by omega) (by omega),
          EF.WM1_get n q.1 q.2 0 hq.1.1 hq.1.2 (by omega) (by omega)] at h0
      simp only [ite_true] at h0
      have h2 := congr_arg (fun l => l.idxOf 2) hpq
      rw [EF.WM1_idx2 n p.1 p.2 hp.1.1 hp.1.2 (by omega),
          EF.WM1_idx2 n q.1 q.2 hq.1.1 hq.1.2 (by omega)] at h2
      exact Sigma.ext h0 (heq_of_eq (by omega))
  have hSM2_card : (EF.A_SM2 n).card = ∑ k ∈ Finset.Ico 3 n, (n - k - 1) := by
    rw [EF.A_SM2, Finset.card_image_of_injOn, Finset.card_sigma]
    · apply Finset.sum_congr rfl; intro k hk; simp; omega
    · intro p hp q hq hpq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ico, Set.mem_Ico,
        Finset.coe_Icc, Set.mem_Icc] at hp hq
      have h0 := congr_arg (fun l => l.getD 0 0) hpq
      rw [EF.WM2_get n p.1 p.2 0 hp.1.1 hp.2.1 hp.2.2 (by omega),
          EF.WM2_get n q.1 q.2 0 hq.1.1 hq.2.1 hq.2.2 (by omega)] at h0
      simp only [ite_true] at h0
      have h2 := congr_arg (fun l => l.getD 2 0) hpq
      rw [EF.WM2_get n p.1 p.2 2 hp.1.1 hp.2.1 hp.2.2 (by omega),
          EF.WM2_get n q.1 q.2 2 hq.1.1 hq.2.1 hq.2.2 (by omega)] at h2
      simp at h2
      exact Sigma.ext h0 (heq_of_eq h2)
  -- Pairwise disjointness via getD 0 0 and getD 2 0
  have hd_1_top : Disjoint (EF.A_S1 n) (EF.A_Stop n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [EF.A_S1, EF.A_Stop, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton] at h1 h2
    obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := h1
    have := congr_arg (fun l => l.getD 0 0) h2
    rw [EF.W1_get n a 0 ha1 ha2 (by omega), EF.Wtop_get n 0 hn (by omega)] at this
    simp only [ite_true] at this; omega
  have hd_12_2 : Disjoint (EF.A_S1 n ∪ EF.A_Stop n) (EF.A_S2 n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, EF.A_S1, EF.A_Stop, EF.A_S2, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton] at h1 h2
    obtain ⟨b, ⟨hb1, hb2⟩, rfl⟩ := h2
    rcases h1 with ⟨a, ⟨ha1, ha2⟩, hab⟩ | hab
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.W1_get n a 0 ha1 ha2 (by omega), EF.W2_get n b 0 hb1 hb2 (by omega)] at this
      simp at this
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.Wtop_get n 0 hn (by omega), EF.W2_get n b 0 hb1 hb2 (by omega)] at this
      simp only [ite_true] at this; omega
  have hd_123_M1 : Disjoint (EF.A_S1 n ∪ EF.A_Stop n ∪ EF.A_S2 n) (EF.A_SM1 n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, EF.A_S1, EF.A_Stop, EF.A_S2, EF.A_SM1, Finset.mem_image,
      Finset.mem_Icc, Finset.mem_singleton, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at h1 h2
    obtain ⟨⟨k, t⟩, ⟨⟨hk1, hk2⟩, ht⟩, rfl⟩ := h2
    dsimp at hk1 hk2 ht
    rcases h1 with (⟨a, ⟨ha1, ha2⟩, hab⟩ | hab) | ⟨a, ⟨ha1, ha2⟩, hab⟩
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.W1_get n a 0 ha1 ha2 (by omega), EF.WM1_get n k t 0 hk1 hk2 (by omega) (by omega)] at this
      simp only [ite_true] at this; omega
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.Wtop_get n 0 hn (by omega), EF.WM1_get n k t 0 hk1 hk2 (by omega) (by omega)] at this
      simp only [ite_true] at this; omega
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.W2_get n a 0 ha1 ha2 (by omega), EF.WM1_get n k t 0 hk1 hk2 (by omega) (by omega)] at this
      simp only [ite_true] at this; omega
  have hd_1234_M2 : Disjoint (EF.A_S1 n ∪ EF.A_Stop n ∪ EF.A_S2 n ∪ EF.A_SM1 n) (EF.A_SM2 n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, EF.A_S1, EF.A_Stop, EF.A_S2, EF.A_SM1, EF.A_SM2, Finset.mem_image,
      Finset.mem_Icc, Finset.mem_singleton, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at h1 h2
    obtain ⟨⟨k, b⟩, ⟨⟨hk1, hk2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ := h2
    dsimp at hk1 hk2 hb1 hb2
    rcases h1 with ((⟨a, ⟨ha1, ha2⟩, hab⟩ | hab) | ⟨a, ⟨ha1, ha2⟩, hab⟩) | ⟨⟨k', t⟩, ⟨⟨hk1', hk2'⟩, ht⟩, hab⟩
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.W1_get n a 0 ha1 ha2 (by omega), EF.WM2_get n k b 0 hk1 hb1 hb2 (by omega)] at this
      simp only [ite_true] at this; omega
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.Wtop_get n 0 hn (by omega), EF.WM2_get n k b 0 hk1 hb1 hb2 (by omega)] at this
      simp only [ite_true] at this; omega
    · have := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.W2_get n a 0 ha1 ha2 (by omega), EF.WM2_get n k b 0 hk1 hb1 hb2 (by omega)] at this
      simp only [ite_true] at this; omega
    · dsimp at hk1 hk2 ht
      have h0 := congr_arg (fun l => l.getD 0 0) hab
      rw [EF.WM1_get n k' t 0 hk1' hk2' (by omega) (by omega),
          EF.WM2_get n k b 0 hk1 hb1 hb2 (by omega)] at h0
      simp only [ite_true] at h0
      have h2' := congr_arg (fun l => l.getD 2 0) hab
      rw [EF.WM1_get n k' t 2 hk1' hk2' (by omega) (by omega),
          EF.WM2_get n k b 2 hk1 hb1 hb2 (by omega)] at h2'
      split_ifs at h2' <;> omega
  rw [EF.A_set, Finset.card_union_of_disjoint hd_1234_M2,
      Finset.card_union_of_disjoint hd_123_M1,
      Finset.card_union_of_disjoint hd_12_2,
      Finset.card_union_of_disjoint hd_1_top,
      hS1_card, hStop_card, hS2_card, hSM1_card, hSM2_card]
  have hsum := EF.A_sum_mid n
  have htot : (n - 1) + 1 + (n - 2) + (n - 3) * (n - 2) = n ^ 2 + 4 - 3 * n := by
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · interval_cases n; decide
    · have h1 : 1 ≤ n := by omega
      have : 3 * n ≤ n ^ 2 + 4 := by nlinarith
      zify [h1, hn, hn3, this]
      ring
  omega

theorem EF.A_ncard (n : ℕ) (hn : 2 ≤ n) :
    (EggeFishburnEq38.avoiders n [[3, 2, 1], [1, 2, 4, 3]]).ncard = n ^ 2 + 4 - 3 * n := by
  rw [EF.avoiders_A_eq n hn, Set.ncard_coe_finset, EF.A_set_card n hn]


def EF.B_id (n : ℕ) : List ℕ := List.range' 1 n
def EF.B_top (n m : ℕ) : List ℕ :=
  List.range' 1 m ++ [n, m + 1] ++ List.range' (m + 2) (n - m - 2)
def EF.B_mid1 (n m t : ℕ) : List ℕ :=
  List.range' 1 m ++ [n - 1, m + 1] ++
    ((List.range' (m + 2) (n - m - 3)).take t ++ [n] ++ (List.range' (m + 2) (n - m - 3)).drop t)
def EF.B_mid2 (n m t : ℕ) : List ℕ :=
  List.range' 1 m ++ [n - 2, m + 1] ++
    ((List.range' (m + 2) (n - m - 4)).take t ++ [n] ++ (List.range' (m + 2) (n - m - 4)).drop t) ++
    [n - 1]

theorem EF.B_id_perm (n : ℕ) : (EF.B_id n).Perm (List.range' 1 n) := List.Perm.refl _

theorem EF.B_top_perm (n m : ℕ) (hm : m + 2 ≤ n) :
    (EF.B_top n m).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.B_top, List.append_assoc, List.nodup_append]
    refine ⟨List.nodup_range', ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp; omega, List.nodup_range', ?_⟩
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [List.mem_range'_1] at hb
      rcases ha with rfl | rfl <;> omega
    · intro a ha b hb
      rw [List.mem_range'_1] at ha
      rcases List.mem_append.mp hb with hb | hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
      · rw [List.mem_range'_1] at hb; omega
  · intro x
    simp only [EF.B_top, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1]
    omega

theorem EF.B_mid1_perm (n m t : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) :
    (EF.B_mid1 n m t).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.B_mid1, List.append_assoc, List.nodup_append]
    refine ⟨List.nodup_range', ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp; omega, EF.nodup_ins _ _ _ _ ht (by simp) (by intro x hx; simp at hx; right; omega), ?_⟩
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [EF.mem_ins _ _ _ _ ht] at hb
      rcases hb with hb | hb
      · simp at hb; rcases ha with rfl | rfl <;> omega
      · rcases ha with rfl | rfl <;> omega
    · intro a ha b hb
      rw [List.mem_range'_1] at ha
      rcases List.mem_append.mp hb with hb | hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
      · rw [EF.mem_ins _ _ _ _ ht] at hb
        rcases hb with hb | hb
        · simp at hb; omega
        · omega
  · intro x
    unfold EF.B_mid1
    rw [List.mem_append, List.mem_append, EF.mem_ins _ _ _ _ ht, List.mem_range'_1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem EF.B_mid2_perm (n m t : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) :
    (EF.B_mid2 n m t).Perm (List.range' 1 n) := by
  apply EF.perm_of_mem
  · rw [EF.B_mid2, List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.append_assoc, List.nodup_append]
      refine ⟨List.nodup_range', ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨by simp; omega, EF.nodup_ins _ _ _ _ ht (by simp) (by intro x hx; simp at hx; right; omega), ?_⟩
        intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rw [EF.mem_ins _ _ _ _ ht] at hb
        rcases hb with hb | hb
        · simp at hb; rcases ha with rfl | rfl <;> omega
        · rcases ha with rfl | rfl <;> omega
      · intro a ha b hb
        rw [List.mem_range'_1] at ha
        rcases List.mem_append.mp hb with hb | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> omega
        · rw [EF.mem_ins _ _ _ _ ht] at hb
          rcases hb with hb | hb
          · simp at hb; omega
          · omega
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · rw [List.mem_range'_1] at ha; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> omega
      · rw [EF.mem_ins _ _ _ _ ht] at ha
        rcases ha with ha | ha
        · simp at ha; omega
        · omega
  · intro x
    unfold EF.B_mid2
    rw [List.mem_append, List.mem_append, List.mem_append, EF.mem_ins _ _ _ _ ht, List.mem_range'_1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem EF.B_id_get (n i : ℕ) (hi : i < n) : (EF.B_id n).getD i 0 = i + 1 := by
  unfold EF.B_id; rw [EF.range_get _ _ _ hi]; omega

theorem EF.B_top_get (n m i : ℕ) (hm : m + 2 ≤ n) (hi : i < n) :
    (EF.B_top n m).getD i 0 =
      if i < m then i + 1 else if i = m then n else if i = m + 1 then m + 1 else i := by
  unfold EF.B_top
  rw [List.append_assoc]
  by_cases h1 : i < m
  · rw [if_pos h1, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ h1]
    omega
  · rw [if_neg h1, EF.app_get_right _ _ _ (by simp; omega)]
    simp only [List.length_range']
    by_cases h2 : i = m
    · subst h2; simp
    · rw [if_neg h2]
      by_cases h3 : i = m + 1
      · subst h3; simp
      · rw [if_neg h3]
        have : i - m = (i - m - 2) + 2 := by omega
        rw [this]
        simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
        rw [EF.range_get _ _ _ (by omega)]
        omega

theorem EF.B_mid1_get (n m t i : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) (hi : i < n) :
    (EF.B_mid1 n m t).getD i 0 =
      if i < m then i + 1 else if i = m then n - 1 else if i = m + 1 then m + 1
      else if i < m + 2 + t then i else if i = m + 2 + t then n else i - 1 := by
  unfold EF.B_mid1
  rw [List.append_assoc]
  by_cases h1 : i < m
  · rw [if_pos h1, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ h1]
    omega
  · rw [if_neg h1, EF.app_get_right _ _ _ (by simp; omega)]
    simp only [List.length_range']
    by_cases h2 : i = m
    · subst h2; simp
    · rw [if_neg h2]
      by_cases h3 : i = m + 1
      · subst h3; simp
      · rw [if_neg h3]
        have : i - m = (i - m - 2) + 2 := by omega
        rw [this]
        simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
        rw [EF.ins_get _ _ _ _ ht _ (by simp; omega)]
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
        split_ifs <;> try omega
        have h0 : i - m - 2 - t = 0 := by omega
        rw [h0]; rfl

theorem EF.B_mid2_get (n m t i : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) (hi : i < n) :
    (EF.B_mid2 n m t).getD i 0 =
      if i < m then i + 1 else if i = m then n - 2 else if i = m + 1 then m + 1
      else if i = n - 1 then n - 1
      else if i < m + 2 + t then i else if i = m + 2 + t then n else i - 1 := by
  unfold EF.B_mid2
  have hlen_left : (List.range' 1 m ++ [n - 2, m + 1] ++
      ((List.range' (m + 2) (n - m - 4)).take t ++ [n] ++ (List.range' (m + 2) (n - m - 4)).drop t)).length = n - 1 := by
    simp; omega
  by_cases hlast : i = n - 1
  · subst hlast
    rw [EF.app_get_right _ _ _ (by omega), hlen_left]
    simp only [Nat.sub_self, List.getD_cons_zero]
    split_ifs <;> omega
  · rw [EF.app_get_left _ _ _ (by omega)]
    rw [List.append_assoc]
    by_cases h1 : i < m
    · rw [if_pos h1, EF.app_get_left _ _ _ (by simp; omega), EF.range_get _ _ _ h1]
      omega
    · rw [if_neg h1, EF.app_get_right _ _ _ (by simp; omega)]
      simp only [List.length_range']
      by_cases h2 : i = m
      · subst h2; simp
      · rw [if_neg h2]
        by_cases h3 : i = m + 1
        · subst h3; simp
        · rw [if_neg h3, if_neg hlast]
          have : i - m = (i - m - 2) + 2 := by omega
          rw [this]
          simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
          rw [EF.ins_get _ _ _ _ ht _ (by simp; omega)]
          simp only [List.length_cons, List.length_nil, Nat.zero_add]
          split_ifs <;> try omega
          have h0 : i - m - 2 - t = 0 := by omega
          rw [h0]; rfl

-- Fishburn, no321, no2134 for all 4 B families
theorem EF.B_id_fish (n : ℕ) : EggeFishburnEq38.isFishburn (EF.B_id n) := by
  intro i j hij hj
  rw [EF.len_perm n _ (EF.B_id_perm n)] at hj
  rw [EF.B_id_get n i (by omega), EF.B_id_get n j hj, EF.B_id_get n (i+1) (by omega)]; omega

theorem EF.B_id_no321 (n : ℕ) : ¬ EF.Has321 (EF.B_id n) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.B_id_perm n)] at hk
  simp only [EF.B_id_get n i (by omega), EF.B_id_get n j (by omega), EF.B_id_get n k hk] at h1 h2; omega

theorem EF.B_id_no2134 (n : ℕ) : ¬ EF.Has2134 (EF.B_id n) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.B_id_perm n)] at hl
  simp only [EF.B_id_get n i (by omega), EF.B_id_get n j (by omega), EF.B_id_get n k (by omega), EF.B_id_get n l hl] at h1 h2 h3; omega

theorem EF.B_top_inv (n m p q : ℕ) (hm : m + 2 ≤ n) (hpq : p < q) (hq : q < n)
    (hinv : (EF.B_top n m).getD q 0 < (EF.B_top n m).getD p 0) : p = m := by
  rw [EF.B_top_get n m p hm (by omega), EF.B_top_get n m q hm hq] at hinv
  split_ifs at hinv <;> omega

theorem EF.B_top_le (n m p : ℕ) (hm : m + 2 ≤ n) (hp : p < n) :
    (EF.B_top n m).getD p 0 ≤ n := by
  rw [EF.B_top_get n m p hm hp]; split_ifs <;> omega

theorem EF.B_top_fish (n m : ℕ) (hm : m + 2 ≤ n) : EggeFishburnEq38.isFishburn (EF.B_top n m) := by
  intro i j hij hj ⟨h1, h2⟩
  rw [EF.len_perm n _ (EF.B_top_perm n m hm)] at hj
  have hi := EF.B_top_inv n m i j hm (by omega) hj (by omega)
  rw [hi] at h1 h2
  have hle := EF.B_top_le n m (m + 1) hm (by omega)
  rw [EF.B_top_get n m m hm (by omega)] at h1
  split_ifs at h1 <;> omega

theorem EF.B_top_no321 (n m : ℕ) (hm : m + 2 ≤ n) : ¬ EF.Has321 (EF.B_top n m) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.B_top_perm n m hm)] at hk
  have hi := EF.B_top_inv n m i j hm hij (by omega) h2
  have hj := EF.B_top_inv n m j k hm hjk hk h1
  omega

theorem EF.B_top_no2134 (n m : ℕ) (hm : m + 2 ≤ n) : ¬ EF.Has2134 (EF.B_top n m) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.B_top_perm n m hm)] at hl
  have hi := EF.B_top_inv n m i j hm hij (by omega) h1
  rw [hi] at h2
  have hle := EF.B_top_le n m l hm hl
  rw [EF.B_top_get n m m hm (by omega)] at h2
  split_ifs at h2 <;> omega

theorem EF.B_mid1_inv (n m t p q : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3)
    (hpq : p < q) (hq : q < n)
    (hinv : (EF.B_mid1 n m t).getD q 0 < (EF.B_mid1 n m t).getD p 0) :
    p = m ∨ p = m + 2 + t := by
  rw [EF.B_mid1_get n m t p hm ht (by omega), EF.B_mid1_get n m t q hm ht hq] at hinv
  split_ifs at hinv <;> omega

theorem EF.B_mid1_le (n m t p : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) (hp : p < n) :
    (EF.B_mid1 n m t).getD p 0 ≤ n := by
  rw [EF.B_mid1_get n m t p hm ht hp]; split_ifs <;> omega

theorem EF.B_mid1_fish (n m t : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) :
    EggeFishburnEq38.isFishburn (EF.B_mid1 n m t) := by
  intro i j hij hj ⟨h1, h2⟩
  rw [EF.len_perm n _ (EF.B_mid1_perm n m t hm ht)] at hj
  rcases EF.B_mid1_inv n m t i j hm ht (by omega) hj (by omega) with hi | hi
  · rw [hi] at h1 h2
    rw [EF.B_mid1_get n m t m hm ht (by omega)] at h1
    rw [EF.B_mid1_get n m t (m + 1) hm ht (by omega)] at h2
    split_ifs at h1 h2 <;> omega
  · rw [hi] at h1 h2
    have hle := EF.B_mid1_le n m t (m + 2 + t + 1) hm ht (by omega)
    rw [EF.B_mid1_get n m t (m + 2 + t) hm ht (by omega)] at h1
    split_ifs at h1 <;> omega

theorem EF.B_mid1_no321 (n m t : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) :
    ¬ EF.Has321 (EF.B_mid1 n m t) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.B_mid1_perm n m t hm ht)] at hk
  have hi := EF.B_mid1_inv n m t i j hm ht hij (by omega) h2
  have hj := EF.B_mid1_inv n m t j k hm ht hjk hk h1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · omega
  · rw [hi, hj] at h2
    rw [EF.B_mid1_get n m t m hm ht (by omega), EF.B_mid1_get n m t (m + 2 + t) hm ht (by omega)] at h2
    split_ifs at h2 <;> omega
  · omega
  · omega

theorem EF.B_mid1_no2134 (n m t : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) :
    ¬ EF.Has2134 (EF.B_mid1 n m t) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.B_mid1_perm n m t hm ht)] at hl
  have hle := EF.B_mid1_le n m t l hm ht hl
  rcases EF.B_mid1_inv n m t i j hm ht hij (by omega) h1 with hi | hi
  · rw [hi] at h2
    rw [EF.B_mid1_get n m t m hm ht (by omega)] at h2
    split_ifs at h2 <;> omega
  · rw [hi] at h2
    rw [EF.B_mid1_get n m t (m + 2 + t) hm ht (by omega)] at h2
    split_ifs at h2 <;> omega

theorem EF.B_mid2_inv (n m t p q : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4)
    (hpq : p < q) (hq : q < n)
    (hinv : (EF.B_mid2 n m t).getD q 0 < (EF.B_mid2 n m t).getD p 0) :
    p = m ∨ p = m + 2 + t := by
  rw [EF.B_mid2_get n m t p hm ht (by omega), EF.B_mid2_get n m t q hm ht hq] at hinv
  split_ifs at hinv <;> omega

theorem EF.B_mid2_le (n m t p : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) (hp : p < n) :
    (EF.B_mid2 n m t).getD p 0 ≤ n := by
  rw [EF.B_mid2_get n m t p hm ht hp]; split_ifs <;> omega

theorem EF.B_mid2_fish (n m t : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) :
    EggeFishburnEq38.isFishburn (EF.B_mid2 n m t) := by
  intro i j hij hj ⟨h1, h2⟩
  rw [EF.len_perm n _ (EF.B_mid2_perm n m t hm ht)] at hj
  rcases EF.B_mid2_inv n m t i j hm ht (by omega) hj (by omega) with hi | hi
  · rw [hi] at h1 h2
    rw [EF.B_mid2_get n m t m hm ht (by omega)] at h1
    rw [EF.B_mid2_get n m t (m + 1) hm ht (by omega)] at h2
    split_ifs at h1 h2 <;> omega
  · rw [hi] at h1 h2
    have hle := EF.B_mid2_le n m t (m + 2 + t + 1) hm ht (by omega)
    rw [EF.B_mid2_get n m t (m + 2 + t) hm ht (by omega)] at h1
    split_ifs at h1 <;> omega

theorem EF.B_mid2_no321 (n m t : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) :
    ¬ EF.Has321 (EF.B_mid2 n m t) := by
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  rw [EF.len_perm n _ (EF.B_mid2_perm n m t hm ht)] at hk
  have hi := EF.B_mid2_inv n m t i j hm ht hij (by omega) h2
  have hj := EF.B_mid2_inv n m t j k hm ht hjk hk h1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · omega
  · rw [hi, hj] at h2
    rw [EF.B_mid2_get n m t m hm ht (by omega), EF.B_mid2_get n m t (m + 2 + t) hm ht (by omega)] at h2
    split_ifs at h2 <;> omega
  · omega
  · omega

theorem EF.B_mid2_no2134 (n m t : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) :
    ¬ EF.Has2134 (EF.B_mid2 n m t) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [EF.len_perm n _ (EF.B_mid2_perm n m t hm ht)] at hl
  have hle := EF.B_mid2_le n m t l hm ht hl
  rcases EF.B_mid2_inv n m t i j hm ht hij (by omega) h1 with hi | hi
  · rw [hi] at h2
    rw [EF.B_mid2_get n m t m hm ht (by omega)] at h2
    split_ifs at h2 <;> try omega
    have hwk : (EF.B_mid2 n m t).getD k 0 = n - 1 := by omega
    rw [EF.B_mid2_get n m t k hm ht (by omega)] at hwk
    split_ifs at hwk <;> omega
  · rw [hi] at h2
    rw [EF.B_mid2_get n m t (m + 2 + t) hm ht (by omega)] at h2
    split_ifs at h2 <;> omega


theorem EF.avoiders_B_iff (n : ℕ) (w : List ℕ) :
    w ∈ EggeFishburnEq38.avoiders n [[3, 2, 1], [2, 1, 3, 4]] ↔
      w.Perm (List.range' 1 n) ∧ EggeFishburnEq38.isFishburn w ∧
      ¬ EF.Has321 w ∧ ¬ EF.Has2134 w := by
  simp only [EggeFishburnEq38.avoiders, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, EF.occurs321_iff, EF.occurs2134_iff]

theorem EF.B_classify (n : ℕ) (w : List ℕ) (hn : 2 ≤ n) (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnEq38.isFishburn w)
    (h321 : ¬ EF.Has321 w) (h2134 : ¬ EF.Has2134 w) :
    w = EF.B_id n ∨
    (∃ m, m + 2 ≤ n ∧ w = EF.B_top n m) ∨
    (∃ m t, m + 3 ≤ n ∧ t ≤ n - m - 3 ∧ w = EF.B_mid1 n m t) ∨
    (∃ m t, m + 4 ≤ n ∧ t ≤ n - m - 4 ∧ w = EF.B_mid2 n m t) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  by_cases hid : ∀ i < n, w.getD i 0 = i + 1
  · left
    apply List.ext_getElem
    · rw [hlen, EF.len_perm n _ (EF.B_id_perm n)]
    · intro i hi hi'
      rw [← EF.g_eq w i hi, ← EF.g_eq (EF.B_id n) i hi', EF.B_id_get n i (by omega)]
      exact hid i (by omega)
  · right
    push Not at hid
    let S := (Finset.range n).filter (fun i => w.getD i 0 ≠ i + 1)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi, hne⟩ := hid
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩
    set m := S.min' hSne with hm_def
    have hmS : m ∈ S := Finset.min'_mem S hSne
    have hmn : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
    have hmne : w.getD m 0 ≠ m + 1 := (Finset.mem_filter.mp hmS).2
    have hpref : ∀ i < m, w.getD i 0 = i + 1 := by
      intro i him
      by_contra hne
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have := Finset.min'_le S i hiS
      omega
    have hidx_pref : ∀ x, 1 ≤ x → x ≤ m → w.idxOf x = x - 1 := by
      intro x hx1 hxm
      exact EF.idx_unique w hnd x (x - 1) (by omega) (by have := hpref (x - 1) (by omega); omega)
    set b := w.getD m 0 with hb_def
    have hbw : b ∈ w := hb_def ▸ EF.g_mem w m (by omega)
    have hbb := (hmem b).mp hbw
    have hb_ge : m + 2 ≤ b := by
      by_contra hc; push Not at hc
      have hble : b ≤ m := by omega
      have h1 := hidx_pref b hbb.1 hble
      have h2 := EF.idx_unique w hnd b m (by omega) hb_def.symm
      omega
    have hm2 : m + 2 ≤ n := by omega
    have hidxb : w.idxOf b = m := EF.idx_unique w hnd b m (by omega) hb_def.symm
    -- Every value > m (and ≠ b) is at position ≥ m + 1
    have hpos_ge : ∀ x, m + 1 ≤ x → x ≤ n → x ≠ b → m + 1 ≤ w.idxOf x := by
      intro x hx1 hxn hxb
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      by_contra hc; push Not at hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
      · have := hpref (w.idxOf x) hlt
        rw [EF.idx_get w x hxw] at this; omega
      · have := EF.idx_get w x hxw; rw [heq, ← hb_def] at this; exact hxb this.symm
    -- Show w[m + 1] = m + 1
    have hm1_val : w.getD (m + 1) 0 = m + 1 := by
      have hm1w : w.getD (m + 1) 0 ∈ w := EF.g_mem w (m + 1) (by omega)
      have hm1b := (hmem _).mp hm1w
      have hgt_m : m + 1 ≤ w.getD (m + 1) 0 := by
        by_contra hc; push Not at hc
        have h1 := hidx_pref (w.getD (m + 1) 0) hm1b.1 (by omega)
        have h2 := EF.idx_of_get w hnd (m + 1) (by omega)
        omega
      have hlt_b : w.getD (m + 1) 0 < b := by
        by_contra hc; push Not at hc
        have hne : w.getD (m + 1) 0 ≠ b := by
          intro h; have := EF.g_inj w hnd (m + 1) m (by omega) (by omega) (by rw [h, hb_def]); omega
        have hasc : w.getD m 0 < w.getD (m + 1) 0 := by omega
        have hpm : b - 1 ∈ w := (hmem (b - 1)).mpr (by omega)
        have hfp := EF.fish_pred w hf hnd m (by omega) hasc (w.idxOf (b - 1))
          (EF.idx_lt w _ hpm) (by rw [EF.idx_get w _ hpm]; omega)
        have := hpref (w.idxOf (b - 1)) hfp
        rw [EF.idx_get w _ hpm] at this; omega
      by_contra hne
      have hm1_mem : m + 1 ∈ w := (hmem (m + 1)).mpr (by omega)
      have hm1_pos : m + 1 < w.idxOf (m + 1) := by
        have hge := hpos_ge (m + 1) (by omega) (by omega) (by omega)
        have hne' : w.idxOf (m + 1) ≠ m + 1 := by
          intro h; have := EF.idx_get w (m + 1) hm1_mem; rw [h] at this; exact hne this
        omega
      apply h321
      refine ⟨m, m + 1, w.idxOf (m + 1), by omega, hm1_pos, EF.idx_lt w _ hm1_mem, ?_, ?_⟩
      · rw [EF.idx_get w _ hm1_mem]; omega
      · omega
    have hidxm1 : w.idxOf (m + 1) = m + 1 := EF.idx_unique w hnd (m + 1) (m + 1) (by omega) hm1_val
    -- Every value > m + 1 (and ≠ b) is at position ≥ m + 2
    have hpos_ge2 : ∀ x, m + 2 ≤ x → x ≤ n → x ≠ b → m + 2 ≤ w.idxOf x := by
      intro x hx1 hxn hxb
      have hge := hpos_ge x (by omega) hxn hxb
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      have hne : w.idxOf x ≠ m + 1 := by
        intro h; have := EF.idx_get w x hxw; rw [h, hm1_val] at this; omega
      omega
    -- Values in [m + 2, b - 1] appear in strictly increasing order
    have hsmall_incr : ∀ x y, m + 2 ≤ x → x < b → m + 2 ≤ y → y < b →
        w.idxOf x < w.idxOf y → x < y := by
      intro x y hx1 hxb hy1 hyb hxy
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      have hyw : y ∈ w := (hmem y).mpr (by omega)
      by_contra hc; push Not at hc
      have hne : x ≠ y := by intro h; subst h; omega
      apply h321
      refine ⟨m, w.idxOf x, w.idxOf y, ?_, hxy, EF.idx_lt w y hyw, ?_, ?_⟩
      · have := hpos_ge2 x hx1 (by omega) (by omega); omega
      · rw [EF.idx_get w y hyw, EF.idx_get w x hxw]; omega
      · rw [EF.idx_get w x hxw, ← hb_def]; omega
    -- Values > b cannot have an increasing pair (else 2134 with b, m+1)
    have hbig_decr : ∀ x y, b < x → x < y → y ≤ n → w.idxOf y < w.idxOf x := by
      intro x y hbx hxy hyn
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      have hyw : y ∈ w := (hmem y).mpr (by omega)
      by_contra hc; push Not at hc
      have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
      apply h2134
      refine ⟨m, m + 1, w.idxOf x, w.idxOf y, by omega, ?_, by omega, EF.idx_lt w y hyw, ?_, ?_, ?_⟩
      · have := hpos_ge2 x (by omega) (by omega) (by omega); omega
      · rw [hm1_val, ← hb_def]; omega
      · rw [← hb_def, EF.idx_get w x hxw]; omega
      · rw [EF.idx_get w x hxw, EF.idx_get w y hyw]; omega
    -- Hence b ≥ n - 2 (if b + 3 ≤ n then b+3, b+2, b+1 form 321!)
    have hb_big : b = n ∨ b = n - 1 ∨ b = n - 2 := by
      by_contra hc
      have hb3 : b + 3 ≤ n := by omega
      have h1 := hbig_decr (b + 1) (b + 2) (by omega) (by omega) (by omega)
      have h2 := hbig_decr (b + 2) (b + 3) (by omega) (by omega) (by omega)
      have hw1 : b + 1 ∈ w := (hmem _).mpr (by omega)
      have hw2 : b + 2 ∈ w := (hmem _).mpr (by omega)
      have hw3 : b + 3 ∈ w := (hmem _).mpr (by omega)
      apply h321
      refine ⟨w.idxOf (b + 3), w.idxOf (b + 2), w.idxOf (b + 1), h2, h1, EF.idx_lt w _ hw1, ?_, ?_⟩
      · rw [EF.idx_get w _ hw1, EF.idx_get w _ hw2]; omega
      · rw [EF.idx_get w _ hw2, EF.idx_get w _ hw3]; omega
    rcases hb_big with hbn | hbn1 | hbn2
    · -- Case b = n
      left
      refine ⟨m, hm2, ?_⟩
      have hidx_small : ∀ x, m + 2 ≤ x → x < n → w.idxOf x = x := by
        intro x hxm hxn
        have hxw : x ∈ w := (hmem x).mpr (by omega)
        rw [EF.idx_eq_card w hnd x hxw]
        have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
            insert n (Finset.Icc 1 (x - 1)) := by
          ext y
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · rintro ⟨hy, hlt⟩
            have hyb := (hmem y).mp hy
            by_cases hyn : y = n
            · left; exact hyn
            · right
              rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
              · omega
              · have := hsmall_incr y x hyl (by omega) hxm (by omega) hlt; omega
          · intro hy
            have hxpos := hpos_ge2 x hxm (by omega) (by omega)
            rcases hy with hyn | ⟨hy1, hyx⟩
            · rw [hyn]; exact ⟨(hmem n).mpr (by omega), by rw [← hbn, hidxb]; omega⟩
            · have hyw : y ∈ w := (hmem y).mpr (by omega)
              refine ⟨hyw, ?_⟩
              rcases Nat.lt_or_ge y (m + 1) with hyl | hyl
              · rw [hidx_pref y hy1 (by omega)]; omega
              · by_cases hym1 : y = m + 1
                · rw [hym1, hidxm1]; omega
                · by_contra hc; push Not at hc
                  have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                  have := hsmall_incr x y hxm (by omega) (by omega) (by omega) (by omega)
                  omega
        rw [hset]
        have hn_not : n ∉ Finset.Icc 1 (x - 1) := by simp only [Finset.mem_Icc]; omega
        rw [Finset.card_insert_of_notMem hn_not, Nat.card_Icc]; omega
      apply List.ext_getElem
      · rw [hlen, EF.len_perm n _ (EF.B_top_perm n m hm2)]
      · intro i hi hi'
        rw [← EF.g_eq w i hi, ← EF.g_eq (EF.B_top n m) i hi', EF.B_top_get n m i hm2 (by omega)]
        split_ifs with c1 c2 c3
        · exact hpref i c1
        · subst c2; rw [← hb_def, hbn]
        · subst c3; exact hm1_val
        · exact EF.get_of_idx w i ((hmem i).mpr (by omega)) i (hidx_small i (by omega) (by omega))
    · -- Case b = n - 1
      right; left
      have hm3 : m + 3 ≤ n := by omega
      have hnw : n ∈ w := (hmem n).mpr (by omega)
      have hn_pos : m + 2 ≤ w.idxOf n := hpos_ge2 n (by omega) (by omega) (by omega)
      have hn_lt : w.idxOf n < n := by have := EF.idx_lt w n hnw; omega
      set t := w.idxOf n - (m + 2) with ht_def
      have ht_le : t ≤ n - m - 3 := by omega
      refine ⟨m, t, hm3, ht_le, ?_⟩
      -- For x ∈ [m+2, n-2]: idxOf x = if w.idxOf x < w.idxOf n then x else x + 1
      have hidx_small : ∀ x, m + 2 ≤ x → x ≤ n - 2 →
          w.idxOf x = if w.idxOf x < w.idxOf n then x else x + 1 := by
        intro x hxm hxn
        have hxw : x ∈ w := (hmem x).mpr (by omega)
        have hxpos := hpos_ge2 x hxm (by omega) (by omega)
        by_cases hxn_lt : w.idxOf x < w.idxOf n
        · rw [if_pos hxn_lt, EF.idx_eq_card w hnd x hxw]
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert (n - 1) (Finset.Icc 1 (x - 1)) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyn1 : y = n - 1
              · left; exact hyn1
              · right
                have hyn : y ≠ n := by intro h; subst h; omega
                rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
                · omega
                · have := hsmall_incr y x hyl (by omega) hxm (by omega) hlt; omega
            · intro hy
              rcases hy with hyn1 | ⟨hy1, hyx⟩
              · rw [hyn1]; exact ⟨(hmem (n - 1)).mpr (by omega), by rw [← hbn1, hidxb]; omega⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                refine ⟨hyw, ?_⟩
                rcases Nat.lt_or_ge y (m + 1) with hyl | hyl
                · rw [hidx_pref y hy1 (by omega)]; omega
                · by_cases hym1 : y = m + 1
                  · rw [hym1, hidxm1]; omega
                  · by_contra hc; push Not at hc
                    have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                    have := hsmall_incr x y hxm (by omega) (by omega) (by omega) (by omega)
                    omega
          rw [hset]
          have hn1_not : n - 1 ∉ Finset.Icc 1 (x - 1) := by simp only [Finset.mem_Icc]; omega
          rw [Finset.card_insert_of_notMem hn1_not, Nat.card_Icc]; omega
        · rw [if_neg hxn_lt, EF.idx_eq_card w hnd x hxw]
          have hne_xn := EF.idx_ne_of_ne w x n hxw hnw (by omega)
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert n (insert (n - 1) (Finset.Icc 1 (x - 1))) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyn : y = n
              · left; exact hyn
              by_cases hyn1 : y = n - 1
              · right; left; exact hyn1
              · right; right
                rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
                · omega
                · have := hsmall_incr y x hyl (by omega) hxm (by omega) hlt; omega
            · intro hy
              rcases hy with hyn | hyn1 | ⟨hy1, hyx⟩
              · rw [hyn]; exact ⟨hnw, by omega⟩
              · rw [hyn1]; exact ⟨(hmem (n - 1)).mpr (by omega), by rw [← hbn1, hidxb]; omega⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                refine ⟨hyw, ?_⟩
                rcases Nat.lt_or_ge y (m + 1) with hyl | hyl
                · rw [hidx_pref y hy1 (by omega)]; omega
                · by_cases hym1 : y = m + 1
                  · rw [hym1, hidxm1]; omega
                  · by_contra hc; push Not at hc
                    have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                    have := hsmall_incr x y hxm (by omega) (by omega) (by omega) (by omega)
                    omega
          rw [hset]
          have hn1_not : n - 1 ∉ Finset.Icc 1 (x - 1) := by simp only [Finset.mem_Icc]; omega
          have hn_not : n ∉ insert (n - 1) (Finset.Icc 1 (x - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [Finset.card_insert_of_notMem hn_not, Finset.card_insert_of_notMem hn1_not, Nat.card_Icc]; omega
      apply List.ext_getElem
      · rw [hlen, EF.len_perm n _ (EF.B_mid1_perm n m t hm3 ht_le)]
      · intro i hi hi'
        rw [← EF.g_eq w i hi, ← EF.g_eq (EF.B_mid1 n m t) i hi', EF.B_mid1_get n m t i hm3 ht_le (by omega)]
        split_ifs with c1 c2 c3 c4 c5
        · exact hpref i c1
        · subst c2; rw [← hb_def, hbn1]
        · subst c3; exact hm1_val
        · have hx := hidx_small i (by omega) (by omega)
          have hne := EF.idx_ne_of_ne w i n ((hmem i).mpr (by omega)) hnw (by omega)
          have hlt : w.idxOf i < w.idxOf n := by split_ifs at hx <;> omega
          rw [if_pos hlt] at hx
          exact EF.get_of_idx w i ((hmem i).mpr (by omega)) i hx
        · subst c5
          exact EF.get_of_idx w n hnw (m + 2 + t) (by omega)
        · have hx := hidx_small (i - 1) (by omega) (by omega)
          have hge : ¬ w.idxOf (i - 1) < w.idxOf n := by split_ifs at hx <;> omega
          rw [if_neg hge] at hx
          exact EF.get_of_idx w (i - 1) ((hmem (i - 1)).mpr (by omega)) i (by omega)
    · -- Case b = n - 2
      right; right
      have hm4 : m + 4 ≤ n := by omega
      have hnw : n ∈ w := (hmem n).mpr (by omega)
      have hn1w : n - 1 ∈ w := (hmem (n - 1)).mpr (by omega)
      have hn_lt_n1 : w.idxOf n < w.idxOf (n - 1) := hbig_decr (n - 1) n (by omega) (by omega) (by omega)
      -- n - 1 must be at the very last position (position n - 1)
      have hidx_n1 : w.idxOf (n - 1) = n - 1 := by
        rw [EF.idx_eq_card w hnd (n - 1) hn1w]
        have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf (n - 1)) =
            (Finset.Icc 1 n).erase (n - 1) := by
          ext y
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase, Finset.mem_Icc]
          constructor
          · rintro ⟨hy, hlt⟩
            have hyb := (hmem y).mp hy
            exact ⟨by intro h; subst h; omega, hyb⟩
          · rintro ⟨hne, hy1, hyn⟩
            have hyw : y ∈ w := (hmem y).mpr ⟨hy1, hyn⟩
            refine ⟨hyw, ?_⟩
            by_cases hyn_eq : y = n
            · rw [hyn_eq]; exact hn_lt_n1
            · rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
              · have hn1_pos := hpos_ge2 (n - 1) (by omega) (by omega) (by omega)
                rcases Nat.lt_or_ge y (m + 1) with hyl' | hyl'
                · rw [hidx_pref y hy1 (by omega)]; omega
                · have : y = m + 1 := by omega
                  rw [this, hidxm1]; omega
              · by_cases hyb_eq : y = b
                · rw [hyb_eq, hidxb]; have := hpos_ge2 (n - 1) (by omega) (by omega) (by omega); omega
                · -- m + 2 ≤ y ≤ n - 3: if n - 1 appeared before y, (n, n-1, y) is 321!
                  by_contra hc; push Not at hc
                  have hne' := EF.idx_ne_of_ne w y (n - 1) hyw hn1w hne
                  apply h321
                  refine ⟨w.idxOf n, w.idxOf (n - 1), w.idxOf y, hn_lt_n1, by omega, EF.idx_lt w y hyw, ?_, ?_⟩
                  · rw [EF.idx_get w y hyw, EF.idx_get w (n - 1) hn1w]; omega
                  · rw [EF.idx_get w (n - 1) hn1w, EF.idx_get w n hnw]; omega
        rw [hset, Finset.card_erase_of_mem (Finset.mem_Icc.mpr (by omega)), Nat.card_Icc]; omega
      have hn_pos : m + 2 ≤ w.idxOf n := hpos_ge2 n (by omega) (by omega) (by omega)
      set t := w.idxOf n - (m + 2) with ht_def
      have ht_le : t ≤ n - m - 4 := by omega
      refine ⟨m, t, hm4, ht_le, ?_⟩
      -- For x ∈ [m+2, n-3]: idxOf x = if w.idxOf x < w.idxOf n then x else x + 1
      have hidx_small : ∀ x, m + 2 ≤ x → x ≤ n - 3 →
          w.idxOf x = if w.idxOf x < w.idxOf n then x else x + 1 := by
        intro x hxm hxn
        have hxw : x ∈ w := (hmem x).mpr (by omega)
        have hxpos := hpos_ge2 x hxm (by omega) (by omega)
        have hlt_n1 : w.idxOf x < w.idxOf (n - 1) := by
          have := EF.idx_lt w x hxw
          have := EF.idx_ne_of_ne w x (n - 1) hxw hn1w (by omega)
          omega
        by_cases hxn_lt : w.idxOf x < w.idxOf n
        · rw [if_pos hxn_lt, EF.idx_eq_card w hnd x hxw]
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert (n - 2) (Finset.Icc 1 (x - 1)) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyn2 : y = n - 2
              · left; exact hyn2
              · right
                have hyn : y ≠ n := by intro h; subst h; omega
                have hyn1 : y ≠ n - 1 := by intro h; subst h; omega
                rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
                · omega
                · have := hsmall_incr y x hyl (by omega) hxm (by omega) hlt; omega
            · intro hy
              rcases hy with hyn2 | ⟨hy1, hyx⟩
              · rw [hyn2]; exact ⟨(hmem (n - 2)).mpr (by omega), by rw [← hbn2, hidxb]; omega⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                refine ⟨hyw, ?_⟩
                rcases Nat.lt_or_ge y (m + 1) with hyl | hyl
                · rw [hidx_pref y hy1 (by omega)]; omega
                · by_cases hym1 : y = m + 1
                  · rw [hym1, hidxm1]; omega
                  · by_contra hc; push Not at hc
                    have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                    have := hsmall_incr x y hxm (by omega) (by omega) (by omega) (by omega)
                    omega
          rw [hset]
          have hn2_not : n - 2 ∉ Finset.Icc 1 (x - 1) := by simp only [Finset.mem_Icc]; omega
          rw [Finset.card_insert_of_notMem hn2_not, Nat.card_Icc]; omega
        · rw [if_neg hxn_lt, EF.idx_eq_card w hnd x hxw]
          have hne_xn := EF.idx_ne_of_ne w x n hxw hnw (by omega)
          have hset : w.toFinset.filter (fun y => w.idxOf y < w.idxOf x) =
              insert n (insert (n - 2) (Finset.Icc 1 (x - 1))) := by
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨hy, hlt⟩
              have hyb := (hmem y).mp hy
              by_cases hyn : y = n
              · left; exact hyn
              by_cases hyn2 : y = n - 2
              · right; left; exact hyn2
              · right; right
                have hyn1 : y ≠ n - 1 := by intro h; subst h; omega
                rcases Nat.lt_or_ge y (m + 2) with hyl | hyl
                · omega
                · have := hsmall_incr y x hyl (by omega) hxm (by omega) hlt; omega
            · intro hy
              rcases hy with hyn | hyn2 | ⟨hy1, hyx⟩
              · rw [hyn]; exact ⟨hnw, by omega⟩
              · rw [hyn2]; exact ⟨(hmem (n - 2)).mpr (by omega), by rw [← hbn2, hidxb]; omega⟩
              · have hyw : y ∈ w := (hmem y).mpr (by omega)
                refine ⟨hyw, ?_⟩
                rcases Nat.lt_or_ge y (m + 1) with hyl | hyl
                · rw [hidx_pref y hy1 (by omega)]; omega
                · by_cases hym1 : y = m + 1
                  · rw [hym1, hidxm1]; omega
                  · by_contra hc; push Not at hc
                    have hne := EF.idx_ne_of_ne w x y hxw hyw (by omega)
                    have := hsmall_incr x y hxm (by omega) (by omega) (by omega) (by omega)
                    omega
          rw [hset]
          have hn2_not : n - 2 ∉ Finset.Icc 1 (x - 1) := by simp only [Finset.mem_Icc]; omega
          have hn_not : n ∉ insert (n - 2) (Finset.Icc 1 (x - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [Finset.card_insert_of_notMem hn_not, Finset.card_insert_of_notMem hn2_not, Nat.card_Icc]; omega
      apply List.ext_getElem
      · rw [hlen, EF.len_perm n _ (EF.B_mid2_perm n m t hm4 ht_le)]
      · intro i hi hi'
        rw [← EF.g_eq w i hi, ← EF.g_eq (EF.B_mid2 n m t) i hi', EF.B_mid2_get n m t i hm4 ht_le (by omega)]
        split_ifs with c1 c2 c3 c4 c5 c6
        · exact hpref i c1
        · subst c2; rw [← hb_def, hbn2]
        · subst c3; exact hm1_val
        · subst c4; exact EF.get_of_idx w (n - 1) hn1w (n - 1) hidx_n1
        · have hx := hidx_small i (by omega) (by omega)
          have hne := EF.idx_ne_of_ne w i n ((hmem i).mpr (by omega)) hnw (by omega)
          have hlt : w.idxOf i < w.idxOf n := by split_ifs at hx <;> omega
          rw [if_pos hlt] at hx
          exact EF.get_of_idx w i ((hmem i).mpr (by omega)) i hx
        · subst c6
          exact EF.get_of_idx w n hnw (m + 2 + t) (by omega)
        · have hx := hidx_small (i - 1) (by omega) (by omega)
          have hge : ¬ w.idxOf (i - 1) < w.idxOf n := by split_ifs at hx <;> omega
          rw [if_neg hge] at hx
          exact EF.get_of_idx w (i - 1) ((hmem (i - 1)).mpr (by omega)) i (by omega)

-- Explicit Finset for Family B
def EF.B_Sid (n : ℕ) : Finset (List ℕ) := {EF.B_id n}
def EF.B_Stop (n : ℕ) : Finset (List ℕ) := (Finset.range (n - 1)).image (fun m => EF.B_top n m)
def EF.B_SM1 (n : ℕ) : Finset (List ℕ) :=
  ((Finset.range (n - 2)).sigma (fun m => Finset.range (n - m - 2))).image (fun p => EF.B_mid1 n p.1 p.2)
def EF.B_SM2 (n : ℕ) : Finset (List ℕ) :=
  ((Finset.range (n - 3)).sigma (fun m => Finset.range (n - m - 3))).image (fun p => EF.B_mid2 n p.1 p.2)

def EF.B_set (n : ℕ) : Finset (List ℕ) :=
  EF.B_Sid n ∪ EF.B_Stop n ∪ EF.B_SM1 n ∪ EF.B_SM2 n

theorem EF.avoiders_B_eq (n : ℕ) (hn : 2 ≤ n) :
    EggeFishburnEq38.avoiders n [[3, 2, 1], [2, 1, 3, 4]] = (EF.B_set n : Set (List ℕ)) := by
  ext w
  rw [EF.avoiders_B_iff, Finset.mem_coe]
  simp only [EF.B_set, Finset.mem_union, EF.B_Sid, EF.B_Stop, EF.B_SM1, EF.B_SM2,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_range, Finset.mem_sigma]
  constructor
  · rintro ⟨hp, hf, h321, h2134⟩
    rcases EF.B_classify n w hn hp hf h321 h2134 with
      rfl | ⟨m, hm, rfl⟩ | ⟨m, t, hm, ht, rfl⟩ | ⟨m, t, hm, ht, rfl⟩
    · left; left; left; rfl
    · left; left; right; exact ⟨m, by omega, rfl⟩
    · left; right; exact ⟨⟨m, t⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
    · right; exact ⟨⟨m, t⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
  · intro hw
    rcases hw with ((rfl | ⟨m, hm, rfl⟩) | ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩) | ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩
    · exact ⟨EF.B_id_perm n, EF.B_id_fish n, EF.B_id_no321 n, EF.B_id_no2134 n⟩
    · exact ⟨EF.B_top_perm n m (by omega), EF.B_top_fish n m (by omega),
        EF.B_top_no321 n m (by omega), EF.B_top_no2134 n m (by omega)⟩
    · dsimp at hm ht
      exact ⟨EF.B_mid1_perm n m t (by omega) (by omega), EF.B_mid1_fish n m t (by omega) (by omega),
        EF.B_mid1_no321 n m t (by omega) (by omega), EF.B_mid1_no2134 n m t (by omega) (by omega)⟩
    · dsimp at hm ht
      exact ⟨EF.B_mid2_perm n m t (by omega) (by omega), EF.B_mid2_fish n m t (by omega) (by omega),
        EF.B_mid2_no321 n m t (by omega) (by omega), EF.B_mid2_no2134 n m t (by omega) (by omega)⟩

-- Helper: first non-identity index uniquely identifies m
theorem EF.B_first_diff (w₁ w₂ : List ℕ) (m₁ m₂ : ℕ) (heq : w₁ = w₂)
    (h1 : ∀ i < m₁, w₁.getD i 0 = i + 1) (h1m : w₁.getD m₁ 0 ≠ m₁ + 1)
    (h2 : ∀ i < m₂, w₂.getD i 0 = i + 1) (h2m : w₂.getD m₂ 0 ≠ m₂ + 1) : m₁ = m₂ := by
  subst heq
  rcases Nat.lt_trichotomy m₁ m₂ with h | h | h
  · exfalso; exact h1m (h2 m₁ h)
  · exact h
  · exfalso; exact h2m (h1 m₂ h)

theorem EF.B_mid1_idxn (n m t : ℕ) (hm : m + 3 ≤ n) (ht : t ≤ n - m - 3) :
    (EF.B_mid1 n m t).idxOf n = m + 2 + t := by
  obtain ⟨hlen, hnd, _⟩ := EF.perm_facts n _ (EF.B_mid1_perm n m t hm ht)
  apply EF.idx_unique _ hnd n (m + 2 + t) (by omega)
  rw [EF.B_mid1_get n m t (m + 2 + t) hm ht (by omega)]
  split_ifs <;> omega

theorem EF.B_mid2_idxn (n m t : ℕ) (hm : m + 4 ≤ n) (ht : t ≤ n - m - 4) :
    (EF.B_mid2 n m t).idxOf n = m + 2 + t := by
  obtain ⟨hlen, hnd, _⟩ := EF.perm_facts n _ (EF.B_mid2_perm n m t hm ht)
  apply EF.idx_unique _ hnd n (m + 2 + t) (by omega)
  rw [EF.B_mid2_get n m t (m + 2 + t) hm ht (by omega)]
  split_ifs <;> omega

theorem EF.tri_sum (k : ℕ) : 2 * (∑ m ∈ Finset.range k, (k - m)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ m ∈ Finset.range k, (k + 1 - m) = (∑ m ∈ Finset.range k, (k - m)) + k := by
      have : ∑ m ∈ Finset.range k, (k + 1 - m) = ∑ m ∈ Finset.range k, ((k - m) + 1) := by
        apply Finset.sum_congr rfl; intro m hm; simp only [Finset.mem_range] at hm; omega
      rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]; simp
    rw [hshift]
    have : k + 1 - k = 1 := by omega
    rw [this]
    linarith

theorem EF.B_set_card (n : ℕ) (hn : 2 ≤ n) : (EF.B_set n).card = n ^ 2 + 4 - 3 * n := by
  have hSid : (EF.B_Sid n).card = 1 := Finset.card_singleton _
  have hStop : (EF.B_Stop n).card = n - 1 := by
    rw [EF.B_Stop, Finset.card_image_of_injOn, Finset.card_range]
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
    exact EF.B_first_diff _ _ m₁ m₂ heq
      (fun i hi => by rw [EF.B_top_get n m₁ i (by omega) (by omega)]; split_ifs <;> omega)
      (by rw [EF.B_top_get n m₁ m₁ (by omega) (by omega)]; split_ifs <;> omega)
      (fun i hi => by rw [EF.B_top_get n m₂ i (by omega) (by omega)]; split_ifs <;> omega)
      (by rw [EF.B_top_get n m₂ m₂ (by omega) (by omega)]; split_ifs <;> omega)
  have hSM1 : (EF.B_SM1 n).card = ∑ m ∈ Finset.range (n - 2), (n - 2 - m) := by
    rw [EF.B_SM1, Finset.card_image_of_injOn, Finset.card_sigma]
    · apply Finset.sum_congr rfl; intro m hm; simp; omega
    · intro p hp q hq hpq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hp hq
      have hm : p.1 = q.1 := EF.B_first_diff _ _ p.1 q.1 hpq
        (fun i hi => by rw [EF.B_mid1_get n p.1 p.2 i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid1_get n p.1 p.2 p.1 (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (fun i hi => by rw [EF.B_mid1_get n q.1 q.2 i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid1_get n q.1 q.2 q.1 (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      have hn' := congr_arg (fun l => l.idxOf n) hpq
      rw [EF.B_mid1_idxn n p.1 p.2 (by omega) (by omega),
          EF.B_mid1_idxn n q.1 q.2 (by omega) (by omega)] at hn'
      exact Sigma.ext hm (heq_of_eq (by omega))
  have hSM2 : (EF.B_SM2 n).card = ∑ m ∈ Finset.range (n - 3), (n - 3 - m) := by
    rw [EF.B_SM2, Finset.card_image_of_injOn, Finset.card_sigma]
    · apply Finset.sum_congr rfl; intro m hm; simp; omega
    · intro p hp q hq hpq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hp hq
      have hm : p.1 = q.1 := EF.B_first_diff _ _ p.1 q.1 hpq
        (fun i hi => by rw [EF.B_mid2_get n p.1 p.2 i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid2_get n p.1 p.2 p.1 (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (fun i hi => by rw [EF.B_mid2_get n q.1 q.2 i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid2_get n q.1 q.2 q.1 (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      have hn' := congr_arg (fun l => l.idxOf n) hpq
      rw [EF.B_mid2_idxn n p.1 p.2 (by omega) (by omega),
          EF.B_mid2_idxn n q.1 q.2 (by omega) (by omega)] at hn'
      exact Sigma.ext hm (heq_of_eq (by omega))
  -- Disjointness via first-diff index m and value at m
  have hd_id_top : Disjoint (EF.B_Sid n) (EF.B_Stop n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [EF.B_Sid, EF.B_Stop, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨m, hm, rfl⟩ := h2
    have := congr_arg (fun l => l.getD m 0) h1
    rw [EF.B_top_get n m m (by omega) (by omega), EF.B_id_get n m (by omega)] at this
    split_ifs at this <;> omega
  have hd_12_M1 : Disjoint (EF.B_Sid n ∪ EF.B_Stop n) (EF.B_SM1 n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, EF.B_Sid, EF.B_Stop, EF.B_SM1, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range, Finset.mem_sigma] at h1 h2
    obtain ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩ := h2
    dsimp at hm ht
    rcases h1 with heq | ⟨m', hm', heq⟩
    · have := congr_arg (fun l => l.getD m 0) heq
      rw [EF.B_mid1_get n m t m (by omega) (by omega) (by omega), EF.B_id_get n m (by omega)] at this
      split_ifs at this <;> omega
    · have hmeq : m' = m := EF.B_first_diff _ _ m' m heq
        (fun i hi => by rw [EF.B_top_get n m' i (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_top_get n m' m' (by omega) (by omega)]; split_ifs <;> omega)
        (fun i hi => by rw [EF.B_mid1_get n m t i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid1_get n m t m (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      subst hmeq
      have := congr_arg (fun l => l.getD m' 0) heq
      rw [EF.B_top_get n m' m' (by omega) (by omega),
          EF.B_mid1_get n m' t m' (by omega) (by omega) (by omega)] at this
      split_ifs at this <;> omega
  have hd_123_M2 : Disjoint (EF.B_Sid n ∪ EF.B_Stop n ∪ EF.B_SM1 n) (EF.B_SM2 n) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_union, EF.B_Sid, EF.B_Stop, EF.B_SM1, EF.B_SM2, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range, Finset.mem_sigma] at h1 h2
    obtain ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩ := h2
    dsimp at hm ht
    rcases h1 with (heq | ⟨m', hm', heq⟩) | ⟨⟨m', t'⟩, ⟨hm', ht'⟩, heq⟩
    · have := congr_arg (fun l => l.getD m 0) heq
      rw [EF.B_mid2_get n m t m (by omega) (by omega) (by omega), EF.B_id_get n m (by omega)] at this
      split_ifs at this <;> omega
    · have hmeq : m' = m := EF.B_first_diff _ _ m' m heq
        (fun i hi => by rw [EF.B_top_get n m' i (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_top_get n m' m' (by omega) (by omega)]; split_ifs <;> omega)
        (fun i hi => by rw [EF.B_mid2_get n m t i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid2_get n m t m (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      subst hmeq
      have := congr_arg (fun l => l.getD m' 0) heq
      rw [EF.B_top_get n m' m' (by omega) (by omega),
          EF.B_mid2_get n m' t m' (by omega) (by omega) (by omega)] at this
      split_ifs at this <;> omega
    · dsimp at hm' ht'
      have hmeq : m' = m := EF.B_first_diff _ _ m' m heq
        (fun i hi => by rw [EF.B_mid1_get n m' t' i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid1_get n m' t' m' (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (fun i hi => by rw [EF.B_mid2_get n m t i (by omega) (by omega) (by omega)]; split_ifs <;> omega)
        (by rw [EF.B_mid2_get n m t m (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      subst hmeq
      have := congr_arg (fun l => l.getD m' 0) heq
      rw [EF.B_mid1_get n m' t' m' (by omega) (by omega) (by omega),
          EF.B_mid2_get n m' t m' (by omega) (by omega) (by omega)] at this
      split_ifs at this <;> omega
  rw [EF.B_set, Finset.card_union_of_disjoint hd_123_M2,
      Finset.card_union_of_disjoint hd_12_M1,
      Finset.card_union_of_disjoint hd_id_top,
      hSid, hStop, hSM1, hSM2]
  have ht1 := EF.tri_sum (n - 2)
  have ht2 := EF.tri_sum (n - 3)
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n; simp
  · have hsum_eq : (∑ m ∈ Finset.range (n - 2), (n - 2 - m)) +
        (∑ m ∈ Finset.range (n - 3), (n - 3 - m)) = (n - 2) * (n - 2) := by
      have : 2 * ((∑ m ∈ Finset.range (n - 2), (n - 2 - m)) +
          (∑ m ∈ Finset.range (n - 3), (n - 3 - m))) = 2 * ((n - 2) * (n - 2)) := by
        rw [Nat.mul_add, ht1, ht2]
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : n - 3 + 1 = n - 2 := by omega
        rw [h1, h2]
        have h1' : 1 ≤ n := by omega
        zify [h1', hn, hn3]
        ring
      omega
    rw [Nat.add_assoc, hsum_eq]
    have h1' : 1 ≤ n := by omega
    have h3n : 3 * n ≤ n ^ 2 + 4 := by nlinarith
    zify [h1', hn, h3n]
    ring

theorem EF.B_ncard (n : ℕ) (hn : 2 ≤ n) :
    (EggeFishburnEq38.avoiders n [[3, 2, 1], [2, 1, 3, 4]]).ncard = n ^ 2 + 4 - 3 * n := by
  rw [EF.avoiders_B_eq n hn, Set.ncard_coe_finset, EF.B_set_card n hn]

theorem wishpool_solution : wishpool_target_prop :=
  fun n hn => ⟨EF.A_ncard n hn, EF.B_ncard n hn⟩
