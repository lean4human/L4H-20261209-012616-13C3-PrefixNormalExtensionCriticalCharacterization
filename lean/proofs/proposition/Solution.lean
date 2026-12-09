import Target

open PrefixNormalExtension

private theorem count_take_le (w : List Bool) (len : Nat) :
    (w.take len).count true ≤ w.count true := by
  have h := congrArg (List.count true) (List.take_append_drop len w)
  rw [List.count_append] at h
  omega

private theorem count_take_add (w : List Bool) (start len : Nat) :
    (w.take (start + len)).count true =
      (w.take start).count true + ((w.drop start).take len).count true := by
  rw [List.take_add, List.count_append]

private theorem position_lt_iff (w : List Bool) (k len : Nat) :
    k < (w.take len).count true ↔ k < w.count true ∧ onePosition w k < len := by
  induction w generalizing k len with
  | nil => simp [onePosition]
  | cons b w ih =>
    cases len with
    | zero => simp
    | succ len =>
      cases b
      · simpa [onePosition, List.take_succ_cons] using ih k len
      · cases k with
        | zero => simp [onePosition, List.take_succ_cons]
        | succ k => simpa [onePosition, List.take_succ_cons] using ih k len

private theorem count_take_position (w : List Bool) (k : Nat) (hk : k < w.count true) :
    (w.take (onePosition w k)).count true = k := by
  induction w generalizing k with
  | nil => simp at hk
  | cons b w ih =>
    cases b
    · simpa [onePosition, List.take_succ_cons] using ih k (by simpa using hk)
    · cases k with
      | zero => simp [onePosition]
      | succ k =>
        simp only [List.count_cons_self, Nat.succ_lt_succ_iff] at hk
        simp [onePosition, List.take_succ_cons, ih k hk]

private theorem position_lt_length (w : List Bool) (k : Nat) (hk : k < w.count true) :
    onePosition w k < w.length := by
  exact ((position_lt_iff w k w.length).mp (by simpa using hk)).2

private theorem prefixNormal_iff_superadditive (w : List Bool) :
    PrefixNormal w ↔ SuperadditivePositions w := by
  constructor
  · intro normal i j hij
    have hi : i < w.count true := by omega
    have hj : j < w.count true := by omega
    let start := onePosition w i
    let stop := onePosition w (i + j) + 1
    have hstart : (w.take start).count true = i := count_take_position w i hi
    have hstop : i + j < (w.take stop).count true :=
      (position_lt_iff w (i + j) stop).2 ⟨hij, Nat.lt_succ_self _⟩
    have hlen : stop ≤ w.length := position_lt_length w (i + j) hij
    have horder : start < stop := by
      have hcount : i < (w.take stop).count true := by omega
      exact ((position_lt_iff w i stop).1 hcount).2
    have hsplit : start + (stop - start) = stop := by omega
    have hsum := count_take_add w start (stop - start)
    rw [hsplit, hstart] at hsum
    have hfactor := normal start (stop - start) (by omega)
    have hjCount : j < (w.take (stop - start)).count true := by omega
    have hpos := ((position_lt_iff w j (stop - start)).1 hjCount).2
    change start + onePosition w j ≤ onePosition w (i + j)
    omega
  · intro superadditive start len _
    apply Nat.le_of_not_gt
    intro hviol
    let i := (w.take start).count true
    let j := (w.take len).count true
    have hsum := count_take_add w start len
    have hgt : i + j < (w.take (start + len)).count true := by omega
    have hpos := (position_lt_iff w (i + j) (start + len)).1 hgt
    have hstart : start ≤ onePosition w i := by
      apply Nat.le_of_not_gt
      intro h
      have hlt := (position_lt_iff w i start).2 ⟨by omega, by omega⟩
      change i < i at hlt
      omega
    have hlen : len ≤ onePosition w j := by
      apply Nat.le_of_not_gt
      intro h
      have hlt := (position_lt_iff w j len).2 ⟨by omega, by omega⟩
      change j < j at hlt
      omega
    have := superadditive i j hpos.1
    omega

private theorem position_append_of_lt (w v : List Bool) (k : Nat) (hk : k < w.count true) :
    onePosition (w ++ v) k = onePosition w k := by
  induction w generalizing k with
  | nil => simp at hk
  | cons b w ih =>
    cases b
    · simp [onePosition, ih k (by simpa using hk)]
    · cases k with
      | zero => rfl
      | succ k =>
        simp only [List.count_cons_self, Nat.succ_lt_succ_iff] at hk
        simp [onePosition, ih k hk]

private theorem position_append_at_count (w v : List Bool) :
    onePosition (w ++ v) (w.count true) = w.length + onePosition v 0 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [onePosition, ih, Nat.add_right_comm]

private theorem lt_foldr_max {a : Nat} (f : Nat → Nat) (indices : List Nat) :
    a < indices.foldr (fun k bound => max (f k) bound) 0 ↔
      ∃ k ∈ indices, a < f k := by
  induction indices with
  | nil => simp
  | cons k indices ih =>
    have hmax (b c : Nat) : a < max b c ↔ a < b ∨ a < c := by omega
    simp [hmax, ih]

private theorem lt_extensionBound (w : List Bool) (n : Nat) :
    n < extensionBound w ↔
      ∃ i : Nat, 0 < i ∧ i < w.count true ∧
        n < onePosition w i + onePosition w (w.count true - i) := by
  unfold extensionBound
  rw [lt_foldr_max]
  simp only [List.mem_range]
  constructor
  · rintro ⟨k, hk, hlt⟩
    exact ⟨k + 1, by omega, by omega, hlt⟩
  · rintro ⟨i, hi, him, hlt⟩
    refine ⟨i - 1, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hi]

private theorem count_pad (w : List Bool) (t : Nat) :
    (w ++ List.replicate t false).count true = w.count true := by
  simp [List.count_append, List.count_replicate]

private theorem superadditive_pad (w : List Bool) (t : Nat) :
    SuperadditivePositions (w ++ List.replicate t false) ↔ SuperadditivePositions w := by
  unfold SuperadditivePositions
  rw [count_pad]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro h
  rw [position_append_of_lt _ _ (i + j) h,
    position_append_of_lt _ _ i (by omega), position_append_of_lt _ _ j (by omega)]

private theorem superadditive_append_one (w : List Bool) (h : SuperadditivePositions w) :
    SuperadditivePositions (w ++ [true]) ↔
      ∀ i j : Nat, i + j = w.count true →
        onePosition (w ++ [true]) i + onePosition (w ++ [true]) j ≤ w.length := by
  have hcount : (w ++ [true]).count true = w.count true + 1 := by simp [List.count_append]
  have hlast : onePosition (w ++ [true]) (w.count true) = w.length := by
    simp [position_append_at_count, onePosition]
  constructor
  · intro hs i j hij
    simpa only [hij, hlast] using hs i j (by omega)
  · intro hs i j hij
    rcases Nat.lt_or_eq_of_le (show i + j ≤ w.count true by omega) with hlt | heq
    · rw [position_append_of_lt _ _ (i + j) hlt,
        position_append_of_lt _ _ i (by omega), position_append_of_lt _ _ j (by omega)]
      exact h i j hlt
    · simpa only [heq, hlast] using hs i j heq

private theorem fails_append_one (w : List Bool) (h : SuperadditivePositions w) :
    ¬ SuperadditivePositions (w ++ [true]) ↔
      (w.count true = 0 ∧ 0 < w.length) ∨ w.length < extensionBound w := by
  have hlast : onePosition (w ++ [true]) (w.count true) = w.length := by
    simp [position_append_at_count, onePosition]
  have hfirst (hm : 0 < w.count true) : onePosition (w ++ [true]) 0 = 0 := by
    rw [position_append_of_lt _ _ 0 hm]
    have hsum := h 0 0 hm
    simp only [Nat.zero_add] at hsum
    omega
  rw [superadditive_append_one w h, lt_extensionBound]
  constructor
  · intro hn
    by_cases hm : w.count true = 0
    · left
      refine ⟨hm, ?_⟩
      apply Nat.pos_of_ne_zero
      intro hz
      apply hn
      intro i j hij
      have hzero : i = 0 ∧ j = 0 := by omega
      simp only [hzero.1, hzero.2]
      have hfirstZero : onePosition (w ++ [true]) 0 = w.length := by simpa [hm] using hlast
      rw [hfirstZero]
      omega
    · right
      apply Classical.byContradiction
      intro hno
      apply hn
      intro i j hij
      by_cases hi : i = 0
      · have hj : j = w.count true := by omega
        simp [hi, hj, hlast, hfirst (by omega)]
      by_cases hj : j = 0
      · have hi' : i = w.count true := by omega
        simp [hi', hj, hlast, hfirst (by omega)]
      rw [position_append_of_lt _ _ i (by omega), position_append_of_lt _ _ j (by omega)]
      apply Nat.le_of_not_gt
      intro hle
      exact hno ⟨i, by omega, by omega, by rwa [show w.count true - i = j by omega]⟩
  · rintro (⟨hm, hlen⟩ | ⟨i, hi, him, hlt⟩) good
    · have hz := good 0 0 (by omega)
      have hfirstZero : onePosition (w ++ [true]) 0 = w.length := by simpa [hm] using hlast
      rw [hfirstZero] at hz
      omega
    · let j := w.count true - i
      have bad := good i j (by dsimp [j]; omega)
      have hj : j < w.count true := by dsimp [j]; omega
      rw [position_append_of_lt _ _ i him, position_append_of_lt _ _ j hj] at bad
      exact (Nat.not_lt_of_ge bad) hlt

private theorem extensionBound_pad (w : List Bool) (t n : Nat) :
    n < extensionBound (w ++ List.replicate t false) ↔ n < extensionBound w := by
  rw [lt_extensionBound, lt_extensionBound, count_pad]
  constructor
  · rintro ⟨i, hi, him, hlt⟩
    rw [position_append_of_lt _ _ i him, position_append_of_lt _ _ _ (by omega)] at hlt
    exact ⟨i, hi, him, hlt⟩
  · rintro ⟨i, hi, him, hlt⟩
    refine ⟨i, hi, him, ?_⟩
    rwa [position_append_of_lt _ _ i him, position_append_of_lt _ _ _ (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  intro w t
  unfold ExtensionCritical
  simp only [prefixNormal_iff_superadditive]
  constructor
  · rintro ⟨hs, hn⟩
    have h := (fails_append_one _ hs).1 hn
    rw [count_pad, List.length_append, List.length_replicate, extensionBound_pad] at h
    exact ⟨(superadditive_pad w t).1 hs, h⟩
  · rintro ⟨hs, h⟩
    have hp := (superadditive_pad w t).2 hs
    refine ⟨hp, (fails_append_one _ hp).2 ?_⟩
    simpa only [count_pad, List.length_append, List.length_replicate, extensionBound_pad] using h
