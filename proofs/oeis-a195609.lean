import OMAStatements.S_oeis_a195609

namespace OMA.S_oeis_a195609

def tm (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2

abbrev Od (k : ℕ) : Prop := tm k = 1

lemma tm_le_one (n : ℕ) : tm n ≤ 1 := by unfold tm; omega

lemma tm_two (j : ℕ) : tm (2 * j) = tm j ∧ tm (2 * j + 1) = 1 - tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [tm]
  have h0 := Nat.digits_def' (b := 2) (by norm_num) (show 0 < 2 * j by omega)
  have h1 := Nat.digits_def' (b := 2) (by norm_num) (show 0 < 2 * j + 1 by omega)
  rw [show 2 * j / 2 = j by omega] at h0
  rw [show (2 * j + 1) / 2 = j by omega] at h1
  unfold tm
  rw [h0, h1, List.sum_cons, List.sum_cons]
  omega

lemma tm_ne (i : ℕ) : tm (2 * i) ≠ tm (2 * i + 1) := by
  have := tm_two i; have := tm_le_one i; omega

lemma no_three (k : ℕ) (h1 : tm k = tm (k + 1)) (h2 : tm (k + 1) = tm (k + 1 + 1)) : False := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact tm_ne i h1
  · have := tm_ne (i + 1)
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring, show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
    exact this h2

lemma count_double (m : ℕ) : Nat.count Od (2 * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih]
    have := tm_two m
    have := tm_le_one m
    unfold Od
    split_ifs <;> omega

lemma nth_od (k : ℕ) : Nat.nth Od k = 2 * k + (1 - tm k) := by
  have := tm_le_one k
  have := tm_two k
  obtain h | h : tm k = 0 ∨ tm k = 1 := by omega
  · have hn : ¬ Od (2 * k) := by unfold Od; omega
    have hc : Nat.count Od (2 * k + 1) = k := by
      rw [Nat.count_succ, count_double, if_neg hn, Nat.add_zero]
    have := Nat.nth_count (p := Od) (show Od (2 * k + 1) by unfold Od; omega)
    rw [hc] at this
    rw [show 2 * k + (1 - tm k) = 2 * k + 1 by omega]; exact this
  · have hc : Nat.count Od (2 * k) = k := count_double k
    have := Nat.nth_count (p := Od) (show Od (2 * k) by unfold Od; omega)
    rw [hc] at this
    rw [show 2 * k + (1 - tm k) = 2 * k by omega]; exact this

lemma A_succ (k : ℕ) : A (k + 1) = 2 * k + (1 - tm k) := by
  unfold A; rw [Nat.add_sub_cancel]; exact nth_od k

lemma A_odd (m n : ℕ) (h : n = 2 * m + 1) : A n = 4 * m + (1 - tm m) := by
  subst h; rw [A_succ, (tm_two m).1]; have := tm_le_one m; omega

lemma A_even (m n : ℕ) (h : n = 2 * m + 1 + 1) : A n = 4 * m + 2 + tm m := by
  subst h; rw [A_succ, (tm_two m).2]; have := tm_le_one m; omega

lemma sum_even (m : ℕ) : (∑ i ∈ Finset.Icc 1 (2 * m), A i) + m = 4 * m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), A_odd m (2 * m + 1) rfl, A_even m (2 * m + 1 + 1) rfl]
    have := tm_le_one m
    have e : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
    omega

lemma isTerm_iff (n : ℕ) :
    IsTerm n ↔ 1 ≤ n ∧ (∑ i ∈ Finset.Icc 1 n, A i) * 4 = A n * A (n + 1) := by
  unfold IsTerm
  rw [eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)]
  norm_cast

lemma term_odd (j : ℕ) : IsTerm (2 * j + 1) ↔ tm j = 1 := by
  have hs := sum_even j
  have c := tm_le_one j
  rw [isTerm_iff, Finset.sum_Icc_succ_top (by omega), A_odd j (2 * j + 1) rfl,
    A_even j (2 * j + 1 + 1) rfl]
  rcases (show tm j = 0 ∨ tm j = 1 by omega) with h | h <;> rw [h] <;> norm_num <;>
    nlinarith

lemma term_even (j : ℕ) : IsTerm (2 * j + 1 + 1) ↔ tm j = 1 ∧ tm (j + 1) = 1 := by
  have hs := sum_even j
  have t1 := tm_le_one j
  have t2 := tm_le_one (j + 1)
  rw [isTerm_iff, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    A_odd j (2 * j + 1) rfl, A_even j (2 * j + 1 + 1) rfl,
    A_odd (j + 1) (2 * j + 1 + 1 + 1) (by ring)]
  rcases (show tm j = 0 ∨ tm j = 1 by omega) with h | h <;>
    rcases (show tm (j + 1) = 0 ∨ tm (j + 1) = 1 by omega) with g | g <;> rw [h, g] <;>
    norm_num <;> nlinarith

lemma not_term_zero : ¬ IsTerm 0 := by
  rw [isTerm_iff]; omega

lemma diff_cases (m m' : ℕ) (hm : IsTerm m) (hm' : IsTerm m') (hlt : m < m')
    (hgap : ∀ j, m < j → j < m' → ¬ IsTerm j) : m' - m = 1 ∨ m' - m = 4 ∨ m' - m = 6 := by
  have key : ∀ c, IsTerm c → m < c → m' ≤ c := fun c hc hmc => by
    by_contra h; exact hgap c hmc (by omega) hc
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rcases j with _ | i
    · exact absurd hm not_term_zero
    · obtain ⟨h1, h2⟩ := (term_even i).1 hm
      have := key _ ((term_odd (i + 1)).2 h2) (by omega)
      omega
  · have tj := (term_odd j).1 hm
    by_cases h1 : tm (j + 1) = 1
    · have := key _ ((term_even j).2 ⟨tj, h1⟩) (by omega)
      omega
    · have n1 : ¬ IsTerm (2 * j + 1 + 1) := fun h => h1 ((term_even j).1 h).2
      have n2 : ¬ IsTerm (2 * (j + 1) + 1) := fun h => h1 ((term_odd (j + 1)).1 h)
      have n3 : ¬ IsTerm (2 * (j + 1) + 1 + 1) := fun h => h1 ((term_even (j + 1)).1 h).1
      by_cases h2 : tm (j + 1 + 1) = 1
      · have := key _ ((term_odd (j + 1 + 1)).2 h2) (by omega)
        rcases (show m' = 2 * j + 1 + 1 ∨ m' = 2 * j + 1 + 2 ∨ m' = 2 * j + 1 + 3 ∨ m' = 2 * j + 1 + 4 by omega) with rfl | rfl | rfl | rfl <;> first | omega | exact absurd hm' n1 | exact absurd hm' n2 | exact absurd hm' n3
      · have t3 : tm (j + 1 + 1 + 1) = 1 := by
          have := tm_le_one (j + 1 + 1 + 1)
          have := tm_le_one (j + 1 + 1)
          have := tm_le_one (j + 1)
          by_contra hc
          exact no_three (j + 1) (by omega) (by omega)
        have n4 : ¬ IsTerm (2 * (j + 1 + 1) + 1) := fun h => h2 ((term_odd (j + 1 + 1)).1 h)
        have n5 : ¬ IsTerm (2 * (j + 1 + 1) + 1 + 1) := fun h => h2 ((term_even (j + 1 + 1)).1 h).1
        have := key _ ((term_odd (j + 1 + 1 + 1)).2 t3) (by omega)
        rcases (show m' = 2 * j + 1 + 1 ∨ m' = 2 * j + 1 + 2 ∨ m' = 2 * j + 1 + 3 ∨ m' = 2 * j + 1 + 4 ∨ m' = 2 * j + 1 + 5 ∨ m' = 2 * j + 1 + 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | exact absurd hm' n1 | exact absurd hm' n2 | exact absurd hm' n3 | exact absurd hm' n4 | exact absurd hm' n5

lemma prev_of_even (i : ℕ) (h : IsTerm (2 * i + 1 + 1)) : IsTerm (2 * i + 1) :=
  (term_odd i).2 ((term_even i).1 h).1

lemma conj2 (a b : ℕ) (hab : a ≤ b) (hall : ∀ j, a ≤ j → j ≤ b → IsTerm j)
    (hprev : ¬ IsTerm (a - 1)) (hnext : ¬ IsTerm (b + 1)) : b - a = 0 ∨ b - a = 2 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' a
  · rcases i with _ | i
    · exact absurd (hall 0 le_rfl (by omega)) not_term_zero
    · have e : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
      rw [e] at hprev
      exact absurd (prev_of_even i (hall _ le_rfl hab)) hprev
  · have hi := (term_odd i).1 (hall _ le_rfl hab)
    by_cases hb : 2 * i + 1 + 1 ≤ b
    · have h1 : tm (i + 1) = 1 := ((term_even i).1 (hall _ (by omega) hb)).2
      have hb2 : b ≤ 2 * i + 1 + 2 := by
        by_contra hc
        have h4 := (term_even (i + 1)).1 (hall _ (by omega) (by omega))
        exact no_three i (by omega) (by omega)
      rcases (show b = 2 * i + 1 + 1 ∨ b = 2 * i + 1 + 2 by omega) with rfl | rfl
      · exact absurd ((term_odd (i + 1)).2 h1) hnext
      · omega
    · omega

lemma conj3 (m : ℕ) (hm : IsTerm m) (hprev : ¬ IsTerm (m - 1)) :
    (A (m + 1) : ℤ) - A (m - 1) = 5 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rcases j with _ | i
    · exact absurd hm not_term_zero
    · exfalso; apply hprev
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
      exact prev_of_even i hm
  · rcases j with _ | i
    · exfalso; have := (term_odd 0).1 hm; norm_num [tm] at this
    · have tm1 := (term_odd (i + 1)).1 hm
      have ti : tm i = 0 := by
        have := tm_le_one i
        by_contra hc
        apply hprev
        rw [show 2 * (i + 1) + 1 - 1 = 2 * i + 1 + 1 by omega]
        exact (term_even i).2 ⟨by omega, tm1⟩
      rw [A_even (i + 1) (2 * (i + 1) + 1 + 1) rfl, show 2 * (i + 1) + 1 - 1 = 2 * i + 1 + 1 by omega,
        A_even i (2 * i + 1 + 1) rfl]
      omega

end OMA.S_oeis_a195609

open OMA.S_oeis_a195609

theorem OMA.solution : type_of% @OMA.S_oeis_a195609.main := by
  refine ⟨?_, conj2, conj3⟩
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, m', hm, hm', hlt, hgap, rfl⟩
    exact diff_cases m m' hm hm' hlt hgap
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, 4, (term_odd 1).2 (by norm_num [tm]), (term_even 1).2 ⟨by norm_num [tm], by norm_num [tm]⟩,
        by norm_num, fun j h1 h2 => by omega, by norm_num⟩
    · refine ⟨5, 9, (term_odd 2).2 (by norm_num [tm]), (term_odd 4).2 (by norm_num [tm]), by norm_num,
        fun j h1 h2 => ?_, by norm_num⟩
      interval_cases j
      · exact fun h => by simpa [tm] using (term_even 2).1 h
      · exact fun h => by simpa [tm] using (term_odd 3).1 h
      · exact fun h => by simpa [tm] using (term_even 3).1 h
    · refine ⟨9, 15, (term_odd 4).2 (by norm_num [tm]), (term_odd 7).2 (by norm_num [tm]), by norm_num,
        fun j h1 h2 => ?_, by norm_num⟩
      interval_cases j
      · exact fun h => by simpa [tm] using (term_even 4).1 h
      · exact fun h => by simpa [tm] using (term_odd 5).1 h
      · exact fun h => by simpa [tm] using (term_even 5).1 h
      · exact fun h => by simpa [tm] using (term_odd 6).1 h
      · exact fun h => by simpa [tm] using (term_even 6).1 h
