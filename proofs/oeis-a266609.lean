import OMAStatements.S_oeis_a266609

open OMA.S_oeis_a266609

lemma scan_rep (x : Bool) (m : ℕ) (t : List Bool) :
    scan x x (List.replicate m x ++ t) = List.replicate m (update x x x) ++ scan x x t := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, scan, ih]

lemma bg (n : ℕ) : background n = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [background, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod, update] <;> decide

lemma nxt (n m : ℕ) (x : Bool) (t : List Bool) (h : row n = List.replicate m x ++ t)
    (hb : background n = x) :
    row (n + 1) = List.replicate m (update x x x) ++ scan x x (t ++ [x, x]) := by
  simp only [row, hb, h, List.append_assoc, scan_rep]

lemma cyc (k : ℕ) :
    row (4 * k) = List.replicate (8 * k) false ++ [true] ∧
    row (4 * k + 1) = List.replicate (8 * k) true ++ [false, false, false] ∧
    row (4 * k + 2) = List.replicate (8 * k) false ++ [false, false, true, false, true] ∧
    row (4 * k + 3) = List.replicate (8 * k) true ++ [true, true, false, false, true, false, false] := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨-, -, -, h3⟩ := ih
    have hb3 : background (4 * k + 3) = true := by rw [bg, decide_eq_true_iff]; omega
    have e0 : row (4 * (k + 1)) = List.replicate (8 * (k + 1)) false ++ [true] := by
      rw [show 4 * (k + 1) = 4 * k + 3 + 1 by ring,
        nxt (4 * k + 3) (8 * k) true [true, true, false, false, true, false, false] h3 hb3,
        show update true true true = false from by decide,
        show scan true true ([true, true, false, false, true, false, false] ++ [true, true])
          = [false, false, false, false, false, false, false, false, true] from by decide,
        show 8 * (k + 1) = 8 * k + 8 by ring, List.replicate_add]
      simp
    have hb0 : background (4 * (k + 1)) = false := by rw [bg, decide_eq_false_iff_not]; omega
    have e1 : row (4 * (k + 1) + 1) = List.replicate (8 * (k + 1)) true ++ [false, false, false] := by
      rw [nxt _ _ false [true] e0 hb0, show update false false false = true from by decide,
        show scan false false ([true] ++ [false, false]) = [false, false, false] from by decide]
    have hb1 : background (4 * (k + 1) + 1) = true := by rw [bg, decide_eq_true_iff]; omega
    have e2 : row (4 * (k + 1) + 2) = List.replicate (8 * (k + 1)) false ++ [false, false, true, false, true] := by
      rw [nxt _ _ true [false, false, false] e1 hb1, show update true true true = false from by decide,
        show scan true true ([false, false, false] ++ [true, true]) = [false, false, true, false, true] from by decide]
    have hb2 : background (4 * (k + 1) + 2) = false := by rw [bg, decide_eq_false_iff_not]; omega
    have e3 : row (4 * (k + 1) + 3) = List.replicate (8 * (k + 1)) true ++ [true, true, false, false, true, false, false] := by
      rw [nxt _ _ false [false, false, true, false, true] e2 hb2, show update false false false = true from by decide,
        show scan false false ([false, false, true, false, true] ++ [false, false]) = [true, true, false, false, true, false, false] from by decide]
    exact ⟨e0, e1, e2, e3⟩

lemma rep1 (m : ℕ) : 9 * Nat.ofDigits 10 (List.replicate m 1) + 1 = 10 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, Nat.ofDigits_cons, pow_succ] <;> omega

lemma aval (m : ℕ) (x : Bool) (t : List Bool) :
    Nat.ofDigits 10 ((List.replicate m x ++ t).map Bool.toNat).reverse =
      Nat.ofDigits 10 (t.map Bool.toNat).reverse + 10 ^ t.length * Nat.ofDigits 10 (List.replicate m x.toNat) := by
  simp [List.map_append, List.reverse_append, Nat.ofDigits_append, List.map_replicate, List.reverse_replicate]

lemma rep0 (m : ℕ) : Nat.ofDigits 10 (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]

def rr (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (8 * k) 1)

lemma vals (k : ℕ) : a (4 * k) = 1 ∧ a (4 * k + 1) = 1000 * rr k ∧ a (4 * k + 2) = 101 ∧
    a (4 * k + 3) = 1100100 + 10 ^ 7 * rr k := by
  obtain ⟨c0, c1, c2, c3⟩ := cyc k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a]
  · rw [c0, aval]; simp [Nat.ofDigits, rep0]
  · rw [c1, aval]; simp [Nat.ofDigits, rr]
  · rw [c2, aval]; simp [Nat.ofDigits, rep0]
  · rw [c3, aval]; simp [Nat.ofDigits, rr]

lemma rq (k : ℕ) : (9 : ℚ) * rr k + 1 = 100000000 ^ k := by
  have h' : 9 * rr k + 1 = 100000000 ^ k := by
    have h := rep1 (8 * k)
    rw [show (100000000 : ℕ) = 10 ^ 8 by norm_num, ← pow_mul]
    exact h
  exact_mod_cast h'

lemma A (k : ℕ) : (a (4 * k) : ℚ) = 1 ∧ (a (4 * k + 1) : ℚ) = 1000 * (100000000 ^ k - 1) / 9 ∧
    (a (4 * k + 2) : ℚ) = 101 ∧ (a (4 * k + 3) : ℚ) = (10000000 * 100000000 ^ k - 99100) / 9 := by
  obtain ⟨v0, v1, v2, v3⟩ := vals k
  have h := rq k
  have w1 := congrArg (Nat.cast : ℕ → ℚ) v1
  have w3 := congrArg (Nat.cast : ℕ → ℚ) v3
  push_cast at w1 w3
  refine ⟨by exact_mod_cast v0, ?_, by exact_mod_cast v2, ?_⟩ <;> linarith

lemma initial0 : a 0 = 1 := by rfl
lemma initial1 : a 1 = 0 := by rfl
lemma initial2 : a 2 = 101 := by rfl
lemma initial3 : a 3 = 1100100 := by rfl
lemma initial4 : a 4 = 1 := by rfl
lemma initial5 : a 5 = 11111111000 := by rfl
lemma claim1 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 10000 * (a (n - 2) : ℤ) + (a (n - 4) : ℤ) - 10000 * (a (n - 6) : ℤ) := by
  intro n hn
  qify
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k + 6 ∨ n = 4 * k + 7 ∨ n = 4 * k + 8 ∨ n = 4 * k + 9 :=
    ⟨(n - 6) / 4, by omega⟩
  all_goals
    obtain ⟨_, _, _, _⟩ := A k; obtain ⟨_, _, _, _⟩ := A (k + 1); obtain ⟨_, _, _, _⟩ := A (k + 2)
    simp only [Nat.reduceSubDiff]
    ring_nf at *
    linarith

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266609.main := by
  refine ⟨claim1, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [show ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - 10000 * X ^ 2 - X ^ 4 + 10000 * X ^ 6 by ring]
    ext n
    simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3, initial4, initial5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := claim1 (m + 6) (by omega)
      simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
      qify at h
      linear_combination h
  · rw [(Int.floor_eq_iff (z := a n + 10675 * 0 ^ ((n + 1) % 4))).2 ⟨?_, ?_⟩]
    · push_cast; ring
    all_goals
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := by obtain ⟨j, rfl⟩ := hn; exact ⟨j / 2, by omega⟩
      all_goals norm_num [(A k).2.1, (A k).2.2.2, pow_add, pow_mul, Nat.add_mod]; linarith
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 2 := by obtain ⟨j, rfl⟩ := hn; exact ⟨j / 2, by omega⟩
    all_goals norm_num [(A k).1, (A k).2.2.1, Nat.add_mod]
