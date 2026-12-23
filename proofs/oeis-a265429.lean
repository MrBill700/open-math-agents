import OMAStatements.S_oeis_a265429

abbrev Z4 : List Bool := [false, false, false, false]
abbrev Y4 : List Bool := [true, true, false, true]
abbrev W4 : List Bool := [false, true, true, true]
abbrev Z2 : List Bool := [false, false]


open OMA.S_oeis_a265429

def blocks (w : List Bool) : ℕ -> List Bool -> List Bool
  | 0, tail => tail
  | k + 1, tail => w ++ blocks w k tail

lemma blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, List.append_assoc, ih]

def word0 (k : ℕ) : List Bool :=
  blocks Z4 k ([false, false, false, false, true, true, true, false, true] ++ blocks Y4 k [])

def word1 (k : ℕ) : List Bool :=
  blocks Z4 k ([false, false, false, false, false, true, true, false, true, true, true] ++ blocks W4 k [])

def word2 (k : ℕ) : List Bool :=
  blocks Z4 k ([false, false, false, false, false, false, true, false, true, true, true, false, true] ++ blocks Y4 k [])

def word3 (k : ℕ) : List Bool :=
  blocks Z4 k ([false, false, false, false, false, false, false, true, true, true, true, false, true, true, true] ++ blocks W4 k [])

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks Z4 (k + 1) tail =
      Z2 ++ blocks Z4 k (Z2 ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => Z4 ++ rest) ih

lemma align2 (k : ℕ) (tail : List Bool) :
    blocks Y4 (k + 1) tail =
      Y4 ++ blocks Y4 k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => Y4 ++ rest) ih

lemma align3 (k : ℕ) (tail : List Bool) :
    blocks W4 (k + 1) tail =
      [false, true] ++ blocks Y4 k ([true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => W4 ++ rest) ih

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan false false (blocks Z4 k tail) =
      blocks Z4 k (scan false false tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => Z4 ++ rest) ih

lemma scanBlock2 (k : ℕ) (tail : List Bool) :
    scan false true (blocks Y4 k tail) =
      blocks Y4 k (scan false true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => Y4 ++ rest) ih

lemma align4 (k : ℕ) (tail : List Bool) :
    blocks W4 (k + 1) tail =
      W4 ++ blocks W4 k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => W4 ++ rest) ih

lemma align5 (k : ℕ) (tail : List Bool) :
    blocks Y4 (k + 1) tail =
      [true, true] ++ blocks W4 k ([false, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => Y4 ++ rest) ih

lemma scanBlock3 (k : ℕ) (tail : List Bool) :
    scan true true (blocks W4 k tail) =
      blocks W4 k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => W4 ++ rest) ih

lemma align6 (k : ℕ) (tail : List Bool) :
    blocks Z4 (k + 2) tail =
      Z2 ++ blocks Z4 k ([false, false, false, false, false, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => Z4 ++ rest) ih

lemma align7 (k : ℕ) (tail : List Bool) :
    blocks Y4 (k + 2) tail =
      Y4 ++ blocks Y4 k (Y4 ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => Y4 ++ rest) ih

lemma phase0 (k : ℕ) :
    scan false false ((word0 k) ++ Z2) =
      word1 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word0, word1, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks Z4 (k + 1) ([false, false, false, false, true, true, true, false, true] ++ blocks Y4 (k + 1) (Z2))) = blocks Z4 (k + 1) ([false, false, false, false, false, true, true, false, true, true, true] ++ blocks W4 (k + 1) [])
    conv => lhs; rw [align1]
    conv => lhs; rw [align2]
    conv => rhs; rw [align1]
    conv => rhs; rw [align3]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock2]
    <;> rfl

lemma phase1 (k : ℕ) :
    scan false false ((word1 k) ++ Z2) =
      word2 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word1, word2, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks Z4 (k + 1) ([false, false, false, false, false, true, true, false, true, true, true] ++ blocks W4 (k + 1) (Z2))) = blocks Z4 (k + 1) ([false, false, false, false, false, false, true, false, true, true, true, false, true] ++ blocks Y4 (k + 1) [])
    conv => lhs; rw [align1]
    conv => lhs; rw [align4]
    conv => rhs; rw [align1]
    conv => rhs; rw [align5]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock3]
    <;> rfl

lemma phase2 (k : ℕ) :
    scan false false ((word2 k) ++ Z2) =
      word3 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word2, word3, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks Z4 (k + 1) ([false, false, false, false, false, false, true, false, true, true, true, false, true] ++ blocks Y4 (k + 1) (Z2))) = blocks Z4 (k + 1) ([false, false, false, false, false, false, false, true, true, true, true, false, true, true, true] ++ blocks W4 (k + 1) [])
    conv => lhs; rw [align1]
    conv => lhs; rw [align2]
    conv => rhs; rw [align1]
    conv => rhs; rw [align3]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock2]
    <;> rfl

lemma phase3 (k : ℕ) :
    scan false false ((word3 k) ++ Z2) =
      word0 (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word3, word0, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks Z4 (k + 1) ([false, false, false, false, false, false, false, true, true, true, true, false, true, true, true] ++ blocks W4 (k + 1) (Z2))) = blocks Z4 (k + 2) ([false, false, false, false, true, true, true, false, true] ++ blocks Y4 (k + 2) [])
    conv => lhs; rw [align1]
    conv => lhs; rw [align3]
    conv => rhs; rw [align6]
    conv => rhs; rw [align7]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock2]
    <;> rfl

lemma bg (n : ℕ) : background n = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [background, ih]; rfl

lemma rs (n : ℕ) : row (n + 1) = scan false false (row n ++ Z2) := by
  simp only [row, bg]

lemma cycle (k : ℕ) : row (4 * k + 4) = word0 k ∧ row (4 * k + 5) = word1 k ∧
    row (4 * k + 6) = word2 k ∧ row (4 * k + 7) = word3 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨-, -, -, h3⟩ := ih
    have e0 : row (4 * (k + 1) + 4) = word0 (k + 1) := by
      rw [show 4 * (k + 1) + 4 = 4 * k + 7 + 1 by ring, rs, h3, phase3]
    have e1 : row (4 * (k + 1) + 5) = word1 (k + 1) := by
      rw [show 4 * (k + 1) + 5 = 4 * (k + 1) + 4 + 1 by ring, rs, e0, phase0]
    have e2 : row (4 * (k + 1) + 6) = word2 (k + 1) := by
      rw [show 4 * (k + 1) + 6 = 4 * (k + 1) + 5 + 1 by ring, rs, e1, phase1]
    have e3 : row (4 * (k + 1) + 7) = word3 (k + 1) := by
      rw [show 4 * (k + 1) + 7 = 4 * (k + 1) + 6 + 1 by ring, rs, e2, phase2]
    exact ⟨e0, e1, e2, e3⟩

lemma block_count (c : Bool) (w : List Bool) (k : ℕ) (tail : List Bool) :
    (blocks w k tail).count c = k * w.count c + tail.count c := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks, List.count_append, ih, Nat.succ_mul]; omega

lemma rowCount0 (k : ℕ) : (row (4 * k + 4)).count true = 3 * k + 4 := by
  rw [(cycle k).1]
  simp [word0, List.count_append, block_count, List.count_cons] <;> omega

lemma rowCount1 (k : ℕ) : (row (4 * k + 5)).count true = 3 * k + 5 := by
  rw [(cycle k).2.1]
  simp [word1, List.count_append, block_count, List.count_cons] <;> omega

lemma rowCount2 (k : ℕ) : (row (4 * k + 6)).count true = 3 * k + 5 := by
  rw [(cycle k).2.2.1]
  simp [word2, List.count_append, block_count, List.count_cons] <;> omega

lemma rowCount3 (k : ℕ) : (row (4 * k + 7)).count true = 3 * k + 7 := by
  rw [(cycle k).2.2.2]
  simp [word3, List.count_append, block_count, List.count_cons] <;> omega

lemma aS (n : ℕ) : (a (n + 1) : ℚ) = a n + (row (n + 1)).count true := by
  simp [a]

lemma initial0 : a 0 = 1 := by rfl
lemma initial1 : a 1 = 3 := by rfl
lemma initial2 : a 2 = 5 := by rfl
lemma initial3 : a 3 = 9 := by rfl
lemma initial4 : a 4 = 13 := by rfl
lemma initial5 : a 5 = 18 := by rfl

lemma B (k : ℕ) : (a (4 * k) : ℚ) = 6 * k ^ 2 + 6 * k + 1 ∧
    (a (4 * k + 1) : ℚ) = 6 * k ^ 2 + 9 * k + 3 ∧
    (a (4 * k + 2) : ℚ) = 6 * k ^ 2 + 12 * k + 5 ∧ (a (4 * k + 3) : ℚ) = 6 * k ^ 2 + 15 * k + 9 := by
  induction k with
  | zero => norm_num [initial0, initial1, initial2, initial3]
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have e0 : (a (4 * k + 4) : ℚ) = a (4 * k + 3) + ((row (4 * k + 4)).count true : ℚ) := aS (4 * k + 3)
    have e1 : (a (4 * k + 5) : ℚ) = a (4 * k + 4) + ((row (4 * k + 5)).count true : ℚ) := aS (4 * k + 4)
    have e2 : (a (4 * k + 6) : ℚ) = a (4 * k + 5) + ((row (4 * k + 6)).count true : ℚ) := aS (4 * k + 5)
    have e3 : (a (4 * k + 7) : ℚ) = a (4 * k + 6) + ((row (4 * k + 7)).count true : ℚ) := aS (4 * k + 6)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 4 * (k + 1) = 4 * k + 4 by ring, e0, rowCount0, h3]; push_cast; ring
    · rw [show 4 * (k + 1) + 1 = 4 * k + 5 by ring, e1, rowCount1, e0, rowCount0, h3]; push_cast; ring
    · rw [show 4 * (k + 1) + 2 = 4 * k + 6 by ring, e2, rowCount2, e1, rowCount1, e0, rowCount0, h3]; push_cast; ring
    · rw [show 4 * (k + 1) + 3 = 4 * k + 7 by ring, e3, rowCount3, e2, rowCount2, e1, rowCount1, e0, rowCount0, h3]; push_cast; ring

lemma bracketQ (n : ℕ) : 8 * (a n : ℚ) < 3 * ((n : ℚ) + 2) ^ 2 ∧ 3 * ((n : ℚ) + 2) ^ 2 ≤ 8 * ((a n : ℚ) + 1) := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k : ℕ, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
    ⟨n / 4, by omega⟩
  all_goals
    obtain ⟨h0, h1, h2, h3⟩ := B k
    simp only [h0, h1, h2, h3]
    push_cast
    constructor <;> nlinarith

lemma bracket (n : ℕ) : 8 * a n < 3 * (n + 2) ^ 2 ∧ 3 * (n + 2) ^ 2 ≤ 8 * (a n + 1) := by
  exact ⟨by exact_mod_cast (bracketQ n).1, by exact_mod_cast (bracketQ n).2⟩

lemma floorJump (k : ℕ) :
    ⌊Real.sqrt (8 * ((k : ℝ)+1) / 3)⌋ ≠ ⌊Real.sqrt (8 * (k : ℝ) / 3)⌋ ↔
    ∃ m : ℕ, 8*k < 3*m^2 ∧ 3*m^2 ≤ 8*(k+1) := by
  let x := Real.sqrt (8*(k : ℝ)/3)
  let y := Real.sqrt (8*((k : ℝ)+1)/3)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2 = 8*(k : ℝ)/3 := Real.sq_sqrt (by positivity)
  have hy2 : y^2 = 8*((k : ℝ)+1)/3 := Real.sq_sqrt (by positivity)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  change ⌊y⌋ ≠ ⌊x⌋ ↔ _
  constructor
  · intro hn
    have hlt : ⌊x⌋ < ⌊y⌋ := lt_of_le_of_ne (Int.floor_mono hxy) (Ne.symm hn)
    let m := (⌊x⌋+1).toNat
    have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
    have hm : (m : ℤ) = ⌊x⌋+1 := Int.toNat_of_nonneg (by omega)
    have hl : x < (m : ℝ) := by
      have eq : (m : ℝ) = (⌊x⌋ : ℝ)+1 := by exact_mod_cast hm
      rw [eq]
      exact Int.lt_floor_add_one _
    have hr : (m : ℝ) ≤ y := by
      apply le_trans _ (Int.floor_le y)
      exact_mod_cast (show (m : ℤ) ≤ ⌊y⌋ by omega)
    have hml : 0 ≤ (m : ℝ) := by positivity
    have f := (sq_lt_sq₀ hx hml).mpr hl
    have g := (sq_le_sq₀ hml hy).mpr hr
    refine ⟨m, ?_, ?_⟩
    · exact_mod_cast (show 8*(k : ℝ) < 3*(m : ℝ)^2 by linarith)
    · exact_mod_cast (show 3*(m : ℝ)^2 ≤ 8*((k : ℝ)+1) by linarith)
  · rintro ⟨m, hl, hr⟩
    have hml : 0 ≤ (m : ℝ) := by positivity
    have hl' : 8*(k : ℝ) < 3*(m : ℝ)^2 := by exact_mod_cast hl
    have hr' : 3*(m : ℝ)^2 ≤ 8*((k : ℝ)+1) := by exact_mod_cast hr
    have hx' : x < (m : ℝ) := (sq_lt_sq₀ hx hml).mp (by linarith)
    have hy' : (m : ℝ) ≤ y := (sq_le_sq₀ hml hy).mp (by linarith)
    have u : ⌊x⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hx')
    have v : (m : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy')
    omega

lemma claim3 : ∀ k : ℕ, (∃ n : ℕ, a n = k) ↔ 0 < k ∧ ⌊Real.sqrt (8 * ((k : ℝ) + 1) / 3)⌋ ≠ ⌊Real.sqrt (8 * (k : ℝ) / 3)⌋ := by
  intro k
  rw [floorJump]
  constructor
  · rintro ⟨n, rfl⟩
    have h := bracket n
    have hn : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
    exact ⟨by omega, n+2, h⟩
  · rintro ⟨hk, m, hh1, hh2⟩
    have hm : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> omega
    have h := bracket (m-2)
    rw [Nat.sub_add_cancel hm] at h
    exact ⟨m-2, by omega⟩

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265429.main := by
  refine ⟨fun n => ?_, ?_, claim3⟩
  · obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
      ⟨n / 4, by omega⟩
    all_goals
      have e : ∀ m, (a m : ℂ) = ((a m : ℚ) : ℂ) := fun m => by norm_cast
      simp only [e, (B k).1, (B k).2.1, (B k).2.2.1, (B k).2.2.2]
      push_cast
      norm_num [pow_add, pow_mul, neg_pow, Complex.I_pow_four, Complex.I_sq, Complex.I_pow_three]
      ring_nf
  · rw [show ((1 - X) ^ 3 * (1 + X) * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - 2 * X ^ 1 + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6 by ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
      mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3, initial4, initial5]
    · obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k + 6 ∨ n = 4 * k + 7 ∨ n = 4 * k + 8 ∨ n = 4 * k + 9 :=
        ⟨(n - 6) / 4, by omega⟩
      all_goals
        obtain ⟨_, _, _, _⟩ := B k; obtain ⟨_, _, _, _⟩ := B (k + 1); obtain ⟨_, _, _, _⟩ := B (k + 2)
        simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
        push_cast at *
        ring_nf at *
        linarith
