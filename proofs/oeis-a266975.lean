import OMAStatements.S_oeis_a266975

open OMA.S_oeis_a266975

namespace RowProof

lemma upd : ∀ l c r : Bool, update l c r = ((!l && (c || r)) || (l && c && !r)) := by decide

def advance (s : Bool × List Bool) : Bool × List Bool :=
  (update s.1 s.1 s.1, sweep s.1 s.1 (s.2 ++ [s.1, s.1]))

lemma row_next (n : ℕ) : row (n + 1) = advance (row n) := rfl

def blocks (w : List Bool) : ℕ -> List Bool -> List Bool
  | 0, t => t
  | k + 1, t => w ++ blocks w k t

lemma blocks_append (w : List Bool) (k : ℕ) (t s : List Bool) :
    blocks w k t ++ s = blocks w k (t ++ s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, List.append_assoc, ih]

lemma sweep_blocks (u v : List Bool) (l c : Bool)
    (h : ∀ t, sweep l c (u ++ t) = v ++ sweep l c t) (k : ℕ) (t : List Bool) :
    sweep l c (blocks u k t) = blocks v k (sweep l c t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, h, ih]

lemma blocks_rotate (b : Bool) (w : List Bool) (k : ℕ) (t : List Bool) :
    blocks (b :: w) k (b :: t) = b :: blocks (w ++ [b]) k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, ih, List.cons_append, List.append_assoc, List.nil_append]

lemma sweepBlock0 (k : ℕ) (t : List Bool) :
    sweep false false (blocks [false, false] k t) =
      blocks [false, false] k (sweep false false t) :=
  sweep_blocks _ _ _ _ (fun _ => rfl) k t

lemma sweepBlock1 (k : ℕ) (t : List Bool) :
    sweep false true (blocks [false, true] k t) =
      blocks [true, false] k (sweep false true t) :=
  sweep_blocks _ _ _ _ (fun _ => rfl) k t

lemma sweepBlock2 (k : ℕ) (t : List Bool) :
    sweep true false (blocks [true, false] k t) =
      blocks [false, true] k (sweep true false t) :=
  sweep_blocks _ _ _ _ (fun _ => rfl) k t

lemma rotateBlock0 (k : ℕ) (t : List Bool) :
    blocks [false, false] k (false :: t) = false :: blocks [false, false] k t :=
  blocks_rotate _ [false] k t

lemma rotateBlock1 (k : ℕ) (t : List Bool) :
    blocks [false, true] k (false :: t) = false :: blocks [true, false] k t :=
  blocks_rotate _ [true] k t

lemma rotateBlock2 (k : ℕ) (t : List Bool) :
    blocks [true, false] k (true :: t) = true :: blocks [false, true] k t :=
  blocks_rotate _ [false] k t

def phase0 (k : ℕ) : Bool × List Bool :=
  (false, true :: true :: false :: true :: false :: (blocks [true, false] k (false :: false :: (blocks [false, false] k ([])))))

def phase1 (k : ℕ) : Bool × List Bool :=
  (false, true :: true :: true :: false :: true :: (blocks [false, true] k (false :: false :: (blocks [false, false] k (false :: false :: [])))))

lemma step (k : ℕ) : advance (phase0 k) = phase1 k ∧ advance (phase1 k) = phase0 (k + 1) := by
  constructor <;> simp [advance, phase0, phase1, upd, sweep, blocks_append, sweepBlock0, sweepBlock1, sweepBlock2] <;> simp [blocks, rotateBlock0, rotateBlock1, rotateBlock2]

lemma row_phases (k : ℕ) : row (2 * k + 3) = phase0 k ∧ row (2 * k + 4) = phase1 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * (k + 1) + 3) = phase0 (k + 1) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by omega, row_next, ih.2, (step k).2]
    exact ⟨h0, by rw [show 2 * (k + 1) + 4 = (2 * (k + 1) + 3) + 1 by omega, row_next, h0, (step (k + 1)).1]⟩

def readBits (acc : ℚ) (w : List Bool) : ℚ :=
  w.foldl (fun z d => 10 * z + d.toNat) acc

lemma readCons (acc : ℚ) (d : Bool) (t : List Bool) :
    readBits acc (d :: t) = readBits (10 * acc + d.toNat) t := rfl

lemma readNil (acc : ℚ) : readBits acc [] = acc := rfl

lemma readDigits (w : List Bool) :
    ((Nat.ofDigits 10 (w.map Bool.toNat).reverse : ℕ) : ℚ) = readBits 0 w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton s d ih =>
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]
    simp [readBits, List.foldl_append]
    <;> ring

lemma readBlock (p q : Bool) (k : ℕ) (acc : ℚ) (t : List Bool) :
    readBits acc (blocks [p, q] k t) =
      readBits (acc * ((10 : ℚ) ^ k) ^ 2 + ((10 * p.toNat + q.toNat : ℚ) / 99) * (((10 : ℚ) ^ k) ^ 2 - 1)) t := by
  induction k generalizing acc with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks, List.cons_append, List.nil_append, readCons, ih, pow_succ]
    congr 1
    ring

lemma rowValue0 (k : ℕ) : (a (2 * k + 3) : ℚ) = (-1000 / 99 : ℚ) * ((10 : ℚ) ^ k) ^ 2 + (109000000 / 99 : ℚ) * ((10 : ℚ) ^ k) ^ 4 := by
  rw [a, (row_phases k).1, readDigits]
  simp only [phase0, readBlock, readCons, readNil]
  norm_num [Bool.toNat] <;> ring

lemma rowValue1 (k : ℕ) : (a (2 * k + 4) : ℚ) = (-10000 / 99 : ℚ) * ((10 : ℚ) ^ k) ^ 2 + (10990000000 / 99 : ℚ) * ((10 : ℚ) ^ k) ^ 4 := by
  rw [a, (row_phases k).2, readDigits]
  simp only [phase1, readBlock, readCons, readNil]
  norm_num [Bool.toNat] <;> ring

lemma hz (j : ℕ) : (2 : ℚ) ^ (((j + 1 : ℕ) : ℤ) - 2) * 5 ^ j = 10 ^ j / 2 := by
  rw [show ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one, show (10 : ℚ) = 2 * 5 by norm_num, mul_pow]
  ring

lemma L (j : ℕ) : 198 * (a (j + 1) : ℚ) = 10 ^ j * (9 * (-10) ^ (j + 1) + 2189 * 10 ^ (j + 1) - 20) := by
  by_cases small : j < 2
  · interval_cases j <;> norm_num [show a 1 = 110 by rfl, show a 2 = 11100 by rfl]
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 2 ∨ j = 2 * k + 3 := ⟨(j - 2) / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring, rowValue0, Odd.neg_pow (show Odd (2 * k + 3) from ⟨k + 1, by ring⟩)]
    ring
  · rw [show 2 * k + 3 + 1 = 2 * k + 4 by ring, rowValue1, Even.neg_pow (show Even (2 * k + 4) from ⟨k + 2, by ring⟩)]
    ring

lemma claim0 : ∀ n : ℕ, 0 < n → (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 2) * (5 : ℚ) ^ (n - 1) * (9 * (-10 : ℚ) ^ n + 2189 * (10 : ℚ) ^ n - 20) / 99 := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, hz j]
  linear_combination (1 / 198 : ℚ) * L j

lemma claim1 : ∀ n : ℕ, 3 < n → (a n : ℚ) = 10 * (a (n - 1) : ℚ) + 10000 * (a (n - 2) : ℚ) - 100000 * (a (n - 3) : ℚ) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  have h1 : 198 * (a (j + 4) : ℚ) = 10 ^ (j + 3) * (9 * (-10) ^ (j + 4) + 2189 * 10 ^ (j + 4) - 20) := L (j + 3)
  have h2 : 198 * (a (j + 3) : ℚ) = 10 ^ (j + 2) * (9 * (-10) ^ (j + 3) + 2189 * 10 ^ (j + 3) - 20) := L (j + 2)
  have h3 : 198 * (a (j + 2) : ℚ) = 10 ^ (j + 1) * (9 * (-10) ^ (j + 2) + 2189 * 10 ^ (j + 2) - 20) := L (j + 1)
  rw [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega]
  linear_combination (1 / 198 : ℚ) * (h1 - 10 * h2 - 10000 * h3 + 100000 * L j)

lemma convolution : ∀ n : ℕ, (1) * (if 0 ≤ n then (a (n - 0) : ℚ) else 0) + (-10) * (if 1 ≤ n then (a (n - 1) : ℚ) else 0) + (-10000) * (if 2 ≤ n then (a (n - 2) : ℚ) else 0) + (100000) * (if 3 ≤ n then (a (n - 3) : ℚ) else 0) =
      (1) * (if n = 0 then (1 : ℚ) else 0) + (100) * (if n = 1 then (1 : ℚ) else 0) + (-10000) * (if n = 3 then (1 : ℚ) else 0) := by
  intro n
  by_cases small : n < 6
  · interval_cases n <;> norm_num [show a 0 = 1 by rfl, show a 1 = 110 by rfl, show a 2 = 11100 by rfl, show a 3 = 1101000 by rfl, show a 4 = 111010000 by rfl, show a 5 = 11010100000 by rfl] at *
  rw [if_pos (by omega : 0 ≤ n), if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n),
    if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 3), Nat.sub_zero]
  linarith [claim1 n (by omega)]

open PowerSeries

lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
      1 + 100 * X - 10000 * X ^ 3 := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  calc
    _ = C (1 : ℚ) * (s * X ^ 0) + C (-10 : ℚ) * (s * X ^ 1) + C (-10000 : ℚ) * (s * X ^ 2) + C (100000 : ℚ) * (s * X ^ 3) := by simp only [map_neg, map_one, map_ofNat] <;> ring
    _ = C (1 : ℚ) * (X ^ 0) + C (100 : ℚ) * (X ^ 1) + C (-10000 : ℚ) * (X ^ 3) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, coeff_C_mul]
      simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
      exact convolution n
    _ = _ := by simp only [map_neg, map_one, map_ofNat] <;> ring

end RowProof

open RowProof

theorem OMA.solution : type_of% @OMA.S_oeis_a266975.main :=
  ⟨claim0, claim1, generating_function⟩
