import OMAStatements.S_oeis_a266613

open OMA.S_oeis_a266613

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

lemma cen (n m : ℕ) (x : Bool) (t : List Bool) (h : row n = List.replicate m x ++ t) (hn : n < m) :
    center n = x.toNat := by
  unfold center
  rw [h, List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_replicate, hn]

lemma cen_all (n : ℕ) (hn : 4 ≤ n) : center n = n % 2 := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 4 ∧ n = 4 * k + j := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨c0, c1, c2, c3⟩ := cyc k
  interval_cases j
  · rw [cen _ (8 * k) false [true] (by simpa using c0) (by omega)]; simp only [Bool.toNat_false]; omega
  · rw [cen _ (8 * k) true [false, false, false] (by simpa using c1) (by omega)]; simp only [Bool.toNat_true]; omega
  · rw [cen _ (8 * k) false [false, false, true, false, true] (by simpa using c2) (by omega)]; simp only [Bool.toNat_false]; omega
  · rw [cen _ (8 * k) true [true, true, false, false, true, false, false] (by simpa using c3) (by omega)]; simp only [Bool.toNat_true]; omega

lemma arec (m : ℕ) (hm : 3 ≤ m) : a (m + 1) = 2 * a m + (m + 1) % 2 := by
  rw [a, cen_all (m + 1) (by omega)]

lemma inv1 (n : ℕ) (hn : 3 ≤ n) : 24 * a n + 16 = 31 * 2 ^ n + 8 * (n % 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [arec m hm, pow_succ]; omega

lemma claim1 : ∀ n : ℕ, 2 < n → (a n : ℚ) = (31 * 2 ^ n - 4 * ((-1) ^ n + 3)) / 24 := by
  intro n hn
  have h : (24 * a n + 16 : ℚ) = 31 * 2 ^ n + 8 * ((n % 2 : ℕ) : ℚ) := by exact_mod_cast inv1 n (by omega)
  rcases Nat.even_or_odd n with e | o
  · rw [Nat.even_iff.mp e] at h; rw [e.neg_one_pow]; push_cast at h; linarith
  · rw [Nat.odd_iff.mp o] at h; rw [o.neg_one_pow]; push_cast at h; linarith

lemma claim2 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - 2 * (a (n - 3) : ℤ) := by
  intro n hn
  have h1 := arec (n - 1) (by omega)
  have h2 := arec (n - 3) (by omega)
  rw [show n - 1 + 1 = n by omega] at h1
  rw [show n - 3 + 1 = n - 2 by omega] at h2
  omega

lemma initial0 : a 0 = 1 := by rfl
lemma initial1 : a 1 = 2 := by rfl
lemma initial2 : a 2 = 5 := by rfl
lemma initial3 : a 3 = 10 := by rfl
lemma initial4 : a 4 = 20 := by rfl
lemma initial5 : a 5 = 41 := by rfl
lemma claim3Tail : ∀ n : ℕ, 5 < n → (a n : ℚ) = -(2 * (a (n - 3) : ℚ) + -1 * (a (n - 2) : ℚ) + -2 * (a (n - 1) : ℚ)) := by
  intro n hn
  have h := congrArg (Int.cast : ℤ → ℚ) (claim2 n hn)
  push_cast at h
  linarith

open PowerSeries in
lemma claim3 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X)) = 1 - X ^ 4 + X ^ 5 := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  have hd : s * ((1 - X) * (1 + X) * (1 - 2 * X)) = PowerSeries.C (1 : ℚ) * (s * X ^ 0) + PowerSeries.C (-2 : ℚ) * (s * X ^ 1) + PowerSeries.C (-1 : ℚ) * (s * X ^ 2) + PowerSeries.C (2 : ℚ) * (s * X ^ 3) := by norm_num [map_ofNat] <;> ring
  have hn : 1 - X ^ 4 + X ^ 5 = PowerSeries.C (1 : ℚ) * (X ^ 0 : PowerSeries ℚ) + PowerSeries.C (-1 : ℚ) * (X ^ 4 : PowerSeries ℚ) + PowerSeries.C (1 : ℚ) * (X ^ 5 : PowerSeries ℚ) := by norm_num [map_ofNat] <;> ring
  rw [hd, hn]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_X_pow, coeff_mul_X_pow', s, coeff_mk]
  by_cases h : n ≤ 5
  · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3, initial4, initial5]
  · have hr := claim3Tail n (by omega)
    simp only [if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 1 ≤ n by omega), if_pos (show 0 ≤ n by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 5 by omega), Nat.sub_zero]
    linarith


lemma alternatingPair (k : ℕ) :
    3*(a000975 (2*k) : ℚ) = 2*4^k-2 ∧
    3*(a000975 (2*k+1) : ℚ) = 4*4^k-1 := by
  induction k with
  | zero => norm_num [a000975]
  | succ k ih =>
    have h₀ : a000975 (2*(k+1)) = 2*a000975 (2*k+1) := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega, a000975]
      omega
    have h₁ : a000975 (2*(k+1)+1) = 2*a000975 (2*(k+1))+1 := by
      rw [a000975]
      omega
    rw [h₁, h₀, pow_succ]
    push_cast
    constructor <;> linarith [ih.2]

lemma claim4 : ∀ n : ℕ, 2 < n → (a n : ℚ) = (a000975 n : ℚ) + 20 * (2 : ℚ) ^ ((n : ℤ) - 5) := by
  intro n hn
  rw [claim1 n hn, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2*k ∨ n = 2*k+1 := by
    exact ⟨n/2, by omega⟩
  · subst n
    norm_num [pow_add, pow_mul]
    linarith [(alternatingPair k).1]
  · subst n
    norm_num [pow_add, pow_mul]
    linarith [(alternatingPair k).2]

theorem OMA.solution : type_of% @OMA.S_oeis_a266613.main := by
  exact ⟨claim1, claim2, claim3, claim4⟩
