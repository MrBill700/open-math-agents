import OMAStatements.S_oeis_a268542

namespace OMA.P268542

open OMA.S_oeis_a268542

lemma L1 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B) :
    (Nat.choose A' B' : ℚ) * (A' - B') = A' * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  by_cases h : B ≤ A + 1
  · have h1 := Nat.choose_mul_succ_eq A B
    have q : (Nat.choose A B : ℚ) * (A + 1)
        = (Nat.choose (A + 1) B : ℚ) * (((A + 1 - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination -q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L2 (A B A' B' : ℕ) (hA : A' = A) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * B' = (Nat.choose A B : ℚ) * (A - B) := by
  rw [hA, hB]
  by_cases h : B ≤ A
  · have h1 := Nat.choose_succ_right_eq A B
    have q : (Nat.choose A (B + 1) : ℚ) * (B + 1)
        = (Nat.choose A B : ℚ) * (((A - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L3 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * B' = A' * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  have h1 := Nat.add_one_mul_choose_eq A B
  have q : (A + 1) * (Nat.choose A B : ℚ)
      = (Nat.choose (A + 1) (B + 1) : ℚ) * (B + 1) := by exact_mod_cast h1
  push_cast at q ⊢
  linear_combination -q

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  (Nat.choose (N) (k) : ℚ) * (Nat.choose (N + k) (k) : ℚ) * (Nat.choose (2 * k) (N) : ℚ)

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  (-2 * k * (1212 + (-1770 * k) + (63 * (m : ℚ) ^ 4) + (78 * (k : ℚ) ^ 3) + (554 * (m : ℚ) ^ 3) + (1608 * (k : ℚ) ^ 2) + (1775 * (m : ℚ) ^ 2) + (2444 * m) + (-3213 * k * m) + (-2064 * k * (m : ℚ) ^ 2) + (-582 * k * (m : ℚ) ^ 3) + (-63 * k * (m : ℚ) ^ 4) + (21 * (k : ℚ) ^ 3 * (m : ℚ) ^ 2) + (89 * m * (k : ℚ) ^ 3) + (210 * (k : ℚ) ^ 2 * (m : ℚ) ^ 3) + (1310 * (k : ℚ) ^ 2 * (m : ℚ) ^ 2) + (2600 * m * (k : ℚ) ^ 2))) / ((1 + k + m) * (2 + k + m) * (3 + k + m))
    * ((Nat.choose (m + 3) (k) : ℚ) * (Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (2 * k) (m + 2) : ℚ))

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    (-3 * (2 + (3 * m)) * (4 + (3 * m)) * (47 + (21 * m))) * T (m) k + (-6126 + (-11283 * m) + (-6710 * (m : ℚ) ^ 2) + (-1281 * (m : ℚ) ^ 3)) * T (m + 1) k + (-32 * (18 + (7 * m)) * (9 + (3 * (m : ℚ) ^ 2) + (11 * m))) * T (m + 2) k + (2 * (3 + m) ^ 2 * (26 + (21 * m))) * T (m + 3) k
      = G m (k + 1) - G m k := by
  have he1 := L1 (m + 2) (k) (m + 3) (k) rfl rfl
  push_cast at he1
  have me1 : (Nat.choose (m + 2) (k) : ℚ) * (3 + m) = (3 + m + (-1 * k)) * (Nat.choose (m + 3) (k) : ℚ) := by
    linear_combination -he1
  have e1 : (Nat.choose (m + 2) (k) : ℚ) = (3 + m + (-1 * k)) * (Nat.choose (m + 3) (k) : ℚ) / (3 + m) := eq_div_of_mul_eq (by positivity) me1
  have he2 := L1 (m + 1) (k) (m + 2) (k) rfl rfl
  push_cast at he2
  have me2 : (Nat.choose (m + 1) (k) : ℚ) * ((2 + m) * (3 + m)) = ((-3 + k + (-1 * m)) * (-2 + k + (-1 * m))) * (Nat.choose (m + 3) (k) : ℚ) := by
    linear_combination ((-3 + (-1 * m))) * he2 + ((2 + m + (-1 * k))) * me1
  have e2 : (Nat.choose (m + 1) (k) : ℚ) = ((-3 + k + (-1 * m)) * (-2 + k + (-1 * m))) * (Nat.choose (m + 3) (k) : ℚ) / ((2 + m) * (3 + m)) := eq_div_of_mul_eq (by positivity) me2
  have he3 := L1 (m) (k) (m + 1) (k) rfl rfl
  push_cast at he3
  have e3 : (Nat.choose (m) (k) : ℚ) = (-1 * (-1 + k + (-1 * m)) * (-3 + k + (-1 * m)) * (-2 + k + (-1 * m))) * (Nat.choose (m + 3) (k) : ℚ) / ((1 + m) * (2 + m) * (3 + m)) := eq_div_of_mul_eq (by positivity) (by linear_combination ((-1 * (2 + m) * (3 + m))) * he3 + ((1 + m + (-1 * k))) * me2)
  have he4 := L2 (m + 3) (k) (m + 3) (k + 1) rfl rfl
  push_cast at he4
  have e4 : (Nat.choose (m + 3) (k + 1) : ℚ) = (3 + m + (-1 * k)) * (Nat.choose (m + 3) (k) : ℚ) / (1 + k) := eq_div_of_mul_eq (by positivity) (by linear_combination he4)
  have he5 := L1 ((m + 2) + k) (k) (m + k + 3) (k) (by ring) (by ring)
  push_cast at he5
  have me5 : (Nat.choose ((m + 2) + k) (k) : ℚ) * (3 + k + m) = (3 + m) * (Nat.choose (m + k + 3) (k) : ℚ) := by
    linear_combination -he5
  have e5 : (Nat.choose ((m + 2) + k) (k) : ℚ) = (3 + m) * (Nat.choose (m + k + 3) (k) : ℚ) / (3 + k + m) := eq_div_of_mul_eq (by positivity) me5
  have he6 := L1 ((m + 1) + k) (k) ((m + 2) + k) (k) (by ring) (by ring)
  push_cast at he6
  have me6 : (Nat.choose ((m + 1) + k) (k) : ℚ) * ((2 + k + m) * (3 + k + m)) = ((2 + m) * (3 + m)) * (Nat.choose (m + k + 3) (k) : ℚ) := by
    linear_combination ((-3 + (-1 * k) + (-1 * m))) * he6 + ((2 + m)) * me5
  have e6 : (Nat.choose ((m + 1) + k) (k) : ℚ) = ((2 + m) * (3 + m)) * (Nat.choose (m + k + 3) (k) : ℚ) / ((2 + k + m) * (3 + k + m)) := eq_div_of_mul_eq (by positivity) me6
  have he7 := L1 (m + k) (k) ((m + 1) + k) (k) (by ring) (by ring)
  push_cast at he7
  have e7 : (Nat.choose (m + k) (k) : ℚ) = ((1 + m) * (2 + m) * (3 + m)) * (Nat.choose (m + k + 3) (k) : ℚ) / ((1 + k + m) * (2 + k + m) * (3 + k + m)) := eq_div_of_mul_eq (by positivity) (by linear_combination ((-1 * (2 + k + m) * (3 + k + m))) * he7 + ((1 + m)) * me6)
  have he8 := L3 (m + k + 3) (k) (m + (k + 1) + 3) (k + 1) rfl rfl
  push_cast at he8
  have e8 : (Nat.choose (m + (k + 1) + 3) (k + 1) : ℚ) = (4 + k + m) * (Nat.choose (m + k + 3) (k) : ℚ) / (1 + k) := eq_div_of_mul_eq (by positivity) (by linear_combination he8)
  have e9 : (Nat.choose ((m + 3) + k) (k) : ℚ) = (Nat.choose (m + k + 3) (k) : ℚ) := by
    rw [show (m + 3) + k = m + k + 3 from by ring]
  have he10 := L3 (2 * k + 1) (m + 1) (2 * (k + 1)) (m + 2) (by ring) (by ring)
  push_cast at he10
  have me10 : (Nat.choose (2 * k + 1) (m + 1) : ℚ) * (2 * (1 + k)) = (2 + m) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) := by
    linear_combination -he10
  have me10c : (Nat.choose (2 * k + 1) (m + 1) : ℚ) * (2 + (2 * k)) = (2 + m) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) := by
    have hx : (2 * (1 + k) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hx
    linear_combination ((2 + (2 * k))) * me10
  have he11 := L3 (2 * k) (m) (2 * k + 1) (m + 1) (by ring) (by ring)
  push_cast at he11
  have e11 : (Nat.choose (2 * k) (m) : ℚ) = ((1 + m) * (2 + m)) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) / (2 * (1 + k) * (1 + (2 * k))) := eq_div_of_mul_eq (by positivity) (by linear_combination ((-2 + (-2 * k))) * he11 + ((1 + m)) * me10c)
  have he12 := L1 (2 * k + 1) (m + 2) (2 * (k + 1)) (m + 2) (by ring) (by ring)
  push_cast at he12
  have me12 : (Nat.choose (2 * k + 1) (m + 2) : ℚ) * (2 * (1 + k)) = ((-1 * m) + (2 * k)) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) := by
    linear_combination -he12
  have me12c : (Nat.choose (2 * k + 1) (m + 2) : ℚ) * (2 + (2 * k)) = ((-1 * m) + (2 * k)) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) := by
    have hx : (2 * (1 + k) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hx
    linear_combination ((2 + (2 * k))) * me12
  have he13 := L3 (2 * k) (m + 1) (2 * k + 1) (m + 2) (by ring) (by ring)
  push_cast at he13
  have e13 : (Nat.choose (2 * k) (m + 1) : ℚ) = ((2 + m) * ((-1 * m) + (2 * k))) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) / (2 * (1 + k) * (1 + (2 * k))) := eq_div_of_mul_eq (by positivity) (by linear_combination ((-2 + (-2 * k))) * he13 + ((2 + m)) * me12c)
  have he14 := L1 (2 * k) (m + 2) (2 * k + 1) (m + 2) (by ring) (by ring)
  push_cast at he14
  have me14 : (Nat.choose (2 * k) (m + 2) : ℚ) * (2 * (1 + k) * (1 + (2 * k))) = (((-1 * m) + (2 * k)) * (-1 + (-1 * m) + (2 * k))) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) := by
    linear_combination ((-2 + (-2 * k))) * he14 + ((-1 + (-1 * m) + (2 * k))) * me12c
  have e14 : (Nat.choose (2 * k) (m + 2) : ℚ) = (((-1 * m) + (2 * k)) * (-1 + (-1 * m) + (2 * k))) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) / (2 * (1 + k) * (1 + (2 * k))) := eq_div_of_mul_eq (by positivity) me14
  have he15 := L2 (2 * k) (m + 2) (2 * k) (m + 3) (by ring) (by ring)
  push_cast at he15
  have e15 : (Nat.choose (2 * k) (m + 3) : ℚ) = (((-1 * m) + (2 * k)) * (-1 + (-1 * m) + (2 * k)) * (-2 + (-1 * m) + (2 * k))) * (Nat.choose (2 * (k + 1)) (m + 2) : ℚ) / (2 * (1 + k) * (1 + (2 * k)) * (3 + m)) := eq_div_of_mul_eq (by positivity) (by linear_combination ((2 * (1 + k) * (1 + (2 * k)))) * he15 + ((-2 + (-1 * m) + (2 * k))) * me14)

  simp only [T, G, e1, e2, e3, e4, e5, e6, e7, e8, e9, e11, e13, e14, e15]
  push_cast
  field

lemma aq (N : ℕ) : ((a (N) : ℤ) : ℚ) = ∑ k ∈ Finset.range (N + 1), T N k := by
  unfold a
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, T]

lemma Tz (N k : ℕ) (h : N < k) : T N k = 0 := by
  have z : Nat.choose (N) (k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aqe (N M : ℕ) (h : N + 1 ≤ M) : ((a (N) : ℤ) : ℚ) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  unfold G
  simp

lemma Gtop (m : ℕ) : G m (m + 3 + 1) = 0 := by
  have z : Nat.choose (m + 3) (m + 3 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp

lemma recQ (m : ℕ) :
    (-3 * (2 + (3 * m)) * (4 + (3 * m)) * (47 + (21 * m))) * ((a (m) : ℤ) : ℚ) + (-6126 + (-11283 * m) + (-6710 * (m : ℚ) ^ 2) + (-1281 * (m : ℚ) ^ 3)) * ((a (m + 1) : ℤ) : ℚ) + (-32 * (18 + (7 * m)) * (9 + (3 * (m : ℚ) ^ 2) + (11 * m))) * ((a (m + 2) : ℤ) : ℚ) + (2 * (3 + m) ^ 2 * (26 + (21 * m))) * ((a (m + 3) : ℤ) : ℚ) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 3 + 1) = Finset.range (m + 3 + 1))
    (fun k _ => pt m k)
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 3 + 1) (by omega), aqe (m + 1) (m + 3 + 1) (by omega), aqe (m + 2) (m + 3 + 1) (by omega), aqe (m + 3) (m + 3 + 1) (by omega)]
  linear_combination h

end R1

end OMA.P268542

open OMA.S_oeis_a268542 OMA.P268542 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268542.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  have e3 : m + 3 - 3 = m := by omega
  rw [e1, e2, e3]
  have r := R1.recQ m
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination r
