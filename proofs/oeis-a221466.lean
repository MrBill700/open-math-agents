import OMAStatements.S_oeis_a221466
open Finset

-- Problem: A221466: Number of 0..n arrays of length 7 with each element unequal to at least one neighbor, starting with 0.
-- Upstream: formal-conjectures statements/oeis-a221466.lean:0 (declaration OMA.S_oeis_a221466.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: sum out x6, x5, ..., x1 in turn. Each sum has the form (if P and (w <> y or y <> x) then (if y = x then A else B) else 0),
-- which lemma K evaluates in one step; the constants are the values at x = y and x <> y.

namespace R06A221466

open OMA.S_oeis_a221466

theorem bnd {n x : ℕ} (h : x ∈ range (n + 1)) : x ≤ n := mem_range_succ_iff.1 h

theorem G1 (n y A B : ℕ) (hy : y ≤ n) :
    ∑ x ∈ range (n + 1), (if y = x then A else B) = A + n * B := by
  have hmem : y ∈ range (n + 1) := mem_range.mpr (by omega)
  rw [← add_sum_erase (range (n + 1)) _ hmem, if_pos (rfl : y = y)]
  have h2 : ∑ x ∈ (range (n + 1)).erase y, (if y = x then A else B) =
      ∑ _x ∈ (range (n + 1)).erase y, B :=
    sum_congr rfl (fun x hx => if_neg (fun h => ne_of_mem_erase hx h.symm))
  rw [h2, sum_const, card_erase_of_mem hmem, card_range, smul_eq_mul,
    Nat.add_sub_cancel]

theorem K (n w y : ℕ) (hy : y ≤ n) (P : Prop) [Decidable P] (A B : ℕ) :
    ∑ x ∈ range (n + 1), (if P ∧ (w ≠ y ∨ y ≠ x) then (if y = x then A else B) else 0) =
      if P then (if w = y then 0 else A) + n * B else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, if_true]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (G1 n y (if w = y then 0 else A) B hy)
    split_ifs <;> omega
  · simp [hP]

theorem a_cf (n : ℕ) : a n = n ^ 6 + 4 * n ^ 5 + 3 * n ^ 4 := by
  unfold a
  rw [card_filter]
  simp only [sum_product]
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 _ => sum_congr rfl fun x5 h5 => Eq.trans (sum_congr rfl fun x6 _ =>
      (by simp only [ok]; split_ifs <;> omega))
      (K n x4 x5 (bnd h5) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3) ∧ (x2 ≠ x3 ∨ x3 ≠ x4) ∧ (x3 ≠ x4 ∨ x4 ≠ x5)) 0 1)) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 h4 => Eq.trans (sum_congr rfl fun x5 _ => (by split_ifs <;> omega))
      (K n x3 x4 (bnd h4) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3) ∧ (x2 ≠ x3 ∨ x3 ≠ x4)) n n)) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 h3 =>
    Eq.trans (sum_congr rfl fun x4 _ => (by split_ifs <;> omega))
      (K n x2 x3 (bnd h3) (x1 ≠ 0 ∧ (x1 ≠ x2 ∨ x2 ≠ x3)) (n * n) (n + n * n))) ?_
  refine Eq.trans (sum_congr rfl fun x1 _ => sum_congr rfl fun x2 h2 =>
    Eq.trans (sum_congr rfl fun x3 _ => (by split_ifs <;> omega))
      (K n x1 x2 (bnd h2) (x1 ≠ 0) (n * (n + n * n)) (n * n + n * (n + n * n)))) ?_
  refine Eq.trans (sum_congr rfl fun x1 h1 =>
    Eq.trans (sum_congr rfl fun x2 _ => (by split_ifs <;> omega))
      (K n 0 x1 (bnd h1) (x1 ≠ 0) (n * (n * n + n * (n + n * n)))
        (n * (n + n * n) + n * (n * n + n * (n + n * n))))) ?_
  refine Eq.trans (Eq.trans (sum_congr rfl fun x1 _ => (by simp only [true_and]; split_ifs <;> omega))
    (K n 0 0 (Nat.zero_le n) True 0 ((n * (n * n + n * (n + n * n))) +
      n * (n * (n + n * n) + n * (n * n + n * (n + n * n)))))) ?_
  rw [if_pos trivial, if_pos (rfl : (0 : ℕ) = 0)]
  ring

theorem a_z (n : ℕ) : (a n : ℤ) = (n : ℤ) ^ 6 + 4 * (n : ℤ) ^ 5 + 3 * (n : ℤ) ^ 4 := by
  rw [a_cf n]
  push_cast
  ring

end R06A221466

open OMA.S_oeis_a221466 R06A221466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221466.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) only [a_z, Nat.cast_sub]
    push_cast
    ring
  · obtain ⟨A, hA⟩ : ∃ A : PowerSeries ℚ, A = PowerSeries.mk (fun n => (a n : ℚ)) :=
      ⟨_, rfl⟩
    rw [← hA]
    have cA : ∀ n, PowerSeries.coeff n A =
        (n : ℚ) ^ 6 + 4 * (n : ℚ) ^ 5 + 3 * (n : ℚ) ^ 4 := by
      intro n
      rw [hA, PowerSeries.coeff_mk]
      exact_mod_cast a_z n
    have e : A * (1 - PowerSeries.X) ^ 7 =
        A - A * PowerSeries.X ^ 1 * PowerSeries.C (7 : ℚ) +
          A * PowerSeries.X ^ 2 * PowerSeries.C (21 : ℚ) -
          A * PowerSeries.X ^ 3 * PowerSeries.C (35 : ℚ) +
          A * PowerSeries.X ^ 4 * PowerSeries.C (35 : ℚ) -
          A * PowerSeries.X ^ 5 * PowerSeries.C (21 : ℚ) +
          A * PowerSeries.X ^ 6 * PowerSeries.C (7 : ℚ) - A * PowerSeries.X ^ 7 := by
      simp only [map_ofNat]
      ring
    have e2 : (8 * PowerSeries.X * (1 + 23 * PowerSeries.X + 54 * PowerSeries.X ^ 2 +
        14 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) : PowerSeries ℚ) =
        PowerSeries.X ^ 1 * PowerSeries.C (8 : ℚ) + PowerSeries.X ^ 2 * PowerSeries.C (184 : ℚ) +
          PowerSeries.X ^ 3 * PowerSeries.C (432 : ℚ) +
          PowerSeries.X ^ 4 * PowerSeries.C (112 : ℚ) -
          PowerSeries.X ^ 5 * PowerSeries.C (16 : ℚ) := by
      simp only [map_ofNat]
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow]
    rcases Nat.lt_or_ge m 8 with hm | hm
    · interval_cases m <;> norm_num [cA]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp (disch := omega) only [if_pos, if_neg, cA, Nat.cast_sub]
      push_cast
      ring
