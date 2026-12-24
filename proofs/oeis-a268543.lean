import OMAStatements.S_oeis_a268543
import Mathlib

open Nat Finset

namespace OMA.S_oeis_a268543

def B (n k : ℕ) : ℚ := (n.choose k : ℚ)

lemma D (N k M : ℕ) (h : M = N + 1) : B N k = B M k * ((M : ℚ) - k) / M := by
  subst h
  simp only [B]
  rcases lt_or_ge (N + 1) k with hk | hk
  · simp [choose_eq_zero_of_lt hk, choose_eq_zero_of_lt (show N < k by omega)]
  · have h1 := congrArg (Nat.cast : ℕ → ℚ) (choose_mul_succ_eq N k)
    push_cast [Nat.cast_sub hk] at h1 ⊢
    rw [eq_div_iff (by positivity)]
    linarith

lemma R (N k : ℕ) : B N (k + 1) = B N k * ((N : ℚ) - k) / ((k : ℚ) + 1) := by
  simp only [B]
  rcases lt_or_ge N k with hk | hk
  · simp [choose_eq_zero_of_lt hk, choose_eq_zero_of_lt (show N < k + 1 by omega)]
  · have h1 := congrArg (Nat.cast : ℕ → ℚ) (choose_succ_right_eq N k)
    push_cast [Nat.cast_sub hk] at h1 ⊢
    rw [eq_div_iff (by positivity)]
    linarith

lemma U (N k M : ℕ) (h : M = N + 1) : B M (k + 1) = B N k * (M : ℚ) / ((k : ℚ) + 1) := by
  subst h
  simp only [B]
  have h1 := congrArg (Nat.cast : ℕ → ℚ) (add_one_mul_choose_eq N k)
  push_cast at h1 ⊢
  rw [eq_div_iff (by positivity)]
  linarith

def c0 (m : ℚ) : ℚ := -4 * (m + 1) * (2 * m + 1) ^ 2 * (17 * m + 28)
def c1 (m : ℚ) : ℚ := 2 * (2 * m + 1) * (1207 * m ^ 3 + 4402 * m ^ 2 + 5021 * m + 1730)
def c2 (m : ℚ) : ℚ := -8 * (2 * m + 1) * (2 * m + 3) * (m + 2) * (17 * m + 11)
def PP (m k : ℚ) : ℚ := 17 * k ^ 2 * m ^ 2 + 45 * k ^ 2 * m + 22 * k ^ 2 + 731 * k * m ^ 3 + 2700 * k * m ^ 2
  + 3103 * k * m + 1074 * k + 2006 * m ^ 4 + 8523 * m ^ 3 + 12737 * m ^ 2 + 7878 * m + 1724

noncomputable def G (m k : ℕ) : ℚ :=
  (k : ℚ) ^ 2 * PP m k * B (m + 2) k * B (2 * m + k) k / (((m : ℚ) + 1) * ((m : ℚ) + 2))

lemma term (m k : ℕ) :
    c0 m * (B m k * B (2 * m + k) k) + c1 m * (B (m + 1) k * B (2 * (m + 1) + k) k)
    + c2 m * (B (m + 2) k * B (2 * (m + 2) + k) k) = G m (k + 1) - G m k := by
  simp only [G]
  rw [D m k (m + 1) rfl, D (m + 1) k (m + 2) rfl, R (m + 2) k, U (2 * m + k) k (2 * m + (k + 1)) (by ring),
    D (2 * m + k) k (2 * m + k + 1) rfl, D (2 * m + k + 1) k (2 * (m + 1) + k) (by ring),
    D (2 * (m + 1) + k) k (2 * m + k + 3) (by ring), D (2 * m + k + 3) k (2 * (m + 2) + k) (by ring)]
  unfold c0 c1 c2 PP
  push_cast
  field_simp
  ring

def SS (n N : ℕ) : ℚ := ∑ k ∈ range N, B n k * B (2 * n + k) k

lemma a_eq (n N : ℕ) (h : n + 1 ≤ N) : (a n : ℚ) = (centralBinom n : ℚ) * SS n N := by
  have hs : ∑ k ∈ range N, B n k * B (2 * n + k) k = ∑ k ∈ range (n + 1), B n k * B (2 * n + k) k :=
    (sum_subset (range_subset_range.mpr h) fun k _ hk => by
      have : n < k := by simpa using hk
      simp [B, choose_eq_zero_of_lt this]).symm
  rw [SS, hs]
  simp [a, B, centralBinom_eq_two_mul_choose]

lemma rec_sum (m : ℕ) : c0 m * SS m (m + 3) + c1 m * SS (m + 1) (m + 3) + c2 m * SS (m + 2) (m + 3) = 0 := by
  simp only [SS, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl fun k _ => term m k, sum_range_sub (G m)]
  simp [G, B]

end OMA.S_oeis_a268543

open OMA.S_oeis_a268543

theorem OMA.solution : type_of% @OMA.S_oeis_a268543.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hrec := rec_sum m
  unfold c0 c1 c2 at hrec
  have h1 : ((m : ℚ) + 1) * centralBinom (m + 1) = 2 * (2 * m + 1) * centralBinom m := by
    exact_mod_cast succ_mul_centralBinom_succ m
  have h2 : ((m : ℚ) + 2) * centralBinom (m + 2) = 2 * (2 * m + 3) * centralBinom (m + 1) := by
    exact_mod_cast succ_mul_centralBinom_succ (m + 1)
  rw [a_eq (m + 2) (m + 3) (by omega), a_eq (m + 1) (m + 3) (by omega), a_eq m (m + 3) (by omega)]
  refine mul_right_cancel₀ (show ((m : ℚ) + 1) * ((m : ℚ) + 2) ≠ 0 by positivity) ?_
  linear_combination ((m : ℚ) + 1) * (2 * ((m : ℚ) + 2) ^ 2 * (17 * ((m : ℚ) + 2) - 23)) * SS (m + 2) (m + 3) * h2
    + (2 * (2 * (m : ℚ) + 3) * (2 * ((m : ℚ) + 2) ^ 2 * (17 * ((m : ℚ) + 2) - 23)) * SS (m + 2) (m + 3)
      + ((m : ℚ) + 2) * (-1207 * ((m : ℚ) + 2) ^ 3 + 2840 * ((m : ℚ) + 2) ^ 2 - 1897 * ((m : ℚ) + 2) + 360) * SS (m + 1) (m + 3)) * h1
    + (-(centralBinom m : ℚ) * ((m : ℚ) + 2)) * hrec
