import OMAStatements.S_oeis_a266725

open OMA.S_oeis_a266725 PowerSeries

namespace CAOEISA266725Aux

def F (t : ℕ) (i : ℤ) : Prop :=
  ((t:ℤ) % 2 = 1 ∧ ¬ 2 * i = (t:ℤ) - 1) ∨ ((t:ℤ) % 2 = 0 ∧ (2 * i = (t:ℤ) ∨ 2 * i = (t:ℤ) - 2 ∧ 0 < (t:ℤ)))

lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 59 t i = true ↔ F t i := by
  have R : ∀ l c r : Bool, ruleOut 59 l c r = true ↔ (c = false ∨ (r = true ∧ l = false)) := by decide
  intro t
  induction t with
  | zero => intro i; simp [cell, F]
  | succ t ih =>
    intro i
    rw [cell, R]
    simp only [Bool.eq_false_iff, ne_eq, ih]
    unfold F
    omega

lemma oc (t : ℕ) (s : Finset ℕ) (h : ∀ j, (j < 2*t+1 ∧ cell 59 t ((j:ℤ)-t) = true) ↔ j ∈ s) :
    onCount 59 t = s.card := by
  have e : (Finset.range (2*t+1)).filter (fun j : ℕ => cell 59 t ((j:ℤ)-t) = true) = s := by
    ext j; rw [Finset.mem_filter, Finset.mem_range]; exact h j
  rw [onCount, ← Finset.card_filter, e]

lemma oc_o (n : ℕ) (hn : n % 2 = 1) : onCount 59 n = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  rw [oc (2*m+1) ((Finset.range (2*(2*m+1)+1)).erase (3*m+1)) (fun j => by simp only [Finset.mem_erase, Finset.mem_range, cell_iff, F]; omega), Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega), Finset.card_range]
  omega

lemma oc_e (n : ℕ) (hn : n % 2 = 0) (h0 : 0 < n) : onCount 59 n = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1, by omega⟩
  rw [oc (2*m+2) {3*m+2, 3*m+3} (fun j => by simp only [Finset.mem_insert, Finset.mem_singleton, cell_iff, F]; omega), Finset.card_pair (by omega)]

lemma oc0 : onCount 59 0 = 1 := by
  rw [oc 0 {0} (fun j => by simp only [Finset.mem_singleton, cell_iff, F]; omega), Finset.card_singleton]

lemma aS (n : ℕ) : a (n+1) = a n + (2 * ((n:ℤ)+1) + 1 - (onCount 59 (n+1) : ℤ)) := by
  unfold a; rw [Finset.sum_range_succ]; push_cast; ring

lemma a0 : a 0 = 0 := by simp [a, oc0]

lemma a1 : a 1 = 1 := by
  have o := oc_o 1 rfl
  simp [a, Finset.sum_range_succ, oc0, o]

lemma ae (m : ℕ) : a (2*m) = 2*(m:ℤ)*(m+1) ∧ a (2*m+1) = 2*(m:ℤ)*(m+1)+1 := by
  induction m with
  | zero => simp [a0, a1]
  | succ k ih =>
    have e1 := aS (2*k+1)
    have e2 := aS (2*k+1+1)
    rw [oc_e (2*k+1+1) (by omega) (by omega)] at e1
    rw [oc_o (2*k+1+1+1) (by omega)] at e2
    rw [show 2*(k+1) = 2*k+1+1 by ring]
    push_cast at e1 e2 ⊢
    constructor
    · linear_combination e1 + ih.2
    · linear_combination e2 + e1 + ih.2

lemma hc (n : ℕ) : (a n : ℚ) = (2 * (n:ℚ) * ((n:ℚ) + (-1:ℚ)^n + 1) - (-1:ℚ)^n + 1) / 4 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := congrArg (Int.cast : ℤ → ℚ) (ae m).1
    push_cast at h
    rw [h, pow_mul]; push_cast; norm_num; ring
  · have h := congrArg (Int.cast : ℤ → ℚ) (ae m).2
    push_cast at h
    rw [h, pow_succ, pow_mul]; push_cast; norm_num; ring

lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end CAOEISA266725Aux
open CAOEISA266725Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a266725.main := by
  refine ⟨hc, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [hc]
    rw [show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega, show k+5-3 = k+2 by omega, show k+5-4 = k+1 by omega, show k+5-5 = k by omega]
    push_cast; ring
  · have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 : PowerSeries ℚ) = C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-2) * X ^ 2 + C 2 * X ^ 3 + C 1 * X ^ 4 + C (-1) * X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (X * (1 + 3 * X - X ^ 2 + X ^ 3) : PowerSeries ℚ) = C 1 * X ^ 1 + C 3 * X ^ 2 + C (-1) * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [hc]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [if_pos (show 0 ≤ m+6 by omega), if_pos (show 1 ≤ m+6 by omega), if_pos (show 2 ≤ m+6 by omega), if_pos (show 3 ≤ m+6 by omega), if_pos (show 4 ≤ m+6 by omega), if_pos (show 5 ≤ m+6 by omega)]
      rw [if_neg (show ¬ (m+6 = 1) by omega), if_neg (show ¬ (m+6 = 2) by omega), if_neg (show ¬ (m+6 = 3) by omega), if_neg (show ¬ (m+6 = 4) by omega)]
      simp only [hc, show m+6-0 = m+6 by omega, show m+6-1 = m+5 by omega, show m+6-2 = m+4 by omega, show m+6-3 = m+3 by omega, show m+6-4 = m+2 by omega, show m+6-5 = m+1 by omega]
      push_cast; ring
