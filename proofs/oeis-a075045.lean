import OMAStatements.S_oeis_a075045
import Mathlib

namespace OMA.S_oeis_a075045

lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  have h := Nat.choose_mul_succ_eq N k
  qify [hk] at h
  linear_combination h

lemma ch_up (N k : ℕ) :
    ((Nat.choose (N + 1) (k + 1) : ℚ)) * ((k : ℚ) + 1) = ((N : ℚ) + 1) * Nat.choose N k := by
  have h := Nat.add_one_mul_choose_eq N k
  qify at h
  linear_combination -h

lemma ch3 (N k : ℕ) (hk : k ≤ N + 1) :
    (Nat.choose (N + 3) k : ℚ) * ((((N : ℚ) + 3) - k) * (((N : ℚ) + 2) - k) * (((N : ℚ) + 1) - k))
      = (Nat.choose N k : ℚ) * (((N : ℚ) + 3) * ((N : ℚ) + 2) * ((N : ℚ) + 1)) := by
  have h1 := ch_succ N k hk
  have h2 := ch_succ (N + 1) k (by omega)
  have h3 := ch_succ (N + 2) k (by omega)
  push_cast at h1 h2 h3
  rw [show N + 1 + 1 = N + 2 from rfl] at h2
  rw [show N + 2 + 1 = N + 3 from rfl] at h3
  rw [show (N:ℚ) + 2 + 1 = N + 3 by ring] at h3
  linear_combination (-((((N:ℚ) + 2) - k) * (((N:ℚ) + 1) - k))) * h3
    + (-(((N:ℚ) + 3) * (((N:ℚ) + 1) - k))) * h2 + (-(((N:ℚ) + 3) * ((N:ℚ) + 2))) * h1

noncomputable def FQ (n k : ℕ) : ℚ := (2 : ℚ) ^ n / 2 ^ k * (Nat.choose (3 * n + 4) k : ℚ)

def PP (n k : ℚ) : ℚ := 6 * (3 * k ^ 2 - 24 * k * n - 49 * k + 57 * n ^ 2 + 233 * n + 236)

noncomputable def G (n k : ℕ) : ℚ :=
  (2 : ℚ) ^ n / 2 ^ k * (k : ℚ) * PP n k * (Nat.choose (3 * n + 7) k : ℚ)

lemma term (n k : ℕ) (hk : k ≤ n) :
    (3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7) * (27 * FQ n k - 4 * FQ (n + 1) k)
      = G n (k + 1) - G n k := by
  have hA := ch3 (3 * n + 4) k (by omega)
  rw [show 3 * n + 4 + 3 = 3 * n + 7 by ring] at hA
  have hB := Nat.choose_succ_right_eq (3 * n + 7) k
  qify [show k ≤ 3 * n + 7 by omega] at hB
  unfold G FQ PP
  rw [show 3 * (n + 1) + 4 = 3 * n + 7 by ring]
  push_cast at hA hB ⊢
  linear_combination ((2 : ℚ) ^ n / 2 ^ k) * (-27 * hA - (3 * (3 * ((k : ℚ) + 1) ^ 2 - 24 * ((k : ℚ) + 1) * n - 49 * ((k : ℚ) + 1) + 57 * (n : ℚ) ^ 2 + 233 * n + 236)) * hB)

lemma aq_eq (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1), FQ n k := by
  unfold a FQ
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [pow_sub₀ _ (by norm_num) hk', div_eq_mul_inv]

noncomputable def H (n : ℕ) : ℚ := (Nat.choose (3 * n + 7) (n + 1) : ℚ)

lemma FQ_diag (n : ℕ) : FQ (n + 1) (n + 1) = H n := by
  unfold FQ H
  rw [div_self (by positivity), one_mul, show 3 * (n + 1) + 4 = 3 * n + 7 by ring]

lemma step (n : ℕ) :
    (3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7) * (4 * (a (n + 1) : ℚ) - 27 * (a n : ℚ))
      = 6 * ((n : ℚ) + 3) * (7 * n + 15) * H n := by
  have hs : ∑ k ∈ Finset.range (n + 1), (3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7) * (27 * FQ n k - 4 * FQ (n + 1) k) = G n (n + 1) - G n 0 := by
    rw [Finset.sum_congr rfl (fun k hk => term n k (by have := Finset.mem_range.mp hk; omega))]
    exact Finset.sum_range_sub (fun k => G n k) (n + 1)
  have hlin : ∑ k ∈ Finset.range (n + 1), (3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7) * (27 * FQ n k - 4 * FQ (n + 1) k) = (3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7) * (27 * ∑ k ∈ Finset.range (n + 1), FQ n k - 4 * ∑ k ∈ Finset.range (n + 1), FQ (n + 1) k) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hlin] at hs
  have hG0 : G n 0 = 0 := by simp [G]
  have hGn : G n (n + 1) = 6 * ((n : ℚ) + 1) * (2 * n + 5) * (9 * n + 19) * H n := by
    have h2 : (2 : ℚ) ^ n / 2 ^ (n + 1) = 1 / 2 := by rw [pow_succ]; field_simp
    unfold G H PP
    rw [h2]
    push_cast
    ring
  have ha := aq_eq n
  have hb := aq_eq (n + 1)
  rw [Finset.sum_range_succ, FQ_diag] at hb
  linear_combination 4 * ((3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7)) * hb - 27 * ((3 * (n : ℚ) + 5) * (3 * n + 6) * (3 * n + 7)) * ha - hs - hGn + hG0

lemma H_succ (n : ℕ) : H (n + 1) * (((n : ℚ) + 2) * (2 * n + 7) * (2 * n + 8))
    = H n * ((3 * (n : ℚ) + 8) * (3 * n + 9) * (3 * n + 10)) := by
  have u := ch_up (3 * n + 9) (n + 1)
  have c2 := ch_succ (3 * n + 8) (n + 1) (by omega)
  have c3 := ch_succ (3 * n + 7) (n + 1) (by omega)
  rw [show 3 * n + 9 + 1 = 3 * n + 10 by ring] at u
  rw [show 3 * n + 8 + 1 = 3 * n + 9 by ring] at c2
  rw [show 3 * n + 7 + 1 = 3 * n + 8 by ring] at c3
  push_cast at u c2 c3
  unfold H
  rw [show 3 * (n + 1) + 7 = 3 * n + 10 by ring]
  push_cast
  linear_combination ((2 * (n : ℚ) + 7) * (2 * n + 8)) * u - ((3 * (n : ℚ) + 10) * (3 * n + 9)) * c3 - ((3 * (n : ℚ) + 10) * (2 * n + 7)) * c2

lemma rec_q (m : ℕ) :
    8 * (2 * ((m:ℚ) + 2) + 3) * (7 * ((m:ℚ) + 2) + 1) * (((m:ℚ) + 2) + 1) * (a (m + 2) : ℚ)
    + 6 * (-252 * ((m:ℚ) + 2) ^ 3 - 477 * ((m:ℚ) + 2) ^ 2 - 220 * ((m:ℚ) + 2) - 11) * (a (m + 1) : ℚ)
    + 81 * (7 * ((m:ℚ) + 2) + 8) * (3 * ((m:ℚ) + 2) - 1) * (3 * ((m:ℚ) + 2) + 1) * (a m : ℚ) = 0 := by
  have s0 := step m
  have s1 := step (m + 1)
  have hs := H_succ m
  rw [show m + 1 + 1 = m + 2 by ring] at s1
  push_cast at s0 s1 hs
  apply mul_right_cancel₀ (show (3 * (m : ℚ) + 8) * (3 * m + 9) * (3 * m + 10) * ((m : ℚ) + 2) * ((m : ℚ) + 4) ≠ 0 by positivity)
  linear_combination (((m:ℚ) + 3) * (7 * (m:ℚ) + 15) * (((m:ℚ) + 2) * (2 * (m:ℚ) + 7) * (2 * (m:ℚ) + 8))) * s1
    + (6 * ((m:ℚ) + 3) * (7 * (m:ℚ) + 15) * ((m:ℚ) + 4) * (7 * (m:ℚ) + 22)) * hs
    - (((m:ℚ) + 4) * (7 * (m:ℚ) + 22) * ((3 * (m:ℚ) + 8) * (3 * m + 9) * (3 * m + 10))) * s0

end OMA.S_oeis_a075045

theorem OMA.solution : type_of% @OMA.S_oeis_a075045.main := by
  rintro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact_mod_cast OMA.S_oeis_a075045.rec_q m
