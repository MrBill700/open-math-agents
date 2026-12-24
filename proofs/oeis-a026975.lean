import OMAStatements.S_oeis_a026975

namespace OMA.P026975

open OMA.S_oeis_a026975 Finset

lemma T_zero (n : ℕ) : T n 0 = 1 := by cases n <;> rfl

lemma T_gt : ∀ n k : ℕ, n < k → T n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | 1, 0, h => by omega
  | 1, _ + 1, h => by rw [T]; split_ifs <;> omega
  | _ + 2, 0, h => by omega
  | _ + 2, _ + 1, h => by rw [T]; split_ifs <;> omega

lemma T_diag : ∀ n : ℕ, T n n = 1
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => by rw [T, if_pos rfl]

lemma T_rec (n k : ℕ) : T (n + 2) (k + 1)
    = T (n + 1) k + T (n + 1) (k + 1) + (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0) := by
  rw [T]
  by_cases h1 : k + 1 = n + 2
  · obtain rfl : k = n + 1 := by omega
    rw [if_pos h1, T_diag, T_gt (n + 1) (n + 1 + 1) (by omega), if_neg (by omega)]
    norm_num
  by_cases h2 : k + 1 < n + 2
  · rw [if_neg h1, if_pos h2]
    split_ifs <;> omega
  · rw [if_neg h1, if_neg h2, T_gt (n + 1) k (by omega), T_gt (n + 1) (k + 1) (by omega),
      T_gt n k (by omega)]
    simp

def W (n : ℕ) (g : ℕ → ℤ) : ℤ := ∑ k ∈ range (n + 1), g k * T n k

abbrev s (k : ℕ) : ℤ := (-1) ^ k

lemma s_succ (k : ℕ) : s (k + 1) = - s k := by
  unfold s
  rw [pow_succ]
  ring

lemma s_sq (k : ℕ) : s k * s k = 1 := by
  unfold s
  rw [← mul_pow]
  norm_num

lemma W_succ2 (n : ℕ) (g : ℕ → ℤ) :
    2 * W (n + 2) g = 2 * W (n + 1) g + 2 * W (n + 1) (fun k => g (k + 1))
      + (if n % 2 = 0 then W n (fun k => g (k + 1)) + W n (fun k => s k * g (k + 1)) else 0) := by
  have h1 : W (n + 2) g = ∑ k ∈ range (n + 2), g (k + 1) * T (n + 2) (k + 1)
      + g 0 * T (n + 2) 0 := sum_range_succ' _ _
  have h2 : ∑ k ∈ range (n + 2), g (k + 1) * T (n + 2) (k + 1)
      = ∑ k ∈ range (n + 2), g (k + 1) * T (n + 1) k
        + ∑ k ∈ range (n + 2), g (k + 1) * T (n + 1) (k + 1)
        + ∑ k ∈ range (n + 2), g (k + 1) * (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [T_rec]
    ring
  have h3 : W (n + 1) g = ∑ k ∈ range (n + 1), g (k + 1) * T (n + 1) (k + 1)
      + g 0 * T (n + 1) 0 := sum_range_succ' _ _
  have h4 : ∑ k ∈ range (n + 2), g (k + 1) * T (n + 1) (k + 1)
      = ∑ k ∈ range (n + 1), g (k + 1) * T (n + 1) (k + 1)
        + g (n + 1 + 1) * T (n + 1) (n + 1 + 1) := sum_range_succ _ _
  have h5 : W (n + 1) (fun k => g (k + 1)) = ∑ k ∈ range (n + 2), g (k + 1) * T (n + 1) k := rfl
  have h6 : ∑ k ∈ range (n + 2), g (k + 1) * (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0)
      = ∑ k ∈ range (n + 1), g (k + 1) * (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0)
        + g (n + 1 + 1) * (if n % 2 = 0 ∧ (n + 1) % 2 = 0 then T n (n + 1) else 0) :=
    sum_range_succ _ _
  have h7 : 2 * ∑ k ∈ range (n + 1), g (k + 1) * (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0)
      = if n % 2 = 0 then W n (fun k => g (k + 1)) + W n (fun k => s k * g (k + 1)) else 0 := by
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      unfold W
      beta_reduce
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      by_cases hk : k % 2 = 0
      · have hs : s k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
        rw [if_pos ⟨hn, hk⟩, hs]
        ring
      · have hs : s k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [if_neg (fun h => hk h.2), hs]
        ring
    · simp [hn]
  have z1 : T (n + 1) (n + 1 + 1) = 0 := T_gt _ _ (by omega)
  have z2 : (if n % 2 = 0 ∧ (n + 1) % 2 = 0 then T n (n + 1) else 0) = 0 := by
    rw [if_neg (by omega)]
  have key : W (n + 2) g = W (n + 1) g + W (n + 1) (fun k => g (k + 1))
      + ∑ k ∈ range (n + 1), g (k + 1) * (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0) := by
    rw [h1, h2, h4, h6, z1, z2, T_zero, h3, T_zero, h5]
    ring
  rw [key]
  linarith

abbrev u (n : ℕ) : ℤ := W n (fun _ => 1)
abbrev d (n : ℕ) : ℤ := W n (fun k => (k : ℤ))
abbrev v (n : ℕ) : ℤ := W n s
abbrev e (n : ℕ) : ℤ := W n (fun k => s k * (k : ℤ))

lemma a_eq (n : ℕ) : a n = u n + d n := by
  unfold a u d W
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by ring)

lemma s_sq' (k : ℕ) (x : ℤ) : s k * (s k * x) = x := by
  rw [← mul_assoc, s_sq, one_mul]

lemma sh_d (n : ℕ) : W n (fun k => ((k + 1 : ℕ) : ℤ)) = d n + u n := by
  simp [W, d, u, ← sum_add_distrib, add_mul]

lemma sh_v (n : ℕ) : W n (fun k => s (k + 1)) = -v n := by
  simp [W, v, s_succ, ← sum_neg_distrib]

lemma sh_e (n : ℕ) : W n (fun k => s (k + 1) * ((k + 1 : ℕ) : ℤ)) = -(e n + v n) := by
  simp [W, e, v, s_succ, ← sum_add_distrib, ← sum_neg_distrib, add_mul, mul_add, neg_mul, add_comm]

lemma al_u (n : ℕ) : W n (fun k => s k * 1) = v n := by
  simp [W, v]

lemma al_d (n : ℕ) : W n (fun k => s k * ((k + 1 : ℕ) : ℤ)) = e n + v n := by
  simp [W, e, v, ← sum_add_distrib, add_mul, mul_add]

lemma al_v (n : ℕ) : W n (fun k => s k * s (k + 1)) = -u n := by
  simp [W, u, s_succ, s_sq]

lemma al_e (n : ℕ) :
    W n (fun k => s k * (s (k + 1) * ((k + 1 : ℕ) : ℤ))) = -(d n + u n) := by
  simp [W, d, u, s_succ, s_sq, s_sq', ← sum_add_distrib, ← sum_neg_distrib, add_mul, mul_add, neg_mul, add_comm]

lemma step_odd (n : ℕ) (hn : ¬ n % 2 = 0) :
    u (n + 2) = 2 * u (n + 1) ∧ d (n + 2) = 2 * d (n + 1) + u (n + 1)
    ∧ v (n + 2) = 0 ∧ e (n + 2) = - v (n + 1) := by
  have hu := W_succ2 n (fun _ => 1)
  have hd := W_succ2 n (fun k => (k : ℤ))
  have hv := W_succ2 n s
  have he := W_succ2 n (fun k => s k * (k : ℤ))
  simp only [if_neg hn, sh_d, sh_v, sh_e] at hd hv he
  simp only [if_neg hn] at hu
  split_ands <;> linarith

lemma step_even (n : ℕ) (hn : n % 2 = 0) :
    2 * u (n + 2) = 4 * u (n + 1) + u n + v n
    ∧ 2 * d (n + 2) = 4 * d (n + 1) + 2 * u (n + 1) + d n + u n + e n + v n
    ∧ 2 * v (n + 2) = -(v n + u n)
    ∧ 2 * e (n + 2) = - 2 * v (n + 1) - (e n + v n + d n + u n) := by
  have hu := W_succ2 n (fun _ => 1)
  have hd := W_succ2 n (fun k => (k : ℤ))
  have hv := W_succ2 n s
  have he := W_succ2 n (fun k => s k * (k : ℤ))
  simp only [if_pos hn, sh_d, sh_v, sh_e, al_u, al_d, al_v, al_e] at hu hd hv he
  split_ands <;> linarith

lemma core (b : ℕ) (hb : b % 2 = 0) :
    a (b + 10) = 8 * a (b + 8) - 12 * a (b + 6) - 16 * a (b + 4) - 4 * a (b + 2)
    ∧ a (b + 11) = 8 * a (b + 9) - 12 * a (b + 7) - 16 * a (b + 5) - 4 * a (b + 3) := by
  obtain ⟨_, _, _, _⟩ := step_even b hb
  obtain ⟨_, _, _, _⟩ := step_odd (b + 1) (by omega)
  obtain ⟨_, _, _, _⟩ := step_even (b + 2) (by omega)
  obtain ⟨_, _, _, _⟩ := step_odd (b + 3) (by omega)
  obtain ⟨_, _, _, _⟩ := step_even (b + 4) (by omega)
  obtain ⟨_, _, _, _⟩ := step_odd (b + 5) (by omega)
  obtain ⟨_, _, _, _⟩ := step_even (b + 6) (by omega)
  obtain ⟨_, _, _, _⟩ := step_odd (b + 7) (by omega)
  obtain ⟨_, _, _, _⟩ := step_even (b + 8) (by omega)
  obtain ⟨_, _, _, _⟩ := step_odd (b + 9) (by omega)
  simp only [a_eq]
  constructor <;> linarith

lemma a8 : a 8 = 8 * a 6 - 12 * a 4 - 16 * a 2 - 4 * a 0 := by decide
lemma a9 : a 9 = 8 * a 7 - 12 * a 5 - 16 * a 3 - 4 * a 1 := by decide

end OMA.P026975

open OMA.S_oeis_a026975 OMA.P026975 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026975.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  rcases j with _ | _ | i
  · exact a8
  · exact a9
  · rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact (core i (by omega)).1
    · obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
      exact (core c (by omega)).2
