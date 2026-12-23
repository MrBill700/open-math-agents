import OMAStatements.S_oeis_a177260
import Mathlib

namespace OMA.S_oeis_a177260_Proof

open Finset

private noncomputable def E (N K : ℕ) : ℚ :=
  ∑ s ∈ range (K + 1), (-1 : ℚ) ^ s * (N.factorial : ℚ) / (s.factorial : ℚ)

private noncomputable def B (n t : ℕ) : ℚ :=
  if 4 * t ≤ n then E (n - 3 * t) (n - 4 * t) else 0

private noncomputable def D (n t : ℕ) : ℚ :=
  if 4 * t ≤ n then ((n - 3 * t).factorial : ℚ) / ((n - 4 * t).factorial : ℚ) else 0

private noncomputable def A (n : ℕ) : ℚ :=
  ∑ t ∈ range (n + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t

private noncomputable def P (n : ℕ) : ℚ :=
  ∑ t ∈ range (n + 1), (-1 : ℚ) ^ t * ((n - 3 * t).choose t : ℚ)

private lemma Es (N K : ℕ) : E N (K + 1) = E N K + (-1 : ℚ) ^ (K + 1) * (N.factorial : ℚ) / ((K + 1).factorial : ℚ) :=
  sum_range_succ _ _

private lemma EN (N K : ℕ) : E (N + 1) K = ((N : ℚ) + 1) * E N K := by
  unfold E
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  ring

private lemma par (a t : ℕ) (h : 4 * t ≤ a) : (-1 : ℚ) ^ (a - 4 * t) = (-1) ^ a := by
  conv_rhs => rw [← Nat.sub_add_cancel h]
  rw [pow_add, pow_mul]
  norm_num

private lemma Bz (m t : ℕ) (h : m < 4 * t) : B m t = 0 := by
  simp [B, show ¬4 * t ≤ m by omega]

private lemma Dz (m t : ℕ) (h : m < 4 * t) : D m t = 0 := by
  simp [D, show ¬4 * t ≤ m by omega]

private lemma xt (g : ℕ → ℕ → ℚ) (hg : ∀ m t, m < 4 * t → g m t = 0) (m K : ℕ) (hK : m + 1 ≤ K) :
    ∑ t ∈ range K, (-1 : ℚ) ^ t / (t.factorial : ℚ) * g m t =
      ∑ t ∈ range (m + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * g m t :=
  (sum_subset (range_mono hK) fun t _ ht => by
    simp only [mem_range, not_lt] at ht
    simp [hg m t (by omega)]).symm

private lemma a_eq (n : ℕ) : (OMA.S_oeis_a177260.a n : ℚ) = A n := by
  have h1 : (OMA.S_oeis_a177260.a n : ℚ) = ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * E (n - 3 * t) (n - 4 * t) := by
    unfold OMA.S_oeis_a177260.a
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [sum_comm' (t' := range (n / 4 + 1)) (s' := fun t => range (n - 4 * t + 1))
      (by intro x y; simp only [mem_range]; omega)]
    refine sum_congr rfl fun t ht => ?_
    unfold E
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have h4 := mem_range.mp ht
    have hs' := mem_range.mp hs
    have hd : s.factorial * t.factorial ∣ (n - 3 * t).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add s t).trans (Nat.factorial_dvd_factorial (by omega))
    rw [Nat.cast_div hd (by positivity)]
    push_cast
    ring
  have h2 : ∑ t ∈ range (n + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t =
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t :=
    (sum_subset (range_mono (by omega)) fun t _ ht => by
      simp only [mem_range, not_lt] at ht
      simp [Bz n t (by omega)]).symm
  rw [h1, A, h2]
  refine sum_congr rfl fun t ht => ?_
  have h4 := mem_range.mp ht
  unfold B
  rw [if_pos (show 4 * t ≤ n by omega)]

private lemma Pc (m : ℕ) : ∑ t ∈ range (m + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * D m t = P m := by
  unfold P
  refine sum_congr rfl fun t _ => ?_
  unfold D
  split_ifs with h
  · rw [Nat.cast_choose ℚ (show t ≤ m - 3 * t by omega), show m - 3 * t - t = m - 4 * t by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show m - 3 * t < t by omega)]
    simp

private lemma Brec (n t : ℕ) (hn : 1 ≤ n) :
    B n t = ((n : ℚ) - 3 * t) * B (n - 1) t + (-1 : ℚ) ^ n * D n t := by
  by_cases h1 : 4 * t < n
  · have e1 : n - 3 * t = (n - 1 - 3 * t) + 1 := by omega
    have e2 : n - 4 * t = (n - 1 - 4 * t) + 1 := by omega
    have c1 : ((n - 1 - 3 * t : ℕ) : ℚ) + 1 = (n : ℚ) - 3 * t := by
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, show n - 1 - 3 * t + 1 = n - 3 * t by omega,
        Nat.cast_sub (by omega)]
      push_cast
      ring
    have c2 : (-1 : ℚ) ^ (n - 1 - 4 * t + 1) = (-1) ^ n := by
      rw [← e2]
      exact par n t (by omega)
    have c3 : ((n - 1 - 3 * t + 1).factorial : ℚ) = (((n - 1 - 3 * t : ℕ) : ℚ) + 1) * ((n - 1 - 3 * t).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    unfold B D
    simp only [if_pos (show 4 * t ≤ n by omega), if_pos (show 4 * t ≤ n - 1 by omega)]
    rw [e1, e2, EN, Es, c2, c3, ← c1]
    ring
  · by_cases h2 : 4 * t ≤ n
    · have h3 : n = 4 * t := by omega
      have s1 : (-1 : ℚ) ^ n = 1 := by
        rw [h3, pow_mul]
        norm_num
      rw [Bz (n - 1) t (by omega)]
      simp [B, D, h2, E, show n - 4 * t = 0 by omega, s1]
    · rw [Bz n t (by omega), Bz (n - 1) t (by omega), Dz n t (by omega)]
      simp

private lemma Bshift (n u : ℕ) (hn : 4 ≤ n) :
    B (n - 1) (u + 1) = B (n - 4) u - (-1 : ℚ) ^ (n - 4) * D (n - 4) u := by
  by_cases h1 : 4 * u + 4 < n
  · have e2 : n - 1 - 3 * (u + 1) = n - 4 - 3 * u := by omega
    have e3 : n - 1 - 4 * (u + 1) = n - 5 - 4 * u := by omega
    have e4 : n - 4 - 4 * u = (n - 5 - 4 * u) + 1 := by omega
    have s1 : (-1 : ℚ) ^ (n - 5 - 4 * u + 1) = (-1) ^ (n - 4) := by
      rw [← e4]
      exact par (n - 4) u (by omega)
    unfold B D
    rw [if_pos (by omega : 4 * (u + 1) ≤ n - 1), if_pos (by omega : 4 * u ≤ n - 4),
      if_pos (by omega : 4 * u ≤ n - 4), e2, e3, e4, Es, s1]
    ring
  · by_cases h2 : 4 * u = n - 4
    · have s1 : (-1 : ℚ) ^ (n - 4) = 1 := by
        rw [show n - 4 = 4 * u by omega, pow_mul]
        norm_num
      rw [Bz (n - 1) (u + 1) (by omega)]
      unfold B D
      rw [if_pos (by omega : 4 * u ≤ n - 4), if_pos (by omega : 4 * u ≤ n - 4),
        show n - 4 - 4 * u = 0 by omega, s1]
      simp [E]
    · rw [Bz (n - 1) (u + 1) (by omega), Bz (n - 4) u (by omega), Dz (n - 4) u (by omega)]
      simp

private lemma Pk (m u : ℕ) :
    (m + 1 - 3 * u).choose (u + 1) = (m - 3 * u).choose (u + 1) + (m - 3 * u).choose u := by
  rcases le_or_gt (3 * u) m with h | h
  · rw [show m + 1 - 3 * u = m - 3 * u + 1 by omega, Nat.choose_succ_succ, add_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - 3 * u < u + 1),
      Nat.choose_eq_zero_of_lt (by omega : m - 3 * u < u + 1),
      Nat.choose_eq_zero_of_lt (by omega : m - 3 * u < u)]

private lemma Pr (m : ℕ) : P (m + 4) = P (m + 3) - P m := by
  have e1 : P (m + 4) = ∑ t ∈ range (m + 4), ((-1 : ℚ) ^ (t + 1) * ((m - 3 * t).choose (t + 1) : ℚ) -
      (-1 : ℚ) ^ t * ((m - 3 * t).choose t : ℚ)) + 1 := by
    rw [P, sum_range_succ']
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      rw [show m + 4 - 3 * (t + 1) = m + 1 - 3 * t by omega, Pk]
      push_cast
      ring
    · simp
  have e2 : P (m + 3) = ∑ t ∈ range (m + 3), (-1 : ℚ) ^ (t + 1) * ((m - 3 * t).choose (t + 1) : ℚ) + 1 := by
    rw [P, sum_range_succ']
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      rw [show m + 3 - 3 * (t + 1) = m - 3 * t by omega]
    · simp
  have hG : ∑ t ∈ range (m + 4), (-1 : ℚ) ^ t * ((m - 3 * t).choose t : ℚ) = P m := by
    unfold P
    exact (sum_subset (range_mono (by omega)) fun t _ ht => by
      simp only [mem_range, not_lt] at ht
      simp [Nat.choose_eq_zero_of_lt (show m - 3 * t < t by omega)]).symm
  have hF : ∑ t ∈ range (m + 4), (-1 : ℚ) ^ (t + 1) * ((m - 3 * t).choose (t + 1) : ℚ) =
      ∑ t ∈ range (m + 3), (-1 : ℚ) ^ (t + 1) * ((m - 3 * t).choose (t + 1) : ℚ) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (show m - 3 * (m + 3) < m + 3 + 1 by omega)]
    simp
  rw [e1, e2, sum_sub_distrib, hG, hF]
  ring

private lemma D_n (n : ℕ) (hn : 4 ≤ n) :
    A n = (n : ℚ) * A (n - 1) + 3 * A (n - 4) + (-1 : ℚ) ^ n * (P n - 3 * P (n - 4)) := by
  have hs : (-1 : ℚ) ^ (n - 4) = (-1 : ℚ) ^ n := par n 1 (by omega)
  have e1 : A n = ∑ t ∈ range (n + 1), ((-1 : ℚ) ^ t / (t.factorial : ℚ) * (((n : ℚ) - 3 * t) * B (n - 1) t))
      + (-1 : ℚ) ^ n * P n := by
    rw [← Pc n, mul_sum, ← sum_add_distrib]
    unfold A
    refine sum_congr rfl fun t _ => ?_
    rw [Brec n t (by omega)]
    ring
  have e2 : ∑ t ∈ range (n + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * (((n : ℚ) - 3 * t) * B (n - 1) t) =
      (n : ℚ) * A (n - 1) - 3 * ∑ t ∈ range (n - 1 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * ((t : ℚ) * B (n - 1) t) := by
    unfold A
    rw [← xt B (fun m t h => Bz m t h) (n - 1) (n + 1) (by omega),
      ← xt (fun m t => (t : ℚ) * B m t) (fun m t h => by simp [Bz m t h]) (n - 1) (n + 1) (by omega),
      mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  have e3 : ∑ t ∈ range (n - 1 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * ((t : ℚ) * B (n - 1) t) =
      -(A (n - 4) - (-1 : ℚ) ^ n * P (n - 4)) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have h6 : ∀ u : ℕ, (-1 : ℚ) ^ (u + 1) / ((u + 1).factorial : ℚ) * (((u + 1 : ℕ) : ℚ) * B (n - 1) (u + 1)) =
        -((-1 : ℚ) ^ u / (u.factorial : ℚ) * B (n - 1) (u + 1)) := by
      intro u
      have h7 : (u : ℚ) + 1 ≠ 0 := by positivity
      have h8 : (u.factorial : ℚ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [sum_congr rfl fun u _ => h6 u, sum_neg_distrib]
    congr 1
    have h9 : ∀ u ∈ range (n - 1), (-1 : ℚ) ^ u / (u.factorial : ℚ) * B (n - 1) (u + 1) =
        (-1 : ℚ) ^ u / (u.factorial : ℚ) * B (n - 4) u - (-1 : ℚ) ^ (n - 4) * ((-1 : ℚ) ^ u / (u.factorial : ℚ) * D (n - 4) u) :=
      fun u _ => by rw [Bshift n u hn]; ring
    rw [sum_congr rfl h9, sum_sub_distrib, ← mul_sum, xt B (fun m t h => Bz m t h) (n - 4) (n - 1) (by omega),
      (xt D (fun m t h => Dz m t h) (n - 4) (n - 1) (by omega)).trans (Pc (n - 4)), hs]
    rfl
  rw [e1, e2, e3]
  ring

private lemma fin_k (k : ℕ) : A (k + 8) = ((k : ℚ) + 8 - 1) * A (k + 7) + ((k : ℚ) + 8 - 1) * A (k + 6) +
    2 * A (k + 4) + ((k : ℚ) + 8 - 1) * A (k + 3) + 3 * A k := by
  have d8 := D_n (k + 8) (by omega)
  have d7 := D_n (k + 7) (by omega)
  have d4 := D_n (k + 4) (by omega)
  have q8 := Pr (k + 4)
  rw [show k + 8 - 1 = k + 7 by omega, show k + 8 - 4 = k + 4 by omega] at d8
  rw [show k + 7 - 1 = k + 6 by omega, show k + 7 - 4 = k + 3 by omega] at d7
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 4 = k by omega] at d4
  rw [show k + 4 + 4 = k + 8 by omega, show k + 4 + 3 = k + 7 by omega] at q8
  push_cast at d8 d7 d4
  have q4 := Pr k
  linear_combination d8 + d7 + d4 + (-1 : ℚ) ^ (k + 8) * q8 - 3 * (-1 : ℚ) ^ (k + 4) * q4

private lemma main_proof : ∀ n : ℕ, 8 ≤ n → OMA.S_oeis_a177260.a n =
    ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 1) + ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 2) +
      2 * OMA.S_oeis_a177260.a (n - 4) + ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 5) +
      3 * OMA.S_oeis_a177260.a (n - 8) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [a_eq]
  exact fin_k k

end OMA.S_oeis_a177260_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a177260.main :=
  OMA.S_oeis_a177260_Proof.main_proof
