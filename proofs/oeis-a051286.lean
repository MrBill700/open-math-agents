import OMAStatements.S_oeis_a051286
import Mathlib.Tactic.LinearCombination

open Finset PowerSeries

namespace OMA.S_oeis_a051286_Proof

private def b (m : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ m then ((m.toNat).choose k : ℤ) else 0

private lemma b_neg {m : ℤ} (hm : m < 0) (k : ℕ) : b m k = 0 := by
  unfold b
  rw [if_neg (not_le.2 hm)]

private lemma b_absorb (p q K : ℤ) (k : ℕ) (hK : K = k) (hq : q = p - 1) :
    (p - K) * b p k = p * b q k := by
  subst hK hq
  by_cases h0 : 0 < p
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, p = t + 1 := ⟨(p - 1).toNat, by omega⟩
    simp only [b, if_pos (show (0:ℤ) ≤ t + 1 by omega), if_pos (show (0:ℤ) ≤ (t:ℤ) + 1 - 1 by omega),
      show ((t:ℤ) + 1).toNat = t + 1 by omega, show ((t:ℤ) + 1 - 1).toNat = t by omega]
    by_cases hk : k ≤ t + 1
    · have key := Nat.choose_mul_succ_eq t k
      have key' := congrArg (Nat.cast : ℕ → ℤ) key
      push_cast [Nat.cast_sub hk] at key'
      linear_combination -key'
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < k), Nat.choose_eq_zero_of_lt (by omega : t + 1 < k)]
      simp
  · by_cases h1 : p = 0
    · subst h1; cases k <;> simp [b]
    · unfold b
      rw [if_neg (show ¬ (0:ℤ) ≤ p by omega), if_neg (show ¬ (0:ℤ) ≤ p - 1 by omega)]
      ring

private lemma b_pascal (p p' q : ℤ) (k : ℕ) (hp : p' = p) (hq : q = p + 1) :
    b p k = b q (k + 1) - b p' (k + 1) := by
  rw [hp, hq]
  by_cases h : 0 ≤ p
  · simp only [b, if_pos h, if_pos (show (0:ℤ) ≤ p + 1 by omega)]
    rw [show (p + 1).toNat = p.toNat + 1 by omega, Nat.choose_succ_succ]
    push_cast; ring
  · by_cases h1 : 0 ≤ p + 1
    · obtain rfl : p = -1 := by omega
      simp [b]
    · simp [b, h, h1]

private def Q (n c0 c1 c2 c3 : ℤ) : ℤ :=
  (1 - n) * c0 * c2 - c0 * c1 + (4 + 2 * n) * c1 ^ 2 + 2 * n * c1 * c3
    - (9 + 3 * n) * c2 ^ 2 - 2 * n * c2 * c3 - (4 + n) * c3 ^ 2

private def G (n : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => Q n (b (n - k - 1) k) (b (n - k) k) (b (n + 1 - k) k) (b (n + 2 - k) k)

private lemma alg (n K dm1 d0 d1 d2 d3 d4 : ℤ)
    (h0 : (n - K - K) * d0 = (n - K) * dm1)
    (h1 : (n + 1 - K - K) * d1 = (n + 1 - K) * d0)
    (h2 : (n + 2 - K - K) * d2 = (n + 2 - K) * d1)
    (h3 : (n + 3 - K - K) * d3 = (n + 3 - K) * d2)
    (h4 : (n + 4 - K - K) * d4 = (n + 4 - K) * d3) :
    (n + 4) * d4 ^ 2 - (2 * n + 7) * d3 ^ 2 - (n + 3) * d2 ^ 2 - (2 * n + 5) * d1 ^ 2 + (n + 2) * d0 ^ 2
      = Q n dm1 d0 d1 d2 - Q n (d1 - d0) (d2 - d1) (d3 - d2) (d4 - d3) := by
  unfold Q
  linear_combination (d0 - 2 * d1) * h0 + (-dm1 + 2 * d0 - 3 * d1 + 7 * d2 - 2 * d3) * h1
    + (3 * d0 - 6 * d1 + d2 - 4 * d3 + 4 * d4) * h2 + (-d0 + d1 + 2 * d2 + 4 * d3 - 8 * d4) * h3
    + (2 * d1 - 8 * d2 + 8 * d3) * h4

private lemma tel (n : ℤ) (k : ℕ) :
    (n + 4) * b (n + 4 - k) k ^ 2 - (2 * n + 7) * b (n + 3 - k) k ^ 2 - (n + 3) * b (n + 2 - k) k ^ 2
      - (2 * n + 5) * b (n + 1 - k) k ^ 2 + (n + 2) * b (n - k) k ^ 2 = G n (k + 1) - G n k := by
  cases k with
  | zero =>
    simp only [G, Q, b, Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, sub_zero]
    split_ifs <;> (try simp) <;> omega
  | succ k =>
    have h0 := b_absorb (n - (k + 1)) (n - (k + 1) - 1) (k + 1) (k + 1) (by norm_num) rfl
    have h1 := b_absorb (n + 1 - (k + 1)) (n - (k + 1)) (k + 1) (k + 1) (by norm_num) (by ring)
    have h2 := b_absorb (n + 2 - (k + 1)) (n + 1 - (k + 1)) (k + 1) (k + 1) (by norm_num) (by ring)
    have h3 := b_absorb (n + 3 - (k + 1)) (n + 2 - (k + 1)) (k + 1) (k + 1) (by norm_num) (by ring)
    have h4 := b_absorb (n + 4 - (k + 1)) (n + 3 - (k + 1)) (k + 1) (k + 1) (by norm_num) (by ring)
    have p0 := b_pascal (n - k - 1) (n - (k + 1)) (n + 1 - (k + 1)) k (by ring) (by ring)
    have p1 := b_pascal (n - k) (n + 1 - (k + 1)) (n + 2 - (k + 1)) k (by ring) (by ring)
    have p2 := b_pascal (n + 1 - k) (n + 2 - (k + 1)) (n + 3 - (k + 1)) k (by ring) (by ring)
    have p3 := b_pascal (n + 2 - k) (n + 3 - (k + 1)) (n + 4 - (k + 1)) k (by ring) (by ring)
    simp only [G]
    push_cast
    rw [p0, p1, p2, p3]
    exact alg n (k + 1) _ _ _ _ _ _ h0 h1 h2 h3 h4

private lemma G_large (n : ℤ) (N : ℕ) (h : n + 4 ≤ N) : G n N = 0 := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [G, b_neg (show n - N - 1 < 0 by omega), b_neg (show n - N < 0 by omega),
      b_neg (show n + 1 - N < 0 by omega), b_neg (show n + 2 - N < 0 by omega)]
    simp [Q]

private def aa (z : ℤ) : ℤ :=
  if 0 ≤ z then (OMA.S_oeis_a051286.a z.toNat : ℤ) else 0

private lemma aa_eq_sum (z : ℤ) (N : ℕ) (hN : z < N) :
    aa z = ∑ k ∈ range N, b (z - k) k ^ 2 := by
  by_cases hz : 0 ≤ z
  · rw [← Finset.sum_subset (range_subset_range.2 (show z.toNat + 1 ≤ N by omega))]
    · simp only [aa, if_pos hz, OMA.S_oeis_a051286.a, Nat.cast_sum, Nat.cast_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [b, if_pos (show (0:ℤ) ≤ z - k by omega), show (z - k).toNat = z.toNat - k by omega]
    · intro k _ hk
      rw [mem_range, not_lt] at hk
      rw [b, if_neg (show ¬ (0:ℤ) ≤ z - k by omega)]
      simp
  · rw [aa, if_neg hz]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [b, if_neg (show ¬ (0:ℤ) ≤ z - k by omega)]
    simp

private lemma REC (n : ℤ) :
    (n + 4) * aa (n + 4) - (2 * n + 7) * aa (n + 3) - (n + 3) * aa (n + 2)
      - (2 * n + 5) * aa (n + 1) + (n + 2) * aa n = 0 := by
  have key : ∑ k ∈ range (n + 5).toNat, ((n + 4) * b (n + 4 - k) k ^ 2
      - (2 * n + 7) * b (n + 3 - k) k ^ 2 - (n + 3) * b (n + 2 - k) k ^ 2
      - (2 * n + 5) * b (n + 1 - k) k ^ 2 + (n + 2) * b (n - k) k ^ 2) = 0 := by
    rw [Finset.sum_congr rfl fun k _ => tel n k, Finset.sum_range_sub (G n),
      G_large n (n + 5).toNat (by omega)]
    simp [G]
  rw [aa_eq_sum (n + 4) (n + 5).toNat (by omega), aa_eq_sum (n + 3) (n + 5).toNat (by omega),
    aa_eq_sum (n + 2) (n + 5).toNat (by omega), aa_eq_sum (n + 1) (n + 5).toNat (by omega),
    aa_eq_sum n (n + 5).toNat (by omega)]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

private lemma coeff_A (m : ℕ) : coeff m OMA.S_oeis_a051286.A = (aa m : ℚ) := by
  simp [OMA.S_oeis_a051286.A, aa]

private lemma cX (r m : ℕ) : coeff m (X ^ r * OMA.S_oeis_a051286.A) = (aa ((m : ℤ) - r) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_A, show ((m - r : ℕ) : ℤ) = m - r by omega]
  · rw [aa, if_neg (show ¬ (0:ℤ) ≤ (m:ℤ) - r by omega)]
    simp

private lemma cD (r m : ℕ) : coeff m (X ^ r * derivative ℚ OMA.S_oeis_a051286.A) =
    ((((m : ℤ) - r + 1) * aa ((m : ℤ) - r + 1) : ℤ) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_derivative, coeff_A, show ((m - r + 1 : ℕ) : ℤ) = m - r + 1 by omega,
      show ((m - r : ℕ) : ℚ) = (m : ℚ) - r by rw [Nat.cast_sub h]]
    push_cast; ring
  · rcases (show (m : ℤ) - r + 1 ≤ 0 by omega).lt_or_eq with h1 | h1
    · simp [aa, not_le.2 h1]
    · simp [h1]

end OMA.S_oeis_a051286_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a051286.main := by
  open OMA.S_oeis_a051286 OMA.S_oeis_a051286_Proof in
  ext m
  have h1 : (1 - C (2 : ℚ) * X - X ^ 2 - C (2 : ℚ) * X ^ 3 + X ^ 4) * derivative ℚ A =
      X ^ 0 * derivative ℚ A - C (2 : ℚ) * (X ^ 1 * derivative ℚ A) - X ^ 2 * derivative ℚ A
        - C (2 : ℚ) * (X ^ 3 * derivative ℚ A) + X ^ 4 * derivative ℚ A := by
    ring
  have h2 : (1 + X + C (3 : ℚ) * X ^ 2 - C (2 : ℚ) * X ^ 3) * A =
      X ^ 0 * A + X ^ 1 * A + C (3 : ℚ) * (X ^ 2 * A) - C (2 : ℚ) * (X ^ 3 * A) := by
    ring
  rw [h1, h2]
  simp only [map_add, map_sub, coeff_C_mul, cD, cX]
  have h := congrArg (Int.cast : ℤ → ℚ) (REC ((m : ℤ) - 3))
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination h
