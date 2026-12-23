import OMAStatements.S_oeis_a308823
import Mathlib

/-! A308823: Barker's recurrence. P d m L counts partitions of m into d parts, each at least L.
Shifting every part by one (shift) and splitting off the parts equal to 1 (peel) give linear
relations; the statement's nested sum equals S, the sum of smallest parts (a_eq). -/

def P : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, m, L => if L ≤ m then 1 else 0
  | d + 2, m, L => ∑ l ∈ Finset.Icc L (m / (d + 2)), P (d + 1) (m - l) l

def S (m : ℕ) : ℕ := ∑ l ∈ Finset.Icc 1 (m / 5), l * P 4 (m - l) l

theorem e (d m L : ℕ) : P (d + 2) m L = ∑ l ∈ Finset.Icc L (m / (d + 2)), P (d + 1) (m - l) l := rfl

theorem e5 (m L : ℕ) : P 5 m L = ∑ l ∈ Finset.Icc L (m / 5), P 4 (m - l) l := rfl

theorem P1 (m L : ℕ) : P 1 m L = if L ≤ m then 1 else 0 := rfl

theorem peelsum (g : ℕ → ℕ) (X : ℕ) :
    ∑ l ∈ Finset.Icc 1 (X + 1), g l = g 1 + ∑ l ∈ Finset.Icc 1 X, g (l + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ X + 1 + 1 by omega), ih,
      Finset.sum_Icc_succ_top (show 1 ≤ X + 1 by omega)]
    ring

theorem shift : ∀ d m L : ℕ, P d (m + d) (L + 1) = P d m L
  | 0, _, _ => rfl
  | 1, m, L => by simp [P1]
  | d + 2, m, L => by
    rw [e, e, Nat.add_div_right m (by omega : 0 < d + 2), ← Finset.map_add_right_Icc,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := (Finset.mem_Icc.mp hl).2
    have := Nat.div_le_self m (d + 2)
    show P (d + 1) (m + (d + 2) - (l + 1)) (l + 1) = P (d + 1) (m - l) l
    rw [show m + (d + 2) - (l + 1) = m - l + (d + 1) by omega]
    exact shift (d + 1) (m - l) l

theorem peel (d m : ℕ) :
    P (d + 2) (m + (d + 2)) 1 = P (d + 1) (m + (d + 1)) 1 + P (d + 2) m 1 := by
  rw [e, Nat.add_div_right m (by omega : 0 < d + 2), peelsum, show m + (d + 2) - 1 = m + (d + 1) by omega, e]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have := (Finset.mem_Icc.mp hl).2
  have := Nat.div_le_self m (d + 2)
  rw [show m + (d + 2) - (l + 1) = m - l + (d + 1) by omega]
  exact shift (d + 1) (m - l) l

theorem P2g (R j : ℕ) : P 2 R j = ∑ _i ∈ Finset.Icc j (R / 2), 1 := by
  rw [e]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Icc.mp hi).2
  rw [P1, if_pos (show i ≤ R - i by omega)]

theorem P2c (R : ℕ) : P 2 R 1 = R / 2 := by
  rw [P2g]
  simp

theorem relS (m : ℕ) : S (m + 5) = S m + P 5 m 1 + P 4 (m + 4) 1 := by
  have h : ∀ l ∈ Finset.Icc 1 (m / 5),
      (l + 1) * P 4 (m + 5 - (l + 1)) (l + 1) = (l + 1) * P 4 (m - l) l := by
    intro l hl
    have := (Finset.mem_Icc.mp hl).2
    have := Nat.div_le_self m 5
    rw [show m + 5 - (l + 1) = m - l + 4 by omega, shift 4]
  unfold S
  rw [Nat.add_div_right m (by norm_num : 0 < 5), peelsum, Finset.sum_congr rfl h, e5,
    show m + 5 - 1 = m + 4 by omega]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  omega

theorem a_eq (n : ℕ) : OMA.S_oeis_a308823.a n = S n := by
  unfold OMA.S_oeis_a308823.a S
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show n - k - l = n - l - k by omega, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n - j - k - l = n - l - k - j by omega, P2g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a308823.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 20 := ⟨n - 20, by omega⟩
  have := relS m
  have := relS (m + 1)
  have := relS (m + 2)
  have := relS (m + 5)
  have := relS (m + 6)
  have := relS (m + 7)
  have := relS (m + 8)
  have := relS (m + 9)
  have := relS (m + 10)
  have := relS (m + 13)
  have := relS (m + 14)
  have := relS (m + 15)
  have := peel 3 m
  have := peel 3 (m + 1)
  have := peel 3 (m + 2)
  have := peel 3 (m + 5)
  have := peel 3 (m + 8)
  have := peel 3 (m + 9)
  have := peel 3 (m + 10)
  have := peel 2 (m + 9)
  have := peel 2 (m + 10)
  have := peel 2 (m + 11)
  have := peel 2 (m + 13)
  have := peel 2 (m + 14)
  have := peel 2 (m + 15)
  have := peel 1 (m + 12)
  have := peel 1 (m + 13)
  have := peel 1 (m + 14)
  have := peel 1 (m + 15)
  simp [a_eq, P2c, Nat.add_assoc] at *
  omega
