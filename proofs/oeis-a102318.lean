import OMAStatements.S_oeis_a102318
import Mathlib

-- Problem: A102318, two recurrences for the mean binomial transform of the Catalan numbers.
-- Credit: @Uynet
--
-- For e with e^2 = 1 put T n = sum_k e^(n-k) * C(n,k) * Cat k. A telescoping sum with
-- G k = k (k+1) C(n+2,k) e^k Cat k gives the second-order recurrence
--   (n+3) T(n+2) = ((2n+4) e + 4n+6) T(n+1) - (1+4e) (n+1) T(n).
-- Both operators of the statement vanish on every solution of this recurrence for e = 1 and
-- for e = -1 (a rational-function identity), hence on the mean of the two transforms.

namespace OMA.A102318Proof

open OMA.S_oeis_a102318 Finset

theorem cat_step (k : ℕ) :
    ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
  have e1 : ((k : ℚ) + 1 + 1) * (catalan (k + 1) : ℚ) = (Nat.centralBinom (k + 1) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
  have e2 : ((k : ℚ) + 1) * (catalan k : ℚ) = (Nat.centralBinom k : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have e3 : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination ((k : ℚ) + 1) * e1 + e3 - 2 * (2 * (k : ℚ) + 1) * e2

theorem choose_step (N k : ℕ) :
    ((k : ℚ) + 1) * (N.choose (k + 1) : ℚ) = ((N : ℚ) - k) * (N.choose k : ℚ) := by
  rcases le_or_gt k N with h | h
  · have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq N k)
    push_cast [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
    simp

theorem choose_up (n m k : ℕ) (hm : m = n + 1) :
    (n.choose k : ℚ) * (m : ℚ) = (m.choose k : ℚ) * ((m : ℚ) - k) := by
  subst hm
  rcases le_or_gt k (n + 1) with h | h
  · have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at h2 ⊢
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt h)]
    simp

/-- The sum with a free upper bound. -/
def W (e : ℚ) (n N : ℕ) : ℚ := ∑ k ∈ range N, e ^ k * (n.choose k : ℚ) * (catalan k : ℚ)

/-- The telescoping certificate. -/
def G (e : ℚ) (n j : ℕ) : ℚ :=
  (j : ℚ) * ((j : ℚ) + 1) * ((n + 2).choose j : ℚ) * (e ^ j * (catalan j : ℚ))

theorem transform_eq (e : ℚ) (he : e ^ 2 = 1) (n N : ℕ) (hN : n + 1 ≤ N) :
    transform e n = e ^ n * W e n N := by
  have key : ∀ k ∈ range (n + 1), e ^ (n - k) * (n.choose k : ℚ) * (catalan k : ℚ)
      = e ^ n * (e ^ k * (n.choose k : ℚ) * (catalan k : ℚ)) := by
    intro k hk
    have hk2 : k ≤ n := by rw [mem_range] at hk; omega
    have h1 : e ^ n = e ^ (n - k) * e ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2]
    have h2 : e ^ k * e ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul, he, one_pow]
    rw [h1]
    linear_combination (-(e ^ (n - k) * (n.choose k : ℚ) * (catalan k : ℚ))) * h2
  unfold transform W
  rw [mul_sum]
  refine (sum_congr rfl key).trans (sum_subset (range_mono hN) fun k _ hk => ?_)
  rw [Nat.choose_eq_zero_of_lt (show n < k by simp at hk; omega)]
  simp

theorem term (e : ℚ) (n k : ℕ) :
    ((n : ℚ) + 2) * (-(1 + 4 * e) * ((n : ℚ) + 1) * (n.choose k : ℚ)
        + ((2 * (n : ℚ) + 4) + e * (4 * (n : ℚ) + 6)) * ((n + 1).choose k : ℚ)
        - ((n : ℚ) + 3) * ((n + 2).choose k : ℚ)) * (e ^ k * (catalan k : ℚ))
      = G e n (k + 1) - G e n k := by
  have r1 := choose_up n (n + 1) k rfl
  have r2 := choose_up (n + 1) (n + 2) k rfl
  have r3 := choose_step (n + 2) k
  have r4 := cat_step k
  unfold G
  push_cast at r1 r2 r3 ⊢
  rw [pow_succ]
  linear_combination
    (-(1 + 4 * e) * ((n : ℚ) + 2) * (e ^ k * (catalan k : ℚ))) * r1
    + ((-(1 + 4 * e) * ((n : ℚ) + 1 - k) + ((2 * (n : ℚ) + 4) + e * (4 * (n : ℚ) + 6)))
        * (e ^ k * (catalan k : ℚ))) * r2
    - (e ^ k * e * ((k : ℚ) + 2) * (catalan (k + 1) : ℚ)) * r3
    - (e ^ k * e * ((n : ℚ) + 2 - k) * ((n + 2).choose k : ℚ)) * r4

theorem W_rec (e : ℚ) (n : ℕ) :
    -(1 + 4 * e) * ((n : ℚ) + 1) * W e n (n + 3)
      + ((2 * (n : ℚ) + 4) + e * (4 * (n : ℚ) + 6)) * W e (n + 1) (n + 3)
      - ((n : ℚ) + 3) * W e (n + 2) (n + 3) = 0 := by
  have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  have hs : ((n : ℚ) + 2) * (-(1 + 4 * e) * ((n : ℚ) + 1) * W e n (n + 3)
      + ((2 * (n : ℚ) + 4) + e * (4 * (n : ℚ) + 6)) * W e (n + 1) (n + 3)
      - ((n : ℚ) + 3) * W e (n + 2) (n + 3))
      = ∑ k ∈ range (n + 3), (G e n (k + 1) - G e n k) := by
    unfold W
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by linear_combination term e n k
  rw [mul_zero, hs, sum_range_sub (G e n)]
  simp [G]

theorem T_rec (e : ℚ) (he : e ^ 2 = 1) (n : ℕ) :
    ((n : ℚ) + 3) * transform e (n + 2)
      = ((2 * (n : ℚ) + 4) * e + (4 * (n : ℚ) + 6)) * transform e (n + 1)
        - (1 + 4 * e) * ((n : ℚ) + 1) * transform e n := by
  rw [transform_eq e he n (n + 3) (by omega), transform_eq e he (n + 1) (n + 3) (by omega),
    transform_eq e he (n + 2) (n + 3) (by omega)]
  linear_combination (-(e ^ n)) * W_rec e n
    + (((n : ℚ) + 3) * e ^ n * W e (n + 2) (n + 3) - (2 * (n : ℚ) + 4) * e ^ n * W e (n + 1) (n + 3)) * he

/-- Solving a second-order recurrence for the next four terms. -/
theorem solve (a : ℕ → ℚ) (p q : ℚ → ℚ)
    (h : ∀ n : ℕ, ((n : ℚ) + 3) * a (n + 2) = p n * a (n + 1) + q n * a n) (m : ℕ) :
    a (m + 2) = (p m * a (m + 1) + q m * a m) / ((m : ℚ) + 3) ∧
    a (m + 3) = (p ((m : ℚ) + 1) * a (m + 2) + q ((m : ℚ) + 1) * a (m + 1)) / ((m : ℚ) + 4) ∧
    a (m + 4) = (p ((m : ℚ) + 2) * a (m + 3) + q ((m : ℚ) + 2) * a (m + 2)) / ((m : ℚ) + 5) ∧
    a (m + 5) = (p ((m : ℚ) + 3) * a (m + 4) + q ((m : ℚ) + 3) * a (m + 3)) / ((m : ℚ) + 6) := by
  have h0 := h m
  have h1 : (((m + 1 : ℕ) : ℚ) + 3) * a (m + 3)
      = p ((m + 1 : ℕ) : ℚ) * a (m + 2) + q ((m + 1 : ℕ) : ℚ) * a (m + 1) := h (m + 1)
  have h2 : (((m + 2 : ℕ) : ℚ) + 3) * a (m + 4)
      = p ((m + 2 : ℕ) : ℚ) * a (m + 3) + q ((m + 2 : ℕ) : ℚ) * a (m + 2) := h (m + 2)
  have h3 : (((m + 3 : ℕ) : ℚ) + 3) * a (m + 5)
      = p ((m + 3 : ℕ) : ℚ) * a (m + 4) + q ((m + 3 : ℕ) : ℚ) * a (m + 3) := h (m + 3)
  push_cast at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff (by positivity)] <;> linarith

theorem zeroP (a : ℕ → ℚ)
    (h : ∀ n : ℕ, ((n : ℚ) + 3) * a (n + 2) = (6 * (n : ℚ) + 10) * a (n + 1) + (-5 * ((n : ℚ) + 1)) * a n)
    (m : ℕ) : orderFive a m = 0 ∧ orderFour a m = 0 := by
  obtain ⟨e2, e3, e4, e5⟩ := solve a (fun x => 6 * x + 10) (fun x => -5 * (x + 1)) h m
  simp only [orderFive, orderFour, e5, e4, e3, e2]
  constructor <;> field_simp <;> ring

theorem zeroR (a : ℕ → ℚ)
    (h : ∀ n : ℕ, ((n : ℚ) + 3) * a (n + 2) = (2 * (n : ℚ) + 2) * a (n + 1) + (3 * ((n : ℚ) + 1)) * a n)
    (m : ℕ) : orderFive a m = 0 ∧ orderFour a m = 0 := by
  obtain ⟨e2, e3, e4, e5⟩ := solve a (fun x => 2 * x + 2) (fun x => 3 * (x + 1)) h m
  simp only [orderFive, orderFour, e5, e4, e3, e2]
  constructor <;> field_simp <;> ring

end OMA.A102318Proof

open OMA.S_oeis_a102318

theorem OMA.solution : type_of% @OMA.S_oeis_a102318.main := by
  intro m
  obtain ⟨p1, p2⟩ := OMA.A102318Proof.zeroP (transform 1)
    (fun n => by linear_combination OMA.A102318Proof.T_rec 1 (by norm_num) n) m
  obtain ⟨r1, r2⟩ := OMA.A102318Proof.zeroR (transform (-1))
    (fun n => by linear_combination OMA.A102318Proof.T_rec (-1) (by norm_num) n) m
  simp only [orderFive, orderFour, OMA.S_oeis_a102318.sequence] at p1 p2 r1 r2 ⊢
  exact ⟨by linear_combination (p1 + r1) / 2, by linear_combination (p2 + r2) / 2⟩
