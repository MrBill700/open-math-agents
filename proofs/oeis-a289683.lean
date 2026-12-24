import OMAStatements.S_oeis_a289683

-- Problem: A289683: Mixing moments of the busy period of mean steady-state 1/2 in an M/M/1 waiting process.
-- Upstream: formal-conjectures statements/oeis-a289683.lean:0 (declaration OMA.S_oeis_a289683.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: with u(N,k) = binomial(N+k,2k) catalan(k) and c N = Sum_k u(N,k)/2^k, one pointwise identity
-- (M+3)u(M+2,k) + M u(M,k) = (2M+3)(u(M+1,k) + 2u(M+1,k-1)) telescopes into the recurrence for c; b(N+1) = c N.

namespace P1A289683

open OMA.S_oeis_a289683

/-- u N k = binomial(N + k, 2k) * catalan k; it is 0 for k > N. -/
def u (N k : ℕ) : ℚ := ((N + k).choose (2 * k) : ℚ) * (catalan k : ℚ)

/-- c N = Sum_{k=0..N} u N k / 2^k. -/
def c (N : ℕ) : ℚ := ∑ k ∈ Finset.range (N + 1), u N k * (1 / 2) ^ k

theorem cat_q (k : ℕ) :
    ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ) := by
  have e1 : ((k : ℚ) + 1 + 1) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
  have e2 : ((k : ℚ) + 1) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have e3 : ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ)
      = 2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  apply mul_left_cancel₀ (show ((k : ℚ) + 1) ≠ 0 by positivity)
  linear_combination ((k : ℚ) + 1) * e1 + e3 - 2 * (2 * (k : ℚ) + 1) * e2

theorem u_eq_zero (N k : ℕ) (h : N < k) : u N k = 0 := by
  simp [u, Nat.choose_eq_zero_of_lt (show N + k < 2 * k by omega)]

/-- The pointwise identity behind the recurrence, uniform in j. With n = M + j + 1, the
binomials C(n,2j), C(n,2j+1), C(n,2j+2) satisfy Pascal's rule, and absorption
(n+1) C(n,2j) = (C(n,2j) + C(n,2j+1)) (2j+1) removes C(n,2j+2). -/
theorem pw (M j : ℕ) :
    ((M : ℚ) + 3) * u (M + 2) (j + 1) + (M : ℚ) * u M (j + 1)
      = (2 * (M : ℚ) + 3) * (u (M + 1) (j + 1) + 2 * u (M + 1) j) := by
  have P0 : (M + j + 1 + 1).choose (2 * j + 1) = (M + j + 1).choose (2 * j) + (M + j + 1).choose (2 * j + 1) :=
    Nat.choose_succ_succ' _ _
  have P1 : (M + j + 1 + 1).choose (2 * j + 2) = (M + j + 1).choose (2 * j + 1) + (M + j + 1).choose (2 * j + 2) :=
    Nat.choose_succ_succ' _ _
  have P2 : (M + j + 1 + 1 + 1).choose (2 * j + 2) = (M + j + 1 + 1).choose (2 * j + 1) + (M + j + 1 + 1).choose (2 * j + 2) :=
    Nat.choose_succ_succ' _ _
  have A : (M + j + 1 + 1) * (M + j + 1).choose (2 * j) = ((M + j + 1).choose (2 * j) + (M + j + 1).choose (2 * j + 1)) * (2 * j + 1) := by
    rw [← P0]; exact Nat.add_one_mul_choose_eq _ _
  have hA : ((M : ℚ) + j + 1 + 1) * ((M + j + 1).choose (2 * j) : ℚ) = (((M + j + 1).choose (2 * j) : ℚ) + (M + j + 1).choose (2 * j + 1)) * (2 * (j : ℚ) + 1) := by
    exact_mod_cast A
  have R1 : ((M + j + 1 + 1 + 1).choose (2 * j + 2) : ℚ) = (M + j + 1).choose (2 * j) + 2 * (M + j + 1).choose (2 * j + 1) + (M + j + 1).choose (2 * j + 2) := by
    rw [P2, P0, P1]; push_cast; ring
  unfold u
  rw [show M + 2 + (j + 1) = M + j + 1 + 1 + 1 by omega, show M + (j + 1) = M + j + 1 by omega,
    show M + 1 + (j + 1) = M + j + 1 + 1 by omega, show M + 1 + j = M + j + 1 by omega,
    show 2 * (j + 1) = 2 * j + 2 by omega, R1, P1]
  push_cast
  apply mul_left_cancel₀ (show (2 * (j : ℚ) + 1) ≠ 0 by positivity)
  linear_combination (-3 * (catalan (j + 1) : ℚ)) * hA + (2 * (M : ℚ) + 3) * ((M + j + 1).choose (2 * j) : ℚ) * cat_q j

theorem pad (N L : ℕ) (h : N < L) :
    ∑ k ∈ Finset.range L, u N k * (1 / 2) ^ k = c N :=
  (Finset.sum_subset (Finset.range_subset_range.2 h) fun x _ hx => by
    rw [Finset.mem_range] at hx
    rw [u_eq_zero N x (by omega), zero_mul]).symm

theorem crec (M : ℕ) :
    ((M : ℚ) + 3) * c (M + 2) - 2 * (2 * (M : ℚ) + 3) * c (M + 1) + (M : ℚ) * c M = 0 := by
  have T : ∀ L : ℕ, ((M : ℚ) + 3) * ∑ k ∈ Finset.range (L + 1), u (M + 2) k * (1 / 2) ^ k
      + (M : ℚ) * ∑ k ∈ Finset.range (L + 1), u M k * (1 / 2) ^ k
      = 2 * (2 * (M : ℚ) + 3) * ∑ k ∈ Finset.range (L + 1), u (M + 1) k * (1 / 2) ^ k
        - (2 * (M : ℚ) + 3) * u (M + 1) L * (1 / 2) ^ L := by
    intro L
    induction L with
    | zero => norm_num [u, catalan_zero]; ring
    | succ L ih =>
      rw [Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ _ (L + 1)]
      linear_combination ih + (1 / 2 : ℚ) ^ (L + 1) * pw M L
  have h := T (M + 2)
  rw [u_eq_zero (M + 1) (M + 2) (by omega), pad (M + 2) (M + 2 + 1) (by omega),
    pad (M + 1) (M + 2 + 1) (by omega), pad M (M + 2 + 1) (by omega)] at h
  linear_combination h

theorem bc (N : ℕ) : b (N + 1) = c N := by
  unfold b
  rw [if_neg (show ¬ (N + 1 = 0) by omega)]
  unfold c
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  unfold u
  rw [show N + 1 - 1 + k = N + k by omega, show N + 1 - 1 - k = N - k by omega,
    Nat.choose_symm_of_eq_add (show N + k = (N - k) + 2 * k by omega)]

end P1A289683

open OMA.S_oeis_a289683 P1A289683 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289683.main := by
  intro n hn
  rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
  · subst h
    norm_num [a, b, Finset.sum_range_succ, catalan_zero, catalan_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    unfold a
    rw [bc (m + 2), bc (m + 1), bc m]
    simp only [Nat.factorial_succ]
    push_cast
    linear_combination ((m : ℚ) + 1) * (m.factorial : ℚ) * ((m : ℚ) + 2) * crec m
