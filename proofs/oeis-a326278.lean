import OMAStatements.S_oeis_a326278
import Mathlib

-- Problem: OEIS A326278, the number of ordered pairs of edges on n vertices that are not
-- nesting (or not crossing). Conjectures of Colin Barker: a(n) = n(3 - 4n + n^3)/6 and the
-- recurrence of order 5.
-- Statement: statements/oeis-a326278.lean (declaration OMA.S_oeis_a326278.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)

namespace OMA.A326278

open OMA.S_oeis_a326278 Finset

/-- The polynomial C(n,4) as a rational number. -/
def T (n : ℕ) : ℚ := n * (n - 1) * (n - 2) * (n - 3) / 24

/-- The fourfold sum over `range n`. -/
def S4 (n : ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, H a b c d

lemma rev3 (n : ℕ) (F : ℕ → ℕ → ℕ → ℚ) :
    ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n, F x y z
      = ∑ z ∈ range n, ∑ y ∈ range n, ∑ x ∈ range n, F x y z := by
  rw [sum_comm]
  rw [sum_congr rfl fun y _ => sum_comm]
  rw [sum_comm]

lemma swap24 (n : ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℚ) : S4 n H = S4 n (fun a d c b => H a b c d) := by
  unfold S4
  exact sum_congr rfl fun a _ => rev3 n (fun b c d => H a b c d)

lemma swapBlocks (n : ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℚ) : S4 n H = S4 n (fun c d a b => H a b c d) := by
  unfold S4
  rw [sum_congr rfl fun a _ => sum_comm]
  rw [sum_comm]
  rw [sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm]
  rw [sum_congr rfl fun c _ => sum_comm]

lemma toChain (n : ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℚ) :
    S4 n H = ∑ b ∈ range n, ∑ d ∈ range n, ∑ c ∈ range n, ∑ a ∈ range n, H a b c d := by
  unfold S4
  rw [sum_comm]
  exact sum_congr rfl fun b _ => rev3 n (fun a c d => H a b c d)

lemma restrict (n y : ℕ) (hy : y ≤ n) (g : ℕ → ℚ) :
    ∑ x ∈ range n, (if x < y then g x else 0) = ∑ x ∈ range y, g x := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  omega

lemma sum1 (m : ℕ) : ∑ x ∈ range m, (x : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih]; ring

lemma sum2 (m : ℕ) : ∑ x ∈ range m, ((x : ℚ) * (x - 1) / 2) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih]; ring

lemma sum3 (m : ℕ) :
    ∑ x ∈ range m, ((x : ℚ) * (x - 1) * (x - 2) / 6) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih]; ring

/-- The number of chains a < c < d < b below n. -/
lemma chain4 (n : ℕ) :
    ∑ b ∈ range n, ∑ d ∈ range n, ∑ c ∈ range n, ∑ a ∈ range n,
      (if a < c ∧ c < d ∧ d < b then (1 : ℚ) else 0) = T n := by
  have h1 : ∀ b ∈ range n, ∀ d ∈ range n, ∀ c ∈ range n,
      ∑ a ∈ range n, (if a < c ∧ c < d ∧ d < b then (1 : ℚ) else 0)
        = if c < d then (if d < b then (c : ℚ) else 0) else 0 := by
    intro b _ d _ c hc
    simp only [ite_and]
    rw [restrict n c (mem_range.mp hc).le]
    split_ifs <;> simp
  have h2 : ∀ b ∈ range n, ∀ d ∈ range n,
      ∑ c ∈ range n, (if c < d then (if d < b then (c : ℚ) else 0) else 0)
        = if d < b then (d : ℚ) * (d - 1) / 2 else 0 := by
    intro b _ d hd
    rw [restrict n d (mem_range.mp hd).le]
    by_cases h : d < b
    · simp only [if_pos h]
      exact sum1 d
    · simp only [if_neg h, sum_const_zero]
  have h3 : ∀ b ∈ range n,
      ∑ d ∈ range n, (if d < b then (d : ℚ) * (d - 1) / 2 else 0)
        = (b : ℚ) * (b - 1) * (b - 2) / 6 := by
    intro b hb
    rw [restrict n b (mem_range.mp hb).le]
    exact sum2 b
  unfold T
  rw [← sum3 n]
  refine sum_congr rfl fun b hb => ?_
  rw [← h3 b hb]
  refine sum_congr rfl fun d hd => ?_
  rw [← h2 b hb d hd]
  exact sum_congr rfl fun c hc => h1 b hb d hd c hc

lemma pairs (n : ℕ) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if a < b then (1 : ℚ) else 0) = n * (n - 1) / 2 := by
  rw [sum_comm, ← sum1 n]
  refine sum_congr rfl fun b hb => ?_
  rw [restrict n b (mem_range.mp hb).le]
  simp

lemma pat1 (n : ℕ) :
    S4 n (fun a b c d => if a < c ∧ c < d ∧ d < b then (1 : ℚ) else 0) = T n := by
  rw [toChain, chain4]

lemma pat3 (n : ℕ) :
    S4 n (fun a b c d => if a < c ∧ c < b ∧ b < d then (1 : ℚ) else 0) = T n := by
  rw [swap24, pat1]

lemma pat0 (n : ℕ) :
    S4 n (fun a b c d => (if a < b then (1 : ℚ) else 0) * (if c < d then 1 else 0))
      = (n * (n - 1) / 2) ^ 2 := by
  unfold S4
  simp only [← mul_sum, ← sum_mul]
  rw [pairs]
  ring

lemma S4_sub (n : ℕ) (H1 H2 : ℕ → ℕ → ℕ → ℕ → ℚ) :
    S4 n (fun a b c d => H1 a b c d - H2 a b c d) = S4 n H1 - S4 n H2 := by
  unfold S4
  simp only [sum_sub_distrib]

lemma card_S4 (n : ℕ) (R : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred R] :
    (((range n ×ˢ range n ×ˢ range n ×ˢ range n).filter R).card : ℚ)
      = S4 n (fun a b c d => if R (a, b, c, d) then 1 else 0) := by
  unfold S4
  rw [card_filter]
  push_cast
  simp only [sum_product]

lemma nesting_val (n : ℕ) :
    (notNesting n : ℚ) = (n * (n - 1) / 2) ^ 2 - 2 * T n := by
  unfold notNesting
  rw [card_S4]
  have hpt : ∀ a b c d : ℕ,
      (if (a < b ∧ c < d ∧ ¬ (a < c ∧ c < d ∧ d < b) ∧ ¬ (c < a ∧ a < b ∧ b < d)) then (1 : ℚ) else 0)
        = (if a < b then (1 : ℚ) else 0) * (if c < d then 1 else 0)
          - (if a < c ∧ c < d ∧ d < b then (1 : ℚ) else 0)
          - (if c < a ∧ a < b ∧ b < d then (1 : ℚ) else 0) := by
    intro a b c d
    split_ifs <;> (try omega) <;> norm_num
  simp only [hpt]
  rw [S4_sub, S4_sub, pat0, pat1, swapBlocks, pat1]
  ring

lemma crossing_val (n : ℕ) :
    (notCrossing n : ℚ) = (n * (n - 1) / 2) ^ 2 - 2 * T n := by
  unfold notCrossing
  rw [card_S4]
  have hpt : ∀ a b c d : ℕ,
      (if (a < b ∧ c < d ∧ ¬ (a < c ∧ c < b ∧ b < d) ∧ ¬ (c < a ∧ a < d ∧ d < b)) then (1 : ℚ) else 0)
        = (if a < b then (1 : ℚ) else 0) * (if c < d then 1 else 0)
          - (if a < c ∧ c < b ∧ b < d then (1 : ℚ) else 0)
          - (if c < a ∧ a < d ∧ d < b then (1 : ℚ) else 0) := by
    intro a b c d
    split_ifs <;> (try omega) <;> norm_num
  simp only [hpt]
  rw [S4_sub, S4_sub, pat0, pat3, swapBlocks, pat3]
  ring

end OMA.A326278

open OMA.A326278 OMA.S_oeis_a326278

theorem OMA.solution : type_of% @OMA.S_oeis_a326278.main := by
  refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩
  · qify
    rw [nesting_val]
    unfold T
    ring
  · exact_mod_cast (crossing_val n).trans (nesting_val n).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    apply Int.cast_injective (α := ℚ)
    push_cast [nesting_val, T]
    ring
