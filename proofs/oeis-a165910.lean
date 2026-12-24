import OMAStatements.S_oeis_a165910
import Mathlib

/-! Proof for OEIS A165910. For `attach s t`, with `len` the number of nodes, `sd` the sum of the
depths and `dd` the sum of the distances over ordered pairs of nodes:
`len = len s + len t`, `sd = sd s + sd t + len t`,
`dd = dd s + dd t + 2 (sd s len t + len s len t + len s sd t)`.
So along the Fibonacci trees `N = len`, `S = sd`, `W = dd / 2` satisfy
`N(j+2) = N(j+1) + N(j)`, `S(j+2) = S(j+1) + S(j) + N(j)`,
`W(j+2) = W(j+1) + W(j) + S(j+1) N(j) + N(j+1) N(j) + N(j+1) S(j)`.
For any sequences with these recurrences (any initial values), `W` satisfies the linear
recurrence with characteristic polynomial `(1 - x - x^2)(1 + x)^2(1 - 3x + x^2)^2` (reversed):
expressing `W(j+2), ..., W(j+8)` in terms of `N(j), N(j+1), S(j), S(j+1), W(j), W(j+1)` this is a
polynomial identity. The g.f. follows by comparing coefficients.
Credit: K. Viswanathan Iyer, K. R. Udaya Kumar Reddy -/

namespace OMA.P165910
open OMA.S_oeis_a165910

def len (t : Tree) : ℕ := (nodes t).length
def sd (t : Tree) : ℕ := ((nodes t).map (depth t)).sum
def dd (t : Tree) : ℕ := ((nodes t).map fun u => ((nodes t).map fun v => dist t u v).sum).sum

lemma cross (L M : List (List Bool)) (f g : List Bool → ℕ) :
    (L.map fun p => (M.map fun q => f p + 1 + g q).sum).sum =
      (L.map f).sum * M.length + L.length * M.length + L.length * (M.map g).sum := by
  have hM : ∀ x, (M.map fun q => f x + 1 + g q).sum = (f x + 1) * M.length + (M.map g).sum := by
    intro x
    induction M with
    | nil => simp
    | cons y M ihM => simp only [List.map_cons, List.sum_cons, ihM, List.length_cons]; ring
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, hM]
    ring

lemma len_attach (s t : Tree) : len (.attach s t) = len s + len t := by
  simp [len, nodes]

lemma sd_attach (s t : Tree) : sd (.attach s t) = sd s + sd t + len t := by
  simp only [sd, len, nodes, List.map_append, List.sum_append, List.map_map, Function.comp_def, depth]
  rw [List.sum_map_add]; simp; ring

lemma dd_attach (s t : Tree) :
    dd (.attach s t) = dd s + dd t + 2 * (sd s * len t + len s * len t + len s * sd t) := by
  simp only [dd, sd, len, nodes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    OMA.S_oeis_a165910.dist]
  rw [List.sum_map_add, List.sum_map_add, cross, cross]
  ring

lemma fib_rec (j : ℕ) : fibTree (j + 2) = .attach (fibTree (j + 1)) (fibTree j) := rfl

lemma dd_even (j : ℕ) : 2 ∣ dd (fibTree j) ∧ 2 ∣ dd (fibTree (j + 1)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    rw [fib_rec, dd_attach]
    exact dvd_add (dvd_add ih.2 ih.1) (dvd_mul_right 2 _)

noncomputable def Nq (j : ℕ) : ℚ := len (fibTree j)
noncomputable def Sq (j : ℕ) : ℚ := sd (fibTree j)
noncomputable def Wq (j : ℕ) : ℚ := (dd (fibTree j) : ℚ) / 2

lemma hNq (i : ℕ) : Nq (i + 2) = Nq (i + 1) + Nq i := by
  simp only [Nq]; rw [fib_rec, len_attach]; push_cast; ring

lemma hSq (i : ℕ) : Sq (i + 2) = Sq (i + 1) + Sq i + Nq i := by
  simp only [Sq, Nq]; rw [fib_rec, sd_attach]; push_cast; ring

lemma hWq (i : ℕ) : Wq (i + 2) = Wq (i + 1) + Wq i + Sq (i + 1) * Nq i + Nq (i + 1) * Nq i +
    Nq (i + 1) * Sq i := by
  simp only [Wq, Sq, Nq]; rw [fib_rec, dd_attach]; push_cast; ring

lemma a_eq (k : ℕ) : (a k : ℚ) = Wq (k + 1) := by
  unfold a wiener Wq
  change ((dd (fibTree (k + 1)) / 2 : ℕ) : ℚ) = _
  rw [Nat.cast_div (dd_even (k + 1)).1 (by norm_num)]
  norm_num

lemma as : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 18 ∧ a 4 = 62 ∧ a 5 = 210 ∧ a 6 = 666 ∧ a 7 = 2063 := by
  decide

lemma key (N S W : ℕ → ℚ) (hN : ∀ i, N (i + 2) = N (i + 1) + N i)
    (hS : ∀ i, S (i + 2) = S (i + 1) + S i + N i)
    (hW : ∀ i, W (i + 2) = W (i + 1) + W i + S (i + 1) * N i + N (i + 1) * N i + N (i + 1) * S i)
    (j : ℕ) : W (j + 8) = 5 * W (j + 7) - 3 * W (j + 6) - 14 * W (j + 5) + 10 * W (j + 4) +
      14 * W (j + 3) - 5 * W (j + 2) - 3 * W (j + 1) + W j := by
  linear_combination (-S (j + 1)) * hN j + (3 * N (j + 2) - 2 * N (j + 3) + 2 * S (j + 1) + 3 * S (j + 2)) * hN (j + 1) + (-3 * N (j + 2) + 3 * N (j + 3) + N (j + 4) - 4 * S (j + 2) + S (j + 3)) * hN (j + 2) + (-5 * N (j + 3) - 2 * N (j + 4) - N (j + 5) - 4 * S (j + 3) - 5 * S (j + 4)) * hN (j + 3) + (3 * N (j + 4) - N (j + 5) + N (j + 6) + 2 * S (j + 4) - S (j + 5)) * hN (j + 4) + (N (j + 6) + S (j + 6)) * hN (j + 5) + (-N (j + 1)) * hS j + (N (j + 2) + 2 * N (j + 3)) * hS (j + 1) + (5 * N (j + 3) - 4 * N (j + 4)) * hS (j + 2) + (-N (j + 4) - 4 * N (j + 5)) * hS (j + 3) + (-3 * N (j + 5) + 2 * N (j + 6)) * hS (j + 4) + (N (j + 6)) * hS (j + 5) + hW j - 4 * hW (j + 1) + 10 * hW (j + 3) - 4 * hW (j + 5) + hW (j + 6)
end OMA.P165910

open PowerSeries OMA.P165910 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165910.main := by
  have hD : ((1 - X ^ 2 - X) * (1 + X) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2 : PowerSeries ℚ) =
      1 - C (5 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 + C (14 : ℚ) * X ^ 3 - C (10 : ℚ) * X ^ 4 -
        C (14 : ℚ) * X ^ 5 + C (5 : ℚ) * X ^ 6 + C (3 : ℚ) * X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  have hN : (X * (1 - X + X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ) =
      X ^ 1 - X ^ 2 + X ^ 3 - C (2 : ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext m
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mk, mul_left_comm _ (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge m 8 with hm | hm
  · interval_cases m <;> norm_num [as]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 8 := ⟨m - 8, by omega⟩
    simp (disch := omega) [Nat.add_sub_assoc, a_eq]
    linear_combination key Nq Sq Wq hNq hSq hWq (j + 1)

