import OMAStatements.S_oeis_a267257

open OMA.S_oeis_a267257

namespace Cyc

lemma sweep_rep (x : Bool) (m : ℕ) (t : List Bool) :
    sweep x x (List.replicate m x ++ t) = List.replicate m (update x x x) ++ sweep x x t := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, sweep, ih]

lemma nxt (n m : ℕ) (x : Bool) (t : List Bool) (h : row n = (x, List.replicate m x ++ t)) :
    row (n + 1) = (update x x x, List.replicate m (update x x x) ++ sweep x x (t ++ [x, x])) := by
  simp only [row, h, List.append_assoc, sweep_rep]

lemma rows (k : ℕ) :
    row (2 * k + 5) = (true, List.replicate (4 * k + 6) true ++ [false, false, false, true, false]) ∧
    row (2 * k + 6) = (false, List.replicate (4 * k + 6) false ++ [true, false, true, true, true, true, true]) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h7 : row (2 * (k + 1) + 5) = (true, List.replicate (4 * (k + 1) + 6) true ++ [false, false, false, true, false]) := by
      rw [show 2 * (k + 1) + 5 = 2 * k + 6 + 1 by omega, nxt _ _ false _ ih.2,
        show update false false false = true from rfl,
        show sweep false false ([true, false, true, true, true, true, true] ++ [false, false]) = [true, true, true, true, false, false, false, true, false] from by decide,
        show 4 * (k + 1) + 6 = 4 * k + 6 + 4 by omega, List.replicate_add (4 * k + 6) 4]
      simp only [List.append_assoc]
      rfl
    refine ⟨h7, ?_⟩
    rw [show 2 * (k + 1) + 6 = 2 * (k + 1) + 5 + 1 by omega, nxt _ _ true _ h7,
      show update true true true = false from rfl,
      show sweep true true ([false, false, false, true, false] ++ [true, true]) = [true, false, true, true, true, true, true] from by decide]

lemma getRep (m n : ℕ) (x : Bool) (t : List Bool) (h : n < m) :
    (List.replicate m x ++ t)[n]! = x := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n => simpa [List.replicate_succ] using ih n (by omega)

lemma cenOdd (k : ℕ) : centre (2 * k + 5) = 1 := by
  simp [centre, (rows k).1, getRep (4 * k + 6) (2 * k + 5) true [false, false, false, true, false] (by omega)]

lemma cenEven (k : ℕ) (hk : 1 ≤ k) : centre (2 * k + 6) = 0 := by
  simp [centre, (rows k).2, getRep (4 * k + 6) (2 * k + 6) false [true, false, true, true, true, true, true] (by omega)]

lemma cen (n : ℕ) (h : 7 ≤ n) : centre n = n % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 5 ∨ n = 2 * k + 6 := ⟨(n - 5) / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [cenOdd]; omega
  · rw [cenEven k (by omega)]; omega

lemma arec (n : ℕ) : a (n + 1) = 10 * a n + centre (n + 1) := rfl

lemma inv (m : ℕ) : 99 * a (m + 6) + 10 = 109999999 * 10 ^ m + 9 * (m % 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := cen (m + 7) (Nat.le_add_left 7 m)
    show 99 * (10 * a (m + 6) + centre (m + 7)) + 10 = 109999999 * 10 ^ (m + 1) + 9 * ((m + 1) % 2)
    rw [h, pow_succ]
    clear h
    generalize a (m + 6) = A at ih ⊢
    generalize (10 : ℕ) ^ m = T at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · have q1 : (m + 7) % 2 = 1 := by simp [Nat.add_mod, p]
      have q2 : (m + 1) % 2 = 1 := by simp [Nat.add_mod, p]
      rw [q1, q2]
      rw [p] at ih
      omega
    · have q1 : (m + 7) % 2 = 0 := by simp [Nat.add_mod, p]
      have q2 : (m + 1) % 2 = 0 := by simp [Nat.add_mod, p]
      rw [q1, q2]
      rw [p] at ih
      omega

lemma claim0 : ∀ n : ℕ, 5 < n → (a n : ℚ) = (-9 * (-1 : ℚ) ^ n + 109999999 * (2 : ℚ) ^ (n - 5) * (5 : ℚ) ^ (n - 6) - 11) / 198 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have h : (99 * (a (m + 6) : ℚ) + 10) = 109999999 * 10 ^ m + 9 * ((m % 2 : ℕ) : ℚ) := by
    exact_mod_cast inv m
  have hx : (-1 : ℚ) ^ (m + 6) = 1 - 2 * ((m % 2 : ℕ) : ℚ) := by
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), p]; norm_num
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), p]; norm_num
  have e : (109999999 : ℚ) * 2 ^ (m + 1) * 5 ^ m = 219999998 * 10 ^ m := by
    rw [pow_succ, show (10 : ℚ) = 2 * 5 by norm_num, mul_pow]; ring
  rw [show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega, eq_div_iff (by norm_num)]
  linear_combination 2 * h + 9 * hx - e

lemma conv (n : ℕ) : (1 : ℚ) * (if 0 ≤ n then (a (n - 0) : ℚ) else 0) + (-10) * (if 1 ≤ n then (a (n - 1) : ℚ) else 0) + (-1) * (if 2 ≤ n then (a (n - 2) : ℚ) else 0) + (10) * (if 3 ≤ n then (a (n - 3) : ℚ) else 0) =
      (1) * (if n = 0 then (1 : ℚ) else 0) + (1) * (if n = 1 then (1 : ℚ) else 0) + (-1) * (if n = 8 then (1 : ℚ) else 0) := by
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> norm_num [show a 0 = 1 from rfl, show a 1 = 11 from rfl, show a 2 = 111 from rfl, show a 3 = 1111 from rfl, show a 4 = 11111 from rfl, show a 5 = 111111 from rfl, show a 6 = 1111111 from rfl, show a 7 = 11111111 from rfl, show a 8 = 111111110 from rfl, show a 9 = 1111111101 from rfl]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have q1 : (a (m + 10) : ℚ) = 10 * (a (m + 9) : ℚ) + (centre (m + 10) : ℚ) := by
    exact_mod_cast (arec (m + 9) : a (m + 10) = 10 * a (m + 9) + centre (m + 10))
  have q2 : (a (m + 8) : ℚ) = 10 * (a (m + 7) : ℚ) + (centre (m + 8) : ℚ) := by
    exact_mod_cast (arec (m + 7) : a (m + 8) = 10 * a (m + 7) + centre (m + 8))
  have c : (centre (m + 10) : ℚ) = (centre (m + 8) : ℚ) := by
    rw [cen (m + 10) (by omega), cen (m + 8) (by omega)]
    congr 1
    omega
  rw [if_pos (by omega : 0 ≤ m + 10), if_pos (by omega : 1 ≤ m + 10), if_pos (by omega : 2 ≤ m + 10),
    if_pos (by omega : 3 ≤ m + 10), if_neg (by omega : ¬ (m + 10 = 0)), if_neg (by omega : ¬ (m + 10 = 1)),
    if_neg (by omega : ¬ (m + 10 = 8)), show m + 10 - 0 = m + 10 by omega, show m + 10 - 1 = m + 9 by omega,
    show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega]
  linear_combination q1 - q2 + c

end Cyc

open Cyc

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) = 1 + X - X ^ 8 := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  calc
    _ = C (1 : ℚ) * (s * X ^ 0) + C (-10 : ℚ) * (s * X ^ 1) + C (-1 : ℚ) * (s * X ^ 2) + C (10 : ℚ) * (s * X ^ 3) := by simp only [map_neg, map_one, map_ofNat] <;> ring
    _ = C (1 : ℚ) * (X ^ 0) + C (1 : ℚ) * (X ^ 1) + C (-1 : ℚ) * (X ^ 8) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, coeff_C_mul]
      simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
      exact Cyc.conv n
    _ = _ := by simp only [map_neg, map_one, map_ofNat] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267257.main :=
  ⟨claim0, gf⟩
