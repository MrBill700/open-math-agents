import OMAStatements.S_oeis_a284483
-- oeis-a284483: shorter proof (3x3 window; one step lemma a(n+2) = a n + 11*10^(n+1) gives all)
-- Credit: @yongukpark
-- Idea: every stage is constant outside the 3x3 window, so the plane is a periodic
-- background; the step lemma gives closed forms and the recurrence by induction.

namespace OMA.S_oeis_a284483

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 then
    (s.2.getD (p.2 + 1).toNat 0).testBit (p.1 + 1).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range 5).all fun i => (List.range 5).all fun j =>
    let p : ℤ × ℤ := (i - 2, j - 2)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · have := h.2 (x + 2).toNat (by omega) (y + 2).toNat (by omega)
    rwa [show ((x + 2).toNat : ℤ) - 2 = x by omega,
      show ((y + 2).toNat : ℤ) - 2 = y by omega, eq_comm] at this
  · simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, dout, h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, [0, 2, 0]), (true, [5, 0, 5]), (true, [2, 7, 2]), (true, [5, 2, 5]), (true, [2, 5, 2])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 2

lemma hok : ((List.range 3).all fun i => (List.range 3).all fun j =>
    decode (stages.getD 0 default) (i - 1, j - 1) == decide (((i : ℤ) - 1, (j : ℤ) - 1) = (0, 0))) ∧
    ∀ i < 5, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
  decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    have h := hok.1
    simp only [beq_iff_eq, List.all_eq_true, List.mem_range] at h
    by_cases hw : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1
    · have := h (x + 1).toNat (by omega) (y + 1).toNat (by omega)
      rwa [show ((x + 1).toNat : ℤ) - 1 = x by omega, show ((y + 1).toNat : ℤ) - 1 = y by omega,
        eq_comm] at this
    · rw [dout _ _ _ (by omega)]
      simp [state, ix, stages]
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok.2 (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)) : state t p = true := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rcases Nat.mod_two_eq_zero_or_one (t - 3) with h | h <;> rw [h] <;> rfl

lemma vals : ∀ n ≤ 5, a n = [1, 0, 111, 1101, 11110, 111101].getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n (-(d : ℤ), 0) then 10 ^ d else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
  congr 2
  push_cast [show d ≤ n by omega]
  ring

lemma rel (n : ℕ) (hn : 3 ≤ n) : a (n + 2) = a n + 11 * 10 ^ (n + 1) := by
  rw [low_form, low_form, show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add,
    period n hn]
  congr 1
  have h : ∀ j ∈ Finset.range 2,
      (if state n (-((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 1 + j) else 0) = 10 ^ (n + 1 + j) := by
    intro j _
    rw [if_pos (outside n hn (-((n + 1 + j : ℕ) : ℤ), 0) (by dsimp only; omega))]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

lemma cf (m : ℕ) : 9 * (a (3 + 2 * m) : ℚ) = 10 ^ (4 + 2 * m) - 91 ∧
    9 * (a (4 + 2 * m) : ℚ) = 10 ^ (5 + 2 * m) - 10 := by
  induction m with
  | zero => norm_num [vals]
  | succ m ih =>
    have h1 : (a (3 + 2 * (m + 1)) : ℚ) = a (3 + 2 * m) + 11 * 10 ^ (3 + 2 * m + 1) := by
      rw [show 3 + 2 * (m + 1) = 3 + 2 * m + 2 by ring]; exact_mod_cast rel _ (by omega)
    have h2 : (a (4 + 2 * (m + 1)) : ℚ) = a (4 + 2 * m) + 11 * 10 ^ (4 + 2 * m + 1) := by
      rw [show 4 + 2 * (m + 1) = 4 + 2 * m + 2 by ring]; exact_mod_cast rel _ (by omega)
    exact ⟨by linear_combination 9 * h1 + ih.1, by linear_combination 9 * h2 + ih.2⟩

lemma rec6 (k : ℕ) : (a (k + 6) : ℤ) = 10 * a (k + 5) + a (k + 4) - 10 * a (k + 3) := by
  have h1 : (a (k + 6) : ℤ) = a (k + 4) + 11 * 10 ^ (k + 5) := by
    exact_mod_cast rel (k + 4) (by omega)
  have h2 : (a (k + 5) : ℤ) = a (k + 3) + 11 * 10 ^ (k + 4) := by
    exact_mod_cast rel (k + 3) (by omega)
  linear_combination h1 - 10 * h2

open PowerSeries in
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - 10 * X + 110 * X ^ 2 + X ^ 3 - 11 * X ^ 4 + 10 * X ^ 5)) * (((1 - X) * (1 + X) * (1 - 10 * X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X) * (1 + X) * (1 - 10 * X)) : ℚ⟦X⟧) = 1 - 10 * X ^ 1 - X ^ 2 + 10 * X ^ 3 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num [vals]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr : (a (m + 6) : ℚ) = 10 * a (m + 5) + a (m + 4) - 10 * a (m + 3) := by
      exact_mod_cast rec6 m
    simp at hr ⊢
    linear_combination hr

theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  refine ⟨gf0, fun n hn he => ?_, fun n hn ho => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 2 * m := ⟨(n - 4) / 2, by have := Nat.even_iff.mp he; omega⟩
    linear_combination (1 / 9 : ℚ) * (cf m).2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * m := ⟨(n - 3) / 2, by have := Nat.odd_iff.mp ho; omega⟩
    linear_combination (1 / 9 : ℚ) * (cf m).1
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simpa using rec6 k

end OMA.S_oeis_a284483

theorem OMA.solution : type_of% @OMA.S_oeis_a284483.main :=
  OMA.S_oeis_a284483.conj
