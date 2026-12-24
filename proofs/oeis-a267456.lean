import OMAStatements.S_oeis_a267456
import Mathlib

open OMA.S_oeis_a267456

private def live (t : ℕ) (i : ℤ) : Prop :=
    (t = 0 ∧ (i = 0)) ∨
    (t = 1 ∧ (i ≠ -1 ∧ i ≠ 1)) ∨
    (2 ≤ t ∧ t % 2 = 0 ∧ ((-(t : ℤ) ≤ i ∧ i ≤ t ∧ (((i + (t : ℤ)) % 2 = 0 ∧ ¬(i = -(t : ℤ) ∨ i = (t : ℤ))) ∨ (¬((i + (t : ℤ)) % 2 = 0) ∧ (i = -(t : ℤ) ∨ i = (t : ℤ))))) ∨ ((i < -(t : ℤ) ∨ (t : ℤ) < i)))) ∨
    (2 ≤ t ∧ t % 2 = 1 ∧ ((-(t : ℤ) ≤ i ∧ i ≤ t ∧ (((i + (t : ℤ)) % 2 = 1 ∧ ¬(i = -(t : ℤ) + 1 ∨ i = (t : ℤ) - 1)) ∨ (¬((i + (t : ℤ)) % 2 = 1) ∧ (i = -(t : ℤ) + 1 ∨ i = (t : ℤ) - 1)))) ∨ ((i < -(t : ℤ) ∨ (t : ℤ) < i))))

private lemma table (l c r : Bool) :
    eca 133 l c r = true ↔ (l = false ∧ r = false) ∨ (l = true ∧ c = true ∧ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 4000000 in
private lemma state_iff (t : ℕ) (i : ℤ) : state t i = true ↔ live t i := by
  induction t generalizing i with
  | zero => simp [state, live]
  | succ t ih =>
    rw [state, table]
    simp only [Bool.eq_false_iff, ne_eq, ih]
    rcases Nat.lt_or_ge t 2 with h | h
    · simp only [live]
      interval_cases t <;> omega
    · simp only [live, eq_false (show ¬ t = 0 by omega), eq_false (show ¬ t = 1 by omega), eq_false (show ¬ t + 1 = 0 by omega), eq_false (show ¬ t + 1 = 1 by omega), eq_true (show 2 ≤ t by omega), eq_true (show 2 ≤ t + 1 by omega), false_and, false_or, true_and]
      omega

private lemma aval (t : ℕ) : (a t : ℤ) =
    ∑ k ∈ Finset.range (2 * t + 1), (if state t ((k : ℤ) - t) then (10 : ℤ) ^ (2 * t - k) else 0) := by
  unfold a; push_cast; rfl

private lemma geometricParity (b : ℤ) (t p : ℕ) (hp : p ≤ 1) :
    (b ^ 2 - 1) * ∑ k ∈ Finset.range (2*t+1),
      (if k % 2 = p then b ^ (2*t-k) else 0) =
    b ^ (2*t+2-p) - b ^ p := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    interval_cases p <;> norm_num
  | succ t ih =>
    have shift : (∑ k ∈ Finset.range (2*t+1), if k % 2 = p then b^(2*(t+1)-k) else 0) =
        b^2 * ∑ k ∈ Finset.range (2*t+1), if k % 2 = p then b^(2*t-k) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have ht := Finset.mem_range.mp hk
      rw [show 2*(t+1)-k = 2*t-k+2 by omega, pow_add]
      split_ifs <;> ring
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, shift, show (2*t+1)%2=1 by omega,
      show (2*t+1+1)%2=0 by omega, show 2*(t+1)-(2*t+1)=1 by omega,
      show 2*(t+1)-(2*t+1+1)=0 by omega,
      show 2*(t+1)+2-p = (2*t+2-p)+2 by omega, pow_add]
    interval_cases p <;> norm_num at * <;> linear_combination b^2 * ih

private lemma wsumg (n : ℕ) (f g : ℕ → ℤ) (E : Finset ℕ)
    (hE : E ⊆ Finset.range n) (h : ∀ k < n, k ∉ E → f k = g k) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range n, g k + ∑ k ∈ E, (f k - g k) := by
  rw [Finset.sum_subset hE (fun k hk hkE => by rw [h k (Finset.mem_range.mp hk) hkE]; ring),
    Finset.sum_sub_distrib]
  ring

private lemma row (p t : ℕ) (hp : p ≤ 1) (ht : 2 ≤ t) (hq : t % 2 = p) :
    990 * 10 ^ p * (a t : ℤ) = 10 ^ (2 * t + 1) - 10 ^ (2 * p + 3) := by
  have key := wsumg (2 * t + 1) (fun k => if state t ((k : ℤ) - t) then (10 : ℤ) ^ (2 * t - k) else 0)
    (fun k => if k % 2 = p then (10 : ℤ) ^ (2 * t - k) else 0) ({p, 2 * t - p} : Finset ℕ)
    (by intro k hk; simp at hk ⊢ <;> omega)
    (by
      intro k hk hkE
      have hs : state t ((k : ℤ) - t) = true ↔ k % 2 = p := by
        rw [state_iff]; unfold live; simp at hkE; push_cast <;> omega
      by_cases hk2 : k % 2 = p
      · simp [hs.mpr hk2, hk2]
      · have hf : state t ((k : ℤ) - t) = false := by
          rw [Bool.eq_false_iff]; intro hh; exact hk2 (hs.mp hh)
        simp [hf, hk2])
  rw [Finset.sum_insert (by simp <;> omega), Finset.sum_singleton] at key
  have h0 : state t (((p : ℕ) : ℤ) - t) = false := by
    rw [Bool.eq_false_iff]; intro hh; rw [state_iff] at hh; unfold live at hh; push_cast at hh <;> omega
  have h1 : state t (((2 * t - p : ℕ) : ℤ) - t) = false := by
    rw [Bool.eq_false_iff]; intro hh; rw [state_iff] at hh; unfold live at hh; push_cast at hh <;> omega
  have p0 : p % 2 = p := by omega
  have p1 : (2 * t - p) % 2 = p := by omega
  simp only [h0, p0, h1, p1, Bool.false_eq_true, ↓reduceIte] at key
  have g := geometricParity 10 t p hp
  have q0 : (10 : ℤ) ^ p * (10 : ℤ) ^ (2 * t - p) = (10 : ℤ) ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  have q1 : (10 : ℤ) ^ (2 * t - (2 * t - p)) = (10 : ℤ) ^ p := by
    congr 1; omega
  have q2 : (10 : ℤ) ^ p * (10 : ℤ) ^ (2 * t + 2 - p) = (10 : ℤ) ^ (2 * t + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [aval]
  linear_combination 990 * 10 ^ p * key + 10 * 10 ^ p * g - 990 * q0 - 990 * 10 ^ p * q1 + 10 * q2

private lemma vals : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 100 ∧ a 3 = 1000 ∧ a 4 = 1010100 ∧ a 5 = 10101000 := by
  have h2 := row 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h3 := row 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h4 := row 0 4 (by norm_num) (by norm_num) (by norm_num)
  have h5 := row 1 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2 h3 h4 h5
  exact ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩

private lemma recur (n : ℕ) (hn : 5 < n) : (a n : ℤ) = (10001 : ℤ) * a (n - 2) + (-10000 : ℤ) * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h0 := row 0 (2 * k + 6) (by norm_num) (by omega) (by omega)
    have h2 := row 0 (2 * k + 4) (by norm_num) (by omega) (by omega)
    have h4 := row 0 (2 * k + 2) (by norm_num) (by omega) (by omega)
    apply mul_left_cancel₀ (show (990 : ℤ) ≠ 0 by norm_num)
    linear_combination h0 - 10001 * h2 + 10000 * h4
  · have h0 := row 1 (2 * k + 1 + 6) (by norm_num) (by omega) (by omega)
    have h2 := row 1 (2 * k + 1 + 4) (by norm_num) (by omega) (by omega)
    have h4 := row 1 (2 * k + 1 + 2) (by norm_num) (by omega) (by omega)
    apply mul_left_cancel₀ (show (9900 : ℤ) ≠ 0 by norm_num)
    linear_combination h0 - 10001 * h2 + 10000 * h4

open PowerSeries in
private lemma gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = ((1 + 10 * X) * (1 - 9901 * X ^ 2 + 20000 * X ^ 4) : PowerSeries ℤ) := by
  set F : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hF
  have product : F * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = F + (-10001 : ℤ) • (F * X ^ 2) + (10000 : ℤ) • (F * X ^ 4) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : ((1 + 10 * X) * (1 - 9901 * X ^ 2 + 20000 * X ^ 4) : PowerSeries ℤ) = (1 : ℤ) • X ^ 0 + (10 : ℤ) • X ^ 1 + (-9901 : ℤ) • X ^ 2 + (-99010 : ℤ) • X ^ 3 + (20000 : ℤ) • X ^ 4 + (200000 : ℤ) • X ^ 5 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [product, rhs]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow, smul_eq_mul]
  by_cases h : 5 < n
  · have hr := recur n (by omega)
    split_ifs <;> omega
  · interval_cases n <;> simp [vals]

theorem OMA.solution : type_of% @OMA.S_oeis_a267456.main := by
  exact ⟨fun n hn => by have := recur n hn; linarith, gf⟩
