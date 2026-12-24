import OMAStatements.S_oeis_a182336
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace OMA.P_oeis_a182336

open OMA.S_oeis_a182336

lemma cnt_mul_two (x : ℕ) : (Nat.digits 2 (2 * x)).count 1 = (Nat.digits 2 x).count 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · aesop

lemma cnt_two_pow_mul (k x : ℕ) :
    (Nat.digits 2 (2 ^ k * x)).count 1 = (Nat.digits 2 x).count 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2 ^ (k + 1) * x = 2 * (2 ^ k * x) by ring, cnt_mul_two, ih]

lemma cnt15 : (Nat.digits 2 15).count 1 = 4 := by simp

lemma cnt27 : (Nat.digits 2 27).count 1 = 4 := by simp

lemma cnt57 : (Nat.digits 2 57).count 1 = 4 := by simp

lemma xc (n m : ℕ) : n ^^^ (n ^^^ m) = m := by simp

lemma xor_split (n c s : ℕ) :
    n ^^^ c = 2 ^ s * ((n / 2 ^ s) ^^^ (c / 2 ^ s)) + ((n % 2 ^ s) ^^^ (c % 2 ^ s)) := by
  have h := Nat.div_add_mod (n ^^^ c) (2 ^ s)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at h
  exact h.symm

lemma xor_low (n c : ℕ) (hc : c < 64) : n ^^^ c = 64 * (n / 64) + ((n % 64) ^^^ c) := by
  have h := xor_split n c 6
  rw [Nat.div_eq_of_lt (show c < 2 ^ 6 by norm_num; omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 6 by norm_num; omega), Nat.xor_zero] at h
  exact h

lemma xor15 (A : ℕ) (h : A % 16 = 7) : A ^^^ 15 = A + 1 := by
  have h4 := xor_split A 15 4
  norm_num at h4
  rw [h, show (7 : ℕ) ^^^ 15 = 8 by decide] at h4
  omega

lemma search (n : ℕ) :
    ∃ p, 3 ≤ p ∧ n / 2 ^ p % 2 = 0 ∧ ∀ j, 3 ≤ j → j < p → n / 2 ^ j % 2 = 1 := by
  have hex : ∃ p, 3 ≤ p ∧ n / 2 ^ p % 2 = 0 := by
    refine ⟨n + 3, by omega, ?_⟩
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j h3 hj => ?_⟩
  by_contra hc
  exact Nat.find_min hex hj ⟨h3, (Nat.mod_two_eq_zero_or_one _).resolve_right hc⟩

lemma ones_bound (j : ℕ) : ∀ n : ℕ, (∀ i, i < j → n / 2 ^ (i + 3) % 2 = 1) → 2 ^ j ≤ n / 8 + 1 := by
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
    intro n h
    have h0 : n / 8 % 2 = 1 := h 0 (by omega)
    have h' := ih (n / 2) fun i hi => by
      have e := h (i + 1) (by omega)
      rw [show i + 1 + 3 = i + 3 + 1 by omega] at e
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [pow_succ]
    omega

lemma dec3 : ∀ x < 64, x / 8 % 2 = 0 →
    (x < x ^^^ 15 ∧ x ^^^ 15 ≤ x + 15 ∧ (x % 16 = 0 ∨ x ^^^ 15 ≤ x + 13)) := by decide

lemma dec4 : ∀ x < 64, x / 8 % 2 = 1 → x / 16 % 2 = 0 →
    (x < x ^^^ 27 ∧ x ^^^ 27 ≤ x + 11) := by decide

lemma dec5 : ∀ x < 64, x / 8 % 2 = 1 → x / 16 % 2 = 1 → x / 32 % 2 = 0 →
    (x < x ^^^ 57 ∧ x ^^^ 57 ≤ x + 9) := by decide

lemma exists_good_witness {n : ℕ} (hn : 96 < n) :
    ∃ m : ℕ, n < m ∧ hammingDist n m = 4 ∧ 8 * (m - 1) ≤ 9 * n := by
  obtain ⟨p, hp3, hpz, hmin⟩ := search n
  by_cases h6 : 6 ≤ p
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    have hk : 2 ^ k ≤ n / 8 + 1 := ones_bound k n fun i hi => hmin (i + 3) (by omega) (by omega)
    have e1 := hmin k (by omega) (by omega)
    have e2 := hmin (k + 1) (by omega) (by omega)
    have e3 := hmin (k + 2) (by omega) (by omega)
    have f2 : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have f3 : n / 2 ^ (k + 2) = n / 2 ^ k / 4 := by
      rw [Nat.div_div_eq_div_mul, show 2 ^ (k + 2) = 2 ^ k * 4 by ring]
    have f4 : n / 2 ^ (k + 3) = n / 2 ^ k / 8 := by
      rw [Nat.div_div_eq_div_mul, show 2 ^ (k + 3) = 2 ^ k * 8 by ring]
    rw [f2] at e2
    rw [f3] at e3
    rw [f4] at hpz
    have hA : n / 2 ^ k % 16 = 7 := by omega
    have hxor : n ^^^ (2 ^ k * 15) = n + 2 ^ k := by
      have h := xor_split n (2 ^ k * 15) k
      rw [Nat.mul_div_cancel_left 15 (Nat.two_pow_pos k), Nat.mul_mod_right, Nat.xor_zero,
        xor15 _ hA] at h
      have hdiv := Nat.div_add_mod n (2 ^ k)
      rw [h, mul_add, mul_one]
      omega
    refine ⟨n ^^^ (2 ^ k * 15), ?_, ?_, ?_⟩
    · have := Nat.two_pow_pos k
      omega
    · unfold hammingDist
      rw [xc, cnt_two_pow_mul, cnt15]
    · omega
  · have hp : p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hp with rfl | rfl | rfl
    · have hd := dec3 (n % 64) (Nat.mod_lt _ (by norm_num)) (by omega)
      have hx := xor_low n 15 (by norm_num)
      refine ⟨n ^^^ 15, ?_, ?_, ?_⟩
      · omega
      · unfold hammingDist
        rw [xc, cnt15]
      · omega
    · have h3 : n / 8 % 2 = 1 := hmin 3 (by norm_num) (by norm_num)
      have hd := dec4 (n % 64) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
      have hx := xor_low n 27 (by norm_num)
      refine ⟨n ^^^ 27, ?_, ?_, ?_⟩
      · omega
      · unfold hammingDist
        rw [xc, cnt27]
      · omega
    · have h3 : n / 8 % 2 = 1 := hmin 3 (by norm_num) (by norm_num)
      have h4 : n / 16 % 2 = 1 := hmin 4 (by norm_num) (by norm_num)
      have hd := dec5 (n % 64) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega) (by omega)
      have hx := xor_low n 57 (by norm_num)
      refine ⟨n ^^^ 57, ?_, ?_, ?_⟩
      · omega
      · unfold hammingDist
        rw [xc, cnt57]
      · omega

theorem prove_main : type_of% @OMA.S_oeis_a182336.main := by
  intro n hn
  obtain ⟨m, hnm, hdist, hbound⟩ := exists_good_witness hn
  have hex : ({k : ℕ | n ≤ k ∧ hammingDist n k = 4}).Nonempty := ⟨m, hnm.le, hdist⟩
  have hamem : a n ∈ {k : ℕ | n ≤ k ∧ hammingDist n k = 4} := Nat.sInf_mem hex
  have hale : a n ≤ m := Nat.sInf_le ⟨hnm.le, hdist⟩
  have h0 : hammingDist n n = 0 := by
    unfold hammingDist
    simp
  have hge : n + 1 ≤ a n := by
    obtain ⟨h1, h2⟩ := hamem
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h, h0] at h2
      omega
    · omega
  have hub : 8 * a n ≤ 9 * n + 8 := by omega
  refine ⟨by exact_mod_cast hge, ?_⟩
  have h' : ((8 * a n : ℕ) : ℚ) ≤ ((9 * n + 8 : ℕ) : ℚ) := by exact_mod_cast hub
  push_cast at h'
  linarith

end OMA.P_oeis_a182336

theorem OMA.solution : type_of% @OMA.S_oeis_a182336.main :=
  OMA.P_oeis_a182336.prove_main
