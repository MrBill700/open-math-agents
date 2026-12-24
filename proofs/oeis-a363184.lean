import OMAStatements.S_oeis_a363184
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

namespace OMA.P_oeis_a363184

open OMA.S_oeis_a363184

private lemma zmod16_ps_16 : (16 : PowerSeries (ZMod 16)) = 0 := by
  have h : (16 : ZMod 16) = 0 := by decide
  rw [← map_ofNat (C (R := ZMod 16)), h, map_zero]

private lemma bin4 (u v : PowerSeries (ZMod 16)) (k : ℕ) :
    (4 * u + v) ^ (k + 1) = v ^ (k + 1) + ((k : PowerSeries (ZMod 16)) + 1) * (4 * u) * v ^ k := by
  induction k with
  | zero => push_cast; ring
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((j : PowerSeries (ZMod 16)) + 1) * u * u * v ^ j * zmod16_ps_16

theorem solution : type_of% @OMA.S_oeis_a363184.main := by
  intro A hA0 hEq
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 16) := map (Int.castRingHom (ZMod 16))
  let a : PowerSeries (ZMod 16) := φ A
  have hterm : ∀ n : ℕ, 1 ≤ n →
      φ ((-X) ^ n * (4 * A + X ^ (2 * n - 1)) ^ (n + 1) +
         (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
           (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) ^ n) =
      (-1 : PowerSeries (ZMod 16)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) * (4 * a) *
        X ^ (2 * n ^ 2) +
      (-1 : PowerSeries (ZMod 16)) ^ n * (n : PowerSeries (ZMod 16)) * (4 * a) *
        X ^ (2 * (n + 1) ^ 2) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hu : IsUnit (1 + 4 * X ^ (2 * (m + 1) + 3) * A) :=
      isUnit_iff_constantCoeff.mpr (by simp [map_add, map_mul, map_pow])
    have hmul : (1 + 4 * X ^ (2 * (m + 1) + 3) * A) *
        Ring.inverse (1 + 4 * X ^ (2 * (m + 1) + 3) * A) = 1 :=
      Ring.mul_inverse_cancel _ hu
    have hinv : φ (Ring.inverse (1 + 4 * X ^ (2 * (m + 1) + 3) * A)) =
        1 - 4 * (X ^ (2 * (m + 1) + 3) * a) := by
      have hm := congrArg φ hmul
      rw [map_mul, map_add, map_one, map_mul, map_mul, map_ofNat, map_pow, map_X] at hm
      have hprod : (1 - 4 * (X ^ (2 * (m + 1) + 3) * a)) *
          (1 + 4 * X ^ (2 * (m + 1) + 3) * a) = 1 := by
        linear_combination (-((X ^ (2 * (m + 1) + 3) * a) * (X ^ (2 * (m + 1) + 3) * a))) * zmod16_ps_16
      have h2 := congrArg ((1 - 4 * (X ^ (2 * (m + 1) + 3) * a)) * ·) hm
      rw [← mul_assoc, hprod, one_mul, mul_one] at h2
      exact h2
    have hinv' : φ (Ring.inverse (1 + 4 * X ^ (2 * (m + 1) + 3) * A)) =
        4 * (-(X ^ (2 * (m + 1) + 3) * a)) + 1 := by
      rw [hinv]; ring
    have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have e2 : 2 * (m + 1) ^ 2 + 2 * (m + 1) - 1 = 2 * m ^ 2 + 6 * m + 3 := by
      have h : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    have hXφ : φ X = X := map_X _
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, hXφ, hinv']
    rw [e1, e2, bin4, bin4]
    push_cast
    ring
  have hmain : ∀ r : ℕ, 0 < r →
      ((∃ k : ℕ, 2 * k ^ 2 = r) → coeff r A % 4 = 2) ∧
      ((∀ k : ℕ, 2 * k ^ 2 ≠ r) → coeff r A % 4 = 0) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      have h16 := congrArg (Int.castRingHom (ZMod 16)) (hEq r)
      rw [if_neg (by omega), map_zero, map_add, map_mul, map_ofNat, map_sum] at h16
      have hsum_eq :
          ∑ n ∈ Finset.Icc 1 r,
            (Int.castRingHom (ZMod 16))
              (coeff r
                ((-X) ^ n * (4 * A + X ^ (2 * n - 1)) ^ (n + 1) +
                 (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
                   (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) ^ n)) =
          ∑ k ∈ Finset.Icc 1 r,
            (8 : ZMod 16) * (if 2 * k ^ 2 ≤ r then coeff (r - 2 * k ^ 2) a else 0) := by
        have h1 : ∀ n ∈ Finset.Icc 1 r,
            (Int.castRingHom (ZMod 16))
              (coeff r
                ((-X) ^ n * (4 * A + X ^ (2 * n - 1)) ^ (n + 1) +
                 (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
                   (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) ^ n)) =
            (-1 : ZMod 16) ^ n * ((n + 1 : ℕ) : ZMod 16) * 4 *
              (if 2 * n ^ 2 ≤ r then coeff (r - 2 * n ^ 2) a else 0) +
            (-1 : ZMod 16) ^ n * (n : ZMod 16) * 4 *
              (if 2 * (n + 1) ^ 2 ≤ r then coeff (r - 2 * (n + 1) ^ 2) a else 0) := by
          intro n hn
          rw [← coeff_map, hterm n (Finset.mem_Icc.mp hn).1, map_add]
          have hc : ∀ (c : ZMod 16) (m : ℕ),
              coeff r ((C c) * a * X ^ m) =
              c * (if m ≤ r then coeff (r - m) a else 0) := by
            intro c m
            rw [mul_comm _ (X ^ m), ← mul_assoc, mul_comm (X ^ m),
                mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          have hc1 : (-1 : PowerSeries (ZMod 16)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) *
              (4 * a) * X ^ (2 * n ^ 2) =
              C ((-1 : ZMod 16) ^ n * ((n + 1 : ℕ) : ZMod 16) * 4) * a *
                X ^ (2 * n ^ 2) := by
            simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]; ring
          have hc2 : (-1 : PowerSeries (ZMod 16)) ^ n * (n : PowerSeries (ZMod 16)) *
              (4 * a) * X ^ (2 * (n + 1) ^ 2) =
              C ((-1 : ZMod 16) ^ n * (n : ZMod 16) * 4) * a *
                X ^ (2 * (n + 1) ^ 2) := by
            simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]; ring
          rw [hc1, hc2, hc, hc]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        have h2 : ∑ n ∈ Finset.Icc 1 r,
            (-1 : ZMod 16) ^ n * (n : ZMod 16) * 4 *
              (if 2 * (n + 1) ^ 2 ≤ r then coeff (r - 2 * (n + 1) ^ 2) a else 0) =
            ∑ k ∈ Finset.Icc 1 r,
              (if k = 1 then (0 : ZMod 16)
               else (-1 : ZMod 16) ^ (k - 1) * ((k - 1 : ℕ) : ZMod 16) * 4 *
                 (if 2 * k ^ 2 ≤ r then coeff (r - 2 * k ^ 2) a else 0)) := by
          cases r with
          | zero => omega
          | succ m =>
            have hlast : ¬ 2 * (m + 1 + 1) ^ 2 ≤ m + 1 := by nlinarith
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), if_neg hlast, mul_zero, add_zero]
            have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hIcc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
            · intro n1 _ n2 _ h; omega
            · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
              exact ⟨k - 1, by omega, by omega⟩
            · intro n hn; simp only [Finset.mem_Icc] at hn
              rw [if_neg (by omega : n + 1 ≠ 1), Nat.add_sub_cancel]
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        by_cases hkeq : k = 1
        · subst hkeq
          simp only [↓reduceIte, add_zero]
          have h8 : (-1 : ZMod 16) ^ 1 * ((1 + 1 : ℕ) : ZMod 16) * 4 = 8 := by decide
          rw [h8]
        · rw [if_neg hkeq, ← add_mul]
          congr 1
          have hk2 : k = (k - 1) + 1 := by omega
          have hsign : (-1 : ZMod 16) ^ k * ((k + 1 : ℕ) : ZMod 16) * 4 +
              (-1 : ZMod 16) ^ (k - 1) * ((k - 1 : ℕ) : ZMod 16) * 4 =
              (-1 : ZMod 16) ^ k * 8 := by
            conv_lhs => rw [hk2]
            conv_rhs => rw [hk2]
            rw [pow_succ, mul_neg_one]
            push_cast
            ring
          rw [hsign]
          rcases neg_one_pow_eq_or (ZMod 16) k with h | h <;> rw [h] <;> decide
      rw [hsum_eq] at h16
      have hterm_zero : ∀ k ∈ Finset.Icc 1 r,
          (8 : ZMod 16) * (if 2 * k ^ 2 ≤ r then coeff (r - 2 * k ^ 2) a else 0) =
          if 2 * k ^ 2 = r then (8 : ZMod 16) else 0 := by
        intro k hk
        by_cases hlt : 2 * k ^ 2 < r
        · rw [if_pos (by omega), if_neg (by omega)]
          have hih := ih (r - 2 * k ^ 2)
            (Nat.sub_lt (by omega) (by nlinarith [(Finset.mem_Icc.mp hk).1])) (by omega)
          have hev : (2 : ℤ) ∣ coeff (r - 2 * k ^ 2) A := by
            by_cases hs : ∃ j : ℕ, 2 * j ^ 2 = r - 2 * k ^ 2
            · have := hih.1 hs; omega
            · have := hih.2 (fun j hj => hs ⟨j, hj⟩); omega
          rcases hev with ⟨q, hq⟩
          have hc : coeff (r - 2 * k ^ 2) a = (2 : ZMod 16) * (q : ZMod 16) := by
            change (Int.castRingHom (ZMod 16)) (coeff (r - 2 * k ^ 2) A) = _
            rw [hq, map_mul, map_ofNat]
            rfl
          rw [hc, ← mul_assoc, show (8 : ZMod 16) * 2 = 0 by decide, zero_mul]
        · by_cases heq : 2 * k ^ 2 = r
          · rw [if_pos (by omega), if_pos heq, heq, Nat.sub_self]
            have h0 : coeff 0 a = 1 := by
              change (Int.castRingHom (ZMod 16)) (coeff 0 A) = 1
              rw [coeff_zero_eq_constantCoeff, hA0, map_one]
            rw [h0, mul_one]
          · rw [if_neg (by omega), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hterm_zero] at h16
      constructor
      · rintro ⟨k0, hk0⟩
        have hk0_mem : k0 ∈ Finset.Icc 1 r := by
          rw [Finset.mem_Icc]; constructor <;> nlinarith
        rw [Finset.sum_eq_single k0] at h16
        · rw [if_pos hk0] at h16
          have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * coeff r A + 8) 16).mp
            (by push_cast; simpa using h16.symm)
          omega
        · intro k _ hne; rw [if_neg]; intro h; apply hne; nlinarith
        · intro h; exact absurd hk0_mem h
      · intro hnsq
        have hzero : ∑ k ∈ Finset.Icc 1 r, (if 2 * k ^ 2 = r then (8 : ZMod 16) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [if_neg (hnsq k)]
        rw [hzero, add_zero] at h16
        have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * coeff r A) 16).mp
          (by push_cast; simpa using h16.symm)
        omega
  exact ⟨fun k hk => (hmain (2 * k ^ 2) (by positivity)).1 ⟨k, rfl⟩,
         fun r hr hnsq => (hmain r hr).2 hnsq⟩

end OMA.P_oeis_a363184

theorem OMA.solution : type_of% @OMA.S_oeis_a363184.main := OMA.P_oeis_a363184.solution
