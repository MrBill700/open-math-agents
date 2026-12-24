import OMAStatements.S_oeis_a363104
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a363104

open OMA.S_oeis_a363104

private lemma h16 : (16 : PowerSeries (ZMod 16)) = 0 := by
  rw [← map_ofNat (C (R := ZMod 16)), show (16 : ZMod 16) = 0 by decide, map_zero]

private lemma bin (u v : PowerSeries (ZMod 16)) (k : ℕ) :
    (4 * u + v) ^ (k + 1) = v ^ (k + 1) + ((k : PowerSeries (ZMod 16)) + 1) * (4 * u) * v ^ k := by
  induction k with
  | zero => ring
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((j : PowerSeries (ZMod 16)) + 1) * u * u * v ^ j * h16

private lemma shift_sum (g : ℕ → ZMod 16) (r : ℕ) :
    ∑ n ∈ Finset.Icc 1 r, g (n + 1) = ∑ k ∈ Finset.Icc 1 r, g k + g (r + 1) - g 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    ring

private lemma shift_sum' (g : ℕ → ZMod 16) (r : ℕ) (h1 : g 1 = 0) (h2 : g (r + 1) = 0) :
    ∑ n ∈ Finset.Icc 1 r, g (n + 1) = ∑ k ∈ Finset.Icc 1 r, g k := by
  rw [shift_sum, h1, h2]
  ring

theorem solution : type_of% @OMA.S_oeis_a363104.main := by
  intro A hA0 hEq
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 16) := map (Int.castRingHom (ZMod 16))
  let a : PowerSeries (ZMod 16) := φ A
  have hXφ : φ X = X := map_X _
  have hterm : ∀ n : ℕ, 1 ≤ n → φ ((-X) ^ n * (4 * A + X ^ (n - 1)) ^ (n + 1) +
      (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (n ^ 2 + n - 1) *
        (Ring.inverse (1 + 4 * X ^ (n + 2) * A)) ^ n) =
      C ((-1 : ZMod 16) ^ n * ((n : ZMod 16) + 1) * 4) * a * X ^ (n ^ 2) +
      C ((-1 : ZMod 16) ^ n * (n : ZMod 16) * 4) * a * X ^ ((n + 1) ^ 2) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hu : IsUnit (1 + 4 * X ^ (m + 1 + 2) * A) :=
      isUnit_iff_constantCoeff.mpr (by simp [map_add, map_mul, map_pow])
    have hinv : φ (Ring.inverse (1 + 4 * X ^ (m + 1 + 2) * A)) =
        4 * (-(X ^ (m + 1 + 2) * a)) + 1 := by
      have hm := congrArg φ (Ring.mul_inverse_cancel _ hu)
      simp only [map_mul, map_add, map_one, map_ofNat, map_pow, hXφ] at hm
      linear_combination (1 - 4 * (X ^ (m + 1 + 2) * a)) * hm +
        ((X ^ (m + 1 + 2) * a) ^ 2 * φ (Ring.inverse (1 + 4 * X ^ (m + 1 + 2) * A))) * h16
    have e2 : (m + 1) ^ 2 + (m + 1) - 1 = (m + 1) ^ 2 + m := by omega
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, hXφ, hinv,
      Nat.add_sub_cancel, e2, map_natCast]
    rw [bin, bin]
    push_cast
    ring
  have hc : ∀ (r : ℕ) (c : ZMod 16) (m : ℕ),
      coeff r (C c * a * X ^ m) = c * (if m ≤ r then coeff (r - m) a else 0) := by
    intro r c m
    rw [coeff_mul_X_pow', coeff_C_mul]
    split_ifs <;> simp
  have hneg : ∀ k : ℕ, (-1 : ZMod 16) ^ k * 8 = 8 := by
    intro k
    rcases neg_one_pow_eq_or (ZMod 16) k with h | h <;> rw [h] <;> decide
  have hpt : ∀ (k : ℕ) (x : ZMod 16), (-1 : ZMod 16) ^ k * ((k : ZMod 16) + 1) * 4 * x +
      (-1 : ZMod 16) ^ k * (-4) * ((k : ZMod 16) - 1) * x = 8 * x := by
    intro k x
    linear_combination x * hneg k
  have hco : ∀ r n : ℕ, 1 ≤ n → (Int.castRingHom (ZMod 16)) (coeff r ((-X) ^ n * (4 * A + X ^ (n - 1)) ^ (n + 1) +
      (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (n ^ 2 + n - 1) * (Ring.inverse (1 + 4 * X ^ (n + 2) * A)) ^ n)) =
      (-1 : ZMod 16) ^ n * ((n : ZMod 16) + 1) * 4 * (if n ^ 2 ≤ r then coeff (r - n ^ 2) a else 0) +
      (-1 : ZMod 16) ^ (n + 1) * (-4) * (((n + 1 : ℕ) : ZMod 16) - 1) *
        (if (n + 1) ^ 2 ≤ r then coeff (r - (n + 1) ^ 2) a else 0) := by
    intro r n hn
    rw [← coeff_map, hterm n hn, map_add, hc, hc]
    push_cast
    ring
  have hmain : ∀ r : ℕ, 0 < r → ((∃ k : ℕ, k ^ 2 = r) → coeff r A % 4 = 2) ∧
      ((∀ k : ℕ, k ^ 2 ≠ r) → coeff r A % 4 = 0) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      have hr1 : ¬ (r + 1) ^ 2 ≤ r := by nlinarith
      have h16' := congrArg (Int.castRingHom (ZMod 16)) (hEq r)
      rw [if_neg (by omega), map_zero, map_add, map_mul, map_ofNat, map_sum,
        Finset.sum_congr rfl (fun n (hn : n ∈ Finset.Icc 1 r) => hco r n (Finset.mem_Icc.mp hn).1),
        Finset.sum_add_distrib,
        shift_sum' (fun k : ℕ => (-1 : ZMod 16) ^ k * (-4) * ((k : ZMod 16) - 1) *
          (if k ^ 2 ≤ r then coeff (r - k ^ 2) a else 0)) r (by simp) (by simp [hr1]),
        ← Finset.sum_add_distrib] at h16'
      simp only [hpt] at h16'
      have hterm_zero : ∀ k ∈ Finset.Icc 1 r,
          (8 : ZMod 16) * (if k ^ 2 ≤ r then coeff (r - k ^ 2) a else 0) =
          if k ^ 2 = r then (8 : ZMod 16) else 0 := by
        intro k hk
        by_cases hlt : k ^ 2 < r
        · rw [if_pos (by omega), if_neg (by omega)]
          have hih := ih (r - k ^ 2)
            (Nat.sub_lt (by omega) (by nlinarith [(Finset.mem_Icc.mp hk).1])) (by omega)
          have hev : (2 : ℤ) ∣ coeff (r - k ^ 2) A := by
            by_cases hs : ∃ j : ℕ, j ^ 2 = r - k ^ 2
            · have := hih.1 hs; omega
            · have := hih.2 (fun j hj => hs ⟨j, hj⟩); omega
          rcases hev with ⟨q, hq⟩
          have hc' : coeff (r - k ^ 2) a = (2 : ZMod 16) * (q : ZMod 16) := by
            change (Int.castRingHom (ZMod 16)) (coeff (r - k ^ 2) A) = _
            rw [hq, map_mul, map_ofNat]
            rfl
          rw [hc', ← mul_assoc, show (8 : ZMod 16) * 2 = 0 by decide, zero_mul]
        · by_cases heq : k ^ 2 = r
          · rw [if_pos (by omega), if_pos heq, heq, Nat.sub_self]
            have h0 : coeff 0 a = 1 := by
              change (Int.castRingHom (ZMod 16)) (coeff 0 A) = 1
              rw [coeff_zero_eq_constantCoeff, hA0, map_one]
            rw [h0, mul_one]
          · rw [if_neg (by omega), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hterm_zero] at h16'
      constructor
      · rintro ⟨k0, hk0⟩
        have hk0_mem : k0 ∈ Finset.Icc 1 r := by
          rw [Finset.mem_Icc]; constructor <;> nlinarith
        rw [Finset.sum_eq_single k0] at h16'
        · rw [if_pos hk0] at h16'
          have h4 : (4 : ZMod 16) * ((coeff r A : ℤ) : ZMod 16) + 8 = 0 := by
            simpa using h16'.symm
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * coeff r A + 8) 16).mp (by push_cast; exact h4)
          omega
        · intro k _ hne; rw [if_neg]; intro h; apply hne; nlinarith
        · intro h; exact absurd hk0_mem h
      · intro hnsq
        have hzero : ∑ k ∈ Finset.Icc 1 r, (if k ^ 2 = r then (8 : ZMod 16) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => if_neg (hnsq k)
        rw [hzero, add_zero] at h16'
        have h4 : (4 : ZMod 16) * ((coeff r A : ℤ) : ZMod 16) = 0 := by
          simpa using h16'.symm
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * coeff r A) 16).mp (by push_cast; exact h4)
        omega
  exact ⟨fun k hk => (hmain (k ^ 2) (by positivity)).1 ⟨k, rfl⟩,
         fun r hr hnsq => (hmain r hr).2 hnsq⟩

end OMA.P_oeis_a363104

theorem OMA.solution : type_of% @OMA.S_oeis_a363104.main := OMA.P_oeis_a363104.solution
