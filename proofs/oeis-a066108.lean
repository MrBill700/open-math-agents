import OMAStatements.S_oeis_a066108
import Mathlib
open Finset Nat PowerSeries

namespace OMA.S_oeis_a066108

open PowerSeries BigOperators

/-- The alternating binomial sum of a polynomial of degree `< n` vanishes (from the forward-difference lemmas). -/
private lemma alt_sum (n m : ℕ) (hm : m < n) (x : ℚ) :
    ∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (choose n j : ℚ) * (x - j) ^ m = 0 := by
  have h := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) hm) (x - n)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, ← sum_range_reflect] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by have := mem_range.mp hj; omega
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj', Nat.choose_symm hj', zsmul_eq_mul, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hj', show x - (n:ℚ) + ((n:ℚ) - j) = x - j by ring]
  push_cast
  ring

/-- For `m ≥ 1`, the power series `P_m(X) = ∑_{r ≥ 1} (r * m)^m * X^(r * m)` equals `a066108Term m`. -/
private lemma a066108Term_eq_power_series (m : ℕ) (hm : 0 < m) :
    a066108Term m =
      mk fun n => if n ≠ 0 ∧ m ∣ n then ((n : ℚ) ^ m) else 0 := by
  set F : PowerSeries ℚ :=
    mk fun n => if n ≠ 0 ∧ m ∣ n then ((n : ℚ) ^ m) else 0
  set D : PowerSeries ℚ := (1 - X ^ m) ^ (m + 1)
  have hD_const : constantCoeff D = 1 := by simp [D, zero_pow hm.ne']
  have hD_inv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by simp [hD_const])
  -- It suffices to prove `D * F = C(m^m) * ∑_{k=1}^m C(eulerian m k) * X^(k * m)`!
  have hDF : D * F =
      C ((m : ℚ) ^ m) *
        ∑ k ∈ Icc 1 m, C (eulerian m k) * X ^ (k * m) := by
    -- Expand `D = (1 - X^m)^(m + 1) = ∑_{j=0}^{m+1} C((-1)^j * C(m+1, j)) * X^(j * m)`
    have hD_exp : D =
        ∑ j ∈ range (m + 2),
          C ((-1 : ℚ) ^ j * (choose (m + 1) j : ℚ)) * X ^ (j * m) := by
      have h1 : (1 - X ^ m : PowerSeries ℚ) = -(X ^ m) + 1 := by ring
      rw [show D = (-(X ^ m) + 1) ^ (m + 1) by simp only [D, h1], add_pow]
      refine sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm m j]
      have hC : C ((-1 : ℚ) ^ j * (choose (m + 1) j : ℚ)) =
          ((-1 : PowerSeries ℚ) ^ j) * ((choose (m + 1) j : ℕ) : PowerSeries ℚ) := by
        rw [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [hC]; ring
    apply PowerSeries.ext; intro n
    rw [hD_exp, sum_mul, map_sum]
    have hcoeff_lhs :
        ∑ j ∈ range (m + 2),
          coeff n
            (C ((-1 : ℚ) ^ j * (choose (m + 1) j : ℚ)) * X ^ (j * m) * F) =
        ∑ j ∈ range (m + 2),
          (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) *
            if j * m ≤ n then coeff (n - j * m) F else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [hcoeff_lhs]
    -- Compute RHS coefficient at `n`
    rw [coeff_C_mul, map_sum]
    have hcoeff_rhs :
        (m : ℚ) ^ m * ∑ k ∈ Icc 1 m,
          coeff n (C (eulerian m k) * X ^ (k * m)) =
        (m : ℚ) ^ m * ∑ k ∈ Icc 1 m,
          if n = k * m then eulerian m k else 0 := by
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    rw [hcoeff_rhs]
    by_cases hdiv : m ∣ n
    · obtain ⟨k, rfl⟩ := hdiv
      by_cases hk0 : k = 0
      · subst hk0
        simp only [mul_zero]
        have hl : ∑ j ∈ range (m + 2),
            (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) *
              (if j * m ≤ 0 then coeff (0 - j * m) F else 0) = 0 := by
          refine sum_eq_zero fun j _ => ?_
          split_ifs with hle
          · have hj0 : j = 0 := by nlinarith
            subst hj0; simp [F]
          · simp
        have hr : ∑ k' ∈ Icc 1 m, (if 0 = k' * m then eulerian m k' else 0) = 0 := by
          refine sum_eq_zero fun k' hk' => ?_
          have hk1 : 1 ≤ k' := (mem_Icc.mp hk').1
          have hne : 0 ≠ k' * m := by nlinarith
          simp [hne]
        rw [hl, hr, mul_zero]
      · -- `k ≥ 1`, `n = m * k`!
        have hLHS :
            ∑ j ∈ range (m + 2),
              (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) *
                (if j * m ≤ m * k then coeff (m * k - j * m) F else 0) =
            (m : ℚ) ^ m * ∑ j ∈ range (min (m + 2) (k + 1)),
              (-1 : ℚ) ^ j * ((k - j : ℕ) : ℚ) ^ m * (choose (m + 1) j : ℚ) := by
          rw [mul_sum]
          have hsub : ∀ j ∈ range (m + 2),
              (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) *
                (if j * m ≤ m * k then coeff (m * k - j * m) F else 0) =
              if j < k + 1 then
                (m : ℚ) ^ m * ((-1 : ℚ) ^ j * ((k - j : ℕ) : ℚ) ^ m * (choose (m + 1) j : ℚ))
              else 0 := by
            intro j _
            by_cases hjk : j < k + 1
            · have hle : j * m ≤ m * k := by nlinarith
              have hsub_eq : m * k - j * m = m * (k - j) := by
                rw [Nat.mul_sub_left_distrib, mul_comm j m]
              simp only [hle, hjk, ↓reduceIte, hsub_eq, F, PowerSeries.coeff_mk]
              by_cases hkj : k = j
              · subst hkj
                simp [zero_pow (pos_iff_ne_zero.mp hm)]
              · have hne : m * (k - j) ≠ 0 := by
                  have : 0 < k - j := by omega
                  exact mul_ne_zero (pos_iff_ne_zero.mp hm) (pos_iff_ne_zero.mp this)
                have hd : m ∣ m * (k - j) := dvd_mul_right m (k - j)
                rw [if_pos ⟨hne, hd⟩]
                push_cast
                ring
            · have hgt : ¬ (j * m ≤ m * k) := by nlinarith
              simp [hgt, hjk]
          rw [sum_congr rfl hsub]
          rw [← sum_filter]
          have hfilt : (range (m + 2)).filter (fun j => j < k + 1) =
              range (min (m + 2) (k + 1)) := by
            ext j; simp [mem_filter, mem_range]
          rw [hfilt]
        rw [hLHS]
        by_cases hkm : k ≤ m
        · have hmin : min (m + 2) (k + 1) = k + 1 := by omega
          rw [hmin]
          have hr : ∑ k' ∈ Icc 1 m, (if m * k = k' * m then eulerian m k' else 0) =
              eulerian m k := by
            rw [sum_eq_single k]
            · simp [mul_comm]
            · intro k' _ hne
              have : m * k ≠ k' * m := by
                intro heq; apply hne
                have : k * m = k' * m := by linarith
                exact (Nat.mul_right_cancel hm this).symm
              simp [this]
            · intro h; exfalso; exact h (mem_Icc.mpr ⟨by omega, hkm⟩)
          rw [hr, eulerian]
        · have hmin : min (m + 2) (k + 1) = m + 2 := by omega
          rw [hmin]
          have hr : ∑ k' ∈ Icc 1 m, (if m * k = k' * m then eulerian m k' else 0) = 0 := by
            refine sum_eq_zero fun k' hk' => ?_
            have hk'm : k' ≤ m := (mem_Icc.mp hk').2
            have hne : m * k ≠ k' * m := by nlinarith
            simp [hne]
          rw [hr, mul_zero]
          have hzero : ∑ j ∈ range (m + 2),
              (-1 : ℚ) ^ j * ((k - j : ℕ) : ℚ) ^ m * (choose (m + 1) j : ℚ) = 0 := by
            have hconv : ∑ j ∈ range (m + 2),
                (-1 : ℚ) ^ j * ((k - j : ℕ) : ℚ) ^ m * (choose (m + 1) j : ℚ) =
                ∑ j ∈ range (m + 2),
                  (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) * ((k : ℚ) - (j : ℚ)) ^ m := by
              refine sum_congr rfl fun j hj => ?_
              have hjle : j ≤ k := by
                have := mem_range.mp hj
                omega
              rw [cast_sub hjle]; ring
            rw [hconv]
            exact alt_sum (m + 1) m (lt_succ_self m) (k : ℚ)
          rw [hzero, mul_zero]
    · -- `¬ m ∣ n`: both sides are `0`!
      have hl : ∑ j ∈ range (m + 2),
          (-1 : ℚ) ^ j * (choose (m + 1) j : ℚ) *
            (if j * m ≤ n then coeff (n - j * m) F else 0) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        split_ifs with hle
        · have hndiv : ¬ m ∣ (n - j * m) := by
            intro hd; apply hdiv
            have h1 : n = (n - j * m) + j * m := (Nat.sub_add_cancel hle).symm
            rw [h1]
            exact dvd_add hd (dvd_mul_left m j)
          simp [F, hndiv]
        · simp
      have hr : ∑ k' ∈ Icc 1 m, (if n = k' * m then eulerian m k' else 0) = 0 := by
        refine sum_eq_zero fun k' _ => ?_
        have hne : n ≠ k' * m := by
          intro heq; apply hdiv; rw [heq]; exact dvd_mul_left m k'
        simp [hne]
      rw [hl, hr, mul_zero]
  -- Multiply `hDF` by `D⁻¹` on the right!
  calc
    a066108Term m = (D * F) * D⁻¹ := by simp only [a066108Term, D, hDF]
    _ = F * (D * D⁻¹) := by ring
    _ = F := by rw [hD_inv, mul_one]

theorem main_proof :
    ∀ n M : ℕ, n ≤ M →
      coeff n (∑ m ∈ Icc 1 M, a066108Term m) = (a066108 n : ℚ) := by
  intro n M hM
  rw [map_sum]
  have hsum : ∑ m ∈ Icc 1 M, coeff n (a066108Term m) =
      ∑ m ∈ Icc 1 M, if n ≠ 0 ∧ m ∣ n then ((n : ℚ) ^ m) else 0 := by
    refine sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := (mem_Icc.mp hm).1
    rw [a066108Term_eq_power_series m hm_pos, coeff_mk]
  rw [hsum]
  unfold a066108
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · simp only [hn0, ne_eq, not_false_eq_true, true_and, ↓reduceIte, cast_sum, cast_pow]
    rw [← sum_filter]
    have hfilt : (Icc 1 M).filter (fun m => m ∣ n) = divisors n := by
      ext m
      simp only [mem_filter, mem_Icc, mem_divisors]
      constructor
      · intro ⟨_, hd⟩; exact ⟨hd, hn0⟩
      · intro ⟨hd, _⟩
        exact ⟨⟨pos_of_dvd_of_pos hd (pos_of_ne_zero hn0), (le_of_dvd (pos_of_ne_zero hn0) hd).trans hM⟩, hd⟩
    rw [hfilt]

end OMA.S_oeis_a066108

theorem OMA.solution : type_of% @OMA.S_oeis_a066108.main :=
  OMA.S_oeis_a066108.main_proof
