import OMAStatements.S_oeis_a205810
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
open Polynomial Finset

namespace OMA.P_oeis_a205810

open OMA.S_oeis_a205810

private lemma aeval_C_int (q : ℚ) (z : ℤ) :
    aeval q (Polynomial.C z) = (z : ℚ) := by
  simp

private lemma aeval_eq_eval_map (q : ℚ) (P : Polynomial ℤ) :
    eval q (P.map (Int.castRingHom ℚ)) = aeval q P := by
  rw [eval_map, aeval_def]
  rfl

private lemma chebDeg : ∀ n : ℕ, (chebT2 n).natDegree ≤ n ∧ (chebT2 (n + 1)).natDegree ≤ n + 1
  | 0 => ⟨by simp [chebT2], by simp [chebT2]⟩
  | n + 1 => ⟨(chebDeg n).2, by
      rw [chebT2]
      exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_le_of_le natDegree_X_le (chebDeg n).2).trans (by omega))
        ((chebDeg n).1.trans (by omega)))⟩

private lemma rowPolyDeg (n : ℕ) : (rowPolyA205810 n).natDegree ≤ 2 * n := by
  unfold rowPolyA205810
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h2 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
    compute_degree!
  have hj' := mem_range.mp hj
  exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le
    (natDegree_X_pow_le _)) (natDegree_pow_le_of_le j h2)).trans (by omega)

/-- Evaluation of `chebT2 k` at `q + q⁻¹` in `ℚ` (`q ≠ 0`) equals `q^k + (q⁻¹)^k`. -/
private lemma aeval_chebT2 (q : ℚ) (hq : q ≠ 0) :
    ∀ k : ℕ, aeval (q + q⁻¹) (chebT2 k) = q ^ k + (q⁻¹) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [chebT2]
      simp [show (2 : Polynomial ℤ) = (1 : Polynomial ℤ) + 1 by norm_num]
    | 1 =>
      rw [chebT2]
      simp
    | m + 2 =>
      rw [chebT2, map_sub, map_mul, aeval_X, ih (m + 1) (by omega), ih m (by omega)]
      have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
      have hq1 : q ^ (m + 2) = q * q ^ (m + 1) := by ring
      have hq2 : q ^ (m + 1) = q * q ^ m := by ring
      have hi1 : (q⁻¹) ^ (m + 2) = q⁻¹ * (q⁻¹) ^ (m + 1) := by ring
      have hi2 : (q⁻¹) ^ (m + 1) = q⁻¹ * (q⁻¹) ^ m := by ring
      calc (q + q⁻¹) * (q ^ (m + 1) + (q⁻¹) ^ (m + 1)) - (q ^ m + (q⁻¹) ^ m)
          = q * q ^ (m + 1) + q⁻¹ * (q⁻¹) ^ (m + 1) +
              (q * q⁻¹) * (q⁻¹) ^ m + (q * q⁻¹) * q ^ m - (q ^ m + (q⁻¹) ^ m) := by
              rw [hq2, hi2]; ring
        _ = q ^ (m + 2) + (q⁻¹) ^ (m + 2) := by rw [hqq, hq1, hi1]; ring

/-- Evaluation of `rowPolyA205810 n` at `q ≠ 0` equals `q^n * aeval (1 + q + q⁻¹) (chebT2 n)`. -/
private lemma aeval_rowPoly (n : ℕ) (q : ℚ) (hq : q ≠ 0) :
    aeval q (rowPolyA205810 n) = q ^ n * aeval (1 + q + q⁻¹) (chebT2 n) := by
  have hsum : aeval (1 + q + q⁻¹) (chebT2 n) =
      ∑ j ∈ range (n + 1), ((chebT2 n).coeff j : ℚ) * (1 + q + q⁻¹) ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (chebDeg n).1)]
    simp [Algebra.smul_def]
  rw [hsum, mul_sum]
  unfold rowPolyA205810
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [map_mul, map_pow, map_add, map_one, aeval_C_int, aeval_X]
  have hq_eq : 1 + q + q⁻¹ = (1 + q + q ^ 2) / q := by field_simp; ring
  rw [hq_eq, div_pow]
  have hexp : q ^ n = q ^ (n - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hexp]
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq
  field_simp

/-- Two integer polynomials agreeing on a sequence of points `g m` tending to infinity are equal. -/
private lemma uniq (P Q : Polynomial ℤ) (g : ℕ → ℚ) (hg : ∀ m : ℕ, (m : ℚ) ≤ g m)
    (h : ∀ m : ℕ, 1 ≤ m → aeval (g m) P = aeval (g m) Q) : P = Q := by
  refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_not_bddAbove ?_)
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hmem : g (m + 1) ∈ {x : ℚ | eval x (P.map (Int.castRingHom ℚ)) = eval x (Q.map (Int.castRingHom ℚ))} := by
    simp only [Set.mem_setOf_eq, aeval_eq_eval_map, h (m + 1) (by omega)]
  have h1 := hB hmem
  have h2 := hg (m + 1)
  push_cast at h2
  linarith

/-- Palindromicity of `rowPolyA205810 n`: `a205810 n (2 * n - k) = a205810 n k` for `k ≤ 2 * n`. -/
private lemma a205810_symm (n k : ℕ) (hk : k ≤ 2 * n) :
    a205810 n (2 * n - k) = a205810 n k := by
  set P : Polynomial ℤ := rowPolyA205810 n
  set Q : Polynomial ℤ :=
    ∑ j ∈ range (2 * n + 1), Polynomial.C (P.coeff (2 * n - j)) * Polynomial.X ^ j
  have hPQ : P = Q := by
    refine uniq _ _ Nat.cast (fun _ => le_rfl) ?_
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP : aeval (m : ℚ) P =
        (m : ℚ) ^ (2 * n) * aeval ((m : ℚ)⁻¹) P := by
      rw [aeval_rowPoly n (m : ℚ) hm0, aeval_rowPoly n ((m : ℚ)⁻¹) (inv_ne_zero hm0)]
      rw [inv_inv, show 1 + (m : ℚ)⁻¹ + (m : ℚ) = 1 + (m : ℚ) + (m : ℚ)⁻¹ by ring]
      rw [inv_pow, show (m : ℚ) ^ (2 * n) = (m : ℚ) ^ n * (m : ℚ) ^ n by rw [← pow_add]; congr 1; omega]
      field_simp
    have hP_inv : aeval ((m : ℚ)⁻¹) P =
        ∑ j ∈ range (2 * n + 1), (P.coeff j : ℚ) * ((m : ℚ)⁻¹) ^ j := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (show P.natDegree ≤ 2 * n from rowPolyDeg n))]
      simp [Algebra.smul_def]
    rw [hP, hP_inv, mul_sum]
    simp only [Q, map_sum, map_mul, map_pow, aeval_C_int, aeval_X]
    apply sum_bij (fun j _ => 2 * n - j)
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro j1 h1 j2 h2 heq; rw [mem_range] at h1 h2; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨2 * n - j, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      rw [show 2 * n - (2 * n - j) = j by omega, inv_pow]
      have hexp : (m : ℚ) ^ (2 * n) = (m : ℚ) ^ (2 * n - j) * (m : ℚ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hexp]
      have hmj : (m : ℚ) ^ j ≠ 0 := pow_ne_zero j hm0
      field_simp
  have hc := congrArg (fun R => R.coeff k) hPQ
  simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
  rw [sum_eq_single k] at hc
  · simpa [a205810, P] using hc.symm
  · intro j _ hne; simp [hne.symm]
  · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot

private lemma prove_main :
    ∀ n : ℕ, 1 ≤ n →
      (chebT2 n).comp (Polynomial.X + 1) =
        (∑ k ∈ range (n + 1), Polynomial.C (a205810 n (n - k)) * chebT2 k) -
          Polynomial.C (a205810 n n) := by
  intro n _
  refine uniq _ _ (fun m : ℕ => (m : ℚ) + (m : ℚ)⁻¹)
    (fun m => le_add_of_nonneg_right (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
  intro m hm
  set q : ℚ := (m : ℚ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
  have hL : aeval (q + q⁻¹) ((chebT2 n).comp (Polynomial.X + 1)) =
      (q ^ n)⁻¹ * aeval q (rowPolyA205810 n) := by
    rw [aeval_comp, map_add, aeval_X, map_one,
        show q + q⁻¹ + 1 = 1 + q + q⁻¹ by ring, aeval_rowPoly n q hq]
    field_simp
  have hRpoly : aeval q (rowPolyA205810 n) =
      ∑ j ∈ range (2 * n + 1), (a205810 n j : ℚ) * q ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (rowPolyDeg n))]
    simp [a205810, Algebra.smul_def]
  have hsplit : (q ^ n)⁻¹ * (∑ j ∈ range (2 * n + 1), (a205810 n j : ℚ) * q ^ j) =
      (a205810 n n : ℚ) +
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q ^ k + (q⁻¹) ^ k) := by
    rw [mul_sum]
    have h2n : range (2 * n + 1) =
        range n ∪ ({n} ∪ Finset.Icc (n + 1) (2 * n)) := by
      ext j; simp only [mem_range, mem_union, mem_singleton, mem_Icc]; omega
    have hd1 : Disjoint (range n) ({n} ∪ Finset.Icc (n + 1) (2 * n)) :=
      disjoint_left.mpr (fun j h1 h2 => by
        simp only [mem_range, mem_union, mem_singleton, mem_Icc] at h1 h2; omega)
    have hd2 : Disjoint ({n} : Finset ℕ) (Finset.Icc (n + 1) (2 * n)) :=
      disjoint_left.mpr (fun j h1 h2 => by
        simp only [mem_singleton, mem_Icc] at h1 h2; omega)
    rw [h2n, sum_union hd1, sum_union hd2, sum_singleton]
    have hmid : (q ^ n)⁻¹ * ((a205810 n n : ℚ) * q ^ n) = (a205810 n n : ℚ) := by field_simp
    have hlo : ∑ j ∈ range n, (q ^ n)⁻¹ * ((a205810 n j : ℚ) * q ^ j) =
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q⁻¹) ^ k := by
      symm
      apply sum_bij (fun k _ => n - k)
      · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
      · intro k1 h1 k2 h2 heq; rw [mem_Icc] at h1 h2; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [mem_Icc] at hk
        have hexp : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.2]
        rw [hexp, inv_pow]
        have h1 : q ^ (n - k) ≠ 0 := pow_ne_zero _ hq
        have h2 : q ^ k ≠ 0 := pow_ne_zero _ hq
        field_simp
    have hhi : ∑ j ∈ Finset.Icc (n + 1) (2 * n), (q ^ n)⁻¹ * ((a205810 n j : ℚ) * q ^ j) =
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * q ^ k := by
      symm
      apply sum_bij (fun k _ => n + k)
      · intro k hk; rw [mem_Icc] at hk ⊢; omega
      · intro k1 _ k2 _ heq; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨j - n, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [mem_Icc] at hk
        have hsym : a205810 n (n + k) = a205810 n (n - k) := by
          have := a205810_symm n (n - k) (by omega)
          rw [show 2 * n - (n - k) = n + k by omega] at this
          exact this
        rw [hsym, pow_add]
        field_simp
    rw [hmid, hlo, hhi]
    have hcomb : (∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q⁻¹) ^ k) +
        (∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * q ^ k) =
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q ^ k + (q⁻¹) ^ k) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    linarith
  rw [hL, hRpoly, hsplit]
  rw [map_sub, map_sum, aeval_C_int]
  have hRHS : (∑ k ∈ range (n + 1),
        aeval (q + q⁻¹) (Polynomial.C (a205810 n (n - k)) * chebT2 k)) =
      2 * (a205810 n n : ℚ) +
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q ^ k + (q⁻¹) ^ k) := by
    rw [sum_range_succ']
    simp only [Nat.sub_zero, map_mul, aeval_C_int, aeval_chebT2 q hq, pow_zero]
    have hIcc : ∑ k ∈ range n,
          (a205810 n (n - (k + 1)) : ℚ) * (q ^ (k + 1) + (q⁻¹) ^ (k + 1)) =
        ∑ k ∈ Finset.Icc 1 n, (a205810 n (n - k) : ℚ) * (q ^ k + (q⁻¹) ^ k) := by
      apply sum_bij (fun k _ => k + 1)
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro k1 _ k2 _ heq; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hIcc]
    ring
  rw [hRHS]
  ring

end OMA.P_oeis_a205810

theorem OMA.solution : type_of% @OMA.S_oeis_a205810.main :=
  OMA.P_oeis_a205810.prove_main
