import OMAStatements.S_oeis_a176756
import Mathlib

namespace OMA.P176756

open OMA.S_oeis_a176756 PowerSeries

lemma aList_succ (m : ℕ) : ∃ y : ℤ, aList (m + 1) = aList m ++ [y] := by
  rcases m with _ | m
  · exact ⟨4, rfl⟩
  · exact ⟨_, rfl⟩

lemma aList_length (m : ℕ) : (aList m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨y, hy⟩ := aList_succ m
    rw [hy, List.length_append, ih]
    rfl

lemma aList_getD (m : ℕ) : ∀ p : ℕ, p ≤ m → (aList m).getD p 0 = a p := by
  induction m with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by omega
    subst hp0
    rfl
  | succ m ih =>
    intro p hp
    rcases Nat.lt_or_ge p (m + 1) with h | h
    · obtain ⟨y, hy⟩ := aList_succ m
      rw [hy, List.getD_append _ _ _ _ (by rw [aList_length]; exact h)]
      exact ih p (by omega)
    · have hp1 : p = m + 1 := by omega
      subst hp1
      rfl

lemma a_rec (m : ℕ) :
    a (m + 2) = (∑ p ∈ Finset.range (m + 2), a p * a (m + 1 - p)) + (0 * (m : ℤ) + -2) := by
  have h : aList (m + 2) = aList (m + 1) ++ [(∑ p ∈ Finset.range (m + 2),
      (aList (m + 1)).getD p 0 * (aList (m + 1)).getD (m + 1 - p) 0) - 2] := rfl
  have hs : ∑ p ∈ Finset.range (m + 2), (aList (m + 1)).getD p 0 * (aList (m + 1)).getD (m + 1 - p) 0
      = ∑ p ∈ Finset.range (m + 2), a p * a (m + 1 - p) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    rw [aList_getD (m + 1) p (by omega), aList_getD (m + 1) (m + 1 - p) (by omega)]
  have ha : a (m + 2) = (aList (m + 2)).getD (m + 2) 0 := rfl
  rw [ha, h, List.getD_append_right _ _ _ _ (by rw [aList_length])]
  rw [aList_length, Nat.sub_self, hs, List.getD_cons_zero]
  ring

lemma a_zero : a 0 = 1 := rfl
lemma a_one : a 1 = 4 := rfl

noncomputable def G : PowerSeries ℚ := PowerSeries.mk (fun k => (a k : ℚ))

lemma hc (n : ℕ) : coeff n G = (a n : ℚ) := by simp [G]

lemma hrel (m : ℕ) : (a (m + 2) : ℚ) = coeff (m + 1) (G ^ 2) - 2 := by
  have h : (a (m + 2) : ℚ) = ∑ p ∈ Finset.range (m + 2), (a p : ℚ) * (a (m + 1 - p) : ℚ) - 2 := by
    rw [a_rec]; push_cast; ring
  rw [h, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [hc]

lemma hF (n : ℕ) : coeff (n + 2) (G - X * G ^ 2) = -2 := by
  rw [map_sub, coeff_succ_X_mul, hc, hrel n]
  ring

lemma g0 : constantCoeff G = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hc, a_zero]
  norm_num

lemma hF0 : constantCoeff (G - X * G ^ 2) = 1 := by
  simp [g0]

lemma hF1 : coeff 1 (G - X * G ^ 2) = 3 := by
  rw [map_sub, coeff_succ_X_mul, hc, a_one]
  simp only [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [hc, a_zero]
  norm_num

lemma hQ : X * (1 - X) * G ^ 2 - (1 - X) * G + (1 + 2 * X - 5 * X ^ 2) = 0 := by
  have h : (1 - X) * (G - X * G ^ 2) = C 1 + C 2 * X - C 5 * X ^ 2 := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [sub_mul, hF0]
    · norm_num [sub_mul, hF0, hF1]
    · norm_num [sub_mul, hF1, hF]
    · simp [sub_mul, hF]
  simp only [map_one, map_ofNat] at h
  linear_combination -h

lemma ode (G : PowerSeries ℚ)
    (hQ : X * (1 - X) * G ^ 2 - (1 - X) * G + (1 + 2 * X - 5 * X ^ 2) = 0) :
    X * (1 - 6 * X - 3 * X ^ 2 + 28 * X ^ 3 - 20 * X ^ 4) * derivative ℚ G
      + (1 - 4 * X + 5 * X ^ 2 - 6 * X ^ 3) * G - (1 + 4 * X - 17 * X ^ 2 + 10 * X ^ 3) = 0 := by
  have d2 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
    rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]; exact Derivation.map_natCast _ _
  have d5 : derivative ℚ (5 : PowerSeries ℚ) = 0 := by
    rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]; exact Derivation.map_natCast _ _
  have hD := congrArg (derivative ℚ) hQ
  simp only [map_add, map_sub, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d5] at hD
  have h1X : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    simp at this
  have key : (1 - X) * (X * (1 - 6 * X - 3 * X ^ 2 + 28 * X ^ 3 - 20 * X ^ 4) * derivative ℚ G
      + (1 - 4 * X + 5 * X ^ 2 - 6 * X ^ 3) * G - (1 + 4 * X - 17 * X ^ 2 + 10 * X ^ 3)) = 0 := by
    linear_combination (X * (1 - X) * (2 * X * (1 - X) * G - (1 - X))) * hD
      - (4 * (X * (1 - X)) ^ 2 * derivative ℚ G + 2 * X * (1 - X) * (1 - 2 * X) * G + (1 - X)) * hQ
  exact (mul_eq_zero.mp key).resolve_left h1X

lemma hTC : C 1 * (X * derivative ℚ G) + C (-6) * (X ^ 2 * derivative ℚ G)
    + C (-3) * (X ^ 3 * derivative ℚ G) + C 28 * (X ^ 4 * derivative ℚ G)
    + C (-20) * (X ^ 5 * derivative ℚ G) + C 1 * G + C (-4) * (X * G) + C 5 * (X ^ 2 * G)
    + C (-6) * (X ^ 3 * G) - (C 1 + C 4 * X - C 17 * X ^ 2 + C 10 * X ^ 3) = 0 := by
  have hT := ode G hQ
  simp only [map_ofNat, map_one, map_neg]
  linear_combination hT

lemma hrec (N : ℕ) : (1 * ((N : ℚ) + 4) + (1)) * (a (N + 4) : ℚ) + (-6 * ((N : ℚ) + 4) + (2)) * (a (N + 3) : ℚ) + (-3 * ((N : ℚ) + 4) + (11)) * (a (N + 2) : ℚ) + (28 * ((N : ℚ) + 4) + (-90)) * (a (N + 1) : ℚ) + (-20 * ((N : ℚ) + 4) + (80)) * (a (N + 0) : ℚ) = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  rcases N with _ | M <;> simp [coeff_C_mul, coeff_X_pow_mul', coeff_derivative, hc, coeff_X, coeff_one] at h <;> push_cast at h ⊢ <;> linear_combination h

end OMA.P176756

theorem OMA.solution : type_of% @OMA.S_oeis_a176756.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P176756.hrec N
  simp only [show N + 4 - 1 = N + 3 by omega, show N + 4 - 2 = N + 2 by omega,
    show N + 4 - 3 = N + 1 by omega, show N + 4 - 4 = N + 0 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination h
