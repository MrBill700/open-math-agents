import OMAStatements.S_oeis_a185965

/-! Proof. a(n) = [x^n] g^(n+1). The coefficients c(m,j) of g^m satisfy a Pascal-type rule from
(1-x+x^2) g^(m+1) = (1-x)^2 g^m and a derivative rule from (1-x)(1-x+x^2) (g^m)' = -m(1+x) g^m.
Fixed linear combinations of these rules (found by linear algebra) give both recurrences for large n;
the small cases follow from an explicit recursion for c(m,j). -/

namespace OMA.S_oeis_a185965

open PowerSeries

/-- Coefficients of powers of `g`. -/
noncomputable def c (m j : ℕ) : ℚ := coeff j (g ^ m)

lemma aC (n : ℕ) : a n = c (n + 1) n := by
  unfold a T c
  rw [mul_pow, ← mul_assoc, mul_comm g, mul_assoc, ← pow_succ', show 2 * n = n + n by ring,
    coeff_X_pow_mul']
  simp

lemma hDg : (1 - X + X ^ 2 : ℚ⟦X⟧) * g = (1 - X) ^ 2 := by
  have h : (1 - X + X ^ 2 : ℚ⟦X⟧) * (1 - X + X ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  unfold g
  linear_combination (1 - X) ^ 2 * h

lemma hder : (2 * X - 1 : ℚ⟦X⟧) * g + (1 - X + X ^ 2) * d⁄dX ℚ g = -2 * (1 - X) := by
  have h := congrArg (d⁄dX ℚ) hDg
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_add,
    derivative_X, smul_eq_mul] at h
  simp only [Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma HB (m : ℕ) : (1 - X) * (1 - X + X ^ 2) * d⁄dX ℚ (g ^ m) = -((m : ℚ⟦X⟧) * (1 + X) * g ^ m) := by
  rcases m with _ | m
  · simp
  · rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination ((m : ℚ⟦X⟧) + 1) * g ^ m * (1 - X) * hder + 2 * ((m : ℚ⟦X⟧) + 1) * g ^ m * hDg

lemma HA (m : ℕ) : (1 - X + X ^ 2 : ℚ⟦X⟧) * g ^ (m + 1) = (1 - X) ^ 2 * g ^ m := by
  rw [pow_succ' g m, ← mul_assoc, hDg]

lemma coeff_low (f : ℚ⟦X⟧) (j : ℕ) :
    coeff (j + 2) ((1 - X + X ^ 2 : ℚ⟦X⟧) * f) = coeff (j + 2) f - coeff (j + 1) f + coeff j f ∧
    coeff (j + 2) ((1 - X) ^ 2 * f) = coeff (j + 2) f - 2 * coeff (j + 1) f + coeff j f := by
  constructor
  · simp only [add_mul, sub_mul, one_mul, map_add, map_sub, coeff_X_pow_mul', coeff_succ_X_mul]
    simp
  · have : (1 - X) ^ 2 * f = f - X * f - X * f + X ^ 2 * f := by ring
    rw [this]
    simp only [map_add, map_sub, coeff_X_pow_mul', coeff_succ_X_mul]
    simp; ring

lemma A' (m j : ℕ) : c (m + 1) (j + 2) - c (m + 1) (j + 1) + c (m + 1) j = c m (j + 2) - 2 * c m (j + 1) + c m j := by
  have h := congrArg (coeff (j + 2)) (HA m)
  rw [(coeff_low _ j).1, (coeff_low _ j).2] at h
  unfold c
  linear_combination h

lemma B' (m j : ℕ) :
    ((j : ℚ) + 4) * c m (j + 4) - 2 * ((j : ℚ) + 3) * c m (j + 3) + 2 * ((j : ℚ) + 2) * c m (j + 2)
      - ((j : ℚ) + 1) * c m (j + 1) = -((m : ℚ) * (c m (j + 3) + c m (j + 2))) := by
  have h := congrArg (coeff (j + 3)) (HB m)
  have e1 : (1 - X) * (1 - X + X ^ 2) * d⁄dX ℚ (g ^ m)
      = d⁄dX ℚ (g ^ m) - X * d⁄dX ℚ (g ^ m) - X * d⁄dX ℚ (g ^ m) + X ^ 2 * d⁄dX ℚ (g ^ m)
        + X ^ 2 * d⁄dX ℚ (g ^ m) - X ^ 3 * d⁄dX ℚ (g ^ m) := by ring
  have e2 : -((m : ℚ⟦X⟧) * (1 + X) * g ^ m) = -((m : ℚ) • (g ^ m + X * g ^ m)) := by
    rw [smul_eq_C_mul]; simp; ring
  rw [e1, e2] at h
  simp only [map_add, map_sub, map_neg, map_smul, coeff_X_pow_mul', coeff_succ_X_mul,
    coeff_derivative, smul_eq_mul] at h
  simp at h
  unfold c
  ring_nf at h ⊢
  linear_combination h

/-- An explicit recursion for the coefficients `c m j`. -/
def f : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | _ + 1, 0 => 1
  | m + 1, 1 => f m 1 - 1
  | m + 1, j + 2 => f (m + 1) (j + 1) - f (m + 1) j + f m (j + 2) - 2 * f m (j + 1) + f m j

lemma c0 (m : ℕ) : c m 0 = 1 := by
  unfold c; simp [g]

lemma c1 (m : ℕ) : c (m + 1) 1 = c m 1 - 1 := by
  have h := congrArg (coeff (0 + 1)) (HA m)
  have e1 : (1 - X + X ^ 2 : ℚ⟦X⟧) * g ^ (m + 1) = g ^ (m + 1) - X * g ^ (m + 1) + X * (X * g ^ (m + 1)) := by ring
  have e2 : (1 - X : ℚ⟦X⟧) ^ 2 * g ^ m = g ^ m - X * g ^ m - X * g ^ m + X * (X * g ^ m) := by ring
  rw [e1, e2] at h
  simp only [map_add, map_sub, coeff_succ_X_mul] at h
  have h0 := c0 (m + 1)
  have h0' := c0 m
  unfold c at *
  simp only [coeff_zero_X_mul] at h
  linear_combination h + h0 - 2 * h0'

lemma cf : ∀ m j, c m j = (f m j : ℚ) := by
  intro m
  induction m with
  | zero => intro j; unfold c; rcases j with _ | j <;> simp [f, coeff_one]
  | succ m ih =>
    intro j
    induction j using Nat.strong_induction_on with
    | _ j hj =>
      match j with
      | 0 => rw [c0]; simp [f]
      | 1 => rw [c1, ih]; simp [f]
      | j + 2 =>
        have h := A' m j
        rw [hj (j + 1) (by omega), hj j (by omega), ih, ih, ih] at h
        simp only [f]; push_cast
        linear_combination h

lemma aval (n : ℕ) : a n = (f (n + 1) n : ℚ) := by rw [aC, cf]

end OMA.S_oeis_a185965

open OMA.S_oeis_a185965

theorem OMA.solution : type_of% @OMA.S_oeis_a185965.main := by
  constructor
  · intro n hn
    rcases (show n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | h7
    · norm_num [aval, f]
    · norm_num [aval, f]
    · obtain ⟨M, rfl⟩ : ∃ M, n = M + 7 := ⟨n - 7, by omega⟩
      simp only [aC]
      have hne : ((M : ℚ) + 4) * ((M : ℚ) + 5) ≠ 0 := by positivity
      rw [← mul_right_inj' hne, mul_zero]
      linear_combination (norm := (push_cast; ring1)) (-6*(M+2:ℚ)*(M+5:ℚ)*(2*M + 7)) * (B' (M+3) M) + (6*(M+2:ℚ)*(M+3:ℚ)*(M+5:ℚ)) * (B' (M+3) (M+1)) + (3*(7*M^3 + 79*M^2 + 282*M + 320)) * (B' (M+4) M) + (3*(M+3:ℚ)*(M^2 + 8*M + 20)) * (B' (M+4) (M+1)) + (-3*M^3 - 35*M^2 - 114*M - 100) * (B' (M+5) M) + (-(M+4:ℚ)*(13*M^2 + 135*M + 320)) * (B' (M+5) (M+1)) + (-(M+4:ℚ)*(M+5:ℚ)*(61*M + 342)) * (B' (M+6) M) + (2*(M+4:ℚ)*(54*M^2 + 583*M + 1550)) * (B' (M+6) (M+1)) + (20*(M+4:ℚ)*(M+5:ℚ)*(M+7:ℚ)) * (B' (M+7) M) + (20*(M+3:ℚ)*(M+4:ℚ)*(M+5:ℚ)) * (B' (M+7) (M+1)) + (10*(M+4:ℚ)*(M+5:ℚ)*(2*M + 13)) * (B' (M+7) (M+2)) + (5*(M+4:ℚ)*(M+5:ℚ)*(7*M + 36)) * (B' (M+8) M) + (-5*(M+4:ℚ)*(M+5:ℚ)*(5*M + 24)) * (B' (M+8) (M+1)) + (15*(M+4:ℚ)^2*(M+5:ℚ)) * (B' (M+8) (M+2)) + (15*(M+4:ℚ)*(M+5:ℚ)*(M+6:ℚ)) * (B' (M+8) (M+3)) + (6*(M+1:ℚ)*(M+2:ℚ)*(M+5:ℚ)*(2*M + 7)) * (A' (M+3) (M+1)) + (-6*(M+2:ℚ)*(M+5:ℚ)*(M^2 + 7*M + 13)) * (A' (M+3) (M+2)) + (6*(M+2:ℚ)*(M+3:ℚ)*(M+5:ℚ)^2) * (A' (M+3) (M+3)) + (-3*(M+1:ℚ)*(M+3:ℚ)*(M+6:ℚ)*(3*M + 10)) * (A' (M+4) (M+1)) + (6*(M+3:ℚ)*(M+4:ℚ)*(4*M^2 + 35*M + 70)) * (A' (M+4) (M+2)) + (3*(M+3:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(3*M + 10)) * (A' (M+4) (M+3)) + (-2*(M+1:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(3*M + 11)) * (A' (M+5) (M+1)) + (5*(M+3:ℚ)*(M+4:ℚ)*(5*M^2 + 48*M + 106)) * (A' (M+5) (M+2)) + (-2*(M+4:ℚ)*(M+5:ℚ)*(2*M^2 + 39*M + 115)) * (A' (M+5) (M+3)) + (5*(M+1:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(11*M + 64)) * (A' (M+6) (M+1)) + (-10*(M+4:ℚ)*(M+5:ℚ)*(15*M^2 + 151*M + 368)) * (A' (M+6) (M+2)) + (-5*(M+4:ℚ)*(M+5:ℚ)*(M^2 + 35*M + 162)) * (A' (M+6) (M+3)) + (5*(M+1:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(7*M + 36)) * (A' (M+7) (M+1)) + (-5*(M+4:ℚ)*(M+5:ℚ)*(19*M^2 + 183*M + 444)) * (A' (M+7) (M+2)) + (-5*(M+4:ℚ)*(M+5:ℚ)^2*(M+36:ℚ)) * (A' (M+7) (M+3))

  · intro n hn
    rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | h6
    · norm_num [aval, f]
    · norm_num [aval, f]
    · obtain ⟨M, rfl⟩ : ∃ M, n = M + 6 := ⟨n - 6, by omega⟩
      simp only [aC]
      have hne : ((M : ℚ) + 4) ≠ 0 := by positivity
      rw [← mul_right_inj' hne, mul_zero]
      linear_combination (norm := (push_cast; ring1)) (2*(M+2:ℚ)*(2*M + 7)*(19*M + 109)) * (B' (M+3) M) + (-2*(M+2:ℚ)*(M+3:ℚ)*(19*M + 109)) * (B' (M+3) (M+1)) + (-247*M^3 - 2923*M^2 - 10954*M - 13120) * (B' (M+4) M) + (-(M+3:ℚ)*(19*M^2 + 280*M + 948)) * (B' (M+4) (M+1)) + (-2*(19*M^3 + 210*M^2 + 917*M + 1458)) * (B' (M+5) M) + (2*(M+4:ℚ)*(323*M^2 + 2755*M + 5694)) * (B' (M+5) (M+1)) + ((M+4:ℚ)*(95*M^2 + 671*M + 1186)) * (B' (M+6) M) + (-(M+4:ℚ)*(19*M^2 + 261*M + 696)) * (B' (M+6) (M+1)) + (2*(M+4:ℚ)*(M+5:ℚ)*(57*M + 206)) * (B' (M+7) M) + (-4*(M+4:ℚ)*(M+5:ℚ)*(57*M + 206)) * (B' (M+7) (M+1)) + (3*(M+4:ℚ)*(M+5:ℚ)*(57*M + 206)) * (B' (M+7) (M+2)) + (-2*(M+1:ℚ)*(M+2:ℚ)*(2*M + 7)*(19*M + 109)) * (A' (M+3) (M+1)) + (2*(M+2:ℚ)*(19*M + 109)*(M^2 + 7*M + 13)) * (A' (M+3) (M+2)) + (-2*(M+2:ℚ)*(M+3:ℚ)*(M+5:ℚ)*(19*M + 109)) * (A' (M+3) (M+3)) + ((M+1:ℚ)*(M+3:ℚ)*(171*M^2 + 1556*M + 3356)) * (A' (M+4) (M+1)) + (-2*(M+3:ℚ)*(M+4:ℚ)*(133*M^2 + 1269*M + 2934)) * (A' (M+4) (M+2)) + (-(M+3:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(57*M + 346)) * (A' (M+4) (M+3)) + ((M+1:ℚ)*(M+4:ℚ)*(209*M^2 + 1653*M + 3246)) * (A' (M+5) (M+1)) + (-(M+3:ℚ)*(M+4:ℚ)*(779*M^2 + 6779*M + 14322)) * (A' (M+5) (M+2)) + ((M+4:ℚ)*(M+5:ℚ)*(589*M^2 + 4993*M + 10350)) * (A' (M+5) (M+3)) + (2*(M+1:ℚ)*(M+4:ℚ)*(M+5:ℚ)*(57*M + 206)) * (A' (M+6) (M+1)) + (-4*(M+4:ℚ)*(M+5:ℚ)*(2*M + 7)*(57*M + 206)) * (A' (M+6) (M+2)) + ((M+4:ℚ)*(M+5:ℚ)*(7*M + 29)*(57*M + 206)) * (A' (M+6) (M+3))
