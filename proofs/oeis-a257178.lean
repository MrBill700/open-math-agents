import OMAStatements.S_oeis_a257178
import Mathlib

/-
A257178: a sequence defined by a convolution recurrence satisfies the stated recurrence with
polynomial coefficients.

Let A be the generating function with rational coefficients.
- hFE: the defining recurrence says (X ^ 2 - 3 * X ^ 3) A^2 + (-1 + 3 * X) A + (1) = 0, checked coefficient by
  coefficient (the convolution sum is the coefficient of A^2).
- Then S = 2 (X ^ 2 - 3 * X ^ 3) A + (-1 + 3 * X) satisfies S^2 = R with R = 1 - 6 * X + 5 * X ^ 2 + 12 * X ^ 3.
- ode, odeA: differentiating S^2 = R gives 2 R S' = R' S, hence a first-order linear equation
  for A with polynomial coefficients; a common polynomial factor is cancelled.
- Comparing the coefficient of X^m on both sides gives the recurrence, up to a rational factor.
-/

namespace OMA.P257178

open PowerSeries

lemma ode (R S : PowerSeries ℚ) (hS : S ^ 2 = R) :
    2 * R * d⁄dX ℚ S = d⁄dX ℚ R * S := by
  have h := congrArg (d⁄dX ℚ) hS
  rw [derivative_pow] at h
  have h' : 2 * S * d⁄dX ℚ S = d⁄dX ℚ R := by simpa using h
  linear_combination (-2 * d⁄dX ℚ S) * hS + S * h'

lemma odeA (R S U V W A : PowerSeries ℚ) (hS : S ^ 2 = R) (hA : A * W = U + V * S) :
    2 * R * V * W * d⁄dX ℚ A +
        (2 * R * V * d⁄dX ℚ W - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * W) * A =
      2 * R * V * d⁄dX ℚ U - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * U := by
  have h1 := ode R S hS
  have h2 := congrArg (d⁄dX ℚ) hA
  rw [Derivation.leibniz, map_add, Derivation.leibniz] at h2
  simp only [smul_eq_mul] at h2
  linear_combination (2 * R * V) * h2 + V ^ 2 * h1 - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * hA

lemma d_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat (C (R := ℚ)) n, derivative_C]


lemma main' (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 3)
    (hrec : ∀ n, a (n + 2) = 3 ^ (n + 2) + ∑ k : Fin (n + 1), a k * a (n - k)) :
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) + 2) * a n + 6 * (-(n : ℤ) - 1) * a (n - 1) + (5 * (n : ℤ) + 4) * a (n - 2)
      + 6 * (2 * (n : ℤ) - 3) * a (n - 3) = 0 := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℚ⟦X⟧, A = PowerSeries.mk (fun n => (a n : ℚ)) := ⟨_, rfl⟩
  have hcA : ∀ n, coeff n A = (a n : ℚ) := fun n => by rw [hAdef, coeff_mk]
  have hcc : constantCoeff A = (a 0 : ℚ) := by rw [← coeff_zero_eq_constantCoeff_apply, hcA]
  have hconv : ∀ m, coeff m (A ^ 2) =
      ∑ k ∈ Finset.range (m + 1), (a k : ℚ) * (a (m - k) : ℚ) := by
    intro m
    rw [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
    simp only [hcA]
  have hrecQ : ∀ n, coeff (n + 2) A = (3 : ℚ) ^ (n + 2) + coeff n (A ^ 2) := by
    intro n
    simp only [hcA, hconv, hrec n]
    push_cast
    simp only [Fin.sum_univ_eq_sum_range (fun k => (a k : ℚ) * (a (n - k) : ℚ))]
  have h2 : a 2 = 10 := by
    have h := hrec 0
    simp [h0] at h
    linarith
  have hFE : C (1 : ℚ) * (A ^ 2 * X ^ 2) +
      C (-3 : ℚ) * (A ^ 2 * X ^ 3) +
      C (-1 : ℚ) * (A * X ^ 0) +
      C (3 : ℚ) * (A * X ^ 1) +
      C (1 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 0) = 0 := by
    ext m
    rcases m with _ | _ | _ | k <;> try (simp [coeff_C_mul, coeff_mul_X_pow', coeff_one, hcA, hcc, hconv, h0, h1, Finset.sum_range_succ, h2] <;> norm_num; done)
    have fa2 : coeff (k + 1 + 1 + 1) (C (1 : ℚ) * (A ^ 2 * X ^ 2)) = (1 : ℚ) * coeff (k + 1) (A ^ 2) := by
      have e : k + 1 + 1 + 1 = k + 1 + 2 := by omega
      conv_lhs => rw [e, coeff_C_mul, coeff_mul_X_pow]
    have fa3 : coeff (k + 1 + 1 + 1) (C (-3 : ℚ) * (A ^ 2 * X ^ 3)) = (-3 : ℚ) * coeff (k) (A ^ 2) := by
      have e : k + 1 + 1 + 1 = k + 3 := by omega
      conv_lhs => rw [e, coeff_C_mul, coeff_mul_X_pow]
    have fb0 : coeff (k + 1 + 1 + 1) (C (-1 : ℚ) * (A * X ^ 0)) = (-1 : ℚ) * coeff (k + 3) (A) := by
      have e : k + 1 + 1 + 1 = k + 3 + 0 := by omega
      conv_lhs => rw [e, coeff_C_mul, coeff_mul_X_pow]
    have fb1 : coeff (k + 1 + 1 + 1) (C (3 : ℚ) * (A * X ^ 1)) = (3 : ℚ) * coeff (k + 2) (A) := by
      have e : k + 1 + 1 + 1 = k + 2 + 1 := by omega
      conv_lhs => rw [e, coeff_C_mul, coeff_mul_X_pow]
    have fg0 : coeff (k + 1 + 1 + 1) (C (1 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 0)) = 0 := by
      have e : k + 1 + 1 + 1 = k + 3 + 0 := by omega
      rw [e, coeff_C_mul, coeff_mul_X_pow, coeff_one, if_neg (by omega), mul_zero]
    simp only [map_add, map_zero, fa2, fa3, fb0, fb1, fg0]
    linear_combination (-1 : ℚ) * hrecQ (k + 1) + (3 : ℚ) * hrecQ k
  have hFE' : (X ^ 2 - 3 * X ^ 3) * A ^ 2 + (-1 + 3 * X) * A + (1) = 0 := by
    simp only [map_neg, map_ofNat, map_one, map_zero] at hFE
    linear_combination hFE
  have hS : (2 * (X ^ 2 - 3 * X ^ 3) * A + (-1 + 3 * X)) ^ 2 = 1 - 6 * X + 5 * X ^ 2 + 12 * X ^ 3 := by
    linear_combination (4 * (X ^ 2 - 3 * X ^ 3)) * hFE'
  have hA : A * (2 * X ^ 2 - 6 * X ^ 3) = (1 - 3 * X) + 1 * (2 * (X ^ 2 - 3 * X ^ 3) * A + (-1 + 3 * X)) := by
    ring
  have hode := odeA _ _ (1 - 3 * X) 1 (2 * X ^ 2 - 6 * X ^ 3) A hS hA
  have dR : d⁄dX ℚ (1 - 6 * X + 5 * X ^ 2 + 12 * X ^ 3 : ℚ⟦X⟧) = -6 + 10 * X + 36 * X ^ 2 := by
    simp [Derivation.leibniz, d_ofNat] <;> ring
  have dU : d⁄dX ℚ (1 - 3 * X : ℚ⟦X⟧) = -3 := by
    simp [Derivation.leibniz, d_ofNat] <;> ring
  have dV : d⁄dX ℚ (1 : ℚ⟦X⟧) = 0 := by
    simp [Derivation.leibniz, d_ofNat] <;> ring
  have dW : d⁄dX ℚ (2 * X ^ 2 - 6 * X ^ 3 : ℚ⟦X⟧) = 4 * X - 18 * X ^ 2 := by
    simp [Derivation.leibniz, d_ofNat] <;> ring
  rw [dR, dU, dV, dW] at hode
  have hg : (C (-1 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 1) h
  have key : C (-4 : ℚ) * (d⁄dX ℚ A * X ^ 1) + C (24 : ℚ) * (d⁄dX ℚ A * X ^ 2) +
      C (-20 : ℚ) * (d⁄dX ℚ A * X ^ 3) + C (-48 : ℚ) * (d⁄dX ℚ A * X ^ 4) +
      C (-8 : ℚ) * (A * X ^ 0) + C (48 : ℚ) * (A * X ^ 1) + C (-56 : ℚ) * (A * X ^ 2) +
      C (-72 : ℚ) * (A * X ^ 3) = C (-8 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 0) + C (12 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 1) :=
    mul_left_cancel₀ hg (by simp only [map_neg, map_ofNat, map_one, map_zero]; linear_combination (1 : ℚ⟦X⟧) * hode)
  have tail : ∀ k : ℕ, (-4 * ((k : ℚ) + 3) - 8) * coeff (k + 3) A +
      (24 * ((k : ℚ) + 2) + 48) * coeff (k + 2) A +
      (-20 * ((k : ℚ) + 1) - 56) * coeff (k + 1) A + (-48 * (k : ℚ) - 72) * coeff k A = 0 := by
    intro k
    have hc := congrArg (coeff (k + 3)) key
    rcases k with _ | k <;> simp [coeff_C_mul, coeff_mul_X_pow', coeff_derivative] at hc ⊢ <;>
      push_cast at hc ⊢ <;> linear_combination hc
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have t := tail k
  simp only [hcA] at t
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast at t ⊢
  linear_combination (-1 / 4 : ℚ) * t

end OMA.P257178

theorem OMA.solution : type_of% @OMA.S_oeis_a257178.main :=
  OMA.P257178.main' OMA.S_oeis_a257178.a (by rw [OMA.S_oeis_a257178.a]) (by rw [OMA.S_oeis_a257178.a])
    (fun n => by rw [OMA.S_oeis_a257178.a])
