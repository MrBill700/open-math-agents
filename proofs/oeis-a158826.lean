import OMAStatements.S_oeis_a158826

namespace OMA.P158826

/-- The operator: `L x g t1 t2 t3 t4` is the coefficient combination of the ODE, with `x` for X,
`g` for G and `ti` for theta^i G. -/
def L {R : Type*} [CommRing R] (x g t1 t2 t3 t4 : R) : R :=
  (-6960 * x ^ 4 + 3840 * x ^ 5) * g
    + (-6318 + 52776 * x - 145080 * x ^ 2 + 167320 * x ^ 3 - 52352 * x ^ 4 + 16384 * x ^ 5) * t1
    + (11583 - 124812 * x + 424344 * x ^ 2 - 582320 * x ^ 3 + 643840 * x ^ 4 - 229376 * x ^ 5) * t2
    + (-6318 + 94860 * x - 470448 * x ^ 2 + 738176 * x ^ 3 + 382976 * x ^ 4 - 1048576 * x ^ 5) * t3
    + (1053 - 22824 * x + 191184 * x ^ 2 - 769024 * x ^ 3 + 1470464 * x ^ 4 - 1048576 * x ^ 5) * t4

lemma L_smul {R : Type*} [CommRing R] (a x g t1 t2 t3 t4 : R) :
    a * L x g t1 t2 t3 t4 = L x (a * g) (a * t1) (a * t2) (a * t3) (a * t4) := by
  unfold L
  ring

section Poly

open Polynomial

noncomputable def q (p : ℤ[X]) : ℤ[X] := p - p * p

noncomputable def Fp : ℤ[X] := q (q (q X))

noncomputable abbrev U0 : ℤ[X] := derivative Fp

noncomputable abbrev U1 : ℤ[X] := derivative U0

noncomputable def P2 : ℤ[X] := Fp * (U0 * U0 - ((1 : ℕ) : ℤ[X]) * (U1 * Fp))

noncomputable def P3 : ℤ[X] := Fp * (derivative P2 * U0 - ((3 : ℕ) : ℤ[X]) * (U1 * P2))

noncomputable def P4 : ℤ[X] := Fp * (derivative P3 * U0 - ((5 : ℕ) : ℤ[X]) * (U1 * P3))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma key : L Fp (X * U0 ^ 7) (Fp * U0 ^ 6) (P2 * U0 ^ 4) (P3 * U0 ^ 2) P4
    = (-3480 * Fp ^ 4 + 1920 * Fp ^ 5) * U0 ^ 7 := by
  simp [L, P4, P3, P2, U0, U1, Fp, q]
  ring

end Poly

open PowerSeries
open Polynomial (aeval)

noncomputable def Cz : ℤ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℤ)

lemma Cz_eq : Cz = 1 + X * (Cz * Cz) := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  have e : PowerSeries.map (Nat.castRingHom ℤ) catalanSeries = Cz := by
    ext n
    simp [catalanSeries, Cz]
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one, e] at h
  linear_combination -h

lemma f_eq : OMA.S_oeis_a158826.f = X + OMA.S_oeis_a158826.f * OMA.S_oeis_a158826.f := by
  show X * Cz = X + (X * Cz) * (X * Cz)
  linear_combination X * Cz_eq

lemma f_const : constantCoeff OMA.S_oeis_a158826.f = 0 := by
  show constantCoeff (X * Cz) = 0
  simp

lemma subst_f (g : ℤ⟦X⟧) (hg : constantCoeff g = 0) :
    PowerSeries.subst g OMA.S_oeis_a158826.f
      = g + PowerSeries.subst g OMA.S_oeis_a158826.f * PowerSeries.subst g OMA.S_oeis_a158826.f := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h := congrArg (PowerSeries.subst g) f_eq
  rw [subst_add hs, subst_mul hs, subst_X hs] at h
  exact h

noncomputable def G2 : ℤ⟦X⟧ := PowerSeries.subst OMA.S_oeis_a158826.f OMA.S_oeis_a158826.f

noncomputable def G : ℤ⟦X⟧ := PowerSeries.subst G2 OMA.S_oeis_a158826.f

lemma G2_const : constantCoeff G2 = 0 :=
  constantCoeff_subst_eq_zero f_const _ f_const

lemma G2_eq : G2 = OMA.S_oeis_a158826.f + G2 * G2 := subst_f _ f_const

lemma G_eq : G = G2 + G * G := subst_f G2 G2_const

lemma hX : aeval G Fp = X := by
  have h3 : G - G * G = G2 := by linear_combination G_eq
  have h2 : G2 - G2 * G2 = OMA.S_oeis_a158826.f := by linear_combination G2_eq
  have h1 : OMA.S_oeis_a158826.f - OMA.S_oeis_a158826.f * OMA.S_oeis_a158826.f = X := by
    linear_combination f_eq
  simp only [Fp, q, map_sub, map_mul, Polynomial.aeval_X]
  rw [h3, h2, h1]

noncomputable def w : ℤ⟦X⟧ := d⁄dX ℤ G

lemma daeval (p : Polynomial ℤ) : d⁄dX ℤ (aeval G p) = aeval G (Polynomial.derivative p) * w := by
  rw [Derivation.map_aeval, smul_eq_mul]
  rfl

lemma hw : w * aeval G U0 = 1 := by
  have h := congrArg (d⁄dX ℤ) hX
  rw [daeval, derivative_X] at h
  linear_combination h

lemma hDw : d⁄dX ℤ w = -(w ^ 3 * aeval G U1) := by
  have h := congrArg (d⁄dX ℤ) hw
  rw [Derivation.leibniz, daeval, Derivation.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  linear_combination w * h - (d⁄dX ℤ w) * hw

lemma tstep (P : Polynomial ℤ) (m : ℕ) (T : ℤ⟦X⟧) (hT : T = aeval G P * w ^ (m + 1)) :
    X * d⁄dX ℤ T
      = aeval G (Fp * (Polynomial.derivative P * U0 - ((m + 1 : ℕ) : Polynomial ℤ) * (U1 * P)))
        * w ^ (m + 3) := by
  rw [hT, Derivation.leibniz, Derivation.leibniz_pow, daeval, hDw]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_sub, map_natCast, hX]
  push_cast
  linear_combination (-(X * aeval G (Polynomial.derivative P) * w ^ (m + 2))) * hw

lemma tu (w U A : ℤ⟦X⟧) (hw : w * U = 1) (b c : ℕ) : U ^ (c + b) * (A * w ^ b) = U ^ c * A := by
  have hb : (w * U) ^ b = 1 := by rw [hw, one_pow]
  linear_combination (U ^ c * A) * hb

noncomputable def T1 : ℤ⟦X⟧ := X * d⁄dX ℤ G

noncomputable def T2 : ℤ⟦X⟧ := X * d⁄dX ℤ T1

noncomputable def T3 : ℤ⟦X⟧ := X * d⁄dX ℤ T2

noncomputable def T4 : ℤ⟦X⟧ := X * d⁄dX ℤ T3

lemma hT1 : T1 = aeval G Fp * w ^ 1 := by
  rw [hX]
  simp [T1, w]

lemma hT2 : T2 = aeval G P2 * w ^ 3 := tstep Fp 0 T1 hT1

lemma hT3 : T3 = aeval G P3 * w ^ 5 := tstep P2 2 T2 hT2

lemma hT4 : T4 = aeval G P4 * w ^ 7 := tstep P3 4 T3 hT3

lemma ode : L X G T1 T2 T3 T4 = -3480 * X ^ 4 + 1920 * X ^ 5 := by
  have hU : aeval G U0 ≠ 0 := fun h => by simpa [h] using hw
  have h1 : aeval G U0 ^ 7 * T1 = aeval G U0 ^ 6 * X := by
    rw [hT1, hX]
    exact tu w _ X hw 1 6
  have h2 : aeval G U0 ^ 7 * T2 = aeval G U0 ^ 4 * aeval G P2 := by
    rw [hT2]
    exact tu w _ _ hw 3 4
  have h3 : aeval G U0 ^ 7 * T3 = aeval G U0 ^ 2 * aeval G P3 := by
    rw [hT3]
    exact tu w _ _ hw 5 2
  have h4 : aeval G U0 ^ 7 * T4 = aeval G P4 := by
    rw [hT4]
    have := tu w _ (aeval G P4) hw 7 0
    rw [pow_zero, one_mul] at this
    exact this
  have hk := congrArg (aeval G) key
  simp only [L, map_add, map_mul, map_pow, map_neg, map_ofNat, map_sub, hX,
    Polynomial.aeval_X] at hk
  apply mul_left_cancel₀ (pow_ne_zero 7 hU)
  rw [L_smul, h1, h2, h3, h4]
  simp only [L]
  linear_combination hk

lemma coeff_theta (H : ℤ⟦X⟧) (k : ℕ) :
    coeff k (X * d⁄dX ℤ H) = (k : ℤ) * coeff k H := by
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma cT1 (k : ℕ) : coeff k T1 = (k : ℤ) * coeff k G := coeff_theta G k

lemma cT2 (k : ℕ) : coeff k T2 = (k : ℤ) ^ 2 * coeff k G := by
  unfold T2
  rw [coeff_theta, cT1]
  ring

lemma cT3 (k : ℕ) : coeff k T3 = (k : ℤ) ^ 3 * coeff k G := by
  unfold T3
  rw [coeff_theta, cT2]
  ring

lemma cT4 (k : ℕ) : coeff k T4 = (k : ℤ) ^ 4 * coeff k G := by
  unfold T4
  rw [coeff_theta, cT3]
  ring

theorem cnum (k : ℕ) [Nat.AtLeastTwo k] (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n ((no_index (OfNat.ofNat k) : ℤ⟦X⟧) * f) = (OfNat.ofNat k : ℤ) * coeff n f := by
  rw [← map_ofNat C k, coeff_C_mul]

end OMA.P158826

open OMA.S_oeis_a158826 OMA.P158826 in
theorem OMA.solution : type_of% @OMA.S_oeis_a158826.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have h := congrArg (PowerSeries.coeff (m + 6)) ode
  simp only [L, map_add, map_neg, add_mul, sub_mul, neg_mul, mul_assoc, cnum, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_succ_X_mul, cT1, cT2, cT3, cT4, PowerSeries.coeff_X_pow, map_sub] at h
  have ha : ∀ k, a k = PowerSeries.coeff k G := fun k => rfl
  simp only [ha]
  norm_num
  push_cast at h ⊢
  linear_combination h
