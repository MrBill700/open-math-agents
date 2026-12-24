import OMAStatements.S_oeis_a370258
-- Credit: @LordMike. Shortened from the proof by @Volkopat.
import Mathlib
open Polynomial Nat


namespace A370258P

open Finset OMA.S_oeis_a370258

private noncomputable def ca : ℚ[X] := 1 + 3 * X
private noncomputable def cb : ℚ[X] := 2 * X + 3 * X ^ 2
private noncomputable def cc : ℚ[X] := X ^ 2 + X ^ 3

private noncomputable def Phi : ℚ[X][X] :=
  1 + C ca * X + C cb * X ^ 2 +
    C cc * X ^ 3

private noncomputable def Y (s : ℕ) (q : ℚ[X][X]) :
    PowerSeries ℚ[X] :=
  PowerSeries.mk fun m => (q * Phi ^ (m + s)).coeff m

private lemma Y_add (s : ℕ) (q r : ℚ[X][X]) : Y s (q + r) = Y s q + Y s r := by
  ext m; simp [Y, add_mul]

private lemma Y_C_mul (s : ℕ) (a : ℚ[X]) (q : ℚ[X][X]) :
    Y s (C a * q) = PowerSeries.C a * Y s q := by
  ext m; simp [Y, mul_assoc, coeff_C_mul, PowerSeries.coeff_C_mul]

private lemma Y_X_mul (s : ℕ) (q : ℚ[X][X]) :
    Y s (X * q) = PowerSeries.X * Y (s + 1) q := by
  ext m
  rcases m with _ | k
  · simp [Y, mul_assoc]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [Y, PowerSeries.coeff_mk, mul_assoc, coeff_X_mul]
    rw [show k + 1 + s = k + (s + 1) by ring]

private lemma Y_Phi_mul (s : ℕ) (q : ℚ[X][X]) : Y s (Phi * q) = Y (s + 1) q := by
  ext m
  simp only [Y, PowerSeries.coeff_mk]
  rw [show q * Phi ^ (m + (s + 1)) = Phi * q * Phi ^ (m + s) by ring]

private def IsRec (F : ℕ → PowerSeries ℚ[X]) : Prop :=
  ∀ s, F (s + 1) = F s + PowerSeries.X * (PowerSeries.C ca * F (s + 1) +
    PowerSeries.X * (PowerSeries.C cb * F (s + 2) + PowerSeries.X * (PowerSeries.C cc * F (s + 3))))

private lemma Y_rec (q : ℚ[X][X]) : IsRec (fun s => Y s q) := by
  intro s
  have h : Phi * q = q + C ca * (X * q) +
      C cb * (X * (X * q)) +
      C cc * (X * (X * (X * q))) := by
    rw [Phi]; ring
  have h2 := Y_Phi_mul s q
  simp only [h, Y_add, Y_C_mul, Y_X_mul] at h2
  simp only
  linear_combination -h2

private lemma cXm (n : ℕ) (f : PowerSeries ℚ[X]) :
    PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

private lemma rec_unique (F G : ℕ → PowerSeries ℚ[X]) (hF : IsRec F) (hG : IsRec G)
    (h0 : F 0 = G 0) : ∀ s, F s = G s := by
  have key : ∀ m s, PowerSeries.coeff m (F s) = PowerSeries.coeff m (G s) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s
      induction s with
      | zero => rw [h0]
      | succ s ihs =>
        rw [hF, hG]
        simp only [map_add, cXm, PowerSeries.coeff_C_mul]
        rw [ihs]
        split_ifs with h1 h2 h3
        · rfl
        · rw [ih (m - 1) (by omega)]
        · rw [ih (m - 1) (by omega), ih (m - 1 - 1) (by omega)]
        · rw [ih (m - 1) (by omega), ih (m - 1 - 1) (by omega), ih (m - 1 - 1 - 1) (by omega)]
  intro s; exact PowerSeries.ext (fun m => key m s)

private lemma rec_mul (F : ℕ → PowerSeries ℚ[X]) (hF : IsRec F)
    (S : PowerSeries ℚ[X]) : IsRec (fun s => S * F s) := by
  intro s
  have h := hF s
  simp only
  linear_combination S * h

private noncomputable def Qs (s : ℕ) : PowerSeries ℚ[X] :=
  Y s 1 - PowerSeries.X * Y s (derivative Phi)

private lemma Qs_rec : IsRec Qs := by
  intro s
  have h1 := Y_rec 1 s
  have h2 := Y_rec (derivative Phi) s
  simp only at h1 h2
  simp only [Qs]
  linear_combination h1 - PowerSeries.X * h2

private lemma coeff_Qs (s m : ℕ) :
    ((m : ℚ[X]) + s) * PowerSeries.coeff m (Qs s) =
      (s : ℚ[X]) * (Phi ^ (m + s)).coeff m := by
  rcases m with _ | k
  · simp [Qs, Y]
  · rw [Qs, map_sub, PowerSeries.coeff_succ_X_mul]
    simp only [Y, PowerSeries.coeff_mk, one_mul]
    rw [show k + 1 + s = k + s + 1 by omega]
    have hd := coeff_derivative (Phi ^ (k + s + 1)) k
    rw [derivative_pow_succ, mul_assoc, coeff_C_mul,
      mul_comm (Phi ^ (k + s)) (derivative Phi)] at hd
    push_cast at hd ⊢
    linear_combination -hd

private lemma Qs_zero : Qs 0 = 1 := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [Qs, Y]
  | succ k =>
    have h := coeff_Qs 0 (k + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, zero_mul] at h
    simpa [PowerSeries.coeff_one] using (mul_eq_zero.mp h).resolve_left (cast_add_one_ne_zero k)

private noncomputable def Gser : PowerSeries ℚ[X] := Y 0 1

private lemma L_pow_coeff (M j : ℕ) :
    ((1 + C X * X : ℚ[X][X]) ^ M).coeff j =
      C ((M.choose j : ℕ) : ℚ) * X ^ j := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast,
    coeff_mul_C, coeff_C_mul_X_pow]
  rw [sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    simp only [mem_range, not_lt] at hj
    simp [choose_eq_zero_of_lt (by omega : M < j)]

private lemma Phi_eq : Phi = (1 + C X * X + X) * (1 + C X * X) ^ 2 := by
  simp only [Phi, ca, cb, cc, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

private lemma Phi_pow_coeff (N m : ℕ) : (Phi ^ N).coeff m =
    ∑ i ∈ range (N + 1), C ((N.choose i : ℕ) : ℚ) *
      (if N - i ≤ m then C (((2 * N + i).choose (m - (N - i)) : ℕ) : ℚ) * X ^ (m - (N - i))
        else 0) := by
  rw [Phi_eq, mul_pow, add_pow, sum_mul, finsetSum_coeff]
  refine sum_congr rfl (fun i _ => ?_)
  rw [show (1 + C X * X) ^ i * X ^ (N - i) * ((N.choose i : ℕ) : ℚ[X][X]) *
      ((1 + C X * X) ^ 2) ^ N = C ((N.choose i : ℕ) : ℚ[X]) *
      (X ^ (N - i) * (1 + C X * X) ^ (2 * N + i)) by rw [map_natCast, ← pow_mul, pow_add]; ring]
  rw [coeff_C_mul, coeff_X_pow_mul', L_pow_coeff]
  simp only [map_natCast]

private lemma R_eq (n : ℕ) : (Phi ^ n).coeff n = R n := by
  rw [Phi_pow_coeff, R]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [mem_range] at hi
  rw [if_pos (Nat.sub_le n i), show n - (n - i) = i by omega, Nat.cast_mul, map_mul, mul_assoc]

private lemma coeff_G1 (k : ℕ) : PowerSeries.coeff (k + 1) Gser = R (k + 1) := by
  simpa [Gser, Y] using R_eq (k + 1)

private lemma coeff_G0 : PowerSeries.coeff 0 Gser = 1 := by
  simp [Gser, Y]

private lemma cancelC (m : ℕ) (x : ℚ) :
    ((m : ℚ[X]) + 1) * C (x / ((m + 1 : ℕ) : ℚ)) = C x := by
  rw [show ((m : ℚ[X]) + 1) = C ((m : ℚ) + 1) by simp, ← map_mul]
  congr 1
  have : ((m : ℚ) + 1) ≠ 0 := cast_add_one_ne_zero m
  push_cast
  field_simp

private lemma Icc_sum (n : ℕ) (f : ℕ → ℚ[X]) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private lemma Bstmt_eq (m : ℕ) :
    (Phi ^ (m + 1)).coeff m = ((m : ℚ[X]) + 1) * B m := by
  have hB : B m = ∑ k ∈ Icc 1 (m + 1), C (T102537 (m + 1) k) * X ^ (k - 1) := by
    rcases m with _ | m
    · simp [B, T102537]
    · rw [B, if_neg (succ_ne_zero m)]
  rw [hB, mul_sum, Phi_pow_coeff, sum_range_succ', if_neg (by omega : ¬ (m + 1 - 0 ≤ m)),
    mul_zero, add_zero, Icc_sum]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [mem_range] at hi
  rw [if_pos (by omega : m + 1 - (i + 1) ≤ m), show m - (m + 1 - (i + 1)) = i by omega,
    T102537, ← mul_assoc ((m : ℚ[X]) + 1), cancelC]
  simp only [cast_mul, map_mul, map_natCast, Nat.add_sub_cancel]
  ring

private lemma coeff_Q (m : ℕ) : PowerSeries.coeff m (Qs 1) = B m := by
  apply mul_left_cancel₀ (cast_add_one_ne_zero (R := ℚ[X]) m)
  rw [← Bstmt_eq]
  simpa using coeff_Qs 1 m

private lemma main' (n : ℕ) (_hn : 1 ≤ n) : (n : ℚ[X]) * B n =
    ∑ j ∈ Icc 1 n, R j * B (n - j) := by
  have h : Y 1 1 = Gser * Qs 1 := rec_unique (fun s => Y s 1) (fun s => Gser * Qs s)
    (Y_rec 1) (rec_mul _ Qs_rec _) (by simp [Qs_zero, Gser]) 1
  have h2 := congrArg (PowerSeries.coeff n) h
  simp only [Y, PowerSeries.coeff_mk, one_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
    coeff_Q, coeff_G1, coeff_G0, Bstmt_eq, Nat.sub_zero, one_mul] at h2
  rw [Icc_sum]
  linear_combination h2

end A370258P

theorem OMA.solution : type_of% @OMA.S_oeis_a370258.main := A370258P.main'
