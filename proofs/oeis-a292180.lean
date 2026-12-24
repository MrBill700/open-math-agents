import OMAStatements.S_oeis_a292180

/-!
Proof of the OEIS A292180 conjecture.

Idea: pairing `m` with `-m` gives `pairSeries m = A - rescale (-1) A` for `A = (1+X)^m (1-X)^(-m)`.
Since `(1+X)/(1-X) = 1 + 2 X/(1-X)`, the binomial theorem modulo 4 gives `[X^d] A = 2m + 4k`.
For odd `m` and `d` the difference has coefficient `4m + 8k`, so it is `4` mod `8`.
For an odd square `k`, the number of divisors is odd, so the sum is `4` mod `8`.
-/

namespace A292180Proof

open Finset PowerSeries OMA.S_oeis_a292180

private lemma binom_mod (x : PowerSeries ℤ) (m : ℕ) :
    ∃ q, (1 + x) ^ m = 1 + (m : PowerSeries ℤ) * x + x ^ 2 * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨m + q + x * q, by rw [pow_succ, hq]; push_cast; ring⟩

private lemma cXI (d : ℕ) (hd : 0 < d) : (X * invOneSubX).coeff d = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  simp [coeff_succ_X_mul, invOneSubX]

private lemma coeff_A (m d : ℕ) (hd : 0 < d) :
    ∃ k : ℤ, ((1 + X) ^ m * invOneSubX ^ m).coeff d = 2 * m + 4 * k := by
  have h0 : (1 - X) * invOneSubX = 1 := by
    unfold invOneSubX; rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℤ
  have h1 : (1 + X) * invOneSubX = 1 + 2 * (X * invOneSubX) := by
    linear_combination h0
  obtain ⟨q, hq⟩ := binom_mod (2 * (X * invOneSubX)) m
  refine ⟨((X * invOneSubX) ^ 2 * q).coeff d, ?_⟩
  rw [← mul_pow, h1, hq]
  have e : 1 + (m : PowerSeries ℤ) * (2 * (X * invOneSubX)) + (2 * (X * invOneSubX)) ^ 2 * q
      = 1 + C (2 * (m : ℤ)) * (X * invOneSubX) + C 4 * ((X * invOneSubX) ^ 2 * q) := by
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  rw [e, map_add, map_add, coeff_one, if_neg hd.ne', coeff_C_mul, coeff_C_mul, cXI d hd]
  ring

private lemma pair_mod (m d : ℕ) (hm : Odd m) (hd : Odd d) : (pairSeries m).coeff d % 8 = 4 := by
  have hr : rescale (-1 : ℤ) ((1 + X) ^ m * invOneSubX ^ m) = (1 - X) ^ m * invOneAddX ^ m := by
    have hinv : rescale (-1 : ℤ) invOneSubX = invOneAddX := by
      ext j; simp [invOneSubX, invOneAddX, coeff_rescale]
    simp [map_pow, rescale_X, hinv, sub_eq_add_neg]
  have hp : pairSeries m =
      (1 + X) ^ m * invOneSubX ^ m - rescale (-1 : ℤ) ((1 + X) ^ m * invOneSubX ^ m) := by
    rw [hr]; unfold pairSeries; rw [hm.neg_one_pow]; ring
  obtain ⟨k, hk⟩ := coeff_A m d hd.pos
  rw [hp, map_sub, coeff_rescale, hd.neg_one_pow, hk]
  obtain ⟨j, rfl⟩ := hm
  push_cast
  omega

theorem solve : type_of% @main := by
  intro n hn
  have hK : Odd ((2 * n - 1) ^ 2) := (show Odd (2 * n - 1) from ⟨n - 1, by omega⟩).pow
  have hne : (2 * n - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hcard : ((2 * n - 1) ^ 2).divisors.card % 2 = 1 := by
    apply Nat.odd_iff.mp
    rw [Nat.card_divisors hne]
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro x _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact odd_two_mul_add_one _
  have hmod : A292180 ((2 * n - 1) ^ 2) % 8 = 4 := by
    unfold A292180
    rw [Finset.sum_int_mod]
    have h4 : (∑ m ∈ ((2 * n - 1) ^ 2).divisors, (pairSeries m).coeff ((2 * n - 1) ^ 2 / m) % 8)
        = ∑ _m ∈ ((2 * n - 1) ^ 2).divisors, (4 : ℤ) :=
      Finset.sum_congr rfl fun m hm => pair_mod _ _
        (hK.of_dvd_nat (Nat.dvd_of_mem_divisors hm))
        (hK.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm)))
    rw [h4, Finset.sum_const, nsmul_eq_mul]
    omega
  generalize A292180 ((2 * n - 1) ^ 2) = A at hmod ⊢
  exact ⟨by omega, ⟨A / 8, by omega⟩⟩

end A292180Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a292180.main :=
  A292180Proof.solve
