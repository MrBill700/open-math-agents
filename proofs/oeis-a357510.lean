import OMAStatements.S_oeis_a357510
import Mathlib

/-!
# Proof of the conjecture of OEIS A357510 (Peter Bala, Oct 01 2022)

`a(n) = Sum_{k = 0..n} k * binomial(n,k)^2 * binomial(n+k,k)^2`, and the claim is
`a(p-1) == 0 (mod p^4)` for every prime `p >= 5`.

## Proof

Put `T_k = C(p-1,k) * C(p-1+k,k)`. For all `n`, `m` the integer identity

  `((m+1)!)^2 * C(n,m+1) * C(n+m+1,m+1) = (n+1) * (n-m) * prod_{i<m} ((n+1)^2 - (i+1)^2)`

holds (induction on `m`). With `n = p - 1` and `k = m + 1 < p` the right side is divisible by `p` and
`(k!)^2` is not, so `T_k = p * b_k` and `(k!)^2 * b_k = (p-k) * prod_{i<k-1} (p^2 - (i+1)^2)`.
Modulo `p^2` the product is `(-1)^(k-1) * ((k-1)!)^2`; cancelling the unit `((k-1)!)^2` and squaring
gives `k^4 * b_k^2 = (p-k)^2 = k^2 - 2*p*k`, hence `k * b_k^2 = 1/k - 2*p/k^2` in `ZMod (p^2)`.

In `ZMod (p^2)`, `1/k + 1/(p-k) = -p/k^2`, so the reflection `k -> p-k` gives
`2 * sum_{k=1}^{p-1} 1/k = -p * sum_{k=1}^{p-1} 1/k^2`. In `ZMod p` the sum of `1/k^2` over the
nonzero residues is `0` for `p >= 5` (inversion permutes the nonzero residues, so the sum equals
`sum x^2`, which vanishes because `2 < p - 1`), so
`p * sum 1/k^2 = 0` in `ZMod (p^2)`. Therefore `2 * sum_{k=1}^{p-1} k * b_k^2 = -5 * p * sum 1/k^2 = 0`
in `ZMod (p^2)`, and `2` is a unit: `p^2` divides `sum_{k=1}^{p-1} k * b_k^2`. Finally
`a(p-1) = sum_k k * T_k^2 = p^2 * sum_{k=1}^{p-1} k * b_k^2` is divisible by `p^4`.
-/

abbrev Z2 (p : ℕ) : Type := ZMod (p ^ 2)

/-- `((m+1)!)^2 * C(n,m+1) * C(n+m+1,m+1) = (n+1) * (n-m) * prod_{i<m} ((n+1)^2 - (i+1)^2)` in the
integers, for all `n` and `m`. -/
private lemma fact_sq_mul_choose (n m : ℕ) :
    ((m + 1).factorial : ℤ) ^ 2 * (n.choose (m + 1) : ℤ) * ((n + (m + 1)).choose (m + 1) : ℤ) =
      ((n : ℤ) + 1) * ((n : ℤ) - m) *
        ∏ i ∈ Finset.range m, (((n : ℤ) + 1) ^ 2 - ((i : ℤ) + 1) ^ 2) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have h1 : (n.choose (m + 1 + 1) : ℤ) * ((m : ℤ) + 2) =
        (n.choose (m + 1) : ℤ) * ((n : ℤ) - ((m : ℤ) + 1)) := by
      rcases Nat.lt_or_ge n (m + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt (show n < m + 1 + 1 by omega), Nat.choose_eq_zero_of_lt h]
        simp
      · have hc := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq n (m + 1))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at hc
        push_cast at hc
        linear_combination hc
    have h2 : ((n + (m + 1 + 1)).choose (m + 1 + 1) : ℤ) * ((m : ℤ) + 2) =
        ((n + (m + 1)).choose (m + 1) : ℤ) * ((n : ℤ) + m + 2) := by
      have hn : (n + (m + 1) + 1) * (n + (m + 1)).choose (m + 1) =
          (n + (m + 1 + 1)).choose (m + 1 + 1) * (m + 1 + 1) :=
        Nat.add_one_mul_choose_eq (n + (m + 1)) (m + 1)
      have hc := congrArg (Nat.cast (R := ℤ)) hn
      push_cast at hc
      linear_combination -hc
    rw [Finset.prod_range_succ, Nat.factorial_succ (m + 1)]
    push_cast
    linear_combination
      (((m + 1).factorial : ℤ) ^ 2 * ((n + (m + 1 + 1)).choose (m + 1 + 1) : ℤ) *
          ((m : ℤ) + 2)) * h1 +
        (((m + 1).factorial : ℤ) ^ 2 * (n.choose (m + 1) : ℤ) * ((n : ℤ) - ((m : ℤ) + 1))) * h2 +
        (((n : ℤ) - ((m : ℤ) + 1)) * ((n : ℤ) + m + 2)) * ih

private lemma p_sq_zero (p : ℕ) : ((p : Z2 p) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma coprime_p2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    Nat.Coprime k (p ^ 2) :=
  ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm).pow_right 2

private lemma mul_inv_p2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    (k : Z2 p) * (k : Z2 p)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one k (coprime_p2 hp hk0 hkp)

/-- Modulo `p^2` the product `prod_{i<m} (p^2 - (i+1)^2)` is `(-1)^m * (m!)^2`. -/
private lemma prod_zmod (p m : ℕ) :
    ∏ i ∈ Finset.range m, ((p : Z2 p) ^ 2 - ((i : Z2 p) + 1) ^ 2) =
      (-1 : Z2 p) ^ m * (m.factorial : Z2 p) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    linear_combination
      ((-1 : Z2 p) ^ m * (m.factorial : Z2 p) ^ 2) * p_sq_zero p

/-- For `k = m + 1 < p`: `C(p-1,k) * C(p-1+k,k) = p * b` with `k^4 * b^2 = k^2 - 2*p*k` modulo `p^2`. -/
private lemma key_zmod {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m + 1 < p) :
    ∃ b : ℤ, ((p - 1).choose (m + 1) : ℤ) * ((p - 1 + (m + 1)).choose (m + 1) : ℤ) = (p : ℤ) * b ∧
      ((m + 1 : ℕ) : Z2 p) ^ 4 * (b : Z2 p) ^ 2 =
        ((m + 1 : ℕ) : Z2 p) ^ 2 -
          2 * (p : Z2 p) * ((m + 1 : ℕ) : Z2 p) := by
  have hA := fact_sq_mul_choose (p - 1) m
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have := hp.one_le
    omega
  rw [hp1, sub_add_cancel] at hA
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p : ℤ) ∣ ((m + 1).factorial : ℤ) ^ 2 := fun h => by
    have := hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h))
    omega
  have hdvd : (p : ℤ) ∣
      ((p - 1).choose (m + 1) : ℤ) * ((p - 1 + (m + 1)).choose (m + 1) : ℤ) := by
    have h : (p : ℤ) ∣ ((m + 1).factorial : ℤ) ^ 2 *
        (((p - 1).choose (m + 1) : ℤ) * ((p - 1 + (m + 1)).choose (m + 1) : ℤ)) := by
      rw [← mul_assoc, hA, mul_assoc]
      exact dvd_mul_right _ _
    exact (hpZ.dvd_or_dvd h).resolve_left hnd
  obtain ⟨b, hb⟩ := hdvd
  refine ⟨b, hb, ?_⟩
  have hX : ((m + 1).factorial : ℤ) ^ 2 * b =
      ((p : ℤ) - 1 - m) * ∏ i ∈ Finset.range m, ((p : ℤ) ^ 2 - ((i : ℤ) + 1) ^ 2) := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    linear_combination hA - ((m + 1).factorial : ℤ) ^ 2 * hb
  have hXR := congrArg (Int.cast (R := Z2 p)) hX
  push_cast at hXR
  rw [prod_zmod] at hXR
  have hfac : ((m + 1).factorial : Z2 p) =
      ((m : Z2 p) + 1) * (m.factorial : Z2 p) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac] at hXR
  have hkm : ((m + 1 : ℕ) : Z2 p) = (m : Z2 p) + 1 := by
    push_cast
    ring
  rw [hkm]
  have hu : IsUnit (m.factorial : Z2 p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := hp.dvd_factorial.mp hd
        omega)).symm).pow_right 2)
  have h' : ((m : Z2 p) + 1) ^ 2 * (b : Z2 p) =
      ((p : Z2 p) - ((m : Z2 p) + 1)) * (-1 : Z2 p) ^ m := by
    apply (hu.pow 2).mul_left_cancel
    linear_combination hXR
  have hs : ((-1 : Z2 p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨m, by ring⟩
  linear_combination
    (((m : Z2 p) + 1) ^ 2 * (b : Z2 p) +
        ((p : Z2 p) - ((m : Z2 p) + 1)) * (-1 : Z2 p) ^ m) * h' +
      ((p : Z2 p) - ((m : Z2 p) + 1)) ^ 2 * hs + p_sq_zero p

/-- `sum_{k=1}^{p-1} k^(-2) = 0` in `ZMod p` for a prime `p >= 5`. -/
private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ∑ x : ZMod p, x ^ 2 = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)
  have hinv : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_bijective _ (Function.Involutive.bijective inv_inv) _ _ fun x => rfl
  refine Eq.trans (Finset.sum_bij_ne_zero (fun k _ _ => (k : ZMod p))
    (fun k _ _ => Finset.mem_univ _) ?_ ?_ fun k _ _ => rfl) (hinv.trans hz)
  · intro a ha _ b hb _ h
    simp only [Finset.mem_Ico] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro b _ hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb
    exact ⟨b.val, Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr hb0, ZMod.val_lt b⟩,
      by rwa [ZMod.natCast_zmod_val], ZMod.natCast_zmod_val b⟩

/-- An element of `ZMod (p^2)` that reduces to `0` modulo `p` is killed by `p`. -/
private lemma p_mul_eq_zero_of_castHom {p : ℕ} (hp : p.Prime) (w : Z2 p)
    (h : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) w = 0) :
    (p : Z2 p) * w = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
  have hval : p ∣ w.val := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [← ZMod.natCast_zmod_val w, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact dvd_trans (dvd_of_eq (sq p)) (mul_dvd_mul_left p hval)

/-- `p * sum_{k=1}^{p-1} k^(-2) = 0` in `ZMod (p^2)` for a prime `p >= 5`. -/
private lemma p_mul_sum_inv_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : Z2 p) * ∑ k ∈ Finset.Ico 1 p, ((k : Z2 p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  apply p_mul_eq_zero_of_castHom hp
  rw [map_sum]
  refine Eq.trans ?_ (sum_inv_sq_zmod_p hp hp5)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Ico.mp hk
  have hm := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
    (mul_inv_p2 hp hk'.1 hk'.2)
  simp only [map_mul, map_one, map_natCast] at hm
  have hkne : (k : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hk'.1 hk'.2 ((ZMod.natCast_eq_zero_iff k p).mp h)
  rw [map_pow]
  congr 1
  exact mul_left_cancel₀ hkne (by rw [hm, mul_inv_cancel₀ hkne])

/-- `1/k + 1/(p-k) = -p/k^2` in `ZMod (p^2)`. -/
private lemma inv_add_inv_reflect {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    (k : Z2 p)⁻¹ + ((p - k : ℕ) : Z2 p)⁻¹ =
      -((p : Z2 p) * ((k : Z2 p)⁻¹) ^ 2) := by
  have h1 := mul_inv_p2 hp hk0 hkp
  have h2 := mul_inv_p2 hp (k := p - k) (by omega) (by omega)
  have hcast : ((p - k : ℕ) : Z2 p) = (p : Z2 p) - (k : Z2 p) := Nat.cast_sub hkp.le
  rw [hcast] at h2 ⊢
  linear_combination
    (1 + (p : Z2 p) * (k : Z2 p)⁻¹) *
        (-(k : Z2 p)⁻¹ * h2 -
          ((p : Z2 p) - (k : Z2 p))⁻¹ * h1) +
      (((k : Z2 p)⁻¹) ^ 2 * ((p : Z2 p) - (k : Z2 p))⁻¹) * p_sq_zero p

/-- `2 * sum_{k=1}^{p-1} 1/k = -p * sum_{k=1}^{p-1} 1/k^2` in `ZMod (p^2)`. -/
private lemma two_mul_sum_inv {p : ℕ} (hp : p.Prime) :
    2 * ∑ k ∈ Finset.Ico 1 p, (k : Z2 p)⁻¹ =
      -((p : Z2 p) * ∑ k ∈ Finset.Ico 1 p, ((k : Z2 p)⁻¹) ^ 2) := by
  have hrefl : ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : Z2 p)⁻¹ =
      ∑ k ∈ Finset.Ico 1 p, (k : Z2 p)⁻¹ := by
    simpa using Finset.sum_Ico_reflect (fun k : ℕ => (k : Z2 p)⁻¹) 1 (show p ≤ p + 1 by omega)
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      (k : Z2 p)⁻¹ + ((p - k : ℕ) : Z2 p)⁻¹ = -((p : Z2 p) * ((k : Z2 p)⁻¹) ^ 2) :=
    fun k hk => inv_add_inv_reflect hp (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have key := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, hrefl, Finset.sum_neg_distrib, ← Finset.mul_sum] at key
  linear_combination key

/-- The sum `sum_{k=1}^{p-1} k * b_k^2` vanishes in `ZMod (p^2)`. -/
private lemma sum_zmod_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (b : ℕ → ℤ)
    (hb : ∀ k ∈ Finset.Ico 1 p,
      (k : Z2 p) ^ 4 * ((b k : ℤ) : Z2 p) ^ 2 =
        (k : Z2 p) ^ 2 - 2 * (p : Z2 p) * (k : Z2 p)) :
    ∑ k ∈ Finset.Ico 1 p, (k : Z2 p) * ((b k : ℤ) : Z2 p) ^ 2 = 0 := by
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      (k : Z2 p) * ((b k : ℤ) : Z2 p) ^ 2 =
        (k : Z2 p)⁻¹ - 2 * ((p : Z2 p) * ((k : Z2 p)⁻¹) ^ 2) := by
    intro k hk
    have hbk := hb k hk
    have h1 := mul_inv_p2 hp (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    linear_combination ((k : Z2 p)⁻¹) ^ 3 * hbk +
      (-(k : Z2 p) * ((b k : ℤ) : Z2 p) ^ 2 *
            (((k : Z2 p) * (k : Z2 p)⁻¹) ^ 2 +
              (k : Z2 p) * (k : Z2 p)⁻¹ + 1) +
          (k : Z2 p)⁻¹ * ((k : Z2 p) * (k : Z2 p)⁻¹ + 1) -
          2 * (p : Z2 p) * ((k : Z2 p)⁻¹) ^ 2) * h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hW := two_mul_sum_inv hp
  have hF := p_mul_sum_inv_sq hp hp5
  have h2u : IsUnit (2 : Z2 p) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (coprime_p2 hp (by norm_num) (by omega))
  apply h2u.mul_left_cancel
  linear_combination hW - 5 * hF

theorem OMA.solution : type_of% @OMA.S_oeis_a357510.main := by
  intro p hp hp5
  have hex : ∀ k : ℕ, ∃ b : ℤ, k ∈ Finset.Ico 1 p →
      (((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ) = (p : ℤ) * b ∧
        (k : Z2 p) ^ 4 * (b : Z2 p) ^ 2 =
          (k : Z2 p) ^ 2 - 2 * (p : Z2 p) * (k : Z2 p)) := by
    intro k
    by_cases hk : k ∈ Finset.Ico 1 p
    · rw [Finset.mem_Ico] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨b, h1, h2⟩ := key_zmod hp m hk.2
      exact ⟨b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose b hb using hex
  have hsum : OMA.S_oeis_a357510.a (p - 1) =
      (p : ℤ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * (b k) ^ 2 := by
    unfold OMA.S_oeis_a357510.a
    rw [Finset.mul_sum, show p - 1 + 1 = p by omega, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, -⟩ := hb k hk
    linear_combination (k : ℤ) * (((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ) + p * b k) * h1
  have hS : ((p : ℤ) ^ 2) ∣ ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * (b k) ^ 2 := by
    have hz := sum_zmod_zero hp hp5 b fun k hk => (hb k hk).2
    have hcast : ((∑ k ∈ Finset.Ico 1 p, (k : ℤ) * (b k) ^ 2 : ℤ) : Z2 p) = 0 := by
      push_cast
      exact hz
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  rw [hsum, show (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 by ring]
  exact mul_dvd_mul_left _ hS
