import OMAStatements.S_oeis_a357507

-- Problem: A357507: a(n) = A005259(n)^5 * (A005259(n-1))^7.
-- Upstream: formal-conjectures statements/oeis-a357507.lean:0 (declaration OMA.S_oeis_a357507.main)
-- Credit: @Medrov
-- A212334 supplies the linear congruence. See the attribution below.

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from EliaSupernova's formal proof, licensed under Apache-2.0:
https://github.com/EliaSupernova/oeis-a212334-lean/blob/a963f13619df64d49fc0c39e73eedbd444c59d31/Solution.lean
Upstream Left to Solve port:
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/OeisA212334.conjecture_1.lean

The upstream proof was produced with AI assistance. This port uses the catalog's
definition directly, omits repeated examples, and places the helpers in their
own namespace. Port for Left to Solve: @rleshner.
-/

namespace Apery357507.Source212334

/-- The `k`-th summand $\binom{n}{k} \binom{n-1}{k} \binom{n+k-1}{k}^2$ of `a n`. -/
def summand (n k : ℕ) : ℕ :=
  n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2

/-- The summands of `a n` satisfy a first-order recurrence in `k`. -/
lemma summand_succ (n k : ℕ) (hn : 0 < n) :
    (k + 1) ^ 4 * summand n (k + 1) = (n - k) * (n - 1 - k) * (n + k) ^ 2 * summand n k := by
  have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
  have h2 : (n - 1).choose (k + 1) * (k + 1) = (n - 1).choose k * (n - 1 - k) :=
    Nat.choose_succ_right_eq (n - 1) k
  have h3 : (n + k) * (n + k - 1).choose k = (n + k).choose (k + 1) * (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (n + k - 1) k
    rwa [Nat.sub_add_cancel (by omega)] at h
  unfold summand
  rw [show n + (k + 1) - 1 = n + k by omega]
  calc (k + 1) ^ 4 * (n.choose (k + 1) * (n - 1).choose (k + 1) * (n + k).choose (k + 1) ^ 2)
      = (n.choose (k + 1) * (k + 1)) * ((n - 1).choose (k + 1) * (k + 1)) *
          ((n + k).choose (k + 1) * (k + 1)) ^ 2 := by ring
    _ = _ := by rw [h1, h2, ← h3]; ring

/-- In `ZMod (p ^ 5)` the fifth power of `p` vanishes. -/
lemma natCast_self_pow_five (p : ℕ) : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

/-- For a prime `p`, every `0 < k < p` is coprime to `p ^ n`. -/
lemma coprime_pow {p n k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    k.Coprime (p ^ n) :=
  Nat.Coprime.pow_right n (Nat.coprime_of_lt_prime (by omega) hkp hp).symm

/-- For a prime `p` and `0 < k < p`, we have
$k^4 \binom{p}{k} \binom{p-1}{k} \binom{p+k-1}{k}^2 \equiv p^4 - p^3 k \pmod{p^5}$. -/
lemma pow_four_mul_summand {p : ℕ} (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 5)) ^ 4 * summand p k =
      (p : ZMod (p ^ 5)) ^ 4 - (p : ZMod (p ^ 5)) ^ 3 * k := by
  have hP := natCast_self_pow_five p
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h : summand p 1 = p * (p - 1) * p ^ 2 := by simp [summand]
    rw [h]
    push_cast [Nat.cast_sub hp.one_le]
    ring
  | succ k hk1 ih =>
    have ih := ih (by omega)
    have hrec := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) (summand_succ p k hp.pos)
    rw [Nat.sub_sub] at hrec
    push_cast [Nat.cast_sub (show k ≤ p by omega), Nat.cast_sub (show 1 + k ≤ p by omega)] at hrec
    refine ((ZMod.isUnit_iff_coprime k (p ^ 5)).2 (coprime_pow (n := 5) hp hk1
      (by omega))).pow 4 |>.mul_left_cancel ?_
    push_cast
    linear_combination (k : ZMod (p ^ 5)) ^ 4 * hrec +
      ((p : ZMod (p ^ 5)) - k) * (p - (1 + k)) * (p + k) ^ 2 * ih +
      ((p : ZMod (p ^ 5)) ^ 3 - (k + 1) * p ^ 2 - 2 * k ^ 2 * p + 2 * k ^ 2 * (k + 1)) * hP

/-- An element of `ZMod (p ^ (n + 1))` that vanishes modulo `p` is killed by `p ^ n`. -/
lemma kill_pow {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ (n + 1)))
    (hx : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) x = 0) :
    (p : ZMod (p ^ (n + 1))) ^ n * x = 0 := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : ((x.val : ℕ) : ZMod p) = 0 := by
    rw [← hx, ← map_natCast (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)),
      ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h
  have hP : (p : ZMod (p ^ (n + 1))) ^ (n + 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [← ZMod.natCast_zmod_val x, hm]
  push_cast
  linear_combination (m : ZMod (p ^ (n + 1))) * hP

/-- For a prime `p` with `j < p - 1`, the sum of `j`-th powers of inverses over `1 ≤ k < p`
vanishes in `ZMod p`. -/
lemma sum_inv_pow {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) (hj0 : 0 < j) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ j = 0 := by
  have := Fact.mk hp
  have h1 : ∑ x : ZMod p, x⁻¹ ^ j = 0 := by
    rw [← FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rw [ZMod.card]; omega)]
    exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ j)
  have h2 : ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ j = ∑ x : ZMod p, x⁻¹ ^ j :=
    Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) (by simp)
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
      (fun k hk => ZMod.val_cast_of_lt (Finset.mem_range.1 hk))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos, h1] at h2
  simpa [zero_pow hj0.ne'] using h2

/-- The sum of `j`-th powers of inverses over `1 ≤ k < p`, times `p ^ n`, vanishes in
`ZMod (p ^ (n + 1))`. -/
lemma inv_sum_kill {p n j : ℕ} (hp : p.Prime) (hj : j < p - 1) (hj0 : 0 < j) :
    (p : ZMod (p ^ (n + 1))) ^ n * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ (n + 1)))⁻¹) ^ j = 0 := by
  have := Fact.mk hp
  have hφ : ∀ k ∈ Finset.Ico 1 p, ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
      (((k : ZMod (p ^ (n + 1)))⁻¹) ^ j) = ((k : ZMod p)⁻¹) ^ j := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    have h := congrArg (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p))
      (ZMod.coe_mul_inv_eq_one k (Nat.Coprime.pow_right _ (Nat.coprime_of_lt_prime (by omega) h2 hp).symm))
    rw [map_mul, map_natCast, map_one] at h
    rw [map_pow, eq_inv_of_mul_eq_one_right h]
  refine kill_pow hp _ ?_
  rw [map_sum, Finset.sum_congr rfl hφ, sum_inv_pow hp hj hj0]

/-- For a prime `p ≥ 7`, the summands of `a p` with `0 < k < p` add up to zero modulo $p^5$. -/
lemma sum_summand {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (summand p k : ZMod (p ^ 5)) = 0 := by
  have := Fact.mk hp
  have h2 : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 5)).2
      (Nat.Coprime.pow_right 5 ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)))
  have hrefl : ∑ k ∈ Finset.Ico 1 p, (summand p (p - k) : ZMod (p ^ 5)) =
      ∑ k ∈ Finset.Ico 1 p, (summand p k : ZMod (p ^ 5)) := by
    simpa using Finset.sum_Ico_reflect (fun k => (summand p k : ZMod (p ^ 5))) 1 (Nat.le_succ p)
  have hpair : ∀ k ∈ Finset.Ico 1 p, (summand p k : ZMod (p ^ 5)) + summand p (p - k) =
      5 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.1 hk
    have hadd : (k : ZMod (p ^ 5)) ^ 4 * ((summand p k : ZMod (p ^ 5)) + summand p (p - k)) =
        5 * (p : ZMod (p ^ 5)) ^ 4 := by
        have hP := natCast_self_pow_five p
        have h1 := pow_four_mul_summand hp hk1 hkp
        have h2 := pow_four_mul_summand hp (show 1 ≤ p - k by omega) (show p - k < p by omega)
        have hu := (ZMod.isUnit_iff_coprime (p - k) (p ^ 5)).2
          (coprime_pow (n := 5) hp (show 1 ≤ p - k by omega) (show p - k < p by omega))
        rw [Nat.cast_sub hkp.le] at h2 hu
        refine (hu.pow 4).mul_left_cancel ?_
        linear_combination ((p : ZMod (p ^ 5)) - k) ^ 4 * h1 + (k : ZMod (p ^ 5)) ^ 4 * h2 +
          (-4 * (p : ZMod (p ^ 5)) ^ 3 + 15 * p ^ 2 * k - 20 * p * k ^ 2 + 10 * k ^ 3) * hP
    have hinv4 : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 1 := by
      rw [← mul_pow, ZMod.coe_mul_inv_eq_one k (coprime_pow (n := 5) hp hk1 hkp), one_pow]
    linear_combination ((k : ZMod (p ^ 5))⁻¹) ^ 4 * hadd -
      ((summand p k : ZMod (p ^ 5)) + summand p (p - k)) * hinv4
  have hsum : 2 * ∑ k ∈ Finset.Ico 1 p, (summand p k : ZMod (p ^ 5)) =
      5 * (p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4 := by
    rw [two_mul]
    nth_rw 2 [← hrefl]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair, Finset.mul_sum]
  have hzero : 5 * (p : ZMod (p ^ 5)) ^ 4 *
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 0 := by
    rw [mul_assoc, inv_sum_kill (n := 4) (j := 4) hp (by omega) (by norm_num), mul_zero]
  exact h2.mul_left_cancel (by rw [hsum, hzero, mul_zero])

end Apery357507.Source212334

/-!
# An adjacent Apéry identity for A212334

The identity connecting A212334 with the Apéry numbers is recorded by Peter
Bala, https://oeis.org/A212334 . Here the difference is summed using two
contiguous binomial identities and Pascal's relation.
-/
namespace Apery357507

open Finset OMA.S_oeis_a357507 Apery357507.Source212334

private def aperyTerm (n k : ℕ) : ℕ :=
  (n.choose k * (n+k).choose k)^2

private def edgeTerm (s k : ℕ) : ℕ :=
  (s.choose k * (s+1+k).choose k)^2

private lemma contiguous (s k : ℕ) :
    s.choose k * (s+1+k).choose (k+1) =
      (s+1).choose (k+1) * (s+1+k).choose k := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
  calc
    _ = s.choose k * ((s+1+k).choose (k+1) * (k+1)) := by ring
    _ = s.choose k * ((s+1+k).choose k * (s+1)) := by
      rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel]
    _ = ((s+1) * s.choose k) * (s+1+k).choose k := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

private lemma telescope_algebra (a u c v : ℕ) (h : u*c = (a+u)*v) :
    ((a+u)*(c+v))^2 + 7*(a*c)^2 + 4*(a*(c+v))^2 =
      12*((a+u)*a*c^2) + 4*(u*v)^2 := by
  zify at h ⊢
  linear_combination (-10*(a:ℤ)*c-5*a*v+u*c+3*u*v)*h

private lemma telescope_step (s k : ℕ) :
    aperyTerm (s+1) (k+1) + 7*aperyTerm s (k+1) + 4*edgeTerm s (k+1) =
      12*summand (s+1) (k+1) + 4*edgeTerm s k := by
  have pascal (a b : ℕ) : (a+1).choose (b+1) = a.choose (b+1) + a.choose b := by
    rw [Nat.choose_succ_succ, Nat.add_comm]
  have h := contiguous s k
  rw [pascal s k] at h
  simp only [aperyTerm, edgeTerm, summand, Nat.add_sub_cancel,
    show s+(k+1) = s+1+k by omega, show s+1+(k+1) = (s+1+k)+1 by omega,
    show (s+1+k+1)-1 = s+1+k by omega, pascal s k, pascal (s+1+k) k]
  exact telescope_algebra _ _ _ _ h

private lemma telescope_prefix (s r : ℕ) :
    (∑ k ∈ range (r+1), aperyTerm (s+1) k) +
      7*(∑ k ∈ range (r+1), aperyTerm s k) + 4*edgeTerm s r =
      12*∑ k ∈ range (r+1), summand (s+1) k := by
  induction r with
  | zero => simp [aperyTerm, edgeTerm, summand]
  | succ r ih =>
    rw [sum_range_succ (fun k => aperyTerm (s+1) k) (r+1),
      sum_range_succ (fun k => aperyTerm s k) (r+1),
      sum_range_succ (fun k => summand (s+1) k) (r+1)]
    have h := telescope_step s r
    omega

theorem adjacent (n : ℕ) (hn : 0 < n) :
    apery n + 7*apery (n-1) = 12*∑ k ∈ range n, summand n k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp := telescope_prefix s (s+1)
  rw [sum_range_succ (fun k => aperyTerm s k) (s+1),
    sum_range_succ (fun k => summand (s+1) k) (s+1)] at hp
  simpa [apery, aperyTerm, edgeTerm, summand] using hp

end Apery357507

/-!
The finite-field inverse-power sum and the argument lifting its vanishing to
the prime-power residue ring are adapted from EliaSupernova's proof of A212334,
as ported by @rleshner in proofs/OeisA212334.conjecture_1.lean.
https://github.com/EliaSupernova/oeis-a212334-lean/blob/a963f13619df64d49fc0c39e73eedbd444c59d31/Solution.lean

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace Apery357507

open Source212334

private def cubicTerm (p k : ℕ) : ℕ :=
  ((p - 1).choose k * (p - 1 + k).choose k) ^ 2

private theorem cubicTerm_succ (p k : ℕ) (hp : 0 < p) :
    (k + 1) ^ 4 * cubicTerm p (k + 1) =
      (p - 1 - k) ^ 2 * (p + k) ^ 2 * cubicTerm p k := by
  have h₁ := Nat.choose_succ_right_eq (p - 1) k
  have h₂ := Nat.add_one_mul_choose_eq (p - 1 + k) k
  rw [show p - 1 + k + 1 = p + k by omega] at h₂
  unfold cubicTerm
  rw [show p - 1 + (k + 1) = p + k by omega]
  calc
    _ = (((p - 1).choose (k + 1) * (k + 1)) *
           ((p + k).choose (k + 1) * (k + 1))) ^ 2 := by ring
    _ = _ := by rw [h₁, ← h₂]; ring

/-- Clearing the unit denominator of each interior summand leaves exactly p². -/
private theorem cubicTerm_scaled {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 3)) ^ 2 * cubicTerm p k = (p : ZMod (p ^ 3)) ^ 2 := by
  have hP : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show cubicTerm p 1 = ((p - 1) * p) ^ 2 by
      simp [cubicTerm, Nat.sub_add_cancel hp.one_le]]
    push_cast [Nat.cast_sub hp.one_le]
    linear_combination ((p : ZMod (p ^ 3)) - 2) * hP
  | succ k hk ih =>
    have ih := ih (by omega)
    have hr := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) (cubicTerm_succ p k hp.pos)
    rw [Nat.sub_sub] at hr
    push_cast [Nat.cast_sub (show 1 + k ≤ p by omega)] at hr
    have uk := (ZMod.isUnit_iff_coprime k (p ^ 3)).2 (coprime_pow (n := 3) hp hk (by omega))
    have us := (ZMod.isUnit_iff_coprime (k+1) (p ^ 3)).2 (coprime_pow (n := 3) hp (by omega) hkp)
    apply ((uk.pow 2).mul (us.pow 2)).mul_left_cancel
    push_cast
    linear_combination (k : ZMod (p ^ 3)) ^ 2 * hr +
      ((p : ZMod (p ^ 3)) - (1 + k)) ^ 2 * (p + k) ^ 2 * ih +
      ((p : ZMod (p ^ 3)) - 1) * (p ^ 2 - p - 2 * k * (k + 1)) * hP

private theorem cubic_sum_zero {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (cubicTerm p k : ZMod (p ^ 3)) = 0 := by
  have ht : ∀ k ∈ Finset.Ico 1 p, (cubicTerm p k : ZMod (p ^ 3)) =
      (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 2 := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hk
    have hu : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one k (coprime_pow (n := 3) hp h₁ h₂)
    rw [← cubicTerm_scaled hp h₁ h₂]
    calc
      _ = ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) ^ 2 * cubicTerm p k := by rw [hu]; simp
      _ = _ := by ring
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  exact Source212334.inv_sum_kill (n := 2) (j := 2) hp (by omega) (by norm_num)

theorem prior_cubic {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    OMA.S_oeis_a357507.apery (p - 1) ≡ 1 [MOD p ^ 3] := by
  have h : OMA.S_oeis_a357507.apery (p-1) = 1 + ∑ k ∈ Finset.Ico 1 p, cubicTerm p k := by
    unfold OMA.S_oeis_a357507.apery
    change ∑ k ∈ Finset.range (p-1+1), cubicTerm p k = _
    rw [Nat.sub_add_cancel hp.one_le, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [cubicTerm]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [h]
  push_cast
  rw [cubic_sum_zero hp h7, add_zero]

end Apery357507

namespace Apery357507

private theorem product_of_linear (p A B : ℕ)
    (hlin : (A : ZMod (p ^ 5)) + 7 * B = 12)
    (hcub : B ≡ 1 [MOD p ^ 3]) : A ^ 5 * B ^ 7 ≡ 3125 [MOD p ^ 5] := by
  obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.1 hcub.symm
  have hb : (B : ZMod (p ^ 5)) = 1 + (p : ZMod (p ^ 5)) ^ 3 * c := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ 5)) hc
    push_cast at this
    linear_combination this
  have ht : ((p : ZMod (p ^ 5)) ^ 3 * c) ^ 2 = 0 := by
    linear_combination ((p : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 2) * Source212334.natCast_self_pow_five p
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  grind

end Apery357507

open Apery357507 Apery357507.Source212334 OMA.S_oeis_a357507 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357507.main := by
  intro p hp hp3
  by_cases h7 : 7 ≤ p
  · have hsum : ((∑ k ∈ Finset.range p, summand p k : ℕ) : ZMod (p ^ 5)) = 1 := by
      rw [Nat.cast_sum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
      change (summand p 0 : ZMod (p ^ 5)) + ∑ k ∈ Finset.Ico 1 p, (summand p k : ZMod (p ^ 5)) = 1
      rw [sum_summand hp h7]
      simp [summand]
    have hl := congrArg (fun v : ℕ => (v : ZMod (p ^ 5))) (adjacent p hp.pos)
    change (↑(apery p + 7 * apery (p - 1)) : ZMod (p ^ 5)) = ↑(12 * ∑ k ∈ Finset.range p, summand p k) at hl
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsum] at hl
    norm_num at hl
    exact product_of_linear p _ _ hl (prior_cubic hp h7)
  · have hsmall : p = 3 ∨ p = 5 := by
      interval_cases p <;> norm_num at *
    rcases hsmall with rfl | rfl <;> decide
