import OMAStatements.S_oeis_a258664
import Mathlib

/-!
Proof of the asymptotic conjecture of OEIS A258664 (seat 3 clockwise of the wife).

Method. With (n-1)! = (n-1-k)! (n-1)_k, a(n)/(n-1)! is the series over k of (-1)^k I(n,k)/(n-1)_k,
where I(n,k) is the inner binomial sum of the formula. For seat 3 that sum has two terms at most
(j = 0 and j = 1), so for n >= k+3 it is C(2n-k-4, k) + C(2n-k-3, k-1). The first term over (n-1)_k
tends to 2^k/k!, the second tends to 0. Every term is bounded by 2 3^k/k! since (2n-k)_k <= 3^k (n-1)_k
for k < n, so Tannery's theorem (dominated convergence for series) gives a(n)/(n-1)! -> sum of
(-2)^k/k! = e^(-2). The bracket 1 + sum_{k>=1} (-1)^k/(k!(n-1)_k) is the same kind of series, with
terms bounded by 2 3^k/k! and tending to 0 for k >= 1, so it tends to 1. Since n!/(n-2) = (n-1)! n/(n-2)
and n/(n-2) tends to 1, the conjectured expression is asymptotic to e^(-2)(n-1)!.

Attribution. The overall strategy (dominated convergence against a multiple of 3^k/k!, the
comparison (2n-k)_k <= 3^k (n-1)_k) follows Google DeepMind's AlphaProof Nexus proof for the sister
entry A258667, file APNOutputs/OEIS/oeis_A258667_conjecture_0.lean of google-deepmind/alphaproof-nexus-results
(commit 0647711a71183c1ea492ad60860776617ce1ea88), Copyright 2026 Google LLC, used under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The lemmas here are specialised
to seat 3 (r = 1).
-/

open OMA.S_oeis_a258664 Filter Asymptotics Finset Topology Real Nat

namespace MenageAsym

/-- The inner sum of the formula for seat 3. -/
def I (n k : ℕ) : ℕ :=
  ∑ j ∈ Icc (k + 2 - n) (min k 1), choose (2 - j) j * choose (2 * n + j - (k + 4)) (k - j)

/-- The k-th term of a(n)/(n-1)!. -/
noncomputable def T (n k : ℕ) : ℝ := (-1) ^ k * (I n k : ℝ) / ((n - 1).descFactorial k : ℝ)

/-- The k-th term of the bracket 1 + sum_(k>=1) (-1)^k/(k!(n-1)_k). -/
noncomputable def V (n k : ℕ) : ℝ := (-1) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))

lemma pascal (M k : ℕ) : choose M (k - 1) ≤ choose (M + 1) k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.choose_succ_succ, Nat.add_sub_cancel]; exact Nat.le_add_right _ _

lemma I_le (n k : ℕ) (hk : k < n) : I n k ≤ 2 * choose (2 * n - k) k := by
  unfold I
  have hs : ∀ j ∈ Icc (k + 2 - n) (min k 1),
      choose (2 - j) j * choose (2 * n + j - (k + 4)) (k - j) ≤ choose (2 * n - k) k := by
    intro j hj
    have hj1 : j ≤ 1 := le_trans (mem_Icc.mp hj).2 (min_le_right _ _)
    interval_cases j
    · simp only [Nat.sub_zero, choose_zero_right, one_mul, add_zero]
      exact choose_le_choose k (by omega)
    · rw [show (2 : ℕ) - 1 = 1 by rfl, choose_self, one_mul]
      exact (pascal _ _).trans (choose_le_choose k (by omega))
  refine (sum_le_card_nsmul _ _ _ hs).trans ?_
  rw [smul_eq_mul, card_Icc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma desc_le (A B k : ℕ) (h : ∀ i < k, A - i ≤ 3 * (B - i)) :
    A.descFactorial k ≤ 3 ^ k * B.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    calc (A - k) * A.descFactorial k ≤ (3 * (B - k)) * (3 ^ k * B.descFactorial k) :=
          Nat.mul_le_mul (h k (by omega)) (ih fun i hi => h i (by omega))
      _ = 3 ^ k * 3 * ((B - k) * B.descFactorial k) := by ring

lemma I_bound (n k : ℕ) (hk : k < n) :
    I n k * k.factorial ≤ 2 * 3 ^ k * (n - 1).descFactorial k := by
  have h1 := desc_le (2 * n - k) (n - 1) k (fun i hi => by omega)
  have h2 := descFactorial_eq_factorial_mul_choose (2 * n - k) k
  calc I n k * k.factorial ≤ 2 * choose (2 * n - k) k * k.factorial :=
        Nat.mul_le_mul_right _ (I_le n k hk)
    _ = 2 * (2 * n - k).descFactorial k := by rw [h2]; ring
    _ ≤ 2 * (3 ^ k * (n - 1).descFactorial k) := Nat.mul_le_mul_left 2 h1
    _ = 2 * 3 ^ k * (n - 1).descFactorial k := by ring

lemma T_zero (n k : ℕ) (h : n ≤ k) : T n k = 0 := by
  have hI : I n k = 0 := by
    unfold I
    rw [Icc_eq_empty (by omega), sum_empty]
  rw [T, hI, cast_zero, mul_zero, zero_div]

lemma tsum_T (n : ℕ) : ∑' k, T n k = ∑ k ∈ range n, T n k :=
  tsum_eq_sum fun k hk => T_zero n k (by simpa using hk)

lemma T_bound (n k : ℕ) : ‖T n k‖ ≤ 2 * (3 ^ k / k.factorial) := by
  rcases lt_or_ge k n with hk | hk
  · have hD : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast descFactorial_pos.mpr (by omega)
    have hf : (0 : ℝ) < k.factorial := by positivity
    have h : (I n k : ℝ) * k.factorial ≤ 2 * 3 ^ k * ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast I_bound n k hk
    have e : ‖T n k‖ = (I n k : ℝ) / ((n - 1).descFactorial k : ℝ) := by
      rw [T, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_cast, abs_of_pos hD]
    rw [e, div_le_iff₀ hD, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hf]
    exact h
  · rw [T_zero n k hk, norm_zero]
    positivity

lemma bnd_summable : Summable (fun k : ℕ => 2 * ((3 : ℝ) ^ k / k.factorial)) :=
  (Real.summable_pow_div_factorial 3).mul_left 2

lemma V_bound (n k : ℕ) : ‖V n k‖ ≤ 2 * (3 ^ k / k.factorial) := by
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h3 : (1 : ℝ) / k.factorial ≤ 2 * (3 ^ k / k.factorial) := by
    have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hf.le
  rcases Nat.eq_zero_or_pos ((n - 1).descFactorial k) with h0 | hpos
  · simp only [V, h0, cast_zero, mul_zero, div_zero, norm_zero]
    positivity
  · have hD : (1 : ℝ) ≤ ((n - 1).descFactorial k : ℝ) := by exact_mod_cast hpos
    rw [V, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ) by positivity)]
    calc 1 / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))
        ≤ 1 / (k.factorial : ℝ) := one_div_le_one_div_of_le hf (le_mul_of_one_le_right hf.le hD)
      _ ≤ 2 * (3 ^ k / k.factorial) := h3

lemma factor_lim (a b : ℕ) :
    Tendsto (fun n : ℕ => ((2 * n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + -(b : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) + (2 * (b : ℝ) - a) / ((n : ℝ) + -(b : ℝ))) atTop
      (𝓝 (2 + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + 1)] with n hn
  have hne : (n : ℝ) + -(b : ℝ) ≠ 0 := by
    have : (b : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
    intro h; linarith
  rw [cast_sub (by omega), cast_sub (by omega)]
  push_cast
  have hne' : (n : ℝ) - b ≠ 0 := by rwa [← sub_eq_add_neg] at hne
  rw [← sub_eq_add_neg, eq_div_iff hne', add_mul, div_mul_cancel₀ _ hne']
  ring

lemma ratio_lim (a b : ℕ) : ∀ k : ℕ,
    Tendsto (fun n : ℕ => ((2 * n - a).descFactorial k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hf := factor_lim (a + k) (b + k)
    have h := hf.mul ih
    rw [← _root_.pow_succ'] at h
    refine h.congr' ?_
    filter_upwards with n
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, cast_mul, cast_mul,
      mul_div_mul_comm, Nat.sub_sub, Nat.sub_sub]

lemma choose_div_lim (a b k : ℕ) :
    Tendsto (fun n : ℕ => (choose (2 * n - a) k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k / (k.factorial : ℝ))) := by
  have h := (ratio_lim a b k).div_const (k.factorial : ℝ)
  refine h.congr' ?_
  filter_upwards with n
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hD : ((2 * n - a).descFactorial k : ℝ) = (k.factorial : ℝ) * (choose (2 * n - a) k : ℝ) := by
    exact_mod_cast descFactorial_eq_factorial_mul_choose _ _
  rw [hD, div_right_comm, mul_div_cancel_left₀ _ hf]

lemma inv_lim (m : ℕ) : Tendsto (fun n : ℕ => (1 : ℝ) / ((n - 1 - m : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n - 1 - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩)
  exact tendsto_const_nhds.div_atTop h1

lemma I_split (m n : ℕ) (hn : m + 3 ≤ n) :
    I n (m + 1) = choose (2 * n - (m + 1 + 4)) (m + 1) + choose (2 * n - (m + 1 + 3)) m := by
  unfold I
  rw [show m + 1 + 2 - n = 0 by omega, show min (m + 1) 1 = 1 by omega,
    show Icc 0 1 = {0, 1} by decide, sum_pair (by norm_num),
    show 2 * n + 1 - (m + 1 + 4) = 2 * n - (m + 1 + 3) by omega]
  simp

lemma T_lim (k : ℕ) : Tendsto (fun n => T n k) atTop (𝓝 ((-2) ^ k / k.factorial)) := by
  rcases k with _ | m
  · have h : (fun n => T n 0) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      unfold T I
      rw [show 0 + 2 - n = 0 by omega]
      simp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).congr' h.symm
  · have hE : ∀ᶠ n in atTop, T n (m + 1) = (-1) ^ (m + 1) *
        ((choose (2 * n - (m + 1 + 4)) (m + 1) : ℝ) / ((n - 1).descFactorial (m + 1) : ℝ) +
          (choose (2 * n - (m + 1 + 3)) m : ℝ) / ((n - 1).descFactorial m : ℝ) *
            (1 / ((n - 1 - m : ℕ) : ℝ))) := by
      filter_upwards [eventually_ge_atTop (m + 3)] with n hn
      rw [T, I_split m n hn, descFactorial_succ, cast_mul]
      push_cast
      ring
    have h := ((choose_div_lim (m + 1 + 4) 1 (m + 1)).add
      ((choose_div_lim (m + 1 + 3) 1 m).mul (inv_lim m))).const_mul ((-1 : ℝ) ^ (m + 1))
    rw [mul_zero, add_zero] at h
    have e : (-2 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) =
        (-1) ^ (m + 1) * (2 ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [neg_pow]
      ring
    rw [e]
    exact h.congr' (hE.mono fun n hn => hn.symm)

lemma tsum_V (n : ℕ) (hn : 1 ≤ n) : ∑' k, V n k = ∑ k ∈ range n, V n k :=
  tsum_eq_sum fun k hk => by
    have h : n - 1 < k := by simp at hk; omega
    simp [V, descFactorial_eq_zero_iff_lt.mpr h]

lemma V_lim_pt (k : ℕ) : Tendsto (fun n => V n k) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  rcases k with _ | m
  · have h : (fun n => V n 0) = fun _ => (1 : ℝ) := by
      funext n
      simp [V]
    simpa [h] using (tendsto_const_nhds (x := (1 : ℝ)))
  · rw [if_neg (Nat.succ_ne_zero m)]
    apply squeeze_zero_norm' (a := fun n : ℕ => (1 : ℝ) / (m + 1).factorial * ((1 : ℝ) / ((n - 1 - m : ℕ) : ℝ)))
    · filter_upwards [eventually_ge_atTop (m + 2)] with n hn
      have hx : (1 : ℝ) ≤ ((n - 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1 - m)
      have hD : (1 : ℝ) ≤ ((n - 1).descFactorial m : ℝ) := by
        exact_mod_cast (descFactorial_pos.mpr (by omega : m ≤ n - 1))
      have hf : (0 : ℝ) < (m + 1).factorial := by positivity
      rw [V, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.descFactorial_succ,
        cast_mul, abs_of_nonneg (show (0 : ℝ) ≤ (m + 1).factorial * (((n - 1 - m : ℕ) : ℝ) * ((n - 1).descFactorial m : ℝ)) by positivity),
        _root_.div_mul_div_comm, mul_one]
      apply one_div_le_one_div_of_le (mul_pos hf (by linarith))
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hD) hf.le
    · have h := (inv_lim m).const_mul ((1 : ℝ) / (m + 1).factorial)
      rwa [mul_zero] at h

lemma V_lim : Tendsto (fun n => ∑ k ∈ range n, V n k) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence bnd_summable V_lim_pt
    (Eventually.of_forall fun n k => V_bound n k)
  rw [tsum_ite_eq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact tsum_V n hn

lemma sum_V (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range n, V n k = 1 + ∑ k ∈ Icc 1 (n - 1), V n k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  have h0 : V n 0 = 1 := by simp [V]
  have h1 : Ico (0 + 1) n = Icc 1 (n - 1) := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  rw [h0, h1]

lemma exp_sum : ∑' k : ℕ, (-2 : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (-2) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tsum_eq

lemma a_eq (n : ℕ) : (a n : ℝ) = ∑ k ∈ range n, (-1 : ℝ) ^ k * (n - k - 1).factorial * I n k := by
  unfold a I
  push_cast
  rfl

lemma a_div (n : ℕ) : (a n : ℝ) / (n - 1).factorial = ∑ k ∈ range n, T n k := by
  rw [a_eq, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by have := mem_range.mp hk; omega
  have h := factorial_mul_descFactorial hk'
  have hd : ((n - 1).descFactorial k : ℝ) ≠ 0 :=
    cast_ne_zero.mpr (descFactorial_pos.mpr hk').ne'
  rw [← h, show n - k - 1 = n - 1 - k by omega, T]
  push_cast
  field_simp

lemma a_lim : Tendsto (fun n : ℕ => (a n : ℝ) / (n - 1).factorial) atTop (𝓝 (Real.exp (-2))) := by
  rw [← exp_sum]
  refine Tendsto.congr (fun n => ?_)
    (tendsto_tsum_of_dominated_convergence bnd_summable T_lim (Eventually.of_forall fun n k => T_bound n k))
  rw [tsum_T, a_div]

end MenageAsym

theorem OMA.solution : type_of% @OMA.S_oeis_a258664.main := by
  apply isEquivalent_of_tendsto_one
  have hR : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-2 : ℝ)
  have hW := ((tendsto_const_nhds (x := Real.exp (-2))).mul hR).mul MenageAsym.V_lim
  simp only [mul_one] at hW
  have h := MenageAsym.a_lim.div hW (Real.exp_ne_zero _)
  rw [div_self (Real.exp_ne_zero _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply]
  rw [MenageAsym.sum_V n hn]
  unfold asym
  simp only [MenageAsym.V]
  rw [← mul_factorial_pred (by omega : n ≠ 0), div_div]
  push_cast
  congr 1
  ring
