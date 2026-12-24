import OMAStatements.S_oeis_a258667
import Mathlib

/-!
Proof of the asymptotic conjecture of OEIS A258667 (seat 9 = 2r+1 with r = 4).

Method. With (n-1)! = (n-1-k)! (n-1)_k, a(n)/(n-1)! is the series over k of (-1)^k I(n,k)/(n-1)_k, where
I(n,k) is the inner binomial sum of the formula. Its terms are at most 15 C(2n-k, k-d) (d = 0 for the first
term, d = 1 for the others), and (2n-k)_k <= 3^k (n-1)_k for k < n, so every term of the series is bounded by
75 3^k/k!. Tannery's theorem (dominated convergence for series) gives a(n)/(n-1)! -> sum of (-2)^k/k! = e^(-2).
The bracket 1 + sum_{k>=1} (-1)^k/(k!(n-1)_k) is the same kind of series, tending to 1, and n/(n-2) tends to 1.

Attribution. The overall strategy (dominated convergence against a multiple of 3^k/k!, the comparison
(2n-k)_k <= 3^k (n-1)_k and the lemma C(m, k-j) <= C(m+j, k)) follows Google DeepMind's AlphaProof Nexus
proof for this entry A258667, file APNOutputs/OEIS/oeis_A258667_conjecture_0.lean of
google-deepmind/alphaproof-nexus-results (commit 0647711a71183c1ea492ad60860776617ce1ea88), Copyright 2026
Google LLC, used under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The
lemmas here are specialised to seat 9 (r = 4).
-/

open OMA.S_oeis_a258667 Filter Asymptotics Finset Topology Real Nat

namespace MenageAsym

/-- The inner sum of the formula for seat 9. -/
def I (n k : ℕ) : ℕ :=
  ∑ j ∈ Icc (k + 5 - n) (min k 4), choose (8 - j) j * choose (2 * n + j - (k + 10)) (k - j)

/-- The inner sum without its j = 0 term. -/
def E (n k : ℕ) : ℕ :=
  ∑ j ∈ Ioc 0 (min k 4), choose (8 - j) j * choose (2 * n + j - (k + 10)) (k - j)

/-- The k-th term of a(n)/(n-1)!. -/
noncomputable def T (n k : ℕ) : ℝ := (-1) ^ k * (I n k : ℝ) / ((n - 1).descFactorial k : ℝ)

/-- The k-th term of the bracket 1 + sum_(k>=1) (-1)^k/(k!(n-1)_k). -/
noncomputable def V (n k : ℕ) : ℝ := (-1) ^ k / ((k ! : ℝ) * ((n - 1).descFactorial k : ℝ))

lemma cl (m k j : ℕ) : choose m (k - j) ≤ choose (m + j) k := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge j k with h | h
    · have e : k - j = k - (j + 1) + 1 := by omega
      have h2 := ih (m + 1)
      rw [show m + 1 + j = m + (j + 1) by ring] at h2
      refine le_trans ?_ h2
      rw [e, choose_succ_succ]
      exact le_add_right _ _
    · rw [show k - (j + 1) = 0 by omega, choose_zero_right]
      exact choose_pos (by omega)

lemma term (n k j d : ℕ) (hk : k < n) (hj : j ≤ 4) (hdj : d ≤ j) (hjk : j ≤ k)
    (h5 : k + 5 ≤ n + j) :
    choose (8 - j) j * choose (2 * n + j - (k + 10)) (k - j) ≤ 15 * choose (2 * n - k) (k - d) := by
  have h1 : choose (8 - j) j ≤ 15 := by interval_cases j <;> decide
  have h2 : choose (2 * n + j - (k + 10)) (k - j) ≤ choose (2 * n - k) (k - d) := by
    rw [show k - j = (k - d) - (j - d) by omega]
    exact (cl _ _ _).trans (choose_le_choose _ (by omega))
  exact Nat.mul_le_mul h1 h2

lemma sum_le (n k d : ℕ) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ j ∈ s, d ≤ j ∧ j ≤ min k 4 ∧ k + 5 ≤ n + j) (hc : s.card ≤ 5) :
    ∑ j ∈ s, choose (8 - j) j * choose (2 * n + j - (k + 10)) (k - j)
      ≤ 75 * choose (2 * n - k) (k - d) := by
  refine (sum_le_card_nsmul _ _ (15 * choose (2 * n - k) (k - d)) fun j hj => ?_).trans ?_
  · obtain ⟨h1, h2, h3⟩ := hs j hj
    exact term n k j d hk (by omega) h1 (by omega) h3
  · rw [smul_eq_mul]
    calc s.card * (15 * choose (2 * n - k) (k - d)) ≤ 5 * (15 * choose (2 * n - k) (k - d)) :=
          Nat.mul_le_mul_right _ hc
      _ = 75 * choose (2 * n - k) (k - d) := by ring

lemma I_le (n k : ℕ) (hk : k < n) : I n k ≤ 75 * choose (2 * n - k) k := by
  unfold I
  exact sum_le n k 0 hk _ (fun j hj => by rw [mem_Icc] at hj; omega) (by rw [card_Icc]; omega)

lemma E_le (n m : ℕ) (hn : m + 6 ≤ n) : E n (m + 1) ≤ 75 * choose (2 * n - (m + 1)) m := by
  unfold E
  exact sum_le n (m + 1) 1 (by omega) _ (fun j hj => by rw [mem_Ioc] at hj; omega)
    (by rw [card_Ioc]; omega)

lemma desc_le (A B k : ℕ) (h : ∀ i < k, A - i ≤ 3 * (B - i)) :
    A.descFactorial k ≤ 3 ^ k * B.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descFactorial_succ, descFactorial_succ, pow_succ]
    calc (A - k) * A.descFactorial k ≤ (3 * (B - k)) * (3 ^ k * B.descFactorial k) :=
          Nat.mul_le_mul (h k (by omega)) (ih fun i hi => h i (by omega))
      _ = 3 ^ k * 3 * ((B - k) * B.descFactorial k) := by ring

lemma I_bound (n k : ℕ) (hk : k < n) : I n k * k ! ≤ 75 * 3 ^ k * (n - 1).descFactorial k := by
  have h1 := desc_le (2 * n - k) (n - 1) k fun i hi => by omega
  have h2 := descFactorial_eq_factorial_mul_choose (2 * n - k) k
  calc I n k * k ! ≤ 75 * choose (2 * n - k) k * k ! := Nat.mul_le_mul_right _ (I_le n k hk)
    _ = 75 * (2 * n - k).descFactorial k := by rw [h2]; ring
    _ ≤ 75 * (3 ^ k * (n - 1).descFactorial k) := Nat.mul_le_mul_left 75 h1
    _ = 75 * 3 ^ k * (n - 1).descFactorial k := by ring

lemma T_zero (n k : ℕ) (h : n ≤ k) : T n k = 0 := by
  have hI : I n k = 0 := by
    unfold I
    rw [Icc_eq_empty (by omega), sum_empty]
  rw [T, hI, cast_zero, mul_zero, zero_div]

lemma T_bound (n k : ℕ) : ‖T n k‖ ≤ 75 * (3 ^ k / k !) := by
  rcases lt_or_ge k n with hk | hk
  · have hD : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast descFactorial_pos.mpr (by omega)
    have hf : (0 : ℝ) < k ! := by positivity
    have h : (I n k : ℝ) * k ! ≤ 75 * 3 ^ k * ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast I_bound n k hk
    have e : ‖T n k‖ = (I n k : ℝ) / ((n - 1).descFactorial k : ℝ) := by
      rw [T, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_cast, abs_of_pos hD]
    rw [e, div_le_iff₀ hD, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hf]
    exact h
  · rw [T_zero n k hk, norm_zero]
    positivity

lemma bnd_summable : Summable (fun k : ℕ => 75 * ((3 : ℝ) ^ k / k !)) :=
  (Real.summable_pow_div_factorial 3).mul_left 75

lemma lim_sum (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (L k)))
    (hb : ∀ n k, ‖f n k‖ ≤ 75 * (3 ^ k / k !)) (hz : ∀ n k, 0 < n → n ≤ k → f n k = 0) :
    Tendsto (fun n => ∑ k ∈ range n, f n k) atTop (𝓝 (∑' k, L k)) := by
  refine Tendsto.congr' ?_ (tendsto_tsum_of_dominated_convergence bnd_summable hL (Eventually.of_forall hb))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact tsum_eq_sum fun k hk => hz n k hn (by simpa using hk)

lemma inv_lim (m : ℕ) : Tendsto (fun n : ℕ => (1 : ℝ) / ((n - 1 - m : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n - 1 - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩)
  exact tendsto_const_nhds.div_atTop h1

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
    rw [descFactorial_succ, descFactorial_succ, cast_mul, cast_mul, mul_div_mul_comm,
      Nat.sub_sub, Nat.sub_sub]

lemma choose_div_lim (a b k : ℕ) :
    Tendsto (fun n : ℕ => (choose (2 * n - a) k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k / k !)) := by
  have h := (ratio_lim a b k).div_const (k ! : ℝ)
  refine h.congr' ?_
  filter_upwards with n
  have hf : (k ! : ℝ) ≠ 0 := by positivity
  have hD : ((2 * n - a).descFactorial k : ℝ) = (k ! : ℝ) * (choose (2 * n - a) k : ℝ) := by
    exact_mod_cast descFactorial_eq_factorial_mul_choose _ _
  rw [hD, div_right_comm, mul_div_cancel_left₀ _ hf]

lemma I_split (n k : ℕ) (h : k + 5 ≤ n) : I n k = choose (2 * n - (k + 10)) k + E n k := by
  unfold I E
  rw [show k + 5 - n = 0 by omega, ← add_sum_Ioc_eq_sum_Icc (zero_le _)]
  simp

lemma hB_lim (m : ℕ) : Tendsto (fun n : ℕ => (choose (2 * n - (m + 1)) m : ℝ) /
    ((n - 1).descFactorial (m + 1) : ℝ)) atTop (𝓝 0) := by
  have h := (choose_div_lim (m + 1) 1 m).mul (inv_lim m)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with n
  rw [descFactorial_succ, cast_mul, _root_.div_mul_div_comm, mul_one, mul_comm ((n - 1 - m : ℕ) : ℝ)]

lemma E_lim (m : ℕ) :
    Tendsto (fun n : ℕ => (E n (m + 1) : ℝ) / ((n - 1).descFactorial (m + 1) : ℝ)) atTop (𝓝 0) := by
  have h75 := (hB_lim m).const_mul 75
  rw [mul_zero] at h75
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h75
  filter_upwards [eventually_ge_atTop (m + 6)] with n hn
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast E_le n m hn) (by positivity)

lemma T_lim (k : ℕ) : Tendsto (fun n => T n k) atTop (𝓝 ((-2) ^ k / k !)) := by
  rcases k with _ | m
  · have h : (fun n => T n 0) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 5] with n hn
      unfold T I
      rw [show 0 + 5 - n = 0 by omega]
      simp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).congr' h.symm
  · have h := ((choose_div_lim (m + 1 + 10) 1 (m + 1)).add (E_lim m)).const_mul ((-1 : ℝ) ^ (m + 1))
    rw [add_zero] at h
    have e : (-2 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) = (-1) ^ (m + 1) * (2 ^ (m + 1) / ((m + 1)! : ℝ)) := by
      rw [neg_pow]; ring
    rw [e]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1 + 5)] with n hn
    rw [T, I_split n (m + 1) hn]
    push_cast
    ring

lemma V_zero (n k : ℕ) (h0 : 0 < n) (h : n ≤ k) : V n k = 0 := by
  rw [V, descFactorial_eq_zero_iff_lt.mpr (by omega : n - 1 < k), cast_zero, mul_zero, div_zero]

lemma V_bound (n k : ℕ) : ‖V n k‖ ≤ 75 * (3 ^ k / k !) := by
  have hf : (0 : ℝ) < k ! := by positivity
  have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have h4 : 1 / (k ! : ℝ) ≤ 75 * (3 ^ k / k !) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hf.le
  rcases Nat.eq_zero_or_pos ((n - 1).descFactorial k) with h0 | hp
  · simp only [V, h0, cast_zero, mul_zero, div_zero, norm_zero]
    positivity
  · have hD : (1 : ℝ) ≤ ((n - 1).descFactorial k : ℝ) := by exact_mod_cast hp
    rw [V, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (k ! : ℝ) * ((n - 1).descFactorial k : ℝ) by positivity)]
    exact (one_div_le_one_div_of_le hf (le_mul_of_one_le_right hf.le hD)).trans h4

lemma V_lim_pt (k : ℕ) : Tendsto (fun n => V n k) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  rcases k with _ | m
  · simpa [V] using tendsto_const_nhds (x := (1 : ℝ))
  · rw [if_neg (Nat.succ_ne_zero m)]
    have h := (hB_lim m).const_mul (1 / ((m + 1)! : ℝ))
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop (m + 6)] with n hn
    have h1 : (1 : ℝ) ≤ (choose (2 * n - (m + 1)) m : ℝ) := by exact_mod_cast choose_pos (by omega)
    have hf : (0 : ℝ) < (m + 1)! := by positivity
    have hD : (0 : ℝ) < ((n - 1).descFactorial (m + 1) : ℝ) := by
      exact_mod_cast descFactorial_pos.mpr (by omega)
    rw [V, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hf hD),
      _root_.div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_right h1 (mul_pos hf hD).le

lemma V_lim : Tendsto (fun n => ∑ k ∈ range n, V n k) atTop (𝓝 1) := by
  have h := lim_sum V (fun k => if k = 0 then 1 else 0) V_lim_pt V_bound V_zero
  simpa using h

lemma sum_V (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ range n, V n k = 1 + ∑ k ∈ Icc 1 (n - 1), V n k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  have h0 : V n 0 = 1 := by simp [V]
  have h1 : Ico (0 + 1) n = Icc 1 (n - 1) := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  rw [h0, h1]

lemma exp_sum : ∑' k : ℕ, (-2 : ℝ) ^ k / (k ! : ℝ) = exp (-2) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tsum_eq

lemma a_eq (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℝ) = ∑ k ∈ range n, (-1 : ℝ) ^ k * (n - k - 1).factorial * I n k := by
  unfold a I
  rw [if_neg (show ¬ n ≤ 5 by omega)]
  push_cast
  rfl

lemma a_div (n : ℕ) (hn : 6 ≤ n) : (a n : ℝ) / (n - 1)! = ∑ k ∈ range n, T n k := by
  rw [a_eq n hn, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by have := mem_range.mp hk; omega
  have h := factorial_mul_descFactorial hk'
  have hd : ((n - 1).descFactorial k : ℝ) ≠ 0 := cast_ne_zero.mpr (descFactorial_pos.mpr hk').ne'
  rw [← h, show n - k - 1 = n - 1 - k by omega, T]
  push_cast
  field_simp

lemma a_lim : Tendsto (fun n : ℕ => (a n : ℝ) / (n - 1)!) atTop (𝓝 (exp (-2))) := by
  rw [← exp_sum]
  refine Tendsto.congr' ?_ (lim_sum T (fun k : ℕ => (-2 : ℝ) ^ k / k !) T_lim T_bound
    (fun n k _ h => T_zero n k h))
  filter_upwards [eventually_ge_atTop 6] with n hn
  exact (a_div n hn).symm

end MenageAsym

theorem OMA.solution : type_of% @OMA.S_oeis_a258667.main := by
  apply isEquivalent_of_tendsto_one
  have hR : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-2 : ℝ)
  have hW := ((tendsto_const_nhds (x := exp (-2))).mul hR).mul MenageAsym.V_lim
  simp only [mul_one] at hW
  have h := MenageAsym.a_lim.div hW (exp_ne_zero _)
  rw [div_self (exp_ne_zero _)] at h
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
