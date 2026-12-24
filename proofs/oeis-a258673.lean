import OMAStatements.S_oeis_a258673
import Mathlib

/-!
Proof of the asymptotic conjecture of OEIS A258673 (seat 11 clockwise of the wife, r = 5).

Method. With (n-1)! = (n-1-k)! (n-1)_k, a(n)/(n-1)! is the series over k of
(-1)^k I(n,k)/(n-1)_k, where I(n,k) is the inner binomial sum of the formula. Every term of that
sum with j >= s is at most 2^10 C(2n-k, k-s), and there are at most six terms, which gives one bound
for s = 0 and one for s = 1. For n >= k+6 the j = 0 term is C(2n-k-12, k), whose quotient by (n-1)_k
tends to 2^k/k!, and the other terms are at most 6 2^10 C(2n-k, k-1), negligible against (n-1)_k.
Every term is bounded by 6 2^10 3^k/k! since (2n-k)_k <= 3^k (n-1)_k for k < n, so Tannery's theorem
(dominated convergence for series) gives a(n)/(n-1)! -> sum of (-2)^k/k! = e^(-2). The conjectured
expression divided by e^(-2)(n-1)! is n/(n-2) times 1 + S(n), where S(n) -> 0, so it tends to 1 as well.

Attribution. The overall strategy (dominated convergence against a multiple of 3^k/k!, the
comparison (2n-k)_k <= 3^k (n-1)_k and the lemma C(m, k-j) <= C(m+j, k)) follows Google
DeepMind's AlphaProof Nexus proof for the sister entry A258667, file
APNOutputs/OEIS/oeis_A258667_conjecture_0.lean of google-deepmind/alphaproof-nexus-results (commit
0647711a71183c1ea492ad60860776617ce1ea88), Copyright 2026 Google LLC, used under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The lemmas here are specialised
to seat 11 (r = 5).
-/

open OMA.S_oeis_a258673 Filter Asymptotics Finset Topology Real Nat

namespace MenageAsym

/-- The inner sum of the formula for seat 11. -/
def I (n k : ℕ) : ℕ :=
  ∑ j ∈ Icc (k + 6 - n) (min k 5), choose (10 - j) j * choose (2 * n + j - (k + 12)) (k - j)

/-- The terms with j >= 1 of the inner sum. -/
def E (n k : ℕ) : ℕ :=
  ∑ j ∈ Ioc 0 (min k 5), choose (10 - j) j * choose (2 * n + j - (k + 12)) (k - j)

/-- The k-th term of a(n)/(n-1)!. -/
noncomputable def T (n k : ℕ) : ℝ := (-1) ^ k * (I n k : ℝ) / ((n - 1).descFactorial k : ℝ)

/-- The bracket sum S(n) = sum_{k=1}^{n-1} (-1)^k/(k!(n-1)_k). -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n - 1), (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))

lemma choose_le_choose_add (m k j : ℕ) : choose m (k - j) ≤ choose (m + j) k := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j k with h | h
    · have h1 : choose m (k - (j + 1)) ≤ choose (m + 1) (k - j) := by
        rw [show k - j = k - (j + 1) + 1 by omega, choose_succ_succ]
        exact Nat.le_add_right _ _
      rw [show m + (j + 1) = m + 1 + j by omega]
      exact h1.trans (ih (m + 1))
    · rw [show k - (j + 1) = 0 by omega, choose_zero_right]
      exact choose_pos (by omega)

lemma term_le (n k s j : ℕ) (h : k < n) (hs : s ≤ j) (hj : j ≤ min k 5) :
    choose (10 - j) j * choose (2 * n + j - (k + 12)) (k - j) ≤
      2 ^ 10 * choose (2 * n - k) (k - s) := by
  have h1 : choose (10 - j) j ≤ 2 ^ 10 :=
    (choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e : k - j = (k - s) - (j - s) := by omega
  refine Nat.mul_le_mul h1 ?_
  rw [e]
  exact (choose_le_choose_add _ _ _).trans (choose_le_choose (k - s) (by omega))

lemma sum_bound (n k s : ℕ) (F : Finset ℕ) (h : k < n)
    (hF : ∀ j ∈ F, s ≤ j ∧ j ≤ min k 5) (hc : F.card ≤ 6) :
    ∑ j ∈ F, choose (10 - j) j * choose (2 * n + j - (k + 12)) (k - j) ≤
      6 * 2 ^ 10 * choose (2 * n - k) (k - s) :=
  (sum_le_card_nsmul F _ _ fun j hj => term_le n k s j h (hF j hj).1 (hF j hj).2).trans
    (by rw [smul_eq_mul, Nat.mul_assoc 6]; exact Nat.mul_le_mul_right _ hc)

lemma desc_le (A B : ℕ) : ∀ k : ℕ, (∀ i < k, A - i ≤ 3 * (B - i)) →
    A.descFactorial k ≤ 3 ^ k * B.descFactorial k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [descFactorial_succ, descFactorial_succ, Nat.pow_succ]
    calc (A - k) * A.descFactorial k ≤ (3 * (B - k)) * (3 ^ k * B.descFactorial k) :=
          Nat.mul_le_mul (h k (by omega)) (ih fun i hi => h i (by omega))
      _ = 3 ^ k * 3 * ((B - k) * B.descFactorial k) := by ring

lemma I_bound (n k : ℕ) (h : k < n) :
    I n k * k.factorial ≤ 6 * (2 ^ 10 * 3 ^ k) * (n - 1).descFactorial k := by
  have h1 := sum_bound n k 0 (Icc (k + 6 - n) (min k 5)) h
    (fun j hj => ⟨Nat.zero_le _, (mem_Icc.mp hj).2⟩) (by rw [card_Icc]; omega)
  have h2 := desc_le (2 * n - k) (n - 1) k (fun i _ => by omega)
  rw [Nat.sub_zero] at h1
  calc I n k * k.factorial ≤ 6 * 2 ^ 10 * choose (2 * n - k) k * k.factorial :=
        Nat.mul_le_mul_right _ h1
    _ = 6 * 2 ^ 10 * ((2 * n - k).descFactorial k) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ 6 * 2 ^ 10 * (3 ^ k * (n - 1).descFactorial k) := Nat.mul_le_mul_left _ h2
    _ = 6 * (2 ^ 10 * 3 ^ k) * (n - 1).descFactorial k := by ring

lemma E_le (n k : ℕ) (h : k < n) : E n k ≤ 6 * 2 ^ 10 * choose (2 * n - k) (k - 1) :=
  sum_bound n k 1 (Ioc 0 (min k 5)) h
    (fun j hj => ⟨by have := mem_Ioc.mp hj; omega, (mem_Ioc.mp hj).2⟩)
    (by rw [Nat.card_Ioc]; omega)

lemma T_zero (n k : ℕ) (h : n ≤ k) : T n k = 0 := by
  have hI : I n k = 0 := by
    unfold I
    rw [Icc_eq_empty (by omega), sum_empty]
  rw [T, hI]
  simp

lemma T_bound (n k : ℕ) : ‖T n k‖ ≤ 6 * 2 ^ 10 * (3 ^ k / k.factorial) := by
  rcases Nat.lt_or_ge k n with h | h
  · have hD : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hf : (0 : ℝ) < k.factorial := by positivity
    have h' : (I n k : ℝ) * k.factorial ≤ 6 * (2 ^ 10 * 3 ^ k) * ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast I_bound n k h
    rw [T, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_natCast, Real.norm_natCast, div_le_iff₀ hD]
    calc (I n k : ℝ) ≤ 6 * (2 ^ 10 * 3 ^ k) * ((n - 1).descFactorial k : ℝ) / k.factorial :=
          (le_div_iff₀ hf).mpr h'
      _ = 6 * 2 ^ 10 * (3 ^ k / k.factorial) * ((n - 1).descFactorial k : ℝ) := by ring
  · rw [T_zero n k h, norm_zero]
    positivity

lemma bnd_summable : Summable (fun k : ℕ => 6 * 2 ^ 10 * ((3 : ℝ) ^ k / k.factorial)) :=
  (Real.summable_pow_div_factorial 3).mul_left _

lemma tsum_T (n : ℕ) : ∑' k, T n k = ∑ k ∈ range n, T n k :=
  tsum_eq_sum fun k hk => T_zero n k (by simpa using hk)

lemma factor_lim (a b : ℕ) :
    Tendsto (fun n : ℕ => ((2 * n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + -(b : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := 2 * (b : ℝ) - a)).div_atTop h1)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + 1)] with n hn
  have hc : (n : ℝ) + -(b : ℝ) ≠ 0 := by
    have : (b : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
    intro h; linarith
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [sub_eq_add_neg (n : ℝ) (b : ℝ)]
  field_simp
  ring

/-- (2n - a)_k / (n - b)_k tends to 2^k. -/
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
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, Nat.sub_sub, Nat.sub_sub]

lemma choose_div_lim (a b k : ℕ) :
    Tendsto (fun n : ℕ => (choose (2 * n - a) k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k / (k.factorial : ℝ))) := by
  have h := (ratio_lim a b k).div_const (k.factorial : ℝ)
  refine h.congr' ?_
  filter_upwards with n
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hD : ((2 * n - a).descFactorial k : ℝ) = (k.factorial : ℝ) * (choose (2 * n - a) k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
  rw [hD, div_right_comm, mul_div_cancel_left₀ _ hf]

lemma inv_lim (m : ℕ) : Tendsto (fun n : ℕ => (1 : ℝ) / ((n - 1 - m : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n - 1 - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩)
  exact tendsto_const_nhds.div_atTop h1

lemma I_split (k n : ℕ) (h : k + 6 ≤ n) : I n k = choose (2 * n - (k + 12)) k + E n k := by
  unfold I E
  rw [show k + 6 - n = 0 by omega, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp

lemma T_lim (k : ℕ) : Tendsto (fun n => T n k) atTop (𝓝 ((-2) ^ k / k.factorial)) := by
  rcases k with _ | m
  · have h : (fun n => T n 0) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 6] with n hn
      unfold T I
      rw [show 0 + 6 - n = 0 by omega]
      simp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).congr' h.symm
  · have hB : Tendsto (fun n : ℕ => (choose (2 * n - (m + 1)) m : ℝ) /
        ((n - 1).descFactorial (m + 1) : ℝ)) atTop (𝓝 0) := by
      have h := (choose_div_lim (m + 1) 1 m).mul (inv_lim m)
      rw [mul_zero] at h
      refine Tendsto.congr (fun n => ?_) h
      rw [descFactorial_succ, Nat.cast_mul]
      ring
    have hB' := hB.const_mul ((6 : ℝ) * 2 ^ 10)
    rw [mul_zero] at hB'
    have hE : Tendsto (fun n => (E n (m + 1) : ℝ) / ((n - 1).descFactorial (m + 1) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hB'
      filter_upwards [eventually_ge_atTop (m + 1 + 1)] with n hn
      have h := E_le n (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      have h' : (E n (m + 1) : ℝ) ≤ 6 * 2 ^ 10 * (choose (2 * n - (m + 1)) m : ℝ) := by
        exact_mod_cast h
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h' (by positivity)
    have h := ((choose_div_lim (m + 1 + 12) 1 (m + 1)).const_mul ((-1 : ℝ) ^ (m + 1))).add
      (hE.const_mul ((-1 : ℝ) ^ (m + 1)))
    rw [mul_zero, add_zero, show (-1 : ℝ) ^ (m + 1) * (2 ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      (-2) ^ (m + 1) / ((m + 1).factorial : ℝ) by rw [← mul_div_assoc, ← mul_pow]; norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1 + 6)] with n hn
    rw [T, I_split (m + 1) n hn, Nat.cast_add]
    ring

lemma exp_sum : ∑' k : ℕ, (-2 : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (-2) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tsum_eq

lemma a_eq (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℝ) = ∑ k ∈ range n, (-1 : ℝ) ^ k * (n - k - 1).factorial * I n k := by
  unfold a I
  rw [if_neg (by omega)]
  push_cast
  rfl

lemma a_div (n : ℕ) (hn : 7 ≤ n) : (a n : ℝ) / (n - 1).factorial = ∑ k ∈ range n, T n k := by
  rw [a_eq n hn, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by have := mem_range.mp hk; omega
  have h := Nat.factorial_mul_descFactorial hk'
  have hd : ((n - 1).descFactorial k : ℝ) ≠ 0 :=
    cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk').ne'
  rw [← h, show n - k - 1 = n - 1 - k by omega, T]
  push_cast
  field_simp

lemma a_lim : Tendsto (fun n : ℕ => (a n : ℝ) / (n - 1).factorial) atTop (𝓝 (Real.exp (-2))) := by
  rw [← exp_sum]
  refine Tendsto.congr' ?_
    (tendsto_tsum_of_dominated_convergence bnd_summable T_lim (Eventually.of_forall fun n k => T_bound n k))
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [tsum_T]
  exact (a_div n hn).symm

lemma S_lim : Tendsto S atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp 1 / ((n : ℝ) + -1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' _ h1
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (0 : ℝ) < (n : ℝ) + -1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold S
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Icc 1 (n - 1),
      ‖(-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))‖ ≤
        (1 : ℝ) ^ k / (k.factorial : ℝ) / ((n : ℝ) + -1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hd : ((n : ℝ) + -1) ≤ ((n - 1).descFactorial k : ℝ) := by
      have e : (n - 1).descFactorial k = (n - 1) * (n - 2).descFactorial (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [show n - 1 = n - 2 + 1 by omega, Nat.succ_descFactorial_succ]
        simp
      have hp : 1 ≤ (n - 2).descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
      have : (n - 1 : ℕ) ≤ (n - 1).descFactorial k := by
        rw [e]; exact Nat.le_mul_of_pos_right _ hp
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) + -1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hc]; exact_mod_cast this
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdp : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := lt_of_lt_of_le hn1 hd
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
      abs_of_pos (mul_pos hf hdp), div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hd hf.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hn1.le
  calc ∑ k ∈ Icc 1 (n - 1), (1 : ℝ) ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ range n, (1 : ℝ) ^ k / (k.factorial : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k _ _; positivity
    _ ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg zero_le_one n

end MenageAsym

theorem OMA.solution : type_of% @OMA.S_oeis_a258673.main := by
  apply isEquivalent_of_tendsto_one
  have hR : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-2 : ℝ)
  have hW := ((tendsto_const_nhds (x := Real.exp (-2))).mul hR).mul (MenageAsym.S_lim.const_add 1)
  simp only [mul_one, add_zero] at hW
  have h := MenageAsym.a_lim.div hW (Real.exp_ne_zero _)
  rw [div_self (Real.exp_ne_zero _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  simp only [Pi.div_apply, asym, MenageAsym.S]
  rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), div_div]
  push_cast
  congr 1
  ring
