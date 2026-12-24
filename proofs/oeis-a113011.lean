import OMAStatements.S_oeis_a113011
import Mathlib

open OMA.S_oeis_a113011 Filter Topology Real

noncomputable def tailTerm (n m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + m) / ((n + m).factorial : ℝ)

noncomputable def tailE (n : ℕ) : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m * tailTerm n m

lemma tailTerm_nonneg (n m : ℕ) : 0 ≤ tailTerm n m := by
  unfold tailTerm; positivity

lemma summable_tailTerm (n : ℕ) : Summable (tailTerm n) :=
  (summable_pow_div_factorial (1 / 2 : ℝ)).comp_injective (add_right_injective n)

lemma summable_signed (n : ℕ) : Summable (fun m : ℕ => (-1 : ℝ) ^ m * tailTerm n m) :=
  .of_norm (by simpa [Real.norm_eq_abs, abs_of_nonneg, tailTerm_nonneg] using summable_tailTerm n)

lemma tailTerm_succ (n m : ℕ) : tailTerm n (m + 1) * (2 * ((n : ℝ) + m + 1)) = tailTerm n m := by
  have h1 : ((n : ℝ) + m + 1) ≠ 0 := by positivity
  have h2 : ((n + m).factorial : ℝ) ≠ 0 := by positivity
  unfold tailTerm
  rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma tailTerm_dec (n m : ℕ) : tailTerm n (m + 1) ≤ tailTerm n m := by
  have h := tailTerm_succ n m
  have := tailTerm_nonneg n (m + 1)
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma tailTerm_strict_zero (n : ℕ) : tailTerm n 1 < tailTerm n 0 := by
  have h : tailTerm n 1 * (2 * ((n : ℝ) + ((0 : ℕ) : ℝ) + 1)) = tailTerm n 0 := tailTerm_succ n 0
  have : 0 < tailTerm n 1 := by unfold tailTerm; positivity
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma tailE_pos (n : ℕ) : 0 < tailE n := by
  have hs := summable_signed n
  let f : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * tailTerm n m
  have hev : Summable (fun j : ℕ => f (2 * j)) := hs.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun j : ℕ => f (2 * j + 1)) := hs.comp_injective (fun a b h => by omega)
  have hpair : tailE n = ∑' j : ℕ, (tailTerm n (2 * j) - tailTerm n (2 * j + 1)) := by
    unfold tailE
    change ∑' m, f m = _
    rw [← tsum_even_add_odd hev hodd, ← hev.tsum_add hodd]
    refine tsum_congr (fun j => ?_)
    dsimp only [f]
    have h1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, h2]; ring
  have hp : Summable (fun j : ℕ => tailTerm n (2 * j) - tailTerm n (2 * j + 1)) :=
    ((summable_tailTerm n).comp_injective (fun a b h => by omega)).sub
      ((summable_tailTerm n).comp_injective (fun a b h => by omega))
  rw [hpair]
  exact hp.tsum_pos (fun j => sub_nonneg.2 (tailTerm_dec n (2 * j))) 0 (sub_pos.2 (tailTerm_strict_zero n))

lemma tailE_zero : tailE 0 = exp (-1 / 2) := by
  rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold tailE tailTerm
  refine tsum_congr (fun m => ?_)
  simp only [Nat.zero_add]
  rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, mul_div_assoc]

lemma tailE_add_succ (n : ℕ) : tailE n + tailE (n + 1) = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hs := summable_signed n
  have hsplit : tailE n = tailTerm n 0 - tailE (n + 1) := by
    unfold tailE
    rw [hs.tsum_eq_zero_add]
    rw [pow_zero, one_mul, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr (fun m => ?_)
    have hidx : n + (m + 1) = (n + 1) + m := by omega
    unfold tailTerm
    rw [hidx, pow_succ]
    ring
  have hu0 : tailTerm n 0 = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := rfl
  linarith

lemma tailE_rec (n : ℕ) :
    tailE n = ((2 * n + 1 : ℕ) : ℝ) * tailE (n + 1) + (2 * (n + 1 : ℕ) : ℝ) * tailE (n + 2) := by
  have h1 := tailE_add_succ n
  have h2 := tailE_add_succ (n + 1)
  have hrel : (2 * ((n + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [← h1, ← h2] at hrel
  push_cast at hrel ⊢
  linarith

lemma tailE_ratio_zero : tailE 0 / tailE 1 = 1 / (sqrt (exp 1) - 1) := by
  have h01 := tailE_add_succ 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h01
  have hE0 : tailE 0 = exp (-1 / 2) := tailE_zero
  have hE1 : tailE 1 = 1 - exp (-1 / 2) := by linarith
  have hsqrt : sqrt (exp 1) = exp (1 / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (exp_pos 1)) (le_of_lt (exp_pos (1 / 2))), ← exp_nat_mul]
    norm_num
  have hmul : exp (-1 / 2) * exp (1 / 2) = 1 := by
    rw [← exp_add]; norm_num
  have hne1 : 1 - exp (-1 / 2) ≠ 0 := by linarith [tailE_pos 1]
  have hne2 : exp (1 / 2) - 1 ≠ 0 := by
    have : (1 : ℝ) < exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  rw [hE0, hE1, hsqrt, div_eq_div_iff hne1 hne2]
  linarith [hmul]

noncomputable def remR (k : ℕ) : ℝ :=
  (2 * ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (tailE (k + 2) / tailE (k + 1))

lemma remR_pos (k : ℕ) : 0 < remR k := by
  unfold remR
  exact mul_pos (div_pos (by positivity) (by positivity))
    (div_pos (tailE_pos (k + 2)) (tailE_pos (k + 1)))

noncomputable def cfP : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => cfP (n + 1) + cfNum (n + 1) * cfP n

noncomputable def cfQ : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfQ (n + 1) + cfNum (n + 1) * cfQ n

lemma cfNum_pos (n : ℕ) (hn : 1 ≤ n) : 0 < cfNum n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cfNum
  exact div_pos (by linarith) (by nlinarith)

lemma cfNum_le (n : ℕ) (hn : 1 ≤ n) : cfNum n ≤ 2 / 3 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cfNum
  rw [div_le_div_iff₀ (by nlinarith : (0 : ℝ) < 4 * (n : ℝ) ^ 2 - 1) (by norm_num)]
  nlinarith

lemma remR_step (k : ℕ) :
    remR k = cfNum (k + 1) / (1 + remR (k + 1)) := by
  have hrec := tailE_rec (k + 1)
  have hE1 : tailE (k + 1) ≠ 0 := (tailE_pos (k + 1)).ne'
  have hE2 : tailE (k + 2) ≠ 0 := (tailE_pos (k + 2)).ne'
  have hden_cf : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 =
      ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  unfold remR cfNum
  rw [hden_cf]
  have h1 : 1 + 2 * ((k + 2 : ℕ) : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) * (tailE (k + 3) / tailE (k + 2)) =
      tailE (k + 1) / (((2 * k + 3 : ℕ) : ℝ) * tailE (k + 2)) := by
    have h23 : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [h23]
    field_simp
    push_cast at hrec ⊢
    linarith
  rw [h1]
  field_simp

lemma remR_le_one (k : ℕ) : remR k ≤ 1 := by
  have hd : 0 < 1 + remR (k + 1) := by linarith [remR_pos (k + 1)]
  rw [remR_step, div_le_one hd]
  linarith [cfNum_le (k + 1) (by omega), remR_pos (k + 1)]

lemma cfFold_remR (m d : ℕ) : cfFold (m + 1) d (remR (m + d)) = remR m := by
  induction d generalizing m with
  | zero => simp [cfFold]
  | succ d ih =>
    simp only [cfFold]
    have hidx : m + 1 + d = m + (d + 1) := by omega
    rw [← hidx, ih (m + 1)]
    exact (remR_step m).symm

lemma one_add_remR_zero : 1 + remR 0 = 1 / (sqrt (exp 1) - 1) := by
  rw [← tailE_ratio_zero]
  have hrec := tailE_rec 0
  have hE1 : tailE 1 ≠ 0 := (tailE_pos 1).ne'
  unfold remR
  field_simp
  push_cast at hrec ⊢
  linarith

lemma cfQ_ge (n : ℕ) : 0 ≤ cfQ n ∧ 1 ≤ cfQ (n + 1) := by
  induction n with
  | zero => simp [cfQ]
  | succ k ih =>
    refine ⟨by linarith [ih.2], ?_⟩
    have := mul_nonneg (cfNum_pos (k + 1) (by omega)).le ih.1
    simp only [cfQ]
    linarith [ih.2]

lemma cfFold_snoc (m d : ℕ) (x : ℝ) :
    cfFold m (d + 1) x = cfFold m d (cfNum (m + d) / (1 + x)) := by
  induction d generalizing m with
  | zero => simp [cfFold]
  | succ d ih =>
    change cfNum m / (1 + cfFold (m + 1) (d + 1) x) =
      cfNum m / (1 + cfFold (m + 1) d (cfNum (m + (d + 1)) / (1 + x)))
    rw [ih (m + 1), show m + 1 + d = m + (d + 1) by omega]

lemma one_add_cfFold_eq (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 + cfFold 1 N x = (cfP (N + 1) + x * cfP N) / (cfQ (N + 1) + x * cfQ N) := by
  induction N generalizing x with
  | zero =>
    simp [cfFold, cfP, cfQ]
  | succ k ih =>
    rw [cfFold_snoc 1 k x]
    have h1x : 0 < 1 + x := by linarith
    rw [ih _ (div_nonneg (cfNum_pos (1 + k) (by omega)).le h1x.le)]
    have hidx : 1 + k = k + 1 := by omega
    rw [hidx]
    have hq1 : 1 ≤ cfQ (k + 1) := (cfQ_ge k).2
    have hqk : 0 ≤ cfQ k := (cfQ_ge k).1
    have hden1 : 0 < cfQ (k + 1) + cfNum (k + 1) / (1 + x) * cfQ k := by
      have : 0 ≤ cfNum (k + 1) / (1 + x) * cfQ k :=
        mul_nonneg (div_nonneg (cfNum_pos (k + 1) (by omega)).le h1x.le) hqk
      linarith
    have hden2 : 0 < cfQ (k + 2) + x * cfQ (k + 1) := by
      have : 1 ≤ cfQ (k + 2) := (cfQ_ge (k + 1)).2
      nlinarith
    simp only [cfP, cfQ]
    field_simp [h1x.ne', hden1.ne', hden2.ne']
    ring

lemma cf_det_abs (N : ℕ) :
    |cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N| ≤ (2 / 3 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp [cfP, cfQ]
  | succ k ih =>
    have hstep : cfP (k + 2) * cfQ (k + 1) - cfQ (k + 2) * cfP (k + 1) =
        -(cfNum (k + 1) * (cfP (k + 1) * cfQ k - cfQ (k + 1) * cfP k)) := by
      simp only [cfP, cfQ]; ring
    rw [hstep, abs_neg, abs_mul, abs_of_pos (cfNum_pos (k + 1) (by omega)), pow_succ']
    have ha : cfNum (k + 1) ≤ 2 / 3 := cfNum_le (k + 1) (by omega)
    exact mul_le_mul ha ih (abs_nonneg _) (by norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a113011.main := by
  have hbound : ∀ N : ℕ, |cfConv N - 1 / (sqrt (exp 1) - 1)| ≤ (2 / 3 : ℝ) ^ N := by
    intro N
    have hL : cfConv N = cfP (N + 1) / cfQ (N + 1) := by
      unfold cfConv
      rw [one_add_cfFold_eq N 0 le_rfl]
      simp
    have hR : 1 / (sqrt (exp 1) - 1) =
        (cfP (N + 1) + remR N * cfP N) / (cfQ (N + 1) + remR N * cfQ N) := by
      rw [← one_add_remR_zero, ← cfFold_remR 0 N]
      simpa only [Nat.zero_add] using one_add_cfFold_eq N (remR N) (le_of_lt (remR_pos N))
    have hq1 : 1 ≤ cfQ (N + 1) := (cfQ_ge N).2
    have hq0 : 0 ≤ cfQ N := (cfQ_ge N).1
    have hRp : 0 < remR N := remR_pos N
    have hR1 : remR N ≤ 1 := remR_le_one N
    have hden : 1 ≤ cfQ (N + 1) + remR N * cfQ N := by nlinarith [mul_nonneg hRp.le hq0]
    have hpos : 0 < cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N) := by nlinarith
    have hprod : 1 ≤ cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N) := by nlinarith
    have hdiff : cfConv N - 1 / (sqrt (exp 1) - 1) =
        remR N * (cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N) /
          (cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N)) := by
      rw [hL, hR]
      field_simp [show cfQ (N + 1) ≠ 0 by linarith, show cfQ (N + 1) + remR N * cfQ N ≠ 0 by linarith]
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hRp, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hR1).trans
      ((cf_det_abs N).trans (le_mul_of_one_le_right (pow_nonneg (by norm_num) N) hprod))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun N => dist_nonneg) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)))
  simpa [Real.dist_eq] using hbound N
