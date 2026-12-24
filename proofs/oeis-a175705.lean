import OMAStatements.S_oeis_a175705
import Mathlib

namespace OMA.P_oeis_a175705

open Filter Finset
open scoped ArithmeticFunction.sigma

noncomputable def s (i : ℕ) : ℝ := (σ 2 i : ℝ)
noncomputable def S (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), s j
noncomputable def w (t : ℕ) : ℝ := if t = 0 then 0 else 3 * (t : ℝ) ^ 2 - 3 * t + 1
noncomputable def Z : ℝ := OMA.S_oeis_a175705.zeta3
noncomputable def Z2 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2
noncomputable def K : ℝ := 2 * Z2 + 1
noncomputable def E (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * ((N - i : ℕ) : ℝ) ^ 3
noncomputable def DD (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * S (N - i)
noncomputable def Q (N : ℕ) : ℝ := ∑ t ∈ range (N + 1), w t * ((N - t : ℕ) : ℝ) ^ 3

lemma s_nonneg (i : ℕ) : 0 ≤ s i := Nat.cast_nonneg _

lemma s_zero : s 0 = 0 := by simp [s]

lemma S_zero : S 0 = 0 := by simp [S, s_zero]

lemma S_succ (m : ℕ) : S (m + 1) = S m + s (m + 1) := sum_range_succ _ _

lemma w_nonneg (t : ℕ) : 0 ≤ w t := by
  unfold w; split_ifs <;> nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]

lemma w_succ (t : ℕ) : w (t + 1) = 3 * ((t : ℝ) + 1) ^ 2 - 3 * ((t : ℝ) + 1) + 1 := by
  simp [w]

lemma sum_w (M : ℕ) : ∑ t ∈ range (M + 1), w t = (M : ℝ) ^ 3 := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

lemma swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), f i * ∑ j ∈ range (N - i + 1), g j =
      ∑ j ∈ range (N + 1), g j * ∑ i ∈ range (N - j + 1), f i := by
  simp only [mul_sum]
  refine (sum_comm' fun i j => ?_).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)
  simp only [mem_range]
  omega

lemma E_eq (N : ℕ) : E N = ∑ t ∈ range (N + 1), w t * S (N - t) := by
  unfold E
  simp_rw [← sum_w]
  rw [swap s w N]
  rfl

lemma Q_poly (X : ℝ) (M : ℕ) :
    ∑ t ∈ range (M + 1), w t * (X - t) ^ 3 =
      X ^ 3 * (M : ℝ) ^ 3
      + X ^ 2 * (3 / 4 * (M : ℝ) ^ 2 - 3 / 2 * (M : ℝ) ^ 3 - 9 / 4 * (M : ℝ) ^ 4)
      + X * (1 / 5 * (M : ℝ) - 3 / 4 * (M : ℝ) ^ 2 - 1 / 2 * (M : ℝ) ^ 3
        + 9 / 4 * (M : ℝ) ^ 4 + 9 / 5 * (M : ℝ) ^ 5)
      + (-1 / 10 * (M : ℝ) + 1 / 2 * (M : ℝ) ^ 3 - 9 / 10 * (M : ℝ) ^ 5
        - 1 / 2 * (M : ℝ) ^ 6) := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

lemma Q_close (N : ℕ) (hN : 1 ≤ (N : ℝ)) : |Q N - (N : ℝ) ^ 6 / 20| ≤ (N : ℝ) ^ 5 := by
  have h : Q N = ∑ t ∈ range (N + 1), w t * ((N : ℝ) - t) ^ 3 := by
    unfold Q
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [Nat.cast_sub (by omega)]
  have h0 : (0 : ℝ) ≤ N := by positivity
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ 5 := le_self_pow₀ hN (by norm_num)
  have h2 := pow_le_pow_right₀ hN (show 2 ≤ 5 by norm_num)
  have h3 := pow_le_pow_right₀ hN (show 3 ≤ 5 by norm_num)
  have h4 := pow_le_pow_right₀ hN (show 4 ≤ 5 by norm_num)
  rw [h, Q_poly, abs_le]
  constructor <;> linarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]

lemma summ (k : ℕ) (hk : 1 < k) : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ k) := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)

lemma Z2_nonneg : 0 ≤ Z2 := tsum_nonneg (fun m => by positivity)

lemma K_nonneg : 0 ≤ K := by
  unfold K
  linarith [Z2_nonneg]

lemma Z_pos : 0 < Z :=
  (summ 3 (by norm_num)).tsum_pos (fun _ => by positivity) 0 (by positivity)

lemma nat_swap (m : ℕ) :
    ∑ j ∈ range (m + 1), σ 2 j = ∑ e ∈ Ioc 0 m, ∑ q ∈ Ioc 0 (m / e), q ^ 2 := by
  have h1 : ∑ j ∈ range (m + 1), σ 2 j = ∑ j ∈ Ioc 0 m, σ 2 j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [ArithmeticFunction.map_zero, zero_add]
    rfl
  rw [h1, ← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun e he => ?_
  have : e ≠ 0 := by simp at he; omega
  simp [ArithmeticFunction.zeta_apply, this, ArithmeticFunction.pow_apply]

lemma F_eq (t : ℕ) :
    ((∑ q ∈ Ioc 0 t, q ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 3 / 3 + (t : ℝ) ^ 2 / 2 + (t : ℝ) / 6 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Nat.cast_add, ih]
    push_cast; ring

lemma S_eq (m : ℕ) : S m = ∑ i ∈ range m, (((m / (i + 1) : ℕ) : ℝ) ^ 3 / 3 +
    ((m / (i + 1) : ℕ) : ℝ) ^ 2 / 2 + ((m / (i + 1) : ℕ) : ℝ) / 6) := by
  have h : S m = ((∑ j ∈ range (m + 1), σ 2 j : ℕ) : ℝ) := by
    simp [S, s]
  rw [h, nat_swap, Nat.cast_sum]
  simp_rw [F_eq]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
    (fun x => ((m / x : ℕ) : ℝ) ^ 3 / 3 + ((m / x : ℕ) : ℝ) ^ 2 / 2 + ((m / x : ℕ) : ℝ) / 6) 0 m 1,
    zero_add]
  congr 1

lemma t_le (m i : ℕ) : ((m / (i + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((i : ℝ) + 1) := by
  simpa using Nat.cast_div_le (α := ℝ) (m := m) (n := i + 1)

lemma t_gt (m i : ℕ) : (m : ℝ) / ((i : ℝ) + 1) - 1 < ((m / (i + 1) : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one ((m : ℝ) / ((i + 1 : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at h
  push_cast at h
  linarith

lemma P3_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 ≤ Z :=
  (summ 3 (by norm_num)).sum_le_tsum _ (fun i _ => by positivity)

lemma P2_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 2 ≤ Z2 :=
  (summ 2 (by norm_num)).sum_le_tsum _ (fun i _ => by positivity)

lemma P1_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ≤ m :=
  (sum_le_sum fun i _ => div_le_one_of_le₀ (by simp) (by positivity)).trans_eq (by simp)

lemma tail_pt (m i : ℕ) :
    ((m : ℝ) + 1) * (1 / (((i + m : ℕ) : ℝ) + 1) ^ 3) ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
  have hX : (0 : ℝ) < (((i + m : ℕ) : ℝ) + 1) ^ 3 := by positivity
  rw [mul_one_div, div_le_div_iff₀ hX (by positivity)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg i) (sq_nonneg ((i : ℝ) + 1)),
    mul_nonneg (Nat.cast_nonneg m) (sq_nonneg ((i : ℝ) + 1)),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (sq_nonneg (m : ℝ)),
    (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)]

lemma P3_ge (m : ℕ) : ((m : ℝ) + 1) * (Z - ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3) ≤ Z2 := by
  have h : Z = ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 + ∑' i : ℕ, 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3 :=
    ((summ 3 (by norm_num)).sum_add_tsum_nat_add m).symm
  have ht := (((summable_nat_add_iff m).2 (summ 3 (by norm_num))).mul_left ((m : ℝ) + 1)).tsum_le_tsum
    (tail_pt m) (summ 2 (by norm_num))
  rw [tsum_mul_left] at ht
  have e : Z - ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 = ∑' i : ℕ, 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3 := by
    linarith
  rw [e]
  exact ht

lemma F_upper (t : ℝ) (x : ℝ) (h0 : 0 ≤ t) (h : t ≤ x) :
    t ^ 3 / 3 + t ^ 2 / 2 + t / 6 ≤ x ^ 3 / 3 + x ^ 2 / 2 + x / 6 := by
  have := pow_le_pow_left₀ h0 h 3
  have := pow_le_pow_left₀ h0 h 2
  linarith

lemma F_lower (t : ℝ) (x : ℝ) (h0 : 0 ≤ t) (h : x - 1 < t) :
    x ^ 3 / 3 - x ^ 2 ≤ t ^ 3 / 3 + t ^ 2 / 2 + t / 6 := by
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht2 : 0 ≤ t ^ 2 := by positivity
  rcases le_or_gt 1 x with hx1 | hx1
  · have h3 : (x - 1) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by linarith) h.le 3
    nlinarith
  · nlinarith

lemma F_bd (t x : ℝ) (h0 : 0 ≤ t) (h : x - 1 < t) (h' : t ≤ x) :
    |t ^ 3 / 3 + t ^ 2 / 2 + t / 6 - x ^ 3 / 3| ≤ x ^ 2 + x := by
  have := F_upper t x h0 h'
  have := F_lower t x h0 h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, h0.trans h']

lemma S_bd (m : ℕ) : |S m - Z / 3 * (m : ℝ) ^ 3| ≤ K * (m : ℝ) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : |S m - ∑ i ∈ range m, ((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3| ≤
      ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 2 + (m : ℝ) / ((i : ℝ) + 1)) := by
    rw [S_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact F_bd _ _ (by positivity) (t_gt m i) (t_le m i)
  have h2 : ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 2 + (m : ℝ) / ((i : ℝ) + 1)) =
      (m : ℝ) ^ 2 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 2 +
        (m : ℝ) * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      field_simp
  have h3 : ∑ i ∈ range m, ((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3 =
      (m : ℝ) ^ 3 / 3 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      field_simp
  have hP1 := mul_le_mul_of_nonneg_left (P1_le m) hm
  have hP2 := mul_le_mul_of_nonneg_left (P2_le m) (sq_nonneg (m : ℝ))
  have hP3 := mul_le_mul_of_nonneg_left (P3_ge m) (sq_nonneg (m : ℝ))
  have hP3' := P3_le m
  have hZ2 := Z2_nonneg
  rw [h3, h2] at h1
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  rw [K, abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.2 hP3'),
    mul_nonneg (pow_nonneg hm 3) (sub_nonneg.2 hP3'), mul_nonneg hZ2 (sq_nonneg (m : ℝ)),
    sq_nonneg (m : ℝ)]

lemma S_bdN (N m : ℕ) (hm : m ≤ N) : |S m - Z / 3 * (m : ℝ) ^ 3| ≤ K * (N : ℝ) ^ 2 :=
  (S_bd m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm : (m : ℝ) ≤ N) 2) K_nonneg)

lemma S_N_upper (N : ℕ) (hN : 1 ≤ (N : ℝ)) : S N ≤ (Z / 3 + K) * (N : ℝ) ^ 3 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num : 2 ≤ 3)) K_nonneg
  have := (abs_le.1 (S_bd N)).2
  linarith

lemma wsum (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (N : ℕ) (c B : ℝ)
    (hB : ∀ m ≤ N, |S m - c * (m : ℝ) ^ 3| ≤ B) :
    |∑ i ∈ range (N + 1), a i * S (N - i) - c * ∑ i ∈ range (N + 1), a i * ((N - i : ℕ) : ℝ) ^ 3|
      ≤ (∑ i ∈ range (N + 1), a i) * B := by
  have e : ∑ i ∈ range (N + 1), a i * S (N - i) - c * ∑ i ∈ range (N + 1), a i * ((N - i : ℕ) : ℝ) ^ 3
      = ∑ i ∈ range (N + 1), a i * (S (N - i) - c * ((N - i : ℕ) : ℝ) ^ 3) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (ha i)]
  exact mul_le_mul_of_nonneg_left (hB _ (Nat.sub_le N i)) (ha i)

lemma E_close (N : ℕ) : |E N - Z / 3 * Q N| ≤ K * (N : ℝ) ^ 5 := by
  have h := wsum w w_nonneg N (Z / 3) (K * (N : ℝ) ^ 2) (fun m hm => S_bdN N m hm)
  rw [sum_w, ← E_eq] at h
  unfold Q
  exact h.trans_eq (by ring)

lemma DD_main (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    |DD N - Z ^ 2 / 180 * (N : ℝ) ^ 6| ≤
      (K * (Z / 3 + K) + Z / 3 * K + (Z / 3) ^ 2) * (N : ℝ) ^ 5 := by
  have hc : 0 ≤ Z / 3 := by have := Z_pos; positivity
  have h1 : |DD N - Z / 3 * E N| ≤ (∑ i ∈ range (N + 1), s i) * (K * (N : ℝ) ^ 2) :=
    wsum s s_nonneg N (Z / 3) (K * (N : ℝ) ^ 2) (fun m hm => S_bdN N m hm)
  have hS : ∑ i ∈ range (N + 1), s i ≤ (Z / 3 + K) * (N : ℝ) ^ 3 := S_N_upper N hN
  have h4 : (∑ i ∈ range (N + 1), s i) * (K * (N : ℝ) ^ 2) ≤
      (Z / 3 + K) * (N : ℝ) ^ 3 * (K * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hS (mul_nonneg K_nonneg (by positivity))
  have h2 : |Z / 3 * E N - Z / 3 * (Z / 3 * Q N)| ≤ Z / 3 * (K * (N : ℝ) ^ 5) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (E_close N) hc
  have h3 : |Z / 3 * (Z / 3 * Q N) - Z ^ 2 / 180 * (N : ℝ) ^ 6| ≤ (Z / 3) ^ 2 * (N : ℝ) ^ 5 := by
    rw [show Z / 3 * (Z / 3 * Q N) - Z ^ 2 / 180 * (N : ℝ) ^ 6
      = (Z / 3) ^ 2 * (Q N - (N : ℝ) ^ 6 / 20) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Q_close N hN) (by positivity)
  have t1 := abs_sub_le (DD N) (Z / 3 * E N) (Z ^ 2 / 180 * (N : ℝ) ^ 6)
  have t2 := abs_sub_le (Z / 3 * E N) (Z / 3 * (Z / 3 * Q N)) (Z ^ 2 / 180 * (N : ℝ) ^ 6)
  linarith

lemma shift_close (x : ℝ) (hx : 0 ≤ x) : |(x + 1) ^ 6 - x ^ 6| ≤ 6 * (x + 1) ^ 5 := by
  have := pow_le_pow_left₀ hx (show x ≤ x + 1 by linarith) 6
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg (by linarith : (0 : ℝ) ≤ x + 1) 5]

lemma a_cast (k : ℕ) :
    ((OMA.S_oeis_a175705.a k : ℕ) : ℝ) = ∑ i ∈ range (k + 1), s i * s (k + 1 - i) := by
  unfold OMA.S_oeis_a175705.a
  push_cast
  have hI : Ico (0 + 1) (k + 1) = Icc 1 k := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), s_zero, zero_mul, zero_add, hI]
  rfl

lemma psum_eq (n : ℕ) :
    ((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) =
      ∑ i ∈ range (n + 2), s i * S (n + 1 - i) := by
  induction n with
  | zero =>
    simp [sum_range_succ, s_zero, S_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, ih, a_cast, sum_range_succ _ (n + 2),
      show n + 1 + 1 - (n + 2) = 0 by omega, S_zero, mul_zero, add_zero, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega, S_succ]
    ring

lemma isEquivalent_of_bound (u : ℕ → ℝ) (b C : ℝ) (hb : b ≠ 0) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |u n - b * (n : ℝ) ^ 6| ≤ C * ((n : ℝ) + 1) ^ 5) :
    Asymptotics.IsEquivalent atTop u (fun n : ℕ => b * (n : ℝ) ^ 6) := by
  have h1 : (u - fun n : ℕ => b * (n : ℝ) ^ 6) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 5) := by
    refine Asymptotics.IsBigO.of_bound (32 * C) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show (n : ℝ) + 1 ≤ 2 * n by linarith) 5) hC
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 5)]
    linarith [h n]
  exact h1.trans_isLittleO ((Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ)
    (by norm_num : 5 < 6)).comp_tendsto tendsto_natCast_atTop_atTop |>.trans_isBigO
    (Asymptotics.isBigO_self_const_mul hb _ _))

lemma main_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) - Z ^ 2 / 180 * (n : ℝ) ^ 6|
      ≤ C * ((n : ℝ) + 1) ^ 5 := by
  refine ⟨K * (Z / 3 + K) + Z / 3 * K + (Z / 3) ^ 2 + 6 * (Z ^ 2 / 180), ?_, fun n => ?_⟩
  · have := K_nonneg
    have := Z_pos
    positivity
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hP : ((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) = DD (n + 1) := psum_eq n
  have h1 := DD_main (n + 1) hN
  have h2 := shift_close (n : ℝ) (Nat.cast_nonneg n)
  push_cast at h1
  rw [hP]
  have t := abs_sub_le (DD (n + 1)) (Z ^ 2 / 180 * ((n : ℝ) + 1) ^ 6) (Z ^ 2 / 180 * (n : ℝ) ^ 6)
  have h3 : |Z ^ 2 / 180 * ((n : ℝ) + 1) ^ 6 - Z ^ 2 / 180 * (n : ℝ) ^ 6|
      ≤ Z ^ 2 / 180 * (6 * ((n : ℝ) + 1) ^ 5) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end OMA.P_oeis_a175705

theorem OMA.solution : type_of% @OMA.S_oeis_a175705.main := by
  obtain ⟨C, hC0, hC⟩ := OMA.P_oeis_a175705.main_bound
  have h := OMA.P_oeis_a175705.isEquivalent_of_bound _ (OMA.P_oeis_a175705.Z ^ 2 / 180) C
    (by have := OMA.P_oeis_a175705.Z_pos; positivity) hC0 hC
  refine h.congr_right ?_
  filter_upwards with n
  simp only [OMA.P_oeis_a175705.Z]
  ring
