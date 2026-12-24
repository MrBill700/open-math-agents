import OMAStatements.S_oeis_a302180
-- oeis-a302180: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a302180




/-! ### Free walks and the reflection principle -/

/-- The +-1 sequences of length k with sum -u. -/
def bin1 : ℕ → ℤ → ℤ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => bin1 k (u + 1) + bin1 k (u - 1)

lemma bin1_neg : ∀ (k : ℕ) (u : ℤ), bin1 k (-u) = bin1 k u
  | 0, u => by simp [bin1]
  | k + 1, u => by
    rw [bin1, bin1, show -u + 1 = -(u - 1) by ring, show -u - 1 = -(u + 1) by ring, bin1_neg k, bin1_neg k,
      add_comm]

lemma bin1_high : ∀ (k : ℕ) (u : ℤ), (k : ℤ) < u → bin1 k u = 0
  | 0, u, h => by rw [bin1, if_neg (by omega)]
  | k + 1, u, h => by
    rw [bin1, bin1_high k (u + 1) (by omega), bin1_high k (u - 1) (by omega), add_zero]

lemma bin1_odd : ∀ (k : ℕ) (u : ℤ), (k + u) % 2 = 1 → bin1 k u = 0
  | 0, u, h => by rw [bin1, if_neg (by omega)]
  | k + 1, u, h => by
    rw [bin1, bin1_odd k (u + 1) (by omega), bin1_odd k (u - 1) (by omega), add_zero]

lemma bin1_choose : ∀ (k p : ℕ) (u : ℤ), u = k - 2 * p → bin1 k u = k.choose p
  | 0, 0, u, h => by rw [bin1, if_pos (by omega)] <;> simp
  | 0, p + 1, u, h => by rw [bin1, if_neg (by omega), Nat.choose_zero_succ] <;> simp
  | k + 1, 0, u, h => by
    rw [bin1, bin1_high k (u + 1) (by omega), bin1_choose k 0 (u - 1) (by omega)] <;> simp
  | k + 1, p + 1, u, h => by
    rw [bin1, bin1_choose k p (u + 1) (by omega), bin1_choose k (p + 1) (u - 1) (by omega),
      Nat.choose_succ_succ', Nat.cast_add]

/-- Free walks with the four steps ±x, ±y from (h, y) to the origin in k steps. -/
def P (k : ℕ) (h y : ℤ) : ℤ := bin1 k (h + y) * bin1 k (h - y)

lemma P_negx (k : ℕ) (h y : ℤ) : P k (-h) y = P k h y := by
  simp only [P]
  rw [show -h + y = -(h - y) by ring, show -h - y = -(h + y) by ring, bin1_neg, bin1_neg, mul_comm]

lemma P_negy (k : ℕ) (h y : ℤ) : P k h (-y) = P k h y := by
  simp only [P]
  rw [show h + -y = h - y by ring, show h - -y = h + y by ring, mul_comm]

/-! ### Back to the origin: only even lengths of the x, y part -/

/-! ### Back to the origin: only even lengths of the x, y part -/

lemma sum_even (g : ℕ → ℤ) (hg : ∀ i, g (2 * i + 1) = 0) :
    ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), g k = ∑ i ∈ Finset.range N, g (2 * i)
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, sum_even g hg N,
      hg, add_zero, Finset.sum_range_succ]

/-! ### The point after a first step, and the one-way steps as a binomial transform -/

lemma pt_zero {n : ℕ} (w : Fin n → Fin 5) : pt w 0 = 0 := by
  simp [pt]

lemma pt_cons {n : ℕ} (c : Fin 5) (w : Fin n → Fin 5) (t : ℕ) :
    pt (Fin.cons c w : Fin (n + 1) → Fin 5) (t + 1) = step c + pt w t := by
  simp [pt, Fin.sum_univ_succ]

/-- The binomial transform: the +z steps are placed freely among the n steps. -/
def T (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f k

lemma T_succ (n : ℕ) (f : ℕ → ℤ) : T (n + 1) f = T n (fun k => f (k + 1)) + T n f := by
  have h1 : T (n + 1) f = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (k + 1) +
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) + f 0 := by
    rw [T, Finset.sum_range_succ', ← Finset.sum_add_distrib]
    simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.cast_add, Nat.cast_one, one_mul, add_mul]
  have h2 : T n f = ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * f (k + 1) + f 0 := by
    rw [T, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h3 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [h1, h2, h3, T]
  ring

/-! ### The quadrant: reflection in x = -1 and in y = -1 -/

/-- The walks from (h, y) that keep x ≥ 0 and y ≥ 0, by reflection in x = -1 and in y = -1. -/
def QQ (k : ℕ) (h y : ℤ) : ℤ := P k h y - P k (h + 2) y - P k h (y + 2) + P k (h + 2) (y + 2)

lemma QQ_succ (k : ℕ) (h y : ℤ) :
    QQ (k + 1) h y = QQ k (h + 1) y + QQ k (h - 1) y + QQ k h (y + 1) + QQ k h (y - 1) := by
  simp only [QQ, P, bin1]
  ring_nf

lemma QQ_neg_one_x (k : ℕ) (y : ℤ) : QQ k (-1) y = 0 := by
  rw [QQ, show (-1 : ℤ) + 2 = 1 by norm_num, P_negx k 1 y, P_negx k 1 (y + 2)]
  ring

lemma QQ_neg_one_y (k : ℕ) (h : ℤ) : QQ k h (-1) = 0 := by
  rw [QQ, show (-1 : ℤ) + 2 = 1 by norm_num, P_negy k h 1, P_negy k (h + 2) 1]
  ring

/-- The quadrant walks of type aa of length 2i: C(2i, i)^2 - 2 C(2i, i+1)^2 + C(2i, i) C(2i, i+2), which is
Cat(i) Cat(i+1). -/
def q (i : ℕ) : ℤ :=
  ((2 * i).choose i : ℤ) ^ 2 - 2 * ((2 * i).choose (i + 1) : ℤ) ^ 2 +
    ((2 * i).choose i : ℤ) * ((2 * i).choose (i + 1 + 1) : ℤ)

lemma QQ_even (i : ℕ) : QQ (2 * i) 0 0 = q i := by
  have h0 := bin1_choose (2 * i) i 0 (by omega)
  have h2 := bin1_choose (2 * i) (i + 1) (-2) (by omega)
  have h4 := bin1_choose (2 * i) (i + 1 + 1) (-4) (by omega)
  simp only [bin1_neg] at h2 h4
  norm_num [QQ, P, bin1_neg, h0, h2, h4, q] <;> ring

lemma QQ_odd (i : ℕ) : QQ (2 * i + 1) 0 0 = 0 := by
  have h0 := bin1_odd (2 * i + 1) 0 (by omega)
  have h2 := bin1_odd (2 * i + 1) 2 (by omega)
  have h4 := bin1_odd (2 * i + 1) 4 (by omega)
  norm_num [QQ, P, bin1_neg, h0, h2, h4]

/-! ### Walks from any start: the first-step recursion -/

/-- The walks of n steps from the point (h, y, ·) that keep x ≥ 0 and y ≥ 0 and end with x = 0 and y = 0. -/
def cnt (n : ℕ) (h y : ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 5 =>
    (∀ t ≤ n, 0 ≤ h + (pt w t).1 ∧ 0 ≤ y + (pt w t).2.1) ∧ h + (pt w n).1 = 0 ∧ y + (pt w n).2.1 = 0)).card

lemma a_eq_cnt (n : ℕ) : a n = cnt n 0 0 := by
  simp only [a, cnt, zero_add]

lemma cnt_neg (n : ℕ) {h y : ℤ} (hh : h < 0 ∨ y < 0) : cnt n h y = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  have h0 := hw.1 0 (Nat.zero_le _)
  rw [pt_zero] at h0
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at h0
  omega

lemma cond_cons {n : ℕ} (c : Fin 5) (w : Fin n → Fin 5) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((∀ t ≤ n + 1, 0 ≤ h + (pt (Fin.cons c w : Fin (n + 1) → Fin 5) t).1 ∧
        0 ≤ y + (pt (Fin.cons c w : Fin (n + 1) → Fin 5) t).2.1) ∧
      h + (pt (Fin.cons c w : Fin (n + 1) → Fin 5) (n + 1)).1 = 0 ∧
      y + (pt (Fin.cons c w : Fin (n + 1) → Fin 5) (n + 1)).2.1 = 0) ↔
    ((∀ t ≤ n, 0 ≤ (h + (step c).1) + (pt w t).1 ∧ 0 ≤ (y + (step c).2.1) + (pt w t).2.1) ∧
      (h + (step c).1) + (pt w n).1 = 0 ∧ (y + (step c).2.1) + (pt w n).2.1 = 0) := by
  rw [pt_cons]
  simp only [Prod.fst_add, Prod.snd_add, ← add_assoc]
  refine and_congr ⟨fun H t ht => ?_, fun H t ht => ?_⟩ Iff.rfl
  · have := H (t + 1) (by omega)
    simp only [pt_cons, Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    exact this
  · rcases t with _ | t
    · simp only [pt_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
      exact ⟨hh, hy⟩
    · simp only [pt_cons, Prod.fst_add, Prod.snd_add, ← add_assoc]
      exact H t (by omega)

lemma cnt_succ_sum (n : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    cnt (n + 1) h y = ∑ c : Fin 5, cnt n (h + (step c).1) (y + (step c).2.1) := by
  rw [cnt, Finset.card_filter, ← (Fin.consEquiv (fun _ => Fin 5)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [cnt, Finset.card_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  exact if_congr (cond_cons c w h y hh hy) rfl rfl

lemma cnt_succ (n : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    (cnt (n + 1) h y : ℤ) = cnt n (h + 1) y + cnt n (h - 1) y + cnt n h (y + 1) + cnt n h (y - 1) +
      cnt n h y := by
  rw [cnt_succ_sum n h y hh hy, Fin.sum_univ_five]
  simp [step]
  ring_nf

lemma cnt_zero (h y : ℤ) (hh : -1 ≤ h) (hy : -1 ≤ y) : (cnt 0 h y : ℤ) = QQ 0 h y := by
  have hc : cnt 0 h y = if h = 0 ∧ y = 0 then 1 else 0 := by
    rw [cnt, Finset.card_filter, Fintype.sum_unique]
    simp only [nonpos_iff_eq_zero, forall_eq, pt_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
    by_cases h0 : h = 0 <;> by_cases y0 : y = 0 <;> simp [h0, y0]
  rw [hc]
  simp only [QQ, P, bin1]
  split_ifs <;> omega

/-- The count from any start with x, y ≥ -1, as the binomial transform of the reflected free walks. -/
theorem cnt_eq (n : ℕ) : ∀ h y : ℤ, -1 ≤ h → -1 ≤ y → (cnt n h y : ℤ) = T n (fun k => QQ k h y) := by
  induction n with
  | zero =>
    intro h y hh hy
    rw [cnt_zero h y hh hy]
    simp [T]
  | succ n ih =>
    intro h y hh hy
    rcases eq_or_lt_of_le hh with e | hh'
    · rw [← e, cnt_neg _ (Or.inl (by norm_num)), Nat.cast_zero]
      simp [T, QQ_neg_one_x]
    rcases eq_or_lt_of_le hy with e | hy'
    · rw [← e, cnt_neg _ (Or.inr (by norm_num)), Nat.cast_zero]
      simp [T, QQ_neg_one_y]
    have h0 : 0 ≤ h := by omega
    have y0 : 0 ≤ y := by omega
    have hs : T n (fun k => QQ (k + 1) h y) = T n (fun k => QQ k (h + 1) y) + T n (fun k => QQ k (h - 1) y) +
        T n (fun k => QQ k h (y + 1)) + T n (fun k => QQ k h (y - 1)) := by
      simp only [T, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [QQ_succ]; ring)
    rw [cnt_succ n h y h0 y0, ih (h + 1) y (by omega) hy, ih (h - 1) y (by omega) hy, ih h (y + 1) hh (by omega),
      ih h (y - 1) hh (by omega), ih h y hh hy, T_succ, hs]

/-! ### The sum and its telescoping certificate -/

/-- The summand: the walks with 2i steps on the x and y axes, placed among n steps, the others +z. -/
def F (n i : ℕ) : ℤ := (n.choose (2 * i) : ℤ) * q i

/-- The count of the entry as a sum over the first N values of i, when n < 2N. -/
theorem a_eq (n N : ℕ) (hN : n < 2 * N) : (a n : ℤ) = ∑ i ∈ Finset.range N, F n i := by
  rw [a_eq_cnt, cnt_eq n 0 0 (by norm_num) (by norm_num), T]
  have hz : ∀ k ∈ Finset.range (2 * N), k ∉ Finset.range (n + 1) → (n.choose k : ℤ) * QQ k 0 0 = 0 := by
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega)) hz,
    sum_even (fun k => (n.choose k : ℤ) * QQ k 0 0) (fun i => by simp [QQ_odd]) N]
  exact Finset.sum_congr rfl (fun i _ => by rw [QQ_even, F])

theorem a_eqQ (n N : ℕ) (hN : n < 2 * N) : (a n : ℚ) = ∑ i ∈ Finset.range N, (F n i : ℚ) := by
  exact_mod_cast a_eq n N hN

/-- Binomial identity: C(n, k+1) (k+1) = C(n, k) (n-k), over the integers. -/
lemma ch (n k : ℕ) : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k) := by
  rcases le_or_gt k n with h | h
  · have e := Nat.choose_succ_right_eq n k
    zify [h] at e
    linear_combination e
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]
    simp

lemma q_mul (i : ℕ) : q i * (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 2 * (2 * i + 1) * ((2 * i).choose i : ℤ) ^ 2 := by
  have hc1 := ch (2 * i) i
  have hc2 := ch (2 * i) (i + 1)
  push_cast at hc1 hc2
  simp only [q]
  linear_combination (-2 * ((i : ℤ) + 2) * (((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) + 1) +
      ((2 * i).choose i : ℤ) * i) + ((2 * i).choose i : ℤ) * ((i : ℤ) - 1) * ((i : ℤ) + 1)) * hc1 +
    ((2 * i).choose i : ℤ) * ((i : ℤ) + 1) ^ 2 * hc2

lemma q_succ (i : ℕ) : q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) = 4 * (2 * i + 1) * (2 * i + 3) * q i := by
  have h1 := q_mul (i + 1)
  have h0 := q_mul i
  have hb := Nat.succ_mul_centralBinom_succ i
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hb
  have hb' := congrArg (Nat.cast : ℕ → ℤ) hb
  push_cast at h1 hb'
  have key : (q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) - 4 * (2 * i + 1) * (2 * i + 3) * q i) *
      (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 0 := by
    linear_combination ((i : ℤ) + 1) ^ 2 * h1 - 4 * (2 * (i : ℤ) + 1) * (2 * i + 3) * h0 +
      2 * (2 * (i : ℤ) + 3) * (((i : ℤ) + 1) * ((2 * (i + 1)).choose (i + 1) : ℤ) + 2 * (2 * i + 1) *
        ((2 * i).choose i : ℤ)) * hb'
  have hne : ((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2) ≠ 0 := by positivity
  linear_combination (mul_eq_zero.1 key).resolve_right hne

lemma F_succ_n (n i : ℕ) : F n i * ((n : ℤ) + 1) = F (n + 1) i * ((n : ℤ) + 1 - 2 * i) := by
  simp only [F]
  by_cases h : 2 * i ≤ n + 1
  · have hc := Nat.choose_mul_succ_eq n (2 * i)
    zify [h] at hc
    linear_combination (q i) * hc
  · rw [Nat.choose_eq_zero_of_lt (show n < 2 * i by omega), Nat.choose_eq_zero_of_lt (show n + 1 < 2 * i by omega)]
    simp

lemma F_succ_i (n i : ℕ) : F n (i + 1) * ((2 * (i : ℤ) + 2) * (((i : ℤ) + 2) * ((i : ℤ) + 3))) =
    4 * F n i * (((n : ℤ) - 2 * i) * ((n : ℤ) - 2 * i - 1) * (2 * i + 3)) := by
  simp only [F]
  have e1' := ch n (2 * i)
  have e2' := ch n (2 * i + 1)
  push_cast at e1' e2'
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
  linear_combination q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) * e2' +
    (n.choose (2 * i + 1) : ℤ) * ((n : ℤ) - 2 * i - 1) * q_succ i +
    4 * ((n : ℤ) - 2 * i - 1) * (2 * i + 3) * q i * e1'

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ := -8 * k * ((k : ℚ) + 1) * ((k : ℚ) + 2) / ((m : ℚ) + 3) * F (m + 3) k

/-- The certificate identity, term by term, for every k. -/
lemma cert (m k : ℕ) :
    15 * ((m : ℚ) + 2) * ((m : ℚ) + 1) * F m k + -13 * ((m : ℚ) + 2) * ((m : ℚ) + 4) * F (m + 1) k +
      3 * (-((m : ℚ) + 3) ^ 2 - 3 * ((m : ℚ) + 3) - 1) * F (m + 2) k +
      ((m : ℚ) + 7) * ((m : ℚ) + 5) * F (m + 3) k = G m (k + 1) - G m k := by
  have e2 := F_succ_n (m + 2) k
  have e1 := F_succ_n (m + 1) k
  have e0 := F_succ_n m k
  have ey := F_succ_i (m + 3) k
  rw [show m + 2 + 1 = m + 3 from rfl] at e2
  rw [show m + 1 + 1 = m + 2 from rfl] at e1
  have q2 : (F (m + 2) k : ℚ) = F (m + 3) k * ((m : ℚ) + 3 - 2 * k) / ((m : ℚ) + 3) :=
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast e2)
  have q1 : (F (m + 1) k : ℚ) = F (m + 2) k * ((m : ℚ) + 2 - 2 * k) / ((m : ℚ) + 2) :=
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast e1)
  have q0 : (F m k : ℚ) = F (m + 1) k * ((m : ℚ) + 1 - 2 * k) / ((m : ℚ) + 1) :=
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast e0)
  have qy : (F (m + 3) (k + 1) : ℚ) =
      4 * F (m + 3) k * (((m : ℚ) + 3 - 2 * k) * ((m : ℚ) + 3 - 2 * k - 1) * (2 * k + 3)) /
        ((2 * (k : ℚ) + 2) * (((k : ℚ) + 2) * ((k : ℚ) + 3))) :=
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast ey)
  simp only [G]
  rw [q0, q1, q2, qy]
  push_cast
  field_simp
  ring

/-- The recurrence of the sum, at n = m + 3. -/
theorem rec_S (m : ℕ) :
    15 * ((m : ℚ) + 2) * ((m : ℚ) + 1) * (∑ i ∈ Finset.range (m + 4), (F m i : ℚ)) +
      -13 * ((m : ℚ) + 2) * ((m : ℚ) + 4) * (∑ i ∈ Finset.range (m + 4), (F (m + 1) i : ℚ)) +
      3 * (-((m : ℚ) + 3) ^ 2 - 3 * ((m : ℚ) + 3) - 1) * (∑ i ∈ Finset.range (m + 4), (F (m + 2) i : ℚ)) +
      ((m : ℚ) + 7) * ((m : ℚ) + 5) * (∑ i ∈ Finset.range (m + 4), (F (m + 3) i : ℚ)) = 0 := by
  have g0 : G m 0 = 0 := by simp [G]
  have g1 : G m (m + 4) = 0 := by
    rw [G, F, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => cert m k), Finset.sum_range_sub (G m), g0, g1, sub_zero]

/-! ### The recurrence -/

/-- Mathar's recurrence, for every n ≥ 3. -/
theorem conjecture :
    ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 4) * ((n : ℤ) + 2) * (a n : ℤ) + 3 * (-(n : ℤ) ^ 2 - 3 * (n : ℤ) - 1) * (a (n - 1) : ℤ) -
      13 * ((n : ℤ) - 1) * ((n : ℤ) + 1) * (a (n - 2) : ℤ) +
      15 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (a (n - 3) : ℤ) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
  refine (Int.cast_eq_zero (α := ℚ)).1 ?_
  push_cast
  rw [a_eqQ (m + 3) (m + 4) (by omega), a_eqQ (m + 2) (m + 4) (by omega),
    a_eqQ (m + 1) (m + 4) (by omega), a_eqQ m (m + 4) (by omega)]
  linear_combination rec_S m

end OMA.S_oeis_a302180

theorem OMA.solution : type_of% @OMA.S_oeis_a302180.main :=
  OMA.S_oeis_a302180.conjecture
