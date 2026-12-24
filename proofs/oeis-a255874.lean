import OMAStatements.S_oeis_a255874
-- Credit: @LordMike. Shortened from the proof by @ceejcake.
open Finset Nat

/-!
Split the subsets of `{c, ..., M-1}` by their least element. With `V c` (resp. `W c`) the number
of subsets of `{c, ..., M-1}` containing `c` whose largest gap is at most `k` (resp. exactly `k`),
removing the least element gives linear recursions for `V` and `W`, and `T(n, k)` is the sum of
`W c` over `c`. Solving them for `k = 1`, `k = 2` and for `2k > n` gives the three claims.
-/

open OMA.S_oeis_a255874

lemma maxGap_singleton (c : ℕ) : maxGap (insert c ∅) = 0 := by
  simp [maxGap, gaps]

lemma maxGap_insert2 (c d : ℕ) (t : Finset ℕ) (hcd : c < d) (ht : ∀ x ∈ t, d < x) :
    maxGap (insert c (insert d t)) = max (d - c) (maxGap (insert d t)) := by
  unfold maxGap
  rw [sort_insert (· ≤ ·) (by grind) (by grind), sort_insert (· ≤ ·) (by grind) (by grind)]
  rfl

lemma split_min (F : Finset ℕ → ℕ) : ∀ m c M : ℕ, c + m = M →
    ∑ t ∈ (Ico c M).powerset, F t =
      F ∅ + ∑ b ∈ Ico c M, ∑ t ∈ (Ico (b + 1) M).powerset, F (insert b t)
  | 0, c, M, h => by
    subst h
    simp
  | m + 1, c, M, h => by
    rw [← insert_Ico_add_one_left_eq_Ico (by omega : c < M), sum_powerset_insert (by simp),
      sum_insert (by simp), split_min F m (c + 1) M (by omega)]
    ring

lemma mg_bound (M : ℕ) (t : Finset ℕ) : ∀ c : ℕ, (∀ x ∈ t, c < x ∧ x < M) → c < M →
    maxGap (insert c t) + c ≤ M - 1 := by
  induction t using induction_on_min with
  | empty =>
    intro c _ hc
    rw [maxGap_singleton]
    omega
  | insert a s has ih =>
    intro c hx hc
    have hca := hx a (mem_insert_self a s)
    rw [maxGap_insert2 c a s hca.1 has]
    have := ih a (fun x hxs => ⟨has x hxs, (hx x (mem_insert_of_mem hxs)).2⟩) hca.2
    grind

def V (k M c : ℕ) : ℕ :=
  ∑ t ∈ (Ico (c + 1) M).powerset, if maxGap (insert c t) ≤ k then 1 else 0

def W (k M c : ℕ) : ℕ :=
  ∑ t ∈ (Ico (c + 1) M).powerset, if maxGap (insert c t) = k then 1 else 0

lemma V_rec (k M c : ℕ) (hc : c + 1 ≤ M) :
    V k M c = 1 + ∑ d ∈ Ico (c + 1) M, if d - c ≤ k then V k M d else 0 := by
  unfold V
  rw [split_min _ (M - (c + 1)) (c + 1) M (by omega), maxGap_singleton, if_pos (zero_le k)]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Ico] at hd
  split_ifs <;> first | apply sum_congr rfl | apply sum_eq_zero
  all_goals
    intro t ht
    rw [mem_powerset] at ht
    rw [maxGap_insert2 c d t (by omega) fun x hx => (mem_Ico.1 (ht hx)).1]
    grind

lemma W_rec (k M c : ℕ) (hc : c + 1 ≤ M) (hk : 1 ≤ k) :
    W k M c = ∑ d ∈ Ico (c + 1) M,
      if d - c = k then V k M d else if d - c < k then W k M d else 0 := by
  unfold W V
  rw [split_min _ (M - (c + 1)) (c + 1) M (by omega), maxGap_singleton, if_neg (by omega),
    zero_add]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Ico] at hd
  split_ifs <;> first | apply sum_congr rfl | apply sum_eq_zero
  all_goals
    intro t ht
    rw [mem_powerset] at ht
    rw [maxGap_insert2 c d t (by omega) fun x hx => (mem_Ico.1 (ht hx)).1]
    grind

lemma T_eq (n k : ℕ) (hk : 1 ≤ k) :
    T n k = ∑ c ∈ Ico 1 (n + 2), W k (n + 2) c := by
  unfold T W
  rw [card_filter, show Icc 1 (n + 1) = Ico 1 (n + 2) by rfl,
    split_min _ (n + 1) 1 (n + 2) (by omega)]
  rw [if_neg (by simp), zero_add]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro t ht
  rw [mem_powerset] at ht
  by_cases h0 : t = ∅
  · subst h0
    rw [maxGap_singleton, if_neg (by omega), if_neg (by omega)]
  · have hct : c ∉ t := fun h => by
      have := mem_Ico.1 (ht h)
      omega
    have hcard : 1 < (insert c t).card := by
      grind [card_insert_of_notMem, Finset.card_pos, nonempty_iff_ne_empty]
    simp only [hcard, true_and]

lemma V_full (k M c : ℕ) (hc : c < M) (hk : M - 1 - c ≤ k) :
    V k M c = 2 ^ (M - 1 - c) := by
  unfold V
  rw [sum_congr rfl (g := fun _ => 1)]
  · rw [sum_const, card_powerset, card_Ico, smul_eq_mul, mul_one]
    congr 1
    omega
  · intro t ht
    rw [mem_powerset] at ht
    have := mg_bound M t c (fun x hx => by have := mem_Ico.1 (ht hx); omega) hc
    grind

lemma W_zero (k M c : ℕ) (hk : 1 ≤ k) (h : M ≤ c + k) : W k M c = 0 := by
  unfold W
  apply sum_eq_zero
  intro t ht
  rw [mem_powerset] at ht
  rw [if_neg]
  by_cases hcM : c < M
  · have := mg_bound M t c (fun x hx => by have := mem_Ico.1 (ht hx); omega) hcM
    omega
  · obtain rfl : t = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := mem_Ico.1 (ht hx)
      omega
    rw [maxGap_singleton]
    omega

/-! ### The limiting tail -/

lemma W_tail (k M c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hcM : c + k + 1 ≤ M)
    (hM : M ≤ 2 * k + 1) :
    W k M c = 2 ^ (M - 1 - c - k) + ∑ d ∈ Ico (c + 1) M, W k M d := by
  rw [W_rec k M c (by omega) hk]
  have : ∀ d ∈ Ico (c + 1) M,
      (if d - c = k then V k M d else if d - c < k then W k M d else 0) =
        (if d = c + k then 2 ^ (M - 1 - c - k) else 0) + W k M d := by
    intro d hd
    rw [mem_Ico] at hd
    by_cases h1 : d - c = k
    · obtain rfl : d = c + k := by omega
      rw [if_pos h1, if_pos rfl, V_full k M (c + k) (by omega) (by omega),
        W_zero k M (c + k) hk (by omega)]
      congr 1
      omega
    · rw [if_neg h1, if_neg (show ¬ d = c + k by omega), zero_add]
      by_cases h2 : d - c < k
      · rw [if_pos h2]
      · rw [if_neg h2, W_zero k M d hk (by omega)]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq',
    if_pos (mem_Ico.2 ⟨by omega, by omega⟩)]

lemma S_tail (k M : ℕ) (hk : 1 ≤ k) (hM : M ≤ 2 * k + 1) : ∀ m c : ℕ,
    c + k + m + 1 = M → 1 ≤ c → ∑ d ∈ Ico c M, W k M d = (m + 1) * 2 ^ m
  | 0, c, h, hc => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W_tail k M c hk hc (by omega) hM]
    rw [sum_eq_zero fun d hd => W_zero k M d hk (by grind), show M - 1 - c - k = 0 by omega]
    rfl
  | m + 1, c, h, hc => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W_tail k M c hk hc (by omega) hM,
      S_tail k M hk hM m (c + 1) (by omega) (by omega), show M - 1 - c - k = m + 1 by omega]
    ring

lemma tail (j : ℕ) : ∀ n : ℕ, 2 * j + 1 ≤ n → T n (n - j) = a001787 (j + 1) := by
  intro n hn
  rw [T_eq n (n - j) (by omega), S_tail (n - j) (n + 2) (by omega) (by omega) j 1 (by omega) le_rfl]
  simp [a001787]

/-! ### Column 1 -/

lemma V1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → V 1 M c = r + 1
  | 0, c, h => by
    rw [V_rec 1 M c (by omega), show c + 1 = M by omega, Ico_self, sum_empty]
    norm_num
  | r + 1, c, h => by
    rw [V_rec 1 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V1 M r (c + 1) (by omega), sum_eq_zero fun d hd => by grind]
    ring

lemma W1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → W 1 M c = r
  | 0, c, _ => W_zero 1 M c le_rfl (by omega)
  | r + 1, c, h => by
    rw [W_rec 1 M c (by omega) le_rfl, sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V1 M r (c + 1) (by omega), sum_eq_zero fun d hd => by grind,
      add_zero]

lemma S1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M →
    (∑ d ∈ Ico c M, W 1 M d) * 2 = r * (r + 1)
  | 0, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W1 M 0 c (by omega),
      show c + 1 = M by omega, Ico_self, sum_empty]
    norm_num
  | r + 1, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W1 M (r + 1) c h, add_mul,
      S1 M r (c + 1) (by omega)]
    ring

lemma col1 (n : ℕ) (_hn : 1 ≤ n) : T n 1 = a000217 n := by
  have h := S1 (n + 2) n 1 (by omega)
  rw [← T_eq n 1 le_rfl] at h
  unfold a000217
  omega

/-! ### Column 2 -/

lemma fib_sum (m : ℕ) : partialSums fib m + 1 = fib (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold partialSums at ih ⊢
    rw [sum_range_succ]
    have h2 : fib (m + 1 + 2) = fib (m + 1) + fib (m + 2) := fib_add_two
    omega

lemma ps_succ (f : ℕ → ℕ) (m : ℕ) : partialSums f (m + 1) = partialSums f m + f (m + 1) :=
  sum_range_succ _ _

lemma V2 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → V 2 M c = partialSums fib (r + 1)
  | 0, c, h => by
    rw [V_rec 2 M c (by omega), show c + 1 = M by omega, Ico_self, sum_empty]
    rfl
  | 1, c, h => by
    rw [V_rec 2 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V2 M 0 (c + 1) (by omega), show c + 1 + 1 = M by omega, Ico_self,
      sum_empty]
    rfl
  | r + 2, c, h => by
    rw [V_rec 2 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), if_pos (by omega), if_pos (by omega),
      V2 M (r + 1) (c + 1) (by omega), V2 M r (c + 1 + 1) (by omega),
      sum_eq_zero fun d hd => by grind, add_zero]
    have e1 : partialSums fib (r + 2 + 1) =
        partialSums fib (r + 1 + 1) + fib (r + 1 + 2) := ps_succ _ (r + 2)
    have e2 := fib_sum (r + 1)
    omega

lemma W2 (M : ℕ) : ∀ r c : ℕ, c + r + 2 = M →
    W 2 M c = partialSums (partialSums fib) r
  | 0, c, h => by
    rw [W_rec 2 M c (by omega) (by norm_num), sum_eq_sum_Ico_succ_bot (by omega),
      if_neg (by omega), if_pos (by omega), W_zero 2 M (c + 1) (by norm_num) (by omega),
      show c + 1 + 1 = M by omega, Ico_self, sum_empty]
    simp [partialSums]
  | r + 1, c, h => by
    rw [W_rec 2 M c (by omega) (by norm_num), sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), if_neg (by omega), if_pos (by omega),
      if_pos (by omega), W2 M r (c + 1) (by omega), V2 M r (c + 1 + 1) (by omega),
      sum_eq_zero fun d hd => by grind, add_zero, ps_succ (partialSums fib) r]

lemma S2 (M : ℕ) : ∀ r c : ℕ, c + r + 2 = M →
    ∑ d ∈ Ico c M, W 2 M d = a014162 r
  | 0, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      W2 M 0 c (by omega), W_zero 2 M (c + 1) (by norm_num) (by omega),
      show c + 1 + 1 = M by omega, Ico_self, sum_empty]
    simp [a014162, partialSums]
  | r + 1, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W2 M (r + 1) c h, S2 M r (c + 1) (by omega)]
    unfold a014162
    rw [ps_succ (partialSums (partialSums fib)) r]
    ring

lemma col2 (n : ℕ) (_hn : 2 ≤ n) : T n 2 = a014162 (n - 1) := by
  rw [T_eq n 2 (by norm_num), S2 (n + 2) (n - 1) 1 (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a255874.main :=
  ⟨col1, col2, fun j => ⟨2 * j + 1, tail j⟩⟩
