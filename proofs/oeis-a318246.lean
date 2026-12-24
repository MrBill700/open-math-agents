import OMAStatements.S_oeis_a318246
-- Credit: @LordMike. Shortened from the proof by @nijv.
open Finset Nat Real
open Filter Topology
open scoped Finset
open OMA.S_oeis_a318246
namespace A318246Proof
private lemma two_mul_sum_Icc_one (k : ℕ) :
    2 * (Icc 1 k).sum id = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [id_eq] at ih ⊢
    linarith
private lemma exists_k {n : ℕ} (hn : 10 ≤ n) : ∃ k, k + 2 = Nat.sqrt (2 * n) := by
  have : 4 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
  exact ⟨Nat.sqrt (2 * n) - 2, by omega⟩
private lemma pow_le_a {m n k : ℕ} (hn : 10 ≤ n) (hk : k + 2 = Nat.sqrt (2 * n)) :
    m ^ (n * k) ≤ a m n := by
  have hk_ge : 2 ≤ k := by
    have : 4 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
    omega
  have hsq_le : (k + 2) * (k + 2) ≤ 2 * n := by
    rw [hk]
    exact Nat.sqrt_le (2 * n)
  have hsum_k : 2 * (Icc 1 k).sum id = k * (k + 1) := two_mul_sum_Icc_one k
  have hsum_le : (Icc 1 k).sum id ≤ n := by nlinarith
  have hsum_ge_k : k ≤ (Icc 1 k).sum id := by nlinarith
  set R := n - (Icc 1 k).sum id
  set s₀ : Finset ℕ := insert (k + R) (Icc 1 (k - 1))
  have hnotmem : k + R ∉ Icc 1 (k - 1) := by
    simp only [mem_Icc]
    omega
  have hsub : s₀ ⊆ Icc 1 n := by
    intro x hx
    simp only [s₀, mem_insert, mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · omega
    · omega
  have hsum_k_split : (Icc 1 k).sum id = (Icc 1 (k - 1)).sum id + k := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
    simp only [id_eq, ← h1]
  have hsum_s0 : s₀.sum id = n := by
    rw [sum_insert hnotmem]
    change k + R + (Icc 1 (k - 1)).sum id = n
    omega
  have hcard_s0 : s₀.card = k := by
    rw [card_insert_of_notMem hnotmem, card_Icc]
    omega
  have hs0_mem : s₀ ∈ (Icc 1 n).powerset.filter (fun s => s.sum id = n) := by
    rw [mem_filter, mem_powerset]
    exact ⟨hsub, hsum_s0⟩
  have hle_a : m ^ (n * s₀.card) ≤ a m n := by
    unfold a
    exact single_le_sum (f := fun s => m ^ (n * s.card)) (fun _ _ => zero_le _) hs0_mem
  rwa [hcard_s0] at hle_a
private lemma card_mul_succ_le_two_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * s.sum id := by
  induction s using induction_on_max with
  | empty => simp
  | insert a t hmax ih =>
    have ha_pos : 1 ≤ a := hs a (mem_insert_self a t)
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hs x (mem_insert_of_mem hx)
    have ha_notmem : a ∉ t := fun h => lt_irrefl a (hmax a h)
    have ht_sub : t ⊆ Icc 1 (a - 1) := by
      intro x hx
      rw [mem_Icc]
      exact ⟨ht_pos x hx, le_sub_one_of_lt (hmax x hx)⟩
    have ht_card : t.card ≤ a - 1 := by
      calc t.card ≤ (Icc 1 (a - 1)).card := card_le_card ht_sub
        _ = a - 1 := by rw [card_Icc]; omega
    have ht_le : t.card + 1 ≤ a := by omega
    rw [card_insert_of_notMem ha_notmem, sum_insert ha_notmem]
    have hih := ih ht_pos
    simp only [id_eq] at hih ⊢
    nlinarith
private lemma a_le {m n : ℕ} (hm : 1 < m) :
    a m n ≤ m ^ (n * (Nat.sqrt (2 * n) + 1)) := by
  have hc : ((Icc 1 n).powerset.filter (fun s => s.sum id = n)).card ≤ m ^ n :=
    (card_filter_le _ _).trans (by
      rw [card_powerset, card_Icc, Nat.add_sub_cancel]
      exact Nat.pow_le_pow_left (by omega) n)
  unfold a
  calc _ ≤ ∑ _s ∈ (Icc 1 n).powerset.filter (fun s => s.sum id = n),
        m ^ (n * Nat.sqrt (2 * n)) := by
        refine sum_le_sum fun s hs => ?_
        rw [mem_filter, mem_powerset] at hs
        have h1 := card_mul_succ_le_two_sum s fun x hx => (mem_Icc.mp (hs.1 hx)).1
        rw [hs.2] at h1
        exact Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr (by nlinarith)))
    _ = _ * m ^ (n * Nat.sqrt (2 * n)) := by rw [sum_const, smul_eq_mul]
    _ ≤ m ^ n * m ^ (n * Nat.sqrt (2 * n)) := Nat.mul_le_mul_right _ hc
    _ = m ^ (n * (Nat.sqrt (2 * n) + 1)) := by rw [← pow_add]; congr 1; ring
private lemma a_pos {m n : ℕ} (hm : 1 < m) (hn : 10 ≤ n) : 0 < a m n := by
  obtain ⟨k, hk⟩ := exists_k hn
  exact lt_of_lt_of_le (pow_pos (by omega : 0 < m) (n * k)) (pow_le_a (m := m) hn hk)
private lemma sqrt_sandwich (n : ℕ) :
    (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) ∧
      Real.sqrt (2 * (n : ℝ)) < (Nat.sqrt (2 * n) : ℝ) + 1 := by
  have h1 : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (2 * n)
  have h2 : 2 * (n : ℝ) < ((Nat.sqrt (2 * n) : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (2 * n) : 2 * n < (Nat.sqrt (2 * n) + 1) ^ 2)
  exact ⟨le_sqrt_of_sq_le h1, (Real.sqrt_lt' (by positivity)).mpr h2⟩
private lemma log_a_lower {m n : ℕ} (hm : 1 < m) (hn : 10 ≤ n) :
    log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) - 3)) ≤ log (a m n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_k hn
  have hkR : (k : ℝ) + 2 = Nat.sqrt (2 * n) := by exact_mod_cast hk
  have hK := (sqrt_sandwich n).2
  have hL : 0 < log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hpos : (0 : ℝ) < ((m ^ (n * k) : ℕ) : ℝ) :=
    by exact_mod_cast pow_pos (by omega : 0 < m) (n * k)
  have h := Real.log_le_log hpos
    (show ((m ^ (n * k) : ℕ) : ℝ) ≤ a m n by exact_mod_cast pow_le_a (m := m) hn hk)
  rw [Nat.cast_pow, Real.log_pow] at h
  push_cast at h
  have h3 : Real.sqrt (2 * (n : ℝ)) - 3 ≤ (k : ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hL.le (Nat.cast_nonneg n))]
private lemma log_a_upper {m n : ℕ} (hm : 1 < m) (hn : 10 ≤ n) :
    log (a m n : ℝ) ≤ log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) + 1)) := by
  have hL : 0 < log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have ha : (0 : ℝ) < a m n := by exact_mod_cast a_pos hm hn
  have h := Real.log_le_log ha
    (show (a m n : ℝ) ≤ ((m ^ (n * (Nat.sqrt (2 * n) + 1)) : ℕ) : ℝ) by
      exact_mod_cast a_le (m := m) (n := n) hm)
  rw [Nat.cast_pow, Real.log_pow] at h
  push_cast at h
  have hK := (sqrt_sandwich n).1
  have hKt : (Nat.sqrt (2 * n) : ℝ) + 1 ≤ Real.sqrt (2 * (n : ℝ)) + 1 := by linarith
  linarith [mul_le_mul_of_nonneg_left hKt (mul_nonneg hL.le (Nat.cast_nonneg n))]
private lemma sqrt_two_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h32, rpow_add hn_pos, rpow_one, ← sqrt_eq_rpow,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring
private lemma tendsto_sqrt_two_nat :
    Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop :=
  (Filter.tendsto_atTop_atTop.mpr fun b => by
    refine ⟨max 0 (b ^ 2), fun x hx => ?_⟩
    exact le_sqrt_of_sq_le (le_trans (le_max_right 0 (b ^ 2)) hx)).comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
private lemma tendsto_one_add_div (c : ℝ) :
    Tendsto (fun n : ℕ => 1 + c / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_sqrt_two_nat)
private lemma main_proof :
    ∀ m : ℕ, 1 < m →
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => log (a m n : ℝ))
        (fun n : ℕ => log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2)) := by
  intro m hm
  have hL : 0 < log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hh_ne : ∀ᶠ n : ℕ in atTop, log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (mul_pos hL (mul_pos hn0 (Real.sqrt_pos.mpr (by linarith)))).ne'
  have hfh : Asymptotics.IsEquivalent atTop (fun n : ℕ => log (a m n : ℝ))
      (fun n : ℕ => log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_add_div (-3))
      (tendsto_one_add_div 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop 10] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hT : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hT' : Real.sqrt (2 * (n : ℝ)) ≠ 0 := hT.ne'
      have hpos : 0 < log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) :=
        mul_pos hL (mul_pos hn0 hT)
      show 1 + (-3) / Real.sqrt (2 * (n : ℝ)) ≤
        log (a m n : ℝ) / (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))))
      rw [le_div_iff₀ hpos]
      have e : (1 + (-3) / Real.sqrt (2 * (n : ℝ))) *
          (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) =
          log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) - 3)) := by
        field_simp <;> ring
      rw [e]
      exact log_a_lower hm hn
    · filter_upwards [eventually_ge_atTop 10] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hT : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hT' : Real.sqrt (2 * (n : ℝ)) ≠ 0 := hT.ne'
      have hpos : 0 < log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) :=
        mul_pos hL (mul_pos hn0 hT)
      show log (a m n : ℝ) / (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))))
        ≤ 1 + 1 / Real.sqrt (2 * (n : ℝ))
      rw [div_le_iff₀ hpos]
      have e : (1 + 1 / Real.sqrt (2 * (n : ℝ))) *
          (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) =
          log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) + 1)) := by
        field_simp <;> ring
      rw [e]
      exact log_a_upper hm hn
  have hgh : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2))
      (fun n : ℕ => log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    refine (tendsto_one_add_div (-1 / 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hT : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hT' : Real.sqrt (2 * (n : ℝ)) ≠ 0 := hT.ne'
    show 1 + (-1 / 2) / Real.sqrt (2 * (n : ℝ)) =
      (log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2)) /
        (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))))
    rw [sqrt_two_mul_rpow_eq (by omega : 1 ≤ n), eq_div_iff (mul_pos hL (mul_pos hn0 hT)).ne']
    field_simp <;> ring
  exact hfh.trans hgh.symm
end A318246Proof
theorem OMA.solution : type_of% @OMA.S_oeis_a318246.main := A318246Proof.main_proof
