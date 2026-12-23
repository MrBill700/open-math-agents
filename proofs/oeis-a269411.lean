import OMAStatements.S_oeis_a269411

open PowerSeries

-- Problem: A269411: Number of length-5 0..n arrays with no repeated value greater than or equal to the previous repeated value.
-- Upstream: formal-conjectures statements/oeis-a269411.lean:0 (declaration OMA.S_oeis_a269411.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: sum out the entries one at a time, in the order x5, x4, x1, x3, x2. For fixed
-- x1..x4 the condition on x5 only matters at x5 = x4, so the count E over x5 is (n+1) or n or 0.
-- Summing E over x4 gives D = n^2 + 2n (x1 /= x2 /= x3), n^2 + n + x2 - 1 (x1 = x2 > x3),
-- n^2 + x2 (x1 = x2 < x3), n^2 + x3 (x1 /= x2 = x3), 0 (x1 = x2 = x3). Summing over x1 and
-- then x3 gives K(x2) = n^4 + 4n^3 + (3n - 1) x2, and the sum over x2 gives
-- 2a(n) + n = 2n^5 + 10n^4 + 11n^3 + 2n^2. The recurrence is the vanishing sixth difference of
-- this quintic, and the g.f. follows by comparing coefficients.


set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a269411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269411.main := by
  -- sums over range (n + 1) of constants and of simple indicators
  have Lc : ∀ n c : ℕ, ∑ _x ∈ Finset.range (n + 1), c = (n + 1) * c := by simp
  have Leq : ∀ n e c : ℕ, e ≤ n →
      ∑ x ∈ Finset.range (n + 1), (if x = e then c else 0) = c := by
    intro n e c he
    simp [Nat.lt_succ_of_le he]
  have Llt : ∀ n t c : ℕ, t ≤ n + 1 →
      ∑ x ∈ Finset.range (n + 1), (if x < t then c else 0) = t * c := by
    intro n t c ht
    rw [← Finset.sum_filter]
    have e : (Finset.range (n + 1)).filter (fun x => x < t) = Finset.range t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- summing a pointwise identity with indicators at one point e and below one bound t
  have G : ∀ (n : ℕ) (g : ℕ → ℕ) (e t c d A B C : ℕ), e ≤ n → t ≤ n + 1 →
      (∀ x, x ≤ n → g x + (if x = e then c else 0) + (if x < t then d else 0) =
        A + (if x < t then B else 0) + (if x = e then C else 0)) →
      ∑ x ∈ Finset.range (n + 1), g x + c + t * d = (n + 1) * A + t * B + C := by
    intro n g e t c d A B C he ht h
    have h1 := Finset.sum_congr rfl (fun x (hx : x ∈ Finset.range (n + 1)) =>
      h x (by rw [Finset.mem_range] at hx; omega))
    simp only [Finset.sum_add_distrib] at h1
    linarith [Leq n e c he, Leq n e C he, Llt n t d ht, Llt n t B ht, Lc n A]
  -- the count over x5
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, ∀ n x1 x2 x3 x4, E n x1 x2 x3 x4 =
      ∑ x5 ∈ Finset.range (n + 1), (if ok x1 x2 x3 x4 x5 then 1 else 0) :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  have hEv : ∀ (n x1 x2 x3 x4 p q : ℕ), x4 ≤ n →
      (∀ x5, x5 ≠ x4 → (if ok x1 x2 x3 x4 x5 then 1 else 0) = q) →
      (if ok x1 x2 x3 x4 x4 then 1 else 0) + p = q →
      E n x1 x2 x3 x4 + p = (n + 1) * q := by
    intro n x1 x2 x3 x4 p q hx4 h1 h2
    rw [hE]
    linarith [G n (fun x5 => if ok x1 x2 x3 x4 x5 then 1 else 0) x4 0 p 0 q 0 0 hx4 (by omega)
      (fun x5 _ => by
        by_cases h : x5 = x4
        · subst h; split_ifs at h2 ⊢ <;> omega
        · have := h1 x5 h; split_ifs at this ⊢ <;> omega)]
  -- the count over x4 and x5, by the pattern of x1, x2, x3
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ n x2 x3 x1, D n x2 x3 x1 =
      ∑ x4 ∈ Finset.range (n + 1), E n x1 x2 x3 x4 := ⟨_, fun _ _ _ _ => rfl⟩
  have DA : ∀ n x2 x3 x1, x1 ≠ x2 → x2 ≠ x3 → x3 ≤ n → D n x2 x3 x1 = n * n + 2 * n := by
    intro n x2 x3 x1 h12 h23 hx3
    rw [hD]
    linarith [G n (E n x1 x2 x3) x3 0 1 0 (n + 1) 0 0 hx3 (by omega) (fun x4 hx4 => by
      by_cases h : x4 = x3
      · have := hEv n x1 x2 x3 x4 1 1 hx4 (by intros; grind) (by grind)
        grind
      · have := hEv n x1 x2 x3 x4 0 1 hx4 (by intros; grind) (by grind)
        grind)]
  have DB1 : ∀ n x2 x3 x1, x1 = x2 → x3 < x2 → x2 ≤ n →
      D n x2 x3 x1 + 1 = (n + 1) * n + x2 := by
    intro n x2 x3 x1 h12 h32 hx2
    rw [hD]
    linarith [G n (E n x1 x2 x3) x3 x2 1 0 n 1 0 (by omega) (by omega) (fun x4 hx4 => by
      by_cases h : x4 = x3 ∨ x2 ≤ x4
      · have := hEv n x1 x2 x3 x4 1 1 hx4 (by intros; grind) (by grind)
        grind
      · have := hEv n x1 x2 x3 x4 0 1 hx4 (by intros; grind) (by grind)
        grind)]
  have DB2 : ∀ n x2 x3 x1, x1 = x2 → x2 < x3 → x3 ≤ n → D n x2 x3 x1 = n * n + x2 := by
    intro n x2 x3 x1 h12 h23 hx3
    rw [hD]
    linarith [G n (E n x1 x2 x3) x3 x2 n 0 n 1 0 hx3 (by omega) (fun x4 hx4 => by
      by_cases h : x4 = x3
      · have := hEv n x1 x2 x3 x4 0 0 hx4 (by intros; grind) (by grind)
        grind
      · by_cases h' : x4 < x2
        · have := hEv n x1 x2 x3 x4 0 1 hx4 (by intros; grind) (by grind)
          split_ifs
          omega
        · have := hEv n x1 x2 x3 x4 1 1 hx4 (by intros; grind) (by grind)
          split_ifs
          omega)]
  have DC : ∀ n x2 x3 x1, x1 ≠ x2 → x2 = x3 → x3 ≤ n → D n x2 x3 x1 = n * n + x3 := by
    intro n x2 x3 x1 h12 h23 hx3
    rw [hD]
    linarith [G n (E n x1 x2 x3) x3 x3 n 0 n 1 0 hx3 (by omega) (fun x4 hx4 => by
      by_cases h : x4 = x3
      · have := hEv n x1 x2 x3 x4 0 0 hx4 (by intros; grind) (by grind)
        grind
      · by_cases h' : x4 < x3
        · have := hEv n x1 x2 x3 x4 0 1 hx4 (by intros; grind) (by grind)
          split_ifs
          omega
        · have := hEv n x1 x2 x3 x4 1 1 hx4 (by intros; grind) (by grind)
          split_ifs
          omega)]
  have DD : ∀ n x2 x3 x1, x1 = x2 → x2 = x3 → D n x2 x3 x1 = 0 := by
    intro n x2 x3 x1 h12 h23
    rw [hD]
    exact Finset.sum_eq_zero fun x4 hx4 => by
      have := hEv n x1 x2 x3 x4 0 0 (by rw [Finset.mem_range] at hx4; omega)
        (by intros; grind) (by grind)
      omega
  -- the sum over x1
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℕ → ℕ → ℕ, ∀ n x2 x3, H n x2 x3 =
      ∑ x1 ∈ Finset.range (n + 1), D n x2 x3 x1 := ⟨_, fun _ _ _ => rfl⟩
  have HE : ∀ n x2 x3, x2 = x3 → x3 ≤ n → H n x2 x3 = n * (n * n + x3) := by
    intro n x2 x3 h23 hx3
    rw [hH]
    linarith [G n (D n x2 x3) x2 0 (n * n + x3) 0 (n * n + x3) 0 0 (by omega) (by omega)
      (fun x1 hx1 => by
        by_cases h : x1 = x2
        · have := DD n x2 x3 x1 h h23
          grind
        · have := DC n x2 x3 x1 h h23 hx3
          grind)]
  have HL : ∀ n x2 x3, x3 < x2 → x2 ≤ n → H n x2 x3 + 1 = n ^ 3 + 3 * n ^ 2 + n + x2 := by
    intro n x2 x3 h32 hx2
    rw [hH]
    linarith [G n (D n x2 x3) x2 0 (n * n + 2 * n + 1) 0 (n * n + 2 * n) 0
      ((n + 1) * n + x2) (by omega) (by omega) (fun x1 hx1 => by
        by_cases h : x1 = x2
        · have := DB1 n x2 x3 x1 h h32 hx2
          grind
        · have := DA n x2 x3 x1 h (by omega) (by omega)
          grind)]
  have HG : ∀ n x2 x3, x2 < x3 → x3 ≤ n → H n x2 x3 = n ^ 3 + 3 * n ^ 2 + x2 := by
    intro n x2 x3 h23 hx3
    rw [hH]
    linarith [G n (D n x2 x3) x2 0 (n * n + 2 * n) 0 (n * n + 2 * n) 0 (n * n + x2)
      (by omega) (by omega) (fun x1 hx1 => by
        by_cases h : x1 = x2
        · have := DB2 n x2 x3 x1 h h23 hx3
          grind
        · have := DA n x2 x3 x1 h (by omega) hx3
          grind)]
  -- the sum over x3
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ → ℕ, ∀ n x2, K n x2 =
      ∑ x3 ∈ Finset.range (n + 1), H n x2 x3 := ⟨_, fun _ _ => rfl⟩
  have KK : ∀ n x2, x2 ≤ n → K n x2 + x2 = n ^ 4 + 4 * n ^ 3 + 3 * n * x2 := by
    intro n x2 hx2
    rw [hK]
    linarith [G n (H n x2) x2 x2 (3 * n ^ 2 + x2) 1 (n ^ 3 + 3 * n ^ 2 + x2) n (n * x2)
      hx2 (by omega) (fun x3 hx3 => by
        rcases Nat.lt_trichotomy x3 x2 with h | h | h
        · have := HL n x2 x3 h hx2
          grind
        · have h' : H n x2 x3 = n * (n * n + x2) := by
            rw [HE n x2 x3 h.symm hx3, h]
          have hlt : ¬ x3 < x2 := by omega
          rw [if_pos h, if_pos h, if_neg hlt, if_neg hlt]
          linarith
        · have := HG n x2 x3 h hx3
          grind)]
  -- a(n) as the iterated sum
  have hsum : ∀ n, a n = ∑ x2 ∈ Finset.range (n + 1), K n x2 := by
    intro n
    have e1 : a n = ∑ x1 ∈ Finset.range (n + 1), ∑ x2 ∈ Finset.range (n + 1),
        ∑ x3 ∈ Finset.range (n + 1), D n x2 x3 x1 := by
      unfold a
      rw [Finset.card_filter]
      simp only [Finset.sum_product, hD, hE]
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x2 _ => ?_)
    rw [hK, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x3 _ => (hH n x2 x3).symm)
  -- the closed form
  have hcf : ∀ n, 2 * a n + n = 2 * n ^ 5 + 10 * n ^ 4 + 11 * n ^ 3 + 2 * n ^ 2 := by
    intro n
    have h1 := Finset.sum_congr rfl (fun x2 (hx2 : x2 ∈ Finset.range (n + 1)) =>
      KK n x2 (by rw [Finset.mem_range] at hx2; omega))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Lc n] at h1
    have h2 := Finset.sum_range_id_mul_two (n + 1)
    rw [Nat.add_sub_cancel] at h2
    have h3 : (∑ i ∈ Finset.range (n + 1), i) * 2 * (3 * n) = (n + 1) * n * (3 * n) := by
      rw [h2]
    linarith [hsum n]
  have q : ∀ n : ℕ, (a n : ℚ) = (2 * n ^ 5 + 10 * n ^ 4 + 11 * n ^ 3 + 2 * n ^ 2 - n) / 2 := by
    intro n
    have h' : (2 * a n + n : ℚ) = 2 * n ^ 5 + 10 * n ^ 4 + 11 * n ^ 3 + 2 * n ^ 2 := by
      exact_mod_cast hcf n
    linarith
  have key : ∀ j : ℕ, (a (j + 6) : ℚ) =
      6 * a (j + 5) - 15 * a (j + 4) + 20 * a (j + 3) - 15 * a (j + 2) + 6 * a (j + 1) - a j := by
    intro j
    simp only [q]
    push_cast
    ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    show (a (k + 7) : ℤ) = 6 * a (k + 6) - 15 * a (k + 5) + 20 * a (k + 4) - 15 * a (k + 3) +
      6 * a (k + 2) - a (k + 1)
    exact_mod_cast key (k + 1)
  · have e : mk (fun n => (a n : ℚ)) * (1 - X) ^ 6 =
        mk (fun n => (a n : ℚ)) - C (6 : ℚ) * (mk (fun n => (a n : ℚ)) * X) +
          C (15 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 2) -
          C (20 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 3) +
          C (15 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 4) -
          C (6 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 5) +
          mk (fun n => (a n : ℚ)) * X ^ 6 := by
      simp only [map_ofNat]; ring
    have e2 : (3 * X * (4 + 29 * X + 10 * X ^ 2 - 3 * X ^ 3) : PowerSeries ℚ) =
        C (12 : ℚ) * X ^ 1 + C (87 : ℚ) * X ^ 2 + C (30 : ℚ) * X ^ 3 - C (9 : ℚ) * X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge m 6 with hm | hm
    · interval_cases m <;> norm_num [q]
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
      simp only [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega,
        show j + 6 - 3 = j + 3 by omega, show j + 6 - 4 = j + 2 by omega,
        show j + 6 - 5 = j + 1 by omega, show j + 6 - 6 = j by omega]
      norm_num
      linarith [key j]
