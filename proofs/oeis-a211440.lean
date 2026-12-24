import OMAStatements.S_oeis_a211440

-- Problem: A211440: Number of ordered triples (w,x,y) with all terms in {-n,...,0,...,n} and 2w+3x+3y=0.
-- Upstream: formal-conjectures statements/oeis-a211440.lean:0 (declaration OMA.S_oeis_a211440.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: 2w + 3x + 3y = 0 forces w = 3k and y = -2k - x, and then the x with -n <= x <= n and
-- -n <= -2k - x <= n form an interval of 2n + 1 - 2|k| integers. Summing over w = 3k in [-n, n]
-- (pairing w with -w) gives a(n) = (2n + 1)(2q + 1) - 2q(q + 1) with q = floor(n/3). The
-- recurrence follows from this closed form by cases on n mod 3, and the generating function by
-- comparing coefficients, with the base cases read off the closed form.

open Finset PowerSeries OMA.S_oeis_a211440 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211440.main := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ → ℤ, ∀ n w, c n w = if w % 3 = 0 then
      (if 0 ≤ w then 2 * (n : ℤ) + 1 - 2 * (w / 3) else 2 * (n : ℤ) + 1 + 2 * (w / 3)) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℤ, ∀ n i, g n i = if ((i : ℤ) + 1) % 3 = 0 then
      2 * (2 * (n : ℤ) + 1) - 4 * (((i : ℤ) + 1) / 3) else 0 := ⟨_, fun _ _ => rfl⟩
  have inner : ∀ (n : ℕ) (w x : ℤ), (∑ y ∈ Icc (-(n : ℤ)) n,
      (if 2 * w + 3 * x + 3 * y = 0 then 1 else 0 : ℕ)) =
      if w % 3 = 0 ∧ -(n : ℤ) ≤ -(2 * (w / 3)) - x ∧ -(2 * (w / 3)) - x ≤ n then 1 else 0 := by
    intro n w x
    split_ifs with h
    · rw [sum_eq_single (-(2 * (w / 3)) - x)]
      · split_ifs <;> omega
      · intro y _ _
        split_ifs <;> omega
      · intro hn
        exact (hn (mem_Icc.mpr ⟨h.2.1, h.2.2⟩)).elim
    · apply sum_eq_zero
      intro y hy
      rw [mem_Icc] at hy
      split_ifs <;> omega

  have pairs : ∀ (n : ℕ) (w : ℤ), -(n : ℤ) ≤ w → w ≤ n →
      ((∑ x ∈ Icc (-(n : ℤ)) n, (if w % 3 = 0 ∧ -(n : ℤ) ≤ -(2 * (w / 3)) - x ∧
        -(2 * (w / 3)) - x ≤ n then 1 else 0 : ℕ) : ℕ) : ℤ) = c n w := by
    intro n w hw1 hw2
    by_cases h3 : w % 3 = 0
    · rw [← card_filter]
      by_cases hs : 0 ≤ w
      · have e : (Icc (-(n : ℤ)) n).filter (fun x => w % 3 = 0 ∧
            -(n : ℤ) ≤ -(2 * (w / 3)) - x ∧ -(2 * (w / 3)) - x ≤ n) =
            Icc (-(n : ℤ)) (n - 2 * (w / 3)) := by
          ext x; simp only [mem_filter, mem_Icc]; omega
        rw [e, Int.card_Icc, Int.toNat_of_nonneg, hc, if_pos h3, if_pos hs]
        · ring
        · omega
      · have e : (Icc (-(n : ℤ)) n).filter (fun x => w % 3 = 0 ∧
            -(n : ℤ) ≤ -(2 * (w / 3)) - x ∧ -(2 * (w / 3)) - x ≤ n) =
            Icc (-(n : ℤ) - 2 * (w / 3)) n := by
          ext x; simp only [mem_filter, mem_Icc]; omega
        rw [e, Int.card_Icc, Int.toNat_of_nonneg, hc, if_pos h3, if_neg hs]
        · ring
        · omega
    · simp [hc, h3]
  have perw : ∀ (n : ℕ) (w : ℤ), -(n : ℤ) ≤ w → w ≤ n →
      ((∑ x ∈ Icc (-(n : ℤ)) n, ∑ y ∈ Icc (-(n : ℤ)) n,
        (if 2 * w + 3 * x + 3 * y = 0 then 1 else 0 : ℕ) : ℕ) : ℤ) = c n w := by
    intro n w hw1 hw2
    rw [sum_congr rfl (fun x _ => inner n w x)]
    exact pairs n w hw1 hw2
  have hA : ∀ n : ℕ, (a n : ℤ) = ∑ w ∈ Icc (-(n : ℤ)) n, c n w := by
    intro n
    unfold a
    rw [card_filter, sum_product, Nat.cast_sum]
    refine sum_congr rfl (fun w hw => ?_)
    rw [sum_product]
    exact perw n w (mem_Icc.mp hw).1 (mem_Icc.mp hw).2
  have ssum : ∀ (f : ℤ → ℤ) (n : ℕ), ∑ w ∈ Icc (-(n : ℤ)) n, f w =
      f 0 + ∑ i ∈ range n, (f ((i : ℤ) + 1) + f (-((i : ℤ) + 1))) := by
    intro f n
    induction n with
    | zero => simp
    | succ k ih =>
      have e : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert ((k : ℤ) + 1) (insert (-((k : ℤ) + 1)) (Icc (-(k : ℤ)) k)) := by
        ext x; simp only [mem_insert, mem_Icc]; push_cast; omega
      have h1 : -((k : ℤ) + 1) ∉ Icc (-(k : ℤ)) k := by simp
      have h2 : (k : ℤ) + 1 ∉ insert (-((k : ℤ) + 1)) (Icc (-(k : ℤ)) k) := by
        simp; omega
      rw [e, sum_insert h2, sum_insert h1, ih, sum_range_succ]
      ring
  have c0 : ∀ n : ℕ, c n 0 = 2 * (n : ℤ) + 1 := fun n => by simp [hc]
  have cpair : ∀ (n i : ℕ), c n ((i : ℤ) + 1) + c n (-((i : ℤ) + 1)) = g n i := by
    intro n i
    rw [hc, hc, hg]
    split_ifs <;> omega
  have rsum : ∀ n N : ℕ, ∑ i ∈ range N, g n i =
      2 * (2 * (n : ℤ) + 1) * ((N / 3 : ℕ) : ℤ) - 2 * ((N / 3 : ℕ) : ℤ) * (((N / 3 : ℕ) : ℤ) + 1) := by
    intro n N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, hg]
      split_ifs
      · have e1 : (N + 1) / 3 = N / 3 + 1 := by omega
        have e2 : ((N : ℤ) + 1) / 3 = ((N / 3 : ℕ) : ℤ) + 1 := by omega
        rw [e1, e2]
        push_cast
        ring
      · have e1 : (N + 1) / 3 = N / 3 := by omega
        rw [e1, add_zero]
  have hB : ∀ n : ℕ, (a n : ℤ) = (2 * (n : ℤ) + 1) * (2 * ((n / 3 : ℕ) : ℤ) + 1)
      - 2 * ((n / 3 : ℕ) : ℤ) * (((n / 3 : ℕ) : ℤ) + 1) := by
    intro n
    rw [hA n, ssum (c n) n, sum_congr rfl (fun i _ => cpair n i), rsum n n, c0 n]
    ring
  have hq : ∀ n : ℕ, (a n : ℚ) = (2 * n + 1) * (2 * ((n / 3 : ℕ) : ℚ) + 1)
      - 2 * ((n / 3 : ℕ) : ℚ) * (((n / 3 : ℕ) : ℚ) + 1) := by
    intro n
    exact_mod_cast hB n
  have hrec : ∀ k : ℕ, (a (k + 7) : ℚ) = (a (k + 6) : ℚ) + 2 * (a (k + 4) : ℚ)
      - 2 * (a (k + 3) : ℚ) - (a (k + 1) : ℚ) + (a k : ℚ) := by
    intro k
    obtain ⟨j, hj | hj | hj⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
    all_goals
      subst hj
      simp (disch := omega) only [hq, Nat.add_assoc, Nat.mul_add_div, Nat.mul_div_cancel_left]
      push_cast
      ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    simp only [Nat.reduceSubDiff]
    exact_mod_cast hrec k
  set A := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have key : A
      - A * X ^ 1
      - C (2:ℚ) *
        (A * X ^ 3)
      + C (2:ℚ) *
        (A * X ^ 4)
      + A * X ^ 6
      - A * X ^ 7 =
      X ^ 0 + X ^ 1 * C (2:ℚ)
      + X ^ 2 * C (2:ℚ)
      + X ^ 3 * C (10:ℚ)
      + X ^ 4 * C (2:ℚ)
      + X ^ 5 * C (2:ℚ)
      + X ^ 6 := by
    ext m
    simp only [hA, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
      coeff_mk, coeff_mul_C, coeff_X_pow]
    rcases Nat.lt_or_ge m 7 with hm | hm
    · interval_cases m <;> norm_num [hq]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ m)
      simp (disch := omega) only [if_pos, if_neg, hrec k, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
      ring
  simp only [map_ofNat] at key
  linear_combination key
