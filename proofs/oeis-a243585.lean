import OMAStatements.S_oeis_a243585

-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a243585

def u (m k : ℕ) : ℚ := (Nat.centralBinom k : ℚ) * ((2 * m + 4).choose (m + 2 - k) : ℚ)

def S (x y : ℚ) : ℚ := y * (18 * x ^ 3 + 82 * x ^ 2 + 122 * x + 60) + y ^ 2 * (-9 * x ^ 3 + 62 * x + 62)
  + y ^ 3 * (-24 * x ^ 2 - 50 * x - 24) + y ^ 4 * (-15 * x - 20)

def P0 (x : ℚ) : ℚ := 2 * (x + 2) * (2 * x + 3) * (3 * x + 1)

def P1 (x : ℚ) : ℚ := -123 * (x + 2) ^ 3 + 328 * (x + 2) ^ 2 - 249 * (x + 2) + 60

def P2 (x : ℚ) : ℚ := 50 * (x + 1) * (2 * x + 1) * (3 * x + 4)

def F (x : ℚ) : ℚ := (2 * x + 4) * (2 * x + 3) * (2 * x + 2) * (2 * x + 1)

def G (x : ℚ) : ℚ := 2 * (x + 2) * (2 * x + 3)

def H (x : ℚ) : ℚ := (2 * x + 2) * (2 * x + 1)

theorem L (N j : ℕ) : N.choose j * (N + 1) * (N + 2) = (N + 2).choose (j + 1) * (j + 1) * (N + 1 - j) := by
  have e1 : (N + 2) * (N + 1).choose j = (N + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (N + 1) j
  have e2 : N.choose j * (N + 1) = (N + 1).choose j * (N + 1 - j) := Nat.choose_mul_succ_eq N j
  calc N.choose j * (N + 1) * (N + 2) = (N + 1).choose j * (N + 1 - j) * (N + 2) := by rw [e2]
    _ = (N + 2) * (N + 1).choose j * (N + 1 - j) := by ring
    _ = (N + 2).choose (j + 1) * (j + 1) * (N + 1 - j) := by rw [e1]

theorem iv (m k : ℕ) (hk : k ≤ m) :
    u m (k + 1) * (((k : ℚ) + 1) * ((m : ℚ) + 3 + k)) =
      u m k * (2 * (2 * (k : ℚ) + 1) * ((m : ℚ) + 2 - k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u
  rw [show k + j + 2 - (k + 1) = j + 1 by omega, show k + j + 2 - k = j + 2 by omega]
  have hc : ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hb0 : (2 * (k + j) + 4).choose (j + 1 + 1) * (j + 1 + 1) =
      (2 * (k + j) + 4).choose (j + 1) * (2 * (k + j) + 4 - (j + 1)) := Nat.choose_succ_right_eq _ _
  rw [show j + 1 + 1 = j + 2 by ring, show 2 * (k + j) + 4 - (j + 1) = 2 * k + j + 3 by omega] at hb0
  have hb : (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) =
      (((2 * (k + j) + 4).choose (j + 1) : ℕ) : ℚ) * (2 * (k : ℚ) + j + 3) := by
    exact_mod_cast hb0
  push_cast
  linear_combination (((2 * (k + j) + 4).choose (j + 1) : ℕ) : ℚ) * (2 * (k : ℚ) + j + 3) * hc
    - 2 * (2 * (k : ℚ) + 1) * ((k.centralBinom : ℕ) : ℚ) * hb

theorem t1 (m k : ℕ) (hk : k ≤ m) :
    (((2 * k).choose k : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1 - k) : ℕ) : ℚ) *
        ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u
  rw [show k + j + 1 - k = j + 1 by omega, show k + j + 2 - k = j + 2 by omega,
    Nat.centralBinom_eq_two_mul_choose]
  have h0 := L (2 * (k + j + 1)) (j + 1)
  rw [show 2 * (k + j + 1) + 2 = 2 * (k + j) + 4 by ring, show j + 1 + 1 = j + 2 by ring,
    show 2 * (k + j + 1) + 1 - (j + 1) = 2 * k + j + 2 by omega] at h0
  have h1 : (((2 * (k + j + 1)).choose (j + 1) : ℕ) : ℚ) * (2 * ((k : ℚ) + j + 1) + 1) *
      (2 * ((k : ℚ) + j) + 4) =
      (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) * (2 * (k : ℚ) + j + 2) := by
    exact_mod_cast h0
  push_cast
  linear_combination (((2 * k).choose k : ℕ) : ℚ) * h1

theorem t0 (m k : ℕ) (hk : k ≤ m) :
    (((2 * k).choose k : ℕ) : ℚ) * (((2 * m).choose (m - k) : ℕ) : ℚ) * F m =
      u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u F
  rw [show k + j - k = j by omega, show k + j + 2 - k = j + 2 by omega,
    Nat.centralBinom_eq_two_mul_choose]
  have h0 := L (2 * (k + j)) j
  rw [show 2 * (k + j) + 1 - j = 2 * k + j + 1 by omega] at h0
  have h0' := L (2 * (k + j) + 2) (j + 1)
  rw [show 2 * (k + j) + 2 + 2 = 2 * (k + j) + 4 by ring, show j + 1 + 1 = j + 2 by ring,
    show 2 * (k + j) + 2 + 1 - (j + 1) = 2 * k + j + 2 by omega] at h0'
  have h1 : (((2 * (k + j)).choose j : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 1) * (2 * ((k : ℚ) + j) + 2) =
      (((2 * (k + j) + 2).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) * (2 * (k : ℚ) + j + 1) := by
    exact_mod_cast h0
  have h2 : (((2 * (k + j) + 2).choose (j + 1) : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 2 + 1) *
      (2 * ((k : ℚ) + j) + 4) =
      (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) * (2 * (k : ℚ) + j + 2) := by
    exact_mod_cast h0'
  push_cast
  linear_combination
    (((2 * k).choose k : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 3) * (2 * ((k : ℚ) + j) + 4) * h1
      + (((2 * k).choose k : ℕ) : ℚ) * ((j : ℚ) + 1) * (2 * (k : ℚ) + j + 1) * h2

theorem s2 (m : ℕ) : (a (m + 2) : ℚ) = ∑ k ∈ Finset.range (m + 3), u m k := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold u
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 2) = 2 * m + 4 by ring]

theorem s1 (m : ℕ) :
    (a (m + 1) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      ∑ k ∈ Finset.range (m + 1), u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k))
        + u m (m + 1) * (2 * (m : ℚ) + 3) := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_range_succ _ (m + 1)]
  have hs : ∑ k ∈ Finset.range (m + 1), (((2 * k).choose k : ℕ) : ℚ) *
        (((2 * (m + 1)).choose (m + 1 - k) : ℕ) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      ∑ k ∈ Finset.range (m + 1), u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)) :=
    Finset.sum_congr rfl (fun k hk => t1 m k (by have := Finset.mem_range.mp hk; omega))
  rw [← Finset.sum_mul] at hs
  have hb : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) *
        (((2 * (m + 1)).choose (m + 1 - (m + 1)) : ℕ) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      u m (m + 1) * (2 * (m : ℚ) + 3) := by
    unfold u
    rw [Nat.sub_self, Nat.choose_zero_right, show m + 2 - (m + 1) = 1 by omega, Nat.choose_one_right,
      Nat.centralBinom_eq_two_mul_choose]
    push_cast
    ring
  linear_combination hs + hb

theorem s0 (m : ℕ) :
    (a m : ℚ) * F m =
      ∑ k ∈ Finset.range (m + 1),
        u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)) := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k hk => t0 m k (by have := Finset.mem_range.mp hk; omega))

theorem tele (m k : ℕ) (hk : k ≤ m) :
    G m * F m * P0 m * u m k + G m * H m * P1 m * (u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)))
      + G m * P2 m * (u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)))
      = F m * (u m (k + 1) * S m ((k + 1 : ℕ) : ℚ) - u m k * S m k) := by
  have hiv := iv m k hk
  apply mul_left_cancel₀ (show ((k : ℚ) + 1) * ((m : ℚ) + 3 + k) ≠ 0 by positivity)
  linear_combination (norm := skip) (-(F m * S m ((k : ℚ) + 1))) * hiv
  push_cast
  unfold S P0 P1 P2 F G H
  ring

theorem tl (m n : ℕ) :
    ∑ k ∈ Finset.range n,
        (u m (k + 1) * S m ((k + 1 : ℕ) : ℚ) - u m k * S m k) =
      u m n * S m n - u m 0 * S m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem hU (m : ℕ) : u m (m + 1) = (Nat.centralBinom (m + 1) : ℚ) * ((2 * m + 4 : ℕ) : ℚ) := by
  unfold u
  rw [show m + 2 - (m + 1) = 1 by omega, Nat.choose_one_right]

theorem hUV (m : ℕ) :
    u m (m + 2) * ((m + 2 : ℕ) : ℚ) =
      2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) := by
  unfold u
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h : (m + 2).centralBinom * (m + 2) = 2 * (2 * (m + 1) + 1) * (m + 1).centralBinom := by
    rw [mul_comm ((m + 2).centralBinom) (m + 2)]
    exact Nat.succ_mul_centralBinom_succ (m + 1)
  exact_mod_cast h

theorem core (m : ℕ) : P0 m * (a (m + 2) : ℚ) + P1 m * (a (m + 1) : ℚ) + P2 m * (a m : ℚ) = 0 := by
  have h2 := s2 m
  rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)] at h2
  have h1 := s1 m
  have h0 := s0 m
  have htel := Finset.sum_congr (s₁ := Finset.range (m + 1)) rfl
    (fun k hk => tele m k (by have := Finset.mem_range.mp hk; omega))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, tl] at htel
  have hU' := hU m
  have hUV' := hUV m
  push_cast at hU' hUV'
  have hmain : ((m : ℚ) + 2) * G m * F m * (P0 m * (a (m + 2) : ℚ) + P1 m * (a (m + 1) : ℚ) + P2 m * (a m : ℚ)) = 0 := by
    linear_combination (norm := skip)
      ((m : ℚ) + 2) * G m * F m * P0 m * h2 + ((m : ℚ) + 2) * G m * H m * P1 m * h1
      + ((m : ℚ) + 2) * G m * P2 m * h0 + ((m : ℚ) + 2) * htel
      + ((m : ℚ) + 2) * (F m * S m ((m + 1 : ℕ) : ℚ) + G m * F m * P0 m + G m * H m * P1 m * (2 * m + 3)) * hU'
      + G m * F m * P0 m * hUV'
    push_cast
    unfold S P0 P1 P2 F G H
    ring
  have hne : ((m : ℚ) + 2) * G m * F m ≠ 0 := by unfold F G; positivity
  exact (mul_eq_zero.mp hmain).resolve_left hne

theorem OMA.solution : type_of% @OMA.S_oeis_a243585.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hc := core m
  unfold P0 P1 P2 at hc
  have key : ∀ z : ℤ, (z : ℚ) = 0 → z = 0 := fun z hz => by exact_mod_cast hz
  apply key
  push_cast
  linear_combination hc
