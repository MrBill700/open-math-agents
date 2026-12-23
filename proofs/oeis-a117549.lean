import OMAStatements.S_oeis_a117549
open Finset Nat List

-- Problem: A117549: Values of n for which there exist d(1),...,d(n), each in {0,1,...,4} and an r in {1,...,4} such that Sum[d(i)d(i+k),i=1,n-k]=r (mod 5) for all k=0,...,n-1. (Such a sequence is called a very(5,r) sequence. See the link.).
-- Upstream: formal-conjectures statements/oeis-a117549.lean:0 (declaration OMA.S_oeis_a117549.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: with s = 2n - 1, AZ(3A)ZA is b(z) = a(z) + 3a(z-s) + a(z-2s) over the integers. Its correlation
-- at k expands into nine shifted correlations of A, and exactly one window |k - x| < n contains k.

open OMA.S_oeis_a117549 in
theorem OMA.solution : type_of% @OMA.S_oeis_a117549.main := by
  intro r _ A hA
  obtain ⟨hA1, hA2⟩ := hA
  have hlen : (glue A).length = 5 * A.length - 2 := by
    simp only [glue, length_append, length_replicate, length_map]
    omega
  refine ⟨⟨fun x hx => ?_, fun k hk => ?_⟩, hlen⟩
  · simp only [glue, mem_append, mem_replicate, List.mem_map] at hx
    rcases hx with ((((h | h) | ⟨y, hy, rfl⟩) | h) | h) <;> first | exact hA1 _ h | omega
  rw [hlen] at hk
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold corr
  rw [hlen]
  have happ : ∀ (X Y : List ℕ) (i : ℕ),
      (X ++ Y).getD i 0 = if i < X.length then X.getD i 0 else Y.getD (i - X.length) 0 := by
    intro X Y i
    split_ifs with h
    · exact getD_append X Y 0 i h
    · exact getD_append_right X Y 0 i (by omega)
  have hrep : ∀ (c i : ℕ), (replicate c 0).getD i 0 = 0 := by
    intro c i
    rcases lt_or_ge i c with h | h
    · exact getD_replicate 0 h
    · exact getD_eq_default _ _ (by rw [length_replicate]; omega)
  have hmap : ∀ i : ℕ, (A.map fun x => 3 * x % 5).getD i 0 = 3 * A.getD i 0 % 5 :=
    fun i => getD_map (l := A) (d := 0) (n := i) fun x => 3 * x % 5
  have hgl : ∀ i : ℕ, (glue A).getD i 0 = if i < A.length then A.getD i 0
      else if i < 2 * A.length - 1 then 0
      else if i < 3 * A.length - 1 then 3 * A.getD (i - (2 * A.length - 1)) 0 % 5
      else if i < 4 * A.length - 2 then 0 else A.getD (i - (4 * A.length - 2)) 0 := by
    intro i
    simp only [glue, happ, length_append, length_replicate, length_map, hrep, hmap]
    split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | (congr 3; omega)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = A.length := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = 2 * n - 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = k := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ZMod 5,
      ∀ z, a z = if 0 ≤ z then ((A.getD z.toNat 0 : ℕ) : ZMod 5) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ZMod 5, ∀ z, b z = a z + 3 * a (z - s) + a (z - 2 * s) :=
    ⟨_, fun _ => rfl⟩
  have ha0 : ∀ z : ℤ, (z < 0 ∨ n ≤ z) → a z = 0 := by
    intro z hz
    rw [ha]
    split_ifs with h
    · simp only [List.getD_eq_default A 0 (show A.length ≤ z.toNat by omega), Nat.cast_zero]
    · rfl
  have hN : ∀ i : ℕ, a i = ((A.getD i 0 : ℕ) : ZMod 5) := by
    intro i
    simp [ha]
  have haj : ∀ (z : ℤ) (j : ℕ), z = j → a z = ((A.getD j 0 : ℕ) : ZMod 5) := by
    rintro z j rfl
    exact hN j
  have hb0 : ∀ z : ℤ, (z < 0 ∨ 5 * n - 2 ≤ z) → b z = 0 := by
    intro z hz
    rw [hb, ha0 z (by omega), ha0 (z - s) (by omega), ha0 (z - 2 * s) (by omega)]
    ring
  have hG : ∀ i : ℕ, (((glue A).getD i 0 : ℕ) : ZMod 5) = b i := by
    intro i
    rw [hgl i, hb]
    split_ifs with h1 h2 h3 h4
    · rw [haj (i : ℤ) i rfl, ha0 ((i : ℤ) - s) (by omega), ha0 ((i : ℤ) - 2 * s) (by omega)]
      ring
    · rw [ha0 (i : ℤ) (by omega), ha0 ((i : ℤ) - s) (by omega), ha0 ((i : ℤ) - 2 * s) (by omega)]
      simp
    · rw [ha0 (i : ℤ) (by omega), haj ((i : ℤ) - s) (i - (2 * A.length - 1)) (by omega),
        ha0 ((i : ℤ) - 2 * s) (by omega)]
      simp [ZMod.natCast_mod]
    · rw [ha0 (i : ℤ) (by omega), ha0 ((i : ℤ) - s) (by omega), ha0 ((i : ℤ) - 2 * s) (by omega)]
      simp
    · rw [ha0 (i : ℤ) (by omega), ha0 ((i : ℤ) - s) (by omega),
        haj ((i : ℤ) - 2 * s) (i - (4 * A.length - 2)) (by omega)]
      simp
  have hW : ∀ (G : ℤ → ZMod 5) (lo hi p q : ℤ), (∀ z, (z < lo ∨ hi ≤ z) → G z = 0) →
      p ≤ lo → hi ≤ q → ∑ z ∈ Ico p q, G z = ∑ z ∈ Ico lo hi, G z := by
    intro G lo hi p q hG h1 h2
    exact (Finset.sum_subset (Finset.Ico_subset_Ico h1 h2) fun x hx hx' => hG x (by
      simp only [mem_Ico] at hx hx'
      omega)).symm
  have hS : ∀ (G : ℤ → ZMod 5) (c : ℤ), (∀ z, (z < 0 ∨ n ≤ z) → G z = 0) → -4 * n ≤ c →
      c ≤ 4 * n → ∑ z ∈ Ico (-10 * n) (10 * n), G (z + c) = ∑ z ∈ Ico (-10 * n) (10 * n), G z := by
    intro G c hG h1 h2
    rw [Finset.sum_Ico_add', hW G 0 n (-10 * n + c) (10 * n + c) hG (by omega) (by omega),
      hW G 0 n (-10 * n) (10 * n) hG (by omega) (by omega)]
  have hbr0 : ∀ (G : ℤ → ZMod 5) (M : ℕ), ∑ i ∈ range M, G i = ∑ z ∈ Ico 0 (M : ℤ), G z := by
    intro G M
    refine Finset.sum_nbij (fun i : ℕ => (i : ℤ)) (fun i hi => ?_) (fun x _ y _ h => ?_)
      (fun z hz => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_range, mem_Ico] at hi ⊢
      omega
    · simpa using h
    · simp only [Finset.mem_coe, mem_Ico] at hz
      exact ⟨z.toNat, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by
        show (z.toNat : ℤ) = z
        omega⟩
  have hbr : ∀ (G : ℤ → ZMod 5) (M : ℕ), (∀ z, (z < 0 ∨ (M : ℤ) ≤ z) → G z = 0) →
      (M : ℤ) ≤ 10 * n → ∑ i ∈ range M, G i = ∑ z ∈ Ico (-10 * n) (10 * n), G z := by
    intro G M hG hM
    rw [hbr0 G M]
    exact (hW G 0 M (-10 * n) (10 * n) hG (by omega) hM).symm
  obtain ⟨D, hDd⟩ : ∃ D : ℤ → ZMod 5,
      ∀ x, D x = ∑ z ∈ Ico (-10 * n) (10 * n), a z * a (z + x) := ⟨_, fun _ => rfl⟩
  have hT0 : ∀ q x : ℤ, x = q → ∑ z ∈ Ico (-10 * n) (10 * n), a z * a (z + q) = D x := by
    intro q x h
    rw [hDd, h]
  have hT : ∀ p q x : ℤ, -4 * n ≤ p → p ≤ 4 * n → x = q + p →
      ∑ z ∈ Ico (-10 * n) (10 * n), a (z - p) * a (z + q) = D x := by
    intro p q x h1 h2 h3
    rw [hDd, h3]
    have h := hS (fun z => a z * a (z + (q + p))) (-p) (fun z hz => by simp [ha0 z hz])
      (by omega) (by omega)
    beta_reduce at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show z + -p + (q + p) = z + q by ring, sub_eq_add_neg]
  have hsym : ∀ y : ℤ, -4 * n ≤ y → y ≤ 4 * n → D (-y) = D y := by
    intro y h1 h2
    rw [hDd, hDd]
    have h := hS (fun z => a z * a (z + y)) (-y) (fun z hz => by simp [ha0 z hz])
      (by omega) (by omega)
    beta_reduce at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [neg_add_cancel_right, mul_comm]
  have hz0 : ∀ x : ℤ, (n ≤ x ∨ x ≤ -n) → D x = 0 := by
    intro x hx
    rw [hDd]
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases lt_or_ge z 0 with h | h
    · simp [ha0 z (Or.inl h)]
    · rcases lt_or_ge z n with h' | h'
      · simp [ha0 (z + x) (by omega)]
      · simp [ha0 z (Or.inr h')]
  have hpos : ∀ x : ℤ, 0 ≤ x → x < n → D x = if -n < x ∧ x < n then (r : ZMod 5) else 0 := by
    intro x hx hx'
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [if_pos (show -n < (j : ℤ) ∧ (j : ℤ) < n by omega), hDd]
    have hv : ∀ z : ℤ, (z < 0 ∨ ((A.length - j : ℕ) : ℤ) ≤ z) →
        (fun z => a z * a (z + j)) z = 0 := by
      intro z hz
      rcases hz with h | h
      · simp [ha0 z (Or.inl h)]
      · simp [ha0 (z + j) (Or.inr (by omega))]
    have hsum := hbr (fun z => a z * a (z + j)) (A.length - j) hv (by omega)
    beta_reduce at hsum
    rw [← hsum]
    have hc : ∑ i ∈ range (A.length - j), a (i : ℤ) * a ((i : ℤ) + j)
        = ((corr A j : ℕ) : ZMod 5) := by
      unfold corr
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hN i, ← Nat.cast_add, hN]
    rw [hc]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hA2 j (by omega))
  have hDfin : ∀ x : ℤ, D x = if -n < x ∧ x < n then (r : ZMod 5) else 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rcases lt_or_ge x n with h | h
      · exact hpos x hx h
      · rw [hz0 x (Or.inl h), if_neg (show ¬(-n < x ∧ x < n) by omega)]
    · rcases lt_or_ge (-n) x with h | h
      · have e := hsym (-x) (by omega) (by omega)
        rw [neg_neg] at e
        rw [e, hpos (-x) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
      · rw [hz0 x (Or.inr h), if_neg (show ¬(-n < x ∧ x < n) by omega)]
  have hMain : ∑ z ∈ Ico (-10 * n) (10 * n), b z * b (z + K)
      = 11 * D K + 6 * D (K - s) + 6 * D (K + s) + D (K - 2 * s) + D (K + 2 * s) := by
    have e9 : ∀ z : ℤ, b z * b (z + K) = a z * a (z + K) + 3 * (a z * a (z + (K - s)))
        + a z * a (z + (K - 2 * s)) + 3 * (a (z - s) * a (z + K))
        + 9 * (a (z - s) * a (z + (K - s))) + 3 * (a (z - s) * a (z + (K - 2 * s)))
        + a (z - 2 * s) * a (z + K) + 3 * (a (z - 2 * s) * a (z + (K - s)))
        + a (z - 2 * s) * a (z + (K - 2 * s)) := by
      intro z
      simp only [hb, add_sub_assoc]
      ring
    rw [Finset.sum_congr rfl fun z _ => e9 z]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hT0 K K rfl, hT0 (K - s) (K - s) rfl, hT0 (K - 2 * s) (K - 2 * s) rfl,
      hT s K (K + s) (by omega) (by omega) rfl, hT s (K - s) K (by omega) (by omega) (by ring),
      hT s (K - 2 * s) (K - s) (by omega) (by omega) (by ring),
      hT (2 * s) K (K + 2 * s) (by omega) (by omega) (by ring),
      hT (2 * s) (K - s) (K + s) (by omega) (by omega) (by ring),
      hT (2 * s) (K - 2 * s) K (by omega) (by omega) (by ring)]
    ring
  have hsupp : ∀ z : ℤ, (z < 0 ∨ ((5 * A.length - 2 - k : ℕ) : ℤ) ≤ z) →
      (fun z => b z * b (z + K)) z = 0 := by
    intro z hz
    rcases hz with h | h
    · simp [hb0 z (Or.inl h)]
    · simp [hb0 (z + K) (Or.inr (by omega))]
  have h5 : (5 : ZMod 5) = 0 := by decide
  simp only [Nat.cast_sum, Nat.cast_mul, hG, Nat.cast_add, ← hK]
  have hh := hbr (fun z => b z * b (z + K)) (5 * A.length - 2 - k) hsupp (by omega)
  beta_reduce at hh
  rw [hh, hMain]
  simp only [hDfin]
  split_ifs <;> first | omega | ring1 | linear_combination (2 * (r : ZMod 5)) * h5 | linear_combination (r : ZMod 5) * h5
