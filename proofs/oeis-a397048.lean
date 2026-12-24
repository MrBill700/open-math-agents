import OMAStatements.S_oeis_a397048
open Finset

-- Problem: A397048: Triangle T(n, k) read by rows: T(n, k) = (Sum_{i=0..k} (-1)^i * binomial(k, i) * (n+i)^n) * (-1)^k / k! for 0 <= k <= n.
-- Upstream: formal-conjectures statements/oeis-a397048.lean:0 (declaration OMA.S_oeis_a397048.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: one Stirling identity r! S(m, r) = sum_i (-1)^(r-i) C(r, i) i^m (from forward differences) is
-- the only place Stirling numbers meet binomials; swapS applies it to any sum sum_j a_j S(e_j, r). T(n, k) k! is
-- a forward difference of (n + x)^n. Conjecture 1: desc_mul_shift; Conjecture 2: Bell sums; Conjecture 3: Gregory-Newton.

namespace A397048Aux

open OMA.S_oeis_a397048

theorem D_succ (g : ℕ → ℚ) (r y : ℕ) :
    (fwdDiff 1)^[r + 1] g y = (fwdDiff 1)^[r] g (y + 1) - (fwdDiff 1)^[r] g y := by
  rw [Function.iterate_succ_apply']
  rfl

theorem DX (g : ℕ → ℚ) (r : ℕ) : (fwdDiff 1)^[r] g 0 =
    ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * g i) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro i _
  have e : g (0 + i • 1) = g i := by simp
  rw [e, zsmul_eq_mul]
  push_cast
  ring

theorem L1 (g : ℕ → ℚ) (r : ℕ) : ∀ y : ℕ,
    (fwdDiff 1)^[r + 1] (fun x : ℕ => (x : ℚ) * g x) y =
      (y : ℚ) * (fwdDiff 1)^[r + 1] g y + ((r : ℚ) + 1) * (fwdDiff 1)^[r] g (y + 1) := by
  induction r with
  | zero =>
    intro y
    rw [D_succ (fun x : ℕ => (x : ℚ) * g x) 0 y, D_succ g 0 y]
    simp only [Function.iterate_zero, id_eq]
    push_cast
    ring
  | succ r ih =>
    intro y
    rw [D_succ (fun x : ℕ => (x : ℚ) * g x) (r + 1) y, ih (y + 1), ih y]
    have h1 := D_succ g r (y + 1)
    have h2 := D_succ g (r + 1) y
    push_cast at h1 h2 ⊢
    linear_combination (-(y : ℚ)) * h2 - ((r : ℚ) + 1) * h1

theorem L1z (g φ : ℕ → ℚ) (hφ : ∀ x, φ x = (x : ℚ) * g x) (r : ℕ) :
    (fwdDiff 1)^[r + 1] φ 0 = ((r : ℚ) + 1) * (fwdDiff 1)^[r] g 1 := by
  have e : φ = fun x : ℕ => (x : ℚ) * g x := funext hφ
  subst e
  have h0 := L1 g r 0
  simp only [Nat.cast_zero, zero_mul, zero_add] at h0
  exact h0

theorem SH (g g' : ℕ → ℚ) (hg : ∀ x, g' x = g (x + 1)) (r : ℕ) :
    (fwdDiff 1)^[r] g' 0 = (fwdDiff 1)^[r] g 1 := by
  have e : g' = fun x => g (x + 1) := funext hg
  subst e
  have h := fwdDiff_iter_comp_add (1 : ℕ) g 1 r 0
  rw [zero_add] at h
  exact h

theorem stir2_explicit (m : ℕ) : ∀ r : ℕ,
    (r.factorial : ℚ) * (m.stirlingSecond r : ℚ) =
      (fwdDiff 1)^[r] (fun x : ℕ => (x : ℚ) ^ m) 0 := by
  induction m with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      have hc : fwdDiff 1 (fun x : ℕ => (x : ℚ) ^ 0) = fun _ => (0 : ℚ) := by
        funext x
        simp [fwdDiff]
      rw [Nat.stirlingSecond_zero_succ, Function.iterate_succ_apply, hc,
        Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℚ)) r]
      simp
  | succ m ih =>
    intro r
    cases r with
    | zero =>
      rw [show (m + 1).stirlingSecond 0 = 0 from rfl]
      simp [pow_succ]
    | succ r =>
      rw [L1z (fun x : ℕ => (x : ℚ) ^ m) (fun x : ℕ => (x : ℚ) ^ (m + 1))
        (fun x => show (x : ℚ) ^ (m + 1) = (x : ℚ) * (x : ℚ) ^ m by ring) r]
      have hs := D_succ (fun x : ℕ => (x : ℚ) ^ m) r 0
      have i1 := ih (r + 1)
      have i0 := ih r
      rw [Nat.factorial_succ] at i1
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast [zero_add] at hs i1 i0 ⊢
      linear_combination ((r : ℚ) + 1) * i1 + ((r : ℚ) + 1) * i0 + ((r : ℚ) + 1) * hs

theorem SX (m r : ℕ) : ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * (i : ℚ) ^ m) =
    (r.factorial : ℚ) * (m.stirlingSecond r : ℚ) := by
  rw [stir2_explicit m r, DX]

theorem swapS (N r : ℕ) (a : ℕ → ℚ) (E : ℕ → ℕ) :
    (r.factorial : ℚ) * ∑ j ∈ range N, a j * ((E j).stirlingSecond r : ℚ) =
      ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * ∑ j ∈ range N, a j * (i : ℚ) ^ (E j)) := by
  have key : ∀ j, (r.factorial : ℚ) * (a j * ((E j).stirlingSecond r : ℚ)) =
      a j * ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * (i : ℚ) ^ (E j)) :=
    fun j => by rw [mul_left_comm, ← SX]
  rw [mul_sum]
  simp only [key, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem addpow (x y : ℚ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℚ) * x ^ j * y ^ (m - j) = (x + y) ^ m := by
  rw [add_pow]; apply sum_congr rfl; intros; ring

theorem addpow1 (x : ℚ) (m : ℕ) : ∑ j ∈ range (m + 1), (m.choose j : ℚ) * x ^ j = (x + 1) ^ m := by
  rw [← addpow x 1 m]; apply sum_congr rfl; intros; simp

theorem s_zero_of_lt : ∀ n k : ℕ, n < k → s n k = 0
  | _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hk => by
    rw [s, s_zero_of_lt n k (by omega), s_zero_of_lt n (k + 1) (by omega)]
    simp

theorem DFsucc (x n : ℕ) :
    ((x.descFactorial (n + 1) : ℕ) : ℚ) = ((x : ℚ) - n) * (x.descFactorial n : ℚ) := by
  rcases Nat.lt_or_ge x n with hx | hx
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hx,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show x < n + 1 by omega)]
    simp
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hx]

theorem stir1_poly (x : ℕ) : ∀ n : ℕ,
    ∑ j ∈ range (n + 1), (s n j : ℚ) * (x : ℚ) ^ j = (x.descFactorial n : ℚ) := by
  intro n
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [sum_range_succ' (fun j => (s (n + 1) j : ℚ) * (x : ℚ) ^ j) (n + 1)]
    have h1 : ∑ j ∈ range (n + 1), (s (n + 1) (j + 1) : ℚ) * (x : ℚ) ^ (j + 1) =
        (x : ℚ) * ∑ j ∈ range (n + 1), (s n j : ℚ) * (x : ℚ) ^ j -
        (n : ℚ) * ∑ j ∈ range (n + 1), (s n (j + 1) : ℚ) * (x : ℚ) ^ (j + 1) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [s]
      push_cast
      ring
    have hB := sum_range_succ' (fun j => (s n j : ℚ) * (x : ℚ) ^ j) (n + 1)
    have hC := sum_range_succ (fun j => (s n j : ℚ) * (x : ℚ) ^ j) (n + 1)
    have hn0 : (n : ℚ) * (s n 0 : ℚ) = 0 := by
      cases n with
      | zero => simp
      | succ n => simp [s]
    have hD := DFsucc x n
    rw [h1, s]
    rw [s_zero_of_lt n (n + 1) (by omega)] at hC
    push_cast at ih hB hC hD hn0 ⊢
    linear_combination ((x : ℚ) - n) * ih + hn0 + (n : ℚ) * hB - (n : ℚ) * hC - hD

theorem desc_mul_shift (n : ℕ) : ∀ (h φ hn : ℕ → ℚ),
    (∀ x, φ x = (x.descFactorial n : ℚ) * h x) → (∀ x, hn x = h (x + n)) → ∀ k : ℕ,
    (fwdDiff 1)^[n + k] φ 0 * (k.factorial : ℚ) =
      (((n + k).factorial : ℕ) : ℚ) * (fwdDiff 1)^[k] hn 0 := by
  induction n with
  | zero =>
    intro h φ hn hφ hhn k
    have e1 : φ = h := funext fun x => by simp [hφ]
    have e2 : hn = h := funext fun x => by simp [hhn]
    rw [e1, e2, Nat.zero_add]
    ring
  | succ n ih =>
    intro h φ hn hφ hhn k
    have hφ2 : ∀ x : ℕ, φ x = (x : ℚ) * ((((x - 1).descFactorial n : ℕ) : ℚ) * h x) := by
      intro x
      rw [hφ x]
      cases x with
      | zero => simp
      | succ y =>
        rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
        push_cast
        ring
    have hg : ∀ x : ℕ, (x.descFactorial n : ℚ) * h (x + 1) =
        (((x + 1 - 1).descFactorial n : ℕ) : ℚ) * h (x + 1) := by
      intro x
      rw [Nat.add_sub_cancel]
    have hi := ih (fun x => h (x + 1)) (fun x : ℕ => (x.descFactorial n : ℚ) * h (x + 1)) hn
      (fun x => rfl) (fun x => (hhn x).trans (congrArg h (Nat.add_assoc x n 1).symm)) k
    rw [show n + 1 + k = n + k + 1 by omega,
      L1z (fun x : ℕ => (((x - 1).descFactorial n : ℕ) : ℚ) * h x) φ hφ2 (n + k),
      ← SH (fun x : ℕ => (((x - 1).descFactorial n : ℕ) : ℚ) * h x)
        (fun x : ℕ => (x.descFactorial n : ℚ) * h (x + 1)) hg (n + k),
      Nat.factorial_succ]
    push_cast at hi ⊢
    linear_combination ((n : ℚ) + k + 1) * hi

theorem T_mul_fact (n k : ℕ) : T n k * (k.factorial : ℚ) =
    ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * ((k.choose i : ℚ) * ((n : ℚ) + i) ^ n) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  unfold T
  rw [div_mul_cancel₀ _ hk, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  rw [show i + d - i = d by omega, pow_add]
  have hsq : ((-1 : ℚ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((((i + d).choose i : ℕ) : ℚ) * ((n : ℚ) + i) ^ n * (-1 : ℚ) ^ d) * hsq

theorem TD (n k : ℕ) : T n k * (k.factorial : ℚ) =
    (fwdDiff 1)^[k] (fun x : ℕ => ((n : ℚ) + x) ^ n) 0 := by
  rw [T_mul_fact, DX]

theorem conj1 (n k : ℕ) (hk : k ≤ n) : T n k = ∑ i ∈ range (n - k + 1),
    (s n (k + i) : ℚ) * ((n + k + i).stirlingSecond (n + k) : ℚ) := by
  have hext : ∑ i ∈ range (n - k + 1),
      (s n (k + i) : ℚ) * ((n + k + i).stirlingSecond (n + k) : ℚ) =
      ∑ j ∈ range (n + 1), (s n j : ℚ) * ((n + j).stirlingSecond (n + k) : ℚ) := by
    rw [show n + 1 = k + (n - k + 1) by omega,
      sum_range_add (fun j => (s n j : ℚ) * ((n + j).stirlingSecond (n + k) : ℚ))
        k (n - k + 1)]
    have hz : ∑ j ∈ range k, (s n j : ℚ) * ((n + j).stirlingSecond (n + k) : ℚ) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjk : j < k := mem_range.mp hj
      simp [Nat.stirlingSecond_eq_zero_of_lt (show n + j < n + k by omega)]
    rw [hz, zero_add]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc]
  rw [hext]
  have hR : ((n + k).factorial : ℚ) * ∑ j ∈ range (n + 1), (s n j : ℚ) * ((n + j).stirlingSecond (n + k) : ℚ) =
      (fwdDiff 1)^[n + k] (fun x : ℕ => (x.descFactorial n : ℚ) * (x : ℚ) ^ n) 0 := by
    have h := swapS (n + 1) (n + k) (fun j => (s n j : ℚ)) (fun j => n + j)
    beta_reduce at h
    rw [h, DX]
    exact sum_congr rfl fun i _ => by
      congr 2
      rw [← stir1_poly i n, sum_mul]
      exact sum_congr rfl fun j _ => by ring
  have hG := desc_mul_shift n (fun x : ℕ => (x : ℚ) ^ n)
    (fun x : ℕ => (x.descFactorial n : ℚ) * (x : ℚ) ^ n)
    (fun x : ℕ => ((n : ℚ) + x) ^ n) (fun x => rfl) (fun x => by push_cast; ring) k
  have hne : ((n + k).factorial : ℚ) * (k.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination ((n + k).factorial : ℚ) * TD n k - hG - (k.factorial : ℚ) * hR

theorem T_stir (n k : ℕ) : T n k = ∑ m ∈ range (n + 1),
    (n.choose m : ℚ) * (n : ℚ) ^ (n - m) * (m.stirlingSecond k : ℚ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have h := swapS (n + 1) k (fun m => (n.choose m : ℚ) * (n : ℚ) ^ (n - m)) (fun m => m)
  beta_reduce at h
  have h2 : ∀ i : ℕ, ∑ m ∈ range (n + 1), (n.choose m : ℚ) * (n : ℚ) ^ (n - m) * (i : ℚ) ^ m =
      ((n : ℚ) + i) ^ n := fun i => by
    rw [add_comm (n : ℚ) (i : ℚ), ← addpow (i : ℚ) (n : ℚ) n]
    apply sum_congr rfl; intros; ring
  simp only [h2] at h
  apply mul_right_cancel₀ hk
  rw [T_mul_fact, mul_comm _ (k.factorial : ℚ), h]

theorem SRq (m r : ℕ) : ((m + 1).stirlingSecond (r + 1) : ℚ) =
    ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (j.stirlingSecond r : ℚ) := by
  have h1 := stir2_explicit (m + 1) (r + 1)
  rw [L1z (fun x : ℕ => (x : ℚ) ^ m) (fun x : ℕ => (x : ℚ) ^ (m + 1))
      (fun x => show (x : ℚ) ^ (m + 1) = (x : ℚ) * (x : ℚ) ^ m by ring) r,
    ← SH (fun x : ℕ => (x : ℚ) ^ m) (fun x : ℕ => ((x : ℚ) + 1) ^ m)
      (fun x => show ((x : ℚ) + 1) ^ m = (((x + 1 : ℕ)) : ℚ) ^ m by simp) r, DX] at h1
  have h2 : (r.factorial : ℚ) * ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (j.stirlingSecond r : ℚ) =
      ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * ((i : ℚ) + 1) ^ m) := by
    have h := swapS (m + 1) r (fun j => (m.choose j : ℚ)) (fun j => j)
    beta_reduce at h
    rw [h]
    apply sum_congr rfl
    intro i _
    rw [addpow1]
  rw [Nat.factorial_succ] at h1
  apply mul_left_cancel₀ (by positivity : ((r : ℚ) + 1) * (r.factorial : ℚ) ≠ 0)
  push_cast at h1 h2
  linear_combination h1 - ((r : ℚ) + 1) * h2

theorem bellS (m : ℕ) : ∀ N : ℕ, m < N → ∑ k ∈ range N, (m.stirlingSecond k : ℚ) = (m.bell : ℚ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rcases m with _ | m
    · simp [sum_range_succ']
    · have hrefl : ∑ i ∈ range (m + 1), (m.choose i : ℚ) * ((m - i).bell : ℚ) =
          ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (j.bell : ℚ) := by
        rw [← sum_range_reflect (fun j => (m.choose j : ℚ) * (j.bell : ℚ)) (m + 1)]
        apply sum_congr rfl
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm him]
      have e : ∀ j ∈ range (m + 1), ∑ r ∈ range M, (m.choose j : ℚ) * (j.stirlingSecond r : ℚ) =
          (m.choose j : ℚ) * (j.bell : ℚ) := fun j hj => by
        have := mem_range.1 hj
        rw [← mul_sum, ih j (by omega) M (by omega)]
      rw [sum_range_succ', show (m + 1).stirlingSecond 0 = 0 from rfl, Nat.cast_zero, add_zero,
        sum_congr rfl (fun r _ => SRq m r), sum_comm, sum_congr rfl e, Nat.bell_succ,
        ← Nat.range_succ_eq_Iic]
      push_cast
      exact hrefl.symm

theorem conj2 (n : ℕ) : ∑ k ∈ range (n + 1), T n k = (a134980 n : ℚ) := by
  rw [sum_congr rfl (fun k _ => T_stir n k), sum_comm]
  unfold a134980
  push_cast
  apply sum_congr rfl
  intro m hm
  rw [← mul_sum, bellS m (n + 1) (mem_range.1 hm)]

theorem conj3 (n k : ℕ) :
    ∑ i ∈ range (k + 1), T n i * (k.factorial : ℚ) / ((k - i).factorial : ℚ) =
      ((n : ℚ) + k) ^ n := by
  have hs : ((n : ℚ) + k) ^ n = ∑ i ∈ range (k + 1), (k.choose i : ℚ) *
      (fwdDiff 1)^[i] (fun x : ℕ => ((n : ℚ) + x) ^ n) 0 := by
    have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun x : ℕ => ((n : ℚ) + x) ^ n) k 0
    simpa using h
  rw [hs]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hfac : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [← TD n i, ← hfac]
  field

end A397048Aux

open OMA.S_oeis_a397048 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397048.main := by
  exact ⟨fun n k hk => A397048Aux.conj1 n k hk, fun n => A397048Aux.conj2 n,
    fun n k _ => A397048Aux.conj3 n k⟩
