import OMAStatements.S_oeis_a355401

-- Problem: A355401 (Werner Schulte's two conjectures on the triangle T(q; n, k)).
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Idea. Write x_0 = 0, x_j = q^(j-1). Then M(n, k) = h_{n-k}(x_0..x_k) (complete homogeneous),
-- the inverse is I(n, k) = (-1)^(n-k) e_{n-k}(x_0..x_{n-1}), and the e/h convolution telescopes:
-- T(n, k) = h_{n-k}(x_{n-k}, .., x_{n-1}) = q^((n-k-1)(n-k)) M(n, k).

namespace OMA.P355401
open OMA.S_oeis_a355401 Finset

def xq (q : ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else q ^ (j - 1)

variable (q : ℤ)

lemma xq_succ (j : ℕ) : xq q (j + 1) = q ^ j := by simp [xq]

def Jg (q : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => -(xq q m * Jg q m 0)
  | m + 1, i + 1 => Jg q m i - xq q m * Jg q m (i + 1)

def Hg (q : ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | k + 1, m + 1 => Hg q a k (m + 1) + xq q (a + k) * Hg q a (k + 1) m

lemma Hg_zero_succ (a m : ℕ) : Hg q a 0 (m + 1) = 0 := by rw [Hg]

lemma Hg_succ_zero (a k : ℕ) : Hg q a (k + 1) 0 = 1 := by rw [Hg]

lemma Hg_succ_succ (a k m : ℕ) :
    Hg q a (k + 1) (m + 1) = Hg q a k (m + 1) + xq q (a + k) * Hg q a (k + 1) m := by
  rw [Hg]

lemma Jg_zero_of_lt : ∀ m i : ℕ, m < i → Jg q m i = 0 := by
  intro m
  induction m with
  | zero => intro i hi; cases i <;> simp_all [Jg]
  | succ m ih => intro i hi; cases i with
    | zero => omega
    | succ i => simp [Jg, ih i (by omega), ih (i + 1) (by omega)]

lemma M_zero_of_lt : ∀ n k : ℕ, n < k → M q n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k <;> simp_all [M]
  | succ n ih => intro k hk; cases k with
    | zero => omega
    | succ k => simp [M, ih k (by omega), ih (k + 1) (by omega)]

lemma M_self (n : ℕ) : M q n n = 1 := by
  induction n <;> simp_all [M, M_zero_of_lt]

lemma Hg_bottom (a : ℕ) : ∀ k j : ℕ,
    Hg q a (k + 1) (j + 1) = Hg q (a + 1) k (j + 1) + xq q a * Hg q a (k + 1) j := by
  intro k
  induction k with
  | zero => intro j; rw [Hg_succ_succ, Hg_zero_succ, Hg_zero_succ]; simp
  | succ k ih =>
    intro j
    have e : a + 1 + k = a + (k + 1) := by omega
    induction j with
    | zero =>
      have e1 := Hg_succ_succ q a (k + 1) 0
      have e2 := ih 0
      have e3 := Hg_succ_succ q (a + 1) k 0
      rw [Hg_succ_zero] at e1 e2 e3
      rw [e] at e3
      rw [Hg_succ_zero]
      linear_combination e1 + e2 - e3
    | succ j ihj =>
      have e1 := Hg_succ_succ q a (k + 1) (j + 1)
      have e2 := ih (j + 1)
      have e3 := Hg_succ_succ q (a + 1) k (j + 1)
      have e4 := Hg_succ_succ q a (k + 1) j
      rw [e] at e3
      linear_combination e1 + e2 - e3 + xq q (a + (k + 1)) * ihj - xq q a * e4

lemma Jg_row (m : ℕ) (v : ℕ → ℤ) :
    ∑ i ∈ range (m + 2), Jg q (m + 1) i * v i =
      ∑ i ∈ range (m + 1), Jg q m i * v (i + 1) -
        xq q m * ∑ i ∈ range (m + 1), Jg q m i * v i := by
  have h1 : ∑ i ∈ range (m + 1), Jg q m (i + 1) * v (i + 1) =
      ∑ i ∈ range m, Jg q m (i + 1) * v (i + 1) := by
    rw [sum_range_succ, Jg_zero_of_lt q m (m + 1) (by omega)]; ring
  have h3 : ∑ i ∈ range (m + 1), Jg q (m + 1) (i + 1) * v (i + 1) =
      ∑ i ∈ range (m + 1), Jg q m i * v (i + 1) -
        xq q m * ∑ i ∈ range (m + 1), Jg q m (i + 1) * v (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Jg]; ring
  rw [sum_range_succ', h3, h1, sum_range_succ' (fun i => Jg q m i * v i) m, Jg]
  ring

lemma Jg_mul_M : ∀ m k : ℕ,
    ∑ i ∈ range (m + 1), Jg q m i * M q i k = if m = k then 1 else 0 := by
  intro m
  induction m with
  | zero => intro k; cases k <;> simp [Jg, M]
  | succ m ih =>
    intro k
    rw [Jg_row q m (fun i => M q i k)]
    cases k with
    | zero =>
      have h0 : ∑ i ∈ range (m + 1), Jg q m i * M q (i + 1) 0 = 0 :=
        sum_eq_zero fun i _ => by simp [M]
      rw [h0, ih 0]
      by_cases hm : m = 0 <;> simp [hm, xq]
    | succ k =>
      have h0 : ∑ i ∈ range (m + 1), Jg q m i * M q (i + 1) (k + 1) =
          ∑ i ∈ range (m + 1), Jg q m i * M q i k +
            q ^ k * ∑ i ∈ range (m + 1), Jg q m i * M q i (k + 1) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp [M]; ring
      rw [h0, ih k, ih (k + 1)]
      by_cases h1 : m = k
      · subst h1; simp
      · by_cases h2 : m = k + 1
        · subst h2; simp [xq_succ]
        · simp [h1, h2]

lemma M_step (k j : ℕ) : M q (k + 1 + (j + 1)) (k + 1) =
    M q (k + (j + 1)) k + q ^ k * M q (k + 1 + j) (k + 1) := by
  rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, M, show k + 1 + j = k + (j + 1) by omega]

lemma M_eq_Hg : ∀ k j : ℕ, M q (k + j) k = Hg q 0 (k + 1) j := by
  intro k
  induction k with
  | zero =>
    intro j
    induction j with
    | zero => simp [M, Hg]
    | succ j _ => rw [Hg_succ_succ, Hg_zero_succ]; simp [M, xq]
  | succ k ih =>
    intro j
    induction j with
    | zero => rw [Hg_succ_zero]; simp [M_self]
    | succ j ihj =>
      rw [M_step, ih (j + 1), ihj, Hg_succ_succ q 0 (k + 1) j]
      simp [xq_succ]

lemma conv : ∀ m k s : ℕ,
    ∑ i ∈ range (m + 1), Jg q m i * M q (m + k + (i + s)) (m + k) =
      Hg q m (k + 1) (m + s) := by
  intro m
  induction m with
  | zero => intro k s; simpa [Jg] using M_eq_Hg q k s
  | succ m ih =>
    intro k s
    rw [Jg_row q m (fun i => M q (m + 1 + k + (i + s)) (m + 1 + k))]
    have h1 : ∑ i ∈ range (m + 1), Jg q m i * M q (m + 1 + k + (i + 1 + s)) (m + 1 + k) =
        Hg q m (k + 2) (m + (s + 1)) := by
      rw [← ih (k + 1) (s + 1)]
      refine sum_congr rfl fun i _ => ?_
      rw [show m + 1 + k + (i + 1 + s) = m + (k + 1) + (i + (s + 1)) by omega,
        show m + 1 + k = m + (k + 1) by omega]
    have h2 : ∑ i ∈ range (m + 1), Jg q m i * M q (m + 1 + k + (i + s)) (m + 1 + k) =
        Hg q m (k + 2) (m + s) := by
      rw [← ih (k + 1) s]
      refine sum_congr rfl fun i _ => ?_
      rw [show m + 1 + k = m + (k + 1) by omega]
    rw [h1, h2]
    have h3 := Hg_bottom q m (k + 1) (m + s)
    rw [show m + 1 + s = m + s + 1 by omega, show m + (s + 1) = m + s + 1 by omega]
    linear_combination h3

lemma M_col_one (n : ℕ) : M q (n + 1) 1 = 1 := by
  induction n <;> simp_all [M]

lemma I_eq_Jg (m i : ℕ) (hi : i ≤ m) : I q m i = Jg q m i := by
  have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg q a b) * Mtrunc q (m + 1) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ j : Fin (m + 1), (Matrix.of fun a b : Fin (m + 1) => Jg q a b) a j *
        Mtrunc q (m + 1) j b = ∑ j ∈ range (m + 1), Jg q a j * M q j b := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Jg q a j * M q j b) (m + 1)]
      exact sum_congr rfl fun j _ => by simp [Mtrunc]
    have h2 : ∑ j ∈ range (m + 1), Jg q a j * M q j b =
        ∑ j ∈ range ((a : ℕ) + 1), Jg q a j * M q j b := by
      symm
      apply sum_subset
      · intro j hj
        have := a.isLt
        simp only [mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [mem_range] at hj
        simp [Jg_zero_of_lt q a j (by omega)]
    rw [h1, h2, Jg_mul_M q a b]
    simp [Fin.ext_iff]
  have hinv := Matrix.inv_eq_left_inv hmat
  unfold I
  rw [dif_pos hi, hinv]
  simp

lemma Hg_closed (a : ℕ) : ∀ k j : ℕ, Hg q (a + 1) k j = q ^ (a * j) * M q (k + j) k := by
  intro k
  induction k with
  | zero => intro j; cases j <;> simp [Hg, M]
  | succ k ih =>
    intro j
    induction j with
    | zero => rw [Hg_succ_zero]; simp [M_self]
    | succ j ihj =>
      have e2 : xq q (a + 1 + k) = q ^ (a + k) := by
        rw [show a + 1 + k = a + k + 1 by omega, xq_succ]
      rw [Hg_succ_succ, ih (j + 1), ihj, M_step, e2]
      ring

lemma second (n k : ℕ) (hk : k ≤ n) :
    T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k := by
  cases k with
  | zero => cases n <;> simp [T, M]
  | succ k =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have T_eq : T q (m + k + 1) (k + 1) = Hg q m (k + 1) m := by
      unfold T
      rw [if_neg (by omega)]
      have hc := conv q m k 0
      simp only [add_zero] at hc
      rw [show m + k + 1 - (k + 1) = m by omega, show m + k + 1 - 1 = m + k by omega, ← hc]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rw [I_eq_Jg q m i (by omega)]
    rw [T_eq]
    cases m with
    | zero => simp [Hg_succ_zero, M_self]
    | succ a =>
      rw [Hg_closed, show k + 1 + (a + 1) = a + 1 + k + 1 by omega]
      simp [show a + 1 + k + 1 - (k + 1) = a + 1 by omega]

end OMA.P355401

theorem OMA.solution : type_of% @OMA.S_oeis_a355401.main := by
  intro q
  refine ⟨?_, fun n k hk => OMA.P355401.second q n k hk⟩
  intro n
  rw [OMA.P355401.second q (n + 1) 1 (by omega), OMA.P355401.M_col_one]
  have e : (n + 1 - 1 - 1) * (n + 1 - 1) = n * n - n := by
    cases n with
    | zero => rfl
    | succ n => simp [Nat.add_mul]
  rw [e]; ring
