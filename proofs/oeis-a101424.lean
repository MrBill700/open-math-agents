import OMAStatements.S_oeis_a101424

-- Problem: A101424: cuboids with volume p^4 q^n.
-- Upstream: formal-conjectures statements/oeis-a101424.lean:0 (declaration OMA.S_oeis_a101424.main)
-- Credit: @biondadave (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: ordered divisor triples; the six orders of the sides give one count, so 6 * cuboids = |T| + 3 * |x = y|.

namespace OMA.A101424Proof

open Finset OMA.S_oeis_a101424

def T (V : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (V.divisors ×ˢ V.divisors ×ˢ V.divisors).filter (fun t => t.1 * t.2.1 * t.2.2 = V)

def Tri (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (k + 1) ×ˢ range (k + 1)).filter (fun e => e.1 + e.2.1 + e.2.2 = k)

lemma mem_T {V : ℕ} (hV : V ≠ 0) (t : ℕ × ℕ × ℕ) : t ∈ T V ↔ t.1 * t.2.1 * t.2.2 = V := by
  simp only [T, mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, hV⟩, ⟨?_, hV⟩, ⟨?_, hV⟩⟩, h⟩
    · exact ⟨t.2.1 * t.2.2, by rw [← h]; ring⟩
    · exact ⟨t.1 * t.2.2, by rw [← h]; ring⟩
    · exact ⟨t.1 * t.2.1, by rw [← h]; ring⟩

lemma mem_Tri (k : ℕ) (e : ℕ × ℕ × ℕ) : e ∈ Tri k ↔ e.1 + e.2.1 + e.2.2 = k := by
  simp only [Tri, mem_filter, mem_product, mem_range]
  omega

lemma cuboids_eq (V : ℕ) :
    cuboids V = ((T V).filter (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)).card := by
  unfold cuboids T
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro t _
  tauto

lemma card_perm {V : ℕ} (hV : V ≠ 0) (σ τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hστ : ∀ t, σ (τ t) = t) (hτσ : ∀ t, τ (σ t) = t)
    (hprod : ∀ t, (σ t).1 * (σ t).2.1 * (σ t).2.2 = t.1 * t.2.1 * t.2.2)
    (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    ((T V).filter (fun t => P (σ t))).card = ((T V).filter P).card := by
  have hprod' : ∀ t, (τ t).1 * (τ t).2.1 * (τ t).2.2 = t.1 * t.2.1 * t.2.2 := by
    intro t; rw [← hprod (τ t), hστ]
  apply card_nbij' σ τ
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq, mem_T hV] at ht ⊢
    exact ⟨by rw [hprod]; exact ht.1, ht.2⟩
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq, mem_T hV] at ht ⊢
    exact ⟨by rw [hprod']; exact ht.1, by rw [hστ]; exact ht.2⟩
  · intro t _; exact hτσ t
  · intro t _; exact hστ t

lemma sorting {V : ℕ} (hV : V ≠ 0) (hc : ∀ x, x * x * x ≠ V) :
    6 * cuboids V = (T V).card + 3 * ((T V).filter (fun t => t.1 = t.2.1)).card := by
  have hnc : ∀ t ∈ T V, ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) := by
    rintro t ht ⟨h1, h2⟩
    rw [mem_T hV, h1, h2] at ht
    exact hc _ ht
  have pw : ∀ x y z : ℕ, ¬ (x = y ∧ y = z) →
      ((if x ≤ y ∧ y ≤ z then 1 else 0) + (if x ≤ z ∧ z ≤ y then 1 else 0) +
        (if y ≤ x ∧ x ≤ z then 1 else 0) + (if y ≤ z ∧ z ≤ x then 1 else 0) +
        (if z ≤ x ∧ x ≤ y then 1 else 0) + (if z ≤ y ∧ y ≤ x then 1 else 0) : ℕ) =
      1 + (if x = y then 1 else 0) + (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
    intro x y z h
    split_ifs <;> omega
  have hs := sum_congr (rfl : T V = T V) fun t ht => pw t.1 t.2.1 t.2.2 (hnc t ht)
  have e1 := card_perm hV (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
  have e2 := card_perm hV (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
  have e3 := card_perm hV (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
  have e4 := card_perm hV (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
  have e5 := card_perm hV (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
  have e6 := card_perm hV (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 = t.2.1)
  have e7 := card_perm hV (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
    (fun _ => rfl) (fun _ => rfl) (fun t => by simp only; ring) (fun t => t.1 = t.2.1)
  rw [cuboids_eq]
  simp only [card_filter] at e1 e2 e3 e4 e5 e6 e7 ⊢
  simp only [card_eq_sum_ones, sum_add_distrib] at hs e1 e2 e3 e4 e5 e6 e7 ⊢
  omega

lemma ne_V {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) : p ^ 4 * q ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)

lemma fac_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a u : ℕ) :
    (p ^ a * q ^ u).factorization p = a ∧ (p ^ a * q ^ u).factorization q = u := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
  simp [hp.factorization_pow, hq.factorization_pow, hpq, Ne.symm hpq]

lemma inj_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a u b v : ℕ) :
    p ^ a * q ^ u = p ^ b * q ^ v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    have h1 := congrArg (fun m => m.factorization p) h
    have h2 := congrArg (fun m => m.factorization q) h
    simp only [fac_pq hp hq hpq] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma eq_of_dvd {p q n x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : x ∣ p ^ 4 * q ^ n) : x = p ^ x.factorization p * q ^ x.factorization q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  obtain ⟨u, -, rfl⟩ := (Nat.dvd_prime_pow hq).mp hz
  simp [fac_pq hp hq hpq]

lemma phi_psi {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t : ℕ × ℕ × ℕ)
    (ht : t.1 * t.2.1 * t.2.2 = p ^ 4 * q ^ n) :
    (p ^ t.1.factorization p * q ^ t.1.factorization q,
      p ^ t.2.1.factorization p * q ^ t.2.1.factorization q,
      p ^ t.2.2.factorization p * q ^ t.2.2.factorization q) = t := by
  have d1 : t.1 ∣ p ^ 4 * q ^ n := ⟨t.2.1 * t.2.2, by rw [← ht]; ring⟩
  have d2 : t.2.1 ∣ p ^ 4 * q ^ n := ⟨t.1 * t.2.2, by rw [← ht]; ring⟩
  have d3 : t.2.2 ∣ p ^ 4 * q ^ n := ⟨t.1 * t.2.1, by rw [← ht]; ring⟩
  rw [← eq_of_dvd hp hq hpq d1, ← eq_of_dvd hp hq hpq d2, ← eq_of_dvd hp hq hpq d3]

lemma fac_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) (t : ℕ × ℕ × ℕ)
    (ht : t.1 * t.2.1 * t.2.2 = p ^ 4 * q ^ n) :
    t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p = 4 ∧
      t.1.factorization q + t.2.1.factorization q + t.2.2.factorization q = n := by
  have hne : t.1 * t.2.1 * t.2.2 ≠ 0 := by rw [ht]; exact ne_V hp hq n
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h3 := right_ne_zero_of_mul hne
  have ep := congrArg (fun m => m.factorization p) ht
  have eq := congrArg (fun m => m.factorization q) ht
  simp only [Nat.factorization_mul (mul_ne_zero h1 h2) h3, Nat.factorization_mul h1 h2,
    Finsupp.add_apply, (fac_pq hp hq hpq 4 n).1, (fac_pq hp hq hpq 4 n).2] at ep eq
  exact ⟨by omega, by omega⟩

lemma card_T_gen {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ)
    (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    ((T (p ^ 4 * q ^ n)).filter P).card = ((Tri 4 ×ˢ Tri n).filter fun e =>
      P (p ^ e.1.1 * q ^ e.2.1, p ^ e.1.2.1 * q ^ e.2.2.1, p ^ e.1.2.2 * q ^ e.2.2.2)).card := by
  have hV := ne_V hp hq n
  apply card_nbij'
    (fun t => ((t.1.factorization p, t.2.1.factorization p, t.2.2.factorization p),
      (t.1.factorization q, t.2.1.factorization q, t.2.2.factorization q)))
    (fun e => (p ^ e.1.1 * q ^ e.2.1, p ^ e.1.2.1 * q ^ e.2.2.1, p ^ e.1.2.2 * q ^ e.2.2.2))
  · intro t ht
    rw [mem_coe, mem_filter, mem_T hV] at ht
    have hΨ := phi_psi hp hq hpq t ht.1
    obtain ⟨h4, hn⟩ := fac_sum hp hq hpq n t ht.1
    rw [mem_coe, mem_filter, mem_product, mem_Tri, mem_Tri]
    refine ⟨⟨h4, hn⟩, ?_⟩
    dsimp only
    rw [hΨ]
    exact ht.2
  · rintro ⟨⟨a, b, c⟩, ⟨u, v, w⟩⟩ h
    simp only [mem_coe, mem_filter, mem_product, mem_Tri, mem_T hV] at h ⊢
    obtain ⟨⟨h1, h2⟩, hP⟩ := h
    refine ⟨?_, hP⟩
    rw [← h1, ← h2]
    ring
  · intro t ht
    rw [mem_coe, mem_filter, mem_T hV] at ht
    exact phi_psi hp hq hpq t ht.1
  · rintro ⟨⟨a, b, c⟩, ⟨u, v, w⟩⟩ _
    simp [fac_pq hp hq hpq]

lemma card_Tri_four : (Tri 4).card = 15 := by decide

lemma card_T_all {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    (T (p ^ 4 * q ^ n)).card = 15 * (Tri n).card := by
  have := card_T_gen hp hq hpq n (fun _ => True)
  simpa [card_product, card_Tri_four] using this

lemma card_Tri_eq (n : ℕ) : ((Tri n).filter (fun b => b.1 = b.2.1)).card = n / 2 + 1 := by
  rw [← card_range (n / 2 + 1)]
  apply card_nbij' (fun b => b.1) (fun u => (u, u, n - 2 * u))
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_Tri, mem_range] at h ⊢
    omega
  · intro u hu
    simp only [mem_coe, mem_range] at hu
    simp only [mem_coe, mem_filter, mem_Tri, and_true]
    omega
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_Tri] at h
    ext <;> simp <;> omega
  · intro u _; rfl

lemma card_XY {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    ((T (p ^ 4 * q ^ n)).filter (fun t => t.1 = t.2.1)).card = 3 * (n / 2 + 1) := by
  rw [card_T_gen hp hq hpq n]
  have hs : (Tri 4 ×ˢ Tri n).filter (fun e => e.1.1 = e.1.2.1 ∧ e.2.1 = e.2.2.1) =
      (Tri 4).filter (fun a => a.1 = a.2.1) ×ˢ (Tri n).filter (fun b => b.1 = b.2.1) := by
    ext e
    simp only [mem_filter, mem_product]
    tauto
  have c4 : ((Tri 4).filter (fun a => a.1 = a.2.1)).card = 3 := by decide
  simp only [inj_pq hp hq hpq]
  rw [hs, card_product, c4, card_Tri_eq n]

lemma two_mul_card_Tri (k : ℕ) : 2 * (Tri k).card = (k + 1) * (k + 2) := by
  have h1 : (Tri k).card = ((range (k + 1) ×ˢ range (k + 1)).filter
      (fun e : ℕ × ℕ => e.1 + e.2 ≤ k)).card := by
    apply card_nbij' (fun e => (e.1, e.2.1)) (fun e => (e.1, e.2, k - e.1 - e.2))
    · rintro ⟨a, b, c⟩ h
      simp only [mem_coe, mem_Tri] at h
      simp only [mem_coe, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_range] at h
      simp only [mem_coe, mem_Tri]
      omega
    · rintro ⟨a, b, c⟩ h
      simp only [mem_coe, mem_Tri] at h
      ext <;> simp <;> omega
    · intro e _; rfl
  have h2 : ((range (k + 1) ×ˢ range (k + 1)).filter (fun e : ℕ × ℕ => e.1 + e.2 ≤ k)).card =
      ∑ a ∈ range (k + 1), (k + 1 - a) := by
    rw [card_filter, sum_product]
    apply sum_congr rfl
    intro a ha
    rw [← card_filter, show (range (k + 1)).filter (fun b => a + b ≤ k) = range (k + 1 - a) from by
      ext b; simp only [mem_filter, mem_range]; omega, card_range]
  have h3 : ∀ m, 2 * ∑ a ∈ range (m + 1), (m + 1 - a) = (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ', show m + 1 + 1 - 0 = m + 2 by omega]
      have : ∑ a ∈ range (m + 1), (m + 1 + 1 - (a + 1)) = ∑ a ∈ range (m + 1), (m + 1 - a) := by
        apply sum_congr rfl; intro a _; omega
      rw [this, mul_add, ih]
      ring
  rw [h1, h2, h3]

lemma not_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n x : ℕ) :
    x * x * x ≠ p ^ 4 * q ^ n := by
  intro h
  have hne : x * x * x ≠ 0 := by rw [h]; exact ne_V hp hq n
  have hx := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hf := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_mul (mul_ne_zero hx hx) hx, Nat.factorization_mul hx hx,
    Finsupp.add_apply, (fac_pq hp hq hpq 4 n).1] at hf
  omega

end OMA.A101424Proof

open OMA.A101424Proof OMA.S_oeis_a101424 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101424.main := by
  intro p q hp hq hpq n
  have h6 := sorting (ne_V hp hq n) (not_cube hp hq hpq n)
  rw [card_T_all hp hq hpq n, card_XY hp hq hpq n] at h6
  have h2 : (2 * (Tri n).card : ℤ) = (n + 1) * (n + 2) := by exact_mod_cast two_mul_card_Tri n
  have h6' : (6 * cuboids (p ^ 4 * q ^ n) : ℤ) = 15 * (Tri n).card + 3 * (3 * ((n / 2 : ℕ) + 1)) := by
    exact_mod_cast h6
  have key : (4 * (n / 2 : ℕ) : ℤ) = 2 * n - 1 + (-1) ^ n := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [pow_mul, pow_succ] <;> omega
  push_cast
  linarith
