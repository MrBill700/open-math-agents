import OMAStatements.S_oeis_a354538
import Mathlib

/-!
Proof of the box conjecture of A354538 (contents of the level sets of A322523), following the sketch of
Jianing Song in the entry of A322523: the closed form `f` (f = 0 on 1 mod 3 and on 2, f(3q) = f(q) + 1,
f(3m+5) = g(m) + 1 with g the number of trailing nonzero ternary digits) satisfies the greedy rule, hence
equals A322523; its level sets are unions of residue classes modulo 3^(n+1) (sets `R n`, of size 2^n, with
largest element 5*3^(n-1)) plus the single number 2*3^n.
-/

namespace OMA.P_oeis_a354538

open OMA.S_oeis_a354538

def g : ℕ → ℕ
  | m => if m % 3 = 0 then 0 else g (m / 3) + 1
decreasing_by omega

theorem gz {m : ℕ} (h : m % 3 = 0) : g m = 0 := by rw [g]; simp [h]

theorem gs {m : ℕ} (h : m % 3 ≠ 0) : g m = g (m / 3) + 1 := by rw [g]; simp [h]

theorem gi0 {m : ℕ} : g m = 0 ↔ m % 3 = 0 := by
  refine ⟨fun h => ?_, gz⟩
  by_contra h'; rw [gs h'] at h; omega

theorem gi {m s : ℕ} : g m = s + 1 ↔ m % 3 ≠ 0 ∧ g (m / 3) = s := by
  refine ⟨fun h => ?_, fun ⟨h', h⟩ => by rw [gs h', h]⟩
  by_cases h' : m % 3 = 0
  · rw [gz h'] at h; omega
  · rw [gs h'] at h; exact ⟨h', by omega⟩

def f : ℕ → ℕ
  | n => if n % 3 = 1 ∨ n ≤ 2 then 0
         else if n % 3 = 0 then f (n / 3) + 1
         else g ((n - 5) / 3) + 1
decreasing_by omega

theorem f0 {n : ℕ} (h : n % 3 = 1 ∨ n ≤ 2) : f n = 0 := by rw [f]; simp [h]

theorem f3 (q : ℕ) (hq : 1 ≤ q) : f (3 * q) = f q + 1 := by
  rw [f]; split_ifs <;> first | omega | rw [show 3 * q / 3 = q by omega]

theorem f5 (m : ℕ) : f (3 * m + 5) = g m + 1 := by
  rw [f]; split_ifs <;> first | omega | rw [show (3 * m + 5 - 5) / 3 = m by omega]

theorem fe {n : ℕ} (h : f n = 0) : n % 3 = 1 ∨ n ≤ 2 := by
  by_contra h1; rw [f, if_neg h1] at h; split_ifs at h

theorem fp (e q : ℕ) (hq : 1 ≤ q) : f (3 ^ e * q) = f q + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 3 ^ (e + 1) * q = 3 * (3 ^ e * q) by ring, f3 _ (Nat.mul_pos (by positivity) hq), ih]
    ring

theorem cl : ∀ s v w c : ℕ, (c = 1 ∨ c = 2) → g v = s → g w = s → g (v + w + c) ≠ s := by
  intro s
  induction s with
  | zero => intro v w c hc hv hw h; rw [gi0] at hv hw h; omega
  | succ s ih =>
    intro v w c hc hv hw h
    rw [gi] at hv hw h
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨h1, h2⟩ := h
    rw [show (v + w + c) / 3 = v / 3 + w / 3 + 1 by omega] at h2
    exact ih _ _ 1 (Or.inl rfl) hv2 hw2 h2

theorem tri (n : ℕ) : (n % 3 = 1 ∨ n ≤ 2) ∨ (∃ q, 1 ≤ q ∧ n = 3 * q) ∨ ∃ m, n = 3 * m + 5 := by
  by_cases c : n % 3 = 1 ∨ n ≤ 2
  · exact Or.inl c
  by_cases h : n % 3 = 0
  · exact Or.inr (Or.inl ⟨n / 3, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨(n - 5) / 3, by omega⟩)

theorem cc : ∀ t u v : ℕ, 1 ≤ u → g v = t → g (u + v) = t → f u ≠ t := by
  intro t
  induction t with
  | zero => intro u v hu hv huv h; rw [gi0] at hv huv; have := fe h; omega
  | succ t ih =>
    intro u v hu hv huv h
    rw [gi] at hv huv
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨h1, h2⟩ := huv
    rcases tri u with c | ⟨q, hq, rfl⟩ | ⟨m, rfl⟩
    · rw [f0 c] at h; omega
    · rw [f3 q hq] at h
      rw [show (3 * q + v) / 3 = q + v / 3 by omega] at h2
      exact ih q (v / 3) hq hv2 h2 (by omega)
    · rw [f5 m] at h
      rw [show (3 * m + 5 + v) / 3 = m + v / 3 + 2 by omega] at h2
      exact cl t m (v / 3) 2 (Or.inr rfl) (by omega) hv2 h2

theorem cw : ∀ e m : ℕ, e < g m → ∃ d m' : ℕ, (d = 1 ∨ d = 2) ∧ m = m' + d * 3 ^ e ∧ g m' = e := by
  intro e
  induction e with
  | zero =>
    intro m h
    have hm : m % 3 ≠ 0 := by intro h0; rw [gz h0] at h; omega
    exact ⟨m % 3, 3 * (m / 3), by omega, by omega, gz (by omega)⟩
  | succ e ih =>
    intro m h
    have hm : m % 3 ≠ 0 := by intro h0; rw [gz h0] at h; omega
    rw [gs hm] at h
    obtain ⟨d, q, hd, hq, hgq⟩ := ih (m / 3) (by omega)
    refine ⟨d, 3 * q + m % 3, hd, ?_, ?_⟩
    · have h3 : d * 3 ^ (e + 1) = 3 * (d * 3 ^ e) := by ring
      rw [h3]; omega
    · rw [gs (by omega)]
      have : (3 * q + m % 3) / 3 = q := by omega
      rw [this, hgq]

theorem gr : ∀ n : ℕ, 1 ≤ n →
    (∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = f n ∧ f j = f n)) ∧
    (∀ e : ℕ, e < f n → ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ i + j = n ∧ f i = e ∧ f j = e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases tri n with c | ⟨q, hq, rfl⟩ | ⟨m, rfl⟩
    · rw [f0 c]
      refine ⟨fun i j _ _ _ ⟨h1, h2⟩ => by have := fe h1; have := fe h2; omega, fun e he => by omega⟩
    · obtain ⟨ih1, ih2⟩ := ih q (by omega) hq
      rw [f3 q hq]
      refine ⟨fun i j _ _ hs ⟨h1, h2⟩ => ?_, fun e he => ?_⟩
      · rcases tri i with ci | ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
        · rw [f0 ci] at h1; omega
        · rcases tri j with cj | ⟨a', ha', rfl⟩ | ⟨b', rfl⟩
          · rw [f0 cj] at h2; omega
          · rw [f3 a ha] at h1; rw [f3 a' ha'] at h2
            exact ih1 a a' ha (by omega) (by omega) ⟨by omega, by omega⟩
          · omega
        · rcases tri j with cj | ⟨a', ha', rfl⟩ | ⟨b', rfl⟩
          · rw [f0 cj] at h2; omega
          · omega
          · omega
      · cases e with
        | zero =>
          by_cases h3 : q = 1
          · exact ⟨1, 2, by omega, by omega, by omega, f0 (by omega), f0 (by omega)⟩
          · exact ⟨2, 3 * q - 2, by omega, by omega, by omega, f0 (by omega), f0 (by omega)⟩
        | succ e =>
          obtain ⟨i, j, hi, hij, hs, h1, h2⟩ := ih2 e (by omega)
          exact ⟨3 * i, 3 * j, by omega, by omega, by omega, by rw [f3 i hi, h1], by rw [f3 j (by omega), h2]⟩
    · rw [f5 m]
      refine ⟨fun i j _ _ hs ⟨h1, h2⟩ => ?_, fun e he => ?_⟩
      · rcases tri i with ci | ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
        · rw [f0 ci] at h1; omega
        · rcases tri j with cj | ⟨a', ha', rfl⟩ | ⟨b', rfl⟩
          · rw [f0 cj] at h2; omega
          · omega
          · rw [f3 a ha] at h1; rw [f5 b'] at h2
            exact cc (g m) a b' ha (by omega) (by rw [show a + b' = m by omega]) (by omega)
        · rcases tri j with cj | ⟨a', ha', rfl⟩ | ⟨b', rfl⟩
          · rw [f0 cj] at h2; omega
          · rw [f3 a' ha'] at h2; rw [f5 b] at h1
            exact cc (g m) a' b ha' (by omega) (by rw [show a' + b = m by omega]) (by omega)
          · omega
      · cases e with
        | zero => exact ⟨1, 3 * m + 4, by omega, by omega, by omega, f0 (by omega), f0 (by omega)⟩
        | succ e =>
          obtain ⟨d, m', hd, hm, hg⟩ := cw e m (by omega)
          have h3 : 3 ^ (e + 1) * d = 3 * (d * 3 ^ e) := by ring
          have hA : f (3 ^ (e + 1) * d) = e + 1 := by
            have := fp (e + 1) d (by omega)
            have := f0 (n := d) (by omega)
            omega
          have hB : f (3 * m' + 5) = e + 1 := by rw [f5, hg]
          have hpos : 1 ≤ 3 ^ (e + 1) * d := Nat.mul_pos (by positivity) (by omega)
          rcases Nat.lt_or_ge (3 ^ (e + 1) * d) (3 * m' + 5) with hlt | hge
          · exact ⟨_, _, hpos, hlt, by omega, hA, hB⟩
          · exact ⟨3 * m' + 5, 3 ^ (e + 1) * d, by omega, by omega, by omega, hB, hA⟩

theorem ae : ∀ n : ℕ, 1 ≤ n → A322523 n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨g1, g2⟩ := gr n hn
    have hset : {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n →
        ¬ (A322523 i = k ∧ A322523 j = k)} =
        {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = k ∧ f j = k)} := by
      ext k
      constructor <;> intro h i j hi hij hs
      · have := h i j hi hij hs
        rwa [ih i (by omega) hi, ih j (by omega) (by omega)] at this
      · rw [ih i (by omega) hi, ih j (by omega) (by omega)]
        exact h i j hi hij hs
    rw [A322523, hset]
    have hmem : f n ∈ {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = k ∧ f j = k)} := g1
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra hge
    obtain ⟨i, j, hi, hij, hs, h1, h2⟩ := g2 _ (not_le.mp hge)
    exact Nat.sInf_mem (⟨_, hmem⟩ : Set.Nonempty _) i j hi hij hs ⟨h1, h2⟩

def Gs : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (Gs n).image (3 * · + 1) ∪ (Gs n).image (3 * · + 2)

def R : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => (R n).image (3 * ·) ∪ (Gs n).image (3 * · + 5)

theorem cd (A B : Finset ℕ) (p q : ℕ → ℕ) (hp : Function.Injective p) (hq : Function.Injective q)
    (hd : ∀ x ∈ A, ∀ y ∈ B, p x ≠ q y) : ((A.image p) ∪ (B.image q)).card = A.card + B.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hp,
    Finset.card_image_of_injective _ hq]
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact hd x hx y hy hxy.symm

theorem gl : ∀ n x : ℕ, x ∈ Gs n → x < 3 ^ n := by
  intro n
  induction n with
  | zero => intro x hx; simp [Gs] at hx; simp [hx]
  | succ n ih =>
    intro x hx
    simp only [Gs, Finset.mem_union, Finset.mem_image] at hx
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> (have := ih y hy; omega)

theorem gc : ∀ n : ℕ, (Gs n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [Gs]
  | succ n ih =>
    rw [Gs, cd (Gs n) (Gs n) (3 * · + 1) (3 * · + 2) (fun a b h => by simp only at h; omega)
      (fun a b h => by simp only at h; omega) (fun x _ y _ => by omega), ih]
    ring

theorem rc : ∀ n : ℕ, (R n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R, cd (R n) (Gs n) (3 * ·) (3 * · + 5) (fun a b h => by simp only at h; omega)
      (fun a b h => by simp only at h; omega) (fun x _ y _ => by omega), ih, gc]
    ring

theorem rb : ∀ n x : ℕ, x ∈ R n → 1 ≤ x ∧ x < 3 ^ (n + 1) ∧ 3 * x ≤ 5 * 3 ^ n := by
  intro n
  induction n with
  | zero => intro x hx; simp [R] at hx; omega
  | succ n ih =>
    intro x hx
    simp only [R, Finset.mem_union, Finset.mem_image] at hx
    have h3 : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
    have h4 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have h5 : 0 < 3 ^ n := by positivity
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := ih y hy; omega
    · have := gl n y hy; omega

theorem rp : ∀ n : ℕ, 3 ^ n ∈ R n := by
  intro n
  induction n with
  | zero => simp [R]
  | succ n ih =>
    simp only [R, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨3 ^ n, ih, by ring⟩

theorem rm : ∀ n : ℕ, 5 * 3 ^ n ∈ R (n + 1) := by
  intro n
  induction n with
  | zero => simp [R, Gs]
  | succ n ih =>
    rw [R]
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨5 * 3 ^ n, ih, by ring⟩

theorem ms (m n : ℕ) : m % 3 ^ (n + 1 + 1) = m % 3 + 3 * ((m / 3) % 3 ^ (n + 1)) := by
  rw [show 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) by ring, Nat.mod_mul]

theorem gI : ∀ n m : ℕ, g m = n ↔ m % 3 ^ (n + 1) ∈ Gs n := by
  intro n
  induction n with
  | zero => intro m; simp [Gs, gi0]
  | succ n ih =>
    intro m
    rw [gi, ih, ms, Gs]
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h
      · exact Or.inl ⟨_, h2, by omega⟩
      · exact Or.inr ⟨_, h2, by omega⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · have : y = (m / 3) % 3 ^ (n + 1) := by omega
        exact ⟨by omega, this ▸ hy⟩
      · have : y = (m / 3) % 3 ^ (n + 1) := by omega
        exact ⟨by omega, this ▸ hy⟩

theorem sm (m N : ℕ) (h : m % N + 1 < N) : (m + 1) % N = m % N + 1 := by
  have h1 : (m + 1) % N = (m % N + 1) % N := ((Nat.mod_modEq m N).symm.add_right 1)
  rw [h1, Nat.mod_eq_of_lt h]

theorem sm' (m N : ℕ) (h : m % N + 1 = N) : (m + 1) % N = 0 := by
  have h1 : (m + 1) % N = (m % N + 1) % N := ((Nat.mod_modEq m N).symm.add_right 1)
  rw [h1, h, Nat.mod_self]

theorem ri : ∀ n k : ℕ, 1 ≤ k → (f k = n ↔ k % 3 ^ (n + 1) ∈ R n ∨ k = 2 * 3 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [R, Finset.mem_singleton, zero_add, pow_one, pow_zero, mul_one]
    constructor
    · intro h; have := fe h; omega
    · intro h; exact f0 (by omega)
  | succ n ih =>
    intro k hk
    have h4 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [ms, R]
    simp only [Finset.mem_union, Finset.mem_image]
    rcases tri k with c | ⟨q, hq, rfl⟩ | ⟨m, rfl⟩
    · rw [f0 c]
      constructor
      · intro h; omega
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · omega
        · have : k / 3 = 0 := by omega
          rw [this, Nat.zero_mod] at h
          omega
        · omega
    · rw [f3 q hq, show 3 * q / 3 = q by omega]
      have ih' := ih q hq
      constructor
      · intro h
        rcases ih'.mp (by omega) with h' | h'
        · exact Or.inl (Or.inl ⟨_, h', by omega⟩)
        · exact Or.inr (by omega)
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · have : y = q % 3 ^ (n + 1) := by omega
          have := ih'.mpr (Or.inl (this ▸ hy))
          omega
        · omega
        · have := ih'.mpr (Or.inr (by omega))
          omega
    · rw [f5 m, show (3 * m + 5) / 3 = m + 1 by omega]
      have hG := gI n m
      have hN : 0 < 3 ^ (n + 1) := by positivity
      constructor
      · intro h
        have h' := hG.mp (by omega)
        have hlt := gl n _ h'
        have := sm m (3 ^ (n + 1)) (by omega)
        exact Or.inl (Or.inr ⟨_, h', by omega⟩)
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · omega
        · have hy' : m % 3 ^ (n + 1) = y := by
            have hm2 : m % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ hN
            by_cases hw : m % 3 ^ (n + 1) + 1 = 3 ^ (n + 1)
            · have := sm' m (3 ^ (n + 1)) hw
              omega
            · have := sm m (3 ^ (n + 1)) (by omega)
              omega
          have := hG.mpr (hy' ▸ hy)
          omega
        · omega

end OMA.P_oeis_a354538

open OMA.S_oeis_a354538 OMA.P_oeis_a354538 in
theorem OMA.solution : type_of% @OMA.S_oeis_a354538.main := by
  intro n
  let emb := (R n).orderEmbOfFin (rc n)
  let b : ℕ → ℕ := fun i => if h : i - 1 < 2 ^ n then emb ⟨i - 1, h⟩ else 0
  have hb : ∀ i : ℕ, (h1 : 1 ≤ i) → (hi : i ≤ 2 ^ n) → b i = emb ⟨i - 1, by omega⟩ := by
    intro i h1 hi
    have h : i - 1 < 2 ^ n := by omega
    simp only [b, dif_pos h]
  have hmono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 2 ^ n → b i < b j := by
    intro i j hi hij hj
    rw [hb i hi (by omega), hb j (by omega) hj]
    exact emb.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hmem : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ n → b i ∈ R n := by
    intro i hi hi2
    rw [hb i hi hi2]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hsurj : ∀ x ∈ R n, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ b i = x := by
    intro x hx
    have hr : x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [hb (i + 1) (by omega) (by omega)]
    rfl
  have hle : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ 2 ^ n → b i ≤ b j := by
    intro i j hi hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hmono i j hi h hj).le
  have hbox : ∀ k : ℕ, 1 ≤ k →
      (A322523 k = n ↔ (∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ k ≡ b i [MOD 3 ^ (n + 1)]) ∨ k = 2 * 3 ^ n) := by
    intro k hk
    rw [ae k hk, ri n k hk]
    constructor
    · rintro (h | h)
      · obtain ⟨i, h1, h2, h3⟩ := hsurj _ h
        refine Or.inl ⟨i, h1, h2, ?_⟩
        rw [h3]
        exact (Nat.mod_modEq k _).symm
      · exact Or.inr h
    · rintro (⟨i, h1, h2, h3⟩ | h)
      · left
        have h5 : k % 3 ^ (n + 1) = b i % 3 ^ (n + 1) := h3
        rw [h5, Nat.mod_eq_of_lt (rb n _ (hmem i h1 h2)).2.1]
        exact hmem i h1 h2
      · exact Or.inr h
  refine ⟨b, hmono, ?_, ?_, hbox⟩
  · have hm1 := hmem 1 le_rfl Nat.one_le_two_pow
    have hbd := rb n _ hm1
    have hleast : IsLeast {k : ℕ | 1 ≤ k ∧ A322523 k = n} (b 1) := by
      constructor
      · refine ⟨hbd.1, ?_⟩
        rw [ae _ hbd.1, ri n _ hbd.1, Nat.mod_eq_of_lt hbd.2.1]
        exact Or.inl hm1
      · rintro k ⟨hk, hk2⟩
        rw [ae k hk, ri n k hk] at hk2
        rcases hk2 with h | h
        · obtain ⟨i, h1, h2, h3⟩ := hsurj _ h
          have := hle 1 i le_rfl h1 h2
          have := Nat.mod_le k (3 ^ (n + 1))
          omega
        · obtain ⟨i, h1, h2, h3⟩ := hsurj _ (rp n)
          have := hle 1 i le_rfl h1 h2
          omega
    exact hleast.csInf_eq.symm
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨i, hi1, hi2, hi3⟩ := hsurj _ (rm m)
    have := hle i _ hi1 hi2 le_rfl
    have h6 := (rb (m + 1) _ (hmem _ Nat.one_le_two_pow le_rfl)).2.2
    rw [pow_succ 3 m] at h6
    simp only [Nat.add_sub_cancel]
    omega
