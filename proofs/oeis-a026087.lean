import OMAStatements.S_oeis_a026087
import Mathlib

namespace WK

/-- Centred trinomial coefficients: `T n k` is the coefficient of `x^k` in `(1/x + 1 + x)^n`. -/
def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => T n (k - 1) + T n k + T n (k + 1)

theorem T_zero (k : ℤ) : T 0 k = if k = 0 then 1 else 0 := by
  rw [T]

theorem T_succ' (n n' : ℕ) (k km kp : ℤ) (hn : n' = n + 1) (hm : km = k - 1 := by norm_num) (hp : kp = k + 1 := by norm_num) :
    T n' k = T n km + T n k + T n kp := by
  subst hn hm hp
  rw [T]

theorem T_symm (n : ℕ) : ∀ k : ℤ, T n (-k) = T n k := by
  induction n with
  | zero =>
    intro k
    simp only [T_zero, neg_eq_zero]
  | succ n ih =>
    intro k
    rw [T_succ' n (n + 1) (-k) (-(k + 1)) (-(k - 1)) rfl (by ring) (by ring),
      T_succ' n (n + 1) k (k - 1) (k + 1) rfl rfl rfl, ih, ih, ih]
    ring

/-- The three-term relation in `k` (from `f' (1 + x + x^2) = n (1 + 2x) f`). -/
theorem R (n : ℕ) : ∀ k km kp : ℤ, km = k - 1 → kp = k + 1 →
    (k + n + 1) * T n kp + k * T n k + (k - n - 1) * T n km = 0 := by
  induction n with
  | zero =>
    intro k km kp hm hp
    subst hm hp
    simp only [T_zero]
    split_ifs <;> omega
  | succ n ih =>
    intro k km kp hm hp
    subst hm hp
    have e1 := T_succ' n (n + 1) (k + 1) k (k + 2) rfl (by ring) (by ring)
    have e2 := T_succ' n (n + 1) k (k - 1) (k + 1) rfl rfl rfl
    have e3 := T_succ' n (n + 1) (k - 1) (k - 2) k rfl (by ring) (by ring)
    have i1 := ih (k + 1) k (k + 2) (by ring) (by ring)
    have i2 := ih k (k - 1) (k + 1) rfl rfl
    have i3 := ih (k - 1) (k - 2) k (by ring) (by ring)
    push_cast
    linear_combination (k + n + 2) * e1 + k * e2 + (k - n - 2) * e3 + i1 + i2 + i3

/-- Walks `s 0 = a, …, s n = h` whose step into index `j` satisfies `P j (s (j-1)) (s j)`. -/
def GW (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | s 0 = a ∧ s (Fin.last n) = h ∧ ∀ i : Fin n, P (i.val + 1) (s i.castSucc) (s i.succ)}

/-- Forget the last entry. -/
def ini (n : ℕ) (s : Fin (n + 2) → ℤ) : Fin (n + 1) → ℤ := fun i => s i.castSucc

/-- The walks ending at `x` that may be extended by a step to `h`. -/
def B (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h x : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | P (n + 1) x h ∧ s ∈ GW P a n x}

open Classical in
/-- `v` if `Q` holds, else `0`. -/
noncomputable def sel (Q : Prop) (v : ℤ) : ℤ := if Q then v else 0

theorem sel_pos {Q : Prop} (hQ : Q) (v : ℤ) : sel Q v = v := by
  unfold sel
  simp [hQ]

theorem sel_neg {Q : Prop} (hQ : ¬ Q) (v : ℤ) : sel Q v = 0 := by
  unfold sel
  simp [hQ]

theorem GW_zero_self (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) : ((GW P a 0 a).ncard : ℤ) = 1 := by
  have : GW P a 0 a = {fun _ => a} := by
    ext s
    simp only [GW, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, -, -⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h0
    · rintro rfl
      exact ⟨rfl, rfl, fun i => i.elim0⟩
  rw [this, Set.ncard_singleton]
  norm_num

theorem GW_zero_ne (P : ℕ → ℤ → ℤ → Prop) (a h : ℤ) (hh : h ≠ a) : ((GW P a 0 h).ncard : ℤ) = 0 := by
  have : GW P a 0 h = ∅ := by
    ext s
    simp only [GW, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h0, hl, -⟩
    apply hh
    rw [← hl, ← h0]
    rfl
  rw [this, Set.ncard_empty]
  norm_num

theorem GW_image (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) :
    ini n '' GW P a (n + 1) h = {s | ∃ x, P (n + 1) x h ∧ s ∈ GW P a n x} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, GW]
  constructor
  · rintro ⟨t, ⟨t0, tl, tP⟩, rfl⟩
    refine ⟨t (Fin.last n).castSucc, ?_, ?_, rfl, ?_⟩
    · simpa [tl] using tP (Fin.last n)
    · simpa [ini] using t0
    · intro i
      have h1 := tP i.castSucc
      rw [Fin.succ_castSucc] at h1
      simpa [ini] using h1
  · rintro ⟨x, hPx, s0, sl, sP⟩
    refine ⟨Fin.snoc (α := fun _ => ℤ) s h, ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [e, Fin.snoc_castSucc]
      exact s0
    · exact Fin.snoc_last _ _
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [sl] using hPx
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        simpa using sP j
    · funext i
      simp [ini]

theorem GW_injOn (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) :
    Set.InjOn (ini n) (GW P a (n + 1) h) := by
  rintro s ⟨-, hs, -⟩ t ⟨-, ht, -⟩ hst
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [hs, ht]
  · exact congrFun hst j

theorem GW_image3 (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) (n : ℕ) (h : ℤ) :
    ini n '' GW P a (n + 1) h = B P a n h (h - 1) ∪ B P a n h h ∪ B P a n h (h + 1) := by
  rw [GW_image]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_union, B]
  constructor
  · rintro ⟨x, hx, hs⟩
    rcases hP _ _ _ hx with e | e | e
    · have e' : x = h + 1 := by omega
      subst e'
      exact Or.inr ⟨hx, hs⟩
    · have e' : x = h := e.symm
      subst e'
      exact Or.inl (Or.inr ⟨hx, hs⟩)
    · have e' : x = h - 1 := by omega
      subst e'
      exact Or.inl (Or.inl ⟨hx, hs⟩)
  · rintro ((⟨hx, hs⟩ | ⟨hx, hs⟩) | ⟨hx, hs⟩)
    · exact ⟨_, hx, hs⟩
    · exact ⟨_, hx, hs⟩
    · exact ⟨_, hx, hs⟩

theorem GW_finite (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) : ∀ (n : ℕ) (h : ℤ), (GW P a n h).Finite := by
  intro n
  induction n with
  | zero =>
    intro h
    refine (Set.finite_singleton (fun _ : Fin 1 => a)).subset ?_
    rintro s ⟨s0, -, -⟩
    rw [Set.mem_singleton_iff]
    funext i
    rw [Subsingleton.elim i 0]
    exact s0
  | succ n ih =>
    intro h
    refine Set.Finite.of_finite_image ?_ (GW_injOn P a n h)
    rw [GW_image3 P a hP n h]
    exact (((ih (h - 1)).subset (fun s hs => hs.2)).union ((ih h).subset (fun s hs => hs.2))).union
      ((ih (h + 1)).subset (fun s hs => hs.2))

theorem B_card (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h x : ℤ) :
    ((B P a n h x).ncard : ℤ) = sel (P (n + 1) x h) ((GW P a n x).ncard : ℤ) := by
  by_cases hQ : P (n + 1) x h
  · rw [sel_pos hQ]
    have e : B P a n h x = GW P a n x := by
      ext s
      simp only [B, Set.mem_ofPred_eq]
      exact ⟨fun hh => hh.2, fun hh => ⟨hQ, hh⟩⟩
    rw [e]
  · rw [sel_neg hQ]
    have e : B P a n h x = ∅ := by
      ext s
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hh => hQ hh.1
    rw [e, Set.ncard_empty]
    norm_num

/-- The transfer step: a walk of length `n + 1` is a walk of length `n` plus one allowed step. -/
theorem GW_succ (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) (n : ℕ) (h : ℤ) :
    ((GW P a (n + 1) h).ncard : ℤ) =
      sel (P (n + 1) (h - 1) h) ((GW P a n (h - 1)).ncard : ℤ) + sel (P (n + 1) h h) ((GW P a n h).ncard : ℤ) +
        sel (P (n + 1) (h + 1) h) ((GW P a n (h + 1)).ncard : ℤ) := by
  rw [← Set.InjOn.ncard_image (GW_injOn P a n h), GW_image3 P a hP n h]
  have f1 : (B P a n h (h - 1)).Finite := (GW_finite P a hP n (h - 1)).subset (fun s hs => hs.2)
  have f2 : (B P a n h h).Finite := (GW_finite P a hP n h).subset (fun s hs => hs.2)
  have f3 : (B P a n h (h + 1)).Finite := (GW_finite P a hP n (h + 1)).subset (fun s hs => hs.2)
  have d12 : Disjoint (B P a n h (h - 1)) (B P a n h h) := by
    rw [Set.disjoint_left]
    rintro s ⟨-, -, hl, -⟩ ⟨-, -, hl', -⟩
    linarith
  have d3 : Disjoint (B P a n h (h - 1) ∪ B P a n h h) (B P a n h (h + 1)) := by
    rw [Set.disjoint_left]
    rintro s (⟨-, -, hl, -⟩ | ⟨-, -, hl, -⟩) ⟨-, -, hl', -⟩
    · linarith
    · linarith
  rw [Set.ncard_union_eq d3 (f1.union f2) f3, Set.ncard_union_eq d12 f1 f2]
  push_cast
  rw [B_card, B_card, B_card]

theorem GW_zero (P : ℕ → ℤ → ℤ → Prop) (a h : ℤ) : ((GW P a 0 h).ncard : ℤ) = T 0 (h - a) := by
  rw [T_zero]
  by_cases e : h = a
  · subst e
    rw [GW_zero_self]
    simp
  · have e' : ¬ (h - a = 0) := by omega
    rw [GW_zero_ne _ _ _ e, if_neg e']

/-- A walk on the natural numbers, read as an integer walk. -/
def up (n : ℕ) (s : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ := fun i => (s i : ℤ)

theorem up_inj (n : ℕ) : Function.Injective (up n) := by
  intro s t hst
  funext i
  have h := congrFun hst i
  simp only [up] at h
  omega

theorem T_s (n : ℕ) (k km kp : ℤ) (hm : km = k - 1 := by norm_num) (hp : kp = k + 1 := by norm_num) :
    T (n + 1) k = T n km + T n k + T n kp := by
  subst hm hp
  rfl

end WK

namespace A026087
open WK

/-- Steps `-1, 0, 1`; the first three steps are not `0`. -/
def P4 : ℕ → ℤ → ℤ → Prop := fun j x y => (y = x - 1 ∨ y = x ∨ y = x + 1) ∧ (j ≤ 3 → y ≠ x)

theorem hP4 : ∀ j x y, P4 j x y → y = x - 1 ∨ y = x ∨ y = x + 1 := fun _ _ _ h => h.1

theorem bridge (n : ℕ) : OMA.S_oeis_a026087.walks n = GW P4 0 n 4 := by
  ext s
  simp only [OMA.S_oeis_a026087.walks, Set.mem_ofPred_eq, GW, P4]
  constructor
  · rintro ⟨h0, hl, h1, hst⟩
    refine ⟨h0 0 rfl, hl (Fin.last n) (Fin.val_last n), ?_⟩
    intro i
    by_cases hi : i.val + 1 ≤ 3
    · have h2 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (h1 i.castSucc i.succ (by simp) (by rw [Fin.val_succ]; omega))
      refine ⟨by omega, fun _ => by omega⟩
    · have h2 := abs_le.mp (hst i.castSucc i.succ (by simp) (by rw [Fin.val_succ]; omega))
      refine ⟨by omega, fun h => absurd h hi⟩
  · rintro ⟨t0, tl, tP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have e : i = 0 := Fin.ext (by simpa using hi)
      subst e
      exact t0
    · intro i hi
      have e : i = Fin.last n := Fin.ext (by simpa using hi)
      subst e
      exact tl
    · intro i j hij hj2
      have hj := j.isLt
      have hi : i.val < n := by omega
      have e1 : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext (by simp)
      have e2 : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext (by simpa using hij)
      obtain ⟨h3, h4⟩ := tP ⟨i.val, hi⟩
      have h5 := h4 (by show i.val + 1 ≤ 3; omega)
      rw [← e1, ← e2] at h3 h5
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      omega
    · intro i j hij _
      have hj := j.isLt
      have hi : i.val < n := by omega
      have e1 : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext (by simp)
      have e2 : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext (by simpa using hij)
      have h1 := (tP ⟨i.val, hi⟩).1
      rw [← e1, ← e2] at h1
      exact abs_le.mpr ⟨by omega, by omega⟩

theorem T0_congr (a b : ℤ) (h : a = b := by ring) : T 0 a = T 0 b := by rw [h]

theorem one (h : ℤ) : ((GW P4 0 1 h).ncard : ℤ) = T 0 (h - 1) + T 0 (h + 1) := by
  have q1 : P4 1 (h - 1) h := ⟨by omega, fun _ => by omega⟩
  have q2 : ¬ P4 1 h h := fun hq => hq.2 (by norm_num) rfl
  have q3 : P4 1 (h + 1) h := ⟨by omega, fun _ => by omega⟩
  rw [GW_succ P4 0 hP4 0 h, sel_pos q1, sel_neg q2, sel_pos q3, GW_zero, GW_zero,
    T0_congr (h - 1 - 0) (h - 1), T0_congr (h + 1 - 0) (h + 1)]
  ring

theorem two (h : ℤ) : ((GW P4 0 2 h).ncard : ℤ) = T 0 (h - 2) + 2 * T 0 h + T 0 (h + 2) := by
  have q1 : P4 2 (h - 1) h := ⟨by omega, fun _ => by omega⟩
  have q2 : ¬ P4 2 h h := fun hq => hq.2 (by norm_num) rfl
  have q3 : P4 2 (h + 1) h := ⟨by omega, fun _ => by omega⟩
  rw [GW_succ P4 0 hP4 (0 + 1) h, sel_pos q1, sel_neg q2, sel_pos q3, one, one,
    T0_congr (h - 1 - 1) (h - 2), T0_congr (h - 1 + 1) h,
    T0_congr (h + 1 - 1) h, T0_congr (h + 1 + 1) (h + 2)]
  ring

/-- Walks after the three forced steps: from `-3`, `-1` (three times), `1` (three times) and `3`. -/
def G (n : ℕ) (h : ℤ) : ℤ := T n (h + 3) + 3 * T n (h + 1) + 3 * T n (h - 1) + T n (h - 3)

theorem G_succ (n : ℕ) (h hm hp : ℤ) (e1 : hm = h - 1) (e2 : hp = h + 1) :
    G (n + 1) h = G n hm + G n h + G n hp := by
  subst e1 e2
  unfold G
  rw [T_succ' n (n + 1) (h + 3) (h - 1 + 3) (h + 1 + 3) rfl (by ring) (by ring),
    T_succ' n (n + 1) (h + 1) (h - 1 + 1) (h + 1 + 1) rfl (by ring) (by ring),
    T_succ' n (n + 1) (h - 1) (h - 1 - 1) (h + 1 - 1) rfl (by ring) (by ring),
    T_succ' n (n + 1) (h - 3) (h - 1 - 3) (h + 1 - 3) rfl (by ring) (by ring)]
  ring

theorem cnt_eq : ∀ (m : ℕ) (h : ℤ), ((GW P4 0 (m + 1 + 1 + 1) h).ncard : ℤ) = G m h := by
  intro m
  induction m with
  | zero =>
    intro h
    have q1 : P4 (0 + 1 + 1 + 1) (h - 1) h := ⟨by omega, fun _ => by omega⟩
    have q2 : ¬ P4 (0 + 1 + 1 + 1) h h := fun hq => hq.2 (by norm_num) rfl
    have q3 : P4 (0 + 1 + 1 + 1) (h + 1) h := ⟨by omega, fun _ => by omega⟩
    rw [GW_succ P4 0 hP4 (0 + 1 + 1) h, sel_pos q1, sel_neg q2, sel_pos q3, two, two]
    unfold G
    rw [T0_congr (h - 1 - 2) (h - 3), T0_congr (h - 1 + 2) (h + 1),
      T0_congr (h + 1 - 2) (h - 1), T0_congr (h + 1 + 2) (h + 3)]
    ring
  | succ m ih =>
    intro h
    have q1 : P4 (m + 1 + 1 + 1 + 1) (h - 1) h := ⟨by omega, fun _ => by omega⟩
    have q2 : P4 (m + 1 + 1 + 1 + 1) h h := ⟨by omega, fun hq => by omega⟩
    have q3 : P4 (m + 1 + 1 + 1 + 1) (h + 1) h := ⟨by omega, fun _ => by omega⟩
    rw [GW_succ P4 0 hP4 (m + 1 + 1 + 1) h, sel_pos q1, sel_pos q2, sel_pos q3, ih, ih, ih,
      G_succ m h (h - 1) (h + 1) rfl rfl]

theorem a_eq (m : ℕ) : OMA.S_oeis_a026087.a (m + 3) = T m 7 + 3 * T m 5 + 3 * T m 3 + T m 1 := by
  have e := cnt_eq m 4
  rw [← bridge] at e
  unfold OMA.S_oeis_a026087.a
  rw [show m + 3 = m + 1 + 1 + 1 from rfl, e, G]
  norm_num

end A026087

open WK

theorem OMA.solution : type_of% @OMA.S_oeis_a026087.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, A026087.a_eq]
  push_cast
  set x := (m : ℤ)
  linear_combination (-x^2 - 14*x - 33) * (T_s (m + 3) 1 0 2 + T_s (m + 3) 7 6 8 + T_s (m + 2) 0 (-1) 1 + T_s (m + 2) 8 7 9 + T_s (m + 1) (-1) (-2) 0 + T_s (m + 1) 9 8 10 + T_s m (-2) (-3) (-1) + T_s m 10 9 11) + (-3*x^2 - 42*x - 99) * (T_s (m + 3) 3 2 4 + T_s (m + 3) 5 4 6) + (3*x^2 + 31*x + 59) * (T_s (m + 2) 1 0 2 + T_s (m + 2) 7 6 8) + (-4*x^2 - 56*x - 132) * (T_s (m + 2) 2 1 3 + T_s (m + 2) 6 5 7) + (9*x^2 + 93*x + 177) * (T_s (m + 2) 3 2 4 + T_s (m + 2) 5 4 6) + (-6*x^2 - 84*x - 198) * T_s (m + 2) 4 3 5 + (2*x^2 + 17*x + 26) * (T_s (m + 1) 0 (-1) 1 + T_s (m + 1) 8 7 9) + (-4*x^2 - 38*x - 25) * (T_s (m + 1) 1 0 2 + T_s (m + 1) 7 6 8) + (8*x^2 + 68*x + 104) * (T_s (m + 1) 2 1 3 + T_s (m + 1) 6 5 7) + (-7*x^2 - 44*x + 90) * (T_s (m + 1) 3 2 4 + T_s (m + 1) 5 4 6) + (12*x^2 + 102*x + 156) * T_s (m + 1) 4 3 5 + (x^2 + 3*x - 7) * (T_s m (-1) (-2) 0 + T_s m 9 8 10) + (-3*x^2 - 35*x - 32) * (T_s m 0 (-1) 1 + T_s m 8 7 9) + (2*x^2 + 6*x + 39) * (T_s m 1 0 2 + T_s m 7 6 8) + (-3*x^2 - 14*x + 169) * (T_s m 2 1 3 + T_s m 6 5 7) + (x^2 + 3*x + 152) * (T_s m 3 2 4 + T_s m 5 4 6) + (-2*x^2 + 14*x + 336) * T_s m 4 3 5 + (-x - 3) * R m 10 9 11 rfl rfl + (-1) * R m 9 8 10 rfl rfl + (-4*x - 4) * R m 8 7 9 rfl rfl + (5) * R m 7 6 8 rfl rfl + (25 - 5*x) * R m 6 5 7 rfl rfl + (30) * R m 5 4 6 rfl rfl + (80) * R m 4 3 5 rfl rfl + (50) * R m 3 2 4 rfl rfl + (5*x + 95) * R m 2 1 3 rfl rfl + (35) * R m 1 0 2 rfl rfl + (4*x + 52) * R m 0 (-1) 1 rfl rfl + (9) * R m (-1) (-2) 0 rfl rfl + (x + 11) * R m (-2) (-3) (-1) rfl rfl
