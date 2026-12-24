import OMAStatements.S_oeis_a318778

-- Problem: A318778: Number of different positions that an elementary sphinx can occupy in a sphinx of order n.
-- Upstream: formal-conjectures statements/oeis-a318778.lean:0 (declaration OMA.S_oeis_a318778.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P318778
open OMA.S_oeis_a318778 Finset

/-- The 12 orientations of the sphinx, translated so that the least `x` and the least `y` are 0.
Orientation `2 k + f` is `k` rotations followed by `f` reflections. -/

def O : Fin 12 → Finset Cell :=
  ![{(0,0,false),(0,0,true),(0,1,false),(1,0,false),(1,0,true),(2,0,false)},
    {(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(1,0,false)},
    {(0,1,true),(1,0,true),(1,1,false),(1,1,true),(1,2,false),(1,2,true)},
    {(0,1,true),(1,0,true),(1,1,false),(1,1,true),(2,1,false),(2,1,true)},
    {(0,1,true),(0,2,false),(1,0,false),(1,0,true),(1,1,false),(2,0,false)},
    {(0,1,false),(0,1,true),(0,2,false),(1,0,true),(1,1,false),(2,0,false)},
    {(0,1,true),(1,1,false),(1,1,true),(2,0,true),(2,1,false),(2,1,true)},
    {(0,2,true),(1,0,true),(1,1,false),(1,1,true),(1,2,false),(1,2,true)},
    {(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(1,1,false)},
    {(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,false),(2,0,false)},
    {(0,2,true),(1,1,true),(1,2,false),(1,2,true),(2,0,true),(2,1,false)},
    {(0,2,true),(1,1,true),(1,2,false),(2,0,true),(2,1,false),(2,1,true)}]

def off : Fin 12 → ℤ × ℤ :=
  ![(0,0),(0,0),(-2,0),(0,-2),(-3,0),(0,-3),(-3,-2),(-2,-3),(0,-3),(-3,0),(0,-3),(-3,0)]

lemma orient : ∀ i : Fin 12, ∃ (k : Fin 6) (f : Bool),
    (unitSphinx.image rot^[k.val]).image (if f then refl else id) = (O i).image (shift (off i)) := by
  decide

lemma kf_surj : ∀ (k : Fin 6) (f : Bool), ∃ i : Fin 12,
    (unitSphinx.image rot^[k.val]).image (if f then refl else id) = (O i).image (shift (off i)) := by
  decide

lemma O_norm : ∀ i : Fin 12, (∃ c ∈ O i, c.1 = 0) ∧ (∀ c ∈ O i, 0 ≤ c.1) ∧
    (∃ c ∈ O i, c.2.1 = 0) ∧ (∀ c ∈ O i, 0 ≤ c.2.1) := by
  decide

lemma O_inj : ∀ i j : Fin 12, O i = O j → i = j := by decide

lemma shift_shift (s t : ℤ × ℤ) (c : Cell) : shift t (shift s c) = shift (s + t) c := by
  simp [shift, add_assoc]

lemma shift_inj (t : ℤ × ℤ) : Function.Injective (shift t) := by
  rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
  simpa [shift] using h

lemma key_le {i j : Fin 12} {t t' : ℤ × ℤ}
    (h : (O i).image (shift t) = (O j).image (shift t')) : t'.1 ≤ t.1 ∧ t'.2 ≤ t.2 := by
  obtain ⟨⟨c, hc, hc0⟩, -, ⟨d, hd, hd0⟩, -⟩ := O_norm i
  have h1 : shift t c ∈ (O j).image (shift t') := h ▸ mem_image_of_mem _ hc
  have h2 : shift t d ∈ (O j).image (shift t') := h ▸ mem_image_of_mem _ hd
  obtain ⟨c', hc', e1⟩ := mem_image.mp h1
  obtain ⟨d', hd', e2⟩ := mem_image.mp h2
  have n1 := (O_norm j).2.1 c' hc'
  have n2 := (O_norm j).2.2.2 d' hd'
  have e1' := congrArg (·.1) e1
  have e2' := congrArg (·.2.1) e2
  simp only [shift] at e1' e2'
  constructor <;> omega

lemma key_inj {i j : Fin 12} {t t' : ℤ × ℤ}
    (h : (O i).image (shift t) = (O j).image (shift t')) : i = j ∧ t = t' := by
  have h1 := key_le h
  have h2 := key_le h.symm
  have ht : t = t' := Prod.ext (by omega) (by omega)
  subst ht
  exact ⟨O_inj i j (image_injective (shift_inj t) h), rfl⟩

lemma count_eq (n : ℕ) (Tn : Fin 12 → Finset (ℤ × ℤ))
    (h : ∀ i t, t ∈ Tn i ↔ ∀ c ∈ O i, inSphinx n (shift t c)) :
    a n = ∑ i, (Tn i).card := by
  have hset : {P : Finset Cell | IsPlacement n P}
      = ↑(univ.biUnion fun i => (Tn i).image fun t => (O i).image (shift t)) := by
    ext P
    rw [Set.mem_ofPred_eq, mem_coe]
    constructor
    · rintro ⟨⟨k, f, t, rfl⟩, hin⟩
      obtain ⟨i, ho⟩ := kf_surj k f
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨off i + t, ?_, ?_⟩⟩
      · rw [h]
        intro c hc
        apply hin
        rw [ho, image_image]
        exact mem_image.mpr ⟨c, hc, shift_shift _ _ _⟩
      · rw [ho, image_image]
        apply image_congr
        intro c _
        exact (shift_shift _ _ _).symm
    · intro hP
      obtain ⟨i, -, hP⟩ := mem_biUnion.mp hP
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hP
      obtain ⟨k, f, ho⟩ := orient i
      refine ⟨⟨k, f, t - off i, ?_⟩, ?_⟩
      · rw [ho, image_image]
        apply image_congr
        intro c _
        simp [shift_shift]
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
        exact (h i t).mp ht c0 hc0
  rw [a, hset, Set.ncard_coe_finset, card_biUnion]
  · apply sum_congr rfl
    intro i _
    apply card_image_of_injective
    intro t t' e
    exact (key_inj e).2
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro P h1 h2
    obtain ⟨t, -, rfl⟩ := mem_image.mp h1
    obtain ⟨t', -, e⟩ := mem_image.mp h2
    exact hij (key_inj e.symm).1

/-- Rows `y = l, …, l + k - 1`, row `y` holding the points `0 ≤ x ≤ C - y`. -/
noncomputable def G (l : ℤ) (k : ℕ) (C : ℤ) : Finset (ℤ × ℤ) :=
  (range k).biUnion fun j => (Icc 0 (C - l - j)).image fun x => (x, l + j)

lemma mem_G {l : ℤ} {k : ℕ} {C x y : ℤ} :
    (x, y) ∈ G l k C ↔ l ≤ y ∧ y < l + k ∧ 0 ≤ x ∧ x + y ≤ C := by
  simp only [G, mem_biUnion, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, x', ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(y - l).toNat, by omega, x, by omega, rfl, by omega⟩

lemma card_G (l : ℤ) (k : ℕ) (C : ℤ) :
    (G l k C).card = ∑ j ∈ range k, (C - l - j + 1).toNat := by
  rw [G, card_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Int.card_Icc, sub_zero]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    obtain ⟨_, -, e1⟩ := mem_image.mp h1
    obtain ⟨_, -, e2⟩ := mem_image.mp h2
    have := congrArg Prod.snd (e1.trans e2.symm)
    simp only at this
    omega

lemma two_card_G (l C : ℤ) : ∀ k : ℕ, (k = 0 ∨ l + k ≤ C + 2) →
    2 * ((G l k C).card : ℤ) = k * (2 * (C - l) - k + 3) := by
  intro k
  rw [card_G]
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have h' : l + (k + 1 : ℕ) ≤ C + 2 := by omega
    rw [sum_range_succ, Nat.cast_add, mul_add, ih (Or.inr (by omega)),
      Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

/-- The translations admitted by an orientation with parameters `a, s, c, e`. -/
noncomputable def Tf (a s c : ℤ) (e : Bool) (n : ℕ) : Finset (ℤ × ℤ) :=
  G 0 (n - 2) (3 * n - a) ∪ G (n - 2) 1 (s * n + c + n - 2)
    ∪ G (n - 1) (n - a + 2 : ℤ).toNat (2 * n - a)
    ∪ (if e then {((n : ℤ) - 1, (n : ℤ) - 1)} else ∅)

noncomputable def T (n : ℕ) : Fin 12 → Finset (ℤ × ℤ) :=
  ![Tf 3 2 (-1) true n, Tf 3 1 (-1) false n, Tf 5 1 (-3) false n, Tf 5 2 (-3) false n,
    Tf 3 1 (-1) false n, Tf 3 1 (-1) false n, Tf 5 2 (-3) false n, Tf 5 1 (-3) false n,
    Tf 3 1 (-1) false n, Tf 3 2 (-1) false n, Tf 5 1 (-3) false n, Tf 5 1 (-2) false n]

set_option maxHeartbeats 1000000 in
lemma mem_T (n : ℕ) (hn : 2 ≤ n) :
    ∀ i t, t ∈ T n i ↔ ∀ c ∈ O i, inSphinx n (shift t c) := by
  rintro i ⟨x, y⟩
  fin_cases i <;> simp [O, T, Tf, mem_G, inSphinx, shift] <;> omega

lemma two_card_Tf (a s c : ℤ) (e : Bool) (m : ℕ) (ha : a = 3 ∨ a = 5 := by omega)
    (hs : 0 ≤ s * (m + 2 : ℕ) + c + 1 := by push_cast; omega) :
    2 * ((Tf a s c e (m + 2)).card : ℤ) =
      m * (5 * m + 15 - 2 * a) + 2 * (s * (m + 2) + c + 1) + (m + 4 - a) * (m + 5 - a)
        + (if e then 2 else 0) := by
  rw [Tf, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · have h1 := two_card_G 0 (3 * (m + 2 : ℕ) - a) (m + 2 - 2) (Or.inr (by omega))
    have h2 := two_card_G ((m + 2 : ℕ) - 2) (s * (m + 2 : ℕ) + c + (m + 2 : ℕ) - 2) 1
      (Or.inr (by push_cast at hs ⊢; omega))
    have h3 := two_card_G ((m + 2 : ℕ) - 1) (2 * (m + 2 : ℕ) - a)
      ((m + 2 : ℕ) - a + 2 : ℤ).toNat (by omega)
    have h4 : (((if e then {(((m + 2 : ℕ) : ℤ) - 1, ((m + 2 : ℕ) : ℤ) - 1)} else ∅ :
        Finset (ℤ × ℤ)).card : ℕ) : ℤ) = if e then 1 else 0 := by
      cases e <;> simp
    have hk : ((((m + 2 : ℕ) - a + 2 : ℤ).toNat : ℕ) : ℤ) = m + 4 - a ∨ (m = 0 ∧ a = 5) := by
      omega
    have hm : ((m + 2 - 2 : ℕ) : ℤ) = m := by omega
    push_cast at h1 h2 h3 h4 hk hm ⊢
    rw [hm] at h1
    rcases hk with hk | ⟨rfl, rfl⟩
    · rw [hk] at h3
      cases e <;> simp only [if_true, if_false, Bool.false_eq_true] at h4 ⊢ <;>
        linear_combination h1 + h2 + h3 + 2 * h4
    · simp [G] at h2 ⊢
      cases e <;> simp at h4 ⊢ <;> omega
  all_goals
    rw [disjoint_left]
    rintro ⟨x, y⟩
    cases e <;> simp [mem_G] <;> omega

lemma sum_T (m : ℕ) :
    2 * ((∑ i, (T (m + 2) i).card : ℕ) : ℤ) = 72 * (m + 2) ^ 2 - 160 * (m + 2) + 88 := by
  have h1 := two_card_Tf 3 2 (-1) true m
  have h2 := two_card_Tf 3 1 (-1) false m
  have h3 := two_card_Tf 5 1 (-3) false m
  have h4 := two_card_Tf 5 2 (-3) false m
  have h5 := two_card_Tf 3 2 (-1) false m
  have h6 := two_card_Tf 5 1 (-2) false m
  simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 h3 h4 h5 h6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, T]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  linear_combination h1 + 4 * h2 + 3 * h3 + 2 * h4 + h5 + h6

def T1 : Fin 12 → Finset (ℤ × ℤ) := fun i => if i = 0 then {(0, 0)} else ∅

set_option maxHeartbeats 1000000 in
lemma mem_T1 : ∀ i t, t ∈ T1 i ↔ ∀ c ∈ O i, inSphinx 1 (shift t c) := by
  rintro i ⟨x, y⟩
  fin_cases i <;> simp [T1, O, inSphinx, shift] <;> omega

end OMA.P318778

open OMA.P318778 OMA.S_oeis_a318778 in
theorem OMA.solution : type_of% @OMA.S_oeis_a318778.main := by
  refine ⟨?_, ?_⟩
  · rw [count_eq 1 T1 mem_T1]
    decide
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [count_eq (m + 2) (T (m + 2)) (mem_T (m + 2) (by omega))]
    have := sum_T m
    push_cast at this ⊢
    linarith
