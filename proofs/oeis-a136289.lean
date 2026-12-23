import OMAStatements.S_oeis_a136289
import Mathlib

/-!
Proof of the four conjectured formulas of OEIS A136289 (pennies added at generation `n`).
Credit: the entry records an argument of Charlie Neder (Jun 22 2018).

Barycentric triple of a lattice point `c` has spread `ok s c` (max minus min at most `s`).
`placed n` is the set of spread at most `n + 1`, so generation `n + 1` is the ring of spread
`n + 2`. The ring is three rotated copies of one piece of two segments.
-/

namespace A136289Proof

open OMA.S_oeis_a136289

abbrev ok (s : ℤ) (c : ℤ × ℤ) : Prop :=
  c.1 - c.2 ≤ s ∧ c.2 - c.1 ≤ s ∧ c.1 - (1 - c.1 - c.2) ≤ s ∧ (1 - c.1 - c.2) - c.1 ≤ s ∧
    c.2 - (1 - c.1 - c.2) ≤ s ∧ (1 - c.1 - c.2) - c.2 ≤ s

theorem key (s x y : ℤ) (hs : 1 ≤ s) (h : ¬ ok s (x, y)) :
    2 ≤ (nbrs (x, y)).countP (fun e => decide (ok s e)) ↔ ok (s + 1) (x, y) := by
  simp only [nbrs, List.countP_cons, List.countP_nil, decide_eq_true_eq, ok] at *
  constructor
  · intro h2; split_ifs at h2 <;> omega
  · intro h2; split_ifs <;> (try constructorm* _ ∧ _) <;> omega

theorem nb (c e : ℤ × ℤ) (h : e ∈ nbrs c) : c ∈ nbrs e := by
  obtain ⟨x, y⟩ := c; obtain ⟨u, v⟩ := e; simp [nbrs] at h ⊢; omega

theorem mem_placed : ∀ (n : ℕ) (c : ℤ × ℤ), c ∈ placed n ↔ ok ((n : ℤ) + 1) c
  | 0, ⟨x, y⟩ => by simp [placed, ok] <;> omega
  | n + 1, ⟨x, y⟩ => by
    have ih := mem_placed n
    simp only [placed, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      List.mem_toFinset, ih]
    push_cast
    by_cases h0 : ok ((n : ℤ) + 1) (x, y)
    · refine iff_of_true (Or.inl h0) ?_
      simp only [ok] at h0 ⊢; omega
    · have k := key _ x y (by omega) h0
      constructor
      · rintro (h | h)
        · exact absurd h h0
        · exact k.1 h.2.2
      · intro h
        right
        have h3 : 0 < (nbrs (x, y)).countP (fun e => decide (ok ((n : ℤ) + 1) e)) := by
          have := k.2 h; omega
        obtain ⟨e, he, hok⟩ := List.countP_pos_iff.1 h3
        exact ⟨⟨e, of_decide_eq_true hok, nb _ _ he⟩, h0, k.2 h⟩

noncomputable def I1 (s : ℤ) : Finset ℤ := Finset.Icc ((1 + s) / 3 + 1) ((1 + 2 * s) / 3)
noncomputable def I2 (s : ℤ) : Finset ℤ := Finset.Icc ((s + 3) / 3) ((2 * s) / 3)

def rot (c : ℤ × ℤ) : ℤ × ℤ := (c.2, 1 - c.1 - c.2)

theorem rot3 (c : ℤ × ℤ) : rot (rot (rot c)) = c := by
  obtain ⟨x, y⟩ := c; simp only [rot, Prod.mk.injEq]; omega

theorem rot_inj : Function.Injective rot :=
  Function.LeftInverse.injective (g := fun c => rot (rot c)) rot3

theorem rot2_inj : Function.Injective (fun c : ℤ × ℤ => rot (rot c)) :=
  Function.LeftInverse.injective (g := rot) rot3

theorem inj1 (s : ℤ) : Function.Injective (fun t : ℤ => (t, t - s)) := fun _ _ h => congrArg Prod.fst h

theorem inj2 (s : ℤ) : Function.Injective (fun t : ℤ => (t, 1 - 2 * t + s)) :=
  fun _ _ h => congrArg Prod.fst h

noncomputable def P (s : ℤ) : Finset (ℤ × ℤ) :=
  (I1 s).image (fun t => (t, t - s)) ∪ (I2 s).image (fun t => (t, 1 - 2 * t + s))

noncomputable def U (s : ℤ) : Finset (ℤ × ℤ) := P s ∪ (P s).image rot ∪ (P s).image (fun c => rot (rot c))

theorem memA (s : ℤ) (c : ℤ × ℤ) : c ∈ (I1 s).image (fun t => (t, t - s)) ↔
    c.1 ∈ I1 s ∧ c.2 = c.1 - s := by
  obtain ⟨x, y⟩ := c
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ht, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.2 ⟨x, h1, by dsimp only at h2 ⊢; rw [h2]⟩

theorem memB (s : ℤ) (c : ℤ × ℤ) : c ∈ (I2 s).image (fun t => (t, 1 - 2 * t + s)) ↔
    c.1 ∈ I2 s ∧ c.2 = 1 - 2 * c.1 + s := by
  obtain ⟨x, y⟩ := c
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ht, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.2 ⟨x, h1, by dsimp only at h2 ⊢; rw [h2]⟩

theorem memP (s : ℤ) (c : ℤ × ℤ) : c ∈ P s ↔
    (c.1 ∈ I1 s ∧ c.2 = c.1 - s) ∨ (c.1 ∈ I2 s ∧ c.2 = 1 - 2 * c.1 + s) := by
  rw [P, Finset.mem_union, memA, memB]

theorem mA (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : c ∈ I.image rot ↔ rot (rot c) ∈ I :=
  ⟨fun h => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h; rwa [rot3],
    fun h => Finset.mem_image.2 ⟨rot (rot c), h, rot3 c⟩⟩

theorem mB (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : c ∈ I.image (fun c => rot (rot c)) ↔ rot c ∈ I :=
  ⟨fun h => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h; simpa [rot3] using ha,
    fun h => Finset.mem_image.2 ⟨rot c, h, rot3 c⟩⟩

theorem ring_iff (m : ℤ) (hm : 0 ≤ m) (c : ℤ × ℤ) :
    (ok (m + 1) c ∧ ¬ ok m c) ↔ c ∈ U (m + 1) := by
  obtain ⟨x, y⟩ := c
  rw [U, Finset.mem_union, Finset.mem_union, mA, mB]
  simp only [memP, I1, I2, Finset.mem_Icc, rot, ok]
  omega

theorem cardP (s : ℤ) : (P s).card = (I1 s).card + (I2 s).card := by
  rw [P, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (inj1 s),
    Finset.card_image_of_injective _ (inj2 s)]
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  rw [memA] at h1
  rw [memB] at h2
  simp only [I1, I2, Finset.mem_Icc] at h1 h2
  omega

theorem cardU (s : ℤ) : (U s).card = 3 * ((I1 s).card + (I2 s).card) := by
  rw [U, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ rot_inj, Finset.card_image_of_injective _ rot2_inj, cardP]
  · ring
  all_goals
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, mA, mB] at h1 h2
    simp only [memP, I1, I2, Finset.mem_Icc, rot] at h1 h2
    omega

theorem setD (n : ℕ) : placed (n + 1) \ placed n = U ((n : ℤ) + 1 + 1) := by
  ext c
  rw [Finset.mem_sdiff, mem_placed, mem_placed]
  push_cast
  exact ring_iff _ (by omega) c

theorem a_succ (n : ℕ) : a (n + 1) = 3 * ((I1 ((n : ℤ) + 1 + 1)).card + (I2 ((n : ℤ) + 1 + 1)).card) := by
  rw [a, setD, cardU]

theorem a_closed (n : ℕ) : a n = 3 * (2 * n / 3) + 3 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [a_succ, I1, I2, Int.card_Icc, Int.card_Icc]
    obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩ <;>
    · subst h
      push_cast
      omega

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2)) =
      3 * (1 + X ^ 2) := by
  have hp : ((1 : ℤ⟦X⟧) - X) ^ 2 * (1 + X + X ^ 2) = 1 - X ^ 1 - X ^ 3 + X ^ 4 := by ring
  rw [hp]
  have hl : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X ^ 1 - X ^ 3 + X ^ 4) =
      PowerSeries.mk (fun n => (a n : ℤ)) - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1 -
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3 + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4 := by
    ring
  have hr : (3 : ℤ⟦X⟧) * (1 + X ^ 2) = 1 + 1 + 1 + X ^ 2 + X ^ 2 + X ^ 2 := by ring
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, a_closed]
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩ <;>
  · subst h
    split_ifs <;> first | contradiction | omega

theorem floor_part (n : ℕ) : (a n : ℤ) = 3 * ⌊(2 * n : ℝ) / 3⌋ + 3 := by
  have hf : ⌊(2 * n : ℝ) / 3⌋ = ((2 * n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : ((2 * n / 3 : ℕ) : ℝ) * 3 ≤ 2 * n := by
      exact_mod_cast (by omega : (2 * n / 3) * 3 ≤ 2 * n)
    have h2 : (2 * n : ℝ) < ((2 * n / 3 : ℕ) : ℝ) * 3 + 3 := by
      exact_mod_cast (by omega : 2 * n < (2 * n / 3) * 3 + 3)
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      linarith
    · rw [div_lt_iff₀ (by norm_num)]
      linarith
  rw [hf, a_closed]
  push_cast
  ring

theorem sin_part (n : ℕ) : (a n : ℝ) =
    2 * ((n : ℝ) + 1 + Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [a_closed]
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  · subst h
    have e : 2 * (3 * q) / 3 = 2 * q := by omega
    have ang : 2 * (((3 * q : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (Real.pi - Real.pi / 3) + (q : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    field_simp
    push_cast
    ring
  · subst h
    have e : 2 * (3 * q + 1) / 3 = 2 * q := by omega
    have ang : 2 * (((3 * q + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (Real.pi / 3 + Real.pi) + (q : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
    field_simp
    push_cast
    ring
  · subst h
    have e : 2 * (3 * q + 2) / 3 = 2 * q + 1 := by omega
    have ang : 2 * (((3 * q + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    push_cast
    ring

end A136289Proof

open OMA.S_oeis_a136289 A136289Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a136289.main := by
  refine ⟨?_, gf, ?_, floor_part, sin_part⟩
  · intro n hn
    rw [a_closed, a_closed]
    omega
  · intro n
    rw [a_closed]
    omega
