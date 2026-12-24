import OMAStatements.S_oeis_a269496
import Mathlib

namespace OMA.S_oeis_a269496_proof

open OMA.S_oeis_a269496 PowerSeries Classical

abbrev adj1 {q : ℕ} (x y : Fin q) : Prop :=
  x.val = y.val + 1 ∨ y.val = x.val + 1

def badPred {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) : Prop :=
  allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = false

def bad1 {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) : Prop :=
  x.2.1 = x.1 ∧ x.2.2.2.1 = x.2.2.1 ∧ adj1 x.1 x.2.2.1

def bad2 {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) : Prop :=
  x.2.1 = x.1 ∧ x.2.2.1 ≠ x.2.2.2.1 ∧ x.2.2.2.2 = x.2.2.2.1 ∧ adj1 x.1 x.2.2.2.1

def bad3 {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) : Prop :=
  x.2.1 ≠ x.1 ∧ x.2.2.1 = x.2.1 ∧ x.2.2.2.2 = x.2.2.2.1 ∧ adj1 x.2.1 x.2.2.2.1

lemma badPred_iff {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) :
    badPred x ↔ bad1 x ∨ bad2 x ∨ bad3 x := by
  rcases x with ⟨a, b, c, d, e⟩
  unfold badPred bad1 bad2 bad3 adj1
  dsimp only
  rcases eq_or_ne b a with rfl | h1 <;>
  rcases eq_or_ne c b with rfl | h2 <;>
  rcases eq_or_ne d c with rfl | h3 <;>
  rcases eq_or_ne e d with rfl | h4 <;>
  simp_all [repeats, allowed, Fin.ext_iff] <;>
  (constructor <;> intro h <;> omega)

lemma bad_disjoint {q : ℕ} (x : Fin q × Fin q × Fin q × Fin q × Fin q) :
    ¬ (bad1 x ∧ bad2 x) ∧ ¬ (bad1 x ∧ bad3 x) ∧ ¬ (bad2 x ∧ bad3 x) := by
  unfold bad1 bad2 bad3
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨hA, hB⟩
  · exact hB.2.1 hA.2.1.symm
  · exact hB.1 hA.1
  · exact hB.1 hA.1

lemma card_adj1 (n : ℕ) :
    Fintype.card { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 } = 2 * n := by
  have e1 : { p : Fin (n + 1) × Fin (n + 1) // p.1.val = p.2.val + 1 } ≃ Fin n :=
    { toFun := fun p => ⟨p.1.2.val, by have := p.1.1.isLt; omega⟩
      invFun := fun i => ⟨(i.succ, i.castSucc), by simp⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ => by
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> dsimp only at h ⊢ <;>
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
      right_inv := fun i => by ext; rfl }
  have hc1 : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1.val = p.2.val + 1 } = n := by
    rw [Fintype.card_congr e1, Fintype.card_fin]
  have hc2 : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.2.val = p.1.val + 1 } = n :=
    (Fintype.card_congr ((Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl)).trans hc1
  have hdisj : Disjoint (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val = p.2.val + 1)
      (fun p => p.2.val = p.1.val + 1) :=
    fun _ h1 h2 x hx => by have := h1 x hx; have := h2 x hx; dsimp only at *; omega
  have hor : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1.val = p.2.val + 1 ∨ p.2.val = p.1.val + 1 } = 2 * n := by
    rw [Fintype.card_subtype_or_disjoint _ _ hdisj, hc1, hc2]
    omega
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans hor

lemma card_ne_fin (n : ℕ) (d : Fin (n + 1)) :
    Fintype.card { c : Fin (n + 1) // c ≠ d } = n := by
  have h := Fintype.card_subtype_compl (fun c : Fin (n + 1) => c = d)
  have heq : Fintype.card { c : Fin (n + 1) // c = d } = 1 := by
    let e : { c : Fin (n + 1) // c = d } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨d, rfl⟩
        left_inv := fun ⟨c, hc⟩ => Subtype.ext hc.symm
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]
  rw [Fintype.card_fin, heq] at h
  exact h

lemma card_bad1 (n : ℕ) :
    Fintype.card { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad1 x } =
      2 * n * (n + 1) := by
  let e : { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad1 x } ≃
      { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 } × Fin (n + 1) :=
    { toFun := fun ⟨x, hx⟩ => (⟨(x.1, x.2.2.1), hx.2.2⟩, x.2.2.2.2)
      invFun := fun ⟨p, e⟩ => ⟨(p.1.1, p.1.1, p.1.2, p.1.2, e), ⟨rfl, rfl, p.2⟩⟩
      left_inv := fun ⟨⟨a, b, c, d, e⟩, ⟨h1, h2, _⟩⟩ => by
        apply Subtype.ext; dsimp only at h1 h2 ⊢; rw [h1, h2]
      right_inv := fun ⟨⟨p, hp⟩, e⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, card_adj1, Fintype.card_fin]

lemma card_bad2 (n : ℕ) :
    Fintype.card { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad2 x } =
      2 * n * n := by
  let e : { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad2 x } ≃
      (Σ p : { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 }, { c : Fin (n + 1) // c ≠ p.1.2 }) :=
    { toFun := fun ⟨x, hx⟩ => ⟨⟨(x.1, x.2.2.2.1), hx.2.2.2⟩, ⟨x.2.2.1, hx.2.1⟩⟩
      invFun := fun ⟨p, c⟩ => ⟨(p.1.1, p.1.1, c.1, p.1.2, p.1.2), ⟨rfl, c.2, rfl, p.2⟩⟩
      left_inv := fun ⟨⟨a, b, c, d, e⟩, ⟨h1, h2, h3, _⟩⟩ => by
        apply Subtype.ext; dsimp only at h1 h2 h3 ⊢; rw [h1, h3]
      right_inv := fun ⟨⟨p, hp⟩, c⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [card_ne_fin, Finset.sum_const, Finset.card_univ, card_adj1, smul_eq_mul]

lemma card_bad3 (n : ℕ) :
    Fintype.card { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad3 x } =
      2 * n * n := by
  let e : { x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // bad3 x } ≃
      (Σ p : { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 }, { a : Fin (n + 1) // a ≠ p.1.1 }) :=
    { toFun := fun ⟨x, hx⟩ => ⟨⟨(x.2.1, x.2.2.2.1), hx.2.2.2⟩, ⟨x.1, hx.1.symm⟩⟩
      invFun := fun ⟨p, a⟩ => ⟨(a.1, p.1.1, p.1.1, p.1.2, p.1.2), ⟨a.2.symm, rfl, rfl, p.2⟩⟩
      left_inv := fun ⟨⟨a, b, c, d, e⟩, ⟨h1, h2, h3, _⟩⟩ => by
        apply Subtype.ext; dsimp only at h1 h2 h3 ⊢; rw [h2, h3]
      right_inv := fun ⟨⟨p, hp⟩, a⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [card_ne_fin, Finset.sum_const, Finset.card_univ, card_adj1, smul_eq_mul]

lemma count_eq (n : ℕ) :
    count n = (n : ℚ) ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1 := by
  let W := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
  have hsum : count n = (Fintype.card { x : W // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } : ℚ) := by
    unfold count
    have heq : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        ∑ d : Fin (n + 1), ∑ e : Fin (n + 1),
          if allowed (repeats a b c d e) then (1 : ℚ) else 0) =
        ∑ x : W, if allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true then (1 : ℚ) else 0 := by
      dsimp only [W]
      simp only [Fintype.sum_prod_type]
    rw [heq, Finset.sum_boole, Fintype.card_subtype]
  have hcompl := Fintype.card_subtype_compl (fun x : W => allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true)
  have hW : Fintype.card W = (n + 1) ^ 5 := by
    simp [W, Fintype.card_prod, Fintype.card_fin]
    ring
  have hbad_eq : Fintype.card { x : W // ¬ allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } =
      Fintype.card { x : W // badPred x } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [badPred])
  have hd1 : Disjoint (bad1 : W → Prop) (fun x => bad2 x ∨ bad3 x) :=
    fun _ h1 h2 x hx => by
      have := bad_disjoint x; have := h1 x hx; have := h2 x hx; tauto
  have hd2 : Disjoint (bad2 : W → Prop) bad3 :=
    fun _ h1 h2 x hx => by
      have := bad_disjoint x; have := h1 x hx; have := h2 x hx; tauto
  have hbad_sum : Fintype.card { x : W // badPred x } =
      Fintype.card { x : W // bad1 x } + Fintype.card { x : W // bad2 x } + Fintype.card { x : W // bad3 x } := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => badPred_iff x)),
      Fintype.card_subtype_or_disjoint _ _ hd1, Fintype.card_subtype_or_disjoint _ _ hd2]
    ring
  rw [hbad_eq, hbad_sum, card_bad1, card_bad2, card_bad3, hW] at hcompl
  have hgood_le : Fintype.card { x : W // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } ≤ (n + 1) ^ 5 := by
    rw [← hW]
    exact Fintype.card_subtype_le _
  have hnat : Fintype.card { x : W // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } +
      (2 * n * (n + 1) + 2 * n * n + 2 * n * n) = (n + 1) ^ 5 := by
    omega
  have hq : (Fintype.card { x : W // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } : ℚ) +
      (2 * (n : ℚ) * (n + 1) + 2 * n * n + 2 * n * n) = (n + 1 : ℚ) ^ 5 := by
    exact_mod_cast hnat
  rw [hsum]
  linarith [hq]

lemma terms_recurrence (n : ℕ) :
    terms (n + 7) = 6 * terms (n + 6) - 15 * terms (n + 5) +
      20 * terms (n + 4) - 15 * terms (n + 3) + 6 * terms (n + 2) - terms (n + 1) := by
  simp only [terms, count_eq]
  push_cast
  ring

lemma gf_eq :
    (1 - X) ^ 6 * mk terms = (X * (24 + 71 * X + 34 * X ^ 2 - 18 * X ^ 3 + 10 * X ^ 4 - X ^ 5) :
      PowerSeries ℚ) := by
  have hpoly : (1 - X : PowerSeries ℚ) ^ 6 * mk terms =
      mk terms - C 6 * (X ^ 1 * mk terms) + C 15 * (X ^ 2 * mk terms) -
      C 20 * (X ^ 3 * mk terms) + C 15 * (X ^ 4 * mk terms) -
      C 6 * (X ^ 5 * mk terms) + X ^ 6 * mk terms := by
    simp only [map_ofNat]
    ring
  have hrhs : (X * (24 + 71 * X + 34 * X ^ 2 - 18 * X ^ 3 + 10 * X ^ 4 - X ^ 5) : PowerSeries ℚ) =
      C 24 * X ^ 1 + C 71 * X ^ 2 + C 34 * X ^ 3 - C 18 * X ^ 4 + C 10 * X ^ 5 - X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hpoly, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | m
  rotate_right
  · have hr := terms_recurrence m
    simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero, Nat.reduceSubDiff]
    rw [show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 7 by omega]
    linarith [hr]
  all_goals simp [terms, count_eq] <;> norm_num

theorem main_proof :
    (∀ n : ℕ, count n = (n : ℚ) ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1) ∧
    (∀ n : ℕ, terms (n + 7) = 6 * terms (n + 6) - 15 * terms (n + 5) +
      20 * terms (n + 4) - 15 * terms (n + 3) + 6 * terms (n + 2) - terms (n + 1)) ∧
    (1 - X) ^ 6 * mk terms = (X * (24 + 71 * X + 34 * X ^ 2 - 18 * X ^ 3 + 10 * X ^ 4 - X ^ 5) :
      PowerSeries ℚ) :=
  ⟨count_eq, terms_recurrence, gf_eq⟩

end OMA.S_oeis_a269496_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a269496.main :=
  OMA.S_oeis_a269496_proof.main_proof
