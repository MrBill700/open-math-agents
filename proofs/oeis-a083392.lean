import OMAStatements.S_oeis_a083392
import Mathlib

namespace A083392

open OMA.S_oeis_a083392

def G0 (r j : ℕ) : ℤ := (((r - j) + (j - r) + 1) / 2 : ℕ)

def G1 (r j : ℕ) : ℤ :=
  if r = 0 then (((j + 1) / 2 : ℕ) : ℤ) else
    if j < r then ((r - j : ℕ) : ℤ) else ((j - r + 1 : ℕ) : ℤ)

def G2 (r j : ℕ) : ℤ :=
  if r = 0 then (((j + 1) / 2 : ℕ) : ℤ) else
    if r = 1 then ((((1 - j) + (j - 1) + 1) / 2 : ℕ) : ℤ) else
      if j + 1 < r then 1 else if j + 1 = r then 0 else -1

def G3 (r j : ℕ) : ℤ :=
  if r = 0 then (((j + 1) / 2 : ℕ) : ℤ) else
    if r = 1 then ((((1 - j) + (j - 1) + 1) / 2 : ℕ) : ℤ) else
      if r = 2 then (if j < 1 then 1 else if j = 1 then 0 else -1) else
        if j + 2 = r ∨ j + 1 = r then 1 else 0

def G4 (r j : ℕ) : ℤ :=
  if r = 0 then (if j % 2 = 1 then (((j + 1) / 2 : ℕ) : ℤ) else 0) else
    if r = 1 then (if j % 2 = 0 then ((j / 2 + 1 : ℕ) : ℤ) else -1) else
      if r = 2 then (if j = 0 then 1 else if j % 2 = 1 then -1 else 0) else
        if j + 2 = r then 1 else 0

def G5 (p r j : ℕ) : ℤ :=
  if r = 0 then (if j = 0 then 1 else 0) else
    if r = p + 1 then (if j % 2 = 1 then (((j + 1) / 2 : ℕ) : ℤ) else 0) else
      if r = p + 2 then (if j % 2 = 0 then ((j / 2 + 1 : ℕ) : ℤ) else 0) else
        if j = r then 1 else 0

abbrev M (p : ℕ) (G : ℕ → ℕ → ℤ) : Matrix (Fin (p+3)) (Fin (p+3)) ℤ :=
  Matrix.of fun i j => G i j

abbrev R (p : ℕ) : Matrix (Fin (p+3)) (Fin (p+3)) ℤ :=
  ((M p G4).submatrix (finRotate (p+3)) id).submatrix (finRotate (p+3)) id

abbrev sw (p : ℕ) : Equiv.Perm (Fin (p+3)) := Equiv.swap ⟨p+1, by omega⟩ ⟨p+2, by omega⟩

lemma rs {p : ℕ} (c : ℕ → ℤ) (A B : ℕ → ℕ → ℤ)
    (h0 : ∀ j < p+3, A 0 j = B 0 j)
    (h : ∀ i < p+2, ∀ j < p+3, A (i+1) j = B (i+1) j + c i * A i j) :
    (M p A).det = (M p B).det := by
  exact Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun i : Fin (p+2) => c i)
    (fun j => by simpa [M] using h0 j j.isLt) (fun i j => by simpa [M] using h i i.isLt j j.isLt)

lemma stepA (p : ℕ) : (toeplitz (p+3)).det = (M p G1).det :=
  rs (p := p) (fun _ => -1) G0 G1 (fun j _ => by unfold G0 G1; omega)
    (fun i _ j _ => by unfold G0 G1; omega)

lemma stepB (p : ℕ) : (M p G1).det = (M p G2).det :=
  rs (fun _ => 1) G1 G2 (fun j _ => by unfold G1 G2; omega)
    (fun i _ j _ => by unfold G1 G2; omega)

lemma stepC (p : ℕ) : (M p G2).det = (M p G3).det := by
  refine rs (fun i => if i < 2 then 0 else 1) G2 G3 (fun j _ => by unfold G2 G3; omega) ?_
  intro i _ j _
  split_ifs <;> unfold G2 G3 <;> omega

lemma stepD (p : ℕ) : (M p G3).det = (M p G4).det := by
  rw [← Matrix.det_transpose (M p G3), ← Matrix.det_transpose (M p G4)]
  exact (rs (p := p) (fun _ => -1) (fun i j => G4 j i) (fun i j => G3 j i)
    (fun j _ => by unfold G3 G4; omega) (fun i _ j _ => by unfold G3 G4; omega)).symm

lemma rot_val (k : ℕ) (i : Fin (k+1)) :
    ((finRotate (k+1)) i).val = if i.val = k then 0 else i.val + 1 := by
  rw [coe_finRotate]
  by_cases h : i = Fin.last k
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
  · have h' : i.val ≠ k := fun hh => h (Fin.ext hh)
    rw [if_neg h, if_neg h']

lemma rot2_val (p : ℕ) (i : Fin (p+3)) :
    ((finRotate (p+3)) ((finRotate (p+3)) i)).val =
      if i.val = p + 1 then 0 else if i.val = p + 2 then 1 else i.val + 2 := by
  have hi := i.isLt
  rw [rot_val (p+2), rot_val (p+2)]
  split_ifs <;> omega

lemma stepE (p : ℕ) : (M p G4).det = (R p).det := by
  rw [Matrix.det_permute, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (p+3))) with h | h <;> simp [h]

lemma stepF (p : ℕ) : (R p).det = (M p (G5 p)).det := by
  rw [← Matrix.det_transpose (R p), ← Matrix.det_transpose (M p (G5 p))]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun j : Fin (p+3) => if j.val = 0 then (0 : ℤ) else if j.val % 2 = 1 then -1 else 0) 0
  · simp
  · intro j i
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Fin.val_zero]
    have hs := rot2_val p i
    have hi := i.isLt
    have hj := j.isLt
    generalize ((finRotate (p+3)) ((finRotate (p+3)) i)).val = s at hs ⊢
    have hs' : (i.val = p + 1 ∧ s = 0) ∨ (i.val = p + 2 ∧ s = 1) ∨
        (i.val ≠ p + 1 ∧ i.val ≠ p + 2 ∧ s = i.val + 2) := by
      rw [hs]
      split_ifs <;> omega
    clear hs
    split_ifs <;> unfold G4 G5 <;> omega

lemma tri_even (p : ℕ) (hp : p % 2 = 0) :
    (M p (G5 p)).det =
      (((p + 2) / 2 : ℕ) : ℤ) * (((p + 2) / 2 + 1 : ℕ) : ℤ) := by
  have htri : (M p (G5 p)).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    rw [M, Matrix.of_apply]
    unfold G5
    omega
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [M, Matrix.of_apply]
  rw [Fin.prod_univ_eq_prod_range (fun k => G5 p k k) (p+3), Finset.prod_range_succ,
    Finset.prod_range_succ]
  have h1 : ∀ k ∈ Finset.range (p+1), G5 p k k = 1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold G5
    omega
  have e1 : G5 p (p+1) (p+1) = (((p + 2) / 2 : ℕ) : ℤ) := by
    unfold G5
    omega
  have e2 : G5 p (p+2) (p+2) = (((p + 2) / 2 + 1 : ℕ) : ℤ) := by
    unfold G5
    omega
  rw [Finset.prod_eq_one h1, one_mul, e1, e2]

lemma swap_val (p : ℕ) (i : Fin (p+3)) :
    (sw p i).val = if i.val = p + 1 then p + 2 else if i.val = p + 2 then p + 1 else i.val := by
  unfold sw
  rw [Equiv.swap_apply_def]
  by_cases h1 : i = ⟨p+1, by omega⟩
  · rw [if_pos h1, if_pos (by rw [h1])]
  · have h1' : i.val ≠ p + 1 := fun hh => h1 (Fin.ext hh)
    rw [if_neg h1, if_neg h1']
    by_cases h2 : i = ⟨p+2, by omega⟩
    · rw [if_pos h2, if_pos (by rw [h2])]
    · have h2' : i.val ≠ p + 2 := fun hh => h2 (Fin.ext hh)
      rw [if_neg h2, if_neg h2']

lemma tri_odd (p : ℕ) (hp : p % 2 = 1) :
    (M p (G5 p)).det =
      -((((p + 1) / 2 + 1 : ℕ) : ℤ) * (((p + 3) / 2 : ℕ) : ℤ)) := by
  have hne : (⟨p+1, by omega⟩ : Fin (p+3)) ≠ ⟨p+2, by omega⟩ := by simp [Fin.ext_iff]
  have hperm := Matrix.det_permute (sw p) (M p (G5 p))
  unfold sw at hperm
  rw [Equiv.Perm.sign_swap hne] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
  have htri : ((M p (G5 p)).submatrix (sw p) id).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    rw [Matrix.submatrix_apply, M, Matrix.of_apply]
    have hs := swap_val p i
    generalize (sw p i).val = s at hs ⊢
    have hs' : (i.val = p + 1 ∧ s = p + 2) ∨ (i.val = p + 2 ∧ s = p + 1) ∨
        (i.val ≠ p + 1 ∧ i.val ≠ p + 2 ∧ s = i.val) := by
      rw [hs]
      split_ifs <;> omega
    clear hs
    simp only [id_eq]
    unfold G5
    omega
  have hdet := Matrix.det_of_isLowerTriangular _ htri
  simp only [Matrix.submatrix_apply, M, Matrix.of_apply, id_eq, swap_val] at hdet
  rw [Fin.prod_univ_eq_prod_range
    (fun k => G5 p (if k = p + 1 then p + 2 else if k = p + 2 then p + 1 else k) k) (p+3),
    Finset.prod_range_succ, Finset.prod_range_succ] at hdet
  have h1 : ∀ k ∈ Finset.range (p+1),
      G5 p (if k = p + 1 then p + 2 else if k = p + 2 then p + 1 else k) k = 1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [if_neg (show ¬ k = p + 1 by omega), if_neg (show ¬ k = p + 2 by omega)]
    unfold G5
    omega
  have e1 : G5 p (if p + 1 = p + 1 then p + 2 else if p + 1 = p + 2 then p + 1 else p + 1)
      (p + 1) = (((p + 1) / 2 + 1 : ℕ) : ℤ) := by
    rw [if_pos rfl]
    unfold G5
    omega
  have e2 : G5 p (if p + 2 = p + 1 then p + 2 else if p + 2 = p + 2 then p + 1 else p + 2)
      (p + 2) = (((p + 3) / 2 : ℕ) : ℤ) := by
    rw [if_neg (show ¬ p + 2 = p + 1 by omega), if_pos rfl]
    unfold G5
    omega
  rw [Finset.prod_eq_one h1, one_mul, e1, e2] at hdet
  linarith

lemma T2 (i : ℕ) : 2 * ((i * (i + 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (i + 1) := by
  have h : 2 * (i * (i + 1) / 2) = i * (i + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self i)
  exact_mod_cast h

lemma a_form (m : ℕ) : 8 * a m = (-1 : ℤ) ^ m * (2 * (m : ℤ) ^ 2 + 4 * m + 1) - 1 := by
  induction m with
  | zero => simp [a]
  | succ m ih =>
    have t := T2 (m + 1)
    simp only [Nat.cast_add, Nat.cast_one] at t
    unfold a at ih ⊢
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination ih - 4 * (-1 : ℤ) ^ m * t


end A083392

open OMA.S_oeis_a083392

theorem OMA.solution : type_of% @OMA.S_oeis_a083392.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | _ | p
  · simp [toeplitz, a]
  · simp [toeplitz, a, Matrix.det_fin_two, Finset.sum_range_succ]
  · show (toeplitz (p + 3)).det = a (p + 2)
    rw [A083392.stepA, A083392.stepB, A083392.stepC, A083392.stepD, A083392.stepE,
      A083392.stepF]
    have h := A083392.a_form (p + 2)
    rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
    · have s : (-1 : ℤ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
      rw [A083392.tri_even (2 * k) (by omega), show (2 * k + 2) / 2 = k + 1 by omega]
      rw [s] at h
      push_cast at h ⊢
      linarith
    · have s : (-1 : ℤ) ^ (2 * k + 1 + 2) = -1 := Odd.neg_one_pow ⟨k + 1, by ring⟩
      rw [A083392.tri_odd (2 * k + 1) (by omega), show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega,
        show (2 * k + 1 + 3) / 2 = k + 2 by omega]
      rw [s] at h
      push_cast at h ⊢
      linarith
