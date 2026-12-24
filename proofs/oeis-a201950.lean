import OMAStatements.S_oeis_a201950
import Mathlib

open Finset Function Fin Fintype Polynomial
namespace OMA.S_oeis_a201950

open Polynomial BigOperators

private def insertZero {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) where
  toFun := p.succAboveCases 0 (fun j => (π j).succ)
  invFun := cases p (fun j => p.succAbove (π.symm j))
  left_inv x := by
    refine p.succAboveCases ?_ ?_ x <;> simp
  right_inv y := by
    refine cases ?_ ?_ y <;> simp

@[simp]
private lemma insertZero_self {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))) :
    insertZero p π p = 0 := by
  simp [insertZero]

@[simp]
private lemma insertZero_succAbove {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1)))
    (j : Fin (n + 1)) :
    insertZero p π (p.succAbove j) = (π j).succ := by
  simp [insertZero]

@[simp]
private lemma insertZero_symm_zero {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))) :
    (insertZero p π).symm 0 = p := by
  simp [insertZero]

private noncomputable def permInsertEquiv (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) × Fin (n + 2) ≃ Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (fun x => insertZero x.2 x.1) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
      exact (Nat.mul_comm _ _).trans (Nat.factorial_succ (n + 1)).symm⟩
    rintro ⟨π₁, p₁⟩ ⟨π₂, p₂⟩ h
    obtain rfl : p₁ = p₂ := by
      simpa using congrArg (fun σ : Equiv.Perm (Fin (n + 2)) => σ.symm 0) h
    congr 1
    refine Equiv.ext fun j => ?_
    simpa using congrArg (fun σ : Equiv.Perm (Fin (n + 2)) => σ (p₁.succAbove j)) h

private lemma lr_ins {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))) :
    lrMaxCount (insertZero p π) = lrMaxCount π + if p = 0 then 1 else 0 := by
  unfold lrMaxCount
  simp only [card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    simp [Fin.forall_iff_succAbove p, Fin.succAbove_lt_succAbove_iff]
  · by_cases hp : p = 0
    · simp [hp]
    · rw [if_neg hp, if_neg]
      exact fun h => by simpa using h 0 (Fin.pos_of_ne_zero hp)

private lemma rl_ins {n : ℕ} (p : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))) :
    rlMaxCount (insertZero p π) = rlMaxCount π + if p = last (n + 1) then 1 else 0 := by
  unfold rlMaxCount
  simp only [card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    simp [Fin.forall_iff_succAbove p, Fin.succAbove_lt_succAbove_iff]
  · by_cases hp : p = last (n + 1)
    · simp [hp, Fin.le_last]
    · rw [if_neg hp, if_neg]
      exact fun h => by simpa using h (last (n + 1)) (lt_of_le_of_ne (le_last p) hp)

private lemma bound {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    rlMaxCount σ ≤ lrMaxCount σ + n := by
  have h1 : rlMaxCount σ ≤ n + 1 := (card_filter_le _ _).trans (by simp)
  have h2 : 0 < lrMaxCount σ := card_pos.2 ⟨0, by simp⟩
  omega

private lemma genPoly_eq :
    ∀ n : ℕ,
      (∑ σ : Equiv.Perm (Fin (n + 1)),
        (Polynomial.X : Polynomial ℕ) ^ (lrMaxCount σ + n - rlMaxCount σ)) =
      ∏ k ∈ range n, (1 + C k * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ)
  | 0 => by
      have huniv : (univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [huniv, sum_singleton, prod_range_zero]
      have hlr : lrMaxCount (1 : Equiv.Perm (Fin 1)) = 1 := by decide
      have hrl : rlMaxCount (1 : Equiv.Perm (Fin 1)) = 1 := by decide
      simp [hlr, hrl]
  | n + 1 => by
      rw [prod_range_succ, ← genPoly_eq n]
      rw [← Equiv.sum_comp (permInsertEquiv n)]
      rw [sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl fun π _ => ?_
      have hbound := bound π
      have hsplit : ∀ p : Fin (n + 2),
          (Polynomial.X : Polynomial ℕ) ^
            (lrMaxCount (insertZero p π) + (n + 1) - rlMaxCount (insertZero p π)) =
          (Polynomial.X : Polynomial ℕ) ^ (lrMaxCount π + n - rlMaxCount π) *
            (if p = 0 then Polynomial.X ^ 2
             else if p = last (n + 1) then 1
             else Polynomial.X) := by
        intro p
        rw [lr_ins, rl_ins]
        by_cases hp0 : p = 0
        · subst hp0
          have hne : (0 : Fin (n + 2)) ≠ last (n + 1) := by simp [Fin.ext_iff]
          simp only [hne, ↓reduceIte, add_zero]
          have hexp : lrMaxCount π + 1 + (n + 1) - rlMaxCount π =
              (lrMaxCount π + n - rlMaxCount π) + 2 := by omega
          rw [hexp, pow_add]
        · by_cases hplast : p = last (n + 1)
          · subst hplast
            simp only [hp0, ↓reduceIte, add_zero, mul_one]
            congr 1; omega
          · simp only [hp0, hplast, ↓reduceIte, add_zero]
            have hexp : lrMaxCount π + (n + 1) - rlMaxCount π =
                (lrMaxCount π + n - rlMaxCount π) + 1 := by omega
            rw [hexp, pow_add, pow_one]
      have hperm_app : ∀ p : Fin (n + 2), permInsertEquiv n (π, p) = insertZero p π := fun _ => rfl
      simp only [hperm_app]
      have hsum_p :
          ∑ p : Fin (n + 2),
            (Polynomial.X : Polynomial ℕ) ^
              (lrMaxCount (insertZero p π) + (n + 1) - rlMaxCount (insertZero p π)) =
          (Polynomial.X : Polynomial ℕ) ^ (lrMaxCount π + n - rlMaxCount π) *
            ∑ p : Fin (n + 2),
              (if p = 0 then Polynomial.X ^ 2
               else if p = last (n + 1) then 1
               else Polynomial.X) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => hsplit p
      rw [hsum_p]
      congr 1
      rw [sum_univ_succ]
      simp only [↓reduceIte]
      have htail :
          ∑ i : Fin (n + 1),
            (if i.succ = (0 : Fin (n + 2)) then (Polynomial.X : Polynomial ℕ) ^ 2
             else if i.succ = last (n + 1) then 1
             else Polynomial.X) =
          1 + C n * Polynomial.X := by
        rw [sum_univ_castSucc]
        have hlast : (last n).succ = last (n + 1) := by ext; simp
        have hlast_ne : last (n + 1) ≠ (0 : Fin (n + 2)) := by
          intro h; have := congr_arg Fin.val h; simp at this
        simp only [succ_ne_zero, ↓reduceIte, hlast, hlast_ne]
        have hmid :
            ∑ i : Fin n,
              (if i.castSucc.succ = last (n + 1) then (1 : Polynomial ℕ) else Polynomial.X) =
            C n * Polynomial.X := by
          have hne : ∀ i : Fin n, i.castSucc.succ ≠ last (n + 1) := by
            intro i h
            have := congr_arg Fin.val h
            simp at this
            omega
          simp only [hne, ↓reduceIte, Finset.sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [show (n : Polynomial ℕ) = C n by simp]
        rw [hmid, add_comm]
      rw [htail]
      ring

theorem main_proof :
    ∀ n : ℕ,
      a201950 n =
        (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          lrMaxCount σ = rlMaxCount σ).card := by
  intro n
  unfold a201950
  rw [← genPoly_eq n, finsetSum_coeff]
  simp only [coeff_X_pow, card_filter]
  refine sum_congr rfl fun σ _ => ?_
  have := bound σ
  split_ifs <;> omega

end OMA.S_oeis_a201950

theorem OMA.solution : type_of% @OMA.S_oeis_a201950.main :=
  OMA.S_oeis_a201950.main_proof
