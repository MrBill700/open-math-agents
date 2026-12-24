import OMAStatements.S_oeis_a319420
import Mathlib

namespace OMA.S_oeis_a319420

open Finset

def step (b : Bool) : ℤ := if b then 1 else -1

def peak : List Bool → ℤ
  | [] => 0
  | b :: w => max 0 (step b + peak w)

def trough : List Bool → ℤ
  | [] => 0
  | b :: w => min 0 (step b + trough w)

lemma peak_nonneg (w : List Bool) : 0 ≤ peak w := by
  cases w <;> simp [peak]

lemma trough_nonpos (w : List Bool) : trough w ≤ 0 := by
  cases w <;> simp [trough]

lemma erase_extrema (b : Bool) (w : List Bool) :
    peak (b :: w) = peak (keepRepeats b w) + (if b then 1 else 0) ∧
    trough (b :: w) = trough (keepRepeats b w) - (if b then 0 else 1) := by
  induction w generalizing b with
  | nil => cases b <;> decide
  | cons c w ih =>
    have hi := ih c
    have hp := peak_nonneg (keepRepeats c w)
    have hl := trough_nonpos (keepRepeats c w)
    cases b <;> cases c <;>
      simp [keepRepeats, peak, trough, step] at hi ⊢ <;> omega

lemma erase_length_le (b : Bool) (w : List Bool) :
    (keepRepeats b w).length ≤ w.length := by
  induction w generalizing b with
  | nil => simp [keepRepeats]
  | cons c w ih =>
    have h := ih c
    simp only [keepRepeats]
    split <;> simp only [List.length_cons] <;> omega

lemma steps_eq_range (n : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    steps n w = (peak w - trough w).toNat := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp_all [steps, peak, trough]
  | succ n ih =>
    cases w with
    | nil => simp [steps, peak, trough]
    | cons b w =>
      have hn := erase_length_le b w
      have he := erase_extrema b w
      have hp := peak_nonneg (keepRepeats b w)
      have hl := trough_nonpos (keepRepeats b w)
      simp only [List.length_cons] at hw
      rw [steps, raboter, ih _ (by omega)]
      cases b <;> simp at he <;> omega

lemma wordSum_add (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [show (fun w => f (true :: w) + g (true :: w) + (f (false :: w) + g (false :: w))) =
        (fun w => (f (true :: w) + f (false :: w)) +
          (g (true :: w) + g (false :: w))) by funext w; omega]
    exact ih _ _

lemma wordSum_flip (n : ℕ) (f : List Bool → ℕ) :
    wordSum n (fun w => f (w.map Bool.not)) = wordSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, List.map_cons]
    change wordSum n (fun w => f (false :: w.map Bool.not) + f (true :: w.map Bool.not)) = _
    simp only [add_comm (f (false :: _))]
    exact ih (fun w => f (true :: w) + f (false :: w))

lemma peak_flip (w : List Bool) :
    peak (w.map Bool.not) = -trough w := by
  induction w with
  | nil => simp [peak, trough]
  | cons b w ih =>
    cases b <;> simp [peak, trough, step, ih] <;> omega

lemma sum_resistance (n : ℕ) :
    wordSum n resistance = 2 * wordSum n (fun w => (peak w).toNat) := by
  rw [show resistance = (fun w => (peak w).toNat + (peak (w.map Bool.not)).toNat) by
    funext w
    rw [resistance, steps_eq_range _ _ le_rfl, peak_flip]
    have hp := peak_nonneg w
    have ht := trough_nonpos w
    omega]
  rw [wordSum_add, wordSum_flip n (fun w => (peak w).toNat), two_mul]

lemma key (n : ℕ) (g : ℤ → ℕ) :
    wordSum n (fun w => g (peak w)) = apex n (fun i => g (max ((n:ℤ) - 2*i) (2*i - n - 1))) := by
  induction n generalizing g with
  | zero => simp [wordSum, apex, peak]
  | succ n ih =>
    simp only [wordSum]
    refine (ih fun p => g (max 0 (1 + p)) + g (max 0 (-1 + p))).trans ?_
    rw [apex]
    congr 1
    funext i
    rcases le_or_gt (2*i) n with h | h
    · congr 1 <;> congr 1 <;> omega
    · refine (Nat.add_comm _ _).trans ?_
      congr 1 <;> congr 1 <;> omega

lemma apex_eq_range (n : ℕ) (f : ℕ → ℕ) :
    apex n f = ∑ i ∈ range (n+1), n.choose i * f i := by
  induction n generalizing f with
  | zero => simp [apex]
  | succ n ih =>
    rw [apex, ih]
    simp only [Nat.mul_add, sum_add_distrib]
    have hfirst :
        (∑ i ∈ range (n+1), n.choose i * f i) =
          f 0 + ∑ i ∈ range (n+1), n.choose (i+1) * f (i+1) := by
      rw [sum_range_succ', sum_range_succ]
      simp [add_comm]
    rw [hfirst, add_assoc, ← sum_add_distrib]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, ← Nat.add_mul]
    rw [add_comm (f 0)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ, add_comm]

lemma apex_eq_fin (n : ℕ) (f : ℕ → ℕ) :
    apex n f = ∑ i : Fin (n+1), n.choose i.val * f i.val := by
  rw [apex_eq_range, Fin.sum_univ_eq_sum_range (fun i => n.choose i * f i)]

def rank (n i : ℕ) : ℕ := (max ((n:ℤ) - 2*i) (2*(i:ℤ) - n - 1)).toNat

def rankFin (n : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨rank n i, by have := i.isLt; unfold rank; omega⟩

lemma rankFin_injective (n : ℕ) : Function.Injective (rankFin n) := by
  intro i j hij
  have h := congrArg Fin.val hij
  apply Fin.ext
  change rank n i.val = rank n j.val at h
  unfold rank at h
  omega

noncomputable def rankPerm (n : ℕ) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (rankFin n)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨rankFin_injective n, rfl⟩)

lemma choose_mono_left_half (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases h : a = b + 1
    · simp [h]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_near_center (n : ℕ) (i : Fin (n+1)) :
    n.choose i.val = n.choose (min i.val (n - i.val)) := by
  have hi := i.isLt
  by_cases h : i.val ≤ n - i.val
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

lemma rank_antivary (n : ℕ) :
    Antivary (fun i : Fin (n+1) => n.choose i.val) (fun i => (rankPerm n i).val) := by
  intro i j h
  change rank n i.val < rank n j.val at h
  have hi := i.isLt
  have hj := j.isLt
  have hh : min j.val (n-j.val) ≤ min i.val (n-i.val) := by
    unfold rank at h
    omega
  change n.choose j.val ≤ n.choose i.val
  rw [choose_near_center n i, choose_near_center n j]
  exact choose_mono_left_half _ _ _ hh (by omega)

lemma score_eq_fin (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    score n σ = ∑ i : Fin (n+1), n.choose i.val * (σ i).val := by
  unfold score
  rw [apex_eq_fin]
  apply sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]

lemma score_rank_min (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    score n (rankPerm n) ≤ score n σ := by
  simp only [score_eq_fin]
  have h := (rank_antivary n).sum_mul_le_sum_mul_comp_perm (σ := σ.trans (rankPerm n).symm)
  simpa using h

end OMA.S_oeis_a319420

open OMA.S_oeis_a319420 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319420.main := by
  intro n
  have hk : wordSum n (fun w => (peak w).toNat) = apex n (rank n) := key n Int.toNat
  have hvalue : wordSum n resistance = 2 * score n (rankPerm n) := by
    rw [sum_resistance, hk, score_eq_fin, apex_eq_fin]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => rfl)
  rw [hvalue]
  refine ⟨⟨rankPerm n, rfl⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact Nat.mul_le_mul_left _ (score_rank_min n σ)
