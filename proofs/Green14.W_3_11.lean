import FormalConjectures.GreensOpenProblems.«14»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Computing W(3,11) = 114 by a decision search in the Lean kernel

This file adapts Alexander Richard Towell's (@queelius) W(3,9) proof
(OMA #326089, with Shannon (Codex, GPT-6)), which is licensed under
Apache-2.0. The packed red masks, the convolution that ranks progressions,
the search, its soundness lemmas and the progression bridge are theirs.
They credit PanPapag's W(3,12) certificate (OMA #3245), MrSeizy, Vincent T.
Mossman, Dominic Dabish (@Deldor14), Halldon and iskan-ai.

Changes: the search runs on 114 positions with 11-term progressions. It uses
the kernel's own operations on natural numbers, branches at the first point of
the second half, and is cut into independent parts to limit memory.
This replaces the W(3,11) proof on main, whose lower coloring is kept. That
proof follows the reduction by James Halldon (PR 1046).

The search stores no external decisions. The suggested progression and point
are untrusted: every step checks that the progression is empty, or that it
is a singleton, or else checks both colors.
-/

-- Credit: @MrBill700


namespace OMA.Mixed11

private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False

private lemma distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)

-- Four views of the chosen red positions give every forbidden third point
-- by shifts. The last two views compress even and odd positions separately.
private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat

private def mark (q : Nat) : Marks :=
  ⟨Nat.shiftLeft 1 (Nat.mul 7 (Nat.sub 113 q)), Nat.shiftLeft 1 (Nat.mul 14 q),
    bif Nat.beq (Nat.mod q 2) 0 then Nat.shiftLeft 1 (Nat.mul 7 (Nat.div q 2)) else 0,
    bif Nat.beq (Nat.mod q 2) 0 then 0 else Nat.shiftLeft 1 (Nat.mul 7 (Nat.div q 2))⟩

private def join (s t : Marks) : Marks :=
  ⟨Nat.lor s.rev t.rev, Nat.lor s.dbl t.dbl, Nat.lor s.ev t.ev, Nat.lor s.od t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.shiftLeft s.rev (Nat.mul 14 p)) 791)
    (Nat.shiftRight s.dbl (Nat.mul 7 p)))
    (Nat.shiftLeft (bif Nat.beq (Nat.mod p 2) 0 then s.ev else s.od)
      (Nat.mul 7 (Nat.div (Nat.add p 1) 2)))

private lemma mark_eq (q : Nat) : mark q = ⟨1 <<< (7*(113-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0, if q%2=1 then 1 <<< (7*(q/2)) else 0⟩ := by
  change Marks.mk _ _ (bif Nat.beq (q%2) 0 then _ else _) (bif Nat.beq (q%2) 0 then _ else _) = _
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> rfl

private lemma forbidden_eq (s : Marks) (p : Nat) : forbidden s p =
    ((s.rev <<< (14*p)) >>> 791) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2))) := by
  change _ ||| ((bif Nat.beq (p%2) 0 then s.ev else s.od) <<< (7*((p+1)/2))) = _
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> rw [h] <;> rfl

private lemma join_eq (s t : Marks) : join s t =
    ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩ := rfl

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 113) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  rw [forbidden_eq, mark_eq]
  split_ifs <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega

private lemma join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  rw [forbidden_eq] at *
  rw [join_eq]
  split_ifs at * <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]

private def erase (a m : Nat) : Nat := Nat.xor a (Nat.land a m)
private def bit (p : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 7 p)
private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  (join s (mark p), Nat.lor (erase a (forbidden s p)) (bit p))
private lemma addRed_eq (s : Marks) (a p : Nat) : (addRed s a p).2 =
    (a ^^^ (a &&& forbidden s p)) ||| (1 <<< (7*p)) := rfl

private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 113) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed_eq, he, Nat.shiftLeft_eq]
  · simp [addRed_eq, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x4000000000000000000200000000000000000010000000000000000000800000000000000000040000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000000000000000000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000000000000000000000000000000000000000000000004000000000000040000000000000400000000000004000000000000040000000000000400000000000004000000000000040000000000000400000000000004000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000400000000000200000000000100000000000080000000000040000000000020000000000010000000000008000000000004000000000002000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000040000004000000400000040000004000000400000040000004000000400000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000200001000008000040000200001000008000040000200001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000400100040010004001000400100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408102040810204081
private def base (d : Nat) : Nat :=
  Nat.mod (Nat.shiftRight convolution (Nat.mul 798 d)) (Nat.pow 2 798)

private def pattern (i : Nat) : Nat :=
  Nat.shiftLeft (base (Nat.mod i 11))
    (Nat.mul 7 (Nat.mod (Nat.div i 11) (Nat.sub 114 (Nat.mul 10 (Nat.succ (Nat.mod i 11))))))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def low (x m t : Nat) : Nat :=
  Nat.mod (Nat.shiftRight t (Nat.mul 11 (Nat.mod (Nat.xor x (Nat.sub x 1)) m))) 2048
private def slotIndex (z : Nat) : Nat := low z 1259 0x365000000000000001ec6f8684689a0000004aa0000280012af783980000056c0023d0007f055000000b900037b3d2000a7000000000003e942a00000000000000038000004c1570000003bc52c2000000000191000000269370000004500c1645ac00000000000000000003d0e7b2f21600000038000b004c15877c84c000004360000537d64838485000438000000d100000108aad0000010a000000000001e5000b840000000000067000376000000000d80a81c95668a24400400000000000002181780000002e0011face0004847a8cb000500000e90000000f0c23b2000000002983fc0007e30a000000000006cc0000000012c6b80016600000000494404b190e00079c0000025a0000000036515c0000009c9f89f90f134000000ec120000c900000092c001040680000005100000000037632c38000235704d8000001dc3616b000000750000000008f0c6800000000000000d4bb0f78004d6dc05b9181e4ad8cd00000000000000150124000002dc0000000017a001398000009d4a22ee000c6c00000000f500d9230346f40000000076800000000000dcb670000511480013b104000000a80cc003515b2001e49b15de000b1000156001518cc000114000000000011f03f00000000115000fd030000000a8508000118c8c0000012e001ef8000008c4448000000009d80000c350000000e2000549c74a4250000001bc000000560000000019c46a0000009260a68ccd82000024c3e1608980e8000002320003ba362ec000000007265c53603238a001b30000006f0018fd5db188bc000000ce80000008e000000000001b8f8935620000280000000007ba530000010f1e60005ec000003fc0000080018200000120000000000007660a4408000008816b800000000001c90008480000065c0001300005c63cc80d20004bd5c8800008c8602e304e8740000e61e0000000000077c000e260400000000000000000000000006e8000a40000008d0008140000000070c1a800000a88000005b00000022849816c000611cebe8002c1178000000002a045935166000630002811da0000000035c000003300000004d91e2580000000070c000003914fe0000000000000000000000a01a200000033464a273fe00000000000000000ac000000be00d000000970005860000000043e0000011f3d0828bd0000780012a108000000b20003b8000b800000000000000344000c3855598000000000000005a0c60000003a9143e4000222820006c13022a00065c000000ca001e98000000014b9a509002000117000000000004be0019d80061a000c310334c76c000002f2000002c2200214000003e80007f0000003a00012b000490003ff00053c0005c186790000000000000037c000000000004560013b800000a7c1280028200000145001028001fd3f60007b0000000003d2f82ee000001c40000003b0be000000000580000000c00018e0009d000000258e90000be0017b800000000b080000014c0000037000000019000000a18000005b400000332164d206982a001a3248226adc000000000000008f056ea0000b8000000ce8001acc0d131840000000e80000000000000000000b286b000be40000000000000000212000003bd000778e700f5c42c41e98e144000e40e40000a0000000000007d0000e40009a233000ce40046d0005186ab720580000000000036400142000000000d300074400021000a812e80007c0bcfd000000091a800000004c08000000a300031a000000000000000019280015aa243200000010c0000000000000000000000000000000000029400041400000000608000002b20006539c000175fa8002aa2085d80000000000000000000000dc0000000000051649420436000000e839d00000000000000000000000005685804f0000002300000000800183724001d380000091d820002d8001c38000e02180008800000045a950000004f800000d6c003c82700004e2aa0000000012a0003e042000000408539a70002d800000000528d78004100018c207000000530000000010480013c0012486f000000000002960000a8000000000b28a2ce000000003749042d000000c98a8800350024318000000000000069e1fc00298000000000007d40000014d1f2000df0a100001215a8d000000000660380c4000000000440001f55666000000000718000000003a89ca61000000001720f2000000006b80013b00000000000030000488501f34e8000000002b89795aa4052c000000003a64683a02240cb2c000b52de3ac9483b000d680010d10e000250001901f52b000000001c42cd0006b4000004d200000000000604002ac0000007004200055c000001e60485f80b0000b400000000001b8bb2000000000001c6000001dd3e019c00000

-- The first available point of the second half, or else of the first half.
private def near (x : Nat) : Nat :=
  let h := Nat.shiftRight x 399
  bif Nat.beq h 0 then low x 131 points else Nat.add 57 (low h 131 points)
where points : Nat := 0x3304104c0702d001078000340350dc1782b017034150238430d60400004903e0e4270310500001180008a0bc170220600780784602c1b4000590800902e0000000500902900e030190030c413c158000741482602007c028250090960003080b0220001f86c01c0842200009a120350530aa0d01d81b0ca0000c03705815c028500be1c43186f0e00101b0640661a40000d0001800403d0a20a80100602616c2c01503a0b400027070000210190ba19c00025

private def slots : Nat := 0x810204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020400000000000000000
private def high : Nat := Nat.shiftLeft slots 6
private def fieldMask : Nat := Nat.mul slots 127

private lemma erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a (bit p)).testBit (7*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  change (a ^^^ (a &&& (1 <<< (7*p)))).testBit (7*t) = true
  simp [Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, hne]


private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (Nat.add a (Nat.mul 5 red)) convolution) fieldMask
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 0 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 1 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 2 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 3 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 4 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else
  let z := Nat.land (Nat.sub (Nat.add high (Nat.mul 5 slots)) sums) high
  bif !(Nat.beq z 0) then slotIndex z else 1254

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, Nat.lor s.2 (bit p))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 (bit p)), s.2)
private def Closed (s : State) := Bad Hits s.1

private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := Nat.land (pattern slot) s.1.2
    bif Nat.beq rest 0 then true else
      let p := near (bif Nat.beq slot 1254 then Nat.xor s.1.2 s.2 else rest)
      visit fuel (leftStep s p) && (Nat.beq rest (bit p) || visit fuel (rightStep s p))

private theorem split {s : State} (p : Nat) (left : Closed (leftStep s p))
    (right : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact left R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact right R bound hn hit hs (erase_safe ha hp)

private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    let slot := suggest s.1.2 s.2
    let rest := Nat.land (pattern slot) s.1.2
    let p := near (bif Nat.beq slot 1254 then Nat.xor s.1.2 s.2 else rest)
    change (bif Nat.beq rest 0 then true else visit fuel (leftStep s p) &&
      (Nat.beq rest (bit p) || visit fuel (rightStep s p))) = true at hw
    have single : ∀ R : Nat → Prop, Hits R → (∀ x, R x → s.1.2.testBit (7*x) = true) →
        ∃ t, rest.testBit (7*t) = true ∧ R t := by
      intro R hit ha
      obtain ⟨t,hbit,ht⟩ := hit slot
      refine ⟨t, ?_, ht⟩
      change (pattern slot &&& s.1.2).testBit (7*t) = true
      simp [hbit, ha t ht]
    cases h0 : Nat.beq rest 0 with
    | true =>
      intro R _ _ hit _ ha
      obtain ⟨t,hr,_⟩ := single R hit ha
      simp [Nat.eq_of_beq_eq_true h0] at hr
    | false =>
      rw [h0, cond_false, Bool.and_eq_true, Bool.or_eq_true] at hw
      refine split p (ih _ hw.1) ?_
      rcases hw.2 with hsingle | hright
      · intro R _ _ hit _ ha
        obtain ⟨t,hr,ht⟩ := single R hit (fun x hx => by
          have h := ha x hx
          change (s.1.2 ^^^ (s.1.2 &&& (1 <<< (7*p)))).testBit (7*x) = true at h
          simp [Nat.testBit_xor] at h
          exact h.1)
        have h := ha t ht
        rw [Nat.eq_of_beq_eq_true hsingle] at hr
        change (s.1.2 ^^^ (s.1.2 &&& bit p)).testBit (7*t) = true at h
        simp [Nat.testBit_xor, hr] at h
      · exact ih _ hright

private def emptyMarks : Marks := ⟨0,0,0,0⟩
private def full : Nat := 0x810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((emptyMarks, full), 0)

private theorem run {s : State} (h : visit 114 s = true) : Closed s := visit_sound 114 s h

-- The search is cut into independent parts only to limit the memory of the kernel.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  split 57 (split 58 (run (by decide +kernel))
    (split 59 (run (by decide +kernel))
    (split 60 (run (by decide +kernel))
    (split 61 (run (by decide +kernel))
    (run (by decide +kernel))))))
    (split 58 (split 59 (run (by decide +kernel))
    (split 60 (run (by decide +kernel))
    (split 61 (run (by decide +kernel))
    (run (by decide +kernel)))))
    (split 59 (split 60 (run (by decide +kernel))
    (split 61 (run (by decide +kernel))
    (run (by decide +kernel))))
    (split 60 (split 61 (run (by decide +kernel))
    (run (by decide +kernel)))
    (split 61 (run (by decide +kernel))
    (split 62 (run (by decide +kernel))
    (split 52 (run (by decide +kernel))
    (split 53 (run (by decide +kernel))
    (run (by decide +kernel)))))))))

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 10 else 2)*d < 114 ∧
  ∀ t ≤ (if b then 10 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 114 ∧ r x = false

private lemma triple_free {r : Nat → Bool} (hn : ¬ Mono r) : NoTriple (Red r) := by
  intro a d hd h₀ h₁ h₂
  apply hn
  refine ⟨false, a, d, hd, h₂.1, ?_⟩
  intro t ht
  change t ≤ 2 at ht
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he] using h₁.2
  · simpa [he] using h₂.2

private lemma base_bit : ∀ d : Fin 11, ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*(d.val+1))) = true := by decide +kernel

private lemma hit_all {r : Nat → Bool} (hn : ¬ Mono r) : Hits (Red r) := by
  intro i
  change ∃ t, ((base (i%11)) <<< (7*((i/11)%(114-10*(i%11+1))))).testBit (7*t) = true ∧ _
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 114-10*(i%11+1) by omega)
  generalize (i/11)%(114-10*(i%11+1)) = a at *
  generalize i%11 = d at *
  by_contra! bad
  apply hn
  refine ⟨true, a, d+1, by omega, by simp only [if_true]; omega, ?_⟩
  intro t ht
  change t ≤ 10 at ht
  have hle := Nat.mul_le_mul_right (d+1) ht
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t*(d+1))) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
      base_bit ⟨d,hd⟩ ⟨t,by omega⟩
  cases he : r (a + t*(d+1)) with
  | false => exact False.elim (bad _ hm ⟨by omega, he⟩)
  | true => rfl

private theorem some_progression (r : Nat → Bool) : Mono r := by
  by_contra hn
  apply complete (Red r) (fun _ hx => by have := hx.1; omega) (triple_free hn) (hit_all hn)
  · intro p t _ _ _
    change (forbidden emptyMarks p).testBit (7*t) = false
    simp [forbidden_eq, emptyMarks]
  · have h : ∀ x : Fin 114, full.testBit (7*x.val) = true := by decide +kernel
    exact fun x hx => h ⟨x,hx.1⟩

open Set Green14
open scoped Classical

theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)


private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2
  omega

private theorem lower_witness : 113 ∉ mixedMonoAPGuaranteeSet 3 11 := by
  let q (i : ℕ) : Fin 2 := if (0x20218100260081401b0020600400 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 113, 0 < d.val → a.val + 2*d.val < 113 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 113, 0 < d.val → a.val + 10*d.val < 113 →
      ¬ ∀ i : Fin 11, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 11) q 1 hb
    exact blue a d hd hbound hc

/-- A colouring with a monochromatic progression in the sense of the hypotheses. -/
theorem exact_value : type_of% @Green14.W_3_11 := by
  have upper : 114 ∈ mixedMonoAPGuaranteeSet 3 11 := by
    intro c
    let r (i : ℕ) : Bool := if hi : i < 114 then decide (c ⟨i+1, by constructor <;> omega⟩ = 1) else false
    obtain ⟨b,a,d,hd,he,hm⟩ := some_progression r
    cases b
    · left
      apply progression_at (a := a) hd c 0
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 2 by omega)
        simp only [Bool.false_eq_true, if_false] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [Bool.false_eq_true, if_false]; omega)
        have hv : ¬ c ⟨a+i.val*d+1, by constructor <;> omega⟩ = 1 := by
          simpa [r, hi] using hh
        exact (show ∀ x : Fin 2, ¬ x = 1 → x = 0 by decide) _ hv
    · right
      apply progression_at (a := a) hd c 1
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 10 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [if_true]; omega)
        simpa [r, hi] using hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 11 113 ⟨114,upper⟩ lower_witness)

end OMA.Mixed11

theorem OMA.solution : type_of% @Green14.W_3_11 := by
  exact OMA.Mixed11.exact_value
