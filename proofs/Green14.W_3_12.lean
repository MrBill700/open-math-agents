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
# Computing W(3,12) = 135 by a decision search in the Lean kernel

This file adapts Alexander Richard Towell's (@queelius) W(3,9) proof
(OMA #326089, with Shannon (Codex, GPT-6)), which is licensed under
Apache-2.0. The packed red masks, the convolution that ranks progressions,
the search, its soundness lemmas and the progression bridge are theirs.
They credit PanPapag's W(3,12) certificate (OMA #3245), MrSeizy, Vincent T.
Mossman, Dominic Dabish (@Deldor14), Halldon and iskan-ai.

Changes: the search runs on 135 positions with 12-term progressions. It uses
the kernel's own operations on natural numbers, branches at the first point of
the second half, and is cut into independent parts to limit memory. Reflection
lets the red point nearest the middle be taken in the second half.
This replaces the certificate proof on main, also by Towell (OMA #325195),
which adapts PanPapag's proof (OMA #3245) and MrSeizy's PRs 1879, 2630 and 2952.
The lower coloring is the one used there, from iskan-ai's PR 1572, following
Halldon's PR 1046 and Dominic Dabish's PR 591.

The search stores no external decisions. The suggested progression and point
are untrusted: every step checks that the progression is empty, or that it
is a singleton, or else checks both colors.
-/

-- Credit: @MrBill700


namespace OMA.Mixed12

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
  ⟨Nat.shiftLeft 1 (Nat.mul 7 (Nat.sub 134 q)), Nat.shiftLeft 1 (Nat.mul 14 q),
    bif Nat.beq (Nat.mod q 2) 0 then Nat.shiftLeft 1 (Nat.mul 7 (Nat.div q 2)) else 0,
    bif Nat.beq (Nat.mod q 2) 0 then 0 else Nat.shiftLeft 1 (Nat.mul 7 (Nat.div q 2))⟩

private def join (s t : Marks) : Marks :=
  ⟨Nat.lor s.rev t.rev, Nat.lor s.dbl t.dbl, Nat.lor s.ev t.ev, Nat.lor s.od t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.shiftLeft s.rev (Nat.mul 14 p)) 938)
    (Nat.shiftRight s.dbl (Nat.mul 7 p)))
    (Nat.shiftLeft (bif Nat.beq (Nat.mod p 2) 0 then s.ev else s.od)
      (Nat.mul 7 (Nat.div (Nat.add p 1) 2)))

private lemma mark_eq (q : Nat) : mark q = ⟨1 <<< (7*(134-q)), 1 <<< (14*q),
    if q%2=0 then 1 <<< (7*(q/2)) else 0, if q%2=1 then 1 <<< (7*(q/2)) else 0⟩ := by
  change Marks.mk _ _ (bif Nat.beq (q%2) 0 then _ else _) (bif Nat.beq (q%2) 0 then _ else _) = _
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> rfl

private lemma forbidden_eq (s : Marks) (p : Nat) : forbidden s p =
    ((s.rev <<< (14*p)) >>> 938) ||| (s.dbl >>> (7*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (7*((p+1)/2))) := by
  change _ ||| ((bif Nat.beq (p%2) 0 then s.ev else s.od) <<< (7*((p+1)/2))) = _
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> rw [h] <;> rfl

private lemma join_eq (s t : Marks) : join s t =
    ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩ := rfl

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (7*t) = false

private lemma mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 134) : Good R (mark q) := by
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
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 134) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (7*x) = true) → False

private lemma add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (7*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (7*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed_eq, he, Nat.shiftLeft_eq]
  · simp [addRed_eq, Nat.testBit_xor, ha x hx, hs p x hp hx he]

-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000000002000000000000000000100000000000000000008000000000000000000400000000000000000020000000000000000001000000000000000000080000000000000000004000000000000000000200000000000000000010000000000000000000800000000000000000040000000000000000000000000000000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000800000000000008000000000000080000000000000800000000000008000000000000080000000000000800000000000008000000000000080000000000000800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000010000000000008000000000004000000000002000000000001000000000000800000000000400000000000200000000000100000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000200000000008000000000200000000008000000000200000000008000000000200000000008000000000200000000008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000008000000800000080000008000000800000080000008000000800000080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001000008000040000200001000008000040000200001000008000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020008002000800200080020008002000800200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081
private def base (d : Nat) : Nat :=
  Nat.mod (Nat.shiftRight convolution (Nat.mul 945 d)) (Nat.pow 2 945)

private def pattern (i : Nat) : Nat :=
  Nat.shiftLeft (base (Nat.mod i 12))
    (Nat.mul 7 (Nat.mod (Nat.div i 12) (Nat.sub 135 (Nat.mul 11 (Nat.succ (Nat.mod i 12))))))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def low (x m t : Nat) : Nat :=
  Nat.mod (Nat.shiftRight t (Nat.mul 11 (Nat.mod (Nat.xor x (Nat.sub x 1)) m))) 2048
private def slotIndex (z : Nat) : Nat := low z 1483 0x468000000002670002a8de0580004460a13d00000000066000000490890000023a8000016b000000000f0c000000013546742d426000000003ff3e00000073ec6000000a821588e80094c000001b04f8b18428000000000200036ae1000000022000ba0004e8000000bd142424002af000ead9900042e001d50001d2c3400000000708000000002dc0000069400000000a80b505d8000007b9b822c5761680912682e5c0000004086a032b007fe01400000000bdd2c0005048b9440004fa670cf48006a45c0401e000f9d1a00c0001bda00002ac000005109c2001d02290000015281c60800135000302001bd0002944e83d800000316105580006dc000fd6c60000001d00000000000000a040024c014000001a71da60c00000592dbcd20f1000c90000007681b0000000003a00033c000260399083c000000000001324004810000000000069000000000000e79178ae7b2148004d48ba6a9760002631d007000000c740b13c02e001691023520001201a0000000013212c430cc9272c811a2200028c000004a41b4000f78006dd234001d6000000000de0000024c8001f8001a60d8000734a4800170b10000002b0000920000730899f93806034c001770000003a03d4a20000009c000000000022de000c382b000ac05d000000002a6000000000000000000010b2b121f4d0000000000021d8000000000192d76e00000000001140ae0ff739230ff16a64c000bd8007846c4002722f00644884c0003d8200000ae000df423000144408000000b41380010e000000618720003e04e724000000000007380027f0006080025e000000000007980000000054c00000330000798001800660000000004c0000008a0000000000027e0000012278200000000000000003feaf8001f2b0f874165701f22500000035833e464af82800000066000001474000001480000000067c00081800000002e20840d21049a5a000000000000000814002122f22d400000330000000000260008097c0000012d80026099903000000001cea3643e001383572980000050500000000043328000f1000000000b1000000000000000a83094c80000000000000000000000990000000000060600000297650200000000000a40004b00e001e72b92a2c942f0006f09d463800000e22588e4000000f6b10000000a85b8000000640000fe5b800000000001290001405480000000048c000003a8000c9800000000d9800000000000630740852d329000d800000000000000000000cd40013b000000f3a140011700000000000000000488000000003e3268000ac5341200052900000000000000b2000000a2200000280126000001f0000e50f18704c800000000000124a38000000000fbf255a188de86e000668000004e26740018c05c00000000000000ec000001058000000000010aad32280012e0064460007ba461d6000000006aa050000001a49cc1b800000bb47c80000016c00000000470000227b4001b6800000001ed90008a000000001a2844000000005a00006800000000154000001ec000000bd00015eb2800000000558c3839000a6a000003c000000150000000000760000012f694000001028b010a48697400000358000003913b64a4001c90000b2702a31ca0000003f7cce14001d9000000002760165b0b6800000a300003e3d80015d000000768000000000006a4090000a9b20000000000025055c000c7800531084081ca0013e40014858ab76352102963740000085cdb1328d98580000000000042c00000000d50002d100030c002f997c0000000000075e8e0000000000000000132079878000001fe800000885fe39327c3c00000051d6200000952a000000ab000000868000000013f07a5ea00234b3487006cfd0000009642815537ea28588001204580000000027cb48000000000000076c000000005452c0000005d4000d5ab80002d95e000978c9c00ba90002bc0042f0002f1048232ba000001b4000874000426960002e3b8ac8878eac82416ea00057028a000002e9000000001053200007500002a442768b0000cf400000000ccc00000000381f80c90dab7c6a91a14400000000474000000f28a4000f9975000000c41e50012c8c2000000000db08c000001be0006f2935208000002191418d0ea93c003cf00000000000000000cd831000a2c000fe000398458000ecfcc92b1a00072063000000000002420942e4e08000000018100066233c00071000000000c0288000b080000061400000a092602aa2a410000004760000000000000058c0000054273c0000000036c4f2220000345480009f054518ad88a4803c80023000000000528fc5f20970002a11000024200000000000000129a600081d7c0000000011c000000000000c4000c046e00009a9a4c880001e00000000000000001b21ea001b0c5e000000bd22d000900b587e000190000000000016aa2b3f1145c805d000d24532de0d4000c330c25c00000000078000e59043863041c000000828a99e139800052a1c1a0d59590000000000012f000335d60001f00004aabd000ed4000003400000011500000175b1134a7e4002e1000c6c0000011c00000000000a34000001ce0004e8000000000000000000163832000000002d0000001b1386280000000002727f0e02dc00018152000632638100000007ec004083240601a00049c000001fd5ec269bd8000004b00008d3c8001c390e000c151cc0b79a000000941be0014b000000002760000005d80048e5d00000015700000000067000002528000001111a8000001f40011b000000000f40000d85a0001109a070a45266c700023751311800082

-- The first available point of the second half, or else of the first half.
private def near (x : Nat) : Nat :=
  let h := Nat.shiftRight x 469
  bif Nat.beq h 0 then low x 139 points else Nat.add 67 (low h 139 points)
where points : Nat := 0x4004506e0280b0860981643c06507812c270110ae0780c83d0ea0a80180106a0401b01305e1803301c0001b43e8680d80083203a00a1e4110520d21400708400817c0c0850b41883987e0b80941602b1061ac0784d0880c8370420180b43b0310e4144000290ee0000405404c0f8380710d405c1c82e03a0542005d0341241f853016090068670681283f81f08e09c1183805010c308210361d02c07b0aa1e8230480de0c04105e0c60482b00900c2041003302801c2085b09e1f00003b

private def slots : Nat := 0x20408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000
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
  bif !(Nat.beq z 0) then slotIndex z else 1620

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
      let p := near (bif Nat.beq slot 1620 then Nat.xor s.1.2 s.2 else rest)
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
    let p := near (bif Nat.beq slot 1620 then Nat.xor s.1.2 s.2 else rest)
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
private def full : Nat := 0x4081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081
private def initial : State := ((emptyMarks, full), 0)

private theorem run {s : State} (h : visit 135 s = true := by decide +kernel) : Closed s :=
  visit_sound 135 s h

private def Mono (r : Nat → Bool) := ∃ (b : Bool) (a d : ℕ),
  0 < d ∧ a + (if b then 11 else 2)*d < 135 ∧
  ∀ t ≤ (if b then 11 else 2), r (a+t*d) = b

private def Red (r : Nat → Bool) (x : Nat) := x < 135 ∧ r x = false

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

private lemma base_bit : ∀ d : Fin 12, ∀ t : Fin 12,
    (base d.val).testBit (7*(t.val*(d.val+1))) = true := by decide +kernel

private lemma hit_all {r : Nat → Bool} (hn : ¬ Mono r) : Hits (Red r) := by
  intro i
  change ∃ t, ((base (i%12)) <<< (7*((i/12)%(135-11*(i%12+1))))).testBit (7*t) = true ∧ _
  have hd := Nat.mod_lt i (show 0 < 12 by omega)
  have ha := Nat.mod_lt (i/12) (show 0 < 135-11*(i%12+1) by omega)
  generalize (i/12)%(135-11*(i%12+1)) = a at *
  generalize i%12 = d at *
  by_contra! bad
  apply hn
  refine ⟨true, a, d+1, by omega, by simp only [if_true]; omega, ?_⟩
  intro t ht
  change t ≤ 11 at ht
  have hle := Nat.mul_le_mul_right (d+1) ht
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t*(d+1))) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
      base_bit ⟨d,hd⟩ ⟨t,by omega⟩
  cases he : r (a + t*(d+1)) with
  | false => exact False.elim (bad _ hm ⟨by omega, he⟩)
  | true => rfl

private def flip (r : Nat → Bool) (x : Nat) : Bool := r (134-x)

private lemma flip_mono {r : Nat → Bool} (hn : ¬ Mono r) : ¬ Mono (flip r) := by
  rintro ⟨b,a,d,hd,he,h⟩
  refine hn ⟨b, 134-(a+(if b then 11 else 2)*d), d, hd, by omega, fun t ht => ?_⟩
  have h := h ((if b then 11 else 2)-t) (Nat.sub_le _ _)
  have e : ((if b then 11 else 2)-t)*d + t*d = (if b then 11 else 2)*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  refine (congrArg r (?_ : _ = 134-(a+((if b then 11 else 2)-t)*d))).trans h
  omega

private def Fits (r : Nat → Bool) (s : State) :=
  Good (Red r) s.1.1 ∧ ∀ x, Red r x → s.1.2.testBit (7*x) = true
private def Twin (s : State) := ∀ r, ¬ Mono r → Fits r s → Fits (flip r) s → False

private lemma use {r : Nat → Bool} {s : State} (h : Closed s) (hn : ¬ Mono r) (f : Fits r s) : False :=
  h (Red r) (fun _ hx => by have := hx.1; omega) (triple_free hn) (hit_all hn) f.1 f.2

private lemma twin_end {s : State} (h : Closed s) : Twin s := fun _ hn f _ => use h hn f

-- If a point or its mirror image is red, reflection leaves a single case.
private lemma twin {s : State} (u v : Nat) (huv : u+v = 134) (left : Closed (leftStep s u))
    (rest : Twin (rightStep (rightStep s u) v)) : Twin s := by
  intro r hn f g
  have go : ∀ q, ¬ Mono q → Fits q s → ¬ Red q u := fun q hq w hu =>
    use left hq ⟨join_good w.1 (mark_good (triple_free hq) hu (by have := hu.1; omega)),
      add_safe w.1 w.2 hu⟩
  have a := go r hn f
  have b := go _ (flip_mono hn) g
  have a' : ¬ Red (flip r) v := fun h => a ⟨by omega, by
    have := h.2; rwa [flip, show 134-v = u by omega] at this⟩
  have b' : ¬ Red r v := fun h => b ⟨by omega, by
    rw [flip, show 134-u = v by omega]; exact h.2⟩
  exact rest r hn ⟨f.1, erase_safe (erase_safe f.2 a) b'⟩ ⟨g.1, erase_safe (erase_safe g.2 b) a'⟩

-- The search is cut into independent parts only to limit the memory of the kernel.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem complete : Twin initial :=
    twin 67 67 rfl (split 68 (split 70 run (split 71 run (split 72 run (split 73 run (split 74 run
      (split 75 run run)))))) (split 69 (split 70 run (split 72 run (split 73 run (split 74 run
      run)))) (split 70 (split 71 run run) (split 71 (split 72 run run) (split 72 (split 73 run
      (split 74 run run)) (split 73 run (split 74 (split 75 run run) (split 75 run (split 76 run
      (split 77 run (split 78 run run)))))))))))
    (twin 68 66 rfl (split 69 (split 71 run (split 72 run (split 73 run (split 74 run (split 75
      run (split 76 run run)))))) (split 70 (split 71 run (split 73 run (split 74 run run)))
      (split 71 run (split 72 run (split 73 (split 74 run run) (split 74 run (split 75 run (split
      76 run (split 77 run (split 78 run run))))))))))
    (twin 69 65 rfl (split 70 (split 72 run (split 73 run (split 74 run (split 75 run run))))
      (split 71 (split 72 run (split 74 run run)) (split 72 run (split 73 run (split 74 run (split
      75 run (split 76 run (split 77 run (split 78 run run)))))))))
    (twin 70 64 rfl (split 71 (split 73 run (split 74 run run)) (split 72 run (split 73 run (split
      74 run (split 75 run (split 76 run (split 77 run run)))))))
    (twin 71 63 rfl (split 59 run (split 60 (split 72 run run) (split 61 run run)))
    (twin 72 62 rfl (split 60 run (split 61 run run))
    (twin 73 61 rfl run
    (twin_end run)))))))

private theorem some_progression (r : Nat → Bool) : Mono r := by
  by_contra hn
  have fit : ∀ q, Fits q initial := by
    refine fun q => ⟨fun p t _ _ _ => ?_, fun x hx => ?_⟩
    · change (forbidden emptyMarks p).testBit (7*t) = false
      simp [forbidden_eq, emptyMarks]
    · have h : ∀ x : Fin 135, full.testBit (7*x.val) = true := by decide +kernel
      exact h ⟨x,hx.1⟩
  exact complete r hn (fit _) (fit _)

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

private theorem lower_witness : 134 ∉ mixedMonoAPGuaranteeSet 3 12 := by
  let q (i : ℕ) : Fin 2 := if (0x100802450128800c0045202890040200 : ℕ).testBit i then 0 else 1
  have red : ∀ a d : Fin 134, 0 < d.val → a.val + 2*d.val < 134 →
      ¬ ∀ i : Fin 3, q (a.val + i.val*d.val) = 0 := by decide +kernel
  have blue : ∀ a d : Fin 134, 0 < d.val → a.val + 11*d.val < 134 →
      ¬ ∀ i : Fin 12, q (a.val + i.val*d.val) = 1 := by decide +kernel
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 12) q 1 hb
    exact blue a d hd hbound hc

/-- A colouring with a monochromatic progression in the sense of the hypotheses. -/
theorem exact_value : type_of% @Green14.W_3_12 := by
  have upper : 135 ∈ mixedMonoAPGuaranteeSet 3 12 := by
    intro c
    let r (i : ℕ) : Bool := if hi : i < 135 then decide (c ⟨i+1, by constructor <;> omega⟩ = 1) else false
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
        have := Nat.mul_le_mul_right d (show i.val ≤ 11 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by simp only [if_true]; omega)
        simpa [r, hi] using hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 12 134 ⟨135,upper⟩ lower_witness)

end OMA.Mixed12

theorem OMA.solution : type_of% @Green14.W_3_12 := by
  exact OMA.Mixed12.exact_value
