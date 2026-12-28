import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 64 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 99 → f 103 → f 120 → f 127 → False) ∧ (¬f 12 → f 67 → f 76 → f 78 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False) ∧ (¬f 12 → ¬f 66 → f 70 → ¬f 75 → f 76 → ¬f 90 → ¬f 92 → False) ∧ (¬f 56 → f 96 → f 103 → ¬f 116 → f 120 → f 127 → False) ∧ (f 24 → ¬f 36 → f 56 → ¬f 100 → f 126 → f 127 → False) ∧ (¬f 66 → f 74 → f 94 → f 96 → ¬f 106 → f 126 → False) ∧ (f 76 → ¬f 83 → f 84 → f 86 → f 90 → ¬f 116 → False) ∧ (f 20 → f 52 → f 60 → ¬f 100 → ¬f 120 → False) ∧ (f 76 → f 78 → f 86 → f 106 → f 126 → False) ∧ (¬f 12 → f 26 → ¬f 43 → ¬f 120 → False) ∧ (f 20 → ¬f 23 → f 52 → f 63 → False) ∧ (¬f 67 → False) ∧ (¬f 60 → False) ∧ (¬f 96 → False) ∧ (¬f 84 → False) ∧ (f 100 → False) ∧ (¬f 27 → False) ∧ (f 73 → False) ∧ (f 44 → False) ∧ (f 80 → False) ∧ (f 92 → False) ∧ (f 71 → False) ∧ (f 99 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 71 → ¬f 73 → ¬f 78 → ¬f 80 → f 82 → f 84 → ¬f 88 → f 90 → ¬f 102 → ¬f 104 → False) ∧ (¬f 12 → ¬f 20 → ¬f 66 → f 76 → ¬f 88 → f 94 → f 96 → ¬f 116 → False) ∧ (f 27 → f 42 → f 48 → ¬f 52 → f 62 → ¬f 124 → ¬f 188 → False) ∧ (¬f 20 → ¬f 68 → ¬f 83 → ¬f 88 → ¬f 92 → ¬f 116 → False) ∧ (¬f 39 → f 67 → f 103 → f 107 → f 120 → f 127 → False) ∧ (¬f 73 → ¬f 78 → f 87 → f 95 → f 96 → ¬f 109 → False) ∧ (¬f 32 → f 76 → f 84 → ¬f 94 → f 96 → f 127 → False) ∧ (¬f 20 → f 67 → f 76 → f 87 → f 96 → ¬f 116 → False) ∧ (¬f 20 → f 76 → ¬f 82 → f 96 → ¬f 116 → False) ∧ (¬f 20 → f 76 → ¬f 83 → f 86 → f 90 → False) ∧ (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False) ∧ (f 32 → ¬f 43 → ¬f 52 → False) ∧ (¬f 103 → False) ∧ (f 124 → False) ∧ (¬f 76 → False) ∧ (¬f 48 → False) ∧ (f 102 → False) ∧ (¬f 38 → False) ∧ (f 12 → False) ∧ (f 66 → False) ∧ (f 68 → False) ∧ (f 39 → False) ∧ (f 88 → False) ∧ (f 36 → False)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro r1 r2 z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge := h.2.1
  have pin : f 8 := by
    have sub : ([0,12,48,7] : List Nat) ⊆ d := h.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 7).mp (sub (by simp))
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,a,by simp [e]⟩
    have e' : (z j).1=(z 0).1 := by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,b,by simp [e']⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      (a-1)%64 ≠ (b-1)%64 ∧ (a-1)%64 ≠ (c-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧
      (∀ y ∈ [a,b,c], (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False := by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,near⟩ := ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩ := hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val := by
      obtain ⟨e,r⟩ := near y hy
      apply (edge i j).mp
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq := si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩ := ha
    obtain ⟨v,bv,sv⟩ := hb
    obtain ⟨t,ct,st⟩ := hc
    have u1 := next a (by simp) u au su
    have v1 := next b (by simp) v bv sv
    have t1 := next c (by simp) t ct st
    have uv : u ≠ v := by intro e; subst v; exact ab (au.symm.trans bv)
    have ut : u ≠ t := by intro e; subst t; exact ac (au.symm.trans ct)
    have vt : v ≠ t := by intro e; subst t; exact bd (bv.symm.trans ct)
    omega
  have p7 : (f 23 → f 27 → f 31 → f 63 → False) := fun a b c d => upper 31 23 27 63 (by decide) c a b d
  have p9 : (f 38 → f 40 → f 48 → False) := fun a b c => upper 40 38 48 8 (by decide) b a c pin
  have p14 : (f 43 → f 47 → f 48 → f 63 → False) := fun a b c d => upper 47 43 48 63 (by decide) b a c d
  have p16 : (f 20 → f 51 → f 52 → f 60 → False) := fun a b c d => upper 52 20 51 60 (by decide) c a b d
  have p17 : (f 50 → f 52 → f 56 → f 60 → False) := fun a b c d => upper 52 50 56 60 (by decide) b a c d
  have p18 : (f 20 → f 50 → f 52 → f 60 → False) := fun a b c d => upper 52 20 50 60 (by decide) c a b d
  have p23 : (f 26 → f 42 → f 58 → f 60 → False) := fun a b c d => upper 58 26 42 60 (by decide) c a b d
  have p41 : (f 82 → f 84 → f 86 → f 90 → False) := fun a b c d => upper 82 84 86 90 (by decide) a b c d
  have p42 : (f 86 → f 94 → f 96 → f 126 → False) := fun a b c d => upper 94 86 96 126 (by decide) b a c d
  obtain ⟨p110,p124,p122,p55,p107,p74,p85,p90,p77,p101,p147,p129,p138,p142,p151,p160,p162,p130,p140,p143,p152,p157,p163⟩ := r1 z w d h
  obtain ⟨p93,p125,p121,p120,p81,p70,p84,p113,p119,p115,p150,p134,p156,p137,p139,p144,p155,p161,p128,p131,p141,p146,p153,p159⟩ := r2 z w d h
  have p183 := fun a b => p144 (fun z => p9 a b z)
  have p184 := fun a => p161 (fun z => p183 z a)
  have p193 := fun a b c => p151 (fun z => p41 a z b c)
  have p205 := fun a b c => p138 (fun z => p16 a b c z)
  have p206 := fun a b c => p138 (fun z => p18 a b c z)
  have p219 := fun a b c => p162 (fun z => p7 a z b c)
  have p227 := fun a b c => p138 (fun z => p23 a b c z)
  have p239 := fun a b c => p144 (fun z => p14 a b z c)
  have p241 := fun a b c d e => p120 a (fun z => p141 z) b c d e
  have p242 := fun a b c d => p241 a b c (fun z => p152 z) d
  have p243 := fun a b c => p242 a b (fun z => p153 z) c
  have p246 := fun a b c => p138 (fun z => p17 a b c z)
  have p251 := fun a b c => p142 (fun z => p42 a b z c)
  have p256 := fun a b c d e => p70 (fun z => p130 z) a b c d e
  have p257 := fun a b c d => p142 (fun z => p256 a b c z d)
  have p258 := fun a b c d e => p156 (fun z => p55 a b z c d e)
  have p259 := fun a b c d => p142 (fun z => p258 a z b c d)
  have p265 := fun a b c d => p139 (fun z => p115 a z b c d)
  have p278 := fun a b c d => p139 (fun z => p77 z a b c d)
  have p288 := fun a b c d => p139 (fun z => p119 a z b c d)
  have p289 := fun a b c => p142 (fun z => p288 a b z c)
  have p320 := fun a b c d e => p129 (fun z => p81 a z b c d e)
  have p321 := fun a b c d => p320 (fun z => p146 z) a b c d
  have p322 := fun a b c => p156 (fun z => p321 z a b c)
  have p323 := fun a b c d e u5 g h i => p151 (fun z => p93 a b c d e z u5 g h i)
  have p324 := fun a b c d e u5 g h => p323 a (fun z => p130 z) b c d e u5 g h
  have p325 := fun a b c d e u5 g => p324 a b (fun z => p143 z) c d e u5 g
  have p326 := fun a b c d e u5 => p325 (fun z => p157 z) a b c d e u5
  have p327 := fun a b c d e => p326 a b c d (fun z => p155 z) e
  have p328 := fun a b c d => p327 a b (fun z => p153 z) c d
  have p334 := fun a b c d e => p151 (fun z => p84 a b z c d e)
  have p335 := fun a b c d => p142 (fun z => p334 a b c z d)
  have p336 := fun a b c => p139 (fun z => p335 a z b c)
  have p337 := fun a b c d e => p151 (fun z => p85 a b z c d e)
  have p338 := fun a b c d => p139 (fun z => p337 z a b c d)
  have p341 := fun a b c d e => p74 (fun z => p131 z) a b c d e
  have p342 := fun a b c d => p142 (fun z => p341 a b z c d)
  have p367 := fun a b c d e u5 => p121 a b c d e (fun z => p137 z) u5
  have p368 := fun a b c d e => p162 (fun z => p367 z a b c d e)
  have p369 := fun a b c d => p144 (fun z => p368 a z b c d)
  have p370 := fun a b c d => p138 (fun z => p90 a b z c d)
  have p371 := fun a b c => p370 a b (fun z => p160 z) c
  have p375 := fun a b c d e => p107 a b c (fun z => p160 z) d e
  have p376 := fun a b c d => p375 a (fun z => p159 z) b c d
  have p387 := fun a b c d e u5 => p122 (fun z => p128 z) a b c d e u5
  have p388 := fun a b c d e => p387 (fun z => p131 z) a b c d e
  have p389 := fun a b c d => p139 (fun z => p388 a b z c d)
  have p390 := fun a b c => p389 a b c (fun z => p152 z)
  have p392 := fun a b c => p101 (fun z => p128 z) a b c
  have p393 := fun a b c d e u5 g => p124 a b c d e u5 (fun z => p152 z) g
  have p394 := fun a b c d e u5 => p129 (fun z => p393 a z b c d e u5)
  have p395 := fun a b c d e => p394 (fun z => p128 z) a b c d e
  have p396 := fun a b c d => p395 a b c (fun z => p153 z) d
  have p397 := fun a b c => p139 (fun z => p396 z a b c)
  have p404 := fun a b c d e => p129 (fun z => p113 a z b c d e)
  have p405 := fun a b c d => p142 (fun z => p404 a b c z d)
  have p406 := fun a b c => p139 (fun z => p405 a z b c)
  have p409 := fun a b c d e u5 g => p125 a b c d (fun z => p153 z) e u5 g
  have p410 := fun a b c d e u5 => p409 (fun z => p128 z) a b c d e u5
  have p411 := fun a b c d e => p142 (fun z => p410 a b c d z e)
  have p412 := fun a b c d => p411 a (fun z => p131 z) b c d
  have p413 := fun a b c => p139 (fun z => p412 a z b c)
  have p425 := fun a b c d e u5 g h i j k l m n o p => p110 a b c d e u5 g h i (fun z => p143 z) j k l m n o p
  have p426 := fun a b c d e u5 g h i j k l m n o => p129 (fun z => p425 a b c d e z u5 g h i j k l m n o)
  have p427 := fun a b c d e u5 g h i j k l m n => p142 (fun z => p426 a b c d e u5 g h i j z k l m n)
  have p428 := fun a b c d e u5 g h i j k l m => p427 a b c d e u5 g (fun z => p130 z) h i j k l m
  have p429 := fun a b c d e u5 g h i j k l => p428 a b (fun z => p140 z) c d e u5 g h i j k l
  have p430 := fun a b c d e u5 g h i j k => p429 a b c d e u5 g (fun z => p152 z) h i j k
  have p431 := fun a b c d e u5 g h i j => p151 (fun z => p430 a b c d e u5 z g h i j)
  have p432 := fun a b c d e u5 g h i => p144 (fun z => p431 a b z c d e u5 g h i)
  have p433 := fun a b c d e u5 g h => p432 (fun z => p146 z) a b c d e u5 g h
  have p434 := fun a b c d e u5 g => p433 (fun z => p184 z) a b c d e u5 g
  have p435 := fun a b c d e u5 => p434 a b (fun z => p157 z) c d e u5
  have p436 := fun a b c d e => p156 (fun z => p435 a b c z d e)
  have p437 := fun a b c d => p436 a b (fun z => p163 z) c d
  have p438 := fun a b c => p437 a (fun z => p141 z) b c
  exact ⟨p259,p150,p257,p328,p338,p342,p369,p265,p278,p376,p147,p243,p289,p322,p336,p392,p406,p413,p438,p134,p371,p390,p397,p251,p193,p205,p206,p219,p227,p239,p246,p140⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
