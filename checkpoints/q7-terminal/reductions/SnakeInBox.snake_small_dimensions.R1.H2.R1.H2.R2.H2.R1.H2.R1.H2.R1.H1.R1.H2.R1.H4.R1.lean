import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
 (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 106 → False) ∧ (¬f 12 → ¬f 44 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 124 → False) ∧ (f 67 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) ∧ (¬f 12 → ¬f 44 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 112 → ¬f 124 → False) ∧ (f 52 → f 116 → False) ∧ (f 10 → f 74 → f 76 → False) ∧ (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False) ∧ (f 48 → f 60 → f 64 → f 76 → f 84 → ¬f 94 → f 96 → False) ∧ (¬f 2 → ¬f 36 → ¬f 100 → False) ∧ (¬f 12 → ¬f 43 → ¬f 107 → False) ∧ (f 84 → f 96 → f 120 → f 126 → False) ∧ (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False) ∧ (¬f 12 → ¬f 63 → ¬f 127 → False) ∧ (f 12 → False) ∧ (¬f 67 → False) ∧ (f 112 → False) ∧ (f 124 → False) ∧ (¬f 60 → False) ∧ (¬f 76 → False) ∧ (f 44 → False) ∧ (f 68 → False) ∧ (¬f 96 → False) ∧ (f 80 → False) ∧ (¬f 48 → False) ∧ (¬f 84 → False) ∧ (f 92 → False) ∧ (¬f 103 → False) ∧ (f 36 → False) ∧ (f 100 → False) ∧ (¬f 38 → False) ∧ (¬f 27 → False) ∧ (f 99 → False)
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
 (f 15 → f 16 → f 48 → False) ∧ (f 14 → f 16 → f 48 → False) ∧ (f 16 → f 32 → f 48 → False) ∧ (f 26 → f 27 → f 28 → f 60 → False) ∧ (f 20 → f 27 → f 28 → f 60 → False) ∧ (f 2 → f 34 → f 38 → f 42 → False) ∧ (f 38 → f 42 → f 46 → f 48 → False) ∧ (f 38 → f 46 → f 48 → f 62 → False) ∧ (f 51 → f 52 → f 56 → f 60 → False) ∧ (f 22 → f 38 → f 54 → f 56 → False) ∧ (f 27 → f 59 → f 60 → f 63 → False) ∧ (f 27 → f 43 → f 59 → f 60 → False) ∧ (f 48 → f 60 → f 63 → f 64 → False) ∧ (f 48 → f 60 → f 62 → f 64 → False) ∧ (f 48 → f 56 → f 60 → f 64 → False) ∧ (f 67 → f 75 → f 83 → False) ∧ (f 67 → f 75 → f 76 → f 79 → False) ∧ (f 67 → f 75 → f 76 → f 107 → False) ∧ (f 11 → f 67 → f 75 → f 76 → False) ∧ (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False) ∧ (f 103 → f 104 → f 120 → False) ∧ (¬f 22 → ¬f 36 → ¬f 86 → ¬f 100 → False) ∧ (¬f 23 → ¬f 36 → ¬f 87 → ¬f 100 → False) ∧ (¬f 26 → ¬f 36 → ¬f 90 → ¬f 100 → False) ∧ (¬f 36 → ¬f 42 → ¬f 100 → ¬f 106 → False) ∧ (¬f 36 → ¬f 56 → ¬f 100 → ¬f 120 → False) ∧ (¬f 36 → ¬f 62 → ¬f 100 → ¬f 126 → False)
section
set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro r1 r2 z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  obtain ⟨p54,p60,p75,p80,p89,p94,p95,p97,p98,p100,p105,p112,p118,p128,p129,p133,p137,p138,p139,p140,p141,p142,p143,p144,p151,p152,p156,p159,p160,p161,p162,p163⟩ := r1 z w d h
  obtain ⟨p1,p2,p3,p5,p6,p8,p12,p13,p15,p20,p24,p25,p32,p33,p34,p35,p37,p38,p39,p40,p43,p45,p46,p47,p50,p51,p52⟩ := r2 z w d h
  have p181 := fun a b => p98 a (fun z => p159 z) b
  have p182 := fun a => p181 a (fun z => p160 z)
  have p187 := fun a b c d e u5 => p40 a b c d e u5 (fun z => p152 z)
  have p188 := fun a b c d e => p187 a (fun z => p141 z) b c d e
  have p189 := fun a b c d => p139 (fun z => p188 a b c z d)
  have p190 := fun a b c => p189 a b c (fun z => p143 z)
  have p191 := fun a b => p190 (fun z => p128 z) a b
  have p194 := fun a b c => p45 a (fun z => p159 z) b c
  have p195 := fun a b => p194 a b (fun z => p160 z)
  have p196 := fun a b c => p46 a (fun z => p159 z) b c
  have p197 := fun a b => p196 a b (fun z => p160 z)
  have p198 := fun a b c => p47 a b c (fun z => p160 z)
  have p199 := fun a b => p198 a (fun z => p159 z) b
  have p200 := fun a b c => p51 (fun z => p159 z) a b c
  have p201 := fun a b => p200 a (fun z => p160 z) b
  have p202 := fun a b c => p50 a b (fun z => p160 z) c
  have p203 := fun a b => p202 (fun z => p159 z) a b
  have p204 := fun a b => p118 (fun z => p128 z) a b
  have p207 := fun a b c => p162 (fun z => p6 a z b c)
  have p208 := fun a b => p138 (fun z => p207 a b z)
  have p209 := fun a b c => p138 (fun z => p5 a b c z)
  have p210 := fun a b => p162 (fun z => p209 a z b)
  have p211 := fun a b c => p162 (fun z => p24 z a b c)
  have p212 := fun a b => p138 (fun z => p211 a z b)
  have p213 := fun a b c => p161 (fun z => p13 z a b c)
  have p214 := fun a b => p144 (fun z => p213 a z b)
  have p215 := fun a b c => p52 a b (fun z => p160 z) c
  have p216 := fun a b => p215 (fun z => p159 z) a b
  have p220 := fun a b c => p182 (fun z => p8 z a b c)
  have p221 := fun a b => p161 (fun z => p220 a z b)
  have p222 := fun a b => p156 (fun z => p43 z a b)
  have p223 := fun a b c => p138 (fun z => p32 a z b c)
  have p224 := fun a b => p144 (fun z => p223 z a b)
  have p225 := fun a b c => p144 (fun z => p33 z a b c)
  have p226 := fun a b => p138 (fun z => p225 z a b)
  have p228 := fun a b => p129 (fun z => p35 z a b)
  have p229 := fun a b c => p129 (fun z => p37 z a b c)
  have p230 := fun a b => p139 (fun z => p229 a z b)
  have p231 := fun a b c => p139 (fun z => p38 a b z c)
  have p232 := fun a b => p129 (fun z => p231 z a b)
  have p233 := fun a b c => p129 (fun z => p39 a z b c)
  have p234 := fun a b => p139 (fun z => p233 a b z)
  have p235 := fun a b c => p144 (fun z => p34 z a b c)
  have p236 := fun a b => p138 (fun z => p235 a z b)
  have p237 := fun a b c => p161 (fun z => p12 z a b c)
  have p238 := fun a b => p144 (fun z => p237 a b z)
  have p240 := fun a b => p144 (fun z => p3 a b z)
  have p244 := fun a b c => p162 (fun z => p25 z a b c)
  have p245 := fun a b => p138 (fun z => p244 a b z)
  have p248 := fun a b c => p138 (fun z => p15 a b c z)
  have p249 := fun a b => p144 (fun z => p2 a b z)
  have p250 := fun a b => p144 (fun z => p1 a b z)
  have p253 := fun a b c => p161 (fun z => p20 a z b c)
  have p271 := fun a b c d e u5 => p54 a b c d (fun z => p143 z) e u5
  have p272 := fun a b c d e => p271 a b c d (fun z => p152 z) e
  have p273 := fun a b c d => p272 a (fun z => p141 z) b c d
  have p274 := fun a b c => p273 (fun z => p128 z) a b c
  have p275 := fun a b => p139 (fun z => p274 a z b)
  have p279 := fun a b c d => p129 (fun z => p75 z a b c d)
  have p280 := fun a b c => p279 a b c (fun z => p163 z)
  have p281 := fun a b => p151 (fun z => p280 a z b)
  have p301 := fun a b c d e u5 g h i j => p139 (fun z => p60 a b c d z e u5 g h i j)
  have p302 := fun a b c d e u5 g h i => p301 a b c d e u5 (fun z => p160 z) g h i
  have p303 := fun a b c d e u5 g h => p302 a b c d (fun z => p143 z) e u5 g h
  have p304 := fun a b c d e u5 g => p303 a b c d (fun z => p152 z) e u5 g
  have p305 := fun a b c d e u5 => p304 a b c d e u5 (fun z => p137 z)
  have p306 := fun a b c d e => p305 a (fun z => p140 z) b c d e
  have p307 := fun a b c d => p306 (fun z => p128 z) a b c d
  have p308 := fun a b c => p307 a b c (fun z => p133 z)
  have p309 := fun a b => p308 (fun z => p141 z) a b
  have p330 := fun a b c d e => p139 (fun z => p95 a b z c d e)
  have p331 := fun a b c d => p129 (fun z => p330 z a b c d)
  have p332 := fun a b c => p142 (fun z => p331 a z b c)
  have p333 := fun a b => p156 (fun z => p332 a z b)
  have p343 := fun a b c d e u5 g h i j => p80 a b (fun z => p141 z) c d e u5 g h i j
  have p344 := fun a b c d e u5 g h i => p343 a b c d e u5 g h i (fun z => p137 z)
  have p345 := fun a b c d e u5 g h => p344 a b c d e (fun z => p152 z) u5 g h
  have p346 := fun a b c d e u5 g => p345 a (fun z => p140 z) b c d e u5 g
  have p347 := fun a b c d e u5 => p139 (fun z => p346 a b z c d e u5)
  have p348 := fun a b c d e => p347 (fun z => p128 z) a b c d e
  have p349 := fun a b c d => p348 a b (fun z => p160 z) c d
  have p350 := fun a b c => p349 a (fun z => p143 z) b c
  have p351 := fun a b => p350 a b (fun z => p133 z)
  have p356 := fun a b => p139 (fun z => p94 a b z)
  have p382 := fun a b c d e u5 => p138 (fun z => p97 a z b c d e u5)
  have p383 := fun a b c d e => p151 (fun z => p382 a b c z d e)
  have p384 := fun a b c d => p144 (fun z => p383 z a b c d)
  have p385 := fun a b c => p139 (fun z => p384 a z b c)
  have p386 := fun a b => p142 (fun z => p385 a b z)
  have p391 := fun a b => p100 (fun z => p128 z) a b
  have p421 := fun a b c d e => p151 (fun z => p112 a z b c d e)
  have p422 := fun a b c d => p144 (fun z => p421 z a b c d)
  have p423 := fun a b c => p142 (fun z => p422 z a b c)
  have p424 := fun a b => p423 (fun z => p160 z) a b
  have p439 := fun a b c => p151 (fun z => p105 z a b c)
  have p440 := fun a b => p142 (fun z => p439 z a b)
  exact ⟨p248,p253,p201,p203,p204,p216,p309,p351,p391,p191,p195,p197,p199,p222,p275,p333,p424,p440,p89,p232,p281,p386,p208,p210,p212,p214,p221,p224,p226,p228,p230,p234,p236,p238,p240,p245,p249,p250,p356,p139,p144,p160,p162,p152,p159,p163⟩
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
