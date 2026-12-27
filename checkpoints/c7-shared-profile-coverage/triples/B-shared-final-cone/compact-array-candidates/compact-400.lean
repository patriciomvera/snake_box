import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → ∀ c ∈ ([[-538, 306, 87, 296, 295, 294], [-87, -57], [-90, 14], [114], [14]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
def H2 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → ∀ c ∈ ([[-109, -57, -90, -14], [57, -90, 39], [-15, -57], [106], [102]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
def H3 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → ∀ c ∈ ([[57, -93, -115, 53], [53, -90, 39], [538, -57], [-39], [-53], [27]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
def H4 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → ∀ c ∈ ([[-12, -93, 53], [61, -90, 39], [-45, -57], [-14, -57], [-87], [93]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 f hs
  let Sat := fun w : Nat => ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0)
  have hs0 := hs
  rcases hs with ⟨hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish⟩
  have v227037 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [-538, 306, 87, 296, 295, 294] (by decide)) (by decide)
  have v318295 : Sat 0x80000000000000080000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [-87, -57] (by decide)) (by decide)
  have v269123 : Sat 0x2000000000000000000000000000000000000010000000 := q7_signed_clause_word (h1 f hs0 [-90, 14] (by decide)) (by decide)
  have v338693 : Sat 0x1000000000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [114] (by decide)) (by decide)
  have v326476 : Sat 0x10000000 := q7_signed_clause_word (h1 f hs0 [14] (by decide)) (by decide)
  have v267418 : Sat 0x8000000002000000000000000080000000000000000000020000000 := q7_signed_clause_word (h2 f hs0 [-109, -57, -90, -14] (by decide)) (by decide)
  have v305572 : Sat 0x2000000000000000040000000040000000000000000000 := q7_signed_clause_word (h2 f hs0 [57, -90, 39] (by decide)) (by decide)
  have v319731 : Sat 0x80000000000000000000080000000 := q7_signed_clause_word (h2 f hs0 [-15, -57] (by decide)) (by decide)
  have v338261 : Sat 0x100000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h2 f hs0 [106] (by decide)) (by decide)
  have v349219 : Sat 0x1000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h2 f hs0 [102] (by decide)) (by decide)
  have v308800 : Sat 0x8000000000080000000000000000040400000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [57, -93, -115, 53] (by decide)) (by decide)
  have v305492 : Sat 0x2000000000000000000400000040000000000000000000 := q7_signed_clause_word (h3 f hs0 [53, -90, 39] (by decide)) (by decide)
  have v319675 : Sat 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [538, -57] (by decide)) (by decide)
  have v337023 : Sat 0x80000000000000000000 := q7_signed_clause_word (h3 f hs0 [-39] (by decide)) (by decide)
  have v346706 : Sat 0x800000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [-53] (by decide)) (by decide)
  have v333253 : Sat 0x40000000000000 := q7_signed_clause_word (h3 f hs0 [27] (by decide)) (by decide)
  have v309810 : Sat 0x80000000000000000000400000000000000000002000000 := q7_signed_clause_word (h4 f hs0 [-12, -93, 53] (by decide)) (by decide)
  have v305469 : Sat 0x2000000000000004000000000040000000000000000000 := q7_signed_clause_word (h4 f hs0 [61, -90, 39] (by decide)) (by decide)
  have v313833 : Sat 0x80000080000000000000000000000 := q7_signed_clause_word (h4 f hs0 [-45, -57] (by decide)) (by decide)
  have v319732 : Sat 0x80000000000000000000020000000 := q7_signed_clause_word (h4 f hs0 [-14, -57] (by decide)) (by decide)
  have v349207 : Sat 0x80000000000000000000000000000000000000000000 := q7_signed_clause_word (h4 f hs0 [-87] (by decide)) (by decide)
  have v337106 : Sat 0x40000000000000000000000000000000000000000000000 := q7_signed_clause_word (h4 f hs0 [93] (by decide)) (by decide)
  have v1 : Sat 0x4 := by
    exact q7_literal_word (f:=f) (k:=1) (b:=true) ((hp 0 (by decide)).1) (by decide)
  have v2 : Sat 0x400000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=65) (b:=true) ((hp 0 (by decide)).2.1) (by decide)
  have v258 : Sat 0x200020022000 := by
    rcases q7_root_upper (f:=f) (i:=6) (a:=8) (b:=14) (c:=22) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v828 : Sat 0x200000000000000000000000000020202000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=26) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v831 : Sat 0x200000000000000020000000000000202000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v834 : Sat 0x200000000000000020000000000020002000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=26) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v879 : Sat 0x80000000000080808000000000 := by
    rcases q7_root_upper (f:=f) (i:=19) (a:=23) (b:=27) (c:=51) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v951 : Sat 0x8000000000000000000000000000000a80000000000 := by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=23) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1036 : Sat 0x10000000000000001000000000001001240000001000 := by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=18) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 30, 6, 54, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 30, 6, 54, 86] : List Nat), (0x10000000000000001000000000001001240000001000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1039 : Sat 0x10000000000000000000000000001001241000001000 := by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=54) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 18, 30, 6, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 18, 30, 6, 86] : List Nat), (0x10000000000000000000000000001001241000001000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1085 : Sat 0x2a00000020000 := by
    rcases q7_root_upper (f:=f) (i:=24) (a:=23) (b:=22) (c:=8) (ns:=[23, 22, 20, 32, 8, 56, 88]) (fun h => (hdeg ⟨23,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=24) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1386 : Sat 0x2020200020000000 := by
    rcases q7_root_upper (f:=f) (i:=30) (a:=26) (b:=22) (c:=14) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2377 : Sat 0x4000000000000000000000000000404180000000400000004000000000 := by
    rcases q7_root_lower (f:=f) (i:=51) (omitted:=49) (ns:=[52, 49, 55, 59, 35, 19, 115]) (rest:=[52, 55, 59, 35, 19, 115]) (fun h => (hdeg ⟨50,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([52, 55, 59, 35, 19, 115] : List Nat), (0x4000000000000000000000000000404180000000400000004000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (50%64).testBit)%2=0)) h.1)
  have v2385 : Sat 0x2a0000002000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=36) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2386 : Sat 0x2a0000000000000020000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=20) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2396 : Sat 0x20000000000000000000000000000000280000002000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=36) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2397 : Sat 0x20000000000000000000000000000000280000000000000020000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=20) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2543 : Sat 0x800000000000000000000000000000008880000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=51) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2548 : Sat 0x800000000000000000000000000000008800000080000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2553 : Sat 0x8080000080000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=23) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2554 : Sat 0x800000000000000000000000000000008080000080000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2555 : Sat 0x800000000000000000000000000000008080000000000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2559 : Sat 0x800000000000000000000000000000008000000080000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=39) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2729 : Sat 0x880080000000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=57) (b:=51) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2740 : Sat 0x800080008000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=43) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2742 : Sat 0x80000000000000000000000000000000800080000000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2743 : Sat 0x80000000000000000000000000000000800000008000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=43) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2826 : Sat 0x8080800080000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=61) (a:=57) (b:=53) (c:=45) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3689 : Sat 0x2a000000000000000000000000000000200000000 := by
    rcases q7_root_upper (f:=f) (i:=80) (a:=79) (b:=78) (c:=16) (ns:=[79, 78, 76, 72, 96, 112, 16]) (fun h => (hdeg ⟨79,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=16) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3804 : Sat 0x2020200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=90) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3807 : Sat 0x2000000000000020200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3810 : Sat 0x2000000000002000200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=90) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3933 : Sat 0x80000000000080028000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=86) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3943 : Sat 0x80000000000080088000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3947 : Sat 0x80000000000000088000000000000000000000000000000080000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=117) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3949 : Sat 0x80000000000080008080000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=81) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3954 : Sat 0x80000000000080008000000080000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=93) (b:=69) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=69) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4135 : Sat 0x8000000000000080800080000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=81) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4137 : Sat 0x8000000000000080800000008000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=73) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4519 : Sat 0x400040458000000000000000000000000000000040000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=97) (omitted:=65) (ns:=[98, 99, 101, 105, 113, 65, 33]) (rest:=[98, 99, 101, 105, 113, 33]) (fun h => (hdeg ⟨96,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([98, 99, 101, 105, 113, 33] : List Nat), (0x400040458000000000000000000000000000000040000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (96%64).testBit)%2=0)) h.1)
  have v4526 : Sat 0x202028000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=98) (a:=97) (b:=102) (c:=106) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4546 : Sat 0x2000202020000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=98) (a:=102) (b:=106) (c:=114) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4669 : Sat 0x8000000a800000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=103) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4673 : Sat 0x80000002808000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=97) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4855 : Sat 0x8000000a80000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=107) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4862 : Sat 0x8000000280008000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=97) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4865 : Sat 0x8000000280000000000000008000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=121) (c:=73) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5228 : Sat 0x8082800000000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=113) (a:=114) (b:=117) (c:=121) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5248 : Sat 0x8080800000008000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=113) (a:=117) (b:=121) (c:=97) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5311 : Sat 0x10102400000010000000100000000000000010000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=116) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 118, 122, 98, 82, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 118, 122, 98, 82, 50] : List Nat), (0x10102400000010000000100000000000000010000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5315 : Sat 0x10112400000010000000000000000000000010000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=82) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 116, 118, 122, 98, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 116, 118, 122, 98, 50] : List Nat), (0x10112400000010000000000000000000000010000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5363 : Sat 0x2a000000000000000000000000000000200000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=116) (a:=115) (b:=114) (c:=52) (ns:=[115, 114, 120, 124, 100, 84, 52]) (fun h => (hdeg ⟨115,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5444 : Sat 0x400480400000400000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=118) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[119, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([119, 113, 125, 101, 85, 53] : List Nat), (0x400480400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5445 : Sat 0x400180400000400000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=119) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 113, 125, 101, 85, 53] : List Nat), (0x400180400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5448 : Sat 0x400580400000000000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=101) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 85, 53] : List Nat), (0x400580400000000000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5449 : Sat 0x400580400000400000000000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=85) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 101, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 101, 53] : List Nat), (0x400580400000400000000000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5457 : Sat 0x282000002000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=102) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5458 : Sat 0x282000000000000020000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=86) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5517 : Sat 0x888000008000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=103) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5518 : Sat 0x888000000000000080000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=87) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5530 : Sat 0x808000008000000000000000000000008000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=115) (b:=103) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5535 : Sat 0x800000008000000080000000000000008000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=103) (b:=87) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5629 : Sat 0x418000400040000000400000000000000040000000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=123) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 125, 113, 105, 89, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 125, 113, 105, 89, 57] : List Nat), (0x418000400040000000400000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5633 : Sat 0x458000400040000000000000000000000040000000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=89) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 123, 125, 113, 105, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 123, 125, 113, 105, 57] : List Nat), (0x458000400040000000000000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5644 : Sat 0x28002000200000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=122) (a:=121) (b:=114) (c:=106) (ns:=[121, 124, 126, 114, 106, 90, 58]) (fun h => (hdeg ⟨121,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5704 : Sat 0x88008000800000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=123) (a:=121) (b:=115) (c:=107) (ns:=[124, 121, 127, 115, 107, 91, 59]) (fun h => (hdeg ⟨122,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5803 : Sat 0x808080000000000080000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=125) (a:=121) (b:=117) (c:=93) (ns:=[126, 127, 121, 117, 109, 93, 61]) (fun h => (hdeg ⟨124,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5959 : Sat 0x20 := by
    exact q7_literal_word (f:=f) (k:=2) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5960 : Sat 0x2000000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=66) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5961 : Sat 0x80 := by
    exact q7_literal_word (f:=f) (k:=3) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5962 : Sat 0x8000000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=67) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5963 : Sat 0x1000000000000000000000000000000010000000 := by
    rcases (hfill ⟨13,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=true) h (by decide)
  have v5964 : Sat 0x4000000000000000000000000000000040000000 := by
    rcases (hfill ⟨14,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=true) h (by decide)
  have v5965 : Sat 0x10000000000000000000000000000000100000000000 := by
    rcases (hfill ⟨21,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=true) h (by decide)
  have v5966 : Sat 0x40000000000000000000000000000000400000000000 := by
    rcases (hfill ⟨22,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=23) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=true) h (by decide)
  have v5967 : Sat 0x1000000000000000000000000000000010000000000000 := by
    rcases (hfill ⟨25,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=26) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) h (by decide)
  have v5971 : Sat 0x4000000000000000000000000000000040000000000000000000 := by
    rcases (hfill ⟨38,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=39) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=true) h (by decide)
  have v5973 : Sat 0x400000000000000000000000000000004000000000000000000000 := by
    rcases (hfill ⟨42,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=43) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=true) h (by decide)
  have v5974 : Sat 0x4000000000000000000000000000000040000000000000000000000 := by
    rcases (hfill ⟨44,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=45) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=true) h (by decide)
  have v5975 : Sat 0x1000000000000000000000000000000010000000000000000000000000 := by
    rcases (hfill ⟨49,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=50) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=true) h (by decide)
  have v5976 : Sat 0x4000000000000000000000000000000040000000000000000000000000 := by
    rcases (hfill ⟨50,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=true) h (by decide)
  have v5977 : Sat 0x40000000000000000000000000000000400000000000000000000000000 := by
    rcases (hfill ⟨52,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=53) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=true) h (by decide)
  have v5978 : Sat 0x4000000000000000000000000000000040000000000000000000000000000 := by
    rcases (hfill ⟨56,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=57) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=true) h (by decide)
  have v5980 : Sat 0x4000000040004045000000000000000000000000000000000 := by
    obtain ⟨j,h⟩ := (hp 0 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x4000000040004045000000000000000000000000000000000 : Nat).testBit (2*(1+((0+64) ^^^ (1 <<< j.val)))) = true := by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5981 : Sat 0x1000000010001010050 := by
    obtain ⟨j,h⟩ := (hp 3 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x1000000010001010050 : Nat).testBit (2*(1+((3+0) ^^^ (1 <<< j.val)))) = true := by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v6005 : Sat 0x8000000000000000800000000000000080000000000000008 := by
    by_cases h0 : f 1
    · by_cases h1 : f 33
      · by_cases h2 : f 65
        · have h3 : ¬ f 97 := fun h3 => hcycle ⟨0,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=33) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6173 : Sat 0x2020000000000000202000000000 := by
    by_cases h0 : f 18
    · by_cases h1 : f 22
      · by_cases h2 : f 50
        · have h3 : ¬ f 54 := fun h3 => hcycle ⟨17,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=54) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6604 : Sat 0x280000002800000000000000000000000000000000000000000000000000 := by
    by_cases h0 : f 101
    · by_cases h1 : f 102
      · by_cases h2 : f 117
        · have h3 : ¬ f 118 := fun h3 => hcycle ⟨100,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6606 : Sat 0x880000008800000000000000000000000000000000000000000000000000 := by
    by_cases h0 : f 101
    · by_cases h1 : f 103
      · by_cases h2 : f 117
        · have h3 : ¬ f 119 := fun h3 => hcycle ⟨100,by decide⟩ ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6852 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000 := by
    by_cases h : f 294
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) ((hdelta ⟨13,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=294) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6867 : Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000 := by
    by_cases h : f 295
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) ((hdelta ⟨14,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=295) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6882 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000 := by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=16) (b:=true) ((hdelta ⟨15,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6883 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000 := by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=80) (b:=true) ((hdelta ⟨15,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7033 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000 := by
    by_cases h : f 306
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) ((hdelta ⟨25,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=306) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  let initial : Array Nat := #[0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000,0x80000000000000080000000000000000000000000000,0x2000000000000000000000000000000000000010000000,0x1000000000000000000000000000000000000000000000000000000000,0x10000000,0x8000000002000000000000000080000000000000000000020000000,0x2000000000000000040000000040000000000000000000,0x80000000000000000000080000000,0x100000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000,0x8000000000080000000000000000040400000000000000000000000000,0x2000000000000000000400000040000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000,0x80000000000000000000,0x800000000000000000000000000,0x40000000000000,0x80000000000000000000400000000000000000002000000,0x2000000000000004000000000040000000000000000000,0x80000080000000000000000000000,0x80000000000000000000020000000,0x80000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000000000,0x4,0x400000000000000000000000000000000,0x200020022000,0x200000000000000000000000000020202000000000,0x200000000000000020000000000000202000000000,0x200000000000000020000000000020002000000000,0x80000000000080808000000000,0x8000000000000000000000000000000a80000000000,0x10000000000000001000000000001001240000001000,0x10000000000000000000000000001001241000001000,0x2a00000020000,0x2020200020000000,0x4000000000000000000000000000404180000000400000004000000000,0x2a0000002000000000000000000,0x2a0000000000000020000000000,0x20000000000000000000000000000000280000002000000000000000000,0x20000000000000000000000000000000280000000000000020000000000,0x800000000000000000000000000000008880000000000000000000000000,0x800000000000000000000000000000008800000080000000000000000000,0x8080000080000000800000000000,0x800000000000000000000000000000008080000080000000000000000000,0x800000000000000000000000000000008080000000000000800000000000,0x800000000000000000000000000000008000000080000000800000000000,0x880080000000000080000000000000,0x800080008000000080000000000000,0x80000000000000000000000000000000800080000000000080000000000000,0x80000000000000000000000000000000800000008000000080000000000000,0x8080800080000000000000000000000,0x2a000000000000000000000000000000200000000,0x2020200000000000000000000000000000002000000000,0x2000000000000020200000000000000000000000000000002000000000,0x2000000000002000200000000000000000000000000000002000000000,0x80000000000080028000000000000000000000000000000000000000000,0x80000000000080088000000000000000000000000000000000000000000,0x80000000000000088000000000000000000000000000000080000000000,0x80000000000080008080000000000000000000000000000000000000000,0x80000000000080008000000080000000000000000000000000000000000,0x8000000000000080800080000000000000000000000000000000000000000,0x8000000000000080800000008000000000000000000000000000000000000,0x400040458000000000000000000000000000000040000000000000000,0x202028000000000000000000000000000000000000000000000000,0x2000202020000000000000000000000000000000000000000000000000,0x8000000a800000000000000000000000000000000000000000000000000,0x80000002808000000000000000000000000000000000000000000000000,0x8000000a80000000000000000000000000000000000000000000000000000,0x8000000280008000000000000000000000000000000000000000000000000,0x8000000280000000000000008000000000000000000000000000000000000,0x8082800000000000000000000000000000000000000000000000000000000,0x8080800000008000000000000000000000000000000000000000000000000,0x10102400000010000000100000000000000010000000000000000000000000,0x10112400000010000000000000000000000010000000000000000000000000,0x2a000000000000000000000000000000200000000000000000000000000,0x400480400000400000004000000000000000400000000000000000000000000,0x400180400000400000004000000000000000400000000000000000000000000,0x400580400000000000004000000000000000400000000000000000000000000,0x400580400000400000000000000000000000400000000000000000000000000,0x282000002000000000000000000000000000000000000000000000000000,0x282000000000000020000000000000000000000000000000000000000000,0x888000008000000000000000000000000000000000000000000000000000,0x888000000000000080000000000000000000000000000000000000000000,0x808000008000000000000000000000008000000000000000000000000000,0x800000008000000080000000000000008000000000000000000000000000,0x418000400040000000400000000000000040000000000000000000000000000,0x458000400040000000000000000000000040000000000000000000000000000,0x28002000200000000000000000000000000000000000000000000000000000,0x88008000800000000000000000000000000000000000000000000000000000,0x808080000000000080000000000000000000000000000000000000000000000,0x20,0x2000000000000000000000000000000000,0x80,0x8000000000000000000000000000000000,0x1000000000000000000000000000000010000000,0x4000000000000000000000000000000040000000,0x10000000000000000000000000000000100000000000,0x40000000000000000000000000000000400000000000,0x1000000000000000000000000000000010000000000000,0x4000000000000000000000000000000040000000000000000000,0x400000000000000000000000000000004000000000000000000000,0x4000000000000000000000000000000040000000000000000000000,0x1000000000000000000000000000000010000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000,0x40000000000000000000000000000000400000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000000,0x4000000040004045000000000000000000000000000000000,0x1000000010001010050,0x8000000000000000800000000000000080000000000000008,0x2020000000000000202000000000,0x280000002800000000000000000000000000000000000000000000000000,0x880000008800000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000]
  have initialGood : ∀ x ∈ initial, Sat x := (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v227037) (q7_array_append_sound (q7_array_single_sound (f:=f) v318295) (q7_array_single_sound (f:=f) v269123))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v338693) (q7_array_single_sound (f:=f) v326476)) (q7_array_append_sound (q7_array_single_sound (f:=f) v267418) (q7_array_single_sound (f:=f) v305572)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v319731) (q7_array_append_sound (q7_array_single_sound (f:=f) v338261) (q7_array_single_sound (f:=f) v349219))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v308800) (q7_array_single_sound (f:=f) v305492)) (q7_array_append_sound (q7_array_single_sound (f:=f) v319675) (q7_array_single_sound (f:=f) v337023))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v346706) (q7_array_append_sound (q7_array_single_sound (f:=f) v333253) (q7_array_single_sound (f:=f) v309810))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v305469) (q7_array_single_sound (f:=f) v313833)) (q7_array_append_sound (q7_array_single_sound (f:=f) v319732) (q7_array_single_sound (f:=f) v349207)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v337106) (q7_array_single_sound (f:=f) v1)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2) (q7_array_single_sound (f:=f) v258))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v828) (q7_array_single_sound (f:=f) v831)) (q7_array_append_sound (q7_array_single_sound (f:=f) v834) (q7_array_single_sound (f:=f) v879)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v951) (q7_array_append_sound (q7_array_single_sound (f:=f) v1036) (q7_array_single_sound (f:=f) v1039))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1085) (q7_array_single_sound (f:=f) v1386)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2377) (q7_array_single_sound (f:=f) v2385)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2386) (q7_array_append_sound (q7_array_single_sound (f:=f) v2396) (q7_array_single_sound (f:=f) v2397))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2543) (q7_array_single_sound (f:=f) v2548)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2553) (q7_array_single_sound (f:=f) v2554))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2555) (q7_array_append_sound (q7_array_single_sound (f:=f) v2559) (q7_array_single_sound (f:=f) v2729))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2740) (q7_array_single_sound (f:=f) v2742)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2743) (q7_array_single_sound (f:=f) v2826)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3689) (q7_array_single_sound (f:=f) v3804)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3807) (q7_array_single_sound (f:=f) v3810))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3933) (q7_array_single_sound (f:=f) v3943)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3947) (q7_array_single_sound (f:=f) v3949))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3954) (q7_array_append_sound (q7_array_single_sound (f:=f) v4135) (q7_array_single_sound (f:=f) v4137))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4519) (q7_array_single_sound (f:=f) v4526)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4546) (q7_array_single_sound (f:=f) v4669)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4673) (q7_array_append_sound (q7_array_single_sound (f:=f) v4855) (q7_array_single_sound (f:=f) v4862))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4865) (q7_array_single_sound (f:=f) v5228)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5248) (q7_array_single_sound (f:=f) v5311))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5315) (q7_array_append_sound (q7_array_single_sound (f:=f) v5363) (q7_array_single_sound (f:=f) v5444))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5445) (q7_array_single_sound (f:=f) v5448)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5449) (q7_array_single_sound (f:=f) v5457)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5458) (q7_array_single_sound (f:=f) v5517)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5518) (q7_array_single_sound (f:=f) v5530))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5535) (q7_array_single_sound (f:=f) v5629)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5633) (q7_array_single_sound (f:=f) v5644)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5704) (q7_array_append_sound (q7_array_single_sound (f:=f) v5803) (q7_array_single_sound (f:=f) v5959))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5960) (q7_array_single_sound (f:=f) v5961)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5962) (q7_array_single_sound (f:=f) v5963)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5964) (q7_array_append_sound (q7_array_single_sound (f:=f) v5965) (q7_array_single_sound (f:=f) v5966))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5967) (q7_array_single_sound (f:=f) v5971)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5973) (q7_array_single_sound (f:=f) v5974))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5975) (q7_array_append_sound (q7_array_single_sound (f:=f) v5976) (q7_array_single_sound (f:=f) v5977))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5978) (q7_array_single_sound (f:=f) v5980)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5981) (q7_array_single_sound (f:=f) v6005)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6173) (q7_array_single_sound (f:=f) v6604)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6606) (q7_array_single_sound (f:=f) v6852))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6867) (q7_array_single_sound (f:=f) v6882)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6883) (q7_array_single_sound (f:=f) v7033))))))))
  let prog : List (Nat × Nat × Nat) := [(105,92,67),(116,90,66),(106,89,2),(118,91,3),(23,107,65),(22,120,1),(101,52,114),(122,27,50),(117,59,81),(124,60,73),(102,39,51),(126,82,115),(75,110,101),(76,128,119),(103,129,117),(95,123,86),(131,25,22),(119,36,20),(133,35,36),(98,127,103),(135,40,39),(104,84,121),(104,85,121),(101,71,114),(103,74,117),(103,75,117),(103,76,117),(101,72,114),(103,77,117),(95,30,22),(95,31,22),(102,34,51),(61,121,33),(97,132,26),(149,53,90),(137,69,113),(151,86,122),(104,152,121),(130,79,118),(154,54,85),(103,155,117),(146,108,18),(145,157,54),(95,158,22),(102,47,51),(160,87,115),(148,62,98),(162,70,113),(144,78,118),(103,164,117),(102,38,51),(166,73,115),(113,50,16),(114,168,80),(117,68,73),(170,67,97),(99,161,107),(172,48,43),(101,150,114),(174,26,50),(102,73,115),(176,37,51),(95,51,86),(178,175,22),(163,65,101),(96,43,23),(181,83,87),(98,182,103),(183,42,39),(96,44,23),(185,81,87),(103,186,117),(187,136,53),(102,188,115),(189,184,51),(102,80,115),(98,191,103),(192,184,51),(193,190,39),(97,132,26),(195,179,90),(119,167,20),(197,177,36),(143,78,118),(101,199,114),(96,29,23),(201,56,87),(141,69,113),(203,78,118),(103,204,117),(138,45,57),(206,173,123),(140,109,101),(142,208,118),(103,209,117),(98,41,39),(96,211,23),(212,64,103),(213,55,87),(165,214,101),(210,215,85),(216,69,113),(217,194,119),(218,88,125),(103,219,117),(139,196,82),(146,221,18),(222,159,50),(180,67,105),(223,24,6),(225,32,24),(95,226,22),(200,198,116),(228,134,50),(99,66,107),(207,230,105),(231,46,43),(156,69,113),(233,88,125),(103,234,117),(205,88,125),(236,64,101),(103,237,117),(153,171,105),(104,88,121),(104,86,121),(104,69,121),(104,125,121),(104,224,121),(104,220,121),(104,232,121),(104,235,121),(104,238,121),(104,239,121),(2,5,14),(246,45,57),(100,49,45),(252,250,109),(6,253,57),(11,254,53),(17,255,61),(0,169,296),(257,111,294),(93,258,78),(259,19,14),(260,112,295),(94,261,79),(262,7,15),(12,263,538),(264,1,87),(265,115,306),(266,250,90),(100,267,109),(268,18,45),(241,269,57),(242,269,57),(243,269,57),(244,269,57),(245,269,57),(247,269,57),(249,269,57),(248,269,57),(240,269,57),(10,269,57),(98,13,39),(256,13,39),(97,281,90),(8,270,106),(3,283,114),(276,272,89),(285,278,125),(3,286,114),(8,287,106),(21,288,93),(21,57,93),(4,33,14),(282,291,26),(3,271,114),(3,78,114),(3,63,114),(8,295,106),(15,28,27),(21,58,93),(8,273,106),(3,274,114),(21,300,93),(4,227,14),(302,284,122),(229,284,122),(3,304,114),(251,284,122),(8,306,106),(15,307,27),(280,275,103),(21,309,93),(3,310,114),(280,277,103),(21,312,93),(3,313,114),(21,278,93),(21,279,93),(21,16,93),(103,14,53),(316,14,53),(317,14,53),(311,14,53),(318,315,117),(318,293,117),(102,319,115),(95,321,86),(324,308,51),(326,322,125),(327,323,113),(325,292,22),(318,290,117),(318,294,117),(324,297,51),(147,328,59),(333,319,115),(318,298,117),(318,299,117),(318,202,117),(325,337,22),(324,301,51),(339,14,53),(303,321,86),(341,323,113),(342,329,30),(305,320,12),(344,323,113),(324,345,51),(318,346,117),(314,14,53),(318,289,117),(96,20,87),(350,332,23),(9,296,102),(9,348,102),(9,331,102),(9,340,102),(353,338,85),(353,330,85),(353,335,85),(343,352,98),(359,356,21),(350,360,23),(361,354,118),(349,357,81),(363,358,69),(9,347,102),(365,352,98),(366,362,8),(9,336,102),(364,368,97),(334,351,19),(370,355,55),(371,367,52)]
  let final := prog.foldl (fun acc op => acc.push ((acc.getD op.1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000 ^^^ (1 <<< (2*op.2.2))) ||| (acc.getD op.2.1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000 ^^^ (1 <<< (2*op.2.2+1))))) initial
  have finalGood : ∀ x ∈ final, Sat x := q7_array_replay_sound v227037 prog initial initialGood
  have v349261 : Sat 0x400000000000000000 := q7_array_getD_sound v227037 finalGood 372
  have v349258 : Sat 0x40000000000000000000000000000000000000000000000000 := q7_array_getD_sound v227037 finalGood 369
  constructor
  · obtain ⟨j,hj,hf⟩ := v349261
    change (2^70:Nat).testBit j = true at hj
    have e : j = 70 := by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
  · obtain ⟨j,hj,hf⟩ := v349258
    change (2^198:Nat).testBit j = true at hj
    have e : j = 198 := by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
