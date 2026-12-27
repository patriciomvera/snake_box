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
∀ f, S f → ∀ c ∈ ([[-114, 113, 61, 53, -87, -43, 93], [-50, -12, -93, 53], [-29, -90, -14], [61, -90, 39], [-45, -57], [-87, -57], [-90, 14], [106], [102]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-23, 30, 93, -125, -27, 57], [57, -93, -115, 53], [-61, -121, -125], [-53, 608, 93], [53, -90, 39], [538, -57], [53, 106], [-53], [27]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-77, -89, -93, 53, -121], [-109, -57, -90, -14], [109, -12, -93, 53], [26, -29, 14], [57, -90, 39], [-15, -57], [53, 93], [114], [14]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[57, 77, -117, -93, -109], [-114, 125, 608, 93], [-57, -12, -93, 53], [-50, 608, 93], [43, 608, 93], [-14, -57], [-109], [-39], [-87]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2:=by
  intro h1 h2 h3 h4 f hs
  let Sat:=fun w : Nat => ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0)
  have hs0:=hs
  rcases hs with ⟨hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish⟩
  have v337054:Sat 0x2400000000040080000000000004000400008000000000000000000000:=q7_signed_clause_word (h1 f hs0 [-114, 113, 61, 53, -87, -43, 93] (by decide)) (by decide)
  have v309548:Sat 0x80000000000000000000420000000000000000002000000:=q7_signed_clause_word (h1 f hs0 [-50, -12, -93, 53] (by decide)) (by decide)
  have v262701:Sat 0x2000000000000000000000000000000800000020000000:=q7_signed_clause_word (h1 f hs0 [-29, -90, -14] (by decide)) (by decide)
  have v305469:Sat 0x2000000000000004000000000040000000000000000000:=q7_signed_clause_word (h1 f hs0 [61, -90, 39] (by decide)) (by decide)
  have v313833:Sat 0x80000080000000000000000000000:=q7_signed_clause_word (h1 f hs0 [-45, -57] (by decide)) (by decide)
  have v318295:Sat 0x80000000000000080000000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [-87, -57] (by decide)) (by decide)
  have v269123:Sat 0x2000000000000000000000000000000000000010000000:=q7_signed_clause_word (h1 f hs0 [-90, 14] (by decide)) (by decide)
  have v338261:Sat 0x100000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [106] (by decide)) (by decide)
  have v349219:Sat 0x1000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [102] (by decide)) (by decide)
  have v310979:Sat 0x800000000000000040000000000000000040000000000001080800000000000:=q7_signed_clause_word (h2 f hs0 [-23, 30, 93, -125, -27, 57] (by decide)) (by decide)
  have v308800:Sat 0x8000000000080000000000000000040400000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [57, -93, -115, 53] (by decide)) (by decide)
  have v195985:Sat 0x808000000000000000000000000000008000000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-61, -121, -125] (by decide)) (by decide)
  have v337063:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-53, 608, 93] (by decide)) (by decide)
  have v305492:Sat 0x2000000000000000000400000040000000000000000000:=q7_signed_clause_word (h2 f hs0 [53, -90, 39] (by decide)) (by decide)
  have v319675:Sat 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [538, -57] (by decide)) (by decide)
  have v304116:Sat 0x100000000000000000000000000400000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [53, 106] (by decide)) (by decide)
  have v346706:Sat 0x800000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-53] (by decide)) (by decide)
  have v333253:Sat 0x40000000000000:=q7_signed_clause_word (h2 f hs0 [27] (by decide)) (by decide)
  have v133353:Sat 0x8000000000000080800000800000000000400000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-77, -89, -93, 53, -121] (by decide)) (by decide)
  have v267418:Sat 0x8000000002000000000000000080000000000000000000020000000:=q7_signed_clause_word (h3 f hs0 [-109, -57, -90, -14] (by decide)) (by decide)
  have v309809:Sat 0x4000000080000000000000000000400000000000000000002000000:=q7_signed_clause_word (h3 f hs0 [109, -12, -93, 53] (by decide)) (by decide)
  have v245665:Sat 0x810000010000000:=q7_signed_clause_word (h3 f hs0 [26, -29, 14] (by decide)) (by decide)
  have v305572:Sat 0x2000000000000000040000000040000000000000000000:=q7_signed_clause_word (h3 f hs0 [57, -90, 39] (by decide)) (by decide)
  have v319731:Sat 0x80000000000000000000080000000:=q7_signed_clause_word (h3 f hs0 [-15, -57] (by decide)) (by decide)
  have v337105:Sat 0x40000000000000000000400000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [53, 93] (by decide)) (by decide)
  have v338693:Sat 0x1000000000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [114] (by decide)) (by decide)
  have v326476:Sat 0x10000000:=q7_signed_clause_word (h3 f hs0 [14] (by decide)) (by decide)
  have v301775:Sat 0x80008000000080000000400000000040000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [57, 77, -117, -93, -109] (by decide)) (by decide)
  have v337085:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000040000000000000000000000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [-114, 125, 608, 93] (by decide)) (by decide)
  have v309804:Sat 0x80000000000000000080400000000000000000002000000:=q7_signed_clause_word (h4 f hs0 [-57, -12, -93, 53] (by decide)) (by decide)
  have v337088:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000020000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [-50, 608, 93] (by decide)) (by decide)
  have v337079:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000:=q7_signed_clause_word (h4 f hs0 [43, 608, 93] (by decide)) (by decide)
  have v319732:Sat 0x80000000000000000000020000000:=q7_signed_clause_word (h4 f hs0 [-14, -57] (by decide)) (by decide)
  have v334481:Sat 0x8000000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [-109] (by decide)) (by decide)
  have v337023:Sat 0x80000000000000000000:=q7_signed_clause_word (h4 f hs0 [-39] (by decide)) (by decide)
  have v349207:Sat 0x80000000000000000000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [-87] (by decide)) (by decide)
  have v1:Sat 0x4:=by
    exact q7_literal_word (f:=f) (k:=1) (b:=true) ((hp 0 (by decide)).1) (by decide)
  have v2:Sat 0x400000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=65) (b:=true) ((hp 0 (by decide)).2.1) (by decide)
  have v3:Sat 0x100:=by
    exact q7_literal_word (f:=f) (k:=4) (b:=true) ((hp 3 (by decide)).1) (by decide)
  have v4:Sat 0x10000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=68) (b:=true) ((hp 3 (by decide)).2.1) (by decide)
  have v5:Sat 0x100000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=64) (b:=true) ((hp 63 (by decide)).1) (by decide)
  have v6:Sat 0x10000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=128) (b:=true) ((hp 63 (by decide)).2.1) (by decide)
  have v258:Sat 0x200020022000:=by
    rcases q7_root_upper (f:=f) (i:=6) (a:=8) (b:=14) (c:=22) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v271:Sat 0x200000000000000000000000200020002000:=by
    rcases q7_root_upper (f:=f) (i:=6) (a:=14) (b:=22) (c:=70) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v272:Sat 0x200000000000000020000000000020002000:=by
    rcases q7_root_upper (f:=f) (i:=6) (a:=14) (b:=38) (c:=70) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v273:Sat 0x200000000000000020000000200000002000:=by
    rcases q7_root_upper (f:=f) (i:=6) (a:=22) (b:=38) (c:=70) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v323:Sat 0x800000000000000000000000800080008000:=by
    rcases q7_root_upper (f:=f) (i:=7) (a:=15) (b:=23) (c:=71) (ns:=[8, 5, 3, 15, 23, 39, 71]) (fun h => (hdeg ⟨6,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v324:Sat 0x800000000000000080000000000080008000:=by
    rcases q7_root_upper (f:=f) (i:=7) (a:=15) (b:=39) (c:=71) (ns:=[8, 5, 3, 15, 23, 39, 71]) (fun h => (hdeg ⟨6,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v325:Sat 0x800000000000000080000000800000008000:=by
    rcases q7_root_upper (f:=f) (i:=7) (a:=23) (b:=39) (c:=71) (ns:=[8, 5, 3, 15, 23, 39, 71]) (fun h => (hdeg ⟨6,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v456:Sat 0x20000000000000000000000020000020200000:=by
    rcases q7_root_upper (f:=f) (i:=10) (a:=14) (b:=26) (c:=74) (ns:=[9, 12, 14, 2, 26, 42, 74]) (fun h => (hdeg ⟨9,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v457:Sat 0x20000000000000002000000000000020200000:=by
    rcases q7_root_upper (f:=f) (i:=10) (a:=14) (b:=42) (c:=74) (ns:=[9, 12, 14, 2, 26, 42, 74]) (fun h => (hdeg ⟨9,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v461:Sat 0x20000000000000002000000020000000200000:=by
    rcases q7_root_upper (f:=f) (i:=10) (a:=26) (b:=42) (c:=74) (ns:=[9, 12, 14, 2, 26, 42, 74]) (fun h => (hdeg ⟨9,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v508:Sat 0x80000000000000000000000080000080800000:=by
    rcases q7_root_upper (f:=f) (i:=11) (a:=15) (b:=27) (c:=75) (ns:=[12, 9, 15, 3, 27, 43, 75]) (fun h => (hdeg ⟨10,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v509:Sat 0x80000000000000008000000000000080800000:=by
    rcases q7_root_upper (f:=f) (i:=11) (a:=15) (b:=43) (c:=75) (ns:=[12, 9, 15, 3, 27, 43, 75]) (fun h => (hdeg ⟨10,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v513:Sat 0x80000000000000008000000080000000800000:=by
    rcases q7_root_upper (f:=f) (i:=11) (a:=27) (b:=43) (c:=75) (ns:=[12, 9, 15, 3, 27, 43, 75]) (fun h => (hdeg ⟨10,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v575:Sat 0x8000000a8000000:=by
    rcases q7_root_upper (f:=f) (i:=13) (a:=14) (b:=15) (c:=29) (ns:=[14, 15, 9, 5, 29, 45, 77]) (fun h => (hdeg ⟨12,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v577:Sat 0x8000000000000000000000000000000a8000000:=by
    rcases q7_root_upper (f:=f) (i:=13) (a:=14) (b:=15) (c:=77) (ns:=[14, 15, 9, 5, 29, 45, 77]) (fun h => (hdeg ⟨12,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v585:Sat 0x80000000800000028000000:=by
    rcases q7_root_upper (f:=f) (i:=13) (a:=14) (b:=29) (c:=45) (ns:=[14, 15, 9, 5, 29, 45, 77]) (fun h => (hdeg ⟨12,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v587:Sat 0x800000000000000080000000000000028000000:=by
    rcases q7_root_upper (f:=f) (i:=13) (a:=14) (b:=45) (c:=77) (ns:=[14, 15, 9, 5, 29, 45, 77]) (fun h => (hdeg ⟨12,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v596:Sat 0x800000000000000000000000800000088000000:=by
    rcases q7_root_upper (f:=f) (i:=13) (a:=15) (b:=29) (c:=77) (ns:=[14, 15, 9, 5, 29, 45, 77]) (fun h => (hdeg ⟨12,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v713:Sat 0x200000000000000000000000000000002a0000000:=by
    rcases q7_root_upper (f:=f) (i:=16) (a:=15) (b:=14) (c:=80) (ns:=[15, 14, 12, 8, 32, 48, 80]) (fun h => (hdeg ⟨15,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=16) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v828:Sat 0x200000000000000000000000000020202000000000:=by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=26) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v831:Sat 0x200000000000000020000000000000202000000000:=by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v834:Sat 0x200000000000000020000000000020002000000000:=by
    rcases q7_root_upper (f:=f) (i:=18) (a:=26) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v879:Sat 0x80000000000080808000000000:=by
    rcases q7_root_upper (f:=f) (i:=19) (a:=23) (b:=27) (c:=51) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v880:Sat 0x800000000000000000000000000080808000000000:=by
    rcases q7_root_upper (f:=f) (i:=19) (a:=23) (b:=27) (c:=83) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v883:Sat 0x800000000000000080000000000000808000000000:=by
    rcases q7_root_upper (f:=f) (i:=19) (a:=23) (b:=51) (c:=83) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v886:Sat 0x800000000000000080000000000080008000000000:=by
    rcases q7_root_upper (f:=f) (i:=19) (a:=27) (b:=51) (c:=83) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v951:Sat 0x8000000000000000000000000000000a80000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=23) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v957:Sat 0x800000000000800280000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=29) (c:=53) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v958:Sat 0x8000000000000000000000000000800280000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=29) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v961:Sat 0x8000000000000000800000000000000280000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=53) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v967:Sat 0x800000000000800880000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=23) (b:=29) (c:=53) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v968:Sat 0x8000000000000000000000000000800880000000000:=by
    rcases q7_root_upper (f:=f) (i:=21) (a:=23) (b:=29) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1036:Sat 0x10000000000000001000000000001001240000001000:=by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=18) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 30, 6, 54, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 30, 6, 54, 86] : List Nat), (0x10000000000000001000000000001001240000001000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1039:Sat 0x10000000000000000000000000001001241000001000:=by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=54) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 18, 30, 6, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 18, 30, 6, 86] : List Nat), (0x10000000000000000000000000001001241000001000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1085:Sat 0x2a00000020000:=by
    rcases q7_root_upper (f:=f) (i:=24) (a:=23) (b:=22) (c:=8) (ns:=[23, 22, 20, 32, 8, 56, 88]) (fun h => (hdeg ⟨23,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=24) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1087:Sat 0x200000000000000000000000000000002a00000000000:=by
    rcases q7_root_upper (f:=f) (i:=24) (a:=23) (b:=22) (c:=88) (ns:=[23, 22, 20, 32, 8, 56, 88]) (fun h => (hdeg ⟨23,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=24) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=88) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1133:Sat 0x8a8000000000000:=by
    rcases q7_root_upper (f:=f) (i:=25) (a:=26) (b:=27) (c:=29) (ns:=[26, 27, 29, 17, 9, 57, 89]) (fun h => (hdeg ⟨24,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1137:Sat 0x8000000000000000000000000000000a8000000000000:=by
    rcases q7_root_upper (f:=f) (i:=25) (a:=26) (b:=27) (c:=89) (ns:=[26, 27, 29, 17, 9, 57, 89]) (fun h => (hdeg ⟨24,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1141:Sat 0x800000000000000000000000000000828000000000000:=by
    rcases q7_root_upper (f:=f) (i:=25) (a:=26) (b:=29) (c:=89) (ns:=[26, 27, 29, 17, 9, 57, 89]) (fun h => (hdeg ⟨24,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1151:Sat 0x800000000000000000000000000000888000000000000:=by
    rcases q7_root_upper (f:=f) (i:=25) (a:=27) (b:=29) (c:=89) (ns:=[26, 27, 29, 17, 9, 57, 89]) (fun h => (hdeg ⟨24,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1273:Sat 0x200000000000000000000000000000002a0000000000000:=by
    rcases q7_root_upper (f:=f) (i:=28) (a:=27) (b:=26) (c:=92) (ns:=[27, 26, 32, 20, 12, 60, 92]) (fun h => (hdeg ⟨27,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=28) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=92) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1355:Sat 0x40000000000000004000000000000001804040004000000:=by
    rcases q7_root_lower (f:=f) (i:=29) (omitted:=31) (ns:=[30, 31, 25, 21, 13, 61, 93]) (rest:=[30, 25, 21, 13, 61, 93]) (fun h => (hdeg ⟨28,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([30, 25, 21, 13, 61, 93] : List Nat), (0x40000000000000004000000000000001804040004000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (28%64).testBit)%2=0)) h.1)
  have v1356:Sat 0x40000000000000004000000000000005800040004000000:=by
    rcases q7_root_lower (f:=f) (i:=29) (omitted:=25) (ns:=[30, 31, 25, 21, 13, 61, 93]) (rest:=[30, 31, 21, 13, 61, 93]) (fun h => (hdeg ⟨28,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([30, 31, 21, 13, 61, 93] : List Nat), (0x40000000000000004000000000000005800040004000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (28%64).testBit)%2=0)) h.1)
  have v1357:Sat 0x40000000000000004000000000000005804000004000000:=by
    rcases q7_root_lower (f:=f) (i:=29) (omitted:=21) (ns:=[30, 31, 25, 21, 13, 61, 93]) (rest:=[30, 31, 25, 13, 61, 93]) (fun h => (hdeg ⟨28,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([30, 31, 25, 13, 61, 93] : List Nat), (0x40000000000000004000000000000005804000004000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (28%64).testBit)%2=0)) h.1)
  have v1359:Sat 0x40000000000000000000000000000005804040004000000:=by
    rcases q7_root_lower (f:=f) (i:=29) (omitted:=61) (ns:=[30, 31, 25, 21, 13, 61, 93]) (rest:=[30, 31, 25, 21, 13, 93]) (fun h => (hdeg ⟨28,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([30, 31, 25, 21, 13, 93] : List Nat), (0x40000000000000000000000000000005804040004000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (28%64).testBit)%2=0)) h.1)
  have v1360:Sat 0x4000000000000005804040004000000:=by
    rcases q7_root_lower (f:=f) (i:=29) (omitted:=93) (ns:=[30, 31, 25, 21, 13, 61, 93]) (rest:=[30, 31, 25, 21, 13, 61]) (fun h => (hdeg ⟨28,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([30, 31, 25, 21, 13, 61] : List Nat), (0x4000000000000005804040004000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (28%64).testBit)%2=0)) h.1)
  have v1367:Sat 0x2820000020000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=29) (b:=26) (c:=14) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1370:Sat 0x2800200020000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=29) (b:=22) (c:=14) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1386:Sat 0x2020200020000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=26) (b:=22) (c:=14) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1388:Sat 0x200000000000000000000000000000002020200000000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=26) (b:=22) (c:=94) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1390:Sat 0x200000000000000000000000000000002020000020000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=26) (b:=14) (c:=94) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1393:Sat 0x200000000000000000000000000000002000200020000000:=by
    rcases q7_root_upper (f:=f) (i:=30) (a:=22) (b:=14) (c:=94) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1426:Sat 0x8880800000000000:=by
    rcases q7_root_upper (f:=f) (i:=31) (a:=29) (b:=27) (c:=23) (ns:=[32, 29, 27, 23, 15, 63, 95]) (fun h => (hdeg ⟨30,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1427:Sat 0x8880000080000000:=by
    rcases q7_root_upper (f:=f) (i:=31) (a:=29) (b:=27) (c:=15) (ns:=[32, 29, 27, 23, 15, 63, 95]) (fun h => (hdeg ⟨30,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1429:Sat 0x800000000000000000000000000000008880000000000000:=by
    rcases q7_root_upper (f:=f) (i:=31) (a:=29) (b:=27) (c:=95) (ns:=[32, 29, 27, 23, 15, 63, 95]) (fun h => (hdeg ⟨30,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1434:Sat 0x800000000000000000000000000000008800000080000000:=by
    rcases q7_root_upper (f:=f) (i:=31) (a:=29) (b:=15) (c:=95) (ns:=[32, 29, 27, 23, 15, 63, 95]) (fun h => (hdeg ⟨30,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1443:Sat 0x800000000000000000000000000000008000800080000000:=by
    rcases q7_root_upper (f:=f) (i:=31) (a:=23) (b:=15) (c:=95) (ns:=[32, 29, 27, 23, 15, 63, 95]) (fun h => (hdeg ⟨30,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1572:Sat 0x20000000000000000000000000002020200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=34) (a:=38) (b:=42) (c:=98) (ns:=[33, 36, 38, 42, 50, 2, 98]) (fun h => (hdeg ⟨33,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1574:Sat 0x20000000000000000000000020000020200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=34) (a:=38) (b:=50) (c:=98) (ns:=[33, 36, 38, 42, 50, 2, 98]) (fun h => (hdeg ⟨33,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1577:Sat 0x20000000000000000000000020002000200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=34) (a:=42) (b:=50) (c:=98) (ns:=[33, 36, 38, 42, 50, 2, 98]) (fun h => (hdeg ⟨33,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1624:Sat 0x80000000000000000000000000008080800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=35) (a:=39) (b:=43) (c:=99) (ns:=[36, 33, 39, 43, 51, 3, 99]) (fun h => (hdeg ⟨34,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1626:Sat 0x80000000000000000000000080000080800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=35) (a:=39) (b:=51) (c:=99) (ns:=[36, 33, 39, 43, 51, 3, 99]) (fun h => (hdeg ⟨34,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1629:Sat 0x80000000000000000000000080008000800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=35) (a:=43) (b:=51) (c:=99) (ns:=[36, 33, 39, 43, 51, 3, 99]) (fun h => (hdeg ⟨34,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1702:Sat 0x800000000000000000000000000080028000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=37) (a:=38) (b:=45) (c:=101) (ns:=[38, 39, 33, 45, 53, 5, 101]) (fun h => (hdeg ⟨36,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1712:Sat 0x800000000000000000000000000080088000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=37) (a:=39) (b:=45) (c:=101) (ns:=[38, 39, 33, 45, 53, 5, 101]) (fun h => (hdeg ⟨36,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1714:Sat 0x800000000000000000000000800000088000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=37) (a:=39) (b:=53) (c:=101) (ns:=[38, 39, 33, 45, 53, 5, 101]) (fun h => (hdeg ⟨36,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2377:Sat 0x4000000000000000000000000000404180000000400000004000000000:=by
    rcases q7_root_lower (f:=f) (i:=51) (omitted:=49) (ns:=[52, 49, 55, 59, 35, 19, 115]) (rest:=[52, 55, 59, 35, 19, 115]) (fun h => (hdeg ⟨50,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([52, 55, 59, 35, 19, 115] : List Nat), (0x4000000000000000000000000000404180000000400000004000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (50%64).testBit)%2=0)) h.1)
  have v2385:Sat 0x2a0000002000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=36) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2386:Sat 0x2a0000000000000020000000000:=by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=20) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2396:Sat 0x20000000000000000000000000000000280000002000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=36) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2397:Sat 0x20000000000000000000000000000000280000000000000020000000000:=by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=20) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2543:Sat 0x800000000000000000000000000000008880000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=51) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2548:Sat 0x800000000000000000000000000000008800000080000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2553:Sat 0x8080000080000000800000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=23) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2554:Sat 0x800000000000000000000000000000008080000080000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2555:Sat 0x800000000000000000000000000000008080000000000000800000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2559:Sat 0x800000000000000000000000000000008000000080000000800000000000:=by
    rcases q7_root_upper (f:=f) (i:=55) (a:=39) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2729:Sat 0x880080000000000080000000000000:=by
    rcases q7_root_upper (f:=f) (i:=59) (a:=57) (b:=51) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2740:Sat 0x800080008000000080000000000000:=by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=43) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2742:Sat 0x80000000000000000000000000000000800080000000000080000000000000:=by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2743:Sat 0x80000000000000000000000000000000800000008000000080000000000000:=by
    rcases q7_root_upper (f:=f) (i:=59) (a:=43) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2826:Sat 0x8080800080000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=61) (a:=57) (b:=53) (c:=45) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2830:Sat 0x800000000000000000000000000000008080000080000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=61) (a:=57) (b:=45) (c:=125) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2831:Sat 0x800000000000000000000000000000008080000000000000800000000000000:=by
    rcases q7_root_upper (f:=f) (i:=61) (a:=57) (b:=29) (c:=125) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2832:Sat 0x8000800080000000800000000000000:=by
    rcases q7_root_upper (f:=f) (i:=61) (a:=53) (b:=45) (c:=29) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3173:Sat 0xa80800000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=69) (a:=70) (b:=71) (c:=65) (ns:=[70, 71, 65, 77, 85, 101, 5]) (fun h => (hdeg ⟨68,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=69) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3247:Sat 0x20002000200000000000000000000000000000002000:=by
    rcases q7_root_upper (f:=f) (i:=70) (a:=78) (b:=86) (c:=6) (ns:=[69, 72, 66, 78, 86, 102, 6]) (fun h => (hdeg ⟨69,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3248:Sat 0x2000000000002000200000000000000000000000000000002000:=by
    rcases q7_root_upper (f:=f) (i:=70) (a:=78) (b:=102) (c:=6) (ns:=[69, 72, 66, 78, 86, 102, 6]) (fun h => (hdeg ⟨69,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3249:Sat 0x2000000020000000200000000000000000000000000000002000:=by
    rcases q7_root_upper (f:=f) (i:=70) (a:=86) (b:=102) (c:=6) (ns:=[69, 72, 66, 78, 86, 102, 6]) (fun h => (hdeg ⟨69,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3299:Sat 0x80008000800000000000000000000000000000008000:=by
    rcases q7_root_upper (f:=f) (i:=71) (a:=79) (b:=87) (c:=7) (ns:=[72, 69, 67, 79, 87, 103, 7]) (fun h => (hdeg ⟨70,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3300:Sat 0x8000000000008000800000000000000000000000000000008000:=by
    rcases q7_root_upper (f:=f) (i:=71) (a:=79) (b:=103) (c:=7) (ns:=[72, 69, 67, 79, 87, 103, 7]) (fun h => (hdeg ⟨70,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3301:Sat 0x8000000080000000800000000000000000000000000000008000:=by
    rcases q7_root_upper (f:=f) (i:=71) (a:=87) (b:=103) (c:=7) (ns:=[72, 69, 67, 79, 87, 103, 7]) (fun h => (hdeg ⟨70,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=7) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3432:Sat 0x2000002020000000000000000000000000000000200000:=by
    rcases q7_root_upper (f:=f) (i:=74) (a:=78) (b:=90) (c:=10) (ns:=[73, 76, 78, 66, 90, 106, 10]) (fun h => (hdeg ⟨73,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3433:Sat 0x200000000000002020000000000000000000000000000000200000:=by
    rcases q7_root_upper (f:=f) (i:=74) (a:=78) (b:=106) (c:=10) (ns:=[73, 76, 78, 66, 90, 106, 10]) (fun h => (hdeg ⟨73,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3437:Sat 0x200000002000000020000000000000000000000000000000200000:=by
    rcases q7_root_upper (f:=f) (i:=74) (a:=90) (b:=106) (c:=10) (ns:=[73, 76, 78, 66, 90, 106, 10]) (fun h => (hdeg ⟨73,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3484:Sat 0x8000008080000000000000000000000000000000800000:=by
    rcases q7_root_upper (f:=f) (i:=75) (a:=79) (b:=91) (c:=11) (ns:=[76, 73, 79, 67, 91, 107, 11]) (fun h => (hdeg ⟨74,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3485:Sat 0x800000000000008080000000000000000000000000000000800000:=by
    rcases q7_root_upper (f:=f) (i:=75) (a:=79) (b:=107) (c:=11) (ns:=[76, 73, 79, 67, 91, 107, 11]) (fun h => (hdeg ⟨74,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3489:Sat 0x800000008000000080000000000000000000000000000000800000:=by
    rcases q7_root_upper (f:=f) (i:=75) (a:=91) (b:=107) (c:=11) (ns:=[76, 73, 79, 67, 91, 107, 11]) (fun h => (hdeg ⟨74,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=11) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3553:Sat 0xa800000000000000000000000000000008000000:=by
    rcases q7_root_upper (f:=f) (i:=77) (a:=78) (b:=79) (c:=13) (ns:=[78, 79, 73, 69, 93, 109, 13]) (fun h => (hdeg ⟨76,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3562:Sat 0x80000002800000000000000000000000000000008000000:=by
    rcases q7_root_upper (f:=f) (i:=77) (a:=78) (b:=93) (c:=13) (ns:=[78, 79, 73, 69, 93, 109, 13]) (fun h => (hdeg ⟨76,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3573:Sat 0x8000000000000008800000000000000000000000000000008000000:=by
    rcases q7_root_upper (f:=f) (i:=77) (a:=79) (b:=109) (c:=13) (ns:=[78, 79, 73, 69, 93, 109, 13]) (fun h => (hdeg ⟨76,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3689:Sat 0x2a000000000000000000000000000000200000000:=by
    rcases q7_root_upper (f:=f) (i:=80) (a:=79) (b:=78) (c:=16) (ns:=[79, 78, 76, 72, 96, 112, 16]) (fun h => (hdeg ⟨79,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=16) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3804:Sat 0x2020200000000000000000000000000000002000000000:=by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=90) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3807:Sat 0x2000000000000020200000000000000000000000000000002000000000:=by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3810:Sat 0x2000000000002000200000000000000000000000000000002000000000:=by
    rcases q7_root_upper (f:=f) (i:=82) (a:=90) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3856:Sat 0x8080800000000000000000000000000000008000000000:=by
    rcases q7_root_upper (f:=f) (i:=83) (a:=87) (b:=91) (c:=19) (ns:=[84, 81, 87, 91, 67, 115, 19]) (fun h => (hdeg ⟨82,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3859:Sat 0x8000000000000080800000000000000000000000000000008000000000:=by
    rcases q7_root_upper (f:=f) (i:=83) (a:=87) (b:=115) (c:=19) (ns:=[84, 81, 87, 91, 67, 115, 19]) (fun h => (hdeg ⟨82,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3862:Sat 0x8000000000008000800000000000000000000000000000008000000000:=by
    rcases q7_root_upper (f:=f) (i:=83) (a:=91) (b:=115) (c:=19) (ns:=[84, 81, 87, 91, 67, 115, 19]) (fun h => (hdeg ⟨82,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3927:Sat 0xa8000000000000000000000000000000080000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=86) (b:=87) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3933:Sat 0x80000000000080028000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=86) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3934:Sat 0x80028000000000000000000000000000000080000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=86) (b:=93) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3943:Sat 0x80000000000080088000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3947:Sat 0x80000000000000088000000000000000000000000000000080000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=117) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3949:Sat 0x80000000000080008080000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=81) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3954:Sat 0x80000000000080008000000080000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=93) (b:=69) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=69) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3956:Sat 0x80000000000080008000000000000000000000000000000080000000000:=by
    rcases q7_root_upper (f:=f) (i:=85) (a:=93) (b:=117) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4063:Sat 0x2a0000000000000000000000000000002000000000000:=by
    rcases q7_root_upper (f:=f) (i:=88) (a:=87) (b:=86) (c:=24) (ns:=[87, 86, 84, 96, 72, 120, 24]) (fun h => (hdeg ⟨87,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=88) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=24) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4113:Sat 0xa800000000000000000000000000000008000000000000:=by
    rcases q7_root_upper (f:=f) (i:=89) (a:=90) (b:=91) (c:=25) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4117:Sat 0x82800000000000000000000000000000008000000000000:=by
    rcases q7_root_upper (f:=f) (i:=89) (a:=90) (b:=93) (c:=25) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4127:Sat 0x88800000000000000000000000000000008000000000000:=by
    rcases q7_root_upper (f:=f) (i:=89) (a:=91) (b:=93) (c:=25) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4135:Sat 0x8000000000000080800080000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=81) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4137:Sat 0x8000000000000080800000008000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=73) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4249:Sat 0x2a000000000000000000000000000000200000000000000:=by
    rcases q7_root_upper (f:=f) (i:=92) (a:=91) (b:=90) (c:=28) (ns:=[91, 90, 96, 84, 76, 124, 28]) (fun h => (hdeg ⟨91,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=92) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=28) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4364:Sat 0x202020000000000000000000000000002000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=94) (a:=90) (b:=86) (c:=30) (ns:=[93, 96, 90, 86, 78, 126, 30]) (fun h => (hdeg ⟨93,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4366:Sat 0x202000002000000000000000000000002000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=94) (a:=90) (b:=78) (c:=30) (ns:=[93, 96, 90, 86, 78, 126, 30]) (fun h => (hdeg ⟨93,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4369:Sat 0x200020002000000000000000000000002000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=94) (a:=86) (b:=78) (c:=30) (ns:=[93, 96, 90, 86, 78, 126, 30]) (fun h => (hdeg ⟨93,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4408:Sat 0x880080000000000000000000000000008000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=95) (a:=93) (b:=87) (c:=31) (ns:=[96, 93, 91, 87, 79, 127, 31]) (fun h => (hdeg ⟨94,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4410:Sat 0x880000008000000000000000000000008000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=95) (a:=93) (b:=79) (c:=31) (ns:=[96, 93, 91, 87, 79, 127, 31]) (fun h => (hdeg ⟨94,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4416:Sat 0x808000008000000000000000000000008000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=95) (a:=91) (b:=79) (c:=31) (ns:=[96, 93, 91, 87, 79, 127, 31]) (fun h => (hdeg ⟨94,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4519:Sat 0x400040458000000000000000000000000000000040000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=97) (omitted:=65) (ns:=[98, 99, 101, 105, 113, 65, 33]) (rest:=[98, 99, 101, 105, 113, 33]) (fun h => (hdeg ⟨96,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([98, 99, 101, 105, 113, 33] : List Nat), (0x400040458000000000000000000000000000000040000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (96%64).testBit)%2=0)) h.1)
  have v4526:Sat 0x202028000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=98) (a:=97) (b:=102) (c:=106) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4546:Sat 0x2000202020000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=98) (a:=102) (b:=106) (c:=114) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4548:Sat 0x202020000000000000000000000000000000200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=98) (a:=102) (b:=106) (c:=34) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4550:Sat 0x2000002020000000000000000000000000000000200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=98) (a:=102) (b:=114) (c:=34) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4553:Sat 0x2000200020000000000000000000000000000000200000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=98) (a:=106) (b:=114) (c:=34) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4600:Sat 0x808080000000000000000000000000000000800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=99) (a:=103) (b:=107) (c:=35) (ns:=[100, 97, 103, 107, 115, 67, 35]) (fun h => (hdeg ⟨98,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4602:Sat 0x8000008080000000000000000000000000000000800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=99) (a:=103) (b:=115) (c:=35) (ns:=[100, 97, 103, 107, 115, 67, 35]) (fun h => (hdeg ⟨98,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4605:Sat 0x8000800080000000000000000000000000000000800000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=99) (a:=107) (b:=115) (c:=35) (ns:=[100, 97, 103, 107, 115, 67, 35]) (fun h => (hdeg ⟨98,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=35) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4669:Sat 0x8000000a800000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=103) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4671:Sat 0xa800000000000000000000000000000008000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=103) (c:=37) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4673:Sat 0x80000002808000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=97) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4688:Sat 0x8008800000000000000000000000000000008000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=101) (a:=103) (b:=109) (c:=37) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4699:Sat 0x80008000800000000000000000000000000000008000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=101) (a:=109) (b:=117) (c:=37) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4855:Sat 0x8000000a80000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=107) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4859:Sat 0x8000008280000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=109) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4862:Sat 0x8000000280008000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=97) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4865:Sat 0x8000000280000000000000008000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=121) (c:=73) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5228:Sat 0x8082800000000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=113) (a:=114) (b:=117) (c:=121) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5248:Sat 0x8080800000008000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=113) (a:=117) (b:=121) (c:=97) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5311:Sat 0x10102400000010000000100000000000000010000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=116) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 118, 122, 98, 82, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 118, 122, 98, 82, 50] : List Nat), (0x10102400000010000000100000000000000010000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5315:Sat 0x10112400000010000000000000000000000010000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=82) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 116, 118, 122, 98, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 116, 118, 122, 98, 50] : List Nat), (0x10112400000010000000000000000000000010000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5363:Sat 0x2a000000000000000000000000000000200000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=116) (a:=115) (b:=114) (c:=52) (ns:=[115, 114, 120, 124, 100, 84, 52]) (fun h => (hdeg ⟨115,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5444:Sat 0x400480400000400000004000000000000000400000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=118) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[119, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([119, 113, 125, 101, 85, 53] : List Nat), (0x400480400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5445:Sat 0x400180400000400000004000000000000000400000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=119) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 113, 125, 101, 85, 53] : List Nat), (0x400180400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5448:Sat 0x400580400000000000004000000000000000400000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=101) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 85, 53] : List Nat), (0x400580400000000000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5449:Sat 0x400580400000400000000000000000000000400000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=85) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 101, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 101, 53] : List Nat), (0x400580400000400000000000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5457:Sat 0x282000002000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=102) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5458:Sat 0x282000000000000020000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=86) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5517:Sat 0x888000008000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=103) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5518:Sat 0x888000000000000080000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=87) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5530:Sat 0x808000008000000000000000000000008000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=119) (a:=115) (b:=103) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5535:Sat 0x800000008000000080000000000000008000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=119) (a:=103) (b:=87) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5629:Sat 0x418000400040000000400000000000000040000000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=123) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 125, 113, 105, 89, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 125, 113, 105, 89, 57] : List Nat), (0x418000400040000000400000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5633:Sat 0x458000400040000000000000000000000040000000000000000000000000000:=by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=89) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 123, 125, 113, 105, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 123, 125, 113, 105, 57] : List Nat), (0x458000400040000000000000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true:=by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5644:Sat 0x28002000200000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=122) (a:=121) (b:=114) (c:=106) (ns:=[121, 124, 126, 114, 106, 90, 58]) (fun h => (hdeg ⟨121,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5704:Sat 0x88008000800000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=123) (a:=121) (b:=115) (c:=107) (ns:=[124, 121, 127, 115, 107, 91, 59]) (fun h => (hdeg ⟨122,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5802:Sat 0x808080008000000000000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=125) (a:=121) (b:=117) (c:=109) (ns:=[126, 127, 121, 117, 109, 93, 61]) (fun h => (hdeg ⟨124,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5803:Sat 0x808080000000000080000000000000000000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=125) (a:=121) (b:=117) (c:=93) (ns:=[126, 127, 121, 117, 109, 93, 61]) (fun h => (hdeg ⟨124,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5811:Sat 0x800000008000000080000000000000008000000000000000000000000000000:=by
    rcases q7_root_upper (f:=f) (i:=125) (a:=109) (b:=93) (c:=61) (ns:=[126, 127, 121, 117, 109, 93, 61]) (fun h => (hdeg ⟨124,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5959:Sat 0x20:=by
    exact q7_literal_word (f:=f) (k:=2) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5960:Sat 0x2000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=66) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5961:Sat 0x80:=by
    exact q7_literal_word (f:=f) (k:=3) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5962:Sat 0x8000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=67) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5963:Sat 0x1000000000000000000000000000000010000000:=by
    rcases (hfill ⟨13,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=true) h (by decide)
  have v5964:Sat 0x4000000000000000000000000000000040000000:=by
    rcases (hfill ⟨14,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=true) h (by decide)
  have v5965:Sat 0x10000000000000000000000000000000100000000000:=by
    rcases (hfill ⟨21,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=true) h (by decide)
  have v5966:Sat 0x40000000000000000000000000000000400000000000:=by
    rcases (hfill ⟨22,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=23) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=true) h (by decide)
  have v5967:Sat 0x1000000000000000000000000000000010000000000000:=by
    rcases (hfill ⟨25,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=26) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) h (by decide)
  have v5968:Sat 0x4000000000000000000000000000000040000000000000:=by
    rcases (hfill ⟨26,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=27) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=91) (b:=true) h (by decide)
  have v5969:Sat 0x40000000000000000000000000000000400000000000000:=by
    rcases (hfill ⟨28,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=29) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=true) h (by decide)
  have v5970:Sat 0x1000000000000000000000000000000010000000000000000000:=by
    rcases (hfill ⟨37,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=38) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=true) h (by decide)
  have v5971:Sat 0x4000000000000000000000000000000040000000000000000000:=by
    rcases (hfill ⟨38,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=39) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=true) h (by decide)
  have v5972:Sat 0x100000000000000000000000000000001000000000000000000000:=by
    rcases (hfill ⟨41,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=42) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=true) h (by decide)
  have v5973:Sat 0x400000000000000000000000000000004000000000000000000000:=by
    rcases (hfill ⟨42,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=43) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=true) h (by decide)
  have v5974:Sat 0x4000000000000000000000000000000040000000000000000000000:=by
    rcases (hfill ⟨44,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=45) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=true) h (by decide)
  have v5975:Sat 0x1000000000000000000000000000000010000000000000000000000000:=by
    rcases (hfill ⟨49,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=50) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=true) h (by decide)
  have v5976:Sat 0x4000000000000000000000000000000040000000000000000000000000:=by
    rcases (hfill ⟨50,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=true) h (by decide)
  have v5977:Sat 0x40000000000000000000000000000000400000000000000000000000000:=by
    rcases (hfill ⟨52,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=53) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=true) h (by decide)
  have v5978:Sat 0x4000000000000000000000000000000040000000000000000000000000000:=by
    rcases (hfill ⟨56,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=57) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=true) h (by decide)
  have v5980:Sat 0x4000000040004045000000000000000000000000000000000:=by
    obtain ⟨j,h⟩:=(hp 0 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x4000000040004045000000000000000000000000000000000 : Nat).testBit (2*(1+((0+64) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5981:Sat 0x1000000010001010050:=by
    obtain ⟨j,h⟩:=(hp 3 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x1000000010001010050 : Nat).testBit (2*(1+((3+0) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5999:Sat 0x80800000000000000000000000000000808:=by
    by_cases h0 : f 1
    · by_cases h1 : f 5
      · by_cases h2 : f 65
        · have h3 : ¬ f 69:=fun h3 => hcycle ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=69) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=5) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6002:Sat 0x8000800000000000000000000000000080008:=by
    by_cases h0 : f 1
    · by_cases h1 : f 9
      · by_cases h2 : f 65
        · have h3 : ¬ f 73:=fun h3 => hcycle ⟨0,by decide⟩ ⟨3,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=9) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6004:Sat 0x80000000800000000000000000000000800000008:=by
    by_cases h0 : f 1
    · by_cases h1 : f 17
      · by_cases h2 : f 65
        · have h3 : ¬ f 81:=fun h3 => hcycle ⟨0,by decide⟩ ⟨4,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=17) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6005:Sat 0x8000000000000000800000000000000080000000000000008:=by
    by_cases h0 : f 1
    · by_cases h1 : f 33
      · by_cases h2 : f 65
        · have h3 : ¬ f 97:=fun h3 => hcycle ⟨0,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=33) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6039:Sat 0x2020000000000000000000000000000020200:=by
    by_cases h0 : f 4
    · by_cases h1 : f 8
      · by_cases h2 : f 68
        · have h3 : ¬ f 72:=fun h3 => hcycle ⟨3,by decide⟩ ⟨2,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=72) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=68) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=4) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6042:Sat 0x200020000000000000000000000000002000200:=by
    by_cases h0 : f 4
    · by_cases h1 : f 12
      · by_cases h2 : f 68
        · have h3 : ¬ f 76:=fun h3 => hcycle ⟨3,by decide⟩ ⟨3,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=76) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=68) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=12) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=4) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6044:Sat 0x2000000020000000000000000000000020000000200:=by
    by_cases h0 : f 4
    · by_cases h1 : f 20
      · by_cases h2 : f 68
        · have h3 : ¬ f 84:=fun h3 => hcycle ⟨3,by decide⟩ ⟨4,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=84) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=68) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=4) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6045:Sat 0x200000000000000020000000000000002000000000000000200:=by
    by_cases h0 : f 4
    · by_cases h1 : f 36
      · by_cases h2 : f 68
        · have h3 : ¬ f 100:=fun h3 => hcycle ⟨3,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=100) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=68) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=4) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6067:Sat 0x2000200000000000000000000000000020002000:=by
    by_cases h0 : f 6
    · by_cases h1 : f 14
      · by_cases h2 : f 70
        · have h3 : ¬ f 78:=fun h3 => hcycle ⟨5,by decide⟩ ⟨3,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6131:Sat 0x2800000000000000000000000000000028000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 14
      · by_cases h2 : f 77
        · have h3 : ¬ f 78:=fun h3 => hcycle ⟨12,by decide⟩ ⟨0,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6134:Sat 0x8800000000000000000000000000000088000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 15
      · by_cases h2 : f 77
        · have h3 : ¬ f 79:=fun h3 => hcycle ⟨12,by decide⟩ ⟨1,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6140:Sat 0x22000000000000000000000000000000220000000:=by
    by_cases h0 : f 14
    · by_cases h1 : f 16
      · by_cases h2 : f 78
        · have h3 : ¬ f 80:=fun h3 => hcycle ⟨13,by decide⟩ ⟨1,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=16) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6173:Sat 0x2020000000000000202000000000:=by
    by_cases h0 : f 18
    · by_cases h1 : f 22
      · by_cases h2 : f 50
        · have h3 : ¬ f 54:=fun h3 => hcycle ⟨17,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=54) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6201:Sat 0x8000800000000000800080000000000:=by
    by_cases h0 : f 21
    · by_cases h1 : f 29
      · by_cases h2 : f 53
        · have h3 : ¬ f 61:=fun h3 => hcycle ⟨20,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6223:Sat 0x8888000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 27
      · by_cases h2 : f 29
        · have h3 : ¬ f 31:=fun h3 => hcycle ⟨24,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6256:Sat 0x20000000000000002000000000000000200000000000000020000000000000000:=by
    by_cases h0 : f 32
    · by_cases h1 : f 64
      · by_cases h2 : f 96
        · have h3 : ¬ f 128:=fun h3 => hcycle ⟨31,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=128) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=96) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=64) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=32) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6604:Sat 0x280000002800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 102
      · by_cases h2 : f 117
        · have h3 : ¬ f 118:=fun h3 => hcycle ⟨100,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6606:Sat 0x880000008800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 103
      · by_cases h2 : f 117
        · have h3 : ¬ f 119:=fun h3 => hcycle ⟨100,by decide⟩ ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6661:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 353
    · have w:=hcnt ⟨0,by decide⟩ ⟨1,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=346) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=345) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=353) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6663:Sat 0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 354
    · have w:=hcnt ⟨0,by decide⟩ ⟨2,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=347) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=346) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=354) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6665:Sat 0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 355
    · have w:=hcnt ⟨0,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=348) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=347) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=355) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6667:Sat 0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 356
    · have w:=hcnt ⟨0,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=349) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=348) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=356) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6672:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010:=by
    by_cases h : f 282
    · exact q7_literal_word (f:=f) (k:=2) (b:=true) ((hdelta ⟨1,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=282) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6675:Sat 0x2000400000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 360
    · have w:=hcnt ⟨1,by decide⟩ ⟨1,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=353) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=282) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=360) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6677:Sat 0x8001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 361
    · have w:=hcnt ⟨1,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=354) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=282) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=361) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6679:Sat 0x20004000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 362
    · have w:=hcnt ⟨1,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=355) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=282) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=362) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6681:Sat 0x80010000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 363
    · have w:=hcnt ⟨1,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=356) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=282) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=363) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6687:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040:=by
    by_cases h : f 283
    · exact q7_literal_word (f:=f) (k:=3) (b:=true) ((hdelta ⟨2,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=283) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6690:Sat 0x8001000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 367
    · have w:=hcnt ⟨2,by decide⟩ ⟨1,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=360) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=283) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=367) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6692:Sat 0x20004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 368
    · have w:=hcnt ⟨2,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=361) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=283) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=368) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6694:Sat 0x80010000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 369
    · have w:=hcnt ⟨2,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=362) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=283) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=369) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6696:Sat 0x200040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 370
    · have w:=hcnt ⟨2,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=363) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=283) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=370) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6708:Sat 0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 375
    · have w:=hcnt ⟨3,by decide⟩ ⟨2,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=368) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=367) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=375) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6710:Sat 0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 376
    · have w:=hcnt ⟨3,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=369) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=368) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=376) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6712:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 377
    · have w:=hcnt ⟨3,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=370) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=369) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=377) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6717:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400:=by
    by_cases h : f 285
    · exact q7_literal_word (f:=f) (k:=5) (b:=true) ((hdelta ⟨4,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=285) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6718:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000:=by
    by_cases h : f 285
    · exact q7_literal_word (f:=f) (k:=69) (b:=true) ((hdelta ⟨4,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=285) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6722:Sat 0x200040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 382
    · have w:=hcnt ⟨4,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=375) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=285) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=382) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6725:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 383
    · have w:=hcnt ⟨4,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=376) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=375) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=383) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6727:Sat 0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 384
    · have w:=hcnt ⟨4,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=377) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=376) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=384) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6732:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000:=by
    by_cases h : f 286
    · exact q7_literal_word (f:=f) (k:=6) (b:=true) ((hdelta ⟨5,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=286) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6733:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000:=by
    by_cases h : f 286
    · exact q7_literal_word (f:=f) (k:=70) (b:=true) ((hdelta ⟨5,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=286) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6737:Sat 0x800100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 389
    · have w:=hcnt ⟨5,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=382) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=286) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=389) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6739:Sat 0x2000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 390
    · have w:=hcnt ⟨5,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=383) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=286) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=390) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6740:Sat 0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 390
    · have w:=hcnt ⟨5,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=383) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=382) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=390) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6742:Sat 0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 391
    · have w:=hcnt ⟨5,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=384) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=383) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=391) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6747:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000:=by
    by_cases h : f 287
    · exact q7_literal_word (f:=f) (k:=7) (b:=true) ((hdelta ⟨6,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=287) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6748:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000:=by
    by_cases h : f 287
    · exact q7_literal_word (f:=f) (k:=71) (b:=true) ((hdelta ⟨6,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=287) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6752:Sat 0x2000400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 396
    · have w:=hcnt ⟨6,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=389) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=287) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=396) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6754:Sat 0x8001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 397
    · have w:=hcnt ⟨6,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=390) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=287) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=397) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6756:Sat 0x20004000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 398
    · have w:=hcnt ⟨6,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=391) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=287) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=398) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6757:Sat 0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 398
    · have w:=hcnt ⟨6,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=391) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=390) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=398) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6762:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000:=by
    by_cases h : f 288
    · exact q7_literal_word (f:=f) (k:=8) (b:=true) ((hdelta ⟨7,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=288) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6763:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000:=by
    by_cases h : f 288
    · exact q7_literal_word (f:=f) (k:=72) (b:=true) ((hdelta ⟨7,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=288) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6767:Sat 0x8001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 403
    · have w:=hcnt ⟨7,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=396) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=288) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=403) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6769:Sat 0x20004000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 404
    · have w:=hcnt ⟨7,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=397) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=288) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=404) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6771:Sat 0x80010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 405
    · have w:=hcnt ⟨7,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=398) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=288) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=405) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6777:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000:=by
    by_cases h : f 289
    · exact q7_literal_word (f:=f) (k:=9) (b:=true) ((hdelta ⟨8,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=289) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6778:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000:=by
    by_cases h : f 289
    · exact q7_literal_word (f:=f) (k:=73) (b:=true) ((hdelta ⟨8,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=289) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6782:Sat 0x20004000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 410
    · have w:=hcnt ⟨8,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=403) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=289) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=410) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6784:Sat 0x80010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 411
    · have w:=hcnt ⟨8,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=404) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=289) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=411) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6786:Sat 0x200040000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 412
    · have w:=hcnt ⟨8,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=405) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=289) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=412) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6792:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000:=by
    by_cases h : f 290
    · exact q7_literal_word (f:=f) (k:=10) (b:=true) ((hdelta ⟨9,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=290) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6793:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000:=by
    by_cases h : f 290
    · exact q7_literal_word (f:=f) (k:=74) (b:=true) ((hdelta ⟨9,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=290) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6797:Sat 0x80010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 417
    · have w:=hcnt ⟨9,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=410) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=290) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=417) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6799:Sat 0x200040000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 418
    · have w:=hcnt ⟨9,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=411) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=290) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=418) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6801:Sat 0x800100000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 419
    · have w:=hcnt ⟨9,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=412) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=290) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=419) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6807:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000:=by
    by_cases h : f 291
    · exact q7_literal_word (f:=f) (k:=11) (b:=true) ((hdelta ⟨10,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=291) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6808:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000:=by
    by_cases h : f 291
    · exact q7_literal_word (f:=f) (k:=75) (b:=true) ((hdelta ⟨10,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=291) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6812:Sat 0x200040000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 424
    · have w:=hcnt ⟨10,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=417) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=291) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=424) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6814:Sat 0x800100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 425
    · have w:=hcnt ⟨10,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=418) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=291) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=425) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6816:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 426
    · have w:=hcnt ⟨10,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=419) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=291) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=426) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6822:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000:=by
    by_cases h : f 292
    · exact q7_literal_word (f:=f) (k:=12) (b:=true) ((hdelta ⟨11,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=292) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6823:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000:=by
    by_cases h : f 292
    · exact q7_literal_word (f:=f) (k:=76) (b:=true) ((hdelta ⟨11,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=292) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6827:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 431
    · have w:=hcnt ⟨11,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=424) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=292) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=431) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6829:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 432
    · have w:=hcnt ⟨11,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=425) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=292) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=432) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6831:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 433
    · have w:=hcnt ⟨11,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=426) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=292) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=433) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6837:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000:=by
    by_cases h : f 293
    · exact q7_literal_word (f:=f) (k:=13) (b:=true) ((hdelta ⟨12,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=293) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6838:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000:=by
    by_cases h : f 293
    · exact q7_literal_word (f:=f) (k:=77) (b:=true) ((hdelta ⟨12,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=293) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6842:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 438
    · have w:=hcnt ⟨12,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=431) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=293) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=438) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6844:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 439
    · have w:=hcnt ⟨12,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=432) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=293) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=439) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6845:Sat 0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 439
    · have w:=hcnt ⟨12,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=432) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=431) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=439) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6847:Sat 0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 440
    · have w:=hcnt ⟨12,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=433) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=432) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=440) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6852:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000:=by
    by_cases h : f 294
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) ((hdelta ⟨13,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=294) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6853:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=by
    by_cases h : f 294
    · exact q7_literal_word (f:=f) (k:=78) (b:=true) ((hdelta ⟨13,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=294) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6857:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 445
    · have w:=hcnt ⟨13,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=438) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=294) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=445) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6859:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 446
    · have w:=hcnt ⟨13,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=439) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=294) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=446) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6860:Sat 0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 446
    · have w:=hcnt ⟨13,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=439) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=438) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=446) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6861:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 447
    · have w:=hcnt ⟨13,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=440) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=294) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=447) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6862:Sat 0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 447
    · have w:=hcnt ⟨13,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=440) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=439) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=447) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6867:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000:=by
    by_cases h : f 295
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) ((hdelta ⟨14,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=295) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6868:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000:=by
    by_cases h : f 295
    · exact q7_literal_word (f:=f) (k:=79) (b:=true) ((hdelta ⟨14,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=295) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6872:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 452
    · have w:=hcnt ⟨14,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=445) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=295) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=452) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6874:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 453
    · have w:=hcnt ⟨14,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=446) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=295) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=453) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6875:Sat 0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 453
    · have w:=hcnt ⟨14,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=446) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=445) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=453) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6876:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 454
    · have w:=hcnt ⟨14,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=447) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=295) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=454) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6877:Sat 0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 454
    · have w:=hcnt ⟨14,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=447) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=446) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=454) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6882:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000:=by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=16) (b:=true) ((hdelta ⟨15,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6883:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000:=by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=80) (b:=true) ((hdelta ⟨15,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6887:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 459
    · have w:=hcnt ⟨15,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=452) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=296) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=459) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6889:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 460
    · have w:=hcnt ⟨15,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=453) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=296) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=460) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6890:Sat 0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 460
    · have w:=hcnt ⟨15,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=453) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=452) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=460) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6891:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 461
    · have w:=hcnt ⟨15,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=454) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=296) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=461) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6892:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 461
    · have w:=hcnt ⟨15,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=454) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=453) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=461) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6897:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000:=by
    by_cases h : f 297
    · exact q7_literal_word (f:=f) (k:=17) (b:=true) ((hdelta ⟨16,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=297) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6898:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000:=by
    by_cases h : f 297
    · exact q7_literal_word (f:=f) (k:=81) (b:=true) ((hdelta ⟨16,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=297) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6902:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 466
    · have w:=hcnt ⟨16,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=459) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=297) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=466) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6904:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 467
    · have w:=hcnt ⟨16,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=460) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=297) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=467) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6906:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 468
    · have w:=hcnt ⟨16,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=461) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=297) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=468) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6912:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000:=by
    by_cases h : f 298
    · exact q7_literal_word (f:=f) (k:=18) (b:=true) ((hdelta ⟨17,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=298) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6913:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000:=by
    by_cases h : f 298
    · exact q7_literal_word (f:=f) (k:=82) (b:=true) ((hdelta ⟨17,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=298) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6917:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 473
    · have w:=hcnt ⟨17,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=466) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=298) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=473) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6919:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 474
    · have w:=hcnt ⟨17,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=467) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=298) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=474) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6921:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 475
    · have w:=hcnt ⟨17,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=468) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=298) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=475) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6927:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000:=by
    by_cases h : f 299
    · exact q7_literal_word (f:=f) (k:=19) (b:=true) ((hdelta ⟨18,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=299) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6928:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000:=by
    by_cases h : f 299
    · exact q7_literal_word (f:=f) (k:=83) (b:=true) ((hdelta ⟨18,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=299) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6932:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 480
    · have w:=hcnt ⟨18,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=473) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=299) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=480) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6934:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 481
    · have w:=hcnt ⟨18,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=474) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=299) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=481) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6936:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 482
    · have w:=hcnt ⟨18,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=475) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=299) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=482) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6942:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000:=by
    by_cases h : f 300
    · exact q7_literal_word (f:=f) (k:=20) (b:=true) ((hdelta ⟨19,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=300) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6943:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000:=by
    by_cases h : f 300
    · exact q7_literal_word (f:=f) (k:=84) (b:=true) ((hdelta ⟨19,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=300) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6947:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 487
    · have w:=hcnt ⟨19,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=480) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=300) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=487) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6949:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 488
    · have w:=hcnt ⟨19,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=481) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=300) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=488) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6951:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 489
    · have w:=hcnt ⟨19,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=482) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=300) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=489) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6957:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000:=by
    by_cases h : f 301
    · exact q7_literal_word (f:=f) (k:=21) (b:=true) ((hdelta ⟨20,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=301) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6958:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000:=by
    by_cases h : f 301
    · exact q7_literal_word (f:=f) (k:=85) (b:=true) ((hdelta ⟨20,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=301) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6962:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 494
    · have w:=hcnt ⟨20,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=487) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=301) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=494) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6964:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 495
    · have w:=hcnt ⟨20,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=488) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=301) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=495) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6966:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 496
    · have w:=hcnt ⟨20,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=489) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=301) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=496) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6972:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000:=by
    by_cases h : f 302
    · exact q7_literal_word (f:=f) (k:=22) (b:=true) ((hdelta ⟨21,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=302) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6973:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000:=by
    by_cases h : f 302
    · exact q7_literal_word (f:=f) (k:=86) (b:=true) ((hdelta ⟨21,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=302) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6977:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 501
    · have w:=hcnt ⟨21,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=494) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=302) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=501) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6979:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 502
    · have w:=hcnt ⟨21,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=495) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=302) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=502) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6980:Sat 0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 502
    · have w:=hcnt ⟨21,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=495) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=494) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=502) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6982:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 503
    · have w:=hcnt ⟨21,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=496) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=495) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=503) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6987:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=by
    by_cases h : f 303
    · exact q7_literal_word (f:=f) (k:=23) (b:=true) ((hdelta ⟨22,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=303) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6988:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=by
    by_cases h : f 303
    · exact q7_literal_word (f:=f) (k:=87) (b:=true) ((hdelta ⟨22,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=303) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6992:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 508
    · have w:=hcnt ⟨22,by decide⟩ ⟨2,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=501) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=303) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=508) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6994:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 509
    · have w:=hcnt ⟨22,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=502) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=303) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=509) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6995:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 509
    · have w:=hcnt ⟨22,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=502) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=501) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=509) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6996:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 510
    · have w:=hcnt ⟨22,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=503) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=303) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=510) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6997:Sat 0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 510
    · have w:=hcnt ⟨22,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=503) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=502) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=510) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7002:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000:=by
    by_cases h : f 304
    · exact q7_literal_word (f:=f) (k:=24) (b:=true) ((hdelta ⟨23,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=304) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7003:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000:=by
    by_cases h : f 304
    · exact q7_literal_word (f:=f) (k:=88) (b:=true) ((hdelta ⟨23,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=304) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7009:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 516
    · have w:=hcnt ⟨23,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=509) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=304) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=516) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7010:Sat 0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 516
    · have w:=hcnt ⟨23,by decide⟩ ⟨3,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=509) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=508) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=516) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7011:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 517
    · have w:=hcnt ⟨23,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=510) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=304) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=517) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7012:Sat 0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 517
    · have w:=hcnt ⟨23,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=510) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=509) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=517) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7017:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000:=by
    by_cases h : f 305
    · exact q7_literal_word (f:=f) (k:=25) (b:=true) ((hdelta ⟨24,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=305) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7018:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000:=by
    by_cases h : f 305
    · exact q7_literal_word (f:=f) (k:=89) (b:=true) ((hdelta ⟨24,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=305) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7024:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 523
    · have w:=hcnt ⟨24,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=516) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=305) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=523) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7026:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 524
    · have w:=hcnt ⟨24,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=517) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=305) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=524) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7032:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000:=by
    by_cases h : f 306
    · exact q7_literal_word (f:=f) (k:=26) (b:=true) ((hdelta ⟨25,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=306) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7033:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000:=by
    by_cases h : f 306
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) ((hdelta ⟨25,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=306) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7039:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 530
    · have w:=hcnt ⟨25,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=523) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=306) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=530) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7041:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 531
    · have w:=hcnt ⟨25,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=524) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=306) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=531) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7042:Sat 0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 531
    · have w:=hcnt ⟨25,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=524) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=523) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=531) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7047:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000:=by
    by_cases h : f 307
    · exact q7_literal_word (f:=f) (k:=27) (b:=true) ((hdelta ⟨26,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=307) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7048:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000:=by
    by_cases h : f 307
    · exact q7_literal_word (f:=f) (k:=91) (b:=true) ((hdelta ⟨26,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=307) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7054:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 537
    · have w:=hcnt ⟨26,by decide⟩ ⟨3,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=530) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=307) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=537) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7057:Sat 0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 538
    · have w:=hcnt ⟨26,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=531) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=530) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=538) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7062:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000:=by
    by_cases h : f 308
    · exact q7_literal_word (f:=f) (k:=28) (b:=true) ((hdelta ⟨27,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=308) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7063:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000:=by
    by_cases h : f 308
    · exact q7_literal_word (f:=f) (k:=92) (b:=true) ((hdelta ⟨27,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=308) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7071:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 545
    · have w:=hcnt ⟨27,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=538) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=308) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=545) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7072:Sat 0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 545
    · have w:=hcnt ⟨27,by decide⟩ ⟨4,by decide⟩ h
      rcases w.2 (by decide) with w|w
      · exact q7_literal_word (f:=f) (k:=538) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=537) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=545) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7078:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000:=by
    by_cases h : f 309
    · exact q7_literal_word (f:=f) (k:=93) (b:=true) ((hdelta ⟨28,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=309) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7086:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 552
    · have w:=hcnt ⟨28,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=545) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=309) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=552) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7092:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000:=by
    by_cases h : f 310
    · exact q7_literal_word (f:=f) (k:=30) (b:=true) ((hdelta ⟨29,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=310) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7093:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000:=by
    by_cases h : f 310
    · exact q7_literal_word (f:=f) (k:=94) (b:=true) ((hdelta ⟨29,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=310) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7101:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 559
    · have w:=hcnt ⟨29,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=552) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=310) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=559) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7107:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000:=by
    by_cases h : f 311
    · exact q7_literal_word (f:=f) (k:=31) (b:=true) ((hdelta ⟨30,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=311) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7108:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000:=by
    by_cases h : f 311
    · exact q7_literal_word (f:=f) (k:=95) (b:=true) ((hdelta ⟨30,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=311) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7116:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 566
    · have w:=hcnt ⟨30,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=559) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=311) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=566) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7122:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000:=by
    by_cases h : f 312
    · exact q7_literal_word (f:=f) (k:=32) (b:=true) ((hdelta ⟨31,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=312) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7123:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000:=by
    by_cases h : f 312
    · exact q7_literal_word (f:=f) (k:=96) (b:=true) ((hdelta ⟨31,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=312) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7131:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 573
    · have w:=hcnt ⟨31,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=566) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=312) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=573) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7137:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000:=by
    by_cases h : f 313
    · exact q7_literal_word (f:=f) (k:=33) (b:=true) ((hdelta ⟨32,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=313) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7138:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000:=by
    by_cases h : f 313
    · exact q7_literal_word (f:=f) (k:=97) (b:=true) ((hdelta ⟨32,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=313) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7146:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 580
    · have w:=hcnt ⟨32,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=573) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=313) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=580) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7152:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000:=by
    by_cases h : f 314
    · exact q7_literal_word (f:=f) (k:=34) (b:=true) ((hdelta ⟨33,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=314) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7153:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000:=by
    by_cases h : f 314
    · exact q7_literal_word (f:=f) (k:=98) (b:=true) ((hdelta ⟨33,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=314) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7161:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 587
    · have w:=hcnt ⟨33,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=580) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=314) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=587) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7167:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000:=by
    by_cases h : f 315
    · exact q7_literal_word (f:=f) (k:=35) (b:=true) ((hdelta ⟨34,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=315) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7168:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000:=by
    by_cases h : f 315
    · exact q7_literal_word (f:=f) (k:=99) (b:=true) ((hdelta ⟨34,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=315) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7176:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 594
    · have w:=hcnt ⟨34,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=587) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=315) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=594) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7182:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000:=by
    by_cases h : f 316
    · exact q7_literal_word (f:=f) (k:=36) (b:=true) ((hdelta ⟨35,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=316) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7183:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000:=by
    by_cases h : f 316
    · exact q7_literal_word (f:=f) (k:=100) (b:=true) ((hdelta ⟨35,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=316) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7191:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 601
    · have w:=hcnt ⟨35,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=594) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=316) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=601) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7197:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000:=by
    by_cases h : f 317
    · exact q7_literal_word (f:=f) (k:=37) (b:=true) ((hdelta ⟨36,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=317) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7198:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000:=by
    by_cases h : f 317
    · exact q7_literal_word (f:=f) (k:=101) (b:=true) ((hdelta ⟨36,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=317) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7206:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    by_cases h : f 608
    · have w:=hcnt ⟨36,by decide⟩ ⟨4,by decide⟩ h
      rcases w.1 with w|w
      · exact q7_literal_word (f:=f) (k:=601) (b:=true) w (by decide)
      · exact q7_literal_word (f:=f) (k:=317) (b:=true) w (by decide)
    · exact q7_literal_word (f:=f) (k:=608) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7617:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=345) (b:=false) (Bool.eq_false_iff.mpr (hstart ⟨0,by decide⟩)) (by decide)
  have v7618:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=346) (b:=false) (Bool.eq_false_iff.mpr (hstart ⟨1,by decide⟩)) (by decide)
  have v7619:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=347) (b:=false) (Bool.eq_false_iff.mpr (hstart ⟨2,by decide⟩)) (by decide)
  have v7620:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=348) (b:=false) (Bool.eq_false_iff.mpr (hstart ⟨3,by decide⟩)) (by decide)
  have v7621:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
    exact q7_literal_word (f:=f) (k:=349) (b:=false) (Bool.eq_false_iff.mpr (hstart ⟨4,by decide⟩)) (by decide)
  let initial : Array Nat := #[0x2400000000040080000000000004000400008000000000000000000000,0x80000000000000000000420000000000000000002000000,0x2000000000000000000000000000000800000020000000,0x2000000000000004000000000040000000000000000000,0x80000080000000000000000000000,0x80000000000000080000000000000000000000000000,0x2000000000000000000000000000000000000010000000,0x100000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000,0x800000000000000040000000000000000040000000000001080800000000000,0x8000000000080000000000000000040400000000000000000000000000,0x808000000000000000000000000000008000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800000000000000000000000000,0x2000000000000000000400000040000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000,0x100000000000000000000000000400000000000000000000000000,0x800000000000000000000000000,0x40000000000000,0x8000000000000080800000800000000000400000000000000000000000000,0x8000000002000000000000000080000000000000000000020000000,0x4000000080000000000000000000400000000000000000002000000,0x810000010000000,0x2000000000000000040000000040000000000000000000,0x80000000000000000000080000000,0x40000000000000000000400000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000,0x10000000,0x80008000000080000000400000000040000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000040000000000000000000000000000000000000000000000,0x80000000000000000080400000000000000000002000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000020000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000,0x80000000000000000000020000000,0x8000000000000000000000000000000000000000000000000000000,0x80000000000000000000,0x80000000000000000000000000000000000000000000,0x4,0x400000000000000000000000000000000,0x100,0x10000000000000000000000000000000000,0x100000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000,0x200020022000,0x200000000000000000000000200020002000,0x200000000000000020000000000020002000,0x200000000000000020000000200000002000,0x800000000000000000000000800080008000,0x800000000000000080000000000080008000,0x800000000000000080000000800000008000,0x20000000000000000000000020000020200000,0x20000000000000002000000000000020200000,0x20000000000000002000000020000000200000,0x80000000000000000000000080000080800000,0x80000000000000008000000000000080800000,0x80000000000000008000000080000000800000,0x8000000a8000000,0x8000000000000000000000000000000a8000000,0x80000000800000028000000,0x800000000000000080000000000000028000000,0x800000000000000000000000800000088000000,0x200000000000000000000000000000002a0000000,0x200000000000000000000000000020202000000000,0x200000000000000020000000000000202000000000,0x200000000000000020000000000020002000000000,0x80000000000080808000000000,0x800000000000000000000000000080808000000000,0x800000000000000080000000000000808000000000,0x800000000000000080000000000080008000000000,0x8000000000000000000000000000000a80000000000,0x800000000000800280000000000,0x8000000000000000000000000000800280000000000,0x8000000000000000800000000000000280000000000,0x800000000000800880000000000,0x8000000000000000000000000000800880000000000,0x10000000000000001000000000001001240000001000,0x10000000000000000000000000001001241000001000,0x2a00000020000,0x200000000000000000000000000000002a00000000000,0x8a8000000000000,0x8000000000000000000000000000000a8000000000000,0x800000000000000000000000000000828000000000000,0x800000000000000000000000000000888000000000000,0x200000000000000000000000000000002a0000000000000,0x40000000000000004000000000000001804040004000000,0x40000000000000004000000000000005800040004000000,0x40000000000000004000000000000005804000004000000,0x40000000000000000000000000000005804040004000000,0x4000000000000005804040004000000,0x2820000020000000,0x2800200020000000,0x2020200020000000,0x200000000000000000000000000000002020200000000000,0x200000000000000000000000000000002020000020000000,0x200000000000000000000000000000002000200020000000,0x8880800000000000,0x8880000080000000,0x800000000000000000000000000000008880000000000000,0x800000000000000000000000000000008800000080000000,0x800000000000000000000000000000008000800080000000,0x20000000000000000000000000002020200000000000000000,0x20000000000000000000000020000020200000000000000000,0x20000000000000000000000020002000200000000000000000,0x80000000000000000000000000008080800000000000000000,0x80000000000000000000000080000080800000000000000000,0x80000000000000000000000080008000800000000000000000,0x800000000000000000000000000080028000000000000000000,0x800000000000000000000000000080088000000000000000000,0x800000000000000000000000800000088000000000000000000,0x4000000000000000000000000000404180000000400000004000000000,0x2a0000002000000000000000000,0x2a0000000000000020000000000,0x20000000000000000000000000000000280000002000000000000000000,0x20000000000000000000000000000000280000000000000020000000000,0x800000000000000000000000000000008880000000000000000000000000,0x800000000000000000000000000000008800000080000000000000000000,0x8080000080000000800000000000,0x800000000000000000000000000000008080000080000000000000000000,0x800000000000000000000000000000008080000000000000800000000000,0x800000000000000000000000000000008000000080000000800000000000,0x880080000000000080000000000000,0x800080008000000080000000000000,0x80000000000000000000000000000000800080000000000080000000000000,0x80000000000000000000000000000000800000008000000080000000000000,0x8080800080000000000000000000000,0x800000000000000000000000000000008080000080000000000000000000000,0x800000000000000000000000000000008080000000000000800000000000000,0x8000800080000000800000000000000,0xa80800000000000000000000000000000000,0x20002000200000000000000000000000000000002000,0x2000000000002000200000000000000000000000000000002000,0x2000000020000000200000000000000000000000000000002000,0x80008000800000000000000000000000000000008000,0x8000000000008000800000000000000000000000000000008000,0x8000000080000000800000000000000000000000000000008000,0x2000002020000000000000000000000000000000200000,0x200000000000002020000000000000000000000000000000200000,0x200000002000000020000000000000000000000000000000200000,0x8000008080000000000000000000000000000000800000,0x800000000000008080000000000000000000000000000000800000,0x800000008000000080000000000000000000000000000000800000,0xa800000000000000000000000000000008000000,0x80000002800000000000000000000000000000008000000,0x8000000000000008800000000000000000000000000000008000000,0x2a000000000000000000000000000000200000000,0x2020200000000000000000000000000000002000000000,0x2000000000000020200000000000000000000000000000002000000000,0x2000000000002000200000000000000000000000000000002000000000,0x8080800000000000000000000000000000008000000000,0x8000000000000080800000000000000000000000000000008000000000,0x8000000000008000800000000000000000000000000000008000000000,0xa8000000000000000000000000000000080000000000,0x80000000000080028000000000000000000000000000000000000000000,0x80028000000000000000000000000000000080000000000,0x80000000000080088000000000000000000000000000000000000000000,0x80000000000000088000000000000000000000000000000080000000000,0x80000000000080008080000000000000000000000000000000000000000,0x80000000000080008000000080000000000000000000000000000000000,0x80000000000080008000000000000000000000000000000080000000000,0x2a0000000000000000000000000000002000000000000,0xa800000000000000000000000000000008000000000000,0x82800000000000000000000000000000008000000000000,0x88800000000000000000000000000000008000000000000,0x8000000000000080800080000000000000000000000000000000000000000,0x8000000000000080800000008000000000000000000000000000000000000,0x2a000000000000000000000000000000200000000000000,0x202020000000000000000000000000002000000000000000,0x202000002000000000000000000000002000000000000000,0x200020002000000000000000000000002000000000000000,0x880080000000000000000000000000008000000000000000,0x880000008000000000000000000000008000000000000000,0x808000008000000000000000000000008000000000000000,0x400040458000000000000000000000000000000040000000000000000,0x202028000000000000000000000000000000000000000000000000,0x2000202020000000000000000000000000000000000000000000000000,0x202020000000000000000000000000000000200000000000000000,0x2000002020000000000000000000000000000000200000000000000000,0x2000200020000000000000000000000000000000200000000000000000,0x808080000000000000000000000000000000800000000000000000,0x8000008080000000000000000000000000000000800000000000000000,0x8000800080000000000000000000000000000000800000000000000000,0x8000000a800000000000000000000000000000000000000000000000000,0xa800000000000000000000000000000008000000000000000000,0x80000002808000000000000000000000000000000000000000000000000,0x8008800000000000000000000000000000008000000000000000000,0x80008000800000000000000000000000000000008000000000000000000,0x8000000a80000000000000000000000000000000000000000000000000000,0x8000008280000000000000000000000000000000000000000000000000000,0x8000000280008000000000000000000000000000000000000000000000000,0x8000000280000000000000008000000000000000000000000000000000000,0x8082800000000000000000000000000000000000000000000000000000000,0x8080800000008000000000000000000000000000000000000000000000000,0x10102400000010000000100000000000000010000000000000000000000000,0x10112400000010000000000000000000000010000000000000000000000000,0x2a000000000000000000000000000000200000000000000000000000000,0x400480400000400000004000000000000000400000000000000000000000000,0x400180400000400000004000000000000000400000000000000000000000000,0x400580400000000000004000000000000000400000000000000000000000000,0x400580400000400000000000000000000000400000000000000000000000000,0x282000002000000000000000000000000000000000000000000000000000,0x282000000000000020000000000000000000000000000000000000000000,0x888000008000000000000000000000000000000000000000000000000000,0x888000000000000080000000000000000000000000000000000000000000,0x808000008000000000000000000000008000000000000000000000000000,0x800000008000000080000000000000008000000000000000000000000000,0x418000400040000000400000000000000040000000000000000000000000000,0x458000400040000000000000000000000040000000000000000000000000000,0x28002000200000000000000000000000000000000000000000000000000000,0x88008000800000000000000000000000000000000000000000000000000000,0x808080008000000000000000000000000000000000000000000000000000000,0x808080000000000080000000000000000000000000000000000000000000000,0x800000008000000080000000000000008000000000000000000000000000000,0x20,0x2000000000000000000000000000000000,0x80,0x8000000000000000000000000000000000,0x1000000000000000000000000000000010000000,0x4000000000000000000000000000000040000000,0x10000000000000000000000000000000100000000000,0x40000000000000000000000000000000400000000000,0x1000000000000000000000000000000010000000000000,0x4000000000000000000000000000000040000000000000,0x40000000000000000000000000000000400000000000000,0x1000000000000000000000000000000010000000000000000000,0x4000000000000000000000000000000040000000000000000000,0x100000000000000000000000000000001000000000000000000000,0x400000000000000000000000000000004000000000000000000000,0x4000000000000000000000000000000040000000000000000000000,0x1000000000000000000000000000000010000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000,0x40000000000000000000000000000000400000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000000,0x4000000040004045000000000000000000000000000000000,0x1000000010001010050,0x80800000000000000000000000000000808,0x8000800000000000000000000000000080008,0x80000000800000000000000000000000800000008,0x8000000000000000800000000000000080000000000000008,0x2020000000000000000000000000000020200,0x200020000000000000000000000000002000200,0x2000000020000000000000000000000020000000200,0x200000000000000020000000000000002000000000000000200,0x2000200000000000000000000000000020002000,0x2800000000000000000000000000000028000000,0x8800000000000000000000000000000088000000,0x22000000000000000000000000000000220000000,0x2020000000000000202000000000,0x8000800000000000800080000000000,0x8888000000000000,0x20000000000000002000000000000000200000000000000020000000000000000,0x280000002800000000000000000000000000000000000000000000000000,0x880000008800000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010,0x2000400000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,0x8001000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
  have initialGood : ∀ x ∈ initial, Sat x := (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v337054) (q7_array_append_sound (q7_array_single_sound (f:=f) v309548) (q7_array_single_sound (f:=f) v262701))) (q7_array_append_sound (q7_array_single_sound (f:=f) v305469) (q7_array_append_sound (q7_array_single_sound (f:=f) v313833) (q7_array_single_sound (f:=f) v318295)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v269123) (q7_array_append_sound (q7_array_single_sound (f:=f) v338261) (q7_array_single_sound (f:=f) v349219))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v310979) (q7_array_single_sound (f:=f) v308800)) (q7_array_append_sound (q7_array_single_sound (f:=f) v195985) (q7_array_single_sound (f:=f) v337063))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v305492) (q7_array_append_sound (q7_array_single_sound (f:=f) v319675) (q7_array_single_sound (f:=f) v304116))) (q7_array_append_sound (q7_array_single_sound (f:=f) v346706) (q7_array_append_sound (q7_array_single_sound (f:=f) v333253) (q7_array_single_sound (f:=f) v133353)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v267418) (q7_array_append_sound (q7_array_single_sound (f:=f) v309809) (q7_array_single_sound (f:=f) v245665))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v305572) (q7_array_single_sound (f:=f) v319731)) (q7_array_append_sound (q7_array_single_sound (f:=f) v337105) (q7_array_single_sound (f:=f) v338693)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v326476) (q7_array_append_sound (q7_array_single_sound (f:=f) v301775) (q7_array_single_sound (f:=f) v337085))) (q7_array_append_sound (q7_array_single_sound (f:=f) v309804) (q7_array_append_sound (q7_array_single_sound (f:=f) v337088) (q7_array_single_sound (f:=f) v337079)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v319732) (q7_array_append_sound (q7_array_single_sound (f:=f) v334481) (q7_array_single_sound (f:=f) v337023))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v349207) (q7_array_single_sound (f:=f) v1)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2) (q7_array_single_sound (f:=f) v3))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4) (q7_array_append_sound (q7_array_single_sound (f:=f) v5) (q7_array_single_sound (f:=f) v6))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v258) (q7_array_single_sound (f:=f) v271)) (q7_array_append_sound (q7_array_single_sound (f:=f) v272) (q7_array_single_sound (f:=f) v273)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v323) (q7_array_append_sound (q7_array_single_sound (f:=f) v324) (q7_array_single_sound (f:=f) v325))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v456) (q7_array_single_sound (f:=f) v457)) (q7_array_append_sound (q7_array_single_sound (f:=f) v461) (q7_array_single_sound (f:=f) v508))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v509) (q7_array_append_sound (q7_array_single_sound (f:=f) v513) (q7_array_single_sound (f:=f) v575))) (q7_array_append_sound (q7_array_single_sound (f:=f) v577) (q7_array_append_sound (q7_array_single_sound (f:=f) v585) (q7_array_single_sound (f:=f) v587)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v596) (q7_array_append_sound (q7_array_single_sound (f:=f) v713) (q7_array_single_sound (f:=f) v828))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v831) (q7_array_single_sound (f:=f) v834)) (q7_array_append_sound (q7_array_single_sound (f:=f) v879) (q7_array_single_sound (f:=f) v880))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v883) (q7_array_append_sound (q7_array_single_sound (f:=f) v886) (q7_array_single_sound (f:=f) v951))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v957) (q7_array_single_sound (f:=f) v958)) (q7_array_append_sound (q7_array_single_sound (f:=f) v961) (q7_array_single_sound (f:=f) v967)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v968) (q7_array_append_sound (q7_array_single_sound (f:=f) v1036) (q7_array_single_sound (f:=f) v1039))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1085) (q7_array_single_sound (f:=f) v1087)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1133) (q7_array_single_sound (f:=f) v1137)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1141) (q7_array_append_sound (q7_array_single_sound (f:=f) v1151) (q7_array_single_sound (f:=f) v1273))) (q7_array_append_sound (q7_array_single_sound (f:=f) v1355) (q7_array_append_sound (q7_array_single_sound (f:=f) v1356) (q7_array_single_sound (f:=f) v1357)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1359) (q7_array_append_sound (q7_array_single_sound (f:=f) v1360) (q7_array_single_sound (f:=f) v1367))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1370) (q7_array_single_sound (f:=f) v1386)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1388) (q7_array_single_sound (f:=f) v1390))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1393) (q7_array_append_sound (q7_array_single_sound (f:=f) v1426) (q7_array_single_sound (f:=f) v1427))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1429) (q7_array_single_sound (f:=f) v1434)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1443) (q7_array_single_sound (f:=f) v1572)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1574) (q7_array_append_sound (q7_array_single_sound (f:=f) v1577) (q7_array_single_sound (f:=f) v1624))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1626) (q7_array_single_sound (f:=f) v1629)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1702) (q7_array_single_sound (f:=f) v1712)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1714) (q7_array_append_sound (q7_array_single_sound (f:=f) v2377) (q7_array_single_sound (f:=f) v2385))) (q7_array_append_sound (q7_array_single_sound (f:=f) v2386) (q7_array_append_sound (q7_array_single_sound (f:=f) v2396) (q7_array_single_sound (f:=f) v2397)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2543) (q7_array_append_sound (q7_array_single_sound (f:=f) v2548) (q7_array_single_sound (f:=f) v2553))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2554) (q7_array_single_sound (f:=f) v2555)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2559) (q7_array_single_sound (f:=f) v2729))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2740) (q7_array_append_sound (q7_array_single_sound (f:=f) v2742) (q7_array_single_sound (f:=f) v2743))) (q7_array_append_sound (q7_array_single_sound (f:=f) v2826) (q7_array_append_sound (q7_array_single_sound (f:=f) v2830) (q7_array_single_sound (f:=f) v2831)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2832) (q7_array_append_sound (q7_array_single_sound (f:=f) v3173) (q7_array_single_sound (f:=f) v3247))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3248) (q7_array_single_sound (f:=f) v3249)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3299) (q7_array_single_sound (f:=f) v3300)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3301) (q7_array_append_sound (q7_array_single_sound (f:=f) v3432) (q7_array_single_sound (f:=f) v3433))) (q7_array_append_sound (q7_array_single_sound (f:=f) v3437) (q7_array_append_sound (q7_array_single_sound (f:=f) v3484) (q7_array_single_sound (f:=f) v3485)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3489) (q7_array_append_sound (q7_array_single_sound (f:=f) v3553) (q7_array_single_sound (f:=f) v3562))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3573) (q7_array_single_sound (f:=f) v3689)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3804) (q7_array_single_sound (f:=f) v3807))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3810) (q7_array_append_sound (q7_array_single_sound (f:=f) v3856) (q7_array_single_sound (f:=f) v3859))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3862) (q7_array_single_sound (f:=f) v3927)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3933) (q7_array_single_sound (f:=f) v3934)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3943) (q7_array_append_sound (q7_array_single_sound (f:=f) v3947) (q7_array_single_sound (f:=f) v3949))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3954) (q7_array_single_sound (f:=f) v3956)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4063) (q7_array_single_sound (f:=f) v4113))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4117) (q7_array_append_sound (q7_array_single_sound (f:=f) v4127) (q7_array_single_sound (f:=f) v4135))) (q7_array_append_sound (q7_array_single_sound (f:=f) v4137) (q7_array_append_sound (q7_array_single_sound (f:=f) v4249) (q7_array_single_sound (f:=f) v4364)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4366) (q7_array_append_sound (q7_array_single_sound (f:=f) v4369) (q7_array_single_sound (f:=f) v4408))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4410) (q7_array_single_sound (f:=f) v4416)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4519) (q7_array_single_sound (f:=f) v4526))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4546) (q7_array_append_sound (q7_array_single_sound (f:=f) v4548) (q7_array_single_sound (f:=f) v4550))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4553) (q7_array_single_sound (f:=f) v4600)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4602) (q7_array_single_sound (f:=f) v4605)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4669) (q7_array_append_sound (q7_array_single_sound (f:=f) v4671) (q7_array_single_sound (f:=f) v4673))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4688) (q7_array_single_sound (f:=f) v4699)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4855) (q7_array_single_sound (f:=f) v4859)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4862) (q7_array_append_sound (q7_array_single_sound (f:=f) v4865) (q7_array_single_sound (f:=f) v5228))) (q7_array_append_sound (q7_array_single_sound (f:=f) v5248) (q7_array_append_sound (q7_array_single_sound (f:=f) v5311) (q7_array_single_sound (f:=f) v5315)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5363) (q7_array_append_sound (q7_array_single_sound (f:=f) v5444) (q7_array_single_sound (f:=f) v5445))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5448) (q7_array_single_sound (f:=f) v5449)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5457) (q7_array_single_sound (f:=f) v5458))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5517) (q7_array_append_sound (q7_array_single_sound (f:=f) v5518) (q7_array_single_sound (f:=f) v5530))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5535) (q7_array_single_sound (f:=f) v5629)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5633) (q7_array_single_sound (f:=f) v5644)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5704) (q7_array_append_sound (q7_array_single_sound (f:=f) v5802) (q7_array_single_sound (f:=f) v5803))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5811) (q7_array_single_sound (f:=f) v5959)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5960) (q7_array_single_sound (f:=f) v5961))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5962) (q7_array_append_sound (q7_array_single_sound (f:=f) v5963) (q7_array_single_sound (f:=f) v5964))) (q7_array_append_sound (q7_array_single_sound (f:=f) v5965) (q7_array_append_sound (q7_array_single_sound (f:=f) v5966) (q7_array_single_sound (f:=f) v5967)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5968) (q7_array_append_sound (q7_array_single_sound (f:=f) v5969) (q7_array_single_sound (f:=f) v5970))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5971) (q7_array_single_sound (f:=f) v5972)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5973) (q7_array_single_sound (f:=f) v5974))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5975) (q7_array_append_sound (q7_array_single_sound (f:=f) v5976) (q7_array_single_sound (f:=f) v5977))) (q7_array_append_sound (q7_array_single_sound (f:=f) v5978) (q7_array_append_sound (q7_array_single_sound (f:=f) v5980) (q7_array_single_sound (f:=f) v5981)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5999) (q7_array_append_sound (q7_array_single_sound (f:=f) v6002) (q7_array_single_sound (f:=f) v6004))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6005) (q7_array_single_sound (f:=f) v6039)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6042) (q7_array_single_sound (f:=f) v6044)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6045) (q7_array_append_sound (q7_array_single_sound (f:=f) v6067) (q7_array_single_sound (f:=f) v6131))) (q7_array_append_sound (q7_array_single_sound (f:=f) v6134) (q7_array_append_sound (q7_array_single_sound (f:=f) v6140) (q7_array_single_sound (f:=f) v6173)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6201) (q7_array_append_sound (q7_array_single_sound (f:=f) v6223) (q7_array_single_sound (f:=f) v6256))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6604) (q7_array_single_sound (f:=f) v6606)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6661) (q7_array_single_sound (f:=f) v6663))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6665) (q7_array_append_sound (q7_array_single_sound (f:=f) v6667) (q7_array_single_sound (f:=f) v6672))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6675) (q7_array_single_sound (f:=f) v6677)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6679) (q7_array_single_sound (f:=f) v6681)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6687) (q7_array_append_sound (q7_array_single_sound (f:=f) v6690) (q7_array_single_sound (f:=f) v6692))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6694) (q7_array_single_sound (f:=f) v6696)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6708) (q7_array_single_sound (f:=f) v6710))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6712) (q7_array_append_sound (q7_array_single_sound (f:=f) v6717) (q7_array_single_sound (f:=f) v6718))) (q7_array_append_sound (q7_array_single_sound (f:=f) v6722) (q7_array_append_sound (q7_array_single_sound (f:=f) v6725) (q7_array_single_sound (f:=f) v6727)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6732) (q7_array_append_sound (q7_array_single_sound (f:=f) v6733) (q7_array_single_sound (f:=f) v6737))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6739) (q7_array_single_sound (f:=f) v6740)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6742) (q7_array_single_sound (f:=f) v6747))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6748) (q7_array_append_sound (q7_array_single_sound (f:=f) v6752) (q7_array_single_sound (f:=f) v6754))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6756) (q7_array_single_sound (f:=f) v6757)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6762) (q7_array_single_sound (f:=f) v6763)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6767) (q7_array_append_sound (q7_array_single_sound (f:=f) v6769) (q7_array_single_sound (f:=f) v6771))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6777) (q7_array_single_sound (f:=f) v6778)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6782) (q7_array_single_sound (f:=f) v6784)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6786) (q7_array_append_sound (q7_array_single_sound (f:=f) v6792) (q7_array_single_sound (f:=f) v6793))) (q7_array_append_sound (q7_array_single_sound (f:=f) v6797) (q7_array_append_sound (q7_array_single_sound (f:=f) v6799) (q7_array_single_sound (f:=f) v6801)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6807) (q7_array_append_sound (q7_array_single_sound (f:=f) v6808) (q7_array_single_sound (f:=f) v6812))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6814) (q7_array_single_sound (f:=f) v6816)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6822) (q7_array_single_sound (f:=f) v6823))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6827) (q7_array_append_sound (q7_array_single_sound (f:=f) v6829) (q7_array_single_sound (f:=f) v6831))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6837) (q7_array_single_sound (f:=f) v6838)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6842) (q7_array_single_sound (f:=f) v6844)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6845) (q7_array_append_sound (q7_array_single_sound (f:=f) v6847) (q7_array_single_sound (f:=f) v6852))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6853) (q7_array_single_sound (f:=f) v6857)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6859) (q7_array_single_sound (f:=f) v6860)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6861) (q7_array_append_sound (q7_array_single_sound (f:=f) v6862) (q7_array_single_sound (f:=f) v6867))) (q7_array_append_sound (q7_array_single_sound (f:=f) v6868) (q7_array_append_sound (q7_array_single_sound (f:=f) v6872) (q7_array_single_sound (f:=f) v6874)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6875) (q7_array_append_sound (q7_array_single_sound (f:=f) v6876) (q7_array_single_sound (f:=f) v6877))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6882) (q7_array_single_sound (f:=f) v6883)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6887) (q7_array_single_sound (f:=f) v6889))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6890) (q7_array_append_sound (q7_array_single_sound (f:=f) v6891) (q7_array_single_sound (f:=f) v6892))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6897) (q7_array_single_sound (f:=f) v6898)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6902) (q7_array_single_sound (f:=f) v6904)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6906) (q7_array_append_sound (q7_array_single_sound (f:=f) v6912) (q7_array_single_sound (f:=f) v6913))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6917) (q7_array_single_sound (f:=f) v6919)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6921) (q7_array_single_sound (f:=f) v6927)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6928) (q7_array_append_sound (q7_array_single_sound (f:=f) v6932) (q7_array_single_sound (f:=f) v6934))) (q7_array_append_sound (q7_array_single_sound (f:=f) v6936) (q7_array_append_sound (q7_array_single_sound (f:=f) v6942) (q7_array_single_sound (f:=f) v6943)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6947) (q7_array_append_sound (q7_array_single_sound (f:=f) v6949) (q7_array_single_sound (f:=f) v6951))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6957) (q7_array_single_sound (f:=f) v6958)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6962) (q7_array_single_sound (f:=f) v6964))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6966) (q7_array_append_sound (q7_array_single_sound (f:=f) v6972) (q7_array_single_sound (f:=f) v6973))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6977) (q7_array_single_sound (f:=f) v6979)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6980) (q7_array_single_sound (f:=f) v6982)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6987) (q7_array_append_sound (q7_array_single_sound (f:=f) v6988) (q7_array_single_sound (f:=f) v6992))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6994) (q7_array_single_sound (f:=f) v6995)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6996) (q7_array_single_sound (f:=f) v6997))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7002) (q7_array_append_sound (q7_array_single_sound (f:=f) v7003) (q7_array_single_sound (f:=f) v7009))) (q7_array_append_sound (q7_array_single_sound (f:=f) v7010) (q7_array_append_sound (q7_array_single_sound (f:=f) v7011) (q7_array_single_sound (f:=f) v7012)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7017) (q7_array_append_sound (q7_array_single_sound (f:=f) v7018) (q7_array_single_sound (f:=f) v7024))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7026) (q7_array_single_sound (f:=f) v7032)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7033) (q7_array_single_sound (f:=f) v7039))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7041) (q7_array_append_sound (q7_array_single_sound (f:=f) v7042) (q7_array_single_sound (f:=f) v7047))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7048) (q7_array_single_sound (f:=f) v7054)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7057) (q7_array_single_sound (f:=f) v7062)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7063) (q7_array_append_sound (q7_array_single_sound (f:=f) v7071) (q7_array_single_sound (f:=f) v7072))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7078) (q7_array_single_sound (f:=f) v7086)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7092) (q7_array_single_sound (f:=f) v7093)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7101) (q7_array_append_sound (q7_array_single_sound (f:=f) v7107) (q7_array_single_sound (f:=f) v7108))) (q7_array_append_sound (q7_array_single_sound (f:=f) v7116) (q7_array_append_sound (q7_array_single_sound (f:=f) v7122) (q7_array_single_sound (f:=f) v7123)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7131) (q7_array_append_sound (q7_array_single_sound (f:=f) v7137) (q7_array_single_sound (f:=f) v7138))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7146) (q7_array_single_sound (f:=f) v7152)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7153) (q7_array_single_sound (f:=f) v7161))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7167) (q7_array_append_sound (q7_array_single_sound (f:=f) v7168) (q7_array_single_sound (f:=f) v7176))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7182) (q7_array_single_sound (f:=f) v7183)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7191) (q7_array_single_sound (f:=f) v7197)))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7198) (q7_array_append_sound (q7_array_single_sound (f:=f) v7206) (q7_array_single_sound (f:=f) v7617))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7618) (q7_array_single_sound (f:=f) v7619)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7620) (q7_array_single_sound (f:=f) v7621))))))))))
  let prog : List (Nat × Nat × Nat) := [(37,127,65),(231,214,67),(430,212,66),(232,211,2),(432,213,3),(37,233,65),(36,434,1),(37,234,65),(36,436,1),(37,235,65),(36,438,1),(37,236,65),(36,440,1),(39,237,68),(38,442,4),(39,238,68),(38,444,4),(39,239,68),(38,446,4),(39,240,68),(38,448,4),(41,248,128),(40,450,64),(255,211,2),(256,452,282),(257,452,282),(258,452,282),(259,452,282),(260,213,3),(261,457,283),(262,457,283),(263,457,283),(264,457,283),(251,424,345),(462,425,346),(453,463,353),(458,464,360),(252,425,346),(466,426,347),(454,467,354),(459,468,361),(265,465,367),(470,469,368),(253,426,347),(472,427,348),(455,473,355),(460,474,362),(266,469,368),(476,475,369),(271,471,375),(478,477,376),(254,427,348),(480,428,349),(456,481,356),(461,482,363),(267,475,369),(484,483,370),(272,477,376),(486,485,377),(278,479,383),(488,487,384),(291,437,73),(290,490,9),(286,443,72),(285,492,8),(269,429,69),(270,494,285),(274,495,70),(277,496,382),(276,497,286),(280,498,71),(284,499,390),(283,500,287),(501,471,375),(502,479,383),(503,489,391),(289,493,288),(505,504,398),(294,491,289),(507,506,405),(306,445,76),(305,509,12),(269,435,69),(268,511,5),(270,471,375),(513,512,285),(311,242,77),(310,515,13),(316,516,14),(317,517,78),(277,479,383),(519,514,382),(317,244,78),(316,521,14),(330,522,16),(331,523,80),(221,59,29),(525,141,93),(353,447,84),(352,527,20),(218,150,87),(217,529,86),(530,73,23),(531,70,22),(358,532,85),(357,533,21),(228,67,51),(220,535,27),(536,148,115),(537,147,91),(228,149,115),(220,539,91),(540,66,51),(541,65,27),(218,542,23),(543,538,87),(348,544,83),(347,545,19),(338,439,81),(337,547,17),(225,54,43),(220,549,27),(550,138,107),(551,137,91),(224,51,42),(219,553,26),(554,135,106),(555,134,90),(296,556,74),(295,557,10),(343,144,82),(342,559,18),(410,441,97),(409,561,33),(223,102,39),(225,563,43),(564,178,103),(565,179,107),(416,566,99),(415,567,35),(227,176,114),(569,100,50),(275,514,382),(282,520,390),(287,493,288),(288,493,288),(292,491,289),(293,491,289),(299,508,412),(307,510,292),(308,510,292),(309,510,292),(339,548,297),(340,548,297),(341,548,297),(349,546,299),(350,546,299),(351,546,299),(354,528,300),(355,528,300),(356,528,300),(411,562,313),(86,78,25),(591,88,30),(223,107,39),(593,183,103),(224,136,106),(595,50,42),(225,139,107),(597,53,43),(220,598,91),(599,52,27),(227,145,114),(601,63,50),(431,162,81),(603,163,73),(216,552,79),(605,600,15),(223,133,103),(607,47,39),(221,83,29),(229,594,53),(610,184,117),(218,46,23),(612,608,87),(228,113,51),(614,202,115),(218,168,87),(616,98,23),(395,82,92),(394,618,28),(195,250,101),(196,620,119),(229,621,117),(301,606,75),(300,623,11),(228,103,51),(625,568,115),(415,626,35),(416,627,99),(415,104,35),(228,629,51),(630,568,115),(416,631,99),(416,177,99),(415,633,35),(223,634,103),(635,628,39),(225,636,107),(637,632,43),(358,152,85),(221,639,93),(640,534,29),(357,641,21),(358,157,85),(221,643,93),(644,534,29),(357,645,21),(229,71,53),(647,646,117),(358,648,85),(217,649,22),(650,642,86),(357,651,21),(296,49,74),(215,653,14),(654,558,78),(295,655,10),(215,596,14),(657,558,78),(296,658,74),(219,659,90),(660,656,26),(295,661,10),(577,662,290),(304,624,291),(664,663,419),(580,665,426),(422,611,101),(421,667,37),(422,106,101),(226,669,45),(670,668,109),(421,671,37),(226,105,45),(673,668,109),(422,674,101),(421,675,37),(422,181,101),(223,677,103),(678,672,39),(222,679,102),(680,676,38),(421,681,37),(419,449,100),(418,683,36),(407,451,96),(406,685,32),(280,613,71),(279,687,7),(280,132,71),(279,689,7),(216,690,79),(691,688,15),(279,131,7),(280,693,71),(216,694,79),(695,688,15),(279,48,7),(280,697,71),(218,698,23),(699,696,87),(223,700,39),(701,692,103),(572,702,287),(574,703,397),(576,704,404),(298,662,290),(706,705,411),(303,624,291),(708,707,418),(579,709,425),(315,666,433),(711,710,432),(313,710,432),(713,518,293),(321,714,294),(322,715,439),(716,712,440),(217,602,86),(718,61,22),(216,169,79),(720,617,15),(216,170,79),(220,722,91),(723,97,15),(724,96,27),(221,725,29),(726,721,93),(433,110,20),(728,109,36),(223,615,103),(730,114,39),(403,727,31),(404,732,95),(395,164,92),(394,734,28),(423,682,317),(420,684,316),(417,638,315),(408,686,312),(405,733,311),(314,710,432),(302,624,291),(297,662,290),(360,652,301),(329,717,447),(361,652,301),(328,717,447),(281,702,287),(359,652,301),(313,710,432),(376,158,88),(375,751,24),(311,56,77),(310,753,13),(750,754,293),(319,755,439),(756,317,294),(215,757,14),(745,758,446),(323,759,15),(747,760,295),(311,56,77),(310,762,13),(274,241,70),(273,764,6),(571,765,286),(748,766,389),(573,767,396),(575,768,403),(743,769,410),(742,770,417),(578,771,424),(312,772,431),(320,773,438),(774,750,439),(775,763,293),(745,776,446),(761,777,78),(323,778,15),(747,779,295),(311,243,77),(310,781,13),(750,782,293),(319,783,439),(784,316,294),(785,780,14),(323,786,15),(324,787,79),(747,788,295),(745,789,446),(311,526,77),(310,791,13),(750,792,293),(319,793,439),(326,794,446),(795,324,295),(216,796,15),(797,143,79),(336,798,453),(331,799,80),(330,800,16),(801,524,294),(335,802,296),(803,790,454),(226,58,45),(805,142,109),(311,806,77),(310,807,13),(750,808,293),(319,809,439),(326,810,446),(811,323,295),(216,812,79),(813,60,15),(215,814,14),(815,804,78),(816,524,294),(330,817,16),(331,818,80),(336,819,453),(335,820,296),(821,790,454),(583,822,461),(226,58,45),(824,142,109),(311,825,77),(310,826,13),(226,58,45),(828,142,109),(217,130,86),(222,830,102),(831,43,22),(832,44,38),(221,84,29),(221,85,29),(230,204,121),(230,205,121),(227,191,114),(229,194,117),(229,195,117),(229,196,117),(227,192,114),(229,197,117),(217,74,22),(217,75,22),(228,108,51),(171,441,33),(221,592,29),(215,833,14),(849,128,78),(219,719,26),(851,146,90),(748,571,389),(573,853,396),(575,854,403),(743,855,410),(742,856,417),(578,857,424),(581,332,459),(344,859,466),(345,582,467),(584,860,473),(585,861,474),(586,346,475),(864,823,468),(587,862,480),(588,863,481),(589,865,482),(749,866,487),(744,867,488),(746,868,489),(739,740,566),(590,872,573),(737,738,594),(736,874,601),(858,273,286),(858,274,286),(320,312,438),(318,312,438),(327,879,445),(325,879,445),(334,881,452),(869,881,452),(870,333,460),(870,882,460),(366,883,494),(364,883,494),(372,887,501),(370,887,501),(378,889,508),(873,402,559),(875,414,587),(367,871,496),(878,741,439),(884,326,453),(884,880,453),(885,326,453),(896,894,446),(897,894,446),(895,894,446),(886,898,495),(888,901,502),(890,902,509),(371,365,502),(371,901,502),(374,365,502),(374,901,502),(383,377,516),(383,903,516),(393,387,530),(392,387,530),(222,174,102),(912,570,38),(836,189,113),(914,206,122),(230,915,121),(622,199,118),(917,151,85),(229,918,117),(87,94,31),(920,72,21),(921,57,13),(922,88,30),(845,245,18),(844,924,54),(217,925,22),(224,99,42),(927,913,106),(227,101,50),(929,175,114),(413,928,98),(412,931,34),(413,913,98),(412,933,34),(228,121,51),(935,207,115),(413,930,98),(412,937,34),(847,172,98),(939,190,113),(342,719,18),(343,941,82),(376,77,88),(375,943,24),(877,833,70),(876,945,6),(899,524,294),(900,947,296),(330,60,16),(331,949,80),(222,938,102),(951,932,38),(224,952,42),(953,934,106),(876,129,6),(215,955,78),(956,946,14),(877,957,70),(876,850,6),(877,959,70),(877,45,70),(876,961,6),(222,962,38),(963,958,102),(217,964,22),(965,960,86),(219,560,90),(967,942,26),(217,62,22),(969,968,86),(343,970,82),(342,971,18),(343,852,82),(227,973,114),(974,972,50),(342,975,18),(843,198,118),(229,977,117),(228,112,51),(979,193,115),(219,159,90),(981,80,26),(369,752,87),(909,983,303),(908,984,304),(985,902,509),(986,976,298),(987,966,431),(835,55,13),(989,95,31),(221,990,29),(215,140,78),(992,827,14),(311,993,77),(310,994,13),(330,143,16),(331,996,80),(431,188,73),(998,187,97),(225,936,107),(1000,122,43),(848,95,31),(221,1002,29),(948,966,431),(1004,976,298),(898,966,431),(1006,976,298),(902,966,431),(1008,976,298),(909,966,431),(1010,976,298),(905,976,298),(1012,966,431),(907,976,298),(1014,966,431),(892,954,314),(893,976,298),(323,950,15),(1007,1018,296),(1005,1019,295),(220,81,27),(1021,982,91),(216,829,79),(1023,56,15),(227,852,114),(1025,62,50),(228,193,115),(1027,111,51),(217,144,86),(1029,1026,22),(226,210,109),(221,1031,93),(1032,124,45),(1033,125,29),(368,944,23),(908,1035,304),(1011,1036,303),(1037,1009,509),(215,526,78),(1039,1024,14),(906,1017,503),(940,182,101),(923,126,61),(215,93,14),(1044,166,78),(219,1045,90),(1046,91,26),(215,167,78),(1048,92,14),(219,1049,26),(1050,165,90),(217,1051,86),(1052,1047,22),(218,117,23),(1054,203,87),(223,1055,103),(1056,116,39),(218,118,23),(1058,201,87),(229,1059,117),(1060,731,53),(228,1061,115),(1062,1057,51),(1016,891,580),(609,247,25),(834,1065,31),(221,1066,29),(1067,89,30),(1068,57,13),(221,1069,29),(219,160,90),(1071,79,26),(228,200,115),(223,1073,103),(1074,1057,51),(1075,1063,39),(400,1053,30),(401,1077,94),(219,719,26),(1079,1030,90),(1020,317,294),(215,1081,14),(433,980,20),(1083,1028,36),(1064,1078,310),(324,997,79),(1005,1086,295),(1007,1087,296),(842,198,118),(227,1089,114),(221,1072,93),(1091,1022,29),(216,1040,15),(1093,995,79),(311,1094,77),(310,1095,13),(1082,1088,78),(1097,1096,293),(220,1092,27),(1099,161,91),(221,1100,93),(1101,1022,29),(382,1102,89),(381,1103,25),(218,68,23),(1105,154,87),(840,189,113),(1107,198,118),(229,1108,117),(916,186,105),(230,1110,121),(384,1104,305),(908,1104,305),(1005,1096,293),(1013,1096,293),(1015,1096,293),(988,1096,293),(1117,1104,305),(1038,1096,293),(1119,1104,305),(837,119,57),(1121,1001,123),(839,249,101),(841,1123,118),(229,1124,117),(1003,55,13),(221,1126,29),(223,115,39),(218,1128,23),(1129,180,103),(1130,153,87),(978,1131,101),(1125,1132,85),(1133,189,113),(1134,1076,119),(1135,209,125),(229,1136,117),(838,1080,82),(845,1138,18),(1139,926,50),(1042,187,105),(1043,78,25),(1112,379,517),(1112,380,517),(1085,399,552),(1070,69,21),(221,1146,29),(991,78,25),(1148,88,30),(221,1149,29),(1140,42,6),(1151,76,24),(217,1152,22),(1147,126,61),(221,1154,29),(217,1120,22),(1156,1118,86),(1127,246,21),(1150,1158,61),(221,1159,29),(1090,1084,116),(1161,729,50),(225,185,107),(1122,1163,105),(1164,120,43),(1143,373,510),(1166,752,304),(1167,368,303),(218,1168,87),(919,189,113),(1170,209,125),(229,1171,117),(1017,1114,495),(1041,1114,495),(904,1114,495),(1017,1098,495),(1041,1098,495),(904,1098,495),(389,1113,523),(911,1113,523),(910,1113,523),(389,1157,523),(910,1157,523),(1145,396,545),(1145,397,545),(1116,1173,503),(1175,363,302),(1187,1169,86),(1144,1188,509),(1189,373,510),(1190,1173,503),(217,752,86),(1192,944,22),(369,1193,87),(368,1194,23),(1175,1195,303),(1144,1196,509),(1143,1197,304),(1198,1174,510),(1180,391,307),(1200,735,91),(1185,1201,537),(1184,1202,308),(219,1203,90),(1204,385,306),(1178,1195,303),(1144,1206,509),(1143,1207,304),(1208,1177,510),(363,752,86),(1182,1210,302),(1179,1211,304),(1191,368,303),(1212,1115,509),(1214,1213,524),(218,1215,87),(1216,368,303),(1205,619,26),(1184,1218,308),(1109,209,125),(1220,180,101),(229,1221,117),(362,944,22),(1179,1223,304),(1182,1224,302),(1182,1209,524),(1183,1226,531),(1217,1225,23),(1143,1186,510),(362,944,22),(1229,1230,304),(1199,1231,302),(1209,363,302),(1233,1169,86),(1234,1176,503),(1235,1232,23),(362,944,22),(1227,1237,302),(1181,1238,304),(218,1239,23),(1240,1228,531),(1241,1115,509),(1242,369,303),(1243,1236,524),(1181,388,531),(1180,390,307),(1185,1246,537),(1247,1219,27),(1248,1245,538),(230,11,121),(1250,1034,57),(916,999,105),(1249,1175,509),(1253,752,304),(1254,368,303),(218,1255,87),(1256,1199,524),(21,2,14),(219,1258,90),(1259,1160,26),(221,1260,29),(230,209,121),(230,208,121),(230,206,121),(230,189,121),(230,604,121),(230,1141,121),(230,1137,121),(230,1165,121),(230,1172,121),(230,18,121),(230,1222,121),(230,1252,121),(1259,88,26),(6,19,14),(1259,1142,26),(1111,1263,125),(1269,119,57),(226,123,45),(1279,1275,109),(22,1280,57),(13,1281,53),(3,1282,61),(1277,1271,89),(27,1284,77),(20,1285,109),(1286,29,57),(227,1287,114),(1288,1,50),(229,1289,117),(15,1290,106),(1257,362,302),(217,1292,86),(1244,997,296),(1294,316,294),(215,1295,78),(1296,32,14),(1297,323,295),(216,1298,79),(1299,23,15),(14,1300,538),(1301,5,87),(1302,386,306),(1303,1275,90),(226,1304,109),(1305,4,45),(1264,1306,57),(1265,1306,57),(1266,1306,57),(1267,1306,57),(1268,1306,57),(1270,1306,57),(1273,1306,57),(1272,1306,57),(1262,1306,57),(10,1306,57),(9,1306,57),(226,33,109),(223,34,39),(1283,34,39),(219,1320,90),(386,1320,90),(218,0,87),(1323,1317,23),(1324,1251,61),(28,1325,125),(1326,1308,113),(227,1327,114),(1328,30,50),(31,1329,43),(229,1330,117),(1331,12,53),(1332,1274,30),(221,1333,29),(17,1334,27),(26,1335,14),(1293,323,295),(1337,1261,15),(1338,1155,22),(1339,1276,23),(24,1340,53),(1336,1341,608),(1342,398,309),(221,1343,29),(1344,1322,306),(17,1345,27),(26,1346,14),(1318,1347,45),(7,1307,106),(25,1349,114),(1313,1309,89),(1351,1315,125),(25,1352,114),(7,1353,106),(1348,1354,93),(1348,155,93),(26,90,14),(1321,1357,26),(25,1308,114),(25,198,114),(25,173,114),(7,1361,106),(17,64,27),(1348,156,93),(7,1310,106),(25,1311,114),(1348,1366,93),(26,1153,14),(1368,1350,122),(1162,1350,122),(25,1370,114),(1278,1350,122),(7,1372,106),(17,1373,27),(1319,1312,103),(1348,1375,93),(25,1376,114),(1319,1314,103),(1348,1378,93),(25,1379,114),(1348,1315,93),(1348,1316,93),(1348,1291,93),(229,16,53),(1382,16,53),(1383,16,53),(1377,16,53),(1384,1381,117),(1384,1359,117),(228,1385,115),(217,1387,86),(1390,1374,51),(1392,1388,125),(1393,1389,113),(1391,1358,22),(1384,1356,117),(1384,1360,117),(1390,1363,51),(846,1394,59),(1399,1385,115),(1384,1364,117),(1384,1365,117),(1384,1106,117),(1391,1403,22),(1390,1367,51),(1405,16,53),(1369,1387,86),(1407,1389,113),(1408,1395,30),(1371,1386,12),(1410,1389,113),(1390,1411,51),(1384,1412,117),(1380,16,53),(1384,1355,117),(218,35,87),(1416,1398,23),(8,1362,102),(8,1414,102),(8,1397,102),(8,1406,102),(1419,1404,85),(1419,1396,85),(1419,1401,85),(1409,1418,98),(1425,1422,21),(1416,1426,23),(1427,1420,118),(1415,1423,81),(1429,1424,69),(8,1413,102),(1431,1418,98),(1432,1428,8),(8,1402,102),(1430,1434,97),(1400,1417,19),(1436,1421,55),(1437,1433,52)]
  let final := prog.foldl (fun acc op => acc.push ((acc.getD op.1 0x2400000000040080000000000004000400008000000000000000000000 ^^^ (1 <<< (2*op.2.2))) ||| (acc.getD op.2.1 0x2400000000040080000000000004000400008000000000000000000000 ^^^ (1 <<< (2*op.2.2+1))))) initial
  have finalGood : ∀ x ∈ final, Sat x := q7_array_replay_sound v337054 prog initial initialGood
  have v349261 : Sat 0x400000000000000000 := q7_array_getD_sound v337054 finalGood 1438
  have v349258 : Sat 0x40000000000000000000000000000000000000000000000000 := q7_array_getD_sound v337054 finalGood 1435
  constructor
  · obtain ⟨j,hj,hf⟩:=v349261
    change (2^70:Nat).testBit j = true at hj
    have e : j = 70:=by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
  · obtain ⟨j,hj,hf⟩:=v349258
    change (2^198:Nat).testBit j = true at hj
    have e : j = 198:=by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
