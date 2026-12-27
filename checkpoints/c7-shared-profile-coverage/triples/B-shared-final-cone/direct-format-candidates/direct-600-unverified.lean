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
  have b1:Sat 0xa80000000000000000000000000000000000:=q7_clause_resolve_shift v2 v3173 65
  have v8115:Sat 0xa80000000000000000000000000000000000:=b1
  have b2:Sat 0x4000000040004041000000000000000000000000000000000:=q7_clause_resolve_shift v5980 v5962 67
  have b3:Sat 0x4000000040004040000000000000000000000000000000000:=q7_clause_resolve_shift b2 v5960 66
  have v8362:Sat 0x4000000040004040000000000000000000000000000000000:=b3
  have b4:Sat 0x1000000010001010040:=q7_clause_resolve_shift v5981 v5959 2
  have b5:Sat 0x1000000010001010000:=q7_clause_resolve_shift b4 v5961 3
  have v8363:Sat 0x1000000010001010000:=b5
  have b6:Sat 0x80000000000000000000000000000000808:=q7_clause_resolve_shift v2 v5999 65
  have b7:Sat 0x80000000000000000000000000000000800:=q7_clause_resolve_shift v1 b6 1
  have v8368:Sat 0x80000000000000000000000000000000800:=b7
  have b8:Sat 0x8000000000000000000000000000000080008:=q7_clause_resolve_shift v2 v6002 65
  have b9:Sat 0x8000000000000000000000000000000080000:=q7_clause_resolve_shift v1 b8 1
  have v8371:Sat 0x8000000000000000000000000000000080000:=b9
  have b10:Sat 0x80000000000000000000000000000000800000008:=q7_clause_resolve_shift v2 v6004 65
  have b11:Sat 0x80000000000000000000000000000000800000000:=q7_clause_resolve_shift v1 b10 1
  have v8373:Sat 0x80000000000000000000000000000000800000000:=b11
  have b12:Sat 0x8000000000000000000000000000000080000000000000008:=q7_clause_resolve_shift v2 v6005 65
  have b13:Sat 0x8000000000000000000000000000000080000000000000000:=q7_clause_resolve_shift v1 b12 1
  have v8374:Sat 0x8000000000000000000000000000000080000000000000000:=b13
  have b14:Sat 0x2000000000000000000000000000000020200:=q7_clause_resolve_shift v4 v6039 68
  have b15:Sat 0x2000000000000000000000000000000020000:=q7_clause_resolve_shift v3 b14 4
  have v8378:Sat 0x2000000000000000000000000000000020000:=b15
  have b16:Sat 0x200000000000000000000000000000002000200:=q7_clause_resolve_shift v4 v6042 68
  have b17:Sat 0x200000000000000000000000000000002000000:=q7_clause_resolve_shift v3 b16 4
  have v8381:Sat 0x200000000000000000000000000000002000000:=b17
  have b18:Sat 0x2000000000000000000000000000000020000000200:=q7_clause_resolve_shift v4 v6044 68
  have b19:Sat 0x2000000000000000000000000000000020000000000:=q7_clause_resolve_shift v3 b18 4
  have v8383:Sat 0x2000000000000000000000000000000020000000000:=b19
  have b20:Sat 0x200000000000000000000000000000002000000000000000200:=q7_clause_resolve_shift v4 v6045 68
  have b21:Sat 0x200000000000000000000000000000002000000000000000000:=q7_clause_resolve_shift v3 b20 4
  have v8384:Sat 0x200000000000000000000000000000002000000000000000000:=b21
  have b22:Sat 0x2000000000000000200000000000000020000000000000000:=q7_clause_resolve_shift v6 v6256 128
  have b23:Sat 0x2000000000000000000000000000000020000000000000000:=q7_clause_resolve_shift v5 b22 64
  have v8390:Sat 0x2000000000000000000000000000000020000000000000000:=b23
  have b24:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6672 v5959 2
  have v8433:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b24
  have b25:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6675 v8433 282
  have v8435:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b25
  have b26:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6677 v8433 282
  have v8436:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b26
  have b27:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6679 v8433 282
  have v8437:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b27
  have b28:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6681 v8433 282
  have v8438:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b28
  have b29:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6687 v5961 3
  have v8441:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b29
  have b30:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6690 v8441 283
  have v8443:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b30
  have b31:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6692 v8441 283
  have v8444:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b31
  have b32:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6694 v8441 283
  have v8445:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b32
  have b33:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6696 v8441 283
  have v8446:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b33
  have b34:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6661 v7617 345
  have b35:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b34 v7618 346
  have v8449:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b35
  have b36:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8435 v8449 353
  have v8450:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b36
  have b37:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8443 v8450 360
  have v8451:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b37
  have b38:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6663 v7618 346
  have b39:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b38 v7619 347
  have v8452:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b39
  have b40:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8436 v8452 354
  have v8453:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b40
  have b41:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8444 v8453 361
  have v8454:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b41
  have b42:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6708 v8451 367
  have b43:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b42 v8454 368
  have v8455:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b43
  have b44:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6665 v7619 347
  have b45:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b44 v7620 348
  have v8456:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b45
  have b46:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8437 v8456 355
  have v8457:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b46
  have b47:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8445 v8457 362
  have v8458:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b47
  have b48:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6710 v8454 368
  have b49:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b48 v8458 369
  have v8459:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b49
  have b50:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6725 v8455 375
  have b51:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b50 v8459 376
  have v8460:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b51
  have b52:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6667 v7620 348
  have b53:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b52 v7621 349
  have v8461:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b53
  have b54:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8438 v8461 356
  have v8462:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b54
  have b55:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8446 v8462 363
  have v8463:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b55
  have b56:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6712 v8458 369
  have b57:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b56 v8463 370
  have v8464:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b57
  have b58:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6727 v8459 376
  have b59:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b58 v8464 377
  have v8465:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b59
  have b60:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6742 v8460 383
  have b61:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b60 v8465 384
  have v8466:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b61
  have b62:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000:=q7_clause_resolve_shift v6778 v8371 73
  have b63:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6777 b62 9
  have v8482:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b63
  have b64:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000:=q7_clause_resolve_shift v6763 v8378 72
  have b65:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6762 b64 8
  have v8484:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b65
  have b66:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000:=q7_clause_resolve_shift v6718 v8115 69
  have b67:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000:=q7_clause_resolve_shift v6722 b66 285
  have b68:Sat 0x200040000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000:=q7_clause_resolve_shift v6733 b67 70
  have b69:Sat 0x2000400040000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000:=q7_clause_resolve_shift v6740 b68 382
  have b70:Sat 0x2000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000:=q7_clause_resolve_shift v6739 b69 286
  have b71:Sat 0x2000400040000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6748 b70 71
  have b72:Sat 0x20004000400040000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6757 b71 390
  have b73:Sat 0x20004000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6756 b72 287
  have b74:Sat 0x20004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b73 v8455 375
  have b75:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b74 v8460 383
  have b76:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b75 v8466 391
  have v8488:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b76
  have b77:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6771 v8484 288
  have b78:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b77 v8488 398
  have v8489:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b78
  have b79:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6786 v8482 289
  have b80:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b79 v8489 405
  have v8490:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b80
  have b81:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000:=q7_clause_resolve_shift v6823 v8381 76
  have b82:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6822 b81 12
  have v8493:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b82
  have b83:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800:=q7_clause_resolve_shift v6718 v8368 69
  have b84:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6717 b83 5
  have v8497:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b84
  have b85:Sat 0x200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6722 v8455 375
  have b86:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b85 v8497 285
  have v8498:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b86
  have b87:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000028000000:=q7_clause_resolve_shift v6838 v6131 77
  have b88:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v6837 b87 13
  have b89:Sat 0x2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v6852 b88 14
  have b90:Sat 0x2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6853 b89 78
  have v8499:Sat 0x2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b90
  have b91:Sat 0x2000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6740 v8460 383
  have b92:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b91 v8498 382
  have v8501:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b92
  have b93:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000220000000:=q7_clause_resolve_shift v6853 v6140 78
  have b94:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000:=q7_clause_resolve_shift v6852 b93 14
  have b95:Sat 0x22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000:=q7_clause_resolve_shift v6882 b94 16
  have b96:Sat 0x22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6883 b95 80
  have v8512:Sat 0x22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b96
  have b97:Sat 0x40000000800000000000000000000000000000088000000:=q7_clause_resolve_shift v5969 v596 29
  have b98:Sat 0x2800000000000000000000000000000088000000:=q7_clause_resolve_shift b97 v3562 93
  have v8513:Sat 0x2800000000000000000000000000000088000000:=b98
  have b99:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000:=q7_clause_resolve_shift v6943 v8383 84
  have b100:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6942 b99 20
  have v8514:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b100
  have b101:Sat 0x28000000000000000000000000000000480000000000:=q7_clause_resolve_shift v5966 v3927 87
  have b102:Sat 0x8000000000000000000000000000000580000000000:=q7_clause_resolve_shift v5965 b101 86
  have b103:Sat 0x8000000000000000000000000000800180000000000:=q7_clause_resolve_shift b102 v968 23
  have b104:Sat 0x8000000000000000000000000000800080000000000:=q7_clause_resolve_shift b103 v958 22
  have v8515:Sat 0x8000000000000000000000000000800080000000000:=b104
  have b105:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000:=q7_clause_resolve_shift v6958 v8515 85
  have b106:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000:=q7_clause_resolve_shift v6957 b105 21
  have v8516:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000:=b106
  have b107:Sat 0x4000000000000000800000000000000000000000000080008000000000:=q7_clause_resolve_shift v5976 v886 51
  have b108:Sat 0x4000000000004000800000000000000000000000000000008000000000:=q7_clause_resolve_shift v5968 b107 27
  have b109:Sat 0x4080800000000000000000000000000000008000000000:=q7_clause_resolve_shift b108 v3859 115
  have b110:Sat 0x80800000000000000000000000000000008000000000:=q7_clause_resolve_shift b109 v3856 91
  have v8519:Sat 0x80800000000000000000000000000000008000000000:=b110
  have b111:Sat 0x8000800000000000000040000000000000008000000000:=q7_clause_resolve_shift v5976 v3862 115
  have b112:Sat 0x800000000000000040000000000040008000000000:=q7_clause_resolve_shift v5968 b111 91
  have b113:Sat 0x800000000000000000000000000040808000000000:=q7_clause_resolve_shift b112 v883 51
  have b114:Sat 0x800000000000000000000000000000808000000000:=q7_clause_resolve_shift b113 v880 27
  have v8520:Sat 0x800000000000000000000000000000808000000000:=b114
  have b115:Sat 0x40800000000000000000000000000000008000000000:=q7_clause_resolve_shift v5966 v8520 23
  have b116:Sat 0x800000000000000000000000000000008000000000:=q7_clause_resolve_shift b115 v8519 87
  have v8521:Sat 0x800000000000000000000000000000008000000000:=b116
  have b117:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000:=q7_clause_resolve_shift v6928 v8521 83
  have b118:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6927 b117 19
  have v8522:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b118
  have b119:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000:=q7_clause_resolve_shift v6898 v8373 81
  have b120:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6897 b119 17
  have v8524:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b120
  have b121:Sat 0x400000000000000080000000000000000000000080000000800000:=q7_clause_resolve_shift v5973 v513 43
  have b122:Sat 0x400000004000000080000000000000000000000000000000800000:=q7_clause_resolve_shift v5968 b121 27
  have b123:Sat 0x4000008080000000000000000000000000000000800000:=q7_clause_resolve_shift b122 v3485 107
  have b124:Sat 0x8080000000000000000000000000000000800000:=q7_clause_resolve_shift b123 v3484 91
  have v8527:Sat 0x8080000000000000000000000000000000800000:=b124
  have b125:Sat 0x100000000000000020000000000000000000000020000000200000:=q7_clause_resolve_shift v5972 v461 42
  have b126:Sat 0x100000001000000020000000000000000000000000000000200000:=q7_clause_resolve_shift v5967 b125 26
  have b127:Sat 0x1000002020000000000000000000000000000000200000:=q7_clause_resolve_shift b126 v3433 106
  have b128:Sat 0x2020000000000000000000000000000000200000:=q7_clause_resolve_shift b127 v3432 90
  have v8530:Sat 0x2020000000000000000000000000000000200000:=b128
  have b129:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000200000:=q7_clause_resolve_shift v6793 v8530 74
  have b130:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v6792 b129 10
  have v8531:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=b130
  have b131:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000002000000000:=q7_clause_resolve_shift v6913 v3804 82
  have b132:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6912 b131 18
  have v8641:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000000000000:=b132
  have b133:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000:=q7_clause_resolve_shift v7138 v8374 97
  have b134:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7137 b133 33
  have v8642:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b134
  have b135:Sat 0x4080000000000000000000000000008000800000000000000000:=q7_clause_resolve_shift v5971 v1624 39
  have b136:Sat 0x404080000000000000000000000000000000800000000000000000:=q7_clause_resolve_shift v5973 b135 43
  have b137:Sat 0x8000400080000000000000000000000000000000800000000000000000:=q7_clause_resolve_shift b136 v4602 103
  have b138:Sat 0x8000000080000000000000000000000000000000800000000000000000:=q7_clause_resolve_shift b137 v4605 107
  have v8643:Sat 0x8000000080000000000000000000000000000000800000000000000000:=b138
  have b139:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000:=q7_clause_resolve_shift v7168 v8643 99
  have b140:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7167 b139 35
  have v8644:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000:=b140
  have b141:Sat 0x200020000000000000000000000010000000200000000000000000:=q7_clause_resolve_shift v5975 v4553 114
  have b142:Sat 0x200020000000000000000000000000000020200000000000000000:=q7_clause_resolve_shift b141 v1574 50
  have v8784:Sat 0x200020000000000000000000000000000020200000000000000000:=b142
  have b143:Sat 0x800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6737 v8498 382
  have v8895:Sat 0x800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b143
  have b144:Sat 0x8000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6754 v8501 390
  have v8897:Sat 0x8000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b144
  have b145:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6767 v8484 288
  have v8901:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b145
  have b146:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6769 v8484 288
  have v8902:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b146
  have b147:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6782 v8482 289
  have v8905:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b147
  have b148:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6784 v8482 289
  have v8906:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b148
  have b149:Sat 0x800000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6801 v8490 412
  have v8907:Sat 0x800000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b149
  have b150:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6827 v8493 292
  have v8913:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b150
  have b151:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6829 v8493 292
  have v8914:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b151
  have b152:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6831 v8493 292
  have v8915:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b152
  have b153:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6902 v8524 297
  have v8921:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b153
  have b154:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6904 v8524 297
  have v8922:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b154
  have b155:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6906 v8524 297
  have v8923:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b155
  have b156:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6932 v8522 299
  have v8928:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b156
  have b157:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6934 v8522 299
  have v8929:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b157
  have b158:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6936 v8522 299
  have v8930:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b158
  have b159:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6947 v8514 300
  have v8935:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b159
  have b160:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6949 v8514 300
  have v8936:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b160
  have b161:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6951 v8514 300
  have v8937:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b161
  have b162:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7146 v8642 313
  have v8944:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b162
  have b163:Sat 0x400000000000000000000000000000058a0040004000000:=q7_clause_resolve_shift v1359 v1133 25
  have b164:Sat 0x400000000000000000000000000000048a0040024000000:=q7_clause_resolve_shift b163 v1367 30
  have v9517:Sat 0x400000000000000000000000000000048a0040024000000:=b164
  have b165:Sat 0x4800000000000000000000000800000008000000000000000000:=q7_clause_resolve_shift v5971 v1714 39
  have b166:Sat 0x8000800000000000000000000000800000008000000000000000000:=q7_clause_resolve_shift b165 v4688 103
  have v9597:Sat 0x8000800000000000000000000000800000008000000000000000000:=b166
  have b167:Sat 0x2000000020000000000000001000000000000000200000:=q7_clause_resolve_shift v5972 v3437 106
  have b168:Sat 0x2000000020000000000000000000000000000020200000:=q7_clause_resolve_shift b167 v457 42
  have v9623:Sat 0x2000000020000000000000000000000000000020200000:=b168
  have b169:Sat 0x8000000080000000000000004000000000000000800000:=q7_clause_resolve_shift v5973 v3489 107
  have b170:Sat 0x8000000080000000000000000000000000000080800000:=q7_clause_resolve_shift b169 v509 43
  have v9672:Sat 0x8000000080000000000000000000000000000080800000:=b170
  have b171:Sat 0x80000000000000000000000040000080800000:=q7_clause_resolve_shift v5968 v9672 91
  have b172:Sat 0x80000000000000000000000000000080800000:=q7_clause_resolve_shift b171 v508 27
  have v9674:Sat 0x80000000000000000000000000000080800000:=b172
  have b173:Sat 0x20200000000000000010000000000000002000000000:=q7_clause_resolve_shift v5975 v3807 114
  have b174:Sat 0x20200000000000000000000000000020002000000000:=q7_clause_resolve_shift b173 v834 50
  have v9675:Sat 0x20200000000000000000000000000020002000000000:=b174
  have b175:Sat 0x8000000000004080800000004040000000000000000000000000000000000:=q7_clause_resolve_shift v8362 v4135 81
  have b176:Sat 0x8000000000004080800000000040000000000000000000000000000000000:=q7_clause_resolve_shift b175 v4137 73
  have v10010:Sat 0x8000000000004080800000000040000000000000000000000000000000000:=b176
  have b177:Sat 0x80000000000000000000000000000040800000:=q7_clause_resolve_shift v5964 v8527 79
  have b178:Sat 0x80000000000000000000000000000000800000:=q7_clause_resolve_shift b177 v9674 15
  have v10602:Sat 0x80000000000000000000000000000000800000:=b178
  have b179:Sat 0x80000000800000000000000040000000000000008000:=q7_clause_resolve_shift v5971 v3301 103
  have b180:Sat 0x80000000800000000000000000000000000080008000:=q7_clause_resolve_shift b179 v324 39
  have v11689:Sat 0x80000000800000000000000000000000000080008000:=b180
  have b181:Sat 0x40000000000000004000000000000001004040004000000:=q7_clause_resolve_shift v5969 v1355 29
  have v11858:Sat 0x40000000000000004000000000000001004040004000000:=b181
  have b182:Sat 0x40008000800000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift v5977 v9597 53
  have b183:Sat 0x8000800000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift b182 v4699 117
  have v12071:Sat 0x8000800000000000000000000000000000008000000000000000000:=b183
  have b184:Sat 0x40000000800000000000000000000000000080008000:=q7_clause_resolve_shift v5966 v323 23
  have b185:Sat 0x800000000000000000000000000080008000:=q7_clause_resolve_shift b184 v11689 87
  have v12132:Sat 0x800000000000000000000000000080008000:=b185
  have b186:Sat 0x804000000000000000000000000000008800000000000000000000000000:=q7_clause_resolve_shift v5976 v2543 51
  have b187:Sat 0x800000008000000000000000000000008800000000000000000000000000:=q7_clause_resolve_shift b186 v5530 115
  have v12420:Sat 0x800000008000000000000000000000008800000000000000000000000000:=b187
  have b188:Sat 0x880000000000000000000000000000008000400000000000:=q7_clause_resolve_shift v5966 v4408 87
  have b189:Sat 0x880000000000000000000000000000008000000080000000:=q7_clause_resolve_shift b188 v1443 23
  have v12536:Sat 0x880000000000000000000000000000008000000080000000:=b189
  have b190:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000000000:=q7_clause_resolve_shift v7063 v1273 92
  have b191:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000:=q7_clause_resolve_shift v7062 b190 28
  have v12640:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000:=b191
  have b192:Sat 0x400980400008000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5445 v6606 101
  have b193:Sat 0x400180400008000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5448 b192 119
  have b194:Sat 0x400100400008000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b193 117
  have v13165:Sat 0x400100400008000000004000000000000000400000000000000000000000000:=b194
  have b195:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000:=q7_clause_resolve_shift v6808 v10602 75
  have b196:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6807 b195 11
  have v13551:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b196
  have b197:Sat 0x4000000080000000000000000000000000000080800000000000000000:=q7_clause_resolve_shift v5976 v1626 51
  have b198:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000080800000000000000000:=q7_clause_resolve_shift b197 v8644 115
  have b199:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000080000000000000000000:=q7_clause_resolve_shift v7167 b198 35
  have b200:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000:=q7_clause_resolve_shift v7168 b199 99
  have v13628:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000:=b200
  have b201:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000080008000000000000000000000:=q7_clause_resolve_shift v7167 v1629 35
  have b202:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000080000000000000000000000000008000000000000000000000:=q7_clause_resolve_shift v5976 b201 51
  have b203:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000008000000000000000000000:=q7_clause_resolve_shift b202 v8644 115
  have b204:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000:=q7_clause_resolve_shift v7168 b203 99
  have v13629:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000:=b204
  have b205:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000000000000000000000000000000800000000000000000:=q7_clause_resolve_shift v7168 v4600 99
  have b206:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7167 b205 35
  have b207:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000040000000000000000000:=q7_clause_resolve_shift v5971 b206 103
  have b208:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b207 v13628 39
  have b209:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000:=q7_clause_resolve_shift v5973 b208 107
  have b210:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b209 v13629 43
  have v13634:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b210
  have b211:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020000000000000000000000000000000080000000000:=q7_clause_resolve_shift v6958 v3934 85
  have b212:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000400080000000000:=q7_clause_resolve_shift v5969 b211 93
  have b213:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000080000000000:=q7_clause_resolve_shift b212 v8516 29
  have b214:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6957 b213 21
  have v13635:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=b214
  have b215:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000080000000000000000000000000000000000080000000000:=q7_clause_resolve_shift v6958 v3956 85
  have b216:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400080000000000:=q7_clause_resolve_shift v5969 b215 93
  have b217:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000080000000000:=q7_clause_resolve_shift b216 v8516 29
  have b218:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6957 b217 21
  have v13637:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000:=b218
  have b219:Sat 0x40000000000000008000000000000000000000000000000280000000000:=q7_clause_resolve_shift v5977 v961 53
  have b220:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000280000000000:=q7_clause_resolve_shift b219 v13637 117
  have b221:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000:=q7_clause_resolve_shift v6958 b220 85
  have b222:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000080000000000:=q7_clause_resolve_shift v5965 b221 22
  have b223:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000:=q7_clause_resolve_shift b222 v13635 86
  have b224:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6957 b223 21
  have v13641:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b224
  have b225:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000020200000:=q7_clause_resolve_shift v6793 v456 74
  have b226:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000020000000200000:=q7_clause_resolve_shift v5963 b225 14
  have b227:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200000:=q7_clause_resolve_shift b226 v8531 78
  have b228:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000:=q7_clause_resolve_shift v6792 b227 10
  have v13647:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000:=b228
  have b229:Sat 0x2000001020000000000000000000000000000000200000:=q7_clause_resolve_shift v5963 v9623 14
  have b230:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000020000000000000000000000000000000200000:=q7_clause_resolve_shift b229 v8531 78
  have b231:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000200000:=q7_clause_resolve_shift v6793 b230 74
  have b232:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000200000:=q7_clause_resolve_shift v5967 b231 90
  have b233:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000:=q7_clause_resolve_shift b232 v13647 26
  have b234:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6792 b233 10
  have v13650:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b234
  have b235:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8907 v13650 290
  have v13651:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b235
  have b236:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6816 v13551 291
  have b237:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b236 v13651 419
  have v13652:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b237
  have b238:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8915 v13652 426
  have v13653:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b238
  have b239:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift v7198 v12071 101
  have b240:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7197 b239 37
  have v13685:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000:=b240
  have b241:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080088000000000000000000:=q7_clause_resolve_shift v7198 v1712 101
  have b242:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000088000000000000000000:=q7_clause_resolve_shift v5974 b241 45
  have b243:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000000000000000000:=q7_clause_resolve_shift b242 v13685 109
  have b244:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000:=q7_clause_resolve_shift v7197 b243 37
  have v13686:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000:=b244
  have b245:Sat 0x4000800000000000000000000000000000028000000000000000000:=q7_clause_resolve_shift v5974 v1702 45
  have b246:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000028000000000000000000:=q7_clause_resolve_shift b245 v13685 109
  have b247:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000:=q7_clause_resolve_shift v7198 b246 101
  have b248:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000:=q7_clause_resolve_shift v7197 b247 37
  have v13687:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000:=b248
  have b249:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift v7198 v4671 101
  have b250:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000048000000000000000000:=q7_clause_resolve_shift v5971 b249 103
  have b251:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift b250 v13686 39
  have b252:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000:=q7_clause_resolve_shift v5970 b251 102
  have b253:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000:=q7_clause_resolve_shift b252 v13687 38
  have b254:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7197 b253 37
  have v13693:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b254
  have b255:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000:=q7_clause_resolve_shift v7183 v8384 100
  have b256:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7182 b255 36
  have v13694:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b256
  have b257:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000:=q7_clause_resolve_shift v7123 v8390 96
  have b258:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7122 b257 32
  have v13695:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b258
  have b259:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000:=q7_clause_resolve_shift v6748 v12132 71
  have b260:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000:=q7_clause_resolve_shift v6747 b259 7
  have v13701:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000:=b260
  have b261:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000008000000000000000000000000000000000008000:=q7_clause_resolve_shift v6748 v3300 71
  have b262:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000008000000000000000000000000000000000000000:=q7_clause_resolve_shift v6747 b261 7
  have b263:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000040000000:=q7_clause_resolve_shift v5964 b262 79
  have b264:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b263 v13701 15
  have v13706:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000:=b264
  have b265:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000800000000000000000000000000000000000:=q7_clause_resolve_shift v6747 v3299 7
  have b266:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000000000000000000000000:=q7_clause_resolve_shift v6748 b265 71
  have b267:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000040000000:=q7_clause_resolve_shift v5964 b266 79
  have b268:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=q7_clause_resolve_shift b267 v13701 15
  have v13707:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=b268
  have b269:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000080000000800000000000:=q7_clause_resolve_shift v6747 v325 7
  have b270:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000800000000000:=q7_clause_resolve_shift v6748 b269 71
  have b271:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000080000000000000000000:=q7_clause_resolve_shift v5966 b270 23
  have b272:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000:=q7_clause_resolve_shift b271 v13707 87
  have b273:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5971 b272 39
  have b274:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b273 v13706 103
  have v13709:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b274
  have b275:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8897 v13709 287
  have v13710:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b275
  have b276:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8902 v13710 397
  have v13711:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b276
  have b277:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8906 v13711 404
  have v13712:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b277
  have b278:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6799 v13650 290
  have b279:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b278 v13712 411
  have v13713:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b279
  have b280:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6814 v13551 291
  have b281:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b280 v13713 418
  have v13714:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b281
  have b282:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8914 v13714 425
  have v13715:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b282
  have b283:Sat 0x20001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6847 v13653 433
  have b284:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b283 v13715 432
  have v13716:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b284
  have b285:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6844 v13715 432
  have b286:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b285 v8499 293
  have b287:Sat 0x80018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6861 b286 294
  have b288:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6862 b287 439
  have b289:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b288 v13716 440
  have v13718:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b289
  have b290:Sat 0x200000000000000000000000000020102000000000:=q7_clause_resolve_shift v5965 v9675 86
  have b291:Sat 0x200000000000000000000000000020002000000000:=q7_clause_resolve_shift b290 v828 22
  have v13900:Sat 0x200000000000000000000000000020002000000000:=b291
  have b292:Sat 0x880000000000000000000000000000008000000040000000:=q7_clause_resolve_shift v5964 v4410 79
  have b293:Sat 0x880000000000000000000000000000008000000000000000:=q7_clause_resolve_shift b292 v12536 15
  have v14041:Sat 0x880000000000000000000000000000008000000000000000:=b293
  have b294:Sat 0x808000000000000000000000000000008000000040000000:=q7_clause_resolve_shift v5964 v4416 79
  have b295:Sat 0x800000000000000000000000000000008040000040000000:=q7_clause_resolve_shift v5968 b294 91
  have b296:Sat 0x800000000000000000000000000000008840000000000000:=q7_clause_resolve_shift b295 v1434 15
  have b297:Sat 0x800000000000000000000000000000008800000000000000:=q7_clause_resolve_shift b296 v1429 27
  have v14042:Sat 0x800000000000000000000000000000008800000000000000:=b297
  have b298:Sat 0x840000000000000000000000000000008000000000000000:=q7_clause_resolve_shift v5969 v14042 29
  have b299:Sat 0x800000000000000000000000000000008000000000000000:=q7_clause_resolve_shift b298 v14041 93
  have v14043:Sat 0x800000000000000000000000000000008000000000000000:=b299
  have b300:Sat 0x2a0000001000000000001010000:=q7_clause_resolve_shift v8363 v2386 20
  have b301:Sat 0x2a0000000000000000001010000:=q7_clause_resolve_shift b300 v2385 36
  have v14289:Sat 0x2a0000000000000000001010000:=b301
  have b302:Sat 0x800000000000000000000000000000008800000040000000000000000000:=q7_clause_resolve_shift v5971 v12420 103
  have b303:Sat 0x800000000000000000000000000000008800000000000000000000000000:=q7_clause_resolve_shift b302 v2548 39
  have v14474:Sat 0x800000000000000000000000000000008800000000000000000000000000:=b303
  have b304:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7107 v14043 31
  have b305:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7108 b304 95
  have v14579:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b305
  have b306:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000200000000000000:=q7_clause_resolve_shift v7063 v4249 92
  have b307:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7062 b306 28
  have v14782:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000:=b307
  have b308:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7206 v13693 317
  have v15023:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b308
  have b309:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7191 v13694 316
  have v15024:Sat 0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b309
  have b310:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7176 v13634 315
  have v15025:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b310
  have b311:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7131 v13695 312
  have v15026:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b311
  have b312:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7116 v14579 311
  have v15027:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b312
  have b313:Sat 0x8000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6845 v13715 432
  have v15028:Sat 0x8000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b313
  have b314:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6812 v13551 291
  have v15029:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b314
  have b315:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6797 v13650 290
  have v15030:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b315
  have b316:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6964 v13641 301
  have v15031:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b316
  have b317:Sat 0x200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6877 v13718 447
  have v15032:Sat 0x200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b317
  have b318:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6966 v13641 301
  have v15040:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b318
  have b319:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6876 v13718 447
  have v15052:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b319
  have b320:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6752 v13709 287
  have v15053:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b320
  have b321:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6962 v13641 301
  have v15059:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b321
  have b322:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6844 v13715 432
  have v15102:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b322
  have b323:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000002000000000000:=q7_clause_resolve_shift v7003 v4063 88
  have b324:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7002 b323 24
  have v15446:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000:=b324
  have b325:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000:=q7_clause_resolve_shift v6838 v577 77
  have b326:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v6837 b325 13
  have b327:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v15102 b326 293
  have b328:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v6859 b327 439
  have b329:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000a0000000:=q7_clause_resolve_shift b328 v6853 294
  have b330:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000080000000:=q7_clause_resolve_shift v5963 b329 14
  have b331:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000080000000:=q7_clause_resolve_shift v15032 b330 446
  have b332:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=q7_clause_resolve_shift v6867 b331 15
  have b333:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=q7_clause_resolve_shift v15052 b332 295
  have v15699:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=b333
  have b334:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000:=q7_clause_resolve_shift v6838 v577 77
  have b335:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v6837 b334 13
  have v15700:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=b335
  have b336:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020002000:=q7_clause_resolve_shift v6733 v6067 70
  have b337:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v6732 b336 6
  have b338:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v8895 b337 286
  have b339:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v15053 b338 389
  have b340:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v8901 b339 396
  have b341:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v8905 b340 403
  have b342:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v15030 b341 410
  have b343:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v15029 b342 417
  have b344:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v8913 b343 424
  have b345:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v6842 b344 431
  have b346:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift v6860 b345 438
  have b347:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000:=q7_clause_resolve_shift b346 v15102 439
  have b348:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000a0000000:=q7_clause_resolve_shift b347 v15700 293
  have b349:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000a0000000:=q7_clause_resolve_shift v15032 b348 446
  have b350:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v15699 b349 78
  have b351:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v6867 b350 15
  have b352:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v15052 b351 295
  have v15701:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=b352
  have b353:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000088000000:=q7_clause_resolve_shift v6838 v6134 77
  have b354:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000:=q7_clause_resolve_shift v6837 b353 13
  have b355:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000:=q7_clause_resolve_shift v15102 b354 293
  have b356:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000:=q7_clause_resolve_shift v6859 b355 439
  have b357:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000090000000:=q7_clause_resolve_shift b356 v6852 294
  have b358:Sat 0x200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000:=q7_clause_resolve_shift b357 v15701 14
  have b359:Sat 0x200020000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000:=q7_clause_resolve_shift v6867 b358 15
  have b360:Sat 0x200020000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6868 b359 79
  have b361:Sat 0x200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15052 b360 295
  have b362:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15032 b361 446
  have v15702:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b362
  have b363:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000088000000:=q7_clause_resolve_shift v6838 v8513 77
  have b364:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000:=q7_clause_resolve_shift v6837 b363 13
  have b365:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000:=q7_clause_resolve_shift v15102 b364 293
  have b366:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000:=q7_clause_resolve_shift v6859 b365 439
  have b367:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000:=q7_clause_resolve_shift v6874 b366 446
  have b368:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000080000000:=q7_clause_resolve_shift b367 v6868 295
  have b369:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000:=q7_clause_resolve_shift v5964 b368 15
  have b370:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000200000000:=q7_clause_resolve_shift b369 v3689 79
  have b371:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000200000000:=q7_clause_resolve_shift v6892 b370 453
  have b372:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000200000000:=q7_clause_resolve_shift v6883 b371 80
  have b373:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v6882 b372 16
  have b374:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift b373 v8512 294
  have b375:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v6891 b374 296
  have b376:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift b375 v15702 454
  have v15703:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=b376
  have b377:Sat 0x4000000000000000800000000000000000000000000000028000000:=q7_clause_resolve_shift v5974 v587 45
  have b378:Sat 0x8800000000000000000000000000000028000000:=q7_clause_resolve_shift b377 v3573 109
  have b379:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000028000000:=q7_clause_resolve_shift v6838 b378 77
  have b380:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=q7_clause_resolve_shift v6837 b379 13
  have b381:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=q7_clause_resolve_shift v15102 b380 293
  have b382:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=q7_clause_resolve_shift v6859 b381 439
  have b383:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=q7_clause_resolve_shift v6874 b382 446
  have b384:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000060000000:=q7_clause_resolve_shift b383 v6867 295
  have b385:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000:=q7_clause_resolve_shift v5964 b384 79
  have b386:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000220000000:=q7_clause_resolve_shift b385 v713 15
  have b387:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000000000000000000000000000000200000000:=q7_clause_resolve_shift v5963 b386 14
  have b388:Sat 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000:=q7_clause_resolve_shift b387 v15703 78
  have b389:Sat 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000:=q7_clause_resolve_shift b388 v8512 294
  have b390:Sat 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000:=q7_clause_resolve_shift v6882 b389 16
  have b391:Sat 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6883 b390 80
  have b392:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6892 b391 453
  have b393:Sat 0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6891 b392 296
  have b394:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b393 v15702 454
  have v15704:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b394
  have b395:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8923 v15704 461
  have v15705:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b395
  have b396:Sat 0x4000000000000000800000000000000000000000000000028000000:=q7_clause_resolve_shift v5974 v587 45
  have b397:Sat 0x8800000000000000000000000000000028000000:=q7_clause_resolve_shift b396 v3573 109
  have b398:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000028000000:=q7_clause_resolve_shift v6838 b397 77
  have b399:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=q7_clause_resolve_shift v6837 b398 13
  have v15710:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000:=b399
  have b400:Sat 0x4000000000000000800000000000000000000000000000028000000:=q7_clause_resolve_shift v5974 v587 45
  have b401:Sat 0x8800000000000000000000000000000028000000:=q7_clause_resolve_shift b400 v3573 109
  have v15711:Sat 0x8800000000000000000000000000000028000000:=b401
  have b402:Sat 0x2000000000000000200000000000000000000000100000002000:=q7_clause_resolve_shift v5965 v3249 86
  have b403:Sat 0x200000000000000010000000100000002000:=q7_clause_resolve_shift v5970 b402 102
  have b404:Sat 0x200000000000000010000000000020002000:=q7_clause_resolve_shift b403 v271 22
  have b405:Sat 0x200000000000000000000000000020002000:=q7_clause_resolve_shift b404 v272 38
  have v15712:Sat 0x200000000000000000000000000020002000:=b405
  have b406:Sat 0x40000000000000004000000000000005000040004000000:=q7_clause_resolve_shift v5969 v1356 29
  have v15816:Sat 0x40000000000000004000000000000005000040004000000:=b406
  have b407:Sat 0x40000000000000004000000000000005004000004000000:=q7_clause_resolve_shift v5969 v1357 29
  have v15818:Sat 0x40000000000000004000000000000005004000004000000:=b407
  have b408:Sat 0x410000400040000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v5978 v5629 121
  have v15824:Sat 0x410000400040000000400000000000000040000000000000000000000000000:=b408
  have b409:Sat 0x450000400040000000000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v5978 v5633 121
  have v15826:Sat 0x450000400040000000000000000000000040000000000000000000000000000:=b409
  have b410:Sat 0x10100400000010000000100000000000000010000000000000000000000000:=q7_clause_resolve_shift v5975 v5311 114
  have v15827:Sat 0x10100400000010000000100000000000000010000000000000000000000000:=b410
  have b411:Sat 0x400400400000400000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 v5444 117
  have v15833:Sat 0x400400400000400000004000000000000000400000000000000000000000000:=b411
  have b412:Sat 0x400100400000400000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 v5445 117
  have v15842:Sat 0x400100400000400000004000000000000000400000000000000000000000000:=b412
  have b413:Sat 0x400500400000000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 v5448 117
  have v15843:Sat 0x400500400000000000004000000000000000400000000000000000000000000:=b413
  have b414:Sat 0x10110400000010000000000000000000000010000000000000000000000000:=q7_clause_resolve_shift v5975 v5315 114
  have v15848:Sat 0x10110400000010000000000000000000000010000000000000000000000000:=b414
  have b415:Sat 0x400500400000400000000000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 v5449 117
  have v15849:Sat 0x400500400000400000000000000000000000400000000000000000000000000:=b415
  have b416:Sat 0x10000000000000001000000000001001040000001000:=q7_clause_resolve_shift v5965 v1036 22
  have v15889:Sat 0x10000000000000001000000000001001040000001000:=b416
  have b417:Sat 0x10000000000000000000000000001001041000001000:=q7_clause_resolve_shift v5965 v1039 22
  have v15890:Sat 0x10000000000000000000000000001001041000001000:=b417
  have b418:Sat 0x4000000000000000000000000000404100000000400000004000000000:=q7_clause_resolve_shift v5976 v2377 51
  have v15898:Sat 0x4000000000000000000000000000404100000000400000004000000000:=b418
  have b419:Sat 0x400040458000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v4519 v8374 33
  have v15993:Sat 0x400040458000000000000000000000000000000000000000000000000:=b419
  have b420:Sat 0x400000000000000000000000000000040a0040024000000:=q7_clause_resolve_shift v5969 v9517 29
  have v16062:Sat 0x400000000000000000000000000000040a0040024000000:=b420
  have b421:Sat 0x1000200000000000000000000000000000002000:=q7_clause_resolve_shift v5963 v15712 14
  have b422:Sat 0x20000000200000000000000000000000000000002000:=q7_clause_resolve_shift b421 v3247 78
  have v16464:Sat 0x20000000200000000000000000000000000000002000:=b422
  have b423:Sat 0x1000200000000000000000000000000000002000000000:=q7_clause_resolve_shift v5967 v13900 26
  have b424:Sat 0x2000000000000000200000000000000000000000000000002000000000:=q7_clause_resolve_shift b423 v3810 90
  have v16465:Sat 0x2000000000000000200000000000000000000000000000002000000000:=b424
  have b425:Sat 0x2000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15053 v8895 389
  have v16466:Sat 0x2000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b425
  have b426:Sat 0x8000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8901 v16466 396
  have v16467:Sat 0x8000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b426
  have b427:Sat 0x20000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8905 v16467 403
  have v16468:Sat 0x20000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b427
  have b428:Sat 0x80000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15030 v16468 410
  have v16469:Sat 0x80000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b428
  have b429:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15029 v16469 417
  have v16470:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b429
  have b430:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8913 v16470 424
  have v16471:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b430
  have b431:Sat 0x200000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8921 v6887 459
  have v16472:Sat 0x200000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b431
  have b432:Sat 0x800000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6917 v16472 466
  have v16473:Sat 0x800000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b432
  have b433:Sat 0x2000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6919 v8922 467
  have v16474:Sat 0x2000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b433
  have b434:Sat 0x2000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8928 v16473 473
  have v16475:Sat 0x2000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b434
  have b435:Sat 0x8000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8929 v16474 474
  have v16476:Sat 0x8000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b435
  have b436:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8930 v6921 475
  have b437:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b436 v15705 468
  have v16477:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b437
  have b438:Sat 0x8000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8935 v16475 480
  have v16478:Sat 0x8000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b438
  have b439:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8936 v16476 481
  have v16479:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b439
  have b440:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8937 v16477 482
  have v16480:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b440
  have b441:Sat 0x20000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15059 v16478 487
  have v16481:Sat 0x20000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b441
  have b442:Sat 0x80000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15031 v16479 488
  have v16482:Sat 0x80000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b442
  have b443:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15040 v16480 489
  have v16483:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b443
  have b444:Sat 0x80000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15026 v15027 566
  have v16487:Sat 0x80000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b444
  have b445:Sat 0x200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v8944 v16487 573
  have v16492:Sat 0x200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b445
  have b446:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15024 v15025 594
  have v16498:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b446
  have b447:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15023 v16498 601
  have v16503:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b447
  have b448:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000:=q7_clause_resolve_shift v16471 v6732 286
  have v16530:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000:=b448
  have b449:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000:=q7_clause_resolve_shift v16471 v6733 286
  have v16531:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000:=b449
  have b450:Sat 0x20004000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6860 v6842 438
  have v16532:Sat 0x20004000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b450
  have b451:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6857 v6842 438
  have v16533:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b451
  have b452:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6875 v16533 445
  have v16534:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b452
  have b453:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6872 v16533 445
  have v16535:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b453
  have b454:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6890 v16535 452
  have v16536:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b454
  have b455:Sat 0x20000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16481 v16535 452
  have v16537:Sat 0x20000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b455
  have b456:Sat 0x80000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16482 v6889 460
  have v16538:Sat 0x80000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b456
  have b457:Sat 0x80000000000000000000040000000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16482 v16536 460
  have v16539:Sat 0x80000000000000000000040000000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b457
  have b458:Sat 0x200040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6980 v16537 494
  have v16540:Sat 0x200040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b458
  have b459:Sat 0x80000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6977 v16537 494
  have v16541:Sat 0x80000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b459
  have b460:Sat 0x800100000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6995 v16541 501
  have v16542:Sat 0x800100000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b460
  have b461:Sat 0x200000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6992 v16541 501
  have v16543:Sat 0x200000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b461
  have b462:Sat 0x2000400000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7010 v16543 508
  have v16544:Sat 0x2000400000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b462
  have b463:Sat 0x200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16492 v7101 559
  have v16560:Sat 0x200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b463
  have b464:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16503 v7161 587
  have v16570:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b464
  have b465:Sat 0x800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6982 v16483 496
  have v16634:Sat 0x800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b465
  have b466:Sat 0x20000000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16532 v15028 439
  have v16647:Sat 0x20000000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b466
  have b467:Sat 0x80000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16538 v6874 453
  have v16650:Sat 0x80000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b467
  have b468:Sat 0x80000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16538 v16534 453
  have v16651:Sat 0x80000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b468
  have b469:Sat 0x80000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16539 v6874 453
  have v16652:Sat 0x80000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b469
  have b470:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16651 v16647 446
  have v16702:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b470
  have b471:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16652 v16647 446
  have v16703:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b471
  have b472:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16650 v16647 446
  have v16704:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b472
  have b473:Sat 0x200000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16540 v16702 495
  have v16911:Sat 0x200000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b473
  have b474:Sat 0x800000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16542 v16911 502
  have v16919:Sat 0x800000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b474
  have b475:Sat 0x2000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16544 v16919 509
  have v16925:Sat 0x2000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000050115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b475
  have b476:Sat 0x800000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6994 v6979 502
  have v16996:Sat 0x800000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b476
  have b477:Sat 0x800000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6994 v16911 502
  have v16997:Sat 0x800000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b477
  have b478:Sat 0x2000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6997 v6979 502
  have v16998:Sat 0x2000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b478
  have b479:Sat 0x2000400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6997 v16911 502
  have v16999:Sat 0x2000400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b479
  have b480:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7024 v7009 516
  have v17002:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b480
  have b481:Sat 0x8000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000450115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7024 v16925 516
  have v17003:Sat 0x8000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000450115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b481
  have b482:Sat 0x200040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7057 v7039 530
  have v17004:Sat 0x200040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b482
  have b483:Sat 0x80000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7054 v7039 530
  have v17006:Sat 0x80000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b483
  have b484:Sat 0x200020000000000000000000000000000010200000000000000000:=q7_clause_resolve_shift v5970 v4548 102
  have b485:Sat 0x200020000000000000000000000000000000200000000000000000:=q7_clause_resolve_shift b484 v8784 38
  have v17122:Sat 0x200020000000000000000000000000000000200000000000000000:=b485
  have b486:Sat 0x418082000040000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v15824 v5228 113
  have b487:Sat 0x408082000240000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift b486 v5644 122
  have b488:Sat 0x400082000240000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v5978 b487 121
  have v17224:Sat 0x400082000240000000400000000000000040000000000000000000000000000:=b488
  have b489:Sat 0x400082400008000000024000000000000000400000000000000000000000000:=q7_clause_resolve_shift v13165 v5458 118
  have b490:Sat 0x400082400008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift b489 v3933 85
  have b491:Sat 0x400002400008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b490 117
  have v17244:Sat 0x400002400008000080020000000000000000400000000000000000000000000:=b491
  have b492:Sat 0x4000000000000001884840004000000:=q7_clause_resolve_shift v1360 v1426 31
  have b493:Sat 0x4000800000000001884800004000000:=q7_clause_resolve_shift b492 v967 21
  have b494:Sat 0x4000800080000001884800020000000:=q7_clause_resolve_shift b493 v585 13
  have b495:Sat 0x40008000800000008a4800020000000:=q7_clause_resolve_shift b494 v1367 30
  have v18770:Sat 0x40008000800000008a4800020000000:=b495
  have b496:Sat 0x10000000000000002020000000001001240000001000:=q7_clause_resolve_shift v15890 v6173 18
  have b497:Sat 0x10000000000000000020000000001001240000001000:=q7_clause_resolve_shift v15889 b496 54
  have b498:Sat 0x10000000000000000020000000001001040000001000:=q7_clause_resolve_shift v5965 b497 22
  have v19372:Sat 0x10000000000000000020000000001001040000001000:=b498
  have b499:Sat 0x100020000000000000000000000000000020200000000000000000:=q7_clause_resolve_shift v5972 v1572 42
  have b500:Sat 0x20000000000000000000000000000020200000000000000000:=q7_clause_resolve_shift b499 v17122 106
  have v19776:Sat 0x20000000000000000000000000000020200000000000000000:=b500
  have b501:Sat 0x1000000020000000000000000000000000002000200000000000000000:=q7_clause_resolve_shift v5975 v1577 50
  have b502:Sat 0x2020000000000000000000000000002000200000000000000000:=q7_clause_resolve_shift b501 v4550 114
  have v20587:Sat 0x2020000000000000000000000000002000200000000000000000:=b502
  have b503:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020200000000000000000:=q7_clause_resolve_shift v7153 v19776 98
  have b504:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000:=q7_clause_resolve_shift v7152 b503 34
  have v20762:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000:=b504
  have b505:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000200000000000000000:=q7_clause_resolve_shift v7153 v17122 98
  have b506:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7152 b505 34
  have v21092:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000:=b506
  have b507:Sat 0x80004000000000000000000000000000800000000000000080000000000000:=q7_clause_resolve_shift v5976 v2742 51
  have b508:Sat 0x88000000800000000000000000000000800000000000000080000000000000:=q7_clause_resolve_shift b507 v5704 115
  have v21107:Sat 0x88000000800000000000000000000000800000000000000080000000000000:=b508
  have b509:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000002000200000000000000000:=q7_clause_resolve_shift v7153 v20587 98
  have b510:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000002000000000000000000000:=q7_clause_resolve_shift v7152 b509 34
  have v21111:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000002000000000000000000000:=b510
  have b511:Sat 0x400242448000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v15993 v4526 98
  have b512:Sat 0x8080000242448000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b511 v5248 113
  have v21368:Sat 0x8080000242448000000000000000000000000000000000000000000000000:=b512
  have b513:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000020000000000000:=q7_clause_resolve_shift v6912 v13900 18
  have b514:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000:=q7_clause_resolve_shift v6913 b513 82
  have v21587:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000:=b514
  have b515:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00000000000:=q7_clause_resolve_shift v7003 v1087 88
  have b516:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000:=q7_clause_resolve_shift v7002 b515 24
  have v21671:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000:=b516
  have b517:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020002000:=q7_clause_resolve_shift v16531 v15712 70
  have b518:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v16530 b517 6
  have v21730:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=b518
  have b519:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000124400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16703 v8512 294
  have b520:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000104400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16704 b519 296
  have v21839:Sat 0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000104400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b520
  have b521:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000a0000000:=q7_clause_resolve_shift v6882 v713 16
  have b522:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=q7_clause_resolve_shift v6883 b521 80
  have v24073:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000:=b522
  have b523:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000:=q7_clause_resolve_shift v5970 v21111 102
  have b524:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000:=q7_clause_resolve_shift b523 v20762 38
  have b525:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5972 b524 42
  have b526:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b525 v21092 106
  have v25131:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b526
  have b527:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002000200000000000000000000000000000000000:=q7_clause_resolve_shift v16530 v3248 6
  have b528:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000010000000:=q7_clause_resolve_shift v5963 b527 78
  have b529:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000:=q7_clause_resolve_shift b528 v21730 14
  have b530:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16531 b529 70
  have v25134:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000:=b530
  have b531:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200000000000000000000000000000000000:=q7_clause_resolve_shift v16530 v16464 6
  have b532:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16531 b531 70
  have v25135:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=b532
  have b533:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200000002000:=q7_clause_resolve_shift v16531 v273 70
  have b534:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200000000000:=q7_clause_resolve_shift v16530 b533 6
  have b535:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift v5970 b534 38
  have b536:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift b535 v25134 102
  have b537:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5965 b536 22
  have b538:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b537 v25135 86
  have v25138:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b538
  have b539:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000010000000000000:=q7_clause_resolve_shift v5967 v8641 90
  have b540:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift b539 v21587 26
  have v25142:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=b540
  have b541:Sat 0x10200000000000000020000000000000002000000000:=q7_clause_resolve_shift v5965 v831 22
  have b542:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000020000000000000002000000000:=q7_clause_resolve_shift b541 v25142 86
  have b543:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002000000000:=q7_clause_resolve_shift v6913 b542 82
  have b544:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000:=q7_clause_resolve_shift v6912 b543 18
  have v25145:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000:=b544
  have b545:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002000000000:=q7_clause_resolve_shift v6913 v16465 82
  have b546:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000:=q7_clause_resolve_shift v5975 b545 114
  have b547:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000:=q7_clause_resolve_shift b546 v25145 50
  have b548:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6912 b547 18
  have v25147:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b548
  have b549:Sat 0x400482400002400000000000000000000000400000000000000000000000000:=q7_clause_resolve_shift v15849 v5457 118
  have b550:Sat 0x400402400002400000000000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b549 117
  have v25215:Sat 0x400402400002400000000000000000000000400000000000000000000000000:=b550
  have b551:Sat 0x24000000000000000000000000000000200000000000000020000000000:=q7_clause_resolve_shift v5976 v2397 51
  have b552:Sat 0x22000000000000000000000000000000200000000000000020000000000:=q7_clause_resolve_shift b551 v5363 115
  have v25267:Sat 0x22000000000000000000000000000000200000000000000020000000000:=b552
  have b553:Sat 0x8800000000000000000000000000000018000000000000:=q7_clause_resolve_shift v5967 v4113 90
  have b554:Sat 0x8800000000000000000000000000000808000000000000:=q7_clause_resolve_shift b553 v1141 26
  have v25314:Sat 0x8800000000000000000000000000000808000000000000:=b554
  have b555:Sat 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6988 v15446 87
  have b556:Sat 0x8000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000610115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17003 b555 303
  have b557:Sat 0x8000000400000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000410115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17002 b556 304
  have b558:Sat 0x8000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000410115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift b557 v16919 509
  have b559:Sat 0x8000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift b558 v25147 298
  have b560:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift b559 v25138 431
  have v25667:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=b560
  have b561:Sat 0x400000000000000040000000000000058040000a0000000:=q7_clause_resolve_shift v15818 v575 13
  have b562:Sat 0x400000000000000040000000000000018840000a0000000:=q7_clause_resolve_shift b561 v1427 31
  have b563:Sat 0x400000000000000040000000000000010840000a0000000:=q7_clause_resolve_shift v5969 b562 29
  have v25677:Sat 0x400000000000000040000000000000010840000a0000000:=b563
  have b564:Sat 0x8800000000000000000000000000000018000000:=q7_clause_resolve_shift v5963 v3553 78
  have b565:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000008000000:=q7_clause_resolve_shift b564 v15710 14
  have b566:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000008000000:=q7_clause_resolve_shift v6838 b565 77
  have b567:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000:=q7_clause_resolve_shift v6837 b566 13
  have v25828:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000:=b567
  have b568:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000:=q7_clause_resolve_shift v6882 v3689 16
  have b569:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000:=q7_clause_resolve_shift v6883 b568 80
  have v25838:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000:=b569
  have b570:Sat 0x8000000280004000000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v8362 v4865 73
  have b571:Sat 0x8000000280000000000040000040000000000000000000000000000000000:=q7_clause_resolve_shift b570 v4862 97
  have v26129:Sat 0x8000000280000000000040000040000000000000000000000000000000000:=b571
  have b572:Sat 0x88000000000000000000000000000000800000004000000080000000000000:=q7_clause_resolve_shift v5973 v21107 107
  have b573:Sat 0x88000000000000000000000000000000800000000000000080000000000000:=q7_clause_resolve_shift b572 v2743 43
  have v26482:Sat 0x88000000000000000000000000000000800000000000000080000000000000:=b573
  have b574:Sat 0x400000000000000000000000000000008a00400a4000000:=q7_clause_resolve_shift v16062 v1427 31
  have b575:Sat 0x400000000000000000000000000000000a00400a4000000:=q7_clause_resolve_shift v5969 b574 29
  have v26564:Sat 0x400000000000000000000000000000000a00400a4000000:=b575
  have b576:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v21839 v25138 431
  have b577:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b576 v25147 298
  have v26652:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b577
  have b578:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16702 v25138 431
  have b579:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b578 v25147 298
  have v26654:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b579
  have b580:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16919 v25138 431
  have b581:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b580 v25147 298
  have v26655:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b581
  have b582:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17003 v25138 431
  have b583:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b582 v25147 298
  have v26656:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b583
  have b584:Sat 0x800000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16997 v25147 298
  have b585:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b584 v25138 431
  have v26660:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b585
  have b586:Sat 0x2000400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16999 v25147 298
  have b587:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b586 v25138 431
  have v26673:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b587
  have b588:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16570 v25131 314
  have v26683:Sat 0x20000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b588
  have b589:Sat 0x800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16634 v25147 298
  have v26686:Sat 0x800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b589
  have b590:Sat 0x28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v6867 v24073 15
  have b591:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v26654 b590 296
  have b592:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v26652 b591 295
  have v27202:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000:=b592
  have b593:Sat 0x4800000000000000000000000000000808000000000000:=q7_clause_resolve_shift v5968 v1151 27
  have b594:Sat 0x800000000000000000000000000000808000000000000:=q7_clause_resolve_shift b593 v25314 91
  have v27662:Sat 0x800000000000000000000000000000808000000000000:=b594
  have b595:Sat 0x800000000000000000000000000000068000000:=q7_clause_resolve_shift v5964 v15711 79
  have b596:Sat 0x800000000000000000000000000000028000000:=q7_clause_resolve_shift b595 v577 15
  have v27755:Sat 0x800000000000000000000000000000028000000:=b596
  have b597:Sat 0x200000000000000010000000000000002000000000:=q7_clause_resolve_shift v5975 v16465 114
  have b598:Sat 0x200000000000000000000000000000202000000000:=q7_clause_resolve_shift b597 v831 50
  have v27800:Sat 0x200000000000000000000000000000202000000000:=b598
  have b599:Sat 0x22000000000000000000000000000000240000000000000000000000000:=q7_clause_resolve_shift v5976 v5363 115
  have b600:Sat 0x22000000000000000000000000000000200000002000000000000000000:=q7_clause_resolve_shift b599 v2396 51
  have v28897:Sat 0x22000000000000000000000000000000200000002000000000000000000:=b600
  have b601:Sat 0x2000200000000000000000000000000000102000000000:=q7_clause_resolve_shift v5965 v3804 86
  have b602:Sat 0x2000200000000000000000000000000000002000000000:=q7_clause_resolve_shift b601 v27800 22
  have v29158:Sat 0x2000200000000000000000000000000000002000000000:=b602
  have b603:Sat 0x800000000000000080000000000000008000000040000000000000000000000:=q7_clause_resolve_shift v5974 v5811 109
  have b604:Sat 0x800000000000000000000000000000008000000040000000400000000000000:=q7_clause_resolve_shift v5969 b603 93
  have b605:Sat 0x800000000000000000000000000000008080000000000000400000000000000:=q7_clause_resolve_shift b604 v2830 45
  have b606:Sat 0x800000000000000000000000000000008080000000000000000000000000000:=q7_clause_resolve_shift b605 v2831 29
  have v30654:Sat 0x800000000000000000000000000000008080000000000000000000000000000:=b606
  have b607:Sat 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift v6987 v21671 23
  have b608:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift v17002 b607 304
  have b609:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift v26656 b608 303
  have b610:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift b609 v26655 509
  have v31272:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=b610
  have b611:Sat 0x800000000000000000000000000000098000000:=q7_clause_resolve_shift v5963 v8513 78
  have b612:Sat 0x800000000000000000000000000000088000000:=q7_clause_resolve_shift b611 v27755 14
  have v31363:Sat 0x800000000000000000000000000000088000000:=b612
  have b613:Sat 0x2000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16998 v26686 503
  have v32416:Sat 0x2000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b613
  have b614:Sat 0x8080000242048000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v21368 v4673 101
  have v32548:Sat 0x8080000242048000000000000000000000000000000000000000000000000:=b614
  have b615:Sat 0x8000800000008a4800020000000:=q7_clause_resolve_shift v18770 v2832 61
  have v32654:Sat 0x8000800000008a4800020000000:=b615
  have b616:Sat 0x200000001000000000000000000000002000200000000000:=q7_clause_resolve_shift v5963 v1393 14
  have b617:Sat 0x202000000000000000000000000000002000200000000000:=q7_clause_resolve_shift b616 v4366 78
  have b618:Sat 0x200000000000000000000000000000002010200000000000:=q7_clause_resolve_shift v5967 b617 90
  have b619:Sat 0x200000000000000000000000000000002000200000000000:=q7_clause_resolve_shift b618 v1388 26
  have v32764:Sat 0x200000000000000000000000000000002000200000000000:=b619
  have b620:Sat 0x200020000000000000000000000000002000000010000000:=q7_clause_resolve_shift v5963 v4369 78
  have b621:Sat 0x200020000000000000000000000000002020000000000000:=q7_clause_resolve_shift b620 v1390 14
  have b622:Sat 0x201020000000000000000000000000002000000000000000:=q7_clause_resolve_shift v5967 b621 26
  have b623:Sat 0x200020000000000000000000000000002000000000000000:=q7_clause_resolve_shift b622 v4364 90
  have b624:Sat 0x200000000000000000000000000000002000100000000000:=q7_clause_resolve_shift v5965 b623 86
  have b625:Sat 0x200000000000000000000000000000002000000000000000:=q7_clause_resolve_shift b624 v32764 22
  have v32765:Sat 0x200000000000000000000000000000002000000000000000:=b625
  have b626:Sat 0x800000000000000040000000000000008080000000000000000000000000:=q7_clause_resolve_shift v5966 v2555 23
  have b627:Sat 0x800000008000000000000000000000008080000000000000000000000000:=q7_clause_resolve_shift b626 v5535 87
  have b628:Sat 0x800000000000000000000000000000008080000040000000000000000000:=q7_clause_resolve_shift v5971 b627 103
  have b629:Sat 0x800000000000000000000000000000008080000000000000000000000000:=q7_clause_resolve_shift b628 v2554 39
  have v32767:Sat 0x800000000000000000000000000000008080000000000000000000000000:=b629
  have b630:Sat 0x800000000000000040000000000000008000000080000000000000000000:=q7_clause_resolve_shift v5966 v2559 23
  have b631:Sat 0x888000000000000000000000000000008000000080000000000000000000:=q7_clause_resolve_shift b630 v5518 87
  have b632:Sat 0x808000000000000000000000000000008400000080000000000000000000:=q7_clause_resolve_shift v5977 b631 117
  have b633:Sat 0x808000000000000000000000000000008000000080000000000000000000:=q7_clause_resolve_shift b632 v14474 53
  have b634:Sat 0x800000000000000000000000000000008040000080000000000000000000:=q7_clause_resolve_shift v5976 b633 115
  have b635:Sat 0x800000000000000000000000000000008000000080000000000000000000:=q7_clause_resolve_shift b634 v32767 51
  have v32770:Sat 0x800000000000000000000000000000008000000080000000000000000000:=b635
  have b636:Sat 0x20000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26683 v16560 580
  have v32794:Sat 0x20000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b636
  have b637:Sat 0x40000000000000004000000000000009880040004000000:=q7_clause_resolve_shift v11858 v6223 25
  have b638:Sat 0x40000000000000004000000000000001880040004000000:=q7_clause_resolve_shift v15816 b637 31
  have b639:Sat 0x40000000000000004000000000000001080040004000000:=q7_clause_resolve_shift v5969 b638 29
  have v34294:Sat 0x40000000000000004000000000000001080040004000000:=b639
  have b640:Sat 0x40000000000000004000000000000000880240024000000:=q7_clause_resolve_shift v34294 v1370 30
  have b641:Sat 0x40000000000000004000000080000000880240020000000:=q7_clause_resolve_shift b640 v585 13
  have b642:Sat 0x40000000000000004000000080000000080240020000000:=q7_clause_resolve_shift v5969 b641 29
  have v34296:Sat 0x40000000000000004000000080000000080240020000000:=b642
  have b643:Sat 0x80800000000000000000000000000000018000000000000:=q7_clause_resolve_shift v5967 v4117 90
  have b644:Sat 0x80800000000000000000000000000000088000000000000:=q7_clause_resolve_shift b643 v1137 26
  have v34503:Sat 0x80800000000000000000000000000000088000000000000:=b644
  have b645:Sat 0x880000008000000000000000000000000040000000000000000000000000:=q7_clause_resolve_shift v5976 v5517 115
  have b646:Sat 0x880000000000000000000000000000000040000040000000000000000000:=q7_clause_resolve_shift v5971 b645 103
  have b647:Sat 0x880000000000000000000000000000008000000040000000000000000000:=q7_clause_resolve_shift b646 v32767 51
  have b648:Sat 0x880000000000000000000000000000008000000000000000000000000000:=q7_clause_resolve_shift b647 v32770 39
  have v35189:Sat 0x880000000000000000000000000000008000000000000000000000000000:=b648
  have b649:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7092 v32765 30
  have b650:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7093 b649 94
  have v35251:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b650
  have b651:Sat 0x1000200000000000000000000000000000002000000000:=q7_clause_resolve_shift v5967 v13900 26
  have b652:Sat 0x200000000000000000000000000000002000000000:=q7_clause_resolve_shift b651 v29158 90
  have v36181:Sat 0x200000000000000000000000000000002000000000:=b652
  have b653:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000:=q7_clause_resolve_shift v27202 v6853 294
  have b654:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=q7_clause_resolve_shift v5963 b653 14
  have v36736:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000:=b654
  have b655:Sat 0x22000000000000000000000000000000200000001000000000001010000:=q7_clause_resolve_shift v8363 v25267 20
  have b656:Sat 0x22000000000000000000000000000000200000000000000000001010000:=q7_clause_resolve_shift b655 v28897 36
  have v36829:Sat 0x22000000000000000000000000000000200000000000000000001010000:=b656
  have b657:Sat 0x20000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v32794 v35251 310
  have v38303:Sat 0x20000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b657
  have b658:Sat 0x28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v6868 v25838 79
  have b659:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v26652 b658 295
  have b660:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=q7_clause_resolve_shift v26654 b659 296
  have v39445:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000:=b660
  have b661:Sat 0x10092400002010000000000000000000000010000000000000000000000000:=q7_clause_resolve_shift v15848 v5457 118
  have b662:Sat 0x10090400002010000000000000000000000010000000000000000000000000:=q7_clause_resolve_shift v5975 b661 114
  have v39502:Sat 0x10090400002010000000000000000000000010000000000000000000000000:=b662
  have b663:Sat 0x800000000000000000000000000000488000000000000:=q7_clause_resolve_shift v5969 v34503 93
  have b664:Sat 0x800000000000000000000000000000088000000000000:=q7_clause_resolve_shift b663 v27662 29
  have v39631:Sat 0x800000000000000000000000000000088000000000000:=b664
  have b665:Sat 0x4800000000000000000000000000000008000000:=q7_clause_resolve_shift v5964 v31363 15
  have b666:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000000:=q7_clause_resolve_shift b665 v25828 79
  have b667:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000:=q7_clause_resolve_shift v6838 b666 77
  have b668:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6837 b667 13
  have v39637:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b668
  have b669:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v36736 v39445 78
  have b670:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b669 v39637 293
  have v39638:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b670
  have b671:Sat 0x4800000000000000000000000000000008000000000000:=q7_clause_resolve_shift v5968 v39631 27
  have b672:Sat 0x80800000000000000000000000000000008000000000000:=q7_clause_resolve_shift b671 v4127 91
  have v40629:Sat 0x80800000000000000000000000000000008000000000000:=b672
  have b673:Sat 0x800000000000000000000000000000408000000000000:=q7_clause_resolve_shift v5969 v40629 93
  have b674:Sat 0x800000000000000000000000000000008000000000000:=q7_clause_resolve_shift b673 v27662 29
  have v40635:Sat 0x800000000000000000000000000000008000000000000:=b674
  have b675:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000:=q7_clause_resolve_shift v7018 v40635 89
  have b676:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7017 b675 25
  have v40667:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b676
  have b677:Sat 0x48000000000000000000000000000000280000000000:=q7_clause_resolve_shift v5966 v951 23
  have b678:Sat 0x80000000000000008000000000000000000000000000000280000000000:=q7_clause_resolve_shift b677 v3947 87
  have v40699:Sat 0x80000000000000008000000000000000000000000000000280000000000:=b678
  have b679:Sat 0x408182000000400000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v15842 v5228 113
  have b680:Sat 0x408082000002400000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift b679 v5457 118
  have b681:Sat 0x408002000002400000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b680 117
  have v41312:Sat 0x408002000002400000004000000000000000400000000000000000000000000:=b681
  have b682:Sat 0x408082008200000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v17224 v4859 105
  have b683:Sat 0x400082008200000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v5978 b682 121
  have v41616:Sat 0x400082008200000000400000000000000040000000000000000000000000000:=b683
  have b684:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7026 v40667 305
  have v42504:Sat 0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b684
  have b685:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17002 v40667 305
  have v42516:Sat 0x8000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b685
  have b686:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26652 v39637 293
  have v42518:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b686
  have b687:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26660 v39637 293
  have v42524:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b687
  have b688:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26673 v39637 293
  have v42535:Sat 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b688
  have b689:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift v25667 v39637 293
  have b690:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=q7_clause_resolve_shift b689 v40667 305
  have v42552:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000:=b690
  have b691:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift v31272 v39637 293
  have b692:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=q7_clause_resolve_shift b691 v40667 305
  have v42595:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000:=b692
  have b693:Sat 0x450000400040000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift v15826 v2729 57
  have b694:Sat 0x418000400040000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift b693 v26482 123
  have v44159:Sat 0x418000400040000000000000000000000800080000000000080000000000000:=b694
  have b695:Sat 0x400680400002000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v15833 v6604 101
  have b696:Sat 0x400480400002000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v15843 b695 118
  have b697:Sat 0x400400400002000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b696 117
  have v48502:Sat 0x400400400002000000004000000000000000400000000000000000000000000:=b697
  have b698:Sat 0x400000000000000000000000000000008a00400a0000000:=q7_clause_resolve_shift v26564 v575 13
  have b699:Sat 0x400000000000000000000000000000000a00400a0000000:=q7_clause_resolve_shift v5969 b698 29
  have v48833:Sat 0x400000000000000000000000000000000a00400a0000000:=b699
  have b700:Sat 0x4000000000000000000000008080000000000000800000000000:=q7_clause_resolve_shift v5971 v2553 39
  have b701:Sat 0x4000000040000000000000008080000000000000000000000000:=q7_clause_resolve_shift v5966 b700 23
  have b702:Sat 0x80000002800000040000000000000008080000000000000000000000000:=q7_clause_resolve_shift b701 v4669 103
  have b703:Sat 0x80000002800080008000000000000008080000000000000000000000000:=q7_clause_resolve_shift b702 v3943 87
  have b704:Sat 0x400482400002000080008000000000000008480000000000000000000000000:=q7_clause_resolve_shift v25215 b703 101
  have b705:Sat 0x400482400002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift v48502 b704 85
  have b706:Sat 0x408482000002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift b705 v5228 113
  have b707:Sat 0x408082000002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift b706 v35189 119
  have b708:Sat 0x8082000002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift b707 v5803 125
  have b709:Sat 0x8002000002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift v5977 b708 117
  have v50013:Sat 0x8002000002000080000000000000000008480000000000000000000000000:=b709
  have b710:Sat 0x10100400000010000000000000000000000010000000000000002000000000:=q7_clause_resolve_shift v15827 v36181 82
  have b711:Sat 0x10100400000010000010000000000000000010000000001001040000001000:=q7_clause_resolve_shift v15890 b710 18
  have b712:Sat 0x10100400000010000010000000000000000000000000001001040000001000:=q7_clause_resolve_shift b711 v19372 50
  have v51182:Sat 0x10100400000010000010000000000000000000000000001001040000001000:=b712
  have b713:Sat 0x8080000202048000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v32548 v4862 105
  have v56222:Sat 0x8080000202048000000000000000000000000000000000000000000000000:=b713
  have b714:Sat 0x8000800000008a0800020000000:=q7_clause_resolve_shift v32654 v1133 25
  have v56330:Sat 0x8000800000008a0800020000000:=b714
  have b715:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v42504 v7011 517
  have v56768:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b715
  have b716:Sat 0x20000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v42504 v7012 517
  have v56769:Sat 0x20000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b716
  have b717:Sat 0x20000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v38303 v7086 552
  have v56784:Sat 0x20000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b717
  have b718:Sat 0x40000000000000004000800080000000880200020000000:=q7_clause_resolve_shift v34296 v957 21
  have b719:Sat 0x40000000000000004000800080000000080200020000000:=q7_clause_resolve_shift v5969 b718 29
  have v60510:Sat 0x40000000000000004000800080000000080200020000000:=b719
  have b720:Sat 0x400000000000000040000000000000018a00000a0000000:=q7_clause_resolve_shift v25677 v1133 25
  have b721:Sat 0x400000000000000040000000000000008a00000a0000000:=q7_clause_resolve_shift b720 v1367 30
  have b722:Sat 0x400000000000000040000000000000000a00000a0000000:=q7_clause_resolve_shift v5969 b721 29
  have v74953:Sat 0x400000000000000040000000000000000a00000a0000000:=b722
  have b723:Sat 0x10100400000010000010000000000000000000000000001001240020020000:=q7_clause_resolve_shift v51182 v258 6
  have b724:Sat 0x10100400000010000010000000000000000000000000001000a40020020000:=q7_clause_resolve_shift b723 v1085 24
  have b725:Sat 0x10100400000010000010000000000000000000000000001000840020020000:=q7_clause_resolve_shift v5965 b724 22
  have v76390:Sat 0x10100400000010000010000000000000000000000000001000840020020000:=b725
  have b726:Sat 0x40000000000000000000800080000000880200020000000:=q7_clause_resolve_shift v60510 v2832 61
  have b727:Sat 0x40000000000000000000800080000000080200020000000:=q7_clause_resolve_shift v5969 b726 29
  have v84079:Sat 0x40000000000000000000800080000000080200020000000:=b727
  have b728:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5965 v42595 22
  have b729:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b728 v42552 86
  have v89002:Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b729
  have b730:Sat 0x400000000000000080008000000000008a00000a0000000:=q7_clause_resolve_shift v48833 v6201 21
  have b731:Sat 0x400000000000000000008000000000008a00000a0000000:=q7_clause_resolve_shift v74953 b730 61
  have b732:Sat 0x400000000000000000008000000000000a00000a0000000:=q7_clause_resolve_shift v5969 b731 29
  have v90226:Sat 0x400000000000000000008000000000000a00000a0000000:=b732
  have b733:Sat 0x10082400002010000000000000000000000210000000000000000001010000:=q7_clause_resolve_shift v39502 v36829 116
  have b734:Sat 0x10082400002010000000000000000000000280000000000000000001010000:=q7_clause_resolve_shift b733 v14289 50
  have v95477:Sat 0x10082400002010000000000000000000000280000000000000000001010000:=b734
  have b735:Sat 0x8000000280000000000000000000000000000004000000000000000000000:=q7_clause_resolve_shift v5973 v4855 107
  have b736:Sat 0x418000400200000000000000000000000800080004000000080000000000000:=q7_clause_resolve_shift v44159 b735 105
  have b737:Sat 0x418000400200000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift b736 v2740 43
  have v106428:Sat 0x418000400200000000000000000000000800080000000000080000000000000:=b737
  have b738:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56768 v6996 510
  have b739:Sat 0x200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000:=q7_clause_resolve_shift b738 v15446 304
  have b740:Sat 0x200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000400000000000:=q7_clause_resolve_shift b739 v6987 303
  have b741:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000:=q7_clause_resolve_shift v5966 b740 87
  have v111549:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000:=b741
  have b742:Sat 0x408082000008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v17244 v5228 113
  have b743:Sat 0x8082000008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift b742 v5803 125
  have b744:Sat 0x8002000008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b743 117
  have v123835:Sat 0x8002000008000080020000000000000000400000000000000000000000000:=b744
  have b745:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26686 v42518 495
  have v126261:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b745
  have b746:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v32416 v42518 495
  have v126262:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b746
  have b747:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16996 v42518 495
  have v126263:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b747
  have b748:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v26686 v39638 495
  have v126264:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b748
  have b749:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v32416 v39638 495
  have v126265:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b749
  have b750:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v16996 v39638 495
  have v126266:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b750
  have b751:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7042 v42516 523
  have v126267:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b751
  have b752:Sat 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17006 v42516 523
  have v126268:Sat 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b752
  have b753:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17004 v42516 523
  have v126269:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b753
  have b754:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7042 v89002 523
  have v126270:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b754
  have b755:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v17004 v89002 523
  have v126272:Sat 0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b755
  have b756:Sat 0x20000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56784 v7071 545
  have v126285:Sat 0x20000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b756
  have b757:Sat 0x20000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56784 v7072 545
  have v126288:Sat 0x20000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b757
  have b758:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v42535 v126261 503
  have v126309:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b758
  have b759:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126263 v6973 302
  have b760:Sat 0x20000000800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b759 v111549 86
  have b761:Sat 0x20000001000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift v56769 b760 509
  have b762:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b761 v6996 510
  have b763:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b762 v126261 503
  have v127196:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=b763
  have b764:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000100000000000:=q7_clause_resolve_shift v5965 v15446 86
  have b765:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000800000000000:=q7_clause_resolve_shift b764 v21671 22
  have b766:Sat 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v6988 b765 87
  have b767:Sat 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6987 b766 23
  have v127205:Sat 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b767
  have b768:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126263 v127205 303
  have b769:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56769 b768 509
  have b770:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56768 b769 304
  have b771:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b770 v126262 510
  have v127212:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b771
  have b772:Sat 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126268 v7048 307
  have b773:Sat 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b772 v14782 91
  have b774:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126288 b773 537
  have b775:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126285 b774 308
  have b776:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000:=q7_clause_resolve_shift v5967 b775 90
  have b777:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000:=q7_clause_resolve_shift b776 v7032 306
  have v130664:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000:=b777
  have b778:Sat 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126266 v127205 303
  have b779:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56769 b778 509
  have b780:Sat 0x20000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56768 b779 304
  have b781:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b780 v126265 510
  have v130846:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b781
  have b782:Sat 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=q7_clause_resolve_shift v6973 v15446 86
  have b783:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126270 b782 302
  have b784:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126267 b783 304
  have v131989:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=b784
  have b785:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift v127196 v6987 303
  have v133207:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=b785
  have b786:Sat 0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000:=q7_clause_resolve_shift v131989 v42524 509
  have b787:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000400000000000:=q7_clause_resolve_shift b786 v133207 524
  have b788:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift v5966 b787 87
  have b789:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b788 v6987 303
  have v139087:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=b789
  have b790:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000:=q7_clause_resolve_shift v130664 v12640 26
  have b791:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000:=q7_clause_resolve_shift v126285 b790 308
  have v142803:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000:=b791
  have b792:Sat 0x8082000002400080004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v41312 v5803 125
  have b793:Sat 0x808200000a000080004000000000000000400000000000000000000000000:=q7_clause_resolve_shift b792 v4669 101
  have b794:Sat 0x800200000a000080004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v5977 b793 117
  have v145567:Sat 0x800200000a000080004000000000000000400000000000000000000000000:=b794
  have b795:Sat 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v6972 v21671 22
  have b796:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v126267 b795 304
  have b797:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v126270 b796 302
  have v147506:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=b797
  have b798:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126270 v130846 524
  have v172574:Sat 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b798
  have b799:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126272 v172574 531
  have v172599:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b799
  have b800:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v139087 v147506 23
  have v172634:Sat 0x80010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b800
  have b801:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v56768 v126309 510
  have v173342:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b801
  have b802:Sat 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v6972 v21671 22
  have b803:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v173342 b802 304
  have b804:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v127212 b803 302
  have v174199:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=b804
  have b805:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000:=q7_clause_resolve_shift v130846 v6973 302
  have b806:Sat 0x20000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b805 v111549 86
  have b807:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=q7_clause_resolve_shift b806 v126264 503
  have v185168:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000:=b807
  have b808:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v185168 v174199 23
  have v220829:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b808
  have b809:Sat 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v6972 v21671 22
  have b810:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v172599 b809 302
  have b811:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000:=q7_clause_resolve_shift v126269 b810 304
  have b812:Sat 0x200040000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5966 b811 23
  have b813:Sat 0x200000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=q7_clause_resolve_shift b812 v172634 531
  have b814:Sat 0x200000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=q7_clause_resolve_shift b813 v42524 509
  have b815:Sat 0x200000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=q7_clause_resolve_shift b814 v6988 303
  have b816:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=q7_clause_resolve_shift b815 v220829 524
  have v227037:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000:=b816
  have b817:Sat 0x200000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v126269 v7041 531
  have v228116:Sat 0x200000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b817
  have b818:Sat 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000:=q7_clause_resolve_shift v126268 v7047 307
  have b819:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000:=q7_clause_resolve_shift v126288 b818 537
  have b820:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b819 v142803 27
  have v238600:Sat 0x20000000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b820
  have b821:Sat 0x20000000000000000000000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v238600 v228116 538
  have v238749:Sat 0x20000000000000000000000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b821
  have b822:Sat 0x800000000000000000000000000000008040000000000000000000000000000:=q7_clause_resolve_shift v5978 v195985 121
  have b823:Sat 0x800000000000000000000000000000008000000000000000000000000000000:=q7_clause_resolve_shift b822 v30654 57
  have v248356:Sat 0x800000000000000000000000000000008000000000000000000000000000000:=b823
  have b824:Sat 0x408082000200000000400040000040000040000000000000000000000000000:=q7_clause_resolve_shift v17224 v26129 105
  have v271318:Sat 0x408082000200000000400040000040000040000000000000000000000000000:=b824
  have b825:Sat 0x20000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041150004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v238749 v126263 509
  have b826:Sat 0x200000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410500040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000:=q7_clause_resolve_shift b825 v15446 304
  have b827:Sat 0x200000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000400000000000:=q7_clause_resolve_shift b826 v6987 303
  have b828:Sat 0x20000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000:=q7_clause_resolve_shift v5966 b827 87
  have b829:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000:=q7_clause_resolve_shift b828 v127212 524
  have v273380:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000:=b829
  have b830:Sat 0x2000000000000000000000000000000810000000000000:=q7_clause_resolve_shift v245665 v262701 14
  have b831:Sat 0x810000000000000:=q7_clause_resolve_shift v5967 b830 90
  have v279923:Sat 0x810000000000000:=b831
  have b832:Sat 0x400000000000000000008000000000008800000a0000000:=q7_clause_resolve_shift v279923 v90226 26
  have b833:Sat 0x400000000000000000008000000000000800000a0000000:=q7_clause_resolve_shift v5969 b832 29
  have v283554:Sat 0x400000000000000000008000000000000800000a0000000:=b833
  have v289216:Sat 0x4000000000000000000000000000000040000000000000000000000000000:=v5978
  have b834:Sat 0x800080000000000080000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v5803 121
  have v289230:Sat 0x800080000000000080000000000000000040000000000000000000000000000:=b834
  have b835:Sat 0x800080008000000000000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v5802 121
  have v289231:Sat 0x800080008000000000000000000000000040000000000000000000000000000:=b835
  have b836:Sat 0x20002000200000000000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v5644 121
  have v289246:Sat 0x20002000200000000000000000000000040000000000000000000000000000:=b836
  have b837:Sat 0x82800000000000000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v5228 121
  have v289250:Sat 0x82800000000000000000000000000040000000000000000000000000000:=b837
  have b838:Sat 0x4080800000000040000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v10010 121
  have v289354:Sat 0x4080800000000040000040000000000000000000000000000:=b838
  have b839:Sat 0x80000202048000000000000000000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v56222 121
  have v289515:Sat 0x80000202048000000000000000000040000000000000000000000000000:=b839
  have b840:Sat 0x2000002000080000000000000000048480000000000000000000000000:=q7_clause_resolve_shift v289216 v50013 121
  have v289797:Sat 0x2000002000080000000000000000048480000000000000000000000000:=b840
  have b841:Sat 0x410000400200000000000000000000000840080000000000080000000000000:=q7_clause_resolve_shift v289216 v106428 121
  have v290240:Sat 0x410000400200000000000000000000000840080000000000080000000000000:=b841
  have b842:Sat 0x2000008000080020000000000000040400000000000000000000000000:=q7_clause_resolve_shift v289216 v123835 121
  have v290371:Sat 0x2000008000080020000000000000040400000000000000000000000000:=b842
  have b843:Sat 0x80800000800000000040400000000000000000000000000:=q7_clause_resolve_shift v289216 v133353 121
  have v290446:Sat 0x80800000800000000040400000000000000000000000000:=b843
  have b844:Sat 0x200000a000080004000000000000040400000000000000000000000000:=q7_clause_resolve_shift v289216 v145567 121
  have v290515:Sat 0x200000a000080004000000000000040400000000000000000000000000:=b844
  have b845:Sat 0x400082000200000000400040000040000040000000000000000000000000000:=q7_clause_resolve_shift v289216 v271318 121
  have v291785:Sat 0x400082000200000000400040000040000040000000000000000000000000000:=b845
  have b846:Sat 0x2800000020000000:=q7_clause_resolve_shift v279923 v1367 26
  have v296576:Sat 0x2800000020000000:=b846
  have b847:Sat 0x8000000002000000000000000080000000000000000000000000000:=q7_clause_resolve_shift v269123 v267418 14
  have v296591:Sat 0x8000000002000000000000000080000000000000000000000000000:=b847
  have b848:Sat 0x800080000000880800020000000:=q7_clause_resolve_shift v279923 v56330 26
  have v296721:Sat 0x800080000000880800020000000:=b848
  have b849:Sat 0x82008200000000400000000000000040000000000000000000000000000:=q7_clause_resolve_shift v41616 v289231 125
  have v296761:Sat 0x82008200000000400000000000000040000000000000000000000000000:=b849
  have b850:Sat 0x410000400200000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift v290240 v2729 57
  have v297133:Sat 0x410000400200000000000000000000000800080000000000080000000000000:=b850
  have b851:Sat 0x4000000000000000000000008080800000000000000000000000000:=q7_clause_resolve_shift v5974 v2826 45
  have b852:Sat 0x2000000000000008080800000000000000000000000000:=q7_clause_resolve_shift b851 v296591 109
  have b853:Sat 0x2000000000000008000800000040000000000000000000:=q7_clause_resolve_shift v305572 b852 57
  have b854:Sat 0x2000000000000008000000000040000000000000000000:=q7_clause_resolve_shift v305492 b853 53
  have b855:Sat 0x2000000000000000000000000040000000000000000000:=q7_clause_resolve_shift v305469 b854 61
  have v305573:Sat 0x2000000000000000000000000040000000000000000000:=b855
  have b856:Sat 0x82008200000080000000800000000040400000000000000000000000000:=q7_clause_resolve_shift v296761 v290446 89
  have b857:Sat 0x82008200000080000000000000000040400000000000000000000000000:=q7_clause_resolve_shift v301775 b856 77
  have b858:Sat 0x82000200000080000000000000000040400000000000000000002000000:=q7_clause_resolve_shift v309809 b857 109
  have b859:Sat 0x82000200000080000000000000000000400000000000000000002000000:=q7_clause_resolve_shift b858 v309804 57
  have b860:Sat 0x80000200000080000000000000000000410000000000000000002000000:=q7_clause_resolve_shift v5975 b859 114
  have b861:Sat 0x80000200000080000000000000000000400000000000000000002000000:=q7_clause_resolve_shift b860 v309548 50
  have b862:Sat 0x200000080000000000000000000400000000000000000002000000:=q7_clause_resolve_shift v5977 b861 117
  have b863:Sat 0x80000000000000000000400000000000000000002000000:=q7_clause_resolve_shift v304116 b862 106
  have v309810:Sat 0x80000000000000000000400000000000000000002000000:=b863
  have b864:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000500000000000:=q7_clause_resolve_shift v273380 v6972 302
  have b865:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000:=q7_clause_resolve_shift v5965 b864 86
  have v313632:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000:=b865
  have b866:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000a000000000000000000000000000000000000000:=q7_clause_resolve_shift v227037 v25838 296
  have b867:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000a000000000000000000000000000000010000000:=q7_clause_resolve_shift b866 v6852 294
  have b868:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000000000000000000000000010000000:=q7_clause_resolve_shift v5963 b867 78
  have b869:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000080000000000000000000000000000:=q7_clause_resolve_shift b868 v319732 14
  have b870:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000080000000000000000000040000000:=q7_clause_resolve_shift b869 v6867 295
  have b871:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000040000000:=q7_clause_resolve_shift v5964 b870 79
  have b872:Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000000000000:=q7_clause_resolve_shift b871 v319731 15
  have b873:Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000000000000:=q7_clause_resolve_shift v319675 b872 538
  have b874:Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000:=q7_clause_resolve_shift b873 v318295 87
  have b875:Sat 0x1000000000000000080000000000000000000000000000:=q7_clause_resolve_shift b874 v7033 306
  have b876:Sat 0x8000000000000000000000000080000000000000000000000000000:=q7_clause_resolve_shift b875 v296591 90
  have v319733:Sat 0x8000000000000000000000000080000000000000000000000000000:=b876
  have b877:Sat 0x80000040000000000000000000000:=q7_clause_resolve_shift v5974 v319733 109
  have b878:Sat 0x80000000000000000000000000000:=q7_clause_resolve_shift b877 v313833 45
  have v319734:Sat 0x80000000000000000000000000000:=b878
  have b879:Sat 0x20002000200000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v289246 v319734 57
  have v320115:Sat 0x20002000200000000000000000000000000000000000000000000000000000:=b879
  have b880:Sat 0x82800000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v289250 v319734 57
  have v320120:Sat 0x82800000000000000000000000000000000000000000000000000000000:=b880
  have b881:Sat 0x4080800000000040000000000000000000000000000000000:=q7_clause_resolve_shift v289354 v319734 57
  have v320201:Sat 0x4080800000000040000000000000000000000000000000000:=b881
  have b882:Sat 0x80000202048000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v289515 v319734 57
  have v320351:Sat 0x80000202048000000000000000000000000000000000000000000000000:=b882
  have b883:Sat 0x2000002000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift v289797 v319734 57
  have v320573:Sat 0x2000002000080000000000000000008480000000000000000000000000:=b883
  have b884:Sat 0x2000008000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v290371 v319734 57
  have v321018:Sat 0x2000008000080020000000000000000400000000000000000000000000:=b884
  have b885:Sat 0x400082000200000000400040000040000000000000000000000000000000000:=q7_clause_resolve_shift v291785 v319734 57
  have v321789:Sat 0x400082000200000000400040000040000000000000000000000000000000000:=b885
  have b886:Sat 0x200000a000080004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v290515 v319734 57
  have v323176:Sat 0x200000a000080004000000000000000400000000000000000000000000:=b886
  have b887:Sat 0x800080000000000080000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v289230 v319734 57
  have v324069:Sat 0x800080000000000080000000000000000000000000000000000000000000000:=b887
  have b888:Sat 0x8000000000080000000000000000000400000000000000000000000000:=q7_clause_resolve_shift v308800 v319734 57
  have v325236:Sat 0x8000000000080000000000000000000400000000000000000000000000:=b888
  have b889:Sat 0x800000000000000040000000000000000000000000000001080800000000000:=q7_clause_resolve_shift v310979 v319734 57
  have v325555:Sat 0x800000000000000040000000000000000000000000000001080800000000000:=b889
  have b890:Sat 0x40000000000000000000000:=q7_clause_resolve_shift v5974 v334481 109
  have v334482:Sat 0x40000000000000000000000:=b890
  have b891:Sat 0x4000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5971 v337023 39
  have v337024:Sat 0x4000000000000000000000000000000000000000000000000000:=b891
  have b892:Sat 0x2000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v305573 v337023 39
  have v337026:Sat 0x2000000000000000000000000000000000000000000000:=b892
  have b893:Sat 0x10000000000000:=q7_clause_resolve_shift v5967 v337026 90
  have v337027:Sat 0x10000000000000:=b893
  have b894:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v7033 v337026 90
  have v337028:Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=b894
  have b895:Sat 0x2400000000040000000000000004000400008000000000400000000000:=q7_clause_resolve_shift v5966 v337054 87
  have b896:Sat 0x800002400000000040000000000000004000400008000001080000000000000:=q7_clause_resolve_shift b895 v325555 23
  have b897:Sat 0x800002400000000040000000000000000000400008000001080000000000000:=q7_clause_resolve_shift b896 v248356 61
  have b898:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000040000000000000000000400008000001080000000000000:=q7_clause_resolve_shift v337085 b897 125
  have b899:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000040000000000000000000400008000001080000000000000:=q7_clause_resolve_shift b898 v320120 113
  have b900:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000410008000001080000000000000:=q7_clause_resolve_shift v5975 b899 114
  have b901:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000400008000001080000000000000:=q7_clause_resolve_shift b900 v337088 50
  have b902:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000400000000001080000000000000:=q7_clause_resolve_shift v337079 b901 43
  have b903:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000400000000001080000000000000:=q7_clause_resolve_shift v5977 b902 117
  have b904:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000001080000000000000:=q7_clause_resolve_shift b903 v337063 53
  have b905:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000880000020000000:=q7_clause_resolve_shift b904 v296576 30
  have b906:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000080000020000000:=q7_clause_resolve_shift v5969 b905 29
  have b907:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000020000000:=q7_clause_resolve_shift v333253 b906 27
  have b908:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v326476 b907 14
  have v337089:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000:=b908
  have b909:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500040000000:=q7_clause_resolve_shift v313632 v6867 295
  have b910:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800000000000080500020000000:=q7_clause_resolve_shift b909 v283554 15
  have b911:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800080000000080400020000000:=q7_clause_resolve_shift b910 v84079 22
  have b912:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800080000000880000020000000:=q7_clause_resolve_shift b911 v296721 23
  have b913:Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000080000000880000020000000:=q7_clause_resolve_shift v337105 b912 53
  have b914:Sat 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000080000000880000020000000:=q7_clause_resolve_shift v337089 b913 608
  have b915:Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000080000000880000020000000:=q7_clause_resolve_shift b914 v7078 309
  have b916:Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000080000000080000020000000:=q7_clause_resolve_shift v5969 b915 29
  have b917:Sat 0x40000000000000000000000080000000080000020000000:=q7_clause_resolve_shift b916 v337028 306
  have b918:Sat 0x40000000000000000000000080000000000000020000000:=q7_clause_resolve_shift v333253 b917 27
  have b919:Sat 0x40000000000000000000000080000000000000000000000:=q7_clause_resolve_shift v326476 b918 14
  have b920:Sat 0x40000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v334482 b919 45
  have v337106:Sat 0x40000000000000000000000000000000000000000000000:=b920
  have b921:Sat 0x20002000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338261 v320115 106
  have b922:Sat 0x20000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338693 b921 114
  have v338694:Sat 0x20000000000000000000000000000000000000000000000000000000000000:=b922
  have b923:Sat 0x400082000200004080000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v321789 v320201 89
  have b924:Sat 0x82000200004080000040000040000000000000000000000000000000000:=q7_clause_resolve_shift b923 v324069 125
  have b925:Sat 0x80000200004080000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v338693 b924 114
  have b926:Sat 0x80000000004080000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v338261 b925 106
  have b927:Sat 0x80000000004000000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v337106 b926 93
  have v338856:Sat 0x80000000004000000040000040000000000000000000000000000000000:=b927
  have b928:Sat 0x80000000000000008080000000000000000000000000000000000000000:=q7_clause_resolve_shift v337106 v3949 93
  have v339080:Sat 0x80000000000000008080000000000000000000000000000000000000000:=b928
  have b929:Sat 0x2020200000000000:=q7_clause_resolve_shift v326476 v1386 14
  have b930:Sat 0x2000200000000000:=q7_clause_resolve_shift v337027 b929 26
  have v339092:Sat 0x2000200000000000:=b930
  have b931:Sat 0x80800000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338693 v320120 114
  have v339187:Sat 0x80800000000000000000000000000000000000000000000000000000000:=b931
  have b932:Sat 0x280000002000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338693 v5457 114
  have v339211:Sat 0x280000002000000000000000000000000000000000000000000000000000:=b932
  have b933:Sat 0x202020000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338693 v4546 114
  have b934:Sat 0x2020000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338261 b933 106
  have v339213:Sat 0x2020000000000000000000000000000000000000000000000000:=b934
  have b935:Sat 0x80000000000000808000000000:=q7_clause_resolve_shift v333253 v879 27
  have v339310:Sat 0x80000000000000808000000000:=b935
  have b936:Sat 0x80000000000000008000000080000000000000000000000000000000000:=q7_clause_resolve_shift v337106 v3954 93
  have v339594:Sat 0x80000000000000008000000080000000000000000000000000000000000:=b936
  have b937:Sat 0x80000002048000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v338261 v320351 106
  have v340134:Sat 0x80000002048000000000000000000000000000000000000000000000000:=b937
  have b938:Sat 0x2000080000000000000000008480000000000000000000000000:=q7_clause_resolve_shift v338693 v320573 114
  have b939:Sat 0x2000000000000000000000008480000000000000000000000000:=q7_clause_resolve_shift v337106 b938 93
  have v340769:Sat 0x2000000000000000000000008480000000000000000000000000:=b939
  have b940:Sat 0x10100400000010000010000000000000000000000000001000840000020000:=q7_clause_resolve_shift v326476 v76390 14
  have b941:Sat 0x100400000010000010000000000000000000000000001000840000020000:=q7_clause_resolve_shift b940 v338694 122
  have v341216:Sat 0x100400000010000010000000000000000000000000001000840000020000:=b941
  have b942:Sat 0x82400002010000000000000000000000280000000000000000001010000:=q7_clause_resolve_shift v95477 v338694 122
  have b943:Sat 0x80400002010000000000000000000000280000000000000000001010000:=q7_clause_resolve_shift v338693 b942 114
  have v341500:Sat 0x80400002010000000000000000000000280000000000000000001010000:=b943
  have b944:Sat 0x400000400200000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift v297133 v338694 122
  have b945:Sat 0x400000400000000000000000000000000800080000000000080000000000000:=q7_clause_resolve_shift v338261 b944 106
  have b946:Sat 0x400000400000000000000000000000000800080000000000000000000000000:=q7_clause_resolve_shift v333253 b945 27
  have v341763:Sat 0x400000400000000000000000000000000800080000000000000000000000000:=b946
  have b947:Sat 0x2000000000080020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v337024 v321018 103
  have b948:Sat 0x2000000000000020000000000000000400000000000000000000000000:=q7_clause_resolve_shift v337106 b947 93
  have b949:Sat 0x20000000000000000400000000000000000000000000:=q7_clause_resolve_shift v338693 b948 114
  have v342067:Sat 0x20000000000000000400000000000000000000000000:=b949
  have b950:Sat 0x2000002000080004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v337024 v323176 103
  have b951:Sat 0x2000002000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v337106 b950 93
  have b952:Sat 0x2000000004000000000000000400000000000000000000000000:=q7_clause_resolve_shift v338693 b951 114
  have v343947:Sat 0x2000000004000000000000000400000000000000000000000000:=b952
  have b953:Sat 0x800080000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v337106 v324069 93
  have v344255:Sat 0x800080000000000000000000000000000000000000000000000000000000000:=b953
  have b954:Sat 0x8000000000000000000000000000000400000000000000000000000000:=q7_clause_resolve_shift v337106 v325236 93
  have v344582:Sat 0x8000000000000000000000000000000400000000000000000000000000:=b954
  have b955:Sat 0x400000000000000000002000000:=q7_clause_resolve_shift v337106 v309810 93
  have v345272:Sat 0x400000000000000000002000000:=b955
  have b956:Sat 0x40000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v5977 v346706 53
  have v346707:Sat 0x40000000000000000000000000000000000000000000000000000000000:=b956
  have b957:Sat 0x8000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v344582 v346706 53
  have v346708:Sat 0x8000000000000000000000000000000000000000000000000000000000:=b957
  have b958:Sat 0x2000000:=q7_clause_resolve_shift v345272 v346706 53
  have v346709:Sat 0x2000000:=b958
  have b959:Sat 0x20000000000000000000000000000000000000000000:=q7_clause_resolve_shift v342067 v346706 53
  have v346710:Sat 0x20000000000000000000000000000000000000000000:=b959
  have b960:Sat 0x800000000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v344255 117
  have v346712:Sat 0x800000000000000000000000000000000000000000000000000000000000000:=b960
  have b961:Sat 0x800000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v339187 117
  have v346713:Sat 0x800000000000000000000000000000000000000000000000000000000:=b961
  have b962:Sat 0x40000000000000000000000000:=q7_clause_resolve_shift v5976 v346708 115
  have v346714:Sat 0x40000000000000000000000000:=b962
  have b963:Sat 0x100000000000:=q7_clause_resolve_shift v5965 v346710 86
  have v346716:Sat 0x100000000000:=b963
  have b964:Sat 0x400000400000000000000000000000000800000000000000000000000000000:=q7_clause_resolve_shift v346714 v341763 51
  have b965:Sat 0x400000000000000000000000000800000000000000000000000000000:=q7_clause_resolve_shift b964 v346712 125
  have b966:Sat 0x800000000000000000000000000000:=q7_clause_resolve_shift b965 v346713 113
  have v346719:Sat 0x800000000000000000000000000000:=b966
  have b967:Sat 0x2000000000000000:=q7_clause_resolve_shift v346716 v339092 22
  have v346720:Sat 0x2000000000000000:=b967
  have b968:Sat 0x8080000000000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v339080 117
  have v346730:Sat 0x8080000000000000000000000000000000000000000:=b968
  have b969:Sat 0x200000002000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v339211 117
  have v346765:Sat 0x200000002000000000000000000000000000000000000000000000000000:=b969
  have b970:Sat 0x808000000000:=q7_clause_resolve_shift v346714 v339310 51
  have v346786:Sat 0x808000000000:=b970
  have b971:Sat 0x4000000000000000000000000000004100000000400000004000000000:=q7_clause_resolve_shift v15898 v346719 59
  have b972:Sat 0x4100000000400000004000000000:=q7_clause_resolve_shift b971 v346708 115
  have v346811:Sat 0x4100000000400000004000000000:=b972
  have b973:Sat 0x8000000080000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v339594 117
  have v346862:Sat 0x8000000080000000000000000000000000000000000:=b973
  have b974:Sat 0x2048000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v340134 117
  have v347144:Sat 0x2048000000000000000000000000000000000000000000000000:=b974
  have b975:Sat 0x8000000000000000000000000000000280000000000:=q7_clause_resolve_shift v346707 v40699 117
  have b976:Sat 0x8000000000000000000000000000000080000000000:=q7_clause_resolve_shift v346716 b975 22
  have v347380:Sat 0x8000000000000000000000000000000080000000000:=b976
  have b977:Sat 0x2000000000000000000000008400000000000000000000000000:=q7_clause_resolve_shift v346714 v340769 51
  have b978:Sat 0x2000000000000000000000008000000000000000000000000000:=q7_clause_resolve_shift b977 v346706 53
  have v347477:Sat 0x2000000000000000000000008000000000000000000000000000:=b978
  have b979:Sat 0x100400000010000000000000000000000000000000001000840000020000:=q7_clause_resolve_shift v341216 v346710 86
  have b980:Sat 0x100000000010000000000000000000000000000000001000840000020000:=q7_clause_resolve_shift b979 v346713 113
  have b981:Sat 0x100000000010000000000000000000000000000000000000840000020000:=q7_clause_resolve_shift b980 v346720 30
  have v347651:Sat 0x100000000010000000000000000000000000000000000000840000020000:=b981
  have b982:Sat 0x80400002010000000000000000000000280000000000000000000010000:=q7_clause_resolve_shift v341500 v346709 12
  have b983:Sat 0x80000002010000000000000000000000280000000000000000000010000:=q7_clause_resolve_shift b982 v346713 113
  have b984:Sat 0x80000002010000000000000000000000200000000000000000000010000:=q7_clause_resolve_shift v346714 b983 51
  have b985:Sat 0x2010000000000000000000000200000000000000000000010000:=q7_clause_resolve_shift v346707 b984 117
  have v347805:Sat 0x2010000000000000000000000200000000000000000000010000:=b985
  have b986:Sat 0x2000000004000000000000000000000000000000000000000000:=q7_clause_resolve_shift v343947 v346706 53
  have v348688:Sat 0x2000000004000000000000000000000000000000000000000000:=b986
  have b987:Sat 0x4000000040000040000000000000000000000000000000000:=q7_clause_resolve_shift v346707 v338856 117
  have v349069:Sat 0x4000000040000040000000000000000000000000000000000:=b987
  have b988:Sat 0x400000000000:=q7_clause_resolve_shift v5966 v349207 87
  have v349208:Sat 0x400000000000:=b988
  have b989:Sat 0x8000000000:=q7_clause_resolve_shift v349208 v346786 23
  have v349211:Sat 0x8000000000:=b989
  have b990:Sat 0x20000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v349219 v339213 102
  have v349221:Sat 0x20000000000000000000000000000000000000000000000000:=b990
  have b991:Sat 0x4000000000000000000000000000000000000000000:=q7_clause_resolve_shift v349219 v348688 102
  have v349223:Sat 0x4000000000000000000000000000000000000000000:=b991
  have b992:Sat 0x200000000000000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v349219 v346765 102
  have v349225:Sat 0x200000000000000000000000000000000000000000000000000000000000:=b992
  have b993:Sat 0x8000000000000000000000000000:=q7_clause_resolve_shift v349219 v347477 102
  have v349226:Sat 0x8000000000000000000000000000:=b993
  have b994:Sat 0x80000000000:=q7_clause_resolve_shift v349223 v347380 85
  have v349230:Sat 0x80000000000:=b994
  have b995:Sat 0x80000000000000000000000000000000000000000:=q7_clause_resolve_shift v349223 v346730 85
  have v349231:Sat 0x80000000000000000000000000000000000000000:=b995
  have b996:Sat 0x80000000000000000000000000000000000:=q7_clause_resolve_shift v349223 v346862 85
  have v349232:Sat 0x80000000000000000000000000000000000:=b996
  have b997:Sat 0x100000000000000000000000000000000000000000000000840000020000:=q7_clause_resolve_shift v347651 v349221 98
  have b998:Sat 0x100000000000000000000000000000000000000000000000800000020000:=q7_clause_resolve_shift b997 v349230 21
  have b999:Sat 0x100000000000000000000000000000000000000000000000000000020000:=q7_clause_resolve_shift v349208 b998 23
  have b1000:Sat 0x20000:=q7_clause_resolve_shift b999 v349225 118
  have v349234:Sat 0x20000:=b1000
  have b1001:Sat 0x4000000000000040000000000000000000000000000000000:=q7_clause_resolve_shift v349069 v349231 81
  have b1002:Sat 0x4000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift b1001 v349232 69
  have v349240:Sat 0x4000000000000000000000000000000000000000000000000:=b1002
  have b1003:Sat 0x10000000000000000000000200000000000000000000010000:=q7_clause_resolve_shift v349219 v347805 102
  have b1004:Sat 0x200000000000000000000010000:=q7_clause_resolve_shift b1003 v349221 98
  have b1005:Sat 0x200000000000000000000000000:=q7_clause_resolve_shift b1004 v349234 8
  have v349243:Sat 0x200000000000000000000000000:=b1005
  have b1006:Sat 0x48000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v349219 v347144 102
  have b1007:Sat 0x40000000000000000000000000000000000000000000000000:=q7_clause_resolve_shift v349240 b1006 97
  have v349258:Sat 0x40000000000000000000000000000000000000000000000000:=b1007
  have b1008:Sat 0x4100000000400000000000000000:=q7_clause_resolve_shift v346811 v349211 19
  have b1009:Sat 0x100000000400000000000000000:=q7_clause_resolve_shift b1008 v349226 55
  have b1010:Sat 0x400000000000000000:=q7_clause_resolve_shift b1009 v349243 52
  have v349261:Sat 0x400000000000000000:=b1010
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
