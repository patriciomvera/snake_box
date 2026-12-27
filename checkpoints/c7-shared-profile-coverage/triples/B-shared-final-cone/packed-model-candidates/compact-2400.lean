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
∀ f, S f → ∀ c ∈ ([[-79, -50, 57, -121, 39, -86, -107, -45, -23, -106, 93, -90, -117, 14], [-61, -29, 77, 94, -42, -109, -90, 14], [-76, 99, 111, -107, -93, -13, -29], [-78, -106, 34, -55, -53, -117], [26, -23, -93, -57, -90, 14], [-57, 42, -90, 23, -29, 14], [61, 42, -90, 23, -29, 14], [23, -107, -93, -13, -29], [-117, -90, 23, -29, 14], [109, -53, 61, -90, 39], [-93, -90, -23, -14], [-50, -12, -93, 53], [29, -57, -90, 14], [-29, -90, -14], [-42, -90, 39], [57, -90, 39], [-87, -57], [-105, 27], [-15, 27], [113, 27], [53, 93], [114], [14]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-121, 91, 39, -22, -107, -45, -23, 42, 93, -90, -117, 14], [61, 87, 29, 77, 22, -42, -109, -90, 14], [-103, -107, -121, -69, -115, -109], [50, 77, 22, -42, -109, -90, 14], [15, 50, 51, 106, 77, -90, 14], [109, 42, -90, 23, -29, 14], [-91, -107, -93, -13, -29], [50, -57, 61, 51, -90, 14], [57, 77, -117, -93, -109], [-15, -53, 61, -90, 39], [-50, -93, -13, -29], [57, -93, -115, 53], [-93, 77, -90, 14], [39, 90, 23, 14], [-42, -90, 14], [53, -90, 39], [-45, -57], [-15, -57], [107, 14], [-77, 27], [38, 14], [-109], [102]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-55, 51, -115, 99, 111, -107, -93, -13, -29], [51, 91, -27, 77, 22, -42, -109, -90, 14], [61, 87, 77, 22, -42, -109, -90, 14], [-57, 61, 22, -42, -109, -90, 14], [-39, -84, -107, -93, -13, -29], [-57, -77, -93, -115, -121], [-49, -107, -93, -13, -29], [29, -57, 61, 51, -90, 14], [-77, -89, -93, 53, -121], [-113, -51, -115, -114], [-121, -53, -61, -57], [-114, 125, 608, 93], [109, -12, -93, 53], [524, 61, -90, 39], [-39, -90, 14], [-53, 608, 93], [43, 608, 93], [-14, -57], [53, 106], [-53, 27], [53, 14], [-39], [-53]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-22, 57, 15, -109, 61, -106, -90, -29, 14], [106, 87, 29, 77, 22, -42, -109, -90, 14], [61, 29, 77, 22, -42, -109, -90, 14], [-57, 77, 22, -42, -109, -90, 14], [-27, -84, -107, -93, -13, -29], [-117, -107, -93, -13, -29], [-23, 51, 106, 77, -90, 14], [15, 50, 106, 77, -90, 14], [15, -107, -93, -13, -29], [77, -42, -109, -90, 14], [-109, -57, -90, -14], [77, -109, -90, 14], [-57, -12, -93, 53], [107, 61, -90, 39], [102, -90, -14], [26, -29, 14], [42, 608, 93], [538, -57], [115, 14], [-45, 27], [-43, 27], [106], [-87]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2:=by
  intro h1 h2 h3 h4 f hs
  let Sat:=fun w : Nat => ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0)
  have hs0:=hs
  rcases hs with ⟨hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish⟩
  have v232050:Sat 0x8080000a00000042020008000000000040020080040000000800010000000:=q7_signed_clause_word (h1 f hs0 [-79, -50, 57, -121, 39, -86, -107, -45, -23, -106, 93, -90, -117, 14] (by decide)) (by decide)
  have v268634:Sat 0x8000000102000000400000008000000002000000800000010000000:=q7_signed_clause_word (h1 f hs0 [-61, -29, 77, 94, -42, -109, -90, 14] (by decide)) (by decide)
  have v100973:Sat 0x40800040080000000200000000000000000000000800000008000000:=q7_signed_clause_word (h1 f hs0 [-76, 99, 111, -107, -93, -13, -29] (by decide)) (by decide)
  have v46282:Sat 0x80000200000000000002000000000008800000000100000000000000000:=q7_signed_clause_word (h1 f hs0 [-78, -106, 34, -55, -53, -117] (by decide)) (by decide)
  have v269112:Sat 0x82000000000000000080000000000000010800010000000:=q7_signed_clause_word (h1 f hs0 [26, -23, -93, -57, -90, 14] (by decide)) (by decide)
  have v245833:Sat 0x2000000000000000080000001000000800400010000000:=q7_signed_clause_word (h1 f hs0 [-57, 42, -90, 23, -29, 14] (by decide)) (by decide)
  have v245839:Sat 0x2000000000000004000000001000000800400010000000:=q7_signed_clause_word (h1 f hs0 [61, 42, -90, 23, -29, 14] (by decide)) (by decide)
  have v100895:Sat 0x800000080000000000000000000000000000000800400008000000:=q7_signed_clause_word (h1 f hs0 [23, -107, -93, -13, -29] (by decide)) (by decide)
  have v245757:Sat 0x80000000000002000000000000000000000000000000800400010000000:=q7_signed_clause_word (h1 f hs0 [-117, -90, 23, -29, 14] (by decide)) (by decide)
  have v305389:Sat 0x4000000002000000000000004000800000040000000000000000000:=q7_signed_clause_word (h1 f hs0 [109, -53, 61, -90, 39] (by decide)) (by decide)
  have v176238:Sat 0x82000000000000000000000000000000000800020000000:=q7_signed_clause_word (h1 f hs0 [-93, -90, -23, -14] (by decide)) (by decide)
  have v309548:Sat 0x80000000000000000000420000000000000000002000000:=q7_signed_clause_word (h1 f hs0 [-50, -12, -93, 53] (by decide)) (by decide)
  have v269121:Sat 0x2000000000000000080000000000000400000010000000:=q7_signed_clause_word (h1 f hs0 [29, -57, -90, 14] (by decide)) (by decide)
  have v262701:Sat 0x2000000000000000000000000000000800000020000000:=q7_signed_clause_word (h1 f hs0 [-29, -90, -14] (by decide)) (by decide)
  have v304822:Sat 0x2000000000000000000000002040000000000000000000:=q7_signed_clause_word (h1 f hs0 [-42, -90, 39] (by decide)) (by decide)
  have v305572:Sat 0x2000000000000000040000000040000000000000000000:=q7_signed_clause_word (h1 f hs0 [57, -90, 39] (by decide)) (by decide)
  have v318295:Sat 0x80000000000000080000000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [-87, -57] (by decide)) (by decide)
  have v330069:Sat 0x80000000000000000000000000000000000000040000000000000:=q7_signed_clause_word (h1 f hs0 [-105, 27] (by decide)) (by decide)
  have v332258:Sat 0x40000080000000:=q7_signed_clause_word (h1 f hs0 [-15, 27] (by decide)) (by decide)
  have v333249:Sat 0x400000000000000000000000000000000000000000040000000000000:=q7_signed_clause_word (h1 f hs0 [113, 27] (by decide)) (by decide)
  have v337105:Sat 0x40000000000000000000400000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [53, 93] (by decide)) (by decide)
  have v338693:Sat 0x1000000000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h1 f hs0 [114] (by decide)) (by decide)
  have v326476:Sat 0x10000000:=q7_signed_clause_word (h1 f hs0 [14] (by decide)) (by decide)
  have v232006:Sat 0x8080000800000046000000000000000000000081040000000a00010000000:=q7_signed_clause_word (h2 f hs0 [-121, 91, 39, -22, -107, -45, -23, 42, 93, -90, -117, 14] (by decide)) (by decide)
  have v268546:Sat 0x8000000002040000400000004000000002000000400100010000000:=q7_signed_clause_word (h2 f hs0 [61, 87, 29, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v90824:Sat 0x8008008808000000000000000080000000000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-103, -107, -121, -69, -115, -109] (by decide)) (by decide)
  have v268650:Sat 0x8000000002000000400000000000010002000000000100010000000:=q7_signed_clause_word (h2 f hs0 [50, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v269024:Sat 0x100000002000000400000000000050000000000000000050000000:=q7_signed_clause_word (h2 f hs0 [15, 50, 51, 106, 77, -90, 14] (by decide)) (by decide)
  have v245804:Sat 0x4000000002000000000000000000000001000000800400010000000:=q7_signed_clause_word (h2 f hs0 [109, 42, -90, 23, -29, 14] (by decide)) (by decide)
  have v100480:Sat 0x800000088000000000000000000000000000000800000008000000:=q7_signed_clause_word (h2 f hs0 [-91, -107, -93, -13, -29] (by decide)) (by decide)
  have v269105:Sat 0x2000000000000004080050000000000000000010000000:=q7_signed_clause_word (h2 f hs0 [50, -57, 61, 51, -90, 14] (by decide)) (by decide)
  have v301775:Sat 0x80008000000080000000400000000040000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [57, 77, -117, -93, -109] (by decide)) (by decide)
  have v305227:Sat 0x2000000000000004000800000040000000000080000000:=q7_signed_clause_word (h2 f hs0 [-15, -53, 61, -90, 39] (by decide)) (by decide)
  have v98800:Sat 0x80000000000000000000020000000000800000008000000:=q7_signed_clause_word (h2 f hs0 [-50, -93, -13, -29] (by decide)) (by decide)
  have v308800:Sat 0x8000000000080000000000000000040400000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [57, -93, -115, 53] (by decide)) (by decide)
  have v269014:Sat 0x82000000400000000000000000000000000000010000000:=q7_signed_clause_word (h2 f hs0 [-93, 77, -90, 14] (by decide)) (by decide)
  have v189894:Sat 0x1000000000000000000000000040000000400010000000:=q7_signed_clause_word (h2 f hs0 [39, 90, 23, 14] (by decide)) (by decide)
  have v269069:Sat 0x2000000000000000000000002000000000000010000000:=q7_signed_clause_word (h2 f hs0 [-42, -90, 14] (by decide)) (by decide)
  have v305492:Sat 0x2000000000000000000400000040000000000000000000:=q7_signed_clause_word (h2 f hs0 [53, -90, 39] (by decide)) (by decide)
  have v313833:Sat 0x80000080000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-45, -57] (by decide)) (by decide)
  have v319731:Sat 0x80000000000000000000080000000:=q7_signed_clause_word (h2 f hs0 [-15, -57] (by decide)) (by decide)
  have v244538:Sat 0x400000000000000000000000000000000000000000000010000000:=q7_signed_clause_word (h2 f hs0 [107, 14] (by decide)) (by decide)
  have v333112:Sat 0x800000000000000000000000040000000000000:=q7_signed_clause_word (h2 f hs0 [-77, 27] (by decide)) (by decide)
  have v218944:Sat 0x10000000000010000000:=q7_signed_clause_word (h2 f hs0 [38, 14] (by decide)) (by decide)
  have v334481:Sat 0x8000000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [-109] (by decide)) (by decide)
  have v349219:Sat 0x1000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h2 f hs0 [102] (by decide)) (by decide)
  have v100982:Sat 0x8040800040080000000000000000008040000000000800000008000000:=q7_signed_clause_word (h3 f hs0 [-55, 51, -115, 99, 111, -107, -93, -13, -29] (by decide)) (by decide)
  have v268655:Sat 0x8000000006000000400000000000040002000000080100010000000:=q7_signed_clause_word (h3 f hs0 [51, 91, -27, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v268633:Sat 0x8000000002040000400000004000000002000000000100010000000:=q7_signed_clause_word (h3 f hs0 [61, 87, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v268661:Sat 0x8000000002000000000000004080000002000000000100010000000:=q7_signed_clause_word (h3 f hs0 [-57, 61, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v100123:Sat 0x800000080002000000000000000000000080000800000008000000:=q7_signed_clause_word (h3 f hs0 [-39, -84, -107, -93, -13, -29] (by decide)) (by decide)
  have v121409:Sat 0x8008000000000080000000800000000080000000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-57, -77, -93, -115, -121] (by decide)) (by decide)
  have v99724:Sat 0x800000080000000000000000000008000000000800000008000000:=q7_signed_clause_word (h3 f hs0 [-49, -107, -93, -13, -29] (by decide)) (by decide)
  have v269099:Sat 0x2000000000000004080040000000000400000010000000:=q7_signed_clause_word (h3 f hs0 [29, -57, 61, 51, -90, 14] (by decide)) (by decide)
  have v133353:Sat 0x8000000000000080800000800000000000400000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-77, -89, -93, 53, -121] (by decide)) (by decide)
  have v129319:Sat 0xa800000000000000000000000000000080000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-113, -51, -115, -114] (by decide)) (by decide)
  have v80792:Sat 0x8000000000000000000000000000008080800000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-121, -53, -61, -57] (by decide)) (by decide)
  have v337085:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000040000000000000000000000000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-114, 125, 608, 93] (by decide)) (by decide)
  have v309809:Sat 0x4000000080000000000000000000400000000000000000002000000:=q7_signed_clause_word (h3 f hs0 [109, -12, -93, 53] (by decide)) (by decide)
  have v305468:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000004000000000040000000000000000000:=q7_signed_clause_word (h3 f hs0 [524, 61, -90, 39] (by decide)) (by decide)
  have v268493:Sat 0x2000000000000000000000000080000000000010000000:=q7_signed_clause_word (h3 f hs0 [-39, -90, 14] (by decide)) (by decide)
  have v337063:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-53, 608, 93] (by decide)) (by decide)
  have v337079:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000:=q7_signed_clause_word (h3 f hs0 [43, 608, 93] (by decide)) (by decide)
  have v319732:Sat 0x80000000000000000000020000000:=q7_signed_clause_word (h3 f hs0 [-14, -57] (by decide)) (by decide)
  have v304116:Sat 0x100000000000000000000000000400000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [53, 106] (by decide)) (by decide)
  have v333247:Sat 0x800000000000040000000000000:=q7_signed_clause_word (h3 f hs0 [-53, 27] (by decide)) (by decide)
  have v239613:Sat 0x400000000000000000010000000:=q7_signed_clause_word (h3 f hs0 [53, 14] (by decide)) (by decide)
  have v337023:Sat 0x80000000000000000000:=q7_signed_clause_word (h3 f hs0 [-39] (by decide)) (by decide)
  have v346706:Sat 0x800000000000000000000000000:=q7_signed_clause_word (h3 f hs0 [-53] (by decide)) (by decide)
  have v244944:Sat 0x8200000002000000000000004040000000000000800200050000000:=q7_signed_clause_word (h4 f hs0 [-22, 57, 15, -109, 61, -106, -90, -29, 14] (by decide)) (by decide)
  have v268553:Sat 0x8100000002040000400000000000000002000000400100010000000:=q7_signed_clause_word (h4 f hs0 [106, 87, 29, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v268571:Sat 0x8000000002000000400000004000000002000000400100010000000:=q7_signed_clause_word (h4 f hs0 [61, 29, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v268649:Sat 0x8000000002000000400000000080000002000000000100010000000:=q7_signed_clause_word (h4 f hs0 [-57, 77, 22, -42, -109, -90, 14] (by decide)) (by decide)
  have v100067:Sat 0x800000080002000000000000000000000000000880000008000000:=q7_signed_clause_word (h4 f hs0 [-27, -84, -107, -93, -13, -29] (by decide)) (by decide)
  have v100804:Sat 0x80000800000080000000000000000000000000000000800000008000000:=q7_signed_clause_word (h4 f hs0 [-117, -107, -93, -13, -29] (by decide)) (by decide)
  have v269022:Sat 0x100000002000000400000000000040000000000000800010000000:=q7_signed_clause_word (h4 f hs0 [-23, 51, 106, 77, -90, 14] (by decide)) (by decide)
  have v269033:Sat 0x100000002000000400000000000010000000000000000050000000:=q7_signed_clause_word (h4 f hs0 [15, 50, 106, 77, -90, 14] (by decide)) (by decide)
  have v100954:Sat 0x800000080000000000000000000000000000000800000048000000:=q7_signed_clause_word (h4 f hs0 [15, -107, -93, -13, -29] (by decide)) (by decide)
  have v268775:Sat 0x8000000002000000400000000000000002000000000000010000000:=q7_signed_clause_word (h4 f hs0 [77, -42, -109, -90, 14] (by decide)) (by decide)
  have v267418:Sat 0x8000000002000000000000000080000000000000000000020000000:=q7_signed_clause_word (h4 f hs0 [-109, -57, -90, -14] (by decide)) (by decide)
  have v268798:Sat 0x8000000002000000400000000000000000000000000000010000000:=q7_signed_clause_word (h4 f hs0 [77, -109, -90, 14] (by decide)) (by decide)
  have v309804:Sat 0x80000000000000000080400000000000000000002000000:=q7_signed_clause_word (h4 f hs0 [-57, -12, -93, 53] (by decide)) (by decide)
  have v305427:Sat 0x400000002000000000000004000000000040000000000000000000:=q7_signed_clause_word (h4 f hs0 [107, 61, -90, 39] (by decide)) (by decide)
  have v265625:Sat 0x1000002000000000000000000000000000000000000020000000:=q7_signed_clause_word (h4 f hs0 [102, -90, -14] (by decide)) (by decide)
  have v245665:Sat 0x810000010000000:=q7_signed_clause_word (h4 f hs0 [26, -29, 14] (by decide)) (by decide)
  have v337062:Sat 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000000000:=q7_signed_clause_word (h4 f hs0 [42, 608, 93] (by decide)) (by decide)
  have v319675:Sat 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [538, -57] (by decide)) (by decide)
  have v230485:Sat 0x4000000000000000000000000000000000000000000000000010000000:=q7_signed_clause_word (h4 f hs0 [115, 14] (by decide)) (by decide)
  have v332802:Sat 0x80000000040000000000000:=q7_signed_clause_word (h4 f hs0 [-45, 27] (by decide)) (by decide)
  have v333252:Sat 0x8000000040000000000000:=q7_signed_clause_word (h4 f hs0 [-43, 27] (by decide)) (by decide)
  have v338261:Sat 0x100000000000000000000000000000000000000000000000000000:=q7_signed_clause_word (h4 f hs0 [106] (by decide)) (by decide)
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
  have v34:Sat 0x800000000000000000000000000080808 := q7_B_upper f ⟨0,by decide⟩ 5 9 65 hs0 (by decide) (by decide) (by decide)
  have v36:Sat 0x800000000000000000000000800000808 := q7_B_upper f ⟨0,by decide⟩ 5 17 65 hs0 (by decide) (by decide) (by decide)
  have v37:Sat 0x800000000000000080000000000000808 := q7_B_upper f ⟨0,by decide⟩ 5 33 65 hs0 (by decide) (by decide) (by decide)
  have v39:Sat 0x800000000000000000000000800080008 := q7_B_upper f ⟨0,by decide⟩ 9 17 65 hs0 (by decide) (by decide) (by decide)
  have v40:Sat 0x800000000000000080000000000080008 := q7_B_upper f ⟨0,by decide⟩ 9 33 65 hs0 (by decide) (by decide) (by decide)
  have v41:Sat 0x800000000000000080000000800000008 := q7_B_upper f ⟨0,by decide⟩ 17 33 65 hs0 (by decide) (by decide) (by decide)
  have v234:Sat 0x40000000000000004000000040004005800 := q7_B_lower f ⟨4,by decide⟩ 1 [6, 7, 13, 21, 37, 69] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v251:Sat 0x20000000200000002800 := q7_B_upper f ⟨5,by decide⟩ 5 22 38 hs0 (by decide) (by decide) (by decide)
  have v258:Sat 0x200020022000 := q7_B_upper f ⟨5,by decide⟩ 8 14 22 hs0 (by decide) (by decide) (by decide)
  have v259:Sat 0x20000000000020022000 := q7_B_upper f ⟨5,by decide⟩ 8 14 38 hs0 (by decide) (by decide) (by decide)
  have v271:Sat 0x200000000000000000000000200020002000 := q7_B_upper f ⟨5,by decide⟩ 14 22 70 hs0 (by decide) (by decide) (by decide)
  have v272:Sat 0x200000000000000020000000000020002000 := q7_B_upper f ⟨5,by decide⟩ 14 38 70 hs0 (by decide) (by decide) (by decide)
  have v273:Sat 0x200000000000000020000000200000002000 := q7_B_upper f ⟨5,by decide⟩ 22 38 70 hs0 (by decide) (by decide) (by decide)
  have v310:Sat 0x800080008800 := q7_B_upper f ⟨6,by decide⟩ 5 15 23 hs0 (by decide) (by decide) (by decide)
  have v322:Sat 0x80000000800080008000 := q7_B_upper f ⟨6,by decide⟩ 15 23 39 hs0 (by decide) (by decide) (by decide)
  have v323:Sat 0x800000000000000000000000800080008000 := q7_B_upper f ⟨6,by decide⟩ 15 23 71 hs0 (by decide) (by decide) (by decide)
  have v324:Sat 0x800000000000000080000000000080008000 := q7_B_upper f ⟨6,by decide⟩ 15 39 71 hs0 (by decide) (by decide) (by decide)
  have v325:Sat 0x800000000000000080000000800000008000 := q7_B_upper f ⟨6,by decide⟩ 23 39 71 hs0 (by decide) (by decide) (by decide)
  have v360:Sat 0x200000000000000022200 := q7_B_upper f ⟨7,by decide⟩ 6 4 40 hs0 (by decide) (by decide) (by decide)
  have v369:Sat 0x200000000000200020200 := q7_B_upper f ⟨7,by decide⟩ 4 16 40 hs0 (by decide) (by decide) (by decide)
  have v423:Sat 0x4000000000000000400000004000004580000 := q7_B_lower f ⟨8,by decide⟩ 1 [10, 11, 13, 25, 41, 73] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v433:Sat 0x20000020280000 := q7_B_upper f ⟨9,by decide⟩ 9 14 26 hs0 (by decide) (by decide) (by decide)
  have v439:Sat 0x2000000020000000280000 := q7_B_upper f ⟨9,by decide⟩ 9 26 42 hs0 (by decide) (by decide) (by decide)
  have v455:Sat 0x2000000020000020200000 := q7_B_upper f ⟨9,by decide⟩ 14 26 42 hs0 (by decide) (by decide) (by decide)
  have v456:Sat 0x20000000000000000000000020000020200000 := q7_B_upper f ⟨9,by decide⟩ 14 26 74 hs0 (by decide) (by decide) (by decide)
  have v457:Sat 0x20000000000000002000000000000020200000 := q7_B_upper f ⟨9,by decide⟩ 14 42 74 hs0 (by decide) (by decide) (by decide)
  have v461:Sat 0x20000000000000002000000020000000200000 := q7_B_upper f ⟨9,by decide⟩ 26 42 74 hs0 (by decide) (by decide) (by decide)
  have v495:Sat 0x80000080880000 := q7_B_upper f ⟨10,by decide⟩ 9 15 27 hs0 (by decide) (by decide) (by decide)
  have v496:Sat 0x8000000000000080880000 := q7_B_upper f ⟨10,by decide⟩ 9 15 43 hs0 (by decide) (by decide) (by decide)
  have v501:Sat 0x8000000080000000880000 := q7_B_upper f ⟨10,by decide⟩ 9 27 43 hs0 (by decide) (by decide) (by decide)
  have v507:Sat 0x8000000080000080800000 := q7_B_upper f ⟨10,by decide⟩ 15 27 43 hs0 (by decide) (by decide) (by decide)
  have v508:Sat 0x80000000000000000000000080000080800000 := q7_B_upper f ⟨10,by decide⟩ 15 27 75 hs0 (by decide) (by decide) (by decide)
  have v509:Sat 0x80000000000000008000000000000080800000 := q7_B_upper f ⟨10,by decide⟩ 15 43 75 hs0 (by decide) (by decide) (by decide)
  have v513:Sat 0x80000000000000008000000080000000800000 := q7_B_upper f ⟨10,by decide⟩ 27 43 75 hs0 (by decide) (by decide) (by decide)
  have v575:Sat 0x8000000a8000000 := q7_B_upper f ⟨12,by decide⟩ 14 15 29 hs0 (by decide) (by decide) (by decide)
  have v577:Sat 0x8000000000000000000000000000000a8000000 := q7_B_upper f ⟨12,by decide⟩ 14 15 77 hs0 (by decide) (by decide) (by decide)
  have v580:Sat 0x80000000000000028080000 := q7_B_upper f ⟨12,by decide⟩ 14 9 45 hs0 (by decide) (by decide) (by decide)
  have v585:Sat 0x80000000800000028000000 := q7_B_upper f ⟨12,by decide⟩ 14 29 45 hs0 (by decide) (by decide) (by decide)
  have v587:Sat 0x800000000000000080000000000000028000000 := q7_B_upper f ⟨12,by decide⟩ 14 45 77 hs0 (by decide) (by decide) (by decide)
  have v589:Sat 0x800000088080000 := q7_B_upper f ⟨12,by decide⟩ 15 9 29 hs0 (by decide) (by decide) (by decide)
  have v590:Sat 0x80000000000000088080000 := q7_B_upper f ⟨12,by decide⟩ 15 9 45 hs0 (by decide) (by decide) (by decide)
  have v592:Sat 0x800000088000800 := q7_B_upper f ⟨12,by decide⟩ 15 5 29 hs0 (by decide) (by decide) (by decide)
  have v593:Sat 0x80000000000000088000800 := q7_B_upper f ⟨12,by decide⟩ 15 5 45 hs0 (by decide) (by decide) (by decide)
  have v595:Sat 0x80000000800000088000000 := q7_B_upper f ⟨12,by decide⟩ 15 29 45 hs0 (by decide) (by decide) (by decide)
  have v596:Sat 0x800000000000000000000000800000088000000 := q7_B_upper f ⟨12,by decide⟩ 15 29 77 hs0 (by decide) (by decide) (by decide)
  have v601:Sat 0x80000000800000008080000 := q7_B_upper f ⟨12,by decide⟩ 9 29 45 hs0 (by decide) (by decide) (by decide)
  have v604:Sat 0x80000000800000008000800 := q7_B_upper f ⟨12,by decide⟩ 5 29 45 hs0 (by decide) (by decide) (by decide)
  have v666:Sat 0x100000001000000124101000 := q7_B_lower f ⟨13,by decide⟩ 78 [13, 16, 10, 6, 30, 46] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v702:Sat 0x4000000000000000400000004000000084404000 := q7_B_lower f ⟨14,by decide⟩ 16 [13, 11, 7, 31, 47, 79] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v713:Sat 0x200000000000000000000000000000002a0000000 := q7_B_upper f ⟨15,by decide⟩ 15 14 80 hs0 (by decide) (by decide) (by decide)
  have v798:Sat 0x40000000000000004000000000004045800000000 := q7_B_lower f ⟨16,by decide⟩ 1 [18, 19, 21, 25, 49, 81] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v806:Sat 0x20202800000000 := q7_B_upper f ⟨17,by decide⟩ 17 22 26 hs0 (by decide) (by decide) (by decide)
  have v808:Sat 0x20000000000000202800000000 := q7_B_upper f ⟨17,by decide⟩ 17 22 50 hs0 (by decide) (by decide) (by decide)
  have v811:Sat 0x20000000000020002800000000 := q7_B_upper f ⟨17,by decide⟩ 17 26 50 hs0 (by decide) (by decide) (by decide)
  have v821:Sat 0x20000000000020022000000000 := q7_B_upper f ⟨17,by decide⟩ 20 26 50 hs0 (by decide) (by decide) (by decide)
  have v827:Sat 0x20000000000020202000000000 := q7_B_upper f ⟨17,by decide⟩ 22 26 50 hs0 (by decide) (by decide) (by decide)
  have v828:Sat 0x200000000000000000000000000020202000000000 := q7_B_upper f ⟨17,by decide⟩ 22 26 82 hs0 (by decide) (by decide) (by decide)
  have v831:Sat 0x200000000000000020000000000000202000000000 := q7_B_upper f ⟨17,by decide⟩ 22 50 82 hs0 (by decide) (by decide) (by decide)
  have v834:Sat 0x200000000000000020000000000020002000000000 := q7_B_upper f ⟨17,by decide⟩ 26 50 82 hs0 (by decide) (by decide) (by decide)
  have v868:Sat 0x80808800000000 := q7_B_upper f ⟨18,by decide⟩ 17 23 27 hs0 (by decide) (by decide) (by decide)
  have v870:Sat 0x80000000000000808800000000 := q7_B_upper f ⟨18,by decide⟩ 17 23 51 hs0 (by decide) (by decide) (by decide)
  have v873:Sat 0x80000000000080008800000000 := q7_B_upper f ⟨18,by decide⟩ 17 27 51 hs0 (by decide) (by decide) (by decide)
  have v879:Sat 0x80000000000080808000000000 := q7_B_upper f ⟨18,by decide⟩ 23 27 51 hs0 (by decide) (by decide) (by decide)
  have v880:Sat 0x800000000000000000000000000080808000000000 := q7_B_upper f ⟨18,by decide⟩ 23 27 83 hs0 (by decide) (by decide) (by decide)
  have v883:Sat 0x800000000000000080000000000000808000000000 := q7_B_upper f ⟨18,by decide⟩ 23 51 83 hs0 (by decide) (by decide) (by decide)
  have v886:Sat 0x800000000000000080000000000080008000000000 := q7_B_upper f ⟨18,by decide⟩ 27 51 83 hs0 (by decide) (by decide) (by decide)
  have v947:Sat 0xa80800000000 := q7_B_upper f ⟨20,by decide⟩ 22 23 17 hs0 (by decide) (by decide) (by decide)
  have v948:Sat 0x800a80000000000 := q7_B_upper f ⟨20,by decide⟩ 22 23 29 hs0 (by decide) (by decide) (by decide)
  have v949:Sat 0xa80000000800 := q7_B_upper f ⟨20,by decide⟩ 22 23 5 hs0 (by decide) (by decide) (by decide)
  have v950:Sat 0x800000000000000a80000000000 := q7_B_upper f ⟨20,by decide⟩ 22 23 53 hs0 (by decide) (by decide) (by decide)
  have v951:Sat 0x8000000000000000000000000000000a80000000000 := q7_B_upper f ⟨20,by decide⟩ 22 23 85 hs0 (by decide) (by decide) (by decide)
  have v952:Sat 0x800280800000000 := q7_B_upper f ⟨20,by decide⟩ 22 17 29 hs0 (by decide) (by decide) (by decide)
  have v957:Sat 0x800000000000800280000000000 := q7_B_upper f ⟨20,by decide⟩ 22 29 53 hs0 (by decide) (by decide) (by decide)
  have v958:Sat 0x8000000000000000000000000000800280000000000 := q7_B_upper f ⟨20,by decide⟩ 22 29 85 hs0 (by decide) (by decide) (by decide)
  have v961:Sat 0x8000000000000000800000000000000280000000000 := q7_B_upper f ⟨20,by decide⟩ 22 53 85 hs0 (by decide) (by decide) (by decide)
  have v962:Sat 0x800880800000000 := q7_B_upper f ⟨20,by decide⟩ 23 17 29 hs0 (by decide) (by decide) (by decide)
  have v964:Sat 0x800000000000000880800000000 := q7_B_upper f ⟨20,by decide⟩ 23 17 53 hs0 (by decide) (by decide) (by decide)
  have v966:Sat 0x800880000000800 := q7_B_upper f ⟨20,by decide⟩ 23 29 5 hs0 (by decide) (by decide) (by decide)
  have v967:Sat 0x800000000000800880000000000 := q7_B_upper f ⟨20,by decide⟩ 23 29 53 hs0 (by decide) (by decide) (by decide)
  have v968:Sat 0x8000000000000000000000000000800880000000000 := q7_B_upper f ⟨20,by decide⟩ 23 29 85 hs0 (by decide) (by decide) (by decide)
  have v969:Sat 0x800000000000000880000000800 := q7_B_upper f ⟨20,by decide⟩ 23 5 53 hs0 (by decide) (by decide) (by decide)
  have v973:Sat 0x800000000000800080800000000 := q7_B_upper f ⟨20,by decide⟩ 17 29 53 hs0 (by decide) (by decide) (by decide)
  have v978:Sat 0x800000000000800080000000800 := q7_B_upper f ⟨20,by decide⟩ 29 5 53 hs0 (by decide) (by decide) (by decide)
  have v1016:Sat 0x2000000000000002202000000000 := q7_B_upper f ⟨21,by decide⟩ 24 18 54 hs0 (by decide) (by decide) (by decide)
  have v1035:Sat 0x10000000000000001000000000001000241000001000 := q7_B_lower f ⟨21,by decide⟩ 24 [21, 18, 30, 6, 54, 86] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1036:Sat 0x10000000000000001000000000001001240000001000 := q7_B_lower f ⟨21,by decide⟩ 18 [21, 24, 30, 6, 54, 86] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1039:Sat 0x10000000000000000000000000001001241000001000 := q7_B_lower f ⟨21,by decide⟩ 54 [21, 24, 18, 30, 6, 86] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1076:Sat 0x40000000000000004000000000004000844000004000 := q7_B_lower f ⟨22,by decide⟩ 24 [21, 19, 31, 7, 55, 87] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1082:Sat 0x4000000000004001844000004000 := q7_B_lower f ⟨22,by decide⟩ 87 [24, 21, 19, 31, 7, 55] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1085:Sat 0x2a00000020000 := q7_B_upper f ⟨23,by decide⟩ 23 22 8 hs0 (by decide) (by decide) (by decide)
  have v1087:Sat 0x200000000000000000000000000000002a00000000000 := q7_B_upper f ⟨23,by decide⟩ 23 22 88 hs0 (by decide) (by decide) (by decide)
  have v1133:Sat 0x8a8000000000000 := q7_B_upper f ⟨24,by decide⟩ 26 27 29 hs0 (by decide) (by decide) (by decide)
  have v1134:Sat 0xa8000800000000 := q7_B_upper f ⟨24,by decide⟩ 26 27 17 hs0 (by decide) (by decide) (by decide)
  have v1135:Sat 0xa8000000080000 := q7_B_upper f ⟨24,by decide⟩ 26 27 9 hs0 (by decide) (by decide) (by decide)
  have v1136:Sat 0x800000000000000a8000000000000 := q7_B_upper f ⟨24,by decide⟩ 26 27 57 hs0 (by decide) (by decide) (by decide)
  have v1137:Sat 0x8000000000000000000000000000000a8000000000000 := q7_B_upper f ⟨24,by decide⟩ 26 27 89 hs0 (by decide) (by decide) (by decide)
  have v1139:Sat 0x828000000080000 := q7_B_upper f ⟨24,by decide⟩ 26 29 9 hs0 (by decide) (by decide) (by decide)
  have v1140:Sat 0x80000000000000828000000000000 := q7_B_upper f ⟨24,by decide⟩ 26 29 57 hs0 (by decide) (by decide) (by decide)
  have v1141:Sat 0x800000000000000000000000000000828000000000000 := q7_B_upper f ⟨24,by decide⟩ 26 29 89 hs0 (by decide) (by decide) (by decide)
  have v1143:Sat 0x80000000000000028000800000000 := q7_B_upper f ⟨24,by decide⟩ 26 17 57 hs0 (by decide) (by decide) (by decide)
  have v1145:Sat 0x80000000000000028000000080000 := q7_B_upper f ⟨24,by decide⟩ 26 9 57 hs0 (by decide) (by decide) (by decide)
  have v1148:Sat 0x888000800000000 := q7_B_upper f ⟨24,by decide⟩ 27 29 17 hs0 (by decide) (by decide) (by decide)
  have v1149:Sat 0x888000000080000 := q7_B_upper f ⟨24,by decide⟩ 27 29 9 hs0 (by decide) (by decide) (by decide)
  have v1150:Sat 0x80000000000000888000000000000 := q7_B_upper f ⟨24,by decide⟩ 27 29 57 hs0 (by decide) (by decide) (by decide)
  have v1151:Sat 0x800000000000000000000000000000888000000000000 := q7_B_upper f ⟨24,by decide⟩ 27 29 89 hs0 (by decide) (by decide) (by decide)
  have v1153:Sat 0x80000000000000088000800000000 := q7_B_upper f ⟨24,by decide⟩ 27 17 57 hs0 (by decide) (by decide) (by decide)
  have v1155:Sat 0x80000000000000088000000080000 := q7_B_upper f ⟨24,by decide⟩ 27 9 57 hs0 (by decide) (by decide) (by decide)
  have v1200:Sat 0x2220002000000000 := q7_B_upper f ⟨25,by decide⟩ 28 30 18 hs0 (by decide) (by decide) (by decide)
  have v1203:Sat 0x2000000000000000000000000000002220000000000000 := q7_B_upper f ⟨25,by decide⟩ 28 30 90 hs0 (by decide) (by decide) (by decide)
  have v1212:Sat 0x2000000000000000000000000000002020002000000000 := q7_B_upper f ⟨25,by decide⟩ 30 18 90 hs0 (by decide) (by decide) (by decide)
  have v1215:Sat 0x2000000000000000200000000000002020000000000000 := q7_B_upper f ⟨25,by decide⟩ 30 58 90 hs0 (by decide) (by decide) (by decide)
  have v1217:Sat 0x2000000000000000000000000000000020002000200000 := q7_B_upper f ⟨25,by decide⟩ 18 10 90 hs0 (by decide) (by decide) (by decide)
  have v1220:Sat 0x1000000000000000100000000000001120001000100000 := q7_B_lower f ⟨25,by decide⟩ 25 [28, 30, 18, 10, 58, 90] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1221:Sat 0x1000000000000000100000000000001024001000100000 := q7_B_lower f ⟨25,by decide⟩ 28 [25, 30, 18, 10, 58, 90] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1222:Sat 0x1000000000000000100000000000000124001000100000 := q7_B_lower f ⟨25,by decide⟩ 30 [25, 28, 18, 10, 58, 90] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1224:Sat 0x1000000000000000100000000000001124001000000000 := q7_B_lower f ⟨25,by decide⟩ 10 [25, 28, 30, 18, 58, 90] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1262:Sat 0x4000000000000000400000000000004084004000400000 := q7_B_lower f ⟨26,by decide⟩ 28 [25, 31, 19, 11, 59, 91] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1265:Sat 0x4000000000000000400000000000004184000000400000 := q7_B_lower f ⟨26,by decide⟩ 19 [28, 25, 31, 11, 59, 91] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1267:Sat 0x4000000000000000000000000000004184004000400000 := q7_B_lower f ⟨26,by decide⟩ 59 [28, 25, 31, 19, 11, 91] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1268:Sat 0x400000000000004184004000400000 := q7_B_lower f ⟨26,by decide⟩ 91 [28, 25, 31, 19, 11, 59] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1270:Sat 0x2a0020000000000 := q7_B_upper f ⟨27,by decide⟩ 27 26 20 hs0 (by decide) (by decide) (by decide)
  have v1273:Sat 0x200000000000000000000000000000002a0000000000000 := q7_B_upper f ⟨27,by decide⟩ 27 26 92 hs0 (by decide) (by decide) (by decide)
  have v1332:Sat 0x80000000000000000000000000000002800000008000000 := q7_B_upper f ⟨28,by decide⟩ 30 13 93 hs0 (by decide) (by decide) (by decide)
  have v1342:Sat 0x80000000000000000000000000000008800000008000000 := q7_B_upper f ⟨28,by decide⟩ 31 13 93 hs0 (by decide) (by decide) (by decide)
  have v1348:Sat 0x80000000000000000000000000000000808000008000000 := q7_B_upper f ⟨28,by decide⟩ 25 13 93 hs0 (by decide) (by decide) (by decide)
  have v1351:Sat 0x80000000000000000000000000000000800080008000000 := q7_B_upper f ⟨28,by decide⟩ 21 13 93 hs0 (by decide) (by decide) (by decide)
  have v1353:Sat 0x80000000000000008000000000000000800000008000000 := q7_B_upper f ⟨28,by decide⟩ 13 61 93 hs0 (by decide) (by decide) (by decide)
  have v1354:Sat 0x40000000000000004000000000000004804040004000000 := q7_B_lower f ⟨28,by decide⟩ 30 [31, 25, 21, 13, 61, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1355:Sat 0x40000000000000004000000000000001804040004000000 := q7_B_lower f ⟨28,by decide⟩ 31 [30, 25, 21, 13, 61, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1356:Sat 0x40000000000000004000000000000005800040004000000 := q7_B_lower f ⟨28,by decide⟩ 25 [30, 31, 21, 13, 61, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1357:Sat 0x40000000000000004000000000000005804000004000000 := q7_B_lower f ⟨28,by decide⟩ 21 [30, 31, 25, 13, 61, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1358:Sat 0x40000000000000004000000000000005804040000000000 := q7_B_lower f ⟨28,by decide⟩ 13 [30, 31, 25, 21, 61, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1359:Sat 0x40000000000000000000000000000005804040004000000 := q7_B_lower f ⟨28,by decide⟩ 61 [30, 31, 25, 21, 13, 93] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1360:Sat 0x4000000000000005804040004000000 := q7_B_lower f ⟨28,by decide⟩ 93 [30, 31, 25, 21, 13, 61] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1361:Sat 0x22820000000000000 := q7_B_upper f ⟨29,by decide⟩ 29 32 26 hs0 (by decide) (by decide) (by decide)
  have v1366:Sat 0x2820200000000000 := q7_B_upper f ⟨29,by decide⟩ 29 26 22 hs0 (by decide) (by decide) (by decide)
  have v1367:Sat 0x2820000020000000 := q7_B_upper f ⟨29,by decide⟩ 29 26 14 hs0 (by decide) (by decide) (by decide)
  have v1368:Sat 0x20000000000000002820000000000000 := q7_B_upper f ⟨29,by decide⟩ 29 26 62 hs0 (by decide) (by decide) (by decide)
  have v1370:Sat 0x2800200020000000 := q7_B_upper f ⟨29,by decide⟩ 29 22 14 hs0 (by decide) (by decide) (by decide)
  have v1386:Sat 0x2020200020000000 := q7_B_upper f ⟨29,by decide⟩ 26 22 14 hs0 (by decide) (by decide) (by decide)
  have v1388:Sat 0x200000000000000000000000000000002020200000000000 := q7_B_upper f ⟨29,by decide⟩ 26 22 94 hs0 (by decide) (by decide) (by decide)
  have v1390:Sat 0x200000000000000000000000000000002020000020000000 := q7_B_upper f ⟨29,by decide⟩ 26 14 94 hs0 (by decide) (by decide) (by decide)
  have v1393:Sat 0x200000000000000000000000000000002000200020000000 := q7_B_upper f ⟨29,by decide⟩ 22 14 94 hs0 (by decide) (by decide) (by decide)
  have v1412:Sat 0x28800800000000000 := q7_B_upper f ⟨30,by decide⟩ 32 29 23 hs0 (by decide) (by decide) (by decide)
  have v1426:Sat 0x8880800000000000 := q7_B_upper f ⟨30,by decide⟩ 29 27 23 hs0 (by decide) (by decide) (by decide)
  have v1427:Sat 0x8880000080000000 := q7_B_upper f ⟨30,by decide⟩ 29 27 15 hs0 (by decide) (by decide) (by decide)
  have v1429:Sat 0x800000000000000000000000000000008880000000000000 := q7_B_upper f ⟨30,by decide⟩ 29 27 95 hs0 (by decide) (by decide) (by decide)
  have v1430:Sat 0x8800800080000000 := q7_B_upper f ⟨30,by decide⟩ 29 23 15 hs0 (by decide) (by decide) (by decide)
  have v1434:Sat 0x800000000000000000000000000000008800000080000000 := q7_B_upper f ⟨30,by decide⟩ 29 15 95 hs0 (by decide) (by decide) (by decide)
  have v1436:Sat 0x8080800080000000 := q7_B_upper f ⟨30,by decide⟩ 27 23 15 hs0 (by decide) (by decide) (by decide)
  have v1443:Sat 0x800000000000000000000000000000008000800080000000 := q7_B_upper f ⟨30,by decide⟩ 23 15 95 hs0 (by decide) (by decide) (by decide)
  have v1543:Sat 0x4000000000000000000000004000404580000000000000000 := q7_B_lower f ⟨32,by decide⟩ 1 [34, 35, 37, 41, 49, 97] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1550:Sat 0x2020280000000000000000 := q7_B_upper f ⟨33,by decide⟩ 33 38 42 hs0 (by decide) (by decide) (by decide)
  have v1551:Sat 0x20000020280000000000000000 := q7_B_upper f ⟨33,by decide⟩ 33 38 50 hs0 (by decide) (by decide) (by decide)
  have v1570:Sat 0x20002020200000000000000000 := q7_B_upper f ⟨33,by decide⟩ 38 42 50 hs0 (by decide) (by decide) (by decide)
  have v1572:Sat 0x20000000000000000000000000002020200000000000000000 := q7_B_upper f ⟨33,by decide⟩ 38 42 98 hs0 (by decide) (by decide) (by decide)
  have v1574:Sat 0x20000000000000000000000020000020200000000000000000 := q7_B_upper f ⟨33,by decide⟩ 38 50 98 hs0 (by decide) (by decide) (by decide)
  have v1577:Sat 0x20000000000000000000000020002000200000000000000000 := q7_B_upper f ⟨33,by decide⟩ 42 50 98 hs0 (by decide) (by decide) (by decide)
  have v1616:Sat 0x80008000880000000000000000 := q7_B_upper f ⟨34,by decide⟩ 33 43 51 hs0 (by decide) (by decide) (by decide)
  have v1624:Sat 0x80000000000000000000000000008080800000000000000000 := q7_B_upper f ⟨34,by decide⟩ 39 43 99 hs0 (by decide) (by decide) (by decide)
  have v1626:Sat 0x80000000000000000000000080000080800000000000000000 := q7_B_upper f ⟨34,by decide⟩ 39 51 99 hs0 (by decide) (by decide) (by decide)
  have v1629:Sat 0x80000000000000000000000080008000800000000000000000 := q7_B_upper f ⟨34,by decide⟩ 43 51 99 hs0 (by decide) (by decide) (by decide)
  have v1693:Sat 0x8000000a8000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 39 53 hs0 (by decide) (by decide) (by decide)
  have v1696:Sat 0x80028080000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 33 45 hs0 (by decide) (by decide) (by decide)
  have v1697:Sat 0x800000028080000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 33 53 hs0 (by decide) (by decide) (by decide)
  have v1700:Sat 0x800080028000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 45 53 hs0 (by decide) (by decide) (by decide)
  have v1701:Sat 0x80028000000000000000800 := q7_B_upper f ⟨36,by decide⟩ 38 45 5 hs0 (by decide) (by decide) (by decide)
  have v1702:Sat 0x800000000000000000000000000080028000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 45 101 hs0 (by decide) (by decide) (by decide)
  have v1703:Sat 0x800000028000000000000000800 := q7_B_upper f ⟨36,by decide⟩ 38 53 5 hs0 (by decide) (by decide) (by decide)
  have v1704:Sat 0x800000000000000000000000800000028000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 38 53 101 hs0 (by decide) (by decide) (by decide)
  have v1707:Sat 0x800000088080000000000000000 := q7_B_upper f ⟨36,by decide⟩ 39 33 53 hs0 (by decide) (by decide) (by decide)
  have v1712:Sat 0x800000000000000000000000000080088000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 39 45 101 hs0 (by decide) (by decide) (by decide)
  have v1713:Sat 0x800000088000000000000000800 := q7_B_upper f ⟨36,by decide⟩ 39 53 5 hs0 (by decide) (by decide) (by decide)
  have v1714:Sat 0x800000000000000000000000800000088000000000000000000 := q7_B_upper f ⟨36,by decide⟩ 39 53 101 hs0 (by decide) (by decide) (by decide)
  have v1716:Sat 0x800080008080000000000000000 := q7_B_upper f ⟨36,by decide⟩ 33 45 53 hs0 (by decide) (by decide) (by decide)
  have v1722:Sat 0x800080008000000000000000800 := q7_B_upper f ⟨36,by decide⟩ 45 53 5 hs0 (by decide) (by decide) (by decide)
  have v1780:Sat 0x1000000000000000000000001000100124000000000000001000 := q7_B_lower f ⟨37,by decide⟩ 34 [37, 40, 46, 54, 6, 102] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1782:Sat 0x1000000000000000000000000000100124100000000000001000 := q7_B_lower f ⟨37,by decide⟩ 54 [37, 40, 34, 46, 6, 102] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1783:Sat 0x1000000000000000000000001000100124100000000000000000 := q7_B_lower f ⟨37,by decide⟩ 6 [37, 40, 34, 46, 54, 102] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1877:Sat 0x8a800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 43 45 hs0 (by decide) (by decide) (by decide)
  have v1878:Sat 0xa800080000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 43 33 hs0 (by decide) (by decide) (by decide)
  have v1879:Sat 0x8000000a800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 43 57 hs0 (by decide) (by decide) (by decide)
  have v1880:Sat 0xa800000000000000080000 := q7_B_upper f ⟨40,by decide⟩ 42 43 9 hs0 (by decide) (by decide) (by decide)
  have v1881:Sat 0x8000000000000000000000000000000a800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 43 105 hs0 (by decide) (by decide) (by decide)
  have v1882:Sat 0x82800080000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 45 33 hs0 (by decide) (by decide) (by decide)
  have v1883:Sat 0x80000082800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 45 57 hs0 (by decide) (by decide) (by decide)
  have v1884:Sat 0x82800000000000000080000 := q7_B_upper f ⟨40,by decide⟩ 42 45 9 hs0 (by decide) (by decide) (by decide)
  have v1885:Sat 0x80000000000000000000000000000082800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 45 105 hs0 (by decide) (by decide) (by decide)
  have v1886:Sat 0x80000002800080000000000000000 := q7_B_upper f ⟨40,by decide⟩ 42 33 57 hs0 (by decide) (by decide) (by decide)
  have v1889:Sat 0x80000002800000000000000080000 := q7_B_upper f ⟨40,by decide⟩ 42 57 9 hs0 (by decide) (by decide) (by decide)
  have v1893:Sat 0x80000088800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 43 45 57 hs0 (by decide) (by decide) (by decide)
  have v1894:Sat 0x88800000000000000080000 := q7_B_upper f ⟨40,by decide⟩ 43 45 9 hs0 (by decide) (by decide) (by decide)
  have v1895:Sat 0x80000000000000000000000000000088800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 43 45 105 hs0 (by decide) (by decide) (by decide)
  have v1902:Sat 0x80000080800080000000000000000 := q7_B_upper f ⟨40,by decide⟩ 45 33 57 hs0 (by decide) (by decide) (by decide)
  have v1905:Sat 0x80000080800000000000000080000 := q7_B_upper f ⟨40,by decide⟩ 45 57 9 hs0 (by decide) (by decide) (by decide)
  have v1906:Sat 0x80000000000000000000000080000080800000000000000000000 := q7_B_upper f ⟨40,by decide⟩ 45 57 105 hs0 (by decide) (by decide) (by decide)
  have v1965:Sat 0x100000000000000000000000100000102400100000000000100000 := q7_B_lower f ⟨41,by decide⟩ 44 [41, 46, 34, 58, 10, 106] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1970:Sat 0x100000112400100000000000100000 := q7_B_lower f ⟨41,by decide⟩ 106 [41, 44, 46, 34, 58, 10] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2000:Sat 0x800000000000000000000000800000808000000000000000000000 := q7_B_upper f ⟨42,by decide⟩ 47 59 107 hs0 (by decide) (by decide) (by decide)
  have v2014:Sat 0x2a002000000000000000000 := q7_B_upper f ⟨43,by decide⟩ 43 42 36 hs0 (by decide) (by decide) (by decide)
  have v2016:Sat 0x2a000000000000002000000 := q7_B_upper f ⟨43,by decide⟩ 43 42 12 hs0 (by decide) (by decide) (by decide)
  have v2098:Sat 0x4000000000000000000000004000000480404000000000004000000 := q7_B_lower f ⟨44,by decide⟩ 46 [47, 41, 37, 61, 13, 109] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2099:Sat 0x4000000000000000000000004000000180404000000000004000000 := q7_B_lower f ⟨44,by decide⟩ 47 [46, 41, 37, 61, 13, 109] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2100:Sat 0x4000000000000000000000004000000580004000000000004000000 := q7_B_lower f ⟨44,by decide⟩ 41 [46, 47, 37, 61, 13, 109] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2103:Sat 0x4000000000000000000000004000000580404000000000000000000 := q7_B_lower f ⟨44,by decide⟩ 13 [46, 47, 41, 37, 61, 109] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2106:Sat 0x2280020000000000000000000 := q7_B_upper f ⟨45,by decide⟩ 45 48 38 hs0 (by decide) (by decide) (by decide)
  have v2110:Sat 0x282020000000000000000000 := q7_B_upper f ⟨45,by decide⟩ 45 42 38 hs0 (by decide) (by decide) (by decide)
  have v2112:Sat 0x282000000000000020000000 := q7_B_upper f ⟨45,by decide⟩ 45 42 14 hs0 (by decide) (by decide) (by decide)
  have v2114:Sat 0x20000000280020000000000000000000 := q7_B_upper f ⟨45,by decide⟩ 45 38 62 hs0 (by decide) (by decide) (by decide)
  have v2115:Sat 0x280020000000000020000000 := q7_B_upper f ⟨45,by decide⟩ 45 38 14 hs0 (by decide) (by decide) (by decide)
  have v2155:Sat 0x2888000000000000000000000 := q7_B_upper f ⟨46,by decide⟩ 48 45 43 hs0 (by decide) (by decide) (by decide)
  have v2158:Sat 0x2880000000000000080000000 := q7_B_upper f ⟨46,by decide⟩ 48 45 15 hs0 (by decide) (by decide) (by decide)
  have v2172:Sat 0x888000000000000080000000 := q7_B_upper f ⟨46,by decide⟩ 45 43 15 hs0 (by decide) (by decide) (by decide)
  have v2182:Sat 0x80000000000000000000000000000000808080000000000000000000 := q7_B_upper f ⟨46,by decide⟩ 43 39 111 hs0 (by decide) (by decide) (by decide)
  have v2185:Sat 0x80000000000000000000000000000000808000000000000080000000 := q7_B_upper f ⟨46,by decide⟩ 43 15 111 hs0 (by decide) (by decide) (by decide)
  have v2188:Sat 0x80000000000000000000000000000000800080000000000080000000 := q7_B_upper f ⟨46,by decide⟩ 39 15 111 hs0 (by decide) (by decide) (by decide)
  have v2247:Sat 0x8a8000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 51 53 hs0 (by decide) (by decide) (by decide)
  have v2248:Sat 0x800a8000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 51 57 hs0 (by decide) (by decide) (by decide)
  have v2249:Sat 0xa8000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 51 33 hs0 (by decide) (by decide) (by decide)
  have v2251:Sat 0x8000000000000000000000000000000a8000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 51 113 hs0 (by decide) (by decide) (by decide)
  have v2252:Sat 0x80828000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 53 57 hs0 (by decide) (by decide) (by decide)
  have v2253:Sat 0x828000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 53 33 hs0 (by decide) (by decide) (by decide)
  have v2254:Sat 0x828000000000000000800000000 := q7_B_upper f ⟨48,by decide⟩ 50 53 17 hs0 (by decide) (by decide) (by decide)
  have v2255:Sat 0x800000000000000000000000000000828000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 53 113 hs0 (by decide) (by decide) (by decide)
  have v2256:Sat 0x80028000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 50 57 33 hs0 (by decide) (by decide) (by decide)
  have v2257:Sat 0x80028000000000000000800000000 := q7_B_upper f ⟨48,by decide⟩ 50 57 17 hs0 (by decide) (by decide) (by decide)
  have v2262:Sat 0x80888000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 51 53 57 hs0 (by decide) (by decide) (by decide)
  have v2263:Sat 0x888000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 51 53 33 hs0 (by decide) (by decide) (by decide)
  have v2264:Sat 0x888000000000000000800000000 := q7_B_upper f ⟨48,by decide⟩ 51 53 17 hs0 (by decide) (by decide) (by decide)
  have v2265:Sat 0x800000000000000000000000000000888000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 51 53 113 hs0 (by decide) (by decide) (by decide)
  have v2266:Sat 0x80088000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 51 57 33 hs0 (by decide) (by decide) (by decide)
  have v2267:Sat 0x80088000000000000000800000000 := q7_B_upper f ⟨48,by decide⟩ 51 57 17 hs0 (by decide) (by decide) (by decide)
  have v2268:Sat 0x800000000000000000000000000080088000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 51 57 113 hs0 (by decide) (by decide) (by decide)
  have v2272:Sat 0x80808000000080000000000000000 := q7_B_upper f ⟨48,by decide⟩ 53 57 33 hs0 (by decide) (by decide) (by decide)
  have v2273:Sat 0x80808000000000000000800000000 := q7_B_upper f ⟨48,by decide⟩ 53 57 17 hs0 (by decide) (by decide) (by decide)
  have v2274:Sat 0x800000000000000000000000000080808000000000000000000000000 := q7_B_upper f ⟨48,by decide⟩ 53 57 113 hs0 (by decide) (by decide) (by decide)
  have v2334:Sat 0x1000000000000000000000000000101120000000100000001000000000 := q7_B_lower f ⟨49,by decide⟩ 49 [52, 54, 58, 34, 18, 114] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2335:Sat 0x1000000000000000000000000000101024000000100000001000000000 := q7_B_lower f ⟨49,by decide⟩ 52 [49, 54, 58, 34, 18, 114] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2337:Sat 0x1000000000000000000000000000001124000000100000001000000000 := q7_B_lower f ⟨49,by decide⟩ 58 [49, 52, 54, 34, 18, 114] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2338:Sat 0x1000000000000000000000000000101124000000000000001000000000 := q7_B_lower f ⟨49,by decide⟩ 34 [49, 52, 54, 58, 18, 114] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2339:Sat 0x1000000000000000000000000000101124000000100000000000000000 := q7_B_lower f ⟨49,by decide⟩ 18 [49, 52, 54, 58, 34, 114] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2349:Sat 0x8000000000000000000000000000008280000000000000000000000000 := q7_B_upper f ⟨50,by decide⟩ 52 55 115 hs0 (by decide) (by decide) (by decide)
  have v2352:Sat 0x8000000000000000000000000000800280000000000000000000000000 := q7_B_upper f ⟨50,by decide⟩ 52 59 115 hs0 (by decide) (by decide) (by decide)
  have v2355:Sat 0x8000000000000000000000000000000280000000000000008000000000 := q7_B_upper f ⟨50,by decide⟩ 52 19 115 hs0 (by decide) (by decide) (by decide)
  have v2359:Sat 0x8000000000000000000000000000008088000000000000000000000000 := q7_B_upper f ⟨50,by decide⟩ 49 55 115 hs0 (by decide) (by decide) (by decide)
  have v2368:Sat 0x8000000000000000000000000000808080000000000000000000000000 := q7_B_upper f ⟨50,by decide⟩ 55 59 115 hs0 (by decide) (by decide) (by decide)
  have v2373:Sat 0x8000000000000000000000000000800080000000800000000000000000 := q7_B_upper f ⟨50,by decide⟩ 59 35 115 hs0 (by decide) (by decide) (by decide)
  have v2376:Sat 0x4000000000000000000000000000404084000000400000004000000000 := q7_B_lower f ⟨50,by decide⟩ 52 [49, 55, 59, 35, 19, 115] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2377:Sat 0x4000000000000000000000000000404180000000400000004000000000 := q7_B_lower f ⟨50,by decide⟩ 49 [52, 55, 59, 35, 19, 115] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2385:Sat 0x2a0000002000000000000000000 := q7_B_upper f ⟨51,by decide⟩ 51 50 36 hs0 (by decide) (by decide) (by decide)
  have v2386:Sat 0x2a0000000000000020000000000 := q7_B_upper f ⟨51,by decide⟩ 51 50 20 hs0 (by decide) (by decide) (by decide)
  have v2387:Sat 0x200000000000000000000000000000002a0000000000000000000000000 := q7_B_upper f ⟨51,by decide⟩ 51 50 116 hs0 (by decide) (by decide) (by decide)
  have v2396:Sat 0x20000000000000000000000000000000280000002000000000000000000 := q7_B_upper f ⟨51,by decide⟩ 51 36 116 hs0 (by decide) (by decide) (by decide)
  have v2397:Sat 0x20000000000000000000000000000000280000000000000020000000000 := q7_B_upper f ⟨51,by decide⟩ 51 20 116 hs0 (by decide) (by decide) (by decide)
  have v2468:Sat 0x40000000000000000000000000004004804000004000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 54 [55, 49, 61, 37, 21, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2469:Sat 0x40000000000000000000000000004001804000004000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 55 [54, 49, 61, 37, 21, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2470:Sat 0x40000000000000000000000000004005800000004000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 49 [54, 55, 61, 37, 21, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2471:Sat 0x40000000000000000000000000000005804000004000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 61 [54, 55, 49, 37, 21, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2472:Sat 0x40000000000000000000000000004005804000000000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 37 [54, 55, 49, 61, 21, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2473:Sat 0x40000000000000000000000000004005804000004000000000000000000 := q7_B_lower f ⟨52,by decide⟩ 21 [54, 55, 49, 61, 37, 117] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2474:Sat 0x4005804000004000000040000000000 := q7_B_lower f ⟨52,by decide⟩ 117 [54, 55, 49, 61, 37, 21] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2477:Sat 0x22800000020000000000000000000 := q7_B_upper f ⟨53,by decide⟩ 53 56 38 hs0 (by decide) (by decide) (by decide)
  have v2481:Sat 0x2820000020000000000000000000 := q7_B_upper f ⟨53,by decide⟩ 53 50 38 hs0 (by decide) (by decide) (by decide)
  have v2482:Sat 0x2820000000000000200000000000 := q7_B_upper f ⟨53,by decide⟩ 53 50 22 hs0 (by decide) (by decide) (by decide)
  have v2483:Sat 0x200000000000000000000000000000002820000000000000000000000000 := q7_B_upper f ⟨53,by decide⟩ 53 50 118 hs0 (by decide) (by decide) (by decide)
  have v2487:Sat 0x2800000020000000200000000000 := q7_B_upper f ⟨53,by decide⟩ 53 38 22 hs0 (by decide) (by decide) (by decide)
  have v2503:Sat 0x2020000020000000200000000000 := q7_B_upper f ⟨53,by decide⟩ 50 38 22 hs0 (by decide) (by decide) (by decide)
  have v2504:Sat 0x200000000000000000000000000000002020000020000000000000000000 := q7_B_upper f ⟨53,by decide⟩ 50 38 118 hs0 (by decide) (by decide) (by decide)
  have v2528:Sat 0x28800000000000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 56 53 23 hs0 (by decide) (by decide) (by decide)
  have v2542:Sat 0x8880000000000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 53 51 23 hs0 (by decide) (by decide) (by decide)
  have v2543:Sat 0x800000000000000000000000000000008880000000000000000000000000 := q7_B_upper f ⟨54,by decide⟩ 53 51 119 hs0 (by decide) (by decide) (by decide)
  have v2545:Sat 0x80008800000000000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 53 63 23 hs0 (by decide) (by decide) (by decide)
  have v2547:Sat 0x8800000080000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 53 39 23 hs0 (by decide) (by decide) (by decide)
  have v2548:Sat 0x800000000000000000000000000000008800000080000000000000000000 := q7_B_upper f ⟨54,by decide⟩ 53 39 119 hs0 (by decide) (by decide) (by decide)
  have v2553:Sat 0x8080000080000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 51 39 23 hs0 (by decide) (by decide) (by decide)
  have v2554:Sat 0x800000000000000000000000000000008080000080000000000000000000 := q7_B_upper f ⟨54,by decide⟩ 51 39 119 hs0 (by decide) (by decide) (by decide)
  have v2555:Sat 0x800000000000000000000000000000008080000000000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 51 23 119 hs0 (by decide) (by decide) (by decide)
  have v2559:Sat 0x800000000000000000000000000000008000000080000000800000000000 := q7_B_upper f ⟨54,by decide⟩ 39 23 119 hs0 (by decide) (by decide) (by decide)
  have v2652:Sat 0x4000000000000000000000000000004480004000400000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 58 [59, 61, 49, 41, 25, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2653:Sat 0x4000000000000000000000000000004180004000400000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 59 [58, 61, 49, 41, 25, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2654:Sat 0x4000000000000000000000000000000580004000400000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 61 [58, 59, 49, 41, 25, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2655:Sat 0x4000000000000000000000000000004580000000400000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 49 [58, 59, 61, 41, 25, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2656:Sat 0x4000000000000000000000000000004580004000000000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 41 [58, 59, 61, 49, 25, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2657:Sat 0x4000000000000000000000000000004580004000400000000000000000000 := q7_B_lower f ⟨56,by decide⟩ 25 [58, 59, 61, 49, 41, 121] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2658:Sat 0x4580004000400000004000000000000 := q7_B_lower f ⟨56,by decide⟩ 121 [58, 59, 61, 49, 41, 25] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2662:Sat 0x2280000000000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 60 26 hs0 (by decide) (by decide) (by decide)
  have v2666:Sat 0x20280000000000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 62 26 hs0 (by decide) (by decide) (by decide)
  have v2668:Sat 0x280020002000000000000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 50 42 hs0 (by decide) (by decide) (by decide)
  have v2669:Sat 0x280020000000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 50 26 hs0 (by decide) (by decide) (by decide)
  have v2671:Sat 0x280000002000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 42 26 hs0 (by decide) (by decide) (by decide)
  have v2673:Sat 0x20000000000000000000000000000000280000000000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 57 26 122 hs0 (by decide) (by decide) (by decide)
  have v2690:Sat 0x200020002000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 50 42 26 hs0 (by decide) (by decide) (by decide)
  have v2691:Sat 0x20000000000000000000000000000000200020002000000000000000000000 := q7_B_upper f ⟨57,by decide⟩ 50 42 122 hs0 (by decide) (by decide) (by decide)
  have v2692:Sat 0x20000000000000000000000000000000200020000000000020000000000000 := q7_B_upper f ⟨57,by decide⟩ 50 26 122 hs0 (by decide) (by decide) (by decide)
  have v2711:Sat 0x2880000008000000000000000000000 := q7_B_upper f ⟨58,by decide⟩ 60 57 43 hs0 (by decide) (by decide) (by decide)
  have v2725:Sat 0x80880000008000000000000000000000 := q7_B_upper f ⟨58,by decide⟩ 57 63 43 hs0 (by decide) (by decide) (by decide)
  have v2728:Sat 0x880080008000000000000000000000 := q7_B_upper f ⟨58,by decide⟩ 57 51 43 hs0 (by decide) (by decide) (by decide)
  have v2729:Sat 0x880080000000000080000000000000 := q7_B_upper f ⟨58,by decide⟩ 57 51 27 hs0 (by decide) (by decide) (by decide)
  have v2733:Sat 0x80000000000000000000000000000000880000000000000080000000000000 := q7_B_upper f ⟨58,by decide⟩ 57 27 123 hs0 (by decide) (by decide) (by decide)
  have v2740:Sat 0x800080008000000080000000000000 := q7_B_upper f ⟨58,by decide⟩ 51 43 27 hs0 (by decide) (by decide) (by decide)
  have v2741:Sat 0x80000000000000000000000000000000800080008000000000000000000000 := q7_B_upper f ⟨58,by decide⟩ 51 43 123 hs0 (by decide) (by decide) (by decide)
  have v2742:Sat 0x80000000000000000000000000000000800080000000000080000000000000 := q7_B_upper f ⟨58,by decide⟩ 51 27 123 hs0 (by decide) (by decide) (by decide)
  have v2743:Sat 0x80000000000000000000000000000000800000008000000080000000000000 := q7_B_upper f ⟨58,by decide⟩ 43 27 123 hs0 (by decide) (by decide) (by decide)
  have v2759:Sat 0x202a00000000000000000000000000000 := q7_B_upper f ⟨59,by decide⟩ 59 58 64 hs0 (by decide) (by decide) (by decide)
  have v2764:Sat 0x202800200000000000000000000000000 := q7_B_upper f ⟨59,by decide⟩ 59 64 52 hs0 (by decide) (by decide) (by decide)
  have v2826:Sat 0x8080800080000000000000000000000 := q7_B_upper f ⟨60,by decide⟩ 57 53 45 hs0 (by decide) (by decide) (by decide)
  have v2827:Sat 0x8080800000000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 57 53 29 hs0 (by decide) (by decide) (by decide)
  have v2829:Sat 0x8080000080000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 57 45 29 hs0 (by decide) (by decide) (by decide)
  have v2830:Sat 0x800000000000000000000000000000008080000080000000000000000000000 := q7_B_upper f ⟨60,by decide⟩ 57 45 125 hs0 (by decide) (by decide) (by decide)
  have v2831:Sat 0x800000000000000000000000000000008080000000000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 57 29 125 hs0 (by decide) (by decide) (by decide)
  have v2832:Sat 0x8000800080000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 53 45 29 hs0 (by decide) (by decide) (by decide)
  have v2833:Sat 0x800000000000000000000000000000008000800080000000000000000000000 := q7_B_upper f ⟨60,by decide⟩ 53 45 125 hs0 (by decide) (by decide) (by decide)
  have v2834:Sat 0x800000000000000000000000000000008000800000000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 53 29 125 hs0 (by decide) (by decide) (by decide)
  have v2835:Sat 0x800000000000000000000000000000008000000080000000800000000000000 := q7_B_upper f ⟨60,by decide⟩ 45 29 125 hs0 (by decide) (by decide) (by decide)
  have v3010:Sat 0x8080800000000000000000000000000000008 := q7_B_upper f ⟨64,by decide⟩ 69 73 1 hs0 (by decide) (by decide) (by decide)
  have v3012:Sat 0x80000080800000000000000000000000000000008 := q7_B_upper f ⟨64,by decide⟩ 69 81 1 hs0 (by decide) (by decide) (by decide)
  have v3013:Sat 0x8000000000000080800000000000000000000000000000008 := q7_B_upper f ⟨64,by decide⟩ 69 97 1 hs0 (by decide) (by decide) (by decide)
  have v3016:Sat 0x8000000000008000800000000000000000000000000000008 := q7_B_upper f ⟨64,by decide⟩ 73 97 1 hs0 (by decide) (by decide) (by decide)
  have v3148:Sat 0x202020000000000000000000000000000000200 := q7_B_upper f ⟨67,by decide⟩ 72 76 4 hs0 (by decide) (by decide) (by decide)
  have v3150:Sat 0x2000002020000000000000000000000000000000200 := q7_B_upper f ⟨67,by decide⟩ 72 84 4 hs0 (by decide) (by decide) (by decide)
  have v3153:Sat 0x2000200020000000000000000000000000000000200 := q7_B_upper f ⟨67,by decide⟩ 76 84 4 hs0 (by decide) (by decide) (by decide)
  have v3154:Sat 0x200000000000200020000000000000000000000000000000200 := q7_B_upper f ⟨67,by decide⟩ 76 100 4 hs0 (by decide) (by decide) (by decide)
  have v3173:Sat 0xa80800000000000000000000000000000000 := q7_B_upper f ⟨68,by decide⟩ 70 71 65 hs0 (by decide) (by decide) (by decide)
  have v3190:Sat 0x800000000000000880800000000000000000000000000000000 := q7_B_upper f ⟨68,by decide⟩ 71 65 101 hs0 (by decide) (by decide) (by decide)
  have v3210:Sat 0x400000004000400580000000000000000000000000000000400 := q7_B_lower f ⟨68,by decide⟩ 65 [70, 71, 77, 85, 101, 5] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3217:Sat 0x20000002280000000000000000000000000000000000 := q7_B_upper f ⟨69,by decide⟩ 69 72 86 hs0 (by decide) (by decide) (by decide)
  have v3224:Sat 0x20002000280000000000000000000000000000000000 := q7_B_upper f ⟨69,by decide⟩ 69 78 86 hs0 (by decide) (by decide) (by decide)
  have v3226:Sat 0x2000280000000000000000000000000000002000 := q7_B_upper f ⟨69,by decide⟩ 69 78 6 hs0 (by decide) (by decide) (by decide)
  have v3234:Sat 0x20002002200000000000000000000000000000000000 := q7_B_upper f ⟨69,by decide⟩ 72 78 86 hs0 (by decide) (by decide) (by decide)
  have v3246:Sat 0x2000000020002000200000000000000000000000000000000000 := q7_B_upper f ⟨69,by decide⟩ 78 86 102 hs0 (by decide) (by decide) (by decide)
  have v3247:Sat 0x20002000200000000000000000000000000000002000 := q7_B_upper f ⟨69,by decide⟩ 78 86 6 hs0 (by decide) (by decide) (by decide)
  have v3248:Sat 0x2000000000002000200000000000000000000000000000002000 := q7_B_upper f ⟨69,by decide⟩ 78 102 6 hs0 (by decide) (by decide) (by decide)
  have v3249:Sat 0x2000000020000000200000000000000000000000000000002000 := q7_B_upper f ⟨69,by decide⟩ 86 102 6 hs0 (by decide) (by decide) (by decide)
  have v3268:Sat 0x8002880000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 72 69 79 hs0 (by decide) (by decide) (by decide)
  have v3277:Sat 0x8000000000008002800000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 72 79 103 hs0 (by decide) (by decide) (by decide)
  have v3279:Sat 0x8000000080000002800000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 72 87 103 hs0 (by decide) (by decide) (by decide)
  have v3287:Sat 0x8000000000008000880000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 69 79 103 hs0 (by decide) (by decide) (by decide)
  have v3289:Sat 0x8000000080000000880000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 69 87 103 hs0 (by decide) (by decide) (by decide)
  have v3298:Sat 0x8000000080008000800000000000000000000000000000000000 := q7_B_upper f ⟨70,by decide⟩ 79 87 103 hs0 (by decide) (by decide) (by decide)
  have v3299:Sat 0x80008000800000000000000000000000000000008000 := q7_B_upper f ⟨70,by decide⟩ 79 87 7 hs0 (by decide) (by decide) (by decide)
  have v3300:Sat 0x8000000000008000800000000000000000000000000000008000 := q7_B_upper f ⟨70,by decide⟩ 79 103 7 hs0 (by decide) (by decide) (by decide)
  have v3301:Sat 0x8000000080000000800000000000000000000000000000008000 := q7_B_upper f ⟨70,by decide⟩ 87 103 7 hs0 (by decide) (by decide) (by decide)
  have v3319:Sat 0x2a20000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 71 70 68 hs0 (by decide) (by decide) (by decide)
  have v3324:Sat 0x20002820000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 71 68 80 hs0 (by decide) (by decide) (by decide)
  have v3326:Sat 0x20000000000000002820000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 71 68 104 hs0 (by decide) (by decide) (by decide)
  have v3335:Sat 0x200000002220000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 70 68 88 hs0 (by decide) (by decide) (by decide)
  have v3336:Sat 0x20000000000000002220000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 70 68 104 hs0 (by decide) (by decide) (by decide)
  have v3345:Sat 0x20000000000020002020000000000000000000000000000000000 := q7_B_upper f ⟨71,by decide⟩ 68 80 104 hs0 (by decide) (by decide) (by decide)
  have v3399:Sat 0x40000000400000458000000000000000000000000000000040000 := q7_B_lower f ⟨72,by decide⟩ 65 [74, 75, 77, 89, 105, 9] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3409:Sat 0x2000002028000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 73 78 90 hs0 (by decide) (by decide) (by decide)
  have v3410:Sat 0x200000000000002028000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 73 78 106 hs0 (by decide) (by decide) (by decide)
  have v3415:Sat 0x200000002000000028000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 73 90 106 hs0 (by decide) (by decide) (by decide)
  have v3419:Sat 0x2000002220000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 76 78 90 hs0 (by decide) (by decide) (by decide)
  have v3420:Sat 0x200000000000002220000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 76 78 106 hs0 (by decide) (by decide) (by decide)
  have v3425:Sat 0x200000002000000220000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 76 90 106 hs0 (by decide) (by decide) (by decide)
  have v3431:Sat 0x200000002000002020000000000000000000000000000000000000 := q7_B_upper f ⟨73,by decide⟩ 78 90 106 hs0 (by decide) (by decide) (by decide)
  have v3432:Sat 0x2000002020000000000000000000000000000000200000 := q7_B_upper f ⟨73,by decide⟩ 78 90 10 hs0 (by decide) (by decide) (by decide)
  have v3433:Sat 0x200000000000002020000000000000000000000000000000200000 := q7_B_upper f ⟨73,by decide⟩ 78 106 10 hs0 (by decide) (by decide) (by decide)
  have v3437:Sat 0x200000002000000020000000000000000000000000000000200000 := q7_B_upper f ⟨73,by decide⟩ 90 106 10 hs0 (by decide) (by decide) (by decide)
  have v3462:Sat 0x800000000000008280000000000000000000000000000000000000 := q7_B_upper f ⟨74,by decide⟩ 76 79 107 hs0 (by decide) (by decide) (by decide)
  have v3471:Sat 0x8000008088000000000000000000000000000000000000 := q7_B_upper f ⟨74,by decide⟩ 73 79 91 hs0 (by decide) (by decide) (by decide)
  have v3472:Sat 0x800000000000008088000000000000000000000000000000000000 := q7_B_upper f ⟨74,by decide⟩ 73 79 107 hs0 (by decide) (by decide) (by decide)
  have v3477:Sat 0x800000008000000088000000000000000000000000000000000000 := q7_B_upper f ⟨74,by decide⟩ 73 91 107 hs0 (by decide) (by decide) (by decide)
  have v3483:Sat 0x800000008000008080000000000000000000000000000000000000 := q7_B_upper f ⟨74,by decide⟩ 79 91 107 hs0 (by decide) (by decide) (by decide)
  have v3484:Sat 0x8000008080000000000000000000000000000000800000 := q7_B_upper f ⟨74,by decide⟩ 79 91 11 hs0 (by decide) (by decide) (by decide)
  have v3485:Sat 0x800000000000008080000000000000000000000000000000800000 := q7_B_upper f ⟨74,by decide⟩ 79 107 11 hs0 (by decide) (by decide) (by decide)
  have v3489:Sat 0x800000008000000080000000000000000000000000000000800000 := q7_B_upper f ⟨74,by decide⟩ 91 107 11 hs0 (by decide) (by decide) (by decide)
  have v3512:Sat 0x20280020000000000000000000000000000000000 := q7_B_upper f ⟨75,by decide⟩ 75 80 68 hs0 (by decide) (by decide) (by decide)
  have v3517:Sat 0x2000000000000000280020000000000000000000000000000000000 := q7_B_upper f ⟨75,by decide⟩ 75 68 108 hs0 (by decide) (by decide) (by decide)
  have v3545:Sat 0x1000000010000010250000000000000000000000000000001000000 := q7_B_lower f ⟨75,by decide⟩ 68 [75, 74, 80, 92, 108, 12] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3549:Sat 0xa808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 79 73 hs0 (by decide) (by decide) (by decide)
  have v3550:Sat 0xa800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 79 69 hs0 (by decide) (by decide) (by decide)
  have v3551:Sat 0x8000000a800000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 79 93 hs0 (by decide) (by decide) (by decide)
  have v3552:Sat 0x800000000000000a800000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 79 109 hs0 (by decide) (by decide) (by decide)
  have v3553:Sat 0xa800000000000000000000000000000008000000 := q7_B_upper f ⟨76,by decide⟩ 78 79 13 hs0 (by decide) (by decide) (by decide)
  have v3555:Sat 0x80000002808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 73 93 hs0 (by decide) (by decide) (by decide)
  have v3556:Sat 0x8000000000000002808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 73 109 hs0 (by decide) (by decide) (by decide)
  have v3558:Sat 0x80000002800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 69 93 hs0 (by decide) (by decide) (by decide)
  have v3559:Sat 0x8000000000000002800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 69 109 hs0 (by decide) (by decide) (by decide)
  have v3561:Sat 0x8000000080000002800000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 78 93 109 hs0 (by decide) (by decide) (by decide)
  have v3562:Sat 0x80000002800000000000000000000000000000008000000 := q7_B_upper f ⟨76,by decide⟩ 78 93 13 hs0 (by decide) (by decide) (by decide)
  have v3565:Sat 0x80000008808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 79 73 93 hs0 (by decide) (by decide) (by decide)
  have v3566:Sat 0x8000000000000008808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 79 73 109 hs0 (by decide) (by decide) (by decide)
  have v3568:Sat 0x80000008800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 79 69 93 hs0 (by decide) (by decide) (by decide)
  have v3569:Sat 0x8000000000000008800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 79 69 109 hs0 (by decide) (by decide) (by decide)
  have v3571:Sat 0x8000000080000008800000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 79 93 109 hs0 (by decide) (by decide) (by decide)
  have v3572:Sat 0x80000008800000000000000000000000000000008000000 := q7_B_upper f ⟨76,by decide⟩ 79 93 13 hs0 (by decide) (by decide) (by decide)
  have v3573:Sat 0x8000000000000008800000000000000000000000000000008000000 := q7_B_upper f ⟨76,by decide⟩ 79 109 13 hs0 (by decide) (by decide) (by decide)
  have v3577:Sat 0x8000000080000000808000000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 73 93 109 hs0 (by decide) (by decide) (by decide)
  have v3580:Sat 0x8000000080000000800080000000000000000000000000000000000 := q7_B_upper f ⟨76,by decide⟩ 69 93 109 hs0 (by decide) (by decide) (by decide)
  have v3637:Sat 0x10000000100000002410100000000000000000000000000010000000 := q7_B_lower f ⟨77,by decide⟩ 80 [77, 74, 70, 94, 110, 14] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3638:Sat 0x10000000100000012400100000000000000000000000000010000000 := q7_B_lower f ⟨77,by decide⟩ 74 [77, 80, 70, 94, 110, 14] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3639:Sat 0x10000000100000012410000000000000000000000000000010000000 := q7_B_lower f ⟨77,by decide⟩ 70 [77, 80, 74, 94, 110, 14] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3640:Sat 0x10000000000000012410100000000000000000000000000010000000 := q7_B_lower f ⟨77,by decide⟩ 94 [77, 80, 74, 70, 110, 14] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3641:Sat 0x100000012410100000000000000000000000000010000000 := q7_B_lower f ⟨77,by decide⟩ 110 [77, 80, 74, 70, 94, 14] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3678:Sat 0x40000000400000008440400000000000000000000000000040000000 := q7_B_lower f ⟨78,by decide⟩ 80 [77, 75, 71, 95, 111, 15] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3679:Sat 0x40000000400000018040400000000000000000000000000040000000 := q7_B_lower f ⟨78,by decide⟩ 77 [80, 75, 71, 95, 111, 15] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3680:Sat 0x40000000400000018400400000000000000000000000000040000000 := q7_B_lower f ⟨78,by decide⟩ 75 [80, 77, 71, 95, 111, 15] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3681:Sat 0x40000000400000018440000000000000000000000000000040000000 := q7_B_lower f ⟨78,by decide⟩ 71 [80, 77, 75, 95, 111, 15] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3682:Sat 0x40000000000000018440400000000000000000000000000040000000 := q7_B_lower f ⟨78,by decide⟩ 95 [80, 77, 75, 71, 111, 15] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3684:Sat 0x40000000400000018440400000000000000000000000000000000000 := q7_B_lower f ⟨78,by decide⟩ 15 [80, 77, 75, 71, 95, 111] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3685:Sat 0x2a200000000000000000000000000000000000000 := q7_B_upper f ⟨79,by decide⟩ 79 78 76 hs0 (by decide) (by decide) (by decide)
  have v3686:Sat 0x2a002000000000000000000000000000000000000 := q7_B_upper f ⟨79,by decide⟩ 79 78 72 hs0 (by decide) (by decide) (by decide)
  have v3687:Sat 0x200000002a000000000000000000000000000000000000000 := q7_B_upper f ⟨79,by decide⟩ 79 78 96 hs0 (by decide) (by decide) (by decide)
  have v3688:Sat 0x20000000000000002a000000000000000000000000000000000000000 := q7_B_upper f ⟨79,by decide⟩ 79 78 112 hs0 (by decide) (by decide) (by decide)
  have v3689:Sat 0x2a000000000000000000000000000000200000000 := q7_B_upper f ⟨79,by decide⟩ 79 78 16 hs0 (by decide) (by decide) (by decide)
  have v3774:Sat 0x400000000000404580000000000000000000000000000000400000000 := q7_B_lower f ⟨80,by decide⟩ 65 [82, 83, 85, 89, 113, 17] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3780:Sat 0x2000000000000002280000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 81 84 114 hs0 (by decide) (by decide) (by decide)
  have v3782:Sat 0x2020280000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 81 86 90 hs0 (by decide) (by decide) (by decide)
  have v3784:Sat 0x2000000000000020280000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 81 86 114 hs0 (by decide) (by decide) (by decide)
  have v3787:Sat 0x2000000000002000280000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 81 90 114 hs0 (by decide) (by decide) (by decide)
  have v3792:Sat 0x2022200000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 84 86 90 hs0 (by decide) (by decide) (by decide)
  have v3794:Sat 0x2000000000000022200000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 84 86 114 hs0 (by decide) (by decide) (by decide)
  have v3797:Sat 0x2000000000002002200000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 84 90 114 hs0 (by decide) (by decide) (by decide)
  have v3803:Sat 0x2000000000002020200000000000000000000000000000000000000000 := q7_B_upper f ⟨81,by decide⟩ 86 90 114 hs0 (by decide) (by decide) (by decide)
  have v3804:Sat 0x2020200000000000000000000000000000002000000000 := q7_B_upper f ⟨81,by decide⟩ 86 90 18 hs0 (by decide) (by decide) (by decide)
  have v3807:Sat 0x2000000000000020200000000000000000000000000000002000000000 := q7_B_upper f ⟨81,by decide⟩ 86 114 18 hs0 (by decide) (by decide) (by decide)
  have v3810:Sat 0x2000000000002000200000000000000000000000000000002000000000 := q7_B_upper f ⟨81,by decide⟩ 90 114 18 hs0 (by decide) (by decide) (by decide)
  have v3830:Sat 0x8002880000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 84 81 91 hs0 (by decide) (by decide) (by decide)
  have v3834:Sat 0x8082800000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 84 87 91 hs0 (by decide) (by decide) (by decide)
  have v3836:Sat 0x8000000000000082800000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 84 87 115 hs0 (by decide) (by decide) (by decide)
  have v3839:Sat 0x8000000000008002800000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 84 91 115 hs0 (by decide) (by decide) (by decide)
  have v3846:Sat 0x8000000000000080880000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 81 87 115 hs0 (by decide) (by decide) (by decide)
  have v3849:Sat 0x8000000000008000880000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 81 91 115 hs0 (by decide) (by decide) (by decide)
  have v3855:Sat 0x8000000000008080800000000000000000000000000000000000000000 := q7_B_upper f ⟨82,by decide⟩ 87 91 115 hs0 (by decide) (by decide) (by decide)
  have v3856:Sat 0x8080800000000000000000000000000000008000000000 := q7_B_upper f ⟨82,by decide⟩ 87 91 19 hs0 (by decide) (by decide) (by decide)
  have v3859:Sat 0x8000000000000080800000000000000000000000000000008000000000 := q7_B_upper f ⟨82,by decide⟩ 87 115 19 hs0 (by decide) (by decide) (by decide)
  have v3862:Sat 0x8000000000008000800000000000000000000000000000008000000000 := q7_B_upper f ⟨82,by decide⟩ 91 115 19 hs0 (by decide) (by decide) (by decide)
  have v3883:Sat 0x2a00000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 83 82 68 hs0 (by decide) (by decide) (by decide)
  have v3887:Sat 0x202800000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 83 88 68 hs0 (by decide) (by decide) (by decide)
  have v3890:Sat 0x20002800000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 83 92 68 hs0 (by decide) (by decide) (by decide)
  have v3893:Sat 0x20000000000000002800000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 83 68 116 hs0 (by decide) (by decide) (by decide)
  have v3900:Sat 0x20002200000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 82 92 68 hs0 (by decide) (by decide) (by decide)
  have v3906:Sat 0x20202000000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 88 92 68 hs0 (by decide) (by decide) (by decide)
  have v3912:Sat 0x20000000000020002000000020000000000000000000000000000000000 := q7_B_upper f ⟨83,by decide⟩ 92 68 116 hs0 (by decide) (by decide) (by decide)
  have v3920:Sat 0x10000000000010102500000000000000000000000000000010000000000 := q7_B_lower f ⟨83,by decide⟩ 68 [83, 82, 88, 92, 116, 20] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3923:Sat 0xa8080000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 87 81 hs0 (by decide) (by decide) (by decide)
  have v3924:Sat 0x800a8000000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 87 93 hs0 (by decide) (by decide) (by decide)
  have v3926:Sat 0x800000000000000a8000000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 87 117 hs0 (by decide) (by decide) (by decide)
  have v3927:Sat 0xa8000000000000000000000000000000080000000000 := q7_B_upper f ⟨84,by decide⟩ 86 87 21 hs0 (by decide) (by decide) (by decide)
  have v3928:Sat 0x80028080000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 81 93 hs0 (by decide) (by decide) (by decide)
  have v3930:Sat 0x80000000000000028080000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 81 117 hs0 (by decide) (by decide) (by decide)
  have v3932:Sat 0x80028000000080000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 93 69 hs0 (by decide) (by decide) (by decide)
  have v3933:Sat 0x80000000000080028000000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 93 117 hs0 (by decide) (by decide) (by decide)
  have v3934:Sat 0x80028000000000000000000000000000000080000000000 := q7_B_upper f ⟨84,by decide⟩ 86 93 21 hs0 (by decide) (by decide) (by decide)
  have v3935:Sat 0x80000000000000028000000080000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 86 69 117 hs0 (by decide) (by decide) (by decide)
  have v3938:Sat 0x80088080000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 87 81 93 hs0 (by decide) (by decide) (by decide)
  have v3942:Sat 0x80088000000080000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 87 93 69 hs0 (by decide) (by decide) (by decide)
  have v3943:Sat 0x80000000000080088000000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 87 93 117 hs0 (by decide) (by decide) (by decide)
  have v3944:Sat 0x80088000000000000000000000000000000080000000000 := q7_B_upper f ⟨84,by decide⟩ 87 93 21 hs0 (by decide) (by decide) (by decide)
  have v3947:Sat 0x80000000000000088000000000000000000000000000000080000000000 := q7_B_upper f ⟨84,by decide⟩ 87 117 21 hs0 (by decide) (by decide) (by decide)
  have v3949:Sat 0x80000000000080008080000000000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 81 93 117 hs0 (by decide) (by decide) (by decide)
  have v3954:Sat 0x80000000000080008000000080000000000000000000000000000000000 := q7_B_upper f ⟨84,by decide⟩ 93 69 117 hs0 (by decide) (by decide) (by decide)
  have v3956:Sat 0x80000000000080008000000000000000000000000000000080000000000 := q7_B_upper f ⟨84,by decide⟩ 93 117 21 hs0 (by decide) (by decide) (by decide)
  have v4010:Sat 0x100000000000100120100000100000000000000000000000100000000000 := q7_B_lower f ⟨85,by decide⟩ 85 [88, 82, 94, 70, 118, 22] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4011:Sat 0x100000000000100024100000100000000000000000000000100000000000 := q7_B_lower f ⟨85,by decide⟩ 88 [85, 82, 94, 70, 118, 22] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4012:Sat 0x100000000000100124000000100000000000000000000000100000000000 := q7_B_lower f ⟨85,by decide⟩ 82 [85, 88, 94, 70, 118, 22] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4014:Sat 0x100000000000100124100000000000000000000000000000100000000000 := q7_B_lower f ⟨85,by decide⟩ 70 [85, 88, 82, 94, 118, 22] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4015:Sat 0x100124100000100000000000000000000000100000000000 := q7_B_lower f ⟨85,by decide⟩ 118 [85, 88, 82, 94, 70, 22] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4032:Sat 0x800088800000000000000000000000000000000000000000 := q7_B_upper f ⟨86,by decide⟩ 85 83 95 hs0 (by decide) (by decide) (by decide)
  have v4052:Sat 0x400000000000400084400000400000000000000000000000400000000000 := q7_B_lower f ⟨86,by decide⟩ 88 [85, 83, 95, 71, 119, 23] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4054:Sat 0x400000000000400184000000400000000000000000000000400000000000 := q7_B_lower f ⟨86,by decide⟩ 83 [88, 85, 95, 71, 119, 23] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4055:Sat 0x400000000000000184400000400000000000000000000000400000000000 := q7_B_lower f ⟨86,by decide⟩ 95 [88, 85, 83, 71, 119, 23] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4056:Sat 0x400000000000400184400000000000000000000000000000400000000000 := q7_B_lower f ⟨86,by decide⟩ 71 [88, 85, 83, 95, 119, 23] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4059:Sat 0x2a2000000000000000000000000000000000000000000 := q7_B_upper f ⟨87,by decide⟩ 87 86 84 hs0 (by decide) (by decide) (by decide)
  have v4061:Sat 0x2a0000002000000000000000000000000000000000000 := q7_B_upper f ⟨87,by decide⟩ 87 86 72 hs0 (by decide) (by decide) (by decide)
  have v4063:Sat 0x2a0000000000000000000000000000002000000000000 := q7_B_upper f ⟨87,by decide⟩ 87 86 24 hs0 (by decide) (by decide) (by decide)
  have v4109:Sat 0x8a800000000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 91 93 hs0 (by decide) (by decide) (by decide)
  have v4110:Sat 0xa800080000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 91 81 hs0 (by decide) (by decide) (by decide)
  have v4111:Sat 0xa800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 91 73 hs0 (by decide) (by decide) (by decide)
  have v4112:Sat 0x800000000000000a800000000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 91 121 hs0 (by decide) (by decide) (by decide)
  have v4113:Sat 0xa800000000000000000000000000000008000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 91 25 hs0 (by decide) (by decide) (by decide)
  have v4114:Sat 0x82800080000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 93 81 hs0 (by decide) (by decide) (by decide)
  have v4115:Sat 0x82800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 93 73 hs0 (by decide) (by decide) (by decide)
  have v4116:Sat 0x8000000000000082800000000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 93 121 hs0 (by decide) (by decide) (by decide)
  have v4117:Sat 0x82800000000000000000000000000000008000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 93 25 hs0 (by decide) (by decide) (by decide)
  have v4119:Sat 0x8000000000000002800080000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 81 121 hs0 (by decide) (by decide) (by decide)
  have v4121:Sat 0x8000000000000002800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 90 73 121 hs0 (by decide) (by decide) (by decide)
  have v4124:Sat 0x88800080000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 91 93 81 hs0 (by decide) (by decide) (by decide)
  have v4125:Sat 0x88800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 91 93 73 hs0 (by decide) (by decide) (by decide)
  have v4126:Sat 0x8000000000000088800000000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 91 93 121 hs0 (by decide) (by decide) (by decide)
  have v4127:Sat 0x88800000000000000000000000000000008000000000000 := q7_B_upper f ⟨88,by decide⟩ 91 93 25 hs0 (by decide) (by decide) (by decide)
  have v4131:Sat 0x8000000000000008800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 91 73 121 hs0 (by decide) (by decide) (by decide)
  have v4135:Sat 0x8000000000000080800080000000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 93 81 121 hs0 (by decide) (by decide) (by decide)
  have v4137:Sat 0x8000000000000080800000008000000000000000000000000000000000000 := q7_B_upper f ⟨88,by decide⟩ 93 73 121 hs0 (by decide) (by decide) (by decide)
  have v4165:Sat 0x22800000000000000000000000000000020000000000000 := q7_B_upper f ⟨89,by decide⟩ 89 92 26 hs0 (by decide) (by decide) (by decide)
  have v4169:Sat 0x202800000000000000000000000000000020000000000000 := q7_B_upper f ⟨89,by decide⟩ 89 94 26 hs0 (by decide) (by decide) (by decide)
  have v4172:Sat 0x2800200000000000000000000000000020000000000000 := q7_B_upper f ⟨89,by decide⟩ 89 82 26 hs0 (by decide) (by decide) (by decide)
  have v4195:Sat 0x20000000000000002000000020000000000000000000000020000000000000 := q7_B_upper f ⟨89,by decide⟩ 74 122 26 hs0 (by decide) (by decide) (by decide)
  have v4197:Sat 0x10000000000000102400100010000000000000000000000010000000000000 := q7_B_lower f ⟨89,by decide⟩ 92 [89, 94, 82, 74, 122, 26] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4198:Sat 0x10000000000000012400100010000000000000000000000010000000000000 := q7_B_lower f ⟨89,by decide⟩ 94 [89, 92, 82, 74, 122, 26] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4200:Sat 0x10000000000000112400100000000000000000000000000010000000000000 := q7_B_lower f ⟨89,by decide⟩ 74 [89, 92, 94, 82, 122, 26] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4202:Sat 0x10000000000000112400100010000000000000000000000000000000000000 := q7_B_lower f ⟨89,by decide⟩ 26 [89, 92, 94, 82, 74, 122] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4238:Sat 0x40000000000000408400400040000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 92 [89, 95, 83, 75, 123, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4239:Sat 0x40000000000000418000400040000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 89 [92, 95, 83, 75, 123, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4240:Sat 0x40000000000000018400400040000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 95 [92, 89, 83, 75, 123, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4241:Sat 0x40000000000000418400000040000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 83 [92, 89, 95, 75, 123, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4242:Sat 0x40000000000000418400400000000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 75 [92, 89, 95, 83, 123, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4243:Sat 0x418400400040000000000000000000000040000000000000 := q7_B_lower f ⟨90,by decide⟩ 123 [92, 89, 95, 83, 75, 27] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4246:Sat 0x2a002000000000000000000000000000000000000000000 := q7_B_upper f ⟨91,by decide⟩ 91 90 84 hs0 (by decide) (by decide) (by decide)
  have v4247:Sat 0x2a000000200000000000000000000000000000000000000 := q7_B_upper f ⟨91,by decide⟩ 91 90 76 hs0 (by decide) (by decide) (by decide)
  have v4249:Sat 0x2a000000000000000000000000000000200000000000000 := q7_B_upper f ⟨91,by decide⟩ 91 90 28 hs0 (by decide) (by decide) (by decide)
  have v4256:Sat 0x28002000000000000000000000000000200000000000000 := q7_B_upper f ⟨91,by decide⟩ 91 84 28 hs0 (by decide) (by decide) (by decide)
  have v4309:Sat 0x800000000000000280000000000000000000000000000000800000000000000 := q7_B_upper f ⟨92,by decide⟩ 94 125 29 hs0 (by decide) (by decide) (by decide)
  have v4319:Sat 0x800000000000000880000000000000000000000000000000800000000000000 := q7_B_upper f ⟨92,by decide⟩ 95 125 29 hs0 (by decide) (by decide) (by decide)
  have v4325:Sat 0x800000000000000080800000000000000000000000000000800000000000000 := q7_B_upper f ⟨92,by decide⟩ 89 125 29 hs0 (by decide) (by decide) (by decide)
  have v4328:Sat 0x800000000000000080008000000000000000000000000000800000000000000 := q7_B_upper f ⟨92,by decide⟩ 85 125 29 hs0 (by decide) (by decide) (by decide)
  have v4331:Sat 0x400000000000000180404000400000000000000000000000400000000000000 := q7_B_lower f ⟨92,by decide⟩ 95 [94, 89, 85, 77, 125, 29] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4333:Sat 0x400000000000000580400000400000000000000000000000400000000000000 := q7_B_lower f ⟨92,by decide⟩ 85 [94, 95, 89, 77, 125, 29] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4342:Sat 0x282020000000000000000000000000000000000000000000 := q7_B_upper f ⟨93,by decide⟩ 93 90 86 hs0 (by decide) (by decide) (by decide)
  have v4343:Sat 0x282000002000000000000000000000000000000000000000 := q7_B_upper f ⟨93,by decide⟩ 93 90 78 hs0 (by decide) (by decide) (by decide)
  have v4346:Sat 0x280020002000000000000000000000000000000000000000 := q7_B_upper f ⟨93,by decide⟩ 93 86 78 hs0 (by decide) (by decide) (by decide)
  have v4362:Sat 0x202020002000000000000000000000000000000000000000 := q7_B_upper f ⟨93,by decide⟩ 90 86 78 hs0 (by decide) (by decide) (by decide)
  have v4364:Sat 0x202020000000000000000000000000002000000000000000 := q7_B_upper f ⟨93,by decide⟩ 90 86 30 hs0 (by decide) (by decide) (by decide)
  have v4366:Sat 0x202000002000000000000000000000002000000000000000 := q7_B_upper f ⟨93,by decide⟩ 90 78 30 hs0 (by decide) (by decide) (by decide)
  have v4369:Sat 0x200020002000000000000000000000002000000000000000 := q7_B_upper f ⟨93,by decide⟩ 86 78 30 hs0 (by decide) (by decide) (by decide)
  have v4403:Sat 0x888000008000000000000000000000000000000000000000 := q7_B_upper f ⟨94,by decide⟩ 93 91 79 hs0 (by decide) (by decide) (by decide)
  have v4406:Sat 0x880080008000000000000000000000000000000000000000 := q7_B_upper f ⟨94,by decide⟩ 93 87 79 hs0 (by decide) (by decide) (by decide)
  have v4408:Sat 0x880080000000000000000000000000008000000000000000 := q7_B_upper f ⟨94,by decide⟩ 93 87 31 hs0 (by decide) (by decide) (by decide)
  have v4410:Sat 0x880000008000000000000000000000008000000000000000 := q7_B_upper f ⟨94,by decide⟩ 93 79 31 hs0 (by decide) (by decide) (by decide)
  have v4412:Sat 0x808080008000000000000000000000000000000000000000 := q7_B_upper f ⟨94,by decide⟩ 91 87 79 hs0 (by decide) (by decide) (by decide)
  have v4416:Sat 0x808000008000000000000000000000008000000000000000 := q7_B_upper f ⟨94,by decide⟩ 91 79 31 hs0 (by decide) (by decide) (by decide)
  have v4519:Sat 0x400040458000000000000000000000000000000040000000000000000 := q7_B_lower f ⟨96,by decide⟩ 65 [98, 99, 101, 105, 113, 33] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4526:Sat 0x202028000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨97,by decide⟩ 97 102 106 hs0 (by decide) (by decide) (by decide)
  have v4530:Sat 0x2000200028000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨97,by decide⟩ 97 106 114 hs0 (by decide) (by decide) (by decide)
  have v4537:Sat 0x2000002220000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨97,by decide⟩ 100 102 114 hs0 (by decide) (by decide) (by decide)
  have v4540:Sat 0x2000200220000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨97,by decide⟩ 100 106 114 hs0 (by decide) (by decide) (by decide)
  have v4546:Sat 0x2000202020000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨97,by decide⟩ 102 106 114 hs0 (by decide) (by decide) (by decide)
  have v4548:Sat 0x202020000000000000000000000000000000200000000000000000 := q7_B_upper f ⟨97,by decide⟩ 102 106 34 hs0 (by decide) (by decide) (by decide)
  have v4550:Sat 0x2000002020000000000000000000000000000000200000000000000000 := q7_B_upper f ⟨97,by decide⟩ 102 114 34 hs0 (by decide) (by decide) (by decide)
  have v4553:Sat 0x2000200020000000000000000000000000000000200000000000000000 := q7_B_upper f ⟨97,by decide⟩ 106 114 34 hs0 (by decide) (by decide) (by decide)
  have v4578:Sat 0x808280000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 100 103 107 hs0 (by decide) (by decide) (by decide)
  have v4579:Sat 0x8000008280000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 100 103 115 hs0 (by decide) (by decide) (by decide)
  have v4582:Sat 0x8000800280000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 100 107 115 hs0 (by decide) (by decide) (by decide)
  have v4588:Sat 0x808088000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 97 103 107 hs0 (by decide) (by decide) (by decide)
  have v4589:Sat 0x8000008088000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 97 103 115 hs0 (by decide) (by decide) (by decide)
  have v4592:Sat 0x8000800088000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 97 107 115 hs0 (by decide) (by decide) (by decide)
  have v4598:Sat 0x8000808080000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨98,by decide⟩ 103 107 115 hs0 (by decide) (by decide) (by decide)
  have v4600:Sat 0x808080000000000000000000000000000000800000000000000000 := q7_B_upper f ⟨98,by decide⟩ 103 107 35 hs0 (by decide) (by decide) (by decide)
  have v4602:Sat 0x8000008080000000000000000000000000000000800000000000000000 := q7_B_upper f ⟨98,by decide⟩ 103 115 35 hs0 (by decide) (by decide) (by decide)
  have v4605:Sat 0x8000800080000000000000000000000000000000800000000000000000 := q7_B_upper f ⟨98,by decide⟩ 107 115 35 hs0 (by decide) (by decide) (by decide)
  have v4637:Sat 0x20000000280000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 99 116 68 hs0 (by decide) (by decide) (by decide)
  have v4645:Sat 0x2000220000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 98 108 68 hs0 (by decide) (by decide) (by decide)
  have v4647:Sat 0x20000000220000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 98 116 68 hs0 (by decide) (by decide) (by decide)
  have v4651:Sat 0x2020200000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 104 108 68 hs0 (by decide) (by decide) (by decide)
  have v4653:Sat 0x20000020200000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 104 116 68 hs0 (by decide) (by decide) (by decide)
  have v4656:Sat 0x20002000200000000000000020000000000000000000000000000000000 := q7_B_upper f ⟨99,by decide⟩ 108 116 68 hs0 (by decide) (by decide) (by decide)
  have v4668:Sat 0x800a800000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 102 103 109 hs0 (by decide) (by decide) (by decide)
  have v4669:Sat 0x8000000a800000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 102 103 117 hs0 (by decide) (by decide) (by decide)
  have v4671:Sat 0xa800000000000000000000000000000008000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 102 103 37 hs0 (by decide) (by decide) (by decide)
  have v4673:Sat 0x80000002808000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 102 97 117 hs0 (by decide) (by decide) (by decide)
  have v4682:Sat 0x8008808000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 97 109 hs0 (by decide) (by decide) (by decide)
  have v4683:Sat 0x80000008808000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 97 117 hs0 (by decide) (by decide) (by decide)
  have v4686:Sat 0x80008008800000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 109 117 hs0 (by decide) (by decide) (by decide)
  have v4687:Sat 0x8008800000000000000080000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 109 69 hs0 (by decide) (by decide) (by decide)
  have v4688:Sat 0x8008800000000000000000000000000000008000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 109 37 hs0 (by decide) (by decide) (by decide)
  have v4689:Sat 0x80000008800000000000000080000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 103 117 69 hs0 (by decide) (by decide) (by decide)
  have v4692:Sat 0x80008000808000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 97 109 117 hs0 (by decide) (by decide) (by decide)
  have v4698:Sat 0x80008000800000000000000080000000000000000000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 109 117 69 hs0 (by decide) (by decide) (by decide)
  have v4699:Sat 0x80008000800000000000000000000000000000008000000000000000000 := q7_B_upper f ⟨100,by decide⟩ 109 117 37 hs0 (by decide) (by decide) (by decide)
  have v4756:Sat 0x100010012400000000000000100000000000000010000000000000000000 := q7_B_lower f ⟨101,by decide⟩ 98 [101, 104, 110, 118, 70, 38] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4759:Sat 0x100010012410000000000000000000000000000010000000000000000000 := q7_B_lower f ⟨101,by decide⟩ 70 [101, 104, 98, 110, 118, 38] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4796:Sat 0x400040008440000000000000400000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 104 [101, 99, 111, 119, 71, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4797:Sat 0x400040018040000000000000400000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 101 [104, 99, 111, 119, 71, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4798:Sat 0x400040018400000000000000400000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 99 [104, 101, 111, 119, 71, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4799:Sat 0x400000018440000000000000400000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 111 [104, 101, 99, 119, 71, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4800:Sat 0x40018440000000000000400000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 119 [104, 101, 99, 111, 71, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4801:Sat 0x400040018440000000000000000000000000000040000000000000000000 := q7_B_lower f ⟨102,by decide⟩ 71 [104, 101, 99, 111, 119, 39] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4803:Sat 0x2a200000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨103,by decide⟩ 103 102 100 hs0 (by decide) (by decide) (by decide)
  have v4806:Sat 0x2a000000000000002000000000000000000000000000000000000 := q7_B_upper f ⟨103,by decide⟩ 103 102 72 hs0 (by decide) (by decide) (by decide)
  have v4811:Sat 0x28200000000000000000000000000000200000000000000000000 := q7_B_upper f ⟨103,by decide⟩ 103 100 40 hs0 (by decide) (by decide) (by decide)
  have v4817:Sat 0x28000000000000002000000000000000200000000000000000000 := q7_B_upper f ⟨103,by decide⟩ 103 72 40 hs0 (by decide) (by decide) (by decide)
  have v4853:Sat 0x8a80000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 107 109 hs0 (by decide) (by decide) (by decide)
  have v4854:Sat 0xa80008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 107 97 hs0 (by decide) (by decide) (by decide)
  have v4855:Sat 0x8000000a80000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 107 121 hs0 (by decide) (by decide) (by decide)
  have v4856:Sat 0xa80000000000000008000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 107 73 hs0 (by decide) (by decide) (by decide)
  have v4859:Sat 0x8000008280000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 109 121 hs0 (by decide) (by decide) (by decide)
  have v4861:Sat 0x8280000000000000000000000000000000800000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 109 41 hs0 (by decide) (by decide) (by decide)
  have v4862:Sat 0x8000000280008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 97 121 hs0 (by decide) (by decide) (by decide)
  have v4865:Sat 0x8000000280000000000000008000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 121 73 hs0 (by decide) (by decide) (by decide)
  have v4866:Sat 0x8000000280000000000000000000000000000000800000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 106 121 41 hs0 (by decide) (by decide) (by decide)
  have v4868:Sat 0x8880008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 109 97 hs0 (by decide) (by decide) (by decide)
  have v4869:Sat 0x8000008880000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 109 121 hs0 (by decide) (by decide) (by decide)
  have v4870:Sat 0x8880000000000000008000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 109 73 hs0 (by decide) (by decide) (by decide)
  have v4871:Sat 0x8880000000000000000000000000000000800000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 109 41 hs0 (by decide) (by decide) (by decide)
  have v4872:Sat 0x8000000880008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 97 121 hs0 (by decide) (by decide) (by decide)
  have v4875:Sat 0x8000000880000000000000008000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 107 121 73 hs0 (by decide) (by decide) (by decide)
  have v4878:Sat 0x8000008080008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 109 97 121 hs0 (by decide) (by decide) (by decide)
  have v4881:Sat 0x8000008080000000000000008000000000000000000000000000000000000 := q7_B_upper f ⟨104,by decide⟩ 109 121 73 hs0 (by decide) (by decide) (by decide)
  have v4922:Sat 0x22200000000000000020000000000000000000000000000000000000 := q7_B_upper f ⟨105,by decide⟩ 108 110 74 hs0 (by decide) (by decide) (by decide)
  have v4926:Sat 0x2200020000000000000000000000000002000000000000000000000 := q7_B_upper f ⟨105,by decide⟩ 108 98 42 hs0 (by decide) (by decide) (by decide)
  have v4941:Sat 0x10000010240010000000000010000000000000001000000000000000000000 := q7_B_lower f ⟨105,by decide⟩ 108 [105, 110, 98, 122, 74, 42] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4942:Sat 0x10000001240010000000000010000000000000001000000000000000000000 := q7_B_lower f ⟨105,by decide⟩ 110 [105, 108, 98, 122, 74, 42] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4943:Sat 0x10000011240000000000000010000000000000001000000000000000000000 := q7_B_lower f ⟨105,by decide⟩ 98 [105, 108, 110, 122, 74, 42] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4945:Sat 0x10000011240010000000000000000000000000001000000000000000000000 := q7_B_lower f ⟨105,by decide⟩ 74 [105, 108, 110, 98, 122, 42] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4982:Sat 0x40000040840040000000000040000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 108 [105, 111, 99, 123, 75, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4983:Sat 0x40000041800040000000000040000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 105 [108, 111, 99, 123, 75, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4984:Sat 0x40000001840040000000000040000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 111 [108, 105, 99, 123, 75, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4985:Sat 0x40000041840000000000000040000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 99 [108, 105, 111, 123, 75, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4986:Sat 0x41840040000000000040000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 123 [108, 105, 111, 99, 75, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4987:Sat 0x40000041840040000000000000000000000000004000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 75 [108, 105, 111, 99, 123, 43] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4988:Sat 0x40000041840040000000000040000000000000000000000000000000000000 := q7_B_lower f ⟨106,by decide⟩ 43 [108, 105, 111, 99, 123, 75] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4990:Sat 0x2a00200000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨107,by decide⟩ 107 106 100 hs0 (by decide) (by decide) (by decide)
  have v4992:Sat 0x2a00000000000000200000000000000000000000000000000000000 := q7_B_upper f ⟨107,by decide⟩ 107 106 76 hs0 (by decide) (by decide) (by decide)
  have v5074:Sat 0x400000048040400000000000400000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 110 [111, 105, 101, 125, 77, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5075:Sat 0x400000018040400000000000400000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 111 [110, 105, 101, 125, 77, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5076:Sat 0x400000058000400000000000400000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 105 [110, 111, 101, 125, 77, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5077:Sat 0x400000058040000000000000400000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 101 [110, 111, 105, 125, 77, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5078:Sat 0x58040400000000000400000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 125 [110, 111, 105, 101, 77, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5079:Sat 0x400000058040400000000000000000000000000040000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 77 [110, 111, 105, 101, 125, 45] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5080:Sat 0x400000058040400000000000400000000000000000000000000000000000000 := q7_B_lower f ⟨108,by decide⟩ 45 [110, 111, 105, 101, 125, 77] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5086:Sat 0x28202000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨109,by decide⟩ 109 106 102 hs0 (by decide) (by decide) (by decide)
  have v5088:Sat 0x28200000000000002000000000000000000000000000000000000000 := q7_B_upper f ⟨109,by decide⟩ 109 106 78 hs0 (by decide) (by decide) (by decide)
  have v5091:Sat 0x28002000000000002000000000000000000000000000000000000000 := q7_B_upper f ⟨109,by decide⟩ 109 102 78 hs0 (by decide) (by decide) (by decide)
  have v5146:Sat 0x88808000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 109 107 103 hs0 (by decide) (by decide) (by decide)
  have v5148:Sat 0x88800000000000008000000000000000000000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 109 107 79 hs0 (by decide) (by decide) (by decide)
  have v5151:Sat 0x88008000000000008000000000000000000000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 109 103 79 hs0 (by decide) (by decide) (by decide)
  have v5157:Sat 0x80808000000000008000000000000000000000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 107 103 79 hs0 (by decide) (by decide) (by decide)
  have v5158:Sat 0x80808000000000000000000000000000800000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 107 103 47 hs0 (by decide) (by decide) (by decide)
  have v5161:Sat 0x80800000000000008000000000000000800000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 107 79 47 hs0 (by decide) (by decide) (by decide)
  have v5164:Sat 0x80008000000000008000000000000000800000000000000000000000 := q7_B_upper f ⟨110,by decide⟩ 103 79 47 hs0 (by decide) (by decide) (by decide)
  have v5223:Sat 0x8a800000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 115 117 hs0 (by decide) (by decide) (by decide)
  have v5224:Sat 0x800a800000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 115 121 hs0 (by decide) (by decide) (by decide)
  have v5225:Sat 0xa800000008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 115 97 hs0 (by decide) (by decide) (by decide)
  have v5226:Sat 0xa800000000000000080000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 115 81 hs0 (by decide) (by decide) (by decide)
  have v5227:Sat 0xa800000000000000000000000000000008000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 115 49 hs0 (by decide) (by decide) (by decide)
  have v5228:Sat 0x8082800000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 117 121 hs0 (by decide) (by decide) (by decide)
  have v5229:Sat 0x82800000008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 117 97 hs0 (by decide) (by decide) (by decide)
  have v5230:Sat 0x82800000000000000080000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 117 81 hs0 (by decide) (by decide) (by decide)
  have v5234:Sat 0x8002800000000000000000000000000000008000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 114 121 49 hs0 (by decide) (by decide) (by decide)
  have v5238:Sat 0x8088800000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 117 121 hs0 (by decide) (by decide) (by decide)
  have v5239:Sat 0x88800000008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 117 97 hs0 (by decide) (by decide) (by decide)
  have v5240:Sat 0x88800000000000000080000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 117 81 hs0 (by decide) (by decide) (by decide)
  have v5241:Sat 0x88800000000000000000000000000000008000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 117 49 hs0 (by decide) (by decide) (by decide)
  have v5242:Sat 0x8008800000008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 121 97 hs0 (by decide) (by decide) (by decide)
  have v5243:Sat 0x8008800000000000000080000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 115 121 81 hs0 (by decide) (by decide) (by decide)
  have v5248:Sat 0x8080800000008000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 117 121 97 hs0 (by decide) (by decide) (by decide)
  have v5249:Sat 0x8080800000000000000080000000000000000000000000000000000000000 := q7_B_upper f ⟨112,by decide⟩ 117 121 81 hs0 (by decide) (by decide) (by decide)
  have v5293:Sat 0x222000000000000000000000000000000020000000000000000000000000 := q7_B_upper f ⟨113,by decide⟩ 116 118 50 hs0 (by decide) (by decide) (by decide)
  have v5298:Sat 0x22000000020000000000000000000000020000000000000000000000000 := q7_B_upper f ⟨113,by decide⟩ 116 98 50 hs0 (by decide) (by decide) (by decide)
  have v5311:Sat 0x10102400000010000000100000000000000010000000000000000000000000 := q7_B_lower f ⟨113,by decide⟩ 116 [113, 118, 122, 98, 82, 50] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5312:Sat 0x10012400000010000000100000000000000010000000000000000000000000 := q7_B_lower f ⟨113,by decide⟩ 118 [113, 116, 122, 98, 82, 50] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5313:Sat 0x112400000010000000100000000000000010000000000000000000000000 := q7_B_lower f ⟨113,by decide⟩ 122 [113, 116, 118, 98, 82, 50] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5314:Sat 0x10112400000000000000100000000000000010000000000000000000000000 := q7_B_lower f ⟨113,by decide⟩ 98 [113, 116, 118, 122, 82, 50] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5315:Sat 0x10112400000010000000000000000000000010000000000000000000000000 := q7_B_lower f ⟨113,by decide⟩ 82 [113, 116, 118, 122, 98, 50] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5331:Sat 0x28000000000000000800000000000000080000000000000000000000000 := q7_B_upper f ⟨114,by decide⟩ 116 83 51 hs0 (by decide) (by decide) (by decide)
  have v5352:Sat 0x40408400000040000000400000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 116 [113, 119, 123, 99, 83, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5353:Sat 0x40418000000040000000400000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 113 [116, 119, 123, 99, 83, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5354:Sat 0x40018400000040000000400000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 119 [116, 113, 123, 99, 83, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5355:Sat 0x418400000040000000400000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 123 [116, 113, 119, 99, 83, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5356:Sat 0x40418400000000000000400000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 99 [116, 113, 119, 123, 83, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5357:Sat 0x40418400000040000000000000000000000040000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 83 [116, 113, 119, 123, 99, 51] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5358:Sat 0x40418400000040000000400000000000000000000000000000000000000000 := q7_B_lower f ⟨114,by decide⟩ 51 [116, 113, 119, 123, 99, 83] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5361:Sat 0x2a000000200000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 114 100 hs0 (by decide) (by decide) (by decide)
  have v5362:Sat 0x2a000000000000002000000000000000000000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 114 84 hs0 (by decide) (by decide) (by decide)
  have v5363:Sat 0x2a000000000000000000000000000000200000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 114 52 hs0 (by decide) (by decide) (by decide)
  have v5366:Sat 0x2028000000000000002000000000000000000000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 120 84 hs0 (by decide) (by decide) (by decide)
  have v5369:Sat 0x200028000000000000002000000000000000000000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 124 84 hs0 (by decide) (by decide) (by decide)
  have v5373:Sat 0x28000000000000002000000000000000200000000000000000000000000 := q7_B_upper f ⟨115,by decide⟩ 115 84 52 hs0 (by decide) (by decide) (by decide)
  have v5413:Sat 0xa80000000000000000000000000000000800000000000000000000000000 := q7_B_upper f ⟨116,by decide⟩ 118 119 53 hs0 (by decide) (by decide) (by decide)
  have v5422:Sat 0x280000000800000000000000000000000800000000000000000000000000 := q7_B_upper f ⟨116,by decide⟩ 118 101 53 hs0 (by decide) (by decide) (by decide)
  have v5444:Sat 0x400480400000400000004000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 118 [119, 113, 125, 101, 85, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5445:Sat 0x400180400000400000004000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 119 [118, 113, 125, 101, 85, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5446:Sat 0x400580000000400000004000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 113 [118, 119, 125, 101, 85, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5447:Sat 0x580400000400000004000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 125 [118, 119, 113, 101, 85, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5448:Sat 0x400580400000000000004000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 101 [118, 119, 113, 125, 85, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5449:Sat 0x400580400000400000000000000000000000400000000000000000000000000 := q7_B_lower f ⟨116,by decide⟩ 85 [118, 119, 113, 125, 101, 53] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5457:Sat 0x282000002000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 117 114 102 hs0 (by decide) (by decide) (by decide)
  have v5458:Sat 0x282000000000000020000000000000000000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 117 114 86 hs0 (by decide) (by decide) (by decide)
  have v5463:Sat 0x280000002000000020000000000000000000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 117 102 86 hs0 (by decide) (by decide) (by decide)
  have v5464:Sat 0x280000002000000000000000000000002000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 117 102 54 hs0 (by decide) (by decide) (by decide)
  have v5479:Sat 0x202000002000000020000000000000000000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 114 102 86 hs0 (by decide) (by decide) (by decide)
  have v5480:Sat 0x202000002000000000000000000000002000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 114 102 54 hs0 (by decide) (by decide) (by decide)
  have v5481:Sat 0x202000000000000020000000000000002000000000000000000000000000 := q7_B_upper f ⟨117,by decide⟩ 114 86 54 hs0 (by decide) (by decide) (by decide)
  have v5517:Sat 0x888000008000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 117 115 103 hs0 (by decide) (by decide) (by decide)
  have v5518:Sat 0x888000000000000080000000000000000000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 117 115 87 hs0 (by decide) (by decide) (by decide)
  have v5523:Sat 0x880000008000000080000000000000000000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 117 103 87 hs0 (by decide) (by decide) (by decide)
  have v5529:Sat 0x808000008000000080000000000000000000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 115 103 87 hs0 (by decide) (by decide) (by decide)
  have v5530:Sat 0x808000008000000000000000000000008000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 115 103 55 hs0 (by decide) (by decide) (by decide)
  have v5535:Sat 0x800000008000000080000000000000008000000000000000000000000000 := q7_B_upper f ⟨118,by decide⟩ 103 87 55 hs0 (by decide) (by decide) (by decide)
  have v5628:Sat 0x448000400040000000400000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 122 [123, 125, 113, 105, 89, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5629:Sat 0x418000400040000000400000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 123 [122, 125, 113, 105, 89, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5630:Sat 0x58000400040000000400000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 125 [122, 123, 113, 105, 89, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5631:Sat 0x458000000040000000400000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 113 [122, 123, 125, 105, 89, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5632:Sat 0x458000400000000000400000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 105 [122, 123, 125, 113, 89, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5633:Sat 0x458000400040000000000000000000000040000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 89 [122, 123, 125, 113, 105, 57] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5634:Sat 0x458000400040000000400000000000000000000000000000000000000000000 := q7_B_lower f ⟨120,by decide⟩ 57 [122, 123, 125, 113, 105, 89] hs0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5644:Sat 0x28002000200000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 121 114 106 hs0 (by decide) (by decide) (by decide)
  have v5645:Sat 0x28002000000000002000000000000000000000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 121 114 90 hs0 (by decide) (by decide) (by decide)
  have v5646:Sat 0x28002000000000000000000000000000200000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 121 114 58 hs0 (by decide) (by decide) (by decide)
  have v5647:Sat 0x28000000200000002000000000000000000000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 121 106 90 hs0 (by decide) (by decide) (by decide)
  have v5666:Sat 0x20002000200000002000000000000000000000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 114 106 90 hs0 (by decide) (by decide) (by decide)
  have v5668:Sat 0x20002000000000002000000000000000200000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 114 90 58 hs0 (by decide) (by decide) (by decide)
  have v5669:Sat 0x20000000200000002000000000000000200000000000000000000000000000 := q7_B_upper f ⟨121,by decide⟩ 106 90 58 hs0 (by decide) (by decide) (by decide)
  have v5704:Sat 0x88008000800000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 121 115 107 hs0 (by decide) (by decide) (by decide)
  have v5705:Sat 0x88008000000000008000000000000000000000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 121 115 91 hs0 (by decide) (by decide) (by decide)
  have v5707:Sat 0x88000000800000008000000000000000000000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 121 107 91 hs0 (by decide) (by decide) (by decide)
  have v5716:Sat 0x80008000800000008000000000000000000000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 115 107 91 hs0 (by decide) (by decide) (by decide)
  have v5717:Sat 0x80008000800000000000000000000000800000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 115 107 59 hs0 (by decide) (by decide) (by decide)
  have v5718:Sat 0x80008000000000008000000000000000800000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 115 91 59 hs0 (by decide) (by decide) (by decide)
  have v5719:Sat 0x80000000800000008000000000000000800000000000000000000000000000 := q7_B_upper f ⟨122,by decide⟩ 107 91 59 hs0 (by decide) (by decide) (by decide)
  have v5783:Sat 0x2808000008000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 126 121 109 hs0 (by decide) (by decide) (by decide)
  have v5793:Sat 0x8808000008000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 127 121 109 hs0 (by decide) (by decide) (by decide)
  have v5802:Sat 0x808080008000000000000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 121 117 109 hs0 (by decide) (by decide) (by decide)
  have v5803:Sat 0x808080000000000080000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 121 117 93 hs0 (by decide) (by decide) (by decide)
  have v5805:Sat 0x808000008000000080000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 121 109 93 hs0 (by decide) (by decide) (by decide)
  have v5808:Sat 0x800080008000000080000000000000000000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 117 109 93 hs0 (by decide) (by decide) (by decide)
  have v5811:Sat 0x800000008000000080000000000000008000000000000000000000000000000 := q7_B_upper f ⟨124,by decide⟩ 109 93 61 hs0 (by decide) (by decide) (by decide)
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
  have v5979:Sat 0x40000000400040450:=by
    obtain ⟨j,h⟩:=(hp 0 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x40000000400040450 : Nat).testBit (2*(1+((0+0) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5980:Sat 0x4000000040004045000000000000000000000000000000000:=by
    obtain ⟨j,h⟩:=(hp 0 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x4000000040004045000000000000000000000000000000000 : Nat).testBit (2*(1+((0+64) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5981:Sat 0x1000000010001010050:=by
    obtain ⟨j,h⟩:=(hp 3 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x1000000010001010050 : Nat).testBit (2*(1+((3+0) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5982:Sat 0x100000001000101005000000000000000000000000000000000:=by
    obtain ⟨j,h⟩:=(hp 3 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x100000001000101005000000000000000000000000000000000 : Nat).testBit (2*(1+((3+64) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5983:Sat 0x51010001000000010000000000000000:=by
    obtain ⟨j,h⟩:=(hp 63 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x51010001000000010000000000000000 : Nat).testBit (2*(1+((63+0) ^^^ (1 <<< j.val)))) = true:=by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5984:Sat 0x5101000100000001000000000000000000000000000000000000000000000000:=by
    obtain ⟨j,h⟩:=(hp 63 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x5101000100000001000000000000000000000000000000000000000000000000 : Nat).testBit (2*(1+((63+64) ^^^ (1 <<< j.val)))) = true:=by decide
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
  have v6106:Sat 0x2020000020200000:=by
    by_cases h0 : f 10
    · by_cases h1 : f 14
      · by_cases h2 : f 26
        · have h3 : ¬ f 30:=fun h3 => hcycle ⟨9,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=10) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6129:Sat 0x2800000028000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 14
      · by_cases h2 : f 29
        · have h3 : ¬ f 30:=fun h3 => hcycle ⟨12,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6131:Sat 0x2800000000000000000000000000000028000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 14
      · by_cases h2 : f 77
        · have h3 : ¬ f 78:=fun h3 => hcycle ⟨12,by decide⟩ ⟨0,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6132:Sat 0x8800000088000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 15
      · by_cases h2 : f 29
        · have h3 : ¬ f 31:=fun h3 => hcycle ⟨12,by decide⟩ ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=13) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6133:Sat 0x880000000000000088000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 15
      · by_cases h2 : f 45
        · have h3 : ¬ f 47:=fun h3 => hcycle ⟨12,by decide⟩ ⟨1,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=47) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=15) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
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
  have v6135:Sat 0x8000000080000000800000008000000:=by
    by_cases h0 : f 13
    · by_cases h1 : f 29
      · by_cases h2 : f 45
        · have h3 : ¬ f 61:=fun h3 => hcycle ⟨12,by decide⟩ ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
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
  have v6175:Sat 0x200020000000000020002000000000:=by
    by_cases h0 : f 18
    · by_cases h1 : f 26
      · by_cases h2 : f 50
        · have h3 : ¬ f 58:=fun h3 => hcycle ⟨17,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=58) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6185:Sat 0x800080000000000080008000000000:=by
    by_cases h0 : f 19
    · by_cases h1 : f 27
      · by_cases h2 : f 51
        · have h3 : ¬ f 59:=fun h3 => hcycle ⟨18,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6195:Sat 0x2800280000000000:=by
    by_cases h0 : f 21
    · by_cases h1 : f 22
      · by_cases h2 : f 29
        · have h3 : ¬ f 30:=fun h3 => hcycle ⟨20,by decide⟩ ⟨0,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6198:Sat 0x8800880000000000:=by
    by_cases h0 : f 21
    · by_cases h1 : f 23
      · by_cases h2 : f 29
        · have h3 : ¬ f 31:=fun h3 => hcycle ⟨20,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6199:Sat 0x8800000000000000880000000000:=by
    by_cases h0 : f 21
    · by_cases h1 : f 23
      · by_cases h2 : f 53
        · have h3 : ¬ f 55:=fun h3 => hcycle ⟨20,by decide⟩ ⟨1,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6201:Sat 0x8000800000000000800080000000000:=by
    by_cases h0 : f 21
    · by_cases h1 : f 29
      · by_cases h2 : f 53
        · have h3 : ¬ f 61:=fun h3 => hcycle ⟨20,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6219:Sat 0x2a8000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 26
      · by_cases h2 : f 27
        · have h3 : ¬ f 28:=fun h3 => hcycle ⟨24,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=28) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6220:Sat 0x2828000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 26
      · by_cases h2 : f 29
        · have h3 : ¬ f 30:=fun h3 => hcycle ⟨24,by decide⟩ ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6221:Sat 0x280000000000000028000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 26
      · by_cases h2 : f 57
        · have h3 : ¬ f 58:=fun h3 => hcycle ⟨24,by decide⟩ ⟨0,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=58) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6223:Sat 0x8888000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 27
      · by_cases h2 : f 29
        · have h3 : ¬ f 31:=fun h3 => hcycle ⟨24,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=31) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=29) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=25) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6224:Sat 0x880000000000000088000000000000:=by
    by_cases h0 : f 25
    · by_cases h1 : f 27
      · by_cases h2 : f 57
        · have h3 : ¬ f 59:=fun h3 => hcycle ⟨24,by decide⟩ ⟨1,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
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
  have v6277:Sat 0x2020000020200000000000000000:=by
    by_cases h0 : f 34
    · by_cases h1 : f 38
      · by_cases h2 : f 50
        · have h3 : ¬ f 54:=fun h3 => hcycle ⟨33,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=54) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=34) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6300:Sat 0x2800000028000000000000000000:=by
    by_cases h0 : f 37
    · by_cases h1 : f 38
      · by_cases h2 : f 53
        · have h3 : ¬ f 54:=fun h3 => hcycle ⟨36,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=54) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=38) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6303:Sat 0x8800000088000000000000000000:=by
    by_cases h0 : f 37
    · by_cases h1 : f 39
      · by_cases h2 : f 53
        · have h3 : ¬ f 55:=fun h3 => hcycle ⟨36,by decide⟩ ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=37) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6324:Sat 0x282800000000000000000000:=by
    by_cases h0 : f 41
    · by_cases h1 : f 42
      · by_cases h2 : f 45
        · have h3 : ¬ f 46:=fun h3 => hcycle ⟨40,by decide⟩ ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=46) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=41) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6325:Sat 0x280000002800000000000000000000:=by
    by_cases h0 : f 41
    · by_cases h1 : f 42
      · by_cases h2 : f 57
        · have h3 : ¬ f 58:=fun h3 => hcycle ⟨40,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=58) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=42) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=41) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6327:Sat 0x888800000000000000000000:=by
    by_cases h0 : f 41
    · by_cases h1 : f 43
      · by_cases h2 : f 45
        · have h3 : ¬ f 47:=fun h3 => hcycle ⟨40,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=47) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=41) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6330:Sat 0x8080000080800000000000000000000:=by
    by_cases h0 : f 41
    · by_cases h1 : f 45
      · by_cases h2 : f 57
        · have h3 : ¬ f 61:=fun h3 => hcycle ⟨40,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=41) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6361:Sat 0x2a8000000000000000000000000:=by
    by_cases h0 : f 49
    · by_cases h1 : f 50
      · by_cases h2 : f 51
        · have h3 : ¬ f 52:=fun h3 => hcycle ⟨48,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=49) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6365:Sat 0x8888000000000000000000000000:=by
    by_cases h0 : f 49
    · by_cases h1 : f 51
      · by_cases h2 : f 53
        · have h3 : ¬ f 55:=fun h3 => hcycle ⟨48,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=49) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6366:Sat 0x880088000000000000000000000000:=by
    by_cases h0 : f 49
    · by_cases h1 : f 51
      · by_cases h2 : f 57
        · have h3 : ¬ f 59:=fun h3 => hcycle ⟨48,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=49) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6368:Sat 0x8080808000000000000000000000000:=by
    by_cases h0 : f 49
    · by_cases h1 : f 53
      · by_cases h2 : f 57
        · have h3 : ¬ f 61:=fun h3 => hcycle ⟨48,by decide⟩ ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=49) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6471:Sat 0x200020002000200000000000000000000000000000000000:=by
    by_cases h0 : f 70
    · by_cases h1 : f 78
      · by_cases h2 : f 86
        · have h3 : ¬ f 94:=fun h3 => hcycle ⟨69,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=70) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6477:Sat 0x800080008000800000000000000000000000000000000000:=by
    by_cases h0 : f 71
    · by_cases h1 : f 79
      · by_cases h2 : f 87
        · have h3 : ¬ f 95:=fun h3 => hcycle ⟨70,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6478:Sat 0x80008000000000008000800000000000000000000000000000000000:=by
    by_cases h0 : f 71
    · by_cases h1 : f 79
      · by_cases h2 : f 103
        · have h3 : ¬ f 111:=fun h3 => hcycle ⟨70,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=111) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=71) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6496:Sat 0x202000002020000000000000000000000000000000000000:=by
    by_cases h0 : f 74
    · by_cases h1 : f 78
      · by_cases h2 : f 90
        · have h3 : ¬ f 94:=fun h3 => hcycle ⟨73,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=94) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6497:Sat 0x20200000000000002020000000000000000000000000000000000000:=by
    by_cases h0 : f 74
    · by_cases h1 : f 78
      · by_cases h2 : f 106
        · have h3 : ¬ f 110:=fun h3 => hcycle ⟨73,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=110) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=74) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6502:Sat 0x808000008080000000000000000000000000000000000000:=by
    by_cases h0 : f 75
    · by_cases h1 : f 79
      · by_cases h2 : f 91
        · have h3 : ¬ f 95:=fun h3 => hcycle ⟨74,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6503:Sat 0x80800000000000008080000000000000000000000000000000000000:=by
    by_cases h0 : f 75
    · by_cases h1 : f 79
      · by_cases h2 : f 107
        · have h3 : ¬ f 111:=fun h3 => hcycle ⟨74,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=111) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6504:Sat 0x80000000800000008000000080000000000000000000000000000000000000:=by
    by_cases h0 : f 75
    · by_cases h1 : f 91
      · by_cases h2 : f 107
        · have h3 : ¬ f 123:=fun h3 => hcycle ⟨74,by decide⟩ ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=75) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6508:Sat 0x2a800000000000000000000000000000000000000:=by
    by_cases h0 : f 77
    · by_cases h1 : f 78
      · by_cases h2 : f 79
        · have h3 : ¬ f 80:=fun h3 => hcycle ⟨76,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6513:Sat 0x800000008000000080000000800000000000000000000000000000000000000:=by
    by_cases h0 : f 77
    · by_cases h1 : f 93
      · by_cases h2 : f 109
        · have h3 : ¬ f 125:=fun h3 => hcycle ⟨76,by decide⟩ ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=77) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6535:Sat 0x202000000000000020200000000000000000000000000000000000000000:=by
    by_cases h0 : f 82
    · by_cases h1 : f 86
      · by_cases h2 : f 114
        · have h3 : ¬ f 118:=fun h3 => hcycle ⟨81,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6541:Sat 0x808000000000000080800000000000000000000000000000000000000000:=by
    by_cases h0 : f 83
    · by_cases h1 : f 87
      · by_cases h2 : f 115
        · have h3 : ¬ f 119:=fun h3 => hcycle ⟨82,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=83) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6546:Sat 0x2a8000000000000000000000000000000000000000000:=by
    by_cases h0 : f 85
    · by_cases h1 : f 86
      · by_cases h2 : f 87
        · have h3 : ¬ f 88:=fun h3 => hcycle ⟨84,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=88) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6549:Sat 0x880088000000000000000000000000000000000000000000:=by
    by_cases h0 : f 85
    · by_cases h1 : f 87
      · by_cases h2 : f 93
        · have h3 : ¬ f 95:=fun h3 => hcycle ⟨84,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=95) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6559:Sat 0x2a800000000000000000000000000000000000000000000:=by
    by_cases h0 : f 89
    · by_cases h1 : f 90
      · by_cases h2 : f 91
        · have h3 : ¬ f 92:=fun h3 => hcycle ⟨88,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=92) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=91) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6561:Sat 0x28000000000000002800000000000000000000000000000000000000000000:=by
    by_cases h0 : f 89
    · by_cases h1 : f 90
      · by_cases h2 : f 121
        · have h3 : ¬ f 122:=fun h3 => hcycle ⟨88,by decide⟩ ⟨0,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6564:Sat 0x808000000000000080800000000000000000000000000000000000000000000:=by
    by_cases h0 : f 89
    · by_cases h1 : f 93
      · by_cases h2 : f 121
        · have h3 : ¬ f 125:=fun h3 => hcycle ⟨88,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6592:Sat 0x20002000200020000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 98
    · by_cases h1 : f 106
      · by_cases h2 : f 114
        · have h3 : ¬ f 122:=fun h3 => hcycle ⟨97,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6597:Sat 0x808000008080000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 99
    · by_cases h1 : f 103
      · by_cases h2 : f 115
        · have h3 : ¬ f 119:=fun h3 => hcycle ⟨98,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6598:Sat 0x80008000800080000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 99
    · by_cases h1 : f 107
      · by_cases h2 : f 115
        · have h3 : ¬ f 123:=fun h3 => hcycle ⟨98,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=99) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6602:Sat 0x2a800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 102
      · by_cases h2 : f 103
        · have h3 : ¬ f 104:=fun h3 => hcycle ⟨100,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=104) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6604:Sat 0x280000002800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 102
      · by_cases h2 : f 117
        · have h3 : ¬ f 118:=fun h3 => hcycle ⟨100,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6605:Sat 0x88008800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 103
      · by_cases h2 : f 109
        · have h3 : ¬ f 111:=fun h3 => hcycle ⟨100,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=111) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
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
  have v6607:Sat 0x800080008000800000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 101
    · by_cases h1 : f 109
      · by_cases h2 : f 117
        · have h3 : ¬ f 125:=fun h3 => hcycle ⟨100,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6615:Sat 0x2a80000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 105
    · by_cases h1 : f 106
      · by_cases h2 : f 107
        · have h3 : ¬ f 108:=fun h3 => hcycle ⟨104,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=108) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6616:Sat 0x28280000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 105
    · by_cases h1 : f 106
      · by_cases h2 : f 109
        · have h3 : ¬ f 110:=fun h3 => hcycle ⟨104,by decide⟩ ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=110) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6620:Sat 0x808000008080000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 105
    · by_cases h1 : f 109
      · by_cases h2 : f 121
        · have h3 : ¬ f 125:=fun h3 => hcycle ⟨104,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=109) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6633:Sat 0x2a800000000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 113
    · by_cases h1 : f 114
      · by_cases h2 : f 115
        · have h3 : ¬ f 116:=fun h3 => hcycle ⟨112,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6635:Sat 0x28002800000000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 113
    · by_cases h1 : f 114
      · by_cases h2 : f 121
        · have h3 : ¬ f 122:=fun h3 => hcycle ⟨112,by decide⟩ ⟨0,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6637:Sat 0x88008800000000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 113
    · by_cases h1 : f 115
      · by_cases h2 : f 121
        · have h3 : ¬ f 123:=fun h3 => hcycle ⟨112,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6638:Sat 0x808080800000000000000000000000000000000000000000000000000000000:=by
    by_cases h0 : f 113
    · by_cases h1 : f 117
      · by_cases h2 : f 121
        · have h3 : ¬ f 125:=fun h3 => hcycle ⟨112,by decide⟩ ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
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
  let initial : Array Nat := #[0x8080000a00000042020008000000000040020080040000000800010000000,0x8000000102000000400000008000000002000000800000010000000,0x40800040080000000200000000000000000000000800000008000000,0x80000200000000000002000000000008800000000100000000000000000,0x82000000000000000080000000000000010800010000000,0x2000000000000000080000001000000800400010000000,0x2000000000000004000000001000000800400010000000,0x800000080000000000000000000000000000000800400008000000,0x80000000000002000000000000000000000000000000800400010000000,0x4000000002000000000000004000800000040000000000000000000,0x82000000000000000000000000000000000800020000000,0x80000000000000000000420000000000000000002000000,0x2000000000000000080000000000000400000010000000,0x2000000000000000000000000000000800000020000000,0x2000000000000000000000002040000000000000000000,0x2000000000000000040000000040000000000000000000,0x80000000000000080000000000000000000000000000,0x80000000000000000000000000000000000000040000000000000,0x40000080000000,0x400000000000000000000000000000000000000000040000000000000,0x40000000000000000000400000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000,0x10000000,0x8080000800000046000000000000000000000081040000000a00010000000,0x8000000002040000400000004000000002000000400100010000000,0x8008008808000000000000000080000000000000000000000000000000000,0x8000000002000000400000000000010002000000000100010000000,0x100000002000000400000000000050000000000000000050000000,0x4000000002000000000000000000000001000000800400010000000,0x800000088000000000000000000000000000000800000008000000,0x2000000000000004080050000000000000000010000000,0x80008000000080000000400000000040000000000000000000000000000,0x2000000000000004000800000040000000000080000000,0x80000000000000000000020000000000800000008000000,0x8000000000080000000000000000040400000000000000000000000000,0x82000000400000000000000000000000000000010000000,0x1000000000000000000000000040000000400010000000,0x2000000000000000000000002000000000000010000000,0x2000000000000000000400000040000000000000000000,0x80000080000000000000000000000,0x80000000000000000000080000000,0x400000000000000000000000000000000000000000000010000000,0x800000000000000000000000040000000000000,0x10000000000010000000,0x8000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000,0x8040800040080000000000000000008040000000000800000008000000,0x8000000006000000400000000000040002000000080100010000000,0x8000000002040000400000004000000002000000000100010000000,0x8000000002000000000000004080000002000000000100010000000,0x800000080002000000000000000000000080000800000008000000,0x8008000000000080000000800000000080000000000000000000000000000,0x800000080000000000000000000008000000000800000008000000,0x2000000000000004080040000000000400000010000000,0x8000000000000080800000800000000000400000000000000000000000000,0xa800000000000000000000000000000080000000000000000000000000,0x8000000000000000000000000000008080800000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000040000000000000000000000000000000000000000000000,0x4000000080000000000000000000400000000000000000002000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000004000000000040000000000000000000,0x2000000000000000000000000080000000000010000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000,0x80000000000000000000020000000,0x100000000000000000000000000400000000000000000000000000,0x800000000000040000000000000,0x400000000000000000010000000,0x80000000000000000000,0x800000000000000000000000000,0x8200000002000000000000004040000000000000800200050000000,0x8100000002040000400000000000000002000000400100010000000,0x8000000002000000400000004000000002000000400100010000000,0x8000000002000000400000000080000002000000000100010000000,0x800000080002000000000000000000000000000880000008000000,0x80000800000080000000000000000000000000000000800000008000000,0x100000002000000400000000000040000000000000800010000000,0x100000002000000400000000000010000000000000000050000000,0x800000080000000000000000000000000000000800000048000000,0x8000000002000000400000000000000002000000000000010000000,0x8000000002000000000000000080000000000000000000020000000,0x8000000002000000400000000000000000000000000000010000000,0x80000000000000000080400000000000000000002000000,0x400000002000000000000004000000000040000000000000000000,0x1000002000000000000000000000000000000000000020000000,0x810000010000000,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000,0x4000000000000000000000000000000000000000000000000010000000,0x80000000040000000000000,0x8000000040000000000000,0x100000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000,0x4,0x400000000000000000000000000000000,0x100,0x10000000000000000000000000000000000,0x100000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000080808,0x800000000000000000000000800000808,0x800000000000000080000000000000808,0x800000000000000000000000800080008,0x800000000000000080000000000080008,0x800000000000000080000000800000008,0x40000000000000004000000040004005800,0x20000000200000002800,0x200020022000,0x20000000000020022000,0x200000000000000000000000200020002000,0x200000000000000020000000000020002000,0x200000000000000020000000200000002000,0x800080008800,0x80000000800080008000,0x800000000000000000000000800080008000,0x800000000000000080000000000080008000,0x800000000000000080000000800000008000,0x200000000000000022200,0x200000000000200020200,0x4000000000000000400000004000004580000,0x20000020280000,0x2000000020000000280000,0x2000000020000020200000,0x20000000000000000000000020000020200000,0x20000000000000002000000000000020200000,0x20000000000000002000000020000000200000,0x80000080880000,0x8000000000000080880000,0x8000000080000000880000,0x8000000080000080800000,0x80000000000000000000000080000080800000,0x80000000000000008000000000000080800000,0x80000000000000008000000080000000800000,0x8000000a8000000,0x8000000000000000000000000000000a8000000,0x80000000000000028080000,0x80000000800000028000000,0x800000000000000080000000000000028000000,0x800000088080000,0x80000000000000088080000,0x800000088000800,0x80000000000000088000800,0x80000000800000088000000,0x800000000000000000000000800000088000000,0x80000000800000008080000,0x80000000800000008000800,0x100000001000000124101000,0x4000000000000000400000004000000084404000,0x200000000000000000000000000000002a0000000,0x40000000000000004000000000004045800000000,0x20202800000000,0x20000000000000202800000000,0x20000000000020002800000000,0x20000000000020022000000000,0x20000000000020202000000000,0x200000000000000000000000000020202000000000,0x200000000000000020000000000000202000000000,0x200000000000000020000000000020002000000000,0x80808800000000,0x80000000000000808800000000,0x80000000000080008800000000,0x80000000000080808000000000,0x800000000000000000000000000080808000000000,0x800000000000000080000000000000808000000000,0x800000000000000080000000000080008000000000,0xa80800000000,0x800a80000000000,0xa80000000800,0x800000000000000a80000000000,0x8000000000000000000000000000000a80000000000,0x800280800000000,0x800000000000800280000000000,0x8000000000000000000000000000800280000000000,0x8000000000000000800000000000000280000000000,0x800880800000000,0x800000000000000880800000000,0x800880000000800,0x800000000000800880000000000,0x8000000000000000000000000000800880000000000,0x800000000000000880000000800,0x800000000000800080800000000,0x800000000000800080000000800,0x2000000000000002202000000000,0x10000000000000001000000000001000241000001000,0x10000000000000001000000000001001240000001000,0x10000000000000000000000000001001241000001000,0x40000000000000004000000000004000844000004000,0x4000000000004001844000004000,0x2a00000020000,0x200000000000000000000000000000002a00000000000,0x8a8000000000000,0xa8000800000000,0xa8000000080000,0x800000000000000a8000000000000,0x8000000000000000000000000000000a8000000000000,0x828000000080000,0x80000000000000828000000000000,0x800000000000000000000000000000828000000000000,0x80000000000000028000800000000,0x80000000000000028000000080000,0x888000800000000,0x888000000080000,0x80000000000000888000000000000,0x800000000000000000000000000000888000000000000,0x80000000000000088000800000000,0x80000000000000088000000080000,0x2220002000000000,0x2000000000000000000000000000002220000000000000,0x2000000000000000000000000000002020002000000000,0x2000000000000000200000000000002020000000000000,0x2000000000000000000000000000000020002000200000,0x1000000000000000100000000000001120001000100000,0x1000000000000000100000000000001024001000100000,0x1000000000000000100000000000000124001000100000,0x1000000000000000100000000000001124001000000000,0x4000000000000000400000000000004084004000400000,0x4000000000000000400000000000004184000000400000,0x4000000000000000000000000000004184004000400000,0x400000000000004184004000400000,0x2a0020000000000,0x200000000000000000000000000000002a0000000000000,0x80000000000000000000000000000002800000008000000,0x80000000000000000000000000000008800000008000000,0x80000000000000000000000000000000808000008000000,0x80000000000000000000000000000000800080008000000,0x80000000000000008000000000000000800000008000000,0x40000000000000004000000000000004804040004000000,0x40000000000000004000000000000001804040004000000,0x40000000000000004000000000000005800040004000000,0x40000000000000004000000000000005804000004000000,0x40000000000000004000000000000005804040000000000,0x40000000000000000000000000000005804040004000000,0x4000000000000005804040004000000,0x22820000000000000,0x2820200000000000,0x2820000020000000,0x20000000000000002820000000000000,0x2800200020000000,0x2020200020000000,0x200000000000000000000000000000002020200000000000,0x200000000000000000000000000000002020000020000000,0x200000000000000000000000000000002000200020000000,0x28800800000000000,0x8880800000000000,0x8880000080000000,0x800000000000000000000000000000008880000000000000,0x8800800080000000,0x800000000000000000000000000000008800000080000000,0x8080800080000000,0x800000000000000000000000000000008000800080000000,0x4000000000000000000000004000404580000000000000000,0x2020280000000000000000,0x20000020280000000000000000,0x20002020200000000000000000,0x20000000000000000000000000002020200000000000000000,0x20000000000000000000000020000020200000000000000000,0x20000000000000000000000020002000200000000000000000,0x80008000880000000000000000,0x80000000000000000000000000008080800000000000000000,0x80000000000000000000000080000080800000000000000000,0x80000000000000000000000080008000800000000000000000,0x8000000a8000000000000000000,0x80028080000000000000000,0x800000028080000000000000000,0x800080028000000000000000000,0x80028000000000000000800,0x800000000000000000000000000080028000000000000000000,0x800000028000000000000000800,0x800000000000000000000000800000028000000000000000000,0x800000088080000000000000000,0x800000000000000000000000000080088000000000000000000,0x800000088000000000000000800,0x800000000000000000000000800000088000000000000000000,0x800080008080000000000000000,0x800080008000000000000000800,0x1000000000000000000000001000100124000000000000001000,0x1000000000000000000000000000100124100000000000001000,0x1000000000000000000000001000100124100000000000000000,0x8a800000000000000000000,0xa800080000000000000000,0x8000000a800000000000000000000,0xa800000000000000080000,0x8000000000000000000000000000000a800000000000000000000,0x82800080000000000000000,0x80000082800000000000000000000,0x82800000000000000080000,0x80000000000000000000000000000082800000000000000000000,0x80000002800080000000000000000,0x80000002800000000000000080000,0x80000088800000000000000000000,0x88800000000000000080000,0x80000000000000000000000000000088800000000000000000000,0x80000080800080000000000000000,0x80000080800000000000000080000,0x80000000000000000000000080000080800000000000000000000,0x100000000000000000000000100000102400100000000000100000,0x100000112400100000000000100000,0x800000000000000000000000800000808000000000000000000000,0x2a002000000000000000000,0x2a000000000000002000000,0x4000000000000000000000004000000480404000000000004000000,0x4000000000000000000000004000000180404000000000004000000,0x4000000000000000000000004000000580004000000000004000000,0x4000000000000000000000004000000580404000000000000000000,0x2280020000000000000000000,0x282020000000000000000000,0x282000000000000020000000,0x20000000280020000000000000000000,0x280020000000000020000000,0x2888000000000000000000000,0x2880000000000000080000000,0x888000000000000080000000,0x80000000000000000000000000000000808080000000000000000000,0x80000000000000000000000000000000808000000000000080000000,0x80000000000000000000000000000000800080000000000080000000,0x8a8000000000000000000000000,0x800a8000000000000000000000000,0xa8000000080000000000000000,0x8000000000000000000000000000000a8000000000000000000000000,0x80828000000000000000000000000,0x828000000080000000000000000,0x828000000000000000800000000,0x800000000000000000000000000000828000000000000000000000000,0x80028000000080000000000000000,0x80028000000000000000800000000,0x80888000000000000000000000000,0x888000000080000000000000000,0x888000000000000000800000000,0x800000000000000000000000000000888000000000000000000000000,0x80088000000080000000000000000,0x80088000000000000000800000000,0x800000000000000000000000000080088000000000000000000000000,0x80808000000080000000000000000,0x80808000000000000000800000000,0x800000000000000000000000000080808000000000000000000000000,0x1000000000000000000000000000101120000000100000001000000000,0x1000000000000000000000000000101024000000100000001000000000,0x1000000000000000000000000000001124000000100000001000000000,0x1000000000000000000000000000101124000000000000001000000000,0x1000000000000000000000000000101124000000100000000000000000,0x8000000000000000000000000000008280000000000000000000000000,0x8000000000000000000000000000800280000000000000000000000000,0x8000000000000000000000000000000280000000000000008000000000,0x8000000000000000000000000000008088000000000000000000000000,0x8000000000000000000000000000808080000000000000000000000000,0x8000000000000000000000000000800080000000800000000000000000,0x4000000000000000000000000000404084000000400000004000000000,0x4000000000000000000000000000404180000000400000004000000000,0x2a0000002000000000000000000,0x2a0000000000000020000000000,0x200000000000000000000000000000002a0000000000000000000000000,0x20000000000000000000000000000000280000002000000000000000000,0x20000000000000000000000000000000280000000000000020000000000,0x40000000000000000000000000004004804000004000000040000000000,0x40000000000000000000000000004001804000004000000040000000000,0x40000000000000000000000000004005800000004000000040000000000,0x40000000000000000000000000000005804000004000000040000000000,0x40000000000000000000000000004005804000000000000040000000000,0x40000000000000000000000000004005804000004000000000000000000,0x4005804000004000000040000000000,0x22800000020000000000000000000,0x2820000020000000000000000000,0x2820000000000000200000000000,0x200000000000000000000000000000002820000000000000000000000000,0x2800000020000000200000000000,0x2020000020000000200000000000,0x200000000000000000000000000000002020000020000000000000000000,0x28800000000000000800000000000,0x8880000000000000800000000000,0x800000000000000000000000000000008880000000000000000000000000,0x80008800000000000000800000000000,0x8800000080000000800000000000,0x800000000000000000000000000000008800000080000000000000000000,0x8080000080000000800000000000,0x800000000000000000000000000000008080000080000000000000000000,0x800000000000000000000000000000008080000000000000800000000000,0x800000000000000000000000000000008000000080000000800000000000,0x4000000000000000000000000000004480004000400000004000000000000,0x4000000000000000000000000000004180004000400000004000000000000,0x4000000000000000000000000000000580004000400000004000000000000,0x4000000000000000000000000000004580000000400000004000000000000,0x4000000000000000000000000000004580004000000000004000000000000,0x4000000000000000000000000000004580004000400000000000000000000,0x4580004000400000004000000000000,0x2280000000000000020000000000000,0x20280000000000000020000000000000,0x280020002000000000000000000000,0x280020000000000020000000000000,0x280000002000000020000000000000,0x20000000000000000000000000000000280000000000000020000000000000,0x200020002000000020000000000000,0x20000000000000000000000000000000200020002000000000000000000000,0x20000000000000000000000000000000200020000000000020000000000000,0x2880000008000000000000000000000,0x80880000008000000000000000000000,0x880080008000000000000000000000,0x880080000000000080000000000000,0x80000000000000000000000000000000880000000000000080000000000000,0x800080008000000080000000000000,0x80000000000000000000000000000000800080008000000000000000000000,0x80000000000000000000000000000000800080000000000080000000000000,0x80000000000000000000000000000000800000008000000080000000000000,0x202a00000000000000000000000000000,0x202800200000000000000000000000000,0x8080800080000000000000000000000,0x8080800000000000800000000000000,0x8080000080000000800000000000000,0x800000000000000000000000000000008080000080000000000000000000000,0x800000000000000000000000000000008080000000000000800000000000000,0x8000800080000000800000000000000,0x800000000000000000000000000000008000800080000000000000000000000,0x800000000000000000000000000000008000800000000000800000000000000,0x800000000000000000000000000000008000000080000000800000000000000,0x8080800000000000000000000000000000008,0x80000080800000000000000000000000000000008,0x8000000000000080800000000000000000000000000000008,0x8000000000008000800000000000000000000000000000008,0x202020000000000000000000000000000000200,0x2000002020000000000000000000000000000000200,0x2000200020000000000000000000000000000000200,0x200000000000200020000000000000000000000000000000200,0xa80800000000000000000000000000000000,0x800000000000000880800000000000000000000000000000000,0x400000004000400580000000000000000000000000000000400,0x20000002280000000000000000000000000000000000,0x20002000280000000000000000000000000000000000,0x2000280000000000000000000000000000002000,0x20002002200000000000000000000000000000000000,0x2000000020002000200000000000000000000000000000000000,0x20002000200000000000000000000000000000002000,0x2000000000002000200000000000000000000000000000002000,0x2000000020000000200000000000000000000000000000002000,0x8002880000000000000000000000000000000000,0x8000000000008002800000000000000000000000000000000000,0x8000000080000002800000000000000000000000000000000000,0x8000000000008000880000000000000000000000000000000000,0x8000000080000000880000000000000000000000000000000000,0x8000000080008000800000000000000000000000000000000000,0x80008000800000000000000000000000000000008000,0x8000000000008000800000000000000000000000000000008000,0x8000000080000000800000000000000000000000000000008000,0x2a20000000000000000000000000000000000,0x20002820000000000000000000000000000000000,0x20000000000000002820000000000000000000000000000000000,0x200000002220000000000000000000000000000000000,0x20000000000000002220000000000000000000000000000000000,0x20000000000020002020000000000000000000000000000000000,0x40000000400000458000000000000000000000000000000040000,0x2000002028000000000000000000000000000000000000,0x200000000000002028000000000000000000000000000000000000,0x200000002000000028000000000000000000000000000000000000,0x2000002220000000000000000000000000000000000000,0x200000000000002220000000000000000000000000000000000000,0x200000002000000220000000000000000000000000000000000000,0x200000002000002020000000000000000000000000000000000000,0x2000002020000000000000000000000000000000200000,0x200000000000002020000000000000000000000000000000200000,0x200000002000000020000000000000000000000000000000200000,0x800000000000008280000000000000000000000000000000000000,0x8000008088000000000000000000000000000000000000,0x800000000000008088000000000000000000000000000000000000,0x800000008000000088000000000000000000000000000000000000,0x800000008000008080000000000000000000000000000000000000,0x8000008080000000000000000000000000000000800000,0x800000000000008080000000000000000000000000000000800000,0x800000008000000080000000000000000000000000000000800000,0x20280020000000000000000000000000000000000,0x2000000000000000280020000000000000000000000000000000000,0x1000000010000010250000000000000000000000000000001000000,0xa808000000000000000000000000000000000000,0xa800080000000000000000000000000000000000,0x8000000a800000000000000000000000000000000000000,0x800000000000000a800000000000000000000000000000000000000,0xa800000000000000000000000000000008000000,0x80000002808000000000000000000000000000000000000,0x8000000000000002808000000000000000000000000000000000000,0x80000002800080000000000000000000000000000000000,0x8000000000000002800080000000000000000000000000000000000,0x8000000080000002800000000000000000000000000000000000000,0x80000002800000000000000000000000000000008000000,0x80000008808000000000000000000000000000000000000,0x8000000000000008808000000000000000000000000000000000000,0x80000008800080000000000000000000000000000000000,0x8000000000000008800080000000000000000000000000000000000,0x8000000080000008800000000000000000000000000000000000000,0x80000008800000000000000000000000000000008000000,0x8000000000000008800000000000000000000000000000008000000,0x8000000080000000808000000000000000000000000000000000000,0x8000000080000000800080000000000000000000000000000000000,0x10000000100000002410100000000000000000000000000010000000,0x10000000100000012400100000000000000000000000000010000000,0x10000000100000012410000000000000000000000000000010000000,0x10000000000000012410100000000000000000000000000010000000,0x100000012410100000000000000000000000000010000000,0x40000000400000008440400000000000000000000000000040000000,0x40000000400000018040400000000000000000000000000040000000,0x40000000400000018400400000000000000000000000000040000000,0x40000000400000018440000000000000000000000000000040000000,0x40000000000000018440400000000000000000000000000040000000,0x40000000400000018440400000000000000000000000000000000000,0x2a200000000000000000000000000000000000000,0x2a002000000000000000000000000000000000000,0x200000002a000000000000000000000000000000000000000,0x20000000000000002a000000000000000000000000000000000000000,0x2a000000000000000000000000000000200000000,0x400000000000404580000000000000000000000000000000400000000,0x2000000000000002280000000000000000000000000000000000000000,0x2020280000000000000000000000000000000000000000,0x2000000000000020280000000000000000000000000000000000000000,0x2000000000002000280000000000000000000000000000000000000000,0x2022200000000000000000000000000000000000000000,0x2000000000000022200000000000000000000000000000000000000000,0x2000000000002002200000000000000000000000000000000000000000,0x2000000000002020200000000000000000000000000000000000000000,0x2020200000000000000000000000000000002000000000,0x2000000000000020200000000000000000000000000000002000000000,0x2000000000002000200000000000000000000000000000002000000000,0x8002880000000000000000000000000000000000000000,0x8082800000000000000000000000000000000000000000,0x8000000000000082800000000000000000000000000000000000000000,0x8000000000008002800000000000000000000000000000000000000000,0x8000000000000080880000000000000000000000000000000000000000,0x8000000000008000880000000000000000000000000000000000000000,0x8000000000008080800000000000000000000000000000000000000000,0x8080800000000000000000000000000000008000000000,0x8000000000000080800000000000000000000000000000008000000000,0x8000000000008000800000000000000000000000000000008000000000,0x2a00000020000000000000000000000000000000000,0x202800000020000000000000000000000000000000000,0x20002800000020000000000000000000000000000000000,0x20000000000000002800000020000000000000000000000000000000000,0x20002200000020000000000000000000000000000000000,0x20202000000020000000000000000000000000000000000,0x20000000000020002000000020000000000000000000000000000000000,0x10000000000010102500000000000000000000000000000010000000000,0xa8080000000000000000000000000000000000000000,0x800a8000000000000000000000000000000000000000000,0x800000000000000a8000000000000000000000000000000000000000000,0xa8000000000000000000000000000000080000000000,0x80028080000000000000000000000000000000000000000,0x80000000000000028080000000000000000000000000000000000000000,0x80028000000080000000000000000000000000000000000,0x80000000000080028000000000000000000000000000000000000000000,0x80028000000000000000000000000000000080000000000,0x80000000000000028000000080000000000000000000000000000000000,0x80088080000000000000000000000000000000000000000,0x80088000000080000000000000000000000000000000000,0x80000000000080088000000000000000000000000000000000000000000,0x80088000000000000000000000000000000080000000000,0x80000000000000088000000000000000000000000000000080000000000,0x80000000000080008080000000000000000000000000000000000000000,0x80000000000080008000000080000000000000000000000000000000000,0x80000000000080008000000000000000000000000000000080000000000,0x100000000000100120100000100000000000000000000000100000000000,0x100000000000100024100000100000000000000000000000100000000000,0x100000000000100124000000100000000000000000000000100000000000,0x100000000000100124100000000000000000000000000000100000000000,0x100124100000100000000000000000000000100000000000,0x800088800000000000000000000000000000000000000000,0x400000000000400084400000400000000000000000000000400000000000,0x400000000000400184000000400000000000000000000000400000000000,0x400000000000000184400000400000000000000000000000400000000000,0x400000000000400184400000000000000000000000000000400000000000,0x2a2000000000000000000000000000000000000000000,0x2a0000002000000000000000000000000000000000000,0x2a0000000000000000000000000000002000000000000,0x8a800000000000000000000000000000000000000000000,0xa800080000000000000000000000000000000000000000,0xa800000008000000000000000000000000000000000000,0x800000000000000a800000000000000000000000000000000000000000000,0xa800000000000000000000000000000008000000000000,0x82800080000000000000000000000000000000000000000,0x82800000008000000000000000000000000000000000000,0x8000000000000082800000000000000000000000000000000000000000000,0x82800000000000000000000000000000008000000000000,0x8000000000000002800080000000000000000000000000000000000000000,0x8000000000000002800000008000000000000000000000000000000000000,0x88800080000000000000000000000000000000000000000,0x88800000008000000000000000000000000000000000000,0x8000000000000088800000000000000000000000000000000000000000000,0x88800000000000000000000000000000008000000000000,0x8000000000000008800000008000000000000000000000000000000000000,0x8000000000000080800080000000000000000000000000000000000000000,0x8000000000000080800000008000000000000000000000000000000000000,0x22800000000000000000000000000000020000000000000,0x202800000000000000000000000000000020000000000000,0x2800200000000000000000000000000020000000000000,0x20000000000000002000000020000000000000000000000020000000000000,0x10000000000000102400100010000000000000000000000010000000000000,0x10000000000000012400100010000000000000000000000010000000000000,0x10000000000000112400100000000000000000000000000010000000000000,0x10000000000000112400100010000000000000000000000000000000000000,0x40000000000000408400400040000000000000000000000040000000000000,0x40000000000000418000400040000000000000000000000040000000000000,0x40000000000000018400400040000000000000000000000040000000000000,0x40000000000000418400000040000000000000000000000040000000000000,0x40000000000000418400400000000000000000000000000040000000000000,0x418400400040000000000000000000000040000000000000,0x2a002000000000000000000000000000000000000000000,0x2a000000200000000000000000000000000000000000000,0x2a000000000000000000000000000000200000000000000,0x28002000000000000000000000000000200000000000000,0x800000000000000280000000000000000000000000000000800000000000000,0x800000000000000880000000000000000000000000000000800000000000000,0x800000000000000080800000000000000000000000000000800000000000000,0x800000000000000080008000000000000000000000000000800000000000000,0x400000000000000180404000400000000000000000000000400000000000000,0x400000000000000580400000400000000000000000000000400000000000000,0x282020000000000000000000000000000000000000000000,0x282000002000000000000000000000000000000000000000,0x280020002000000000000000000000000000000000000000,0x202020002000000000000000000000000000000000000000,0x202020000000000000000000000000002000000000000000,0x202000002000000000000000000000002000000000000000,0x200020002000000000000000000000002000000000000000,0x888000008000000000000000000000000000000000000000,0x880080008000000000000000000000000000000000000000,0x880080000000000000000000000000008000000000000000,0x880000008000000000000000000000008000000000000000,0x808080008000000000000000000000000000000000000000,0x808000008000000000000000000000008000000000000000,0x400040458000000000000000000000000000000040000000000000000,0x202028000000000000000000000000000000000000000000000000,0x2000200028000000000000000000000000000000000000000000000000,0x2000002220000000000000000000000000000000000000000000000000,0x2000200220000000000000000000000000000000000000000000000000,0x2000202020000000000000000000000000000000000000000000000000,0x202020000000000000000000000000000000200000000000000000,0x2000002020000000000000000000000000000000200000000000000000,0x2000200020000000000000000000000000000000200000000000000000,0x808280000000000000000000000000000000000000000000000000,0x8000008280000000000000000000000000000000000000000000000000,0x8000800280000000000000000000000000000000000000000000000000,0x808088000000000000000000000000000000000000000000000000,0x8000008088000000000000000000000000000000000000000000000000,0x8000800088000000000000000000000000000000000000000000000000,0x8000808080000000000000000000000000000000000000000000000000,0x808080000000000000000000000000000000800000000000000000,0x8000008080000000000000000000000000000000800000000000000000,0x8000800080000000000000000000000000000000800000000000000000,0x20000000280000000000000020000000000000000000000000000000000,0x2000220000000000000020000000000000000000000000000000000,0x20000000220000000000000020000000000000000000000000000000000,0x2020200000000000000020000000000000000000000000000000000,0x20000020200000000000000020000000000000000000000000000000000,0x20002000200000000000000020000000000000000000000000000000000,0x800a800000000000000000000000000000000000000000000000000,0x8000000a800000000000000000000000000000000000000000000000000,0xa800000000000000000000000000000008000000000000000000,0x80000002808000000000000000000000000000000000000000000000000,0x8008808000000000000000000000000000000000000000000000000,0x80000008808000000000000000000000000000000000000000000000000,0x80008008800000000000000000000000000000000000000000000000000,0x8008800000000000000080000000000000000000000000000000000,0x8008800000000000000000000000000000008000000000000000000,0x80000008800000000000000080000000000000000000000000000000000,0x80008000808000000000000000000000000000000000000000000000000,0x80008000800000000000000080000000000000000000000000000000000,0x80008000800000000000000000000000000000008000000000000000000,0x100010012400000000000000100000000000000010000000000000000000,0x100010012410000000000000000000000000000010000000000000000000,0x400040008440000000000000400000000000000040000000000000000000,0x400040018040000000000000400000000000000040000000000000000000,0x400040018400000000000000400000000000000040000000000000000000,0x400000018440000000000000400000000000000040000000000000000000,0x40018440000000000000400000000000000040000000000000000000,0x400040018440000000000000000000000000000040000000000000000000,0x2a200000000000000000000000000000000000000000000000000,0x2a000000000000002000000000000000000000000000000000000,0x28200000000000000000000000000000200000000000000000000,0x28000000000000002000000000000000200000000000000000000,0x8a80000000000000000000000000000000000000000000000000000,0xa80008000000000000000000000000000000000000000000000000,0x8000000a80000000000000000000000000000000000000000000000000000,0xa80000000000000008000000000000000000000000000000000000,0x8000008280000000000000000000000000000000000000000000000000000,0x8280000000000000000000000000000000800000000000000000000,0x8000000280008000000000000000000000000000000000000000000000000,0x8000000280000000000000008000000000000000000000000000000000000,0x8000000280000000000000000000000000000000800000000000000000000,0x8880008000000000000000000000000000000000000000000000000,0x8000008880000000000000000000000000000000000000000000000000000,0x8880000000000000008000000000000000000000000000000000000,0x8880000000000000000000000000000000800000000000000000000,0x8000000880008000000000000000000000000000000000000000000000000,0x8000000880000000000000008000000000000000000000000000000000000,0x8000008080008000000000000000000000000000000000000000000000000,0x8000008080000000000000008000000000000000000000000000000000000,0x22200000000000000020000000000000000000000000000000000000,0x2200020000000000000000000000000002000000000000000000000,0x10000010240010000000000010000000000000001000000000000000000000,0x10000001240010000000000010000000000000001000000000000000000000,0x10000011240000000000000010000000000000001000000000000000000000,0x10000011240010000000000000000000000000001000000000000000000000,0x40000040840040000000000040000000000000004000000000000000000000,0x40000041800040000000000040000000000000004000000000000000000000,0x40000001840040000000000040000000000000004000000000000000000000,0x40000041840000000000000040000000000000004000000000000000000000,0x41840040000000000040000000000000004000000000000000000000,0x40000041840040000000000000000000000000004000000000000000000000,0x40000041840040000000000040000000000000000000000000000000000000,0x2a00200000000000000000000000000000000000000000000000000,0x2a00000000000000200000000000000000000000000000000000000,0x400000048040400000000000400000000000000040000000000000000000000,0x400000018040400000000000400000000000000040000000000000000000000,0x400000058000400000000000400000000000000040000000000000000000000,0x400000058040000000000000400000000000000040000000000000000000000,0x58040400000000000400000000000000040000000000000000000000,0x400000058040400000000000000000000000000040000000000000000000000,0x400000058040400000000000400000000000000000000000000000000000000,0x28202000000000000000000000000000000000000000000000000000,0x28200000000000002000000000000000000000000000000000000000,0x28002000000000002000000000000000000000000000000000000000,0x88808000000000000000000000000000000000000000000000000000,0x88800000000000008000000000000000000000000000000000000000,0x88008000000000008000000000000000000000000000000000000000,0x80808000000000008000000000000000000000000000000000000000,0x80808000000000000000000000000000800000000000000000000000,0x80800000000000008000000000000000800000000000000000000000,0x80008000000000008000000000000000800000000000000000000000,0x8a800000000000000000000000000000000000000000000000000000000,0x800a800000000000000000000000000000000000000000000000000000000,0xa800000008000000000000000000000000000000000000000000000000,0xa800000000000000080000000000000000000000000000000000000000,0xa800000000000000000000000000000008000000000000000000000000,0x8082800000000000000000000000000000000000000000000000000000000,0x82800000008000000000000000000000000000000000000000000000000,0x82800000000000000080000000000000000000000000000000000000000,0x8002800000000000000000000000000000008000000000000000000000000,0x8088800000000000000000000000000000000000000000000000000000000,0x88800000008000000000000000000000000000000000000000000000000,0x88800000000000000080000000000000000000000000000000000000000,0x88800000000000000000000000000000008000000000000000000000000,0x8008800000008000000000000000000000000000000000000000000000000,0x8008800000000000000080000000000000000000000000000000000000000,0x8080800000008000000000000000000000000000000000000000000000000,0x8080800000000000000080000000000000000000000000000000000000000,0x222000000000000000000000000000000020000000000000000000000000,0x22000000020000000000000000000000020000000000000000000000000,0x10102400000010000000100000000000000010000000000000000000000000,0x10012400000010000000100000000000000010000000000000000000000000,0x112400000010000000100000000000000010000000000000000000000000,0x10112400000000000000100000000000000010000000000000000000000000,0x10112400000010000000000000000000000010000000000000000000000000,0x28000000000000000800000000000000080000000000000000000000000,0x40408400000040000000400000000000000040000000000000000000000000,0x40418000000040000000400000000000000040000000000000000000000000,0x40018400000040000000400000000000000040000000000000000000000000,0x418400000040000000400000000000000040000000000000000000000000,0x40418400000000000000400000000000000040000000000000000000000000,0x40418400000040000000000000000000000040000000000000000000000000,0x40418400000040000000400000000000000000000000000000000000000000,0x2a000000200000000000000000000000000000000000000000000000000,0x2a000000000000002000000000000000000000000000000000000000000,0x2a000000000000000000000000000000200000000000000000000000000,0x2028000000000000002000000000000000000000000000000000000000000,0x200028000000000000002000000000000000000000000000000000000000000,0x28000000000000002000000000000000200000000000000000000000000,0xa80000000000000000000000000000000800000000000000000000000000,0x280000000800000000000000000000000800000000000000000000000000,0x400480400000400000004000000000000000400000000000000000000000000,0x400180400000400000004000000000000000400000000000000000000000000,0x400580000000400000004000000000000000400000000000000000000000000,0x580400000400000004000000000000000400000000000000000000000000,0x400580400000000000004000000000000000400000000000000000000000000,0x400580400000400000000000000000000000400000000000000000000000000,0x282000002000000000000000000000000000000000000000000000000000,0x282000000000000020000000000000000000000000000000000000000000,0x280000002000000020000000000000000000000000000000000000000000,0x280000002000000000000000000000002000000000000000000000000000,0x202000002000000020000000000000000000000000000000000000000000,0x202000002000000000000000000000002000000000000000000000000000,0x202000000000000020000000000000002000000000000000000000000000,0x888000008000000000000000000000000000000000000000000000000000,0x888000000000000080000000000000000000000000000000000000000000,0x880000008000000080000000000000000000000000000000000000000000,0x808000008000000080000000000000000000000000000000000000000000,0x808000008000000000000000000000008000000000000000000000000000,0x800000008000000080000000000000008000000000000000000000000000,0x448000400040000000400000000000000040000000000000000000000000000,0x418000400040000000400000000000000040000000000000000000000000000,0x58000400040000000400000000000000040000000000000000000000000000,0x458000000040000000400000000000000040000000000000000000000000000,0x458000400000000000400000000000000040000000000000000000000000000,0x458000400040000000000000000000000040000000000000000000000000000,0x458000400040000000400000000000000000000000000000000000000000000,0x28002000200000000000000000000000000000000000000000000000000000,0x28002000000000002000000000000000000000000000000000000000000000,0x28002000000000000000000000000000200000000000000000000000000000,0x28000000200000002000000000000000000000000000000000000000000000,0x20002000200000002000000000000000000000000000000000000000000000,0x20002000000000002000000000000000200000000000000000000000000000,0x20000000200000002000000000000000200000000000000000000000000000,0x88008000800000000000000000000000000000000000000000000000000000,0x88008000000000008000000000000000000000000000000000000000000000,0x88000000800000008000000000000000000000000000000000000000000000,0x80008000800000008000000000000000000000000000000000000000000000,0x80008000800000000000000000000000800000000000000000000000000000,0x80008000000000008000000000000000800000000000000000000000000000,0x80000000800000008000000000000000800000000000000000000000000000,0x2808000008000000000000000000000000000000000000000000000000000000,0x8808000008000000000000000000000000000000000000000000000000000000,0x808080008000000000000000000000000000000000000000000000000000000,0x808080000000000080000000000000000000000000000000000000000000000,0x808000008000000080000000000000000000000000000000000000000000000,0x800080008000000080000000000000000000000000000000000000000000000,0x800000008000000080000000000000008000000000000000000000000000000,0x20,0x2000000000000000000000000000000000,0x80,0x8000000000000000000000000000000000,0x1000000000000000000000000000000010000000,0x4000000000000000000000000000000040000000,0x10000000000000000000000000000000100000000000,0x40000000000000000000000000000000400000000000,0x1000000000000000000000000000000010000000000000,0x4000000000000000000000000000000040000000000000,0x40000000000000000000000000000000400000000000000,0x1000000000000000000000000000000010000000000000000000,0x4000000000000000000000000000000040000000000000000000,0x100000000000000000000000000000001000000000000000000000,0x400000000000000000000000000000004000000000000000000000,0x4000000000000000000000000000000040000000000000000000000,0x1000000000000000000000000000000010000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000,0x40000000000000000000000000000000400000000000000000000000000,0x4000000000000000000000000000000040000000000000000000000000000,0x40000000400040450,0x4000000040004045000000000000000000000000000000000,0x1000000010001010050,0x100000001000101005000000000000000000000000000000000,0x51010001000000010000000000000000,0x5101000100000001000000000000000000000000000000000000000000000000,0x80800000000000000000000000000000808,0x8000800000000000000000000000000080008,0x80000000800000000000000000000000800000008,0x8000000000000000800000000000000080000000000000008,0x2020000000000000000000000000000020200,0x200020000000000000000000000000002000200,0x2000000020000000000000000000000020000000200,0x200000000000000020000000000000002000000000000000200,0x2000200000000000000000000000000020002000,0x2020000020200000,0x2800000028000000,0x2800000000000000000000000000000028000000,0x8800000088000000,0x880000000000000088000000,0x8800000000000000000000000000000088000000,0x8000000080000000800000008000000,0x22000000000000000000000000000000220000000,0x2020000000000000202000000000,0x200020000000000020002000000000,0x800080000000000080008000000000,0x2800280000000000,0x8800880000000000,0x8800000000000000880000000000,0x8000800000000000800080000000000,0x2a8000000000000,0x2828000000000000,0x280000000000000028000000000000,0x8888000000000000,0x880000000000000088000000000000,0x20000000000000002000000000000000200000000000000020000000000000000,0x2020000020200000000000000000,0x2800000028000000000000000000,0x8800000088000000000000000000,0x282800000000000000000000,0x280000002800000000000000000000,0x888800000000000000000000,0x8080000080800000000000000000000,0x2a8000000000000000000000000,0x8888000000000000000000000000,0x880088000000000000000000000000,0x8080808000000000000000000000000,0x200020002000200000000000000000000000000000000000,0x800080008000800000000000000000000000000000000000,0x80008000000000008000800000000000000000000000000000000000,0x202000002020000000000000000000000000000000000000,0x20200000000000002020000000000000000000000000000000000000,0x808000008080000000000000000000000000000000000000,0x80800000000000008080000000000000000000000000000000000000,0x80000000800000008000000080000000000000000000000000000000000000,0x2a800000000000000000000000000000000000000,0x800000008000000080000000800000000000000000000000000000000000000,0x202000000000000020200000000000000000000000000000000000000000,0x808000000000000080800000000000000000000000000000000000000000,0x2a8000000000000000000000000000000000000000000,0x880088000000000000000000000000000000000000000000,0x2a800000000000000000000000000000000000000000000,0x28000000000000002800000000000000000000000000000000000000000000,0x808000000000000080800000000000000000000000000000000000000000000,0x20002000200020000000000000000000000000000000000000000000000000,0x808000008080000000000000000000000000000000000000000000000000,0x80008000800080000000000000000000000000000000000000000000000000,0x2a800000000000000000000000000000000000000000000000000,0x280000002800000000000000000000000000000000000000000000000000,0x88008800000000000000000000000000000000000000000000000000,0x880000008800000000000000000000000000000000000000000000000000,0x800080008000800000000000000000000000000000000000000000000000000,0x2a80000000000000000000000000000000000000000000000000000,0x28280000000000000000000000000000000000000000000000000000,0x808000008080000000000000000000000000000000000000000000000000000,0x2a800000000000000000000000000000000000000000000000000000000,0x28002800000000000000000000000000000000000000000000000000000000,0x88008800000000000000000000000000000000000000000000000000000000,0x808080800000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010,0x2000400000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,0x8001000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000,0x80010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000,0x200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000,0x800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000,0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000,0x8001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000,0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
  have initialGood : ∀ x ∈ initial, Sat x := (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v232050) (q7_array_single_sound (f:=f) v268634)) (q7_array_append_sound (q7_array_single_sound (f:=f) v100973) (q7_array_single_sound (f:=f) v46282))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v269112) (q7_array_single_sound (f:=f) v245833)) (q7_array_append_sound (q7_array_single_sound (f:=f) v245839) (q7_array_single_sound (f:=f) v100895)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v245757) (q7_array_single_sound (f:=f) v305389)) (q7_array_append_sound (q7_array_single_sound (f:=f) v176238) (q7_array_single_sound (f:=f) v309548))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v269121) (q7_array_single_sound (f:=f) v262701)) (q7_array_append_sound (q7_array_single_sound (f:=f) v304822) (q7_array_single_sound (f:=f) v305572))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v318295) (q7_array_single_sound (f:=f) v330069)) (q7_array_append_sound (q7_array_single_sound (f:=f) v332258) (q7_array_single_sound (f:=f) v333249))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v337105) (q7_array_single_sound (f:=f) v338693)) (q7_array_append_sound (q7_array_single_sound (f:=f) v326476) (q7_array_single_sound (f:=f) v232006)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v268546) (q7_array_single_sound (f:=f) v90824)) (q7_array_append_sound (q7_array_single_sound (f:=f) v268650) (q7_array_single_sound (f:=f) v269024))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v245804) (q7_array_single_sound (f:=f) v100480)) (q7_array_append_sound (q7_array_single_sound (f:=f) v269105) (q7_array_append_sound (q7_array_single_sound (f:=f) v301775) (q7_array_single_sound (f:=f) v305227))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v98800) (q7_array_single_sound (f:=f) v308800)) (q7_array_append_sound (q7_array_single_sound (f:=f) v269014) (q7_array_single_sound (f:=f) v189894))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v269069) (q7_array_single_sound (f:=f) v305492)) (q7_array_append_sound (q7_array_single_sound (f:=f) v313833) (q7_array_single_sound (f:=f) v319731)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v244538) (q7_array_single_sound (f:=f) v333112)) (q7_array_append_sound (q7_array_single_sound (f:=f) v218944) (q7_array_single_sound (f:=f) v334481))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v349219) (q7_array_single_sound (f:=f) v100982)) (q7_array_append_sound (q7_array_single_sound (f:=f) v268655) (q7_array_append_sound (q7_array_single_sound (f:=f) v268633) (q7_array_single_sound (f:=f) v268661)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v100123) (q7_array_single_sound (f:=f) v121409)) (q7_array_append_sound (q7_array_single_sound (f:=f) v99724) (q7_array_single_sound (f:=f) v269099))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v133353) (q7_array_single_sound (f:=f) v129319)) (q7_array_append_sound (q7_array_single_sound (f:=f) v80792) (q7_array_single_sound (f:=f) v337085)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v309809) (q7_array_single_sound (f:=f) v305468)) (q7_array_append_sound (q7_array_single_sound (f:=f) v268493) (q7_array_single_sound (f:=f) v337063))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v337079) (q7_array_single_sound (f:=f) v319732)) (q7_array_append_sound (q7_array_single_sound (f:=f) v304116) (q7_array_append_sound (q7_array_single_sound (f:=f) v333247) (q7_array_single_sound (f:=f) v239613)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v337023) (q7_array_single_sound (f:=f) v346706)) (q7_array_append_sound (q7_array_single_sound (f:=f) v244944) (q7_array_single_sound (f:=f) v268553))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v268571) (q7_array_single_sound (f:=f) v268649)) (q7_array_append_sound (q7_array_single_sound (f:=f) v100067) (q7_array_single_sound (f:=f) v100804)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v269022) (q7_array_single_sound (f:=f) v269033)) (q7_array_append_sound (q7_array_single_sound (f:=f) v100954) (q7_array_single_sound (f:=f) v268775))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v267418) (q7_array_single_sound (f:=f) v268798)) (q7_array_append_sound (q7_array_single_sound (f:=f) v309804) (q7_array_append_sound (q7_array_single_sound (f:=f) v305427) (q7_array_single_sound (f:=f) v265625)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v245665) (q7_array_single_sound (f:=f) v337062)) (q7_array_append_sound (q7_array_single_sound (f:=f) v319675) (q7_array_single_sound (f:=f) v230485))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v332802) (q7_array_single_sound (f:=f) v333252)) (q7_array_append_sound (q7_array_single_sound (f:=f) v338261) (q7_array_single_sound (f:=f) v349207)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1) (q7_array_single_sound (f:=f) v2)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3) (q7_array_single_sound (f:=f) v4))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5) (q7_array_single_sound (f:=f) v6)) (q7_array_append_sound (q7_array_single_sound (f:=f) v34) (q7_array_append_sound (q7_array_single_sound (f:=f) v36) (q7_array_single_sound (f:=f) v37))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v39) (q7_array_single_sound (f:=f) v40)) (q7_array_append_sound (q7_array_single_sound (f:=f) v41) (q7_array_single_sound (f:=f) v234))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v251) (q7_array_single_sound (f:=f) v258)) (q7_array_append_sound (q7_array_single_sound (f:=f) v259) (q7_array_single_sound (f:=f) v271)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v272) (q7_array_single_sound (f:=f) v273)) (q7_array_append_sound (q7_array_single_sound (f:=f) v310) (q7_array_single_sound (f:=f) v322))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v323) (q7_array_single_sound (f:=f) v324)) (q7_array_append_sound (q7_array_single_sound (f:=f) v325) (q7_array_append_sound (q7_array_single_sound (f:=f) v360) (q7_array_single_sound (f:=f) v369)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v423) (q7_array_single_sound (f:=f) v433)) (q7_array_append_sound (q7_array_single_sound (f:=f) v439) (q7_array_single_sound (f:=f) v455))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v456) (q7_array_single_sound (f:=f) v457)) (q7_array_append_sound (q7_array_single_sound (f:=f) v461) (q7_array_single_sound (f:=f) v495)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v496) (q7_array_single_sound (f:=f) v501)) (q7_array_append_sound (q7_array_single_sound (f:=f) v507) (q7_array_single_sound (f:=f) v508))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v509) (q7_array_single_sound (f:=f) v513)) (q7_array_append_sound (q7_array_single_sound (f:=f) v575) (q7_array_append_sound (q7_array_single_sound (f:=f) v577) (q7_array_single_sound (f:=f) v580))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v585) (q7_array_single_sound (f:=f) v587)) (q7_array_append_sound (q7_array_single_sound (f:=f) v589) (q7_array_single_sound (f:=f) v590))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v592) (q7_array_single_sound (f:=f) v593)) (q7_array_append_sound (q7_array_single_sound (f:=f) v595) (q7_array_single_sound (f:=f) v596)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v601) (q7_array_single_sound (f:=f) v604)) (q7_array_append_sound (q7_array_single_sound (f:=f) v666) (q7_array_single_sound (f:=f) v702))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v713) (q7_array_single_sound (f:=f) v798)) (q7_array_append_sound (q7_array_single_sound (f:=f) v806) (q7_array_single_sound (f:=f) v808))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v811) (q7_array_single_sound (f:=f) v821)) (q7_array_append_sound (q7_array_single_sound (f:=f) v827) (q7_array_single_sound (f:=f) v828))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v831) (q7_array_single_sound (f:=f) v834)) (q7_array_append_sound (q7_array_single_sound (f:=f) v868) (q7_array_single_sound (f:=f) v870)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v873) (q7_array_single_sound (f:=f) v879)) (q7_array_append_sound (q7_array_single_sound (f:=f) v880) (q7_array_single_sound (f:=f) v883))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v886) (q7_array_single_sound (f:=f) v947)) (q7_array_append_sound (q7_array_single_sound (f:=f) v948) (q7_array_append_sound (q7_array_single_sound (f:=f) v949) (q7_array_single_sound (f:=f) v950))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v951) (q7_array_single_sound (f:=f) v952)) (q7_array_append_sound (q7_array_single_sound (f:=f) v957) (q7_array_single_sound (f:=f) v958))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v961) (q7_array_single_sound (f:=f) v962)) (q7_array_append_sound (q7_array_single_sound (f:=f) v964) (q7_array_single_sound (f:=f) v966)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v967) (q7_array_single_sound (f:=f) v968)) (q7_array_append_sound (q7_array_single_sound (f:=f) v969) (q7_array_single_sound (f:=f) v973))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v978) (q7_array_single_sound (f:=f) v1016)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1035) (q7_array_append_sound (q7_array_single_sound (f:=f) v1036) (q7_array_single_sound (f:=f) v1039)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1076) (q7_array_single_sound (f:=f) v1082)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1085) (q7_array_single_sound (f:=f) v1087))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1133) (q7_array_single_sound (f:=f) v1134)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1135) (q7_array_single_sound (f:=f) v1136)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1137) (q7_array_single_sound (f:=f) v1139)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1140) (q7_array_single_sound (f:=f) v1141))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1143) (q7_array_single_sound (f:=f) v1145)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1148) (q7_array_append_sound (q7_array_single_sound (f:=f) v1149) (q7_array_single_sound (f:=f) v1150)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1151) (q7_array_single_sound (f:=f) v1153)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1155) (q7_array_single_sound (f:=f) v1200))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1203) (q7_array_single_sound (f:=f) v1212)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1215) (q7_array_single_sound (f:=f) v1217)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1220) (q7_array_single_sound (f:=f) v1221)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1222) (q7_array_single_sound (f:=f) v1224))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1262) (q7_array_single_sound (f:=f) v1265)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1267) (q7_array_append_sound (q7_array_single_sound (f:=f) v1268) (q7_array_single_sound (f:=f) v1270)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1273) (q7_array_single_sound (f:=f) v1332)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1342) (q7_array_single_sound (f:=f) v1348))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1351) (q7_array_single_sound (f:=f) v1353)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1354) (q7_array_single_sound (f:=f) v1355)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1356) (q7_array_single_sound (f:=f) v1357)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1358) (q7_array_single_sound (f:=f) v1359))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1360) (q7_array_single_sound (f:=f) v1361)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1366) (q7_array_append_sound (q7_array_single_sound (f:=f) v1367) (q7_array_single_sound (f:=f) v1368))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1370) (q7_array_single_sound (f:=f) v1386)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1388) (q7_array_single_sound (f:=f) v1390))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1393) (q7_array_single_sound (f:=f) v1412)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1426) (q7_array_single_sound (f:=f) v1427)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1429) (q7_array_single_sound (f:=f) v1430)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1434) (q7_array_single_sound (f:=f) v1436))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1443) (q7_array_single_sound (f:=f) v1543)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1550) (q7_array_append_sound (q7_array_single_sound (f:=f) v1551) (q7_array_single_sound (f:=f) v1570)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1572) (q7_array_single_sound (f:=f) v1574)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1577) (q7_array_single_sound (f:=f) v1616))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1624) (q7_array_single_sound (f:=f) v1626)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1629) (q7_array_single_sound (f:=f) v1693)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1696) (q7_array_single_sound (f:=f) v1697)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1700) (q7_array_single_sound (f:=f) v1701))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1702) (q7_array_single_sound (f:=f) v1703)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1704) (q7_array_append_sound (q7_array_single_sound (f:=f) v1707) (q7_array_single_sound (f:=f) v1712)))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1713) (q7_array_single_sound (f:=f) v1714)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1716) (q7_array_single_sound (f:=f) v1722))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1780) (q7_array_single_sound (f:=f) v1782)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1783) (q7_array_single_sound (f:=f) v1877)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1878) (q7_array_single_sound (f:=f) v1879)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1880) (q7_array_single_sound (f:=f) v1881))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1882) (q7_array_single_sound (f:=f) v1883)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1884) (q7_array_single_sound (f:=f) v1885))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1886) (q7_array_single_sound (f:=f) v1889)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1893) (q7_array_single_sound (f:=f) v1894))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1895) (q7_array_single_sound (f:=f) v1902)) (q7_array_append_sound (q7_array_single_sound (f:=f) v1905) (q7_array_single_sound (f:=f) v1906)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v1965) (q7_array_single_sound (f:=f) v1970)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2000) (q7_array_single_sound (f:=f) v2014))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2016) (q7_array_single_sound (f:=f) v2098)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2099) (q7_array_append_sound (q7_array_single_sound (f:=f) v2100) (q7_array_single_sound (f:=f) v2103))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2106) (q7_array_single_sound (f:=f) v2110)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2112) (q7_array_single_sound (f:=f) v2114))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2115) (q7_array_single_sound (f:=f) v2155)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2158) (q7_array_single_sound (f:=f) v2172)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2182) (q7_array_single_sound (f:=f) v2185)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2188) (q7_array_single_sound (f:=f) v2247))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2248) (q7_array_single_sound (f:=f) v2249)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2251) (q7_array_append_sound (q7_array_single_sound (f:=f) v2252) (q7_array_single_sound (f:=f) v2253)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2254) (q7_array_single_sound (f:=f) v2255)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2256) (q7_array_single_sound (f:=f) v2257))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2262) (q7_array_single_sound (f:=f) v2263)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2264) (q7_array_single_sound (f:=f) v2265)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2266) (q7_array_single_sound (f:=f) v2267)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2268) (q7_array_single_sound (f:=f) v2272))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2273) (q7_array_single_sound (f:=f) v2274)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2334) (q7_array_append_sound (q7_array_single_sound (f:=f) v2335) (q7_array_single_sound (f:=f) v2337)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2338) (q7_array_single_sound (f:=f) v2339)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2349) (q7_array_single_sound (f:=f) v2352))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2355) (q7_array_single_sound (f:=f) v2359)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2368) (q7_array_single_sound (f:=f) v2373)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2376) (q7_array_single_sound (f:=f) v2377)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2385) (q7_array_single_sound (f:=f) v2386))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2387) (q7_array_single_sound (f:=f) v2396)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2397) (q7_array_append_sound (q7_array_single_sound (f:=f) v2468) (q7_array_single_sound (f:=f) v2469)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2470) (q7_array_single_sound (f:=f) v2471)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2472) (q7_array_single_sound (f:=f) v2473))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2474) (q7_array_single_sound (f:=f) v2477)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2481) (q7_array_single_sound (f:=f) v2482)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2483) (q7_array_single_sound (f:=f) v2487)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2503) (q7_array_single_sound (f:=f) v2504))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2528) (q7_array_single_sound (f:=f) v2542)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2543) (q7_array_append_sound (q7_array_single_sound (f:=f) v2545) (q7_array_single_sound (f:=f) v2547))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2548) (q7_array_single_sound (f:=f) v2553)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2554) (q7_array_single_sound (f:=f) v2555))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2559) (q7_array_single_sound (f:=f) v2652)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2653) (q7_array_single_sound (f:=f) v2654)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2655) (q7_array_single_sound (f:=f) v2656)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2657) (q7_array_single_sound (f:=f) v2658))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2662) (q7_array_single_sound (f:=f) v2666)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2668) (q7_array_append_sound (q7_array_single_sound (f:=f) v2669) (q7_array_single_sound (f:=f) v2671)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2673) (q7_array_single_sound (f:=f) v2690)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2691) (q7_array_single_sound (f:=f) v2692))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2711) (q7_array_single_sound (f:=f) v2725)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2728) (q7_array_single_sound (f:=f) v2729)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2733) (q7_array_single_sound (f:=f) v2740)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2741) (q7_array_single_sound (f:=f) v2742))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2743) (q7_array_single_sound (f:=f) v2759)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2764) (q7_array_append_sound (q7_array_single_sound (f:=f) v2826) (q7_array_single_sound (f:=f) v2827))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2829) (q7_array_single_sound (f:=f) v2830)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2831) (q7_array_single_sound (f:=f) v2832))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v2833) (q7_array_single_sound (f:=f) v2834)) (q7_array_append_sound (q7_array_single_sound (f:=f) v2835) (q7_array_single_sound (f:=f) v3010)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3012) (q7_array_single_sound (f:=f) v3013)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3016) (q7_array_single_sound (f:=f) v3148))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3150) (q7_array_single_sound (f:=f) v3153)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3154) (q7_array_append_sound (q7_array_single_sound (f:=f) v3173) (q7_array_single_sound (f:=f) v3190)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3210) (q7_array_single_sound (f:=f) v3217)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3224) (q7_array_single_sound (f:=f) v3226))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3234) (q7_array_single_sound (f:=f) v3246)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3247) (q7_array_single_sound (f:=f) v3248)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3249) (q7_array_single_sound (f:=f) v3268)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3277) (q7_array_single_sound (f:=f) v3279))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3287) (q7_array_single_sound (f:=f) v3289)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3298) (q7_array_append_sound (q7_array_single_sound (f:=f) v3299) (q7_array_single_sound (f:=f) v3300))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3301) (q7_array_single_sound (f:=f) v3319)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3324) (q7_array_single_sound (f:=f) v3326))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3335) (q7_array_single_sound (f:=f) v3336)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3345) (q7_array_single_sound (f:=f) v3399)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3409) (q7_array_single_sound (f:=f) v3410)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3415) (q7_array_single_sound (f:=f) v3419))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3420) (q7_array_single_sound (f:=f) v3425)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3431) (q7_array_append_sound (q7_array_single_sound (f:=f) v3432) (q7_array_single_sound (f:=f) v3433)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3437) (q7_array_single_sound (f:=f) v3462)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3471) (q7_array_single_sound (f:=f) v3472))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3477) (q7_array_single_sound (f:=f) v3483)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3484) (q7_array_single_sound (f:=f) v3485)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3489) (q7_array_single_sound (f:=f) v3512)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3517) (q7_array_single_sound (f:=f) v3545))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3549) (q7_array_single_sound (f:=f) v3550)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3551) (q7_array_append_sound (q7_array_single_sound (f:=f) v3552) (q7_array_single_sound (f:=f) v3553)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3555) (q7_array_single_sound (f:=f) v3556)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3558) (q7_array_single_sound (f:=f) v3559))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3561) (q7_array_single_sound (f:=f) v3562)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3565) (q7_array_single_sound (f:=f) v3566)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3568) (q7_array_single_sound (f:=f) v3569)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3571) (q7_array_single_sound (f:=f) v3572))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3573) (q7_array_single_sound (f:=f) v3577)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3580) (q7_array_append_sound (q7_array_single_sound (f:=f) v3637) (q7_array_single_sound (f:=f) v3638)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3639) (q7_array_single_sound (f:=f) v3640)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3641) (q7_array_single_sound (f:=f) v3678))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3679) (q7_array_single_sound (f:=f) v3680)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3681) (q7_array_single_sound (f:=f) v3682)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3684) (q7_array_single_sound (f:=f) v3685)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3686) (q7_array_single_sound (f:=f) v3687))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3688) (q7_array_single_sound (f:=f) v3689)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3774) (q7_array_append_sound (q7_array_single_sound (f:=f) v3780) (q7_array_single_sound (f:=f) v3782))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3784) (q7_array_single_sound (f:=f) v3787)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3792) (q7_array_single_sound (f:=f) v3794))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3797) (q7_array_single_sound (f:=f) v3803)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3804) (q7_array_single_sound (f:=f) v3807)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3810) (q7_array_single_sound (f:=f) v3830)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3834) (q7_array_single_sound (f:=f) v3836))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3839) (q7_array_single_sound (f:=f) v3846)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3849) (q7_array_append_sound (q7_array_single_sound (f:=f) v3855) (q7_array_single_sound (f:=f) v3856)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3859) (q7_array_single_sound (f:=f) v3862)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3883) (q7_array_single_sound (f:=f) v3887))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3890) (q7_array_single_sound (f:=f) v3893)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3900) (q7_array_single_sound (f:=f) v3906)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3912) (q7_array_single_sound (f:=f) v3920)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3923) (q7_array_single_sound (f:=f) v3924))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3926) (q7_array_single_sound (f:=f) v3927)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3928) (q7_array_append_sound (q7_array_single_sound (f:=f) v3930) (q7_array_single_sound (f:=f) v3932))))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3933) (q7_array_single_sound (f:=f) v3934)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3935) (q7_array_single_sound (f:=f) v3938))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3942) (q7_array_single_sound (f:=f) v3943)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3944) (q7_array_single_sound (f:=f) v3947)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v3949) (q7_array_single_sound (f:=f) v3954)) (q7_array_append_sound (q7_array_single_sound (f:=f) v3956) (q7_array_single_sound (f:=f) v4010))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4011) (q7_array_single_sound (f:=f) v4012)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4014) (q7_array_single_sound (f:=f) v4015))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4032) (q7_array_single_sound (f:=f) v4052)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4054) (q7_array_single_sound (f:=f) v4055))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4056) (q7_array_single_sound (f:=f) v4059)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4061) (q7_array_single_sound (f:=f) v4063)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4109) (q7_array_single_sound (f:=f) v4110)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4111) (q7_array_single_sound (f:=f) v4112))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4113) (q7_array_single_sound (f:=f) v4114)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4115) (q7_array_append_sound (q7_array_single_sound (f:=f) v4116) (q7_array_single_sound (f:=f) v4117))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4119) (q7_array_single_sound (f:=f) v4121)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4124) (q7_array_single_sound (f:=f) v4125))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4126) (q7_array_single_sound (f:=f) v4127)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4131) (q7_array_single_sound (f:=f) v4135)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4137) (q7_array_single_sound (f:=f) v4165)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4169) (q7_array_single_sound (f:=f) v4172))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4195) (q7_array_single_sound (f:=f) v4197)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4198) (q7_array_append_sound (q7_array_single_sound (f:=f) v4200) (q7_array_single_sound (f:=f) v4202)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4238) (q7_array_single_sound (f:=f) v4239)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4240) (q7_array_single_sound (f:=f) v4241))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4242) (q7_array_single_sound (f:=f) v4243)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4246) (q7_array_single_sound (f:=f) v4247)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4249) (q7_array_single_sound (f:=f) v4256)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4309) (q7_array_single_sound (f:=f) v4319))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4325) (q7_array_single_sound (f:=f) v4328)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4331) (q7_array_append_sound (q7_array_single_sound (f:=f) v4333) (q7_array_single_sound (f:=f) v4342)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4343) (q7_array_single_sound (f:=f) v4346)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4362) (q7_array_single_sound (f:=f) v4364))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4366) (q7_array_single_sound (f:=f) v4369)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4403) (q7_array_single_sound (f:=f) v4406)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4408) (q7_array_single_sound (f:=f) v4410)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4412) (q7_array_single_sound (f:=f) v4416))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4519) (q7_array_single_sound (f:=f) v4526)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4530) (q7_array_append_sound (q7_array_single_sound (f:=f) v4537) (q7_array_single_sound (f:=f) v4540)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4546) (q7_array_single_sound (f:=f) v4548)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4550) (q7_array_single_sound (f:=f) v4553))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4578) (q7_array_single_sound (f:=f) v4579)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4582) (q7_array_single_sound (f:=f) v4588)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4589) (q7_array_single_sound (f:=f) v4592)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4598) (q7_array_single_sound (f:=f) v4600))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4602) (q7_array_single_sound (f:=f) v4605)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4637) (q7_array_append_sound (q7_array_single_sound (f:=f) v4645) (q7_array_single_sound (f:=f) v4647))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4651) (q7_array_single_sound (f:=f) v4653)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4656) (q7_array_single_sound (f:=f) v4668))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4669) (q7_array_single_sound (f:=f) v4671)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4673) (q7_array_single_sound (f:=f) v4682)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4683) (q7_array_single_sound (f:=f) v4686)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4687) (q7_array_single_sound (f:=f) v4688))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4689) (q7_array_single_sound (f:=f) v4692)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4698) (q7_array_append_sound (q7_array_single_sound (f:=f) v4699) (q7_array_single_sound (f:=f) v4756)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4759) (q7_array_single_sound (f:=f) v4796)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4797) (q7_array_single_sound (f:=f) v4798))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4799) (q7_array_single_sound (f:=f) v4800)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4801) (q7_array_single_sound (f:=f) v4803)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4806) (q7_array_single_sound (f:=f) v4811)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4817) (q7_array_single_sound (f:=f) v4853))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4854) (q7_array_single_sound (f:=f) v4855)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4856) (q7_array_append_sound (q7_array_single_sound (f:=f) v4859) (q7_array_single_sound (f:=f) v4861))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4862) (q7_array_single_sound (f:=f) v4865)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4866) (q7_array_single_sound (f:=f) v4868))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4869) (q7_array_single_sound (f:=f) v4870)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4871) (q7_array_single_sound (f:=f) v4872)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4875) (q7_array_single_sound (f:=f) v4878)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4881) (q7_array_single_sound (f:=f) v4922))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4926) (q7_array_single_sound (f:=f) v4941)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4942) (q7_array_append_sound (q7_array_single_sound (f:=f) v4943) (q7_array_single_sound (f:=f) v4945)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4982) (q7_array_single_sound (f:=f) v4983)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4984) (q7_array_single_sound (f:=f) v4985))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4986) (q7_array_single_sound (f:=f) v4987)) (q7_array_append_sound (q7_array_single_sound (f:=f) v4988) (q7_array_single_sound (f:=f) v4990)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v4992) (q7_array_single_sound (f:=f) v5074)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5075) (q7_array_single_sound (f:=f) v5076))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5077) (q7_array_single_sound (f:=f) v5078)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5079) (q7_array_append_sound (q7_array_single_sound (f:=f) v5080) (q7_array_single_sound (f:=f) v5086))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5088) (q7_array_single_sound (f:=f) v5091)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5146) (q7_array_single_sound (f:=f) v5148))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5151) (q7_array_single_sound (f:=f) v5157)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5158) (q7_array_single_sound (f:=f) v5161)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5164) (q7_array_single_sound (f:=f) v5223)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5224) (q7_array_single_sound (f:=f) v5225))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5226) (q7_array_single_sound (f:=f) v5227)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5228) (q7_array_append_sound (q7_array_single_sound (f:=f) v5229) (q7_array_single_sound (f:=f) v5230)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5234) (q7_array_single_sound (f:=f) v5238)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5239) (q7_array_single_sound (f:=f) v5240))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5241) (q7_array_single_sound (f:=f) v5242)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5243) (q7_array_single_sound (f:=f) v5248)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5249) (q7_array_single_sound (f:=f) v5293)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5298) (q7_array_single_sound (f:=f) v5311))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5312) (q7_array_single_sound (f:=f) v5313)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5314) (q7_array_append_sound (q7_array_single_sound (f:=f) v5315) (q7_array_single_sound (f:=f) v5331)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5352) (q7_array_single_sound (f:=f) v5353)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5354) (q7_array_single_sound (f:=f) v5355))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5356) (q7_array_single_sound (f:=f) v5357)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5358) (q7_array_single_sound (f:=f) v5361)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5362) (q7_array_single_sound (f:=f) v5363)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5366) (q7_array_single_sound (f:=f) v5369))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5373) (q7_array_single_sound (f:=f) v5413)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5422) (q7_array_append_sound (q7_array_single_sound (f:=f) v5444) (q7_array_single_sound (f:=f) v5445)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5446) (q7_array_single_sound (f:=f) v5447)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5448) (q7_array_single_sound (f:=f) v5449))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5457) (q7_array_single_sound (f:=f) v5458)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5463) (q7_array_single_sound (f:=f) v5464)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5479) (q7_array_single_sound (f:=f) v5480)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5481) (q7_array_single_sound (f:=f) v5517))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5518) (q7_array_single_sound (f:=f) v5523)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5529) (q7_array_append_sound (q7_array_single_sound (f:=f) v5530) (q7_array_single_sound (f:=f) v5535))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5628) (q7_array_single_sound (f:=f) v5629)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5630) (q7_array_single_sound (f:=f) v5631))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5632) (q7_array_single_sound (f:=f) v5633)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5634) (q7_array_single_sound (f:=f) v5644)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5645) (q7_array_single_sound (f:=f) v5646)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5647) (q7_array_single_sound (f:=f) v5666))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5668) (q7_array_single_sound (f:=f) v5669)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5704) (q7_array_append_sound (q7_array_single_sound (f:=f) v5705) (q7_array_single_sound (f:=f) v5707)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5716) (q7_array_single_sound (f:=f) v5717)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5718) (q7_array_single_sound (f:=f) v5719))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5783) (q7_array_single_sound (f:=f) v5793)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5802) (q7_array_single_sound (f:=f) v5803)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5805) (q7_array_single_sound (f:=f) v5808)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5811) (q7_array_single_sound (f:=f) v5959))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5960) (q7_array_single_sound (f:=f) v5961)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5962) (q7_array_append_sound (q7_array_single_sound (f:=f) v5963) (q7_array_single_sound (f:=f) v5964)))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5965) (q7_array_single_sound (f:=f) v5966)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5967) (q7_array_single_sound (f:=f) v5968))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5969) (q7_array_single_sound (f:=f) v5970)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5971) (q7_array_single_sound (f:=f) v5972)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5973) (q7_array_single_sound (f:=f) v5974)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5975) (q7_array_single_sound (f:=f) v5976))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5977) (q7_array_single_sound (f:=f) v5978)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5979) (q7_array_single_sound (f:=f) v5980))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5981) (q7_array_single_sound (f:=f) v5982)) (q7_array_append_sound (q7_array_single_sound (f:=f) v5983) (q7_array_single_sound (f:=f) v5984))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v5999) (q7_array_single_sound (f:=f) v6002)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6004) (q7_array_single_sound (f:=f) v6005)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6039) (q7_array_single_sound (f:=f) v6042)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6044) (q7_array_single_sound (f:=f) v6045))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6067) (q7_array_single_sound (f:=f) v6106)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6129) (q7_array_append_sound (q7_array_single_sound (f:=f) v6131) (q7_array_single_sound (f:=f) v6132))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6133) (q7_array_single_sound (f:=f) v6134)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6135) (q7_array_single_sound (f:=f) v6140))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6173) (q7_array_single_sound (f:=f) v6175)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6185) (q7_array_single_sound (f:=f) v6195)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6198) (q7_array_single_sound (f:=f) v6199)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6201) (q7_array_single_sound (f:=f) v6219))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6220) (q7_array_single_sound (f:=f) v6221)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6223) (q7_array_append_sound (q7_array_single_sound (f:=f) v6224) (q7_array_single_sound (f:=f) v6256)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6277) (q7_array_single_sound (f:=f) v6300)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6303) (q7_array_single_sound (f:=f) v6324))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6325) (q7_array_single_sound (f:=f) v6327)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6330) (q7_array_single_sound (f:=f) v6361)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6365) (q7_array_single_sound (f:=f) v6366)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6368) (q7_array_single_sound (f:=f) v6471))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6477) (q7_array_single_sound (f:=f) v6478)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6496) (q7_array_append_sound (q7_array_single_sound (f:=f) v6497) (q7_array_single_sound (f:=f) v6502)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6503) (q7_array_single_sound (f:=f) v6504)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6508) (q7_array_single_sound (f:=f) v6513))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6535) (q7_array_single_sound (f:=f) v6541)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6546) (q7_array_single_sound (f:=f) v6549)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6559) (q7_array_single_sound (f:=f) v6561)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6564) (q7_array_single_sound (f:=f) v6592))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6597) (q7_array_single_sound (f:=f) v6598)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6602) (q7_array_append_sound (q7_array_single_sound (f:=f) v6604) (q7_array_single_sound (f:=f) v6605)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6606) (q7_array_single_sound (f:=f) v6607)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6615) (q7_array_single_sound (f:=f) v6616))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6620) (q7_array_single_sound (f:=f) v6633)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6635) (q7_array_single_sound (f:=f) v6637)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6638) (q7_array_single_sound (f:=f) v6661)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6663) (q7_array_single_sound (f:=f) v6665))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6667) (q7_array_single_sound (f:=f) v6672)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6675) (q7_array_append_sound (q7_array_single_sound (f:=f) v6677) (q7_array_single_sound (f:=f) v6679))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6681) (q7_array_single_sound (f:=f) v6687)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6690) (q7_array_single_sound (f:=f) v6692))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6694) (q7_array_single_sound (f:=f) v6696)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6708) (q7_array_single_sound (f:=f) v6710)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6712) (q7_array_single_sound (f:=f) v6717)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6718) (q7_array_single_sound (f:=f) v6722))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6725) (q7_array_single_sound (f:=f) v6727)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6732) (q7_array_append_sound (q7_array_single_sound (f:=f) v6733) (q7_array_single_sound (f:=f) v6737)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6739) (q7_array_single_sound (f:=f) v6740)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6742) (q7_array_single_sound (f:=f) v6747))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6748) (q7_array_single_sound (f:=f) v6752)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6754) (q7_array_single_sound (f:=f) v6756)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6757) (q7_array_single_sound (f:=f) v6762)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6763) (q7_array_single_sound (f:=f) v6767))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6769) (q7_array_single_sound (f:=f) v6771)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6777) (q7_array_append_sound (q7_array_single_sound (f:=f) v6778) (q7_array_single_sound (f:=f) v6782))))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6784) (q7_array_single_sound (f:=f) v6786)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6792) (q7_array_single_sound (f:=f) v6793))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6797) (q7_array_single_sound (f:=f) v6799)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6801) (q7_array_single_sound (f:=f) v6807)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6808) (q7_array_single_sound (f:=f) v6812)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6814) (q7_array_single_sound (f:=f) v6816))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6822) (q7_array_single_sound (f:=f) v6823)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6827) (q7_array_append_sound (q7_array_single_sound (f:=f) v6829) (q7_array_single_sound (f:=f) v6831)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6837) (q7_array_single_sound (f:=f) v6838)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6842) (q7_array_single_sound (f:=f) v6844))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6845) (q7_array_single_sound (f:=f) v6847)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6852) (q7_array_single_sound (f:=f) v6853)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6857) (q7_array_single_sound (f:=f) v6859)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6860) (q7_array_single_sound (f:=f) v6861))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6862) (q7_array_single_sound (f:=f) v6867)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6868) (q7_array_append_sound (q7_array_single_sound (f:=f) v6872) (q7_array_single_sound (f:=f) v6874))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6875) (q7_array_single_sound (f:=f) v6876)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6877) (q7_array_single_sound (f:=f) v6882))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6883) (q7_array_single_sound (f:=f) v6887)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6889) (q7_array_single_sound (f:=f) v6890)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6891) (q7_array_single_sound (f:=f) v6892)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6897) (q7_array_single_sound (f:=f) v6898))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6902) (q7_array_single_sound (f:=f) v6904)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6906) (q7_array_append_sound (q7_array_single_sound (f:=f) v6912) (q7_array_single_sound (f:=f) v6913)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6917) (q7_array_single_sound (f:=f) v6919)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6921) (q7_array_single_sound (f:=f) v6927))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6928) (q7_array_single_sound (f:=f) v6932)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6934) (q7_array_single_sound (f:=f) v6936)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6942) (q7_array_single_sound (f:=f) v6943)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6947) (q7_array_single_sound (f:=f) v6949))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6951) (q7_array_single_sound (f:=f) v6957)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6958) (q7_array_append_sound (q7_array_single_sound (f:=f) v6962) (q7_array_single_sound (f:=f) v6964)))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6966) (q7_array_single_sound (f:=f) v6972)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6973) (q7_array_single_sound (f:=f) v6977))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6979) (q7_array_single_sound (f:=f) v6980)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6982) (q7_array_single_sound (f:=f) v6987)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6988) (q7_array_single_sound (f:=f) v6992)) (q7_array_append_sound (q7_array_single_sound (f:=f) v6994) (q7_array_single_sound (f:=f) v6995))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v6996) (q7_array_single_sound (f:=f) v6997)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7002) (q7_array_append_sound (q7_array_single_sound (f:=f) v7003) (q7_array_single_sound (f:=f) v7009)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7010) (q7_array_single_sound (f:=f) v7011)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7012) (q7_array_single_sound (f:=f) v7017))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7018) (q7_array_single_sound (f:=f) v7024)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7026) (q7_array_single_sound (f:=f) v7032)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7033) (q7_array_single_sound (f:=f) v7039)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7041) (q7_array_single_sound (f:=f) v7042))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7047) (q7_array_single_sound (f:=f) v7048)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7054) (q7_array_append_sound (q7_array_single_sound (f:=f) v7057) (q7_array_single_sound (f:=f) v7062))))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7063) (q7_array_single_sound (f:=f) v7071)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7072) (q7_array_single_sound (f:=f) v7078))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7086) (q7_array_single_sound (f:=f) v7092)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7093) (q7_array_single_sound (f:=f) v7101)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7107) (q7_array_single_sound (f:=f) v7108)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7116) (q7_array_single_sound (f:=f) v7122))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7123) (q7_array_single_sound (f:=f) v7131)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7137) (q7_array_append_sound (q7_array_single_sound (f:=f) v7138) (q7_array_single_sound (f:=f) v7146)))))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7152) (q7_array_single_sound (f:=f) v7153)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7161) (q7_array_single_sound (f:=f) v7167))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7168) (q7_array_single_sound (f:=f) v7176)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7182) (q7_array_single_sound (f:=f) v7183)))) (q7_array_append_sound (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7191) (q7_array_single_sound (f:=f) v7197)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7198) (q7_array_single_sound (f:=f) v7206))) (q7_array_append_sound (q7_array_append_sound (q7_array_single_sound (f:=f) v7617) (q7_array_single_sound (f:=f) v7618)) (q7_array_append_sound (q7_array_single_sound (f:=f) v7619) (q7_array_append_sound (q7_array_single_sound (f:=f) v7620) (q7_array_single_sound (f:=f) v7621))))))))))))
  let packed : List (Nat × Nat) := [(64,0x10468005d10c65247810864e33d00c65047600864c33c10864e47410c65233b00864c47200c65033a11050805f11050605f11050405f11050205f11050005f1104fe05f11042805f11042605f11042405f11042205f11042005f11041e05f11041c05f1103a405f1103a205f11037a05f11037805f11037605f11037405f11037205f11037005f10434a05d10434805d1108b205f01034605e1108ae05f01034405e1108aa05f01034205e1108a605f01034005e1048a205d00433e05c10489e05d00433c05c10489a05d00433a05c10489605d00433805c1003240601003220600100ea05e0100e805e00488a05c1040ce05d00488605c1040cc05d00488205c1040ca05d00487e05c1040c805d00487a05c1040c605d00487605c1040c405d),(64,0x4789723a25f89703a311896e3a047496c39c1148b639b0209683ab1209063ac0249643b01248fa3b160095e4b05fc94e3a45e495a4ae5e094a39e5c89564ac5c49463995ac9544955909524905748744a857087238c5e094a4a65dc93e39d5c49464a45c093a3985a894449458c94248f5708724a056c87038b5c093a49e5bc9323975a493849358893648e56c87049a56886e38a5a093049258492e48d56886e49656486c38946c92239646c92239546c92239446c92239300c65039246891839146891839046891838f46891838e00864c38d1009140602006ba06101091005e11068e05f01090c05e11068c05f01090805e11068a05f01090405e11068805f00490005c10468605d0048fc05c10468405d0048f805c10468205d0048f405c),(64,0x1484023e505c17232d0982da4f71986003310289ea3b51289e83b616838c4f31a838e4f20689e232e0a80f833316c39c4ef1ac39e4ee06c9da32f0ac1063340449d63df1448fe3e004c9d23e914c9d03ea15c9c44e705c9cc32d06c1424e50cc1444e416c9c632f1cc41a33716c4164e11cc4184e006c9be32f0cc1463370549ba3f31549b83f40581564db05c1624da1589b232c15c43232d0509ae3ee15090e3ef1743bc4d507411c3301409a63d90409a43d80389a23ca1386a03cb5f89944cf5fc94e3a313899a3cb0389983ca0349963c41346963c54749904c95dc93e39c01498e39a1148f639b03098a3bf13090a3c06549844c34849663b46389804c148096a3af61c9624bf5fc94e4be5dc93e4bd47c9783a96189763aa11c9743a6),(64,0x1b08da2b309c20853819421653719ca0c3320b4a6a3350a4a685320242385330842344730b4a6233509420e5300b826012c02423e52e08423c4731b4a583351a453c52b1bc5902be4e49fa4294b09b03f24b09b03f14b09b03f04ac9d43ed4ac9d43ec4ac9d43eb4a49d83e34a49d83e24a49d83e149098c3c349098c3c249098c3c16709883b94849663b34849663b248096a3ae48096a3ad6189a03a85f89943a10c81fc5151c84e83361b4a26335194a242bf1bc6fe2c104ca200d80ec6a60d71cca1c3371ec63050d18c4f62e81ac54050b1b454450a0a454c5090aca103340b4a0e3350bc26c12b1b4a0a3351a45505041bc5902be08ca0442d18ca0242e1ac4fc50019c4fa4ff0ac9fc33409c2023320849f84271849024280489f43e4),(64,0x1ccaf23371c4aac50f0741c23300741cc3300c81385751c840433606c10257316cae432f0ac1045711ac3a03340e427c56f1c428256e1e4a1e3390a80f656c1a839033319c51a56a09c21e33216cad032f1ec63424f0448fe56616447c5651483f41f80448fe5631483f45621544361f80781d456006417a0e61acabc33418c4f42b518cab82b91ec6f82b803025455a0902524771e4ab03391f4aae30e1a470830c1845b85551445ba4751e4aa633914447c5521e86f0551184aa04751c45b830f12053654e1905344791383d432a06c31854b16c63c32f08424654902424847319057854713057a479190a785451b0a882b313057a4791383d832a18453e54112454247506ca2232f0c828253e1c85ae33619c52e3321a8a76333188a742b1),(64,0xc4a7e5b91d45b016112455c5b718455a4751d45b65b50d429a338074b6633007c1e458518c4f65b11dc60e57d0d4b5e3380dc2de5ae0c42885ad0d42c03381b4b563351b858e5aa1343ba59b1308c85a81908e24790b4b4c3350b8b4a12d0a46c212b03cae85a313c9e032b1d4b423381544305a01dc60c59f19450c59e1f4b3a2f91c47102fa0b42563351b4b343351f464659919450a2c019c59c5971ac59a59609cb2a3320ac26e33415442c59314c4105671cc5d6337074b20330078b1e0e30646b25781343a81be0b425833513cb1632b134b141ed1406e21ee12448c58814448a475124558586184556475074b08330064192578158b0432c154b022291606ea2280e4afe33906418057e0e830417c19caf83321a0af62951946fa294),(64,0x1445ac47515845432c1b45165f719850c5f60b4bea3350982663310749b85f317443c3301b45465f10b424a3351cc6105ef0cc2e033716862c5ed1e46265ec068bd632e0e430833913cbd232b140bd01ef130ba85e71203e84791e86225e51c45a030f0242385e3084234473074bc233006418e5e00541665df0f43305de07c1e60e106417e0761845145db11451c47515cb785d905c0e232d0442985d70842964731d45225d50d4ad633813cba632b140ba41ef12c8c61ed1acba03341b0b9e2ba12cb522b51b4582335188b982e41e86f42e51b4b94335134b922c21f46e42c30741c43300f4b8c17c0a46c817a068b8832e028b860d40786920d51d49f05c10d42d433815c45c32d0d4b7c3380dcb7a1640946c016109c0e45bb19c36e332),(64,0x54c723f30749bc638174c6e33015444e3f4054c6a3f30749bc634174c6633015443c3f40acc586311acc6033409cc5062f19cc5c33208cc5a42d18c4f842e18cc5642e1cca0662a0ccc5233708c20642d18cc4e42e08cc4c42d1cca066250cc20433706c1ac32f02cc443ba12cb483bb1248fa62002c0fc61f0a423061e06418461d0280f007619451261b18c4f226c1d05de6191884e02e316046661711835422c16046461514c40c23018490261309420a6120881f60f91d4c203381dcc1e2fb1947002f812838424e1483f61f81d4c1633819450c60a1d85fa2fa1c8b9a33615cc0e32d14cc0c5c01608cc22f070c084181701b64190248fa60216447e60112c39658e0e42f633905c1f05fe15c4d032d1445b45fc1845b24751845aa5fa),(64,0x6a4cf251f688cee67848cc463bd66ccea676488c943b8650ce851c634ce651a47cce451819ccd067109cce033215ccd866f05ccdc32d11ccda3a601c0e63a503ccc866b13ccd432b11ccd23a601c36a3a503ccc866713cccc32b01ccca3a511c36c3a601ccc63a511cbb43a6080cc2424180916425090cbe430190912431094cba433098cb065c198cb633109cca865a19ccb233219450e434094cae433194cac4341b4ca06550b4212335094ca64331b4ca06520b4ca233519421a434094c9e433194bac4346a8c9a52068cc9664c48cc463be488c9451d028c923b5068c88648168c8e32e128c8c3b61389ec645038ada32a028c863b51389ec642038c8232a1280f43b6054c7e3f3158c6c63e058c7a32c154c783f41d4c7463b0d4158338),(64,0x1704ae4191b8d701e91286da54317cd6c42207cd4042109c2e66b419cbe033203cbb46b213c36c32b0d4d603380c428c6af0dc2de6ac0902b66ad0502b84770d8d561640946be1600c8d523360881f86a80e830a14f074d4c3300541546a50781d20e516cd4632f12c39a5691444366a111443e475174d3469f074d3c33006c1e869d03c1ec69c16cd3632f13c4d632b03cbfe69913c4d232b074d2e3300781d85c80e4d2a339064d281780e86b417d074d243300641866910541545c814444a68f11444c4750448fe68d14c41068c1483f868b1644741f80148f61a6058134688158aec32c16cd0c32f14c40e6851704aa2511b4d063351b8d042c01a47062be6e0cf86806dccfe3d0498cfc3cf49499c67d6c0cf43c76c0cf467b6c4c9c3c9),(64,0x684df26c5668df06c664cdee51b630dec519614dea6cb478de8517018de639f1186903a0034de23c413410a3c549cdde6ca03cddc3d16f8dda6c8038dd832a4987966eb6dcdd43cd494dd26cd034dd03c413410a3c506417a6e607c1e60e7174dc8330154dc625d17c6ec25e05816c32c1b4dc03351b858c6df1343ba5140842186dd01421c4730141186db02411447302c0fa5dd05cdb032d05415c6d704c13a4f9060daa4051604684060a422a6d30b0ab612705415c6d104c13a09415cd9e32d1604646ce14c40c2316c0cf43c74b4c803f547cce43a76fcd023d64b4c803f76fcd023d74b4c803f6488c943b748cc463bc6c0cf43c84dcd6e4234e0cc44264ecc6442f4f0cc04324f4cbc435198524331054d785c807c6aa0e4070d74418),(64,0x13c3e232b13c3de32b0980da7370580d8736198e6a33115835c32c1b43ca7330b4110335034e623c4134e603c51b43ca72f0b4110335734e5a523718e1a72c4a0e563dd714e543de140e523d9040e503d84989a8727138e36726038e4a32a03c12672413ce4632b49c7a27226f8e423d46dce403cd494e3e6cd034e3c3c4134e3a3c51b43ca71c0b4110335718e1a71a4a0e323dd4989a8718040e2e3d8140e2c3d9714e2a3de13c3ee71403ce2632b49c7a47126f8e223d46dce203cd494e1e6cd034e1c3c41349ac3c56f8e186c849ce166ca13ce143d203ce123d1038e067084987947076dce0c3cd494e0a6cd034e083c413469c3c549ce046ca03ce023d1138e006f06f8dfe6c8494de46fe6dcd9a6fd6d8df83ce6bcdf63c66a0df451e),(64,0x1a85643331a85683331849020f919852633119c53233219c53033219c52a33219c52c3321b45803351448fe0940681a632e05090e2151148f60681b45843350c82a43360c829c3360c82a03360c82a23360cc2b433705817032c05816e32c0d42c83380d42c23380d42c63380d42c433805c17232d0448fe1f80681a432e0681aa32e1b457c3350982283310982263310982243310d42ca3381c85ca33615845632c15845232c1d45f23381d45f83381c85cc3361d45f43381d45f63381d45f03381ac5703341ac56a3341e46183391e46143391d45ee33816849632e1c85c43361e461e3391e461a3391e461633903c12432b0e42f23390e42f43390741c83300741ca3300741c63300741c233013c3e032b1acaba3340248fa1be13c3da32b),(64,0x68d1232e1383587b8038e7032a0cc28e7b61ccf6a3370c82827b41c85a633613cb307b203cf6232b09c2727b019cf5e3320ac2707ae1ac5983341a8a8c3331248fa6da1448fe6d208490261c15cc2c32d158c3032c1c45a468e0448fe60d1248fa5dd12837e6031e4bcc33919cb643320cc2745700b420e539074ac23300d4d58338034112621138d7232a074d7a3300e4b8e3391c45ba5940e42f83390e42f03390e42fa3390cc2b233716c4a632f16849832e16849a32e16c4a432f16c49e32f16c4a832f16c4a032f15c46232d0a824c33308490226c1c85c63361cc5d23371cc5da3371cc5d43371cc5d03371cc5d833719c5283320b425c3350b425a3351383d032a1383d632a1744ba33003090a1d31ac56c3341ac56e3341ac574334),(64,0x98a2c7f91984e4331848822416848822417810fe040d81080e40d7d8fdc4047d87f64047d8fdc4017d87f64017f4fde7e17d8fdc7df7bcfd27dd1544407a71a45587a46f8fca7e66f8fca7e86f8fca7e77147a87dc714fae7db7147a87db6dcd887d57c0f9c3fd92c8587d28bc8407d07f0fc04087d4fbc4007d4fbc4027b8fb43fa7b8fb43fc730fb27cd7307b67cd710fb07cc710fb03dc6f4fac3d36f4fac3d56d878c3cc6d878c3ce4787407c147873e7c1964fa26bf948d826c08f4f9e52a8d8d866c27a4f966c97a0f946c779cf926cc788f90529784f8c528780f8a527750e5c7c776c7d0526768f88525764f8652474ca443e7748f843e672c7b45216a0f8051e684f7e6c5668f7c6c664cf7a51b630f78519614a2e6cb1684067ba),(64,0x486a27671144428381444404750544468361d44447641cd06833718d0667871dc6f67850781d483103410e83005416082f07c1e40e711443882d1444344751e505082b0e50543390cc2948291ccb6c3371cc5b08271c85a88260cd04a3370c827a3360a424280a0d904475a0886bc75b1544347a61d103e7581888dc7491845a281d1445a447509420e81b0d82d08181905de8191505e047905502e7640dc6ac75908427e8150442804730c90263360481328120d82d88110881f88100c501e6aa0d06ca76b08c20080d0881f477804429280b08429047303410c80902c0fe8080280ee7a51c8bdc8060c830c3361d500833815443a8031d85fc6111e50023391e86228001c45a87461c85a07fe0d8ffa5ba0c82d03360842207fb014222473),(64,0x1ec63487912c39a87814d0ee6a41708ce7911f50ea7471c471074d16d0e632f1704aa87214c40e79405814a870158be832c0890dc42a18907c42b19d0d83321ad0d633418c4ea86a1b10d277b1a08de77619d0ce3321a0a9e8661910ca47918c4ea7761190c67561608c07571c84e68610c81fe33612838273c13d0bc32b1bc59685d13d0b832b12c39a85b11c36873b12837e73c0750b03300550ae73f0786a8742158430855054448854058d3032c0e50a43390641868510e83067440d509e3380dc2e484b13909a32a12838a84c1784c47810d50943380541605ad0c830e8481c8bdc3361a862e8460a900e3331c90883360582d684315908432c1484008411d86067580dcd6a83f1d46087621a8ff483d0a81fa33305907632c0d9074766),(64,0x16917232e1704aa8b81483fe79207516c3300541608b507c1ea5911c86048b30c8b8433613d16232b11c3608b013d15e32b12c39a58c19915a3311a0a9e8ac1911564791884de77716d15232f1ec63287407514e33007c1e48a605416073f0e830217e4a11467eb4989a87ea0191427d3118e707d406113e4051601784061ad13a3341b0a9089c18d13689612d13473d1904ee89913039247914912e3e5048d123e41ad12a3341bd12877b12c6de77c1c51247521f471075515d12032d16d11e32f14c40a88e16111a78d1708d478f15d11632d16d11432f14c40a8891711107941608d478d1c45bc8861884da78b17110879114c8ce79004418e8820241904731d85fe5a20890fe42a1890c442b1cc63087d0cc31e3370890f642a188ff442b),(64,0xdc6cc76211c35e8f811834e68a16c4708f61744788f506d1e832f0641948f307c1e45771711e278e1646ee7900681888ef16847232e1cc5e28ed0cc2be3371d51d63381d85fa7540bcf668e91b45905a70491ce3e40c91c88e61c91ca336148f763e50491c63e41491c43e51591c08e105813632c0691308df1689f632e1591b08dd0591b832c1991ac8db0991b43310191b27d31180dc7d41191ae7d4018f727d31191aa7d40391448d41391a632a01835a7d31a90f88d10a91a03330990de8cf1991003311343c08cd12c39473c1411963d90401263d81451924751c4bfa8c814c4125641e518c3391ec6348761803ea8c41c03ec33f1791848ba1286d88bd13d18032b12117e47911c3605ea0dc2de16616917832e1704aa8bb1483fe793),(64,0x352728f70f469e74115835093701835293605926a32c0d82d29340541546e20552647630f46ae75915926032c14925e7a811835492e16046692d1d86e65f90cc20692b1cca0233718454892912454a4750dc2de92704c13c7611e86229251c45a074d19d24633211c3689221dc60e78408420a9200142104731a854091e1b455091d0a92383330b423a3350752343300781d479b07523033005415269814122c3d90403ee3d80352283c41352263c5038e649121383b032a1d10349101c45a08350b521c3350f43305321c45a090c1d10347580b433090a1f43345ce07521033005416090707c1e474107520a33007c1e69040341087426bd1bc9024a91d09017f4fde9004c11fe7f54bd1fc7f615cdac3ff0d82d68fc0541548fb0c51f4764),(64,0xc428a97313d2f032b17d2ee73912c6dc73a1b52ea33519450a9741b858e7720a422c80e0e52e23390e83029700c427c74409c0e696e19cd663320c92d83360d82d06aa19c4f896a09c20433249d2d09554a12ce95703d1983d11bc5949651343c675d1a92c63331292c477a1b86da7794a91d07e44e91a47e36bd1bc95e4a91d07f46bd1bc95c4a91d07f24a91d095a6bd1bc7f64a91d09586bd1bc7ef4a91d09566bd1bc7e94a91d09546bd1bc8a41243b29521143b64751a8ff49500a90c433304c13e77107529a33007c1e679f04415a94b01415e4730ac3209491ad0fc33407528e3300f528c74103469e577158be89441d444894305928432c0d415433804416694001416847317447893e07527a33016c47093c06d27632f07c1e493a),(64,0x1dc6089b918c4f678609c21a9b70982129b619d36a33219850e3310a42369b30e830617e07536233003410e91b18454e9af1245524751c935a3361e862490d13d35632b11d35473a17c6d473e0cd2d69a81cca023371708d69a614c8d07940593089a415840232c0cd3443370dc2de7950cc2bc9a01cc5e233717533c3301343ce99b09907c99c1992a23311848a099a12489899917533033015505c9971784be77f1cd32a3371dd32878814c6e87871c93243361e86229911c45a098a1584c298f1684c098e05931a32c06812a32e16447898b1e862831014931278a1d86e675317530e3301644789861784be6e504c13a7710c81369831c8f7633603c10a98113ce6832b16d1e097f06c19432f1303e697d1203e84790582d697b15860632c),(64,0x1c86029f90d91689f80c93ee3360c502c5bf1204669f51504644790e53e63390c4bb07441e53e23391a45409f01ec6309260b411a9ee0381089ed1353c09ec1393ca32a1e53d43391a45409e91644709e81e86288c70842849e60442864731b53c83351b858c9e31a453c5ce0241129e10141164730393049df1389ac32a7f52b29dd4bd3b895b4c13b67f505d1403fe1845129d91145189d31b53ae3351945129661393aa32a1793a854d1186d27801244829d21444804751c4bf69d01884dc78b1a85469ce1ac5549cd0a93983330ac22e3341b53943351a8d089c91a539075d0a938e3331ac5549c60ac22e33407432e9c40b432c9c31753843301b464a33516908e9c006909232e1a53609be18537a47519451e75d16446e9bb12c39885a),(64,0xd4d6aa391d547033815c60aa3705c2ee32d03d3c0a3513c3b032b0ac31ca331ad46433416c63ca3106c31e32f09c2eaa2f19d45c33215c612a2d05c2ec32d03d3c0a2b13c3ca32b059448a2915945032c1684c6a2706944c32e0381dea251384ca32a0681dca2316944432e1384c8a210381e032a03d3c0a1f13c3c832b1b537e3351248a49d11cd2223371c921a3360f43308321cd3743370d51fa33805415c92816918632e16d0f432f1945108871744448560c82d08450d50383381c8c3433609420c97a0d52663381d51263381d51023380990463310d50303387dd2c27f31b540e3351b858ca061343ae5ce1e54083391d50eca031f54047470d433433806d40032f07c1e654016d1e432f1593fa32c1183569fc1d93f65831d45fe9fa),(64,0x1c92f8a790c82d03360e54ee3390a4a5ea760e83067440e54e83390c427c580068182a7216847a32e1243bea701143c247512838073c1ad4da3341a54d874e1b070477d0bcf66a6a13c596a690354d059c03c11a32b0f4330a660541600e70754c833003410ea630781d8a620754c233007d4c07400646b65c81ad4bc3341a455655f1594b832c160464a5b1483fc75713d4a0a5903cbb432b0ad258a571ad3523341ad23ea550ad4a83340a8232a530b4244a521a94a23331b454433505d2dea4f15c36a32d1c949a3361e8622a4c1d1034a4b149494a1b1894929931503fca481904e047907548c33003411a8b71b54883351a4550a431bc59275d0754823300354805c807c698741910fc496002411ea3d0141204730cd460a3b1cd474337),(64,0x91342ab90511dc4770d4f6eab71d505833803956a32a4987969690d55663380d82d6ab205415476407556033007955e9090346948a816d55a32f12d5588911ec6e088c15d55432d11c368aa917c4ce60817d54e85f13c4d432b194518aa511c3667840994f4aa31991683311cd5423371c55407861d070a7891b553c3351b858aa9d19450a5cb11c362a9b1a053a77416934aa99068d1232e1a952e33312952c7ad1303864791a95283331b0578a931884e09640cd52233704c1409a31b551e3351bc590a8e19450a76d14447ca8c12447e4751143c4a8a1243c04751b551033519451652d17950c41f07945441e09d478a840cd460a8319d5043321cc60833707528aa8017506e3300781d2a7e03411aa7d0541546e706417ca7b0c428c94f),(64,0x16c486af906d5ca32f0e55ee3390f4326af60a4236972184512af41145184751c95e43361d05de7530755e03300f4330ab11855dc4751a536078b1a8be4aec0a823a3334955d2aea1395beab60355d03c41355ce3c513d22aae603d3c032b075300ae41754e63301c95c43361d85fa753144474ae01244764754a15bc95749d5ba95513d22e3d218d5b65921ec6f878504415cad901416454a0755ae3300781d26930c025ead50f826433e1755a63301784c06e50755a23300781d2ad006417a5774d950ea3f07559a33007c1e473f034118acb01c0de76e03810eac903c11aac813958e32a13546caa8114520ac518451e4751e55863391e8628ac21a454074d1e55803391f4646abf1a455074c0d0894abd0e889276906957632e0e830a770),(64,0xe43167480e56703390a4236b370e83067440a422a5321343b49bc19d66633211d66453d1bc6d67761b4590a6b1b565e3351a453cb2e1bc59076d1f5658b27194702b2b1b858cb2a1a453cb291343aeb281bc59276d1a453cb261bc592a084c55fcb244955d29de4c55fcb224955d29034955d295f4955d295d4955d29554c55fc7f54c55fc40e0b56363350b95acb1a0c163233e0bc26878319d62e3321bc596b1611c3647840180d2acc0e56263390ed6247960646b874403562058d0bc69a7831cd61c33714c40cb0d1d05e0adc1e4646b0b0e538a3391e56123391a454480206960e32e04812eabc1d560a3381d85fab041c45a875006960432e048132abc15c448b0005c15032d04812c9850655fa40b1655f840c075300afb1755f4330),(64,0x1d56f23381f4644b781dd50ab771c45a8b761556eab661956e88ec15c444b7319c50cb7205d6e232d09c2e83320e56de3390ec314b6e0a42406961a08e0b6c18c8d8b340280f26d40b5370b691b4bac3350756ce33003410894e1d56ca3381d96c87511946fc74b0ec310b620e82fe6000b56c03350a56be58d0bc6c678207c1e60e71c45b0b5c1f4644b5b1ec63098c0756b23300655f8b5816c470b5707d6ac73f06c1e632f14c412760118354b531403e879c0c96a23360e96a076c0486a476a0e969c76c04969a76a1e9382b4c14953474a164482b400655f8b49174484b48168470b4707968c5c807568a3300681d232e0bc26ab430b825e7821cd6823371ec636a1912c398a6f07567c33006417a9091c96783361884e0af31ed294b3a),(64,0x174478b5a0b566c3350b568833519d53833219d54c3320f4330a7f1148a0a1d0655f893f06417aa1a1c45a4b7c1a4552b351b56563350b562233505d42e32d1a4548a14094210ba316975232e1e862aba81483f874a1cd74c33714c412b421b57483351f4648a8905414cb15024248ba104574054a0c53ceb870a4236b9e0b826058d0757383300781d2b9b06417a94819d73233218c4f6b98194bb8b1807572c3300781d2b9506418674116551aac41b57243351bc592b91135516b901b571e3351f571c5ce19470276d16d71832f1ec636b8b12c39ab8a17c4d4b8914c4149ff1b565a335064196b86054148aff0c9078b840497067671495347491cd70233718c4ecb801d16da7881cd6fc3371d05deb7d18c4ec78816446cb7b1483f8b55),(64,0x164470ac41343c6bf81bc5942c419d7ec33218c4f6bf51bc59692417c4cebf3144440bf21257e28391354e2bf012c39673b0757dc33007c1e4b9d0757d8330054154a651e4630bea0eca98bd30757d0330054154be70357ccad807c698b9709420ebe402411ebe3014120be20c4bb0ab41cd7c03371ec630bdf18c4f67881cd7ba33714c414bcf12c3988600ed7b4bd30c46ceb391697b032e164474bd71784c0bd612838abaa0a4236bd40b8260bae0a4236bd20e83066001b57a03351bc590a9f1cd79c3371ec636bcd18c4f6aa21508b0bcb1208a8a981343b2b4b18c4f0bb48a083aacf814814b1d814812b1d0cd468bc41cd78633716c63abc206c32032f0b8262b6b1e572833919d7043320696a4b4f0b573e3350e56c63391396a832a),(64,0x651068590b4236c380ac22ec371b586c3351ad86a3341b858ec341343bac331a539ea900758623300781d4c3006417a9061a453cbd11aca98c2d0ad78a3341708d6c2b1ed8549a712c6e078f07c1ee6d906581cc270e83047441ad84a33412c39ac241ec636a6e1c98443361d1034c2114984075819167ac1f1503fc4791e583a339164484c1c1ec634747054160c1a0f43301661e5830339164478c171e862874706982a32e048130c140701b45c51e58243391a4540c111ec6307a3014164c0f04415c47304418ac0d02418c4730d8606c0b1d45fc75917c4ccc0912c39a73b04812e7ab1b5618c060e538ac050b58083351e58023391ed8047471c470e7461d4644c000d43323380d4d6abfe1d550a3380a4bc8bfc0b8260bae1e57f4339),(64,0x1c98f2336148400c781e86248201b58ec3351f4646c5f148400c741e86247580998e43310d82d0c710881f875c0d58de3380d95487640641809b40555027641ed8d679412c6e078f0ed85cc691e46347971644888ce1e58cc339164470c651ec6325591cd8c63371dc60eaa21c4aacc611858c04751a4b707aa1b58bc3351a45446e105d8b832d0dc2e4c5b01c0e0c2904c9d0c5916c4146241cd8ae3371dc60ebde1d58aa3381d85fc75016d8a632f17c4cca150598a232c060176c500180d4b851c989c3361208acc4d1d05e0c4c14d896a1c1488ca78a1bc596c4912c3922bb1c5570c470e427c74d1ad88a3341bc592c4412c39a74f1e58843391ec630ac107588033003547cc3f065106ace1b187a77b12c8c874e07587633007c1e6c3a),(64,0x14c8d0c2c0c4280c0813d81432b1a4542bdc0e57b63390b57aa3351908b4bcc1a453ebc91a4540b5d0e59503391e59003391a455cc6816d8d832f1b585e3351e58063391a4542bca1e59523391ec6307480a594e7970e86c47980dd7feca51cc608ca40cd9463370ec31aca204c1407950d59403380c427ea111ad93c3341ec63077b0956d4c9c1d45ecc700759343300f4330bed06993032e048132c970e830ac9606592ab030706b075f19d9263321dc608b9a19d92233218c4eac90198afac8f1a191c7740a053875c13d91832b1412fcc8b13191447912c39273a0280f07ac0881f47780a990c3330e8306c850a423678c1e59063391c5904ac11a4550c811e870cc1e1f58fe7481646f274d164478c7d1e862474d1598f632c15442ea5d),(64,0x5d9f232d08c200ca60759ee3300f4328be90a42368a51d05e8cf414c40c7890d59e4338094dbc8500d59e0338094dbc5ad1cd9dc3371ec636ced18c4f67891a4550cd915c430cea054be8ce917443ace805d9ce32d07d9cc5770741e43300d9548ce40dd7fece31d45ea7650ed996ce11e4634cb10e02dccdf0fc2e233e0c5570cdd1d4bfaa0a19d9b63321a0536cda11c3607731ec630cd81e99aecaa1646f074c0759aa3300f59a8c320546aeb68194514cb30e59a23390c4288cd00f4326b7007c1eecce01c0e00ba159646ccc05964a32c0cd468cca0ad78acc91cd9903371ac63833412cb48cc60ac100cc51ad9883341ec630cc318c4f6cc21bc59074e1cd89e3370e58503390f469ebe513d7e832b0b57fa335124898c941c98ea336),(64,0x4812a75e16da7032f1cda6e3371d05e0d36125a18d351ec636d341c503cd33185a6447518c4f478715444ad301c45acd2f164480d2e1483f2d2d14c40876013da5632b1b5a543351bc592d2915da5032d155a4eaab11c368d261f44b8d251853b0cbe1b5a463351bc5905ac159a4232c1784c2c7c128386d1415444abb11cda3a3370d19ead1c14c40cd1b1c98c876c01d4b4d1915c368bad0d82d08be1d5a2cd0e0d82d0d150dc0061661403e6d131b057ad1212c39277e16da2032f1704b0d0f14c40e7940d5a1a3380d82d076412c396d0b16da1432f17c4ccd091ec636d08164482885130ba8d06141a0a7391208c4479044196d030241984731c4aacc430c8d5cd001d1574ae313d9fc32b1bc596cb81cc608cfc15c60ccfb0cd9f4337),(64,0x13daf232b11daf0cff17c4ccd7712c39ad761bc596d75114364d740a9ad6d731a9ae43330b5ae2ba51859a6d701a4a84d6f03810ed6e1653a6d6d125ad84751394de32a16dad432f1ed9c4d69165ad08851f44b6d671e4484d6616846ad65124482d64069ac632e0b5672a1e09c064d6119dac033206c092d5f16dabc32f0c4068d5d0c8042d5c1c9ab63360f41c0d5a0641bcd59135440d58038108d570b411ad56139aaa32a1b5aa83351a974ad531bc590d521f4648d51194516d500a9a9e3331a5a9c75d1e4a0cd4d0a4554d4c0e9a967440690a6d4a1e9382d49169a9032e16446aa1616da8c32f1ed9c4d4514c40ed44071a22d431690e8d42171a82cae059a7cd401488d2d3f1608d4757069a7a32e0e5a78339045a76a780e8306d3a),(64,0x145b72af514c408bcf1dd7fedb716db6c32f13db6a32b05db68d2c17c4ccdb312c39adb20cc2dedb11edb608851cc6363371b5b5c3351f44b6dad1953b46841d5b0cdab0d5b5433809c064da919db5033206c092da716db4c32f0c4068da50c8042da41c9b463360f41c0da20641bcda107c1bada0135440d9f014120d9e03c11ad9d15d594d9c13db3632b11db34cff01d4b4d99114364d98165b2ed90144480d96185b2a9d3084902d94045b26a3e0cd75ad921cdb2233714c40ed3916db1e32f12c39ad8e17c4ccd8d1e58a8d8c1edb168850e5b143391cc636d890a5b10c6a0cdb0e337045a3454a09c064d8519db0833206c092d8316db0432f0c4068d810c8042d801c9afe3360f41c0d7e0641bcd7d135440d7c145a62d7b03dac4d7a),(64,0xc8042df91c9bf03360541bedf70781b8df61544b8df517c4b4df41784b2df31e4646df212dbe28850e5be033913c39adef03dbdc32b038108ded014116dec139bd632a0cdbd4de00a5bd2de3199872de8045bce52f099bcc3310ddbca79e05cd62de41dd7feaae0e9bc47440690a6de11e9382a1616dbbe32f1d1974dde1cdbba33714c40eddc1d9bb6d471dd9cacef09c064dd919dbb03320b5b58dd71b5bac3351bc590dd51d5b0cdd40d5ba633806c092dd216dba232f0c4068dd00c8042dcf1c9b9c3360f41c0dcd0541bedcc135440dcb19995adca1a453cdc9099b903310ddb8e79e1dd7fedc6165b5edc503db88db8038108dc31f5b849ef139b8232a1544b8dc017c4b4dbf125956dbe1b858cdbd05db78aae195b76b300cc2dedba),(64,0x19dc723320b5b58e381b5c6e3351bc590e361d5b0ce350d5c683380c8042e331c9c643360541bee31135440e301f5c10e2f13dc3ce2e03dc5a32b038108e2c139c5632a1992ece2a1e5c52e1b099c50331094f40e270ddc4c79e1d98e0e25059568e241dd7fee2315da44e2205dc4232d0cc2dee201cdc3e33714c40ebcf16dc3a32f17c4cce1c12c39a8851b5c343351ed9c4e190e5c30c841bc590e170d5c2c3381992ece150a5c28de3099c26331195c249cb0ddc2279e0956d4e101d993ae0f1dd7fee0e059568e0d15da44e0c05dc1632d0cc2dee0a1cdc1233714c40ebcf0641bce0706c092e0616dc0a32f0f41c0e040c4068e031a9bb4e020a9c023331ed9c4e000b5b58dff1b5bfc3351d5b0cdfd0d5bf833809c064dfb19dbf4332),(64,0xddcf2e770cc2dee781cc05c33719dcec3320d5cea338098f3ce74095ce65ad0d9ce4765199ce23311956d4e701d9548e6f1b858ee6e1a0a9ee6d121cd88ae11dcd67751188ba6be0d5cd233804dcd0e640dc2e4e6704413acf11910dae6513187c4790d9cc65bf0d5cc4338045cc2cf3095cc08500dc2e4e5f049cbc77115dcbac5d0986bee5c061cb6ccf149534e5a179320e5905816ae581993fc3310c4068e560f41c0e55135440e5406c092e5316dca432f09c064e5119dca03320b5b58e4f1b5c9c3351bc590e4d1a9bb4e4c0a9c96333165c94e431f44b6e491e4484e4816846ae471953b4e460e5c8a339069c8832e0a53968530641bce4206c092e4116dc8032f0f41c0e3f0c4068e3e1a9bb4e3d0a9c783331ed9c4e3b09c064e3a),(64,0xf4330a180f4330eb803411a50c1a4544eb619450aeb51f4646bf91b858cb301956d4eb209c2089241c5570eb01dd7feeaf0cc2ac7880ec314ead0e830617e0f41c0eab0541beeaa0641bcea90c4068ea816c03aea706dd4c32f1d4094ea505dd4800703dd4604d038108ea20b411aea1014116ea0024112e9f139d3c32a1b5d3a33509dcd4e9c19dd3633218dd32e9a1bc590e8f0d5d3033808d4b0e971cc4f6e960cdd2a3370edd28a920dc2dee930e4316e92098f3ce911e5d20339199a483310641bce8e0541bee8d0f41c0e8c0c4068e8b16c03ae8a06dd1232f1d4094e8805dd0e00703dd0c04d014116e85024112e84038108e83139d0432a09dcd4e810b411ae801b5cfe3350d5cfc338151caee7d0c8042e7c1c9cf6336130004e7a),(64,0x1e54ac339035458ef81743ba73f044884ef6014878ef50a4bc8ef40b826058d0e8306ef21e5de2ed70f4070ef00c428817e09420eeee0f43261660c4288eec0f4328eeb064186ee60ed996ee91e4630cb10d5dce33809420eebb0a422eeae1c4aaccd91e5dc63391a4540c190a55daee11e454074411c368edf1bc5961f2075dba3300f4330a4715ddb632d4bc7fceda4c0daced97f8806bc61b057ac4a0f5dac6000c46d07430d5da83380d954876219dda433218c4f6ed11dc60ebb60ac31aecf1a5d9cb3b1ac540334069d9832e0e830ac16121d94479198a9eec90a053ac7314446cec712446e475054154ec503411aec4169774ec316d694ec2069d8232e06d76a32f139d7e32a1b858c7811c9d7a3361c45a2ebc1884dc7490d5d74338),(64,0x5de723fe15de703ff059140f37158dac32c7dde48f357f8806f347f5e66bc7159db8f324b87f2f267dde48b21884836bc8884834bc882d99a7f782d99a41382d63c7f782d63c7f882d63c4137bd5d67f17bd5d6a097bd5d69617bd63e7f17bd63ea097bd63e9611308b0cc11c5570f071e5dca3391e5a043390c4274d18165d908ca0b5dee3350f4330ec61b5d683351b858aeb71e59d83391e59b23391e58fc3390d597e338034114f0814489ccbc06417ccb916446ecb7194514cb309420ec1b1b4642f0e0b43363351d5e183381dc60c60c1d5e143381f4644f091c45a88050a4238c890cc274f0614de0a7a11d08d0be1121dfae661956d4f020b420e76d1c9e003361e862aebe0e5dfc33906418679a11ddf87841a08be7760e539eefa),(64,0x14c8d0a194b9ef0f2d4c1eeef2a0591403f8015756ba21d5ee833819450cf731f4644b0604488cf71024888f70095242cbd09420ac881408bcf6d1188ba5434d1ed6f2f068c0af4c18c4ea2bb1c45a48214bc7fcf6715decc32d831eb4f657f5640f570b423af631b5df633501487cf61065a087ab094214f5f054164f1f1ec632f5d14c4147860b8266f5b0180d6a0b4bc7fcf3607c1e6f5803411a73f4c1eacf2a4b9eaaf2d158dac3f90f4328f530c427c1660c9ea23360c4274b527f9e50f4f4c1e9cbc67f5e9abc74bde74f294c881ef4b169e9432e4d1e92f2f865e90f3016cd76f474cc82af2b1505e0f45131e8881a1b0a90f43128388f4105414abef1a9e803331e862a77a0558205b07f9e4af3d4c1e78bc67f5e76bc74bde74f26),(64,0x1c45b0f180d5f703380d82cefb70dc2dc7624b9f6af504c1f68fab0591403f84c1f64fab4b9f62f3e0591403f80c53ce6144b9f5cf3e4c1f5afac0591403f87f9e62bc67f8806bc61a9e8c3330d5e7e3380b5ee4335075eb23300c4298f62099eb83311cdebc33705def2f680a4234f6f075e8433084df3ef2e831ea0f2d1b0a90f9d191ed4479121dfaf9b19177e47919df323321bc590f981955ea7841483fe76f1d45fcc700d82d0f101c9f263361e862af9219167af911d1034f90151f1e4791483fe6090c5f1aa0a0ddd627620dc2def8b0c4288f8a05414ef890d82d6eef0c4276f870555b4f860dc2def850d82d0eef1e5f063391ec630ac41e5f023391c45a0f801ec630f7f1a4b0ef171cdefa33718c4f6f7c1dc608f7b1d1ef4788),(64,0x1243b455606417aff8025e2aff7055282fa70c9fea3360e830a81402c100fe71343acff217c4cefdc1f580eff00b4326fef1b5fdc3351a453c6e1075fd83300f4330feb054168fea034120591075fd033007c1e6ad2075fcc33007c1e6fe506417afe4079fc6a42035fc473f045fc29e204c13efe0049fbea7c07019a0d90b5fba3350f432acb512c392fdb1403e6ee01cdfb23371c4aacfd81cdfae3371dc60efa40b5faa33509420ebbd1ec634fd31dc60efd218c4f6fd114c414fd01c4aac2ee1cdf9c33718c4f6fcd1ec630fcc1c5570fcb044280fca151e44fc91d1f90be1094ff8fc71bd1d4fc60bdf8a5a70ac26c5d17dde4efc3159db8fc24b87f2f5019df803321bc596fbf1219b88680dc2def951e5f783391a4550fbb1f4642fba),(64,0x1ec6305591e6070339124fd90371c4aacf84144fdaf821c4aad03418606647518c4f4fa41e60623391e86250301c45a0c6713e05c32b1403e902d11c36097916e05632f16447102a1ec63302917e0508aa12c6dc6871dc60f02618c4f70251c6048b0f14c40d0230c55710221eddd4c6403546d0201743ac8a80781d301e035d58b5e15203897e1f05e70150c4274fbe07603233007c1e30180781d074107602c33007c1e4fed15202897e1e05e48c50d60243380f4330a110ca0203360c427496d0f432700e0c427cb140ed99700c16c63700b06d4ea32f1a45510091ec634c4607600d00717580e3301d5e1f0050d43343380760063300f43288b71a4540caa1ce0003371143b8fff1243b4ffe1c5ff6ffd185ff847518c4f4fa41143b8ffa),(64,0x360f2bbd02609b07801412080c064186cb601488106b7dde4f06405e0c6f5a84c824f2c0c55710711d45b07641ce04e3371ce06a33706417b01f075ff23301b60b2335024888fb00e601e3391e60043391e463100d1ae014334014880fa808488cfa605df6cfc47dde48fb31704acd2083208d0604bc7ff05f7f564105e84df4705d05e0b832d4c20b6f2c4ba0b4fa00591403f81a53610581bc5910571955ea75d13a0aa32a11835084e0541550530d82d6eef08541f0450760a033003411b04f044bc504e0141685360b609833503411ef1d1e60943391644710491e862474d0a54ad0471b455090f05df5efc40ec31b044076086330024f3b042055282ff41704ac60e1dd08103f0c5e447641e607a3391c5ff6c671e60763391c45a103a),(64,0x19e172332115e290b8185e224750f432b07711dedd0b51a21687741188c30b31408c454319e1623321bc590ed319e15e33218c4f70ae1dc6090ad115e290ac1ec6370ab1c4bfb0aa19e15233214574f0a8151efd0a7194bb8f9c1ca14a3361484010a41d85fd0a313a14432a1784c50a11ce1400571c459f09f13e13c32b12c39b09d1ec63709c124fd909b1d2134cbb1918f50991221310911854bf0971505e10961412fd095116128f1e154d4509311e1249791948b88f91ca1203361ce11e05713a11c32a16447108d1e862508c1320829ae1ce1140571ec6310891a45410881220fc89e185e22bc013e10a32b1403e708412c3929ac13a10432a1343af0811412fc9d611e0fe7a917c6d46d013a0fa32a1784c4bbb0ec31707b0c60f4c6e),(64,0x13a1f232a115e290f80b61eeb8816d3d70f61759650f51c45b10f41ca10f0f305802f0f20ca1e233615800032c0761de3300781d30ee054154a420d61d8042045e270eb0761d43300541610e90f43310e801602f0e70861ccc410d61ca04209a1c802b13a1c632a0c427f0e20881f6d1713a1c032a1b858d0df1343b90560442810dd08427f0dc0353c4c3c09a1b402b0d61b204209420f0d80d82d70d71e61ac3391ce1aa0570541550d41a5d730d31c60e474d0d61a20421ce1a005709a19e02b0d82d70ce05414e8400c55710cc1e45a085313a19432a1183550c91403e854307618e3300b618c3350a42410c50641870c40f17790c30ee1846960820350c10ea1807440fc3130bf0f8300b1c86a0e70bd06ded90bc866176f304cc828f2b),(64,0x1d10351390c6270c700ddd62ed50d626c04209a26a02b0c502ca110d62660421aa26433319e2623320b626112b0f433112f1d620112e05416112d09a25802b0cddd11221e62543391ae2520291ce25005713a24e32a1b624c33519624abaf11403312418451312316551b0390d624204209a24002b0d82d711f1d620111e1ce23a0571ae2380291e62363391ec63111a1aa2323331a454111819e22e33218c4f7116131db11151bc5971141e862911313a22432a12838b11109420f1101c4fff10f1de1a510e1d221af8e166218f8416d7f710b14e21450f0655f910907a210bb306e20e32f1508d110613604310517945510412216d1031b0a911021922024791888dc77a19e1fe3321ce1fc0571ae1fa0291e61f83391ec6310fb1aa1f4333),(64,0x1e62f23391ae2f00290d62ee0421ce2ec05709a2ea02b1c4fff174165774f841ce2e40571ae2e20291ec6311700d62de04209a2dc02b0c62d116d0962d8ab401421516b08420d16a1362d2f03035458c3c0541551670162cd0de1662cac48034116bba1ce2c60571ae2c40291e62c23391ec6311600d62be042165e390db1ae2ba0291aa2b83331e62b63391a454115a1e86291591ce2b00571ec6311570d62ac04205416115513a2a832a12838b15309a2a402b19e2a233218c4f7150131db114f1d620114e0b629b12b09420f14c0f433114b05a26914a1c4fff14915a29032c16628ef8416d7f71461759611451784c51440655f914306e28432f1360431410362808a812219713f01412113e02411f13d0ca26f13c1ca2763361da274a4e),(64,0x14447cc6209a37002b0b636e3350b82611b60d636a04209420f1b41ae36602919e3643321bc5971b10d82d11b01ce35e05718c4f71ae1ec6311ad0541611ac0c63570130859431aa1d2352f8e1dd0811a81520811a70442811a603547d1a50ad7731a41a60911a31b23448961223425d113187d1a01908e319f11c36119e1a1d9677406e33832f07c1e719b02d98e6241e63323391e86291981ae32e0291ce32c0571d5f7b1951a453d19413a32632a1b858d1920d632204209a32002b05415518f0b62c918e09631b1851956d518c09c20918b19e3143321bc5911891758ef18813630ef1b06e2e718616e07c32f0d630804209a30602b0c6304d0e03630317a0861cd1800442809e20d62fc04209a2fa02b13a2f832a0881f917b0c427cd17),(64,0x1c63f30691784911f812447f1f70ca3ec3361163ea556135ff71f411a3e6ec00481329381ce3e205706e39d1f00ca3351ef16e3dc32f1ca0643361e63d83391ae3d60291a453d1ea13a3d232a1b858d1e812838b1e706a3cc0540d63ca0421ce3c805713e3c632b1bc5931e21343af1e1124fd91e00f52171df05808b1de15a3ba32c1161c31dc1613ed1db1523b50831423b29d61663b10391f63aef2114c40d1d61483fb1d517048f1d41f863f1d31fc6411d21d203a76f1ae3a00291ce39e0571a4540c9f06a39a05406417b1cc1ae3960290d63940420541551c91760dd0f00d638e04209a38c02b0b638a3350860cd1c409420f1c302609b1c2055282d0e1ae3800291ce37e0571e637c3391140331bd1e86251bc1885c31bb16637503c),(64,0x1343cc98814c40d2381d05e1237160464f970956d52351b45172340b8bf0b610d64643380c427cd0e1c45a8c560e538b22f1e60103391e645a3391a454522c16645722611403322a1ec63122912447e5541e644e3391e862503c1e644a3391a45452241e8628cac1e64443391ec63504b15e44032d1ae43e0290d643c0421ce43a05713a43832a1aa43633312838b21a1b643201c1b858d2181a453d2170e400b2161e642a3391ec6312141e8629213131969212190a7921103e4211ed05a41320f15a41c32c1161c320d0f64180061f433520b166414a0512447ef211e64103391e86292071ce40c0571ae40a0291ec6312041a453d20313a40432a12838b20106a4000540d63fe0420781d31fe0f63fb1f21f43351fc1663f6a051c98271fa),(64,0x1ce4f20571ec63127809c07927719e4ec3321dc60f2751161652741bc59127318c4f72720d64e204209a4e002b1664df22817606d26e1c45a126d1864d8a8d12447f26b17048f26a1945132691d238326815247326713d7ef2660ce4cabe10ae4c8f0403e0a432b15a4c432c09c07926119e4c03321ae4be0290d64bc0421ce4ba05713a4b832a1764b633015e4b52521161652590e64b12400f64ae0471f64612560b43272551664a924214447525312447706c1764a233009c07925019e49e3321ae49c0290d649a0421ce49805713a49632a0f64940181f64612491aa4900460e5fe322e1ae48c0291ce48a0571d103524419248647918c4ee9961764823301343baad417647e3301e647c33916447923d1f464723c11533f23b126474f20),(64,0x16e5732b314c4152b81257612b71d256cfd40c4f432b50ce56906f0d02bab5215a56432c07656326306a56005413a55e32a1784c52ae0f40032ad15e5580300e40912ab0ca55401a1ca4fb2a906417b2a809a54e02b0881f92a60d654a0420d82d12a41ae5460291e65443391a45512a11ce5400571d5f7b29f09c07929e19e53a3321bc59129c18c4f729b0ce53402f0c42752990d2530f520dc2a72970ec2a929604c2ab295096528a0e03e33b29313dd6632b03e52232b1ae5200291a455128f1ce51c0571ec63128d19e5183321dc60f28b11616528a1bc59128918c4f728818650e4751955eb28611e50af9a14e50857a08490328301d4b528215040d2810ee500c5a0353c527f0be4fc7450ac250f041ae4f80291e64f63391a455127a),(64,0x3e5f232b1243b52f81143b92f703546d2f61ae5ea0290d65e80421ce5e60570f65e48b70e60092f11f64612f01e65de3391a4550f2113a5da32a15a5d832c1784c52eb09c0792ea19e5d23321ae5d00290d65ce0421ce5cc05709a5ca02b0765c926306a5c60540f40032e215e5c20301161652e01dc60f2df0e40912de1e65ba339144f332dc0ca5b601a0d82d12da0881f92d906e5a12d816e5ae32f14c4152d61ca0652d51257612d41d25a6fd40c4f432d20ce5a306f0d02bab5209a59e02b0ca59c01a0881f92cd0d65980420d82d12cb15a59432c1ce59205713a59032a1784c52c707658d2630f40032c515e5880300e40912c31e6584339144f332c109c0792c019e57e3321dc60f2be1ae57a0291161652bc06a5760541ca4fb2ba),(64,0x7667233006a6700541243b53371143b933615a66a32c1784c53341ae66602918c4f73320d666204209a66002b0e406332f1e665c339144f3332d1c5ff732c1955eb32b18a654aef08933b32906e63932816e64e32f14c4153261ca0653251ea64903e0ce6470011644713221d2642fd40ca64033612849531f0d02bb31e0d82d131d0c4f42bbe1ae6360291e66343391a455131905e5ff31815e62e32d13a62c32a1743bb31507662833006a62605413c3af31203e62232b1243b531003546d30f09c07930e19e61a3320d66180421ce61605709a61402b06417b30907c1e730802d98f30705660cef907a60a74204416730404819f30307019d3020ce60329216e600a011ca06501113a5fc32a1743bb2fd0765f833006a5f605413c3af2fa),(64,0x1a5ec93790860cd3781ae6ee02918c4f7376044281375034db93741bd1d53731226e4fcf198f453710a176ec7313a6de32a0aa6d536e1366da0501743bb36c05e5ff36b0764423301ae6d20291ce6d005709c07936719e6cc33218c4f73650d66c804209a6c602b13a6c432a05a6c334f1366c004e03546d35f1743bb35e13c3af35d1143b935c1243b535b05e5ff35a0766b233003e6b032b15e6ae32d06a6ac0540541553550e59f135406dfd33531e66a433916e6a232f1ca0653500cdfecfda1ae69c0290d669a0421ce69805713a69632a1366952ee1743bb3490766903300f668f3431f64613460e43293451c6688f191e5ff633909c07934219e6823321ce68005713667f2ee05e5ff33e15e67a32d1dc60f33c13a67632a1743bb33a),(64,0x1b66e13b90b67703350d676e0421740473b607676a3300f43313b41ae76602909c0793b219e76233206a76005416d8b13af06e75c32f06417b3ad1520e13ac1ce7560571dc60f3aa09a75202b09420f3a818c4f73a713a74c32a03dfbd3a5036748fd60a42373a31ed7d73a213e74232b059e2d3a01bd66339f1c619b39e14e73aaa211c36939c15a73632c1916ff39a1a273277417e730d0712272ec8d1784c539615445a9311b66e13940b672633509a72402b0b82613910d672004209420f38f0a671cbae02423938d1a5ec938c0860cd38b09c07938a19e7123321ae710029044281387034db8fcf09c07938519e7083321ce7060571dc60f3821b66e13810b670033509a6fe02b0b826137e0d66fa04209420f37c0a66f6bae02423937a),(64,0x9c0793f919e7f03321ce7ee0571dc60f3f61b66e13f50b67e83350b82613f309420f3f21ae7e202918c4f73f013a7de32a13e7dc32b1bc5973ed11c3693ec13210d3eb1a27d4774191924ecb09a7d002b0d67ce0420d82d13e61ce7ca0571dc60f3e41ae7c602918c4f73e20c5e44d1e0aa7c033309a7be02b0ca7bd3ce0881f93dd0d67b80420d82d13db1740473da0767b233005c0973d81d40113d715e7ac32d1b66e13d50b67a83350b82613d306a7a40540c427d3d11ca7753d002a79ec870481a26aa05c0973cd15e79832d0aa7963331b66e13ca0b67923350d67900421740473c707678c3300f43313c506a78805409c0793c319e7843321ae78202909a78002b1ca77e33616d8b13be06e77a32f06417b3bc03e77601b0560a2fa7),(64,0x7687233009a87002b0b686e3350d686c0420f433143509420f4340aa86633302609b43206a86205409c07943019e85e3321ae85c0291ce85a05706418742c03dfbd42b06e0f942a1e68530b70a42374280adddb4270c42894260ee84aef313e84832b16e84632f1bd6634220dc2af42108c2b142015d71b41f05a0a941e085f4541d05e83832d15a83632c1d614cfa90aa8323331b66e14180b682e3350d682c0421740474150768283300f433141306a82405409c07941119e8203321ae81e0291ce81c05709a81a02b05c09740c15e81632d1d401140a1dc60f4090ca8113ce1ee0d14070881f94060e830b4050e67c34041e68063391527d340203e8033fe0c68011c81227ff39511c36338609a7fa02b0881f93fc0d67f60420d82d13fa),(64,0x1e68f29f41a5dc54780ee8ee17e131db14760ac2514751b28e91d1188561473190579472151e4747117e8e08c115a11746f07cd4146e058d4e32c1b66e146c0b68d63350d68d40421740474690768d03300f433146709a8cc02b09420f46509c07946419e8c63321ce8c40570aa8c23330ce8c141a0ca8bf4530d82d145e0c427545d05e03745c15e8b632d1d401145a1dc60f4591558db458059dd145703e39145615a8aa32c13e8a832b1521013fe0ce8a541a0aa8a23331b66e14500b689e3350d689c04217404744d0768983300f433144b06a8940541ae8920291ce89005709a88e02b1ca88c3361c406f4450e687b4441e688633903e88404c03411b4410860cd4401a609143f06e0db43e16e44632f0ce87941a1b66e143b17404743a),(64,0x1ae9720291aa97146d16696e9f214447d4b609c0794b512447f4b41d61754b31ec6314b219e96233218c4f74b01a45414af131db14ae16c4714ad06e95832f1c45a14ab1b66e14aa0b69523350d69500421740474a707694c3300f43314a506a94805409a94602b09420f4a20541614a1059f434a015a93e32c1220fd49e1da93af941d103549c0c6936f960ddd62ed51b66e149917404749807692e33009a92c02b0b692a3350d69280420f433149309420f49202609b4910b82614901aa91f46d1ca91c3361e862b48d06a9180541ae9160291ce91405709c07948919e91033218c4f748713a90c32a06418748503dfbd4840e8307483036904fd60a42374811ed7d748013e8fe32b01412147e1bd66347d0be8f87831c619b47b0c4bb147a),(64,0x1d10354f90c69f10c80da9eef8e1c5570a120769ea3300641874f40541614f30f43314f207a9e2b3f01602f4f00369de5b404819f4ee0e81a14ed02411f4ec0460cb4eb0a4a949f41ca9d23361aa9d146d1b66e14e70b69cc3350d69ca0421740474e40769c63300f43314e21ae9c20291ce9c005709a9be02b0e69354de1e69ba3391669b89f216c4714db06e9b432f13e9ad4d903e9b032b03411b4d70560a2bba1740474d50769a833006a9a60541ce9a40571ca9a23361ae9a00291aa99f46d16699c9f21784914cd1e69983391c45a14cb1a45414ca1ec6314c913a99032a12838b4c709c0794c619e98a33218c4f74c41bc5974c3131db14c205e97b4c115e98032d1dc60f4bf15161f4be12216d2471e69783391ce9760571ca974336),(64,0x16ea7232f15205953812205e4791aea6c0291aaa6b46d1cea680571ec63153309c07953219ea6233218c4f75301b66e152f0b6a5c33517404752d0d6a58042076a5633006aa5405403ddbd52913ea5032b1a4541527131db15261caa4a3361c45a15240e6a474bd0541615221e862b5210f433152009aa3e02b09420f51e059f4351d01602f51c036a365b415aa3432c02411f5191220fd5181daa2ec230c4bb0f9609aa2a02b0d6a28042174047513076a243300541615111b66e15100b6a1e3350f433150e09420f50d0e1f7350c1aea1602909c07950a19ea1233206aa1005403ddbd50713ea0c32b1bc5975051aaa0946d1e862b5031cea0405718c4f750113aa0032a06e9ed4ff16e9fc32f1ec6374fd1320c54fc12205f4fb0ae9f4c26),(64,0xa4237579056af117f0c427d5770eeaeccf61e6aeaaf813eae832b1bd6635730beae478305c1615710581555700ac25156f15eadc32d15aada32c152ad908b1dc60ed1e1aaad546d174047569076ad033006aace0541b66e15660b6aca33509c07956419eac63321aeac40290d6ac20421ceac005713aabe32a1caabc3360aa9d555d05eab922103ddbd55b13eab432b1bc5975590e6ab14bd1e6aa555706e9ed5561d6aab51616eaa832f125e255531320c50b01aeaa202909c07955019ea9e3321b66e154e0b6a9a33517404754c0d6a96042076a9433006aa9205405ea9122103ddbd54713ea8c32b1bc5975451aaa8946d1caa863361e862b5421cea8205718c4f754013aa7e32a1ec63153e1a454153d19152b53c131db153b06ea6f53a),(64,0x3411b5b90860cd5b805528317a0e6b235b61e6b6a3391740475b4076b6633006ab640540cab6356b0e830b5b009ab5e02b0881f95ae0d6b5a0421aeb580291b66e15ab0b6b543350f43315a91ceb500571ee0d15a709c0795a619eb4a33213eb4832b05eb435a315eb4432d1527d33fe1e6b403391aab3f46d1b66e159e0b6b3a3350d6b3804217404759b076b343300f433159906ab3005409ab2e02b09420f59609c0795951aeb2802906e1db5931d6b251b916d3d632f174047590076b1e33006ab1c0540cab1b56b0e830b58c09ab1602b0881f958a1b66e15890b6b103350b82615870d6b0c0421aeb0a0290f43315841ceb060571ee0d15820d82d15811aab0146d09420f57f09c07957e19eafa33218c4f757c06418757b03dfbd57a),(64,0x15a47232c0cebf15e21aabef46d1b66e15f60b6bea3350d6be80421740475f3076be43300f43315f106abe005409abde02b09420f5ee1aebda0291cebd805709c0795eb19ebd433218c4f75e903dfbd5e806e0f95e70a42375e60adddb5e513ebc832b16ebc632f1bd662c261aabc346d1b66e15e00b6bbe3350d6bbc0421740475dd076bb83300f43315db06abb405409abb202b09420f5d809c0795d719ebac3321aebaa0291ceba805713aba632a0caba556b0aab8d5d105eba122106e1db5cf0541615ce03ddbd5cd16eb9832f13eb9632b125e255ca1320c55c91bc5975c80e6b8f15e1d61612331aab8b46d1b66e15c40b6b863350d6b840421740475c1076b803300f43315bf09ab7c02b09420f5bd02609b5bc0e6b235bb03eb755b7),(64,0xe6bf363903ec7163503411b6370860cd63605528317a0e6bf36340cec675e21b66e16320b6c623350d6c6004217404762f076c5c3300f433162d09ac5802b09420f62b09c07962a19ec523321cec5005713ec4e32b0cac4d61c0d82d16250c427562405e03762315ec4432d1d40116211dc60f620152c3f3fe1558db61e059dd161d15a10032c1aec3602909c07961a19ec3233213ec3032b1bc5976171aac2d46d1e6c2a3391e86296140cec275e213ac2432a12838b611174047610076c1e33006ac1c0541b66e160d0b6c183351cec1605718c4f760a09ac1202b1cac1033605e97b6071c406f606166c0a9f215ec0832d1d401160317849160214849360117048f6001dc60f5ff11c3695fe059dd15fd12216d5fc1914215fb152bf4c8d),(64,0x1b66e16790b6cf033509c07967719ecec3321aecea0290d6ce80421cece605713ece432b1743ad6711143ab6701bc59766f076cdc33006acda0540f433166c05ecd722105416166a0e6cd315e07ecd059106cb6966717cd4166616ecca32f1211656641ec63766312c39b6621320c566114ecc09ff14441365f15040f65e1a4a84f9e1b66e165c0b6cb63351aecb40291cecb205709c07965819ecae33218c4f76560d6caa04209aca802b174047653076ca433006aca20541aaca146d0cec9f5e20aac8964e05ec9b2210ca03764c03ddbd64b1e6aa564a13ec9232b0e6c9161c0ad9a564706e9ed6461bc59764516d84c32f1aac8746d1b66e16420b6c823350d6c8004217404763f076c7c3300f433163d09ac7802b09420f63b02609b63a),(64,0x6ad7205405ed712210641876b70541616b6176d6aede07c1eb6b407ad66a671e40676b204819f6b10801d16b00f81d76af0e81a16ae0cad5a01e0d82d16ac0c427d6ab0ded54f541cad4f6a90eed50eff0f157cce01ced4c05709c0796a519ed483320d6d460420c427d6a21b66e16a10b6d4033509ad3e02b1d6d3ca111dc60969d13ad3832a136d3765d1243b369a1143b769909420f6980d82d16971c59bd6961e40676951784c169403ed2767f0a804b6921aad223331aed2002918c4f768f185e2368e146d1a953154d2168c06ad16bd91483f968a16da3f6891ee0d16880e830568706ed0c32f1d2d0a7880a6d0906a1885c36831d85c16821a55db681059eed6801210c8faa0a804b67e1aacfa33313acf832a136cf765d03546d67a),(64,0x1cedf20571cadf03361c406f6f71e862b6f61484016f51d98196f41d2de6758185e036f214c5cf6f1146de09531655c2f690a804b6ee1aadda3331b66e16ec0b6dd63351aedd40290d6dd20421cedd00571f64616e70743316e60e43276e5176dc83301e6dc63391ec630ee403edc367f0a804b6e01aadbe33313adbc32a136dbb65d03546d6dc0d6db604209adb402b1b66e16d90b6db033509420f6d70e6d8f6d61e6daa339056da917a1a4a196d31e86296d2176d9f6d1076da033005c1612211ced9c0571aed9a0291e6d983391ec6316cb13ad9432a1243b36c91143b76c81c4aaccb00d6d8c04209ad8a02b1b66e16c40b6d8633509420f6c203ed8367f13ad8032a136d7f65d03546d6be0c17716bd0a804b6bc1ced76057076d74035),(64,0x1a525480207401b7381740143300d6e6c04209ae6a02b13ae6832a1b66e17330b6e6433509420f731136e6165d03546d72f0a804b72e1aae5a33303ee5967f0f6ddf72b0e6e4772a1e6e52339056e5117a1a4a197271e8629726176d9f725076e4833005c16122103ee4567f0a804b7211b66e17200b6e3e3350d6e3c042076e3a00c06ae3805405ee37221176e34ede136e3365d1cee300571e40677170d6e2c0420f6ddf7150cee296e20c42897131b66e17120b6e2233509ae2002b0dc2df70f059f1970e15ae1a32c0cae197060a5f1170b015ec170a06ae120040eee10696086e0ecc008c2b1076136e0b65d13ae0832a1143b77030f6ddf7020cee036e20a804b7001aadfe3330d6dfc04209adfa02b1b66e16fc0b6df633509420f6fa),(64,0x6ae777480e43177641f6eb4b0a06976574803809f73706817b7480681d574805eee576d03ae737371d6ee033819450d76f1d85ff76003801b7370380a776c09c0797461e6ea63391e6e9a3391e6e743391e60ce3391e5eea3391e406c3391e5e163391e5da03391e5e343391e56f43391e548a3391e541a3391e57583391e54183391e4b123391e45a83391e46223391e46423391e46443391e45be33906aeac32e0e830b7550881f9754051d9abc118451f752126ea2ac61baea0b9312855ecaf076e9c3300699ad7480d416174c1550e374b05814b74a1d6e9233815a46232c16ae8e32e03801a05416ae6e0241dc60caab1d6e863381dc60d74219646c75203ae73737831e7d73f15ee7c32d4bc7fd73d4c0dad73c7f5e4d0be06417aceb),(64,0x3807f7b913af7032a4987957b74a122f06115af6a32c4b87f1740076f66330066eeb7b20f64617b10d52137861aaf5e0401d6f5c3380c80177ad1caf583360e40a37ab1b6f5403a136f5201f166ecd7780f6f4f7a30d6f4c0260e6f4a00f1b6eed7a40b4326335076edd7a2176f4233005ee837a04bc7fd79f15ef3c32d19af3b77319ef383320d6f2179b1d6f343381dc60d79919450d7981aef2e052832f2c03b49af2b07549ef2907413af263cb13ef243d2152efb791131fe6fc10a801d78f1aaf1c333076edd78d176f1833019af1777319ef1433203c04178913ef1032b1b6f0e0090e6eed76316ae8378506af0832e03af060421d6f043380f64617811b6eb57800b536433501888f77e04089009115eef632d03ae88042154445745),(64,0x1f6fad7f91cc6097f80c6feecfd1947017f60cefea3370c82797f41cafdc33616afe241016afe232e09c0877a809c0863321b405833503afda01606efd97e7076fd633016aedd7ea06afd232e07c1e57e8056f9a79f16efcc32f1a40237e503c0257e413efc632b0b40b17e21b6fc23351340557e00d40837df1d6fbc3381aafba0401f6fa57dc1c6fb6013146fa17da0ac0b37d91aefb03341b2faf7cb196fa37c80e6f877b40e6f860220e6f877710e6f877590e6f8775a0e6f8776b0e6f877580e6f877670e6f8775e0e6f8776a0e6f877690e6f877680e6f877650e6f877620e6f877610e6f8775f0e6f8775d0e6f8775c0e6f8775b0b404f7c21b6f8233516aeed7c04c88217bf15c0217be86af7a05603c0517bc13ef7632b49c7a37ba),(64,0x1d70723380ab0700550280f383707706c33003410f83507aee983405993383315b06432c156ef583119b06182d15ef9d82f1df05d7d405f01232d06b0597f206f0577e716afe382a0b70537ef03b05001607aee9827066eeb8260280f38250456118240250498230b826382203410f82109b04033102303f75709524381e0a2efefa506b0397f206f0377e719f0357f003b0320160b70317ef1b405981707702c33003410f815066eeb8141d70263381554278121db02377c0250498101585fd80f199e1b80e05b01a32c09b01833104523380b0b826780a095242b6103b0100160b700f7ef06b00d7f206f00b7e719f0097f007700633002504980203410f80107c1e5800056ffe79f086ffc94c066eeb7fd0d55e37fc1d6ff633807aee97fa),(64,0x19ef9f7f01cb0f00151770ef85c19ef957f006f0eb7e71ab0e805a1eb0bd7791cb0e40151eb0bcd011eb0bd8700398a40161770dd85c1caf920151aaf8e05a17444d85c06c1417e71ab0d205a1c84e20151c85fa0151caf8a01506b0cb7f20381da01617444b85c1770c585c1ab0c205a1cb0c00151f6fa785f166f8d7cc1cb0ba0151aaf8805a0b70b77ef03b0b401606f0b37e74cafe78580770ae3304d48398569830ab8500d70a801405eeef85305993785203ee9f85149c7a37b603b09e01606f09d7e707709a33007aee984c0d407b84b1d70943380af09203e0cb0858481cb08e3361c6f8b8461f708a0390f646184405efad84315f03a32d0b70837ef06b0817f203b07e01616afe383e06f07b7e719f0797f00af07603e0d407b83a),(60,0xd31638b50df14b8b404f1438901871658ae19b12402d0231598b018b1458af19b13a02d1171518ad14714f89f1db1498ab05f1558a005714d8a918b1458991571238a31571198a31571298a319b12c02d19b11a02d19b13c02d19b0d402d05f11d8a015c0b632d1d70c78800d408987c1d71398800cf1378861c710b89a03310587307b1178981c710b89715b1078710d40898950cf0df88605b1278871d56038801d70db8801d70d98801cf10388f0ef1147680cf0d78861d70d18801d70c988005b0cd8871c710b8891f71098880cf0ed88615b10632c1cf1023371d70cf8801d70fb8800d40898790d408987f0d408987e0d4088338176f6185c176fab85c176fa785c1cb0f60151770f585c)]
  let prog : List (Nat × Nat × Nat) := packed.flatMap (fun b => (List.range b.1).map (fun j => let u := (b.2 >>> (36*j)) &&& 68719476735; (u &&& 8191, (u >>> 13) &&& 8191, (u >>> 26) &&& 1023)))
  let final := prog.foldl (fun acc op => acc.push ((acc.getD op.1 0x8080000a00000042020008000000000040020080040000000800010000000 ^^^ (1 <<< (2*op.2.2))) ||| (acc.getD op.2.1 0x8080000a00000042020008000000000040020080040000000800010000000 ^^^ (1 <<< (2*op.2.2+1))))) initial
  have finalGood : ∀ x ∈ final, Sat x := q7_array_replay_sound v232050 prog initial initialGood
  have v349261 : Sat 0x400000000000000000 := q7_array_getD_sound v232050 finalGood 6326
  have v349258 : Sat 0x40000000000000000000000000000000000000000000000000 := q7_array_getD_sound v232050 finalGood 6323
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
