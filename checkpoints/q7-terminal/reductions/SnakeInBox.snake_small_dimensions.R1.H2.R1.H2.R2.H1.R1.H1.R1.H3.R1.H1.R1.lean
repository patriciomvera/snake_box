import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1
def H1 : Prop :=
let edge := fun x y:Fin 6→Bool => ∃ i,x i≠y i ∧ ∀ j,j≠i → x j=y j
∀ z:Fin 26→Fin 6→Bool,Function.Injective z → (∀ i j,edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
∃ f:(Fin 6→Bool)→Nat,(∀ i,f i<64) ∧ Function.Injective f ∧
 (∀ i j,f j ∈ [f i^^^1,f i^^^2,f i^^^4,f i^^^8,f i^^^16,f i^^^32] ↔ edge i j) ∧
 ∃ v ∈ ([0x11e83d2cb347025,0x11e8ad2cb347025,0x11e99a2c3b45a05,0x11e99a6c3b05a05,0x11e99a6c5b03a05,0x12d5c385e30a2c5,0x13e85d08bc47423,0x13e85d099c43c23,0x13e8bc48cd07423,0x13e8bc4a5d06423,0x13e99c4a5d02c23,0x22d477852e1b809,0x23c5a64c6993c21,0x23d5a60c7883865,0x256959ac2a56621,0x25a99c1c7383829,0x33c5698e1610ec1,0x356a82cb81a45e1,0x356a92cb81a41e1,0x35aa961b41c0ce1,0x35ab940e43c0ac3,0x38dbc50da3005e1,0x803c95989b644463,0x811e83b08d327245,0x811e83b48d327205,0x812d9c30c378320d,0x812d9c30c3783605,0x813c9920c35a3c25,0x813c9924c35a3825,0x813e85c099443c63,0x816e9a50c32052ad,0x823d87c0d3280c39,0x823d87c0d3280c59,0x82469562d2051ee1,0x8256959ac2256621,0x825a8738b04554a9,0x825a91c1c7383829,0x825a9540c61936c9,0x825a9548c61136c9,0x825a95a0c3493c29,0x825a95c0c738302d,0x825a9d40c738302d,0x825aa549c63026c9,0x825e95a0c2305a2d,0x833c8684d12a0ed1,0x8356809985a67a09,0x835a8538b04554a9,0x835a8961b41c0ce1,0x835a9940b41c0ce3,0x836c9230a1695a49,0x836c9a30a568444b] : List Nat),∀ t,v.testBit t ↔ ∃ j,f (z j)=t
def H2 : Prop :=
let W:=Fin 6→Bool
let edge:=fun x y:W => ∃ i,x i≠y i ∧ ∀ j,j≠i → x j=y j
let o:=fun (n:Nat) (x:Fin (n+1)→W)=> Function.Injective x ∧ ∀ i j,edge (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val
∀ (a c:Nat),a+25+c=49 → a≤c → ∀ (l:Fin (a+1)→W) (z:Fin 26→W) (r:Fin (c+1)→W),
(∀ k,z 0 k=false) → (∀ i j:Fin 26,i.val+1=j.val → i.val≤2 → ∀ k:Fin 6,z i k≠z j k ↔ k.val=i.val) →
o a l → o 25 z → o c r → (∀ i j,l i=z j ↔ i.val=a ∧ j.val=0) →
(∀ j k,z j=r k ↔ j.val=25 ∧ k.val=0) → (∀ i k,l i≠r k ∧ ¬edge (l i) (r k)) →
(∃ f:(Fin 6→Bool)→Nat,(∀ i,f i<64) ∧ Function.Injective f ∧
 (∀ i j,f j ∈ [f i^^^1,f i^^^2,f i^^^4,f i^^^8,f i^^^16,f i^^^32] ↔ edge i j) ∧
 ∃ v ∈ ([0x11e83d2cb347025,0x11e8ad2cb347025,0x11e99a2c3b45a05,0x11e99a6c3b05a05,0x11e99a6c5b03a05,0x12d5c385e30a2c5,0x13e85d08bc47423,0x13e85d099c43c23,0x13e8bc48cd07423,0x13e8bc4a5d06423,0x13e99c4a5d02c23,0x22d477852e1b809,0x23c5a64c6993c21,0x23d5a60c7883865,0x256959ac2a56621,0x25a99c1c7383829,0x33c5698e1610ec1,0x356a82cb81a45e1,0x356a92cb81a41e1,0x35aa961b41c0ce1,0x35ab940e43c0ac3,0x38dbc50da3005e1,0x803c95989b644463,0x811e83b08d327245,0x811e83b48d327205,0x812d9c30c378320d,0x812d9c30c3783605,0x813c9920c35a3c25,0x813c9924c35a3825,0x813e85c099443c63,0x816e9a50c32052ad,0x823d87c0d3280c39,0x823d87c0d3280c59,0x82469562d2051ee1,0x8256959ac2256621,0x825a8738b04554a9,0x825a91c1c7383829,0x825a9540c61936c9,0x825a9548c61136c9,0x825a95a0c3493c29,0x825a95c0c738302d,0x825a9d40c738302d,0x825aa549c63026c9,0x825e95a0c2305a2d,0x833c8684d12a0ed1,0x8356809985a67a09,0x835a8538b04554a9,0x835a8961b41c0ce1,0x835a9940b41c0ce3,0x836c9230a1695a49,0x836c9a30a568444b] : List Nat),∀ t,v.testBit t ↔ ∃ j,f (z j)=t) → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro cover stop a b c sum mid short
  subst b
  rintro ⟨l,m,r,z,start,hl,hm,hr,lm,mr,sep⟩
  exact stop a c sum short l m r z start hl hm hr lm mr sep (cover m hm.1 hm.2)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1
