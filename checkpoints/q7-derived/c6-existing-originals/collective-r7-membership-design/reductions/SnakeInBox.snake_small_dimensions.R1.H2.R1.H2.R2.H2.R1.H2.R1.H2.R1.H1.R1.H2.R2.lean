import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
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
 ∀ c∈([[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[-84,-96,-120,-126],[-48,-84,-96,100,-116,-127],[12,63,127],[-12],[67],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[84],[-92],[103],[-36],[-100],[38],[27],[-99],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[12,66,-70,75,-76,90,92],[-24,36,-56,100,-126,-127],[12,-26,43,120],[-20,23,-52,-63],[-73],[-71]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs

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
 (∀ c∈([[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[-84,-96,-120,-126],[-48,-84,-96,100,-116,-127],[12,63,127],[-12],[67],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[84],[-92],[103],[-36],[-100],[38],[27],[-99],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[12,66,-70,75,-76,90,92],[-24,36,-56,100,-126,-127],[12,-26,43,120],[-20,23,-52,-63],[-73],[-71]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → ∀ c∈([[-23,-27,-32,36,-42,-43,44,-48,52,-56,-76,90,92,100,106,116,120],[11,14,15,-26,28,59,-63,-109,-188],[10,34,-42,46,52,58,59,64,106],[-20,36,52,-62,64,100,120],[10,16,34,41,-42,64,106],[-43,-63,94,95,-126,176],[-42,-43,46,-63,64,176],[-41,-42,-43,50,51,53],[-23,54,-56,-63,120],[-22,52,-56,64,120],[-26,52,59,64,188],[56,116,-120,-127],[78,-87,-95,109],[-42,52,-62,188],[-107,-120,-127],[-20,-52,120],[-20,-51,-52],[-26,-42,-58],[-51,-52,-56],[-26,43,120],[20,83,116],[-32,43,52],[-116,-127],[-75,-107],[-26,-28],[-34,-42],[-75,-83],[-56,-64],[-43,-59],[-10,-74],[63,127],[75,107],[-64,94],[23,87]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs

def H3 : Prop :=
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
 (∀ c∈([[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[-84,-96,-120,-126],[-48,-84,-96,100,-116,-127],[12,63,127],[-12],[67],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[84],[-92],[103],[-36],[-100],[38],[27],[-99],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[12,66,-70,75,-76,90,92],[-24,36,-56,100,-126,-127],[12,-26,43,120],[-20,23,-52,-63],[-73],[-71]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → ∀ c∈([[-20,28,-43,52,-56,59,62,64,-75,78,79,94,-106,120,-126],[-20,-23,-27,36,-62,100,126,127,188],[-27,-43,47,-56,-63,64,127,-176],[-20,-27,36,52,-62,100,188],[-22,34,46,52,-56,64,120],[-43,46,-62,64,-120,-188],[24,52,-56,64,-118,120],[16,-22,34,-42,-56,64],[-43,46,-62,-63,176],[16,-43,64,120,127],[50,51,-61,-62,-63],[-24,-56,-126,-127],[78,-82,-90,104],[52,87,120,127],[20,83,-86,-90],[-86,-94,-126],[-82,-86,-90],[-23,-31,-63],[-50,-52,-56],[32,94,-127],[20,-94,116],[-70,75,90],[-120,-126],[75,-106],[-20,-28],[-46,-62],[-62,-64],[-11,-75],[-16,-32],[-15,-16],[42,106],[74,106],[75,-87],[22,86]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs

def H4 : Prop :=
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
 (∀ c∈([[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[-84,-96,-120,-126],[-48,-84,-96,100,-116,-127],[12,63,127],[-12],[67],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[84],[-92],[103],[-36],[-100],[38],[27],[-99],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[12,66,-70,75,-76,90,92],[-24,36,-56,100,-126,-127],[12,-26,43,120],[-20,23,-52,-63],[-73],[-71]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → ∀ c∈([[-43,47,52,-62,-63,64,79,107,126,127,-176],[-20,-23,50,-55,-62,99,-103,-120,127],[24,52,-56,64,104,-107,120,-127],[-32,-86,-90,94,-104,116,118],[31,55,59,61,64,127,-188],[-48,52,-56,-63,120,-176],[-42,-43,46,-63,64,-188],[10,34,-42,47,-62,106],[10,-42,-62,106,-188],[-23,-53,-56,64,120],[-20,-43,52,64,188],[-78,-86,-106,-126],[-74,-94,106,-126],[83,-86,-90,116],[36,43,90,-127],[64,-120,-127],[-78,-83,104],[-20,-50,-52],[-43,-47,-63],[-22,-54,-56],[20,-87,116],[20,82,116],[-104,-120],[-52,-116],[70,-120],[-59,-63],[-63,-64],[-75,-79],[-42,-46],[-14,-16],[56,120],[62,126],[43,107],[74,75],[26,90]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro gs g1 g2 g3 ex
  obtain ⟨z,w,d,h⟩ := ex
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have hs := gs z w d h
  have h1 := g1 z w d h hs
  have h2 := g2 z w d h hs
  have h3 := g3 z w d h hs
  have p6003399 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    obtain ⟨n,hn,hv⟩ := h1 ([-23,-27,-32,36,-42,-43,44,-48,52,-56,-76,90,92,100,106,116,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change ¬f 27 at hv
      exact hv u1
    · change ¬f 32 at hv
      exact hv u2
    · change f 36 at hv
      exact u3 hv
    · change ¬f 42 at hv
      exact hv u4
    · change ¬f 43 at hv
      exact hv u5
    · change f 44 at hv
      exact u6 hv
    · change ¬f 48 at hv
      exact hv u7
    · change f 52 at hv
      exact u8 hv
    · change ¬f 56 at hv
      exact hv u9
    · change ¬f 76 at hv
      exact hv u10
    · change f 90 at hv
      exact u11 hv
    · change f 92 at hv
      exact u12 hv
    · change f 100 at hv
      exact u13 hv
    · change f 106 at hv
      exact u14 hv
    · change f 116 at hv
      exact u15 hv
    · change f 120 at hv
      exact u16 hv
  have p6092836 : (f 20 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    obtain ⟨n,hn,hv⟩ := h2 ([-20,28,-43,52,-56,59,62,64,-75,78,79,94,-106,120,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change f 28 at hv
      exact u1 hv
    · change ¬f 43 at hv
      exact hv u2
    · change f 52 at hv
      exact u3 hv
    · change ¬f 56 at hv
      exact hv u4
    · change f 59 at hv
      exact u5 hv
    · change f 62 at hv
      exact u6 hv
    · change f 64 at hv
      exact u7 hv
    · change ¬f 75 at hv
      exact hv u8
    · change f 78 at hv
      exact u9 hv
    · change f 79 at hv
      exact u10 hv
    · change f 94 at hv
      exact u11 hv
    · change ¬f 106 at hv
      exact hv u12
    · change f 120 at hv
      exact u13 hv
    · change ¬f 126 at hv
      exact hv u14
  have p6092868 : (f 43 → ¬f 47 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    obtain ⟨n,hn,hv⟩ := h3 ([-43,47,52,-62,-63,64,79,107,126,127,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change f 47 at hv
      exact u1 hv
    · change f 52 at hv
      exact u2 hv
    · change ¬f 62 at hv
      exact hv u3
    · change ¬f 63 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
    · change f 79 at hv
      exact u6 hv
    · change f 107 at hv
      exact u7 hv
    · change f 126 at hv
      exact u8 hv
    · change f 127 at hv
      exact u9 hv
    · change ¬f 176 at hv
      exact hv u10
  have p6081694 : (f 20 → f 23 → f 27 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := h2 ([-20,-23,-27,36,-62,100,126,127,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 23 at hv
      exact hv u1
    · change ¬f 27 at hv
      exact hv u2
    · change f 36 at hv
      exact u3 hv
    · change ¬f 62 at hv
      exact hv u4
    · change f 100 at hv
      exact u5 hv
    · change f 126 at hv
      exact u6 hv
    · change f 127 at hv
      exact u7 hv
    · change f 188 at hv
      exact u8 hv
  have p6092502 : (¬f 10 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 64 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := h1 ([10,34,-42,46,52,58,59,64,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 10 at hv
      exact u0 hv
    · change f 34 at hv
      exact u1 hv
    · change ¬f 42 at hv
      exact hv u2
    · change f 46 at hv
      exact u3 hv
    · change f 52 at hv
      exact u4 hv
    · change f 58 at hv
      exact u5 hv
    · change f 59 at hv
      exact u6 hv
    · change f 64 at hv
      exact u7 hv
    · change f 106 at hv
      exact u8 hv
  have p6092783 : (¬f 11 → ¬f 14 → ¬f 15 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := h1 ([11,14,15,-26,28,59,-63,-109,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 11 at hv
      exact u0 hv
    · change f 14 at hv
      exact u1 hv
    · change f 15 at hv
      exact u2 hv
    · change ¬f 26 at hv
      exact hv u3
    · change f 28 at hv
      exact u4 hv
    · change f 59 at hv
      exact u5 hv
    · change ¬f 63 at hv
      exact hv u6
    · change ¬f 109 at hv
      exact hv u7
    · change ¬f 188 at hv
      exact hv u8
  have p6092714 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → ¬f 99 → f 103 → f 120 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := h3 ([-20,-23,50,-55,-62,99,-103,-120,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 23 at hv
      exact hv u1
    · change f 50 at hv
      exact u2 hv
    · change ¬f 55 at hv
      exact hv u3
    · change ¬f 62 at hv
      exact hv u4
    · change f 99 at hv
      exact u5 hv
    · change ¬f 103 at hv
      exact hv u6
    · change ¬f 120 at hv
      exact hv u7
    · change f 127 at hv
      exact u8 hv
  have p6092566 : (¬f 24 → ¬f 52 → f 56 → ¬f 64 → ¬f 104 → f 107 → ¬f 120 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := h3 ([24,52,-56,64,104,-107,120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 24 at hv
      exact u0 hv
    · change f 52 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change f 64 at hv
      exact u3 hv
    · change f 104 at hv
      exact u4 hv
    · change ¬f 107 at hv
      exact hv u5
    · change f 120 at hv
      exact u6 hv
    · change ¬f 127 at hv
      exact hv u7
  have p5374102 : (f 27 → f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := h2 ([-27,-43,47,-56,-63,64,127,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 27 at hv
      exact hv u0
    · change ¬f 43 at hv
      exact hv u1
    · change f 47 at hv
      exact u2 hv
    · change ¬f 56 at hv
      exact hv u3
    · change ¬f 63 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
    · change f 127 at hv
      exact u6 hv
    · change ¬f 176 at hv
      exact hv u7
  have p6092958 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h3 ([31,55,59,61,64,127,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 31 at hv
      exact u0 hv
    · change f 55 at hv
      exact u1 hv
    · change f 59 at hv
      exact u2 hv
    · change f 61 at hv
      exact u3 hv
    · change f 64 at hv
      exact u4 hv
    · change f 127 at hv
      exact u5 hv
    · change ¬f 188 at hv
      exact hv u6
  have p6085181 : (f 20 → ¬f 36 → ¬f 52 → f 62 → ¬f 64 → ¬f 100 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h1 ([-20,36,52,-62,64,100,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change f 36 at hv
      exact u1 hv
    · change f 52 at hv
      exact u2 hv
    · change ¬f 62 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change f 100 at hv
      exact u5 hv
    · change f 120 at hv
      exact u6 hv
  have p6092607 : (¬f 10 → ¬f 16 → ¬f 34 → ¬f 41 → f 42 → ¬f 64 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h1 ([10,16,34,41,-42,64,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 10 at hv
      exact u0 hv
    · change f 16 at hv
      exact u1 hv
    · change f 34 at hv
      exact u2 hv
    · change f 41 at hv
      exact u3 hv
    · change ¬f 42 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
    · change f 106 at hv
      exact u6 hv
  have p6079106 : (f 20 → f 27 → ¬f 36 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h2 ([-20,-27,36,52,-62,100,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 27 at hv
      exact hv u1
    · change f 36 at hv
      exact u2 hv
    · change f 52 at hv
      exact u3 hv
    · change ¬f 62 at hv
      exact hv u4
    · change f 100 at hv
      exact u5 hv
    · change f 188 at hv
      exact u6 hv
  have p6090853 : (¬f 103 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 103 at hv
    exact u0 hv
  have p6092547 : (f 22 → ¬f 34 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h2 ([-22,34,46,52,-56,64,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 22 at hv
      exact hv u0
    · change f 34 at hv
      exact u1 hv
    · change f 46 at hv
      exact u2 hv
    · change f 52 at hv
      exact u3 hv
    · change ¬f 56 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
    · change f 120 at hv
      exact u6 hv
  have p6092733 : (f 32 → f 86 → f 90 → ¬f 94 → f 104 → ¬f 116 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := h3 ([-32,-86,-90,94,-104,116,118] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 32 at hv
      exact hv u0
    · change ¬f 86 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
    · change f 94 at hv
      exact u3 hv
    · change ¬f 104 at hv
      exact hv u4
    · change f 116 at hv
      exact u5 hv
    · change f 118 at hv
      exact u6 hv
  have p6092621 : (¬f 24 → ¬f 52 → f 56 → ¬f 64 → f 118 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h2 ([24,52,-56,64,-118,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 24 at hv
      exact u0 hv
    · change f 52 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change f 64 at hv
      exact u3 hv
    · change ¬f 118 at hv
      exact hv u4
    · change f 120 at hv
      exact u5 hv
  have p6092539 : (¬f 10 → ¬f 34 → f 42 → ¬f 47 → f 62 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h3 ([10,34,-42,47,-62,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 10 at hv
      exact u0 hv
    · change f 34 at hv
      exact u1 hv
    · change ¬f 42 at hv
      exact hv u2
    · change f 47 at hv
      exact u3 hv
    · change ¬f 62 at hv
      exact hv u4
    · change f 106 at hv
      exact u5 hv
  have p6092667 : (f 43 → f 63 → ¬f 94 → ¬f 95 → f 126 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h1 ([-43,-63,94,95,-126,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change ¬f 63 at hv
      exact hv u1
    · change f 94 at hv
      exact u2 hv
    · change f 95 at hv
      exact u3 hv
    · change ¬f 126 at hv
      exact hv u4
    · change f 176 at hv
      exact u5 hv
  have p5396943 : (f 48 → ¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h3 ([-48,52,-56,-63,120,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 48 at hv
      exact hv u0
    · change f 52 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
    · change f 120 at hv
      exact u4 hv
    · change ¬f 176 at hv
      exact hv u5
  have p6092560 : (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h1 ([-42,-43,46,-63,64,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 42 at hv
      exact hv u0
    · change ¬f 43 at hv
      exact hv u1
    · change f 46 at hv
      exact u2 hv
    · change ¬f 63 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change f 176 at hv
      exact u5 hv
  have p6092855 : (f 43 → ¬f 46 → f 62 → ¬f 64 → f 120 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h2 ([-43,46,-62,64,-120,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change f 46 at hv
      exact u1 hv
    · change ¬f 62 at hv
      exact hv u2
    · change f 64 at hv
      exact u3 hv
    · change ¬f 120 at hv
      exact hv u4
    · change ¬f 188 at hv
      exact hv u5
  have p6092628 : (¬f 16 → f 22 → ¬f 34 → f 42 → f 56 → ¬f 64 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h2 ([16,-22,34,-42,-56,64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 22 at hv
      exact hv u1
    · change f 34 at hv
      exact u2 hv
    · change ¬f 42 at hv
      exact hv u3
    · change ¬f 56 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
  have p6092758 : (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h3 ([-42,-43,46,-63,64,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 42 at hv
      exact hv u0
    · change ¬f 43 at hv
      exact hv u1
    · change f 46 at hv
      exact u2 hv
    · change ¬f 63 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change ¬f 188 at hv
      exact hv u5
  have p6092898 : (f 41 → f 42 → f 43 → ¬f 50 → ¬f 51 → ¬f 53 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := h1 ([-41,-42,-43,50,51,53] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 41 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 43 at hv
      exact hv u2
    · change f 50 at hv
      exact u3 hv
    · change f 51 at hv
      exact u4 hv
    · change f 53 at hv
      exact u5 hv
  have p6092650 : (¬f 16 → f 43 → ¬f 64 → ¬f 120 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h2 ([16,-43,64,120,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 43 at hv
      exact hv u1
    · change f 64 at hv
      exact u2 hv
    · change f 120 at hv
      exact u3 hv
    · change f 127 at hv
      exact u4 hv
  have p6092558 : (f 26 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h1 ([-26,52,59,64,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change f 52 at hv
      exact u1 hv
    · change f 59 at hv
      exact u2 hv
    · change f 64 at hv
      exact u3 hv
    · change f 188 at hv
      exact u4 hv
  have p6092524 : (f 22 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h1 ([-22,52,-56,64,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 22 at hv
      exact hv u0
    · change f 52 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change f 64 at hv
      exact u3 hv
    · change f 120 at hv
      exact u4 hv
  have p6092534 : (f 20 → f 43 → ¬f 52 → ¬f 64 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h3 ([-20,-43,52,64,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 43 at hv
      exact hv u1
    · change f 52 at hv
      exact u2 hv
    · change f 64 at hv
      exact u3 hv
    · change f 188 at hv
      exact u4 hv
  have p6092726 : (¬f 10 → f 42 → f 62 → ¬f 106 → f 188 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h3 ([10,-42,-62,106,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 10 at hv
      exact u0 hv
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 62 at hv
      exact hv u2
    · change f 106 at hv
      exact u3 hv
    · change ¬f 188 at hv
      exact hv u4
  have p6092511 : (f 43 → ¬f 46 → f 62 → f 63 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h2 ([-43,46,-62,-63,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change f 46 at hv
      exact u1 hv
    · change ¬f 62 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
    · change f 176 at hv
      exact u4 hv
  have p6092514 : (f 23 → ¬f 54 → f 56 → f 63 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h1 ([-23,54,-56,-63,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change f 54 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
    · change f 120 at hv
      exact u4 hv
  have p6092531 : (f 23 → f 53 → f 56 → ¬f 64 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h3 ([-23,-53,-56,64,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change ¬f 53 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
    · change f 64 at hv
      exact u3 hv
    · change f 120 at hv
      exact u4 hv
  have p6092608 : (¬f 50 → ¬f 51 → f 61 → f 62 → f 63 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := h2 ([50,51,-61,-62,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 50 at hv
      exact u0 hv
    · change f 51 at hv
      exact u1 hv
    · change ¬f 61 at hv
      exact hv u2
    · change ¬f 62 at hv
      exact hv u3
    · change ¬f 63 at hv
      exact hv u4
  have p6092613 : (¬f 52 → ¬f 87 → ¬f 120 → ¬f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h2 ([52,87,120,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 52 at hv
      exact u0 hv
    · change f 87 at hv
      exact u1 hv
    · change f 120 at hv
      exact u2 hv
    · change f 127 at hv
      exact u3 hv
  have p6092506 : (¬f 56 → ¬f 116 → f 120 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h1 ([56,116,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 116 at hv
      exact u1 hv
    · change ¬f 120 at hv
      exact hv u2
    · change ¬f 127 at hv
      exact hv u3
  have p6084010 : (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h3 ([36,43,90,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 43 at hv
      exact u1 hv
    · change f 90 at hv
      exact u2 hv
    · change ¬f 127 at hv
      exact hv u3
  have p6092504 : (¬f 78 → f 87 → f 95 → ¬f 109 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h1 ([78,-87,-95,109] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 78 at hv
      exact u0 hv
    · change ¬f 87 at hv
      exact hv u1
    · change ¬f 95 at hv
      exact hv u2
    · change f 109 at hv
      exact u3 hv
  have p6092575 : (¬f 78 → f 82 → f 90 → ¬f 104 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h2 ([78,-82,-90,104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 78 at hv
      exact u0 hv
    · change ¬f 82 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
    · change f 104 at hv
      exact u3 hv
  have p6092585 : (¬f 83 → f 86 → f 90 → ¬f 116 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h3 ([83,-86,-90,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 83 at hv
      exact u0 hv
    · change ¬f 86 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
    · change f 116 at hv
      exact u3 hv
  have p6092589 : (f 74 → f 94 → ¬f 106 → f 126 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h3 ([-74,-94,106,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 74 at hv
      exact hv u0
    · change ¬f 94 at hv
      exact hv u1
    · change f 106 at hv
      exact u2 hv
    · change ¬f 126 at hv
      exact hv u3
  have p6092616 : (f 42 → ¬f 52 → f 62 → ¬f 188 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h1 ([-42,52,-62,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 42 at hv
      exact hv u0
    · change f 52 at hv
      exact u1 hv
    · change ¬f 62 at hv
      exact hv u2
    · change f 188 at hv
      exact u3 hv
  have p6092512 : (¬f 20 → ¬f 83 → f 86 → f 90 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h2 ([20,83,-86,-90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 83 at hv
      exact u1 hv
    · change ¬f 86 at hv
      exact hv u2
    · change ¬f 90 at hv
      exact hv u3
  have p6092525 : (f 78 → f 86 → f 106 → f 126 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h3 ([-78,-86,-106,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 78 at hv
      exact hv u0
    · change ¬f 86 at hv
      exact hv u1
    · change ¬f 106 at hv
      exact hv u2
    · change ¬f 126 at hv
      exact hv u3
  have p6092623 : (f 24 → f 56 → f 126 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := h2 ([-24,-56,-126,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 24 at hv
      exact hv u0
    · change ¬f 56 at hv
      exact hv u1
    · change ¬f 126 at hv
      exact hv u2
    · change ¬f 127 at hv
      exact hv u3
  have p6081009 : (f 20 → ¬f 23 → f 52 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hs ([-20,23,-52,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change f 23 at hv
      exact u1 hv
    · change ¬f 52 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
  have p6092490 : (¬f 20 → ¬f 83 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([20,83,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 83 at hv
      exact u1 hv
    · change f 116 at hv
      exact u2 hv
  have p6092536 : (¬f 20 → ¬f 82 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([20,82,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 82 at hv
      exact u1 hv
    · change f 116 at hv
      exact u2 hv
  have p6092569 : (f 107 → f 120 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-107,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 107 at hv
      exact hv u0
    · change ¬f 120 at hv
      exact hv u1
    · change ¬f 127 at hv
      exact hv u2
  have p6092583 : (¬f 32 → ¬f 94 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([32,94,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 32 at hv
      exact u0 hv
    · change f 94 at hv
      exact u1 hv
    · change ¬f 127 at hv
      exact hv u2
  have p6092639 : (f 26 → ¬f 43 → ¬f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-26,43,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change f 43 at hv
      exact u1 hv
    · change f 120 at hv
      exact u2 hv
  have p6092653 : (¬f 20 → f 87 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([20,-87,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 87 at hv
      exact hv u1
    · change f 116 at hv
      exact u2 hv
  have p6092660 : (¬f 20 → f 94 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([20,-94,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 94 at hv
      exact hv u1
    · change f 116 at hv
      exact u2 hv
  have p6092685 : (¬f 64 → f 120 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([64,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 64 at hv
      exact u0 hv
    · change ¬f 120 at hv
      exact hv u1
    · change ¬f 127 at hv
      exact hv u2
  have p5981604 : (f 32 → ¬f 43 → ¬f 52 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-32,43,52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 32 at hv
      exact hv u0
    · change f 43 at hv
      exact u1 hv
    · change f 52 at hv
      exact u2 hv
  have p6092618 : (f 20 → f 52 → ¬f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-20,-52,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change f 120 at hv
      exact u2 hv
  have p6092637 : (f 70 → ¬f 75 → ¬f 90 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([-70,75,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 70 at hv
      exact hv u0
    · change f 75 at hv
      exact u1 hv
    · change f 90 at hv
      exact u2 hv
  have p6092644 : (f 78 → f 83 → ¬f 104 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([-78,-83,104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 78 at hv
      exact hv u0
    · change ¬f 83 at hv
      exact hv u1
    · change f 104 at hv
      exact u2 hv
  have p6092498 : (f 86 → f 94 → f 126 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([-86,-94,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 86 at hv
      exact hv u0
    · change ¬f 94 at hv
      exact hv u1
    · change ¬f 126 at hv
      exact hv u2
  have p6092440 : (f 82 → f 86 → f 90 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([-82,-86,-90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 82 at hv
      exact hv u0
    · change ¬f 86 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
  have p6092452 : (f 20 → f 51 → f 52 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-20,-51,-52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 51 at hv
      exact hv u1
    · change ¬f 52 at hv
      exact hv u2
  have p6092453 : (f 20 → f 50 → f 52 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([-20,-50,-52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 50 at hv
      exact hv u1
    · change ¬f 52 at hv
      exact hv u2
  have p6092466 : (f 23 → f 31 → f 63 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([-23,-31,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change ¬f 31 at hv
      exact hv u1
    · change ¬f 63 at hv
      exact hv u2
  have p6092474 : (f 26 → f 42 → f 58 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-26,-42,-58] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 58 at hv
      exact hv u2
  have p6092486 : (f 43 → f 47 → f 63 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([-43,-47,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change ¬f 47 at hv
      exact hv u1
    · change ¬f 63 at hv
      exact hv u2
  have p6092493 : (f 50 → f 52 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h2 ([-50,-52,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 50 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6062171 : (f 44 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([-44] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 44 at hv
    exact hv u0
  have p6092495 : (f 51 → f 52 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h1 ([-51,-52,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 51 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6092500 : (f 22 → f 54 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := h3 ([-22,-54,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 22 at hv
      exact hv u0
    · change ¬f 54 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6092448 : (¬f 56 → ¬f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([56,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 120 at hv
      exact u1 hv
  have p6092450 : (¬f 42 → ¬f 106 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([42,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 42 at hv
      exact u0 hv
    · change f 106 at hv
      exact u1 hv
  have p6092451 : (¬f 63 → ¬f 127 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([63,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 63 at hv
      exact u0 hv
    · change f 127 at hv
      exact u1 hv
  have p6092463 : (¬f 62 → ¬f 126 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([62,126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 62 at hv
      exact u0 hv
    · change f 126 at hv
      exact u1 hv
  have p6092556 : (¬f 74 → ¬f 106 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([74,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 74 at hv
      exact u0 hv
    · change f 106 at hv
      exact u1 hv
  have p6092598 : (¬f 75 → ¬f 107 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([75,107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 75 at hv
      exact u0 hv
    · change f 107 at hv
      exact u1 hv
  have p6092638 : (¬f 43 → ¬f 107 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([43,107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 43 at hv
      exact u0 hv
    · change f 107 at hv
      exact u1 hv
  have p6092438 : (¬f 74 → ¬f 75 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([74,75] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 74 at hv
      exact u0 hv
    · change f 75 at hv
      exact u1 hv
  have p6092442 : (¬f 22 → ¬f 86 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([22,86] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 22 at hv
      exact u0 hv
    · change f 86 at hv
      exact u1 hv
  have p6092444 : (¬f 23 → ¬f 87 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([23,87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 23 at hv
      exact u0 hv
    · change f 87 at hv
      exact u1 hv
  have p6092446 : (¬f 26 → ¬f 90 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([26,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 26 at hv
      exact u0 hv
    · change f 90 at hv
      exact u1 hv
  have p6092469 : (f 104 → f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-104,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 104 at hv
      exact hv u0
    · change ¬f 120 at hv
      exact hv u1
  have p6092522 : (¬f 75 → f 106 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([75,-106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 75 at hv
      exact u0 hv
    · change ¬f 106 at hv
      exact hv u1
  have p6092580 : (¬f 70 → f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([70,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 70 at hv
      exact u0 hv
    · change ¬f 120 at hv
      exact hv u1
  have p6092671 : (f 116 → f 127 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-116,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 116 at hv
      exact hv u0
    · change ¬f 127 at hv
      exact hv u1
  have p6092687 : (f 120 → f 126 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-120,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 120 at hv
      exact hv u0
    · change ¬f 126 at hv
      exact hv u1
  have p2934194 : (f 52 → f 116 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-52,-116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 52 at hv
      exact hv u0
    · change ¬f 116 at hv
      exact hv u1
  have p6092479 : (f 75 → f 107 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-75,-107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 75 at hv
      exact hv u0
    · change ¬f 107 at hv
      exact hv u1
  have p6092528 : (¬f 75 → f 87 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([75,-87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 75 at hv
      exact u0 hv
    · change ¬f 87 at hv
      exact hv u1
  have p6092633 : (f 64 → ¬f 94 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-64,94] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 64 at hv
      exact hv u0
    · change f 94 at hv
      exact u1 hv
  have p6092455 : (f 20 → f 28 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-20,-28] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 28 at hv
      exact hv u1
  have p6092457 : (f 26 → f 28 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-26,-28] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change ¬f 28 at hv
      exact hv u1
  have p6092459 : (f 59 → f 63 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-59,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 59 at hv
      exact hv u0
    · change ¬f 63 at hv
      exact hv u1
  have p6092461 : (f 46 → f 62 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-46,-62] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 46 at hv
      exact hv u0
    · change ¬f 62 at hv
      exact hv u1
  have p6092468 : (f 34 → f 42 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-34,-42] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 34 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
  have p6092471 : (f 63 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-63,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 63 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p6092473 : (f 62 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-62,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 62 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p6092475 : (f 75 → f 83 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-75,-83] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 75 at hv
      exact hv u0
    · change ¬f 83 at hv
      exact hv u1
  have p6092477 : (f 75 → f 79 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-75,-79] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 75 at hv
      exact hv u0
    · change ¬f 79 at hv
      exact hv u1
  have p6092481 : (f 11 → f 75 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-11,-75] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 11 at hv
      exact hv u0
    · change ¬f 75 at hv
      exact hv u1
  have p6092483 : (f 56 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-56,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 56 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p6092485 : (f 42 → f 46 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-42,-46] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 42 at hv
      exact hv u0
    · change ¬f 46 at hv
      exact hv u1
  have p6092487 : (f 16 → f 32 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-16,-32] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 16 at hv
      exact hv u0
    · change ¬f 32 at hv
      exact hv u1
  have p6092492 : (f 43 → f 59 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-43,-59] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change ¬f 59 at hv
      exact hv u1
  have p6092496 : (f 14 → f 16 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h3 ([-14,-16] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 14 at hv
      exact hv u0
    · change ¬f 16 at hv
      exact hv u1
  have p6092497 : (f 15 → f 16 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h2 ([-15,-16] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 15 at hv
      exact hv u0
    · change ¬f 16 at hv
      exact hv u1
  have p6092603 : (f 10 → f 74 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := h1 ([-10,-74] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 10 at hv
      exact hv u0
    · change ¬f 74 at hv
      exact hv u1
  have p6062169 : (¬f 76 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([76] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 76 at hv
    exact u0 hv
  have p6074236 : (¬f 48 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 48 at hv
    exact u0 hv
  have p6092415 : (f 100 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([-100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 100 at hv
    exact hv u0
  have p6092425 : (¬f 27 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([27] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 27 at hv
    exact u0 hv
  have p6085414 : (f 92 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([-92] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 92 at hv
    exact hv u0
  have p6092369 : (f 36 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([-36] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 36 at hv
    exact hv u0
  have p6092427 : (f 99 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hs ([-99] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 99 at hv
    exact hv u0
  have p6092688 : (f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092425 (fun t => p5374102 t u0 u1 u2 u3 u4 u5 u6)
  have p6092699 : (¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False) := fun u0 u1 u2 u3 u4 => p6074236 (fun t => p5396943 t u0 u1 u2 u3 u4)
  have p6092703 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p6003399 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p6085414 t) u12 u13 u14 u15
  have p6092704 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092703 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p6092415 t) u12 u13 u14
  have p6092705 : (f 23 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092425 (fun t => p6092704 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p6092706 : (f 23 → f 32 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092705 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p6092707 : (f 23 → f 32 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6074236 (fun t => p6092706 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11)
  have p6092708 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092707 u0 u1 u2 u3 (fun t => p6062171 t) u4 u5 u6 u7 u8 u9 u10
  have p6092709 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6062169 (fun t => p6092708 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9)
  have p6092710 : (f 20 → f 27 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6079106 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5
  have p6092711 : (f 20 → f 27 → ¬f 52 → f 62 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 => p6092710 u0 u1 u2 u3 (fun t => p6092415 t) u4
  have p6092712 : (f 20 → ¬f 52 → f 62 → ¬f 188 → False) := fun u0 u1 u2 u3 => p6092425 (fun t => p6092711 u0 t u1 u2 u3)
  have p6092715 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → f 103 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092714 u0 u1 u2 u3 u4 (fun t => p6092427 t) u5 u6 u7
  have p6092716 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6090853 (fun t => p6092715 u0 u1 u2 u3 u4 t u5 u6)
  have p6092717 : (f 20 → f 23 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092425 (fun t => p6081694 u0 u1 t u2 u3 u4 u5 u6 u7)
  have p6092718 : (f 20 → f 23 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092717 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5 u6
  have p6092719 : (f 20 → f 23 → f 62 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6092718 u0 u1 u2 (fun t => p6092415 t) u3 u4 u5
  have p6092720 : (¬f 43 → ¬f 90 → f 127 → False) := fun u0 u1 u2 => p6084010 (fun t => p6092369 t) u0 u1 u2
  have p6092721 : (f 20 → ¬f 52 → f 62 → ¬f 64 → ¬f 100 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6085181 u0 (fun t => p6092369 t) u1 u2 u3 u4 u5
  have p6092722 : (f 20 → ¬f 52 → f 62 → ¬f 64 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092721 u0 u1 u2 u3 (fun t => p6092415 t) u4
  have p6092727 : (¬f 10 → f 42 → ¬f 52 → f 62 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p6092616 u1 u2 u3 (fun t => p6092726 u0 u1 u3 u4 t)
  have p6092728 : (¬f 10 → ¬f 52 → f 62 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092450 (fun t => p6092727 u0 t u1 u2 u3) u3
  have p6092729 : (¬f 10 → ¬f 52 → f 62 → ¬f 75 → False) := fun u0 u1 u2 u3 => p6092728 u0 u1 u2 (fun t => p6092522 u3 t)
  have p6092730 : (¬f 52 → f 62 → f 74 → ¬f 75 → False) := fun u0 u1 u2 u3 => p6092729 (fun t => p6092603 t u2) u0 u1 u3
  have p6092731 : (¬f 52 → f 62 → ¬f 75 → False) := fun u0 u1 u2 => p6092438 (fun t => p6092730 u0 u1 t u2) u2
  have p6092734 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → f 86 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092709 u0 u1 u2 u3 u4 u5 (fun t => p6092733 u1 u6 t u7 u8 u10 u11) u9 u10 u12
  have p6092735 : (f 23 → f 32 → f 42 → ¬f 52 → f 56 → f 86 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5981604 u1 (fun t => p6092734 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11) u3
  have p6092736 : (¬f 22 → f 23 → f 32 → f 42 → ¬f 52 → f 56 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092442 u0 (fun t => p6092735 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11)
  have p6092737 : (¬f 22 → f 23 → ¬f 24 → f 32 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 116 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092566 u2 u5 u6 u7 (fun t => p6092736 u0 u1 u3 u4 u5 u6 u8 t u9 u11 u12 u13) u10 u13 u14
  have p6092738 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 116 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092583 (fun t => p6092737 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u13
  have p6092739 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092738 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p6092671 t u12) u10 u11 u12
  have p6092740 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092739 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p6092621 u2 u4 u5 u6 t u10) u10 u11
  have p6092741 : (f 23 → ¬f 24 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092740 (fun t => p6092547 t u2 u4 u5 u6 u7 u11) u0 u1 u3 u5 u6 u7 u8 u9 u10 u11 u12
  have p6092742 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092741 u0 (fun t => p6092623 t u5 u11 u12) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u12
  have p6092743 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092742 u0 u1 u2 u3 u4 u5 (fun t => p6092633 t u6) u6 u7 u8 u9 u10 u11
  have p6092744 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 87 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092613 u4 u6 u10 (fun t => p6092743 u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 u11 t)
  have p6092745 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 87 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092448 (fun t => p6092744 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10) u9
  have p6092746 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 87 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092745 u0 u1 u2 u3 u4 u6 (fun t => p6092589 u5 t u7 u10) u7 u8 u9 u10
  have p6092747 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 87 → ¬f 106 → f 107 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092746 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092687 t u9) u9
  have p6092748 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 62 → f 74 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092463 u5 (fun t => p6092747 u0 u1 u2 u3 u4 u6 u7 u8 u9 t)
  have p6092749 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092748 u0 u1 u2 u3 u4 (fun t => p6092731 u4 t u6) u5 u7 u8 u9
  have p6092750 : (f 23 → ¬f 34 → f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092749 u0 u1 u2 (fun t => p6092485 u2 t) u3 u4 u5 u6 u7 u8
  have p6092751 : (f 23 → f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092750 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092752 : (f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092444 (fun t => p6092751 t u0 u1 u2 u3 u4 u5 u6) u4
  have p6092753 : (¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092450 (fun t => p6092752 t u0 u1 u2 u3 u4 u5) u4
  have p6092754 : (¬f 52 → f 74 → ¬f 75 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 => p6092753 u0 u1 u2 (fun t => p6092528 u2 t) u3 u4
  have p6092755 : (¬f 52 → f 74 → ¬f 75 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092598 u2 (fun t => p6092754 u0 u1 u2 u3 t)
  have p6092756 : (¬f 52 → ¬f 75 → ¬f 106 → False) := fun u0 u1 u2 => p6092438 (fun t => p6092755 u0 t u1 u2) u1
  have p6092757 : (¬f 52 → ¬f 75 → False) := fun u0 u1 => p6092756 u0 u1 (fun t => p6092522 u1 t)
  have p6092759 : (f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 127 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6092451 (fun t => p6092758 u0 u1 u2 t u3 u5) u4
  have p6092760 : (f 20 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092534 u0 u2 u4 u5 (fun t => p6092759 u1 u2 u3 u5 u6 t)
  have p6092761 : (f 20 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092760 u0 u1 u2 u3 u4 u5 (fun t => p6092671 u6 t)
  have p6092762 : (f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → f 90 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092512 (fun t => p6092761 t u0 u1 u2 u3 u4 u8) u5 u6 u7
  have p6092763 : (f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092585 u5 u6 u7 (fun t => p6092762 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p6092764 : (¬f 26 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092446 u0 (fun t => p6092763 u1 u2 u3 u4 u5 u6 u7 t)
  have p6092765 : (f 42 → f 43 → ¬f 46 → ¬f 52 → f 58 → ¬f 64 → ¬f 83 → f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092764 (fun t => p6092474 t u0 u4) u0 u1 u2 u3 u5 u6 u7
  have p6092766 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092502 u0 u1 u2 u4 u5 (fun t => p6092765 u2 u3 u4 u5 t u7 u8 u9) u6 u7 u10
  have p6092767 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092766 u0 u1 u2 u3 (fun t => p6092485 u2 t) u4 u5 u6 u7 u8 u9
  have p6092768 : (¬f 10 → f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092767 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7 u8
  have p6092769 : (f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 74 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092768 (fun t => p6092603 t u5) u0 u1 u2 u3 u4 u6 u7 u8
  have p6092770 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 74 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092450 (fun t => p6092769 t u0 u1 u2 u3 u4 u5 u6 u7) u7
  have p6092771 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092556 (fun t => p6092770 u0 u1 u2 u3 t u4 u5 u6) u6
  have p6092772 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092771 u0 u1 u2 u3 (fun t => p6092475 u4 t) u5 u6
  have p6092773 : (f 43 → ¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p6092772 u0 u1 (fun t => p6092492 u0 t) u2 u3 u4 u5
  have p6092774 : (¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092638 (fun t => p6092773 t u0 u1 u2 u3 u4) u5
  have p6092775 : (¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p6092774 u0 u1 u2 u3 u4 (fun t => p6092479 u2 t)
  have p6092776 : (¬f 52 → ¬f 64 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092757 u0 (fun t => p6092775 u0 u1 t u2 u3)
  have p6092777 : (¬f 22 → ¬f 52 → ¬f 64 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092442 u0 (fun t => p6092776 u1 u2 t u3)
  have p6092778 : (¬f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092777 (fun t => p6092524 t u0 u1 u2 u4) u0 u2 u3
  have p6092779 : (¬f 52 → f 56 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 => p6092778 u0 u1 (fun t => p6092483 u1 t) u2 u3
  have p6092780 : (¬f 52 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 => p6092448 (fun t => p6092779 u0 t u1 u2) u2
  have p6092784 : (¬f 11 → ¬f 14 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092783 u0 u1 (fun t => p6092497 t u2) u3 u4 u5 u6 u7 u8
  have p6092785 : (¬f 11 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092784 u0 (fun t => p6092496 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092786 : (¬f 11 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → ¬f 78 → f 87 → f 95 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092504 u6 u7 u8 (fun t => p6092785 u0 u1 u2 u3 u4 u5 t u9)
  have p6092787 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 59 → f 63 → ¬f 78 → f 87 → ¬f 94 → f 126 → ¬f 176 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092667 u4 u6 u9 (fun t => p6092786 u0 u1 u2 u3 u5 u6 u7 u8 t u12) u10 u11
  have p6092788 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092787 u0 u1 u2 u3 u4 u7 u8 u9 u10 u11 u13 (fun t => p6092699 u5 u6 u8 u12 t) u14
  have p6092789 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092558 u2 u5 u7 u9 (fun t => p6092788 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 t)
  have p6092790 : (¬f 11 → f 16 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092789 u0 u1 u2 (fun t => p6092457 u2 t) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p6092791 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092650 (fun t => p6092790 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u2 u7 u11 u13
  have p6092792 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092613 u3 (fun t => p6092791 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11 u12) u10 u12
  have p6092793 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092451 (fun t => p6092792 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11) u11
  have p6092794 : (¬f 11 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 90 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092446 (fun t => p6092793 u0 t u1 u2 u3 u4 u5 u6 u8 u9 u10 u11) u7
  have p6092795 : (¬f 11 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 90 → ¬f 94 → f 116 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092794 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 (fun t => p6092671 u9 t)
  have p6092796 : (¬f 11 → ¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → f 116 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092795 u0 u2 u3 u4 u5 u6 u7 (fun t => p6092512 u1 u8 u9 t) u10 u11 u12 u13
  have p6092797 : (¬f 11 → ¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092490 u1 u8 (fun t => p6092796 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12)
  have p6092798 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → f 75 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092797 (fun t => p6092481 t u6) u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 u11 u12
  have p6092799 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092798 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092475 u6 t) u8 u9 u10 u11
  have p6092800 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092799 u0 u1 u2 u3 (fun t => p6092492 u1 t) u4 u5 u6 u7 u8 u9 u10
  have p6092801 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092638 (fun t => p6092800 u0 t u1 u2 u3 u4 u5 u6 u7 u9 u10) u8
  have p6092802 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092801 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092479 u4 t) u8 u9
  have p6092803 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092757 u1 (fun t => p6092802 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p6092804 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 78 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092803 u0 u1 u2 u3 u4 u5 (fun t => p6092498 u5 t u7) u6 u7
  have p6092805 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 86 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092804 u0 u1 u2 u3 (fun t => p6092525 t u4 u5 u7) u4 u6 u7
  have p6092806 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092780 u1 (fun t => p6092805 u0 u1 u2 u3 u4 t u5 u6) u5
  have p6092807 : (¬f 20 → ¬f 22 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092442 u1 (fun t => p6092806 u0 u2 u3 u4 t u5 u6)
  have p6092808 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p6092807 u0 (fun t => p6092524 t u1 u2 u3 u4) u1 u2 u3 u4 u5
  have p6092809 : (¬f 20 → ¬f 52 → f 56 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 => p6092808 u0 u1 u2 (fun t => p6092483 u2 t) u3 u4
  have p6092810 : (¬f 20 → ¬f 52 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 => p6092448 (fun t => p6092809 u0 u1 t u2 u3) u2
  have p6092811 : (¬f 20 → ¬f 52 → f 126 → False) := fun u0 u1 u2 => p6092810 u0 u1 (fun t => p6092687 t u2) u2
  have p6092837 : (f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092836 u0 (fun t => p6092455 u0 t) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p6092838 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092811 (fun t => p6092837 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u1 u12
  have p6092839 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092838 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092525 t u8 u10 u12) u7 u9 u10 u11 u12
  have p6092840 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092780 u1 (fun t => p6092839 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10 u11) u10
  have p6092841 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092840 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092498 u8 t u10) u9 u10
  have p6092842 : (¬f 22 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092442 u0 (fun t => p6092841 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10)
  have p6092843 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092842 (fun t => p6092524 t u1 u2 u5 u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p6092844 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092843 u0 u1 u2 u3 u4 (fun t => p6092483 u2 t) u5 u6 u7 u8
  have p6092845 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092448 (fun t => p6092844 u0 u1 t u2 u3 u4 u5 u6 u7) u6
  have p6092846 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092845 u0 u1 u2 u3 u4 u5 (fun t => p6092687 t u6) u6
  have p6092847 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → False) := fun u0 u1 u2 u3 u4 u5 => p6092463 u3 (fun t => p6092846 u0 u1 u2 u3 u4 u5 t)
  have p6092848 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → False) := fun u0 u1 u2 u3 u4 => p6092847 u0 u1 u2 u3 u4 (fun t => p6092477 u4 t)
  have p6092849 : (f 43 → ¬f 52 → ¬f 62 → f 75 → False) := fun u0 u1 u2 u3 => p6092848 u0 u1 (fun t => p6092492 u0 t) u2 u3
  have p6092850 : (¬f 52 → ¬f 62 → f 75 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092638 (fun t => p6092849 t u0 u1 u2) u3
  have p6092851 : (¬f 52 → ¬f 62 → f 75 → False) := fun u0 u1 u2 => p6092850 u0 u1 u2 (fun t => p6092479 u2 t)
  have p6092852 : (¬f 52 → ¬f 62 → False) := fun u0 u1 => p6092757 u0 (fun t => p6092851 u0 u1 t)
  have p6092856 : (f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092722 u0 u3 u4 u5 (fun t => p6092855 u1 u2 u4 u5 t u6)
  have p6092857 : (f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → False) := fun u0 u1 u2 u3 u4 u5 => p6092712 u0 u3 u4 (fun t => p6092856 u0 u1 u2 u3 u4 u5 t)
  have p6092858 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092638 (fun t => p6092857 u0 t u1 u2 u3 u4) u5
  have p6092859 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → f 75 → False) := fun u0 u1 u2 u3 u4 u5 => p6092858 u0 u1 u2 u3 u4 (fun t => p6092479 u5 t)
  have p6092860 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → False) := fun u0 u1 u2 u3 u4 => p6092757 u2 (fun t => p6092859 u0 u1 u2 u3 u4 t)
  have p6092861 : (f 20 → ¬f 46 → ¬f 52 → f 62 → False) := fun u0 u1 u2 u3 => p6092860 u0 u1 u2 u3 (fun t => p6092473 u3 t)
  have p6092862 : (f 20 → ¬f 52 → f 62 → False) := fun u0 u1 u2 => p6092861 u0 (fun t => p6092461 t u2) u1 u2
  have p6092863 : (f 20 → ¬f 52 → False) := fun u0 u1 => p6092852 u1 (fun t => p6092862 u0 u1 t)
  have p6092869 : (f 43 → ¬f 46 → ¬f 47 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092511 u0 u1 u4 u5 (fun t => p6092868 u0 u2 u3 u4 u5 u6 u7 u8 u9 u10 t)
  have p6092870 : (f 43 → ¬f 46 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092869 u0 u1 (fun t => p6092486 u0 t u4) u2 u3 u4 u5 u6 u7 u8 u9
  have p6092871 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092451 (fun t => p6092870 u0 u1 u2 u3 t u4 u5 u6 u7 u8) u8
  have p6092872 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → f 116 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092871 u0 u1 u2 u3 u4 u5 u6 u8 (fun t => p6092671 u7 t)
  have p6092873 : (¬f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092872 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092811 u0 u3 t)
  have p6092874 : (¬f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092490 u0 u7 (fun t => p6092873 u0 u1 u2 u3 u4 u5 u6 u8 t)
  have p6092875 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092874 (fun t => p6092863 t u2) u0 u1 u2 u3 u4 u5 u6 u7
  have p6092876 : (f 43 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092875 u0 (fun t => p6092461 t u2) u1 u2 u3 u4 u5 u6
  have p6092877 : (f 43 → ¬f 52 → f 62 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092876 u0 u1 u2 (fun t => p6092473 u2 t) u3 u4 u5
  have p6092878 : (f 43 → ¬f 52 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 => p6092852 u1 (fun t => p6092877 u0 u1 t u2 u3 u4)
  have p6092879 : (¬f 52 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092638 (fun t => p6092878 t u0 u1 u2 u3) u3
  have p6092880 : (¬f 52 → f 75 → ¬f 79 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092879 u0 u2 (fun t => p6092475 u1 t) u3
  have p6092881 : (¬f 52 → f 75 → ¬f 79 → False) := fun u0 u1 u2 => p6092880 u0 u1 u2 (fun t => p6092479 u1 t)
  have p6092882 : (¬f 52 → f 75 → False) := fun u0 u1 => p6092881 u0 u1 (fun t => p6092477 u1 t)
  have p6092883 : (¬f 52 → False) := fun u0 => p6092757 u0 (fun t => p6092882 u0 t)
  have p6092884 : (f 116 → False) := fun u0 => p6092883 (fun t => p2934194 t u0)
  have p6092885 : (¬f 56 → f 126 → False) := fun u0 u1 => p6092448 u0 (fun t => p6092687 t u1)
  have p6092886 : (¬f 56 → ¬f 62 → False) := fun u0 u1 => p6092463 u1 (fun t => p6092885 u0 t)
  have p6092887 : (f 43 → ¬f 47 → ¬f 62 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092886 (fun t => p6092688 u0 u1 t u3 u4 u5 u6) u2
  have p6092888 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 47 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092887 u3 u4 (fun t => p6092539 u0 u1 u2 u4 t u7) u5 u6 u8 u9
  have p6092889 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 47 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092560 u2 u3 u4 u6 u7 (fun t => p6092888 u0 u1 u2 u3 u5 u6 u7 u8 u9 t)
  have p6092890 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092889 u0 u1 u2 u3 u4 (fun t => p6092486 u3 t u5) u5 u6 u7 u8
  have p6092891 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092451 (fun t => p6092890 u0 u1 u2 u3 u4 t u5 u6 u7) u7
  have p6092892 : (¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → f 74 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092891 (fun t => p6092603 t u5) u0 u1 u2 u3 u4 u6 u7
  have p6092893 : (¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092438 (fun t => p6092892 u0 u1 u2 u3 u4 t u6 u7) u5
  have p6092894 : (f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092893 (fun t => p6092468 t u0) u0 u1 u2 u3 u4 u5 u6
  have p6092895 : (f 42 → f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092894 u0 u1 (fun t => p6092485 u0 t) u2 u3 u4 u5
  have p6092896 : (f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p6092450 (fun t => p6092895 t u0 u1 u2 u3 u4) u3
  have p6092897 : (f 43 → ¬f 64 → ¬f 75 → ¬f 127 → False) := fun u0 u1 u2 u3 => p6092896 u0 u1 u2 (fun t => p6092522 u2 t) u3
  have p6092899 : (¬f 10 → ¬f 16 → ¬f 34 → f 42 → f 43 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 64 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092607 u0 u1 u2 (fun t => p6092898 t u3 u4 u5 u6 u7) u3 u8 u9
  have p6092900 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092899 u0 u1 u3 u4 u5 u6 u7 (fun t => p6092531 u2 t u8 u9 u11) u9 u10
  have p6092901 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092900 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092495 t u7 u8) u8 u9 u10 u11
  have p6092902 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092901 u0 u1 u2 u3 u4 u5 (fun t => p6092493 t u6 u7) u6 u7 u8 u9 u10
  have p6092903 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092902 u0 (fun t => p6092487 t u2) u1 u3 u4 u5 u6 u7 u8 u9 u10
  have p6092904 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092448 (fun t => p6092903 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9) u9
  have p6092905 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092583 (fun t => p6092904 u0 u1 t u2 u3 u4 u5 u6 u8 u9) u7 u10
  have p6092906 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092905 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092569 u9 t u10) u10
  have p6092907 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 94 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092897 u4 u6 u7 (fun t => p6092906 u0 u1 u2 u3 u4 u5 u6 u8 u9 u10 t)
  have p6092908 : (¬f 10 → ¬f 20 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092907 u0 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092660 u1 t u11) u9 u10
  have p6092909 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092444 (fun t => p6092908 u0 u1 t u2 u3 u4 u5 u6 u7 u9 u10 u11) u8
  have p6092910 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092909 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092653 u1 t u10) u8 u9 u10
  have p6092911 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092598 u7 (fun t => p6092910 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9)
  have p6092912 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → f 74 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092911 (fun t => p6092603 t u6) u0 u1 u2 u3 u4 u5 u7 u8 u9
  have p6092913 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092438 (fun t => p6092912 u0 u1 u2 u3 u4 u5 t u6 u7 u8) u6
  have p6092914 : (¬f 20 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092913 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092915 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092450 (fun t => p6092914 u0 t u1 u2 u3 u4 u5 u6) u5
  have p6092916 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p6092915 u0 u1 u2 u3 u4 (fun t => p6092522 u4 t) u5
  have p6092917 : (¬f 20 → f 43 → f 52 → ¬f 64 → f 83 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p6092916 u0 u1 u2 u3 (fun t => p6092475 t u4) u5
  have p6092918 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p6092490 u0 (fun t => p6092917 u0 u1 u2 u3 t u4) u4
  have p6092919 : (¬f 20 → f 43 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 u3 => p6092883 (fun t => p6092918 u0 u1 t u2 u3)
  have p6092920 : (¬f 20 → f 43 → ¬f 64 → False) := fun u0 u1 u2 => p6092919 u0 u1 u2 (fun t => p6092884 t)
  have p6092921 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 => p6092442 (fun t => p6092628 u0 t u1 u2 u3 u4) u5
  have p6092922 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092921 u0 u1 u2 u3 u4 (fun t => p6092440 u5 t u6)
  have p6092923 : (f 32 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092922 (fun t => p6092487 t u0) u1 u2 u3 u4 u5 u6
  have p6092924 : (f 32 → ¬f 34 → f 42 → ¬f 64 → f 82 → f 90 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092448 (fun t => p6092923 u0 u1 u2 t u3 u4 u5) u6
  have p6092925 : (f 32 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092720 u3 (fun t => p6092924 u0 u1 u2 u4 u5 t u6) u7
  have p6092926 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092583 (fun t => p6092925 t u0 u1 u2 u3 u4 u6 u7) u5 u7
  have p6092927 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → f 107 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092926 u0 u1 u2 u3 u4 u5 (fun t => p6092569 u6 t u7) u7
  have p6092928 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 94 → f 107 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092536 u0 (fun t => p6092927 u1 u2 u3 u4 t u5 u6 u8) u7
  have p6092929 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 107 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092928 u0 u1 u2 u3 u4 (fun t => p6092660 u0 t u6) u5 u6 u7
  have p6092930 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092598 u5 (fun t => p6092929 u0 u1 u2 u3 u4 t u6 u7)
  have p6092931 : (¬f 20 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092930 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6
  have p6092932 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092450 (fun t => p6092931 u0 t u1 u2 u3 u5 u6) u4
  have p6092933 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092932 u0 u1 u2 u3 (fun t => p6092522 u3 t) u4 u5
  have p6092934 : (¬f 20 → ¬f 43 → ¬f 64 → f 83 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092933 u0 u1 u2 (fun t => p6092475 t u3) u4 u5
  have p6092935 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 => p6092490 u0 (fun t => p6092934 u0 u1 u2 t u3 u4) u3
  have p6092936 : (¬f 20 → ¬f 64 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 => p6092935 u0 (fun t => p6092920 u0 t u1) u1 u2 u3
  have p6092937 : (¬f 20 → ¬f 64 → f 127 → False) := fun u0 u1 u2 => p6092936 u0 u1 (fun t => p6092884 t) u2
  have p6092938 : (¬f 22 → f 82 → f 90 → False) := fun u0 u1 u2 => p6092442 u0 (fun t => p6092440 u1 t u2)
  have p6092939 : (f 54 → f 56 → f 82 → f 90 → False) := fun u0 u1 u2 u3 => p6092938 (fun t => p6092500 t u0 u1) u2 u3
  have p6092940 : (¬f 26 → f 54 → f 56 → f 82 → False) := fun u0 u1 u2 u3 => p6092446 u0 (fun t => p6092939 u1 u2 u3 t)
  have p6092941 : (f 23 → ¬f 26 → f 56 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092514 u0 (fun t => p6092940 u1 t u2 u4) u2 u3 u5
  have p6092942 : (f 23 → ¬f 43 → f 56 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092941 u0 (fun t => p6092639 t u1 u5) u2 u3 u4 u5
  have p6092943 : (f 23 → ¬f 43 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092448 (fun t => p6092942 u0 u1 t u2 u3 u4) u4
  have p6092944 : (f 70 → ¬f 75 → ¬f 78 → f 82 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 => p6092637 u0 u1 (fun t => p6092575 u2 u3 t u4)
  have p6092945 : (f 70 → ¬f 75 → f 82 → f 83 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 => p6092944 u0 u1 (fun t => p6092644 t u3 u4) u2 u4
  have p6092946 : (¬f 75 → f 82 → f 83 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 => p6092580 (fun t => p6092945 t u0 u1 u2 u3) u4
  have p6092947 : (¬f 75 → f 82 → f 83 → f 120 → False) := fun u0 u1 u2 u3 => p6092946 u0 u1 u2 (fun t => p6092469 t u3) u3
  have p6092948 : (f 23 → ¬f 43 → f 63 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 => p6092943 u0 u1 u2 u4 (fun t => p6092947 u3 u4 u5 t)
  have p6092949 : (f 23 → ¬f 43 → ¬f 75 → f 82 → f 83 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092451 (fun t => p6092948 u0 u1 t u2 u3 u4) u5
  have p6092950 : (¬f 20 → f 23 → ¬f 43 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092949 u1 u2 u4 u5 u6 (fun t => p6092937 u0 u3 t)
  have p6092951 : (¬f 20 → f 23 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 => p6092950 u0 u1 (fun t => p6092920 u0 t u2) u2 u3 u4 u5
  have p6092952 : (¬f 20 → ¬f 64 → ¬f 75 → f 82 → f 83 → ¬f 87 → False) := fun u0 u1 u2 u3 u4 u5 => p6092444 (fun t => p6092951 u0 t u1 u2 u3 u4) u5
  have p6092953 : (¬f 20 → ¬f 64 → f 82 → f 83 → ¬f 87 → False) := fun u0 u1 u2 u3 u4 => p6092952 u0 u1 (fun t => p6092475 t u3) u2 u3 u4
  have p6092954 : (¬f 20 → ¬f 64 → f 83 → ¬f 87 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p6092536 u0 (fun t => p6092953 u0 u1 t u2 u3) u4
  have p6092955 : (¬f 20 → ¬f 64 → f 83 → ¬f 116 → False) := fun u0 u1 u2 u3 => p6092954 u0 u1 u2 (fun t => p6092653 u0 t u3) u3
  have p6092956 : (¬f 20 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 => p6092490 u0 (fun t => p6092955 u0 u1 t u2) u2
  have p6092957 : (¬f 20 → ¬f 64 → False) := fun u0 u1 => p6092956 u0 u1 (fun t => p6092884 t)
  have p6092959 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 127 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092958 u2 (fun t => p6092716 u0 u1 u3 t u6 u8 u9) u4 u5 u7 u9 u10
  have p6092960 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092719 u0 u1 u6 u9 u10 (fun t => p6092959 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 t)
  have p6092961 : (f 20 → f 23 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092960 u0 u1 (fun t => p6092466 u1 t u6) u2 u3 u4 u5 u7 u8 u9 u10
  have p6092962 : (f 20 → ¬f 50 → f 52 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6081009 u0 (fun t => p6092961 u0 t u1 u3 u4 u5 u6 u7 u8 u9 u10) u2 u6
  have p6092963 : (f 20 → ¬f 50 → f 52 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092962 u0 u1 u2 (fun t => p6092459 t u5) u3 u4 u5 u6 u7 u8 u9
  have p6092964 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092963 u0 u1 u3 (fun t => p6092608 u1 u2 t u4 u5) u4 u5 u6 u7 u8 u9
  have p6092965 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092451 (fun t => p6092964 u0 u1 u2 u3 u4 t u5 u6 u7 u8) u8
  have p6092966 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092463 (fun t => p6092965 u0 u1 u2 u3 t u4 u5 u6 u7) u6
  have p6092967 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092966 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092685 u4 u5 t)
  have p6092968 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092967 u0 u1 u2 u3 u4 u5 (fun t => p6092687 u5 t)
  have p6092969 : (f 20 → ¬f 50 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 u4 => p6092968 u0 u1 (fun t => p6092452 u0 t u2) u2 u3 u4
  have p6092970 : (f 20 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 => p6092969 u0 (fun t => p6092453 u0 t u1) u1 u2 u3
  have p6092971 : (f 20 → f 52 → ¬f 64 → False) := fun u0 u1 u2 => p6092618 u0 u1 (fun t => p6092970 u0 u1 u2 t)
  have p6092972 : (f 52 → ¬f 64 → False) := fun u0 u1 => p6092957 (fun t => p6092971 t u0 u1) u1
  have p6092973 : (¬f 64 → False) := fun u0 => p6092883 (fun t => p6092972 t u0)
  have p6092974 : (f 56 → False) := fun u0 => p6092973 (fun t => p6092483 u0 t)
  have p6092975 : (f 63 → False) := fun u0 => p6092973 (fun t => p6092471 u0 t)
  have p6092976 : (¬f 120 → False) := fun u0 => p6092448 (fun t => p6092974 t) u0
  have p6092977 : (¬f 56 → ¬f 116 → f 127 → False) := fun u0 u1 u2 => p6092976 (fun t => p6092506 u0 u1 t u2)
  have p6092978 : (¬f 56 → f 127 → False) := fun u0 u1 => p6092977 u0 (fun t => p6092884 t) u1
  have p6092979 : (f 127 → False) := fun u0 => p6092978 (fun t => p6092974 t) u0
  have p6092980 : (¬f 127 → False) := fun u0 => p6092451 (fun t => p6092975 t) u0
  have p6092981 : (False) := p6092980 (fun t => p6092979 t)
  exact p6092981
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
