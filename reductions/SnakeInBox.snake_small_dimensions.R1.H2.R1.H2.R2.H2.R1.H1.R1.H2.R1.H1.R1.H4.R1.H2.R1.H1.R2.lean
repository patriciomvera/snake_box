import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2

open scoped Classical
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∃ y ∈ ([7, 11, 22, 25, 26, 41, 42, 60] : List Nat), ∀ m ∈ ([0, 12, 48, 21, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) →
  let col := fun i : Fin 52 => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
  let layer := fun i : Fin 52 => if s i = s 0 then (0 : Nat) else 1
  let odd := fun x : Nat => ((List.range 6).countP x.testBit % 2 == 1)
  let bit := fun x : Nat => if odd x then (1 : Nat) else 0
  let dbl := fun x : Nat => ∃ i j : Fin 52, i.val+1=j.val ∧ col i=x ∧ col j=x ∧ s i≠s j
  ∃ y ∈ ([7,11,22,25,26,41,42,60] : List Nat), ∃ (t u : List Nat) (z : Fin 52 → Fin 128),
    t.Nodup ∧ u.Nodup ∧
    (∀ x, x∈t ↔ ∃ i, col i=x) ∧ (∀ x, x∈u ↔ dbl x) ∧
    u.length=5 ∧ t.length+5=52 ∧
    2*t.countP odd+1=t.length+bit (col 0)+bit (col 51) ∧
    s 0 ≠ s 51 ∧ (∀ x, x∈u ↔ x∈[0,12,48,21,y]) ∧
    (∀ i : Fin 52, (z i).val=col i + 64*layer i)

def H2 : Prop :=
  let edge := fun x y:Fin 6→Bool =>
    ∃ i:Fin 6, x i≠y i∧∀ j, j≠i→x j=y j
  ∀ (s:Fin 52→Bool) (q:Fin 52→Fin 6→Bool),
    (∀ i j, s i=s j→q i=q j→i=j) →
    (∀ i j, ((s i=s j∧edge (q i) (q j))∨(s i≠s j∧q i=q j)) ↔
       i.val+1=j.val∨j.val+1=i.val) →
  ∀ y ∈ ([7,11,22,25,26,41,42,60]:List Nat), ∀ (t u:List Nat) (z:Fin 52→Fin 128),
  let col := fun i:Fin 52 => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
  let layer := fun i:Fin 52 => if s i=s 0 then (0:Nat) else 1
  let odd := fun x:Nat => ((List.range 6).countP x.testBit % 2 == 1)
  let bit := fun x:Nat => if odd x then (1:Nat) else 0
  let dbl := fun x:Nat => ∃ i j:Fin 52, i.val+1=j.val∧col i=x∧col j=x∧s i≠s j
  (
    t.Nodup∧u.Nodup ∧
    (∀ x, x∈t↔∃ i, col i=x)∧(∀ x, x∈u↔dbl x) ∧
    u.length=5∧t.length+5=52 ∧
    2*t.countP odd+1=t.length+bit (col 0)+bit (col 51) ∧
    s 0≠s 51∧(∀ x, x∈u↔x∈[0,12,48,21,y]) ∧
    (∀ i:Fin 52, (z i).val=col i + 64*layer i)) →
  let hit := fun n:Nat => ∃ i, (z i).val+1=n
  let seen := fun x:Nat => ∃ i, (z i).val%64=x
  let rk := fun n:Nat => if h:hit n then (Classical.choose h).val else 0
  let en := fun l:Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n:Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i:Nat,l<2∧i<6∧257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,12,48,21,y]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1)∧rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1)∧rk ((n-2091)%128+1)%5=(n-2091)/128
  let dec := fun w:Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  ∀ f:Nat→Bool, (∀ n, 0<n→(f n=true↔A n)) →
  ∀ (j:Nat), j<5962→∃ k, (dec ((Classical.choose p1221Roots) j):Nat).testBit k∧f (k/2)=(k%2 == 0)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1
  dsimp only
  intro s q inj adj a b c d e f sum hb hc hd he sh has0
  obtain ⟨y,hy,t,u,z,hg⟩ := h1 s q inj adj a b c d e f sum hb hc hd he sh has0
  classical
  unfold H2 at h2
  have h := h2 s q inj adj y hy t u z hg
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,12,48,21,y]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  let v : Nat → Bool := fun n => decide (A n)
  refine ⟨v,?_⟩
  intro j hj
  exact h v (fun n hn => by
    change decide (A n) = true ↔ A n
    exact Iff.of_eq decide_eq_true_eq) j hj

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R2
