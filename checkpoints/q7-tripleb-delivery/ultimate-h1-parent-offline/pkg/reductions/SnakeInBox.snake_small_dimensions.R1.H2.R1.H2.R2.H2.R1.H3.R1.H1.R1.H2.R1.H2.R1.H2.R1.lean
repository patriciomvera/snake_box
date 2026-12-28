import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
let groups : List (List Nat × List Nat) := [([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
∀ (b : List Nat) (cs : List Nat), (b,cs) ∈ groups → ∀ k ∈ cs,
  ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ b ++ [k/64,k%64] ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
def H2 : Prop :=
∀ ps : List Nat, ps ∈ [[6,40,48],[0,3,63]] →
 ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈ps, ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) → False
def H3 : Prop :=
let g:List (List Nat × List Nat):=[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
let P:=fun z:Fin 52→Bool × Fin 64 =>
Function.Injective z∧(∀ i j, ((z i).1=(z j).1∧[1,2,4,8,16,32].contains ((z i).2.val^^^(z j).2.val)) ∨
((z i).1≠(z j).1∧(z i).2=(z j).2)↔i.val+1=j.val∨j.val+1=i.val)∧(z 0).1≠(z 51).1
let W:=fun (z:Fin 52→Bool × Fin 64) (l:List Nat) =>
((List.range 64).filter fun x=>!l.contains x).length=19∧(∀ x,x∈l↔∃ i,(z i).2.val=x)
let D:=fun (z:Fin 52→Bool × Fin 64) x =>
∃ i j:Fin 52,i.val+1=j.val∧(z i).2.val=x∧(z j).2.val=x∧(z i).1≠(z j).1
let O:=fun z:Fin 52→Bool × Fin 64 =>
let s:=fun x (b:Nat)=>∃ i,(z i).2.val=x∧(if (z i).1=(z 0).1 then 0 else 1)=b
∀ x∈[1,2,4,8,16,32],s x 1→∃ y∈[1,2,4,8,16,32],y<x∧s y 0
∀ p:Fin 52→Fin 7→Bool, Function.Injective p→
(∀ i j,(∃ a,p i a≠p j a∧∀ b,b≠a→p i b=p j b)↔i.val+1=j.val∨j.val+1=i.val) →
(List.ofFn fun i:Fin 51=>(p i.castSucc,p i.succ)).countP (fun t=>t.1 0!=t.2 0)=7 →
p 0 0≠p 51 0→∃ q w d,P q∧W q w ∧
((d∈[[6,40,48],[0,3,63]]∧∀ x∈d,D q x) ∨
(∃ b cs,(b,cs)∈g∧∃ k∈cs,d=b++[k/64,k%64]∧(∀ x,x∈d↔D q x)∧O q))

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro h1 h2 h3 ⟨p,⟨h,z,c,e,_⟩,_⟩
  have ct : (List.ofFn fun i : Fin 51 => (p i.castSucc,p i.succ)).countP (fun t => t.1 0 != t.2 0) = 7 := by simpa using c 0
  have ee : p 51 0 = true := by
    change p (Fin.last 51) 0 = true
    simpa using e 0
  have ne : p 0 0 ≠ p 51 0 := by rw [z 0,ee]; decide
  obtain ⟨q,w,d,⟨inj,rel,side⟩,⟨holes,seen⟩,cases⟩ := h3 p h.1 h.2 ct ne
  rcases cases with ⟨hd,dbl⟩|⟨b,cs,hb,k,hk,eq,dbl,ori⟩
  · exact h2 d hd q inj rel side w holes seen dbl
  · rw [eq] at dbl
    exact h1 b cs hb k hk q inj rel side w holes seen dbl ori
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

