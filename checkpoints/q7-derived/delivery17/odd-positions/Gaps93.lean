import Rows003456
import Rows012447
import Rows013446
import Rows012456
import Rows033455
import Rows123444
import Rows344456
import Rows112446
import Rows133445
import Routes
open Census SnakeCut SnakeOneCrossing Q7.Orbit012347 Batch
def ExactOdd : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → False
theorem exactOdd (done : ∀ v ∈ targets, SetClosed v (fun _ => True)) : ExactOdd := by
  intro s q inj adj a b c d e len hb hc hd sh _ _ _ _ _ _ _ _ par
  let p : Path := fun i => (s i,q i)
  have ord : Good p := ⟨fun i j h => inj i j (congrArg Prod.fst h) (congrArg Prod.snd h),adj⟩
  have seq : Shape p a b c d e := by
    rw [List.ofFn_succ,List.replicate_succ] at sh
    simp only [List.cons_append,List.cons.injEq] at sh
    change (List.ofFn fun i : Fin 51 => s i.succ) = List.replicate a (s 0) ++ List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++ List.replicate (d+1) (!(s 0)) ++ List.replicate (e+1) (s 0)
    rw [sh.1]
    exact sh.2
  obtain ⟨f,_,good,shape,row⟩ := oddCover p a b c d e len ord seq hb hc hd par (facingIndependent p a b c d e len ord seq hb hc hd)
  exact routeOdd _ done _ row _ a b c d e len good shape hb hc hd trivial rfl
#print axioms exactOdd

namespace OddArchive
theorem nine (B : Nat → Prop) : ∀ v ∈ targets, SetClosed v B :=
  (consAll (fun u eq => Q7.Orbit003456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012447.setDonor u eq B) (consAll (fun u eq => Q7.Orbit013446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit033455.setDonor u eq B) (consAll (fun u eq => Q7.Orbit123444.setDonor u eq B) (consAll (fun u eq => Q7.Orbit344456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit112446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit133445.setDonor u eq B) (by simp))))))))))

theorem complete : ExactOdd := exactOdd (nine _)
#print axioms complete
end OddArchive

namespace Q7.Orbit012447
open SnakePairPacking Cert012447
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
theorem direct : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → False := by
  intro z inj adj a b c d e len hb hc hd sh he
  let p := restore27 z
  have pair (i j) : (p i).2=(p j).2 ↔ (z i).2=(z j).2 := by
    rw [← pack_injective.eq_iff]
    change col (restore27 z) i = col (restore27 z) j ↔ _
    rw [back27,back27,Fin.val_inj]
  have g : Good p := by
    constructor
    · intro i j e
      apply inj
      exact Prod.ext (show (p i).1 = (p j).1 from congrArg Prod.fst e) ((pair i j).mp (congrArg Prod.snd e))
    intro i j
    unfold productAdj
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  have heq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports := by
    simp only [Ports,p,back27]
    exact he
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨g,sh⟩
  have ph : Physical (cutsOf a b c d e len hb hc hd) p := by
    refine ⟨h, fun x hx => port_double h x ((heq x).mpr hx), ?_⟩
    intro i cr
    have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
      intro j e1
      rcases step _ _ g h.sh i j e1 with g|g
      · exact g.2.2.1
      · exact (g.1 cr).elim
    apply (heq _).mp
    simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
    simp only [Cuts.cross,cutsOf] at cr
    rcases cr with f|f|f|f
    · left; exact congrArg (col p) (Fin.ext f)
    · right; left; apply hit; simp; omega
    · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
    · right; right; right; apply hit; simp; omega


  have cut : ∀ color : Bool, PoolCut (walk (cutsOf a b c d e len hb hc hd) p) color := by
    refine geometry _ ?_ h.nd List.length_ofFn h.pairs ?_
    · intro x hx
      obtain ⟨i,rfl⟩ := (h.mem x).mp hx
      exact pack_lt (p i).2
    · intro x hx
      exact h.degree x (port_double h x ((heq x).mpr hx))
  exact refutes (assign p) (linkRoots (ph.model cut))
def Gap42111344134 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=25 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem fill42111344134 : Gap42111344134 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill42111344134
def Gap4211134414 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=25 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) ↔ True) →
False
theorem fill4211134414 : Gap4211134414 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill4211134414
def Gap421113442 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=25 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem fill421113442 : Gap421113442 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill421113442
def Gap421113443 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=25 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) ↔ False) →
False
theorem fill421113443 : Gap421113443 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill421113443
def Gap421113444 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=25 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem fill421113444 : Gap421113444 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill421113444
def Gap421114 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem fill421114 : Gap421114 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill421114
def Gap42112 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ True) →
False
theorem fill42112 : Gap42112 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill42112
def Gap42113 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ False) →
False
theorem fill42113 : Gap42113 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill42113
def Gap42114 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=25 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) ↔ True) →
False
theorem fill42114 : Gap42114 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill42114
def Gap4212 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ True) →
False
theorem fill4212 : Gap4212 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill4212
def Gap4213 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ False) →
False
theorem fill4213 : Gap4213 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill4213
def Gap4214 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → ((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) ↔ True) →
False
theorem fill4214 : Gap4214 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (direct z inj adj a b c d e len hb hc hd sh he).elim
#print axioms fill4214
def Gap422 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → ¬ (∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
theorem fill422 : Gap422 := by
  intro s q inj adj a b c d e len hb hc hd sh _ _ _ _ _ bd zero sorted par _
  exact OddArchive.complete s q inj adj a b c d e len hb hc hd sh bd zero sorted par
#print axioms fill422
end Q7.Orbit012447
