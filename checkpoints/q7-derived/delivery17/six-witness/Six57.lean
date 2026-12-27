import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.SymmDiff
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
def H2 : Prop :=
¬ ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d
def H3 : Prop :=
¬ ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,21] : List Nat) ⊆ d
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

end Wedge
namespace Wedge
def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
theorem link27 {z : Fin 52 → Bool × Fin 64} {d : List Nat}
    (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (nd : d.Nodup) (len : d.length = 6)
    (mem : ∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) :
    ∃ w, Sheet (restore27 z) 6 w d := by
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
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  have ports (x) : x ∈ d ↔ Double p x := by
    unfold Double p
    simp only [back27]
    exact mem x
  obtain ⟨w,u,h⟩ := projection p g
  have perm : d.Perm u := List.perm_ext_iff_of_nodup nd h.distinct |>.mpr fun x =>
    (ports x).trans (h.ports x).symm
  have eq := perm.length_eq.symm.trans len
  have count := h.size.symm.trans eq
  rw [count] at h
  exact ⟨w,⟨h.good,h.nd,nd,h.seen,ports,len,h.area,h.balance⟩⟩
#print axioms link27
theorem use7 (refute : ∀ (p : Path) (d w : List Nat), Sheet p 6 w d →
    (p 0).1=(p 51).1 → ([0,12,48,7] : List Nat) ⊆ d → False) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨z,w,d,inj,adj,ends,_,nd,_,len,_,mem,_,_,sub⟩
  obtain ⟨v,h⟩ := link27 inj adj nd len mem
  exact refute (restore27 z) d v h ends sub
#print axioms use7
theorem use21 (refute : ∀ (p : Path) (d w : List Nat), Sheet p 6 w d →
    (p 0).1=(p 51).1 → ([0,12,48,21] : List Nat) ⊆ d → False) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨z,w,d,inj,adj,ends,_,nd,_,len,_,mem,_,_,sub⟩
  obtain ⟨v,h⟩ := link27 inj adj nd len mem
  exact refute (restore27 z) d v h ends sub
#print axioms use21
end Wedge

namespace Wedge
set_option maxHeartbeats 3000000
variable {k : Nat} {p : Path} {w d : List Nat}

theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)

end Wedge
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {p : Path} {x : Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge
set_option maxHeartbeats 2000000

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
def demand (s l : List Nat) := ((l.map (mult s)).sum)
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
def side (b : Bool) := cube.filter (shade b)
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge
open Wedge
variable {p : Path} {w d : List Nat}
theorem sixEnds (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e := c.symm
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
theorem singleByColor (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Wedge
end
section
namespace Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Wedge
end
section
namespace Wedge.Six
open Wedge Glued
set_option maxHeartbeats 3000000
variable {p : Path} {d w : List Nat} {f : Assignment}
def track (b : Bool) := Slack.side b
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
def H (x : Nat) := 257+x
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen]),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Wedge.Six
end
section
namespace Wedge.Six
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Wedge.Six
end
section
namespace Wedge.Six
open Wedge Glued
open scoped Classical
set_option maxHeartbeats 3000000
variable {p : Path} {w d : List Nat}
def E (x : Nat) := 129+x
def D (x : Nat) := 193+x
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
theorem endC (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Wedge.Six
end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p : Path} {w d : List Nat}
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

theorem lower (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Wedge.Six
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
theorem lowerC (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued
end
section
namespace Wedge.Glued
open Wedge Wedge.Six
set_option maxHeartbeats 3000000
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Wedge.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Wedge.Glued
end
section
namespace Wedge.Glued
open Wedge
open Wedge.Six
variable {p : Path}
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued
end
section
namespace Wedge.Glued
open Wedge Wedge.Six
set_option maxHeartbeats 3000000
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Wedge.Glued
end
#print axioms Wedge.Glued.pairC
#print axioms Wedge.Glued.pinC

open Wedge Wedge.Glued Wedge.Six
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192
theorem bind7row1 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 4 := (pinC h 0 0 (sub (by decide)) (by decide))
#print axioms bind7row1
theorem bind7row13 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 2722258935367507707706996859454145691816 := (upperC h 1 [2, 3, 65] (by decide))
#print axioms bind7row13
theorem bind7row50 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 463168356949264781694283940034751631413079938662562256157904123007964536898648 := (lowerC h c 1 [2, 3, 5, 9, 17, 33] (by decide))
#print axioms bind7row50
theorem bind7row56 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 13611294676837538538534984297270728458280 := (gluedC h [1, 2, 65, 66] (by decide))
#print axioms bind7row56
theorem bind7row239 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 60211886403404421620256912204517712083700392026133093300517943684114827412766720 := (endC h c 3 0 (by decide))
#print axioms bind7row239
theorem bind7row7049 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725092003368615829606709852978456498062297841194934362796881882792414738636787553659757605326513526016769056006598630336815721590292480 := by
  have t := extraC h sub (by decide) rfl 9 [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725092003368615829606709852978456498062297841194934362796881882792414738636787553659757605326513526016769056006598630336815721590292480 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7049
theorem bind7row7050 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725092003368491881612561681366153013942041696624966536918826080063798866987673602573900796949171303039811609390689706984561029710610432 := by
  have t := extraC h sub (by decide) rfl 10 [9, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725092003368491881612561681366153013942041696624966536918826080063798866987673602573900796949171303039811609390689706984561029710610432 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7050
theorem bind7row7051 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725092003367996089635968994916939077461017118345095233406602869149335380391217798230473563439802411131981822927054013575542262191882240 := by
  have t := extraC h sub (by decide) rfl 11 [9, 10, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725092003367996089635968994916939077461017118345095233406602869149335380391217798230473563439802411131981822927054013575542262191882240 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7051
theorem bind7row7052 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725092000660971897439900982208845891066819710247778056667871276178698563742526083117778602285652594381347731476168000333071609935953920 := by
  have t := extraC h sub (by decide) rfl 17 [9, 10, 11, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725092000660971897439900982208845891066819710247778056667871276178698563742526083117778602285652594381347731476168000333071609935953920 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7052
theorem bind7row7053 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725091992537916152945326198287710585960129172836341312402783653608934167410627720405984784785727576498126311268967186969584583093256192 := by
  have t := extraC h sub (by decide) rfl 18 [9, 10, 11, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725091992537916152945326198287710585960129172836341312402783653608934167410627720405984784785727576498126311268967186969584583093256192 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7053
theorem bind7row7054 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725091960045693174967027062603169365533367023190594335342433163329876582083034269558809514786027504965240630440163933515636475722465280 := by
  have t := extraC h sub (by decide) rfl 19 [9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725091960045693174967027062603169365533367023190594335342433163329876582083034269558809514786027504965240630440163933515636475722465280 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7054
theorem bind7row7055 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725091830076801263053830519865004483826318424607606427101031202213646240772660466170108434787227218833697907124950919699844046239301632 := by
  have t := extraC h sub (by decide) rfl 20 [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725091830076801263053830519865004483826318424607606427101031202213646240772660466170108434787227218833697907124950919699844046239301632 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7055
theorem bind7row7056 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725091310201233615401044348912344956998124030275654794135423357748724875531165252615304114792026074307527013864098864436674328306647040 := by
  have t := extraC h sub (by decide) rfl 21 [9, 10, 11, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725091310201233615401044348912344956998124030275654794135423357748724875531165252615304114792026074307527013864098864436674328306647040 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7056
theorem bind7row7057 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725089230698963024789899665101706849685346452947848262272991979889039414565184398396086834811221496202843440820690643383995456576028672 := by
  have t := extraC h sub (by decide) rfl 22 [9, 10, 11, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725089230698963024789899665101706849685346452947848262272991979889039414565184398396086834811221496202843440820690643383995456576028672 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7057
theorem bind7row7058 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055725047640653551212567005988888944703429794906391717625024364422695330195245567314011741235195129934109171979952526222330418021963661312 := by
  have t := extraC h sub (by decide) rfl 24 [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055725047640653551212567005988888944703429794906391717625024364422695330195245567314011741235195129934109171979952526222330418021963661312 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7058
theorem bind7row7059 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055724914552508233413453746225008105835412029957412099585828756239675460693422792643981835316423636935409423305174400074958970231204085760 := by
  have t := extraC h sub (by decide) rfl 25 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055724914552508233413453746225008105835412029957412099585828756239675460693422792643981835316423636935409423305174400074958970231204085760 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7059
theorem bind7row7060 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055724382199926962217000707169484750363340970161493627429046323507595982686131693963862211641337664940610428606061895485473179068165783552 := by
  have t := extraC h sub (by decide) rfl 26 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055724382199926962217000707169484750363340970161493627429046323507595982686131693963862211641337664940610428606061895485473179068165783552 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7060
theorem bind7row7061 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055722252789601877431188550947391328475056730977819738801916592579278070656967299243383716940993776961414449809611877127530014416012574720 := by
  have t := extraC h sub (by decide) rfl 27 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055722252789601877431188550947391328475056730977819738801916592579278070656967299243383716940993776961414449809611877127530014416012574720 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7061
theorem bind7row7062 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055679664583100181714945426505522890709371947304341966259321974012919830073679404833813822934116017377494873880611509968666721372948398080 := by
  have t := extraC h sub (by decide) rfl 29 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055679664583100181714945426505522890709371947304341966259321974012919830073679404833813822934116017377494873880611509968666721372948398080 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7062
theorem bind7row7063 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270055543382322294755422967428291543889859180639549213094123019194600573460207158142723190162112107186708952230907810335060304183635143032832 := by
  have t := extraC h sub (by decide) rfl 30 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270055543382322294755422967428291543889859180639549213094123019194600573460207158142723190162112107186708952230907810335060304183635143032832 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7063
theorem bind7row7064 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270054998253279073050255055435435627886458415408528697605577808076951187980741073094280695518824071864034781659016605635426854032683921571840 := by
  have t := extraC h sub (by decide) rfl 31 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270054998253279073050255055435435627886458415408528697605577808076951187980741073094280695518824071864034781659016605635426854032683921571840 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7064
theorem bind7row7065 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270044095672414638946896815578317307818443110788118387834673585723963478391419372125430802653063365410551370221192511642757851013659492352000 := by
  have t := extraC h sub (by decide) rfl 33 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270044095672414638946896815578317307818443110788118387834673585723963478391419372125430802653063365410551370221192511642757851013659492352000 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7065
theorem bind7row7066 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325270009207413648449816150448035538683600794136002805396567780074194402807705589929025111145482629104759404453620155410866217041352781318848512 := by
  have t := extraC h sub (by decide) rfl 34 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325270009207413648449816150448035538683600794136002805396567780074194402807705589929025111145482629104759404453620155410866217041352781318848512 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7066
theorem bind7row7067 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325269869654378583693293164977864424186730198236861553431500206028076160124962272156623832516800892062154816787216007007760053802709268624834560 := by
  have t := extraC h sub (by decide) rfl 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325269869654378583693293164977864424186730198236861553431500206028076160124962272156623832516800892062154816787216007007760053802709268624834560 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7067
theorem bind7row7068 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325269311442238324667201223097179966199247814640296545571229909843603189393989001067018718002073943891736466121599413395335400848135217848778752 := by
  have t := extraC h sub (by decide) rfl 36 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325269311442238324667201223097179966199247814640296545571229909843603189393989001067018718002073943891736466121599413395335400848135217848778752 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7068
theorem bind7row7069 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325267078593677288562833455574442134249318280254036514130148725105711306470095916708598259943166151210063063459133038945636789029839014744555520 := by
  have t := extraC h sub (by decide) rfl 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325267078593677288562833455574442134249318280254036514130148725105711306470095916708598259943166151210063063459133038945636789029839014744555520 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7069
theorem bind7row7070 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325258147199433144145362385483490806449600142708996388365823986154143774774523579274916427707534980483369452809267541146842341756654202327662592 := by
  have t := extraC h sub (by decide) rfl 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325258147199433144145362385483490806449600142708996388365823986154143774774523579274916427707534980483369452809267541146842341756654202327662592 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7070
theorem bind7row7071 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433325079519314550255795940983664464250455237391808193873079329207122793140863076830601279782994911565949497239811957585170953396292957953989804032 := by
  have t := extraC h sub (by decide) rfl 40 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433325079519314550255795940983664464250455237391808193873079329207122793140863076830601279782994911565949497239811957585170953396292957953989804032 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7071
theorem bind7row7072 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433324507910082925013077792497843579271273276588925625824162545914222471112346447234845642519914516639441106158220565726048108770809129959308656640 := by
  have t := extraC h sub (by decide) rfl 41 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433324507910082925013077792497843579271273276588925625824162545914222471112346447234845642519914516639441106158220565726048108770809129959308656640 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7072
theorem bind7row7073 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433322221473156424042205198554560039354545433377395353628495412742621182998279928851823093467592936933407541831854998289556730268873817980584067072 := by
  have t := extraC h sub (by decide) rfl 42 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433322221473156424042205198554560039354545433377395353628495412742621182998279928851823093467592936933407541831854998289556730268873817980584067072 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7073
theorem bind7row7074 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433313075725450420158714822781425879687634060531274264845826880056216030542013855319732897258306618109273284526392728543591216261132570065685708800 := by
  have t := extraC h sub (by decide) rfl 43 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433313075725450420158714822781425879687634060531274264845826880056216030542013855319732897258306618109273284526392728543591216261132570065685708800 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7074
theorem bind7row7075 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255433130160771330342488907307318742686349406603608852489192456226328112981416692384677928973072580241626588138417147333624280936106307611767718543360 := by
  have t := extraC h sub (by decide) rfl 45 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255433130160771330342488907307318742686349406603608852489192456226328112981416692384677928973072580241626588138417147333624280936106307611767718543360 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7075
theorem bind7row7076 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255432544832918146093945523257838156467667078741457102807101670134398183224215663678624156415678255836881995670867562069882488039610867745214223613952 := by
  have t := extraC h sub (by decide) rfl 46 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255432544832918146093945523257838156467667078741457102807101670134398183224215663678624156415678255836881995670867562069882488039610867745214223613952 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7076
theorem bind7row7077 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876255430203521505409099771987059915811592937767292850104078738525766678464195411548854409066186100958217903625800669221014915316453629108279000243896320 := by
  have t := extraC h sub (by decide) rfl 47 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876255430203521505409099771987059915811592937767292850104078738525766678464195411548854409066186100958217903625800669221014915316453629108279000243896320 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7077
theorem bind7row7078 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876254634157641174831080769679766318554184971874766470536435269440741973994402012508621278388129819767765257869933233262326076977219830889766247139901440 := by
  have t := extraC h sub (by decide) rfl 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876254634157641174831080769679766318554184971874766470536435269440741973994402012508621278388129819767765257869933233262326076977219830889766247139901440 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7078
theorem bind7row7079 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876242646643207961420912264346403912795570897257898637047215970278017012566924944608640016412694055958596004134517727060894158456993222422750670985625600 := by
  have t := extraC h sub (by decide) rfl 53 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643207961420912264346403912795570897257898637047215970278017012566924944608640016412694055958596004134517727060894158456993222422750670985625600 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7079
theorem bind7row7080 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876204286597021678508373047279644214368005858483921569881714212957297135998998327328699978091299611769254392181188107216312019192268075328300827291942912 := by
  have t := extraC h sub (by decide) rfl 54 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63] = 17876204286597021678508373047279644214368005858483921569881714212957297135998998327328699978091299611769254392181188107216312019192268075328300827291942912 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7080
theorem bind7row7081 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17876050846412276546858216179012605420657745703388013301219707183674417629727291858208939824805721835011887944367869627837983462133367486950501452517212160 := by
  have t := extraC h sub (by decide) rfl 55 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 57, 58, 59, 60, 61, 62, 63] = 17876050846412276546858216179012605420657745703388013301219707183674417629727291858208939824805721835011887944367869627837983462133367486950501452517212160 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7081
theorem bind7row7082 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17872982042717373913855078813671829546452542601469847927979566598016827504293162475813736759094166299864558988101500040271412320955355719394513957022597120 := by
  have t := extraC h sub (by decide) rfl 57 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63] = 17872982042717373913855078813671829546452542601469847927979566598016827504293162475813736759094166299864558988101500040271412320955355719394513957022597120 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7082
theorem bind7row7083 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17863161870893685488245039244581346748995892675331718733611116723912539102903948452149086948817188587393106328049117360058384669185718063215353971439828992 := by
  have t := extraC h sub (by decide) rfl 58 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 59, 60, 61, 62, 63] = 17863161870893685488245039244581346748995892675331718733611116723912539102903948452149086948817188587393106328049117360058384669185718063215353971439828992 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7083
theorem bind7row7084 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17823881183598931785804880968219415559169292970779201956137317227495385497347092357490487707709277737507295687839586639206274062107167438498714029108756480 := by
  have t := extraC h sub (by decide) rfl 59 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 60, 61, 62, 63] = 17823881183598931785804880968219415559169292970779201956137317227495385497347092357490487707709277737507295687839586639206274062107167438498714029108756480 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7084
theorem bind7row7085 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17666758434419916976044247862771690799862894152569134846242119241826771075119667978856090743277634337964053127001463755797831633792964939632154259784466432 := by
  have t := extraC h sub (by decide) rfl 60 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63] = 17666758434419916976044247862771690799862894152569134846242119241826771075119667978856090743277634337964053127001463755797831633792964939632154259784466432 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7085
theorem bind7row7086 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 17038267437703857737001715440980791762637298879728866406661327299152313386209970464318502885551060739791082883648972222164061920536154944165915182487306240 := by
  have t := extraC h sub (by decide) rfl 61 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 62, 63] = 17038267437703857737001715440980791762637298879728866406661327299152313386209970464318502885551060739791082883648972222164061920536154944165915182487306240 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7086
theorem bind7row7087 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 14524303450839620780831585753817195613734917788367792648338159528454482630571180406168151454644766347099201910239006087628983067508914962300958873298665472 := by
  have t := extraC h sub (by decide) rfl 62 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 63] = 14524303450839620780831585753817195613734917788367792648338159528454482630571180406168151454644766347099201910239006087628983067508914962300958873298665472 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7087
theorem bind7row7088 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 4468447503382672956151067005162811018125393422923497615045488445663159608016020173566745731019588776331678016599141549488667655399955034841133636544102400 := by
  have t := extraC h sub (by decide) rfl 63 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] = 4468447503382672956151067005162811018125393422923497615045488445663159608016020173566745731019588776331678016599141549488667655399955034841133636544102400 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind7row7088
theorem bind7row7089 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 82631996098781074868989413504096379978550585370535152410581099409300723904538918228148651304964410605948901503127920836608 := (dblC h 9 0 (by decide))
#print axioms bind7row7089
theorem bind7row7172 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 748292406432654059019989280065660529803877452611584 := (noThree h sub (by decide) rfl 9 10 19 (by decide))
#print axioms bind7row7172
theorem bind7row17051 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 526336 := (pairC h (fun _ hx => sub ((by decide : [0,12,48] ⊆ [0, 12, 48, 7]) hx)) 4 0 8 0 (by decide))
#print axioms bind7row17051
theorem bind7row17391 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740516130846925760104968530186516678219661568 := (holeC h 3 (by decide))
#print axioms bind7row17391
theorem bind7row17393 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 20065826040452474621738395244141115820123061381626027774872200705039430121231671199253900204181324836274045070973293124180938825219388657140996441320464512688478973499976073854880758200683311932920987385856 := (first (b:=false) (i:=1) (x:=3) (counters (p:=p) (d:=d) (w:=w)) (by decide))
#print axioms bind7row17393
theorem bind7row17413 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 21040583737845574933913203008311002944432999457415458676319078036415119266084764153634278218371891567270993604725927899067239724083073549984706259752581054374253648859499062270670388793620404610560982266687782912 := (stay (b:=false) (i:=2) (j:=1) (counters (p:=p) (d:=d) (w:=w)) (by decide))
#print axioms bind7row17413
theorem bind7row17416 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 84162214556426057020805081602872546931037077091293545100135211435329660557360146804300568130013917784287675781311481858592163845447776030303194287583676504210457315176734126042922161883698578219000953945358073856 := (inc (b:=false) (i:=2) (x:=5) (j:=2) (counters (p:=p) (d:=d) (w:=w)) (by decide) (by decide) (by decide))
#print axioms bind7row17416
theorem bind7row18042 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,7] ⊆ d) : Valid (model p d w) 43654031635809667726915363206024493430956148904759729031769174207747254899120213791393927939415654257781308345094896648103431257449608102158070842835818809185215728097749244453157846016218978532082935589440857565924451636834671175105616287406754932894654157859056143107781994836250352595673965477299408294262365632659521099904365354764134600792355324275137967662415355935166628023413088714752 := (capC h (counters (p:=p) (d:=d) (w:=w)) false)
#print axioms bind7row18042
theorem bind21row1 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 4 := (pinC h 0 0 (sub (by decide)) (by decide))
#print axioms bind21row1
theorem bind21row13 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 2722258935367507707706996859454145691816 := (upperC h 1 [2, 3, 65] (by decide))
#print axioms bind21row13
theorem bind21row50 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 463168356949264781694283940034751631413079938662562256157904123007964536898648 := (lowerC h c 1 [2, 3, 5, 9, 17, 33] (by decide))
#print axioms bind21row50
theorem bind21row56 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 13611294676837538538534984297270728458280 := (gluedC h [1, 2, 65, 66] (by decide))
#print axioms bind21row56
theorem bind21row239 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 60211886403404421620256912204517712083700392026133093300517943684114827412766720 := (endC h c 3 0 (by decide))
#print axioms bind21row239
theorem bind21row7049 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411973376417524461277936011496229794276248641116147746723237706582953228539211493393764704905770529240039624253689816164765532160 := by
  have t := extraC h sub (by decide) rfl 3 [6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411973376417524461277936011496229794276248641116147746723237706582953228539211493393764704905770529240039624253689816164765532160 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7049
theorem bind21row7050 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411973375782048905342485850760593435541132437667821711769170982722283152515536492663057692164881243081255704798760519937097203712 := by
  have t := extraC h sub (by decide) rfl 6 [3, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411973375782048905342485850760593435541132437667821711769170982722283152515536492663057692164881243081255704798760519937097203712 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7050
theorem bind21row7051 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411973373845361496777304408518654056538873531920542367147253348099288635110050776150426796192647228121152331221833140957536583680 := by
  have t := extraC h sub (by decide) rfl 7 [3, 6, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411973373845361496777304408518654056538873531920542367147253348099288635110050776150426796192647228121152331221833140957536583680 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7051
theorem bind21row7052 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411973335111613325473675563679866476493695416974955474708900655639398287000336445897808876747966928919084859683285561366324183040 := by
  have t := extraC h sub (by decide) rfl 9 [3, 6, 7, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411973335111613325473675563679866476493695416974955474708900655639398287000336445897808876747966928919084859683285561366324183040 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7052
theorem bind21row7053 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411973211163619177302063260195746220349125449149077418906172039767749173049250589089431534524989971472468950759933306674444500992 := by
  have t := extraC h sub (by decide) rfl 10 [3, 6, 7, 9, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411973211163619177302063260195746220349125449149077418906172039767749173049250589089431534524989971472468950759933306674444500992 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7053
theorem bind21row7054 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119411972715371642584615614046259265195770845577845565195695257576281152717244907161855922165633082141686005315066524287906925772800 := by
  have t := extraC h sub (by decide) rfl 11 [3, 6, 7, 9, 10, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119411972715371642584615614046259265195770845577845565195695257576281152717244907161855922165633082141686005315066524287906925772800 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7054
theorem bind21row7056 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119401142635434951941818984817767764307825336823924561376479717175068172127167082673077268090798448286174347228239918330227827146752 := by
  have t := extraC h sub (by decide) rfl 18 [3, 6, 7, 9, 10, 11, 15, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119401142635434951941818984817767764307825336823924561376479717175068172127167082673077268090798448286174347228239918330227827146752 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7056
theorem bind21row7057 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478119368650412456973642683300276547337545675691076947501025989438117482844533716235497807268390726915400493518424986464382120456355840 := by
  have t := extraC h sub (by decide) rfl 19 [3, 6, 7, 9, 10, 11, 15, 18, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478119368650412456973642683300276547337545675691076947501025989438117482844533716235497807268390726915400493518424986464382120456355840 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7057
theorem bind21row7058 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478116639303682306796515285798814031489525105448330874431584805997280315326683845072775127293584718153003303898951696332741101309919232 := by
  have t := extraC h sub (by decide) rfl 22 [3, 6, 7, 9, 10, 11, 15, 18, 19, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478116639303682306796515285798814031489525105448330874431584805997280315326683845072775127293584718153003303898951696332741101309919232 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7058
theorem bind21row7059 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595478075049258270494573621609586051885233973558892200237182957248803571096007066760688429527677493156059331843030787275279163666697551872 := by
  have t := extraC h sub (by decide) rfl 24 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595478075049258270494573621609586051885233973558892200237182957248803571096007066760688429527677493156059331843030787275279163666697551872 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7059
theorem bind21row7060 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595477941961112952695460361845705213017216208609912582197987349065783701594184292090658523608906000157359583168252661127907715875937976320 := by
  have t := extraC h sub (by decide) rfl 25 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595477941961112952695460361845705213017216208609912582197987349065783701594184292090658523608906000157359583168252661127907715875937976320 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7060
theorem bind21row7061 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595477409608531681499007322790181857545145148813994110041204916333704223586893193410538899933820028162560588469140156538421924712899674112 := by
  have t := extraC h sub (by decide) rfl 26 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595477409608531681499007322790181857545145148813994110041204916333704223586893193410538899933820028162560588469140156538421924712899674112 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7061
theorem bind21row7062 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595475280198206596713195166568088435656860909630320221414075185405386311557728798690060405233476140183364609672690138180478760060746465280 := by
  have t := extraC h sub (by decide) rfl 27 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595475280198206596713195166568088435656860909630320221414075185405386311557728798690060405233476140183364609672690138180478760060746465280 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7062
theorem bind21row7063 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255595296409730899474704974043912240997040984818201713576735177787426681701107919642169866850404589549930902390770888596113252929279876923392 := by
  have t := extraC h sub (by decide) rfl 30 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255595296409730899474704974043912240997040984818201713576735177787426681701107919642169866850404589549930902390770888596113252929279876923392 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7063
theorem bind21row7064 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255594751280687677769537062051056324993640219587181198088189966669777296221641834593727372207116554227256731818879683896479802778328655462400 := by
  have t := extraC h sub (by decide) rfl 31 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255594751280687677769537062051056324993640219587181198088189966669777296221641834593727372207116554227256731818879683896479802778328655462400 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7064
theorem bind21row7065 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255583848699823243666178822193938004925624914966770888317285744316789586632320133624877479341355847773773320381055589903810799759304226242560 := by
  have t := extraC h sub (by decide) rfl 33 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255583848699823243666178822193938004925624914966770888317285744316789586632320133624877479341355847773773320381055589903810799759304226242560 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7065
theorem bind21row7066 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255548960441057054535432454651159380707975940181457897050392232787228915946490690524557822170921587122626403780018489127269990098426052739072 := by
  have t := extraC h sub (by decide) rfl 34 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255548960441057054535432454651159380707975940181457897050392232787228915946490690524557822170921587122626403780018489127269990098426052739072 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7066
theorem bind21row7067 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643255409407405992298012446984480044883837380041040205931982818186668986233203172918123279193489184544518038737375870086021106751454913358725120 := by
  have t := extraC h sub (by decide) rfl 35 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643255409407405992298012446984480044883837380041040205931982818186668986233203172918123279193489184544518038737375870086021106751454913358725120 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7067
theorem bind21row7068 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643254851195265733271920505103795586896354996444475198071712522002196015502229901828518164678762236374099688071759276473596453796880862582669312 := by
  have t := extraC h sub (by decide) rfl 36 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643254851195265733271920505103795586896354996444475198071712522002196015502229901828518164678762236374099688071759276473596453796880862582669312 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7068
theorem bind21row7069 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643252618346704697167552737581057754946425462058215166630631337264304132578336817470097706619854443692426285409292902023897841978584659478446080 := by
  have t := extraC h sub (by decide) rfl 37 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643252618346704697167552737581057754946425462058215166630631337264304132578336817470097706619854443692426285409292902023897841978584659478446080 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7069
theorem bind21row7070 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643243686952460552750081667490106427146707324513175040866306598312736600882764480036415874384223272965732674759427404225103394705399847061553152 := by
  have t := extraC h sub (by decide) rfl 38 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643243686952460552750081667490106427146707324513175040866306598312736600882764480036415874384223272965732674759427404225103394705399847061553152 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7070
theorem bind21row7071 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643207961375483975080197387126301115947834774333014537809007642506466474100475130301688545441698590058958232159965413029925605612660597393981440 := by
  have t := extraC h sub (by decide) rfl 39 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643207961375483975080197387126301115947834774333014537809007642506466474100475130301688545441698590058958232159965413029925605612660597393981440 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7071
theorem bind21row7072 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646643065059067577664400660265671079871152344573612372525579811819281385966971317731362779229671599858431860461762117448249214449241703598723694592 := by
  have t := extraC h sub (by decide) rfl 40 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646643065059067577664400660265671079871152344573612372525579811819281385966971317731362779229671599858431860461762117448249214449241703598723694592 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7072
theorem bind21row7073 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646642493449835952421682511779850194891970383770729804476663028526381063938454688135607141966591204931923469380170725589126369823757875604042547200 := by
  have t := extraC h sub (by decide) rfl 41 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646642493449835952421682511779850194891970383770729804476663028526381063938454688135607141966591204931923469380170725589126369823757875604042547200 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7073
theorem bind21row7074 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646640207012909451450809917836566654975242540559199532280995895354779775824388169752584592914269625225889905053805158152634991321822563625317957632 := by
  have t := extraC h sub (by decide) rfl 42 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646640207012909451450809917836566654975242540559199532280995895354779775824388169752584592914269625225889905053805158152634991321822563625317957632 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7074
theorem bind21row7075 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646631061265203447567319542063432495308331167713078443498327362668374623368122096220494396704983306401755647748342888406669477314081315710419599360 := by
  have t := extraC h sub (by decide) rfl 43 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646631061265203447567319542063432495308331167713078443498327362668374623368122096220494396704983306401755647748342888406669477314081315710419599360 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7075
theorem bind21row7076 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242646448146311083369897512026600749301970103710790656667844956708940271574242800625578690472519256929919070501639097493487359197159256357412452433920 := by
  have t := extraC h sub (by decide) rfl 45 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242646448146311083369897512026600749301970103710790656667844956708940271574242800625578690472519256929919070501639097493487359197159256357412452433920 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7076
theorem bind21row7077 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242645862818457899121354127977120163083287775848638906985754170617010341817041771919524917915124932525174478034089512229745566300663816490858957504512 := by
  have t := extraC h sub (by decide) rfl 46 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242645862818457899121354127977120163083287775848638906985754170617010341817041771919524917915124932525174478034089512229745566300663816490858957504512 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7077
theorem bind21row7078 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876242643521507045162127180591779197818208558464400031908257391026249290622788237657095309827685547634906196108163891171174778394714682057024644977786880 := by
  have t := extraC h sub (by decide) rfl 47 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876242643521507045162127180591779197818208558464400031908257391026249290622788237657095309827685547634906196108163891171174778394714682057024644977786880 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7078
theorem bind21row7079 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876241847475626714584108178284485600560800592571873652340613921941224586152994838616862179149629266444453550352296455212485940055480883838511891873792000 := by
  have t := extraC h sub (by decide) rfl 51 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 54, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 54, 55, 57, 58, 59, 60, 61, 62, 63] = 17876241847475626714584108178284485600560800592571873652340613921941224586152994838616862179149629266444453550352296455212485940055480883838511891873792000 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7079
theorem bind21row7080 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876191499915007218261400455884363496374621479181028751685892865457779748157591153436940878852799058445942684663551329166471882270529128277046472025833472 := by
  have t := extraC h sub (by decide) rfl 54 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 55, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 55, 57, 58, 59, 60, 61, 62, 63] = 17876191499915007218261400455884363496374621479181028751685892865457779748157591153436940878852799058445942684663551329166471882270529128277046472025833472 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7080
theorem bind21row7081 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17876038059730262086611243587617324702664361324085120483023885836174900241885884684317180725567221281688576236850232849788143325211628539899247097251102720 := by
  have t := extraC h sub (by decide) rfl 55 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 57, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 57, 58, 59, 60, 61, 62, 63] = 17876038059730262086611243587617324702664361324085120483023885836174900241885884684317180725567221281688576236850232849788143325211628539899247097251102720 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7081
theorem bind21row7082 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17872969256035359453608106222276548828459158222166955109783745250517310116451755301921977659855665746541247280583863262221572184033616772343259601756487680 := by
  have t := extraC h sub (by decide) rfl 57 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 58, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 58, 59, 60, 61, 62, 63] = 17872969256035359453608106222276548828459158222166955109783745250517310116451755301921977659855665746541247280583863262221572184033616772343259601756487680 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7082
theorem bind21row7083 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17863149084211671027998066653186066031002508296028825915415295376413021715062541278257327849578688034069794620531480582008544532263979116164099616173719552 := by
  have t := extraC h sub (by decide) rfl 58 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 59, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 59, 60, 61, 62, 63] = 17863149084211671027998066653186066031002508296028825915415295376413021715062541278257327849578688034069794620531480582008544532263979116164099616173719552 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7083
theorem bind21row7084 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17823868396916917325557908376824134841175908591476309137941495879995868109505685183598728608470777184183983980321949861156433925185428491447459673842647040 := by
  have t := extraC h sub (by decide) rfl 59 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 60, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 60, 61, 62, 63] = 17823868396916917325557908376824134841175908591476309137941495879995868109505685183598728608470777184183983980321949861156433925185428491447459673842647040 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7084
theorem bind21row7085 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17666745647737902515797275271376410081869509773266242028046297894327253687278260804964331644039133784640741419483826977747991496871225992580899904518356992 := by
  have t := extraC h sub (by decide) rfl 60 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 61, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 61, 62, 63] = 17666745647737902515797275271376410081869509773266242028046297894327253687278260804964331644039133784640741419483826977747991496871225992580899904518356992 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7085
theorem bind21row7086 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 17038254651021843276754742849585511044643914500425973588465505951652795998368563290426743786312560186467771176131335444114221783614415997114660827221196800 := by
  have t := extraC h sub (by decide) rfl 61 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 62, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 62, 63] = 17038254651021843276754742849585511044643914500425973588465505951652795998368563290426743786312560186467771176131335444114221783614415997114660827221196800 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7086
theorem bind21row7087 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 14524290664157606320584613162421914895741533409064899830142338180954965242729773232276392355406265793775890202721369309579142930587176015249704518032556032 := by
  have t := extraC h sub (by decide) rfl 62 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 63] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 63] = 14524290664157606320584613162421914895741533409064899830142338180954965242729773232276392355406265793775890202721369309579142930587176015249704518032556032 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7087
theorem bind21row7088 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 4468434716700658495904094413767530300132009043620604796849667098163642220174612999674986631781088223008366309081504771438827518478216087789879281277992960 := by
  have t := extraC h sub (by decide) rfl 63 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62] (by decide +kernel)
  have e : lits (fun x => pos (D x)) [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62] = 4468434716700658495904094413767530300132009043620604796849667098163642220174612999674986631781088223008366309081504771438827518478216087789879281277992960 := by decide +kernel
  rw [e] at t
  exact t
#print axioms bind21row7088
theorem bind21row7089 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037090048 := (dblC h 3 0 (by decide))
#print axioms bind21row7089
theorem bind21row7450 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 12554251361259013760922974408280424572651391608475868987904 := (noThree h sub (by decide) rfl 3 22 31 (by decide))
#print axioms bind21row7450
theorem bind21row17049 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 22300745198530623141535718272648361506048000 := (pairC h (fun _ hx => sub ((by decide : [0,12,48] ⊆ [0, 12, 48, 21]) hx)) 4 0 7 0 (by decide))
#print axioms bind21row17049
theorem bind21row17391 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740516130846925760104968530186516678219661568 := (holeC h 3 (by decide))
#print axioms bind21row17391
theorem bind21row17393 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 20065826040452474621738395244141115820123061381626027774872200705039430121231671199253900204181324836274045070973293124180938825219388657140996441320464512688478973499976073854880758200683311932920987385856 := (first (b:=false) (i:=1) (x:=3) (counters (p:=p) (d:=d) (w:=w)) (by decide))
#print axioms bind21row17393
theorem bind21row17413 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 21040583737845574933913203008311002944432999457415458676319078036415119266084764153634278218371891567270993604725927899067239724083073549984706259752581054374253648859499062270670388793620404610560982266687782912 := (stay (b:=false) (i:=2) (j:=1) (counters (p:=p) (d:=d) (w:=w)) (by decide))
#print axioms bind21row17413
theorem bind21row17416 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 84162214556426057020805081602872546931037077091293545100135211435329660557360146804300568130013917784287675781311481858592163845447776030303194287583676504210457315176734126042922161883698578219000953945358073856 := (inc (b:=false) (i:=2) (x:=5) (j:=2) (counters (p:=p) (d:=d) (w:=w)) (by decide) (by decide) (by decide))
#print axioms bind21row17416
theorem bind21row18042 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 43654031635809667726915363206024493430956148904759729031769174207747254899120213791393927939415654257781308345094896648103431257449608102158070842835818809185215728097749244453157846016218978532082935589440857565924451636834671175105616287406754932894654157859056143107781994836250352595673965477299408294262365632659521099904365354764134600792355324275137967662415355935166628023413088714752 := (capC h (counters (p:=p) (d:=d) (w:=w)) false)
#print axioms bind21row18042
theorem bind21row29655 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 57845226988065494906738057188323396437936906123555644218220860061058926588260336835194847180843953049705372035122232639706553876730878944264911397422230109303391138830059432491856116187984939355756094366792862741330753809163392946494397884254301861071910807224712217868359921007900126511900518224253789263850927139058139220012412662752584437167881904157303760260115651826736433141504977863509901229962560747048751520317391226352532501558007793608498545899171735240465010366247614304190244358666485028225326373785134617747801398836775170859813299306342757934475214687537913769787216777429690218058141761395195709083093925135929104315469402679762366347251879056211444478834837018261128608863805561318735085532132229110063133482743325340684816117108680623516619514360698581255856126883501259354170883352828709529999057223413051596966046825206592354876722606764604784640 := (Wedge.Glued.chooseC (x:=74) _ _ (labels (p:=p) (w:=w) (d:=d)).1 (by decide) (by decide))
#print axioms bind21row29655
theorem bind21row29656 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 146686000267207514263393613504016432644317179543425053179770456252361998271076076553342273500630481931884826963887256160009312384686965085419319206814892544873751368027475987548004863353054994031570490166908821032920332172810435866573848458240807264406223435711175554439353191886676964082190421032437998055438173361586259263567869631392370279945768216549691077239931631430995569691077841758010429709617188359170444103918607295985948021714845682430960507740930787976292740867635577651682275941251721847154819039835824971047133592826735616003242453314058673915662161821387823825253464027420619349446150146587222269326488826144043222623303402063150386610353949951842524326131457750299661388254304060936371528945106944 := (Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=0) (j:=0) _ _ (labels (p:=p) (w:=w) (d:=d)).1 h.good (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))
#print axioms bind21row29656
theorem bind21row29692 {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : (p 0).1 = (p 51).1) (sub : [0,12,48,21] ⊆ d) : Valid (model p d w) 37059504486804678781297019305253668171658353452885040466410339368660047374427780227165569943115984193426584844627762921212390488695722611433015518033160653825015017205487722610799995230493994982585314781805341789461817798964868071729827797775639072065698279161637204671205790916243598178612114099637558430283912848529537647375364268253395258739256683694674152967269031653585750319999839317539024103404675060940233697814914673224962092035078140656782828088836511694857644292316548514247829233967069276308600469374711417482399128969879244141182966058504004383402119403418534459075201653678790104745054128460948706096219397883642155569542764783507310013625452693720448008958790497916335838542437392589764857001612048592797696 := (Wedge.Glued.differentC (x:=76) (y:=74) (z:=90) (i:=0) _ _ (labels (p:=p) (w:=w) (d:=d)).1 h.good (by decide) (by decide) (by decide))
#print axioms bind21row29692
