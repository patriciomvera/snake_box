import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
end Wedge
namespace Q7.Orbit001247
def adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1≠(p j).1
end Q7.Orbit001247
namespace Higher
open Q7.Orbit001247
structure Sheet (p : Path) (_ : Nat) (t d : List Nat) : Prop where
  holes : ((List.range 64).filter fun y => !t.contains y).length = 19
  seen : ∀ x, x ∈ t ↔ ∃ i, col p i=x
  ports : ∀ x, x ∈ d ↔ Double p x
theorem close {p : Path} (h : Good p) {i j} (e : col p i=col p j) :
    i=j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases b : (p i).1=(p j).1
  · exact .inl (h.1 (Prod.ext b (Fin.ext e)))
  exact .inr ((h.2 i j).mp (.inr ⟨b,Fin.ext e⟩))
namespace Slack
def side (b : Bool) := (List.range 64).filter (fun x => (x.testBit |> (List.range 6).countP) % 2 == b.toNat)
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
end Slack
end Higher
section
namespace Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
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
          unfold near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
end Higher.Glued
end
section
namespace Higher.Glued
open  Q7.Orbit001247
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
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
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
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
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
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
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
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
end Higher.Glued
end
section
namespace CertV
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertV

namespace CertV
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

abbrev columns := Higher.Slack.side
abbrev mult := Higher.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertV

open Q7.Orbit001247
namespace Q7.VReach
open  CertV
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Higher.Sheet p 7 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.ord.2 i j).mp
          unfold near at edge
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

end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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
end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z
end Q7.VReach
end
section
namespace Higher.Glued.VCount
open Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+20*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%20+1 ≤ miss w ((n-409)/20))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤20 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+20*x+j-409)%20+1=j by omega,show (408+20*x+j-409)/20=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤20) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤20) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 7 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 20)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+7 := s.holes
  omega
end Higher.Glued.VCount
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1708 then Higher.Glued.VCount.counter t (start p d) n else Higher.Glued.phase p (n-1708)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Higher.Glued.extend p (middle p d t) 1836
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1708) :
    total t p d n = Higher.Glued.VCount.counter t (start p d) n := by
  unfold total Higher.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos b]
theorem counters : Higher.Glued.VCount.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Higher.Glued.VCount.hole;omega)]
    exact (Higher.Glued.VCount.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Higher.Glued.VCount.threshold;omega)]
  exact (Higher.Glued.VCount.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Higher.Glued.inside x) : middle p d t x = Higher.Glued.assign p x := by
  unfold Higher.Glued.inside at b
  rw [middle,if_pos (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Higher.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Higher.Glued.Labels (total t p d) (Higher.Glued.ind 1836) p 3 ∧
    Higher.Glued.Labels (total t p d) (Higher.Glued.ind 2220) p 5 :=
  (Higher.Glued.extendLabels (n:=1836) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Higher.Glued.VCount.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Higher.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)
end Q7.VReach
end
section
namespace Higher.Glued
open Q7.Orbit001247
open Q7.VReach (middle basePhysical)
variable {p : Path}
theorem phaseV (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.VReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1708+x,1708+z]) := by
  let f := Q7.VReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.VReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1708+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.VReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1708+x) (by simp) (negOk h)
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+x) (by simp) (posOk h)
          · exact anyOk (x:=1708+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem mustExit (S : Nat → Prop)
    (a : ∃ i, S (idAt p i)) (b : ∃ i, ¬ S (idAt p i)) :
    ∃ i j, S (idAt p i) ∧ ¬ S (idAt p j) ∧ near (idAt p i) (idAt p j) := by
  apply Classical.byContradiction
  intro no
  have same (i j : Fin 52) (e : i.val + 1 = j.val) : S (idAt p i) ↔ S (idAt p j) := by
    constructor
    · intro mem
      exact Classical.byContradiction fun n => no ⟨i,j,mem,n,(edge h _ _).mpr (.inl e)⟩
    · intro mem
      exact Classical.byContradiction fun n => no ⟨j,i,mem,n,(edge h _ _).mpr (.inr e)⟩
  have flat (n : Nat) (l : n < 52) : S (idAt p 0) ↔ S (idAt p ⟨n,l⟩) := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (ih (by omega)).trans (same ⟨n,by omega⟩ _ rfl)
  obtain ⟨i,si⟩ := a
  obtain ⟨j,sj⟩ := b
  exact sj ((flat j.val j.isLt).mp ((flat i.val i.isLt).mpr si))
include h in
theorem leavePort (x : Nat) (a : x ∈ d) (ys : List Nat)
    (cover : ∀ v : Fin 128, project (v.val+1) ≠ x →
      (near (slot x 0) (v.val+1) ∨ near (slot x 1) (v.val+1)) → v.val+1 ∈ ys) :
    Valid (total t p d) (lits pos ys) := by
  have z : ∃ i, project (idAt p i) = x := by
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports x).mp a
    exact ⟨i,(proj p i).trans e⟩
  have out : ∃ i, project (idAt p i) ≠ x := by
    by_cases eq : x = 0
    · obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 48).mp (h.sub (by decide))
      exact ⟨i,by rw [proj,e,eq]; decide⟩
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 0).mp (h.sub (by decide))
    exact ⟨i,by rw [proj,e];exact Ne.symm eq⟩
  obtain ⟨i,j,u,v,b⟩ := mustExit h (fun y => project y = x) z out
  have l := bounds p j
  unfold inside at l
  have e : idAt p i = slot x (sheet (idAt p i)) := by rw [←u,inv (bounds _ _)]
  rw [e] at b
  have w := layer_lt p i
  rw [←side] at w
  have mem : idAt p j ∈ ys := by
    have q := cover ⟨idAt p j - 1,by omega⟩
    simp only [Nat.sub_add_cancel l.1] at q
    apply q v
    rcases (show sheet (idAt p i) = 0 ∨ sheet (idAt p i) = 1 by omega) with c|c
    · exact .inl (by rw [←c];exact b)
    exact .inr (by rw [←c];exact b)
  apply anyOk (g:=pos) mem
  apply posOk
  rw [beforeF (by omega)]
  exact (hit (bounds _ _)).mpr ⟨j,rfl⟩
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV Higher
variable {p : Path}
set_option maxHeartbeats 5000000 in
def N0 : List Nat := [1,2,4,8,16,32]
set_option maxHeartbeats 5000000 in
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
set_option maxHeartbeats 5000000 in
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t r : List Nat} {ps : List (Nat × Nat)}
set_option maxHeartbeats 3000000 in
def Fit (r : List Nat) (ps : List (Nat × Nat)) (d : List Nat) :=
  ∃ a ∈ ps, ∀ x, x ∈ d ↔ x ∈ r ++ [a.1,a.2]
set_option maxHeartbeats 3000000 in
theorem pc (fit : Fit r ps d) (xs ys : List Nat)
    (ok : ∀ a ∈ ps, (∃ x ∈ xs, x<64 ∧ x ∉ r++[a.1,a.2]) ∨
      (∃ y ∈ ys, y<64 ∧ y ∈ r++[a.1,a.2])) :
    Valid (total t p d) (lits (fun x => neg (D x)) xs ||| lits (fun x => pos (D x)) ys) := by
  obtain ⟨a,b,e⟩ := fit
  rcases ok a b with ⟨x,u,l,v⟩|⟨x,u,l,v⟩
  · apply left;apply anyOk (g:=fun x => neg (D x)) u
    exact negOk (fun h => v ((e x).mp ((delta x l).mp h)))
  apply right;apply anyOk (g:=fun x => pos (D x)) u
  exact posOk ((delta x l).mpr ((e x).mpr v))
variable (h : Physical d t p)
include h in
set_option maxHeartbeats 3000000 in
theorem bothC (x : Nat) (b : x<64) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| pos (D x)) := by
  by_cases a : x ∈ d
  · exact right (posOk ((delta x b).mpr a))
  exact left (absent h x b a)
include h in
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.VCount.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))
end Q7.VReach
end
namespace Wedge
theorem color27 {z : Fin 52 → Bool × Fin 64} {t d : List Nat}
    (h : Q7.VReach.Physical d t z) :
    (∀ b, (emptyCols t).countP (shade b) ≤ 10) ∧
    (emptyCols t).countP (shade (odd6 (z 0).2.val)) ≤ 9 := by
  obtain ⟨inj,adj⟩ := h.ord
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
  obtain ⟨w,v,sh⟩ := projection p g
  have he : emptyCols w = emptyCols t := by
    have eq : ∀ x, w.contains x = t.contains x := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,sh.seen,h.sh.seen,p,back27]
    unfold emptyCols
    simp only [eq]
  have hz : (emptyCols t).length = 19 := h.sh.holes
  have cap := sh.capacity
  rw [he,hz] at cap
  have ar := sh.area
  have b := sh.split odd6
  rw [he,show cube.countP odd6 = 32 by decide] at b
  have bal := sh.balance
  change 2*w.countP odd6+1 = w.length + bit (col (restore27 z) 0) + bit (col (restore27 z) 51) at bal
  rw [back27,back27] at bal
  constructor
  · intro c
    have le := (cap.2 c).2
    unfold Wedge.cap at le
    omega
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  have := comp (emptyCols t)
  unfold bit at bal
  cases hx : odd6 (z 0).2.val
  · simp [hx] at bal
    split at bal <;> omega
  rw [show shade true = odd6 by funext i;simp [shade]]
  simp [hx] at bal
  split at bal <;> omega
end Wedge
namespace Q7.VReach
open CertV Q7.Orbit001247
open Wedge (cube shade emptyCols odd6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def bank (b : Bool) := cube.filter (shade b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem banks (b) : (bank b).length = 32 := by cases b <;> decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def holes (t : List Nat) (b : Bool) (i : Nat) :=
  ((bank b).take i).countP fun x => !t.contains x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def idx (b : Bool) (i j : Nat) := 2860 + b.toNat*352 + i*11 + j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
noncomputable def plus (t : List Nat) (p : Path) (d : List Nat) (n : Nat) :=
  if n ≤ 2860 then total t p d n else
  decide ((n-2861)%11+1 ≤ holes t (decide (3212 < n)) ((n-2861)%352/11+1))
variable {t d : List Nat} {p : Path}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem carry {m} (h : Valid (total t p d) m) (bound : m < 2^5722) :
    Valid (plus t p d) m := by
  obtain ⟨k,u,v⟩ := h
  have le : k < 5722 := by
    apply Classical.byContradiction;intro z
    have l := Nat.pow_le_pow_right (by decide : 0<2) (show 5722 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound l)] at u
    contradiction
  exact ⟨k,u,by rw [plus,if_pos (by omega)]; exact v⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem val (b : Bool) (i j : Nat) (l : i<32) (a : 1 ≤ j) (e : j ≤ 11) :
    plus t p d (idx b i j) = true ↔ j ≤ holes t b (i+1) := by
  unfold plus
  rw [if_neg (by unfold idx;omega),decide_eq_true_eq]
  have z : decide (3212 < idx b i j) = b := by cases b <;> simp [idx] <;> omega
  rw [z]
  cases b <;> simp only [idx,Bool.toNat_false,Bool.toNat_true]
  · rw [show (2860+0*352+i*11+j-2861)%11+1=j by omega,
        show (2860+0*352+i*11+j-2861)%352/11=i by omega]
  rw [show (2860+1*352+i*11+j-2861)%11+1=j by omega,
      show (2860+1*352+i*11+j-2861)%352/11=i by omega]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem step (b : Bool) (i x : Nat) (l : i<32)
    (hx : (bank b)[i]? = some x) :
    holes t b (i+1) = holes t b i + if x ∈ t then 0 else 1 := by
  have lt : i < (bank b).length := by rw [banks];exact l
  have e : (bank b)[i]=x := by rw [List.getElem?_eq_getElem lt] at hx; exact Option.some.inj hx
  unfold holes
  rw [List.take_succ_eq_append_getElem lt,e,List.countP_append]
  by_cases m : x ∈ t <;> simp [m]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem monoC (b : Bool) (i j : Nat) (ok : 0 < i ∧ i<32 ∧ 1≤j ∧ j≤11) :
    Valid (plus t p d) (neg (idx b (i-1) j) ||| pos (idx b i j)) := by
  obtain ⟨a,l,r,s⟩ := ok
  by_cases m : plus t p d (idx b (i-1) j)
  · apply right;apply posOk
    rw [val b _ _ (by omega) r s,Nat.sub_add_cancel a] at m
    rw [val b _ _ l r s]
    have e : i < (bank b).length := by rw [banks];exact l
    have := step (t:=t) b i _ l (List.getElem?_eq_getElem e)
    omega
  exact left (negOk m)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def inc (b : Bool) (i x j : Nat) :=
  neg (Higher.Glued.VCount.hole x) ||| ((if j=1 then 0 else neg (idx b (i-1) (j-1))) ||| pos (idx b i j))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem incC (b : Bool) (i x j : Nat)
    (ok : i<32 ∧ x<64 ∧ (bank b)[i]?=some x ∧ 1≤j ∧ j≤11 ∧ (j=1 ∨ i>0)) :
    Valid (plus t p d) (inc b i x j) := by
  obtain ⟨l,c,k,u,r,o⟩ := ok
  unfold inc
  by_cases a : plus t p d (Higher.Glued.VCount.hole x)
  · apply right
    rw [plus,if_pos (by unfold Higher.Glued.VCount.hole;omega),counters.empty _ c] at a
    by_cases g : j=1
    · apply right;apply posOk;rw [val b _ _ l u r,step b i x l k,if_neg a]; omega
    rw [if_neg g]
    by_cases t1 : plus t p d (idx b (i-1) (j-1))
    · apply right;apply posOk
      rw [val b _ _ (by omega) (by omega) (by omega),Nat.sub_add_cancel (by omega)] at t1
      rw [val b _ _ l u r,step b i x l k,if_neg a];omega
    exact left (negOk t1)
  exact left (negOk a)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem allH (b : Bool) : holes t b 32 = (emptyCols t).countP (shade b) := by
  unfold holes
  rw [List.take_of_length_le (by rw [banks])]
  simp only [bank,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
variable (h : Physical d t p)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem limitC (b : Bool) : Valid (plus t p d) (neg (idx b 31 11)) := by
  apply negOk;rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
  exact Nat.not_le.mpr (Nat.lt_succ_of_le ((Wedge.color27 h).1 b))
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem endC (x : Nat) (b : Bool) (ok : x<64 ∧ odd6 x = b) :
    Valid (plus t p d) (neg (endpoint x 0) ||| neg (idx b 31 10)) := by
  by_cases a : plus t p d (endpoint x 0)
  · apply right;apply negOk
    rw [plus,if_pos (by unfold endpoint;omega),beforeF (by unfold endpoint;omega),
      atEnd ok.1 (by decide)] at a
    change col p 0 = x at a
    rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
    have bound := (Wedge.color27 h).2
    have okOdd : Wedge.odd6 (p 0).2.val = b := (congrArg Wedge.odd6 a).trans ok.2
    rw [okOdd] at bound
    omega
  exact left (negOk a)
end Q7.VReach
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm


namespace Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 437737251523)) (leaf 4555201)) (.fork (.fork (leaf 4424185) (leaf 4522453)) (leaf 4456953))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 43433863553039)) (leaf 137997233119347)) (.fork (.fork (leaf 140204578660475) (leaf 140202699514015)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 440556167885)) (leaf 138004481663099)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 136904835915945)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 43891023967)) (leaf 4391289)) (.fork (.fork (leaf 4473255) (leaf 871577492225609516479219892256)) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 767577834835439091427274178582)) (leaf 455456154355)) (.fork (.fork (leaf 35738356211743) (leaf 4342039)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4227425) (leaf 42280214599)) (leaf 443509318355)) (.fork (.fork (leaf 58022805) (leaf 52480950366)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 116008879808643)) (leaf 141304358985975)) (.fork (.fork (leaf 4276505) (leaf 48934106112023)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 65427989127267)) (leaf 931005867666333555936184696888)) (.fork (leaf 85214097530891) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 732911281978507899821858521096)) (leaf 85214231748619)) (.fork (.fork (leaf 40132468775) (leaf 123709622460617)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 601) (leaf 46977351692)) (leaf 134702322458677)) (.fork (.fork (leaf 112707257344069) (leaf 464584073995)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 683387635040034771392100712452)) (leaf 122606352326811)) (.fork (.fork (leaf 53205321) (leaf 56875785)) (leaf 4309293))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 1109252612881106658073752371264)) (leaf 67627683438675)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 49259331630)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 5014111)) (leaf 4391241)) (.fork (.fork (leaf 4424177) (leaf 51550335)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1188499817268455151218130681952)) (leaf 4530727)) (.fork (.fork (leaf 4588017) (leaf 87421711769627)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4292961)) (leaf 57645927)) (.fork (.fork (leaf 34636696870935) (leaf 86322064891931)) (leaf 4325657))) (.fork (.fork (.fork (leaf 53926305) (leaf 66526963769429)) (leaf 134705544077493)) (.fork (leaf 88521223397517) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 1129071441200555326253214793800)) (leaf 91818818592899)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 970595771292620742025836265480)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4391291) (leaf 132504104607917)) (leaf 70926889607285)) (.fork (.fork (leaf 14844279480323) (leaf 4588033)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 38521659407)) (leaf 4522421)) (.fork (.fork (leaf 4473317) (leaf 577)) (leaf 54680061))) (.fork (.fork (.fork (leaf 58384681) (leaf 78624276406403)) (leaf 51944013910)) (.fork (.fork (leaf 4391271) (leaf 138003542139035)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141304224751857)) (leaf 68727329169461)) (.fork (.fork (leaf 4440533) (leaf 53221707)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4506029) (leaf 70926620958809)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 25840603750407) (leaf 57432909)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4538781)) (leaf 4505993)) (.fork (.fork (leaf 55528894341157) (leaf 121510330736797)) (leaf 56351433))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 139103322218709)) (leaf 101717107974313)) (.fork (leaf 4211023) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 886434585716887172541300916262)) (leaf 141302345244833)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 447939044063)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 467537224469) (leaf 72019286777859)) (leaf 66526426865737)) (.fork (.fork (leaf 56187573) (leaf 137997098901595)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4506027)) (leaf 5014110)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1247920940039705221737177874552)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 26)) (leaf 461765157637)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 4555257)) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260121)) (leaf 4424161)) (.fork (.fork (leaf 130307497500845) (leaf 445120127705)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 48934106603545)) (leaf 45631544647683)) (.fork (.fork (leaf 464449839883) (leaf 732911281978543932467369508872)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4571565)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 137997233119323) (leaf 123710025113807)) (leaf 4522419))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 443375084243)) (leaf 30238650343447)) (.fork (leaf 935920755438411884356153589818) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4571551)) (leaf 101716973494325)) (.fork (.fork (leaf 4571561) (leaf 118209782145159)) (leaf 1054795642494563965795006758954))) (.fork (.fork (.fork (leaf 4440491) (leaf 53614971)) (leaf 98)) (.fork (.fork (leaf 411561599739) (leaf 48748329)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 827006209981051255601953849358)) (leaf 56631493189671)) (.fork (.fork (leaf 4292909) (leaf 85221748859011)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54696447) (leaf 57809787)) (leaf 4522491)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 53975463)) (leaf 52346716252))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 48191205)) (leaf 123710025162959)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 454113813233)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 67627683438643)) (leaf 4555181)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 112713163448397)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123709890863261)) (leaf 457066963705)) (.fork (.fork (leaf 4522423) (leaf 117110136348821)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 55237185)) (leaf 85214231765019)) (.fork (leaf 655) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(monoC false 10 5 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC false 7 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4243757)) (leaf 665)) (.fork (.fork (leaf 112706183635021) (leaf 14844950634499)) (leaf 4424093))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4309289)) (leaf 35736342749201)) (.fork (.fork (leaf 66526426865689) (leaf 125909316690019)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506252353681)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622509781) (leaf 990414902064898750246649167888)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 42145980485) (leaf 451026428647)) (leaf 752720740753933180650568089616)) (.fork (.fork (leaf 76425118900227) (leaf 95115071037483)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1242968575345848894931856703606)) (leaf 4309265)) (.fork (.fork (leaf 4325683) (leaf 461630923525)) (leaf 48568083))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 53331750363153)) (leaf 136904298930377)) (.fork (.fork (leaf 4432411) (leaf 1105924)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1143923699357457876775989264462)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 48051224604) (leaf 46173003905)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 56154801)) (leaf 4596271)) (.fork (leaf 48856629288) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4342033)) (leaf 37934560485379)) (.fork (.fork (leaf 55531042021381) (leaf 67626072694811)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4309323)) (leaf 44535388905541)) (.fork (.fork (leaf 53008689) (leaf 4506057)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1134023806189564056888371396682)) (leaf 139103053652125)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 34636696870927)) (leaf 49682331))) (.fork (.fork (.fork (leaf 4325757) (leaf 51132727140421)) (leaf 4210999)) (.fork (.fork (leaf 437334549187) (leaf 112705378295877)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 120406925860891)) (leaf 123709622493385)) (.fork (.fork (leaf 17043571204103) (leaf 105014032031887)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4227401)) (leaf 35737953542169)) (.fork (.fork (leaf 128106594902153) (leaf 51129505521691)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 141304358969585)) (leaf 66528440279095)) (.fork (.fork (leaf 57662313) (leaf 88521357615247)) (leaf 4506063))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 112705378295821)) (leaf 53942691)) (.fork (leaf 101716972740661) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 24740957921293)) (leaf 66527500755017)) (.fork (.fork (leaf 136905372803241) (leaf 72019286745091)) (leaf 56138415))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4391293)) (leaf 4260193)) (.fork (.fork (leaf 113809185431687) (leaf 141304224768237)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124808731320451)) (leaf 49305453)) (.fork (.fork (leaf 44535388905489) (leaf 4342101)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4325659) (leaf 119311441764563)) (leaf 4358463)) (.fork (leaf 53332287348809) (leaf 405521064685))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55810695)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 7194383321030331514884) (leaf 140204578889967)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4292893) (leaf 85214097530899)) (leaf 4588001)) (.fork (.fork (leaf 448207512287) (leaf 53332287348761)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 118210990497927)) (leaf 129208120270947)) (.fork (.fork (leaf 58384725) (leaf 4555261)) (leaf 4538755))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 57990033)) (leaf 990414901474535384244131266576)) (.fork (leaf 130) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 64328208916533)) (leaf 4473315)) (.fork (.fork (leaf 58384741) (leaf 127007486189767)) (leaf 58384743))) (.fork (.fork (.fork (leaf 58384713) (leaf 42951385169)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4522451) (leaf 4440525)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4538829)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 58384665) (leaf 4571575)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4227393) (leaf 441898509007)) (leaf 58384685)) (.fork (.fork (leaf 130303739076653) (leaf 33538661785629)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53328528777233)) (leaf 635)) (.fork (.fork (leaf 44535523156041) (leaf 43435608825863)) (leaf 4456865))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4440541)) (leaf 4538785)) (.fork (.fork (leaf 4489725) (leaf 633)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 134702322327605)) (leaf 54494462076)) (.fork (.fork (leaf 4473239) (leaf 65427854876743)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 54352341) (leaf 4588003)) (leaf 66526426882133)) (.fork (leaf 132506789388457) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4260217)) (leaf 136905372803273)) (.fork (.fork (leaf 138003407790235) (leaf 4211019)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 127008962797667)) (leaf 139103322218701)) (.fork (.fork (leaf 57105189) (leaf 47380054034)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 133606166782051)) (leaf 141304358772929)) (.fork (.fork (leaf 21441483431939) (leaf 46734412161093)) (leaf 4325655))) (.fork (.fork (.fork (leaf 55450203) (leaf 133605898084451)) (leaf 122608365592731)) (.fork (.fork (leaf 141303956250817) (leaf 4407779)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 54319569)) (leaf 86322065793051)) (.fork (.fork (leaf 67626206978075) (leaf 16084304263614980227)) (leaf 53582199))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 123709085573325)) (leaf 106114751766673)) (.fork (.fork (leaf 132503030833297) (leaf 4260113)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 34638307647519)) (leaf 68725718556749)) (.fork (.fork (leaf 464852542219) (leaf 106115557138605)) (leaf 55827081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 419347178255)) (leaf 103915996995637)) (.fork (leaf 30238247673863) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 139104127590573)) (leaf 4342047)) (.fork (.fork (leaf 4571585) (leaf 4489713)) (leaf 4555235))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 4342045)) (leaf 124808194449539)) (.fork (.fork (leaf 53332689936415) (leaf 4465183)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4505987)) (leaf 615)) (.fork (.fork (leaf 42334217707533) (leaf 4563499)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4489723) (leaf 708149458509379421723259224078)) (leaf 454248047345)) (.fork (.fork (leaf 95117218521101) (leaf 52631811)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4587991)) (leaf 57449295)) (.fork (.fork (leaf 66527500754985) (leaf 130306155323469)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 4538837) (leaf 136904298930391)) (leaf 53332690018385)) (.fork (.fork (leaf 31339638497305) (leaf 141303419248833)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342021)) (leaf 29140078370853)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 35736342732825)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 35736342749209)) (leaf 653)) (.fork (leaf 99517816021045) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440469)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 123709085556937)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4555259)) (leaf 70926620958785)) (.fork (.fork (leaf 45636067449) (leaf 4571559)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140204578791547)) (leaf 4407759)) (.fork (.fork (leaf 444985893593) (leaf 58384737)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 841863304062557166928214507588)) (leaf 124802288115811)) (.fork (leaf 931005867408065628105368862776) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54628696190)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 56548065) (leaf 58219437)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 70927023743041)) (leaf 46843117578)) (.fork (.fork (leaf 4325697) (leaf 931005867666333557036501762104)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 945862961526514563876414799934)) (leaf 46732801122309)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4268551)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 48453926946) (leaf 140204444672215)) (leaf 48588161060)) (.fork (leaf 4424105) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4276531)) (leaf 4276533)) (.fork (.fork (leaf 139105067229307) (leaf 66524279136309)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 4555249)) (leaf 4227413)) (.fork (.fork (leaf 61029808365639) (leaf 57629541)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123708011454621)) (leaf 55401045)) (.fork (.fork (leaf 4276503) (leaf 827006209981051255601953849414)) (leaf 4522465))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 762606125262424593148619816980)) (leaf 4358525)) (.fork (.fork (leaf 413172409089) (leaf 473711993635)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 57252663)) (leaf 437603017411)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 625)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1025081454921766890906921844766)) (leaf 4587989)) (.fork (.fork (leaf 53823291506) (leaf 4292941)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53328528793617)) (leaf 645)) (.fork (.fork (leaf 4571529) (leaf 4440501)) (leaf 4243739))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 40266702889)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 9 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4260119)) (leaf 56628003266567)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 46574649350)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4506095) (leaf 137997233135739)) (leaf 57088803)) (.fork (.fork (leaf 35737416622125) (leaf 737863646672391243276268879882)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 58384719)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4358443)) (leaf 4506085))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4473337)) (leaf 4342043)) (.fork (.fork (leaf 4260169) (leaf 50042823)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 476665144109)) (leaf 80814775779332)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 140200686117047)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 127004935774343)) (leaf 4325661)) (.fork (.fork (leaf 4456905) (leaf 4407695)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 475188568873)) (leaf 52229017165851)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 113810124972175)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 45099130993)) (leaf 4571547)) (.fork (leaf 123709085196433) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4456929)) (leaf 4432411)) (.fork (.fork (leaf 4538769) (leaf 107212249784323)) (leaf 4358453))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 29139004497941)) (leaf 98416693764227)) (.fork (.fork (leaf 112713566101581) (leaf 140203907735783)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140203907735759)) (leaf 35736342732817)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 112706183602251)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4276583) (leaf 466060649233)) (leaf 436126442177)) (.fork (.fork (leaf 68727597867061) (leaf 47832447000599)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 56335047)) (leaf 51129237069845)) (.fork (.fork (leaf 140202833862871) (leaf 851768033450251791294591041560)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 673482904471784551806394269704)) (leaf 114912455172233)) (.fork (.fork (leaf 123709890896077) (leaf 4309321)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 85218258280459)) (leaf 138005018599603)) (.fork (.fork (leaf 575) (leaf 141304358904033)) (leaf 4342019))) (.fork (.fork (.fork (leaf 43756789853) (leaf 57072417)) (leaf 400957104865)) (.fork (leaf 4210975) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 69825364353055)) (leaf 131407143526567)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358445)) (leaf 671))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 56629748359175)) (leaf 69823350956063)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 1158785629363652716749034913876)) (leaf 51370089)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 50467438656)) (leaf 99517413531813)) (.fork (.fork (leaf 141304358985951) (leaf 97318389293101)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 688339999733990172990103502854)) (leaf 445254361817)) (.fork (leaf 747768376060085868192602570766) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473271)) (leaf 72019286728707)) (.fork (.fork (leaf 4489697) (leaf 4342041)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4243787) (leaf 132506789388489)) (leaf 4276521)) (.fork (.fork (leaf 123709085556881) (leaf 85218258296859)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 48934106505287)) (leaf 4210987)) (.fork (.fork (leaf 4555179) (leaf 643)) (leaf 4489627))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4489645)) (leaf 95111044505643)) (.fork (leaf 140204713140347) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC false 24 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 70925010083873)) (leaf 55530505150469)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 50616333)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1084492905179650891422031331382)) (leaf 48934106603603)) (.fork (.fork (leaf 95115071037453) (leaf 53762445)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 29140078338053)) (leaf 4227373)) (.fork (.fork (leaf 4276601) (leaf 457335431929)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 46708883464) (leaf 95118293082253)) (leaf 4407719)) (.fork (.fork (leaf 58384693) (leaf 657)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53188935)) (leaf 4391263)) (.fork (.fork (leaf 131406606491791) (leaf 4260199)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 673) (leaf 4260151)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4235779) (leaf 135805726941411)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 452637237995)) (leaf 50796579)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 125908377215173)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 50064736314)) (leaf 58383297)) (.fork (leaf 16079734143533146123) (leaf 747768376060085868192602603534))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 132506252353743)) (leaf 48933703852101)) (.fork (.fork (leaf 4325685) (leaf 61029808201775)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4292929)) (leaf 53332690001951)) (.fork (.fork (leaf 4571549) (leaf 29139004465157)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 47782756376)) (leaf 66526426767385)) (.fork (.fork (leaf 53330676293661) (leaf 1109271653573455062323789299776)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4588005) (leaf 881482221023039860632889884708)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4210951) (leaf 55531042086981)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 113810124955783)) (leaf 132507057627309)) (.fork (.fork (leaf 57465681) (leaf 4292891)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 985452865374135659451705769998)) (leaf 123705863954577)) (.fork (.fork (leaf 57613155) (leaf 56515293)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 679)) (leaf 4407731)) (.fork (.fork (leaf 4440475) (leaf 812149115899509319876720754696)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1163730740281207899548793618518)) (leaf 1030033819615609697566438064160)) (.fork (leaf 56908557) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 817101480593356630685620125706)) (leaf 6425)) (.fork (.fork (leaf 4292987) (leaf 438945358537)) (leaf 4596271))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4407683)) (leaf 688339999733990172990170652690)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 99509896421429)) (leaf 4571563)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 99513654517813)) (leaf 69825364418591)) (.fork (.fork (leaf 453979579121) (leaf 141303956119769)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 52451565)) (leaf 47833655336967)) (.fork (.fork (leaf 52212482138) (leaf 109410601984131)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 26941055115281)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 69827243728991) (leaf 53328528744465)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4424189) (leaf 141303956250849)) (leaf 43432789811215)) (.fork (.fork (leaf 641) (leaf 4276569)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 467671458581)) (leaf 53778831)) (.fork (.fork (leaf 4587981) (leaf 53025075)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4374809) (leaf 52642485)) (leaf 53332287299617)) (.fork (leaf 473577759523) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4440549)) (leaf 473846227747)) (.fork (.fork (leaf 66526426882073) (leaf 4227369)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4276485) (leaf 95118829920301)) (leaf 123710025179351)) (.fork (.fork (leaf 4325729) (leaf 836910939368709853920291733522)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4243797)) (leaf 54303183)) (.fork (.fork (leaf 70927023349823) (leaf 1049843277800703140339202981928)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 57285435) (leaf 4407723)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 132505178595533) (leaf 4473257)) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66527500509225)) (leaf 54532587)) (.fork (.fork (leaf 120407060602907) (leaf 53331750395921)) (leaf 4358451))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 140204578824415)) (leaf 4407743)) (.fork (.fork (leaf 29138736029701) (leaf 123709085573321)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 4465183)) (leaf 464718308107)) (.fork (.fork (leaf 4243795) (leaf 58039191)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 49125207)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4497955) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 470624609051)) (leaf 593)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55630449)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 1138976170883411369896697168012)) (leaf 4489643)) (.fork (.fork (leaf 117111747322053) (leaf 138005287166179)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 139104933028021)) (leaf 51138609226)) (.fork (.fork (leaf 4243837) (leaf 30239724216359)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4260137) (leaf 39058595863)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 70927023825015) (leaf 1030033818471898054197563752480)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 87421577519247)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 4424109) (leaf 42334217674757)) (leaf 4440493))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332555735117)) (leaf 4440573)) (.fork (.fork (leaf 127007083520135) (leaf 66528305913909)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 432904823479)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 647) (leaf 23641312026627)) (leaf 4260225))) (.fork (.fork (.fork (leaf 476933612333) (leaf 134702859460661)) (leaf 136905372803301)) (.fork (leaf 112711552868493) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4227453)) (leaf 35738356211759)) (.fork (.fork (leaf 4407791) (leaf 127008827564131)) (leaf 4227333))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 132506252353741)) (leaf 4522397)) (.fork (.fork (leaf 141304358969569) (leaf 54843921)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4211027)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4210971) (leaf 55040553)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 435992208065) (leaf 95110776053797)) (leaf 123709622509769)) (.fork (.fork (leaf 18143888236565) (leaf 140204577906811)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 125906229502117)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 107211712913411) (leaf 673482905652448238364382052364)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4506097) (leaf 4456951)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4374813) (leaf 1188490447982663666200514658400)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571553)) (leaf 4497955)) (.fork (.fork (leaf 127008828317795) (leaf 141302345474265)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4571523) (leaf 1089462195056333739222426124344)) (leaf 52231030431771)) (.fork (leaf 46734143692805) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 792339658304644129070137147424)) (leaf 48934106505241)) (.fork (.fork (leaf 4506083) (leaf 4374835)) (leaf 599))) (.fork (.fork (.fork (leaf 452503003883) (leaf 56695539)) (leaf 134705812644067)) (.fork (.fork (leaf 53330676293663) (leaf 47055545)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 387130991293)) (leaf 434515632827)) (.fork (.fork (leaf 623) (leaf 47437449)) (leaf 58384669))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 88521223397525)) (leaf 110512261111943)) (.fork (.fork (leaf 121509793800269) (leaf 56924943)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 812149115899473287231209766920)) (leaf 80823433846787)) (.fork (.fork (leaf 31339772813353) (leaf 21442020302851)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 455724622579) (leaf 138004750229731)) (leaf 140202833862815)) (.fork (.fork (leaf 439213826761) (leaf 1129071441495734758279226654792)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 26941189365801)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 68725718556701) (leaf 53332287234073)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4440477)) (leaf 56628003282983)) (.fork (leaf 83022322917507) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC false 2 5 2 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC false 3 2 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4555189)) (leaf 52883652708)) (.fork (.fork (leaf 136901614280873) (leaf 4440571)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4358503)) (leaf 45501833335)) (.fork (.fork (leaf 443643552467) (leaf 34637770743847)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 65428391780451)) (leaf 53331750395977)) (.fork (.fork (leaf 58203051) (leaf 138005018534011)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4358523)) (leaf 1188499817268446144018875940960)) (.fork (leaf 140204578824383) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 668530540958600925356526526474)) (leaf 58384647)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 70927023808609)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 16084238292916330507)) (leaf 448073278175)) (.fork (.fork (leaf 4358441) (leaf 70926889590881)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 66527500738633)) (leaf 54876693)) (.fork (.fork (leaf 44) (leaf 693292363247137775041065943048)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 76424849481731)) (leaf 55056939)) (.fork (leaf 4555177) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1228113899115955198964373520496)) (leaf 4506001)) (.fork (.fork (leaf 122) (leaf 53286355050)) (leaf 250))) (.fork (.fork (.fork (leaf 154) (leaf 66524816023605)) (leaf 58384717)) (.fork (.fork (leaf 70926889607261) (leaf 69827109511223)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66528440148023)) (leaf 4210967)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 649)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4563499) (leaf 1030033819615609698665949691936)) (leaf 130304007577645)) (.fork (.fork (leaf 4588027) (leaf 4587999)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4334095)) (leaf 35737953558581)) (.fork (.fork (leaf 4424097) (leaf 4555237)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 54139323) (leaf 53385567)) (leaf 58006419)) (.fork (.fork (leaf 4211071) (leaf 437468783299)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 69825498701903)) (leaf 136905372803303)) (.fork (.fork (leaf 457201197817) (leaf 134705544192197)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4587983) (leaf 85222151577731)) (leaf 140204578889919)) (.fork (leaf 136901614297269) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 4 2 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 58384657)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 109411004637315) (leaf 87421577420827)) (leaf 4456943))) (.fork (.fork (.fork (leaf 52828443) (leaf 54712833)) (leaf 52822711)) (.fork (.fork (leaf 4374789) (leaf 4374849)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 54893079)) (leaf 35737416605737)) (.fork (.fork (leaf 141304224751841) (leaf 133606435217507)) (leaf 4211047))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 990405230067978467210733617168)) (leaf 141304224555201)) (.fork (.fork (leaf 4292913) (leaf 4456849)) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 4456911)) (leaf 56531679)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 53332287299657)) (leaf 4260129))) (.fork (.fork (.fork (leaf 53598585) (leaf 931005867666333557035696324664)) (leaf 53332555767885)) (.fork (.fork (leaf 99509359501333) (leaf 140200551833759)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 54155709)) (leaf 99509627953173)) (.fork (.fork (leaf 99515801968661) (leaf 4366867)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 136904835670185)) (leaf 99513654485013)) (.fork (leaf 4424129) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 11 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 463107498759)) (leaf 121506572230797)) (.fork (.fork (leaf 49796268086) (leaf 97318390276241)) (leaf 4571537))) (.fork (.fork (.fork (leaf 50198970428) (leaf 4424137)) (leaf 57731273482279)) (.fork (.fork (leaf 139103322218653) (leaf 18144022454287)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 17044242358287)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4571573) (leaf 52271319)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506059)) (leaf 629)) (.fork (.fork (leaf 631) (leaf 390218375877)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 950815326183454880137596502112)) (leaf 4243763)) (.fork (.fork (leaf 55614063) (leaf 67627817787491)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4374811)) (leaf 639)) (.fork (.fork (leaf 122609976598687) (leaf 99517815234611)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 48933972287513)) (leaf 4506061)) (.fork (.fork (leaf 136905641205941) (leaf 112707257475149)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4571543) (leaf 391829185223)) (leaf 111610833232003)) (.fork (leaf 583) (leaf 56627600613383))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55417431)) (leaf 4424149)) (.fork (.fork (leaf 70926889525313) (leaf 4325753)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1158785629216065251710269030484)) (leaf 56171187)) (.fork (.fork (leaf 69823216672815) (leaf 58384705)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4473299)) (leaf 70926621122649)) (.fork (.fork (leaf 4489679) (leaf 72018481422339)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 139105067032699)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 58399683) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 132506789404873)) (leaf 4227449)) (.fork (.fork (leaf 4374801) (leaf 53332287348821)) (leaf 4227357))) (.fork (.fork (.fork (leaf 51910827) (leaf 417736368909)) (leaf 4260161)) (.fork (.fork (leaf 129207986053219) (leaf 7129)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 693292364427837482149534138376)) (leaf 47648522262)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4211031)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4489633)) (leaf 42336097181701)) (.fork (leaf 58384761) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(incC false 22 45 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 136904298930389)) (leaf 138003407855771)) (.fork (.fork (leaf 95111044505613) (leaf 140202833862863)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4407763) (leaf 123708011454623)) (leaf 140204578857083)) (.fork (.fork (leaf 50601672770) (leaf 53332555702301)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 51132995575837)) (leaf 24740152582149)) (.fork (.fork (leaf 51407077454) (leaf 139104664461493)) (leaf 4571535))) (.fork (.fork (.fork (leaf 4358521) (leaf 4473305)) (leaf 121510330736837)) (.fork (.fork (leaf 4424133) (leaf 103916265447477)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 12645390409731)) (leaf 121509793341517)) (.fork (.fork (leaf 139105067245789) (leaf 767577834835439091427274276902)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 4522401) (leaf 648721082183211673325238550535)) (leaf 69827243532351)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1228113899115955198962762645616)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 112706183602245)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 53795217) (leaf 5021876)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4374837)) (leaf 4210959)) (.fork (leaf 56628540153895) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1119166712108022117865006071876)) (leaf 4391247)) (.fork (.fork (leaf 57056031) (leaf 4538849)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4489629) (leaf 58384687)) (leaf 4309253)) (.fork (.fork (leaf 4407767) (leaf 132506252353737)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 226)) (leaf 124801482793059)) (.fork (.fork (leaf 461496689413) (leaf 137996964618331)) (leaf 55433817))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1049828770395719859609753681960)) (leaf 138004616012003)) (.fork (.fork (leaf 138004481728715) (leaf 841863304062557166928214392852)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 141304358985967)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 985462537371051437238592258062)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 470893077275) (leaf 478275953455)) (leaf 120407194820635)) (.fork (.fork (leaf 120406926319643) (leaf 54499815)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4210947)) (leaf 4587977)) (.fork (.fork (leaf 4292907) (leaf 443777786579)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4538779) (leaf 35738356146207)) (leaf 56892171)) (.fork (leaf 55073325) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4505999)) (leaf 747768374289135386171611070478)) (.fork (.fork (leaf 134702591025205) (leaf 4243741)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4456895)) (leaf 55253571)) (.fork (.fork (leaf 48010959) (leaf 120406926254107)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4407707)) (leaf 114912724033613)) (.fork (.fork (leaf 92918464454791) (leaf 4522395)) (leaf 4407803))) (.fork (.fork (.fork (leaf 51809779796) (leaf 47830836387863)) (leaf 53330676293649)) (.fork (.fork (leaf 396393145045) (leaf 4489665)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 44533509529617)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53565813) (leaf 141304224686305)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 140200686117023)) (leaf 439079592649)) (.fork (.fork (leaf 69827109511271) (leaf 132507057823917)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 460154348287)) (leaf 123705863938193)) (.fork (.fork (leaf 4530727) (leaf 4473303)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4243717)) (leaf 53332689952847)) (.fork (leaf 1223161534422098876556561989742) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC false 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 8 17 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 41743278143)) (leaf 100615985488007)) (.fork (.fork (leaf 44964896879) (leaf 4292989)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4456889) (leaf 135805324288227)) (leaf 87420906365063)) (.fork (.fork (leaf 136905775308983) (leaf 70927023824991)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 128108474425541)) (leaf 58186665)) (.fork (.fork (leaf 4391295) (leaf 68727732084829)) (leaf 57269049))) (.fork (.fork (.fork (leaf 56367819) (leaf 124807791796355)) (leaf 114912858317001)) (.fork (leaf 70927023611969) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 43354087511)) (leaf 103915460059181)) (.fork (.fork (leaf 54663675) (leaf 15971647750865510403)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 55974555)) (leaf 114912724066449)) (.fork (.fork (leaf 137997098901619) (leaf 136904835899561)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 455858856691)) (leaf 132505178546321)) (.fork (.fork (leaf 4276565) (leaf 66524279119897)) (leaf 4276501))) (.fork (.fork (.fork (leaf 4342099) (leaf 1257824460501553204927940493436)) (leaf 4391251)) (.fork (leaf 4243835) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ea6e9cdc91b9e26142ec80d317ea2fec6e8c2e919aa1c126e7c75f1b93097c6e6c94705422b4c6e58dcd176e2eec6e44dcd9b9a0c64421894707320a84592809d195215d26e6c1270a4e274c6cf8bb5145a328c6528575164a1cb41cc88429b972ee45de8dc996d2367c5168dc79196274a6e2c341086613826e1c4d3079a051c4328b6f0d2203e4555811b138537062698ce119b62e2401e86eb1b7f1c145f882e89b7b126c2ba4dbb8e0a36cc66f8b470aea0a8404e4db9854601d26dacacf1b6936de3938db590c212c26d9cdb317e22fe41748cd7164936ce3828cd519ba0ba45f98b249b6335c46bb8daf898a31f443a4dad98fe320c6d5c4c51ade21d26d4cda91a7e281a6d4c34d18fe281c6b984c49b4f2bcc6d2ca751b472ddc1db4da181ce2a5c4c984131729367e3d686889b3b1f043034d9b8776181a6ccc9730c0d365e2e386069b2b073c3034d9394f2181a6c8c6df0c0d363e15e86069b1b21bc3034d8b8982181a6c4c24f0c0d361e02386069b0b2ce43034d838f06181a6c0c2870c0d35fe3038481040d35f63038abb040d35ee3038301040d35e630388b5040d35de303850f040d35d630389b7040d35ce303860d040d35c6303820d040d35be30383fd040d35b630384dd115d35ae30380db115d35a63038b0b115d359e3038765115d359633f87109ac709c43884d61902a1c426afc4630e21357603587109ab72d7c3884d59915e1e9c3034d57915e0ebc3034d55915e256c3034d53915e16bc3034d51887a22ba6a7cb43115d353649f88ae9a972b1c4574d49917e22ba6a3c51b115d35163f888ae9a8722bc4d285089a8322bc0fc85089a7f22bc55385089a7b22bc17585089a7722bc45285089a7322bc27c85089a6f22bc59485089a6b22bc3bc85089a6722bc1bb85089a6322bc49285089a5f181c11281069a5b181c20781069a57181c00f81069a53181c5c881069a4f22bc45c83f89a4b22bc28a83f89a4722bc08983f89a4322bc4df83f89a3f2b943884d1d86ca1c4268dc9110e2134662b287109a2f05c43884d15942e1c42689c66f0e21344621a87109a1f1c4402282fa9a1b1c443c082fa9a171c441c282fa9a131c4449982fa9a0f1c442c382fa9a0b1c440c982fa9a071c4423f82fa9a031c4404182fa99ff16940834cfd8362041a67dca59020d33e6425810699ef12840834cf58146041a679cad9020d33c6398810699df105c0834ced8fce041a675c3e1020d33a64cd810699cf13c40834ce5820e2c7c4d84ce3820e0dbc4d84ce1820e15bc4d84cdf820e289c4d84cdd820e1a044d84cdb820e09cc4d84cd9820e11944d84cd7820e01b44d84cd5820e2d844d84cd3820e23041fc4cd1820e14741fc4ccf820e04641fc4ccd820e271c1fc4ccb8fa61c42664c3cb0e21331e4c18710998b0fe42eb810699870fe40ef810699830fe45448106997f0fe43748106997b04941fc4cbb844e0fe265cc41107f132de01083f8996b2e4c1fc4cb38fc60fe2658c3db07f132be4c883f8995b0fe450e800099570fe4135800099530fe422d8000994f0fe40328000994b0fe43d0800099470fe41d480009943153c1034c9f8ca6081a64ec253040d326e024820699332cfc1034c978f0e081a64ac38b040d324e55f820699230c1c1034c8f8a22081a646c2071756181a645c2070ff2181a644c3f1040d321e1038aaf0c0d321610382f10c0d320e10385010c0d32061038b310c0d31fe103837f0c0d31f6103892d0c0d31ee10389490a1131e610385a10a1131de1038a570a1131d625482fa98e702bc17d4c7189121422637c08b0a1131b6562850898d71c7c2844c69861a1422633c8bb0a11319628b850898c704542844c619382142262fc7030a1131762848a2b115d316e2848687115d316628485b5115d315e28484af115d315610381731361314e1038a191361314610386711361313e1038265136131365c282fa98971b1c17d4c4990a60bea623c4a705f5311639c82fa98870cb417d4c4191b60bea61fc2fb010e1c4261ec2fb157a1c4261dc71705f530e617d83030e2130de17d810d0e2130d617d860f0e2130ce17d820f0e2130c617d80090e2130be17d8ba90e2130b617d87f70e2130ae17d89ab0e2130a617d85fd0e21309e17d80fb0e21309626a82fa984717ac4d84c2183da26c260fca991361307637d89b098370b844d84c19912e26c260bc4ed1361305607489b098272c5c4d84c118eda26c2607c45d136130365ac89b098170eac4d84c09936221640834c07936202b40834c0593622b840834c038e7e26c2600c9b111ba041a5ffc9b10272041a5fec9b10c6a041a5fdc9b10842041a5fcc9b1005e041a5fbc9b116fa041a5fac9b10782041a5f9c9b112f2041a5f8c9b10b92041a5f7c9b10ae200025f6c9b102fe00025f5c9b1145200025f4c9b10d0a00025f3c2fb072a1c425f2c1a705f52f8e52582fa97c31ac417d4bdf852a0bea5eec83905f52f6e24782fa97b3000404989b097af000456589b097ab000439189b097a7000418889b097a3296c0004bcf8d8200025e6c2a500012f2e4278000979310640004bc7804a00025e2c00113f60fe25e1c0010c920fe25e0c24900012efe000893107f12ef60008a3907f12eee000869d07f12ee6000847d07f12ede000808107f12ed60008ab707f1) (q (ReplayFast.packedGroup 6 0x35fc2628dc5940e368c6e2866c9e133c2415a4f519cf2347c1334f4f99a6349c6968d6b04213d360988aa09e972aac7a4c86501f21a445b74f4791a617ba6d4c26302de36a42704f45849634427a1c48b06122eb27a0c08f16b63c9c4194f3f9a6e0c3c0fa8659106e3c4a79ec7091e772cac13f8f398f6612cc6e74f3796d228b279acd3f140d3cce760854110ca2dbc34880f91556046c41b82570cb21abc28f88c307de17ec45384fb124e06242398079038a1b5c577833b007a1f542698b0302ce19946d98a511b7a2c945a382a11dfa0c3a798c19f011a29a42648f2f93d225fa796c5e904113cae5b88c650d253ca674985db1c4e1a4a793c8f306d93c9674f85f70d56216a791c3f314293c862b0816a9dff332477f4f1f9c9e080a78ec83b030e055278dc9c3042e230c4d44f139e262ed451685271ba615044328b6f0d2203e4555811b13853c6664584849e2f394469b83e70fda0da458a89130c96390c65f8cc31a2132ce3018cb305ed3c560e08c1305613c4e6cf89d3024e374c2a0886516de1a4407c8aab0236270a788cecf16493c3e43289c316de046c3488aab01f13c3665185749e17199444082e89e132dbc34880f915563c1e08d89c29db33b645d94f0582da03746734efb87f63bec0fd4f039dea2852780ca951109372e2008187145d36f65df8dbd1b9536ce1e68791089a199458188810faa36ca77fc77d03f53bf66538cab1ba93bee54a821c9df333246b2852506fa242a774cee912153bde6fc8c3117ca3134602869b00fe04f413688cf1be13bd61f98bb29de723cc5824ef182d615843464eef845a276c58a881d0b753bb620e84b49dd72a542004ee9960a23cc5d34ee78bd2185a772c77d12153b8e1b68ee191e6094276fc25111e6180276ec81d145e2c5454a89db080208b472e87009db71dbc76cc3f3002d3b5e203856100193b561f98b9e9bb332b46558b25177e2fe46e585751bb2126c6d98a510faa3b4c3c84ddf97e22fcc3828b250faa377a769cb030cc93b466e485d90a8207d2767cb470541373e0fa89f103c2373a6f3c6bf1bcd36a65038d3f1ae635e46d48ec310ea31f46418ecc9b531f6c2a382bb0db60d042198da89d9b13141a68da31d970d042194ec99d8621d2763c2bb068210cc27084550cda2c345038b8d1ae63b162a386db09893b0e5bb87bc9b47368c0e54da59b4a0302760c9851b9d37260698dc89b9b284c6e64ebf81762ba275ec74506693aee471853a9d73050c4f64eb78c7a08fa75ac42900713ace5c187ce9d630f244c04eaf8baa0772756ca870dcd3aae165887e9d5313340674ea795fa1d6a752c35312093a8e2ab81609d4311140284e9f968a1e2a74ec39712813a6e2cb81a89d3329343594e97853620fa74ac49501313a4e09089cc9d23186c1104e8f8816006a746c3d713153a2e54886f49d130b744484e878bc236d2742c1e51b693a0e5478db49d031bbc6da4e7f85ae36d273ec88b1b6939ee3d6882e9cf336d425687109cef36d405b87109a3f347c6da4e75847636d2739c0351b6939c63e58db49cdf0f1c6da4e6d8ba236d2735c1d91b6939a61898db49ccf36d44628db69ccb36d42908db69cc736d408e8db69cc336d44e58db69cbf36d410f8db69cbb36d42048db69cb736d400c8db69cb336d45c78db69caf36d43ee8db69cab36d41ea8db69ca736d42f28db69ca336d443587109c9f36d425e87109c9b1eb40484e4b959236d2724c7ad1421391e3d686629c8b1eb42254e438f5a15ac1fc4e41900a36da71fc4511b6d38f602c8db69c772d2c6db4e398f2a36da71bc39d1b6d38d66db803b05f531366268db69c6736dc3e882fa9c632bfc6db4e2f8eba36da716c3551b6d38ae4838db69c5315646db4e2782c636da712ca0d1b6d388e32f8db69c43096c6db4e1f888e36da70ecdb50fbe36da70dcdb507b236da70cc98d1b6d385e6db85e71b6938566db81e91b69384e6db86f71b6938466db88931b69383e6da84e71b6d38366db80e31b69382e6db8b131b6938266db87691b69381e6db83671b6938166db8b571b69380e6db82d105f538066db888305f530966128db69bff36dc1738db49bfb13d46db4dfb81e236da6fccb231b6d37de3b98db69beb0dcc6db4df3923a36da6f8c7ad046137be57e875b0201370e6e181669bcb23fc1874ddb890a13126d3cda71b462ddc021864706820d3415d81cb0f7a36b26ecc3cd195a32ac6538dd911022c943328bbf1b961e446ed85749bdb350450387710bde37ac6a1866d09c237b46d18b771b4e350c69b82bb039637843de83931b5a13cc1a683e30c8e0b640b781b31bc937b61a0843318b20d326f2c7331bc937ae69b86bf1bcd37a6165887f1a46349c4f14de791a6379662b843a9bc3368c5bb8c8519020aec0e587bd1b55378e6e48bff17fa2fdc6f18bfd17ee37641748cd519b237843824de3964a335c66e82e90e0a1f540694de19baa1f541508ddf960637763328b469bb7294424d4dd99b920f3406988810faa19943828b4719be0a846ea4dd795221bd41764dd595a637545da8bb7145a15d404e85269bab367c4e98127119602745168bbb0ae936ee6d18b770576072c3de8db09ba7373c6e48dd30bb22c0c332898501a636cc5a382a1013a36ec2ba8bf119b20ba26ddc75f0bb22c0c33280d3130a) (ReplayFast.packedGroup 6 0x32d2831caf5105230ea830c6970af9417e2be86971245417648d8b62a0b721744f45059984a0a02823ce331c4e01d4294849d1ba136966d2834ca04b40946e84f2f818e21747974de38ee2119c36885370f9221e46bd8bc3061e056c0fa86af1e2620dc32c80c712fe27a442e8b6316420e4c6f190471385415e7518d231a4a0cf282ac5511c1e1d42772cd5f1dc9414e5fa8bfb1ba2051c4328b6f0d2203e4555811b13854146029859d035636f42268b249e0334444858f010a9137ae35f852d07c603bc13a81bf066200cc3728a0b11fe21e418787c91bd614dc2f786d10ee2119a827c1270a4e274c5168bb51b3d41367638db1a0063b226d6cdad1b61412e4238468a09319641494dab96de21926f0c547189e314c6408c851bc236ac3a482f9018a38ec105504791860cec822c5fb1eab3d5436b4cb59d3e2d6c65a8678a08727bc8114dd1879a2c0c44087d51ba13cae7498c251e5541067498c2504aa38bc1404fb79ca21c740474ffd9ffa3edc6f5503f9a3e3a644d0503d9a4a34846b2872b12153b2e6438de11d960d3281dc2570d5d37766538f1303e9377e68f8e9902da2a8a6d9cce519c6338466d83cd1b66377c52882e91b7a22046ee8b24a07301f470889669b5f35ec6ba8da38576368c7618daea06f3a2c0ae88cd12b93d2e08d8f4aa06b3cf44e150338ac2101a818cbdd0e5e2572817ced9135d36e66268e99188638ac29a8db8a05b141472f8ab0a0573a647198c1718461a2a811ce991c66408a814c8f70e36055a813c0a91abe3a2c6558ca707ce00341b482df16da101c0b58aa9169e3a2444e8a6ea04b1884451502393aa38a434550219c9e26bc76c8dd6a03f404476d8dd6a03b3aa46938d211eba2dac7cacf9504a13a467488478a0373a2c622865b0381406652488bca02f0aec3a4501583aa25b455950139a3e1c040c089a0a0233484691826ea01f39e42928d6513fd40360ea900b86d22e946a250099a3e12944af81f2a00f071457750059d32347c4d084310be53dbe1f989ac9bcb0e4c6dd8275037e0cc401986e51416379443c8ded1edd400e6b78d771af237162628dc5069940065db8f9c9fff11a442383749e473c8c4d64ffd9a8631641a64ffb89f615ea7fccf2100193fde2a08ec10e093c7678e8e689feb00c438e8b5a9f73315c7dc4f359e6a31f47634ff38d2e0bfa7e7c1d51f9d3e3e6bf8a071afa19b47c784e09ef713ec7bd83e89fe310740654f8f9af63e3c63e8c7f10ea0d347618f5388660aec1a04f8f9f1e3d4a7f7ce3f175d3fae2e18fea9e4f3c9c5824fed8a8e12fc7f5c6db12de36ba7accc5918ae3d627f4c85d02753f9e1a1800b19113f964ee85ee9f97348469188109e6b36c427084550cda2c3479a8a071f960d327e8c71d1fa13f8e7548bae9fc317a410a4fdf8b2a22f27eecdeb0bdd3dd67ba830e9fb73aec4344fd98da2237c1474f899f12281a7ebc9c3118617ea7eac0c5098a368c3a44fd380ee10c45b54fd19cfe1f1c7a04fcf869601a27e6c65107e603527e5cb8d1af23f262a388751f0b25bc25f4db18b860aec1a087db0866151c1a684bf0db625bc6d84fb98a5a36a435f843b1a6634d47dc4fb59d8e1afc29683e30ee213cc2f7839313ba3ed44264fab9d523eaa79ec6191e793cee0fe8f3a9e7328c479c4da79b4e008a6e7c2b51b9d36ee6dd82e49b5336a43994fb38ede0fcc13e4de79d8e1afc2968c3f0bde1fa46f38fb3009634d4586834d171a151c36d8d17098a24ac1e28a5f1cf214947418f849b57170c6d54fad9f5a27e27e3cb0d171a0d327d9c9dd1bce21346998fb29eb334dc6a08d430876281c1a68131171a2134586880a9e13095c357851f07de229c49384730b7a3c247ac833b106e199432c830f1dfa3b3c6ec4fc5861e3f0e32c88369f83359c6b583889f7f0fcc3284fbd8ac2000a7b1c7c90ad23d8a7ddceb30f9a326411e4fb9869a281c7dbc4331f113ed66ba8d7d1afe13141a68a070db6202c2a38b8d16193dd62338f749f67202c5034fb192fe13227c1cf8310653ebe2d888de9f5b21d44b7886c9f5731dc63c80049f5303ac7d3c18707f53e967538f4e9e133c246e74fa387e61dba7c7cc831aea35ec6bf84c510ea3e3c5034dad8b8612fc36d896f1b593e862a38dab897e1b6c4b78daa9f3f0b7c3a64f419ca23d027cecea110253e5e5618f969f1b0fcc56f4ec79d8e0d346b88f350cda3e342624f9b86761f527a9cd7d1ea60d327ccc5b10a6d3e5e7288e8712fa3d027cac8f310393e4e3e48f629f230b7c58c4f8f9d8619b47c6c6db09c2151c3ed4f8b901621327c4c4e10cd93c1e7838aaa9f0f39e44ff4f8593fe0e842a58f8391e619aa7c0c41d065d3dfe19d81891efb01e436b4f7b83123de603c8a709b6f3a546db4db596422d8a6dbc497108236dc0ba8db49eef3aac1264dbb9736369e1928da9836636a416c80431b4e36ec1a04f5f818e25fc7af89e89eeb1b440ad85371ee71f2443c4f7189a60f3419d8f579eae1b5a7b7c7c91edb119c7b5c6d10a6d3da6791876e9ecf1f242128f629ecb379c4ce804a9ec70b1c0464da5886636940624f61952a24327afc6d114d214dc0cf87c91eba0b1c185808c9ebb2cf473387849eb7229c4934f59960617642a08a711eaf01e44e18189118617ec27d4f5589f6062403c4f539aea))) (q (ReplayFast.packedGroup 6 0x3a94454828f0eea154c2948c4b17be29aa812ce291145421675781231e3238fc0cf4feb9fd612fa844cd431cee350466d8d810d3e0da41f38a071bba20dc02787570b9a18e405a87a921020e4c1b88aa11eb2151c6d1874906823ff42f78b2116c621744f4897f018e095c524899d009642248428ced204a33bc75786af055e12fc66a8ca7209e374c77e82a1195a32ac8468ddd018e095c52486af194e413c6e98efd054232b465585c31d862cdc55a88751386230c2fd84fb031207d403c85411ee23ccc78486d702ce1c1419d90511bb22d1c332855f208e41aa846c6db098a31f443a89c312de230c1428b370ffe17ec27d818903ea01e42a08f711e663c2436b886502ce1c1419d8b6f20a237643488b4701f219942af89a9208e423474c907f15461d6473988a3042e031409485f1014e4152846c9c31c6a3abc45e831b211a30d478c8e3f15a2067a846c6af118621945b785fb09f615ec23789ef1741422e18d8c4b08de308c8435047987a345c68e8d1b07d21dd482388bca0d71c94835907f1ce6228c0628129014e109a835c7251bba031c12b8a49106e013c26488bd1c660c6c29e846f084e00dc40d8c4b1d5a299c752906b0eea02343c7901ea0ff3a643805025a04a18cc5bd907ea04b131436d8ec310ea29ec1df907f917a031468d8e730e01421684290891bba20dc02787570b9a18e405a87a919b642041c983711a82281c6d183411ffa267402585ef16422d8c42e89e912fe031c12b8a490d5e0abc5508f590e92151c6a18d810d3e0da421b83e71cee3bf41508cad195641fc6ee825714921abc7ac8547097e39dc66a8efd054232b46558ec312de1b6c1428ab5098a1d9c3198b7b138622f406288c31a3639cc84185fb0e0213ec74780dd031207d403c8f711e661b5c0b38705067641446ec8775168e29cc2af88a3026a37dc11e8c1d0ea141fe43a8c7d14f60efc26289c3018a22f436d88c31ce6420c68d85c30bf61c042b38ab509f63a3c06e818903ea01e47b886d702ce0cec8288dd90eea2d1c539855f1f7604d445150859bba20dc02787570b9a18e405a87a919b642041c983711a82281c6d183411ffa267402585ef16422d8c42e89e912fe031c1578aa11eb2151c6a18d810d3e0da421b8761210a41fc12b86af1eb2151c66a8efd195a32ac63e84c513861b6c2e18ab503ea3dc479981670e0a414439290870eea331c772507f90ea3b0c6ed86db18ea1312772cd251a423b92841cd271a42067c7258e810b15376e25f8d271a423b0c4b786db0ffe131471a8f191c3a38fc0cf8e4b0b15422675f8ddd106e013c3ab85cd0c7202d43d48cdb21020e4c1b88d41140e368c1a08ffd133a012c2f78b2116c621744f4897f018e095c35784c9055e2a847ac87490a8e350c6c0869f06d210dc48b8cd51dfa0a846568cab21123afc6ee8837009e1d5c2e68639016a1ea466d908107260dc46a08a071b460d047fe899d009617bc5908b6310ba27a44bf84c9018e0abc5508f590e92151c25f8d431b021a7c1b4891719aa3abc568819f1bb6095c3578f590a8e3bf41508cad195631f426289c30db6230c2e185fb156a13ec0c481f500f23dc479986d70e0a0cec3928dd9168e157c7578ebf0d7a420c75684270252228a6edc8751d8625bc36d87ff098a38d471f8c751bb5422684290891bba20dc02787570b9a18e405a87a919b642041c98371154235045038da30682350c7ac85471d861b6c26281f51ffa17bc5908b6310ba27a44bf80c704ae1abc4e188c30bf613ec0c480790dae0cec77e82a11bb22d1c3328f710abe32ac656816720a238d425f896f0ffe2cdc75f8a49133a1d246c0869f06d21d846028d251a42332c6af890b18ea1df483f8ddb0eea22f47089025189601d2844c87518fa13144e186db1186170c2fd8ab509f606240fa80791ee23ccc36b870506761c946ec8b470abe422409488a2a1133afc6938d21006e109c7528ead21063d740cf5087919a29cc01b50859bba20dc02787570b9a18e405a87a919b642041c983711a82281c6d183411ffa267402585ef16422d8c42e89e912fe031c12b86af055e2a847ac85471a86360434f8369086e18a473b8cd5180a3bf46938d21195a32ac3b3894b0ace13140cf86db1eba392c2e18ec31d5a2ad443a89c303ea3dc479981670e0a41443928b811d1e23341168cc70ee9420e75f8d231a42420c31689e1011a03140598678a107109c09488a2a103335464084c51bba20dc02787570b9a18e405a87a9190a270c43a90811d862a8436d85471eb1420666d8cd919ae246c1b88b63072621745fe81f513d21c144bf80c71e653ee662c8fb8a05f3a4c7278e8b205e269a83fcebf1c6a0e945aa80c5009638dc3b38f18a0fb1c841f7507b987230d40c8807f1c023cac7078df0a09b321c6428c81209941e674a8a4e9b7f3afc42b4dc99b920ba27c1ce33028a310c13d4fb7831a3edc7c183a098c33af42e08c610f6d3b060fa85410bb22c0c6e688a29da307d46708cdb0a823b447608dbe9e77046c79d50779d7a385c7078b749e9f3a9c4dc8f4ea0eb33246af8d1d0efa07ec1d090739ec20872838cc0504d941be6948d2f121541b67478054a0d721945b7869101f22aac08d86af1492230c45e85fb1c4e3dea834cb470d71419e51a8fb7106623cc38e906586da) (q (ReplayFast.packedGroup 6 0x41127e8ce9f18b6358c7e850439d7a410a818ce8b20613c567458f149fa73acc7e94fef9d523fba8a7ceab0c9945367548004a2973ab427451499d722d3a8a3ceb9100d451675c8798a2873ae422951419d6601da89fceb307613a8e7518542a27b3a8c474513b9d1e1f6289cce8b0bf144de7458aa8a26b3a2c38351339d16269a898cdff114144be61e85a8a25b3ab4361512b9d5a2972894cead0369449e74a815ea24b301c4a651239d162572890ce8f0bc5447e7478040a23b3aac015511b9d2a197288ccebd0b81445e754858aa22b39dc11651139d5224da888cea9032d443e7548388a21b3acc3d8510b9d662582884ceb30b75441e7598b6aa20b3aac4f151039d5618c2880ceab026d43fe74f845ea1fb3a7c5ad50fb9d3e09ba87cce9f00d143de74f8678a1eb3af45ba50f398ba20c2878ce95053943be75e870ca1db3af408150eb9d1e2e2a874ce8f130d439e7598b80a1cb3acc11e50e39d6618ea870ceb3084d437e754820aa1bb3af41da50db9d7a1eda86cce9f0161435e74f84aaa1ab3a7c57150d39d3e0ab2868cea309b5433e75987cca19b3acc01b50cb9d160ac2864ce9f0d9d431e74f885aa18b316c4d150c39d1629aa5e1cbc3129d43066038994a17f3a2c2d950bd9d161b4a85dce8b038142e664688f4a16f3a8c06c50b59d461bb2859cea3151942c675182d4a15f3a8c44450ad9ca2023a855ce9f102142a675c805ca14f3a2c0fd4f7f9c663dfa852ccc11d12258a83fcd1f20fd3e0e74c8f829bbf34646ef50a398923caa838cc4d20e137867548de0a0b33a4c82c4fcb9d3e3f2a808ce9f2021404e74c90129ea33afc7a84fc19d523f027aecea91eb940b675e902c9c9b33347264df19c0237c278cce351e3140e675e9038a1433aa44da8e170c15427e62085db20813ed662c8fb49ffb3ff4236509d9d52313c62983eb1bfa182a84dceb90741426684a8e65201d425e6128e2d16e1425673c8d41195634946908d651df20df4664852505a63c043098c270e2618227cfc19f14d227a2807cc8b1a4a348477c900f1f3e135a849c5610db141167548aa50a622eba7bfce9900ea0acc3454dd19b7a19946e8833b03e936ce6a18d3d1fb5370674a89029eb334743be8cc91bad3c1668e8b9f0dfa32b46558d1f074a3c1483f4cef99de0fbc453892708e607140fa8aef1b7a19946708cdb17ea2fec1748f590e093f0e7a588371386095c32c86af1f86370446182a102ce17ec6d984fb1efe07d276aced5135937064e18dc111864114473509187e621f2847c9ef1886408a823c2a706564222835c59113d2205c42e4f09825204d40ab50839c86107448950858fe62e9c20e88f31366192c6888cc3184e1822827cea302912eee7db8d1b1a3e06344be8eb90e3a358c7288d33185a2f9c5dd80a907420d8430988f10e26413a5ddcd1f1a362eec5f38c2d1ac6394469a8d331b021a7c2c4841d0ac2092c458904f9a223cde661860897772f9c6168d631ca234cc6728d291a5e41bc78082d30c261c4c3044fb79a3625f475c8d6318b63a0c0db8fb69e1b1cb418c85271e1a2eec5db8f369e1b3c348275007914e249c23990069e6700cc1988daf837e3ee613a8dbb9b7603bc1f18fb9068236bc2968f330d7d33be6f5872113853cf679e89c29bb70f8c2794f4b93863d2c7684dd98f52414605a8de58c7240d62e687571b8f371c24690349bd706947b8cf711bd641346f24f33a09a0e4a7b8cf8f1bd5371e02788370882371a789cf13106e1964656830e9ba707d46528dd29e2707d46528f129b8f37741874dad8fb636b42a34fc39dfa0c3a5e2cbc51f86371a5e2ccab061d3b3e0fa8ca31ba7413c2a08dd29b8f07d46518f129b3f371c6cf50539d86414c3324ec39d863b3c5e28bb720493b0e5df8ffd164940965b48dd49ffb3ff4812810714ca0fe2812d025136225ec0835025800229fc1fc4ffd9ffa409400086e307f140964d883c3020d3ff608381bd07f1368e74a8337149d3fae6208e93184a2a2c71086929eb300f444050819d7a0bd26decefd054232b46558791168e29446de8b24a11335046a18cdb1b021a7c51d8369162a247c8449081111a3a641f38e7719aa2d5468d907f15461d6474b846aa10342246ee8837009e1d5c2e68639016a1ea466d908107260dc45508f590a8e3fac3ff83f7166e0a144138d41140e368c1a08ffd0bde2c845b1885d13d225fc063825714921abc09d82af00de1d246a18d810d3e0da4238843719aa329c8278dd31dfa0a846568cab117a40946ee8257149222f43578f590a8e3354653904f1ba63bf41508cad19563b0c36d84c51386230c2fd84fb031207d403c85411ee23ccc36b886502ce1c1419d8b6f20a237642bd8b470abe376c75f802d19dd376e7ac85471d861b6c2628e331bb631d48424ddb9eb2151c76186db098a349c6908c751bb6324c272819f21063d740628ead1c563182812c8751386230c2fd84fb031207d403c85411ee23ccc36b81670e0a0cec8288dd9168e157c81286af1386230c2fd84fb10ca2dbc2bd8ddd149222f475f81d119dd4096812853d1c66206c4ea88a2a11b329c8278dd30a8207d2821ce3b06521702677c0c51192420c8128cef09be228c3ba8c4b20862e82677ccef1d5a2554451859113aa37dc4cf834899df3acc3d885bb15e2) (ReplayFast.packedGroup 6 0x35642858f36a57730143149114a57330144689114a56f30140979114a56b30142959114a08738c48214efb9a2a3a4c73a8cc91c9e3a2c3c7857f13ce3bec17b50159c9e3a4c2cd9014a0133a6448790089e5330946238f28a567333c746834ea563333c74687549fb735a47ed52af9d3a348c16152ad984a3a4c23a52ab984a3a4c41052a9984a3a4c5b852a797aa3a242654f9d98aa3e7274bce9701794a967578d290d694a8e7468beb13794a867198e9910354a7e7198e9900e94a767198e9908dd4a6e6128e9316e14a666128e930d254a5e7198e9904f54a567198e990d154a4e74c8d1f0be54a4674c8d1f15454a3e74b846aa51b3adc6aa83dea5173ac469584cea5133a246608a6ea50f393c74989ae9e3f3a4c78f52859c9e3a4c5594cb39d26393c65952839d26393c17b52819d26393c3014eff9a3a3a2c77f4ea19a4a3a8469788989d4f3a9c5f78b32a4ff01cc2ba8a2d0f22454a726cdff11e620d47264def97de37ba73dce9b1a4239ea800cc55200142b662d8187148e42b293ecc5b0ac21ab4856527b98b60fcc14890aca4f3316c4798833215949de62d81a3215949d608b87b90971373e00889f30bb93de63c48977098536865a089e50e7a29840338da102ed37ae4e182171bd61c843fa4f3b93863cec10b507d938637ac83e515597420fa48aa8f789ff72e841f48ffb1b9d3df65d091551ef936ae5d08ffb1b553ce65d080f91e713d6e1f48f5b08e616f2939c3e91b9e03e43484f9b83ea3e6c3824ff79fee07d2803d00703e949c60fa833b079949be0fa85410bb149b617488a30dd6157a6e6c2e9114622046e6526b85d21bac0b34f539ea60d32934c34d07a60d8a6edc43b0096234c4ce4da988760e4c6d48dda9e7b10ec0258da90fd13d1e7a3843a9e9b3d3421d5051872616448288b2100dd369e1c9804b1b4e13ca7d7c3930a5a376a6dacdb5072537666ec837107253ee60cf828f1f723eba81ac19f051e40d4534813a9bcb3794157819e9f33067c7dc8f989b5f36bc3a0828e9fd30a3c7f490349e670c3c0468f331506056a824c30f117a412479e4f73861e3dcc0ad5267807a1c12932c4c5018a1b6c4764fad9f5a13127c2c0c510ea3e144765017a02e03126ddcdbb0d061642931c8170b213ec60468fb11b8d3e2e7c58a06a4c3281c02f80a4a4bf012c29687e89fbf012c4ee899c9ee33dc47ef4c3b908e1a8461d4df1908e14bc6f8525d908e246292dc84700b549664238b5ca4af211c49450f38d2e06748794e198d2e103470c52558d2e04cc6f852538d2e0a0a928c69716a5493e34b87a4a49b1a5c160524b8d2e0a326c0c187126a36026a2c1870c2a3512688c1870a923442924c1871761491e2b0821b1a8949162b081511a21390e2b088951c85490e2b0812ca48315844cb523f8ac2207a91ec56109a148ee2b084d6a4730fcc2028d449cd30fcc04a8e68a46f0fcc0728e42a46b0fcc4c7523387e622da918c3f3058948be1f980d0a45b03d44e78e18980703d44ab8c02a0e303d41b59070a45703d41938df0a45303d4593522781ea1dea912c0f503a5488e07a827699132b9c4dd8c88a4432b9c49d90f2a43f2b9c30e8e18a43b2b9c51e8c3a9e332b9c2c68f18a4372b9c0c7521995ce1dda90bcae706f5485630982971cd1484e30988f11a21449630988092249339e30985ed19cd484630981eb1c85483e3098b34a41b184c475520b8c26075a904c6130d1d481e30982cca40b184c5425203883a1a7c6c05201883a227c67351ff883a08aa8fec41d021d47ee20e87c4a3f310742b951f7883a160a8fac41d16d942e63a78347217147ce3a786a721e543063a783dd218147c63a782ab18052f0e3a783a3178547be3a788ef178147b63a78af6a3d71d3c1e851e98e9e28928f3c74f090d47963a785cea3c71d3c45551e18e9e16628efc74f0c5d477635183ff1911476e351801d1c31476635186cd1805475e351874b17814756351828b1e31474e3518a1f20e1474635189df1be1473e35188b2a39b1a8c17951cb8d461e5a8e4c6a302f9471e45182cf06b5471645184d30abd470e4518b031b993c365928775089a06aa834cb250eea41a478651c191e628ec6c051bf91e600546a251bd91e62b3473451bb91e6192c68851b991e60b8c67351b791e61dac72151b591e625128d9c2bf217146c649c8f18a35f28fc78c51ad83323c628d5c82b1e3146a63ff8f18a34f044464451a5842632228d1c611191146861c890f2a33f290c879519d8c0a43ca8cdc2231c3146661c18e18a32f0a2461d5195890630ea8c9c5851875464620a90c0a31f05e4838518d8ada41c28c5c91520e1462633b9070a30f1a6c838518594c6300a8c1c1b9180546062d68c02a2ff11ec5e1517d91aa37c28bdc62b1be145e603f8df0a2ef06546c05175870e36028b9c5891b0145c64e28d44a2df1244734516d93fa34428b5c1ef19cd45a654f8ce6a2cf1be4721516593122c328b1cb51109945861178aa0a2bf25fc063515d8a3e0fba8adc9c90bf545662698166a2af03fc34c5155914e0de26e7cb6f1b9d367e2ce8d9ea2a729446cfc49b1b3d454674589170ede0da4275889f002e17e42b184df19cd3c767548f1d032d407e74f901ea12f3a4c84b50879d66421a80eceb320393fd674f8ff49e4b091479250459c76)))) (q (q (ReplayFast.packedGroup 6 0x3d747408a011a16498c82d8fb1031a4f129e5cd411f1204d46d6882719b637b42338c05211a32b477e8f9f22be095c3578fd71eaa49c46e8915917f23c349db8daaa7734ee47ae4d8fa09a336c6de91c524e23d547eb86af04ae457c82d8db5279231646de91c524e23d547eb86af04ae457c82d8d411f12336c6f684671ed63ab46a18d271a42363c7cf8f5d14024f1c7c983b90e6a498c9dc8da4a79334dc99e53c7831a4f126c7cd431a823e246de91c524e23d547eb86af04ae457c82d8cdb1bda119c7b58ead0c5a29dc4f08f9324c636940c693c501561fec6c78e7d211227d439b84252059363e7398d8f13ea4224362842521d94f167c8923d1a46348465393c3a0224f0687b83591c914efe66d8ded08ce3dac66a8dbd1fba4cdc62c93bf1a864ecc9998fc719b637b42338f6b19aa3ab46ee8d271a423d749e09319261e457c5bc80a720b64c2c9dc9262a7833ab46908d271eba280466d8dbd1b6a416c8af82570d5e3f5c7aa9271238a2b6c7d8923b1a4a34846af818d12154efe9dd8135261e47146da927120b64ef67aa915f20763f5a9ddcded08ce37746f28f9f266b4cd46da53b99d02342a9dbcc4502ba42f296ecc4502ba430a685c4371f0205549248fbf0a9a39dc6568e731b1e0cfc4fa90890d8a4b1468592dc9b1f39cc88090811b1e4ed63629088a66f1afc9d98d37266d4ece6ee905d1bb2416c99a53b1a4264ebe6138d590c261c4c79b53ad9a4e34847429116a75717dc8bc52dda42a381496e53a9a59e2e9c89953a793aa38a46fb8156a667350469b9332a74b315c7a353a395f64e869268922a73f358c044927ca203349c6919100a73b187c4b29140a737337c66e91b6a7334c0c5c48bff17fa2fdc978926719be337466a902524da3c429cbcdf711ed4e5662c90030d7d4e4e82686bea7230e6c24f9140a71f2da40398ffd24214e363b3863323514e2e73a9280a713336466b8e42a5e347149788dcca70f34d49bc538597ee2ff47cd8dc8a70710ac94b53819ee23f5a9bfcd8d1b3244fa6c8cd9d1b2244fa9becce12405374e6ba91689d9f42347678dd3236d3c8e8768f2321354dee9378ff72386335456a8dc8a6f31dc462b8da91e8e3e3c35f537786be3b22774c29f1a2a0df46648d7f1afa3bf48108dd712da32e45d38017237e3bd47748d4925053ba67458d2f1a52358c664837d1dd2269a9bac29f238a41a29b9cfb120b61dc46da84671f863dac7c9537197b62e6478a536f9f3637229b6c61f146a0c2c87d8f5d11f23e92798d26f1fee33546e44dc79b8e004c2fb8f30a63b49c498e536b9f8e3e2a9b4ce3f26754d9e29190e0a6cb3e7c7d853638e4a43829b0ce2902ad4d7e7139298a6bb078c94c535ba5b20284831515b9da6456c7aa935919aa3e6a9acd2711e154d5e9338f0aa6a349c49a853559cea32ca9a9cff724de2fc46e453519b9a4d248e1534fa2b22e249338bf124d54d365dc8bbd26972da493f534997e23e6a6ecd05d1bb2416c9a3d15f1f854d1659b8c750ece167c8d48e11253d4d0e3798f189c833904966534197c637f48bc4fed8b863fb299fcec519063b2299ecc571e794cee8a68fef0a063a9a99ccf071e914cde62b8ddaa66b457c98c53339f164cb2998cb370b8648a47629017005a38dc8d8532f98ae3d1a996cc571e99441647c9104a6573dcc6de930317122fdc9368cd5261d458e9938c87190a32048b18f8b24d235cc6bc8faca65334d469f8f8b1e994c9e97a8c87190a32048b28fc71ae235dc7d65325a4e22ff45fb931ca64747149368cd524cd4c8674380890c3e444298fcc4f18a2439440190e2a63b470c6e68cd51f354c6e5fe8ff717ee33549378dc8a633095c7e286af262f3d5c97c53159b7a46fa983d3071d994c4e5fb8dc926062ff49338f0b1b7a3dcc7cd93118d5e3d5a987d30317fa499c8e191c51f3636f4980cf551ee64c02986cef5002e33246eb530b990a3204984d0171faa4c1e6b78ec899533dc47eb8f5517fa2fdc76992f7a5ee3e6a834d06919521dd43c881aa995332946548dd4a60b499c6e65303a0fa401a980c6af1fad4bfe7ab9270a5fb34cc6b19084a5f739c494352f997fa2fdc6e852f7a4e2335478552f5990a32042e18fa0a5e74bcc5ff8bfd17ee49c47cd8cdf19ba33548128f0b1e214bce5ff8bf71da63724978ccd919ae3c448124eef980a39dc7774d9f80e615d45168b250eea0b3c48488011b3d422e74c8eb321153d0662d8e9f1e813b7674c8d1f1db94bbe35d8e8b1896408c7ff895ca04334547499020a0cf358c62d90669f2f316c6ad8f96a2a701cc2ba8a2d164a11348a952ed80e615d4516877500a6367a975ce331d3210ac3454fcf8b363a7c7e750c59c06211c00790c4a5d3309c423870b16594b9e7028697101a1e727c3cc8b030e2be47c352e59ab215844588f36a5c7381407a8a1b0f394b867028ae70ce61e7296fcc2715ce2ab45965115980a184c1919114a5bb35b420e84e301bd4b6e702874f00c61e7296ccc270e9e13f459652d79c061a8c3f790c4a5ab381435184570f394b4e64588f30a963e1a968cd5911e6042479b52cf980a23cc4ed9114a59b380c10290c4a5973814134879ca593309c1778b2ca58f322c0a98f86a58b322c1a28f86a587322c0618f86a583322c3a68f86a57f35b437880dea57b) (q (ReplayFast.packedGroup 6 0x508e6de8ed31fae3d54a10cf9b17e24d62a0fcfd5202e507663e8ec8a8372e2493691c528332fc493350119882425aa0bcbe5161e461a9e3d40b156a2cdc5f28b0f230e433470b8e0f19424a7c7648c35271a3b129e5c0e1230e30e48d453cd988627bc94e53f3a8162ad459b90cd0e4a308c764929d25423b1461a8e112351502e31983bf282b3b2476252ffa5fe47129f0cddd26323f0c7568d271a4204d45bc93bb20a2342e7ae8de91f0210da6c7d3b32666350c66d8c0519aa33b46758d8f1a16137ca088f5527024f847aa907d19b637b42338d41209a3e247eb86af04ae457c82d8db527923164a0a8c471eb6502c06a8ee4a7c33f7462c93371f8e4f846f684671ed63ab46918d271a42457c82d8db5261e04d456d80a727763e4c9858f5d09fe10949f98a00a7c3095c3578fd69a17363c66a93e71b1e33ac6768cdb1bba342c9f08fdd1b6a416c8af82570d5e40649e193dd276e4562685cd8f19b637b42338ced19aa3ab46ee8d271a4243a40a786451dc23d746858fdd27924f3409a8adb1ebe095c9e553cd99b637b42338f6b1d5a36f48e292711eaa3f5c357825722be4f1c9e653f39f2243daa05d15f1ed63ab46a18d271a423e8c7df8f5d1f3e18b44f08f9328163692a0accdb209a3f5c357825722be416c6da93c927ea500c59b907d200e33546de929f1c52471493393f727f150467568ddd1b7a42346a092f924e237448e2941125f237b42338f6b1d5a37746a0813515b6029ca0a940f26e63e4c7ee82571f1240646d68e2927ea2cdc55a93f3254150569d993331bba42346a18d271a4250548468ddd1a823e246d68b37282e35047c48dad166e06446f684671ed642346918d271a42457c7c9905b1f3e36d47ae8a011f2240442ae878f21ee3ad484b8f7b2702423c9fc50118afe4042a0bc2570d5e40647eb908f1b5550567ee8c591b6a4eec9b98fc720b63d748af8a0104ae3e4435790191fae38a4a04940d1d6a425c31b8f7aa8234cdc9e48f891b6a36b482d819122be095c35790191fae50449b9857f282603547d1940d1d6a18dc7bd8c47212d50467568d271a42235c9dd8f5d140248ec772540f9a8635046928d21281e3f747c48c591b4a1094a06836d1de615fca08540fa5f237748468d231a4e34846da93bb20b63d748af8a0104ae3e4435790191fae311c7bd857f281d504e6928d212823357c485540f8f1e43eaa06cd231a4243fc2ae90f6a817348c690878f13ce43faa04c19120c25004491929e9c1b3b8c87d540797be3c52845cbfb17be312c719908b17f62fe45ef8c4b1c66307c6108259253a09e40c283752432380496c8c3b0e86501a845d0c30f5620645b29223243202e494f908b1c1a4d6e56b935aa80f2b5c86654059f524a0aa01d3b326664c9c9f653fd9a864ecc9998fc7189630146e893fd02ba27bca00929d06ea412c85e54018b8618cc1df8fa0a7ff35047c48dad104e312c86553fd904e312c0ae90bca7f73b346d288511cfa08e4969860121d94fce9fa8d411fba3e246a1853d184643343b393f2a7f34fd455a8b3717f62ff4719929f253a383429e8c23219a028456b876723264ba462c91a2a7eb35047ee8f891a864fd29fbd3ed166e310c66d8d431a8227bc7eb929d0d5e095c8af905b1b6a3f749e48f8927eb18cc1df93f398b236c47a953f1971241f480353ef99aa423c933907d200d4fb666d8d411b5a3e247eb8fdd27d71abc9f4cdb51e5f3cbc12b53e7a7664ccc6de8bfd260632a49939267104e45649ee8c4b17be432a9e1d3c327c54f967aa9270a7c733546de8ed31f363f5c7aa53c3989636f48468fd71eaa49c48e293c3103248648478daaa7872f7c78a53e199b637b42338f6b19aa39dc7568dbd1a82349c6908f8920fa36b48038827166e2e249e7825722be416c9f093cf04ae457c6a08f891b5a336c6f68467180a3ab46938d2127b23d549c08f2711ae3e7c7ae8a0124764f7a9f0d1c5238e49c493393dd1eaa4e0462593e124764f7a9f0ca010d1a3d747cf93e11f2614c40e692631abe24ac9ef93db05a6389c7ad8e4f1a2e4ec29f0cd231a42329c51a93e105a603549038fa327854f866258cdb1bda119c6928d21121635945ef90892186307c2a9929d1fb23afc5079140a7bf34946908d5f1256242a793ce2922be416c83e8d411f12336c6f684671ed63ab46918d271a4a34847c98a3527a228047af832912e2498c9ed8c471eb6357c31b890b1e4e43da9eeccad1dfa329c976cf0d17722ef45df92eca7b71a346d68b370fb63dfc94f8ebf228209748448ec91aca405c73e92c0a7b3209c7b58cad1a4e3bf465392711ba245645fc8bfb1e1a2f7c9ea8f9327a228047af93d722a6096485f53d780264d029eacbdf17f62fe441390bf04b209e49e9cdf527554f4651a93c4a79f37749e5c6af279640629e6cf9f0c5a3e4a685ccdb1bba36f46da93bb20b6457c12b86af20324f2c99b8135238a4ede9388fd71ea94f2e6028dbd195a350477e8f891fae36b47aa8827166e49c46e89159238a2fe47868c4b17be408c60f90c29b1f33ac6748ced111a03749df908d19b641346c793cb279236d482d915f04ae1abc7eb8c051eaa374493891591a823e246d688271dfa32b45fc8f0d276e36aa9e5cd411f12336c6f68ead1a86349c6908adb16f2029c62c8da52796) (ReplayFast.packedGroup 6 0x223c7668f9f1d0a297ca2753fb99c237746de8d431a82349c6908db520b6457c12b9019121e471499b943728963e24757888f1d9a357c9dd8e85036e513e7ae8fbf2589511e5ee90caa8873164a218d411f1241f48038f8f1bda119c8268d8f1b7a350c7a9944720063b34764944f1eaa3f5c357825722be416c6da93fb288641347c78d411f12363c6a194471ea6400c764944f1eaa3f5c357825722be416c6da907d200e36f49e592ff288641347c78d411f12363c6a194471d9a3d4c8018ec9289e3d547eb86af04ae457c82d8db527ea37b42338f6b1b5a2ad459b8ead1aca3e047cf862d021627847c990cd1b4a15fc6508e7d253a4a842128e1b187a214479153fba70205b40f3941b279204d47cf8f819992457c82d8ded08ce3dac7568cad1a4e32ac690872b1eba28042a684372476339c7c0903d19e233dc2bf8de91f260ee493153cba09a3e3c6a08f891a863b347a990031d92513c7aa8fd70d5e095c8af905b1b6a41f46d68b371bda119c7568e291efe311c7ad8d6527964f2409a80a71f3e36943958e7527f54f2e6568cab1a4a34842b18ef9247645a2a27cd411f1236b459b8f8f1d5a36f46938d2126b24c5ca138df30ac605b4a278e291efe30cc8c38eaf111e3324587877d28264f2406a93bb1f7e3d72a27cdf31bba3dc480c825722be416ca1194172791511e6a18d4128863e247a98dad1f1e41346c78c7d1d925134a238f551b7a4d64a259426a88f41f48038ded08ce3ab46de8d43195a32ac7eb93810d5e05b40f3825722d6506c8af924920b636d49e4813516f2029c7cf92631b4a3a044fa8e730e6e4202a16cde924c5482e83e90071bda119c7b58ead1b7a350c6568cab1fae4e04357816d03ce095c8b4941b22be3e4482d8db527922b6c0538f9324163692a26cd411f1236b47c7904d1d5a36f4a268c35187a310c623877d1abe50b4a25944926b150b683e90071b5a36f46a194271eaa3d6c7eb86af04ae457c82d8db5285a4e3497f544d9a823e246d68b37289a3abca23929f1c2231d48d4544d9a823e246d68b371f1e41346de944d07da513c83e9007171236b459b8dbd22be416c6da93c90c664a7c7088e0f1c524f2c936544f84ae1abc7eb8f5526b2509c6f98e29253e32445f29186a89b350c6a08f891ea631f4764907d200e36b459b8f8f1bda119c7568dbd195a349c6558d21289a513c83e9007171236b459b8dbd0c664a7c7078e29282e49b2a27d3c90ac64c5c900941b1eaa10dc2388e291fae3d7494f86af1d7e095c8a0915f04ba416c7cf897124c551366a08f891b5a2cdc7c7904d1b7a36d482d915f04ae1abc7eb8f5524e24d648e28e291be64a7c6488be5230d512e3799436a89341f47be542d9ea631f47648e1d1c6e369446c8e7504723c8aa23cd411f1241f48038dad1f1e41346de8633288e41f48038b371b7a50b47aa8fd70d5e095c8af905b1b6a4f242b194371e16499c8478f7ca85b36f49ac8df317ca461aa23d4271eaa3f5c357825722be416c6da92ffa79251162b1941aa84f36f493891c4a887363c75693b3266636f46a18d271a423f7462c87711f8e119c7b594431fba1dc42338f6b1b1e509c6949445284e34a46c78ddd1b7a33c467b816d25fe3f743b884671ed6350c9d9933318b23f1c7568ddd284636d4357931926562b6c5bc80a71f26498c9858de91a1602aa97fd05b22be095c357901925fe457c6ee93191a864ecc9998c591f8e3f747568e2915b62de4053937320a237a40558f91288e457c12b86af1a864ecc9998fc7211a2cdca1694490f1e50ac31983bf261151266918d210afe43eaa23c5c3285a405aa22d313262e36d47aa905b22be095c3578fd6a8874cdc1f681e70ac64c4c98b8f55287241f49c0900728363f5c71486af04ae457c82d8db51a5635d46bd8fed166e50f47648ec528824a7c75f802d2282405c346881d1f223b847ae8f9f11ae4dcc212940ca883349c6908c35287603547798fbf103a3d748a08f9f1d7e50fe2728e3f235150f67568d271a4231f4a1d80d51de63efc40e8f5d22823e7c4a983291fa950ee6649412a873158c98b8f550ee2119c7b593131a5236d482d915f04ae1abc7eb54379be62f948c3543598ea46a2a19cd271a4200343f692451dc2398c7329112a86338b40c88c411e554f1e6fa8278a7e72cdca0593f324ce3c2c9e3929d254230cca17ce0f230d50b6212940ca8574a7c6238fd71ef5342e7c8920b884a5032a13cfdd0ee2119c7b58ead1a4e3484a13825722be416c9058ce119e233dc6da932b026a2de49dd8d0b24c5482ea13825722be416c7ee8d8f0ee2119c7b593131b6a41f48038d7b1a56350c9d9933318b23f1c7568dbd1a4e3484653920b284e095c8af8d8f18fa4ac2905cec9283604d45bc80a71f3e498c9059016a563416c7ee877108ce3dac9898db520fa401c6ba8d2b1a864ecc9998c591f8e3ab46de8d271a42329ca0d813516f2029c7cf92631faa482e7ae854d086e482c7c091011bd20cfc95854299af635d4a128f52a84f3f746c786af2846416c8af86af22ba401c7ee8d8f1d5a36f46568d27195634847e1942702da506c09a93bb1eba339c2a654278d5e3f746de942719e233dc9f092fea84f3f0c7598d8f195a32ac900824722755096a0e8ecca62f36f4a108ed2a847508c67093171b69))) (q (q (ReplayFast.packedGroup 6 0x51a453993c8a8d337b42338f6b1d4a3ab46568cab121e45a49e282b91f254f6e9ed8c5919da336c6ee8dbd28d235047c4904d19b6457c82d8db522be416c66d8ded08ce3dac6768ea51d5a36f46a18d271a420ae4539814b1f264f247ec888d278a4e04500868d1eaa3d749388f9f238a0ca44b88da5208e498aa34c2570d5e40647eb888d1eaa49c479391c4a7b737749ed8fdd19b636f48af905b1b6a32a44468a73266d4f6e12b9019111a29cc99b53c185a64f0406a53b999b637b42338d271a42416c7cf93b924c53c9e6a08f89209a3a947568d431a46349c69082b914e64f24a2b9373278a28043fd8f5d1bca0ca44b88da520a239cc1d2842521ee40b4876836d13ea39f48e0546198b24f845c4946124d64564938907d1e4e310c7be4f279a86350466d93e122b233549338bfd24e23d547eb86af04ae457c82d8db51fba3e247a99403166e510c79393c903b6033494e929f0c4a14f470891a91b6151866de946126b23d549ed8d4327664ccc7e38dbd28c24d647aa944f1e164f74a3494671d5a510c85f93dca8d34f84a2a9266a7b7095c3578fd69e4f350466d93e122b233549338bfd24e23d547eb86af04ae457c82d8db51fba3e246f68ceb19da2e24a218ea51d5a471c7148f270836128c931941324764f6a85fccf319ee457c7ee877108ce3dac7528d231a4a348465382b9029642fc7c954679a864ecc9998fc71b7a51849ac8f55289e3c2c9ee932b1f1e36f49ac8f551fae1abc12b8ded08ce510c756946599e633dc8af8f6b1d4a348c6928d21194e0ae40a58f93217f3f64a31d13d038e0adc9e0d2071f464f0487d532ba7ba4f84a2a9266a8c34f746a193b326663f1c6ee946122be416c66d8ded08ce3dac67693dd18964ecc99994431d4a3ab46938d2126564f74a218fdd28c635047c48dad22be336c6f684671ed633ac6768cd527ba312c9f094431d4a3ab46de8d271a4233bc85f82b91e4d42fe8e2926705723e4c9e28a011eba42fc7cf546394e64f22995d4571b6a4be49938f55166e3f5c357932b1c524a7c75f81db266e0ae47c993c514021a347ae9141277625c4931844902963f62a30c25726321abca308d411fba3e247eb8dad1eaa33baa30d4611a823e247eb8dad1eaa51546e854619fae3d549388dd119b636d467693dd28863a947568dbd1a4e348415c8a73029651549b993371fd2170c8e293c514021a347ae8de5065225c480b904720a150b6713929aa08f411c2249140a8ab2cdc4138c4b17be448c60f9455252a4dc46c7ce0f22f142fe4138bdf224651549b8934099df2cdc4138c4b1b7a49c46e891c52046307c5ef9122a887510c67790bf28be42fc5f893e122b249c49338f5519c23f5c6f686af08ce095c7b5915f20b6363c8af905b18b24f8485f8bf122b2499c6708ded08ce350c9d993331f8e49c47aa944f19ee33c45c48ead1a4e34848e388d708363e7c9318de90e763b84a2d4d8f9f26363c6a1944318b24f8485f8bf122b2499c67093b326663f1c9388f55289e0a146f68cf719e22e246778ead238e37cc7148afb1582498c6f493d10155363e6c7944327c242fc5f8915924ce33845fb8db51bda33dc6788b8919de3a6475693c92242471c4fb8b791f1a50b2a2fcd4327664ccc62c8fc71b7a4f746258bdd288e209c40c8b65289e3d5493891c528bb48645fb8df31c52474c94f8f7f19223222a2dcf5d1d5e50da85fcd8f19de510c62c93e11a864ecc9998fc71b7a4d647aa944f104e2e2493592ff27b9516632d8278a8af41347c78db4a5ff312c5ef90caa7c341f48034cef99de4f8497f8f54a8a73df45ef92dca5ff095c3578fd699df363ca218ead1b7a349c690915f20b633bc9f08f552702510c6a193b3266631647e38f55289e4bfc9ee907d104e514ca238c451ef9514ea218d4327664ccc6c78c591f8e3d54a27915f25fe4f747ee8f8f1bda119c7b588271b7a3c2ca2893c928a63e4ca2b945899df1dc4a118cef08ce3dc46048bf7209a4c0c7b58b89262633c467b890f24da4cdc09a8adb16f24eec7c992631bd202ac39d93c51dc21af47ae4cefa2be416c6a193b32666363ca218c591f8e4f847aa944f104e36f46da8ce119de41f48038b89217e41f48038d4327664ccca218c591f8e3d54a27882717e2499c8ac93dd288e31147be50bf9e1649ac93393dd17f242fc13c8bdb25ba3df2a2cd0bd20fa401c933815d1ef9515e83e9007171237b4233905b1d5a36f46938d2119e233dc936813516f23e7c9318de901561cec9e28ee10d7a3d72a2acbd5195a329c5fc825922a5514e83e9007171236f456d926ca8a342f483e9007121e499c0ae8f7ca5ff363c83e9007171245649358bf124ce243c8e393c91be6505a85fcf55289e209c12c90bda17a30cc85f544fa7664ccc6a08dad264e3e247eb8fdd0d5e095c8af905b1b6a35d46bd8feca7c3350c9d993331b1e510c62c8fc71d5a37746de8d4125f249c49ac931722b2338467a8cf119ee4f745ee93e11b1e4c5c9388dbd26b24be462c8ead27f6505c6f991c4a7c3170c6d68f891fba36d482d915f04ae406448791c5266e37cc5bc80a727c2414480b8eaf1bd239cc8e9885516ca3f84a238c3d074a4a4a9fdcce11bda119c6ee8dbd1a8635046938d2127f63f749e48f89121e357c80c91c504ae50dca25915f1d5e) (ReplayFast.packedGroup 6 0x3cbe6da8f2f20314fa68af82569f03342c5f88bf328863a9475693e11712350c6568d411a4e348477e8fdd1f1e3e246f68dad08ce3dac7c08fdd1f1e51b46858c0517e2510c9f093e91eaa3f5c9c086af121e095c933946922b94fa6a368d0b180a2fcc6ee8cad1dfa49c498b9159121e3c3480c93e904ad3e069e48a67019a3e047aa8fd70d5e095c8af8f9320b650e46788cf7278a28040558de924c61efc53b8b791b4a3e7c8e38e811e1a444c5ee8dff230d50e69f08cad1dfa499c8ac8a731e193e06a218d0b17e632b477e927122b229cc786515da2b24f72a36cc5928da095c357915d1a162fdc7c08fc31b6a510ca1c944d266e076c6a193b326663f1c6028ea50c823fa4a1d8f55289e2cdca0b8e0f253e310c7be543b9d5a348c6929317284e33c467b8cf316f244f482882b71f1a37a2a36cd0b17ee3e04a219439289a4cdc3b8846728da350c9d993331f8e3a94756915f20b636d46948d751af63fb4a0b8d271a4237eca1d8f9ea89b3e04a368d0b180a5134a2b93cb20b64ef4a1354399f021dc4233946d1a864ecc9998fc71a1630145fb94431d4a158ca1c9445262e3d54a278fd70d5e095c8af905b1b6a34ac6ba8d7b287a3b24a258ec49f0351b46858c051a8635047ee8f8f1f1251346d693cb1d9a509c7aa8fd70d5e095ca2293c9282e457c6f68467180a37ec7c08f9ea88b4f84a228dbca8db342c5fb946d28b6510ca208fc31b6a301412b86af27ca51bc9b98bf31dfa32b47868ea51d5a052c7f49463262e3f5c7aa54719d5e187c8c38dfb1bc9518e6918d251a42329c67b8cf328c551be6858bf3288632b477e82b91e194f968ac8fd727c951063b884671a864ecc9998fc717e22fcc5fb8ead27c232b477e915f20b636d46708d291a5635d46bd92671fda456478682b928824cdc0ed80cd285d51065ee8ea51a4e08a4a1791871d7e37ec8a08f951ebd516ea368d0b28ae416c8af82570d5e3f5c7aa927127b550be59b8c4b17ba50bc94f546d9fba342ca368fdd1f1e37b42338f6b1a823e246d68d0b17e2510c7528ead27c22e246938d2122be416c9ed926719e233dca2d8cf319ee33c48af905b1fba3e3c6f6846728863a9475693e11712348c69294410572510aa20d3dd238e106c9318de90156424c89e82451fb1516e7c993c5140202ac6f4926327d24f748e3897128b63e7aa36c2570d5e3f5c7aa927127b54fa67ee8f8f1bda119ca218ead28c94fc6757861f230e37ec7cf53c19a46348465393c0a7b735047c48dad166e350c7a98bf31b7a32b477e9159238a3c346f98e2918962f748c3929f1efe32446d8542da85a3d6a685d3e1171236f4685926b27b631649f893e91fba1dc42338f6b28da503c654546da886342c9f08b8924d64f6c6de93591eaa31649f893e928da342c9f08b8924d64f6c62c93f103ce3dc4a20546da66e51b453393e91fba4dcc3b884671a864ecc9998dbd18b23f1c75693e11712349c69094231b6a3dc46708d291af63f0c8af926d256204d40538c7d1f3e3b247ae901702aa39cc1d28e8124921094876546da0b6457c12b86af1fad503e0b69312a7d336f49ac8f5518b235048268f8f24163e229f8d3e11712342c93593db1b7a4d647aa944327664ccc6a18fc7289e2cdc9f88fdd0ee2119c7b593e92626158c83e926d266e38a40ed929f18863df29f4d3e927e23f746de8d0b26b23d546da905b22be095c3578fd6a883342c6de93591fae3d529f4d3f11b7a342c9ac8f551a864ecc9998fc7289e2cdc9f08f0b28863384933907d27d23f0c8af93e11b7a342c6a18d7b1aea34ac69493f11fba1dc423393591eaa4ecc9998fc7289e2cdc5c4926b27b6510c7528ead24da38a4a1e8ec919923b14a20929f1d7e503c77253e9a66e076c9e68f7ca81f4504a30cef310394fc69f08b891a1649ac9ed8dbd289a4f2c9364d0b98b2336c6ee8dbd1a163f749f88d0b1fba350c9d993331f8e33ac6768cd519b6510c752946109be4cdc533940f1bda119c7b58ead1a4e3484987813528764eeaa07cdb526e6416c8af82570d5e503c7eb8f54a7e34fc49ed80dd203232a49f4540f83b63ab46de8d271a4249c4a0791c5166e04d405385c32776405c7ae8a011f221094a06543ba8763f367e68f5c9a17336c6f684671ed633b4a218ead1bba36f46a18d411a4e34848268f891a1635047c48dad166e33ac6768cd519b6510c6de908d28c2137ca3582570d5e3f5c7aa92711ba247148478daa9a174fc49ed84df01ba40649c082571eaa457c938905b238a36d49e48a67026a029c7c98f9f1b4a3d746858a00a08f0ca46d2546b9a823e246d68b37209a37b42338f6b20fa457c82d8db52792299c0ed8f93281e076c6a08f891b5a2cdc9f08dbd28d636b459b8e29253e310c7be546ba38a499c9e68f7ca81f3a647568dbd24e247147148135014e503c94f53f1a2b249c47aa8ead1a86350466d8cd519da33a49f8907d2702401c4469267238e2ff47eb86af04ae457c82d8db51fba31649e48f89026a2de405393b91b494f6e6de944328c24f749ed935928d6411c7ee93db1d5a457c82d94231ee2519c5399336a8d7095c3578fd71ea9519e8af905b0ee2119c7b58ea5121e10c49898db51a5234ac8a0868d278a0ae49b950479b7a4f6c9ac8f55209a3e3c7eb93810d5e095c8af905b1b6a)) (q (ReplayFast.packedGroup 6 0x49c49338f552702471c7ee93dd22b249c47aa8fd70d5e095c7c78ded08ce3dac25d8f931fba31649ee915924e23d547eb86af04ae457c82d8bfb17f235047c48dad050a3e3c6f693e11712350c6568ca720aa07c44cf8d9f24c637d45f1815722f238c40098da50f3e4ee2a1ecce919da45749e4932b1fba35047c48dad104e41f468593e1171250f48ac927124ce3d549c091c728a63f747aa8fd70d5e095c8af8f8f1bda119c7b58d411f1236b47938f93279e2fec5fc8d411fba3e246d68ab5050a31649f08b891a8632b46539055183a07c44cf90e51b3e159c6fa93b927dd50f69ee8fdd1a823e246d6882720fa2f7ca1e90cb188a3df2a1ecd411f1236b414288271a1636f493893c11ba14ef6785926b27ba29cc9f09267262e35047ee8f891b5a209c83e9452a4173f746a08f891b5a41f49058f7c9f9718dca02d4051f954f2e717929a9f533ea4855543b9c2e0d229f7d3ef02ad4f3e82d8d411fba3e246d68ab51a8631647a98f8f1bda4f3a793cbfb17f20a149f08b89195a329c9588d9f287337d4678cbe327554ac60f89054a41731141428827195a329c85e90cb20aa2f5432d8bdb17d6454a9f7ce311b494f665ef8285104e32b465390bd20aa2f545f58bcb27a6454a9e7d3cf0e4a148c764926320061e7c3b38da516f6433a9e7cd411fba3e246d68ab51f1e37b42338d4318b23d4c87290e70ece159c8018f9f1d9219d453d8da4a7834714a28d0bd183241528aed32b1a823f747c48dad050a209c83e8d0b27c22e246de8cad194e50bc8ae932b285e51446858ddd1b7a33b4675888d20324e0412b8f5524e245648e293dd22be3a947ee8f8f1bda119c7b58d411f1236b462c8d431a4e348415c93c11f2636947188cef1f3e11647ae93c514015146a28932b1fba3e3c6f684671ed635047c48dad050a31646858dbd1a8633b444693cf2702095c7aa915f24e2374482d9159238a4f749ea93d927de3e4aa28d32b1a823f747c48dad104e4f845c48dbd262e3c2c9358f5527ba51449c0515da62e3c2c935926727ba2fe45fd941b20aa30640f8915317b6448c6228f7c9ec707c413c4cef850a37dc0ab542f9b7a3354487935925ff4e047aa53ef88b216ac2b48f9f24c636946fb899f1c620d22995cfdd1f1e37b42338d411f1236b455a8d0b1a46349474c932b19aa33dc67993ef27924fd497f8b0f219e4384a178ea50bbe4f749f286af04ae457c7ec913d038e483489052ffa7de4f249958cd527c22e2493593dd14e63f746a08f891b5a209c97f53efa6563f746a08f891b5a2cdc6a18c591ea6342c9f08b8927de4f6c9388f551fae1abc12b8cef238e517c9ee8c4b28da36947ee8f8f1bda119c7b58f62a7df4cac66a8fdd1f1e37b42338f6b1a823e246d68b37104e350c62c8f5327c22e246de935924d63d549ee8fd718961abca3682571b4a3d8c97f4cef9fba35047c48dad050a37cc9b04f63a8ca0ae47b1532b9fba31649f0932b17e2499c9ed532ba6564f249fa8d411fba3e246d68b3720fa342c9f08cef14e64f748ac927124ce4f347be4cefa7924fd46a08fdd1f1236b455a8d4318b23d4c9f090cf21ce33bc9ee915924ce1c94a21cec90ece400a677d3f51a823f747c48dad166e31646a18f5318964a746508ec9268a400a995cfdd1a823e246d693e1171236f49958fdd1a823e246d68b3720fa342c6768ceb19de3d547eb86af04ae510c9f78ceb19da3f746a08f891b5a2cdc6a18c591ea6312ca3693c11b494fbe9ee93ef1ef9510e7ee8f551fae1abc12b915f2886416c6a08f891b5a0a144138f8f1bda119c9f08b8922ba45648e39267274e3e7c1549263133e4152a21cf551fae1abc12b915f1a823f747c48dad050a209c7c78ded08ce4f845c48d271a4245748ac91c724ce4e9c7cf8f5d140248ec9ef532b9e1649ac99553c19d4a3e3c6f684671ed60ae47c985692782504a7c0d05b1a823f747c48dad166e0a147c78ded08ce350c62c8f5327c22e242b485ab08b236949318f9f1c5651b462593dd22b2471c933899f1bee0d22a36ce2b1efe4a7c764802d20054fbe9f08b8922b24fbc8e3515da7ba312c5ef90ca99df49c4677915c9a1737746858bf728da3e04a218f2f18b2482c7c0946d1a163014a34520b9a864ecc9998fc71a16301498b8f55289e482ca218d0b180a2fdc9f08dbd22be416c6da94571a524cdc958944b2835482e12b86af1fad3cbe670816d1e5d510e7c0946d1a1630145fb8d411fba31647c78f892886482c7aa5443a886342c602946d1f023f74a3493c9019a35047c48dad286e509aa34c1e70ac64e047aa93169f0331646858bf728863e04a348cf11eaa51347aa8bf117e64f846568efd24ce4564786943904ae1abc7eb4cf1a8d23e04a368d0b180a2fdca218ea51d5a37746de9271262e45646708cf119ee36d482d915f04ae40648e28f27266e299c5bc937320a24f140558de8a89b3384a33cdb51fae4fa682d93e90d5d50e68af905b28ae29cc99b4f279be62fcc77e8cad1e1a2f746a08f891b5a461c7578f26a8d33e046a193b326663f1ca368d0b180a2fc45f98bf728863a9475693e11bba36f46568d271a423bf4a34931724ce3d548ac944f1e1a2f74a1c915f28ce416c7b89422a8733f0c6da941b1be6461c75782b926e64f145008f5d111e3792a34cce1121e) (ReplayFast.packedGroup 6 0x517e6de92711ba247146118e2925413bde5fd8bf92416342c846878f20aa3dec0f893c722b9510e6218e29253d50be6a08fdd1f1236b455a8b371a8631647a9920b1a164f845c48dbd285e33540b6856326b249b49e48f55270238a49fa90e7219e4a843b38ca11b6150be6a08fdd1f1236b455a828518b2350c7a98f8f2416342c9f08b891b7a32b4655942f01ba079c9ac8f0b24da45ac9e48f5524ce510c7eb86af04ae457c77b8ebf1a8631646a08fdd1f123abc3b3945f1d9a399c6ae8f869def439460e9054a85f35047ee8f891b5a2cdc9f08b891b7a50bc6a08fdd1f1236b455a8f8f1bda119c62c920b1a16350c6768ce919d6137c9e48ef71fae4e0435793f504ae433c8af87670ace3b947668f9f2882035277bd20b09be4f246748ced1a823f747c48dad156a0a146a18c591ea6342c6ee8dbd1eaa49c46e891c528864fd480c825722be517c8728c1d20a950be9ac8f0b24da3d549339381211e5122a2fcebf1fba3e3c6f684671a8631646a08f890ece159c7668f9f1d0a4eb40aa8d5d1f0d510e87390cf0e4a510a85fcdf326c229f44388c5928b9514e1549262a417482c6de8d4128a62fdc85f8ce11b6a416c8af82570d5e4f947eb93dd1eaa49c4a2f890f238a50bc53993371f1236b41149436a85f514c5fb920b217e33846da905b22be095c35793e527ba36f47eb8f5524e2517c8e28df3121e2f94685908d1a8250bc6d68f89266e2c3c8e98b65288e31146d5542f97ea2fcc4138285288e42f482a8ef7285d517e85f945317ee482c6708db520b6457c12b86af1fae3d549388c0527ca4f746798cf717ca342c6de8d231a4a32a4a2f8ea502960ae47f49373227a071c9069121238a518c6f98e2908b2055c6f28871111e474a677cdfb111e461a85fd453180a2fc49f093b3266636f47698d4324ce3e6c8ac8f5527ba31647e3944f217e506c1149436a17f2fc46de8ed31f363d546a193b3266631647e3944f050a209c9f08be5180a2fd45f98d0b283637cca1b88cf20aa42f48bc942ea7df196c818542f979609e2a29d20b27664ccc6de8d4327f64f745ef945319aa41f49ac8f5518b23f1ca32944f104e50bc6de945319aa4d647aa8d4327664ccc62c8fc7289e482ca3293fb27ba1dc42338f6b1a164f845c493ef14e60ae499b926d1c523f5c357825722be3e4c85f845919de3e7a9f7cc4b1b7a33549ac8f551a864ecc9998c591f8e513c4138bdf219550bea17933714e6432c6228f7ca783159c7f15453a4164fec9ee8bdf1a164f849d993331b7a350ca2993c124164fec9ee8bdf27c24ecc9998dbd1a864fbc62c8fc7289e51bc6a193b3266631647e3944f050a209c6258d0b27c236f466d932b24ce4f8c8e286af04ae457c82d8db517fe3004891936120aa2f2c9e3546f9e16515493353ef98962f7c6858dbd1eaa49c46e891c527de38a460f8c19252a4e8482a53efa2464bbc0388c1b249a41529e0cca9278229cc5ef8d0b1b7a350444693371f12515c6d6905b050a457c12b86af1fae3d549388dd1238a2fe45fd93eea7834d647858f5524ce31645fc8bfb1f8e513c142941b27df41540f882791bea2e648bc532b99b64caaa29d45322be095c3578fd724164fec9ee93ef27822f7c6858dbd1eaa49c46e88bf917f64714a378b6500e2488c92680b920aa30740f890e504f237d446791d0a8df423496e8daaa8833efc9d65453a4164fec9ee93ef2782342c9f093b3266636f46a1905b284631647aa8fc7289e209c55a94511b6a336c785907d28a6499aa28cc51189e43929e0cd0b27c24ecc9998dbd1a864f0468593e127664ccc6de8d4328ae508c62c93371eaa3f1c446944f28363c2c413828528a2499a9e0d05b22be095c35793c118b24cdc7e3888d28364d647858f5524ce513ca2dc827050a51429e0cd0b1b7a35047c48dad104e0a147eb8f5524e24f046e853efa41632a490593fb27ba2f7c90593fb27ba312c9d993331a864fbc7aa8c591f8e513c41390caa7df482c9fd93dd1b7a4be49ac8cdb1b6a416c8af82570d5e4f0aa11cdbd25f24d6466d8db4995337746de8f71203232a412b915f20b636d466d9422a8cb515c9f48fd6a7f74f845c4915924d649c466d8cd51eaa499c995cbfd28cd45767168156a417482c8ae8c0526563f746a08f891b5a4f846de93fb27ba29cc9e49465121e506c1149436a8cb482c995915d27f64f7453993c9057230147ee8f8f1bda119c7b58d411f1236b46ee8dbd20324e0412b8f5522be3e4c938931728ca11648e28f9f111e50da9fdcbf11a823f747c48dad27c22e248ac93e524ce3dc448793c9238e4ee66f99416a4174574995920b1a823f747c48dad104e41f46de93b9282e37cc8e2944724e231147be53b9a7723f747c78ded08ce3dac6a08f891b5a31648268d0b1bba36f49e4890f1ee240649c093e504ae3d548af9271238a4f64a1b93fb1f26223c9f7520ba2ba2fc49958fdd27c22e249ee915927ca499c7b8890f2792482c8e353ef88b23e7a9dccbf11fba35047c48dad104e41f46de8ed31f36511c6228f7c9b3f18dc7c9543d831a3f2a905cd411f1236b46f99416a77b3f84949515d9a164f845c48dbd22ba4f249de8cd526b249ac9ee926d14e6482a9ded15d27924f845c48dbd277a45749e4943d14e633a4676932b1a164f845c493dd22b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3da6212909b1ed243daa48cfe1222a523e72e907ea91b12942d39424a91738c40ab54898d1a442aa43cbdf0572432aa42d3d10d1a4422a41d3e119aa4f748ac926724e239dc6a08fdd1f1236b459b907d1a16332c4648d5f125651e4a098f7d1cc60b4c84793b11a364e02a40cd411fba3e246d68b371a8631647a98b5512a64e046d28c4b28d951fe80184e5235151f65ef8cd51a823f747c48dad104e41f49f08dbd1efa471477b9266a8f724047ec5479999623249ef9477a4764ad274bcfdd1eaa49c48ac8e9727b951d625285a721113a5e7aa8dbd1d2e4d62a39ca5f15ba4222a37ce7120fd51167f58f7a9d2f3d546de8ed319aa3e6c6a08f891b5a209c8468bdf1b563bde622920b82ba448aa34cfe120fd3cbe6de92712389509e93187632071510682a8e8d2235342e6859441284e37cc7978d4327664ccc62c8fc7289e0a14a3494652416505c99b81e726c232a2797d441284e51a49058c0517ee342c9d993331bba350c6a08f55262e158c7978ef728822fdca348c051eaa4c5ca138ddd24163cbc6f98d0b050a4d8277bcdad1f12316499b8fc7280238a46f98bf1161e2f948c5907123a6486477b8ae70b713bde05c844310e2510c95090cf21c20d2465086411dee2e7474b4ef79d62314414c5427a88251a4602920b284e3d5477b8ca91a864ecc9998c591f8e5114a3293372876513c59b907d282e383c94f8c431ef94d1e7f48fd9268d50ee5fb8ceb9fae1abc12b915f20b636d46ba8ceaa8d351a46a08fdd1f1236b4a20943b1be6505aa1dd4691fba35047c48dad156a350c62c8f53288230149058d0b284e3d5477b938127ea2c3c8709121966e505c70b8e0f253e4a8461a8ca1271a36c277bd3e11b7a05b4a0d54699fba35047c48dad050a5104602920b1a164f24a2294691be638a40ab542f9c6e4462a20cdbd28824d6483e8f7d20fa4f846de94411e16482ca178ef7195205b49338b8924da1dc42338f6b262634649ac8f551a864ecc9998c591f8e513c0c88d0b28623d6c73893a726e613fc890943aa66b02a40db83a5283d3d8e5fd8bf922ba41546fa8f629f9713fc68c8e711f954e9e5fd8bf9050a4ac4a1c82789def3bdc6de944120fa3df49ac4ef79b7a51049f08b8924163c2c77b926724da38a483e8ce1285e4d647aa8c5928ca4e9c99b8d4327664ccc7e3944f156a2cdc3b884671ed6342c62192eb1efe4a7c29a86331fae37ac98486af1cde095c8af905b1b6a4c7c7528d1d1eaa350c9d9933318b23f1ca27943109763d6c7c98fcb8f1e3f2a77bce9928824e9c9058cad19563484603913b029e091c91d8cc90efa357c837920099d735eca055429a852519aa29cbfb17f24ac413c8df526c14e9e9058dbd28824d647aa8d4327664ccc62c8fc7289e2cdca22942f03ce32a49f08f0b0ac6499c71482851a164e9c75f92a1183641529d3cdbd28824d649059445285e079c65493e11e16158c9338cc90ee2119c7b5931307da342c7aa8d4327664ccc62c8fc7289e357c142877108ce34847eb86af04ae457c82d8db51a5234ac8378ef3103a45049d390551f3e267ca2953e39b7a35047c494571b5a416c59b915f04ae1abc7eb93e31eaa423ca24d27123895106a17920b01ba32a4a20944909763a94675907d28063df2675d4491d4a510425d8d4327664ccc62c8fc7285e482c06e8ca919d633b46de92f924e237449b991c5265642346d58e29211e310c4919409249a3bdc1b68ef328253fa63b884671bba3fa47ec9334a80734746de93e119aa3d549959267238a38a4a018b371a864ecc9998c591f8e41f43b884671ed6310c975929f1efe4f8c29a86330d5e4c2412b8deb1f2639bc21294311eb650ee3c79404a8935104a178cdb1a1651247aa9403156a51446da905b22be095c3578fd6a893350c9d9933318b23f1ca20942f241603746548d0b1ba2508c82d915f04ae1abca2f94492801517e6de9271238a38a46e892f928c6517c94f92a121ce30d429e8c1b02821d0c4708fe7249a1d9ca1d8f18a8c7061490c874321ce433c39287671fcd5126905908d1fae36f47aa9271238a2cdc06e8ca9211e36aaa20d42f2416037465484df1b7a42346a093371f12515c6d6905b166e457c12b86af1fae3d549388dd1238a423c6d5542fa7c22e246de942f28824d64785926d1fba3d547eb86af04ae457c7528f8f1bda119c7b58d411f1236b459b819120fa482c6918d2528923acc32084bb1fb23e4ca318cf719e605b489e9381038e4fd47148ee7253e311c7ad878f1dfd518e68e907d195a32ac8b4916b24023c84123913b1abe518c8908f7ca8c7350c6a090a9213622740db8d80a89335047ee8f891b5a2cdc90593e12792158ca349267211e5122890ceb50c6e40447ad4ef7a11a348c6908ef721563ad431b90111ef5510690584df2792037466a942f1fba35047c48dad156a2cdc62c907d1a164f846de894b28824e049fa90e128be308c93391c51c524a7c6218f7ca8833f746a0942f2416137c9e484bb1d4a3e3c6f684671ed63e246d68b3703220a146de8f5524e237448e2908d1b56482c68e80dd19d633b473b8ddd211a348c690908f2032095c7c98ef72826357c16980d527623e8c72790ab1ef63ad48084c23929635047c48dad156a438459b8d431ea64d8c6118ec9254218948018e112719) (q (ReplayFast.packedGroup 6 0x37cc8e38e971a823f747c48dad104e5334a4954cf9fba37447aa8e971a823e246d6882727c22e24a678d5f1fba31647eb86af04ae3a5c6a08f891b5a342c6a18ccb27ee4e0468d94c71a3633548af8e971a823f747c48dad104e3e3c6f684671a16329c739907f001a1fb491d923f21263b8485294d129863f643208f2717be3114a624f279d5a33548af8e971fba3e3c6f684671ed635047c48dad27c22e249ee915924ce4f3c7c98f27238d5346790915f1d2e3f747c78ded08ce35047c48dad104e4fc47cf94d117be311453990caa9a33a5c2b38cd51abe35047ee8f891b5a2ad47c78ded08ce4f849ee915924ce53449f08cd527ba45649338e971fba3e3c6f684671ed635047c48dad171210947c9862d1e4e471aa68d09b1d4a52faa63cda529623b3424c94912586397c73394c720fd533e93593dd17be311453990caa99b29cc9ee54cb9d2e35047ee8f891b5a2cdc62193f5253d53269f08b891b7a029c93654c79dd64ae2a62c9012185530e6658d5f1a46349469083b31d46242c44e94c189324222a5fd15f1ed606341d98f931fb218b418a90e4a97b3a5c6a08fdd1f1236b459b93f5253952ee9339158a9631d9c63a8b7b29614fc66938d211c963a0488953f799aa3a5c7598d411fba3e246d68b371a8631647a9904d27c24fdc62193f524ce4a748ac814527ba3b249a290029ba33a5c6a08fdd1f1236b4413927122b24f746e88bdf14e64b7274bcd411fba3e246a18c59279252bc74b54b19c6e46a2a55cee70af152de7428f869d2f35047ee8f891b5a3a5ca5b8cef1f1e37b4233908d295652dca588ead27923a5c6a08fdd1f1236b41428c5920fa350c4078da529163df493854ab9f3e457c12b86af1fae36aaa5bd4b127923a5c6028d411fba3e246d68f8f1bda119c6a18c591ea6342c6de8be5296e3474a5590991d9a31f4a258ec90ab652e49f8915f04ae1abc7eb8f5524e24712a5cccc912563b94a30913ea96f35047ee8f891b5a3a5c67788271f1e37b42338dbd296e3ab474b93c91fba3e3c6f684671ed635047c48dad050a209c62c93e11712350c40784591b4a522c9388f551fae1abc12b8f93296a471c6f98e3102ad52de7cf915f04ae1abc9f28fd729263d541149271286e4712a5ad3dd0572524aa45cdbd238a37cca4554b1a79224ac74b8fdd211a52c48af82570d5e3f5c6d58c591fba4f2474b892b2962457c12b86af1fae3d549388d411f1236b46a18dbd296a347484c8ecd28964712a5ad3c912563a5c5fa8bf31a823f747c48dad104e2f94a58915f04ae1abc9f293dd292608a48c38df904f2311432d9122a96335047c48dad19de2f947c78ded08ce342c6938d2127e252c47cf54afa95e3d4aa59d15f207740ec7eb54b1a2123e547ae5445a88a3c6aa56d1091f0e28baa54ca2f1aba39f47c34cef97ca33baa49d3dd188a511ea2393dc9d2f4f2462c8fdd20fa350c6a08f891b7a3a5ca4993591eaa52a4a469381295a3df2a57ca5f15ba5092a56cebf1a823f747c48dad166e350c62c8f53188651b494e8da5028a0cac764549d9d224a02a54cfdd18b236f49ac8f551fae1abc12b915f1f1e37b42338f6b1a823e246d681051a863d4c6858d1d115233246af94a918b23f7483e8dbd26b2342c7be88a91a3a3d547eb86af04ae35047c48dad166e06446a18f531f1e4f845c48cad1956310ca368da5285a1a348b4909922e6156ca4e910aa9534e04a548ead295642647668c7d1d92257c948800d206648ec7908f59226e3b9484d8aed0c3e3ad43d194959fb252547cf54ab9abe33244548d1d1fba3e3c6a18cad1a8232ac6928d21194e45a48b5903324763c8491f91371df24524944889d1b0152a66af8cc9115234746a18c591a823f747c48f53295222a468e8fdd1f1e32b46558ca722d2339c8198f21247e15e489b9149294a442aa54d0991d9a31f4764855b294f257c8858dcb252150b66af8d1d1e42426c75a8239285952961219288a9470ca46fb8156a9433b5c948549da93a49b2a4fd49105a55276756915f1fba3e3c6f684671ed635047c48dad05f22cdc6a18c591ea6310ca218e2928da3dfc6d28ec9101e15a48018f9f1f2632446fb949b954a3fbaa4cceef2212399c13e94979ede42027c0cd1d198e39dc4648d5f28f23e0477254959f260914a44caa521a94f666ca910aa9273a5c6638e772792342c6928d211a3a22a44648d5f28f2242c7c0ce6329074ec416954819dba4422a3ecd411fba3e246d68191211a1e3c7bd8e2d18823caa74bd3c91d2e4f845c48dbd28fa5204a398e972906335473b8fdd1fae1abc12b915f1f1e37b42338f6b1a823e246d688271a16332c4648d5f125651e4a098e6305a63bcc9d8881d187a346c884948727023ab47c08f92a9033c2c93593dd29024f747ee8c591fae1abc12b915f1f1e37b42338f6b1a823e246d682851a16350c495949320b63e3c6f684671a823e246d68d0b27c20ae49ec93d51d5a235c20d92671f3e498c30f86612039524e7c9949327ba35047ee8f891b5a2cdc6a18c591ea6342c9f08c4b1c5251b47bf8da528aa3b242b492670ab64f44a445493a702346ca498ead08b215a47cf8da51bee522aa49cfdd1f1e32b465593d122d24f44006868d252233fc885547da7c22e246de926d1e5e4f845c4947d238e4f72a46d48d1ea5) (ReplayFast.packedGroup 6 0x3e246d68dbd27023d549389359282e37cc8e24d859ba23a5c6a08fdd1f1236b49f08b891b0a29cc4a593dd27e249aa6c2cdd1299e3afc74b8d411fba3e246d68b371a8631647a993e1171236147aa9381293e49ac9ee8c4b28da4d146d288511d9936166e88e971a823f747c48dad1b7a49c49ac8b0f286e47126e8cdd1198e39dca678e971fba350c62c8d411f1236b468593f91a3a3694a588ecd1b0e361477282d32762398c88a4dd19ba23d549c093f720fa3df2a3ec53d1d914fe642888d92111374674b927122b24f74539908d180a374466a8dbd1da63e6c9fc93811b55533ea67907d1efa3a5ca3e8fdd1a8248bc4a58f891b5a36f49389359286e47129f8d437238d48be7ee8d411d2e357c7c48dad18b2342c6a18ccb245e346c9f8902720fe397472f8e731b4a52c47668499298d4fc6a678e9728fa29cc83e93dd22b23df4938522fa99e41f47be8e97299e51f47ee8ccb14e648bc8ac93dd27e24fd466a8eb31f1e37b42338c591b7a3b4c8468f9b1b563f5c61186af04ae457ca658f9f15a251aa9f8d08d270236aa917d4cf20fa3df4938547da99e41f47be947d245e533c9f854d3862a4332813c00d2476346466a8cc91d72409a9f8d07d1efa33546de8ed31f3649c484693f104ae1abc7eb8daaa45f533c74b8d411fba3e246d6907d1b7a3df4938922f1fba316484694cf1b563f5c357825722be41f47be927122b24f746af8e971f1e37b42338d411f1236b46858dbd1da6350c66a8ccb1f364fe47b88d1b29a63f7484694cf1b563f5c83e8f7d24e245649ee8dbd1da633547cd93f91ee2346c66586af04ae457c6af8e971f1e37b42338f6b1a823e246d68ab51a16329c739907f001a1fb491d8f21247e424c82b90a5279e530ca6e8fd91f3e0c54a5f90e5213632747b354d39b4a52c4a698ecd1d5e159ca488f04a45f4d64587943723893c1696194c99d0a3e7a9fcce971a823f747c48dad18964fe2a47d26b27b951f66a08fdd1f1236b474b8dbd24e24d64a0b8df32389527e55a8b0f22424332a60c72b258953766658d271a422b44a48854d1eb932766de8adb238953465bd8a7b1b61533e74b8d411fba3e246d681911f1e37b42338d4318b2342c84694cf297a5344a0b8cef1c1e37cc64e8ea5097653747ee8f8f293e5302a6ecda529623b346ae94dd199240f47cf915f1f62095c7e586af1fae523ca3e54dd9fba3e3c6f684671ed635047c48dad0322377484690192702537412b8eb51f2618dca644c9da9a23a5c6a08fdd1f1236b4a0b8e0f1c2e2c3ca5e94cf1a3a0fdc55a8f8f1bda119c6a18c591ea6342c64e94d11d2e35047ee8f891b5a505c6f994bd299e34747c78d0b298239cc83f8f05001a48bc8198f211e4d32766d294b120063b347648e791aba29ec7dd90cd1d5a1cd44638c9d21ea3ad4a068fe129ba41fc72d8cc92761503668e84ef06c2503484d94db1f6140f6742903d0e5648ec96054dd9fba3e3c6f684671ed6377480c938104ae51f47c954db8d2a3f62a6ccd5d29af39f496954c19b7a4e047aa92712389523e75a94c99ef6310495454d1a97a3f746a08e97299e3e3c6f684671ed63e246d6819118b241f46a18d0b1b7a53449ac8f551fae4e043578257299212ec7c98fcb1eb6527c84f8da4a9933f7462c8dbd29a24d647aa8fd70d5e095c8af94bd2702350474b94cf1a3a3e3c6f684671a863e247a98dad1a1653247ee94bd1b7a53449ac8f552702533c68e8f8f1a1639cc83f8f05001a48bc8198f211e4d53266d294b120063b347648d5d29923abc2b38f9f1d0a3e1c96181551fc2523c9d6549f9a3a39cc83f8f05001a48bc8198f211e4d532674b8fdd1a823e246d68ab529923eea793cd1d194e357c3be8f592136109411c8e44a9a33f746a08e971d72533c68e8d4318b23e246d68d0b198e53447938ea5293e331c66a8d1d1ce641fc006923b2981527e6d294b11d9a1264a4f8ee49e4f5344a678cc71fba350474b8d1d1f1236b462c8d0b1a863c9ca6894cf198e335475c8d1d1a1639cc83f800d2476409a793cda529623b346ae94d31d5e3c9ca4892c30fda535672f907ea9a73a5c6a18c591a823f747c48f531b5a52c48018ec914f6335455a93e11b7a3eec86680a70e4a499c8e250278efa5306772902729813c9e7578767259e3b347338d5d25a544067f58f1aa0af3abc2b392cf1c963e7aa68ccd5297a533c7ee8d411d2e3e3c6f684671ed63e246d6819118b2342c6de8ed31bba42346a190192702095c7aa92711f364fc425d8f9328fa109431b8da5213e3deaa3ec77d1abe3d549388d1d1b7a426c1b08ee71eb251f48e253f19a163f747c78ded08ce3a5c8af93f11a823e246d68ab51a8631647a994d10efa457c82d8cc71d2e3f747c78ded08ce35047c48dad156a350c62c8f531a164f3ca668f9f299643947588523062a498c7ec910120ad53466d294b120063b2453d872521994fc66638eaf0ace3b947cf82d31c96445282bcfbb1d9144064fa9101113a02ac8499056a99b392c56894cd27e1531e7c392b8a99b44542a653cfa2be3a5c7ee8f8f1bda119c7b58d411f1236b46de8ead279e3e4c9d391c4a99736f409a91c4a97b3a5c6a18c591a823f747c48f531b5a310c9fa94bd299605147088ec920061d9ca1a54cf9fba350474b8f891b5a4f845c494cf282e))) (q (q (ReplayFast.packedGroup 6 0x3ab4298910b261250b434650bf95ba297ca0a4db1a99e32a462193ff1b7a3d5493893591b623384a678cef27762f947aa9271188636f46938d211992187c9ef80d51f7e3d7475690bf238936c699b8db1289647126d8cd411f12350c59b8f531eaa49c46de90031d923dfc71491c4a8e73b6494353eb97fe519a9f2d3e1171249ac9f28bf727d54fe66de927126b24564a49549f9a864ecc9998fc727fe533c98b907d1eaa519499b949f1ef9511e9ee8c4b288d4fb6a678db520b6457c12b86af1fad4ff69ff907d1efa4c5aa4fd3ff299e1dc42338f6b26262cdc4138ca91a164f846de8c43293e533c65493ff166e4f845c48dbd17e2423c936549fa4ce45647858be5292651c4a528ebf12a62b7494e929f028a38ac7649016a8e334a46da9470a94b332468e8d5f1256329c9ef94b905a6221477392091ec244dca5291489f43170c11b89751f414ffe9ff949f299e32a49fe8c59299e30149fd8a7327ba336c4a58ebf19aa342c9d993331b7a3b4c6a18fc70c4a4fb4a6786251a864ecc9998fc712963afc9fc93e9188651ca9f6c5c3264e4fb47aa93f927863e6c80b93e927764f344f08e3b0aee486491491d50e864d8c8d353fd98b24ffca4f8ebf19aa336ca678ca91a164ecc9998dbd1da6350c7e393fd1b62422c6d894cf1952527c9ff93fd1d663afc66a8d4128523e249f3508b8b864c9c9f690171eaa38ac84593c31f364eec4f08e3b219e518c3a1929f254230d429e8f19191150a659b94cf1b7a3b4c6a18ecb1ea63694a1494b11c563d5476692a11f3635bca3e538d98ea4e326d8d3f9293d4ff69fe93ffa93e533c9ff8ca8a8e72cdc94f929d1c2238ac0a291a926114eb622c901ca7ff3afc66a8cdb299e342c6de8ed31a86350462c93ff275a51cc1148625266e3e24a328dad1ea63d549fc93c3166e3e6c6d293bb1c5638ec95091a90a7a36c29d6cc591a824eb47c49473266d4ffe62c8ebf299e30149fd8cd519b6342c6de8ed31a8635049ff93dd28e64cdc7c494651b5a3d4c7aa93f927862cdc7cd8da5277651b47158e3b186a4a8429e947f1d914ffe5ef947327fe4cdaa4fcc59293d407e3c7901ea8f3248c9268348a93f350c9d993331f8e335466d94cf1952342c6de8ed31a82527c7c49479266e4ff468e877d21164f0c9dd9411173212eca4c93e92242500c993940124e23e6c9f191c5030a15dc90c813523c6473c3a190a126ce3a9aa08d3b32666527ca3c8d411f124cdc9fe8d431f8e3014a678ca927ce4c9c9f6940128214fa683e8cd51b7a3b4c8468dab1efa517e9958f9aa8233d54a08945ea7cf336ca678d0b27864eec99b8cd519524f846de828527ce3d549959267238a38a46fb813502ad4f0e7258ad128ed4f9e59b8cd5299e32a46de8ed3211a3e6c9f1932b1b55422e66d94cf1a163abc2b394771c964eeaa08cdbd24e247146658c0519b6533ca08813515a24eeaa3bcccb28ee3b929fed4cf180a4fec65493dd14e62f7c6a193b326663f1c66a8dbd1da64ff4625882721954ff699393ed28023d547cd93fd211551e66af8ccb299e30149fd8cd519b632a46858f8128f2232449593dd1cce4f7c4428ef31f0e2074844913f141e3fa40a593e71b6a4fa49e15121988641f466a94cf27c236f459b93e31eaa4cac93391c51c524bac6f594311eb618dc3c78e6d280952663b884671ed637747c9931926e5514e63a9330a7c736f476992711f36423c8e2549fa99e33546548dbd1da642346a18dad1d9650a459b8f551f36527c9f19307279a36aa9f1cccb1d4a533c6a18ecb19aa36f476994291eaa3e6c9388dad050a342c6928d21275a4f8ca299336a93f350c76594cf28523d54654949f29324c1c9fb9120a93f533c6a18ecb19aa36f476994291eaa3e6c9388dad050a342c6928d21293e331c9f1933706fa514a9d6ccd51b7a3b4c6a18ecb299e50a47aa8f9b1b5a30149fd945527b944866638eb3180a336ca678ca92822517a9fbcdad19b6350c24c8ad11d9a4eec63a8e3f271953369dd94cd1b494c1e7a983bf0c664c1aa4cccd51b7a3b4c6a18ecb299e50a47aa8f9b1b5a30149fd945527b9514e46494531b4a4714a4c8e2b198e2cdc1428cdb299e342c63a802d1c6e46a495084e518364eec7258eef1d5a4152a4ccecd1df2403c1698e672229514e464837d198e336ca678d0b1b7a350c6a091c51c52514ca668eef22124eec72e8e671bfe28bca4c8157201e36044fa897120a1514e7569452a7c7350c76594cf285242346d594cf27c552f66238e271efd527e66a8dbd1da6350c76594cf28523d547cd8dad104e30149fd93dd1896501a74bcf53036e02a4a124d859cba4b3aa67cd411fba3e246a18c59299e361474b93b326663f1c6d681b7266a4fc6a588ecca76b1cdc9da4dd1836e02a48444d859b0a374474b907d1b7a4fc4752894b0976527ca5e862527ee3324a678ebf1d2e35047ee8f891b5a0fdc55a8b371f1e37b42338d4318b23d4c6918d21282e33bc8908e171bfe383c87091a925423ab48018ecd1d92361c4288c9f1dca369487a80d51d6a3e8c7df90f7275a4d929fbcf7d26b1527e74b93f1129637447ee8d411f1236b46de93811eaa49c49ac943723894fc67ee8c591b7a37446a08f891b5a350c7a98e97299e3afc9f8949f26b241f4a5e8f7ca7e3374474b8d411fba) (ReplayFast.packedGroup 6 0x3e24a328dad1eaa209c9388f9b280e3dec74b8d411f1236b47c794b49fd33a9466a8ce1299e36f46a08bdf04520ae40a594991fd252dc6708d4327664ccc7e393ff1a16348c6928165285a059466a8ce127fe533c68592f91eaa346c9d6948b28e150b668d8d5f275a41fc9488e5f19f6257c89e8fed1dda4b1aa5bd3371f1251946d68f5524e24d64a1b91c4a58f1494963548b97ee51329d6cd5f1a86350400687ed1fc23c842bc9149227e227429291c0a8e341f466a93ff1a164f845c48dbd20fe39c49368f5b28623df297cd4cf1a1636f497c935928e233bc9d693baa7b7533c6708cd527ca4f746de944f1eaa4d645ee92710b86342c6938d2127b62d940388ddd28fa49349dd948b1eba0554770881d2212443452a855b296e3fb29edccd5289e3d5484693f91b55522e756880f2916405a9f6d4cf19c233549f293dd17be209c9f693e727b6432a9f6ccd5104e42347aa93f91b554f6e83e8c451ef93fe67fc909aa03b3004a2653d5a99e4f846de8ed327aa209ca67941927ba407498b94cf28324f745ef907d1dee3df29ead2671f363d54a3293371ed23c2c1149437238940765ef94cf104e3bdc9f454b5a7fe39c441394cf1a16346c6af94b520fe0034790909b203a36f49ea91c4a03b18dca4c54079892501aa5ad4cf076652d2a2ccd4327664ccca2c8fc6a96b3fa42a990bca8b33da498b8f55289e3da483e9317104e3df4a67941927ba4f846de94bb1e16499c5ef92dc9ed34ffc68d8d0b27bf332c464949105a64f7aa49cbfb17f22a946fb88d723a24ac413c5419a7c24564a0c93faa9774f845f894bb29253776a678eaf0c3e474c6fd93baa8770d8484d4ea39a5234ac89f53fd9e06426a9ffcc5927fe533c65493b3266636f46a18fc727fa3a8c9fe93ff299e4f846de943b17ee505c6f98ddd289a506a6eecddd1b564232751d44f1eaa4d645878d4327664ccc7e3944f1eaa49c4a009327211a3a8c5878be51b7a15dc8e98df323893a8e6d5933b97ca310c94f929d1c22383c0a2907123123f9c675cc75236150ee6ee93ff1b7a4d6483e8f7c9bbb2cdc9fe8d4327664ccc7e394cf195236f46218ddd282e383c6f9929f28763d5493891c49bbb533c17c8b3727fa350c9d993331f8e4ffc3b88d0b27c22e246ee8dbd1a463504692935924d63d546758ce126763a94539894b0c824f747f48d1d15da2e646649137289a1fcc5d3903318a64c647768ef322be3a8c89e8ee520b636641ab917324c61cac9dd8a7721414ceea678dbd27fe4d647aa8d4327664ccc7e393fd166e33ac9f08b8924d632a46218ab5104e348c690944727ba347499d93e117124ffc9358827299e32a462194470efa4f7299dcd5f289a3144627931f219a3ab44a88ebf26164cec7b49498a6774f845c48dbd15b649b2a2ecf5920e741cc84d544797be432a5ffcbff289933ae6de93ff26b23d5478594cf19521dc42338f6b27c24c4c9338ceb27994ff66a193b326663f1c9fe944f211a36ac6a193b326663f1c9fe8d411b5a3e2499b8c8927fe513c7aa931719c236f49ac8be5264e170ca2394cf1a16517468e8229173242647f68ec50ab652e430f93bb1bf638fc83880850bfe4ceaa2ed4cf19524ff46de93ff1a864ecc9998fc7289e3d549ac945d18862f949389159288e4f741148b99238a2fd45f98df3231e448c92a9458a8ab48648c54db1a8623d6a9fed3fd288e350c9d993331f8e533c6d88f5528ca4cdca2a8bf7289a350c9d993331f8e51549ff93e11b7a08a4a1b941a9b63533c6548827288e3a949ff8dbd24e24d6498b915919c24f9c6d893dd296a052ca4c8fe9203a4f6c99b53fda1164ff2a2acf55299e32a462182f9166e06449ff93e1171236f4785926b28aa4f7468e93ed19c241f4a1653ed9eaa533c6548b3727fe1dc42338f6b1a164f849899267279a3afca528d2927d951569ff8f55299e32a46218b37104e38cc5ef945519c21894a3f92951fae1abc12b915f20b636d45ff8c012246196c3279410a8ab4f845c493ff24d636f478594cf19525154933541184f238048c9547fa7c22e246de8e2924d9407667094cf19de4eec6858dbd08b2059480e8eaf286e47129a1c6f317ca38447079343231550a67149294a7cf33849f3549f86fa33846a18d411a4e34946908f5d203a28047df855b24763be48bb54479a864ecc9998fc727fe533c6548dbd211a3504a23949f2852422aa23cdad289e3e247aa933726b24c5c6d58d4327664ccc7e38c8919c22f94a278f5524e2456499385c3299e342ca2e94471a3a22a46af90991fda3b142ad86f318ea52e430f93bb1bf638fc8c590711e3202142ff802d2676405c55294990ad21094885946d9de2426aa3ec88f1bf6474a644cadd14be3fb2a2ecc4317ca350c9d993331f8e513c7aa92711b7a20645b2945d2389422e83e8ce1299e422c7be93e7a5f2519a845cdab211950a6a4f8ce11a864ecc9998fc7299e50a46d89465266e422c68e94cf1952310c83e8ce105f22cdc0c893ff27c22e246de942d26b150a6a678ca918864ffca4f8ce127ca209c9ee8bdf2195422e5fb9466a85b49b471492eb1bd63f5c357825722be416c6da942d286252647ad878f1cda50f2a16cc81190a42fc6428c81189e314c4548d1d20fa3384a678d0b21323b14764855b2972187c9dd8aa52142)) (q (ReplayFast.packedGroup 6 0x533c6858dbd211a35047aa927126b22f94a4194991df2533ca41949928ee33847aa8dbd19aa4d6493893e927fe501c6858cef277633248e2944b286e40f4757933708b2527a77cc5c31b5a3e2499b8fcb16aa3dec6af90991b563fb476291c51882257c3798df31c5a4a448e9800d03163c849d653c7a48a377661392e4a75b4a6c75a909aa90736f4a3b8cd51eaa4d649f48ce127fe501c68c8d4327664ccc7e394cf1a1635045f294831b5a3e2499b8b551abe42647f6895f0ab64a44a5c93ad001a3f8430f8ddd268e3c842bc93bb075a426c8858aa51d6a3ab412290d4a90736f4a3b8cd51eaa4d6493893e927fe501c68c8d1f211a4714a1b8eaf1b563324a188f7b1abe504c7279482a07b350c6a08f891d9a357c74b903c9cab2b6c72a53e98efa501aa52cfe12585511e6398e40a8ef501c6a193b326663f1c9ff94cf27c236f4a3b9447262e41f47aa9465289e529499b84bb29323f2c7ad941b28623df2a52d447294a501aa23d4771a864ecc9998fc7299e36f47699447097652649f4944f1eaa49c47cd91c517f22fec9e353e9a99e51dca2384bb293241f4a038ea527fe342c9f08dbd1da63f2c9f490271df24cac9338f9b1b624712a23d4071a82511ca0394cf28463d54a328e49266d508ea038c05299e36f476992711f36508c82d915f04ae1abc88094071a1636f46a08f81266e3e248e294cd274d511e6d68f891c924cdaa33ccdb1802519a880d4cf29324cac0c893ff1a1642347e58f7b204e4ffc6e88d19299e342c8468f4920fe4fa47359100a8ef350c9d993331f8e36f47699477289e3d5493893171f362fe45fd9447238a4f1c6de8d4327664ccc7e3944f1eaa49c48e294cf2932501c9ff8d0b204e2b6c5fc8bfb1a864ecc9998fc7289e170c9ff94071a32342c84693cb276a39c480b8f7b10e63d8c76e8e54a78f501c6a193b326663f1ca2793ff1a1642347e58f7b204e4ecc9999327299e336c6da905b22be095c3578d431f8e170c9ff94071a32342c8468f4927964ed473590171e36029c9e38a7d242e3fac9f452318ece38dc5bd91d49dbb496437053b5a7fe342c73993b520fd395686a90d90bee24f413c5447a8ee350c9d993331f8e513c7aa93171a8236b47c493371c92501aa3bd477288e4f846de8e55280e533ca3b931720fa36f49f0944727fe3df4a0d8edd286248c272ad2671e162c3ca1b941aa46352647e58f5aa113310432a90589df3501ca6793e91b7a3b4c8468f5524e23e6c8e28ef928623dea77cccc727fe346468f8d0b1a82393c7388ef92026375c8448d6521093be6a678dbd0f1e471476e9498a8ef501c66393ff1a32347c6858dd1204e357c3be929120fe396c72e93b128ee0d8424c91491b3642229e3d0551c460f949e381569dbb2b6c9d35447a80e533ca2393171eaa519499b94a5a99e1dc42338f6b26264c5c7aa93ff1a162d54a528d291b6a416c8af82570d5e3f5aa23d407299e511c7aa9465266e4ffca3a93e1299e4cac9338cc7180a0a1468c8d0b1b7a34946908ca706fa2324a4094911dba44fc8e28ead05a614cc77c90891b22365494887ed173e4b3c91890911cba37fc72a92b302ae449c7118deaa77f4b3c5d34e499a163e02a23cc05299e36f47698f9b2846416c8af82570d5e511aa66cead280e331c66d94cf1a16350c25188d72999511ea67932b03224ffca038d191a1642347a48dd127d2409c83f8e711cd63dec7f58f1aa7f336f48468fcb1ef640448e24f69819220f40bd90d0a80f533ca0c94071ed229cc9ee5419a2b24feca0c927117ee51347aa53e5814e055a7b4d4cf1ed2338466a93e527ba501c6a193b326663f1c6de8bdf27f2209c5b2944f1eaa49c49ac8b0f23a637cc8e253f9a99e3da49fc93e719c2335483e8f7d299e4f949ee8c45288d4fe67b48cd5211a3d549fc8daaa797346c83f9013036e3fb2927cdf90bee4f566f8918ca9770f9c81f4f69a99e5064a038d4327664ccc7e38dbd1da635047b494cf28324f745ef8d4327664ccc7e394bb299e50649ea93dca9774c5ca5d907d1ef93da62e18dad289e3e247aa93171f364f745ef93ff299e342c8468d231a42329c68d8d5f1ba23da440c9217249e52640c691e91ef631249e5909b06c228549038fa31c9242aa8f4cd1b1ce218dc7fc907ea49f488c05c8071249e49345b291cb0f5647a45fd8ccb19b63d549388bdf1d66533c9df8071249a2d9466d94cf1b7a392c9dd949323894efe9df8eaf09322b4476293bb18ea2a9431685a321a643940b48f9ca77f3d5493893ff1a1636f484692cf0fda41fc73891c5277e3d8c7bd4f69a99e4b749f453478ee2119c9a34fe9831a18dc84d53d597be209ca6793e9188a432aa5dd4cf28324f749f08dbd262e3d54a27882729764b749ab53cba11a3ad431b84251ef64f2c80b53db8e6a29ec87353eb99b64faaa03d4cf280e4f6c6708cd527ca4f749ea94cf27b6338466a93e527ba501c9ff8b551fd14f5699b8d411f124ffc6a18e971fd14f6e6a093db266e3e246d6940727fe350c74b93d4a7b7350c9d993331f8e4ffc9ed944f1eaa4c5ca3a8f68a7b7501c9ff8b5527a9501ea038d4327664ccc7e393ff1a824f6c9f69406a7b736b47c4933727b6516625285a71fd9501ea67941927ba4ffc6de8ed3211a350c6a0940727fe2d54a2c5407a66e) (ReplayFast.packedGroup 6 0x3f1482990252a6641a435b8cc9166e4be47fb8dc9211e412468c80dd22422e9c61193411bc954ce6fa882717be3114a995535a09a3e3c6da905b22be3c4c5e28d731cf235c46458d651f8a414c7838f4924de3b4c8e1934d204a37545f18df52a6a41a46648ec70efa347459b943926e61adca98853f1dfe005c77390851f4639448b8834b10ee548485555359bea2f8c6228ec7104e54ce8bc94e117323fdc8658cd50e5e51d2a98cbc51e2649bc769934d1baa1adc6648d651cf235cc97c8ff71b92423c24c90491a320374890952f974e421473192cea8db254ca369140a0b3388482c552d8cd6426aa95c1e30caa4aaa85fcc85190242faa94c52529ad41665459058aa4f48a405c552585460c6c9b755238a5212749b755219d3645e2a8fc8cd108a47629f4cc451d4a16fc9f4551d8bb61954955551b8252027c9ab5519a4ce2b547854ff99ff24a4a9cbc8d7272d545e46b909ca81f0374a0755159c62544e0ab8ac115f554466bd8d751fda543e82e8fdf1afe35f47c58c591f8d4fee21593fb25d53e1664393271f0a4ca493454ed9bfa53b2a86c42322f1542e3b884671ed6541c6da8ce319ca40949a695051ee61abaa84cf730d5d4d369a68bbf1e21541e9798f551fae3dcc35755059da653fc5fb8bf11fae36d47aa8ce11f35540e62b8f4c9f0b170c6428c811f0a35bc93254ffa9fe36d45fe8fd72a033d5497b54ff99b63d5c9ac54fd9bea3104716815714fa485c79554f9a9f64e1466f8cdd29f153ee66c8cd729f34d346ea54f79afe35f46968d291dc246fc0448f5ca9eb310c3d5881923ce486497592a29feb166c7fa8fcf262953ce1948c60a9e325a486590e529df488c05c54ed87d642749158084a9d73a944b293e8a5ef4bdc76954e99c5a31040c88f2aa2c74c9c9949162a9cf520c6da8f0f1da153966af9244a9c707548df54e1988a2f6c0ae86212245482e6228bdb2415537e63b8c7b23b551ce664857f0f1e51cc85354dd9ce25372a6dcead21f53b6e664857f0d6e23e489b8edb21f53b1e6d685c308aa3e2476391651ae635e46418faca81b2dfc6598f279e5a49da79ac5c31e693d9e6208e2d26b9327646484df1b095376a6e92faa97f4a1ca6ec3592501530e78192809b0b375c8108d85174d39a673492b6a79f15fc738878f2041415e6f2936d88b24db2849d4ab220d48fe0ab8afb15824a8a87fce2d2145370674d8db51d5a37047568e9b1bb2086409a89711bb6414401888f921fd37066f291111eba395c7d28a091b8151ae71185f115f5532e0ae89ef25dd308e6658e4b15a24b3a9face2d1fd617c490b8a7d15f5531e4ea85f1274738a49d19294a45f4a6c57d81571d6a267c75693f7a1f223e4828536783224a6a82fce2718823fac82f92eaa7c7003481f54039d8a00b480b51218afe375aa08cd630e3a42b2a3fcfc527db4fb48e152f997e23f14a49542d999612646b28d1125714e9e6fe93a6a96f359c6b6916e9fd3357c7f45339a67251d2a5aced327db4ce493754939e1e3fda959cf0724e53b761f591789ec735646a991baa76b2da48a953a787d64742a66cd5f0766426a880d06100e139260e88fc8a847387c9754db1a2ee4ca662b9328a93f06448bc929b1d363ad487e4ef98a4a4b0aa38d10b06ba4432a47cdad05f21f6c7d58fe31fde38ec7ea8d711b494f7e63b8c7b2331342e0e88ec8a8eb49bc6e453e1a52a4fee4019296a69b4d347884e559f8a414c8348ed31e0e3d249375069a69a41a2a41cf0f26354c8e7e28f06a6074c0c5c48bfd17ee4c8a845d4772116520c7aa8e55180a4fec84594831eaa3f74a3b93e128ea3d547ee947713aa04a49c08d0b279151d6933915927ba294c35d93c91a164e029fdd3fb28ca4f7452986bb266e32a4a3a93de9cab51dc9f08dbd1caa51dc9f08b8917e21884a474e55a4ce4564785932b8e5e4f72685cd411a8631647c4948d27bd522646b9488a117342c845534180264d02797d1e91ef5422e9f08dbd21164f846de8f2f1eaa4caca0d508ba4ce4712685d47727c236f4685908b1caa342a845d3c9119a499c8e24e55a7c236f472a8d4318b235047ee8f89295e4f846de93df2835395672a94770a524bfc7974e55a4ce47129efcd1b28ee3a3c9ef4d0ba7c22e248e393dca90751dc6de8ed324e23e6c8ac862127b94fa67ec915d920242eaa67cb2f1f254ece47d92cd98e64b32a3bcc5928ed501e2bc913ea7ff3b847ae5477a8ee41f466a93ff280e350c9d993331f8e533c9f08b891b7a4574a2793e7291649b49f48dbd299e51dc8ae948b19aa4f845c4926d27664ccc6a18fc7289e2ad4a4184bb15b65144a2653e9a9323f2c7ad94311ef945766de947719aa3d549ac92712906301ca0393ff299e42345878be522ba520c6de947719aa3d549ac8b0f24e250dc8e2515d9abe47146f991d3031621c44168dab22ba2c3c5f28df323a621c429c83ad17ea2fcc9f493ff280e34646a193b326663f1c68584bb15b639540ab90cf1d6a386c75f8ff927954576a4c8fcb1ef63104716915d1fd64a6457d8b7903c64a8aa41d477280e350c9d993331f8e4ffca67948328ca513c9f3933721162d546648d5f291651dc83e8cd527fe501c68c8d1f27c22e246de926d28e250c40068f5b1c9e4f1aa41d3e928ee33549ff94071a32350c9d993331f8e)))) (q (q (ReplayFast.packedGroup 6 0x331c6fa8db51c5a15fc8908ba7002e308c7d18de52aba062c438922ea51f3fdc7838f48a79f346435b8e71279e44840e491f98fe608748fc8eeb251e40faaa8d5512ae255443b884671ed63dccabb95792aea457aabcc6af1fae2fc46d58ff6aaef4be4aa85571a5f2457ca85905aaaeb2fd482d877108ce3dac7b986af2a0a41a47eb8f55180a4d44622872f27a9521e2fb948724aa01c2ab6c18b1e554f566fc8be527aa432c5b291d1119e474a793d1d103154f566fc8be504522e649ea5551aaa2457c82d950b2aa2457c82d877108ce3dac5db8f730d5e54148348f270ee2119c7b5931317fa3dcc3578fd71eaa3e6cab691c29e4f55448af905b0ee2119c7b58f731b6a35d462c8fed22be416c6da8cdb1b921abc7eb8f551f3635fc6be8fc71f163b449a88dab176e457c82d86af2a0a41a43108df51b6a3394671934d1baa3f5c7688f4917c6539c82e877108ce3dac62294cb29c2406440c8b6500e2485caae91d1249a3e7c74d85f7080651ac7c98f4d1e363a1c73595691ef6344c0188f27196555ceaae818b2145382e6248be3176e1eac40c8b6525b2485c70591d11c1e428a705d21717c638041908e0b243950b69d89276a1ff55740c58f28aadb1dc42338f6b1ee61abc7eb931b1b5637d48af905b20ba4c9c994877108ce3dac7b986af1fae458c98d8c87190a320462a8c4f17fa30245f194e7188a55b487f877108ce2f8c8ae8fd9176e416c7b58f730d5e5414a7d94e720ba4584a1695732aea416c82e8a531fbe3a3c6228df517c655c48e8818b2ad155d635d9018aae738b45f18c451bea2ed48658b9923a2062c438882d2add50b67bd942d0d76294c80c8fdf16e655caa16c77108ce2f8c6228df5176e416c7b58f730d5e5414a7d8bb529ce41748b090cb1d4a29cc7ef8b9923a215dc438882d2ae64064714923ea1ff3e4c15c85f7290e474492a8df11d1e1aec529818b169a1c5480c8fdf0b46545c66588c918e643fc7cf8f4d1ef6392c6998e511a264aeca169202a54f2f8c5da91232196052c5cc92a723ca45ea91fd423247d55ce44695731f5a49a45aa91e91aa64982ab9cd131ce235cc2d39015001a41faab8d05b20ba3a6c00984031f3e3d347258459024634cc74391110a9a055488a8d811a1e169c7c3556f9fd648faab6cdf517c6457c82d905d22c23dac40c8b65242e55748e88f9f1d3617dc2018e4b1f263d346998e872ad249847bd926900623eb404d8d61215a1c640aa954eaad70efc3198fe6983f18847198c4b1e2a448c3128c1f2ac2408a793cd631e4d55a67168f2aaaa32f147899555269a55448124e0b9c163caa7e7c4ef21f23f3cab3c03122e1559653990c2a02b3ef480a8cb30062491aab1d03f001a2e7c7de9015196600c491c5561830a0dd496c8c3aaabf3c1c79c555d97c6004c6fe91d0a2bb31140a5915caab732cc0188f64aab314a49055557988a27bc2949294aa97389c62289ef0a524a547ff920aaaab3f14a5a5551aaa23f14aa694831f8a4fb45db9069178a3c4c9a68dd52aaa3f14aa58f071e91552e7fb8e2d29c2206490b90a2aaab5554aa58f48aaab3f0c6da8df51f8a2f8c7fb94752566538431094cb1cee332c7278b6500e241248e8924d1a2639c42fb801328d64dcc6f28f3b0b36392c0e4954725f54dc65f18e01176e0c849b8881925be4872aa9c5f71be155467e28f071e7145de3fe8ef51f7a3d8ca5b9176aa9f444488b86c91f4954c66248e2d1bea2f8c31095311c5a206490b90a2aa63448ca988c191be21b8457d554d9f8a52d2aa5cfc51e0d552619091d0aa8f1ff477a8fbd1ec652dc8e08d652376551661392bcaa87209c5f291871332432aaa0cbdf05723c52a9fc7f325fa402a932d123183e4a5299fcc7f267d31de0169414aa77332c6b28499285a4ae47328f86a85b332c73b8499285a377495a4f358a524b72763cec718fe3cd2a9ad535209a3e3c6da905b22be3f147838f389e9f2e9c77087f323fa445c7a79110aa7b37d45f1872f22f2233c8c3553198924dc2a9ad04d1f1e36d482d915f1e262f14a9a8d791f8a414c7838f4924de3b4c8e1934d204a37547008df51f1236b4a1c953326e641a466486b70afe54c466a8c070a7e51d4a9b8c4d24e63454853821d1dd654eca9e5531a09a3e3c6da905b22be2f147898fc51e0e3d249378ed3269a40946bc8f891b5a50e4a989372aa6b41347c78db520b6457c7898bc52a6a31dc7f68b371f8a414c7838f4924de3b4c8e1934d204a3754a1c953326e641a466486b70afe499466a8c070a7e51d4a9b92731a2a3bec853941f002e38c477a953f1ce218dc659553fa0924deca258ec518863dfc7645265a0b6457c5e28f1324de3b4c9a68dd51f8a414c812953320d21adc6648b3725f23fdc6e4908f2092346406e9121174e308c9a08de498ef54d48268f8f1b6a416c8af8f13178a11548b287db1f1234fc7e38c7718f631fc6418fc51d8e3b248298f071e9249bc76991c3269a40946ea8e011bea50e49b9953320d254c466a853f28ea31348cc8e2d1c6249cc77d9264aa7b4124714937b28964f7c801553b9a2a05b47389012aa7339c465955379f8a3c1c7a48cd528ea33246fa8be303223fac8bc8f3b119e50dc7478ad52272412410e8d191cd61b54775903eaa63416c8af8bc51e2649bc769934d1baa) (q (ReplayFast.packedGroup 6 0x34548429120a2af3e4caa98adb09760ccc98f4ee9a6d60c5ca768d6506fa3474a9755959b6a336c6948d2b1da237247eb8f551f364d446fa94ed2b2a1dc42338f6b22be416c6da8ed11ee61abc7eb94ed1a5634a4a828ca5269a3ba468c8d1f0ee2119c7b5915f20b636d47688f730d5e3f5ca768d7f1afa33248ab81290ee2119c7b5915f20b636d47688fd729da37d47a48d2d1a563104716956d196e4fd43be8f9320523c6c9fb953b2209455eabb8f7a9dd354447748d191bea3104716956d196e3e4c81480fd1d5a455a774cf7b1ce23ba2acad0191c52310c4ea908f06ea248cab89553249a3dec7c98d152b2a416c82e91611b6a35f46bf8c591aea3fb43b884671ed63dcc3578fd71da238a4621908f2ae23dec1ba81851a2a48643a191eb13aa49849348fc71f16560c664877d29a63d348995595aa22565407e94aba20e52ac9fb5157a7ee52ac7e95577aaee563c65c9132aa773e3400b552f998e39dca9793f6a9db0a7c35b8f7b2ada3e4aa7ec1ad1a3a53f27a1cc4f18a2457c5f18f6b1a323d0c7c9955315b612ec19990e329da3afc7cf8e4b2a7555b62fb8df517c6310471691d12ad93d0e35b8d7301ba34646638e77224212646b2952eab1b2edcabc915f20b61dc42338f6b1ee61abca828f792b1a3d0c357931b1fae36aa7a1cdb51da23f5c6d54f798ee2119c7b594fb262636d46718ce51b434d346ea51a7a34e1d9c675528ba14e559e00b8ee71dea3c7c0ea9566aaa737d45f19552996f38b453e92171e5544167568b7924c62824882558d9d1e55e48af905b29ce41743b884671ed63dccaa8958d2626503c6768ce909be4c3c80c95031a3a1dc42338f6b2aa2457c82d905d22c63f7c9158c431c664c4c73b932726523dcc3578fd72636321c6428c8118aa313c5fe8c511992328c8b08be31c0249849348fad1aca53f47bd8e4f053e42149d890a70fca0b4c5c38cb706724a2c7ec8ea11b4219044858f791d363d0c3548a0307193d0e7a1915724ea373ca288b090cd15146a2885f5073e2122a28cc431c5237d45da94511be23c2435286e106ea544c9fd92a29e1313dc0798b97063e275aa28c18312422a6c44d8b1aab1b5544abc915f20b61dc42338f6b1ee61abc6da8cdb1b923f5c7aa8f9b22be416c3b884671ed63dcc3578db51fae3b44ac68f7b053e34546be905d18b235fc8b0926124d23d549388d751fda3f1c7c58cdb19923a3ca738dcd28a2457c82d8db51d1e079ca88915f20b633246da8d15053e347c7278ed11e921dc42338f6b1ee61abc7848e231e36072497d87fd1dea55146af91ba9e13457c82d8cc91b6a35f46bf8d15053e563c3be90a7197632e497d87fd07ea3cb477984ef1bea416c6da8be30ee2119c7848f9f201a5642a28d019211e06141ba921923d61d0ca28908f1246493490c89ef1886457c82d8db51afe35f47688f4919920fb47148df5053e34543b884671ed63dcc3578be322fa40a4a6385f71d5a3c6c7c99581297d5146a8895830efa534c7a690a6aa07458c6999502a9fb310c714915f20b64174a7e8f932ae2510c75f85351f0a5364212952ca45737d45f18ea50afe3e4c2fb8adb245602e4a2855979cb24ec2acacead0b560d244cf92629e9b393c6da8d2f1a5241745d380171de63bd47a692fd1ac639644858d4919653d366fa8be31e9a100c6f85593a1563e4aac8d3730bee2b6c6f886e102ad40366bf8d7d061641bc8558d632019563e7388d1f1c9e1fcc00b92fd1dea402c4b69286ab1b457c82d8db50ee2119c7b58f731882457c82d86af1fae3d549388cdb29ce37347168d5f2b1a38b48af905b1a5a34a46648e8f0ee2119c7b58d1f1a32079ca888f091f3e53f47c9857f061641bc16980d527623efc7318e65222d563680c9571211d534e74483391fb2190418a94d3153a1d9c857817b1f5953f656d94fcaaf355e47e2955eab1738a46239298ab1321c49b04f099bea3c24aae8870ab0f399c967536b9fbe47e49b555859dea005c9fb5583877e18cc7d654d38c82534aabfd57f174d558e7389562ab0334547968ef51f9e005c65d90a6aaff3d8c84252bd8ffa3bd495e91baaafb414447c8fcea3f334d47b2557b9a663d929e7ccc701ba4f3aabcd47f2af23f0c7e28bc51e2655549a68dd52aa255ec99c8cc71cee3a3c68c91f9267237d4a418be318824a3c9b985f723a2062cab451f9a5660a7c73891f92aed55ee82489d526f63c1c7a453f79992375aa5fc1c91cda52fa8fcc1c9197247e4899528fa51e310468c8e8f0d6e38b46638df51b6a15fc8908ba7002e308c7d18de52aba062c438929b20523ad4756897127ed55e66fa8fc31f8a520c6da8bc51e2655549a68dd517c6554499c8e77198e537c9b985f723a215dc4388f0f2092346406e95791bea2f8c2fb91d103163104ab45579a5660a7cabb81c919723cec8998e23174e055c61188d71bc955de7388e4f1a324bec8108ef514aa55148b654df9f8a4ce46638df51f86520c6da8be317722edca6f8cc701ba4f3c91792b2a9bf41247198e2918863c3c0c283750aee248c92b8df12aba493474d8de502ae3ab4ab492b31a2a537ca3591f0a9bf393c7258e0129be39dc5dc8f3b25aa39b40e491db297e38743fe91771dc2026c8884f0fa11e3c3c7fb557186ea495c795522f98824a3c06e8d190d6e) (ReplayFast.packedGroup 6 0x469466f8cdd2a9a4d346ea829f1a2a393c6648fc51e0e3d246fc853f290637645f18c070afe429c3f98ba7002e3c248fe8ee11dea3e8ca5f8f3b201a412470f842b2b224db46f2888f26f651528d2cfb12b3241247838f4924de520c60385f71bf22f8c8e1937b1c52554c927925506ea1bcc62c8f7f234948fe5da91c326f638a491f5599853e3454727853f1abe560aa2ad455252956469bd9295166e15dc7f691d3161e4fd2806c53f1a2a0a7c7278d5f2b054fd6abd93f49e1339e46b2957eab17389c6fc8c4d17c6380456a957124964a548c78ad7119e465c8be8b3b242e562aa28cdf917c617dc8be92172a393b5e0b686d51dad48feaa986a50dc20dd491f4fa59f4a444a6e7c09f161e463a93ad57b1f163f7aa69cf791f8a3354a3a8f071e91560e6648d1f02da55fc89950578bee004c82b9372aa773964659510599aa51d47838f489e873f147a1955ea7eb31649b550859bea45e27a1cf431ca9521e5f194869b63318c86951659a26357c0c6863723d232cc0db8f2d1dea3eb41b09165215235546d8522b98e2431a8abcd691ada449a7a1cc451ef23f1466a954720de3c1c7a4506fa4de51d439791c2aa8f33549ea947526463d227bccf792aab542c82d915f178a3c4c8129555269955465f19550aa1f310ca11558d9a26558a76bcd191cd63b5c6eb4f799ef256343b884671ed63dcca87528b8afe4a2aa87c6af2a1e36d47688fd71b55543e357931b1fae36aa63bd41f1c564a7c7bf8c769dc72dfc54091bea93f310471389ef2529537e6e48f571f355606622920b2af34f549b755959e363d227bcd58d29ce3f148af8bb70ee2119c7b58f730d5e54147bc95952aea55e4aca958d2aea539c7e28bb70ee2119c7b58f730d5e54147bc8b3719b634a46978fd71eaa4d44a1c8f932b023a3ca6f857f19921adc6fa8be31a3244845d38ef322f23a6c6af890aab031dc42338f6b2b1a539c7e2959528723e4c2bf8cc9176e3dcc35795051ef21adc6fa8fd71eaa3b447a48d7f1afa35d46968d2919b6457c59b95811ed650e47c98df517c60a146208e2d2682055c7568f5f1dc6527aac0cf7b2b1e345480c8e291886423c9758f7f1f363c6c7648dc9297e505ca258cef2b023b147cf84592a1d55e66da931b26264c3c7eb94ed198e50e47c99579198e39dc7a486af1fae2cdc7478ce901ba40647148c4325d63c6ca748f7b1c9e3454a5f8e6d2a8d55e6abc8f7b1a2a44845d38c2326823e7aabcc57f1bea331c5f18191188238b494d934122f23ad47cf8e9b18462e9c1b695792271563e727857f19921adc68f8d192b1e429c65d8cb925f60fd47968ef509de55148b68d630f26402c774c1d521553f3e27786b709fe18dc7e7819b2155537e80c8ad5211e4dbaabad4e71f8a457c3b884671ed63dcc3579505176e209c834957529be3114a738fc522be2edc3b884671ed63dcc35795051ef241745f18191104e54d466d8db526364c3c7eb8df528724f5c7c98f9f22f2392c6658ad11732432c7478a530d76308c95b90190ffa0db49198fbf2ad23dec689859b1ce24db4aad54df9b923f5c7aa935129c23e6a794c1911e51524e4f79492ab1b416c8af958d28fd554615c90caa98b31140a594c4ab1b416c8af8fc52abe416c8af954d1f8a56545db958d20d22cdcaa892f91f8a520caca943926e62f14789954d269a375499c8fc3279e4acc94794deaaa33c3c8244f4da5f23f1499c80dd1e1e4122ac6d05b22be3f14aaf905b22be3f1441394e11fee3c1c7a45595ab2a1dc42338f6b176e3dcc357958d1e9a3164aa84f4da5f2457c82d95051ef15656a85905b22be2f1478995552a234d3481255779a32347cabb556f97c617dc7935551ab1a1dc42338f6b1ee61abc6028bf11fee5544ab792f91fae3d549a88dab17ee36d46be8d7f1bb2458493092691aea3fb47e38f8b0ee2119c7b58f730d5e3f5ca738df917c638045dc94ed19925444664877108ce3dac5fb8dd91b6a3dcc3578fd729da35f46bf916124c249a46ba8fed1f8e3e2ca738df917e22f8c7008bb9013e2c3c8c7918d23a6492caa985771ef63e4caca8e4f1a2a15fc80c8f4d1a3e429c65c92fb1dea55146af916caa2354441be8ee906fa33246be8d7f17ee37648b0926124d235d48af8d2d1a5237e45f18e0117723dac74781e7203256541ba85771abe554ca3e8f931f3e0c2c22c8fcd20dd3ba6774837d1a324fdc773857916aa3a8a774d0191c52310c56a959506ea55c468e8f591e9a3deaab7d58d20b6457c97c4ed99db23c7a925d061249a492c5da8e2d2add3b5e76b903ea5eb346466486b722422e9c10e8eeb1abe40fc72d91baab2b310c7148c4d1efe510ca118fad0de6323c8c792e71c3155e665d90aaab1b1dc42338f6b1ee61abcac6957926363f5c6d55579aaf2457c82d958d0ee2119c7b58f730d5e36d47688fd71b5555de66495769e4f3c9c7f5558dab1a2edcabc915f20b61dc42338f6b1ee61abca828f7929ce5544aca958d176e55e48af905b0ee2119c7b58f730d5e54147bc905d22c25544a9a8c81190a321c98d932725ea4c4ca81930f1fae498499492691f5a3ba48af905b29ce1dc42338f6b1ee63d0c80c91570ee2119c7b58f7322be416ca7386af1e8640640d68cc71cee41748b092611fae4c6c35b8d65093248aca7e8f7b1c9e))) (q (q (ReplayFast.packedGroup 6 0xd847f48d8d21514c8e7839272aa8f311482d915f19aa551c83793231e91538e72787fd1e5a46ec2778d6329c642aaa65c4e526d154fe2bf8d151c9e4a2c853896d2a7d555682d915f1f8a557caaa8f4320b6457caa68bb7299641a4a498fb128fe416c8af8fc5178a3c4caa6934d1baa35dc6bc955306ea3d3495985f717c637d48e8818b18825472959d2b3053e55dc7879048a927416c8af95552a9a2edca65906928fe15fc5e28f131e8655349a68dd50d6e4be47e29339198e39dc6bb8d7929262f147898f432aaa55349a68dd525f23f1499c94831af631047168f071e923fdc94790492ae2423aa49d2b31c9e3454ac7904929263a3c89080172afe4bf402b923912da3612a49ce292aaa3d0ca498c431bea520c5dc8bb71aee35e46bd8f0f030a248c926957d1e5a52fc8f894c71e7555f62cd81572a263ab4abe528fa51e48ba6f2d3b106c1532e82d915f28fe555482d94cb1f6217dc8af8fc517c637d4aa991d116ca557caaa92f91f8a520c5dc8bb729c2460aa65d05b22be51fc82d915f1f8a532c7838f48a99755546fa905b22be2f147898f432a9a4d346ea92f91f8a4ce4a418be31aee35e46bd95350d7e3fdc3108f071e72532ca70904910322d9403892172aba47449268de528d6392c5688f3b14da39acab18c452ad1558e959859b1a260724ab1901525f62234164800d060a2804796929309de362c6e094409e873d0c7bc915f2a16416a7bccf7919ba337c7a19025269a3f14a5a4f438ee2119ca9a8f791ed63dcc7a1915f20b6539c6708db519be33743579505269a37545db916520d2321c7eb931b1eaa32147648c8117ee41745f18c0726823e7c99486af1fae3d54603931d0afe1adc59b8cc90a7e1abc7eb8dab1e9253a47bd8d15201a492c85390191d8a1fcc5d38017188638a48fe8ee11dea3e8c9b694bf27ea4fec78d53299f264f4c98e5503a6da3e7a643cc87190a32048af905b20ba45849939503265249849348fad22be416c82e916124c214fc3578fd71eaa2fdc6038f6b2ab61abc7eb8f5517ee301c98e931b0d5e3f5c29f86b70afe492c7bd8d651cf24c9c6648dab1e92457c82d905d1bea398c993915f20b641742b1816d24ea53f480c4e63a2721fcc5d3801723fa3b847d18e630d5e2f8c00990ff1e4e406476b8f1a9cc73e7c185872b1d0a4db47a792751cc653f4a52957eaab73e4c98e931b1b5653b4ab68f7b0efa492aa52cd192031492e6b28e791992393c68a957f214d53f66b2915f1ed643fca7e872b1f3d45967bc877108ce3dac7b986af19c23d0c8af905b1b6a3f5c98d8dab1eaa2fdca738c0722ca1dc42338f6b1e86492c7c98f791ee61abc670915f20b636d47eb931b1b563d545fb8c072a6a4c742fb82b9188a4c6c6438c8519023154627905b20ba45845f18df52ada4f4caa9948724aa3dec99395030e2a3a3c5298b4d1a2639c499492612a2e49d42d192691f3e2d5461f8fad0e563a14a52907ea2cb4064a7a931ca4973de43b884671ed63dcc3578ce11e86457c82d8db51fae4c6c6d58f5517ee539c603924b20324c74a7ace33188a2f8c7008bb51bea38a435d94f52246432c5cc862524aa248c8cb864f2529492e7bc877108ce3dac7b986af1e86457c82d8ce11b6a3f5c7aa8bf7180e4c747bc8ce11e86457c82d8db526361dc42338f6b1ee61abc7eb953529ce337c66e9505269a37549258f7b1ce2344c2cd8be318a231546d590b5188a32147648c8120ba45945f18e8f19ea243caad8827210a2e64865555b9ce2344c6278c51264e540c9949275202a29cc00690cb2526488c75f80b9219945968b28827268242148ae93e91f3e3a6c5cc8fd92196294c7d9955b2a6e1ff28b2ce71190a32048b24fb38c3e11640b290fb1f66441a925c6af1fae4c6c6d58f5517ee301c98e8c4517c638046038df51c5a3b6cabd924b20b641746228e2d23d62f8c643957b22ba3f640b293e9190a32048b0890f29aa31140c89568a9ab4c9ca8194d52652498468392691f5a169c292913f103a4b4c74291a4a9ab321c6428c8122c24c9ca81932924c249a46af8fad0b4e149489f857929aa2072925d0191c661aecab890cb224650a492586250c9e465a85ace9d02b242d47ec54d59fc25354969557b9032485c7955537a7ea3d947628d630e3a00c48fcce8324f155265f18e01176e5522953ce3317c638045db8df5254e55263d5881916ca4b64aa4921cab2329cc2cf90caa34b55cc7cf52a79bea1aec95354d39256426a8f5d275264e064479550b5829624048ae90b523d61eaaa7ace2900e24934a8994f515f53ca693a8f29264d3b6e6fa8be314a629cc925807121953d0e7e28f432abd41466fc8be31b9e027c926925502ae544c74d8ead1db641427a1cf791f8a3c1c7a18cdf19ba55349a68dd529a6310c62090492b3249caa69cf431ef23f14a698f0719be3374aa6934d1baa539c82d9535234a3de47e294d31e0e3d249378c072b223d0c7bc8fc529a63c1c7a4926f19be3374aa6934d1baa14fca41953528a24dcc35b857f23f254dc8e151f982da34646648f071e9249bca7394830d6e15fc89087f3174e005c10e91fd1f463bac76b8f3b23863b846fc853f1bb22f8c7f58f2720c2415c6e7816d1a3233848fc8c592af64dac8e08d652b06396c9e55591a092562c8e151a5a4e6) (ReplayFast.packedGroup 6 0x37d45f18e01176e312caa48c1f254d3d0e3b884671ed63d0c6bd95551b6a4c6c7b986af1fae36aca07877108ce3dac7a18d7b2aaa36d47b986af1fae3d54a6f8bf729fe3004a7c948720d24c6c6f18f7b053e3454727853f1af235dc6649133002e087477a8d5f2afe39648178cb312da0f146a2540fa9be503c7a18d7b2aaa36d43b884671ed6541c7b986af1fae3d545fb94ff180253e4a4390692636378c7bd93250a7e539c7e2905d1aee35e49e9928b1f254f4e6fa8be327a6554c8b186e12209378e7a18de31af655546da877108ce3daca838f730d5e3f5c7aa94df17ee53fc600948720d2503ca7c94e71f8a457c82e953521fe3e7c76d8f552aee389c621853f26362ff4a76905f2ada06b47c991eb0ab603f422c90929db71abc7eb8f5526494bd6664857f2271424e664861f212644e2abbcbfd1d1e417c992540faaaa3d0c3b884671ed635ec6da8bf71ee61abca7f8c01290e41a47eb8f5529f24c6ca738d771af24064a0795772aaa3d0c3b884671ed635ec6da8f730d5e3f5c7aa93252aaa3d0c3b884671ed635ec6da950717ee3dcc35794ff1802521c83494e72032537c4af940f1fae3d54a7c8fc5263653b4ab68f931a32347c29f8d5f25ea3404ac155779ef60a7cabb54879e8635ecaaa8db50ee2119c7b58f730d5e3f5c98d8dab29be1dc42338f6b1e8635ecaaa8db52a0e3dcc3578fd71eaa30045fb94ff29f2539c7e2931b17fa54d4a438edb1ef6458480c94f526494586a6f8f431af655546da8c010ee2119c7b5950717ee3dcc35794ff1fae3d54a7c94e71f8a35e482e916124c235dc4af958d1ce2344c7c99013057200343f68fbd19663ad477193250bee2f8c6fa93d323a23e141d684a321a93b6e3578fd71eaa2ff476d94f526493b6e3578fd71eaa41742339019264a257c622915f17c631545fe8c511ed63b6c716956d2aea47acabd8f931f3e156ca75861f08b2457485a830b1fa63f642bc88631f6632c48925487988a537c3b884671ed63d0c6bd95551b6a541c7b986af1fae3d54a73931b20ba2ff4a9a948717fa4c3c80c94f52649521e7bd9487203253d499254879d1e1dc42338f6b1e8635ecaaa8db52a0e3dcc3578fd71eaa30045fb94ff29f2539c7e28e71264a37d4a4394931f254c3e6228bfd121e4c9476d8e2d23d54fee70f93faaacf3454ab354dfaaaa1dc42338f6b1e8635ec6da8f730d5e3f5c98d94df1b5555d6aae818b2ad1537eaaa877108ce3dac7a18d7b1b6a3dcc3578bfd17ee537caba930f1e8635ecaaa8db518021dc42338f6b2a0e2fdc7b986af29fe3f5c7aa94f929ce3f148af8d79263653b4951951725461dc42338f6b1e865554a738d7b1b6a541c7e28c0117ee3dcc35794ff1fae3d54a7c931b29da331c73b915f20ba378c6bb8d792a6a49d4951877108ce3dac7a1955529ce35ec6da95071f8a30045fb8f730d5e53fc7eb8f5529f24c6ca768cc71cee3464890821d1dd6404c6af8e5b2afd49d680c927517fa43fc82f8f9f035a392c5688c231e524adc1b692331f7e4db293acf7b1a2a559aa8bcf932aa655b438a8f7b2a2e34547cf8ad11abe1df4a975567aa7e448465c9566a5471dc42338f6b1e8635ecaaa8db52a0e37d46638e7729ce3f147b98be320ba54d4747940f09be40649518f431af655546da931b0ee2119c7b595071ee61abc7eb8de317fa417c7bd8d151c52310ca738fc518022fdca7f8f5529f253b46fa8be31e9235dc6bc857f2a7e32ec65c9275166e45e49758e9b1e36538ca5f52759e865554a73877108ce3dac6bd8db52a0e3f148af905d1aee35e4a9a932722c649d4ac4932ca5473e4c9e99553264e1b8493a8adb26c14cb67cf830b29c63c7c018932ca9c73bd4aa294e2ab1337d4aae81352b11417e7148c431bea32dc82f8afb2a264a8c52092171e5555d6aaa877108ce3dac7a18d7b1b6a4c3c7a18d7b2aaa36d43b884671ed63dcc3578fd7263636ac3b884671ed63d0c6bd95551b6a541c5fb8f730d5e53fc600906917fa537ca73905d2aea458cab98f431af655546da931b0ee2119c7b595071ee61abc7eb905d29ce3f146008bf729fe3d54a7c8fdf1ef6393c6228df51cee344c7388ccb29263e4ca438e8f20a6404aab9d4f52031414e6af93c700193f7e622915f17c62ff47b58edb1c5a55b47ef957b1f2645747ec8b7320a6283c252888d119244fc40e8c232ae63e7a829d4f5203155567a18de320b6457c5e28f132aaa301c829905b22be3f14aa3955ea0a740949a68fc516d2414c8ad8bf31b86454a91fc71d12154416747856326c22b6c7ef5547a0b6457c5e28f131e8655349a68dd52aaa2edcaa390690a7e3f14a418c0719aa35dc6bc93ed1bea44148248c431e0e3d249379475247e4dccac593232517345435b8cc90afe4a2ca9f90a712da39845d3821d262a00c4a08558b9886562a882d05b22be55345db954720d22f14789934d1baa3f14aaa91051e9a3d0c82d955522be55345db954720d244140b6895f178a3c4c9a68dd51f8a35dc6bc95350d7e56349918e2d0d6e05b468c8d1f1bea14fca418dd917c635ec664857f20a2448476b87f3174e005c10e8f3b23fa3b847d18eeb1e4e404c20190571cb64bf46ed4f4d9f623d346209450a20b457c7e291049e9b56649915547aa8e5552a49cd5f031a18dc68b8cb31e5a)) (q (ReplayFast.packedGroup 6 0x1abc7b9915b2926203c7cc93411f65524e9998cc91a3a456c7568d7d18b23f1c7d983f7166e35ec6ba941f292648cc819868d1d463afc5aa93811c563e0c7648ec51c6e31829abd35716d23dcc8ad8fb3101e4d047cc5357a83e4d5c9998d7b1aea35f462c8fc7283e2da47eb86af1ee63dac8ad8ead1f660fdc17c81e7270238ac7e685ab08b236ec7cc8dfd1c76004c7f184e51d8a3b240e8946c9f9b41f45b48fb319c2336c79994391efa4d429abd233280e2e9c75f8b551de64e049878e2b26ae3dac7568fb307ee35ec6ba85ab08b236ec7cc8e3b287e436c76287631d914d5e62b8f4701124cb2a36c76321b5551e2e59378a80f34ac69494072465524e74781e729264e028adc77d20fa3e3c7a186bf18ae3d1c8ad954728da3df49ab8fcd2a2f33948928bbd19c63c448128fb31f86338466d9351268250e47cc8f92a8db4ccc6bd8d751afa3e3c7a18c591f8e347435f8c571e8e51b4a0f93571f66064484f951716aa4ccc7d981911af635d46be8f8f1e8631647e38d1d0d7e315c7a3946d283e427c9ab8fcd1da23394671932d1eaa3dec8928bbd1e22375414f94ab1d1e53caa55cd2b1a5252aa996cfb307ee3f5c9c086af1c563dcc7998f990a6238ec63055179ab634746958d2922821a34790909b078a545aa36cd5b1a5634a42e5946ca6af3d0c7c786bf18ae3d1c4be8d5b1a5e34a46728ce319921c7448582d301aa48447d18cb4a9e74ccc6be8c591f8e3ecc1fb8ed11e9235ec6ba8ce119b6507ca49957727023e647aa8e3b26a238c4a795547a666401c7a18f8f0d7e315c7a38d5b1a3a3f346be8c591f8e3ecc6bd8d7519ca338c6708cdb24be551c75e85cb1cfe4d5c7a18f8f0d7e315c7a395471f9a4cb4ab98f98a65b3f0c9968f730d5e3f5c7aa8b691f66338466d943926a14cb69968f92a6af46dc6ea91670cd64d3484d9125266a3d547eb93810d5e4d5c7b98f990ace4fcc25d94111e65551e9998f431f1e1afc92f8c571e8e456c7e68d7d18b23f1c7d983f705f23f0c6bd8d75283e52c47628ec906be551c5b491531f32370c75a897d20721cd47c94dc3a6663e3c7e68fb305f23d0c35f925f1af635d46be8c591f8e507c62b8f4722b652c47628ec906be551c5b491531f323dcc3578fd71ab6370c779923f1ee61abc7eb8f552a8e2da46708cdb1bea4d4291fcbe31f663f0c6978d2927563e4c664923e9b873d545b48ce119b60db46e18df526a1370e5b48be31f663f0c8bc93ab1d3632d47c951539bfa004c9e05547a0fa34747e68fb307ee339467191b71baa1ff49a691251eaa3f5c3578f731f32278471d8c612072386c7178eb508723d6cac48f32a2b74ccc6ad8d1d1afa3e3c7a18c591f8e1afc6bd8d751a5634a46728ce31d7e456c9998ebf1ab634747e68d7d1f1e3d0c62c8fc70d7e3b447a48d7b1aea55cc7cc8f730d5e3f5c7aa954716d2356c68e8fb31f8634ac6948ce119b645043468f2121364d444be8fdeaa8f497ca05957720a6507c2e58e7f2a8d456e8db881d0cd6450484d925f0b96414ca0f55479ce63c8a829cfb31af635d453d94b128293f7ea1c8f92aae72da49a08fb2a78338ec4f093c0a65b1adc7e855898f1e4a0aa71c6b727ed4bae7bd8d15196548ce89b8caf1bad35368408d4d21d94adea1c9350a59b3ecc71c88fb25993f3662b8fcc9e5307dc9664fcd9f1e3d0c35f8f470efa3f32a8bd07d19c2336c7ad951726a13f366968d290112358c7e6930ea6ef4ddc7625275813e4dbaa8bd07d1f663b446728ce31eb63dec8928fd7177a3c44357902528723cca951c1ad2885524e7d98b371af635d46218c76a61f34bc6948cc9121532c693e8a00a24b3b4c6708cdb28413ece9998d7d1af635d47f68c591f8d38366968d291c1a3d7285ace730f3641faa75ce7f101e4e7c3fd90eca0d33b0c83455759da655dc7a4926ea4ff3ebc7c486be977f34d462b8f3ca6734be47e29338a6332f147898dd5269a3f14a5a4fe5aafe44da7c5cd131ce24b3c3f69012a667115435f8c5720ba4ccc7a18f8b1a663d1a7c5d05d26663d0c7c58fe4a90733848038cdb269d37665c49007a0fa401a82ed05d20b6457c6ec931929052ef65de8bb916d22efc93f4f85978a3c4ca88558da3e21eaa930ce31205153d693d92c4a2c349e430050939c622bea8f5d27b01a949167288d632489417e5fa8bfb26034c0497b55779e0e3dcc80c5509aa1255daa76d0191e0d55de7cd8fd71ea9501e77394069db72f946fc93aaa1ff156ca3854a99d7e3924a549108a6af0c6c1519356a87f31d4a1f4e498b86500c80b8d6f1c9154d680b8e3b1d8a500c2728ceaa20b38fc67554239886508c79d51639992158c1be9136a51715fc664912119e6429a9e9ce811e45539e7148b371886423c9338f0b15aa512c7bf9414aa332754a8c550793aa4ac26f1d0d90a32435a64eccc71a2a3272909ccc902da346468f8ce11b9649146889213001a087489b8cfb1bbe12942d391749b9705b46b280571fda257c252855b1b96377a8ebcdf70316485caae91d714fa07c457d53839c3e4e0aa43cb49237553fe6249568a9bf23647f6540f9c563dfc94f802d1fcd55567a49474983f312c5f18df9093a307a6e5cdcb227d4dc659b8827189638cc5f193711b1e4996625852924c9307eaa19178a54f3c1c79c55499c66) (ReplayFast.packedGroup 6 0x1abc7b98f6b08ce3ecc6fa9053186630f462391792702004caa38d5f031a39cc9e98f989a933ccca1c941aa27739fc6ad8f22a0a738b47d981911e5554fe9998d7d18b23f1c6bd8d752a7e507c829913b200e383c6708cdb1c5a35247aa8fd70d5e506c7b9915b1f6633946718bbd1e2241a48128bdb22f2544c7cc86750bee3cca6a4cce119b64d4289dd33320fa35ec6ba8d7d18b23f1ca9f941f1da23dec7ad8fd70d5e33948928bbd19c63c448128f731f66338466d9351227633948928bbd19c63c4481293d71f6544ee7cc867528723ccaa89d3411f65414e9998d7b1aea35f462c8fc72a7e507c8299513200e456c89d937726ae44947aa8fd70d5e3dcc7d98ce119b64d047cc86751e6650e4a0d5513a66641f48298d7b1aea35f47c78f4318b23f1ca9f941f1d5a456c7d981050d7e3b446728ce31ef63d6c7eb91250d5e2ef478890691ee64094a03925f14e6544c79986751a9144ee7d9819118924a6a9abcfb3032241a4624929aaa2717dc86a5053a0fa456c82993331af635d46be8f8f1e8631647e3953f283e1afca89925f0ad2456c32a8f330d5e3f5c7aa912526ae41a2829cf5b224a4d5c8345513a66641f48038d7b1aea35f462c8fc72a7e507c8ad8fb3050a338466d951326ae41f47d981911eb631247955513a0d244947aa8f5b1fae1abc7b98f6b26ee195479986750f3e3e64a0d8dbb1bfa546ca895377a90633946718b692b1f4bb48125357a66633948928bbd19c63c448128d7b1aea35f462c8fc72a7e507c7d98ed119c2336c9ab8fb30322428a9abcf7b1fae1abc7b993411f3219d495bd2b71e6554fe83e915b29063394671953f20fa338466d93571c5e38c47ad9350a6af4ccc83e8f8f1d5a4d5c7eb86af1ee63dac8ad8d7d1e8631647e38fb3050a1afc6708cdb2b1e4ccc7c78ead26ae3f5c3578d7d1e8631647e38fb307ee064435f825526ee414c92f913b1f662f8c7b98e171c764eac7cc84591e6544ee86e8c6f2559563e7ad912520d2501cac7925f1c2e38ec8298f9926ee10e479986c926a236ec5299512ab1f4ccc7c78ead1afa3d0c62c8fc71f660fdc35f940724be414c630553f96d240949a692ed224a3d6c62495179c5e3ecc0c88f2aa80f3dcc7d994071f66338466d943926a1501e79984591a934f5c7cc53779f660fdc6bd8d7526ed4d5e8ad8fb303223b447aa8f7b224a38bc8519068a2b74ccc6be8f4318b23f1c7d983f71da235ec6ba915b1d5a4d5c7aa8d1d1a92507ca038d7d1a3a33949ab8f55224a2ef46718f111baa456c6bf8ce119b60a7ca8b84ff2a7e3ef47968ef5029e0d8400b93f71fd2563c0e1913aaa7f545c7c78f431afa4cbc67293571eaa44945de8ce31e22375414f8d1d1afe32cc78f8e5919723324a9f54079ef638bc12a877d26ee4ccc7d98f8f1afa31647e38ead19ca44945de8ce31e2240946648e2f1baa0a1435f8ce119b63afc829925f280e3a3c9a88df502ad4dde63090391c6e4ddaa8bcf8f1e86545c997c6bf078a4cbaa8bcf8f1e861afca8b8d5b18ae3d1aa8bcf8f1e861afca8b933319ca4d5c7aa9125177a338c788902519b633849a88df51af635d46be8c591f8e3524a0f8e311baa0a7c75c8d1d22b63ab47458fb307ee0be44568fc31da21df46d594391f2647ac6648e4f1a5e34a472f8e611a9632cc95e8c271e0147ae8f58e9b01123e6471d8fe318c208a454e84e51d7e3b1483a8ec91d120ce433d8c99215e36baa8bcc571e8d49d6454909a9a933d0c8ad93571eaa3b446a48f7b24ea3e3c35f8c571e8e39fc2e58d5b2a2e1df404491eaa4eb33948928bbd19c63c448128ead1f660a147c786bf19c2336c2b4925f26a237d47168157205249d26a4cf8f1e861afc62b8f470b9633949ab8f55224a2ef46718f111baa347473a8cb31dea005c79683611af631741fa91ff053e356c68e877d1dfe42a419c928ca59b31c495650839bea45e29e0c1e720fd4c3e1af9038a6af4ccc7eb86af22b635f47c78f4318b23f1c35f8d7b1aea33946719357246e03543be8d5f261e4f0492f9083101e4b34a0f5083a6663d0c7c786bf2782497c664877d19c633949ab923701aa357c9879083071e46dc3358ba71a3a3f5c3578f7322b635f462c8fc71f6635ec6ba8f991a923a6c68e8c5b18e6390473d8eb50376426c0e18dd69a933d1c6a4871d21363afc5aa932d1526507a9e0d33319c633949ab923701aa1df46af930f1d3637549a691b70cd634747eb86af1ee6456c7568d7d18b23f1c7d983f705f235ec6ba93c12666401c83e8d5f224a3f5c3578f731ed6119c6be8c591f8e3ecc6bd8d7519c2336c75e954721364cd49c0941b29ce3df29e0d41f20a64b347cc8e3b2782383c63052cd9d36456c7c78f430d7e02240cd8f47259a3cca9abcfd70d5e3dcc8ad8ead1f6604145b493571d4a13fc34a8f331b5e17dc35590d2a6af3f5c3578f731ed6119c60493791e863e3c7eb86af1ee63dac23386bf26ae497ca4995471abe2da47d98e7f23d602249a08f98a3d747ac9875493a666357c5b48f6b08ce456c7568d7d18b23f1c7d983f705f235ec6ba941f22a6414ca588f991d8a3b24a498e8701124c3c1af80d520723ad493d549398124de2aa3cc092a8d4d5e9998d1d1f1e3f5c3578f7322b635f47a18c591f8e1afc6bd8d751992357c9ab8b691fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a4a898f430d7e35fc6be8d2d1a52338466d8e7520a64cbc8038fb319c2336ca1c941aa65f3ccc33a89e7283637d48bc8e9b08063d747a38a01202a341c93e4e0d8d5610e486c540d9cea39fca064f01a00e3d0c7c786bf1e02497c6708cdb1c1a294c42288cd24ce3732706cf8f1e861afc780925f1c1a3ecc4138bdf14e6432aa03cd5f2285383683e8e0d188a3df2780ce0d1eaa544c7c78f431e02501c61e8c4b27024cbc6af892b1ce2426c9828a14a80f4ccc78094071c1a3d54a898d7d18b23f1c7d98b371af635d463b95131a2e3c04a038e71260a28547fa8fe91e6531de9c08c771cea4c1413e8ed11a5634a4597856922813b467fa8f32a9a7357ca694ff585723ecc4138bdf21954c167c78f432a264cbc68b8ce519c63bd465992369e034ccca038e0d1eaa35f462c8fc71f662cdc6bd8d7516aa254c7809380a80f401c7478e0d1eaa34ac6948ce119b624ac6af9407200e3e3c7a19513265e345c6708cdb1e42426c5aa9304a80f1a3489f8b55260b4e0435d8529093a4c12706cce119b63834a8b93509c1b336c7c78ce11c1a3ab47a186bf19ca44945de8ce31e224094a03925f14e64d446729125177a338c78890251f66338466d953d28b64dba706d51319ca44945de8ce31e2240946ea8fb319c2336c7068ce5224a2ef46718f11204a3dcc7d98d2d1a521ff47708ff5093e3d749a08f989feb3d0c7c786bf1fea4ccc79683611f7a1a346be8f8f1e8631646af9513265e345c6729125177a338c78890251f8e3ecc4138ed119c2336c495909b12a64f4cac08daa9feb497c5398f2d06c213bc3fe8d7d1abe544c9978d1719ca44945de8ce31e2240946ea8f731f66209c6bf8ce119b63fd48548f331db642f49a08dc91f323e6ca7b855301da36ba706ce0d0b364ada706cf8f1e86544c9978d1719ca44945de8ce31e2240945ed8dd51ee63ecc6708cdb1e3e4d4465e9439210a4f5c7998e9b1f320634706551799c2336c310872f26dd544e83e93331af635d46be8c591f8e544ca0f8ed12a2e3dec7eb86af1ee63dac2338f5b224a456c834953f1812551c62f8fc3187a312c9c08e73266a44ec9bc4fc3a0fa545c7ad91251da23dec7eb86af22b641a47e1907d2666317c7a18d7b1aea35f462c8fc72a26507c76895171ef63f5c3578f731ed6119caa38ce51eb644945de8ce31e2240948ad906917b63754a9f90531daa35247d98867056e3b847d1910f2a4232d26a4cd49181234bc6958159227a32bc7e893789a93052c6d74fc39e663f0c6a44c5fa0fa3d0ca8995171eb644947688f7b1fae1abc7b9915b20d254fc7528ed520fa4ccc6bd8d751afa3d0c62c8fc72a26507c67295171eb644945de8ce31e2240948ad906917b63b447bd8fd70d5e3dcca9f8fb3020a312c9c0818d076639cc99a8f331b5e317c7924ed5a66635ec6ba8d7d18b23f1ca0f8f6b08ce551c6729125177a338c788902517b63ecc4138ce119b6414c8658e8f2a464e0473993351a3643b476a907eaa2741f467295171eb644945de8ce31e2240947688f7b1fae1abc7b98fb3020a544c8f58f3308723c941d98daea3d741f4a898f431f1e1afc62b8f471da2545c7bd8fd70d5e3dcc7b584671eb654fc6968d29146a497c8f58f991d0e2b0c7ae8a011a964d5a8f5cce5224a2ef46718f11204a3ecc17c9152aa2741f47a18f8f0d7e545ca89925f23d63d6c892915b20d23ecc1428ce119b64d44857ce3114a64f928f5d07d19ca545c7ad9125177a338c788902519c2336c6fa9350aa274ccc83e8ed12a2e3dec75e915b1eb64494834953f1afa31647e393d32a2633948928bbd19c63c448128ce119b637d49a85513a0fa3394a8b8f5b224a2ef46718f11204a456c8348bdb1f6645e474d907d19ca545c7ad9125177a338c78890251da23dec7eb86af1ee654fc7d98d2d1a5220747708f5d26823e629e9cfb3166e35ec6ba8d2b1a523f4c9e94fc3a0fa3394a8b8f5b224a2ef46718f110bee40926a4cce5224a2ef46718f11204a2f6c7d98ce119b642149a853d3a20e4e047478f01989631daa8bd3331afa31647e38d7b1aea545ca9f8f011f1e3d0c7d993d3080606446a48fc31e56389c35f8f471cfe3a6c7688f491a5a34a4a898d630b960e9493e9577140247aa780d00722b63ecc0c88ce519c6338466d902526ee4d34a7f941aaa2f507c83e915b2a2e312462090691efa44926a5cc0912fa4de28f5cf5d1f313f0e8ad8c49188e41a41d292ff22494f4e5f18d4922b63ecc6c79069224a3d549e98fb31c1e45e29e9d3d3188e0e949c053d39f6606447954d8f8322363c8515059988241626a6cbe32756385c7944c5f9d6a3ecc7c786bf20a643b43fd86011dc2443c8bc8e9b18be3d1c9abcd5b24f9443e6968d291bfe37f48878f98a0a73ecc7c786bf1d0239fc7cc8f471bfa08648bc4d499a92414c8ad90691f660644a7f5053a0a6456c8348bdb1e863ecc6bf8d7d1a5a34a46708cdb26a23d547eb86af1ee63ccc9ab8bdb1f1e3ecc35f8eb51a9a386c70791791d36317c9e98f469a9b31247d981911e554d5e9ab8e1b1c1e45e474d95131f323a047ae8155249243b46a687c71a894f4e73f8d5b22c345848765053a2b641a45ed8fb30caa4d5c70793aa9a93401c7d98ce119b644947aa8fd70d5e352480391251eaa338466d941b1fae) (q (ReplayFast.packedGroup 6 0x36f49388e4523894d9ea4c8d4318b23f1c32a9367289d4fc69338f0a9bb335047ee8f891d8e316478094771d1e350c6ec94af284a4f246d28cc91eb22e9c7798ee51b0e4fc26eccf651bb23c047ee8ec70322360475a903cab272f5c5e991929b0351dc747945d9a3a357ca2e4dd99eca36f483e92711c8a47127b2cf01211a3d947808dbd1bb23c046c04dd999523dc47eb94b51eaa406493882571bb23f74763819128ee3a3c6de8f59002e3e8cac99011238937666d5908c9ecb3dec6c09380a84b3d4c46c88512849564e6f684671ed6348c6908eb50caa564a6c0cd1f1a3a51dc7478d431a8233246af8f592afe087472d8eeb20fe404c0db8d80a7b328547908f6f0d1a4f6481650079cfa3574791527f9882176c9554d01a75a340413c4f8f9f1e49faa8dd0072a3545de7c79176a69f401c9a7505d9eca4172999cd6326f1369e7c78bfd0636369a9ddcf8f2775506e803941aa7273e3c3b88da72726497a6d4cf8f1b514c9e9939332a38f37648e34ce79f1e339a8b4cf8f22d148067c79200a4cf401c933507da0fa3d6a6c0cf8f1b0145ce7c79172a2eb3e3c8ba52039f1e480a8e0cf8f238145ae7c7916aa4d7376493551b99f1e46e27d7cf8f1f5d49b66ec926ca2ab41f48aa4f7da0fa3df27e3cfc7266536d67c78db4a2a33e3c8a84ded9f1e37b2a19cf8f0b6d34066de8bf317f24bda9d6cdbd17ea2fec97b53ab97c64eaa81ece27188e4a6aa24c1b71fd94cfe99993351f8d3a5e74b81b701524cfa8dad1b5289148f66de93b7238946d6a3b8dbd013e04a497b4f01a0fa3c0484691b51ef636f47ad9271238a39149c0923d1a823f747c48d4318b239149c08e971fae1abc12b915f1a3a51dc747907f2522396c72f8e1b1ce639ac6d28deb1a823f747c48d4318b23a5c68f8d1d1ea633246af903d27623b241b08d9b22913916a3b8dbd15aa275497b51b59e023f747638191236a41f46a08f011fba347476381911f123164a3b8e8f1b7a350c74b923d20fe39147168d411fba3e246a18c591d2e347c6af8cc91a3a3d4c763819128ee3a3c83f92911cb6397c7398e6b1b4a4eb47eb8deb0d5e095c8af903d1d92366c9d883612291391670d8e6b238a4eb46f592711fd63df28dad1b51c8a4e0462395689c8b3f747638191211a36ac6209568a36b3f746de8ec7032247149388f552702389c6238f2aaa0336f4a3b81ad013e04a49c09500a47b3e3c6a08f011fba3e246a18c591d2e347c6af8cc91a3a51dc7478cad1a7a32ac653800d0fda0f9c7759027206648ec790923d248646d45179201226e3b9484d91491c8a33f457687a3278e4a348858d011ade50cc952503d9f1e35047ee8f891a86316474b8cc91ea63b1c1fb8ded08ce31f45838ecd207a403c7cf93c9065238eca6890daa75b51dc7478d1d20fe396c68f8d5f199242346d593b118820d849d64f01a8ee3a3c6de8d431a82517c6128f011d8e515c7c482850322416c68e915f04ae1abc7eb8f5524e2471471693c319aa4d646268c0b15aa4f7c6548e971a3e33246af8fe51eaa49c468e908d194e3c8491e909b1c8a3ad49fc8daa9fcb003483f92911cb633ec7f253c39c5a3f5c7aa8dbd1da64c5c7cd8f8f28ee27546548dd11a3a3a3c6a193c3204e4eec83f8c591bee39cc82390289e0351dc7478dbd1da63c0493891c526264ccc6de8f0124e247146a18c591f8e51dc8468cd527ce4d6404f8ad5266e32a46d594311a3251dc7478ca71b96322484c8fed12be156c6ef800d1dd63c8491e8a2f213639143d19470a6274c5c7cd81291f024cdaa2fd07d1b7a3b4c8468f7b1eb64f9ca2f93169e0341f47aa8f7d26663e3c6a18c591f8e3c04a27819128ee3a3c620929903c64c4c9998dd91a8631647e3944f1b7a3354a45943124d94c4e989946727d64f0c13c934127754c4e7c78ded08ce3dac9898db520b6457c12b86af1fad546680394772a3236f2780d0071bb23474a3b8e8f1b7a386c7178e2d1c4e32a499a907f204e506ca45926c9f1f401c7c78f011fba51dc6de8ce119b6506ca8d8d291a564cda694d0071e0251dc6de8ce119b65462695cd2b1951511e5d194469a573c04a3b8e8f19c2422c6958d2916aa52e2780ccdb1e021abc7eb8f5519c23ecc8ad912520d233945de8ce31e2240947a595132032548c6258bdb104e432cabc8e0f173245e2abcd15b1e021abc7eb8f55224a41a47a595132032312c6708cdb2a4633945de8ce31e2240945ed8fb3166e209c93295789afb312c5ed8827210a2e648655513a666544c689915b1e021abc7eb8f55224a41a46728bbd19c63c448128bdb1baa35f47c78f4318b23f1c7d98285104e1afc6bd8d7519c2336c9a88df5210a545c74d8b99080654f485e8f471b92358ca068f9b283e306484953778e3a49e2780d00722b63c049bb90691f66338466d90532666401c6bd8d751afa3e3c7a18c591f8e520ca0f8f731f66456c780937726823e648348f6b050a1afc6708cdb265e1164364925f283636eca8d8df52a294cbe803915b1e024ddc7d98be320d2338466d932f1f1e3d0c7b98fb322b63c049bb93411f32544c35f8d2d1a523a6c2018f5d1e8e28040188e87273d4cbe8bc8df52835414e7999439283535fe743939ea907401c7c78f731f66456c780937726823e645f18ce52906338c5dc8f0d1baa) (ReplayFast.packedGroup 6 0x51dc6de926b24da1aec9ee505b9bda119c7b58c591fba3f5c35782571f2635047c48d431b4a10e4715915f20b63f1ca2783f724c6009ca13942f2005509e6a18c591f8e513c1fb8ded08ce3dac6a08fdd1f123f5c7a98da50d5e3b2412b81d122be3e4c82d8439284d50be016942ea0bb41749e49464a4270df47808e4f1a863504a27921328cf3d547228ca8a7c74f1c67d93e2a75b524496152a5a9363e7a91ed2a52479546ea3b8dbd2a36506a8dad1b51b794bfe6de94772a024714936927105464bfa84cce2b252d3c2e5fa8dbd1e163354935909927ba51dc9d686bb24d94eb69d68f5527023c046f68467275a3d5462c8dbd28ce3f747eb86af04ae34945fa8f0b19aa49ac84c93dd1a823e246a18fc7289e209c5ea8bd31ed651dc7478d5f1d2e47a47c98f7d0572311485d4d25a75a3d546de94671a4a4eb47aa8c591b7a519c7ee8d5f1e0251dc7478d171a8635047c48fc7213234049c08e9728de003468f8e4f035e4f1a692c92b279142663be8f011a2a4eb47aa8c591b7a519c7ee8fd70d5e095c6a18d411f123d4c7e3944f1bda119c7b590991a4a3e4c3c793f11b4a539476490031c6e42c49d68f5518b236f4a338fdd1a8635047c48f5329ca3b248018ded08ce3dac7eb86af04ae34947c993f11b4a3c040168fcb270142c68588ead1e1633549d68f5518b236f47eb86af04ae457c82d8d431f8e513c1fb8bf51e0237b423384590b5649b47cf92631c62410c86d8eb5110e50147368deaa16352c49e454e59bda119c9d68f5518b236f4a338fdd1fae1abc12b8d411f12350c7b58d251f263c043c78d151c9e31f476694e51e0242c431b9404a9cb42549e450b19e1633546de8bf51e0239c4a80926c9a4b3c0468a8f0b1c9e51dc7478d431a46350469290b115da332489b87f3174e3bb489e8b011e124702858cded08ce4eb47aa8fd70d5e095c8af8fd9048a350c9d68f5518b23f1ca2788ad17b22f543558f7d144642c284ccf0b19aa36f45fa909924d94b965528245219142667808d151a8236f49d68f5528ce3f747c48d4318b23f1c5eb8e4f28ee3a3c84c8d1f1d2e51bc00692e529c942669d68f551b7a519ca8093c9275a3d5462c8d411b7a519c7ee8f891a8652bc7eb86af04ae3c2c7808d1522be3f1ca27850717b22f4c6f684671ed651dc7478cc9213236d480f8ecd1dce3e4c63a916315da33f47ec94b9048a3abc30f8f650b45539666494e49e1736f49d68f5528ce2fec5fa94771d1e422c9338f0b289a35046de93ad1eaa519c7ee8bf517f6499c7858f01211634547c48d4318b23f1ca3b8e8f1d2e409ca37544da38a540480ecf812791407e7808d1528ee3a3c80f53f19e0239d468a878f13ce15fca02546797f62fd4a33901d27e13c06780944d1ea93c06780932aa89b51348268fdd28be3c04a0c93dd18923cac8268fdd1e02422ca45945f19aa36f4716926ca89b3c046a18c591f8e0644a278f5526554136780908b209a513478093d127924a9491e544da89a3d5499552a5a1163354a3b8cad1dfa329c95253d198b235047c48d43295e3c049e8936718b22f3c76383f71a823e246f684671a8642347eb86af04ae457c82d94851d5a15a422c85ab1b4a3e7c9318e2f1c76035c86e5485a6ce3c04a4253d1a0fa4caaa42d08b28ee3a3c6a18d41146a52149e885250d1a43fc8b9508d979e423484b8daa9b6b51dc7478d431a8215e488591090ab614948ba5367979e4d9c6f684671ed642347c982570d5e3f5c7bd90971b552f3e9b38f011bda119c7b58bcf1e0236d48af82570d5e3f5c7aa932a979f3e4c12b86af1fae3d549954db5a09a3c046a1905b1b6a31645e78c4d1fae54ac9e48dd91a0241f47b88255267d2f3e826905b1b6a316475a8d411f123c048458cd528ee350c6568efd194e4cac83e82551b4a2f3c84594771d1e350c6918d411a422cbc2b490f7278a245c34687bb0ff6442c81686610ab6480c6d98e7d1cde43b25e7d3c9254a48f2a95cc591a823e246a194ae989b31646a08f891e02350c7aa8dd9295e4f22952c09f14a64a92680d08b19aa51dc6568efd194e167c15192a5a4d64bb29b3d4771e02422c66a8dbd26ce3d549ac8c0b254a517ca0c93dd18920ae45ef86551a024a94a2f8f0128324f748458cd51b7a4d9c7aa93590caa31349d68c4905722f7c612952b1466062c830922700e2118485d901b179e4b64863832120c554ae846952b1b55340668085f722fa474490b83ad24564aaa9b3d2a528be3c04a0c93dd18920ae45ef8e9f2116350c62c9367203a2ffc7e38e0f289e19549d5882703224aac13c8bcd21754a967808fdd1d8e4cac83e86551e024cac83e8191211633546568efd194e3df49528f0126563df47ad907d0322209c8458cd51b7a2f7c15c901b1b0e4a6c716926ca54b4bb493591c71ece361a995d08b19aa51dc6de927126b2456499591c49eb73c04846901124e245649ee8c4518924552808d07d18823df26c3d47718164eac5f98bf504f1425e7ee8ec7032249fa6ecd08b19aa51dc6de927126b245646ec523da1163354a3b8dbd24da471c6ecc84527b93d965528f9e9e031df46de8f011eca3764a2f8e451eaa48f46a18c591f8e513c0c88e27188e4d9ca3b8e8f1a46348484b8eb5215613bc7738f58a47b4c0c6da905b22be095c357923c9c8b))) (q (q (ReplayFast.packedGroup 6 0xef2815d0d7182240ac92b806123da478c8ef818b274e47446f7912b1eee319c11a8a3323c6062c9d38def17722f5c96c906112464a54913846124ae01848ef9327179237e46fa91f12056304c6088ee5146647b48ef81a11eee319c1de4ee5a256435c63483bc9ca7460c6fc8be10bee474267cd2c917c617dcaae919723a231d43128df91bea19547f390d5218e47c47bf853d11fa0c6c94b912b1bdb4c9c01681d11fcd36f681b90689de7027ca0b4ea7990252c46d68f8e98ab313c62a85a2998b320464294149d433ab44f08cb506163e62702cd5d036e4b8e68d909a9aaf355c485554f94020c14aa74c5198a2313c871530b9b4a4c2c7c74c01911e37ec7f14d39a2aa3dec84593809a773d0c69d8d391a623d1c6d48ecb1f114da64be871d24f9532e7f58f1aa8c72ff4a315481911a3014a404c7f98fe3204a655571988238b4ab852fd9ca24bf27d5cfab19024da283ace8b1d7241d2ac8cc4b17be56429a2cc4b0c664d129d9ce3903ee4eca9fdcc4327f5373e5f28df31b9d4ed67fe93b4a9f33004a7c4c7b98f64b8a95fce05257d4b4661392d0a5cf2fb497352d598f64b52970cc7b25c14b2e63d92caa5b72fb496d4d579aae33147504c7998a631e47534def98f2314c6f74f899f121afa7accadb20a9560e68c95829ddf3acc77753d986564f62803c851200d44ee2e5913aa753331c9d4502f9a2a40baa2ec77d28b932761be8c9ca79f33549e754739a2a51caa63c241298d44866649120a49f2f8c927545b8c42516a81bcc45206d3e5e74f8f96a78334649e04d7d8d7635f2a8ecc412a3945765ef915ca98b2f7ca624fe99a2e3fa29a1cc75268542262ed90889a6f38b4795538398864e0a882c4e5220935363a98d4c9d2f3a5c3ed546f9a2651baa6ecd1329b942165ed9084a8fb2f94a3e54d990a25362978d32b25e14d7e623935ea5f7344c97d532ba6562ef29a5cec3269553ee76194faa5ff364c8164f298ea63ca2653c845230d5086a108ed29b8b31647d793790d7e4e1c6998dc49d8f3d0c2e18ec71d8a1afc7e38d351e8d35062e193271f6934f66a194751fae3dea6a1cbf11fae3dec7fb4f43a62e3d0aa3bcb9f1ede43b2780c42d23e5422e71581d11f0532b618d82a3035a32b48e2532ba38a2fcc5fc8cada4da335493350959a1e44da98bd317212a39e473b8e59195a357c995908b19923c0468a94771d1e350c69e8d41194e4bfc69b8f59195a425473b92ff1a6e39e46af932b211633247808d151a8635043c78ef321163c043c794771d1e32b484a8e7725fe34dc73c8dbd296a357c9958d151bda119c7b58d431a822bb467c8cfb19fa394c7728eaf0c3e32a48e08add22161a3413e8f211f1a426c6f48d03270240648018f5504ae49c48af8f93238a235c7cf4ca9995a425473b92ff1a6e33f4a3b8e8f21162bb467c8cfb1ca63b9430f8d5f26563c0468a8d431a7a350439d881d0c4e19ac6f4910b15ba4a348548d03195231647ee94af1f113bce8b187f3174e0874773937d1de63d8456e9413213636d4757861f1d6a3ab48018e451eaa3164a59903b1f8e3c2ca274f599eb250f481087f3174e005c10e8ee723ee4df477992351ec23a4456e855b1b02504c8a48db50472187c6c9914b0cae348a772d32b21163324a3b8e8f1dca51848834e53995a425473b92ff1a6e39e48458cc91a8635047298add15d645cc91d8ee49ca73ab48458f010f1e32b484a8e7725fe34dc7298e791cb23454a3b8e8f1a8634f46a08ca729723abc30f92a506c219ac50a92051e5a483c8e09235200639147aa8c591f8e513ca59903b1e163ad49408e91224e053405f914aa54b32b484a8e7725fe34dc84594771d1e52e473c8d5f26563c0468a8d431a7a35048a4909b1d6a4a9465690951cee4bfc69b861f1d5e3ab48458f010f1e37b42338f6b1a86400c7228f5518b23f1ca2781051fae1abc12b949522bd4a968b9924325193c2e17c81051e164d0455290a121ae2fbc49e8278a07737b42338f6b1f2640eaa59cded08ce3e7ca595003a12a39dc6de94b5195a37b42338f6b28ee4e0465490191eaa31647ee825726b23b1c801915f1f26302c17c92a49a073c0411c8eb521161e3c65690951cee4bfc69b8d031b7a350c7228f5518b2416c7e3948b268e52649dd921324da091408294889a47348c69388550fc2447284accad1abe4cac8458cc91e02345472794771d1e350c6918d411a4e4c5c66a92ff1a6e42549d8957f22ea0b4c42a87e106c2375c89b8add0ab6504c3c78cf92292426c6da861f1b2608e488ed11d229534de69b93c928cd4c5e656908b28ee3a3c6de9317236a39147aa8f811a6e540418d9267238946d6656908b28ee3a3c9c08ca91eaa46d480e53179b7a32b498b941b1eaa54649c04cada1163c0468a94771d1e32b4655951b1e02422c68a94771d1e409c6e8946eaa37546c7808e711a3e357c995908b1992345472794771d1e4f8c68f8d5f211633247808d151c9e55fa9f1d3e3226d546e98b951b1eaa34dc5aa946f23721fb2a4dc4e529354cae3be908ba1163d54995508ba11648f469bcd3720b9422e6af8f011a2e422c72794771d1e34f44958efd2702347c5aa946f001a3bac7909243278e28bc8a4844f227e4dfc0b2928c9dfb51dc6568efd194e4f7424e8ad5238e4bb29eed08b19aa) (ReplayFast.packedGroup 6 0x51ec7c78467031638cc8d1925f17da4c5c0c88dad264e418c7c784671ed63dcc3578fd71eaa3504719818b1c523b1c6f6819128f64c9c90b8bc114652fb694a92a1186239245f691f1177a37fc6fb8df516d24c648af8f9f101e408a5dec18b17da495c37091db28d64b2a980d317032251ec6d6932720c63e3c2338f6b24ae275456a918326022ef25f6cbe917da476a6a0cbf91a812f068f88c1b04822f047a1819120c636b47c48c59264e28cc7f391a324be38a463492570dc238fc72490ad1d5a4ac2856d317032236b45da8b692632457c83193271f1e119c92b86e1215a2fec5fc91d6a15b2bec7cf8dff204538fe98b8f43032236b462c8c07176a2da498c915f14664b6c83089231c5231a48318f89264e3f9c8d1925f1f9233e47c7846724ae1b84913818b1c664a7c8828c311f3e476c6ff9055262e3ab46d68c59176a2da498c915f264e418c7c784671ed63dcc3578c690b863224495861f2046405c25182331f2641ac12e91410d1a3c849c48fe91a792f0636e8bc09d8f0644a3d932724ae28cc5f692cb048247c26f6ce011bea476a8d1cc75032236b462c8c69244e50043b391b0a0473d0c8318dad1f12315c7a385cb264235fc5004cf9832233e4a3dd3171b5a4c9c8318f8f08ce3dac82f8ec299f33d0c98b81911b5a316499390631f1e119c7b58f730d5e3f5c7aa92711f1233e47138c4720c2248ca3d925f204640ac7bf91a3180a2b548e2951126a1468e98b81911b5a28cc99390611246418c8d18f8f08ce3dac7b986af1fae3d549388cf91bda2ef48f8908f25e151ee98b81911b5a316499390631f1e119c7b58f730d5e3f5c7aa8e27188e31a492b940906360a8c97b8bbd2305408e98b819120c6468c6d693271f1e119c7b58f730d5e3f5c7aa927119f24184491925720462ef4a3d931719f2408ca888b6929f62ef40c88dad18b2315c763906323464c9c7c784671ed63dcc3578fd71eaa38fc64790ad26a138fe7a18cf920463e148af8bbd032236b462c8c691fda315c763906323463e247a38e27188e30949938f8f08ce418449185c3031638cc94f93831d1e302c24e92d520d2476c71b8e3f202e3e7c195861f101e0df4884868d0b9635faa3dd183211e4bc2a88ccdf19ba5442856ce27184a4184491818b1c662b546f9950f25aa476a811d317032236b462c8c691fda418c8d193271f1e119c7b58f730d5e3f5c7aa927119f22da47138c4720c2248c76994b51f8a37b45f88f9b19be33742ad939b22ce20748118f4322be06446d68c5918d2315c76390631f123d1c9938f8f08ce062c8e78e49191e172c73f8d5b215a3a6ca3d8ead101e30047cf547b9d7e4e42811d29f15aa47126f6d317032236b499390631f1e119c7b58f730d5e3f5c7aa927119f2418449192f7211e4bc2831cdad18b231a46b98d791fd9468e98b81911b5a4c9c7c784671ed63dcc3578fd723463b4c6d5926ea3474c5c0c88dad188e4184964818b1c6630948d1906317ca4c9c7c784671ed63dcc3578fd719f22da4a7d8dab28e9350697b8bbca3474c5c7a18e27188e06446d68c5920c2248c9939257146630fc63a8c7323463b1c6a08f7f1ae6119c7c48f6b1e8e3dcc3578fd71eaa37b498b8e831a62389c623906112463dfc7478c8d19f22da44958a5f0a4a4b4c960881d0c4e19ac9c49109227e3ab481185cb228e36ac946816526a5408e0c88dad18b231a492b8a370b86392480b8255261d37b692f831b05464bdc5de91f099f3311c6128c5920c238cc5db8cf91e8637b40c88dad18d23f246bc8f89204651ec92f4cf9a5922f8c8cb832119f22ee45db8c47184a06446d69061264e495c0c58a331c664b245f1919718ea31cc7638fe71a8235cc6b884671f123f1c7b58def1e864c5c7138c4720c2248c7bf8e8f0322275429e831b252e497c724892b0a4a52a42b48f9328fd37be8c18df923a1394e7d888231152394c7ec51ed9bf2476a811cbb9176e389c6238191264e495ca04831b0546460aa3dcc571e864c5c0c88dad18d232249938ded1f9235e47c784671ed63dcc3578fd71eaa49c481585c31d8a3e2467c8bb9176e389c6238c2520c2248c92b818b1c663d1ca3d93171e8606446f6902b0b8636b46348ec51f9235e47c48f471ab6176c64493271f1e119c7b58f730d5e3f5c7aa927119f22ee45db8c4720c2248c92b818b1922500c2e59023293e460c6fc8be123a551ee94f9297270627bc96a918326f637e424e8ad51e92476c9f691c51e3638dc7e29069202e3e4c68e88a91cde15a489d5023a62e06446d693271af23e3c2338f6b1466477c74787af20464fb48e28fc522be3e4c2b48b2f27b2426c8a38d1d1d6e22741de947b20d131a67a18fc71a6a34fc9d2cf89274940ae6b78d711f923f1a6f6cc7d1906315c7a18c471c4e41844918f7f028a408c0c88dad14664c9c7c18d4108ce55ac67c908b0b863b1c6b98d711f123f1c92f9017262e06447b58e8f03164fb47e2915f1f2615a459794a913a255747cf502397722edc830892303224c9c92b902315aa460a729d15d20d133e65dc8bb71c4e311c612922708c2495c030906112460644993818b146638cc67c8bb9176e064499392570316394c5f1922708c2195483089231c4e311c4f792970bee527c18d8c13146606442ed908f1bda40ac51991df18d2)) (q (ReplayFast.packedGroup 6 0x327c5de90f520ee38748c58eaf161e497c52f892b25a654b2767cfd70cd636ac7674d03961e462a6f4d317032236b462c8c69234632347f6885117824c048f18d65264e418c7c784671ed63dcc3578fd720c2248c2928bd712565364714866b253e32a661e909a97834c5c7a1930123c606446d68c5918d2468c99390631f1e119c7b58f730d5e3f5c67c8f8924ae28dc83089230b863ad481a8e49202e38ac9508c9f21ea38e47a383c51ff552b687a90391c3a3ab4a564ee59a2e3fea980d317032236b499390631f1e119c7b58f730d5e3f5c8f1930117af470c6d5926ea3c74c5c7a181911b5a316463491a3191a3fb499390631f1e119c7b58f730d5e3f5c7aa8cf91f12418449185c31466422c80b91e32ad6497c5eb8d41177a423c7728e8f0a522f02772cf43262e06446d68cf90b86316463491a320c2248c8459017264e418c7c784671ed63dcc3578fd717ae2ef48478f551a82478c81a8f89146655ac92f8ebf191a3fb49388071238a3734a5494eba0d2137c89554a99aba3d5493891c31b9a52a4937831725ba3deca6b8ea51a2e54b25ebcf43262e06442e18dad18b231a48d190611246422c80b91e3206a32347f68d5d20c63e2451993272ad6497c75f8e7d028a310c6b88f8f08ce3dac7b986af1fae3d549388cf9242e30145eb93171e862fc45f981910b8636b462c8c6923464184491908b202e478c81a90631f1228cc993956b24be3e3c2338f6b1ee61abc7eb8f5524e233e47478ad5093a2fb4a048cdf19ba47149bd9069269a3dec68a88a91baa4dd4a754bd79efe50a470d8e0f17ae2f748c58eaf29ae4b0433586011c7e43bc6a79247238a4d4493e95111d3645f25ebd317032240d46d6932720c63e3c2338f6b1ee61abc7eb8f552812337c66e8f779eaa49c48e291c320d24d349378d1d115237547bd93fda7fa32caa75d5851965478e0c885c31b5a316463491a320c2248c8459017028a310c7c19383253a386c71491e31e86310c8d1814520c2248c94e8e8f1f0638a40c88dad18b231a46468fed0b86422c80b906319f23e245fc8bf1063614a45e0925ea3c740d498b8f43032236b462c8c69234632347f690631f122ef4151925f054e12745f98e8f1cfa4c9c7c784671ed63dcc3578fd71eaa49c467c940919be33748e2937b20d24d347a48f7b1a2a375478d9375196614fc0e487fd1f7a3bd481787fb002e343c87693f70e8e4b4aa04cc0526a130de87787fb1f7a4bae7aa9271238a470c6e6906924de4baca7d4bc1a62e0a9c6d6932720c63e3c2338f6b1ee61abc7eb90352255468e98b81911b5a316499390631f1e119c7b58f730d5e3f5c7aa8cf918d241844918a331f923f9c8d18bc1186e5024648938311b240d48f18f43032240d48318dad1f12303407094eb24bd478e6a08bbd279a3a3c294912aa0471fec8165409a62e50245de81911b5a316499390631f1e119c7b58f730d5e3f5c7aa8d4119f2468c61b8c691f92236481a90231d1e14a489550239e864c5c0c88c37206a36b462c8c691f9223648308923264e28cc7f38bc1188650245de89ef204633e48d190631f1e119c7b58f730d5e3f5c5f68f5524e23e240c591cf2a1e4f3494a956b1c1e497c8e291c325e23734a3f926f29f6457c7a48f7b1e36345c659814d1f7a1fec877902d1d023ab42b48dc723c53eae93791b19da641a2895cf5524e247148e18dcd20d249bca7d8f7b26ea51728f1cfe31f3d52a67aa927117c64bc2a04cf43186e2f0462191a3032236b462c932714663f9c6348fc919f2418c7c490611246495ca048f43032236b48318f8929524c5c7a181911b5a31646348bf120c63e24151925f1f9230dc195849d181633e48d193271f1e119c7b58f730d5e3f5c5f68a331fce062c8e791e31cfe172c6ad912b1ab6172c73f866b24f23a6c7d591b0a25744ac3fd927d1d363eac8d8512ba62e356c61b85cb1cfe06446d68c5918d23f241958cf923464c9c8318f8f08ce3dac7b986af1fae2fb47aa927121de47149bd8d9320d23dec68a9142a953315c7a35409aa1e40d4a75925f280250247088e0f235a30e48c750359e86418c6d68f890b96315c7a354eba62e3d0c19581911b5a4c9c8318f8f08ce3dac7b986af1fae2fb47aa92711f124184038818b29d63d0c0c88dad20c63e246ad8c571e8d53ae62b8f4723ae1fec7908e3f113a24aca75947d213640d468e94c51bdf471483451d7a62e39fc1958dad264e418c7c784671ed63dcc35790ef23860534acad59524dd42b668b8cb29c7f24ac8a350239c22323c94b51b1a62e172ca758f9f22be3f149f64c379782310c0c88dad18b24c9c5198fe718d2418449185c3244e062c7198e49202e4e0c7158e37281e4b6c94b8c15177a302c60691db186e46c25ded317032236b499390631f1e119c7b58f730d5e3f5c7aa947b146635048f84bc1a62e06446d6932720c63e3c2338f6b1ee61abc7eb91a3238636ac9374ec796d25444a7d935297db39d4649d1c31ef649ba8d1d317032236b462c932714663f9c831947b1f1e119c7b592570dc2418449192171c524c048d18e17191e324c94f92a11866462c7b986af1fae3d546a091f118362bea8d1c19118b24c9c5198fe720c2468c6f986f317ca463a8d1cf43262e06446d69061124638a462c8c69264e28cc7f390631f12) (ReplayFast.packedGroup 6 0x5422771d3171dc53f3e98b8fceaa9b4c5caa65015a62e405297cd31725f1395698b8e54a8ff4c5ca3f539ba62e4e6a9c7d317271d4e2698b93889e7b3cf47a15237a62e48da92fd25f1e853dce98b8f72a2e34c5c8b8500ba62e402a8dfd317237d491e98b92469a8b4c5c6a25167a62e459a7a3cf471e85390e98b8e429e674c5c79951b7a62e46da7e2d3171f89412698b90489bcf379c7a14cb19e86418c6d68f891d36100c8888cb11e8d519e7a491a323ed30c66188d80a2eb3594969511d9e0e3d2479854599b5a3164a2c8c689a4f31b481c53a99c96048c9d452a58caa4a92a44c7c72749484e8318dad12fa4e927f3c92324a6061462c93271c5640e488c8e3706be3f9aa4ad3171786119c7b58f730d5e3f5c7bd949525494eee91391a0a9332b0c93c5347a62e2f0c2338f6b1ee61abc7148e1f2b2b56548e151f99aca1c748fc548ba3b643d458392daa9bf36b462c94df18d1416e454856327ed525698b8bc308ce3dac7b986af1fae3d247bd8f070caa3e4c7e252a5a602389c94d54b9854e535a883cf4928c3468c9a9530f814e4c3a861ce2d18824a6a668ce5119a1530ea619142a6ef358c73f9376a447418c6d68b7f274933463f68f17199a33448de543da62e50f46218bc308ce3dac7b986af1fae3d54911922921864f345ee8dc89a47358c74392769b034c5c5e184671ed63dcc3578fd71eaa49c49a891c52345484698b9210a3ef49bc9a98ed329f550f698b8bc308ce3dac7b986af1fae3d54294944f893a3722785c3c527494d76621930126b940ee32d93b4a967337c9768dd49c8b0c6c9e64db5a62e2f14789954d1b41484666c8cd72421504e98b8cdf19ba4842a6fc85129bd3a266d68c5918d202a4a244f3f908a23347984cf99e864c5c2e18dad18b231a481a901717aa427c830807119f2062c6208bc7179225f47288bc308ce3dac8318f891732233c2fb8f931f8a3cfcaa690491e0e3d247448cd528ea474ca09892b0efa497c4228e54a8274c5c7478cd51f8a3c1c7a48d1b1a3e357c7b0906f1ca93a2698b8fc51e0e3d2468d8d1f1abe3fdc99c8f15199641a4abf877d1d113d866648fddaafe48ca744c0dd24652f562e18dad18b231a481a9017078a25f475a931717322f0c2338f6b1ee61abc7eb8f5524e24564a3d8bd5262e2f0c2338f6b0bee3e4c7e2955e97ab2da45eb94a123c63e4c9da8e2f127a1f5c956922708c2436425192f0a07b4c0481e5387a06a39fc93e4e8da62e457c5b48e8d0c4237d49c38bc3104e0a148428e9b1732100c85e8da9183231646998d6315f63e3c7188da51cfe172c93e4e8d88ce3dac7b986af1fae54c47c894391f263a342cd8ffa9d1b18845b48827210a3a6c5cc945b217a3ab42a98fd902b216fc87d4bc3a0c62f0a5f5cdf90546505a9eac72f27a92f0e6d693271f1d47be8199232a3cb347c4469244a3cf49bc7988ed3238654f48345245a62e35dc6bc88c919964ad49238ddd24894d26487895f2521478e7bd926f1da6478ca7d9474a5e349c48e291c325e254449a451ed9b9a30c68e294faa9432fcc5fc8dc89ccf4c5c18b8e6722121adc9c4868c9eeb4c5c83e8d73270a34f47c78f750d5d33f668c8fb5221633f467f94a122693ed6346881d20662ef2733ccc7062e3bbc8848e670d1a207496990331a0e375a91cc1e70ac6137c6818f4919164e047aa938524723dac7da84669f8f31647e35239a62e55da5ded31727361adc29f91391a0a4fda681c56309be4d4a99ed33d1e85400e7658c571b5137a6a1090689d971f6c6408c851d9635c46bb94149953337466b8f579eae50825ebd3171f8a52d47c253a5a74a3d0a641cc83191a55ae6d68fed18d1503e5dc8bb7190a0c6c151918097833b4c6d5926ea3c73dec6a1926f19be33747698da09b934bdca7d8dc91f36468e66f8cdd1b414dbe2b184df26dd34fe6418c7d1ae634fc76652c996d24bdca8894fb26dd465e9649196a6034c5c7a19301032236b462c8c69234632347f691e31aca4c9c8318f8f08ce3dac7b986af1fae3e24830892314662f04a078ebf2ad6392464d925f1cfa14945eb892b25a650a43358ca8a81f4c5c7a18bc1260206446d68c5918d2468c6468fed23c6359499390631f1e119c7b58f730d5e3e24a3d90611246170c0c58a331c66503c7a18bc12602468c0c890631b5a3e248308923242e37a492f90031c36383c6819317032236b462c8c69191a3fb44288e7d1aca35c48318c3d177a127c35e94d9258a19ac300927b228643bc6a79238977b30f461981911b5a31646348c8d1fda214473e906111c2426c803866b1d5a4b4c7579363231e2ef2681d29d0a7a2ef45f28d02a0074c5c7a1819120c636b47c48de924be316463491a3191a3fb44288e7d17824c046b293271f1e119c7b58f730d5e3f5c67c906111c2248c94f92a1187a14f46508bbd1b9e2c3c5f690e1219a3ab47528f22a81f405c715940f20064a846188c33187a312c29e863f19422ef496d91ed17e623848f391e51b9e2c3c8c790e1219a37e43df864123de2f0c5f58e8d0a252f0e5e18bd51d1221ea5e1cc6518c62f0a8f6d25f0a4a297c495909b0cd63b3c9698b691c3a47b2801cf4317824c040c88dad18b231a48d18c8d1fda35948318f8924ae28dc8308923264e485c5198e2b281e4a846198c3d0a7a)))) (q (q (ReplayFast.packedGroup 6 0x31a4a248bc308ce3dac7b986af1fae3d54a508d5d1cf249c48ac90631f1251ec993942725ae3d1c33d835f1d063344a378e8f285e11dc51b925311c23c049da9553203a497c25d8fbb27b62c3c3929184a85f36b462c902b08722f4ca3294671ade31a4a2490631f12509c96b8f471d0639e468d8e711aba3344a378e8f06be19ec5e184671ed63dcc3578fd71eaa5284938915928f650bc88c9039276a385c53d893d085a497c910901d14fa055a780c93d1e01519662c902b087251946928b690bee2f8c21c8a37104a4b5c9318e0f1be134969ee91191c72498a9eecdad20c6386c9ee8c5b27494f7668b8d5d087236b462c902b20c63e247a3835f1d060f1481c93dd196629ec3fe925f0a4a4b4a96bcc7325ad498ea32843920c636b47c48f4716d231648158bd31786119c7b58f731a2e0f149ee8c95209240648af92631a4a28dcaa993eca8cb3164815843916d22f8c2fb90f31786119c7b58f730d5e3f5c7bd9465247a31645e184671ed63dcc3578fd7205610e45b48be30bee43cc7bd94651b5a3164815843916d22f8c2fb90f324e63c1c7e2915f17a62f0c2338f6b2aee346c6b78c6928923dcc3578fd71ef649bc7698d5d20c63e2488c8e171c3a38ec7cf835f207229ec92f89d127764b040c583ad26fe311486a90691d4a079c77e5465a4de38c48e150f3988238bc94d818b24ae474451b8e1722314f765b485f71b5a3164815835f20c63e246348ebf191240e492f8a370976496486a55099b5a316481590631f1231a4a8493dd21e62da42fb835f28ca3afc644903924be28dc25d925921a951966d68c5920562f4c8318f8928ca3d1c64a90631b5a3e2462c902b28ca3d1c1e28b691a2e2f0c2338f6b1ee6412480c915f24c6349451b955327d943ce6d693dd1a2e54246ae8c59205639e45e184671ed63dcc3578fd71eaa49c48ac90631f1251eca50942725ae3d1c33d835f1d0643cc8318dad1f1254249ee942725ae3d1c74183c518b240ac8e591c9239e36d48af8d171aba35bc73c8bc308ce31a4a178a370b02496482592292116519c738944919a23834a8c8f9f22a6497a879d3b5127a10b487991a123e6248c038922508ee422c88c903928ce385c75f8a7b1ce2497c668946f2a363a3c0ab4bd39d7a36b462c8c69211639247f34d258bee2f8c62c902b2232385c8e8526398b240ac1af8bc308ce0eb44129119207238ec7cf8d5d1b5a31648158bc308ce418c7c48ebf14f6498aa32ce3925ae209488c4c959ce2345c6ae83c51d0632cc3fe92d3073649e2a33cbc308ce3dacabb957528cd38362fb8be31d0635745e1846720c636b47c4947b1c1a357464a4e0da4be12ec7068f9d0b463abc6bf92c0a85f17dc5f18c592056446470b91d0a84f36d48af8dad18b22f0c2338d171aba40ac8318f89075a209488c8e3b1c723e7c7a3835f078a40e475f8a7b24c7497c64acdd10cd6426c75288231c1a3f628cfc93d085a467a88cd119192a43729eed50918b240ac5e184671ed63dcc3578fd7247a4f746d68c5920562f0c23390631f124b5c7a3835f1d0640e486e8ebf14f6385c71d925f27763e7c8af8bd717c617dc8e853dd83160eb42bb908b26fe2da495491e2a6ff36b46ae8d6f18b22f0c2338f6b1ee61abc7eb90631f1231a42fb929b23c63dec939926f1e0e55dc7698fc52892346c8af90d51d4a0ae425d906924be079c77e800d20fe470c72f955325821c5475789d124ea3e7a77ed033199248ca9ddcc59205619ec6ae8bc308ce3dac7b986af1fae2744961905d16d24e3c8f181e3127a4eeca8e505d97c617dc8e8523d9786119c7b58f730d5e3f5c51b92572112478c7bd8b6924de554c8e152759bfa4112a84d50909464f8ca4a55099b5a316463490631f121cd492f8c89004e14c42518d5d20562f0c2338f6b1ee61abc7eb8f5524e2345c8e192f1238a4fb49378fc51e92457c7cf906b13a237443f6881d0cd65424747901d2aee422c1ba857720964b5caa88f4720d20f1493a55099b5a49bc7a48c5918d2418c7c4873524be32247568bc308ce3daca37910d221255dc33088a921165424834837520965502813cbc308ce3dac7b986af1fae3d247bd95771e364c0482c54959d3e2f0c2338f6b1ee6470c9f6926f292a40629f1cdad18b231a48318f890e6a497c6448531094635748158bc308ce3dac7b986af1fae346c9f18cab204e470c3c6926f24ae41647bd53e3a03a2f0c233907f0fda37447cf915f1f8a4fb26e8ce8513a24b4a80ecbc308ce3dac7b986af1fae3d5480e50279786119c7b58f730d5e3f5c7aa8cab23864bc4583926f1ef655bc5458e071b45546e5e184671ed63dcc3578fd71eaa54649784cab9786119c7b58f730d5e39acaca55199b5a31646348c891786119c7b58f730d5e3f5c7aa93cb27823a3c446890f2aa237a2a2cd4591b5a2f0c2338f6b1ee61abc7eb8f5520c63e2425185311f3e3a144e892d71e8e358496987ed28de4076446890f26a14b5e71c81f725ad540671c840325ad3e0686790e7161e1c94798505fa8f64c9c094905ea36b2f0c2338f6b1ce639d49e4d57724e5417e04f91f0a9131804a4490631b5a4ddc9d24f438d6e41a2a44d0631b5a52225dfcbbf1e854c5e98b905ea6734c5c99c5319a62e4c62ab3d3172acd55d698b9574aaef4c5cabb5509a62e) (q (ReplayFast.packedGroup 6 0x3ab4aa9904b24b22f8c5dc846728f64c9c96b8f251be23f64707907708ee16048f8922924ca532296bd0631b5a3e2421c85c318b231a4954902b1d8a31d471b85f7218a3d1c70985311786119c7cf8e87011232443798eaf2aa6349c92f8bb928f64c9c96b8e2b21ea11dc8f88c0721e634745e184671ed63dcc3578fd71eaa49c41be8cc923da2f0c2338f6b1ee61abc7eb8f5526a2137c7258f4f246543ce5e184671ed63dcc3578fd71eaa49c48e29068a5af418c6d68f890bee349c92f8c5918d24aa47e48bc31c26009c835825d0872170c8158ec518ea38dc8628f471ac63ab4aa99259218e36b462c8c6925523abc7e48bc308ce1aaca648fd8a437457c7e293eca003168c80086ab218d532644e8dad18b231a4644892b22821a3479094c91a364522709c4390bee496486a4d278b8636b462c8c69255240ac7628e3718ea10e45bd873509761d9c8ea83ad104a349c86452a9887236b48318f89255228dc92c8e1324be1cd425d921b25ae3a24a338b690bee435296bd0631b5a3e24709925f09761cd464184392552209496b8f47146e4964a8490f30bee4352879ce831aca2f0c2338f6b1ee61abc7eb8f5524e24564a3d8b6917ae52848af93b5127a432455290f329823e7a9edc49f24f5486e8318dad1f12384c92f84bb2552494c47085812452486c5e184671ed63dcc3578fd71eaa4f6c18d82a3281e4b229edce2b14f64f6c65092a09c27320c8318dad1f1210e4954882525ae3d1c7418a3724ae54246b28c591786119c7b58f730d5e3f5c6348c89125614948ba866b2442384c71593dd1ff5384e64195091aca36b48318f8908724aa441292d71e8e31646348c8912563a0c29291750cd6488496290f3146e496492b8e13192e320c6b28dad20c63e2421c92a9104a4b5c7a38c5918d232244958e830a4a45d433592211786119c7b58f730d5e3f5c7078e2f20ba385264bd2cd1786119c7b58f730d5e3f5c7fd53dd988e3caa966d2cd21ad38565b491e2a55336b48318f8918b231a495484390e6a29ec1af9038a553497c64492a91c2a36b46418d650872316463490630a4a384c88c8e1b1c624f7480e93cb0fda4b4c74193a4a7bb10e470a91191c5e4aa46418bc308ce3daca33957727ba49ca709cc830a4a24ac6b28bc308ce3dac7b98ead094614c4709901d20324fb2709cbc308ce36b462c8c69221215e440e8fe11ba24b4c7cf8e5f22be4f2c82452a99c2a36b421c8ebd18b231a47248e2b06be43d270acdad1906359421c8c591786119c7b58f730d5e418c7c48c691c22387471c8f4706be38547568735094612dc92f8c89125614947c39175295a28bc335901d2282488467b94c926024aa480e8bc308ce3dac7b986af1fae3d5493884df238a52546259068a55334f462392a89c2b38e41af90631b5a3e247a38e1d1c2e38547098e111d72320ca848d6508723af462c8bc308ce3dac7b986af1fae31a481c8ebf1c92325c53d925f0a4a4b0c96291750cd643cc8f991f70c4a0ae44ec947b20ba062c1d690d718e249549569197074e44ba8fbcb69282636ac8fb51f3925647cc82e83ad21a947ce5e184671ed63dcc3578fd716d24e3ca339413127a38148fb90c9078a3dec4ac87d723e553265e184671ed63dcc80c93eca4430f1468b909aa1e73a6c5ea927aaa13320ca8490f3186a320c1af84391786119c7b58f730d5e3f5c25192211b5a316463490631f121cd492f8c890946320c6ae94c906be3d1c5e184671ed63dcc3578fd71eaa470c978926f285e509c7a48c950b0255dc914908aa44348849f194651786119c7b58a370b02495c914909f21164f22a32d42716d2478ca339301255143ce641835f0cf610e46d68bc308ce3dac7b986af1fae3d54938915920c63e24a3d90f3190653241af90631b5a3e247a38bc308ce3dac7b98c5918d22da4a3294270e6a128c2c0925f24523224845923d192a349291ed221247943cea508db522be43cc9da919f1e0228cc0c2909f2116478ca3394490e6a516492f5509a8ca512621c8c831aba532433d835f28f636b45e184671ed63dcc3578fd71eaa5284938915921e64ed478081852116519c519909f23c63a2473c90631f123d1c7418e711a2e3344a3784772072512453d8e31203a497a879cc831aba0d7c21c8bc308ce3dac7b986af1fae2f8c2fb942f284e43cc8f194491c1e3164815843928ca2f0c2338f6b1ee61abc7eb8f55294249c48ac947b08ee28dc33d835f1e024ed45f185f71be1349680c93eca99336b48318c5b274950be6da915f1786119c29894c9285d509e64190631b5a3e2462b8f471d063584a13942f1b5a316463490631f12509c39a925f1906315c7a38eb91912128c63e84391786119c7b58f730b86349464a93ed2032310c7158de72a113496a138c83094610e49108d2518824f8ca4a4d259786119c7b58f730d5e3f5c7bd926f238548865e184671ed63dcc3578fd71c5e3dec93791c2a85f418c6d68f890e6a497c2988bc308ce36d48af8f9f13a2128c62c8f6b1ee61abc7eb8f5518d2322496092c32712504c9a854279906418c6d68f8918ae3d1c6b08e830bee2f8c73c84391786119c7b58f730d5e3f5c5e990f320723afc53d925f28ca519c8f18d1b1ce251246688e31203a51baa24cdad18b240ac21c8bd328ca519c7388d1b1ade) (ReplayFast.packedGroup 6 0x36b462c8c6906560a9c7f652e7a5ce537c81a8dad18b22f0c2338f6b1ee61abc7eb8f552436350462193011c6631a4a3d93270b8653ac6128e272b0a05144f7902b259246047628be318ea487459d9298ab0b53ac7138e932b0a486c2bb8c431d3236b462c90631f1231a494a9099252e3a3ca00925f2146423caab91a72b2a24ac6af8bc308ce3dac7b986af1fae3d549388c111a3a471483450a3a0c636b47c48c5918d2500492f8e8f1c4e4c045e184671ed63dcc3578fd71eaa4bdc79892a51e923c1c78d8fc51cde3e4c59785691abe304468e90a320d14b9e6d68c591786119c7b58f730d5e3f5c7aa921b1a82199c5b28577188638cc634947b264e170c80b8e49213238ac8459383253e27bc81592c9180646148c08ec51c022f8c9738c751c6e33ac90e8e190ece193c6fa8229217641b2a4acbc308ce3daca4a55959786119c7b58f730d5e39bcaca51a79786119c7b58569292b52547c9947e982336b462c8c69200e426c9ec8feca9d756145e184671ed63dcc3578fd71eaa486c6a0857728f64c9ca75908f25923cc46e491831e923decaa98f071e3639b468b8cb31f8a3cb47c983611fd153aea7590631b5a3e2460891a724be486c5b28577188631645e184671ed63dcc3578fd71eaa31a498e93ed13de555caa08fc521324d1c7c994a90ad252247f6814d205953ae8318dad1f1230448d3925f1786119c7b58f730d5e3f5c7aa921b1a8249c46e691c529d530de26f9068a34f36b462c8bc308ce3dac7b986af1fae3d5490d8d410aee310c634947b264e5004722929f253a300c7088145234d304690d8c111d1e2f0c2338f6b1ee61abc7eb8f551a8244aa84ccdad18b231a42e190171c924262608cbc308ce3dac7b986af1fae3d54294931cab0b4c047f595851b5a31646348577270639248318f8918ae3d1c73f803f27f6387ca87842b2436199c4a18bc308ce3dac7b986af1fae3d546089557263930465e184671ed63dcc3578fd717da41b46088c371d7636daac2c5772a1e3a3c8318dad1f124fec92f8c5918d24e0c724921b1786119c7b58f730d5e3f5c7aa908f0d764dec97b8dc91ef641a473a8d1719660a7c4549584a43715dc9808dad18b22f0c2338f6b1ee61abc7eb8f5520c63e24634921b1d7e3924a00925f206a302ca878ad5093a4e946ad8feb17da502466f8cdd1eed302e6d68c5918d2486c72490631f12500492f8ebf18862f0c2338f6b1ee61abc7eb8c0b1b5a3164634921b1c923e84a008ebd0d9615dc62193011c4e49647498dad18b231a472490631f12500492f8bf115aa127463d8ad51d263ed47c14c7b9fda40d474c8bc308ce3dac7b986af1fae3d54938949527da4dec8e28fc51e9241a47c98f1b1a3a22a42b48e6f200d49667bf92951b7e31d43799299184a2f945f98c431c662f0c2338f6b1ee61abc7eb8f5524e24564a3d81e316764ed490e8df92315302e6058ad5093a2fb492c8fed274a2f0c2338f6b1ee61abc7eb8bed206a31ec8eb4c0b9b5a31646348e49206a418c7c4940124be3afc6028b651786119c7b58f730d5e3f5c6058e1b1c52488c9d28e7f1ab631ec8768d8127da15a46518ca51f8a3ddcaa88f92981736b462c8c691c923e848318f892802497c75e8ebf17ca301436588710aee38cc5e184671ed63dcc3578fd71efe36fc3798c8f18162da48f18e751a2e380c6f98d809c0736b462c8be51816418c7c4918923164b6c90f8e031e8e48b45e184671ed63dcc3578fd71eaa3ab40ab92f0a45b24ac89d4c7b9ab640d43fd8f2118f62f0c2338f6b1ee61abc7eb8d171ef649bc8e14c7b9256426a911cbc308ce3dac7b986af1fae3d549784c0b9c0237e48c4918f25b638627c1cc051786119c7b58f730d5e3f5c7aa9350a43730142bb8dad18b22f0c2338f6b1ee61abc7eb8f5520c63e2463485c327064cec92f934315aa486c7c1902b1f923b149a8921b1816303456a8bf3188638cc6d68c591786119c7b58f730d5e3f5c7aa8c690b86488c80b8e3719d631ec9168e0125e1446e6758c7b2459488e6058c0d15aa2fc45e184671ed63dcc357937b1e923c1c78d8fc51f6a39bc911915f029a0cac63a8bc308ce3dac7b986af1fae3d5488d90ef205a387474085691e323e7c9788f9303fe2ae48004fb58656156c24e8ad51d1e2fc474c8bc308ce3dac7b986af1fae3d54938937b1e923c1c7e29495238a3e4c834856901fa3ed4885521b9816303456a8c0517e236b462c8c690b86384470d8e2b1c4e405c90d85c31b5a31646348e2b202e389c70d849d15aa496290dcfed1d8a31d478c81ff15724dec1958bc308ce3dac7b986af1fae3d547a48f7b1e0e3c6c9118fc5029a486c88d9350a437457c5e184671ed63dcc3578fd71eaa43bc8168e810ad23e7c97890011f25446e5b38cdd19be1fec0038e43240a072488d500187d631fa88dc43f223549661538bc308ce3dac7b986af1fae3d5481a8d5d2812337c66e8f76a4b73dec7d55343988636b462c8c690b864a7c94e9343028a40ac762533b98b24c9c58782a3267549766d684390b86316463492a920563b1463a85f724ba496c92c8be32002554c90d84390bee49647098c6d218d384e8318dad1f1217dc693925f18b231a49548fc91786384c013906b04ba170c8158ec519221bcc757843918ea38dc8628f471ac6))) (q (q (ReplayFast.packedGroup 6 0x3d549389351238a30daa63cc431786119c7b58f730d5e55c46fa9273298e3c6aa3cc4671ed63ab42b4880f12aa3e4c7d88f9f20d651fc6fb899f1c52423c4ea9478987f537c6d690631a3a22a489d93a49823522461f8c109fff2f4ca3d8d4125ce4c9c8ec8c43254a3ffc9e68375181a40d4a6f8dad18b22f0c2338f6b1ee61abc7eb8c690b860dd4914955317da3ddc7628c75220a53ac7cf880f21da1fec7de92ea981b554c8af947ea79b51ec6a092e7264e47647ff8c43254a40d4a6f8bc308ce3dac7b986af1fae4f348478e8f22553dde6188ca519462f0c2338f6b1ee61abc7eb8bed206a537c6ae8f7697a740d4a6f947b1a824b9c99391d9180e4c0462c8bc308ce3dac7b986af1fae3d54938915916d22f5c9da915f26622f4c98093311b5a2f5c8af947b1a8231645e184671ed63dcc3578fd71eaa49c48ac93b516d240d4a6f92e718d2170c2b48c0d29be35749d0852529ad4e86a6f8b691cfa2cbc2b4947b1a822f0c2338f6b1ee61abc7eb8f5524e245649da90350cd61804ac290ed23c6386c9ae4c0d9d8a31d497894eb1ece43b48f187fb1e423fa25e9cf9317a640ac6ae8e7d181a4e841a88c071786119c7b58f730d5e3f5c7aa8ea5104622a47ec8de9148a50f42178f68a7433ffc6f48d1d200e3ab4978908f2742541a5e9d301266236b45eb915f25ce473c62c8c690b863fb47628c7529d6319449593869fff27bc6218bdf057214a479a8fff253931965eb915f1786119c7b58f730d5e3f5c7aa8ead101e4bc47cf8df729354e1e81a94df20c636b487687fb24923c8451791451b324e946ad9391270d4cc6a3d8d411786119c7b58f730d5e3f5c7aa927122b24ed45b48e7525e23d9c8f14c0da7120c5c9604d419786119c7b58f730d5e3f5c7aa8bf31a8144362e18dad18b231a480b92e7264e42640c28923245248648ef924d24a2494c8868c7523ba0514606867b06be46cc6d68c5918ea418c7c492e7264e477433d8145185e497c6218bc308ce3dac7b986af1fae3d54938915928f64cc4973932718b247741af867b028a54247158c43092630746108c17046a31945e990f520ee38ec57d9128a663476499885c31b5a31646348c751d8a418c7c48c731e8e3a0c61c92e71bf238e409591d09c73149471c5331a76a10b4014510da1320dd491485c31b5a3164634901720c63e2492f92e7264e44349988c8313de06148ef92291b5a418c7c4925f2a6a3a0c33d835f23663ac46108c0eaa6b36b483193a4a66340ac7e491dd266254d471b8eaf1e0a4efc114925ca77f2f8c7578c0706ea412c5e18467277e36b462c8c6919122f0c2338f6b22be3e4c7cf9213165e1164a4580c91fb22274507939d1de24512a45c459165e484c4f78e2b25ce4c0471990631b5a3e2462b909f1e8e522c6ad8e87158641929dfcfc51b6a553499c8f071e924efc5978fc51e0e3d2460393392a9a36d41ba904b20c6357ca3f957129c24c8c8348d170b36340ca9753bf9f623e7c725892b0452332c79a90691a3a340c9df92329e0b27bc5f8921926022f0c2338f6b1ee61abc7eb8f5524e24564a3d8b6917ae4ed48af83511f3e3c144919253030a477c71592e7188638cc21c8fe721ea128c6338c6f09b208d496a8c2b23b62fa434b86ff22613c167c98f0517e236b462c8c6919122f0c2338f6b1ee61abc7eb8f5524e22cbc22c8fe906c23c84908868d221245046e68eb103e23a3c8c84f05a13e478a886d0990b8636b462c8c69202e418c7c4925f25ce47348e78e9928f64c9c8ec8c05221a320ca848f0523024c0484f5181a30238747418d891e8e47545f28df9080647428eacb6923aa2e8c6008dfb268546067828c832432149471c510d9b5a31646349327205647743799330a28f340c6638dd6a0cb49e48325145a28a341c8a3548b965e2fc490c81851b5a31646348c891786119c7b58f730d5e3f5c7aa927123c63fa41b08f2124221a3488491411b9a3a3c7588ded232217c496d4c0da602427a607c67b190636b462c8c691912310c495852522ea0ef440e8c6522823ab45e953438b8a31e48a655859aba36b462c8c6919124884ac24e399aba36b462c8c6919124b4c3358e39268656166d69063274938e65f28bc308ce3dac7b986af1fae478c7bd8b691bf24dec8c54f059b5a320c6ae950918b231a464493011786119c7b590631f123abc4478f051c3a38e496992c11e8e19ac84f934324e63c1c7e2915f1f263e7c90995849e0b36b462c8c691912320c6ae8eaf111e3a64602950923aa328c6528f0516d238046078c0d028a248c9298375209648a40c28e2b25ce38cc5e184671ed63864a4592db1d6a2c1c86d8ead221a36b48318e8327494436969881d0cd638fc75b91b31d6244348a08563165e208c7c98fb11fb2531472a5585958649f29a1c92b24413c166028bc308ce4be46738f0522bd47566ae8dad18b231a46448bc308ce3dac6da915f1f263e7c9098b2f08b237447428645103a19ac96191092136504c68e911ea133170c6d68c5918d2405c71592e7188651ec993909921164a7c4f791dd23b231d471b8c0d23a94f36973947b264e4f349a191d898632f0c2338f6b1ee61abc7eb8f5524e230c2a44d48929d72f0c2338dad18b231a42e18e1d1d0239f47cf8ec509ca4752a44ce75243615a4a4490eca437) (ReplayFast.packedGroup 6 0x4f2a683cfc51b6a4c8c6898cb31f7a0034804946f111a4ce2a94cd072a514b3e68c86b71c96331c06e92cf174e4482973cf9324e63f147834e49a19e305c8714f879a3241fa99dd33b1f0e39249738d411786119c7b58f730d5e3f5c7aa947b264e474c91480b912464944926818523be3e1c84c94df206a3af46d68c5918d23924a0092e723964724621930120c63e24a3d932713de0c6c8828e49063627bc60380b91f0e4264a6f90351b5a316463494011786119c7b58f730d5e3f5c7aa8c8326c61c946ae8ead219a421c752867b23663aec81687fb0c023c84a6c909b1a3a12646f451059f92477463a910519d6384470b8e1d1c7a3d1c6ad92ff0a460c5460e8c211f3a30b46ad90991c923a9425d855514e60d249b294df206a2f0c2338f6b1ee61abc7eb8f5524e219ac84d8d1d238a41a2616d0cf1d5a30b474d9161266217dc9d1912c985b168c616841f18d61f0a97fcf872132537c81a8dad18b231a47249401219a438475284bb1d5a4d94335860125fe45128e9d1d917ca0a8c8e98df31bf24bc299dcdad18b231a4724940125ce3504a3d93271c8a4cec8ec53659ab6426481a8bc308ce49e49bb808926c93e1e84c94df206a36b462c8c691c92500475992e726023a646a08bc308ce3dac7b986af1fae3d54a3d93270b863abc3b3894b161e3b148ee91d91aba39f47c394d9028a1c946038e450636518c2a2866b0c0206141ba8ead21da40b48258e5d26623aec5f190b91e6a3adc8a18d051a3a43a495c8de8a13336b462c8c691c9250049738d4128f64c9c2e19017213248a490d91d913de43043b391dd0e4a2f4a860ce491b5a316463494010b86405c6a0909913de48a497394530e4a2f4e33d835f2365514e6d68c5918d24c9c815945323b9486e72492e71786119c7b58f730d5e3f5c7aa8be5161e0a8c8e98df31bf24bc2724cd411b5a31646348e4920c636b47c4925f24362f4c5f28bf125ce310c5e184671ed63dcc3578c5918d24c9c2e190352182488c6fc910d1c52562c56a91d31d5e1bcc7bb8ec523ba2074335896b0c0235bc6ae8e7d1efe40b48768e3f06ea353c7378e752aa63f6c6a192730cc23c1c8a094cf1f894436886922325ce418c6d68f8924be2f4c86093011786119c7b58f730d5e3f5c61f8bed1fd6565261fd15f25d637e481a921b17ca2f0c2338f6b1ee61abc7eb8f5524e243b43008f7723a6127461f91c520d144367e293ec9c9339248864f779b5a316463485c31d5e1bcca6c8ec4a4474b9c8318dad1f12497c5e990c126022f5c998915f244640d490d8be51786119c6d68c5918d2170c56a8df328fa474c7cf86f31d023b148768d5d1ba21802860cbc308ce3dac7b986af1fae3d5440790c1101e15a45f28bc308ce37e46e391d0a1832f5c978915f15aa51f47cf4bd3a0c636b47c4925f25ce310c6a08c591786119c7b58f730d5e3f5c634947b264e47646038bd31d7e392481a90c128f63504973932723b227bc5ef815d1eee51ec6a092e7264e4764aa58bc308ce3dac7b986af1fae27bc5ef815d25de2fb481a8f5524e247b4a3f91c322be49bc7bd8d1719663ef43fd92eb21da203ca3c93a71f3d3dde9779222a18343047bb9479254a44ac847955306e944ae9e6912a9eef43046038dad18b231a472490351d7e2f0c2338f6b1ee61abc7eb8f550b863ddc8608c071b5a31646348e49206a3afc5e184671ed63dcc3578fd71eaa49c46458fed298e32649a891c520d230fc72e8d1d1152137c66393d91dde015c84d54c7a5ce2f0c2338f6b1ee61abc7eb94c71cea525473a915f25d624ac9c35495aa9a30fc83454c79ef649bc76991c320d2423c61f8e6f298d3dde7628d5d1cfa3ddc6038c431d322f0c2338f6b1ee61abc7eb8f5524e23a4c64c9351238a4f34a4a9069165e399a7bbcf7729ae423c7378e75298d535e87687fb0c023c84a6b83171bd234f4454958497a751ec6a092e7264e47644f790631b5a3e2492f8c4318b22f0c2338f6b1ee61abc7eb8c690b864434a6f903517a62f8c7ff8c112a9614a494e837520963cd4a708ea517da51e4a3f94a922be3fb4762938718ea53aa608cfff28f63504973932723b227bc6038c43178651e46088e8f253a4f34ab88fab186e39d468b90351786119c7b58dad18b231a42e1915f1f262cbca44900718ea3b1261bd54d186e4ce2608cbc328f63504973932723b23ffca3c8bd3206a537c4f78c431d32119c7b58f730d5e3f5c7aa92711822386c7378e75252e531c8f69495238a41a435b945c982340d4a6f92e71786119c7b58f730d5e3f5c7aa9271187e41a476991c52a9a49bc847957122be3e4c7bd8b2f1a2e304264cd571211d43066038dad18b231a47248ebf13de4b9c8e691cf260235045e184671ed63dcc3578fd71eaa49c48ac90631f1251ec9938b6917ae4ed499892f122be0d4484789d51ece07c40c291e32182345c7588c991f92477463f8bd716d22f0c2338f6b1ee61abc7eb8f5524e2456466c8cd727124844812868d06c24bb445484df1fd2442c6328f9298ff37a44548c7f25ce473c5e18c6528f131fe9c3913b1d023d1c7cf8ba31bee31fa975d1cd239e2f0c2338dad18b231a42e18e811cfa3e7c7628c0d802637f463f4fab9786119c7b58f730d5e3f5c69e8f7b09be3eaa9e6cbc308ce3dac7b986af1fae)) (q (ReplayFast.packedGroup 6 0x2d9475a933b20c63e247ba923923963a2464a51cbaaea41a48e5925f165e56148fc866aa473316481595091786119c7b591c904aa49447c98f81267649cc7db95769f9f3edca334f7598b240aca848bc308ce3dac8e4825524a23e4c75a933b0d6e3dd46d68c59205654245e184671ed6472412a92511f2613fc68e8b6917c63e04728915f28fa14e475a8d5d1cf24cec6a090631f1251ec99385c31ec23f3c74792391f3e497c6fe8a7b13c2159c8a993630a1a021483891f09eeb49cc7ba95769f0336b483193a49eeb36b468d84ff1c0a0d8477393f702da03747ba54ef97c621c45b28d4128f64c9ca70917b02ae1cbc8f8547da392095475a8dad18b240aca848d5d26762f0c2338f6b20c63e248e7947d24be53bc928915f1f263e046d68c59205654245e184671ed6472412a92511f26418c7db93a49f03519cabb8b6924e6454c68b8cb31f3e1ff47429499274953be6d68c592056418c8e482552a122f0c2338f6b29de39c49398f071f8a3e4c7db93a4a9df36b462c902b20c63e24a3e925f14f6473c8e482551d6a542499d8bc308ce3daca3395772aea41245b48f4924e6457c7c9915324de3e7c8e180a729de41a427f8fcea9df4cec5e184671ed655dc7a48d4128f64c9ca8f8a73239653bc7c04fcf8b36345c6ae8d711ade418c82c8f1f07ea3cb48ff83611f9e42a41a581592519416665c924aa8fb472412a8eb518b240aca84933b1786119c7b5947d1cba397c82c8e5f1cba35745e184671ed63dcc3578fd71ce249cc8f18f7b1e0e2da49378fc52386457c7c98df524994166a33957720923d248af8f9324de41648e1547d9b5a31646348c892392095475a902b2a1235746a08bc308ce3dac7b986af1fae3d54a3d932724a2457c7c98b2f27fa346c70283610cd63f846e8929327964f047cf8cf51d1e2234a3e94a31bd247643708bdf188a05748259122a39336b462c902b2a12357499d8bc308ce3dac7b990631f1231a48e48c3918e63d1c7418c2f28ce55dc80c904916d23d248af8f9324264c3c6e7955ca61f2f0c2338f6b1b5a4cec62c8c2f1ee6406481590631f122094987818b213e20946d68c59205654245e184671ed64cec61790491f26484c8af8d5d18d23224597922927f94c3e92f930f27d930be6d68e8918b240ac8e48c7306be19ec8318f891e8e30e461a8c2f2a122f0c2338f6b1f6e0c847c98fc517ae36d47838c9524e6427c2ed8a330316495c8ef8a370052326c83b91d0a39336b462c902b2a122f0c2338f6b20c647248e98bd71f263edc9d251d39b5a47248e98c59205654245e184671ed6418c7c495011e8e374c8e990631b5a3e24641925f2a023d1c8e48fb718b240ac8e995091786119c7b58f931f8a3c1c9294dd39b6a3edc7c952539e9249bc92991c29907418c6d68f8923a654047a38e8318b240ac1af91c91d1254246ae8c831b5a47248318f8923a654047a38c59205654246e98cf91f6e37d47418be31aba2f0c2338f6b1f265534861906100e247447298e9b220a3812641cc831d06357462c902b1786119c7b58e5d1c36324c6558a3327da00fc8f08fc51b46457c7c98e0724264932641d01d0fda14949695105a4f6285267ccdf51d1232545f18bc308ce3dac9098f931f8a4c8c67c91d09ba737d47418be318b240aca848bc308ce3dac6e9910524263e4c9288cf923a144167448d1b1aba24ac84d4dd3994a328c7448d5d1b5a316463483610cd63c847f092d327960c5c4878dd2a393474c6d68c59205654246ae933b1786119c7b58f7320c63e2463494672aee40648248b691e92457c7c98be3242654047a38dcf1d06557692f8c8927da37d4aae91d11f3e3a6c4e894f49b9f316481593ed24a729ec6a0947b264e4c3c053847724a6417c4708dcf1f0247644a59362a0b32da46fa92131aba49365f18bc308ce55748e88f9f13a2116465851d39b5a3164815933b1786119c7b58f7320c63e240c5882523a6497c987924d192640649f6524d9b5a3164815882520c63e248e9925f261e2d940c59509213e4932649cbc308ce3dac7b986af1fae32ac73890591925493699d8bc308ce3dac7b992511f264934744901927d949365e184671ed63dcc3578fd71eaa49c48e2921324a2457c6ae933b1786119c7b5924d1b5a2f0c2338f6b1ee61abc7eb9063238630c49378f7b192a4e92926d57727fa3d2492651cba676519c5b48be31786119c7b595771e9231145398f3f219542665e18467249b13fc03d90691fb23cfca62530f94f64c3a928cdad2676418c7e28db520923a2492851d39b5a4cec62c8c6920c632248e98fc51b6a4124928818b188238bc94d5251a64632549d250c39f8a3c1c99d90491ce249cc86193eca3a720940c58c592056542499d8bc308ce3dac7b9915f1f26474c91490c320b232ac80c93eca3a736b462c902b2a122f0c2338f6b1f262cbc909915f18d232244388d5d23a64ff470283610cd637447cf8fe1294548a672f8dad165e484c62c8c691912357499d8bc308ce3dac9148e1b1b5a31646348c891aba40ac5e184671ed63dcc3578fd71c0a39c43358f7b1ba249bc7cf91c3065238ec88c5229aaee49ccac2866b0a4a4b4aa51cdad18b231a49e5901d1d1e38c4a5153fda6762f0c2338f6b28ce55dc9398d1727f9474e0c5909ea03b36b462c8c69203a) (ReplayFast.packedGroup 6 0x3f5c2cd86b724b545ee6d694c50b863164634901720563b145b491cd075a14e48d6906120ca37d49188b6517c635045e184671ed63dcc3578fd728f64c9c19484a31f2e3e4c2cd86b722f637c47bd926f1da641a4a7091f10de61cbc8c65065a2be2da45e184671ed6418c6d68f891d3617dc00984031f263e7c7a3921308b2356c7439064a8bb51747478349231e17c48c2545da4264cec5e184671ed63dcc3578fd71abe51748348ed32aea3cbc9374f979786119c7b58f931b5a457c8318f9f08b23e5c9d250619786119c7b590631b5a3e24752906124be2cbc7c984390bee128c86a50619c6e31d46a0876716f6029c8d5905f219d46b6a628b690b8636b462c8c69202e40ac7628e3718ea2f0c2338f6b20c63e248d692311786119c7b58f730d5e3f5c8308f7b24de470a8d6d25f0ece2dec8d68d251d4a49740c68f929a4b48c4a628dad18b231a42e1901720563fb499d8bc308ce3dac7b986af1fae470c9378f491ef655dc68b95011a4a3a246598fbd1e5a00341b092931b364512918d1cd0316170c6d68c5918d2427c80b50619b5a31646348c89298a4cec8318d172a0234946598f2d06c24e946ad892b244134965e184671ed63dcc7388d24aa03418c6d68f0aa39b53145b485c31b5a3164634901720563b1499d8bc308ce3dac7b986af1fae4734a8090612a02170c6d68c5918d2405c8158ec5298a2da48e690631f1248c492f933b1786119c7b58cab23c2170c6d68c5918d2405c8158ec5298a2da48e690631f1248c492f8bc308ce3daca61915f1f3e3e4c2cd84591f2e4e92a61d5011b5a316463490631f12170c80b902b1d8a48c492f8fed2676412473894c3274947869398f072aee3f1468d915f1f263e7c8f08e87196147868318dad274941868e193ed24de3f1480c8f7b22be3e7c68b8e7120c20f146598f2d28fd41868318dad2749495e7d190f8995737d45f185f723a151fe0448d22aa03170c6d68c5918d2405c8158ec5298a2da48e690631f1248c492f8c8917c631d499d8bc308ce0954a808f471ab651fc72f8cab28fe397c2e18dad18b231a480b902b1d8a31d4a628b6904aa540484f9257146e41840388a3323c2176c8318f891e8e38bc918925f191238dc7f68bc308ce3dac6f68d1b1cd632c49138fb11f263f14aa68f0727da3cec7298f4909b24374756823320d609746db8ff7121e529a6f6d47f1cbe170c6d68c5918d2405c8158ec518ea53145b482552a02427c51990631f123d1c6ad8e2f1d2638dc71a933b1786119c7b58f73203241249f6956d1bda3e4c96d92131d2a526409f8e1b13d532ae7cf915f1f8a41249f68d1b244e37d47d891d124262cbc74d92792a5936de47285f11b6d489ea3f85c31b5a31646349017298a2da484f8a3323c2485c2ed8e2f17c63504a3d9327244e17dc655917d09b2381c6fc907921e2306c8ec4cb19ab636b462c8c691912484c59794992a5951fe2e18dad18b231a480b902b1d8a31d4a628b6904aa540484f9257146e28cc8318f891e8e380471a8be31c5e3a4c8e6923124be322471b8fed267635045e184671ed651ec993947f1f3e32c48338c0723b21bcc6fc918d23b63a3c96d8e952ade136486e8ead204e156c8048eeb145e51c2813d5752092409c7c98f9720de3d0a833cdad20c63e242e18c5918d2405c8158ec518ea53145b482552a023d1c918925f1786119c7b58f730d5e3f5c7aa8e8719624ce49a8956d1f26484c22c9066a8ff36b48318f890b863164634901720563b1463a94c516d20954a808f472462497c7f6933b22be51fc7e2904920124fb4006956d1f62484c827547f8b8636b462c8c69202e40ac76294c516d2427c830807120c63e24918925f1fda4cec6a0947b264e457c824954d26724be4a3f8d1b111a4764ab6901329c23ec40069069165e40cca7151cda39a473c6064cb1a0c636b47c485c318b231a480b902b1d8a31d4a628b6904aa54047a38e87213e495c3708d5b18ba38bc918925f1fda3504a3d9327180a392c09191d91962346c8f24cb197c64cec5e184671ed63dcc80c904927da55b46fa90291f26474475692131961530e6d68c5918d232247e28d07078a4c8a7cbcf6b22be3e4c7cf8b2f1f2d4b2e86e8c6d21ad48c663a9230a98b170c6d68c5918d2405c815933b1786119c7b58f730d5e3f5c8319467298a3a2468d8dad18b231a47f68e71259634c46ad83c52986356c7278e891a36347c7909509278d530e00692931b36530c68d8d9b14da450c7488a1507e60e02965d0631b5a4e92a62d1e3298a4e928cdd2cb233553166da8bc308ce3dac84f906100e253149098f93244e30c2a62cdad18b231a48158fed1ab6394499d94671d12346c68f904f001a367472f942d21360d8433593b1169249e2913d09f244e118412a8d411786119c7b58f730d5e3f5c7aa927122b251ecab684a3276a24f46f1542d9ca206bc24f942ca09f356c7288e891a36347c79093c7241306bc84d4d9d9b5a4ceca338e891a36347c6da915f18b22f0c2338f6b1ee61abc7eb8f5518d24a4c9e58d9d1b36257c747914306c20984904921127623bb4a1081af19920c7483490a5209e53147ec5509835e4882815d33b18b22f0c2338f6b205654248e4825524a23e4c7c08fcf1b5a316481595091786119c7b591c904aa49447c98f8128fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3dac7b986af1fae3d548318f8918d200343fd901d231e4cec5e184671ed63dcc76087fb001a36b481594df206a31646348d1f1a3639cc949942d1fda366c6cb90ef1abe06bc7328de522853b0680c93eca03b46d468f8d1b1ce6407494993cb24be3a3c67a8ec11e9250b47f68d9b1b2e29b48a290ef1abe0d8473293b117ce332c6648de9299629cc88090caa36b463c99d8bc308ce3dac7b9901927d94ff68c78bc308ce3dac7b986af1fae3d5493893fd238a40ac8da942d28ce1ff435e94d8a36b40ac99d91b51b5a537c81a8c5918d23fb4a628ead0b8636b462c8c691d8a06348c78d411786119c7b58f730d5e3f5c7aa90631f1251ec99393ed1f8a457c7c9892b0efa0ecc92f90691fb21d9c5ef8c4522ba2d94a8f94f1062a563492792f0a98b53143fd80071f7a3c847f094671a36501c94953fda056537c81a93fd1f7a3c84a338d1b1abe426a9fed02b267646d4a6f903527fa36b462c8c69001a353c7f6902b267646d48c794df206a2f0c2338f6b1ee61abc7eb8d1b2526366c76091451ef60d847968cb318614ff66af93fc9a9f40ac99d91b529be40d46ae942d27f9490e68d902b1aba537c81a8f212486450c73e8d6f0d7a0ecca6c928d0c02353c87754079b36501aa33d02b267646d481a8bc308ce3daca339577215a49ca8c7d02b29be40d499d8bc308ce3dac7b9918f28ce40648118cb71e4e357484d8d9d1b5a408c65b902b29be40d47938d5d21364cec8c7946716d22f0c2338f6b2aee3d24aba8bd722be418c7c48c411c5a55b47c9957b21322cbc92f4d9da36a4c8c65987fd0d7a5362811d33b231e519c5b48bc308ce3dacabb8f492aea3dcc80c8c3d1a3a345c83493231c5a55eca7093d51e613c9e6d68c5918d23fb499d918f28ce2f0c2338f6b1ee6406481594df206a418c65b8d071e4e408c6d68c5918d23fb465b8d071e4e170c7628e352676463ca338b691bea2f8c7008bd722be40ac6a08bc308ce3dac8318f891c5a55b47c98d9d1c3a3a0473f92eb1f3e3d1c0c58ba31fd637c48cd4d9d9a0e36b481594df206a418c87787fb274a356c9b45023a64632cc7de87fb21de39fc9d24f27a676463ca338b691bea2f8c5e184671ed63dcc80c8bd722be36b481594df206a418c7c48e5f1cde46d479d956d1e4e3e4c74d801308063e7c7a386751ab649f48114cb7a676463ca338b691bea2f8c5e184671ed63dcc80c8dad205640d48318f890cd632dc72f8e6f236a3cec7938e9b08063d1c6ad9278996f28547b783611e5a4cec8c7946716d237d46d68bc308ce3dacabb8f491ee640645eb902b206a418c7c48cb3298a4c8c7568c411c5a55b465b8f932052055c2b48f31013e497a8c7cbd722be36b481594df206a31645e1846720c63e2463485c31a3e346c739918f205640d400687ed1e423674a6c86bd1c0936768158e73173e3dbc0068f211b5a346ca6f903520c631646348fed1a0e43bc73f93a4a31f4a4c9e58cf5285a3fb47628d971b36357c8a183610cd6285479093af1ede463c8778ead1c3a39947408e7f23763e7c7a38cbf199613946fb8ba319ce3f8c652871520963672a16cdad20c64e948158e7d1aba40d4a16866b29b20e6c93c542da05639f46ae8d1b1a3e40d4a168e049a0f36b481594df206a418c6c993a51ab6450aa62cdad2056537c81a906329892f5e6d6902b29be40d499d90631f8a2f5c824954d1e0e2f8c7398f491a0e40ac99d90491ce636b468d8c591b6a3f14a6f903518d238b4711925126463cec7f68cb314da48c2683cd071d5a485c620957b1b7a2e7c7b794c49b7b40ac7398dad1a36537c8318f8918b231a494993cb19ea4d4c7fb888d01ba36f492f5217a0564cec8248e731b5a346c62c8db51f8a537c81a8c6924a24c8c7f68cb31f7a00343fd92931b2e40b2683cdad1f8a3c1c7a4933b2092346c5eb8df52a9a36d481594df206a418c7c48d0720564cec8248e731b5a346c68f8c591b6a3f14a6f903520c63e2463485c3242e310465b91cca42f49449918ec51966485c7968e1d1c7a0d847a38d5b285a488290bcdad2676412468d8bd71bea2f8c7008db51f8a40ac6a090631f1238d48e68a7d0dc2485c90f92e11be23fac74d840326463d1c6ad940c9a0f497c6838c41196e40a40ab8ff71e623a3c39790b520d20034454853f20663c8484a909a9a0f40ac99d90491ce636b4a6f903518b231a49288d071fd953168768e7f2749463e8158e731b5a346ca6f903518b231a400687fb252643b48168e7d1b2e3fb2918cfbd001a4a4a8e6cfc51e0e3d245eb8df52052055c04f8f30a05736b499d8c5920c63e2463485c3202e40ac7f68ec51c6e47344129231231e47344388825298a2da470085c31b5a3164634901720563b1471b8c751c6a35048d68e311bea41843b38b7b014e46bc8d590db2236386482f8729069141866d685c318b231a480b902b1d8a53145b491cd075a14e48d690611c62209471b90631f12497c832917b29de10e496554efa39a36b4a6285c318b231a480b902b1d8a2da41d68539235a41848318f8924be41946fa8e3122f653bc644923110e22f8c7008e371c6a35045e184671ed651ec9938f9324b63e5c2728fe315723fcc90f945d25c1463e7e290491d124c8ca808e7127da341c718925f16f6029c630525b9786119c7b58f730d5e) (q (ReplayFast.packedGroup 6 0x4772984d30918d1405e80b8c689b4b31646d253b9813e4ee2880ce7d1aca149496050e79c56312c94f53638e4a4d8c4a590e6a7cb027c9f254cb8de650d276cc78f0c6e3b6494554359c6e50d28cec93d085a46726f2cccb237539964468de89dbf40ac4138b6924de3fdc7698edf2385440e7278d1322d931a662c87db18d1334e5f1956b2682420c7cf8403283a119aab5cc592ad534de9808c471a6d36861be8dd6aacb2f7cab24f1397be29cc86552b595a24ad25e2cbc51e2655346d050fd89de43f27c6c08924f13c5ea878f1a982b305494f501da76a4c5c9a54c15982a4a5a786cf0d1ba941162c79112a3332fac80c5243a52633d483f533b96d232cc79c8d151dbf53848344f8781ba3e1a888d0ed1dbe444293ad26f1da65186a7d94609d572f7411490caa0372f7c15c901aa043190c195902ca5f7393c68c8d1f25f640843fe8ef514aa4b448b654ed9cee33246af957f1dfd423e8158b37211d520699e8bbf1a6606dc9015299a05606446209298a88b3d2481581911fae511271acd531ab64e92760d02b166e310c7148ad5230e324494f4ce79cde05348774fc7a05606446208d36997f337c66e8e429987330c65f91baa617315c6d48d3318b234d49858fc6a48b346c64053119d7a2fdc5fe8de124ce0ca46e6549197860a149a883291c6237dc0ab4c8192fa426aa34cf6b08ce315c6d4946919023a0c6b085a7062e4b0c68d888d19965242640d469111a320468f8c5d18ae3dac233941d1b8a346c9888e4b24894c467b5846726223e62a34cc811ed6119ca348f9919ce169c7b5846718ae36a46b08e831ade347c7288c5d18021494a0392c3103a189c3358d1b276206bc7e98449251a4522673d3111b894b869708f7ca6232ff45fb8ebd1a6a3f1c6f0853106523ccc988931ca123328c6529168a8d33dac2338c571b5239446008e8728d230047b58467094a4242a34d41d1ac2169c4e892c3258a3efc044932128d2397468d8fe11a3e4ec483f8cbf121e339a640cf6b08ce315c6d48d3318b2300469a8c8119163e3ca0e948d1d82315c645941d04ba34d462c8da91a6632047c7948d1a3638d429883291e661abc7eb8f55125652049a89349121e53b271acc571b5234cc5e18d1b191650746408f8f1c6e38d475e8eab05f2139493a933b1bee523c86f924317de31e40ff9199208a407299dceab18ae322ca0e825d09ca49d469a8da91a662f0c68d8d5b18b232047c7948d1c6e38d475e8d1f07ee4cec6fe8b6925e23d547eb86af1e6610e486e8ebb09b237ac7358a6d25262e7c78b8f8d19a6333c8814ec19f32424612e8c57212236a2a34ccd3199a444a848cd1b1ab6347c728892b0c3e52047e9868d0af2207423893c71fc23b8465f93492642333490054ed9dd628bca3854819192332ca40527598ae36a468d8c8b283a38d475e8e0f1c624cea600cf6b08ce34d47e38ead12aa14cc15485ab1f32378462b8da918b234cc7c78da5180238d4645941d24ea53b42728d1f1ab62b7469a8c5912aa3ab47e38de11a663e3c6d28e3b0b563aac5e183f7212234d462c89551d5a3f1c6f08d331f1e369471d85ab1d562f0c17c8e311bee523c86f8bef18f207fc9219199208a4072848d33b1c1e37f45b492f11eaa3f5c3578f330872437475d84d91bd639ac5369293173e334478b90911cae333c89354ed97860fdc69a8c591f8e37846998f8f1b4a38ec68394ed192251a46fb948f1d820be48224ec19e664064a5a8f071e92004c7635469a7023d549f692f1203237f479983eb291d53b6a1f8bc298033e647b584671a6a31647568fc71bc234cc7c78da51c763d4c7d78bc307ee2cdc6e293951ac23b24a578c01187a346c68b85251256501c40e913f1d1e53b45e18b371c6238bc8e18d3924dd53b688c8f7f29d930066b08e831c763ab469a8fc71bc234cc7c78bc307ee0be4a968eb5078a446470d8e0f1c6238bc71591c320fa49bc93892f11ef6004c9c0948f18023abc6e692c3111a51a299dd1c324de4cac69a8c591f8e37846998f8f1b4a38ec5e182f9291e437c9218c7903fe4cec5e182f920894cee79986af1fae3dec7179198a5c3427c83e519987ee309412a919921ba1364970501d9e661abc7eb91e300262da2921cd5b15ba0f14738892b002648845b483611e5a3f8490392832782391a683ce2b005a318293ace3b17860fdc0c88c3d1a36345c272943f005a53b493a8e2f208231bc86e52759ee24e045e182f924e6478c7838b69203249d479954ed84aa10e49398f3329d954b66b0892b280e54b269acd352733315c6d44de19bc237f46fb93989fdb392c6e654079d061494969542d98ae36a25dacbb524de3b4c763558f96d2337c66e958ea36349bc68191b0a82b0a9c195941d9b5234d47e38d3318b233147c78dc5283a3d4a6d4cc59200636a463493a5190232146b98d792829463e3e3900318b231a49d28d731af2315c6628da8aa1f40ac59b950ea36b37fc7258dc722f140ae81591b4a7fb127c84d502ba05639cc6d68d1b27fa3c84a6f903518b231a48c780071fc24a4ca1694071fd9463e8158e731b5a346c9fe8f2129be40d48318c5918d2463c7f68d0721de39fc9d2518fa05639cc8c7924327f9463e68d93fd1e4240aca6f90351abe426a9fed3fd1882463c6d6902b29be40d462c8bc308ce) (ReplayFast.packedGroup 6 0x50e46658d3508ce359c14f8d15236a15fc9e7904922be3e7c5eb8e4b1eba2b445008f4f1f223ec28dace4f17c6332c73b8d3508ce3dac6b88d772ad635b46b38f93236a371c8248ad11cd140de8898fc52032457c7cf90371f25444eaaf8fc726453ec68538cbb21f539a606e8e711cd135a66fa8d3508ce3dac6b88d772ad62cdc1428d691ace27547148afb02ae50e45f1934118363ab469b8f931f6246d47cf92a11f8a444c75f8d0b264639d48404f959ae235dcab58b3728164a8a64ecc9d177d4ea66b88d772ad62cdc94b929528163a3c9d48bbe9ebb2f5c7259044a2bb49847e050b59aee35c475684a315b6507c85a8bbe9a131f5c32a92ac9f83301c6bb8d711bee3c5409a8329177e507c73290b59ce642d278acd711aee55ac142905520523a3c0948e1b1c622efc85a941ea4c335c46bb956b050a34d42338ead20aa04a45df84590ad23e7ca0f8df724c140deab6926f28ea3b4c5689461259e41a25ebcd711aee55ac1428ead0cea40a4718941ea7df55b469a84671ed63dcc3578fd71eaa49c48e291ed1b9a41a456892ce9ccb55b469a84671ed63dcc3578fd71eaa079c732556d9a6a119c7b58f730d5e3f5cab691c324de36acab691c324de4fb469a84671ed63dcc3578fd71eaa4bc46b88d772ad6209c9f7931d2ab240645eb8e711cd651125ebcbd71a6a119c7b58f730d5e3f5c7aa92712ada4fbc6e6931d25e22f6c6b88d772ad6209c81b8bbf02464fb477b8e8f188a3c547f68fc51ace35ac7e08d0922293f062a691171f82066c15c8f92a7df4fbcab68d3508ce3dac7b986af1fae3d549788bdb1ae235dcab58df922f14fbe622956d27da3f148af8d3508ce3dac7b986af1fae3d549788bdb23862f5c6b88d772ad6209c6b58e9b17922e649f7915d19e2432c98e8f9b1fb23e4c422849d0b7e2efc80c861f08b205947ae8f951fa54fbe69a84671ed63dcc3578fd71eaa55b49788e9b17b62f5c9388d711aee55ac4138d671ad62fc477b8dcd1fda3a3c5688ccb222a153488b556d9d1635c46bb956b2ada4fbcab68d3508ce3dac7b986af1fae3d546b88d772ad6209c7a48f071f8a457c5ee8bdb210a3a6c7558fc71ef654f46be943922ba3724abb8f931fb2344c73893e90c6e166c0ac8fa919654fbe5da91e720393aae69a84671ed63dcc3578fd71b552f76ab68d3508ce3dac7b986af1fae3d546b88d772ad6209c9648df317ba1cbc8c38eab188a36aaab6cd711aee55ac41386212ada4fbc5ef8ef6a7df34d42338f6b1ee61abc7eb8daaaadb2fec5f88bf917ae34d42338f6b1ee61abc7eb8f5524e245646b88d772ad6209c6628d671ad62ed49379475276a3b4c725908529c2518474d8ad1222e28047468fc52abd2f5e6b88d772ad6209c5eb915f1f8a52d49f68f071f0a3d245e5956d2416557aab6cbd722be3f14a5a8f071e923e147458d711aee479cab54bcb8c421cbc7984bd79a6a119c7b58f730d5e3f5c7aa8d711aee55ac14288271f3e2f5c5b492f11bee40745e58bd716d235c46bb956b032255b470d8e711ce6478ca0f8c4904aa4a6aab6cbd71a6a119c7cf956d203a34d42338f6b1ee61abc7eb8f5525e235c46bb956b104e311432d93ef259218845ef9122aadb55b45b491071f8a34d42338f6b1ee61abc7eb8f5525e237dc6b88d772ad60fdc17c8191050a357c68d8f271a36357c7458d691ace43ac6b88d772ad6064411c91e3189255a2875d0ef0ff6001c7909389197e3f84906909b20fe24ac8754f27a83e38c471d83291e4e55ec8568361177e24ac84d8eb522323b24a7f8ec523c6526c6cf4f279aee35c4ab5943f1d8a3b248838fc51a6a119c7b58f730d5e38c47938cb723c610e47c98ecf1fd12f2ea4b8c4b1c521aec57d81f1179640c46e4501d9a6a119c7b5901caaf73f8483f8e8f02ad55b669a84671ed63dcc3578fd71eaa4bc46b88d772ad60fdc75f93351c6238ec1948c6097af34d42338bd71f3d3b766fe8bdb1db92f5e6b88d7727ae55aa6cecd711aee2facab54f279ae235dcab5943f249e38bc12a8cb79c7635c46bb956b07ee0d7c87a4d0d9ae235dcab581912a3934266b68d671a12343490a50459ace35ac8228fc0a15b35dc6b890aca227359c6b586011dc23f042c79112a20f52d478394fb220d478e69a84671ed63dcc3578fd723c5408e21c83f7020a2a9471d85312595500e21c8e2f0fae4ab280ecf730d5e3f5c7aa927122b22da4a50901ca92f34d42338f6b2aee55d47a48ec6ab1f2da4834958f195237a49768cd92049513e7158c4b21ce3054a275523a422504c6f4952321cd42d66b48d67216a1e6ca4b8b9e9a1735c46bb941f1a16500a856ca7b16f6493a618cf730d5e51126a7cd731af2493e7648ec4ab1b497c79e8d331f1145a66528ca31cee45a28bac39b22e941ce83993f6a9e340ac59b8f531b4a422c764551f8ab644faa5cd393261652e46e254c59ee61abaa33cd6f1aee3b3262ccf991ee531a66af877d21354e465179390a6234c446344de19bc231a2662ccc518d1509662c9424a807500c634533f98b24cfa85fd0bf18d14c1e62c9306a83f507c63453cba79631a2644cc8918d1523662c948ca8035004634540ba81631a299ad33518d152be62c94ae9d9b31647664fd59faa31a2762cec518d13d4e62c8f529f933f2463451dd98b2))) (q (q (ReplayFast.packedGroup 6 0x34d42338f6b1ee61abc7eb8f5524e235c46bb956b0322470c97891c527da4d4493790691f8a468c7bd9503203205b468c8dab1db6427c93f8f931d6a15fc35b8d5f266a41caa81ce27188e3caa72acd3508ce3dac7b986af1fae3954a8190371caa2fc4ab68d3508ce3dac7b986af1fae3d5493891591ae235dcab58d9d1caa34d42338f6b1ee61abc7eb8da1178236aca304d9dab1e36ac8f35503a38636ac9374da19a2a39546648d711aee55ac81b93b9177e37cc5f28b69053e45e446794371d1e36843f98ba7002e47f47708fa32a063f14aaf4e55a06e39546ce9199177d367681b8d9d1be6395497c915f17e255b469a84671ed63dcc6b88d772ad635ac5f2924f2aee4064a4b95751e92441c8bc8edb268241a47fb8e9b1f263e7c68a853f22c6116430f93ff174d493e6f98d711aee55ac59b924e9b3b40dc72a92f9180a55b469a84671ed63dcc3578fd71eaa49c497891c527da4d4483491a32032337c66e8cc91a2a14fc14f8d9d177e0df48b191510fe62e9c8fe8ee12a07457c81b8d3508ce3dac6b88d772ad63b6c9a095031f25493e56a8e2918863b047bf924ea5f335c46bb956b166e3f1482492f9296a4fb456a8e29188654446f98f7f17c23b0492751999a6a119c7b58f730d5e3f5c7aa8d711aee55ac9dc92f123324fb26b6cedb1f2539567388d1f1c9e40dc602956d1a6a119c7b58f730d5e3f5c7aa8e551ada1fb46e38de91ace34d423390371b8e30147b58f730d5e3f5c7aa93511be635c46bb8ef32ad5359e5df8b552781371e81b8c051c9e347c7388e551ada1fb46e3890f16aa51ba6e3cbbf206e30147278d1f1ce235b45d38bf32ada34d42338f6b1ee61abc7eb8f5524e235c46bb956b17ca4ee497891c51bf245e483491a31b8e14fc0b6937525e935b66b68d671c9a46f272ad0372ada39546899037180a55b469a84671ed63dcc3578fd71eaa49c46b88d772ad648546ff8ccd1d522efc77992f1238a4d4476d90691f2615fc9b74e559f8a4be488395991ca93aa67548d131ce2393c81b8c052ada34d42338f6b1ee61abc7eb8f551ad6187c7af8d1f206e3014ab68d3508ce3dac7b986af1fae3d5493891591ae235dcab58edb16d2563c66481e706fa40fca10934d204a330489b8d5f2afd3d7e7c98a3508b23d7c500854d1dc240cc7f0881d200a3f4c67f8de91cca1e3c890503f83ce32fc9cd800d174e40fc67d91629fe33fc4a5d52159a2639c468f8e4f1ada359c90a94b70a9a359c6b5915d1ace35ac02b8793222d45769e38b49089e445a81bd56d1a6a119c7b58f730d5e3f5c7aa92711ae235dcab58d6d1ace40dc7a48dab1e0e3f148af915d25e247146e6934120d239dc6658f9f1fda2b446868f7b1c9e39a4ab68d3508ce3dac7b986af1fae3d54938915d238a41a481b8dab1e923c1c7e2915f1ae235dcab592f126823e7c6868f7b1a2a47b499593751fda373498e8b3713de310c9d4956d20d234545688ccb1a6a119c7b58f730d5e359c2bf830b1e9e553c9198fbd1d1e137c78b902b104e39b40e494bf0b363454a6e8c3d250a41a4abb80310a520574ab2933ca7533e4c6788e0f182a4ea4a058cb9193939a673495769a1b34d42338f6b1ee61abc7eb8f5524e237345688fed19964c747e28d711aee55ac59b8d671ad634347c993ef0616406488b949f0a9a3a3c88a515d9a6a119c7b58f730d5e3f5c81b8dab22ba40dc7a48d3508ce3dac7ca95771e0e3f148af8f730d5e3f5c7aa8d711aee55ac17c8105050a344c78e901d259207c460392611f263d6485a92b102522efc7e08d3508ce3dac7b986af1fae3d5478e92c9206e3d247838fc524c23e4c6b88d772ad60a1480e8f952aee344c0f88c071eb242d49588129177e305c6d583511ce2393c8af870f1e2a0aa48358593229e31bc8bf4f159a3e35b46b38f151bfe48542a690449f833e7c6fb9397154a3f047088e311fc6507c114895521a6164c835515d9f8e3dea7accd711aee55ac1428e8f1cca3d645df52619a6a119c7b58f730d5e3f5c7aa927122b255b478e958f19924b2480e81f1206e3d247ca95771a26393c68f8f071f8a457c2bf878f24c245747cf830b21f93c7681b8f491a6a119c7b58f952aee39c47278d1f1e0e3f148af956d1ee61abc7eb8f551ae235dcab58d6d1ace37d4a1c8be326823e4c8bc8f9f1d363c746fa8d711aee55ac5f191791d3634d423390371e923c1c7e2915f26823e7c7b594391f262ee45db8f952aee344c7278d1f199215fc3c793cf17ae43f29e7c57f1a2634d42338f6b1ee61abc7eb8f551ae235dc6628dc9194632949e7936f28653c76834935925ee392c5688bd71e3943f66af8637276243f29b7cd5f1c9e347c0b68cc90f1e55fc6eb4f95a06e3d247838fc522be34d42338f6b1ee61abc7eb8dab2ada3d546b88d772ad635ac8478f952592372497b8bbf28724d04834936f06fa3e4c7cf8cc91f8e187c22c8f7b1ebe34548f78a00a06f55b469a84671ed63dcc3578fd71ae235dcab58285176a49bc7989475203a3b4c8e18e77199637d49a0946120d240dc84789d51ad2557c79c946b1f8a3c6c69b915f1a3a3fec7cf94bf1c9e39b47259176a06f2ed480e926f238635c46bb956b2ada3b4c8349461268250e4a3a8f311a6a119c7b58f73206e37d46b88d772ad62f8c8bc8e9b2682) (ReplayFast.packedGroup 6 0x1abc7eb902b28a63b949e58b1106c2357c93792751da6349c7e290191f26484c8548ffb1b1a393c2cd8fc92ad63d4479f906919923d8482c8e8f1e3e4c9c61492bc9a4f40acaaf4f3f9e7e312c9934ec78b864f54a6f90171d123afc8318dad1f12322492f8bc308ce3dac0c6877d1d8e1df40c685c327aa537c80b8e891d7e418c6d68f891912497c5e184671ed63dcc3578fd71eaa49c48ac8fc520323e4c69384390e6a17dc7f38b69289e563a763d4b51e0e41a47a48f3f1d8e38049ad93d529be418c6d68f891912497c2fb8d26a6b73e4c8248e331c56312c9ad929ea7ab40dc8318dad1f12322492f8bc308ce3dac7b986af1fae40aca298ee527960d846af8f5524e245646a0947b27aa37c48318dad1f12322492f94531786119c7b5950117aa4b9a6f8d09b22861af424f8dab1e723fec5da92751e0e4ed47e28f930bee349c9aa940d0ffa45c4a6c8b1d2ad532265e184671ed63dcc3578fd72056514c77293cb06c2357c644892b213654047fd54539786119c7b5902b20c636b47c48e9328a6497c6448f391e0e3f146f88bc308ce3dac7b986af1fae40ac8318dad1f12514c92f8dab24ea24ac79c8f071f8a41948af8f5524e24564a3d8d41176a4ed49378c8927960d846af85c30caa40f480c8d1b2136452481a901725523f2444e8fd9048a1aac86383ad1956470a6f8cf9327aa346c6f85453a8a64f2c1b0902b1abe2f0c2338f6b1ee61abc7eb8f5524e245646a0947b1b563ce45da926f1e0e4ed47698fc523a22f0c2338f6b1ee61abc7eb902b1b5649bc7698f5524e24564a3d8d41176a4ed479c8c3d1a3a346c83495770b3e382a8e8d3d51f2617dc693903521361df48e8906897ab40d481590631b5a3e2469381f717aa3d1a8e8cc491e7e382a9ead3cb06c2357c909818d2135382e7058f12a8a72f0c2338f6b2056170ca6f8e89202e095479c903d2aed4d6e2bb935b264e514a9adc577030a40aca3d935aa7972f0c2338f6b1ee61abc7eb902b279636ac93a53cb9786119c7b58f730d5e3f5c81593cb238636ac93753cba796418c6d68c5b27494f2e5b48bc308ce3dac81593cb27aa2f0c2338f6b1ee61abc7eb902b1da636ac93753d5a7aa5524abb8f38a7ab4f2c8318dad1f123d1c72893d516d23b9c5e184671ed63dcc3578fd720d2332468e877d2466474468e8cc91e5a357ca809597196547468e893011ef64c8c6818fc524be36c47c951d19786119c7b590631b5a3e2482495771f263d24681925f1b6312ec6d84df19786119c7b58f730d5e3f5c8158f391ff64c04abb53cb9a36347c8318dad1f123d1c72893d516d23cb48158d5f1786119c7b58f730d5e3f5c6d593b124de33246658ed328ea41a439793cb1be254e26d8c5f719562b6c1d68db121a937c68318dad1f123d1c6fa8be31786119c7b5902b0b860f1481a8bd5202e37c48e88e310dc2062ca7f932302ae3f142518f92a7ab40ac5e184671ed63dcc3578fd727aa3b4c6d5926ea6034c04a8153d59dce4f54ab0902b031a357c5e184671ed63dcc3578fd720d2332468e86b7214e4fdcaaf956d01ba39dc80c8d37280155868158bc308ce3dac7b986af1fae470c6d5926ea7ab40ac5b48bc308ce3dac7b986af1fae4f546d58f3924de55dcaa491c2a7ab484c5b48f2d1a3654e49e5cd1b1a3e3f848158d5f1786119c7b58f730d5e3f5c7fd8dab189249bc9e58e5b2762470c66593d528e94f2e9378d1b1d124f2c9498cf5238654c47fb54019786119c7b58f730d5e3f5c8158ffb1c9e4ec2993cbe31a8251ec99394012ac22b5c31291951bf241c48c580b924324ba28cad19523e21c9429e90cd2a4e4a72ab0d4011c662f8c700902b28f6558494e929f0a7a383c8c18b0f2312463496c8c3aa32b06140a092e9a19a328494e518397c638048158d4128f64c9c8f8918325d246526b2c499199641fc6b295870fd935966b28ccb09324eb26d0ce730d8a41fa72acf6b2632457c7c98f9f06163952693c5c31a4e405a905d02b104e482c842931ca54f315c6d44cd39c62029c09483489a6b2d549e04e55a7122b44725954eaadb14fc6d59352a06f40dcab68e551a6a119c7b58f7316d2334c80c957724e636849535037aada40dc6ce8df31caa34d42338f6b1ee635c46bb956b03220a1488391e3203238b456a935f19a62bec5e8901c99a740dc6ce8df317c235c46bb956b22f22b544679186aadb395481b8c052ada34d42338f6b1ee61abc7eb8d1f19a63dec8f18d3d24de3b4c8348d1902da3f746ce8e5519a6478c69a84671ed63dcc3579037180a34f4939956d1fae3dec9378ed320d234640b68e231be635c46bb956b050a2d5499a93e5177d3f767ee8e5519a6478c69a84671ed63dcc3579037180a34f4939956d1fae3dec9378ed320d234647838fc516d235c46bb956b001a40cc6b68d9d206e35c46bb93b92ad535b65df905b0d6e35b27eed07f1cb633246af877d1fb9388e69a84671ed63dcc3578e1b1c463c6c21f86d51fe2455a669d03717e234d42338f6b1ee61abc7eb8d711aee55ac6d08dab176a3fdc80e91e71ae235dcab58d9d032255a46b88d772ad640dc6ce93b9177e079c1be8d3508ce3dac7b986af1fae31046d592a7176a49bc7e28b55203a3b4c8af8edb19a651847c984590d6e33f26d0cfc71b3b395481b8c052ada)) (q (ReplayFast.packedGroup 6 0x39169ea8e4497d72fac5e1514f9f8a3a345e15593ab262f0a8a9d037284950fea1f8bc2a107420c5e14d419a82454a6a6cd4d1785511ea238bc2a7674ecc5e14edb9db62f0a951d3d525454cfe81b933e9b1f363c5e15567a06e559a932d3d51b5a499260fcc1f17853a5e81b8e969afb35f45e15371a6e22f0a771d0371dc54fee9ea93faaa87550c5e14feba8a63faaa8ed4532a39368ea299568a7574eac5e15015a06e4052ac8cdad2b2155666d69558a9c336b4a7055419b5a5502ac0cdad2b0154cea998bc29e6f42145e1553daa7a2f0aaa8cdad2aa13d9ea298f66a8534f54a145307a06e4c1a844d453211133c66788bc29ab350e45e15397a7964e5aa46d037291952f69ea94bc9def36b477b542ba7aa50aa9c6d38d17854b766d692dca96352c45e15417a82e2f0a677ccef178552be81b94aea5634f2c958545ba8b62f0a9ebd3d71785510e9ea9442a897512c5e14c27984e35640c382fd1e6d3b3681b8ecca2f345e45e15341a6822f0a9a2d3451785461e8c38bc29f733ee48af4f9f9f3e457a7bfd3d51efd45ce81b9172a40740dc90151c1a06e47028b8d03722e1402e81b900aa37f40dc8df5247a06e491a6a2d0371a89427ea29909ea0f741ec5e14c899912368a7c9cf931f893d4e81b8f52a6c34f2c9b05029a79640a298fd2a9263d46a68d48bc2a327464c5e14da5a06e3692795d4531e5531867e48c609b734f546dc5041a8a641027f7cd411fdd3eee9548fba97ab2f548a7514d9a824532772cee500514bee9e58afa978b514c956511da8a64aaa950d3d525414a7e9ea929ea53b4f5494e51239b5a448a94dd45325354a569e588f6a52f4f5494b5017a02e168a81ccfc9207141569e590549f0b4f2c0ab50d1a7960d22872d2a921c9438e95490e2a1c34aa487050df9a82437a850cd41214143767e490dca1b3537c86c50d7a9be435a86ad4df21a9434ea6f90d29d8f3b1c86850cfa552433a865cdad21954326a6f90c8a18f537c86350bd9b5a42f285bcec7216d42ce76390b2a13b35047b98f331f3242746fe83eb1b8a32447f74d619ac24fb2a7ccd8329f14fb662b8da8a6fb40dc5e18ebd29e2519c01694ca9baf3a3c6eb5487a5a2521a936cdf51bf249b26aed0371aa635749be5339806237c4659836d1cbe49e28b6cef51f4637c62cd8df09fc735047088e0f1fc541263e39376a0cb4064991554d983e2f0a8afd15f1f8b3f14a5a954d20ca41a2aa6d54d20923f14aa6916d09be158c99c5049a09203740b69338a2db45b471493eca2db4f545e1916d188652d47c28be32a9a3a3c94a8f7f223a37e45f5918724be1bcc7a8554daa9a41948348fc5178a4fb497d8fc527da444c9ea916d18864c645e2954d20ca41a47e293ed207a4ce429f8c071bea33245f18e4f1a2a0a7c8998ba71e1250dc81b8ecd1e0e3b04aaa5437a86e3d8c7838e591e9240bc9bd81c9284550de81b8bc327aa332468a853f053e44cc819868d1c9e3c243f993ed1c52301c9be8f891e0e3d24a3a937b17d650dc94f925f1d5e3afc1be951ea5f7412468f92fb222554ee00b8ef51c9e357c785953b2afd40f67e2916d19aa40f47e28bc52a9a41948348e7725f6444a81ed049211e3fdc7838f48a5f740dc68c8cc91c9e0a7c73892fb12da32e489987f3174e4bf47b1900aa0cb2f0c8b693191f8a4fb4a998f071e9145b67e2955e9ea340dc6a78f511f114f869ea93e0a23b27bc88e5545a06e3a5c84d4fe7a4424e9298ccb6926313f5681b8da51faa40dc6d28c8b1fce507a7eacfd51ae63e2293dd2071e5a0f1468b8e511d7e357c93c927b0cd655149108fe90efa06bc8b68e591966391c94152e79ca2357c73c8e8325ce345c1e292c327622d2422794f4a5cf514c7be951d20f94b0e741927707364b0a6c1cbf717fa4bda642c97d190a38047c79037295e4e4ca12930b1ea63b2c75f8d5b1c023a9c6e294671b063b2493b835f2a021c7479955019f921cd421c90389a0f3f2471b8d069be33c7c65e90aa9e83345c1e28d631c9e0d843358f2d2506396472f93b1169249e287acfc9207243d47568e1d1e814d6e6d58f309c0334cc95350afa79637d48574ca797862f6c5878df9194d439e9ea859f21cd563e62b941c9d0b40dc6d28e851d0e507c7a38fe79af23e2295ecbc316d2004c74d943922be3dac7cf8f931d024c9a95acccb1c964ad2993cbc324de3b4c98d8f3128ea392c56892cf2a9e3a348345059933e36ea7efcfdf1785379673b92d11abe3792a47cdfd291d3d8676d8bc29e7f39fc3e394109ea3484c7a9556b8ff63c84a695213a8ce3b22693cfaf1fae3d549c24c55a02e3152744ce7d054e43b25dacb6924ea3f5c7bd547b978652d49f6908520d13f261fb8bc2a5532ad45e14bd58e1e2f0a6a0c2f917853b1e4568bc2a02f141c5e154df820a2f0a9eacb37178532263bf8bc29dcb24bc5e1545383222f0a9e5c285178536b64138bc2a0c751bc67a9292a05749bc93a91b11da648cc8344bc39786119c7b58f730d5e3f5c81590631b5a3e242e18d5f27960d84a298ee51912497c9ea94df202e3b1c6a08bd5255242a46c68fc89a832f0c2338f6b1ee61abc7eb8f5524e245646a0947b176a2f0c2338f6b1ee61abc7eb902b1b552ed65da93b51d8e4f5474494df20c636b47c48c8924be2f0c2338f6b1ee6) (ReplayFast.packedGroup 6 0x3a0c9de94cc99a33c3494c915518ae10e47bd8fd70d5e3dcc66f8da91ab6380483e8e1725e63e3c7a98b691fd6346c68f8cd1252629b4a0e8ec906be19ec81c919d14f64e3c77c9392991f389426c803f207243746478e0919123d429ded41d06c229b49de54cd9ab63944a66909b1b5e127c0d786ab19e2537c9724cf1a762348c7cc4c7198ae31c270bce171c1e33c270bce1718b64fb270bd2991e1a3dec7eb86af1ee631c49858cdf1c2d31c66d48d3b1fd62f6c6cb5175a2ea49e26cbce7f1ab6394468d8d1f1b2d4d2e7288d1f0cd6521c93c4e178bee10e46788e172595337e7b58e9f19bd3c367f58d1b1d3e3c347eb86af1ee63dac9a58d4d1b5219542fb8cf11c1e2f1496683cf18e23ab46f590c71cd63a9425d913b27264c2ca3480271b754d2e9a58e2f26162f6c7088feb1a36347c6af8f291b5234ec7288e7f1b2d4d2e5b48f0d1fd6346c32a8d092696390c006929b178a31241e78deb1cd641fc949901119ea49c4a50942122b23e1c6f453fd9ab60d849fe92769e1b4a6432a927f1b55337e01387351b7651a49c94de99bd2337c66e8f0c9bd337a466c8cd71e193b8e7719538a53349bc93a8b691ab2470a864c4390e6a52c48648f5118da388653d9038a11337d471884a3205140ae9378ed320d233248154da3aad6203c4aa8569187a346c6d1956b21123d547be907d1bd6176c7109298a113347440785691d5a254c938908924e2347440785691d5a39fc6af8bdb1c0249f474d93d51f1e4b9ca338dff1f323dcc7c986af1b1d4b9e68e8e7f17b6357c93e8e9b101e15a462d892b12a6507497393411f31422688090891f32004c6ff93d51b8942267b98f930d5e17dc6c74da396d249d46d18f551efa41f47eb8deb1c4242248774da3a5e2368c7eb8deb27021abc70f8f731e663dac7cc8dbb173a4e5a6d1cda31ef543be79986ae9b1f3f5c6c74dff9bfa37faab5d56b101e25542b48ead18b639fc698892b1abe254c5ed8e6f21de339c75d941d2a5a4b1c8808d1d1a36345c8fa91fb1dda47fc790927d1c7e3a6c311928d25ce3dac7cc8dbb26822da47218cbf255e4294026913d1d622f543f592f11eaa3df483e935d27014ab676e8d591bdd4aae3578bb59fae3d529aece2726b94b9e7b98f930d5e4b9c7eb92711b1e390c5da8bc3127a04140c887d70caa4aac9568c3d1c3644ec7568de29b1f2f8c6ac91c3238a49bc8348d8f1ef555ae40785691d5a39fc4958d5f12a62f6c70087fb000e180410092492ad63c8493e920d280e480c5178c3d1a3a346c68b8e3f1d3622746cc839b227e3a3c95d8b691f724d045b44fb99f723e647b98f930d5e1aacaa8824521923f5c8d886551ef54aee65f9389223d37fe2728fee97b7172c9f6547790a22364a0e4e459c022ff47c793071c893e2e7c58c5b27d93e2e6af8f8b1b5234ec7288e7f0b9651dc68f8d1b1fd6365aa6cc4c71abe426c8a186bd163a53648e04d979b2e521c93c4d979ce6346c6af87ed0c4e19ac3009293299a450c8778d9725193ff62e593770cd63ff2a3bd39328ee4e4c5b48ca714e62f6c9ba8c4521963d5498e5477ab224e026d0c6c528ee3682865cbdb14a6432a7c5d39314e62da4985909f272642bc5ed9375194e3e2c75f895114f62dec6ff8f511ee63ebc6298c4f1d964aec7998df3207a3e627c5cb6917b64e4c9ba8ca72616439c7c59381215e3d5498e503d9aca38046af818d061640f468b8fe722da285281ed07d263937ce6fe8e3b21bd4aee95d85f716d14aee21c90d4a9333a1ca4c4f8b96d242bc8738f8b17b64dd4653909f257641f498e4d6592fa4fb27f5ce011d2e06dc0548cc51f1d4aee70093ed192b346c1e28d5b2a721ff47de8f2d296a00341b092932286366c64a91c09f17329c5ed93751f1639c473592bb263a37ac7f5907c9f174e047aa931c9bff1abc7eb8f5516d242bc653931ca5773d54653931ca4cb0f149f654b5836e02a48e05375919a4b729ccc0312731550e5b48df9188a550a5e3cda9281a4c2a5e4cb6928f62f245e3859b1e661abc7c98f6b08ce3f5c7aa9271053e2ee49ba9069296a360c80c8faf188638a484792f71d822b547bf8f50a8f72da42cd8f330d5e3f5c7aa829f28f649942cd8b691e661abc7eb92bb16d22f8c6ff9178a5772f8c8bc8df5238636ac9375265a0322f8c932520ba0d2423c97b526596d249c45dc91791c1e37d46fc937524ca4c726ffce711a262da42cd8f330d5e3e4c7b584671fae3d549388e01177237fc6fe8df51bf23e649ba8dcd24164c746658ad11d1e233495d8f8b2726480c2d38d649ffb357c0c6918f2135390e5b480731ffa390a5f2d08f25922f946f98ec0a6334c2ca78802d28cd41ae93891c5211e510c56a92f6a7ab4c946c18f3720d14f2e9c093831bd53f7e7ef8fc499a74f2c6695503a8a6540a684d4531a113b7676e8bc2a047408c5e15403a8a6500aa27d3d5289d548e9ea9522a9e340dca7852cda8a6537c9665363a5524d8a724d2a91c9136b6a2992e0982b4f5460a4f359b5a3cd28ced19d1785406e6d6901aaa1b54345e153dda8a64f7299dcdad267550d6a1a8bc2a997532c5e153b9a7722f0a789cdad1e254b2e7e494df25954e0e9ea9382a3cf479c5e1515fa0d6457a794cf29178555a6a299568a4ff514c93f4d39a7aa34e2845d3d52115)))) (q (q (ReplayFast.packedGroup 6 0x3e640098d410ace04d47ea8fe31fa243443cf90589a6f358c74393691a6d505e6fc9416aa6749d45b491e71dd254c4a99926f1da641a45f8947519da33a48e1927516d24c6c9eb914f1a6e3e62a99d2752a66301c76f55339e623014a995531831a54c489a8ee91d3a49d49a08b689d3b3e644be9275180a3cc474e8cd51dbe2b0c93a86b7184642aa74ecf6b1d3a056447c8daf1b7603245118097216e19f47635531a26a3ba49379531184654f45cc82292386332c38e8d6326363dac2338faf1c023e3c9378ed324ea2da479b90691e7e523c7cc8e4b15a23a1c95a8f4f247649049b88d56aa7b1c746028f3126363dac2338faf24ea49bca9e8ead12fa42ac74e815911f236bc6dd80972166319c5ea899f238542ce04b8ead1d8e42cc60c8c13153a2f5487280d7272615a47ea553d8e3a54f493a4f3f8e3a1f1c79f90ab043a32ec89c548f9faa0ca4a474c23a4ea2da41b68c2327ae3e62a98ccd51dd249bc769927516d2166c35b934120d2470ca988f991d0e3f145e18ad11c963014798927516d24c6ca1c90851d1a3ccc74d954ea26b49d49a9913520664bd4a99553d92fa32d297ac6b70a7e4bd289ad47526a63ba47b5846724de3b4c93a913526a6301c93a8b6923ce25f49a9953d01fa2ef400b8fa324ea1adc500830516d251d46fc8ee91ed6119c98d871d23f24db465a8dc51f323ab416d80131fdd44d65d3913521f241a435b853f0afe44e289ad35324ea54cc35b853f01fa44e689c8d05226954ce93a8b6926a6301c8f3553d9dd249bc7b5846728ea4e4c9dc91c2a1f34e4c6538b689a6f3a1c561954e9dd34c6c7748faf08ce34dc9378ed324ea2da46528ca3238635647c9859b21f2497c51a953d24ea2da493791c31ab23e4c77490f924be28d469b8f731da6335466595331cee49d42cd8d031a2a451cab38ba6aa6741a476f9532aa7b4d4ca3a953d20d246c468a8cc90a7e4a2c8a887f3174e005c8fe8ee12ace3bd49b68e5919663e7c75a8031288e3d1a87ccd3724ea2da493791c31ab23e4c2cd8df526363ba47d78f730d5e3b4c87c8ff726a604a473b8ccb28e649d45b492dd2a6551ce834857f28e6397472f8e1b1cda3cec2338ead16f204d48af8f9f11f20c2c56890fb1f22553a79dd0d10be23cec78d9019211e3ce2a99cd7d2032557a774d26f238649d45b48ee924ea2da47b9926f1da654cc69b92750b36552451a8f731d16340c68a8cc920561fcc5d38017206647f47708ef51f4652fc9b695671cb245a46598eb52732119c7cf89e71a0628d47ea8cd12032557c79d8329191d54ce83495331afa4064aaf4ee99ab23e4aab3cd150b36393c7b19566a5bb49d45b48be3194e29cc9ba8f30aa93552487c8ff724ea2da45f1926f1da64b7469b90f926a6332c73b8ff71ee61abc937927516d2470c6fa8d591f2651cc7368e751faa334c2f88f1b1e763ce47869018a5bb41a44668a7325ba3ce4abb8d7d238551ce2bf8d15053e393ca398cbb19724a1c3fe83f51e5a4b447b184ef2376358c3c98ee9201551ce2bf8d15053e393c8539473174e087497e896d1ec6351287cd26f19aa51d49dc91c2aa9334dcaa4957721f249cc79c8edf24e949ce9a9926f2386345493a829f16d235647c992731972495c7278de4a4af1ff492b8f1ea4e7345472794eca4af00c499e50f9a4de43e48e192751a2a0a7c5b48d591f264a2c2bf80171dea3b6499e50f9980e49d48f38b689db3358c9b0c71d2671552669b95491d5a4d82aa4ce4f24de3b4c93a8b6923863c34aa48d5920d23e4c3c78d150afe18dc76c857f29da379465d836d21f13b669a9928b1db2005c65e92569e1b49bc8e18f0d211e3fda9bdd26f238627549bd5361a4de470c714927516d237d4814937b26c134de93a8b691a6e3354603947517c237e49398e6b1d5a49d45b48d3719aa51d46fc8c071ee649bc8e18e2d1f0a4dec80c9112a4e749ccabb9179119e4dec8c34e6ba4ea2da469b8cd528ea39ac7b08f929cd734dc7358e170afe49d435b853f16d23354a3a8df917c249bc8bc8e9b119e461c74792f5002e3e8c65a91c3277225f499e4e6ba4de3b4c83491c31a6e3354a3a92752a7a2da270bcf7324de385c80c932323863f1caaf4e179a6e3354a3a8e1724ea2da49378ed31cd641a48d88cd11db63e4a668ccc924ea14fc66a9475180e3294651926f26361adc97a91510fe62e9c8fe8ee126da470c9bd8cef28963e7c2338dc514be359483a4e6ba4ea2da469b8cd5183e51d270bd27516d228d47b08f929e1b49bc8e1927516d23354a3a8df917c2301c714937b18863b047bf8f50a5334df4845802d1a9e3e226a8c02d1ea134467288d631a214dc63da8339227141967008f8e9a6f3fdc9378f730d5e3f5c8e18d3724e655dc8478ffa9a6f3dcc93791c31a6e40647e3955eaa6349bc8e18ff71da649d45b490691dbe54c49b89064a17b49bc769906924ea2da48e18bcb1e6e2e6485e4ee39c5e38ac83254d998e249947f58e9f1c0253646cb93eca9b339c468d8d5f29b2357c7388e4f1a36347c1b0866b1e5a481c9d88ee32506332472354d9a9b2450c3fe8d51250131c6638930b08724a647868f7b1fae1abc7b98cdf20fa385c9798faf22aa323c6f58e6b18ae31c4985843925323c347bd8fd70d5e3dcc66f8da91fd6346c68f8cd11a8e) (q (ReplayFast.packedGroup 6 0x41a47b0931d2a8231146d55073a0e6137c2b19350a59735649924e218bee4c2c21c873509764352a01d275261610e47aa927122b238045b492f329423ebc5fa93b528063dec7108f5525e64194a57930b24e245645b494a117ea4ed449e942d078a345c97884a31c6254b49658e371b8938869c987351d4e3d441af8e2097eb2fd45fd92c8a1af24f486cd0d90a32435a965c43925962e6486c4f8fa7f637aa9a7ce3b0a6231827f6cfed2641449e6ca9126a2d7328c652916aa35345648d484671ed6461a8f3d4c524e146a68d491e7180a4d3c8ac8bf71c023e3c9388f5527025234804800d1e4232fc5b48d1b1bf23d547eb86af2902534a804cbf72012563c7008f8f180a4d3c8f391a922b249c47aa9381291a346c9a4500997ee30149a791e7235245649388f5527023f5c35790092616243c7008f8f291a4a44a378f731802346c6b0890f291a3744969907f001a2e7c7909235229628846b29544a8df1fb4a378daca523456493891a91eaa4e045fb8c05269e479c7008f8f1a363584a46929125a6456493891a91eaa4e045fb8c05269e479c7008f8f1a36243ca46907f0fda35845fb8c05269e479c8d4915924e23d549c08fd70d5e40247b98e011f1e52347d7939b1ba22da47cc888f0026523c8e352d39cbe14949695291921e1fb440e929119fe51c2804c90f1c023e3ca468e7329b23ccc8c785692012563c73e8e891b4254a430050099ce640245cf8fe11ede43b48108e7f22e146a68d48f6b08ce38045fb8f8f22f23b348e38ad5289545e68bc91a91ed6119c7008bf71f1e3d4c6b78ec918524c6c8e35179a3ce46a47b584671ac238045fb8f8f295e45e43359407200545e68f391a91ed6119c7008bf71f1e52bc7a98d6f1d9235848ac92711eaa3f5c3578c05269e45e45b48df92902534c71f8f7d187a345c75b814520fa176c772531b9c522b547bf54819aca4eac7995179a95e14946b08cbf25823a0ca1651a9a30e456261ccc431b55461e7b986af1fae3d54938529da53e4a747088e0f028a3d440709187187246a2937c1452539479e8ac91e71fae1abc93793932772471a937c4671ed63dca8f3cf5524e15316a628f54980f3d5c8344f2397b6357c79190ed093e180493c93eca6a73d8c9234f499e9249d2a62d4c51fad3b4e7cc8f92a4eb49d45b48ed326a6301c8f38ed326a649bc8e1917924ea2da468c816d29024cfc98d8fd51ce641fc00690331e4254c468793f71da651d493793b923854fde9fb86b701ee3f7c84d8f6b17b6119a98dced328ea49bc8e193b926363ebc2338f6b24de470c93a8b6927ee1adc7ef5481a4ea3b4c9a9917902da3464a40926f238638c40538eb2a9035204775ccc90efa48caa40d17902da346468f87f3174e0874a408eeb1bbe41fc4af8e5b25a2357466491baa7ef49d476993530a7e45e40b68d1924de470c9fb87f3043a3baca408ddf20fe257cac153f796d24fdc82d84ff27263db47ef54818fe645e45aa80a92901560e72d8d5d2b053b4e93791c31da630147989417180a3cc493a8b6924de470c6fa8e8b17963cdca7090bd18324d046ac905525f63ab47188e9b24ea2da46028f3129c245e4700930b1f8a2f0c93a8b69210a100c7398c051e624c6c95e84671f1e36a45e190371cfe2ff474687fb284a172c8764e9b88ce3dac7c9927516d2100c74d9179264e4af47e253279f3e3a149938fc4a82f41a4a0b8cc72abe3afc93a8b69180a3cc48448e311bea45e47f58e9716aa119c7b58f891f2634cc99e812919a6029c6308c1d1c7643847cf8eaf259d557eaaf927516d237d47189028998f49d45b48c051e62505c844931b198e13fc4548f931ed6119c7d793632725331e663917901ba346493a9233174e08747758f871cb637929b1c12926c5557e98d8faf08ce3dac93a8b69180a3cc48448f9322f20ca40538f9f24be048c9675417998e45e406e933f282e45e466380dd1a3249d45b48e5b1ce64c2c2338f6b2abe45e468c8de5174d557e91984ff1fbd505e7c3800d206654c68bc8d1924ea1df491953db9ac64f6a8bcd26f24ea2da48e18df517c645e4a98926f238649d45b494171ab23cccaaf8f0d1dd249d45b480131f323dac23384031b523a1c4678e9b17c649bc8e18df526f638a497d91871e62306c93292a124f6348aaafd0192abd3c36a0b927516d249bca9891c31ab23ccc3578fd71e1a4064a818ffa9e1b557ca0bd4171dd23dac2338f0d1b5249d42018b689e1b4c6c7748f6b08ce3ebc786953126763ccc80c9533272649bc8e18ed324ea2da47e39323282e550c98d8e011f1e49d46819072aa8741a4a708bcb2a863cc2a0bd27516d249bc8e18df517c645e2839c29f1a2a52bc4548d5b24ca41ca99dd27516d249bc6ac91c29d6749d45b48df51f0a40a404f8f30aa674c6c7748f6b08ce3ebc786926f238654c493a8b691ab23ccc80c953326363ba47b584671f5e49bc8e193b91e6204a49b18fd51da63c34a98927516d2356479990191e0e3acc7c5906928ea393c73a8d1518ae36a45bf933b1bca1ff2a99cfc72645432625d90c8aa633ba47b584672a624fb271ecd411f3131ce6398e3d0ece46a29b1ce011d4e029c7a88a7b26c554c677495312a663dac2338d03272649d435b8e8f26363ebc5b4926f0afe505c798947519da33a48e18df51a6e) (ReplayFast.packedGroup 6 0x4dd485794d9a7724b22752cf4924ea38048a9930b217e4e4c75394671fd63afc7838ea514e653647a4927518aa3c1c75a92651aca3ccc35790191dc63f5ca158f7b0ba6311c81c8c9f27c15366a57862513b2536493a8feb22a64c2c6b094af1cf242fc9c98ebf18aa38aca788dab1fae1abc799938b1c66309462394bd23263054ac982a325be503c964538b9a72393c68b93ed23f2321438e87fd27624ce46649522a9b34e0480c8dab2942427c69c54a198aa3ccc93891591ac239e47278d1727da47e4642871d0ffa4ec499c8cc9294152be7aa8f7d21164e02a50d4a11bd142fe85f94af20c9315662a84bb2726536485f938aa9b353648508bdb261635447238d591b5a4c92850d0a127563f5c3578f7318aa09146d784bb27263a948a28d5f0cd642847c6942ca28b451444e93ed18b6356c74380890c3e53d4a0e4f8d9d0e3e32850cc5509764e4c9d58fd70d5e3dcc7cc90a12716354470f8c8d2b1e31f4790910098fb4eac7eb86af1ee63e648508e1f18fa3af4646958f22124eac7eb86af1ee63e64747950d214235445ed938b2666315425d93931d4a53646389381191a326ca5e958f20fa368c9388c3d1a3a50a495692f09b47426c7909100a21335445ed938b2666315425d93931d4a536484d93ed0a4a368c8844e1fa7563f5c3578f731f3242848328f532a1a35445ed938b26663ebc62a82451b5e12ec9c98f511d92387c44e8e3eaa1b49d49d58fd70d5e3dcc7cc90a11aa22f6c9c593331f5e315425d93931d4a53646389381287e3714a868f5122023a3c79094bd2136455461e926eaa1b4eac7eb86af1ee63e64a1f8c5509764e4c75294d926664e2c6a88dc517b63af4292910122123c8484d8da327d9428662a851918a6313c72390a117c637f4a864ebd9aa23af46e2933318aa12ec9c9881d0a4a52e262ad3ab29b231c49c08fd70d5e3dcc62a8faf26f2339c7a894071fc631546a88ce71b8a39f45ed938b26661cac9608d7f27d93f8e7cc8aa50c5a159c7f190a11f76438c7248bef0546328408f929718f230d461985ff202e2f646014ce7a6f231546a88bdb27164eaca6c8c711fae1abc7b98c8b287e563c7cc8ce727da31546a893ab1fae1abc7b99379287e3e647408c8b2b1e2f6c99993911b31339e9c98c730ece36a46738d7f0ff5339e740938119ce4f2c0448d7f060a280472e8ead219e392415181ad1efa4c7272ece8121da40b472e89f51f494e46335808924f14de662a8d5117b64ccc83293ab29b231c49c093072726501c645958f26f239fc6cc866b1c3e022493c4d999aa239fc5ed938b2666536471f8d991b26534c6d1902d0ff649249c8927c9c3f4eac7eb86af1ee63e646a88c8b26f239fcac794d918e24e045ed938b1ed60d8450a8f6f19ce37ac70f8c911d5a073481689f51b7532469d58fd70d5e3dcc7cc8aa51922322ca6c8e9f213a3fbc9c78df71a1241f49785407a72631546a88dc51cfa3ebc7a88bdb27164ccc9d594d918e24e049bc892b280e1494a96881d0c0230f46d1910921da3a3c70d8f7e9aa33ebc9d594d918e24e049858d5126164ecc9d594d918e24e04715942d27163ebc7eb86af1ee63dac9a78f9920f64e4c6e88c8b299650d4683941d1d5e3ab425180271b76097449591411b5a20749388ee11fd937467d7930b20f64e4ca1693ab1fae1abc7b994d918e24e04715934f1f323a1c21c938b26663d446e2835f1ba2274481c881d258a4f7475684a3125645047df907d1f9233dc9908ce926a13f267e494ac9aa307446a8507b9c023a9c83d538b9f5e41947008ebf22a652bc98593931d4e41ee7a8950186be540262ace471ab253645f185f718aa41ec83e93249c8f4eaca6c8c7127024bcca81907ca9b34fb49d58fd70d5e3dcc74f8c5b29b24c2c7238ea509764e4c9c592651ab648841b08f2d1fc2481c69a93811c56408c6988f989c8f5364985843927563f5c3578f7324ca345c7238d1f1fd6337ca6690d921aa0d8449e85f7271d391ea6c930b18b649949d58fd70d5e3dcc9c08e2b20463e6472384390e6a14d486c8c6d2071391e9c9938b1a6134d668b8e711a6a54e47239282a717297c56e941c9a63345c882cd5b1d0e022488294d2a9b34eaca6c938116fe39fc73a8c5b1a62345ca3b8e2127164d549fe8f23241e504c7568e912ad64e4c25d931f20ca4c1c86988cf1c92433c93382a3035a47b2869d0d518c6434a710ce7f1e5a4ff29d5d27527563d54938915916d252845fa93b5127a3884756911d1c423ab49d58f55259a500c9f68bf116fe345c7aa93ab25e641948a98e7f27fa3cb49c5920f1c422da4ab58e90a59b4e4c95892f0a23b3dec32a90d89c4349d49d58f5525e62fc49f68e7f20ca38845f893ed1cfe3d549d592f324e245645b494a117ea4ed48328d090fae195470d911d187a4b32710cf7b1cea345c96654039a624a9a966d1531e454ac6938915916d252845fa93b527724b2409492b0a7574fb493a8bf127563dec68b92651ab23d5462d8e7f28ee4ff4796935523854eae7a485f729b235349d58da91c1e540c32a8e7f1e563dc45e292cd187a51dc1e78ead1e3639bc7914bf1a4ea4c2c5f88f552806356471091c297e33dec84f8daaa38749c48f691c523862fc48d18f9a9c4349d47aa94031c424e4c6ac942d24e24b2c83291c520e6))) (q (q (ReplayFast.packedGroup 6 0x37246d394bd1ea24e349a28c731c2237a46d4942b1a3a4b0e7fe90eea97b49d49cc94bd22a94a76a7c9065260e3ebc6218e451b920a8c94e4e83a11e356ca214fa79f4e45aa9cccf4918aa4e647998e831e0e4064961937d1e92345c9328feb2526534c3358e4f2586379450a8f6f06c23cb47908c5527323ccc3578fd71eaa3a0c78390191f2639d48809355244253e4a09880f1b8a4d447cc934117c94df69be8e2118b64fb29becf491d063c1c62a93991e6640649858e2b18861abc7eb8f5529f2419498c937d182a3722961d27518aa4e6479986af1fae36aa9ccd39925863fac9498a3527323a0c7278e011db2357c68b94d306c219ac7909205241a483ca0992110d1a315c69d8da90e3a49e4a968e5f1cc2395c8e0928128764ec46618e91223e113c8db913f1b22333c8934df18c42372276ccd17252628d476c93eca5273d2493a93931d06393c7838c551fd649949498d5f1a2e37c468b926525263fac7418e4f18aa3f5c9c086af1e663fa41b0866b1e5a37949ea8f7d1f1e52fca09959127da41a47fe941b25464c2a6f8cf551b564b0c6f88f4924e245645fc8d1718aa4fec9ea8f330d5e3c6c7368cb32b2237a26f8d0191e663fa40c6866b142a3e8c9ba8cb31be23964a435375a4e245645fc8de9238631145ef8a7326ea432ca6c52c39a2e357c7f58f2d06c2426c96193eca7ab3a0c9ea8feb1fd20d8468b8e831c023e249838c571b5238847fe952326154f567d794f925e6388420193d4a5273d2493a92931a2a3fac7418e4f1e0e31547008d5f18d250ec1b08e591cee32cc94194130f1e3ccc35790191fae349c7aa8dab1f12470ca92930728854a4e68a8feb1e5a0d849328c68a44343b473f93eca87733243be93b128754e6e9cd87ed24853a0e7418c5b27d93a0e6898feb1a3e393c6d48d631d06003479093c7035e4882741cd131b523fac68f8e831fd639c4689929320fe33d47278ced1b52358c69d941d14da366c1e2949c9d073a0c6b18e4f078a4ff48ba93b10cd64822a4ed14306c23c84796920f21225272676cda91ac63fac68f8cd719964ec49e38361001a4a4c83f8ced19d24b04a0e8a6d1b364afc8b78d47228537f66278c531bfa004c8a652a38a6a4a8a6adcad51b915366a6c92f09f1f3e3c9c052c19d064b028b0ce7f1ac61c742b491609c4336a47f58e211b52356c8d18feb28fe0f146d4547f9a2e51fc29a9105272551fe68b8e2b1fd64a7c747947f220a3b9c9c98eeb21ce32b48344e21a6162dfc68b8e2126a9356e6d483c51a2e36a46ad8c55178e3cb49aa930b26c2345c5b48feb18aa004c6a0947b27263d04a6953619f323e4c0c69360a3473d246d48f0718aa468c9d78f491ab63fac910866b06c230f498b83c50e3a3ff4a4c91f9267249e498592112826397c941878f180e4c446e2943f005a3dc49c08f571eaa41a48e1949110be0ca4a2d8c38980f3e647b995770d5e312c60353af9e664064621927518aa3ccc3578fd71b5530e63978dc8a34736a461e8d5b078a468c61c866b142a39449d781af1c7a4f6a61ccf4924ea3fac7838c551fd23ccc35790191fae30e28d1cda925870d846ad83c51fd64b0c49593fd28fe3fa49c98e7f2616468ca588dc4a62f356c1e28e510ffa3cb41b0922125a24ff40d78e3d9cc246ea5e3cb691b52356c7f5836124420f1462a892b28fe3fa424f93931f2638f45e3526b9e0e3d225dccbf31ed6119c62a90ef17712fce5dc8f730d5d2ee65fc8fd71ea92fe65fc8bb917e64b228d4d1a924d52fd65fa86af1d863dac2338c551e652fd65fa8fd71ea93b0e98b8ec297eb2edc5fa4feb9d7e3fac85f9393295e314c627904128ee316c9535041a6164104a5790bf27263fac75f8c551d963f5c9c086af1c56439c79994532796310c951929f1d1e4c946d6818d17fa2fdc68b9267297e2f24986930320d141068d1904118b64fb2820cda920823e6471d89e121be383c63050419e9249d46ad8d6517fa2fdc7b995770d5e38ac8738fd7031a1c747aa94f91b0641a468e86b7199241049ad8f7b188645b494f80171bad41067158c4704aa410463790f4a347313c6298c551f263ccc7cc86af13c237cc7eb8f5525e5499e98191ed2346499aa29cf7d18aa3b2c7eb86af1e6635947b990bf27263afc7f5938121ce52bc6c190691a3a33249f68d5f1ca23a1ca3f94531cf24ec2a29d4532552357c4be871d24f219ac0c6941101d63dac2338c5b1c023afca0e8add1b1a23649c990a92616347468b8ea725c237145fb8bfd1b924bdc750906914e63142765d2751b5649d4a578f551b0653e476590bf1fd631547c59069213e3dec5e48cc524ca393c68e94af29f239e46b0877d1992492c9e38cb90a7e3c7c8488de50ff933166628d8d24ca34747008d5f0efa3324854953b06c23bfc7968cb91e3d31266248f12a95f49d47d78e0120ca454c98590bf27263a9c7a88feb1d7e52bc7528e2b1a7249d48328e0122a64c2c85f93931d4e519c75294f11b563f5c3578ebf21ce3fac7d78f51295e371462a8f33031a3594a504d399a72311ca5e8c15054606b498e4ea5a0ca454c9858faf1c0242fc9c98ea71ea2371475293ed1e9249d47f59381295e36ac84f8f7b1a2e393c62a8f0720323ccc0c68d651ac239e485f939323f2321438e87fd27624ce4a508be72386) (ReplayFast.packedGroup 6 0x53167b594c526b12fce5f98de898ab315472a55759ed655d2abbcf6b2aee3d227cfcc551f3d3dce7b58f72a4eb3dec93a4f939ed63e4a761cec317e64ed278dcf1b1e9136ae6d59274a87738d4a1d4df19eaa37c493a8bf31d8636ac6228f5517be46a489195812075521e727878f199215fc77d92830ffa0fd4796948720923d8c8fa84ef215646fc50292889af33dac93a8f730d5e3f5c7bd4df18e5e37c26b9cd731af2507a9a9c00d26a61fb28e1cf6b1ee61abc8e18fd71ea932567b58ca3194a2da464a8eb51aca4cfc8488f6b24ea359499f8e931ee61abc923816d1a3200346ef86d51fae30c46d55247992a359499f92471ed63dcc3578fd71eaa49c46d28fd516d23ccc99f8c570caa3f1c7a38f931ac6346c0c68fb7248a507c1b08ca71fc24d24ac65091a12248047908ddd1ca239cc8b5924921da2da2728cfd51ca235349718f929ca33ad468f8f471ca2358c68d909b035e3d12876cc551ed63ad49a08f9f1d0243b433a86551f25346668c90331dd53cce7b592751ee61abc7994ec99ea635e469f8ec8a48f3dac7398eb518ba19547c992471a36490a653cdcd238a329c8345247801a1fb48248d1b1e42491c6aa8d532285359664a8eb51aca344c7388cb31f7a4cfc83154878f26521a64acf6b24ea3dcc3578f3324fe3252799cfd71b55325664a8d64a0c700348488e711a26418a64ad33f18ae48267388d131a3e48247ea8f471a663252904ce4f1abe08e465987fd1e5a4b448dd8361241135967b592751ee61abc7eb8f7a9b2f172c6cb53999ce232525f9cf6b17e53b0e7618f6b9ed63156233927518aa4e646b28f330d5e3f5c94e8f7a9acb35949f6529da4ea4a74985909f1b55359693a8d65031a357c94e8feb26163b4c93a8c5b031a357c94e8feb26164e6470d8e2b1c4a38bc7bd93811bd6346c7db93bd24893b4e769909f04aa3cac5e28c3d0fae32041b0866b271e3e349a08f991ee61abc7eb8daa9da749d438e8ed31aca06346af8feb27323dec83e8fd70d5e3dcc68e927527323dec7eb86af1ee641f438e8ed31aca06346af929d261619ac50a8f8d23f23e8c7cc8cb529f2371468392751da635940c6871d142a3e8c65a8d5f0cd649e47308e5f27323dec7eb86af1ee63e347cc83611fc241f4938915917f239447f58d1b177641fc8aa943b1d1e4d046f48cef1dee4b22683d3811a0e0ca48e14d1da136491468e938122aa4e4c5b48cb506da36ec94e930b1c7637f48328faf29e24c64a1f9394a72749c48ac8bf9253a4c2ca7c8de920ca4c64a274ed3a4ea35940c68d5f253a3fac985939927da3b4c9c98ead1c5638bc7bd93811a363edc922934b22aa3a1c93a909f29623dec83e8dc51fae4bcc3578d4118b13ab693a8ed327264fb47568d65031a357c94e8feb26164e6463093ed0e3a35940c68d5f253a3fac985825521ba387493c866b213630f494d50dda53a4c2c12a8ead21ba31bc5e24c619ef641f47eb86af1ee6318493a93991ef641f4769939327da1c746b2818d1abe4a747f5930b1c3a49e43359245270245547228db925464c72630cc610a6a2dec7fc938118a6313c97992451be619ac6ddcf8d1f313b4e93a929d26164e64769927508b216ac9f68c5b0e3a39447568d65031a357c94e8feb26164e647b58f991b7638ec6f080d720ca38c463090dd04aa3dec83e8ff9191600b4a0e93811a3655141b0866b1fc249e472f934919da41fc74794909da73dcc3578fd71ef6427c6d54ff99f5e4a749858dc51ea23edc0e893809c6349d46af929d1fd64c2c9cc8e1b1c5638947178e311ef641f48e193811bd6346caa28ff906c23c8436a8fe121223c1e446907ea53b4fb47a48c55253a3c1c76990191e663fac7fe8d1d24ea4a7476993811b563d5493893991ef6463c9c993751f163f1c6f74ed39da636a469d8feb17b6365a769cc5b27d94b8e6af818d25c5463e8c78c5b27d9463e7a48c55231e3ccc94e8f0720323fac7698da91ce624ac68d913aa31f49d494e9399231e505462d93eca82b36a4a0a91611ce639bc9c08f71288a36aa769d2752732315475689550ad23b4c5fa8bb91f263ccc7b586af1b763f5c7aa8f7b24e245649788c5526823b4a978d2f1276a38b46fb87eb25293fe66af8d1b12563fe294ed2752732315494e937d1c0215a47698bf517723ccc3578fd71eaa3dec938915926b938067a4937d1886380494e892b17b6357c7f58c5527da39fc88092751abe4e6462a93691e661abc7eb8f7b1c4e3caa880c68d0ff64404910902d22e639bc6ca8d93221638fc747866b2a1e4ddc8778f1aa6bb4d749a093b4a6fb540c9be4ed3901e15a4769537da4ea4e648aa529da53a4e6483e8e27188e3caa94ed39317b6357c7f58c55253a2da49be9307100641945fe93451b063474634866b264a37d483a8d1d1fd62f6c63483611dce3bac335930720ca33cc9c28de51ca24fb283ad0750d6e3e147c981351f323e349f64d83a7264df498390651b06200c8348c4b1e254df694e939326fa49d49c98feb273231545fe8e451b4e3ebca5e8f51271a31cc7088da9253e50ac61e92c2a6fb4d149be82a3035a4c729bed2751fd64e6462a929f285630f43578f331ffa4fb29a2ce2916d22fac98e529da4ea49c48ac8bf927263fac9cc8c5529f241947d79307253a4d149dc91c2a68b)) (q (ReplayFast.packedGroup 6 0x3dcc7138cd89ee733647b99083180a423c8e14f739ee61abc9e08fd724e94f069e08cd91ee61abc7eb8dab1eaa0a7c68a8e4f199653b46f2877d19722e9c3fe9233250e3a3c736950f1e353d565b48f730d5e3f5c7aa93b71b5530166028f73255637229dbcc0519b23dcc35793b71afa471498e955920d135f666c8c051afa482a66cccd9230e456266cccd9210655dc62e8ec31ece470a66cccd9180a4f0466b957729f637549c48c5d1ee61abc9db915923da2f8c6ac93411f3e315495a8e871d1e03744468f3d18924bb2abbcc5d2aee3e4c7398b692782315c799934124fe427c7cf8eb51d0a3f547258ad106163d1c6bf954e9f273e4ca8e8f329ce72da49e08e731e664d0493f8f9f267e3ad4888533fa13e4cfa888cad11c960c2c33a8e81222153ee9e0957529f531769e08cd919ae31747b9926b274a3e4cabb93c11cee332c62e8c571af2393c68992091ce23b249cc91711abe4ec26bccf730d5e3f5c93a526ba4d635e49089167246e406461393c11cee332c6898d112206354c8b84e71a78239c46898e4f16d217dc62b8de50ffa1fb4a9c83c51e8e432474b8f072b194e969e08e771ee61abc62e8fd72aee49d46898e4f19964e947648d6322e2357c9d853a5a78239dc6658e4f1a264e947b187fd0c6e54e29d2d3992749358e9e08e771996393c6898d63006254e43fe92d12375482699f9208980b30149e04cd799ae4f0273bce772781336666c93c1a1064f0484f8c57273633248d4908299933dcc3578fd724e946a67b986af1fae3d548d48d1519923a0c75f93c1211600b490985352b1a470c6ad908f1b9233bc7cf910525323d1a882c3c5220933268d493c1211633246218ebf005a484c6a78f511e8e3c2c7a04c43853e345462193c11c563dcc3579383253e3c6c7478e6d039240bc943853f1f4d46a69e0908b23523a647c98f6b1eae513c75f8535005a484c6a7958d1a2e406c7618edd1ea23c2c7cf91051e8d3dae74c8f9316d23dac7b04e999d323dcc3578bf32782422c7b986af16d24d647eb8f6b1eaa41aa5f9cf57289e3afc7eb8bf2a89f4f047b986af289e3f5c7aa53599d7e00b47a893591e8d4e6e62b939a9d2f2d5474b958ca427484c7a9539ba1063dcc9cd957716d24f047b986af1fae49d4a5a95031a2640546aa8d53031a18dc8548f032a7140567388d13202a45caa81cf930bee540c6998ec91e8e43245aa958ca96b3daca5a90631f7a344ca9c8eb51f22393c68f93c11ee61abc64a859b00625374a5f8d531e8e32f478d93c7191e06bc5a494daa96b3e4c7b08b68a73749ac6bc901927363afc9e094b51e8e4dd4a588e711a261e3c74b863709fe4a0c7968f8906c235546a990a8a9633e4c5aa8f3d296254047a85375a96a3dcc3578fd71eaa4e6c5aa93751e7952d67b986af1fae3d549cd8e711a2652d43fe8b551946497c86b95891f264ac48e150d79ee61abc7eb8f5527362d54651937524bd56260189588a96b34cca5a539ba7363e4c8e193c1087246a46ac84a321ae3b0a9cdce711a264e6c3c7863725063cb41b08c68a7373dcc3578fd71a2639c49cd8f571be2470a651cd331d2e3e229acc59b26b1540e9cc9502a2e706dc0549172aa073d1c74b8f88992b39c480a9062a7834f047b98c9524d6540c80c53c1992a4f046518f7324d6406475f90831d073dcc3578fd71eaa3a0c8e14ca3a7823afc64a8f730d5e328c6528eb91fae55dc73a8d15053e36ac9c18f1b1cda072494387fd1dea46e400b853f1dfd39d664a8e751ee61abc7eb8b6924e236aa73acca519463afc7b986af1cea55dc7eb91531a2a0a7c6d593831e36072494387fd1dea46e400b853f1dfd454eabb8b6922a6254cac68beb298a5644834506ba0d641a460f8d7d1b993ae67b986af1fae49d29e0cc951ee64f0493590191ee61abc7eb8f551d72470c65490829ab727546ad4ca9995253e46218e29211e510c7bf8dc928964ee46df91dd0d955636ac68c5b267932a68478d5a9eaf46a47b986af20d23d5c65494b297e746a47b9926b20323d545f98bdf1f263fa41b094131be2470a5efcbf30572406c5ef8f351d8655346e453c1a78232547b986af1b4a35cc62b8d151cea55dc7b58efb047232ca6b9cf730d5e3f5c93a4da59b4a3f5c6b9927522c6316c9d251639faa3d1c1e28f41853e34547a08c689df72da477d8f931ab20a7c68a8cc9194a328c3fe8ef52372005c29f9163214e295424f8dcd281a2fac79e4efb9a2a39d477d89e70a7e3e9c65953c19ee61abc9e08fd71b5649c45b453599e823fa2938cf6b192a55dc93890691afa55346e653c1a7824d649368f92a6b32da47b986af276e3d82936c9e71cea49b479683611fd149b668b8cb29ec335647b08dcca4e3310c7b986af1fae3d54938926d238a4d6498d8be11d824c229e0cf730d5e3f5c93a4c95992a4f048418c412ad2470a841cf730d5e3f5c6d54be397c6100c84153c1a67e46a47b986af27823f5c7aa8c951af250ec7388d1327363dcc3578fd71be2470aa1dcbf31ae636946898e4f1a3e3c2ca1d53c1992a35e499f8e731a26393c68f8f730d5e4e6c7ab93c120d2521c7c991c31ee61abc62e8d97176a4ac29e0cf730d5e3f5c6f891c2a90f279ca4352b19ab22b6c9584d97999239cc68f8d97267a4d4c9e04f6b9ed6479a8c3cf6b230d) (ReplayFast.packedGroup 0 0x7138f731e563dcc6238cd89c4f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000040040040100000000000480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000040040040100000000000480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have c0 := RecoveredU60.link hp orient incl fit
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,58,66,77,103,106,152,162,174,186,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b81,b87,b93,b102,b120]) rfl
