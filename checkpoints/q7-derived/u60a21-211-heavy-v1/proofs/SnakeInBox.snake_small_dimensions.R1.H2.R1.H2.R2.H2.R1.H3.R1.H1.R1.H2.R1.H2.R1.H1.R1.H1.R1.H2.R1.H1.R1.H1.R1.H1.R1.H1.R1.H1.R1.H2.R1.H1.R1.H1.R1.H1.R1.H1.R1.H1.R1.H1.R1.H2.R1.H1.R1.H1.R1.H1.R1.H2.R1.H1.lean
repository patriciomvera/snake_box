import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 43435608825863)) (leaf 124808194449539)) (.fork (leaf 4571573) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4243805)) (leaf 970605442699177659059233914888)) (.fork (leaf 4473335) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 812149115899509319876720754696)) (leaf 53330676293649)) (.fork (leaf 4571549) (leaf 56335047))) (.fork (.fork (leaf 58384741) (leaf 172)) (.fork (leaf 4342093) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 827006209981051255601953849414)) (leaf 1005271996146377638875499642902)) (.fork (leaf 57662313) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4407727) (leaf 56351433)) (.fork (leaf 4555201) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 137997098901595)) (leaf 42336097181701)) (.fork (leaf 4374813) (leaf 226))) (.fork (.fork (leaf 53017886822) (leaf 4424141)) (.fork (leaf 53331750395977) (leaf 123710025179345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4588031)) (.fork (leaf 444985893593) (leaf 134702322573365))) (.fork (.fork (leaf 4563499) (leaf 4407803)) (.fork (leaf 101716972740661) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 643)) (leaf 48933703852103)) (.fork (leaf 4235779) (leaf 4538829))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 460288582399)) (.fork (leaf 4522421) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 72018481422339)) (leaf 46843117578)) (.fork (leaf 1049843277800734667185862017064) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4407775) (leaf 43488321625)) (.fork (leaf 101716973658265) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 732911281978543932467369508872)) (leaf 85218258313243)) (.fork (leaf 52212482138) (leaf 70926084087873))) (.fork (.fork (leaf 120407060602907) (leaf 47834057990151)) (.fork (leaf 57645927) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 130306155323469)) (leaf 139103322218701)) (.fork (leaf 141304224751841) (leaf 55990941))) (.fork (.fork (.fork (leaf 4325665) (leaf 4456849)) (leaf 46440415236)) (.fork (leaf 136901614297269) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 123710025113807)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 4260121))) (.fork (.fork (leaf 49796268086) (leaf 139103053717709)) (.fork (leaf 4424161) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 56875785)) (leaf 4530727)) (.fork (leaf 464852542219) (leaf 463107498759))) (.fork (.fork (leaf 4587983) (leaf 476799378221)) (.fork (leaf 121506572230797) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4292941)) (leaf 4571537)) (.fork (leaf 114908697059465) (leaf 123709890863261))) (.fork (.fork (leaf 4227361) (leaf 47245819920)) (.fork (leaf 4407703) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1124114240803434059977488121926)) (leaf 136905775440087)) (.fork (leaf 4473239) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 42334217805837) (leaf 121510062301261)) (.fork (leaf 55073325) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4465183)) (leaf 99513654485013)) (.fork (leaf 25840603750407) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 35738356211743) (leaf 693292364427729395758477246472)) (.fork (leaf 66526426767385) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 121510330736797)) (leaf 47833655336967)) (.fork (leaf 51132995575877) (leaf 53188935))) (.fork (.fork (leaf 4538779) (leaf 4538755)) (.fork (leaf 4424149) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 106115288703129)) (leaf 4440493)) (.fork (leaf 123709622509721) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 136905775554777) (leaf 18143888236557)) (.fork (leaf 4391267) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 625)) (leaf 55253571)) (.fork (leaf 4358513) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4489665)) (leaf 4227357)) (.fork (leaf 85214097530891) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4366867)) (leaf 4473241)) (.fork (leaf 141304358969569) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4292987) (leaf 117110136316053)) (.fork (leaf 86322065793051) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 141303956119769)) (leaf 140202833862815)) (.fork (leaf 99509896388629) (leaf 136904298930389))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 113811198828687)) (.fork (leaf 4325725) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1158785629363652716749034913876)) (leaf 250)) (.fork (leaf 464449839883) (leaf 50467438656))) (.fork (.fork (leaf 31339772813353) (leaf 70927023743087)) (.fork (leaf 141304358985975) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58219437)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 47830433718279))) (.fork (.fork (leaf 58384681) (leaf 41877512257)) (.fork (leaf 4424129) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440525)) (leaf 111610833232003)) (.fork (leaf 66527500738601) (leaf 51132995575837))) (.fork (.fork (leaf 119307280507017) (leaf 475322802985)) (.fork (leaf 434515632827) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 117110136348821)) (leaf 58384685)) (.fork (leaf 95115071037453) (leaf 24740957921293))) (.fork (.fork (leaf 139104664330421) (leaf 136905641074869)) (.fork (leaf 4440461) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 70926889590881)) (leaf 4505997)) (.fork (leaf 713101823203226734181224742928) (leaf 4292961))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66528306044981)) (.fork (leaf 52229017165851) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 30 11 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 16084304263614980227)) (leaf 4522397)) (.fork (leaf 461496689413) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4555257)) (leaf 732911280207620468745741565960)) (.fork (leaf 4211023) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 693292363247137775041065943048)) (leaf 105015105904687)) (.fork (leaf 1143928535577249675705230868558) (leaf 4473271))) (.fork (.fork (leaf 134702591025205) (leaf 141304358969537)) (.fork (leaf 72019286728707) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 990414902064898750246649167888)) (leaf 4440557)) (.fork (leaf 127008828317795) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 96214717030447) (leaf 4325657)) (.fork (leaf 70926889525345) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 87421711769627)) (leaf 4227333)) (.fork (leaf 130303739076653) (leaf 467671458581))) (.fork (.fork (leaf 107211712913411) (leaf 58384695)) (.fork (leaf 53778831) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4571575)) (leaf 4587989)) (.fork (leaf 55528894341157) (leaf 4522489))) (.fork (.fork (leaf 435992208065) (leaf 39033669476355)) (.fork (leaf 130) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 29139004465157)) (leaf 56892171)) (.fork (leaf 123709890896077) (leaf 54893079))) (.fork (.fork (leaf 139105067245789) (leaf 43085619283)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522495))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53332287234073)) (leaf 866625127531766708720460546126)) (.fork (leaf 53332689936415) (leaf 57252663))) (.fork (.fork (leaf 48453926946) (leaf 57731139264581)) (.fork (leaf 123710025162959) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 980510172086854270676569718796)) (leaf 455590388467)) (.fork (leaf 105015642808479) (leaf 96210421899279))) (.fork (.fork (leaf 134704738771141) (leaf 4227345)) (.fork (leaf 58384717) (leaf 70926084087889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 42334217674757)) (leaf 134705812644067)) (.fork (leaf 53205321) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 138003542139035)) (leaf 470758843163)) (.fork (leaf 96218744217647) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1010224360840251973481320742936)) (leaf 469282267927)) (.fork (leaf 4374789) (leaf 54319569))) (.fork (.fork (leaf 4571561) (leaf 742796666782183246296282071052)) (.fork (leaf 69826572574767) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 577)) (leaf 639)) (.fork (leaf 68725718556701) (leaf 4391245))) (.fork (.fork (leaf 4588009) (leaf 106115691372703)) (.fork (leaf 4506001) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 58384705)) (leaf 4456953)) (.fork (leaf 4506093) (leaf 4473299))) (.fork (.fork (leaf 17043571204103) (leaf 4440451)) (.fork (leaf 58186665) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4538831)) (leaf 56171187)) (.fork (leaf 44535388905489) (leaf 134702322065461))) (.fork (.fork (leaf 4260137) (leaf 55433817)) (.fork (leaf 56908557) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140202699514015)) (leaf 101717107974313)) (.fork (leaf 96214716899371) (leaf 139104933028021))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 123709890961617)) (.fork (leaf 767577834835439090877182820374) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4243781)) (leaf 4276521)) (.fork (leaf 44) (leaf 4440469))) (.fork (.fork (leaf 53926305) (leaf 440690401997)) (.fork (leaf 35738356211759) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 105015105872015)) (leaf 136901614280857)) (.fork (leaf 631) (leaf 62129722662957))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4522461)) (.fork (leaf 68725718556749) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 469148033815)) (leaf 35736342749201)) (.fork (leaf 812149115309177476872504115208) (leaf 44025258081))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140204577906811)) (leaf 4522465)) (.fork (leaf 112711552868493) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4268551)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 54628696190))) (.fork (.fork (leaf 4506083) (leaf 4227441)) (.fork (leaf 732911281978543928618877485064) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 64328745918563)) (leaf 4325661)) (.fork (leaf 64328477483107) (leaf 4456929))) (.fork (.fork (leaf 476933612333) (leaf 141304358985919)) (.fork (leaf 48934106505241) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 99517815234611)) (leaf 123709890928845)) (.fork (leaf 123709085556881) (leaf 53328528793617))) (.fork (.fork (leaf 67626206978075) (leaf 4374825)) (.fork (leaf 645) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136904835915945)) (leaf 4555181)) (.fork (leaf 647) (leaf 451160662759))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 122606218076311)) (.fork (leaf 4497955) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 120406926254107)) (leaf 131407143362735)) (.fork (leaf 31339638497305) (leaf 59930430972003))) (.fork (.fork (leaf 44535523156041) (leaf 55777923)) (.fork (leaf 68726792233005) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 35736342732825)) (leaf 454248047345)) (.fork (leaf 14844279480323) (leaf 4334095))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4489627)) (.fork (leaf 635) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 33538661785629)) (leaf 4473301)) (.fork (leaf 4260169) (leaf 136905775440055))) (.fork (.fork (leaf 130303739125805) (leaf 4571545)) (.fork (leaf 48934106603603) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53221707)) (leaf 53332690001951)) (.fork (leaf 469013799703) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55531042086981)) (leaf 87421577486363)) (.fork (leaf 16079734143533146123) (leaf 4374817)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 113810124972175)) (leaf 140200686117039)) (.fork (leaf 68727060930605) (leaf 141304358985967))) (.fork (.fork (leaf 4571585) (leaf 14844413698051)) (.fork (leaf 4309265) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 70926084202601)) (leaf 4342049)) (.fork (leaf 1134023806189555049689116655690) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4506063)) (.fork (leaf 70926084153425) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 135805726941411)) (leaf 4325755)) (.fork (leaf 4522431) (leaf 452637237995))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 46732801155093)) (.fork (leaf 62129453998121) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70927023808609)) (leaf 70926621139049)) (.fork (leaf 96214716899367) (leaf 4243813))) (.fork (.fork (leaf 51809779796) (leaf 435857973953)) (.fork (leaf 48856629288) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53332555702301)) (leaf 134705544077493)) (.fork (leaf 52232641437767) (leaf 99513654517813))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522493)) (.fork (leaf 4309361) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4440501)) (leaf 1158785629363639204299945443412)) (.fork (leaf 70926889607261) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4440523) (leaf 38655893521)) (.fork (leaf 1059748007188411278803332268172) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 136904835899561)) (leaf 140204444672231)) (.fork (leaf 4210951) (leaf 34638307647519))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141303956119745)) (.fork (leaf 464718308107) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 461630923525)) (leaf 4309253)) (.fork (leaf 106115691372719) (leaf 4440565))) (.fork (.fork (leaf 141304358510783) (leaf 58384669)) (.fork (leaf 861672762837928402911926845516) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 119311441272983)) (leaf 70927023743073)) (.fork (leaf 136905775308983) (leaf 440556167885))) (.fork (.fork (leaf 138003407790235) (leaf 62129722466349)) (.fork (leaf 4210967) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1247920940039705221737177874552)) (leaf 45631544647683)) (.fork (leaf 137997233119323) (leaf 95119232573485))) (.fork (.fork (leaf 106115288719541) (leaf 4522391)) (.fork (leaf 48933703852101) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4260113)) (leaf 53332287332425)) (.fork (leaf 1158785629363652716749034520660) (leaf 48933972287513))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1158778375661147563935220793428)) (.fork (leaf 4506061) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 85221748859011)) (leaf 693292364427837485998026178568)) (.fork (leaf 827006209980988204657079271438) (leaf 437737251523))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 141304224751809)) (.fork (leaf 140204713140347) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 47380054034)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440533) (leaf 4424073)) (.fork (leaf 5014110) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 86322064891931)) (leaf 4210999)) (.fork (leaf 53008689) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 990414902064898750246649135120)) (.fork (leaf 437603017411) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 30239724199943)) (leaf 1084509830362490931463398277174)) (.fork (leaf 931005867408065628105368862776) (leaf 66527500738633))) (.fork (.fork (leaf 47834058006599) (leaf 133)) (.fork (leaf 95111849811981) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 454113813233)) (leaf 44535388905541)) (.fork (leaf 623) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 455724622579) (leaf 585)) (leaf 53582199)) (.fork (leaf 58399683) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1208304440598833875863278780520)) (leaf 822024830477183337389646970892)) (.fork (leaf 57105189) (leaf 5014111))) (.fork (.fork (leaf 122) (leaf 4325717)) (.fork (leaf 80823433846787) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 139104664461493)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4473267) (leaf 64328208916533))) (.fork (.fork (leaf 16079800114231795843) (leaf 673482905652448238364382052360)) (.fork (leaf 55530505150469) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 836910939368709853920291733522)) (leaf 55056939)) (.fork (leaf 4342091) (leaf 4243797))) (.fork (.fork (leaf 55614063) (leaf 99513654485043)) (.fork (leaf 99517413531813) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 445120127705)) (leaf 123710025179351)) (.fork (leaf 4489679) (leaf 39192829977))) (.fork (.fork (leaf 54696447) (leaf 4268551)) (.fork (leaf 4210975) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 66524279119897)) (leaf 55958169)) (.fork (leaf 4489725) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 681)) (.fork (leaf 615) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 48934106112023)) (leaf 4588001)) (.fork (leaf 58384725) (leaf 51272843340))) (.fork (.fork (leaf 94018647187587) (leaf 85221614641283)) (.fork (leaf 665) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 7129)) (leaf 56138415)) (.fork (leaf 95117218521101) (leaf 85218258280459))) (.fork (.fork (leaf 56548065) (leaf 4325687)) (.fork (leaf 4407731) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 822053844696854088489839919116)) (leaf 52822711)) (.fork (leaf 123709622509781) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506065)) (leaf 792339655980340863884071403552)) (.fork (leaf 655) (leaf 4489709)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 58039191)) (leaf 62128917192777)) (.fork (leaf 4325729) (leaf 66527500509225))) (.fork (.fork (leaf 55531042021381) (leaf 18143888220177)) (.fork (leaf 54532587) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1109271653573455062323789299776)) (leaf 955748349207967563039883952259)) (.fork (leaf 99515801968661) (leaf 4342033))) (.fork (.fork (leaf 62127843418129) (leaf 96218744414255)) (.fork (leaf 105015105871919) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4309255)) (leaf 599)) (.fork (leaf 4358441) (leaf 432904823479))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4358465)) (.fork (leaf 457066963705) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 15971647750865510403)) (leaf 58006419)) (.fork (leaf 457201197817) (leaf 4424081))) (.fork (.fork (leaf 42145980485) (leaf 822053845287149898848545570828)) (.fork (leaf 935920755438411884356153589818) (leaf 4211039)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 18144022454287)) (leaf 4596271)) (.fork (leaf 641) (leaf 4407707))) (.fork (.fork (leaf 141302345490653) (leaf 57731139051561)) (.fork (leaf 141304358772929) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 53025075)) (leaf 131407277777123)) (.fork (leaf 99516339658901) (leaf 53328528777233))) (.fork (.fork (leaf 17044108140551) (leaf 114912858317003)) (.fork (leaf 52883652708) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 657)) (leaf 139105067180253)) (.fork (leaf 18143888236565) (leaf 62127843434569))) (.fork (.fork (leaf 58384665) (leaf 4276553)) (.fork (leaf 54876693) (leaf 79724190736521))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1178586625400023222798062420060)) (leaf 134702322458677)) (.fork (leaf 822053845287203943693542834188) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4276581)) (leaf 139104127393965)) (.fork (leaf 70926621089897) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 46173003905)) (leaf 461765157637)) (.fork (leaf 4407767) (leaf 125906229502117))) (.fork (.fork (leaf 47832447049751) (leaf 452771472107)) (.fork (leaf 56531679) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4563499)) (leaf 439079592649)) (.fork (leaf 4530727) (leaf 62129856700463))) (.fork (.fork (leaf 106115691307167) (leaf 54335955)) (.fork (leaf 138003407855771) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70927023824991)) (leaf 841863303177095435342177665044)) (.fork (leaf 29138736029701) (leaf 116008879808643))) (.fork (.fork (leaf 140202833862871) (leaf 56711925)) (.fork (leaf 4227353) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 96211495673871)) (leaf 1143928535060736335292688089166)) (.fork (leaf 141304358985951) (leaf 4456897))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1178595087991454503742496538716)) (.fork (leaf 4227429) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 57629541)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 38521659407))) (.fork (.fork (leaf 136901614280873) (leaf 4243715)) (.fork (leaf 35736342732817) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 23641312026627)) (leaf 4522491)) (.fork (leaf 4522451) (leaf 41743278143))) (.fork (.fork (leaf 4571523) (leaf 68725718491165)) (.fork (leaf 473846227747) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 85218258296859)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4407711) (leaf 679))) (.fork (.fork (leaf 4489697) (leaf 4243789)) (.fork (leaf 1015176725534081272640691126410) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4555241)) (leaf 57088803)) (.fork (leaf 673482905652448238364382035976) (leaf 442032743119))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4473257)) (leaf 4301323)) (.fork (leaf 99517816021045) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 66528037642313)) (leaf 96214716899343)) (.fork (leaf 44535523123217) (leaf 43354087511))) (.fork (.fork (leaf 40132468775) (leaf 698225385127853240133640929290)) (.fork (leaf 134705007239381) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 55040553)) (leaf 120407194820635)) (.fork (leaf 990414902064898750246514917392) (leaf 58384657))) (.fork (.fork (leaf 57729259987013) (leaf 15976151900248694787)) (.fork (leaf 85214231748619) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 56515293)) (leaf 96218475782191)) (.fork (leaf 4588027) (leaf 4342021))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304224768245)) (.fork (leaf 29140078370853) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 649)) (leaf 69827243532351)) (.fork (leaf 4587981) (leaf 4456873))) (.fork (.fork (leaf 53330676293657) (leaf 1064700371882249584611865968782)) (.fork (leaf 4555177) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4309347)) (leaf 30238650343447)) (.fork (leaf 99509359501333) (leaf 4211027))) (.fork (.fork (leaf 96210421899303) (leaf 66524279119913)) (.fork (leaf 139100905971885) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4473303)) (leaf 629)) (.fork (leaf 139103322218653) (leaf 120406925860891))) (.fork (.fork (leaf 55530505183301) (leaf 48185458718)) (.fork (leaf 970605443289509498214958530568) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53975463)) (leaf 25839664226311)) (.fork (leaf 1188499817268455153417153937504) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 51407077454) (leaf 140200551833775)) (.fork (leaf 98) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 866625127531766708720460546078)) (leaf 98416693764227)) (.fork (leaf 53330676293661) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 56924943)) (leaf 67626341195803)) (.fork (leaf 70927023611969) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 106115557138605)) (leaf 141304224555201)) (.fork (leaf 66526426865689) (leaf 62127843418185))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 18144022437911)) (.fork (leaf 4391241) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 99509359386645)) (leaf 35737953542169)) (.fork (leaf 575) (leaf 470624609051))) (.fork (.fork (leaf 56367819) (leaf 5218911)) (.fork (leaf 101716973494325) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 141304224768237)) (leaf 1049843277800734667185996464168)) (.fork (leaf 120406926319643) (leaf 124808731320451))) (.fork (.fork (leaf 42682916941) (leaf 18144022454295)) (.fork (leaf 105015105904807) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 127005338443943)) (leaf 45501833335)) (.fork (leaf 100617059377319) (leaf 466194883345))) (.fork (.fork (leaf 136905775456473) (leaf 24740957888517)) (.fork (leaf 30238247673863) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 53762445)) (leaf 653)) (.fork (leaf 693292364427837485998026178580) (leaf 4440499))) (.fork (.fork (leaf 70926889525313) (leaf 96217938927759)) (.fork (leaf 139103053652125) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 134705544192197)) (leaf 4407719)) (.fork (leaf 140204578660475) (leaf 55417431))) (.fork (.fork (leaf 25841275035655) (leaf 827006209390692394298373619726)) (.fork (leaf 123710025212113) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1262776220732490710621275799678)) (leaf 671)) (.fork (leaf 437334549187) (leaf 460154348287))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53401953)) (.fork (leaf 99509627953173) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4292891)) (leaf 911196408632676376074215096368)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 841863304062557166928214392852)) (leaf 54680061)) (.fork (leaf 53959077) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4555261)) (leaf 4399639)) (.fork (leaf 443643552467) (leaf 55810695))) (.fork (.fork (leaf 4538769) (leaf 467805692693)) (.fork (leaf 58384647) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 46734412161093)) (leaf 4292939)) (.fork (leaf 48051224604) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 140204578889951) (leaf 70927023808625)) (.fork (leaf 4432411) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 51129505521691)) (leaf 18144022437905)) (.fork (leaf 136905641238745) (leaf 4538781))) (.fork (.fork (leaf 123709622493337) (leaf 141303956185305)) (.fork (leaf 4505993) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 457335431929)) (leaf 4440573)) (.fork (leaf 53795217) (leaf 139105066262651))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 57269049)) (.fork (leaf 4424105) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 464584073995)) (leaf 4571547)) (.fork (leaf 439213826761) (leaf 47782756376))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 106115691389111)) (.fork (leaf 812149115899509316028228730888) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4260209)) (leaf 663578176264681548157429039108)) (.fork (leaf 1079557465668652625655670014100) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 59930162520133) (leaf 1109271653573446052925511303232)) (.fork (leaf 35737953558581) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4587999)) (leaf 135805190037671)) (.fork (leaf 53331750035473) (leaf 4465183))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 56498907)) (.fork (leaf 1247920940039705215139034103928) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53328528744465)) (leaf 40669405231)) (.fork (leaf 21441483431939) (leaf 4407751))) (.fork (.fork (.fork (leaf 53598585) (leaf 4407779)) (leaf 125909315919971)) (.fork (leaf 458543538941) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 443777786579)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1208302022488926717672722595944) (leaf 96210421866511))) (.fork (.fork (leaf 4391269) (leaf 5021748)) (.fork (leaf 80814775779332) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4522395)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4440475) (leaf 139104127590573))) (.fork (.fork (leaf 54352341) (leaf 62128917192781)) (.fork (leaf 1223161534459014884902752075886) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 437468783299)) (leaf 4596271)) (.fork (leaf 4325697) (leaf 134702322327605))) (.fork (.fork (leaf 53565813) (leaf 4276579)) (.fork (leaf 54494462076) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342041)) (leaf 53331750412361)) (.fork (leaf 4276505) (leaf 55530236715013))) (.fork (.fork (leaf 55450203) (leaf 35736342700049)) (.fork (leaf 46734143692805) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 99509896421429)) (leaf 861672762837928402911926845468)) (.fork (leaf 1005271995260933923337441165334) (leaf 4505987))) (.fork (.fork (leaf 44964896879) (leaf 4235779)) (.fork (leaf 822053845287203943693542785036) (leaf 130306960629963))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 5021876)) (leaf 51944013910)) (.fork (leaf 50601672770) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 140203773452463) (leaf 99513654550581)) (.fork (leaf 139105067245805) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 458677773053)) (leaf 473980461859)) (.fork (leaf 4506031) (leaf 54155709))) (.fork (.fork (leaf 123709085573265) (leaf 757673105447744466510940487698)) (.fork (leaf 46732801122309) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 673482905652448238364382052364)) (leaf 105015105675311)) (.fork (leaf 70927023349823) (leaf 57826173))) (.fork (.fork (leaf 4227393) (leaf 72018749874179)) (.fork (leaf 583) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 43433863536647)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 29140078338053))) (.fork (.fork (leaf 112706183635021) (leaf 1010224360840251973481186525208)) (.fork (leaf 24740152582149) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58384737)) (leaf 4407743)) (.fork (leaf 1247920940039705221736103870584) (leaf 4243757))) (.fork (.fork (leaf 43756789853) (leaf 55827081)) (.fork (leaf 458812007165) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 54499815)) (leaf 70926889394241)) (.fork (leaf 70927023825015) (leaf 136905775325399))) (.fork (.fork (leaf 130307497500845) (leaf 70927023825007)) (.fork (leaf 827006209981051255601953816590) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 30239724216359)) (leaf 62129454227497)) (.fork (leaf 136905641205941) (leaf 70925010083873))) (.fork (.fork (leaf 57285435) (leaf 4506089)) (.fork (leaf 4243835) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 125909316690019)) (leaf 64328209031237)) (.fork (leaf 4432411) (leaf 58384719))) (.fork (.fork (leaf 69827243728991) (leaf 53746059)) (.fork (leaf 4407759) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 68726792429613)) (leaf 436126442177)) (.fork (leaf 53330676293663) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4424185) (leaf 1247920940039705221737177612408)) (.fork (leaf 68727329169461) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 473711993635)) (leaf 31339772813337)) (.fork (leaf 62127843385361) (leaf 455858856691))) (.fork (.fork (leaf 42334217707533) (leaf 1188499817268455153417690808416)) (.fork (leaf 70926889607285) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x296418d8a5a95e729643b68a5a95e32964345858095df29641e1858095db17f40374aeb90d22962574c58914b12b9e1398a5895cb17f447c4ae38bfa1402570c5fd06f52b7e2fe845306712b763218a5a95b70dfc52d4ad98096296a56bc5e914b52b5652d802f04c925ee4bd8a5a95a7296c30b826495a3228c52d4acf8b76296a566c2b514b52b2e3838a5a9593111c52d4ac78216296a562c7d914b52b0e27f8a5a9583072452d4abf86ee296a55eca590c4a296a55dca590642296a55cc77114b52ade52d84b114b12ad652d884714b12ace52d856f14b12ac652d824914b12abe52d86ad14b12ab652c83e714b52aae52d80b114b12aa652d88af14b12a9e52d85c314b12a9652d82bb14b12a8e52d88d514b12a8652d823904c92a7e52d869f04c925c64b88a5a953b296c1298a5895370fbc52d4a99816e296a54bc8b914b52a562e68a5a95270b2c52d4a918e2e296a547c5fd03492a3634087bd0ebe0f4c0364a8b8dfe09ba543c3350911294652884ef055529de18b89c1137e29d434e88bd0a06249c53585e714ee1182544c7d30b9612e4541850507c22a245288a1514fe0b841f682ab064a13bc20d8241022a2a1a544c29f06d60aaa543c48503812a0e3d98a1515052a163d98a83902a070253fca4d11c626944d1822902aa181c5294a8194d225644ab89511502255c4a88a7504ae27644ee8a7f0af52a0645e89db13c2095c2bd861b015529fe491861b040a29f64538a7b8a06233a53cca4b0f56256c4ac805d071e1fbc23088bd0da60df453bc80d075129d6534831701561a7430d85030af6233c4f18a5d840a248a48fc8450ada096a491c8731246247448f87ef08c201dc209492394961eac06a86d300ee1fbc491846094e729bc5348a730956229c28187670156295c467820500ee2974230894b13ba095a52ec5bf0956229c28180ab0ece2972539ca6914de1d9c25580ab129e2554538c25713b215ea537c5bf14d3073c536c73b040a21cc5358a6d123e248c5344a6d94da09f4338873b05ce081445e8077137a1182536c0d508261eac525891d0fdd29ae490892514d3292c3f78a678da61eaa532c29f06d60f82531c3d913ca277c5314a5f8f6614dc40a86d914bd298e47d80330aca15ec4a5825694c30ea42304a5f86e628440e04a5d8af6295c4f188cf08c2081403b4a5990de296252dc58f14b31a0c1de4a5794ae252c4a9825713b622f252bc57b13b2278412b894d117929561e789a10d29294e1e78a2b0d2929464498a4f905229364718302949717f42884a498c161322523c157099129162aa84c8948708ac2644a418d1a132251fc3c9099128f627984c8947706e42644a3986de132251bc037099128d646384c89467176c2644a3183ee1322517c4c904ce060a516c4c90f2e060a515c4c9067a060a514c50b0b01289e0ef8580944b193c2c04a2389ee1b02510c8cd0d81287e39686c0943b11cc3604a1b90ce1b0250cc4050d81285e31886c0942b1b0412c83fa94271b0445f83fa94231b0438e83fa941f13240ce80c4941b13241a580c49417132400c80c49413132448280c4940f1b043638338940b1b04200833894071b04063833894031b043ce833893ff221c2c049fd86da16024fdc581006a09924fcc58105b209924fbc5810e4e09924fac58103ea09924f9c5810cba09924f8c535018927be1a880c493db007406249eb87d603124f4c0c5116a1e4a4f3c0c5058e1e4a4f2c0c508b61e4a4f1c0c50fd61e4a4f0c0c50a1a1e4a4efc0c503c21e4a4eec0c507121e4a4edc0c500aa1e4a4ecc0c511b21e4a4ebc0c50d960ce24eac0c5080e0ce24e9c0c501960ce24e8c0c50f460ce24e7c6190b01273618a858093971d942c049c9867212a406249c78672058c06249c5867220f406249c38672158c06249c186721f8c00049bf8672076400049bd86720e0c00049bb8876060a4dcc1bf030526de4658182936b177c0c149b385be060a4d8c069030526be1368182935b0ffc0c149ab8306245426449a9830618dc26449a78666060a4d2c18304ba13224d1c183118213224d0c1830e4613224cfc3b504c926760408264933721fc13249998b3a09924cbc28d04c926563728264932712fc1fd499182ee0fea4c7c85507f526362bc83fa931709541fd49898d6a0fea4c3c3fb0a1e1b024c2c1e707f5260e0c181170f2526060c187e10f2525fe0c185070f2525f60c181d50f2525ee47a826492f30994033858092ef1614132497584ca09a42c0497384ca0ff42c0497187b609924b7c3e90f2525b6459879292d7171c3c9496991ae1e4a4b3c5f10f252596179879292c71e4c33d80c492c31e4c03f80c492bf1e4c43e80c492bb166c3c9495b8f261b8c06249598f2603a406249578f26138406249558f260d6c06249538f26009c06249518f2623ac062494f8f260c24062494d8f261d6c062494b8f26127c06249498f26117400049478f261fb4000494584ca0b8c2c04943826209924a0c80504c924fe2938264927b07fc132493b8cd2099249cc39f04c924de000886b0f2524d6000858d0f2524ce00082750f2524c629c8000925f083c000492d80420002495c0010f920ce2494c1b70001249e00087250671249600087fb0671248e000851f0671248600083990671247e00080650671247600088610671) (q (ReplayFast.packedGroup 6 0x2f9619a878c95170b845f781e3028e0a44014855f0faa2a2c34b8a8917c9299651583cf14ca0aaa634c14b18852d962148b650af5319e10b8c65950e2422631c8950bd60eba5e7c7d30a0a2f3c1f04a5987e629641964c618d2e040a62fc35701452f3e5178bcf13421a541558b6718bb0dac114829e98b72b6c48b4c57892a315a62cc433078a315e2a8875514a931463e98a1518a2068a62acb4503b9314e24a8b6c98a30aac47f81c11156313e323820c989b1a040754c4b8386200c5d74a5f94be12e2624c2a10012269a623c7b30971311659f877e988727fc59f877e98832d3448b4c3f930a269c2e7851b031130f6259818c987711d43644c39950612e25f5cbeb04dd2d765ae8688986f150437381fa97f32fe43e94c358f3e1b342614c3381320f3c52685a8986310cc34a8755078930be24a8229053e0dac1554c1f8836307c29b4c19980e14dc20d83250b960fb425c82e10f66306433c4c2d889e27ec0894bed97da007a537c22114dd2fbe5f7825094a329442cb4bc5978a1212529c49514a52f5e45588ff05552e9e0e1852508120cc435c871f072612445d38bd7052e199c28184f904de2e845ba8a76985709bc614c4f90ccd309e19a84f4984b1d1c611c45100052f863088be098430efc1ab8390983f0aac3e98c1d86d62fe260dcb59082d306651683cf05561f4c2a88647086623fc4554beb87162faa60bc75f07a52db65418b6d0555305624586e69827048419d49d79696275a5d3cba714dd30462078547038d303e2198a53878a15443aa8a52981b092c2d64c0b968a1932604c33510f52b964e18ae4980f2db41554c05852e186a601c12d00da122c11984250c212f3e5e782aa9803122c2124bff8dee19525fec61117c12fee323867897f30f842824ba5974a216a5fbcb1f0f9929ae5778a6a97eb0d5c1454bf387e62fc614b812300c2152a52cc12300c2208a52dcb3b14b526ee45b88da937326e44dd8a5b874a19b452d811914b12fbe4838bed8506294609f8bc5978a29441204beb8a82040c2128be98c221a5a5f3c3d9062e0a5c5eacbd50a952f96308838b17c715042124a85950a1dec01f4be1846601b25efc36b149e02625eec4b30be92f6e4648b050bb92f6635c871e97af229c255842910462f56030879f02461b3426183f297a70fcc091806097a30d5c0a04bcf945a0f3c532c7d3149a29942824ba7974e08824ebc9d7140e28340c34bcd81be21425e5c85b17931a1405f851711bd2f1e36c84b8978b04543e94bc386ae0ca25e0c0df06e52efe5b284290d0a237c28b80bf10b6033433381c309f2149420486cd0662130c35c83f30e3e048c1c98061029e152c44782970066186c1ec88a7021e140c52b880d14c222f44678205174209ba5dec7bd0ebd2eee2598184977308745dbc79f03221b343c34baf975e24743f7841314e610a434288df0a2e02fc42d80cd0f3d2ed65788a13065218ac15f88b10e2213c456f89c3138e27f253aca6914ea186c45e89e10af52ece49c8b3105fe2ec60a4896d04352ebe52587ab01aa29cc214868511be145c05f885b019a1e7a5d6cb7511792eae342879f11be033428b885b017d2e3659f89ff12220d14458824b09e2002c5c64ba98a061a7412b4ba791be145c05f885b174b03343cf4b7f96fe246a5d1c34102421fc2535cb170f1d29864938a6114d5295e18b85e706fa140c453869d0c36295a5c9cb3f17252e864df8922973f273416a8b9b171221625cec9cd05aa2e6c5c4825a97372734514841105aa1c3a5ccc33512352e5e4e68a05140221645c487de972b1bdc4544b9382961dfa5c8c1a10f6222c432a848e971f0d5c1df4b8d8efe12644fe4b8b90960d025c4c8a90dee24425c3c4b309a12e1637b81bc970703040de86f709892e0632a87f11162212c3d8834103422bec2bb4b7f866a004a5bec34508a2002a5bdc91b066a242253bc9c1137e22f4493895314d6118453b83a914ae203430d8b770bcd2de646788bc94fb252c4a6857b117a186c53e4b77914e140a5bac8cf040929be0bc87c302ca29ba5b9c3cf055629345b8c29f06d52dbe5b3869496db08a414f836b07c214143e94b6b886615441e74b698386027c3af87bd0d02236c45b84b90a6e2a0c20d832507da0e2c2a084250c221a5c081826e96cf238c3034a4d949a0552527ca4f01212d963b38a6e94d302ac5344a6d8fba29b25b1c5fd10412d86044888a96bf168c14a4b5d8dd6109a5adc4e7035d2d661b1802c96af23cc30a4b5586261d8a5a9c4a702bd2d4641d8560969f08d434d4b4d87aa02925a5c8a10b712d261598704968f11140844b4586ea01125a1c2e50e692d0623d8132967f20242944b3d840619aa59dc3a300e92ce606887a6966f134c0cd4b359206188a599c31f0edd2cc6422856c965f091c3554b2d895a2962595c16914b12ca64218a58964f15a452c4b25847e2962591c6a514b12c862fe8660963f29641dd8580963b2964043858093ff27fc52c4b1b89ca296258cc1ab14b12c5e1b08a58962b00ac52c4b1391e22962588c61314b12c3e1888a58961b1d8452c4b0b894a2962584c15d14b12c1e13b8a58960b29643678a5a960729642058a5a960329640678a5a95ff29643d28a5a95fb29640cc8a5a95f729641a38a5a95f3296400a8a5a95ef29643108a5a95eb) (ReplayFast.packedGroup 6 0x2a2c52589a9059221446288433142a284c24a8c5314a6301c25c8385116e236c34087bd0ebe0c3c1e98cf700da266434381c1082e205407e8bc099fb11442a64cfb9332215c34383ae99f32cd42be8013068a0cd422884890a2a22144f8874c99ef2cc43318a2905aa32645cb4cf5963e06f437b862b19b933ce59f821f0a252e265c48c2c99ab2ba466a4c9b94c2140c538829702f12da65168495195e301c5b44bf1942a2d7253ecb3b0e05298e59d844298533144428871511b61a043de875f013e070c29286cd0f3d2f2e5e586670f3e070c27c85251852298c3668205021e130c53e83f317e205e2531c79f14c61b3464d86ee98e72efc63981c299e30cd434c4cef86be08ca640c7bf190133b63688c2c99d708441448a4c99d311bc3de86510d01339e56f83570e2133965a380f0995309f46544c6d8d721c7c1c98c6c977f00a452ac291183f051c5f7c1e317de02d41928c1f053e295420d8bbf0a6d297619283ec97971e7c5e58a5c99c717dc52dc08519bf138c53ac4a3151716d45254a83825e24ae4958a8319a22a2a5dfccd105c124ae5e78a82949701043338c92975f2ebc33384f9138209ba539ca7302f12ebe5d7817898532e841374b7596ea30a45254b75937e09ba539cca9085229ca525cbaf02f1299e5338a4a99573384655850299c333845ba892b1245338649388bd19b7336c67080c510320ce2670cce10f261d740624ce1800220cc19c4cdb99b63384000855b067133863c9830d0189336e06281430671315e59c8971107e2b0428c4cd996be097a530cba1040a27044df85e7119e203453088bc949b1f4c526829f183a12e46498667008216d425184e3010a17dc5d0820513be28c429082bf19b20b84164885118a210cc2d488b711b61a0410c87bd0ebe027c0e1852518ae336c670879f0d9a130c1f9812300c2152c0bc829714ee233c5f3844b038614943cf86cd09860fcc09180610a9605e414b89d9137e27045df857b14ea3114411868511be145c05f878706e20ca458e8cdf16c2254c59f81f3140e280466e885315f62bf45888b130b6e2c5459e832d0d6e064404c84bb14b607a454986fb16a20a1c395812c99c3324c33380410b6a128c27180850bee277c66c82e1059221443e98a4d053e307425c88b711b61a043de875f013e070c6708c930386200c3648c5108662d9c2a881a7079d338634a8c9310061d643644a5b92e217640948769072a10b452d4c45995229cc2148178958b2d644414cdf963a2aec66f85ed01322b140c8821d1889337e55d8b1d19b9315e62b83c499bb2cfc2bb4cdb96c2324c33380410b6a128c27180850bee277c66c82e105921f4c526829f183a1dec01f84b9116e236c34087bd0ebe027c0e1880310a231442d48a310a420afc1948b1d19b6324c0e1880318a210cc58e8b670aa20f3c26f88e90d92026458a857699b71a54416830701321b2458a857699b327644d183cf1926199c02085b50946138c04285f7134a1e7c34a8cd916ce21442a8843318a133664ef89dd13b61c5416488db05c21a044ab81790f7a15ec3af809f177d335e5028a03168e13aa66acb4d140e280408d8b270e5532264e589df15de2cc464483c711ca1e143198911057e22c429084f113fa28d45184c89883e2ce45778b3119121e12669c58b066133464d289a3194d29a65348256999f27144e3853a98eb284c50a8c7506e5333659a821696f3261c54f8aaf16f12976077831707b2043c4f48a7d14b9332e1c284169993257c0ed4b6996d20b82663c67f15f62212662c98312fa266426084829987233c2964b798f022ab40c78a8f092e0a1253ac9271256253c4aa8a71124629d4281820513b62de253ac94f12aa29d412b4cc1912a197c4bb4cbf8a36119265ec72f077132ee38a88da99731a043de4cb792e207b265aca4f06d60aaa5efcbdf055532ce2fe81cc977b027c3408bbc99632d1c5018a05053132be4d189a514a532b621e8aad0b61321e59c8c869957253c4aa8a7101de1a1446f8517017e216c066879e950714dc20d8325016a078c0a382910052157c3ea86ff0d2e09bc3088a83084a12e42a085cb071532a606a84130f561fbc48e8a4a994f301c652ca6516dd328e3c88129154210fc0f6822d082d328633a838c993f261c59c8a9f11c2049444a87b50c5a2a3c55b8780993b0a5c64dc4c317a72f4c2a54a71862e229c34e861b14e130761558c1d150532664f185a70ba204e44914c9793fe2cfc3bf4b71978a279436c80df0972205428283e10f3e1b3429281c3013e1d7c3de868111b622dc1708a7f94fe2dc41554c958e2a236c34087bd0f3e1d7c366809f03861492649cbaf02f132464ff8b3f10a529ee42986c894fb27a44f389e513be0c5c52b8a7d101a095c530869d14f622f252aca2f145a29361148a4d16ce29525e5c0cd1795323e2288344991b1a1c20b4c8b9276164c3a44c8996fe1e3a643c73914d532161fb8afd10b931fe59c873918fd320659f8ad31901320e37d858701f532063d68ac90a2531fe577878f16fe247a5e1cbc3077d2ffe5ff81bc98fb2cc427d814898f7200c3644c79845216a263bc9ff0aee04743bf4c7583822f1436c4c73846620dc3088103084a09bc2a08a89071531c658f841114521f32637c2bf121e285a636c14f111d31ae59f89ff0efd))) (q (q (ReplayFast.packedGroup 6 0x35d635b83d9089535ce35b88a714d932a645e85d106fa04e2661c8bd0ba2330c6544d718dee1ff45184d6f8dee004450b4d6d8dee21b45834d6b8dee13c44fe4d698dee093c4f54d678dee171456f4d658dee1cda6b1c6f702d9358626689a69abf0fc44c24d5d88d225da6adc01b16e1356622a8cc89aaf14246644d558a3a33224aec81712b9354e1cb87409aa31b6c5474d4f89b22a3a6a6c063151d352e2108be69a931ee45f34d4785b628c26a2c46b1461350e04d80fe9a831e8450b4d3f87422c1a69ec7cb13f934ee0268d129a7305c44f54d378aea27aa69ac84f13d534ce2b88ade9a63068c4284c5b8ebe027a633c3d9021d29be46f8a6e94cf11fc5334c9f901a299e1d48a6696f32de464f4b9f96622e7a5cecb311739314659c8c50972f2cc45cb4c69966a2c1457e8c6718d1320e59a8c8299172cc46454bb196622ec25a6cb4d18b534be5a680049a5b2d5c02f4d2b96ae0bea5a3cb47053134a65a3842a9a4f2d1c3784d25966a2262691cb3110b13486598857c9a3f2cc43c24d1d92f21fa268dcb4902f934664a284769a2f2d641474d159676041a689c9610e7d344659887489a1f2cec27e4d0d969a11b2685cb1d03412d7e5af86bc9a132d343954d07969a04aa682cb4d05b9340e5ab85fe9a032d5c3a64cff966a0ee2639cb57091d2d3e5a780e499ef2cd42cf4c07967604d264ccb5f0afd2f065af80c094ef2cd407d4a53966a0a9a538cb57035929ee5af82fc974f2af43b54c8d968e0f7a625cb310435293e4c38780983b2cc440f4b7192c21dca657cb310a853256598814898532d243c44a57968e08f25f9cb470d452f9e4d588e699e72b4c6794c5394122d4c4054cdd93fe3372664c97b199132de59c8cb698872c4c6214c77967e31da4dccb3b137129ae59c8a6a97b72d345ed4c8596be3212663cb35198d2bb64e88aec951f2a7c5474cad966a32b25b4cb4d0f2a2adc2654b9393fe2e4a65acb1318d1336e66d838e993b0f040bd8880970727fc5898cdc98eb31d45c184b9193a07ea5b3cb47113e20040da856698a325c456688e0950305e44f28a890716150421287d3142a284c5408a8b18a231d45b384b903de327445b81fb11b62e0c34086630f7a0c3a5b3ccdf1516169c5988a03140a0fe463a84b9193a22dc46d868104321ef4187866313321a1c5b38a1301fa0dcc45b88db0d021ef43af809f142a2d6444d81c116c232d25b3c41716ce2d6c3258b530f5207ec096842b19f60efc4a283570c662162628cce305922144628843302f22da462985250f3e2f9c366810f09862fcc52b4a8185c21e7c4be898315020a5c2a5806102460fcc2618c29192a1b3421988510a4a32bc0e183f9013e23bc33189990d0e04f40bd837316e207025b3cb571406281420b8b6116b6192c0fd810d0856308417d4b6d9662281450085a7173d31d63c88c7514562db45b386950fa6307452789e515120e2c2a0842516c2155c2e48099164631c4625809f11de198c4cc8c8c98972a2c5b087d3183a293c51589a916da2d9c34a855701322c8c63887590f3e2c7c4f28a89071605e40e18c4b174e149453d86cd0c56130c37b83f3086e048c030854b052e29c4529897913321f3433187a9181a0c3a529ca8b14562db45b386950b4e172463a89e515120e2c2a0841714a62d2434386e7061e29da606c12d103a1ef263ac0fd18e92e0e32586f30f22279450a8a131332105c0e080fd16c20dcc63a84b91706027c3af87bd0d02236c38a88b710a20b8406f8cd110292e0e50980fd06e6226c1e68b5913321bcc3c886bf07f22cc44f28a05140232d4170897f12fa260c42086a302b62cbc5cf813c996b338c66f81790fa6281c50082c9116e214446d80df16e2086440a84c30a0a0fcc5d383e102460cb465a80610132152c5918b19052e31c4538812d0f5219245c18bda98e326a45028a01173631c460683dc94ef2cc43318a290b4e2e5a64eca7513ca2a241c5854102f203ac37386810ebe236c04f88b703861e7c17085250d9a32745404a719516292c51589e515020b84530850312c229c453b831707b2043c1be87d318a60fe45e08a4b14ee0c5c1ec810f06fa279454082e118a60fe45988c9914c2140c4b08a7115120e2c2a08c93140628141c28c071516292c4f28a8105c22a241c58541084a33dc5258b5914ee0c5c1ec810f06fa279454082e118a6060413183f902522984281896114e22a645a68b3119322a241c585411406281450989430d5233ec03683d30ebe1ef4373868111b622dc25c8c7316921f140fd810d0de20efc1ab817f18ea2b743e8898d122e026467f8b511646084458c80c099ff2654550832d087e1e0455788e098e726641d7890d18e933de331830f11de1ef41e9868100da236c07e88b718ea12e2603cc0719ee250c4cc86a9082e33ec5a487c516c21d6403683d318e61d7c40186e714f607ec1a0810d024220943784bc18d2a2d9c114829f183a12e445b88db0d021ef43af830f07a633dc03689430d5233ea603ca8b149629dc18b83d9021e0df44f28a8105c2314c0c08a89071615042128a13061e23bc3de83d30d0201b446d88b7097231d45508add0f0626543c04a7b963e1b240a58a7a94a72c7c5018a05082e2d243798b610eb207ec364810d02961bc45e18a7a97e31b7c5f84c5399c6) (ReplayFast.packedGroup 6 0x3ade5f18c5b1bd2003c6064eb59bde2ea2758cdf91d613ace5b28df7129629a2758ca6d1d5635ca757cc6711f637bc4a58df29d5b24844928dfc9d57252c6024ce39976338c65c8ea998b62f2a753c7d11c893a9656e8e449d47250454d8d4c9d432f9c1c88d009d3f022c6914c59892a316274ecde717992d2e5e28de49a5f34bc5a683f516953a6e5d28bc89d33316c7464e9780262a1c3198d971d2b2b9c4ec8e71999a39c47444e639cc62f5a749cb2d00d613546834e91930625f47378de89d1f255c5b2895113b237dc5344e8d838630ac2928e8b97aa39aa744cae719ed39e673c8b729d0f25445348e7712ae37bc5d48a6117d230142928bd49d0b39dc4ab8def1ae635d46028a611d072f4c5f48e749d03276458e8b1915de2b9c6668cf7113a0b5c71987311ad939fe4e889d3199939f64d289a31cf731e46198e7994562dba4dec92b186a2f4c4ab895116ee39a67348c049987330c4de85d10bce04e24dec9bd124539de6698c6c9ceb149461a4e7395ce273c5358c7f0c7614c47244e0996223822738c89d1c6539be09e8975102539b65888227043a38245bd8c969cd7255c4a88c9a9cd337e44ec8ba89ccf256c4ac8cdb1ccb07a45b14e63934a268c24a8c0e9cc339844ac895712a237e460289e313c227644918ba9175939864ac895116ee29a472fc9dd13b62eb44914e5d939a180448f4cf996ae33e25c8c95f163a2e42533c05d08c21fbc45e85d1046e1c2c31e8a6697032cfc4ff8b8096c701745b14c9f80ba11843f788bd06fa327a72dc05d08c21fbc2e8804914cd32f659a8b0d197931fe58b8c7e9cb32b4c59f83650a25293e5508675001a293a68cc9330cea010c68c4e579542146c4858a4e97ef26a4090889717ed347622882c51a39342e4af84cf0502342a72ac35707c602ba729caa30b5e013c2f74e519542148c3168a4e9c9f26a437b843717ed2e9e37b861d174d393637b84591a39392e37b86a7015d39264af86f70f62342a723caa10656293a722caa10302293a721c9a905462fda720c9a901262fda71fc9a90b5a2fda71ec7131a3938ee4af86d71a1538e64af80dd1a1538de4af84191a1533163438941198938d64e98b33055d38ce4e98b3302012d0e5018b43106138c64b88b390cad38be4b88b3911c138b65aa8a0b014d38ae5a080c89817260c6054c5593063152714c97d16a612ba713c97d16a60c72712cb5512fe11e2711cb5512fe201a710cb53141214aa70fcb33128e1e6a70ec9711672238270dc9711672146270ccad3167e144a70bc9d31666110270acb370cb1384e59f89ff0979384659f89ff10a5383e59e81e49c1b2cfc4ff81749c172d6c1a74e0995de2ce43c74e0796722bbc1304e0596722bbc2634e0396a6282409b4e0194122d4c3374b45940a2d1450786b0929328145a28a0f04992d2e5a5894911852b964a2845109d22b926ffc945099e03b45724dfd80ba11843f785e7193d2bb654e86f70cca2bb26fdc9450dee0da45724b21968228045904a838f3e0644541858b0c69334e3cf8a8319a52f661968bd907261242537c32d14de02fc28b4c0582f230142bd4b6596ca05e2636cc6d02f137e60bc8297062d37de0bc8429095537d612b86b70aca112a536c2570d6e1a745364df384ae15940874c5d98ba0aaa52ec373007e1b643bd4a5186e60b845288a5c9be30dcc01f8a510c4d2f1e5e38372979b2f341b94a5b85c211bc52d88b700ad2fb6170803f17da0fb2630c2e1083629724ddc9bb05c1338e67182c905c1305609681fb17de305253ac12d03f629d440e80ea99bf337c10c812c980304b45f78c00983f307c2d081fa989b07ec6268a7494ab09bc3318a5506be31825dfc26f00da2efc41b810297d309bc5f481029bdf00cc2bd4c7998f202626f6c65108dd33be331806d14aa33ba6f5c66300da292c47783d29bd3198c477809e95172a2c1878662982f01b460b8a4a989f1f4c62781c097f72fec3e94de7902a07025e2cbc50381379601f841b0c4d30ee01f87b30ef524ae4958c3a930b19d445d89849bc719d44698740951f19d420e8a8e9bc319d41d64ddf8cea1c826eec51b0b9e26126edc51b01c22a3a6ecc51b0be5375e28d822e946304843948a3093fb048421a89fc9bab048448c4dd38242206a50bc451032a285a6e8c45101ea27f256fc4510d5e2b7a6e7c45101b53736228853e9b9711444894dc988a21dd26e3c4510079371622882ee9b8711441eb4dc188a20f72583c33500e22c1a6dfc33501662b7a6dec335060136ee19a86c49b730cd41184db7866a02a2664c0bb058233226dac0bb0ba936ce05d870c934f22243cc89a69b63222405c898492ef22243ff89769b5f22241044dad9112174a6d5c88905a536a62678201160d27ae26784b713d5369e267816b15bd3696267883897cf0d5c0118be69b470d5c2908a309a270d5c1758d129b430d5c35989ea9b3f0d5c0b04d9d86ae183a6cdc35708bd36661ab84669b2f0d5c1e84d958b5e1c644c24b718b5e0c8c5b84d938b5e0bb43a04d918b5e1cca6c7c5af063136362d787e69b1716bc1ce4d898b5e1aea6c3c5af08f93616291833f134d2ae62918017157124a629185ab1251360e29187e51991360629187b5151d35fe29189009afb148c3614d7b8a4617aa6bcc52310c935de35b8237056d)) (q (ReplayFast.packedGroup 6 0x34c7528c0c9d6f3adc5a882f103ae2ff46f68c0d0d0e36a275bcf4313b23c146338def12aa254c62d8cb917f230bc35f8bcf15120e2c47d89c118e6340413d80d316aa3adc5268a670fb6072c1588c371bda1f1432585e1191936a642b8da89f5710fc77d4f6d9b8238da6d4cbf9185e030c5e78a8907163d0c47d89c11d6e08542388a669f53384413d848d14993d261d9848714993e8e5e98a6116ee3aec4ec8c051bf2319c7828c3917f230bc094865b179e2a241c58c45140a28045b08fa3166a3d247d48da9020a2d247b68b51069a314452c8fab0da23d3c6764fab97c6324c6f48fab03863ec463d4fa396c22f4c5308b771d7627646028df918ce3c1461c8bcf15120e2c5f18bf9185e196c62e8c93140a28046ba8ae71f463b2c7d289cf0da23b8c724823b0c5633b45a48f0717fa2e0c7d34f4f9e9e31ca7d8cb1119b93ebe66e8e1116222ee47d6cc5714b13eae5458b5117c630f42318deb18e61b740698c0c9f532f4c5308b7713b230145fc8c2f0cb624f40828d109f4f070c63d4fa5979e2a241c58be31f4a0bfc6f54fa597f230bc32d8f109f4730e449e8a6117a62ddc75d89d9180a2fe4617865b020a34427d0cc350a4a070c62d8cb9137628b45178f189f3f30d429281c318b632e44dd8a2d145e3daa7cec49d06b23292754cc4d186e3aa27b5c49d06b23c627bfc95512a63dfc6568a931ed53e6e4aa895303e63dc47ba81e89e573cac7af4f9992aa254c7b881e915263b027cbca6117f23d146178cb9118a316c0e18525186a3c245e98c811d3337e46ba4c4d8b960e2c6498c4d186e3a627caca2914993e4e6288bd89edb25544a9865b03e63db46884f919e0a041432d8cae9f1f2a643548d549f1b13ec6454f8b964e03e46ea8bc09f07277c7c14f8992fe25f45384f2594c239ac75d89df137526f66498a61125631ec4de81c318b632e44dd89df1e493e1e7a28f5d18693e167a188fb18ce37cc6fc89df13b22f4c6f78f8392ae3d7a7c0cc37085e2ff27bfcacd14ed3df65488f1a9ef7384c5bd8ef29ef32b3c70e4f7792aa254c0f98f4311f627047b88a671eeb2a4c7b9c9411ca93dc60b98cac928f07cc32d89c1195e312c656893509f624e44a38c9e9edf36a464d4f6d995a24e47b5c17303d13da65228bd29ecf2a547604f65959633cc5b7802514c93c367a188fb18ce3c346bb4f6397a63a2a7b0c9e51ebf26ec61a8f5d99723d6e2928c5b03853c2e6338c351e153d665fe81c29eaf2d4c26a8d551eab2a646064f5397f230bc4628c5d129a29844e08ba118ce35d46548a91159224ec6aa8cf3135e32927a8c5c1171e349a7a7cb950ca92fd64ef8a890716281c5008cb9181a2fd46f64f4d8eb2069c78c4f4b8fb6293279aca0514023cd27a4c8c514c237e464d8c811ae93d1e5828bc09e8b33445e789ba9e87334c6364f41937632e279fc07d17bd3cf624e83590f7639ea79dcc4f1a6230bc7318bf9186a30e429281c318b632e44dd8a2d145e316279cc93b18953cde2b58f329e6b30b46f44f31989e34c47988bd69e672a444a18d549e6333cc5b781a716d53cbe5668129189e28545098e1b02ce379c0f48bcd152625041a18d4c9e5b2a4c0f44f2b945e28b4794cc5d1e4f3c845b94e8b94c23c8c5bb4f259e4a279474589ba9e4b29845bb8c3517a63c8e602894b1d7530ce6198c791e4326845b74f1f91f637d46ba8f1d929637ba78dc943115a355278ccb6f16d53c5e61d8bf9185e231467981a7194d3c564cc8f138c96105a788c105195d3c3e6278d311cc63a12786c9d9190237bc6698c6c9d0b277c6178bf9186a30e45dec52513762ef40e14e77989e34c453089571cee26f47428e631bde2b2432d88c518ce3c1470c882b195d36b66d68f089e172f4c6fc4f0993b229845bb8c05186a2f4a6d6ca61186a2f4c6fc8d75159236a42fc86531b5a33cc0d38c489e0f25544a989c11766327c0e28cae9e0b27045d08e5b9952248449289271cb53c0e0078ea29e032a4c72a4eff9bf230d45e94efd978a29725facbf517b53bee5e28bc6969728545a54ef995120e2c6498cdf181a3a6674c89ba97eb2c9c5fa4da9820a32ba521c10518392fd61b88bf501f237546138439163a270458a8a43053a1f1c526853d1c8627e46d44a43962a2d3c66c8a431def14f45264c3b989e28546f38c3a9deb29846228bd314b237e41e68c511ae9313e6498cbb19c632e474c4d0d940e28045958d0c9cab13046a64da99b522a8c72a4d319a6228546274ef3844e38125a7ca0714062d3a778c9e313c2359a777ca11178d3bb673b88fb12b2255c4a88e5f1bde278c4f089d9124637d45d64eeb94ca14da774ccd10a6d3b9e58c8e049dcb196c6ae86f919293b8e6858eba9dc32fe4617879112f2329c34380fd19953b7e47e8c069dbb12347094edb93ba276c56f4e5f9aea397c5364ed9904e381276bca1117893b5607e8ea49da725444ab8c0514d129164958c34949329245228d2a9da327946d14ecf95460cd412180ae9d9b28b469a4ecb8eb2069c6524a8d982e32e42e589bb07162f2c5f18bfc980730145344bef97de064c3178c0294972a345254ec997ae2fea763cadb1a5d3b160eb8ec3981a305a760cac914ed3afe5638e1a9d7b059c70d4ebb9bf22ea275cc41507563ad275bcbe318b637a475b8ea31819) (ReplayFast.packedGroup 6 0x2d3a7f0cb611872298475d8bd3186a14940e18bcf15120e2c5f18fe11bd2273416a8fe31fca29127f3cba31a013f9661c8bf91d9631727f0cc3914c23aec5e98c350a4a070c5e78a8907162f8c6538bfc9fc73f8c2d3814b1fc2348a7f1cc39179e27044df8d351a72323c5c58d23083e38427f0cb7d1c213f7e39c8bd9158e3afc04a8e189fbb1b446768fdb9f7e08ea7e7cac51c093f664e58d0b153a2bac5738c0d1aea0a1c7da4b4f860a291c6e88b0319b1306e61c8bf91d9631725a6c857169930265c88c73160a07ac5f28cd894a7215c4404fcb98223f2a7bbcc3917f230bc0948a1514263eac6284fcb98722fe46178c5d14c22f4c6fc8fa31f9635d476589d916ee30144e58b4b03e6324c6228f7718722fe46178c5d14c22f4c6fc8d751d9626644ec8b77180a272c3c881f3179e2a241c58c451792324c5a481ef1f92070c2928c7b14a62d442d28f9b1efe305c52c8c371622192c66e8417001618ac5ac8c231c923bcc54e8bb71586320a529cb4914c22f4c6fc8d75133227645bb8c0518722fe4617879103e62f3c544838b188a2f245298b4914c22f4c6fc8d75133227645bb8c0518722fe46178129179e2a2477a8f9b16221b741aa83b119ba2f7c315890918122f9460d827b01a60d9c5268cdf169e37b260dcb8517f230bc3c88bcf15120e2c5038a011c922f6c5828a751782192c60d4a53982e32e461b864b082e2d641858bdf162a33744848be5178232145938b23181a293454a80f30f8e2edc6f68ac309761d5c5294f779eee070c63d8fd9145609ec7df8f0d170234ac47b8b5108463dfc7168a5901162c447e78d229fb3272c58e8a13149a1234708800b191e370c68e891f1a462b841828aef1ba13f3e5be8cdc969f1f1c5a74fcb987226644e58b4b17f228145008ae71f963f3c3688b911a160af411d8bdf173618345b94fcf987226647e58ae713962c745fc8c2f025231746228bc91926284c7658fcf0386149463d8b131706002c3158909187a323c7248cf108c6247c691827b0e72107c18284db149a347452c8dd118ae2bcc5db8a7d14c606a47ebca471a013f3e61c8bcf15120e2c5f18bfd194f30e44cc8bf9185e1e4450a8a130d0e2f145e380fd02f6332c72289ad194d3f2e57389cb18722fe46178c5d1926311450a8a13169207bc7e481c31d9631ec5898b830c5624247248a870b4a3a2439c8a591f563c1e3c88129082e08b47184fc998722f3c544838b17c62fe46178791142a284c62d8bfd186e192c5e28fbb178d3f467678b069e1b2e046394f7793b229845bb8bd3180a272c5a58c39179e2a241c58be318b62ff45e78a8907162fe46178f9b16a21b746068fc595d6034c5c84da98dfa3bea4a3c08b02a22e1c6914fa3969630e45fc8f4311f63e8c4a38b4b1e8623ec6d48fc518723e8c5fc8c2f0cb63ddc49e815318953f166f98f05127a30e45fc8c2f0cb6054c6254da99e8623ec6d48df31e0a24f461c8bf9185e196c0a98c4a928f251c61c8bcf15120e2c5f18c350a4a070c6f48bf9185e196c5028a01139e1b447e28fb918722f3c544838b17c630d429281c31bd21b444e78c5b17f230bc4628a0514023c345228f491f7e08ec7e14fc59e0a3f14616823b187a342c57d8b6118722fe462e8ecb19ba29124a3cdf31e0a251c7db8fd11489251e7a188fb1be629845d48c39179e2a241c58be3186a14940e18de917f230bc32d8c5d138226fc5028a01128e30e45e78a8907162f8c61a852503862ff461c8c350a4a070c5e78a8907162f8c6f48fc917f230bc32d8f43140a28047838def1f9629145898cdd00160ca461e8dc108c630b42088b731b4611247e78d00928f37d47e28ecb148a3f4c11d8463185a10446a3848d1c2218ac6b484491a022d445fe82ff128d3ede7db8c5c9fab10446a34fd398722f3c4e089bf187a27ac0a58e109fa330e45fc8ecb18b93f3e3068fcd857a2f7a7e5cc3917f23b2c62e4fc998b630e45e78a8907162f8c5fc8c2f0f2228545098b490e9e2ff461b864b1f763f1e5e28bc69f8b316c5a4874f186e1c046574fc399da3f067de8bfc9f7f30f46858afb19b93ef661c8bf9185e1e445e78a89071628545098b490e9e30dc3258fbb178a2f1a7ddc99501fa105a783c2ff1e0d3ee661c8bcf15120e2c5f18c350a4a070c6f486d1139e2fe45028a0115ce38dc71d8dc11716074c5148b73034e2d845c18a449f6f0ecc2438f269f6b2b4453b4bf59c3220ac6884f7798723d0c4ec8f0518ce37bc61a85250386316c5e78a8907162f8c5fc8c2f118a32045228bfd1e8627647828c671bde30e45e78a8907162fe46178f7716a21b741aa83b1181a2f7c57580d317e93ece2ab860d19493e9e07e8efa9e8f3d1c67b4ee38a9204346934da998722d2c7d18bf9185e196c6d4893d02a6312a6d4cb61187230d429281c317f231747a188fb1e0a35dc5738ecb148a3adc4e786d11c9218ac5c14fa5857a3a22555ce191556357275bcc391e8627647828c671bde25544a98c5b19722f3c544838b17c62e0c61e84631d6e2e0c61e84630016372c7a189d91e0a319c6f7895512a6316c65c8c39179e2a241c58be316923e945a882f103ae2ff46f68da918193e9661c8bcf15120e2c5f18bfd1872266462d8bcf15120e2c5fc8c2f142a284c68d8bc511222f1c68180fd02f6)))) (q (q (ReplayFast.packedGroup 6 0x3d3c5a984d51aaa2a6453a8ecb021a31ec7998d009e733c140a98f3897ff30e45fc8c2f1f463e3c4a18fcb12be2d2c5e78a890716270450389bf14022ffc7ab8c0d10222f6c21c80f9170a27ac32a8d03089228c47aacb2b17ed3cce7e984629e9f28145008f4f18593d4e61c8fcb1f462d2c5e78a8907162f8c5fc8c2f0f22196c50a8a1316921d3c7f08c371e16192c29281c317fa3eec5e28bc699d730e47e58fa316962f3c544838b17c62fe461787910cb628545098ceb1e1614940e18c5b17fe2d243a78bfd186e192c7dd8efa9d8b30e45fc8c2f1f463e3c7e58b4b0cb62f3c544838b14c23b145a88fa3169630e45e78a8907162f8c5fc8c2f03e6196c7a188fb0c92075c5ef8fb51bf22f4c61a852503862ff47a98d7715222b4453b4ec5981a316c0e185251e1630d47f08f5317a6067c7628df91e6635d27a9cf05044a3f827daca611aea2a447da4fe79fce2e0a5ffcbf9185e3e3c4a18bcf15120e2c5038a011eae2ffc6064fcb96c23e8c4af8b4b18722f3c544838b17c62fe461781f3192629847e58f531bd22a2c0e18525186a2f4c6fc8f5516a231d463d8fd31eee3f8c4fd89451fd63e8c61c8bf9185e317454c8d5516a609145328b7316de3904591855717bd3fae606864903ae2f7c6ba8a911f693fa614482111e4d31d67aa8b5118722f3c544838b17c63d4c6f481c30a4a30d45e98df915163e8c5a58bf9185e23140f98c5d14c23d945ef8649057a30346ba8a991d813d567e58fa312be30e45e78a8907162f8c7a98de90386149461a8bd31d162a2c5a58bf9185e324c7bb8f5518722fe47658c5c9eab31ec7e98fe308c625146808c7308922d4c6a38d550f523d527bbca8b18722f3c544838b17c62fe46178791142a284c5a481ef186e37ac3258fbb178a2f1a7a9cfcb1f46257c5a58c3917f230bc3c88bcf15120e2c62e8a611f1e3b2c7a98fcf1fa63ddc4cc8c3917f230bc7d18f8f12be2d2c5e78a89071629845a481ef1f92070c2928c3517a637e47458c75185e1e446068c370c92192c7f44c75982e31d45b98f370c1a3faa7bbcfe313f63ddc61c8bf90c923de45ef860d16e53dde6068c5b0386149461a8bd31bf23a2c2d3814b1c22002c6478d211eee266461c8bcf15120e2c5fc8c2f188a0af4762873917be1a1c52c830b1e0d3dde6ba8f771e6e2dcc5408c169ea730e45fc8c2f18ba3e8c7658f8f12863f2c4af8b4b179e2a241c58f5318722fe46178c5d1f463b2c7e5895f16962f3c6498a61169207bc7e481c30a4a31ec61a8fd317a610e402384631bf23a2c7f68c3917f230bc7d18f8f16962f3c544838b14c2281c5008c0d17b62d4c3d48f3316e618347f28d749fdb305c63a8b731a8e183479b844917be35d46818cd51c013d4e7a98fd30872011c2318d0118e62d4c6aa8a9d1fda30e45fc8a0714021ea46848b73164e18345ef4fed981a380462d81c30a4a30d45e98e8b021a31d460b4feb9f9a35d27f4cbdf0616105a7f2ccd517bd3de601c8b2b1c813f3e5a88fa3169630e45e78a8907162fe461781f3192629845228c7b17a6070c6fc8c5b181a19240eb8bdf1aea2b445488a769ea730e45fc8c2f1f463e3c7e5895f16962f3c544838b192629845038a01148a24ac63d8bd3038637e47458c5b0b4e30347a98da59aea3ccc5a98bff98e62ffc5ed4f5398722fe46178129179e31145038a0115d23f667ec843908c634246808b2b0892351a7eccbc9170e2f746908cbd0e723eb67d68bb69f973e8c4af8b4b18722f3c544838b17c62fe4617865b1926280c5028fcb1fb237a454581c30a4a3c2c61a8f051fc22f4c6fc8e8b011a30dc08685491a4e05445c783911a023d4c7e98c7a9ea73e8c5a58c3917f230bc4628c5d1eca3f347a94fd99f4630e45e78a8907162f8c5fc8c2f0cb633ac78585250386329c5fe4ceb9e0a054c7f04fcb9f4630e45e78a8907162f8c5fc8c2f0cb62d247f08f0b0a4a070c6f48fa3169230e45fc8c2f0cb63f84785852503862f3c544838b17c6329c5fe4f8f92863e3a5a7c94312f623142b5899f1aaa2ad45568d5d01ee38627f0cf391e093e8e5a58fa31fc23e8c5a58c39179e2a241c58be317f230bc46281f318ba324c5308a0514022d3c5b08fcb187230d429281c3179e2a241c58be3194e2ff25a7cb4f19d63d245ef8f65148a31ec5e981c31bf2316c6f482d50da233b47ec823a969f272c61c8bcf15120e2c5f18a0514022d3c61a85251836070c5228de905aa3f725a7cc39139627645fc8c2f03e631745308b77188a2f245028a0117a637e46028ecb169e0b543688ced047617045ca8b871b4a342c7df8d9f0caa348c57d8a9d15ea2b9c4958c731a56022c20f84db1aea2d442118e2d148e320c5318ac3176d2d3e61c8bf918ba30bc4ec8a6116ee2f4c6028ecb1bf2272c5e78a8907162f8c0948c93188a28545098de9038631ec5a78a8b18722f3c544838b17c62fe46178791142a284c5a481ef186e37ac3258fbb178a2f1a5a7cb4f1f9e2d445458cb9179e2a245fc8c2f03e6298415e87431aea37b43be8cac9f9f2f7c7e78b831bd6002c44d8c8f123e1ce47bc8a589f9f35d47bb8a59162233740058c8f1846373469184db1f9d2d3e61c89cb163a2fe45098f0d04f629345b9848d1c22002c4848c3d0c1a323c68e8be508c62f7c6918d01162a) (q (ReplayFast.packedGroup 6 0x33cc0d38c0e9e1330ec78b8f8715922ffa7f9c8c503e62aac4e78c4f1a622f5c4ec8f371e86298416a8ff317a63e0c6f78f091aea149456481c319e6316c0d380e719723e8473d8ff912fa260413183f903e6277c79b85cb198a399c7bb8fc51df21b745b4c85716d13dde5a88743195a18a46f64ff393b229845bb8e6b1bf230146ba8ff3159233cc0d380e71cf53d2e16a86d1139e28145008e491c6e19546e08d2b17363d2a739ce73038614941138bb697232b9c06189cf13be3cdc5028a010da20b547248e37172219546e08b5103ae0bc46958b9b1ff23be452688570fb6313410a8ea303fa20047338a5a9f2f069c3ac8c489cef3cdc4af8f851e0a27644ef89bd0b960e2c5f18e769f33054c49e8c4a95573cdc55586871ff12aae3708f3712be3e145558f05189e34c45eb89d913be29845bb8f991e6e257c7c28aab1e0a272c4cc8c4f1a622f5c66989d913be3d0c53088c50d7e1e447cb879107f223140948f3712be3e145558f051396313c6988bd719a6277c2e5838b17c62b9c7bb8f3712be3e145558f0518ba3fbc7658c3a9eef2fe461d8e891fbe29ac7bb891f0a4a24440e18e4918b6034c65c8ef913763a4442b8ff89f2f3e5c7fb8c3b17a629ac7c18def1aea2b2470c8cf31cb2069c073815910562a0c7d08e7d082e2c3c4bf895912b6260c5ac8bf31e5e31345ec808b16fd3e6624a8c2f1cc63a145fc8bd3187637e46028f991876272c4ef8f3715ce3a241678de114d6309415e80e718f13e667fb8d75059e1c6c6f08dd714d63e6456489df1e6e26ec65c8c5b038614944e58c4517922d447e28c251df22bec54e89ed050e1d5c63c8a5b18120a7469284bb176d30965c8827b034e2daa5bfcef316fe348a535cc4f142a284c0f78c4d1ff2192c7dd8e9c9d1327644af8f3714c22ddc6228bc91e4a301465c8f830f7e316c70c81a701ce1d640e18abb157e2b1c73d8525176e296415e82270e723a246128a6a955726644ec8c4f1a6229845bb893d02a62aac7318e8517a630145218653034e1d644d34aab95a6196c4628c1d10561be45554dad9f06301273bce7713763d746d64ff98b960e2c5f18c9317fa3a345464ebf82ce3afa7fbca6116ee37e46028c811ae93fd665c89bb12fe25644ad89831d222d9c26081e89eef231461a89cb13b229845bb8c4517922f4c60287bf1c322afc5638bb71eee2962525c9df1e6e29fc4dd8a4a9d8b3be47628bde9cf3317418384df1cf13fce36882d51396277c79b8a611fe235d45648ff31d8a2e446398ef915f62c1454e87f1181229dc6388a310f8e1d5c52d4ff396a23e627f8cae7057a2e427e6c9d914c22ddc53f8f371e562f4c6028df9185e231464087bf1aea38645738acb1f9a2e427f7c9df1e6e29fc4dd8cb918b6070c29289d914c22ddc7958bd3180a37e461788c5188a2f2464087bf1aea386455d8acb157e2b1c5ef8bb714b20af411387391d1230946434fe5958e33ca7f6cc4f188a28545098739151a29645638e1d178a16cc52e4feb843a325a793cc5d0b3214f47934ef78b323bda7bbc22718fd3ce65308df91d76319c79c4c758b223432799cdf31e092f0e6948bc319b93f9e4e68c39179e280c502808b172e348c5148633170e351c5c78f658ef234a27c0cbe31f02316a79bcf3718722fe47ce8c5c9eaf30dc60b4fcf94c221e426e8f531ae93296474882d19492fde5918e4e9ea3344c1944f5399aa3032762caeb10e23e8c68584389a7730e45fc8f9d18b933ae5c58e3a9fc709e45384fcb9bde319a7d1ca0714022bac5938d089e6f2d8479b4fe99fd2317279bcf371f46257c5a58fcb05aa27347f18c3917f231746758bd31d962912675cf371f46257c5a58fcb05aa273461c8ceb16a22f3c5fc8c2f03e629846fc8e8b0b4e2db46918b730c66323c6d1805b089234ec599860d17be0af46568d749e6f30e47d18bf9185e196c79b8c3916963e8c7e58ec51ea63d445e9895f17f230bc4628c5d140a28045fb8c3916963e8c7e58ec51ea63d445e98cb919d62d444af894f129a2f3c544838b17f230bc0f98f4311f628145008fcf148a3f4c11d8c2d1eae24ec49f8f0503d218345ef8743057a37b46bb862919592fde5b98411145230b411d86a11fa62fdc5228b231eca2f7a79bcc5b038614947858f051fc20bfc60b4fcf98722fe47658c5c9ea3257c5fc8c2f0cb62f3c544838b140628145008df91d16319c7828fe1127602347ab8c37185a04342a48f509d8b33ac61c8fcb1f462d2c5e78a8907162fe462e8c2f14c228145008f8f1d8a3b2c7e78c1b17be2c5432482bd19ba30340058c5b1b82070c5cd852516e630d479b8bff97a63a6260dcc3917f23ecc62e4ceb96963f2c67582d5139a30e47d1895f17f2317460d8b4b1f9633ac16a8c391f46257c5fc8c5d185e324c5308bff18b6070c2928c3517a637e47458ecb18f62db45b989a11e6e2dbc6ba84491fcd306e7a784111fc62dcc4d08b6f14ea3a2c5e98c1b148929d62d384491a4634045c3846299d730e47e58fa312be2d2c5fc8c2f0cb62f3c544838b18ba324c6758a7519d630e47e58fa312be252c5a58bcf15120e2c5fc8c5d185e3d0c7a98f4f1eae104449d8b731e0a26846338b6f1bf237bc2248ecb17a634047998a4494eb316c0e185251e1630d47828fe117a624ec5a4808d1d16) (ReplayFast.packedGroup 6 0x266479c8c0b0c96105c5ac830b18f22c5466e890917ca356c15e86491aea3fe45a78ef893033cdc78e8f0502a63d026adcaab162a3cdc4ef89bb1972316c0e18525188a2f246428bc11646293407987c7176e296c376818b00e6356a79cc20b0a6626bc1388e289fdf3cdc5038a01169e3be45ed8b5104263fbc6564b4f92aa254c42b8a950dba36047b881e89e3b3d0c6338f1d1f0933e61fc865b1e6e3d047a18a611f963e14782893d148637bc64d8ba917a6277c4cc8f91137632e462d81c30a4a30d27c8c97d1306082a7e5cf4312963f2c7f04aab95563cdc37089bc95573cdc5558f9113ca2ef467c8f05169e0bfc7fc4fe59e6e2d4c26a8d8315323be267ccb611e6e33e44a88f911ec22f4c6fc89e5189e34c45eb8fe51e8226f453085a7139a3ce479b8f91137a31744c08f371fca3d044de8b6d034e2dca4c0cecb18753ce65fc8c3b181e039c0d3875905aa2db40f98e7b029a348c224805b14ea18cc6898b51057a2ccc6568d74969f3cdc5558f9113ca2ef467c8c4f1a622f5c4de8fe10cb6303a7c8cf37137a33e46278d3117ae2aac7458bd312a23e4267ccc4f1a622f5c79b8aab14c23aec5e98f8719f230ec79b86e1137933e65308aab1d762f4c79d81f31e8623ec6f98f371fca3d045028a0119f22d245a78f3919f23cdc17f8ff89e733c142d389cd1e712d3e5308aab1d762d3c5e94bcb9412282c6954f418b960e2c5f18de917963d0267cca6115563aec5e98f3b03e63d0c47d8df31fca3cdc5028a0119f227947a0898116c23cdc7f28a6115563aec7a188fb19f227947a08bd31e761afc0f989bd140628147b0897f1306039c73e8bf3189a04342a4874f1a4e33f428a8d2b1a0213545a882bd1df23d9c6fa49819e0a169c4e682d51e732e7c6918f391da218ca5f9c7010c962fca67ccb4f17a53f967f28f370dc226f24acc9591ec13f9679b8fe50d0e3fe25a7caab1e6e26f42e5838b17c63a1c7c84acb970a33527f2cf37137a3f946278d31181e2f5a79cc4490b4e348c319805b1a262ccc79b8aab13ca26f47a188fb14c230d429281c318b632e44dd8f3916c2039c53a82bd1cf93ce66fa8b6114ea2d446564e77959238627f2cf37137a3f946278d3117ae39dc4f28f371e722b2c79b8c4f1a622f5c73b8f391f0e2aac4f28bbd0f22098c46289bd13323d0c47d8a61169e3c145358cf913023cdc4f2879114d63f341fc8c350a4a070c62d8cb9137625fc4c189a3134a29e466986bf02522e7439c8ebf17b12e764e689e51e6e280c5028a01173a247c5b5863316de2e3c2248ff916ce31344468d2694f329e46628ff8930337d45648e191cb233cc5b081a701ce2cf45418fa11cf626044be8b6d1e6211240798ea116a2192477c8b691ff13a866808ea103d62d6c5f2841716b2321267ccf371cee27944de879115562ef45a78f0514d63f3466983f9118a26647a188fb14c2169c5b081a701ce1d6473d8cf91bea2b2470c8e5902b22a0c7c88417161e25644ad897d13062d64797820b17b225145bf4fe598762fe47658c5c9fbf10fc74e4cf98b4e334c4628129057a2c6c7ef8cf8969f196c49e8c4a9f9b27947e64f39989e34c45eb8e770cb63cdc4de8aab14c22f4c75d8f3913ca3cdc5e98e6b137632e462d81c30a4a3e3c77c8df90f2223140948c4f1a622f5c5308a0714022d3c2d38b6101ce1d647f28e7b17f219245358fd91b4939de79b89bd1556172c1c58be31d0e3a2c5e98f91834e1d647d04ec18d522a646c14fcd9cd63d7a565c9511ebd3fd62e5838b17c63fd462d4fd993ca31145038a0115d2075c7ec4fe593ca3cdc5e98e6b137632e462d81c30a4a37e46228bc914c231745b98a2b16de3f946798a5915962afc5648bdf176e35d4324872f0e7233546638bdd08713d3e4ac8f5e977b3d0c47d8df31e1625445de4f9994c237e475d8c671fc138b62118e2c95573cdc4de86e1189e34c45eb8f37137a2aac7cc8c0f16923cdc4ef8f41139e27647a18a61140a28040f988c51e9e273c62e8ecb18762d847e64f4f97f230ec3688ced0476342c54e8ae71fee2f4c7c18def1aea2d847a78b511d813e665b08c4f1a622f5c79b89bd181e313c6988bd71e6e26f455589df1e82273c4ec8f4314c207cc3c88f9917f230ec3688f911f0637bc744823b1a162a745738e771aea0b547428f4e9e9709e432580a117e53fbe3be8a5a981f12540d38759181d3a165a88ec09d13277c7a08c4f142a28145008a1319da1d3c7fc8c4d0c963eec74e4f919e6e23144af8f8513b229845bb8bd3180a3fdc7448f909f3323146278d3117ae27644af8f3714fe31747cc8f2b17a63fdc7658e8918753f363688fcc9f33196c79b8f851e0a29845bb8a7f1e562f4c7888c049e83172c1c58be3192637a45458e8d1e812aae5b08f37137a1b8479b89bd1556313c6988bd713be3e6474287c50d0e31347f78ae71e9630ec5258bf89fdf3fbc7f98f4b092a2c1463881a716d53a165558c4f1a622f5c5308e851e6e2984784812915563cdc6228bc9172230ec78b8cd11e8a3e1c55f8ac719723fb452c8c5b1ce53c267f98f089d0b398c7428bd31bf23ddc6178bf918760b543688495139e3fc40738c789eef35d45648f771f2e047a7cccf37137a257c7c28c4f1a623c147cc865b0bf2398c7cb4fef9e6e3c245304f77892a))) (q (q (ReplayFast.packedGroup 6 0x295c5308b7717a63c946024f2f940a28041d38a290e1d2e6e56683cd1c393db65558f6d17053fae5848fea9f13313c6988bd71e6e3fe443c8f891f3d3db65558a0514022b9c5898c77149a28d451b8f6d0e1d2e364e58aab15de2c4464b8c77083e29346918a3517193c9679b895f17a63c9465c8c5b038614944aa89531bf204a40f98aab130229846228b9b14b23cbc5e98df91e6e29847cd8c4513022f4c6fc8b9b14b2272c0058c23191e29244c04f9b9aea3e6c7fc4f2f9f5e3bdc7978f3712be3c9465c8c5b038614945558c4517922c4c64b8c5717713cbe6ba8f2f1efe3cfc5fc4a4993323f947834faf95563ebc6224b9b93962aac4ff8f3714c22c445cd8f3714c2323c6118bbd1aea3e6c7fc4b9b8016337464b8c7719121ce46ba8f9b1ff13cb66568ac3064e3cb453b4f9b90f23e6a651cbd31556313c50a8a1319ba2aec5888b0915062f6441f8fdf196d295e79b8a571d162f4c7c38c3b19a61e444c089c1137e26645c88b61194618ac61e8463179635a2716cc731c5a34aa5c0c0971c393c365018a0516b6192c754808b1a51328e5558c4f142a284c66e8abb16222f646518de717992e466278a15142607bc7fc8ea90c963eec74e49b7964e2f0252bc9811e6e295c5e98f87187626dc5558f491e863cdc7c18def1396257c0f98a61140a280416a86d117223c347df8b811a5635d45a8823b08462e6c5268a49148e384431589091c9236e46788afb153a2bd471a8d1514ed26de79b8bd31f0e26044e589df0f2229ac4db800b191e348c0458c4d1f321afc1fc8ff51ff13e660e18525186926de5558f491396384466e848d083e2bec5268d2304f626da68acd1515862a0a4dbce491221295e4af8f3714c22ddc6fc8c051e4a32e462d81c30a4a295a762cb511302272c4ef8f3707621b747624a579e6e3e0c4aa89531302272c4ef8791155629846228a57001618ac6478c23136e2e1479b8f8312aa254c5308f99170a26044e58c45177a29644ef8f371fc23fe27cccd751f323fe24dbcbf9187626645358d230116136c626864b082e2d647f28d751e5e29645888e0494af04a45558c4516c23eba7f2cf37188a2ef452c83cd1ff13f860948fcb17be335477c88571d463dbe0f48167079a38c27ccc9df1e6e3e6c5a883b10dba2f7c7d18ef8977b1ce464384db1a3d3f2e56786931c39260679b8f1d13023f2c3018f049e3b319c7c28f1d1bf225447b08bd29f9726046278d311f96196c2fc8e6317393f2e79b8fcb13ca27645de8f051f32312c79b8bd312b233e449c81e909f632ba7e5c981189e34c45eb8f371e86298478e8f051f96313c6988bd71ede29845bb865b1fc2196c7884fe1980a312c79b8bd31e9e24cc49c81e909f632ba7b7ce631e763dbc5ce85f89f973a2c7e58bd312763cec5d4865b1e2237ba7b7cbd312be3dba5cec49d06b231225a7cde105253aa62e5838b1d513f2e79b8f1d1e0a3d0c5308e8b17a63cec32d8fcb14863ad25b3c64b1815356e6ad8c789f5f3ebc5e44f4f93be3d3a7eecaab1e923f727aac74f189a3fe43258fbb1b293f6e1d9848718b126065558f3714c228145008b61130227944ec8bbd1e0a3f6c5a48f5502a6052c708800b0c56370467e8b85185a2d4c5b38c3b17f23e1c6178bd31bf23aec49d8d5515322a4477c8d750b2233545b9860d17bd3f6e79b898113ca27645de8f0512c22d846278d3117ae2aac5308a0514023f6c6178f3b17f22f4c61d8ebb129e24ec5a78b9d1fc2052c2fc88dd1c2236346c78d911fca002c62a8dc1185a1d3c62687010c962fcc52b89b7055a388a5a7c98113ca3cdc6278d311fb6398c4dd8cb918b6070c29289d9177a3c145308bd71e762f4c75d893b12f637e46178bf9187612545b08aab188a2f245038a011e822d3c0a585f911ba01647088d871bae18ac4848b85150e3b0477c8fb517b62d4c3d48d8316d62ad454e8aa5155a2a444cf8d091aea330457e8cff197a06ec07b8b331fdd2d9e5a489e51e6e10446b88f65011a31327b2ca03140a15247b24ebf92a23d827aacf3702a63d025cecf3713ca27645de8f0514c23cec5e98ebb127637e424a8a0714022e7446e80591fca3b046eb8ef91f6a2f6c07c8b850caa31cc681881108923d5462c4b9d93b23cec5e98f989fdf301c5db4fb596a219240eb8fb518f13f6e79b898113ca27645de8f050cb63e645e9895919f2312c49c81e909f632ba67cc95b1ec12d3e79b898113ca27645de8f051e8224f4625498193023cdc78e8f0505fe3fe253cc1671c613f7655589cf140a28047ee498193023cdc78e8f0514c22ddc53c8f371e3a3c145b08c4f1a622f5c5308b77169e30bc7318f3b17f22f4c7458c05139e1b4467c865311ba01646d78dd71fb63fbc7fc4a7998762fe47c38c2f17a6196c7888c049ecf18345b94fef927a1b444e78bd31bf2277c5558a611f7e10e47f78d7515ce326e6758b82969f3cdc78e8f051e86298432d8b4f0f22196c79b8f1d1e0a257c4e786d119f2326c5e98f871fb624f46254b4f9fc22ea47888dee9fb72aac79b8fdb1d1133e64af8f371e3a3c147c18bd31edd26064c08f371e3a3c147a0893d15562d846278d3117ae29845bb8cf9092a30bc7318f3b17f22f4c61d8df91d1630144ef895f12aa290c08285f90ca6237402c8ca11b1a36bc6bd8d7f1bae) (ReplayFast.packedGroup 6 0x27944c08c4f1a622f5c79b8c45142a284c65a800b0c56308c6e68b851eda12546178bf9187629ac43b807b1d8232fc77c8cd5158a31e47668fcb14b13db65558a57196a18ac5c2800b1b9a308c5898a6113b22f4c75d894312f626645a489e513023cdc6228a1514261e447c78ef919aa2b147668a5912e20f346ae82a5082d3b3639c8e069e5726747524ec5989e28545098e9d8b663a7252bc981189e34c45eb8f3714ae3b147958e8b17a63e1c79d81290f223b347fc4f2b9d8a260479b8a571e8629845bb8f2b17f23db479b8ff913be3cdc4ab89bb1972316c0e185251f0625544a98a5713023d047628c4f1a623cac5fc8a7117ae3e8c6518f371f06255c0f9885f1efd328e24a8ca31e6e3e0c7a08fe5169e3f8a651cca31ab6002c7168b9d0b293db66f78c051ff22f4c787879102523cdc6698f41139a29847d18e2d00163db45c68f931ae93cae52b89811e6e3d047628a7114c22ddc6178a7f1e5607cc42f8bd3180a3fe47bfc9df1e6e26ec65c8c5b038614944aa895317a637e44e68aab188a2f245308fe31aea21e47bf8f2d195a29645db8bb916661df45888b8d044e296c00589091b8233c47978e031a1d3f8e4ef89cd1e6e2b9c7b6800b0c56323c7248d2316a621c40458ef91d5213742178fe29d8b29c479b8c4f1a622f5c2e5838b17c63b147ee8f371302295c7a08ff90c023aa45a48c4f14c22ddc50a8a130c96378477a8fdd1e6e260452b8f411ff2313c6988fa30c023aa432589df169229c45eb895712a625547c18ddd1376125465c8c5b038614946518d5b0c5629242ca8d8d1b1e31547a54a4986b2105c5b5897916c23cf41d38bf69bc330145e98f0f0f223782762ce871d163e7c5e94de19f763a7277acfdd1e6e260452b8f411ff2313c3008ea90c962d245308b77142a284c77a8ae714ae3cdc4c08f410c023aa46278d311ff22d2453889cd17ae377424a8de10c5639241d3835916d53bd66028bd31e1e1e447dd8de7179937764aa864b0d7e1e447a58fbb18aa377422b4fdd94e22fe47ce8c5c94e3260479b8a571e82313c6988bd71b3e29c479b898114ae3d046cf8a6116ee3f7461d8cd117f23d147c38cb917a6316c60281c30a4a3fe44aa895317a637e46178791025207cc4ef89811e6e3d044e68aab188a2f245308fe51dea35d45888b8d1d8a002c4848f2d195a37046788bb717722ccc3be8f2f044e343c7018a5a94e33a2c5e98f871e7604a43c88ff91d9b334c7458aab1e8629844e089bf1f4638b47668b8916222c4c5ec8b9b1e3d2e260058f371e8227345558a05140231dc64b841f1a8a348c5048b889c5b3cdc7a089cd140a28046478dc119fa348c3ef8f0d1c59380e0478a4c9fcb3cdc7a089cd140a28047b6800b191e37046118cfd1a461f7c7868fe51c5b022c4bc8ea91f371bcc20b4d9f989e28545098b4905aa180461d8ea91ff22fe43258c2f0f223eec5e28a5c94af3cdc52b86871ff13d7e4ef895b1ebd295e52b8d9f1f36367c6278d3117ae295c79d8bd314c237e46178e631e6e38b46cf8c4f1a622f5c52b8f3b17a63a2c5308b77180a313c6988aab16262b9c5ab89811396277c5eb8f3b1cc63cdc6228a1514263fe46f0800b0c5624246478c231b9a2e146b28e4917ca2d4c2988bbd14b2345c1e68f3d1dee335470180511df22d4452d8857081a22045388dd90dd138b66ba8ff917f221e47164f9b94c2313c6988bd71e762f4c6fc8f9b1aea30bc5fc8e631e6e3fe443c8e2c9913325c63b8c88971b2aac5888b8d19b93e6e79b89991ff230bc6278d3117f2398c6f08fa3001633f44c08f371e1a105c5ce85949c5b3e8c7268b9d0e8939366278a1514263274697cde717993e8e6278a15142603f474e4d5b95562d8466e4f259626272c20f821d1d2e347a701ccd517822c8c7014de195562d845c14d9f989e34c45eb8a571e762f4c7458a6116ee30146178bf91cc6125461d8d9f15563d2479b89df137632e462d81c30a4a25544a98bd31bf22fe44c08c4f1a622f5c5308ff9172221dc03d8de11bae32fc7d7862b170a3c9455589811e6e277c4dd8cb918b6070c2928f491f5e24245f2800b1b9a308c647862b03de3aa40508ff91396313c6988bd7188a28545098ae7177a392452c8d170b4a3f2c6ad4f259aea3c944ef8b510dba0ec477c8fa318f13c967b881e9128213047924d9f9b3e2aac5fc8c3b1e9226044e58c4f1a622f5c79b8c4515ce2e0c005862b191e308c67e8e49123e09ec39c8b6b14b23fe44cf8fe51e1a105c2ca887700f636246be8cbf1a5d367e6278d3115562f5c79d8bd31d163d247318f3713be26ec65c8c5b038614945308b77180a25544a98981139612544ff8a131ff2328c66e800b0c560ca461e8c8f1b86367c231891f15c22bbc6088e4c9faf3f5c66c4e4d9396323c6918305011637447268a2b04f638b2651ca6117a637e46ba8aab188a2f245888b1516123bd463c8bb71b560ec44178f2c9a5f38745568aaf13be313c6988bd716a609ec0698b6b1df2215c6974f259526360252bcc4f1a622f5c79b85cb07162f8c52b8f251d0e3a2c5e9849d06b23e825bcc5b316f13c9652b8f371e8629845bb8f251f0637bc6028f3713323e1c669898110be04a45308b611946002c6478c231f36334c4e58bbd17b23cdc7fc83cd1e0d3e6e7c48d749e4b)) (q (ReplayFast.packedGroup 6 0x337274bce8b17a62f5c79d81530cb62ec2648cdef180a35d45e98c91189e34c45eb8f3b0186196c0a98f87127a277c7af8f4f139e1b445738e39184e3a5c77c8ff910ae3e8c64a8ea30cfa24c40f44c91975225344a78965075626f45898bc31ff13b06760893d1e6e1b5461d8bf9185e196c0a98bb09d8337bc6028d7517a63e1c61d84810ce626f45d489df139e2b9c4c08e4910e23be479b82f717a6313c6988bd71e76030c7c38ff91f462902533c00f1d4526063158b6117052f0e5e98c4f1a622f5c79d87910cb6054c4cc8f87127a280c5028fa3192a395420b8b2f03d22d6c5b087d71d521d3c5e14ff198722fe462e8ff1130230e45fc8bcf1d6e3cdc7a18a6116ee27044df8a67130230e40a9893d17f230bc32d8bb094cf37bc6028d7517a6299c61c8bd317f231744e786d115ce39243158b611d962e0c5224a67975234e41d58b8b148a3edc5c14ff19f3a2d2a4c0cc3917f231747a188fb1e0a35dc4c08c391e0a319c75b8f4311f637bc4a58df3139e2b9c5fc8b570da2342c11d8ff118723c146338df917a630d429281c318b62f3c544838b1e8623ec6f7894b1be62b9c75b89cf1e6e1b4471c8c271d2e30344b6896f12aa254c5a4874f18722f3c544838b17c63c146338df917a630d429281c317fa215c62d8c3717f230bc35f80c31e8623ec4e08ea314ce2004646884d0cf93fc67978b730c1a2f7c7f48ff093033e745a54eb79e6e3d0c6278d3114c23adc6cc8bd3130230e475b8d9917a630d429281c3179e2a241c58be3194e2ff24c0cf1d17ae3c1479d859309ae37bc5d48f5f1e9e3fe432d893d044a3c0463e81e89f533d2461e8fa91f7d29ae35f88011aa608b46464d999e6e29845bb8df9180a319c26b8f049d6f3adc7fc8eb71e3a3c1449e8c4f1a6229845bb82251b313ade75b893d18722f3c544838b17c62fe4617865b14c22ddc6538153176230145e98c350a4a2ff40e14f39986e1c0464a4eb798722fe462e8f4311f63c146338d771bf237bc5e9894b186a37cc29281c3183634ec5ef8b4b1fd23adc7658a4496cf2b3c5ef4d8d8b663bea6cccd99127a3cdc4a589550daa2ec432d85f90ca623746178d8d1b5e35ec6bf8bf91f46266420b8b671e7136666028bd31f0e2f5c79d89991f46196c3c8841709363252520c85709ba2202796c6fd155726747224e97940e280406981d717b53d4e7a98bde9e4b2c4c4e587391e4a39b464b8e970016308c5de4f379e6e2aac7fc4a57989e28545098fde95572aac52b8cd31e6e3cb47e68a61148227647a188fb1d7e37d46278d3117ae3cec0948b9b17b22c443c88f871f463664343899914d626045c9800b19fa3c3420b4f2d94c229045e98df91aea36647968c2f17f23e8c24a8a571302169c555814b0d0e29ac7608a6114ae27645e98ebb1b32250c343899914d626045558f370c66065c5c78b8b1e1a2e4c5888c909d83348c4fd8ec116c23842760ca6114ae276475d8a411bf235d45488d991286266453589e51302313c6988bd715563cdc5038a01001618ac61e8cfd170a3c3420b88771d82360c77c8b53115a15ac5ed8c3b16d6121c7bc4a419b3226645358a5719a627645558981189e34c45eb8f370b4e32d45c4800b128a323c67e8d211e1a1ce47fc868719223e1c79d8fcd1f463c1c5ec4c9194c231145e98a591d7625c41e6897b082e21dc03d8cc1197e06ec7184b898b4e32d45be8d229b3329ac52b89e51556260479b8a151e82052c2d389cd172e348c4fa8a290c6624440cb8c8f1ae236645e88b8b171232445888b091482385429d4f899716384261fcaf514f929ae4c08c4f1a622f5c79b8a1514262d245358f410c023aa47fc864b187e3e1c79d87911f76379c5e64c3f969229ac4c08f371e820b543008ea91ff23db46278d3117ae30fc78dc49506b22dac24e8a2b186130fe5358f3713023d043008ea90c963fe45a487911f760b547b6835917a639ac24e8c3e9edb192c6278a15142630ec5fc8c2f0f223eec5e28a5c94d73cdc7fc8a6b1e6e3db47c38981189e34c45eb8f3b0f222e4461d885f1f46295c4cc8b4913b23d0c47d8a61142a284c6f38bcd02f6391455b8f1b1f1237d2726c8791c9929ae79b8f6d1f0e26046278d3117ae3cec3c88b9118763e8c4cc8a5713ca2aac50a8a13196a3cf43158b851bce33545e68ef902f63a925c8cb4917213db652b89d914c22f4c7358df91d76250c7b68d75152229ac4568b9d1aad29ae5308a5713b22f4c75d8df91eda35d454889e51e6e39ac4dd8cb918b6070c292894316922aac4c08c4f1a622f5c6228a071402052c2d38f2d092a30bc5fc8c3b14d621dc03d8ec11b06375c65f8ef916a615ac5cd8b6b14b2121c5888faf19ea0ca45ed8b510f8232b45998d129e5b295c555814b14c227645e98ebb152225344a789e51e6e39ac4dd8cb918b6070c2928943188a2f2450a8a071402284c0f981291f1e35545cd8ef916a629645888b93001618ac4848c231b9a2e146788bdb16a232b47968b33176e089c7798d0f024e2b127b6cbd31eda39ac5a489811e6e2a643008ea90c9633245ce8594999339ac24e83591f7630fa54cca6114ae27645e98ebb1eda22b44a189e5189e34c45eb8aab1e6e32d43158b851e7a335477c8cfb153233243224f6d95562c4c5308a5713b22f4c75d89431692) (ReplayFast.packedGroup 6 0x237454f8e1b1c3a06ec6d88989131a25dc5588d80995732ac62d8f01197134be6cb8c5f1a5d3a8e06b80791d693cce6f788751751396631f8e5893af275c6824f018b960e2c5f18bc31376279c4f489231b323c045f485249b3336644938bac978739845e98c3517d21492780cb771e0225444a58c3513762f4c4f28c049e033c044dd8957186a24c65e98e689e03277c5ea8eba99633fc476989e313c232c27f8c9dd13b632c66cc89229e8715643488ca11e852fd632d88c517e93ce65a4874f1e7139a67348b7697e702345f94e1f8da231ac5758cea9ea33d446354d8b9212325a7e2c939020a135c6884d2595860c9c6924f8d9d7a36ac3298f8c9983312c1ae8a769c572b8c7044d79985e2fe248ec78b1afe26bc713493f8b2624fc54f8a9112f62b3448e8c57024a36ac6bc8d831b02194c4178d111e8629dc37c878b1c56330248ecacd0b2624fc48e8a9112963f14688868f1c361fd46d58d8b105e387a715c9911c553f16548894b0bf201646c58dd71c3d3af65668ebc9dbf2b0c1938ede99bf2d4436e8fc519bd2f2e2f68c789a5f298c53e809d1c69387e53b8d2510c6387a79acac3097634927dec9cf15d621c47244fc182523872655cc2b19562ebc5ba8a6b1b32248a719ce331a3d324e4e682d5123d38ce6478b130016325a7a1c93b1a22312c37c8751152e2a7c4bd8d7f1b063d0c66089b11c4d3e564a58c2b1f29392e3a88f1098cb31946664aa39546392a74dce9b1d2d313e5d58e9694d72ddc74d8df69f2b2eac5b24fc3865e353267bcae903ae33da7e3c5911c813d0e1978d809e9f1c047a74e89957e3962787ca9d15d235341978cde9fab340415c8d0294eb169c4e682d51a462e1c2318a751faa31ca74bcdf714d136667568bac99873ab46614ec197563a3a75bcf37140a280475b8ec11b323a5c5e98f0f0f223a247608e9713be2a241c58be31b322f4c78787911d6e3cdc7a18a15140a28045098c350a4a070c62d8de9139e3f1c4ef8a8907162f8c61a8525038637a44e78c5b1e6e281450087ad01ae29145a58fa904763f0a7e3cdef18ce3c14407852f169629147d4823b19da2d243a78bfd186e192c7dd8fc69d133c747a08f871e0a273c407852f187626f47d4823b1d122d246764ec19d6e3cdc7a18a611d823cdc7a18a61138226fc61c8bcf17f23e5461c8bf918ba3adc7a18a6116ee29ac61c8bf918ba313c71989cf18722f3c544838b17c62fe475b8f3714c2281450086d119263d0c47d8c671aee37e47dc8bd299273c1420a8c931f6e3ea411d8ced03a628a4526848d1c2218ac7248ae71aea37e45e98c350a4a070c7e08c5a992730e436889cf179e2a241c58be3192629845228c7b17a6070c6fc8c5b1aea2b9c71b8bfd1b823ef479a4c4f9f3a2d2a535cdef180a35d45e98fb91f3a2d2a7cace8b1e3e34e45e98b8b1f2a30e45fc8f371e8623ec4a58df31e0a105436a8a6a9f2b37bc6338ba91e0a19cc1d58a6a9d83172c78e838b1e0a2f8c7608f411e6e3d0c5308b7713be3e5479b8a611f06105436a8bd3137a37e46ba8b611e82326c61d8bf915ce273c4ef8b830c5639241d3887116e63be44cb8ff918762fe46178c4f142a284c77e8bc514ba1e0c7524f959bde30146ba8bd315ce3c3c7c387911f2a2b9c7a089cf0da238dc6e08ff905fe3a227cacc3b090226f45898f9510e23be47fc8f3705ee3c3c0618f87189e28545098fa309ba22043c18d2e9d833a1c7458f1f17a63b045e98c4f1a622f5c79d8f871ff23cdc20a89bd0daa30ec4b5896d12aa254c3c8865b1e823e8c17f8bb3176207a44ba8b61082e2e0c5ad864b045a002c61e8ea91aa633f4231874f08e22f2c7f88cb09d8337bc5d489671ff2313c6988bd71e761e4432d8f87142a284c17f8c9509363eec6f38bcc9e9f0a6c64a4f85932a2f327f8c37914b53e564e78a051402392471b862b1b8231dc7ca81d29dfb313c50a8a1301fa3bf264dcae7139e1b447a48c9a94d729145a58fb7170538ce79b8c39179e2a241c58be31d6e324c5308a8b1bd2070c2928c3517a637e46338d751e0a105463d8deb1e6e1b545a58c3917f23edc5898cdd12122a1c6dc800b19fa0ca43158ae712da30bc32d8bcf15120e2c7198f3712d625b44b7895512a6196c14d8a6b192a24e40f44e33986e0bfc64a89451c9209ec5268b73091a1de43ed860d19622f9c5ef85a501e61f1c7198cfe9d6f3adc7f88d9917a63a5c4af8f851fe236645e98c391d6e3cdc7a18f4f17a630e479b87ad01ae29147608b4a9e9f37bc6338f05101e14bc5a58ec114893e166698f851ebe3d3c7828ff91e6e24f45e98c4f1a622f5c79d865b02a6325429789bd1f0e203c61d80c302522e6c7d18f0117b207a45888931178600ec0414e979e6e3d0c5308e971e6e3d0c47d894b09ae3cca74bcdef18ce2ea4648c5931e093b065e98bf91f6e1b444e78c350a4a070c5e78a8907162f8c5fe868717a630d429281c318b62f3c544838b19a6313c6988bd71e76030c0948b3517362f645888cdd001618ac6118dc31c922b8c5758e07181a2d64529c6dd14a53fc675b8f371e8629845bb8ff11e3a3c147608ff11e3a3c1475b8f371e8629845bb8c911d6e3fc478e8f05127a313c6988e971e3a3c1479b8415137a29847c189cf0da23d245e98df91aea2c4c5738e490c56))))) (q (q (q (ReplayFast.packedGroup 6 0x369c11d4b3b9d5a2f3c29b8a0f14122cec6168a27178e05ec7534d058c1a341276ac62f1d4d3a966988bcf1956288c5eb8ead0a6e28bc5168b4100d62f1c7538c330c923dac6f24a93962e381a767cf7517f9288e5e78cab14be34c45118bcf19562f5c29b8a2f145a3b3c16a8f6b1bc93b3e4f489e71d9e26545118a931d5a27a44f38c011d4a27a44f380fd177e149461a8bd319d624945d689229d4b3b547524ecf97d2149461a8bd319d624945d689229dab3b546df80ac9dab283c5048b41121a30b2511ca2315263b542928c3513d2279c5e98ceb124a2eb44914ed5932a3ab45f48a55177e300442b8ed494472f3c52f8caa9e9b28bc5168f4c9a0b2dac2ab8b6e9f7b336450f8bc0941b10fc70e4a9398da34c46698bcf1956311c5498de717ae3ab40948a2f145a283450489e913ce27944ef8d6712462b7c31d84c51b321f3c6758bdb17a62d0461a8525177e3ef46198b271a0a2bec5748f1f17362f6441a8e0514462d7a7decea71d59376e31781290b6638745578aad12bb39144ba8d4c955705ec5554a93979e297c6554b3b941e28244e6870e99d72ddc4f289df1e453ab66988a2f145a31645eb4ac3944214ea753c99515ae3a9a7c9cb150bda3372493c6391781330e6708cc292432ddc7ee8bc91bed3c2e7858f049d3731845fc85369f2b27344e58de91f2a30ac74d4a8d96222d245a58c3b1e8a3e1c6688bcf19722f4c5468e8d1d6e3a2c4e5868715161bcc626808b1a462e5c3198197171628a463b8da29d1b33445468f1d16222d240a58c970016323c17f8f050b4e348c4e686871e812fee5888e490c5631da5e6ccbb188e32ac5098bcc9a6332ec6988cab17f6311a760c9e518da277c7574ce391f631b66698c6c997732ec65c8c5b19c63a347604925924a24844938dfc9e6b3a4c5f18ce119863cd47c98f351d262f8c5b28bc91fba2f8c6708cc315862d946708ead19d62cec4af89cf13b6277c4ff8be317d214945e48939152625745d28c351bb630ac52c8c5b17fa2bbc588832f181a2bac4388fbd1a1638e43158ecf18ee33745838a331a8d33ae6708ead16ca2f244af89cf17c62fa42928939152625745d28bb71bb630ac62d8bfd065e3034575887119d52b0e5618be317d214945b28bc9186a362c52c4f939bfa3fc47c98b6517d22f242928fdd16ca2f2461a8d8b14b13d0e5ba8baf19452b0e5618be90a4a2d945e4893915262a7c5d28c3518562f4c5fe8c0514d225ec2c98f4314ee21e436e8cc11b02354454788dd069235646888e270df226c44bb4cc195262b0c2c98f4314ee21e449c8cc111ba24746c14cc192722a4c6604ceb99d63faa79acce119863a4c5f1894b09ae041479a8ce119862a4c7e2893911ba36045f1865b1af2252c6558d8719c23fc26c3ce9b18562ff43178a5e9e6b37f47f881731d363a5c5f48c7b18562f242928bfd186a29646c586ed11fa3cd41e585591b0e36446c98b711942200423889b91c96389279acf35195a2a9476f85e31942378c2508f109b172c445db8bb9044e362c6db8b991c553e4e5f4852509f63e4c53485931522322c6928dd700b13e4e6028c3517a53a4e5f18e9317c63e4c5bb8c0717c62ddc4b98b7717c632ac6898df717d2316c5fe8bc90a4a3bfc7298ab892e725cc535894b1d062d8c3fa81251b56194c4178be90a4a30d45e98ebb13ba276c4918c2b17fa254c4948eff0562059c0b98d9318ce32a426b8f1109423dc25b1c9531d7a336c5b14c079fba2f246fb4e939ae62fa42928eff1d2635d46708ead1296397a749cc05186a2f4a641c5b314bd394e5498acd12962ea44e78e5302521fd40928dab1af2361c417853719062d4436e8879181a379457588711c723924613862b1d263fac5e38bb70b6618bc25d883f180e2a6455389751ca1394e4e78a93159a25c470e8c571ca616cc5dc8bb719062c2436e8879181a387c6f84f9399c2330c7c98ef51fe229a45f4852515713bd66708f93159a3bd449c8db11f893bd608284d719c237f47f88ebd02ce05cc74d87f51b5630ac6c98653105e2ff478884a1195937865788a271ba13a0e4a789551d0639a27eecba517d231ea701cebd18ae017466d8c9f15be319c0058df91fd62a0c5e94ab9980a30d45e94973980a2f4c5f48e749ca724840f983cb0ab21a446bc8a5f131626347298a8f12e62ae2603c6ed180d3e4e49f8f8d1bf937c66f88de5171b28445e24e2d95d235b26adc7db1a552a5e4a18a971ca932de6ae81bb196d267e4cf89ad1ca13f8e0da88010105337e4e682d51a453cce3d68f3297970ec45e58cde969f28f46b54e1b95821da470d4d5592822a5c1d58d551a99396655f8e5898cb2e945374bab975635ca67ac3e51d8d341e67a8d069887052c6218b1318c92eae5d58df69fcb26746ae4f7f91da20d46b74ca39b32248a4c4c4c112822de44c44a999532315a538cb9d0fe933266cc8922953336040924b79898225044ce8b7896671efc70cc4151c31344e6158a6a9aab196c4a18d550eee312a7d7cb1318ed290e20a8a429d6b187c5fc4f858ea23e146258f1112763ad2789cf13186d3e1636a86731d6938565608e149fbf3f7c7838de71f093a760b38e9d1c61355e2088bf69c2b20fc65b4f79840e09fc6014f01882a0eac6014ab1801633f469349899b2a353a6d8c6531b56) (q (ReplayFast.packedGroup 6 0x3dbc4a6894b129e30141e68e1d1c622b1c0b389bd19362e22626cbf9189a3ca2636c2e912961cf2794cbd71e522f5c79d8bd3142a28145008b830016370467e8c6d17022f3c7628a1514261a1c4cc8f0d082e01ec65f8e1d19762ab44c481e898db3d044e68b891d1633b478d8a849e53303c4de4e9b9d4a3ca474d4e9d9d4a3a6a65dce9d19753a8e6368ea29fbf3f7c65d4eaf98da3aba542ca85197529d67528a7498c33a94630853712f22fe46178ed714a205ec7708ad901fa391277ccea51df13c7e6368f1e97db3a942e58bed1dd23792731cea514a1297652e8cba9a63398c6984ce399c635da4f5cea513d534d67528d349b433a946d04def98da37ba669ccd317b134de7528d3694633a945184d459d4a35126a3cea51a8d368e7528da29ae33a946b84d399d4a34e26f9cce31be5296e7528a5a9ad33a946b44a099d4a31826facce31be92f5e5eb8d3094173a944dd4a899d4a2a22626cbf91d8a04a470e8ac7137a2e0c0058c8f19763a945fc8ec5025238745578a151426379c5e68aab1e822734691808b1fbe1bcc6264b8194c225344a98e68979f29844a789551cd13bde5e9812914c20f3470e8e31158e26f45c1800b1b823bdc7348ebb12a625544e58129079a38745568e31140a28040b381e9092639547a08f0712f21f7a72ac9411ca93bde5e98a6116ee25344a5894f180a2e240b38c9b83d2273454b8f409edf2f4c5308e691d76254c4aa81291ede32ec50a8129178a284c6ed8a5d079a38745568ac7137a326c7b98f409f3f2b1c70e4fdb9eb21492516c20704fe39a25b3cf2716cd28be6988c6d19c629845178a2d17fe3f347ed8bd317ae3e1c79d81291f3e295c77b8acd179d3f6e6988bff1f9a28bc5308df91aea2b344f28fdb1e4e2e027edcbf914ae30ec5eb81291fb528b64ef8cdd0016370c5704bff99a628bc5308c391af22fe40948fb71e4e2d2c7cf8bd91d3128be6698c4514c228bc6988a61142a284c5ff8d751bf22f4c5eb8f3b0252258c5228ac71f563872517ca5917b237e46ba8dad1489258e6988bd71e7604a44de8f87158e295a5ffca1514262b345ff812914ae387421f8bc5178e26f46d68f8717a52ffe6988d7918722f5c4de8f3b17a636b274cc9e51d313e7e6988bd714c22d9c5fc8a571f3e2b345ff4b6796ce2e027cfcea51872295c5678e7d137632e462d81c30a4a30d24efcd31162a2aec62289df1a622c5455d8bd71e7604a452b8bf91f0e306c5ef49df97a629647358b8117f2295c5eb81290fea125463c860d0aae31225c0cc2f02522e045ef4a5798723f3452b8e1c93cb3cdc530807901ae39a26d6cf3714c221d43d68e689263298479b813b00f2035c52289309f9b334c5308b77188a29645ec8fcd1b5a3a2a756c9bd1e6731b479b8f3314c12f3e78f8ebf1be93cae4868f2a9d4b34c465d8ea5142a2f3c7568a8513ca277c7458bd317ae30e44b18f9e9d5b34c44f28ea5179e2f5c61c8eb71d5a1e445178a2d141628246828d311e9a2f5a682c9bd17222d846828d2b174630ca675cde717993a967528525186a2f4c67589e9124a279c5d689229d83126469e4ea59d4a366476049279846249a6cccd31179e32ac5eb8537145e28b46cc8f6b1bc936664f489e71b7e3662596c93905fe312a6cccbbf1a62088c4848d99165a2f4c52f8bd71d5a196c17f8f4d148a2c446358a23141e24f46254a0f96b62fa45078a0b14aa107c3258c1f0e9e3392511cbcf1956288c17f8ead0f22196c20b8975189534165178a2d1a0936666368b2d17a6297c4f489e713ca277c4918d671b3218ac75c8a4516c23ec2596c9e919d624944f38bad12452e8e5d18f9294bf334c4f48a5f17b233ac49289e7175a248a52fcd3117ae28bc5168a5f165a31b44f389e9124636646758bd3186a14945e78d670caa3a947608cab1d5a04a432d8537141628244f289df177e320c7c28e1d1bca2b1c52285ed1a05297e6198a5f1955360610e8e12932326344c8892c965b34c45eb8a2f145a2cb46198d811b1631b47528cab1d5a196c5e7853713ca277c5668d5117a630d42928a8f1e3e0af46f28bbf1f0a3b02547c9e913ce24945d689229aa327a44f38ceb124a2eb44914d8b99a62f644f48ceb124a279c5d689229b0336046c58ead025238726c5ccd313d2279c5ec8ceb124a2eb44914d8199a636045e78cab19062efc2928c3517a6362a6c0cbd91b153b0676089e913ce330672d89229b1727a4675892513ce2eb44914b2d99a632ac4f489e7124636646758bd914bf2b3c7568129179e38741548a5e9c5b2cb4716492d953e04a470e8e31155e2aa40dd8e45125a3572610c129159e3872752c9e91d4a2f4c675892513ce2eb44914ea5979e32ac61a85251d4a288c5df4ea59a622f3c6558c350a4a3a9452a899917d22f5c75687910a6e28bc5168a0f141628245b08f6b1bca30846988cab179e14dc5168a2f17ae3dac6f28b61141628244f489e7169234ac56f85149843105c5ad864b183e07bc0458d2b18423392511c0fd14bd3a965e78cab14be30d42928be91d4a288c6008ead177e2c1e56e89950f062cee07e8e449d4b34c45e78cab17ae14dc5178a2d05aa3dac6f24a239a622f3c6558c350a4a288c5eb8537145e28b44f489e71d4a2cec6988bd7145e28b47b54b3b9bca19246198bbf1676) (ReplayFast.packedGroup 6 0x2a241c58b3f0782334c6c68f9f148a052c5898c970c562e145208fcb1ea532ee79b89651caa32ea7aacc391af23b8c4b18eb715120e2c50a8a1302962c4c64b800b1212370c5438cb319ee30347958bc5178d3b8e53089631d6e2764544838b17c63cdc6228a03140a3b8c4b18f551f56258c7aa8c391af204a470a8a611d6e2764544838b17c628545098f6117a630d4541852505f2070c5fe8f9f1c3a38c45e28a4515762b3459b8167178e325c6ed800b1212370c6788cb3197637d43978c3f18853b8e52c8cd31f9a37e475d8b3f1872319c61a8967169635e45fc8f050a4a196c1d581c3148a316c6f48fb71fa605445fe8f391e9e3b8c61b4cbb929a253c0f44f619e6e298475d896512ce30e46bc8129142a284c7188167178a2e045e389911a993d5675b89d91e6e298478e8ff91e0a3d541e68ff89eab3d544ec8f3714c233446bc8f610cb604a45e98e311d761a3c4b382ff19293d567aa8bd71e3a270450a8a131e7633e44ac81291976379c64f8ddb17993d565e98ebb1eca0eac4de4f659e3a3c147a08eb713b23cdc5308df91cd63aec59f89670b2630ec6ba8f6516921d3c7548f4f0bf2194c6d78ea51ea93d9665a8b8b0fe2002c67e8dc1187a3d045028a01185a10446a383b308923d947ea8ea916a20bc414d8f4f14b601640fe8dd9010526ee4848cf1150e26ea59fceb713b23cdc5308df91d76319c59f49bb8e5e26ea517ceb713b23cdc5308df519c62cfe3398f04937733fc57a89bb14f9258e4b18b3f18722fe462e8d790f2228bc5a48a89071628545098c4d16622cfc50a8a13132a2f145e34b31882e332c3258f9d16de2f145a58a65178e07bc4d68c37182e2aac5454963967e30e45fc8c5d145e0b547ce8b4a967f2cfc5178b4914c23f344de896315762ab45668b311af23ad47a28cb918b6070c2928c3517a637e46ba8c6d05aa18047548ff9189a04a47188791142a284c3258167082e3eec5e28b8112ea29745b08d4d1e7a3374197862b15963be2636cfcd12c62b345178b3f166235e45a48f4113323f346268f0696632cc479b8c6d16923f7a636cc6d1e362f5a636cc3b18da11346d78b9092c73fe47e689631f822f4a4b1cfcd145e0f344b18e6b14ae1fd465f807b17222e745ff4d5d9c3a04a478d49639af204a470e4b3f945e2cfc622896314b235747358ff9079a3e5c7cf4963945a2d244b18b4b186a07bc2928fc903852cfe5e98cd31aba2b1c7e04dad94c237e46d68d749f833fe47c38bd71d8a3f0479d4bff942a284c61d8d79025238742d98bfe945f28bc59f8e6b1f2e31345178a311f9a2b1c70e4f979f2e1fd25ffcbc514b9258e7358a0b1972316c0e1852518692cfe5178a311f9a2cfc4b18bd2975337bc5d44a31945e30e45fc8ecb18b9357661c8bf91d9631727d5ca1514263eaa49bc937126635726d4c9c1137e065c48f8d211396169c69c4a2f945e31146d48a5919a63f345228ef7032e323c5c58a3117fe277c66e4a3197162c4c5c98b831f5e3a2c51889cb15ce28dc71b4ef7923e34844e58ef69b532cc479b8c4d1b522cc479b8d7917f204a470e8e3115522b3468c8d79025238745668aaf17f22cc479b8c5d16ce2aac7ce8c6d1b66357a68cc1bb18ba2d9c68c8f9d18d936a661c8ff9137a36a45eb8a6109263f7c79d8b6117a637e479489e51ae936a66d481291fbe38747188b9b0d0e2aa463681bb1a3136a65eb8a2f1e762d845e989df19ba002c647891f1a42272c77bc5a71d153ca661c8f289fbf28545098fde9a3325c479b81d1022236546ed89951aba259c68c4b679af204a470e8acd14c229ac5fc8a8907162f8c7fc8bfd0386149463d8c3516ce2f4c6fc8ef71ae93136544838b17c6311450a8a13189a285450983cd01fa3bec7e64c4d9ff22ff40e18525186a3eac52c4a2f96c228bc544838b17c631146268a5919a63f346fc8c391af22fe461a80c30a4a070c62d8bfd197236a47e78c3917f2329462e4fcf97be2c6c5168a45170618ac4848329170a2f947e78cd5181a2e241e0885714ce345c10a8b8116b211c46f68051190a2f043e38da297132a241c58be317fa316c61c8d7914c22ddc6f489cd1fce2e247c08c371bba30126d4ca8907162f8c5178c45189a29647e68c39186a14940e18bfd17f235e46698a1514262d2c6d48c4d1f1536a65ef8da9178a2f1c56b8aab1f7237a47458b6d1ecd368e5918da29a2f0f045204a2d9e6e28b45304da9942a284c6d44bdd857a2c6c5748cd508722e145ee865519fe340463989f101a63a2a7c5cfcd169628bc15e8a8907162f8c6228a59187230d429281c317fa316c6bc8b61142a284c5e28bc7160e303466a8f8b0f9e373468b4f8b96363e2c66a4c4d96c228bc6268ef798722a241c58be31dee2ff40e18525186a2854509895d178a2f1a4aecd79087e2f4c0948e1d1c622abc5568167170226444ae4a7589822e026c6ca151426363277bcc3917f231746bc8129142a284c7e58bdf178a2f1c2d98ddb1f3e38747188aaf02ce2aac5c08bd3148a2e0c5c58ef715120e2c5f18c350a4a070c6f489c1137e0af47dc8a751a713bde7ce8b4a97032f3c5c081e893772cdc7184c4d945e3fe45b08c4d1d4a3fe46178a7f137632e462d81c30a4a30d477b8ea514fe26ec65c8c5b0386149461a8bd3185e04a47fc8a6116ee))) (q (q (ReplayFast.packedGroup 6 0x2fe467c8fb71f622e2c3f8890917ca36f40058dcb19fa323c3158b1113fe24d44cc8c111af21e4460d8ca717be070c2928c3517a62fc45ac8fdb182224d467c89ff1dc62c445fc8fb71f62002c31589091b7a2f9460d8bdf17e22d6467e8c8f133231746bc879115120e2c7af8a8907162d243e286871d3e3d5a7afcf5f082e332c60b8b5b0c962dbc61b81ef168d3f6e7ed8d1b082e2ac43258fd697e3308c7718aef1426381477985531ad634745158b2319322fc45e04d1b9aca2e147718aef1d6e324468d89d9021a152415e8cd519ae340c3048b4f1c012ac674f8eb7192204345584cf997f231745308a6b1d9633e249acb611dc624d44e5899918223b8c6bc879117f2308c5728cb903de2d2405e8fd70c96105c5ac830b1c0e2c645ef4cb99822272c5728cfd191e25144cc8ee317f229845358d790f220fe46688f37197230444e58ae5191e3b8c5fc8c5d14c229ac60d8bdf188a2dbc1c289a108c63d547e985a71a421ce46538f61038627ba4d0cbf918ba323c6228b6f13422dcc59189fb1dc629845358ae51b9e3d8c5918a6114d60af40188ca71c82070c7e98f6113dd3d8e6398f63194e001c6ea81c31fa636a47b08c7b0e7237fa7b1cee3163226646bc879115120e2c5f1803117822d6420b87c50d0e2ff460b81c3186e14940868c351ec5373e5728ee31632373c67e8dc5191e27cc5308a6b140628545028d01057a1d0c65381c30a4a30d45e98dad1dee3a2c63d87f302963ec46938f511212382c6dc853b044e385a65ccf8714163c345e98cb91dee3aec62d873912d2070c60b8dad0d0e33ec63d84171df22c447d8830b16b224245ef8be50c9226da49ac00b1f6224d2558c2bd1a0124d65fc8c5d14c229ac7658cf9937a31ec65381c29fb72a241c58be302a61a1c7ed8f0a9faf2a241c58ea9186e3d7c60b49cb93b2272c75b49ef98f637fe5e98dac994f2a241c58be3194d31167718b19145631147718a6114d62a241c58be3187a3b747aa89d91bfe169c69087391ec22f4c6d68c7b194e070a622c04708c6001c62289ef1c0219245938fd6988b3b8c58c8a61138226fc6958c7308920af475b89cb1d16368478f8bd306523ccc76e8a44994f329c5fe4f619ec229127aac9c1137e3adc4e589ea9f573b8c58c8a8907162f8c5fe81c318ee31ea7accf5918f52d1e5018a05168d3d7e4cc8bf918ba35e43c88fa719963d7c5b789ad14c93d7e50a8a1315563bea7d3ca1514263e9a5a3c7db168d34ee69d8b4a979f2f3c5e98a611ebe30e47d58bf91d9631727d5ca8907162f3c5e98a611ebe30e461a85250386316c7d58c371eaa253c62289d91be633e47828bf91dc6280c5028a45162224d43018b4b0a92052c0868fb71562383249ac94f188a27646f98cf91e0a2f3c5e98bd71e76196c49a893319293eae4a78c4513b237cc67c8f05011a3eaa7f2caa11fc93eae5e78bd3129e31144ec8df319f23c145eb8f3b0cb624d44998c949eab2f3c5e98bd719f2253c62289d9169237cc7828f3b0cb624d44998c9499f329845e78bd31ebe2a241c58be3186a14940e18bfd194e2f3c5e98a611ebe30d429281c318b62a241c58be31bd23f9c61b864b19f13116544838b17c62f3c5e98a611ebe30d429281c31d6e2ff46538bcf17a629847af8c350a4a070c62d8a8907162f8c6f48fe7186e192c5fe8cf994c22f3c5e98f5f17ae3cec3c88a1514261bcc7dd8efa9fcf18047f34f5f92aa253c7af8cf917513d7673e8c3514163d724b1cef91bce3cac5e64ee39dc63fe44b18c4516962cfc5e98a8907162f8c7718c350a4a2ff40e14c439d6e276479b89c118862e82622cc451dc629844b18a6b15120e2c5f18bfd182e070c2928c3517a630fc6488f5518f531167718a8907162f8c5fe8ff90386149461a8c451f562962621c079101e310a7e0ceb713b23cdc4e08ba10902081c621cdf31cb53b8e77189631d6e27645308c431e3a3c1449e82251f822f4c75d8fcd1af2196c63e8cba9f9b3cdc4b18eb713b229847e08bd31d7625946218fcd1e3a3c14771893d16f23b8c6218fcd12c63c747828eb713b229847e08bd31d763b145868495167e30ec7358a0b1972316c0e18525187e26f46488225127a26ec65f805918f926ee5eb8ec5162631145e48fcb1c3631e45db8bb9196a0af44dd4b7997022de42608d951a9d2c36112893d0cb604a45868cba9f83310c7e689631e3a3c147718225127a3adc7e08cf912b22f5c7c38aad1e763b1472a865b025238c40f4892f1929310e6218c351eb630e46bc81290cb63b8c4b18eb713b229847a98c9119a636347528963187235e47a98c9119a636340948c5119c53a96782893d044a325470e8e31159a24bc65d8df4988730e46bc81290cb63b8c4b18eb713b23cdc6228a6117a629646fc8ebb1b1a319c4b38cbb1e0a0894586cc95125e38c2520c4d518e5324675b89d91e6e29846fc8ebb18ce32446ba4f53987235e432d8ee312c63adc4ec8f3714c23d4c5208b4b187235e40948ee312c63adc544838b142a284c6c68e151f3e2a0c52282f9161a325c00589091b862a1c6598cf7181a2f147958bc69ea7334c7a94c3f9d6e276479b8a611bf23aec63383ab1e093d8661c8bf91d9631727a9cdf91d76319c4b38f05044a31f454b8b80948330e46bc80c302522fe477189631d6e) (ReplayFast.packedGroup 6 0x30e47fc8e490da22f5c50a8aeb1df22a7411d8ced13963d247df4ced937a36b45e98f3b160e379c5e64a9d9f0e30e45758ef9153a276475b8ff91f46392416a89cb17ae29845028a0119da3cbc3438857149a26ac69b8bd31bf239ac6ba8a530e8a0bd46c48c491afa33d2685ce371a16370421c8ced1e5e1a1c5268bfb137a36b45e98d371df22f6c07386491eb934de4ec8a611e763e0c0618def14a635d2724c6d11dc6276475b89cb15ce392439c891119253e7639c8f9c9d473cdc5308ea31e3d3e760a589cd0b4e38ca686c9cb1dc621c45758d0b17f610e46868a4c99133b8c58889d91d6e2c746448fb09f0f2fe462e8f871f3a34dc4ec8eb7139624d47718a6114d635e44628a0514022a2c69b89d91d6e272c58e8f87126a3b8c5fc8c5d14c229ac6bc879115de2a241c58be3140a28047d98fe705aa1b4461b8ced0c9608ec3508bbb170e3ea46858d2315f6136c1828e0513fa2d644bc84171d961bcc7ac4fb39a6e276475b89351dc629845358bf915120e2c5f18de90386149461a8bd31f662f7c58c8fe91f4a2fe47d98bdf1fd2298469b893515120e2c5f18de90386149461a8bd313b23adc4e58b1d1f0e3b8c5358d790f22231450a8a13191e308c5de8ff718f63ea46f584631f4e2ac4544838b16921bcc7a84ab195623c4c4ca8efa9563323c7718aef15120e2c5588d23186e0c143258dd112f2105a7d2c74700163ec463d8dad0e723e92545cc5b1516070c16a852519da30d411d8bd317762e1c7d48bbd1fee31ea7cecf9d16953ece5fc8fb318b934de7c3893517f231745308a6b1af2196c544838b17c63cdc69b8eb715ca3e1c5fc8c5d1ed22fe462e8ecb17f224d47c38d371e163adc7718a0514022c440a58fb7192e3f4c31589090476118c0a28a8715c63f5422489f11a8e28a42088c2d1c9e1f045828cfe95c73b8c5888eb70296325c0058dc318460514231862b142a284c5718e171cda382470389fb09b62b145cf84491aae351a70bcee316223adc0a58c97121236e40058dc3184618ac4ff8aef142a284c5718e6d1c12381c26d8553158a37445148d710892385a785ca6114d63cdc63d8a451256070c5e98f0b1d7632444b2896716c2316c544838b17c62ff45fc8c5d1af2196c544838b05fe31f479c8b811f6635345ef832f17ba30327b4cf9d16952b966f481c30a4a30d45e98ebb167e30fc6488967169631ec65a89ff1f6e002c3158b8b15ca1fc47b48dcb19fa323c544838b17c637a40e185251e162a2c6f58d1b1e9e3d427b4cfb317bd3d465588c369fab3b8c588814b192e002c6118a1514263f5415e8ac51c0e38140d484db1ea12e7e7718b11192e24246dc8e179ea23f543a18e169a6f3e1c49a8ee314c22fe4544838b17c63cdc4e089bf1a6e3e1c49a8ee317f231745308a6b1af21e4459c8a8907162f8c5cf8a8b1bd2070c2928c3517a63da45a589971f0e24d4544838b17c62e7c6f481c31ed22d2c5fc8c5d14c229ac7998ee30e722c5c6bc879117f22ce4544838b17c628545098b931f6e002c31589091716308c6e68d65150e1fc46f58ecd19ee2a045628e011ae20af42248d029e673b2c63d49979b5a31ec5888b931f6e18ac5c58d650fe237ac7d38a8116e635c47d9899708922f7c7898d2b1a0219247004d379d1634dc69c8d6917a62e645c58911186a14940e18de9139a2ef478f8ea31e662d2c5228fb71f613c4e5a481ef1e253da65fc8f9d18b93a6674c8a609263298479b89311aea37d46fc82071ed12e7e7c389351fce169c7718bf918ba29845358d790f222a241c58a0514022d847ce8ecb1f662d2c5ef82d5173e337c58c8b970c66065c4bc8ed117163b7463d81c31f56316c7d38c370c963e6a7c3cbf918ba3e1c76589bc9f0f3fe47c38bd3126a3d046688a0b1e3a35e432d8bf91dc63cdc5308cf91dc62c447c38bd31bf224d47a08a61139a3a347718f8717a637e449a8a611e4a35d44f28a9f1e82367c4e68ee3140a28046478dc11d3e33b47548a8d1ed92a7e0058b611f613a3674585a71d1a2e4c0058c8f1846348c66f8bbd0c0235d475489e51ed933e675b8cf91e0a32444ec8e8d0c563aec5c2897b12ca259c63e8b81153e3c3c6a68ee5065e265c77c8c7516e524d65fc8c5d126a29945ef4935926a34ec7fc8687126a34ec5fc8ee31f0e2f4c6de8ff91bf2266462e8d790f22334479b8a611836257c734896d12d629745fc8ecb18b929764de8f2514ba35d400589e51eea33f477e8f6d1702105c6658ea916b608b45b7808b19ae354c3848a5a98373b8c58c89351a763e1c5e98c1117f231746bc8f3714c23a2c75d896712d23b2c4de8b930c562e1467d8ff894b711c452d4a5d9dc63c9c7d84cfb87f226641d78df91a76298450a8a1319f605ec77c8cd51aea27945e28a5c9b7b24d469d8f8717a63c744cc8c1117f231746bc83f91e6e298475b8cf91e0a32444ec862b127a054c75d8b8512d20ebc5328bdf19aa3be442b8ff894cb1834532855716dd33e67c38bd31d6e30fc6488cb5137924d649a8c111dc62fe467c89ff16223edc7d8800b0c5624246de8be518363fe47eb8b5911362fc45ef4fd798363fe43438ee317f233e47db8fb1001633f44ff89351332304462e8d790f222bbc509841719962d6c3258b6f1fae28ac3ed8d1d19ae0c146e84c1b9dc6)) (q (ReplayFast.packedGroup 6 0x3f474b4ca393ba276c6d34f9f9f0e278c4f08da69e833d047cf4b8d9d562e32777ceef19553aae6558a7f1ddd3a5e6558c2f1cfa37d45e34e3b985e34c474e4f89939e1b447c48e3a96cb29646fb8b7716ca3fc474b4e5f9bf235d46b98e5f19463aaa502ca6d140735d47f84a61929a254c5344beb9f0e2fac4f189e115bd2fae7c38cd31da62c2c74e8beb0a493cde7c38be89e3b3c8c6614c3b978a29fc5044b5793c2276c5eacbd51e45281e7c38c2b14d63d0a4d5c9ab18b22f5a5b2ca5916ca37dc4f189e116ee3322534ce691fe229a46028c3993c627846644c039cd2328c7f88c029e8304a46078bd69bcf328c7f88eb299632c6c58c8d7314b237da492c9531249275e1088b2316360af47de4e7d985e28445fc4ec99f0e30bc6988e9d07162f8c7418ce09947278c4f08ca2924b39a44924eef9bea3bbc5fc4c49945630c45eb49b39366312274dce9b1e33268c4d28f18988f311c7648bdf1cfa3a72731ccab14222f1c7318a7f1be92bee6428bc108622bec4eb4ba992a2255c5d44ec793463b1a796cad702f63cb2766cb171d99327e66d8c9e92b7256c6584aa393aa2a8a4a4c9c912912d164e48b4497f3311c5fc8de69beb2fe429b4e2d95e238b2610c2a91841397e72f8df5124937f66708dfc9fe333847f84f239e462dda53ec9d313aa29f25c6ca09171a398a608ca090a6e2dcc5fc4b0b96ca3a5c61a8a5896cb252c61a8a5916c9311e6238cab9f0e32aa6f7c5531c0937d66ba894d12a637d44ec8dee9de72c2c7794b4d87ca2d327c3cf8718223d027c3cf411f0e30e45038b5718763c745eb8f3714c2280c5028ea91a523e1c61c8f1d17ae192c4e08f05187e2f4c79d865b0f223e8c7fc4ea99d521d3c5ca8eb71e0a30fc086854917a6349c75f815119fa30f428a8ee3137a14bc6fa8b6101ce340415e8f5c9f47192c7c38fa31e9e25d420b4c3f9f0e30e461f89bd145e3d947fc49c19a523d047c38b571876281c61c8bd705aa27044bc89bf17a63a2c2d38cdf1ff2065c7d18b8b1dc6105c4de8791181d3b8e7718b110296325a4dfcf8718722f5c79d8791082e3e8c7fc49c1939a27044df8a0514021f7c5cb823b0b4e27aa694cf87187234a47568b491e823e1c5ab8c3b140e30e478e8b951e0a0bfc7fc4d299d521bcc7fc4b959dc629845018a051402022c4e68e9f0c6624440098197171e2e545cc8b8b1a52349c61687b7021a06cc6438f1e9d5b3e1c61c86871ff13c7e78f8fb11d593d067c38c391e8228543438ff8942b3e1c61c8f4113322d5c61d8a071e3a2f5c53089c1142a2e8462182a50c960e147548de7179a2a8475d8bcf1e6e25ec4b3896912ee0b0c1c08fc09d773aec5e98f3b1f22251449e8e5b03de251c7864f9187f23e447f28ad51f41310e7c38c391e8226645038f3714c228546218bd31d76259c4b48de7179a3fe47dd817b18c621da517cc391f463fe2621cf8718723d044cc8bd71e761e4420b8fa31ff13f06605820a96af3e1c61c8b571f8226f46218a2f1d6e32d43158b8517ae2cfc5e98f3b142a3cf46f38cd5179a3be45838ff896af3b8c5ab8a071f0e30e474c8a071f0e30e45eb8f3b0f222a147518f8718722a147718a07138226fc5b086e1137a3ec47ce8e4c9d473a8c4988ff91dc62c444e68c39142a124c2d38b930016323c69186011d52192c7dd8cea9d332f4c7458e99145a2c5c39c89bd13023d042d3814b1726153c719800b0c5624245c589fb184633f46e58dcd150e36a47668c870f6e3fe46b28b851f0e30e47a08f37140e298475d896912ce3a2c5eb8a15142630a45628cd719aa33ec4f888a518a6331c6348c590bae393a4c0cf9d1dc539365c58d38950b3e1c61c8a851f0e30e47a08bd71e763b8c50a8e4d0e7226045c28a9312c539365eb8f3b140e3e1c61c8a611d463afc6fa8e4d1f463fe2726cc391e82030c7268ff8950b1b844de49639e7a33544b14a939dc62d645498c2300162d847d84a079f0e30e45eb8ee313b23adc5038f41150a272c6cb8bd31e76030c37089bd1e4a3e0c7268ff893972a147c38c39140e3d044cc89d91d6e257c5eb8a6116ee3cdc61d89cb16922e440f787910b2a21dc03d8ea91ff23cec6c78d7b1afe192c5e98c0512da25bc64688011b2a2e040bd89411cae0ebc56c8add1c51272e7c38a851872281c7a0899913b23adc4e58ff90d0e374c3c884170c963c344a38ea89ba73e1c61c8a071e82276475b8ee31876374c7fc86870e722a144cc89cb17ae298424a8d311e76282c5e98df91b5a35d44de8bcb1e923ea47d8815100163c3464784171d3e01ec7548dd91fc629d44404d9793b23adc7718e99145a3c944de4dd3950a3e1c61c8a071e82266477189d91d6e272c5eb8a151426247c6d486331222004c6098b8b1ba6365c5c78a8719123c344de8ff90d0e105c3c88f3b17a636b45498c7f1d022b12542cf8718723e8c7fc4a079f0e30e450a8a07150a2f5c5fd8f871872343477c8c39142a3fe45838de717992fee24a8f3b17a63a645168ae7137a2fec1d3835916d53e0e4ec8a611d3235d45e98f831bdd2fee7718b1113962c7457789c11c7638e45fd8b8b149a3ec464b8a33043a3f42686ca151f0e281c5428c391a1a1b844de4a0793b23adc4e58f8718722f5c7718a07140a280436882d51c923fe47d18d0b1f0e) (ReplayFast.packedGroup 6 0x2c6118ed917f127065b289c1139a0b54708800b191e370c570891e9d273e1c5eb8ccd092a2dac71d838b17c62fa42928c351d262f5c6668c59076612345c18e3b07162f8c6948de9167227044e682d51c22002c6478dc315c2247a749cb651b42183463c4ccd999a32ac6178c491bea2f5c24a8b1518f23a4c7c38afd15f238ec1c58be31a5237a45c18be90a4a30d469a8b651382273451489ff05aa121c2088e3f191e37441828d229d2720b46f24ccd9f0e32ac6178e3b07162f8c5f48525186a2c745c18fa3199a34d45b28e930fea34a46f48a29189237d45eb8d31092a25843158b61173a155c6f28d5718f125865b08cdc9d272b3470e4c3195e230c24e0cf87163a3e8c7828e3b07162f8c6948de917d2149461a8bd314c237e46338ec913823a4c4b08a69127e3e3464f4d35985e34d45fc8b1118923b645eb84951b42155c63c4d359f0e2c445778e3b07162f8c6948de914522c745c18fa313fe3c145f48525186a2f4c698863b18463bc40058f231e6a27346b589c7093234d470989d113aa28cc69f4ccd9c760e2c5f18d291d522ff24e9cbd70b3214f462c4da1985e27de41a8bf8986318ac5da8a8793a227546b64b83970632ac7c38c2f196a2c4c4ff8b1d1a52316c71d838b17c637d45eb8495001618ac48483291846370c5438c31138627dc7ca8da1138227444e989d51ada333455e8bfd196639f45fc8bc71db22d647bf8c79132a0bfc3068b6b18922cac6658c0d10ee1e0c7284c319f0e2424543800b1b8618ac65a8f3b17922c4c4ff8e3b07162f8c6948de917d2149461a8c3113a2274c4ea8ccd19fe359456b8f871aca34a471d838b17c630c44e88909150e2c4c4e98cff13aa002c6e38c230c5630bc4ff8de917ae12545778d6d174e308c4ff8a18974f2fe476c8f7f18f22e9c51d8a290c1a2daa56bcb6519662b5c5788a271ada286c51d4ad7995638ec1c58be317fa2d440058dc7162637a462d8c2f1bea2f5c6988495178e16cc56b8b211f0e32ac71d838b17c62ff46178df5178e16cc5fc800b1b8e323c31589ff1bd22fa42928bd713ea27e46b68ba71aba37246e082d101162d126aecd2315860b545db8de515823572590ca3b16822c8408d8c791f962b3c3fa81251bbe39443fb899b136629ea5c1cb6117052d165a28c2c974f07e45904a3b9b9237040e986410ae62d126b2cf87162624245438c3113a2274c67f89d50c5635940058c2313fe2c7471d838b17c634a46f48be90a4a30d451d8f87195634a471d838b17c630c44e88909150e2c4c4e98ccd19fe2ff44ea8cf10016370c6178cb51e762f2458e8de918b62fa42928df5167232cc5d3862b1aca002c6478b1313fe2bc46f08e2d1ada0c145948d23057238825d3cbc70b662e9c2d98ad7195626540928e3b071630bc6fa8bd7092a39443c18c0d0b2213545b583591bc92e9e62b8e3117722edc59b8a7c94772d945778d6d14760e6c71082bd174e28666f08a191bdd2b5e71d838b17ae125456b8add18f2046c6064c319f0e32ac0058dc50c5630bc65a8f3b17922c4c4ff8e3b07162f8c6948de918b62fa42928c351bea2f5c56f89c7138a37845fc8bc718622c0457a8ae91ad62b0c606897914522edc56e8c59091a05bc29d882716ca3fe470a81251ca21e0c5fe4c319f0e32ac6178df51c760e2c5f18d291bd227fc0058adf138e37845e38bf9138a371465a8f3b1792316c5f48525186a2f5c24a8c31145612340b78b6b0a762b644cd88270c0a2d945db8b0317fa16cc62b81251ca21e0c60684d506b23792581ccab1f0e18ac5518c2f1c760e2c5f18be90a4a32d479d8bc9176e37d46948de913fe002c56f89c71bc22f1c5898bfd1f0e266c56c800b15be27246e0862b1c760e2c5f18d291bd2316c5eb84950b66315c0928e5116821e0c0e98c0d13f235b4593860d18f130c67c38cab185e37d471d838b17c634a46f489ff00162b7c4e38de117f227144e4862b196a3cec5e48b1317d2149461a8bd71a6231646188a291ad62bbc5818af316ca2b0c5db8ac114e23e1c6558c2f1c760e2c5f18be90a4a3cec5e48bb71a5237a45148df5178e2fe44848be518b62f5c24a8591082228dc6068de513b2002c6e38dc11bd22d4462b8bfd164236d42d987830fbe0e1c5a4888093b33ef44168c7894e3393c2438bfd1d5237945388e1c95872424678800b1b8a08743028ac314c532d67c38ef10c5632d258eccab1f0e38ec1c58be317d2149461a8b1d16ca3c147f8892113b23cec5e489dd13b636fc0098edb00161d1c2ae8bd312be29a46948de9139e316c5308df918ce3b245fe8e711f0e27744ed8ce70b7a3b6c0058dbf139e2f5c7d78ae09ce339c47498d751cba347c7298feb1c0630dc5978c9f176e1fd440088fd02e6364a738c9d916262b9c7f58e709f5f2b9c7d78e39074e316258ecf871c760e2c5f18f051fe224844ee89db1db6002c6998d291bd2273c58e8bd715de2c4464b8c770932316451489fc9ff310fc74b4fa39f0e38ec1c58be317d2149461a8bd31bf23ac46ba8c3899473e1c6514f3b9bee3acc5bb8ff09b4f3e1c7cf8e3b07162f8c5f48525186a2f4c6618f1d16ae27746d34c3f89da3162782cc0f17ad27067c38e3b07162f8c5f48525186a2f4c6fc8c6719863c745ab89e31cb6248a694cf8716ea2ebc6898cc89d53)))) (q (q (ReplayFast.packedGroup 6 0x2e646b18d9d171e004c57689af164607c46a2816f1a862d0c3ed8d49011607bc6728949139a3a7a6a4c63910922c6476c863b0c920af457689af03e22c8c6a2816f066e36743a18bbb104e350c5a187db1a922bfc5c78b9915de14542f289c916323b6431d8ef1066e2f445cc882715de212431c800b0b4a3e4c4fa87c116323b6419b8d9d17322eec31d882715de1d0c4248a110c7228ac0b784ed1a86352464c8b4315fe1d3c71e84991a6234f46b389db1bf527d66b889f5163e2c8c4e28c991ace1bd44e88aa2939327246b389db1a56380420f8ce501b21ebc76049af96322bbc64c84ed0dea35c458f8aa295db274457689dd1acd27d631c82cd144235c4707cb231931288637a8a2103e2383c29d89f51c8635c24d6cc0115362a545f18c0107162b74504897d188129ce3c88c2e952b098c6174ec78d7e30ba605c3f9185d36260618c2e949f23146174e47825230ba72bc1f3185d3a5e32d8c2e9fd73b6c0058fea9d53308c005853d19b9396e2cc8edc9f872a6c49c8fc296af2c4c66e4e39939e38e2660ccc319822d5c78e8e5b13ba248a764cc8f15be347e4e189c51a3d31665db8fdd07563a2256dc00b19b93c665158b729e2b30bc3c88f1497af3c645eb4e9b9d362f5a619cc3317ad3cf679e8bd69cf739ec5eb4c7998f22f5a7bec0791ef92dae5918a29082238fa71ac7431c69344e29e8e1299932c246c04a3f93a62c544848be5147d2ebe5228bd31cd138de4388e3696eb2dd45d78d1319913ace58d811b17812dde65489229bef37dc5bb8ff11d653dee10e8f7a98fb24f41128c7c9a5313b41448c84990330bc4628c809f5b2f246178129186a3eb25f0cb0f01e63262782c9e313c22b7a698c9c7138635aa624cc3b17f127264e489c519c938ee71d8b8d1e5a311a660c9e313c2330273aca5914aa39d270ccc35185e04a45e48a591c2a2eda744cc2f118a3a2255fcabf036238625bdcb111dba2dec76c4c2f985e312469888771e0a266471d838b17c62f84665868717fa34a25f0cbe11a5130be6178df517ae12545b5860d18f22b6c6948e3b07162f8c62c8bfc95b70d646f24c59892a2f5c5b58c5915b63c141f28d3110ee04944cc8ec90d0e3aa442b84170c963a5c72b8e47149e234422b8d890b06302c7638483155a2a5449e8e2f14e5316624a8c2f17ae2dac62c8d3110ee049478289991c760e2c6fa8ec916c20d644d689af0c1a379463c89ab16c238ec1c58c2f16b23aa47618a53181e3fe453780071e7630f476e49ab93561a1c20b864b1d2e2fe40bd8e57149e234422b8583181639bc2418941140e369c5a68c5b181a30dc59384d50fb61d3c7de8dd51a5926ae6948e3b07162f8c5fe4a53990a13b45fc4be19c760e2c5f18ea917c134c66988ea914a534c624a8c2f17ae34c42ab8c79136a26ac5b08df5140637947828999124a38ec1c58be317d2149461a8bd31bf2319c7648fa3155a267c343841700f632fc6ec8d6d1b0a36846f8898916bd294e71d838b17c62ff45034c3f801633725afcb5f02ce327a6d0cf050d0e3e8c55d8b231c760e2c5f18be90a4a30d45e98da1187e2f043248a071cbe316c5298c0c9b0b26ac7d18abb1b0935b66078f3a933f38ec1c58be317fa281a6c2c007187a3372698ce3b07162f8c6988bfd140d3b0e3248ec29a6334c46c28f051d523a5c0bd899e940734c424e83591b092d7e7548e30947f2f0451f8b5e94e738ec1c58be317d2149461a8b6514e6280a5a6ca0718b638ec1c58be317d2149461a8bd31e0a2d4415e86491cbe303454a8b4c9b4f3b244928e3b07162f8c5f48525186a2f4c6fc8c67193e2c6c58c8e5f1d7a2d92492ce3b07162f8c5f48525186a2f4c4a68924940738ec1c58be317d2149461a8bd31bf2280a539cda114e630fc31c800718463b346d34c0f981e2f5a539cbd70512084462c4c3f985e2fe415e8bd713ae30fc6424dd59baa1fc26f3cb191db1274e58a8edc9e7738ec1c58be31fba248479d4b2b96561ea47274fa398922f5c24a8fa30aae31e27d1cc490eb238ec1c58be31f46274c7ee89211792379a7d1cfa318923c144cc875914de2c8c71d838b17c62fa42928c3517a637e46338ec91be236845398bc119322d4436f8d6d140e298462d8bfd193e33a43438471199636bc0414d6d964636845398bc116a2312478289991c760e2c5f18d2917fa1a1c2608ccb00f637644404a73800e30f471d838b17c629cc5e48fb11fb937c671d838b17c62fa42928c3516c929be71d838b17c62c5458c8fdd14dd3e567c38f949e6b3e1c79a4e839f0e3a0a655cdf1195524867c389209fbb3e1c7ee4d139f0e344a5e1cf8717853bc67c38ef09db73e1c76d4dbf9f0e36fa52acf8714a937966f28caa97d33e1c5f44d419f0e3502637cf8718dd35be7c38d6e942f3e1c50b4d339f0e34ca5e3cbc719552b7e7c38ade977f3e1c5df4d679f0e359a615cf8718553e8e782899918920e147d184170d0e38ec1c58be317fa34a279dcbc918723cea7d1c07b197e3872501ca031f452a8e5518d6c9b5f36bc0294f059f0e38ec1c58be31e0a2c745c18fdd12422f24759cc391d652e0e6558c2f1bea2e0c6f2849517ae33341ac8b6a97073e1c5eb8ccd18b212345c18e3b07162f8c6948de917d2149461a83b313823a4c6178bd7199a31642468b1118d6) (q (ReplayFast.packedGroup 6 0x2e346248aab1e5613b455e8c010c923362723cf2b18013a5e343899915be282474b8adf15b22e3274bcccb1a893f0e7b98ab716762e3256ccad9155530c65928c3095bf03f45c6497b8a4a34a661a8bd2935b308c31c8bbb135a351c6948c48947f166451f4b2d97fa3f741d58b2c95a72b4c63d897a924f2c9c4934cdb80ba336c56f4a4f96d6312453f8c65106a28e25bac1a70eb23512767cecf16e92afe5278abe985f3f0c6174a439d2e290a63ece9718f938767238e1c9efb3df46174c5b9c8e3872674cce918b528367238a0c9fcb3f946174937926e30ba6edcddb185d3cae7958c2e9dab3b546174c21984230ba796cf2d185d3a9e7538c2e960f2c1c6174e1b9c8e386a555caab185d2cb674b8b2c9c2b391c70a4e59949e396272ace55185d2cce5278b3297eb2fd46174c579c8e315a73bca4f1ced2e6e7238b9a9ee73dcc6174f759eea30ba539ca731f753c1e7838c2e9f1f3e3c6174e579cae3dc260acc1518b530366068c5a99e7293c6794de99bd22dd2677ccef16e930de61b8c5a97fb2ff45ba4bb19d2e2ec2665ca73199538c67238e309c5f391c7174a95952a310253bce5714ed36266c48082946b36241db4ec79b122202646cec71919312e74b8c4a92af29cc20b4c1d9d2e3072657ce97195d325674b8c949f0f3e1c3a54bb39d2e2eca605c92d171928e672381a7182239846698ab3158e38ba65bcc2f17d234a43248cb69c6f398c71b8cd31d1e39840d38c109d1f3a3c5f68b8d145226a45158a3918160d0c52a8525186a2f4c4ad89569817302c52a8525186a2f4c4ad8a09093a351251cce8f17da28a45c68a39146a28f44d48a2b175630bc6248b8d147228d451e8a2b104e2f447478bed145226a46cd8c2f171a26344c98e8f17da26a45158aab093a2dbc60c8e6117a630d45df85249b3729542928c3517a639844ab4bd19d4e311c58c88351dce18ec19b8c2317323bc45e88d9b001618e44d78fbd193227446b389c519ba28825d5cbab181612745a0890d16de306479e86e1178639846ce8c0117a62c6c574811b1a0e29125d5cb8d145238dc52a85251755256e734895a9817302c2a7849d16de30644be89831cdd255e504849d1a893a3e4d48a2b1d1e311c2ab8b6f183225444ab8a6917a630d42928a2914aa38ec5df4e8f98923a3c72f89791e062abc53f8a291e0a3b6c585852514aa31845df4979985e2e345508979156638dc4c88e451282263a781cc491d1e28ac5578c5d16de28e451a8a3d04d61f3c31c8df71e06192457d8fbd0eb22d645878b1512563862781cb75185e397c5578a7f14522e344c58c6117fa3c0c6004e8f947228d44138927106a3b9c31d8c230c72275c57689ae9cbf312451c8a351cbe209c49388351dce18ec611863913ae2bb44d74e5f9cbe2abc53f8a291756149452a8c61177d2abe6248b8d145225e474e8aaf1d1e397c6698e609d1f3a3c5f7892d1ce92fbe605898312fa2fba4c5cb75185e37a44c58cee955f209c41a8ee718463192493c8351bce2c6432489269cbf391c6178b8d156638dc72f8e611c5e2f4c5578aab1b01397e7238b8d156638dc4d48e9d1412318461d8d450aae311c6c08bd31bf2298472f8e471db63c147918dfd02ce38c272fcc670c72275c72f8ebd193e253c4aa8a689b0330d45df85249c6f391c21f8b391c2a37dc5e48ba51c6e26a45148a35147229542928c351c322f4c7308e9d141230ec6a286050aae311c58786f5093a1d645f68c7b1b022ee400589091e0a33c46dc8be51a1e33644eb8e349c6f391c496843f1c6e25c43fc8c2f12f210fc783497197da38bc6178e471d3625c44bc8abb15522b3c49b8c47051239940b38e309ccb37f466d805d1cca2b7c4a6895315b62eba71bce47087e2b1c7174a799c8e29e25f9cc2f023632de5df898b960e3002559c43f171924b66178995087e24b24c7caaf1566263a4daca73136a105a6aacd55185d316e62d8b749a8b35146fa498f985e391c4c7898b196d25fe7638be3183e0e2c504897f13062fca575cbdf1be939a64a889571cd1273e4e78aeb1c6d3b3e6178ecf1bd12a5e54b8c2e9a8b317478c8b6e9a27002c72d814b1a2635124bdc97b189d3b4e5048c3517a63b4a64ecc2f1b1203f45558abd16c23ef45a88c9c9ac727744ed8d6698cb3bbc6fa863918ca3bbc6fa8b510c920af46b18b8f185629ac7a14c659a52319458c89ad1a89319631c8d2918ca08446a24c6598ca18e4694899d0c722fa46a28be313ae32c41c5499d8a4a2eac21f899c94c71bd45314b3b985e26543178b3a935b2c8c1088bc099633674504499d9c8e2eac31c8d4516462f0455d8e2e975737dc61a8a5898cb18e46948c6504223512632cc650c7234a45d5899d07162f8c5fe8c2f17d2149431c8d4516462dac5e08de91eea30d4658499d9816282474d897d13063a3c1088a5916d630d42928a55133a2fbe4a083430ced2eae61786391a52376c5df8bfd0a4a2f8c1c58a091d363a3c591821117822c3c7d64c659856319431c8d291756391c5668a0c975735144eb8baa971f30bc62d8b8f17de26b45f48bfd0a4a376c6a18b07185d350e606838b141230d452c8e8e971f30bc62d8d9d1d3a0e2c5f18c0d160e2ff26cece471cc23bb47338ebd19a5358e58c82bd0e86192442486391db2209c31d83371776) (ReplayFast.packedGroup 6 0x2d4456f8e8f171a05ec3438ec69ae737dc6b98e6314b22c645e98e611892209c41a8ee7135a3702731ce6317a637e46338a61129e327c0b38e310b662e327becdf918ce29844a78c9f1efa300c06b8e569cc73a3c6248e6316762adc7b94d739d1e311c7968b8c9aeb37e45028d751ae6252c61c8c04929f253c4aa8c029b1336242018a349d1f3a3c5e98ea7179237dc7478bd3171a2c1c56f8e6718922e9454a8e611d3a370462e8fe9154228ac5b787591fba31ec6008a55124e2dac52c8abd19b52a866fb8e8f17a62e3454a8e611d3a37047f48a611bf2319c5838adf132a31245508c1115aa24dc64f8a7914b2249c6008adc9d4f39847534e8f9cce312452280e7188e3a3c41a8a391cce29145c680e7188e2d8461a852514aa1b845f68759034e35145048a4f14fe2c1c5f48c0118923a3c41a8e37165613144eb8d9d18163b6c5f54e8f971a2c1c61a852517d2300452a8e67148a2c9c7478b61171a31245dd8de7160e30d42928be9180229547338a4517ee28e2747c00716c23a3c61a8525189232dc5f08e5917d93a3e74d8e8f1f8d396672c8a8297ef2c9c6248e8f0b222fdc72184c51b76309c57d86490dc22fb25a9c60517c22c3c2fd8af714c52af60b38e30952b37dc5e48bd31cce2e346248ddb14b22c6441a8de7184618e454a8abd16a6312441a8de716322e3472089ad1c9e2d4454d4e4192b6370255ecfdd1bd22af43708e40952b37dc6248b8d1bb6296441a8de716322f4c54a8b071802393c4ad8dc09c8310445f64e4f8c9226b255ecb8d16762af46248e9b09da2d8464c4a9597922fa45fe85251cce3f7454a8df7186a31245c68e8f16462d847278e411c7e18ec2628ca316b220d452c8ac71c5d328e5e48c3519321bd45db8ca31e0a2f546fe8ddb1db22d926fecdfd1db2386c5b24a9597d2149461a8bd31cc2304456ecbc91cce069c7ee4a9b98022a6c0c98add152934e64848cf1001637145c5816f0c0a333c53e8d389a27319c689838b17c639e2689cc671bf2344c5e98a4518ae319c6fc8d1317a629144a889e31d3a3edc66e862b12be3bc47574c5797a62c245888a8318ae334a73ccbe90a4a30d45e98df89a2725446898be3071628243ac81a71a89344e6338df917a630d45f4852493c725444f18d1307163a7473c8bec9a27319c6fc8bd3186a14945f18be893c7319c4f18a45186a14945f48be307162fb44af8eaf1a26257c7578cb519c62b44548807900fa29da689cc47162a3c1468949e397a637e25e4cbc91bed38e63688e389b8328246e08bec9e2b1f1478a4b138dc22dd46f24b5d8ea613145e08c990dbe2d72733ce6716262c547534f1d9e3a278c4f08b7696272c4c5c64f1d9e3a27744ed8b7696272c4c6fc8c671cce3a7462e8a091ee22b7c4ca8c3b160e3a9c7938eed0a4a330417f8957136a2d6c6a28b6f06b2274c24684ed17da24241948be70c962f943ed8a3f18293bb67338e9d1d4e3c9c5838c3b14122fa46008cdd12122f946e08a3f17d93a9e7538c4696272e347338a0917a630d42928be91d3a30ec5838c011b822fb47db8cdd12122f9451f8ea7188d399e7338b13162239847768b9b19a5399e7338e5b1ee2337400589a31752330a4d2ce611c5e334a4d1ce5b19ba002c4d189a51a8a3c1476d8e871da614944d189a51a8a33744848b8b17ca1fc47238bd7171a2c1c6248c01147e38ec52a897f09aa1d3c6ad4e5b890e0ecc5eb4caf89f632ba723c62b1d1e2cac6008b071719399e7338bed1e7a391c58a8cdd1752002a733cbed0926268c4d28d451ee2330c61c8ff11d0e3b4c2928e671272325424d8a731719399e79e8e47162a124c53f8e671cb613ec5eb8caf1646203c66e8eed12122e345fc8be517e63ef27b8cf71131633647b8898b1cd23eec7b8898b1cd22f4c61a852517d23f0c72f8e4715553eee7dd8e6917a630d42928be916921a1c3798a55183e273474f8b8d1222323c5838c01139e3a5a7ddcbd3186a14945f48adf1f76295462389cd05aa2e3476a8a731cce29e43258b6119a6307c5be8fb099b32fb479e8cd900162ea676d8f0517512df65be8e9e9d2f3bc45d4498b971a28247b88adf132a262c3438ad9199635124c5cb071d3a30ec5048dc117da3a9c7db8c47162a3e4c0058909191e2f9451f898b1802273416a8be91a4614942d38edb17a93dc67b88fc31d2e397c7238e9717862c545558bed19ba24245f28b8d193a31227b8cf711d3a28245a08b151e4e37045f68f93001624246478be5171a30ec5838a3f1316273416a8e9f182a192c3798a72947f2c9c3248fbc95e32c945788f930016308c3158b1513fe23b439c8ef3147e2a8c3248aec9b8312741ac8d449683311c753ca090aae18346a24f7195be3eec6238f71186a14945f48a55139a3cf45f682d5171a3b547538b071bfa39845a08a791802334c26a8b1116c233740058c8f1b82372474f8b449ee32f4c7304fbb9f7633644848be50016323c7238b1515be2fa452a89cd171a31244ca8b0718022c9c7de864917da124c4ab864b183e180474f4fbb8a4a30d45e98e6099b3391c58a8cdc9cb72f0c7238b151cb624245f28b8d18922c1c2768c01164e3ef464c811b106a3672723c5990a7a2f5a72fcc471e5a2e32555cb1515be33744848c3d17ca2aac3158e5f1656391c5c64aab9a8e))) (q (q (ReplayFast.packedGroup 6 0x2f245344f019e020bfc6578e8298b337cc5f48525186a2bbc5e98c589f0f37cc5f48c990a4a30d45e98c5915de20d44768f86948724f45218a691aaa0eac60e8e829cb32bbc5fc8e591bce37d46118c6495df37a458c8aef1de618ec19b8c2318be18e45928d6f0dea2d4c7074b259de22c945138be11a622c7c6b84c5997d2253463d85251e3a2edc62c8abf14d1383e7078d7093332ff44cc8687136a255e0d38e7a932b2654379864b12ad32665b08c991d6210fc5ea8bdf17f22fa42928c991672385470c8bb919922c2470686051a72002c3158909186637146788a7d1ace271c66789c5096a28a461b8f151bd127163158d67138a270c1948b0913fe2ed46b58c6f15e62b0a758cbd51d61383677885450c5638325eacb6119322f541e68bfc97ab37cc5ea8bfd1bb62af47414bd597aa37cc58a8bfd1caa2af47414b1597d2149458a89ff1bd238545668d7516ae002c4848c3119e22f945e38bb9176e38c45e28b370dea298c53e8d0f15ee3b240d48fbc959b2b3462d4bd59be62fa42928b15160a2f546618bfd1c62059c3478e8312720bfc64a4be397c639e278ecc031e392f265f18b2d179131665e48be318b1386670c8df69f5b3eb46fb4f3797c63cda7cacbe31f2924865f189209fbb2f8c7ee8bc8971b2e346064de997c637a2654cc0319512fa65f18be89d0f2f8c7434c37971a30da5fecbe317f93a0e7418c03193d2ede5db8bc897732ee45e44a5997c637dc5f48525186a296264ccdf717c62fa42928c991db232645b08be3162a2d645f48525160a2c2c63e8b15155a379c6118c3e9db330d452c8b6116222f7c5ac8bf91db2308c0058fb0955b2c545568cdc98fb2f8c5ac8be90a4a31f47bd8d2917c62ff44e98eef17c62bbc58a8b0513fe2c8c5ae8d31144a28a46b78c2f1bd2379c5ab8c231aea18e45938f7c9ddf3bbc62e8f2116e53dee5ac8eb31ef53df67678f7c96bb18ec6f38b5c93a72f8c58a89ff13a62dec005862b1212285c6118be518623b346428de91aea2d447ba8f7c98fb31f46558aef162a2c145ac89ff19ba002c3158c3d1846379c7038a1715e2351a63ecb591d663dea64ccb611bee2f8c5f4852519322f8c5f48525162a2c145858c7d143e20d45568fb0943f31f44c38c2f1f6132665ef8c3514b22c445828bd519323ac45fc8a1f143a2ff47d88b8d160e30344ca8b0515d6002c5c58c3d191e1fc46238b8d132a31e457582ff14e626d479e8b6f1bca12346a587db0c9630da623ccc3188e2b643438ccb1cf5311e5f18b8d188e37a47ca8f3d1bca0b5426a8d231d3e31cc6958b2f186e084c5aa86f30c9632340fe8ce89beb37d46f24c9996222f7c5fc8ed91846002c7d84aad930e2ab2617c00b1846379c50b4c7d98fa3acc41a88ed178a2f1a63ecc7d106a23b46174c7d9be62c547bd8fb117c6300c7418bfd1bd2002c315890918462f946f38ecd1aea3b3c64f8c7d188e2c946428c9916a21b7c6c4847119d131f65e28bc6985f2f145e34b27971a2d440718b269a8f2c946a38a251a613dee5f18c031d062c547bd8de915de37cc5f48525160a3bfc5ea89ff19862ff46178c7d193d2ab650b800a9aeb2f8c5f48525155a35d2520c7f114812c9e5e08b27181930be5c68c2f1eea2a5c6068ae914d93ace7598b1513fe308c7738de706a6384c6188a169d67002c7d84c31944e30c2574cb2715d23acc55184c49e6b2f8c5f485251e6a2ab661a8bd29c3b2c9c7594c85978232145918b251ae213b450b4e559caa2ab470e4eb197be3bba79acbe3171a2fa42928bd51e6a3ac2601cbe318053a0e7418be397c62e36623838a9a8b18342ab8d4496bb18ac58a8cc913a62d72623cdf7188e2e3452c8d73186a2efc2924b8d971a24b46b98bbf0a4a253c4a98c3517a637e46338c9f1566059c7184c49882a3122623cbc91ae62efc2928c47174a31ec61a8bd312b62dd45044c49875629a2582cef10c563372698cd631a61311e6238b05162231245b0863b1846002c4e98ea91ae131266f38c489a6334c45438d68960b20d46244c47988e2c144d48d73177e149461a8bd312b628242ab8d44960b2c1474d8c4916222d844ff8aef104e3b74246816f001618ac6e28a87199e359a582ce9b1892311c5888b611ae62c1476e848d02de2dec1948a1f17ce2efc2928bed16c230847c484491da618347754bed8f762fb2610cd73177e149461a8bd3184237dc53f8f411ae62efc2928c3514b22c445e98b611cc2312474e8827106a31747028b7b16de308c24e800b1f262fb2610cc21188d29fe6b98a7f177e149253fcbc91bee3d045d28d73186a2f4c52c8c211892311c41a8de718462efc63d86e116ea2fb45048a7f18c930866108e61141130862ab860d1a893d065e48ba51ae62acc5df8f411bee30846238d7317fa33bc5598b8d1e5630046248b39177e149470c8b0f16c233244848be5147e3c1c5f64f419e8231ea610cc211719291643a8a68983b13ec60e4f0795662e344ca87f91e0d396672c8a44929b2e945e44c0392a62fa4292495392a630d45e9495392a625346014df39a2637ca4a7c94f186a2f4a741ce8319c135ce6b989271cce29147478adf13321a1c4da81a71a8a28244d28e61158e334a493cd73186a14945f48b8d1892399c5228b0718022d8437080e717da249c6234d739ae6) (ReplayFast.packedGroup 4 0x28344c2c9851d56358264ccc991fb925365b08c9917d2253452c8c7b1f0e39ec5228be915a632644a68c5d18f529165228b59133129165228a589cf72fa464c894d18f631747c38c991cf62fa44a68c7b14b23a245e989f71cb13a2652c8e89106a2fe2744ca5917fa37a47448c4b1aea1ce4766863b18462e64778863900263de470e8c93171a2c1c6554e8994b22fa42928e8915de2eda73dcbe91932253473d8c7a948b2fa42928c3517a629146ba8b170e723b346118b9918261d1c0098d1e948b2b245228cf312ad29163d68a449a3f347c73f8d3295a72b4c41a8bf895a72b4c5e98be90a4a30d2569cbe91932253463d8ad31de62c646258d750e723b3431d8c231de21d1c31c8f791e8e37d2779cbe90a4a3a245db8b19044e3bcc31d833718463bc43a3863916ea2cd464086e11cee29a459e80f712863e3c6978fe5171a2bdc655864917812dd66ba87390dc23d1c5ba8de49e8f0af47a34c5d98ba1d645b781a71e3139ee3ac81a71cf5312e6408a449f0f2fa464c894d18f63e1c3ac81a71cf53e1e7c38a58976308945d8822518952ec65d88a6898970eac6254f8799323e1c6f98be9129a31ec2928c3517a63c740a98a429f0f37cc5f48c99129a31ec2928f87130e316441a8bfd186a35045e98f9f1e3a3c045fe8f1d1766)) (q (ReplayFast.packedGroup 3 0x2fa44bd4f3793b63cdc65485251dfe319a573cc4915ce38e2589cb13124331245f4852512422c4459c8feb1f592c4652c892116222d846248edb00163372490cc4912423fc24afc95f1891276e4ed8c4893bb2774624cc49129a26145678c5a9893261404b894c930b2534073898496672ccc5348c4912762fd24c2c98514b23f747968b6116093cb64a68f2d17f92c165888b05129a3a1c7ca899517f93a1e5888b051d0e37a479a8b0717f926566f487d1132a30dc3008b7d19b92c1e4a686fd1bd22c1c4ca87bb171a30dc6a28fb11bca2e2c3a781d7148126164a6860d0aae26124a6c94d19322b1e5638759034e) (ReplayFast.packedGroup 2 0x4908ac713ba29644908c491aea32044af8a68989331246b1863b1db61d1c2ae8b17190e1ce41138e9493bb27744af892117d214944ed892317c63cdc61a8a0517a62b2459949db93b627746df8bfd1bd2277449089231e6e24f46548bb09bd337a45738b1294d32fa44bd8a689953))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000100040180050000004200060440000000040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000100040180050000004200060440000000040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,48,58,66,102,106,113,114,129,134,160,162,175,176,186,200,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b51,b53,b56,b57,b64,b67,b80,b81,b87,b88,b93,b100,b117,b120,b121]) rfl
