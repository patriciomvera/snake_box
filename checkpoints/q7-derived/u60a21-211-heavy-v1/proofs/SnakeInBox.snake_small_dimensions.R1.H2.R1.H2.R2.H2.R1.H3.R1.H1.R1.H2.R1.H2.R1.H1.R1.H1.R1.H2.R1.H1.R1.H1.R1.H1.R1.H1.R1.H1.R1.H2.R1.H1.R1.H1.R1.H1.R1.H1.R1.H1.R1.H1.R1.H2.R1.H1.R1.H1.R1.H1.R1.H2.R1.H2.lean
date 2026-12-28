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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4506057)) (leaf 136904298930377)) (.fork (leaf 106115691372719) (leaf 24740957921293))) (.fork (.fork (leaf 4325665) (leaf 4522391)) (.fork (leaf 140204713140347) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4588029) (leaf 56138415)) (.fork (leaf 25840603750407) (leaf 4465183))) (.fork (.fork (leaf 55531042021381) (leaf 4325687)) (.fork (leaf 105015105904807) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 7129)) (leaf 58383297)) (.fork (leaf 140204578660475) (leaf 51132995575837))) (.fork (.fork (leaf 57728185999399) (leaf 1010224360840251973481186525208)) (.fork (leaf 80823433846787) (leaf 4522453)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 732911280207620468745741565960)) (.fork (leaf 931005867408065628105368862776) (leaf 53385567))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 44535388872717)) (.fork (leaf 35736342749201) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4358455)) (leaf 629)) (.fork (leaf 68725718556701) (leaf 62127843418185))) (.fork (.fork (leaf 42145980485) (leaf 172)) (.fork (leaf 85214231748619) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4260129)) (.fork (leaf 123709085556881) (leaf 4211043))) (.fork (.fork (leaf 141302345490653) (leaf 114912858316945)) (.fork (leaf 464718308107) (leaf 4342041))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 585)) (leaf 990414901474535384244131266576)) (.fork (leaf 66526426865689) (leaf 432904823479))) (.fork (.fork (leaf 4571523) (leaf 136903761928345)) (.fork (leaf 4522421) (leaf 4243741)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 141304224751809)) (.fork (leaf 861672762837928402911926845516) (leaf 16084238292916330507))) (.fork (.fork (leaf 4292909) (leaf 136904298930389)) (.fork (leaf 61026049810447) (leaf 141302345474265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 137997098901595)) (leaf 114912724066449)) (.fork (leaf 4276505) (leaf 57252663))) (.fork (.fork (leaf 54696447) (leaf 4538755)) (.fork (leaf 4325725) (leaf 26)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4473301)) (.fork (leaf 4432411) (leaf 140202699579599))) (.fork (.fork (leaf 57056031) (leaf 18143888236557)) (.fork (leaf 4506061) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 657)) (leaf 53942691)) (.fork (leaf 1079557465668652625655670014100) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 128108608430249) (leaf 693292364427729395758477246472)) (.fork (leaf 54532587) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 41877512257)) (.fork (leaf 458543538941) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 7194383321030331514884) (leaf 95110776053773)) (.fork (leaf 45501833335) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1129071441495734758279226654792)) (leaf 141304224555201)) (.fork (leaf 48051224604) (leaf 4473271))) (.fork (.fork (leaf 4325659) (leaf 139103053717709)) (.fork (leaf 4424149) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 139104127393965)) (.fork (leaf 713101823203226734181224742928) (leaf 4555259))) (.fork (.fork (leaf 31339772813353) (leaf 106115288703145)) (.fork (leaf 124808194449539) (leaf 99509359386645))))) (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 4555257)) (leaf 4571537)) (.fork (leaf 58022805) (leaf 85218258280459))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4358465)) (.fork (leaf 68726792233005) (leaf 4227369)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4506063)) (.fork (leaf 46734143692805) (leaf 39058595863))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1044890913106860332580175134758)) (.fork (leaf 639) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4309347)) (leaf 120407194820635)) (.fork (leaf 1242966761957119472988094644342) (leaf 53188935))) (.fork (.fork (leaf 99509627953203) (leaf 440690401997)) (.fork (leaf 4358501) (leaf 51133264076869)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 140204444672231)) (.fork (leaf 439213826761) (leaf 43433863553039))) (.fork (.fork (leaf 40132468775) (leaf 66528306044981)) (.fork (leaf 645) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 85218258296859)) (leaf 55958169)) (.fork (leaf 50601672770) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 476933612333) (leaf 96217938927759)) (.fork (leaf 56531679) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4407803)) (.fork (leaf 70927023611969) (leaf 136904298930391))) (.fork (.fork (leaf 120407060602907) (leaf 4243813)) (.fork (leaf 105015105675311) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4309255)) (leaf 822024830477183337389646970892)) (.fork (leaf 4440475) (leaf 96210421866511))) (.fork (.fork (leaf 53330676293657) (leaf 117110136316053)) (.fork (leaf 35738356211759) (leaf 57072417)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 67626341195803)) (.fork (leaf 95117218521101) (leaf 4309289))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 140204578693311)) (.fork (leaf 58384717) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55531042086981)) (leaf 250)) (.fork (leaf 45636067449) (leaf 4342021))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4588013)) (.fork (leaf 434515632827) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 4538837) (leaf 106115691372703)) (.fork (leaf 56908557) (leaf 95118293082253))) (.fork (.fork (leaf 623) (leaf 463107498759)) (.fork (leaf 62129454227497) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1158785629363652716749034913876)) (leaf 51944013910)) (.fork (leaf 4587981) (leaf 56335047))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 48185458718)) (.fork (leaf 121506572230797) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 4489677) (leaf 25839664226311)) (.fork (leaf 120406926319643) (leaf 123709622395033))) (.fork (.fork (leaf 136901614280873) (leaf 140200551833775)) (.fork (leaf 4497955) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53975463)) (leaf 4571547)) (.fork (leaf 53330676293663) (leaf 50467438656))) (.fork (.fork (leaf 94018647187587) (leaf 106115691389111)) (.fork (leaf 52232775721031) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 822053845287149898848545570828)) (.fork (leaf 112711552868493) (leaf 478275953455))) (.fork (.fork (leaf 123709085573265) (leaf 437737251523)) (.fork (leaf 136905775440087) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1188490447982663666200514658400)) (leaf 140200686117039)) (.fork (leaf 1247920940039705221736103870584) (leaf 66528440148023))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 141304358969537)) (.fork (leaf 123710025162959) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 46440415236)) (.fork (leaf 18143888236565) (leaf 4211039))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 442032743119)) (.fork (leaf 134702322458677) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 18144022437905)) (.fork (leaf 66527500738601) (leaf 34638307647519))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1158778375661147563935220793428)) (.fork (leaf 54303183) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70927023808625)) (.fork (leaf 4424105) (leaf 51132727140421))) (.fork (.fork (leaf 4473321) (leaf 51272843340)) (.fork (leaf 439079592649) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 464584073995)) (leaf 136904835801289)) (.fork (leaf 444985893593) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 470893077275) (leaf 43488321625)) (.fork (leaf 47830836371463) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 671)) (.fork (leaf 31339638497305) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 4538769) (leaf 110512261177481)) (.fork (leaf 54494462076) (leaf 866625127531766708720460546078))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1262776220732490710621275799678)) (leaf 70927023743073)) (.fork (leaf 70926889607261) (leaf 99513654517813))) (.fork (.fork (leaf 62127843418129) (leaf 44532435656717)) (.fork (leaf 69826572574767) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 601) (leaf 58384669)) (.fork (leaf 58399683) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 47830433718279)) (.fork (leaf 4522397) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 437468783299)) (leaf 436126442177)) (.fork (leaf 4530727) (leaf 125906229502117))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 18144022437911)) (.fork (leaf 101716973658265) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 4538825) (leaf 52232238784583)) (.fork (leaf 4588027) (leaf 127008962797667))) (.fork (.fork (leaf 4440533) (leaf 127005875364007)) (.fork (leaf 54876693) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56924943)) (leaf 4456953)) (.fork (leaf 68727060930605) (leaf 4538781))) (.fork (.fork (leaf 4538779) (leaf 18144022454295)) (.fork (leaf 767577834835439090877182820374) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4506029) (leaf 56351433)) (.fork (leaf 101716972740661) (leaf 101717107974297))) (.fork (.fork (leaf 453979579121) (leaf 62129856700463)) (.fork (leaf 693292364427837485998026178568) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 65427317907527)) (leaf 58384685)) (.fork (leaf 53795217) (leaf 120406925860891))) (.fork (.fork (leaf 58384681) (leaf 1109271653573446052925511303232)) (.fork (leaf 70926084153425) (leaf 4358523)))) (.fork (.fork (.fork (leaf 4473225) (leaf 135805190037671)) (.fork (leaf 4342091) (leaf 53614971))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 56498907)) (.fork (leaf 57645927) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4587999)) (leaf 4596271)) (.fork (leaf 139103322218653) (leaf 226))) (.fork (.fork (leaf 43756789853) (leaf 1005262323854377006304043515926)) (.fork (leaf 114912858284177) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 4309295) (leaf 35736342700049)) (.fork (leaf 70925010214945) (leaf 53331750363153))) (.fork (.fork (leaf 54663675) (leaf 4522489)) (.fork (leaf 1143928535060736335292688089166) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 56515293)) (leaf 4473241)) (.fork (leaf 990414902064898750246514917392) (leaf 29140078338053))) (.fork (.fork (leaf 4588009) (leaf 4227441)) (.fork (leaf 635) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 154) (leaf 463241732871)) (.fork (leaf 4210951) (leaf 135805324288227))) (.fork (.fork (leaf 53565813) (leaf 35738221977645)) (.fork (leaf 98416693764227) (leaf 4522395))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 599)) (.fork (leaf 96214716899371) (leaf 460154348287))) (.fork (.fork (leaf 122) (leaf 58384695)) (.fork (leaf 139100905971885) (leaf 70926084087889)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 476799378221)) (.fork (leaf 935920755438411884356153589818) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 141304224751841) (leaf 95119232573485)) (.fork (leaf 140202833862815) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 125909316690019)) (leaf 4588001)) (.fork (leaf 58203051) (leaf 4334095))) (.fork (.fork (leaf 141304358510783) (leaf 68725718491165)) (.fork (leaf 4506001) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4440493)) (.fork (leaf 99509359501333) (leaf 42951385169))) (.fork (.fork (leaf 112706183635021) (leaf 141303956119745)) (.fork (leaf 53778831) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 458677773053)) (leaf 653)) (.fork (leaf 99516339658901) (leaf 47782756376))) (.fork (.fork (leaf 96214717030447) (leaf 4522493)) (.fork (leaf 80814775779332) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4506095) (leaf 55433817)) (.fork (leaf 70926621089897) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4374801) (leaf 4424081)) (.fork (leaf 123710025179351) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 119311441666201)) (leaf 469282267927)) (.fork (leaf 99515801968661) (leaf 54628696190))) (.fork (.fork (leaf 57285435) (leaf 14844413698051)) (.fork (leaf 473846227747) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4227357)) (.fork (leaf 110511187435657) (leaf 58384687))) (.fork (.fork (leaf 53332690051161) (leaf 136904835899593)) (.fork (leaf 95111849811981) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456849)) (leaf 4596271)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775325399))) (.fork (.fork (leaf 48453926946) (leaf 46732801155093)) (.fork (leaf 4309361) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 113811198828687)) (.fork (leaf 4424129) (leaf 30239321546759))) (.fork (.fork (leaf 53330676293661) (leaf 4456929)) (.fork (leaf 1084509830362490931464203714614) (leaf 693292363247137775041065943048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 135805726941411)) (leaf 663578176264681548157429039108)) (.fork (leaf 136905641205941) (leaf 54319569))) (.fork (.fork (leaf 55450203) (leaf 55024167)) (.fork (leaf 4432411) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 31339772813337)) (.fork (leaf 29138736029701) (leaf 56695539))) (.fork (.fork (leaf 44964896879) (leaf 1188499817268455153417690808416)) (.fork (leaf 4587977) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 473711993635)) (leaf 30238650343447)) (.fork (leaf 57105189) (leaf 134702322327605))) (.fork (.fork (leaf 25841275035655) (leaf 53746059)) (.fork (leaf 4309317) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 57269049)) (.fork (leaf 4211023) (leaf 70927023743041))) (.fork (.fork (leaf 130303739125805) (leaf 64328208916533)) (.fork (leaf 4555181) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 732911281978543932467369508872)) (leaf 445254361817)) (.fork (leaf 58384725) (leaf 139104933028021))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 62129722466349)) (.fork (leaf 4342093) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4522465)) (.fork (leaf 105015642808479) (leaf 4440541))) (.fork (.fork (leaf 123709622493337) (leaf 134702322573365)) (.fork (leaf 139103322218701) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 70926889394241)) (.fork (leaf 52232641437767) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4571585) (leaf 47834057990151)) (.fork (leaf 99517413531813) (leaf 4358445)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 15976151900248694787)) (.fork (leaf 130) (leaf 466060649233))) (.fork (.fork (leaf 461496689413) (leaf 4440469)) (.fork (leaf 1138976170883411369896697167948) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 120406926254107)) (leaf 955748349207967563039883952259)) (.fork (leaf 70927023349823) (leaf 41743278143))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 55827081)) (.fork (leaf 4243835) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 136901614280857)) (.fork (leaf 641) (leaf 96210421899279))) (.fork (.fork (leaf 4506083) (leaf 4522461)) (.fork (leaf 4227353) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 105015105872015)) (leaf 105015105904687)) (.fork (leaf 95115071037453) (leaf 38521659407))) (.fork (.fork (leaf 4587983) (leaf 460288582399)) (.fork (leaf 1129071441495703231432567619656) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4301323)) (.fork (leaf 4473335) (leaf 713101823203226734181090525200))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 466194883345)) (.fork (leaf 911196408632676376074215096368) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 110512261243017)) (leaf 4210999)) (.fork (leaf 575) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 742796666782183246296282071052)) (.fork (leaf 458812007165) (leaf 52642485)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 1138976170883411369896696709196)) (.fork (leaf 58384693) (leaf 4292929))) (.fork (.fork (leaf 96210421899303) (leaf 62128917192721)) (.fork (leaf 46732801122309) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 138003542139035)) (leaf 55056939)) (.fork (leaf 141304358969569) (leaf 53328528793617))) (.fork (.fork (leaf 140203773452463) (leaf 4440451)) (.fork (leaf 615) (leaf 123709622460617)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506089)) (.fork (leaf 583) (leaf 55974555))) (.fork (.fork (leaf 51407077454) (leaf 1129071441200555326253214793800)) (.fork (leaf 4587989) (leaf 113810124972175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58384705)) (leaf 4407719)) (.fork (leaf 4473239) (leaf 12645390409731))) (.fork (.fork (leaf 4260137) (leaf 4489627)) (.fork (leaf 4342047) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 118211393167559)) (.fork (leaf 4456905) (leaf 119310501748873))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4571545)) (.fork (leaf 827006209981051255601953816590) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 33538661785629)) (leaf 861672762837928402911926845468)) (.fork (leaf 53332689936415) (leaf 58384719))) (.fork (.fork (leaf 106115288719541) (leaf 4211015)) (.fork (leaf 732911281978543928618877485064) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 435857973953)) (.fork (leaf 136901614297269) (leaf 123709085573325))) (.fork (.fork (leaf 4489697) (leaf 139105066262651)) (.fork (leaf 443509318355) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 87421711769627)) (leaf 123709622509769)) (.fork (leaf 127008828317795) (leaf 440556167885))) (.fork (.fork (leaf 16079800114231795843) (leaf 18143888220177)) (.fork (leaf 52883652708) (leaf 56154801)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 87421577486363)) (.fork (leaf 4407711) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 140202833862871) (leaf 44025258081)) (.fork (leaf 134705812644067) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4473257)) (leaf 452368769771)) (.fork (leaf 4235779) (leaf 62129722662957))) (.fork (.fork (leaf 58384741) (leaf 141303956185305)) (.fork (leaf 1010224360840251973481320841240) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 62128917192781)) (.fork (leaf 55073325) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 469013799703) (leaf 58384657)) (.fork (leaf 35737953542169) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47380054034)) (leaf 46843117578)) (.fork (leaf 100617059377319) (leaf 53328528777233))) (.fork (.fork (leaf 136903762026649) (leaf 136905641074869)) (.fork (leaf 55530505150469) (leaf 4473337)))) (.fork (.fork (.fork (leaf 55794309) (leaf 473980461859)) (.fork (leaf 123709890896077) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 138003407790235) (leaf 4243789)) (.fork (leaf 4505993) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136904835899561)) (leaf 101717107974313)) (.fork (leaf 51132995575877) (leaf 4407707))) (.fork (.fork (leaf 140204578889951) (leaf 475322802985)) (.fork (leaf 4309265) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4268551)) (.fork (leaf 85214097530891) (leaf 4522393))) (.fork (.fork (leaf 56548065) (leaf 1193447346517305449837751713954)) (.fork (leaf 4588031) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 99517815234611)) (leaf 122608365592731)) (.fork (leaf 464852542219) (leaf 4260121))) (.fork (.fork (leaf 122606218076303) (leaf 452771472107)) (.fork (leaf 4440461) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4399639) (leaf 136903762026697)) (.fork (leaf 631) (leaf 137997233135739))) (.fork (.fork (leaf 55614063) (leaf 70926889590897)) (.fork (leaf 98) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4407779)) (leaf 4325755)) (.fork (leaf 443643552467) (leaf 131404458745903))) (.fork (.fork (leaf 59930162520133) (leaf 56711925)) (.fork (leaf 35736342732817) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 5218911)) (.fork (leaf 30238247673863) (leaf 441898509007))) (.fork (.fork (leaf 53205321) (leaf 4342033)) (.fork (leaf 1005271996146377638875499642902) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70927023824991)) (leaf 454248047345)) (.fork (leaf 827006209980988204657079271438) (leaf 5014111))) (.fork (.fork (leaf 51809779796) (leaf 990414902064898750246649135120)) (.fork (leaf 105015105871919) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1084509830362490931463398277174)) (.fork (leaf 464449839883) (leaf 4407683))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 133)) (.fork (leaf 52229017165851) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 30239724199943)) (leaf 56892171)) (.fork (leaf 4571549) (leaf 452637237995))) (.fork (.fork (leaf 53926305) (leaf 66524279119913)) (.fork (leaf 4210967) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 122606218076311)) (.fork (leaf 53959077) (leaf 48934106603545))) (.fork (.fork (leaf 58384665) (leaf 1138976170883411369896294056012)) (.fork (leaf 58006419) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54499815)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1049843277800734667185862017064) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 106115691307167) (leaf 698225385127853240133640929290)) (.fork (leaf 437603017411) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 792339655980340863884071403552)) (.fork (leaf 53331750035473) (leaf 42280214599))) (.fork (.fork (leaf 67626206978075) (leaf 57826173)) (.fork (leaf 40669405231) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96218475782191)) (.fork (leaf 53823291506) (leaf 54155709))) (.fork (.fork (leaf 47832447049751) (leaf 70927023825007)) (.fork (leaf 4407759) (leaf 4440571)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4325657)) (.fork (leaf 58384761) (leaf 140203773255855))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4440549)) (.fork (leaf 4342049) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 29139004465157)) (leaf 4440557)) (.fork (leaf 4489679) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 67626072629275) (leaf 85221614641283)) (.fork (leaf 4555201) (leaf 451026428647)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4505997)) (.fork (leaf 128106594902153) (leaf 455858856691))) (.fork (.fork (leaf 134702591025205) (leaf 53401953)) (.fork (leaf 4407703) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 70926889590881)) (leaf 85214231765019)) (.fork (leaf 117111747322053) (leaf 4505987))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 681)) (.fork (leaf 86322065793051) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 72018749874179)) (.fork (leaf 96218744217647) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 130307497500845) (leaf 4456897)) (.fork (leaf 57088803) (leaf 4243781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66528305913909)) (leaf 53330676293649)) (.fork (leaf 1134023806189555049689116655690) (leaf 141304358985967))) (.fork (.fork (leaf 435992208065) (leaf 125907840344261)) (.fork (leaf 665) (leaf 4440477)))) (.fork (.fork (.fork (leaf 56728311) (leaf 470758843163)) (.fork (leaf 52212482138) (leaf 54712833))) (.fork (.fork (leaf 53017886822) (leaf 478410187567)) (.fork (leaf 1247920940039705215139034103928) (leaf 4571575))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4489665)) (leaf 1049843277800734667185996464168)) (.fork (leaf 56187573) (leaf 467671458581))) (.fork (.fork (leaf 17044108140551) (leaf 4473289)) (.fork (leaf 139103053652125) (leaf 1218209169838954549289179250796)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 673482905652448238364382052360)) (.fork (leaf 4210975) (leaf 43891023967))) (.fork (.fork (leaf 42334217707533) (leaf 817101480593356630685620125706)) (.fork (leaf 127008023060679) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 141304224768237)) (leaf 4522491)) (.fork (leaf 55528894341157) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4489723) (leaf 57731139264581)) (.fork (leaf 1223161534459014884902752075886) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 455590388467)) (.fork (leaf 4506093) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 70926889525313) (leaf 4227345)) (.fork (leaf 99509627953173) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 980510172086854270676569718796)) (leaf 131407143362735)) (.fork (leaf 53008689) (leaf 124808731320451))) (.fork (.fork (leaf 4407775) (leaf 55777923)) (.fork (leaf 72019286728707) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4391281)) (.fork (leaf 655) (leaf 4456951))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4456873)) (.fork (leaf 70926621139049) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4260113)) (leaf 461765157637)) (.fork (leaf 137997233119323) (leaf 4538829))) (.fork (.fork (leaf 56367819) (leaf 467805692693)) (.fork (leaf 35737953558581) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 125909315919971)) (.fork (leaf 4506031) (leaf 100615985504407))) (.fork (.fork (leaf 4227361) (leaf 112711552966797)) (.fork (leaf 55253571) (leaf 56875785))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 123709890928845)) (.fork (leaf 693292364427837485998026178580) (leaf 679))) (.fork (.fork (leaf 4571561) (leaf 141304224768245)) (.fork (leaf 5014110) (leaf 58384671)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 96218744414255)) (.fork (leaf 4497955) (leaf 4506059))) (.fork (.fork (leaf 4210971) (leaf 4243757)) (.fork (leaf 114912455172233) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 54843921)) (leaf 4276521)) (.fork (leaf 96214716899367) (leaf 87421577519247))) (.fork (.fork (leaf 4563499) (leaf 38655893521)) (.fork (leaf 101716973494325) (leaf 58384753)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 139105067180253)) (.fork (leaf 136904298930329) (leaf 66524816023605))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 136903762043081)) (.fork (leaf 29140078370853) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 106115288703129)) (leaf 111610833232003)) (.fork (leaf 14844279480323) (leaf 54893079))) (.fork (.fork (leaf 70927023808577) (leaf 4235779)) (.fork (leaf 4424161) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 4489629) (leaf 24740957888517)) (.fork (leaf 16079734143533146123) (leaf 140200686117023))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 451160662759)) (.fork (leaf 56171187) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 51129505521691)) (leaf 39035280089091)) (.fork (leaf 64328477483107) (leaf 55810695))) (.fork (.fork (leaf 4407727) (leaf 5021748)) (.fork (leaf 1059748007188411278803332268172) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1129071441495734758279361364040)) (.fork (leaf 437334549187) (leaf 72019286777859))) (.fork (.fork (leaf 42682916941) (leaf 55990941)) (.fork (leaf 70926889607285) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 140204577906811)) (leaf 4555235)) (.fork (leaf 136905775308983) (leaf 70926084087873))) (.fork (.fork (leaf 55530505183301) (leaf 47245819920)) (.fork (leaf 141304358772929) (leaf 4538849)))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 54335955)) (.fork (leaf 48856629288) (leaf 99517816152117))) (.fork (.fork (leaf 4358513) (leaf 732911281978507899821858521096)) (.fork (leaf 53332690018385) (leaf 119311441272983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 633)) (leaf 866625127531766708720460546126)) (.fork (leaf 57662313) (leaf 4456911))) (.fork (.fork (leaf 42334217805837) (leaf 1247920940039705221737177612408)) (.fork (leaf 70926889525345) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 53582199)) (.fork (leaf 4358441) (leaf 29139004497941))) (.fork (.fork (leaf 35738356211743) (leaf 54483429)) (.fork (leaf 1015176725534081272640691126410) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4243805)) (leaf 1109271653573455062324326301760)) (.fork (leaf 131403384741935) (leaf 123709890863261))) (.fork (.fork (leaf 139104664330421) (leaf 4424141)) (.fork (leaf 24740152582149) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1064700371882249584611865968782)) (.fork (leaf 99517816021045) (leaf 85214097530899))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 470624609051)) (.fork (leaf 4440573) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 123709085573321)) (leaf 114912858317001)) (.fork (leaf 44) (leaf 4440499))) (.fork (.fork (leaf 54352341) (leaf 1208304440598833875863278518376)) (.fork (leaf 123709622493385) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 54680061)) (.fork (leaf 1188499817268455153417153937504) (leaf 92919001391241))) (.fork (.fork (leaf 107211712913411) (leaf 39192829977)) (.fork (leaf 52822711) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 85218258313243)) (.fork (leaf 1005271995260933923337441165334) (leaf 136905775440055))) (.fork (.fork (leaf 49796268086) (leaf 42414448713)) (.fork (leaf 58186665) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 53598585) (leaf 136904835915977)) (.fork (leaf 4555177) (leaf 47830836387863))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 55417431)) (.fork (leaf 4530727) (leaf 18144022454287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x296617186f094af1ebc2874a558446190a529c15f132d29462858996949f08744cb4a4d8c7a265a525c99706ea1482524c99700ee14824a5c94b132d291e2418996948b06644cb4a43864a265a520c027132d28fe4278996947b16c44cb4a3b85a6265a51cc6e5132d28de2258996946b054c4cb4a3384a2265a518c9970cba2662517c99707722662516c99701862662515c997030e2662514c997061e2662513c99700222662512c9970b7a2662511c99705be2662510c9970dde266250fc9970c4a148250ec99706fa148250dc59b00c128663e48996942f14a44cb4a15849a265a509c59b10ad28462cd8754941f166c20182fc941b17744cc4a0b904e2662504c5891331281e4cc802b047d234e4698998940b26642da823e94071fc44cc4a018ab626624ffc285133127f6347899893f70fcc4cc49f981f626624fbc751133127d624e899893e706c44cc49f1866e26624f7c99705ca26624f6c6f3133127ae4cc87b1132d27a64cc8645132d279e4cb8397133127964cc809f132d278e4cc87fb132d27864cc828d132d277e4cc882b132d27764cc8217047d276e4cc8635047d2316462899893b32664116899693af0e8c4cc49d5815226624e9c807133127462b68998939f0a744cc49cd8d3e26624e5c59b032527262ab8449090207f43ae811a938f1a1c12449c385ee10d24c7c98f091609ea4dac2db121a242c4d986331016127c43f89a90b0e26d420549c58e9215ac22d89bf094e0e544e2898f12be26f415383a104f60ba424583c7043e04144e149c584e20cb413d49c3885a069a4dfc72912be26fa4e0c729137f1e3c0d349bd9316210447a88f3041a05242d3899093771fcc4dcc49f104926de4c48723115a22ac028834d0eda102c4058661067626d63c483689367269c16d80970c6616e424f8519104a24b44cdc1eb10f521de3d7850f046921ee3e8887b10ea21dc3b6840b00ce0efa43dc9890e46032433080670eda21ec20549b1935a269c4d884510fe6127c3758097132a20940f580671336102c44e89270461266e2ae84510fe6127c04b86eb133526c64d389ad0dd6114404b88a1114e26be11889230a3126b62ae89a7836a26ae36081eb0fa226a44d5887710f6269a4d5c9ab04ae182436082af03d6202c0338909081526ae06483bf0e46262443a876c935321e443e89a793121db44d2c6610e45268e138832d072926861c6892f125226824cec72909ba1e3c333899c9343216401785090a322274118499f86d2102a4cec33312b6069a4cdc519132a24b4412840b03d6019a4cbc7cd132d266629789978c360dda4cac995113a229411889251015265628c8923125608c444f880a93270e14478862c93230e144b9862c931f1f9c4c6c79b1317210416249898b3612e24c3c5a908d126160a584689307189c2344981891e11a24bfc03308d125f640b846892f715dc234497983be11a24bbc469048205d24bac4690e2605d24b9c469060205d24b8c4b10a4125be0e3852092db1d2c32a496b892a19524b4c81d0ca9259e35a865492cb0ecc32a4963817a19524b0c5cb0ca9257e32a82330755257632a880d0755256e32a86a507552566234818b0169255e23480130169255623488630169254e32a865705f9254632a83b105f9253e32a80b905f9253632a871905f9252e3ed852092930cbc29049478a4200c411f49458a42077411f49438a4217d411f4941885602d249fc12b016924f626d80b49277183c05a4939863202d249bc017016924d61cf80b4926702d44018710926302d414c8710925f02d42048710925b02d43b48710925702d42598710925302d40e48710924f02d41a38710924b02d40248710924702d44198710924302d41da82fc923f02d405f82fc923b02d438e82fc923716dc290491985b2148248bc6e90a41245617e844f0169244e17e81590169244617e87ab0169243e17e85070169243617e875f0001242e17e81bf0001242617e83410001241e3a18174920b206c0ba49038af605d2480c05d02e923fe122817491fb0ebc0ba48fb82ea21bc23448f982ea174c23448f785ea05d247ac175046e11a2479c175102211a2478c1750d5611a2477c371047d23b6039823e91d714f411f48e984ca08fa473c673047d23960b583aa91c7145c1d548e1845e0eaa46fc3ab096e195246ec1cf0755236e0ba81070e2123660ba875b0e21235e0ba84a90e2123560ba81bb0e21234e429823e91a308fc02d8520919f148c11f48cd847e090c29048cb847e0eb429048c9847e174429048c7847e02bc29048c5871e08fa461c39b0e2123060518710917f1ffc38848bd8aca1c4245dc82f0e2122e62c88710916f0ae438848b58e22185405a48b38e2201bc05a48b18e221f5c05a48af8a761c42456c7110ce202d2455c71101b202d2454c71108fe02d2453c711064202d2452c711004202d2451c711109202d2450c711059602d244fc7110dbe02d244ec711088e02d244dc7110ed6000244cc23f0552148244bc11f047d22563c1823e9127133c11f489183ce08fa447c601047d22361af823e911700042968710911300041278710910f10bc00048858c260002441c01b00012206000873d05f921fe00086af05f921f6000877905f921ee00084c705f921e6000835705f921de000805905f921d600087c305f9) (ReplayFast.packedGroup 6 0x187441d84bf015a1ef4060871a937f13741e382e9014e072c09b8267004a140c3a686870c5e09242d789bf079e116c272856b06912ea606483bf0e461db443a8988951b2a345d3c9a3151d2e96387811513ba0fa40eb820f07852646306834a937b125c0f248d987b6235446c88f311ea26f44c8854b047a021c50581789747118c578caf109dd26be16d87f30c6616e44d74b2784f62c9c4df4ba1929629943804a91937a2a4413d49b995a205b24ddc94b14ca1ee24cac933126224bc49482db132a26ec3c48231135218cc4dc880a932725dc4ba898b841a262c544899295d303045744b9f87fe0c325cec88f0a661b325cdcaa10e192e6635f899e972f0e9c51587be910f231444384c0972b297c35f8b8e972329945028b9097271a1429280ea97231c944fd84ba971f28743868aa110ed2e365c08aa310ed2b061838ac110ed2e2e5398953129a2bdc41c8b13962606925c4ca57093204e25c3c7810cb12e16106854a9707252c28a810d0e012e064a6894f03852dfe3b98b4296fb0a44435896096f7252c1b786cf02d12de609f87e496ef29944a5870095fb0bdc38549c7854e2c140e5813704ce0094281874d138e18bc4e28afc934725cc1c289a304f52dd658886ca96e704ec5a84a8787a62a1c28c4b719386219a5a1ca65129610c41de8b4295db1d242538aed07292c1e1d28b0705dd2dbe31780f296db0c740464aed92ee2bb25b5ca170eba1502576caed11e218b413d8a8916d30cb4106827096cb11045b24b6787b60dfc5b2c4f50db2264a5afc74912be2d7c0c84b6394da07125b0c6990fb12d7e13d885d034e1fdc5aec5df03e52d6e30c80da933b267422d4b5984e6001c47b4b578e52116a5aac8c709bd2d4e532870096a3252c5328700969f25344a785e2969b11540be4b4b883619625a4c9bf08b52d1e5408622968b139433a81e2961b2c343a44b4388762b1428a4b418e36196c2314b3f810e0e144c5854a967b0f6c31686d906fd2cee220820d04e20cb413d4b29878e2ca426e4b25951a13741e382e90ad60e8422d82a70e522c943084b3987fa251c0814ae188e62b82581cb03003126b610289ac960b2c14115498f931e14da571cae3085926462208990966f1fdc42e827a966b0924599c4970bfd2cc617b8490965f1b2c596c3ff00052cae1bd831d069d2ca613d8749164f0cb45864b2592ea0e1413d874909ea177c1ed885d0fed2c8e0528b21821e0bfa58fc3bb09d606ba58ec2f70acd2c6e1ed899186fe13d436c8990963329b42f34a13921e284a546ca8d04f52c5e13585b895db2bb413d4b15886e0f3a589c6810bd92c461128800961f177c3084b0d872a129a564cac90f792c2e525873e933f28744cf4b0984d6044402a84ee960f044402a8796933329844cc4997900a20d24ccc3650c0a26640848996960b2194581c25d131f04b4571cae3131e087a580c5af0c5d2bfe1c682db04d62bce57984ee95fb16bc1a48afb89ca0f3a4e0c9c10dfa00e24c6c32d131a021a57cc4550b252bde40c8a310af12bd632786a695e7015438d81110cb6118c1d24af1874a044402a4aef863a04ba576c975070a268e3a4898b1346129a575c0d10f6d2ba63de8ae78c3a02b425f883a95cb199c22d4ae3820a1d22570c51d101e07542cf837913592b7e54383d30c3a20ec25f80ad0f7a03042ff81ab092e13341db865b05e6118c32783a50d4e04441a88055027e13bc3f2826b005e16e41c687f301fe127c4ca87891352202c41281eb1586092256ec7330dc52b6e22a817695b3080456bc71b02fe196c3834ad195a221d43b683bf13620f4c30e883b097e02b43de80c10e352b5650f895d05da171c14887fd0d361234507890f122625224d9c9a7136616e4405892b0a312b4e09c88bf03fd2b464c48723019226c41e9861d107612fc05687bd01821c6a567ca9510152b3630e871b1076030425f87bd01592abe532894b10da0c343fe8225091a00245574acb893e18cc1184ac981821c6a550caa110e52b1e17f8ac102e12b16183810f0edd267e521870c935321fc4cf89a8932b0b6c2c3833b093e1fcc31985b913292ad65328ab49587242c43d4ac18f66061255fc91905422af455587ba957b24644b883bd05421a5a55dc2f710e52ae648c8951129a1eec5558758956f1a043fa4ab582761c02559c18f0e4e1ff42f6843a95630c741bd4aaf8e02110c4a44aad8f660c1a555c7f50d0221b2554c45508e12a9e34081a4954b17b43b787fd0f661c9c183818f14521452551c56715430bdc0074a9f861a0ffc0044a9d90e62a6e17b8866936b2434485880b10fe22944d4840b136a0da44ca87890b722a5c2c34a99904a202a4ddc89d113e146440585b913752a5e3f9849e952b20940f549ad82da1cdc0ad89ac95270e1413d898b152309c41964a8f951218b2546c20d04e20cb41ca84a70e912a2e1ed84f507092a2642085a69317262c0a4498d931a01fa543c6eb1359269e04b89a693571d5c4d54a8580f21f7a541c54704d12a0633b83d094ff12140ce4a7d864e00a253dc8510b6529e616b86e694ef11340aa4a758f521412539c389012129c6141868c94df0fc407c4a6d866a0102535c81f0afd29a615586ba94cf10840904a658f0e1342531c1e90c0529861b1806494bf031438f4a5d88ea062252dc8610b7d)) (q (ReplayFast.packedGroup 6 0x31de3408563141d31d634086bc98e711ac47b49ed854627b2638c1e1119d31be20a88ce98db00545f94c6b86262fca634c77717e5319e2568bbe98cb13145df4c63826222ba630c0470d8d317e33489ca98bb015c4e54c5b87962f8a62cc11712f1315e152897898ab105c4bc4c5386c228ca628c0451851313e0b28934989b144c49a4c4b8f6a24d2624c511141d311e0c887b6988b1b8c0454c43871a03fa4d6c83b13592626212898898831e244c4c369131130fe52b85670732003c2304b8d94d62e325bfca7b16fd2d0e53d8b42957f295c55f4bdf94be2f7a5c5ca7b17152d8652d8b609573295c55c4b9394b62e4a5ceca5717392b4e52b8ad296d7296c5b54c3d94f6014a61dca7b057d29be53783d4987329bc33e4c3794b61fb261aca570f7530ce52b851a9863295c3824c2f91a21d9a616ca7d0a7d30ae44c841c94c3298407b4c2991661b12613ca570d993096530849a9847296c3424c219492063a541ca830ca129ce53986b2983f29cc08c4c1d94f6167260dca7b0da1306652d8372982f29ec21d4c1594f620e2609ca6b068530465358830981f29ac0e14c0d94b61502605ca6b095d30265308122980f2a0c28f4c05950602ca601ca5b01d5300652d827697ff29ec0cd4bfd95060b025fdca6f07252fe652b81fe97ef237c3814bf594ae1e525f9c8b30de92fc652b84e697df295c09c4bed94de086a5f5ca6f0c752fa650f805e97cf29ac2f14be594ae05c25f1c8fb10892c265028b0897a7252c5e9488794be221a5dfc8d3177d236653988d89763297c5d84b51947e2d425a7ca6b169d2e065358b80970729945c1499f94be267a57bca7315ed2e5e5418b96977b296c5de4a1b923a286a4e5c9db13952eb652d8bac956b252c55a4b73947e2dca5afcb5f06992f864a58a3f17a52f7e46289ff10792f7652b8951129a152455f4bdb82361e4c39949958cda26525d1c3ff09e124f652d851b001e0c3417b83ff086a12f43ec893d0da12c26532820309752aae5558b38979b285c5e649af9352127c4d7826b02d926564af8b46934329843454b3394c20fb2574cae90bfe1c6c0d58497099a2ccc4d0865b03d603fc2318995074a2c240b64a9b95361c2a4d0c71b1342196c5d1867a95130bdc3184b918e6a2e425ebc65f16712f560fa8263131526ce492892710ee2e342e68a0f063a1a6a5d4c25717512de632786a706a22de25e8c267132704dc594c1cb160b2c1405382e9165209c44c983c717a21372570cae10e35266e17483a095d31c6c574899a95bf165457fc075136b12045ecc449138f155c4d249bf823a220644089bf178e271a5e8cbc7054d220657689be934b00ec2ff89b895a32b442ff8497121a09224d8c9b102d92b46568816c96672b0c1244a95952a2ccc4d24a95921609224d8cba907a626c24d2cad102d926264d2898897572d945d5849e96cb2d9454a888110f52d9643f880b16bf2d7c5b280b50f220bf25b2cb650e221b8405a4b6580021e8c17e4b5f96be2d9400084fd05f92d9638882cf01692d7e05a813305f92f3e52f88c50f5a27cc2604b27950608e24d4cac303d624344858587104a1e244d4880a93171d244c58271164e116c4dc85ff0076155c224848100ea165456181eb125225e42648291179e0a9c14d87b716be0f6c2a58805106a18640fe87330dc6022c0d584cd16ca2f445ec871b0cb6118c1d2811100aa13bc0b6826b136a209457f83f90356133438d865b08c60e94088805509de05b413589231216243456f851913662d4c3cb861d107612fc056870706620bb45248bd5150a229453281db12a625345e987b9145228ac51e8a3f0ab2290453182ef0c9a05fc043845d17ae07444e7868514ea0984359811a97b326e42ff803b0aae112424080750b2a24a45e782a705361edc3a4898b04e22c9c22d8805106a186439986e3011606ac5ec89b903561e0432c8b5f07b62a2427a819707092f6631689b90f021b7432c4bd7918a15d408a86ed06a60f5c4cc4b53975226c41e9816c97ab29244f78bd50b1a021c4fb817f04022d4a5eac9ef14922f4a5b2cb6506fd2f4e532851497a32a144dc85ff0076155c224848100ea16544948bcf054e0a6c3a4898b04e22c9c37e803908b6201441a86190e661b8c04581ab0f021edc5af854b12f2132414882ed14922f444dc81ab0f022d7c1ed8a49151213d41c2847d108e19640438a410a292f46316879f0592021c32c8a410a292f3e49188f3070a26e42ff803b0aae112424080750b2a23d438d862d179e2a243db84f507b62d7a5e7c929124e249434e829b106a0a9c30c88a902da1ccc28c86e301162b7a5e6ca7312a625340858a510d652f2e48b8929143a295c5e5838110861c142e6886d05221ff4264848d129225f44bc4bcb87922e6e52f8a1d14ae2e6c3824bc98a560bca5e3c8f511e62a324d3c9a704612f16488891309bd2f0e52d81fa9337037c16d838d01fe24cc4ca899a97830d141e14bbf916207025dec61714521f6254cc82509a526ce43f88811142229c4d7887b1366127c0f58925153126ce45088a7136608c25ddc7e90bee233a5dcc4c3081d2ede35b8372976b1a7441a4bb38c321cca5d8c8c503ad26364c6827a95bb022c30c8adc975f29bc4a7895104d92eb61f289e70aa12e6652f8b989757228445389af01be) (q (ReplayFast.packedGroup 6 0x36f61058cf69b7724b44958c769b73256c5724db7978e1372655c05116be32aa6dacc211b3936ce21c8d029b63249c4928a0e9a97320c6a589aa9b5f1e6467b4dad96962d026d5c92f194d36a64ba8c4a9b4f1b740cb8ba693932c5c4d349a5939226926d2cb37161d368e4fd8c029b4327e46854d9f82ba342a6cecceb1595366e1e0836b1b2d366657d8c4519c236644eb8bda9b332bec6228ce100162f6a6cbcce51595363e6758d8e9b2b2a1c674889d134d363e4d58d8f1901364e621885919ca22744de4d9190f221f46774d8f913a2c5a56fcbb515be2ecc6c6cc4515d1362e3a38d38941b283469c49d7912a275c62e4d8997c60d3c60d4d8780f630d25b3c44116cd361666f8aea9b072b8c66e4d8195922b9a6bfcc451ae535f600789c30b9a327c6bdca1512462f0c6ab8d6e9a9f353c59b4d799906339c4918ce49aef236c46a88eb085135d64548a871146248c67489a69ae706ac59a84cd1ae32bcc6a94d6f942a30326b0cd61152535b645189a71abe22a46728acb13522c0458b84cd15e535ae6af88a919ca32046418b17135235a65788b011ab9359e48e891f1785359647a88f31ac72e1459f8d6192e62a3a484cb4b16822bc445488a3152e35466a88b1695332a64484856f0b0e049a484c90910f5357e5e48b789abb13345a04d5b947a33ea6acc92319ca320c50a8bc3181a355e3f78d289aab28f4105820119f62a745d04d539152228c4d74d5199d6248c5654d4f91ea23cc2208b1a9a9b353445588a9114633ac58b892d1256248c43d8acb159d353645588a3152e269c6a5c927124a2b3c43d4d499232168443b493d94f624f2559c8b114922aca4c4c05108161db4405856f042a1a542ec8988954b29944a58aa4971f297c5c74c4180a2102c3b6880b067631026a3c05108161db42b7804313112ede52d8a39176d2e565218b949a8b28145328329097530ae444860d007a30aa585c8f9021e1fac5854c2f87fe0a5c6174bf793ba1f741848bf6984322c4236825b1841350e4ee84cb0b922fda6a0c8f90d020f7c5854d3f8d02101c6174d3d8d0218fc04d4d3b91621a043938c209a7327740b98bf69a6f23e40408b0a9a6b23e42a68b0a9a6715a46174d31916219946104d2f9162033c6104d2d91620f146104ac794be291448c8a1d14ae16142088731158e08ea5bdca6516f534ae48f8a5904fd34a648f8a5901e1349e48f8a590aa9349654082089a472a040a34d21918a297c2f74d1f94f2255c0494d1d94d203ba68dca6701752c6646d8b1896c7236c5b14d1991aa29dc2294d1791aa29dc1704d1594d206a2689ca7911ae107a688ca7911ae1e12687ca5911361c5a686c8c514be20f2685c8c514be1302684ca0514ca12ea683c91f14b20faa682ca5d0be1340e532894b08bd3406532894b0f7133fe532894b02d133f653f831699f7287452f870c99f3297c50e823a99ef297c50e846699eb29dc4aa812499e7255453b860694db254453689590c9133c64a88a6d12b2089a509c89907fe121c5094cef80a2102c3b685871881286e4ec86810bfa286a676c8990d020cac5094be991be1a042fd8be8937f1c6c0bf89bf0a56173a5e4c71b137e2f2257ac2ef15ea0d4421e49ad85de26b405684be962f05b458b8518950f2a1c0b64b7996f205b2675c16d04d60b6a674c16d07a61142673c2310c9a14241fc49ab8462193431989aa937b08c428480fe96d32da413d499b866600e433386fc931f0ccc153898f13352dbe1998039131e170a572cae506652bae575833295ff0a9c20c8aff100a012a581c2a700722c0c1d04b15854e0f1c4cd4997932e0a9a56fcadf05360a9a5ecc11b03c62f643c980da936b26d40fe811a9653046c5948b149327264c2a181e296b7078c5ad8bd897a309242fc8bd106462dba570c2490cb226f45704b0184922c040794ce5805e14625c2cb85010d2c1658284b50831338e2f4841899c317e4426808a938f271c16885f896bb1d245ae81a6961f2c3c3a44cdf8f1e069a571cae3034d337601c83c70b85220601c87290df92d2e4408b4a91bb183440488dc99b7183441486c699b318341ae4cd78c1a0db266ac60d0d51334e261821092f3043c358897892c3043c23789609293043c1ee894899a3043c4384ccf87fe060c4b04ccd87fe03944a44a0f87fe191c5074ccb87fe0332664c3ff09c5331e1ff86f6998b0ffc15b4cc387fe0e2a660c3ff072132fe17b80a1141d32f617b82c299770bdc0fc4cb985ee084a65bc2f7012932d605581cc91ef1f7438a88f6919f1f743be88ce99671f740f74cb18fba2082657c7dd0ae132b63ee829e926b11b422c8934995711b40b08a0e995311b43d34be3863a00745f14ca7863a13244bc4c29863a0acc6144ca5863a192c49a4ca3863a055a650c31d0825327e18e8386993b153c35088dc97e7153c1738bf2915f153c0fb88ae9937153c15a86c69933153c35c4c978a9e0b7264ac54f0ec9324e2a785529923153c1ad4c8f8a9e108a646c4cb060623da5dfc4cb0ec22efa4e5c4cb0e56272a645c4cb10bd3226265858a990f132c3e34c858c9a08541444c838c9a0e341fc4c818c9a1fcc4d54ba9901615bc19d81269533202c2b78a99175131fe340877b12f131f6340800d12c128ce34087cb146531ee340848d129131e634082291269) (ReplayFast.packedGroup 6 0x1e746134e739b8e12f47394e8f9246296c5a48b41099a06ac6228bb315da27141a48b0d1676076c7098dd318863394747865f0ee639047464e8f969223ac70989231ba6310c6728a5b168213340d58c4517662bb44e28349161a2cec40981db172236b44c48e411cf53a366e784bd182d390653a8e4093132d245868b3b10262e446d688a7114a296c5a084cd03563114387857515da27141a48e1310b2253c486894d14e220fc3b18b450bca0f0c53e82cd131a29045e9800910ce2cb46618b1115fa304c6028b97142229445408d9919ee36f44c48a5d137e059c33c89989cf7371c73d4e8b89f216ac5d34e179c2e3032744c0fd187139d65a48dc91ce22c3459d85f31cea3a24448814517f13a265428b49168213340d58b0d16d2384c42c8dd3190a28546d38dad1d06246c32f8d3b0b8e2f82743c28f1add3a1668489e518dd3a0e5a48be1169a10347418be110ce270c51f869914e22d244758c4515da27141a48b0d16761c3c5e4895f12ba35bc41f8823168a2bd42f28db507853a0e34c8e131246374c6218ce5114e22946228bb3161a2cec3298aed138a0d2442c890d182e306c12a80c714f236644c589890ea606cc1408b4519c61ce42f2857d17f536d61f48dca9ceb33ac6218dd3112226a44918a97162e2c3459d85f31ced39ee00484bd1cf2305c6e1cd0104aa10e44c54e7986de10c44c54e1b82ba0742738caf113522a5c6ce8923162e33ac6218dd316922c3459d81150be62bb44e2834916a625444a68a851ce2296c70d8e791b8603d45388e4714ea0c545ef8b071cf6197c7138bd69cf72bec4dc8ce11cf606ac7408b869ce32a1457889a9152e36744918b1719d6310c6e98b49161a2da44a8894d190628547388da71cea246c32f8db504321dcc5eb4e279c4e305a740ca3d17a539fe5e98d01147a2b6473ecbcf160d39ee53a8a5b1b8e002273ccaf113522a5c4918b17161a2cec2f988911cef03d46134e7595da27141a48afb137233844e381ab170e2f845a6840d1cea29c403e8b450d3239ca73acb0d167617cc6ef4e739836305c3a98255131539c65a4889113522bc454b8d9d12462c5c5868b3b0be603d46134e6f968213340d58c451766265c4ba89771bd139b65a084cd035631145d9899712ea25dc7344e5d948a3972735c445063e2e9a6c6cd7f168a3632734c445063e37a2722c8a7114a393c5d689cf1c8937de6fb8e349c97229c4528e4b03a2273c6d14e6793522c3470a8b3b1766204c62281ab099a2d046ea8af1172239966758c829aff15ac1a489b916b62d146bf4e6392e2262a730c14f149a263272fcb0d1b4e2da272ec731169d391e45388a50be6076c7238c269c0725544ab8ae9187a389c7014e5b9ba603d42f98bf09cb327543208c649caf12645ce4cd194a203a46688c049ca324a47284df39352354c6ce8929132d24264dc89a916962e1c48481ab188a2ecc4cb89291be5395670a8e331681394e7098859188626f4675892912462bc46728e51915238d2727c9ff1805393619f8bda9647340c54e8dbc969f2c8c5a74e4b82ce2eb2724cdc3135d391e5d6888d1c8b059c0e84e439b5a2bc2720c33f086638fe2008bdb19c626344e886ff1406300271ec401131938ee4e88da29c7327f45848a8f003e268a6edce1310b2310c6ed8c849c6f24bc71ac997168238ce5d984cd1c6331140d549b594ee11dc63289d51369375e6218b411bad38865a9894f129a303c605882314fa3882717ca7708ee3194716c9d517b538ae5868b3b10262da444f89a9121a2b0c6218c83175227344fd888f18ca2c2447f8ba69c53157c5588c389c4f2adc2f64e258dba388e0cb8de89c432c1c4fc8d0c9c3f17cc44880f5184d38763a9898a9c0725444a68e029c37204c4d48ceb135e2e446414e199046382a70bca31180938565e38aed132d384e5e48b789c23265c5d94e0f80da2632706c445063e1cbc6b14e0b929e25345918c129c132d746238b3b1a9e2c345a08b49099a06ac6228bb3132e25d44bb8b669c0f223c5fc4e058a1a3802701cb3919c137fe5ae8c471bfe2cda700c9cd112e31926ffcb09151e065c5454dfd92a6253400485c7199a2a9c5168a2f14e537ee4ff811516ba257c4ae8d0b02ba337c0e88aeb1bf3273c44a830b18b937de4bb89751beb2da46f7cdef152535c64d48df1152d37ce6f9892f1ae2265a6f9c9a9152e2d045788df1962e22746ce4b3f967e2e146f7c8f1151d37b642c8ce7190637ae44e8ce49bd32a3c5454de7929e253460983f7181537964a7894d0b0a1cc46094de3968a378647585e50785377e07a8bf096472c8c67c4ddd96ba311c6a78dd89bb7248c5c88ce517922de26ecc92916762c345a08b4915bb13344cb8add035535ae5ae8c47135222a46af89091ad6353c67289fb0be6204c6218dd31a121e745f84caf995e37526ebcaf119d5375649189a9152e2c5c5a08af0995f26a45a08af119d6320c4fd8dc30b2e17ac6578b09032e2d626e9c90d1586351e5d4887910fa21fc6a34dd18016275a6e7c7731b8d37366758b4115e1372e5718ae49b93257c6c14dc79622330c4a7894d1702302c1438a109b8b27141a489b9136a2f6c6bfcd7f132d370e07a8bf09b8303d45fa4dbf89c2262a440cb5d12be337c4404b5d93722ed456f8bb31afd311e623895f16b9)))) (q (q (ReplayFast.packedGroup 6 0x103460b8a771c0231944ec8ca916922c344a9894d0e4229cc5498a510b562632654cbdb188a06ac2668b4115e233ac6b88c830a9228fc156893c9d6300dc5298d369d5f29d47388dc916922bb44e28349161a2cec0ed89b9135236b45c38af1035633ac6228bdb0bc206f44c68c83140627346014e2b96922c3459d8e711cb234cc4588dc915da27141a489b91352254c4a68dad16962e1c57881ab19d635c4622854917b638ac463cc831c0229dc589cc1716262bda715cb49161a2cec08a8aed16a6254c4a68a171d4f3a9c1f1840d14e6306c52983f518ad3a9e5738aa915f230cc5db86bf1cfb39f456b4d339ce222c46e48b4915da27141a48afb161a2cec2f989b9129e25446998ea719c2271c0d584cd1bae2d046e98e9f15e233ac6b8807d168a03f42768c3902862ac41a78c1b1c563a845c34e2b9ce237245a48b0d1676204c5b48e391d3a38aa753cd331ce222c444e8dc916922bb44e28349161a2cec2f98e131cb23a9c6fe8c431bae33942668b4b027606ac7508d01188a0e741f1813500122f6c19f894f12be25344ae8dc7181e302c5e68823185937f66e981451d3d2cae5958c1a9a6739c45a48aed138a0d2457d8b0d167617cc5388e9f1bae13340d58ce11ce222c45388ea716922c3459d85f31d3e375c5a58e13113a310c672813b1a0200245098ea107c613340d58c451296234c6e48aed138a0d244a9894d12ba225c72c8bdb11d60cfc57b8a770e42319469989eb1bfa231c6374e59912e3962753cb49161a369c5b44ebd912e234c409850d11de31944f589e718de039c6844e9f9c0e374a738cdc91ce23a7c7388dc916922bb44e2834915f62c3459d881303b62da44dc89a912a2253475e8a851ce237247538b1f16922c345b480b11d5636b47578401131a16ac4d184f9151d3abe5a4891714922c344ae8e8f04aa262c54985ab087226346808a410012219c5a68b9f185e2bf42068c351d5e306a75ecebd17aa39e44c68e391b5a2e1c57881ab19d6311467082a10cbe2f5c75882189d7b245c5a48aed138a0d2457d8951129a3af45a084cd1d5606ac6d68ce105423ad275ecb49122e248c5868b3b03b62da44d48a9716a62b9c4a8894d15e233ac58b8da71d7a0a8432f8bd70432157c55b8aa91952308474b8ca30bda30d451489d9144628545a58c17187601ec1e4847b190629d41e68d1f130a2e4c59989f515ad3af65a48b0d16d226a45788da719d6245c57689c506922bec4dc8b5319c206ac5c380b11d7a1a646418e3f160e28f45e98009173e161443b4ebd9692245c5248b0d12ba3a3c12a898b152610e4680800910ce2d342d58b9f185e2bf4206898d186a306c5208eae9d3f2a1474f4eb9958a306a74fcb49135236745788b0d16d202c474f8dad1d420e7475c8401131a16ac27c8ba69d7326a46ce8b49161a2cec08a8bc91c2621645c08de70b0a0ab453e8af519ce27fc6864ebb9d76152409d8eb918693aee5a48aed121a242c6258c4f173e2ab461a83c91a013ae654f8d009d6f1afc57a89f91b42020c6844eb58cbe2f5c759ce9704313ac648b8c2113b2286450a8bdb190609847484eaf858e26146668a2f164d3aae5a48b0d1b4e2da2756cab3182e28c40e98afd164d38fe5a48b0d167604544af895d1b6a2f7a753cb49161a2cec5b489a915e233ac7388ea71906369c4918a97162e245c6e481db13722d4c0588e3f03562e1c756897304aa3a5c7478aa51876215453a83cd1c8a347c583807b147a3aac61a4ead93522bc46758c8312462a5c58b88a7114a245c4c584391a0200245cf8df910ed3aae54f8bd29d4f37240588ea69d53261460d4ea7922e3a9c34c82ad13653a9e5a488eb161a2cec387895f12ba18845718ae501da05bc5e08d3911fa2a326edc70f022a0f0c1078d209d1f2a9460b4e3f924626a454b8af1162e229c45289171b922d2457689c506922c3459d81db188a2ecc6fc8b8d1c7e245c5358433016226ca71fca75067e38fa6fccb49161a2cec08a8b5312be25742c28b0713fe342c0ae8ae303a237e45724e9b9432031c5594e758d320ab45c64ea580f6050c5548c349ce337245a48b0d1c2621647388ea51b92384c42c8e751d3639c45a48b0d16d23a3c73c8da71b593a3e5a48e71161a2cec2f98e8f112205145fc4e9b937a374c4488b49161a2cec2f9814517f139d670988591cea26f46e9889116922c3459d85f3028a2fe2752cea516922bb44e2834915f62d0426681ab19c22c3459d85f312a2253448d865f1d363a545a48aed138a0d2457d8b41099a06ac670865f12362c3459d881312a225346ed8dad1cf23a5c10c8e989d37374c74d8b3904322d346108a29150a2d245868b691b4e2f4c6d64ea5937a374c7528e931d3e36b2752cb4915da27141a48afb168213340d58ce1161a2cec2f98b69121a242c4a8894d1d36369c6d68ea10432103459c83bd1526315c21c8d010b56171c4c68c7907ea100460d4e939d262da2751c3bd18ad3a865a48aed121a242c5a689350276340274fcb49161a369c5b44e9d851e263274dcc4514e21b4c5a2868917e13a663b98bd69d2f2d346108a2917a53a565a48aed138a0d2457d8b41099a06ac670865f12362c344a8894d142a34b46988cc1155a06e44b88a93032e2a145f08dac9d270dbc2188dee9d23280c6014e419a12) (q (ReplayFast.packedGroup 6 0x339464189fb1a122c246a2819701ae05343ce89bf1cde35941e18a3b11ae22ac45688db14fa2fac6fd8d7f15ea01ec4cf4dd988822cec6a78dd9161a2bc44408ceb162e392c4408917142a02c447b828f01ae2e12725cb9519061a8c66980b11c9627ec4948e05132e2ecc62281ab099a245c5a98ae714ea3a6c47b8dc51452276449b82610db62e1457f8ead04de30dc22e8ad698031a8c6698c0091ef2acc12a81971515267e6de8aa118692cbe49188b11c0a26a454b8b5315ce37cc58b8bb31ca21cd46228d09032e035c36e81ab13de27c44fc8d63099a2b5c583828f04161afc6b78b2f133d3a16475892316ba311c4d48a97112205147428d4f1bb22bc458b8dc10bd6065c36e88f69d0b28142f9881317ea1e743418e84995f394458b4d6b9ad6265c7198cae9b4305746d04b9593522a5c6758b171722320a70fca71125238145488997176631140d584cd124626a454b8df715e22c5c6758b3b102622c47298b5315ce2e4439a8c831a1227c44fc8ad7160e082c70f8dd3122e2e526b0cb69059211f46b04e9d942a0a3c55949fd924626a454b8a911c0a37dc5788b1719d62cec4098b910e6a320c6848a1513fa3a745594e2f925238145488997176631140d584cd124626a454b8df715e22c5c6758b3b10262d4c5738b910e6a320c68489ef13fa27c44fc898d15ae2c1c147820b0d7e35bc5978b989d5f08045d04def96d214e42708dee9b7f14e46df4e31899a2d147184e07935233ac6ce8c431c0d38e64de8dd29c531bec5374e059c0a2d245868e6b16d138b65cf8c30974f211c3cf8ba69a8329346a04e2b98520bb2628cba3175d329e5a48b0d1cd62da26fecaad1a613aee3448bf497ff094c5ff4d3399ca310a738c953129a28645288a729c0b2a147024ca999522da2702ce051ce222c46e48d330542246475d8b49161a2da46fe8af11b4e36b26fece051ce222c46e48d33054224645a48dfd14ea2bb45868b3b03b626a46758d710a922f7461a8a930b9a2e7c653804f07ea314452c85ab131a0a3c5d68c829c0b37f453a8b491ce237245868b3b03b638145a48dc91ce234cc7158e2d1c522bc44588b0d1676204c5b48951129a38e45a48dc91ce234cc7158e2d1c522bc45d98dfd14ea22c4450889f15da27141a48b0d1676076c709885912a225347578dad1d42086459c8e2f111e224c6e981d10b562634364828f19c632142e28bac9c732a4c1de89711672086431b8ea1161636b45268e391319381662281ab099a2d045788ceb08021a64748898c9d5f2d245868da716d138a64588b0d167617cc57689c50692253c4a8894d19d635c46218dd31d3e223c03e8e2f168a2ce407e84ed1c5138ae6fe8b491a6639c46e48aed138a0d245868b69167626a44a8894d1cb238ac6d38eaf1d56263452085e1051e2f4c5ed8009188a33040d58abd099a2a4c5a08e0516272bc47324eab96922c347458b689bfb37246998dfd054224645a48e7111622c345b48eab1b9234cc6fe82a1169239c44588b0d16d22cec4dc89a9162631140d584cd16822bc46758d711b4e2e1c5ee8a9311e238145478c8307ea3ae2755ce27077a3aec54988f1151e37e46b88af11d5636b26fcc54907ea30d460d8bd9955210326fecb491a6639c44588dc9161a2cec2f98aed138a0d245b489b91bfa2f646fe8b491a6639c4458889d1b922bb44e28349161a2da459d8e131c5a389c71783bd111e2a4c6e988f118862a3c6758ce507ea369c5788c1b1bf236b25eccc45035613346eb8b411ba63a7c578888f14e201f46b88e2714ee11dc63289d517b2369c07e8b871bf2306a703cdd3028a381a589cb49161a2cec7388e59112e34cc4588dc915da27141a4890d12a6242c4a68b131c5e2f6c3c68af707c603a455389350bda30741fa897914a7294c5854df99d421032713c951129a389c59c4e2d9a661dcc6e44dfd969234cc7388dc9161a2cec2f98dfd1bae13340d58c450ee62c4a715cb49161a2cec7388e591a6637242f98aed138a0d244d48e2b067e3722715cbdb188a06ac2668dd716823a7c578818d0d3233ac7008c829d2326a464189cd1d213ae675c8be096272c3459d8e59112e2bb44e2834912a625347178b1317b534ce5428e71116237245a48aed138a0d2457d8b0d1676076c4dc89a91a6638ac67089c7035613345a08af119d638b453a8df9170e3a840588ebb128e226471f8e7116922c3459d8b6913aa319453b822113462a4c5478d37149a13e44c64e3f97b617840de898d190627347484ca984c607d46f74df99c5a29d45a48aed138a0d2457d8e2b19c206ac2668b4115e233ac4e38e711b922c3459d881303b62da44d48e39131a17841478bdb190627546d14e2d9a6639c44588b4915da27141a48afb1c5633840d584cd16822bc46b889c71b922c3459d89b9016238b45a48b0d1b4e2da2716cb871d423aec20688991836305c1fa8a7718ae31943908e2c9c5734cc73888b11142227c6e48b49161a2cec57689c506922da44d48e591b4e38ac7578ea11bf202c46e44df99d76251c6fc8b49161a1784758898d0b562a4a6fccbdb188a06ac2668b4115e233ac6b88549027634040048b9f18661a646fc8c829c572d245868b3b16d239c46d38e59112e34cc52b88b11b922bb44e28349135238ac69980b11b9138ae7158ea107c6) (ReplayFast.packedGroup 6 0x2cae7028a7708ee2efc4ea8dc4957f2a147028e071146399c71b8af119d624bc5ae8c47166e23dc70889091352152448c8abf1c0a399c4848b691656381447b8e1112122f740cb8a929657369c4404abf961a220458d80d7032e1b741508bdd03b6358c09e8c3507ea013c6fc85cd185229d41478a59175a320a4fece051d0a399c4978add1c0e2d746238b3712123a7c2f98b1a9ccf38144848e0716ba311c59b8e851ae22bc44518e669c0f2d746238b371c0a3a144d48d9d15e2395470388811c0a19bc4844e0793523a146ce8af11c12076c7098859137a381447b8e1112a225347038a7113fa2afc54289fd125e381c53889a91d0a36745788e051212253c4a88e3700fa035c6bf8d6501fa13b461c840116552afe6e9854912322afa4fec9a91d0a36744fe8af095d325544ab8c3a9c2315ac1a48afb19c22ba47084e0793523a146ce8af11c12076c7098859137a23dc7028951129a381c4978e111d7a2a1470288f713523a146ce8e1310b2381c4978e1115e2382432981db1212253c4a88e3711ae236c06b8d6517d635fc07e84ed0da630e45d184bd1876306c23b8a75051e371471d8ce69d7b374c2a4891905422afe55f8c351d7a36ac2e64beb8d1217945f54e0793fa2bc247bc8f71c0a19bc48448ab915638da47bcb5d188e2cdc70289091636381447b81450e7224245388b5d188e2cdc7038af11caa220475b88a31ccd3ade5788e851c0a384c42c894f12a226f46e989fd125e35fc5e487e301fa30e40a18aa91c6e22ac4568eb69c0f381447b8739121217cc5388e85135233ac6ce8d711c0e24bc5978d7f0fc6231c72c8e05125e371408a89a9129e254407e833f18722e2c1038a77163a38047108c82918f22045868da716d13ade40981151d0a38144848e1310b226a46198eb70b0a339c6fd8af493fb3a1470289090ad60d2457d8d6d1ccd23de702890911ee2d746238b1b166d3af61fa8549186a17340278c2914b23814742892f1212384c42c89a9168213340d58c451766265c75e8a8501ae37e41478d649d7b339c5428df914ea2eb2725c9fb1a1123de702890911ee2d746238b371c9624bc7028ebd13fa38145ae8c47166e392c75e8e551d0a24bc56e870f102624244758e1310b226a44638dd30162285c6ff8e05125e02c459783a9168213340d58c451766265c4db8bc9022a35dc35f8da115e935de48c8877001e2c7470f49b7936e22546bb8699001638bc6e24dff99ce27ec6848d4516122a140cb80d714c626fc6b18bdd1bfe0fd40718401183636240e98a7f15fa0f0c53e8b96942f3814725892f12121c3c7428add118e374c0588b2f17920ea440988eb1c2621644d48549150a065c06b86dd1ac6285c67389fb1a1235140a689bf1cce0f0c51d88ab115a235446d8a7d1bf607c457a8899133d23de4408b0d1b4e2da2717c4771c5d36161f48d84942f15245e48813022a0a3c5238eb71279231e2f9889117f12cbe4978b2e9d7b2d746238b371c9617cc70289091d0a26a45788d9d1c0e24bc7028af11aa6265c5d98c450356133472c8dc519d604545ae8c47166e26a44a9894d1d7a152454280d70dba358c2f080b1142e231a717c2a1125e254c4a8894d15ee2e2c3a08b3107ea330455e8c589c9738144848e850ad60d2457d8d6d1ae22bc4733c1970dba39ba6b5c64113aa2efa597cd531c6927f64518e349bb3253c4a68dd89d4f2a446fb4aa1954233ea50bc92f16a6254c4a68a17037a3a9a6d1c8ab1c692b767098859137a375c4518adc980326a46758d9d18863a7a68fc3cd1a3d26d64aa899713693a1670289090cde2d746238b371c0a24247428c01163629c470289291c22246c4918e13135225444a681db1026368c48d8b691b4e220454289fc9b472c34440865f17ae086461089d9142a2e545788e5119ca320c5428e2714ea368a600ca8516ba311c59b8e0512122c6c5ae8c47166e38144848e851252384448d89231c2626a40ed8c01161a220432f8b2f1ca2339472d82191842276450a8d6b19060a847338e26963711040cb86dd1635399e53a8da29cb724a47088951129a1dcc5eb4b2f9c0a204c4588e53124626a454b8af1162e2e545978e5a9803204c5ae8c47166e248c4588e0515222da46008df715e22e546d38b2f110127f632f89fc980317cc7028e531ba626a454b8a911bee2bc46ef8b169c2315ac1a48afb137233844e38d731c213a165428e051d0a24226eac5851719387661d8abd1c3923660cb86dd16b135ae70288b11ca6374c4918929121215ac1a48afb1ad5387e4a7894d0ee6376634c8c0e9d0b2d746238b371c0a22c4729892312522d4c57389a9129e25447428dd3122e376453884f30e72387c6bf8b0d00f6220461a85cd10da2aa464f8b6d156210345378c390cd61bec39683391316095469d8c17145227645118a19142a29d42008dc51a5623644d0899715fe2ecc62281ab099a37547288ad715e227c40bd8ceb172a30046414dd98cde38144588e531d0a374c5ae8c47166e248c4d48a971bb238144588e531d0a374c48b88eb16ba311c59b8bc9124624a470989a91026194c3878e671026045470288b11ca63a146e9891716ba311c59b8bc91c9638144588e531d0a374c5b48e2f1b4e2202725cb0d11022cbc75b80b10d322e32733ce67172a220457880b11ca2))) (q (ReplayFast.packedGroup 6 0x257c4ae8bdf010a0fa4571898d13362f5432f8e8e9d67381472888a7114a236c48b89290e1e3a144d48b531d6600244338b9f165a2c444e18e9f1c0a394446d8917022a076c4d48b5318da236c48b8b5315ba2c1c46d891719323a1451f88db07ee35bc2b088eb1bb60b344c64c99855a21da636cc8318da3814728891712521c3c0ed8e8516a60d541fb8d7f1862179423d88eb0786356c53e8b071bce29d47224c6d90ee16146368b069d3f2c3444088eb016230d443b807b08f635fc2f283c314fa0ab46418dfb160e28f467b4eb3822a3a145a98a851cfd31b67228bdf1ab329d453e8de69c9329044c64e9b9d363712600ce711b892b7635f8b991a6711ec61848db9c0a37ac46d8d330b46374a6f5cc431ca637ac67588a31c6e2bc2699c8db16ba311c69985f30b2e353c7144d339c0a34cc497892315ba374c6008bf91c0a2bc44558e47111a074424c8bf09a67236c5ae8c47166e381470989a91bd6374c6998b5d188e2cdc72489a9152e17cc6ac85f31bbd356658b8bf91c0a2bc46d18889111a074424c8bf09c93353c7048e491c52165a699cd711a662bc44478e09159617cc6ef8ce49c932bc44588e489aab35546ac4e29888a0c7c5ac4a539c8a2c1a6c6c56b06923632699ce051bd6374c70989a91ae22bc470485f31a6637046cb4e7f9cfe2b9a6d1c9291b4533264a7895f129a25745888cc918162e041438c2c9d6b3a1473c8eb4936b0dbc2188b6691b73a1470289a912a2253454288db125e248c56e8dd3136a29c452981450276340400485c719822e8c5538b3914ee38a44408b0d1caa2cec5788ceb1b3a223c63289d5139a37146418531179a2a4c2d5898c936b381446d892f12462b746e988b3150a2d746238b371d0a26a44a8894d136a2cec7048b0d15e222046ce88a1111e31b47598e9f0276165c41b8d01192a325c64c8b2b00122d8c6608b390da635fc34485e517d62fb4482827d1a2131b646d892f1c0a2d7462389b51a9e265c5d98c45035613344918add1ba626a459b8e0915e2367444788d319d62cec586888108822a147428b5315ce254c4a68e1118da04ec2cb8837009a34046478cd30b8e219c55389c31ad637147488af714ee1c845df8a8b13d627644f089e7139a23bc5398c83177628ac60c8bb70346039c52c8d189c5329c44978e05077a31fc714807d1afd38a64a7895109da38a25d7c8a31c6d294e70281451c213ace702892f12462b746e989a91c122bc46ce888f19d611044a9894d1d6620dc0268b2b1ad6334c6e28e9115ee03a455385ed182e30743c683f514a62d9a759c9231c122bc46004d1998122b5a748ca750bc206f47488b84936b381446d892f12462b746e985f318022bc44558e4717f222340e8849917e1391e4568e369c071d3c0e84c6d9c0a236c497892315ba374c708889117f1236e5428b5d188e2cdc7028deb1ba6236c6368a711c0631b453888db1c0a37ac6e98a851d0a15ac1a48afb1c2626a44a8894d03b6391c54288db18da29c47028deb1ba626a454b89b51c0a2a146f58dd311b631b449485f314e23a144a78951115239444cb8bb3188a06ac2668d191d6a2204586807d062a35fc759836713162a4c21c86fb0b5634044c6800910ce29045d18cb915122ebc5378a790d22261423d8aff18d239da759ce85123625444a68eb3167126d658b8af11caa22040a28eb49c8f35b46b88af11caa22040a28e4719ca2b2c44789b49c072cec7048b0d15e222046b881451d6926d64da8b391c4e086453a8699169a37b45e989cd13de300a723c0f515e23814538856b06922bec7238e03132e2ecc62281ab099a2d02723c89d1c2621644d48a750d32391c6734c6981ea229c45281151d0a2d4c573888d03a20c14634867901062b5c6908c25160e34ac4118d549d6b3a1448d8951129a3ad268cce051bd6374c4488e7698db236c7028deb1ba626a454b8c6d150a2d746238b371a3211047048af11ae21dcc4d74c6d91022c3472a8b3b15e217cc6ef8b16935f197c48d88b1150a3a144a8894d1d2e3a3c10c84010d2e2e144b885ab151537f66fe8be09a3338146f58dd31c2626a42f98d190be638146f58dd31236197c4d7889117f1346674f8acb1bbe33924d7ce851c0a3acc72d48db91b638146f58dd31c2222447428a8516ba311c59b89a9152e26bc2208b3b1a9e38245868af1110235c458b88b1114e370407a85970bd620dc4c88c951966322464588eb1a322c642f283c314fa0b345c28a4117a6219c57e840118d9236e7028deb1ba605147084c6d9d0a29047028929132e2ecc62281ab099a2d4c5738b97180a29344c580e30e762b5c57f867902f6018c6364d1983e2136447f824b1a3137ae7098c431bd6394a4d7c3a90be638147088e13135234cc7298dd31122370467289af15962bc449488eb11aa265c5d98c45035613345a048d591aa236c0f849e593ca278c6374d339c2622746998e9e9d0b3a14702866f12113a167028e851cce24bc56e8e0711462d746238b3711ee38444848a85157e374c4fe888f14e22f7455f89fd14e2381c7028e851cce24bc56e8dd3111e242472f8b6916762a1470388a31c0a23dc708890912a225344da8b390abe18dc55b85ed18760fd46d58a8f12e239845854e5f9cbe22025eecb0d11022c6c06b81970dba26d46b184011c4d) (q (ReplayFast.packedGroup 6 0x384274dc8db1c0a3acc708891916ba311c59b8e131352257c4ae84111d36381446d8eb31c22104448c89a9152e2d4c75a8881161a395459d8af103b604546758b1717c6320c6518009173e21dc2c28b071c8a29d474f4ca39676045446d8b531a3e25f44c68b07010a2f7a74dcd7117922bc472a8e091102045473a8ded135e2bd46c28bde935f381470889191d0a24344858a3d0b0a36a643b8b9f1b522aae0048e051c2224647428951129a2e0c5d083c918aa30d44aa8aaa9d67381475989af1ae22bc472a8e9b09e6220274dcb5d188e2cdc4d78d7115e2382408a8e051caa2f247598a7111b6384c4d487391b1a2cac6f68e9b1c0a3acc39c8d8d14e2236c2c28ca300122e7c5d24ca39d0a28f45428bd29d372bd46fdcb5d12be25746c28bde96570ab434c8b81073a2aa45d2c07b186526be75984f3135d26ce4c68b0700da39124d7c8db122e3acc5388e8516ba311c59b8e0513522a5c4a8894d135e236c48b8eb314e23a14702811513662bc472a88811cf21ce46c68ba500122e7c03d8c34974b2f245d249b3822a076c46d89171d6629c470289a9152e2d4c4a7894d19d62c5c728862117c6320c4d98009173e2c4443b8585160e391453a8c0b14fa2f7a4d9ce051ca2076c46d8e8516a626cc53a8e45160e28f45958bd29367236c68f8e051ca2229c452891716a626cc2c28dfb160d26be2208b3b1c122c34578888119d62c5c73c89af19061ce474d8d8d17a6328c0048b4d0cbe33042068e1c9c6b24a44568e349bf704546fd8bdf161a02144c64be3922e3a1454289af97c20ab45604eb391b62d746238b371c0a26a454b8b531d6611046a78e0915e233ac6b88b17122e26bc5f189af11b62d746238b371d6638245788d71122e26a454b8b1719d6353c7428e0516a62abc4d78a7b11b62d746238b371d6638245788d71122e3a144a5895f142a28fc20883f71afa2e8400485c710ce2e7c63a8d3b1972270c5448cbd18622dac6b78bc308f60b1c67a8561105a355c4b989811a4633345108b32955f320c1fb8aaf1a3e00242e38b9f165a2a9c618847b1ab62c1c6008e451c520e0a557cb5d188e383459b4be397c6320c66a80090b8e2e7c55388770b0a2c1c73f8aaf1c8939fe53a8c0119912abe714838299ab236c5ae8c47166e347c5c2806d16a633544be8b069657252c51e85851a4b2e845c18bca99ab02147228bdf19aa13ea4bece85147a25f45e94be391b6245c74282ad10ee06145568a8517c130064948a7501a6300268fce85148236fc5e94d7d947e245c1e482011afa30c24d7c8db16ba311c59b8eb31c122bc46b8891713522a5c58b8ceb16762c342208881135e02c446d49af935e3a1458688811cf2236c48b8be100122e7c1568876935f320c74d89af1947245c7428e7917a600245cf8c35169a10341768ca310ce2bf465e8a891972171c4a5895f12ba347c1e4847b04be28b45178a211a7609544c58ea9080210cc0168d2b17c626846924ea999923aa45934e9b9d0a39e44948e0516a628f45208b07170a02145ef8cad0f42391453a82611d35347e48b8b9f186a0b1c03d8ccd1a7e25cc12a8d1e9d672d746238b371c0a15ac1a48afb1d662cac6b68d7115e237ce222831f1cdd2cae46d8eb31c0a384c4d48a97165639547288ce5162e37cc5ae8c471c0a368c72a8bc911b6045459b89a9150a38345d2800910ce2cb44e18aaf1d0a290415685611add2abe6418aaf15ea37ec4568e6c9be723ac5e489170e1e38145ae895f12ba37cc0048b9f174621dc51483c30b0a2ffa6f9cbc9022a2a145d24b2b9d6626a454b8af1162e2cac70288b115e237cc5d98c450356133445388a519d6236c48b811503b63a144d48b531cfe229c4528af119d6236c4d48b5300122e7c43b8585160e34cc6418dfb161a39ac5b44e7f9cfe36fc4be8e0f160d2fb64a8894d06ce25c434b4bff9b0a2bd26acc9bf1d5f28d47574aaf9d0a2d746238b371c1a290446d83f70e6233e24bec9171d0a287451e8ba117060f244c58c3512fa2aba699c2ad11b52cae70288b115e237cc5d98c450356133445388a519d604540ed8e8511b626a45a98b2b160e34cc5a988db15e233ac5958b07022a076c4d480091622356443389c30b8e236c48b87c11d0a381450a8a3f1a7629dc15683551ade363453a8bfe9ab3320c7228d5917bd34ce73f8dbf1c1f383c70288b11be62ecc62281ab099a3a145a98ae7147e2e845e78ad89c1f320c6fd8e451c1e2c3273fce851cfe2d4a595c9171d0a252c51e8b2b1d0a2e7c59683f71a66356a595c00917a62e845c183f717952e965788e8516ba257c4ae8bd313de28f451a89bf15ea1eb46c28bb09d6738147598d7115e239544408bc911b6243448588eb01622a145d285c7169a10345748c789a3f305c68f8c3a98db02146864a29929e254453f85e51b1a01ec5374ba59d0a2d744af895d17a627bc51e8af5174a337c5754eb39c0a3acc5788e55110223ac7028af111b6245c494870f16ba311c59b80b1145200245cf8b11186a01ec6bf85e507860b3453e8c6d188a2ecc4cb8de708023592636c1ab099a2d02514ce851cf2245c6808bd308720f24514898b186a09546364c9994c227d44df4c6d9a7621b2759c8b11c0a26a454b8ceb162e37cc5d98c45035613347594e9f91b6245c4588e8516ba) (ReplayFast.packedGroup 6 0x86474e87731d053a765f68a930b5626346548e9c9ce739ac6e44e839c0a384c5ae8c4713523a0c52d8d7f15e239cc7418d7f15e2296c7028e1313522d245768b0d138a2cec1a485f3168213340d58c4513121e2c29984d508f222446e48dad19ca2b2c7558145131a2fbc20086891d6639ea4c4cb491d0635fc5788b0d14b6381470988591ba6310c672889d0e4a032c4de8dad1b9239e475588eb131238f473d4e739bd62cdc72a8dd31c121e2c29984d508f222442f988811212339456589291c6a368c73c814517122fbc0e886891ba236346e2883f067e39ca694cbef0d123632759c83f1689370e73c8b4d1b863a5a6bfce0513522a5c6758b17188611e46e94e839c2626a47418d7f1d0637ac6e988911d66384c5ae8c4713522a5c6948b371caa382447581450be60ea446a8ad319ca2c5c6f9814516ba311c59b8e0911d62f244a7894d0d32328434c8e0513520dac6b58acb1486208c6b78b751bb132864848a8517c200245888dd91816208c53e8ca09a53224470289a9152e2bc46b88b170cc60f04484893911022c3459d81450be62b4a49cca3f142a29244ae86991cf22f8400485c710ce2d3465c89c315122bf42068c191836305c49c8255131634fc21c8ea9036626145178a251a522ccc27b8c7a9d0b068c4f24d6b96ba311c59b8e091caa2f2457a89f9140a22445ae895f12ba35ac66f88ed15d53a0e7598e051c2626a45a48b0d1d063a14741889116922c3459d85f317922da475989a9152e253c4a68eab11d6329c0a2898d1b9232a41478a4715a62c5c5788da71b5a2f4c0048b11181629f43988ca09d0b37b46418ceb19ca2bc433183c11b9236b473d84011d562632659cb4511b71a245f74e8396922c345b48e1310b2374c6218c8519d63394578889d168226f426681ab1d56329c4c68dc919523a0c6d38dac95df28044c64eb39c2626a47598a711c2621644d48b49161a2cec2f98aef14e22d245868ca71b922bb44e28349167617cc4d48a9711b622445698b1715e22d0426681ab188a20fc5a2868917dd236e5a48b0d194e3724755898d19522da470988591ba6310c6758ce515e222745a089bd099a06ac7418da71b592bbe6428c831ba633944488ad29d6737ac6e98d7f112229c45ae8c4713522a5c759889114e238145ae8c47117e198c5778881166e1d8c41f8d8d11b6381433188810782242451f889116a6394473c8bd310ce270c6b7882315a62c1c2f58cb311d6179453b83c291b735c45788e090be62fba759cb1715e22cdc72a8e09075223ac46a8df315e22d746238b371c1217cc538883f1b1a1a245f74d7f9bda320c6758ce51ca22bc26f9cdf311012bbe4488e05117e29c45868b3b0be62fba702ce0515de35fc7598bc91246236c5ae8c47166e3a1470988591352251472a8e09165e2ebc08a8ce7153e37ec57a49459d66236c2a48e0515de25144758d7f124626a45a9894f12a22bc46758d9d1906234c44b8e4f186a30cc4a38585160e27fc57b8009174635ac2208b3b161a29dc4a9873909e63634744888095ef3a14759813b150a340254fc549147a161455a8a9f186529de5ae895f12ba36126b5c8c5022a31bc0d18d0a9c9f3acc4978e0515e2354c4cb8bb3188a06ac26689a9124636745778ceb190627346bf8e8516a62b9c4a7895f129a25740078185163a32ec5568ab5147a290451a8b07185a2b5c6058a751c9e1e846568bce92a726a475989231b3a2bbc6758c83139a251444b88eb1afe24bc46d8b5d188e2cdc7428e0512a6253400485c7169a2e8c5538a2907861f546b58bbf1b8a29dc3fc850d15ee220454584311d612bbe6bf8eb31d0a236c2a48b7300122e7c1568c329943376c57a49459afe3acc4978e8511b638144af8e110276152448c8ab9186a25144b885cd10da06145cf8c7f19422bbc5568aab137628f451a89831a0a137a6bfc8db1c0a35fc2088e1097ff110418f8a8b088a25cc59e4d7f94e23acc5e48e8511b62d746238b371c0a257c4ae88eb07ee02c41aa8d8d027617946bf8af11caa3824440870f078629f45428e0d1a0229040048b2d19f22ffa6bfc8db1c0a0fdc7598923125e3a144d48d5319d6367444b8d7f0ff227546e28b6b190627346334d7f91b638141aa8d8d0bca02c44758a711d6624bc4408b0d16761c3c72c8d7f078637140048a7d059a2c446f384ab131935fe74288db1c0a0d546bf85e511d60f0c54282cd1c922f4a5b5ca3f16e62dc45b549d58ff2225c4ea8c679c52319a75ac6bf19f128364768a0c9d67236c5ae8c47166e381470989a912be25747598eb51bee35c45e48af11caa382408a89af15ea2b047028e1112323a14486890b1b512b065608dec9b5328fc1568da89bef3ad446d8e051d66384448c8e1316ba26a454b895f12ba2f246fb8b0d14a63acc46d8e051c22246475a8df7161a3a6c4d48b531ca22bc46758be3190625f45838dfb022a32b422087a119aa391400485c7154e39fa529cce5162e2bc46ee811517c625f46418af5158336145ef497d8b0a2b044be4df79d66236c7028e1112323ad474d89a9152e2d4c59d8a911bee076c5788ceb162e2f8c6418a5313522a447028df715e233ac46d8eb51d362cec0ed8a97162e2f8c6418b531a3e25f44d94a538012171c5cf8aa710ee39fc2c28a529d6b381446d8eb30822))))) (q (q (q (ReplayFast.packedGroup 6 0x35fe4338ba09bfb28f46fe48ff96762c32645c709191623fc68b4d5b8a66224c4ed89cd11a627fc6ad8bcf022632b46438bbf139617ac3d08c271afe300c34187091d2a2eea6adc9ff0a66224c43a89cd113a356c61386291a161dc46568c910f42343a74ac8e51a35356e4e6889d0b2e01346488cd31a1d367e4ff8d9e9bfb37f46ad4cfb99f637f61438cf6917f2ccc4d080891a55343e6018c370f8a343a536c5db037210fc5364e5193ea117461b4d3b923628643e78d3a91832cd45d58ad1152a384c6bc887a9b87370c6184e99923237746e1cb9f147e00245d04ddd882221da716ce2d001135fe4478c2717f21a0c36a89d313b6234c6458bbf1afe2eec4808d169cb7227459a8e5a96e32dc45e14d3d93be34f26c0cd8113712b3656689b89c272a5c6c08ce89cb72b345434b5587ea0dbc7514d7f85e2272a6a2c9f11a893a8e60d828b183937e62a48919054230d4554840d1bf23a8c60b49b999d2269a6bccd91159d2a666c88a989aeb2b346ba4d5f9abe216445488a31af13a0e7028e83137235fc5aa8af11cb626e45aa8929138a0d2457d8d7f15e23a0c7028e1312a225345a084cd0356338448d8ddd125227141a48afb168213340d58ce1123638144a8894d0e4a032c6d68dc91b86086474c4ddd99ca310c6e9878b09aa37246d68dc304321dcc5eb4e5b9bd6384472a8dd312361e2c26a88811212370c10c8e5a93733a0c7028e13135225444a689b91c0a384c4d4890d12162d245768b0d1bba2d245868b691d06384c4d48a9711822d245868b691ca222fc48d8e831c0a25444a68dfd1c2621646218c8519d63a545784dfd9ba60f046fe8dc304321dcc5eb4dfd935236b45788ceb14f6320a728ce6b1b9123066728b1719062bc474a8e6b1b9137766b88ded189e2bc45568ddd16922c347028e1310b222744de8dd30782198c4604ddd99ca310c5658dd30c160dac46049b99bd638446e989b91c22381470989a9152e2f246ee89291c0a26a44548e510782198c4cb8af112122ecc6758c45190606ac2668a851c2237f44408b0d1676045451f8a1512362d4c5738be10b8e219c69d89c315122bf41b3898b152610e42d5898d0ac235bc4118b07179e2b5c0718b97164e29f45128e791a4137766728b1719062bc450a8ddd1caa398c53d8e109cc7220415d8427121228fc731836713162e0c4338cb91386355457a8a77119926e66b88ded17922bc472a89b915e239545e48e111c0a25444a683c10cc624244408a3f16fd26e66728acb0c160dac4408909147e2dfe3b9869916fe2d741ce829316222d3455b8b831672255462a4b5d8d322bc45ae8c47166e382408a8e05129e257c4a6895d1bb2302c4118a7d15ea23146868d21119a278c0d1854519be31bc461c8e715d5233608a85f31bb63484466862917dd398e48d8951129a34ec69685c719822e0c73181b89cf329745994dfd942a246c32f8e791bf923066d68dc91d262f8245fce05117e230446188a7114a2d2457689c506922bec5868b3b0ca61ab408a85f31d0626e44d48b53138e33840d584cd16822bc46758c431906374c1e08663170e372451f8e9317a6219c4e186991ade208c583893914e220fc5f78b45119a232444685e51bb607440ca8bfb0282221a741ce0516ba311c7418c2114b635fc5788b371c1217cc5aa89291162246c7298c211afe2bc45a48b41099a06ac6228aed138a0d245868b5d188e2cdc70485f314b63a0c7028e1311362bc45a48e050e4a22f40658dad14aa372244dcce51886374c3c584d5112237246d68e930cbe295444d814517de222c442877303a23a346e88e4c9ca7394c72a8e351b46374c3c584d511222204484865f1cf205145f78aa51d2e08643b98e8d18762fb419f898b1b8a1d4c6e88e031b192d567028e1313522d547028e1310b2227423c8e3896ab33946218acb15d314cc6e94a5595e22c34749865f168213340d58c4515da27141a48b5d188e2cdc70481db14b61dcc7468a75067e10045ed898d13a2280c6114c219d06381470989a9152e30846f58dd314aa30846f58dd31d06381470989a915d23a0c6108deb1ba622445ae8c4716aa37ac6e98e05078224244d48e511236197c73c8af119d6320c51f8a151a76171c5e94b559ae22bc459b8e09028a17cc5694ae999ca320c53d8acb06d624243b98a85147e24344858bd30b8e2d342068ae918f1295652a88911c0a198c4408b0d167617cc0a28ad294ab339458b8c8315e2395444084270c162424565891b142a2f5469d83671316224470282bb084e24244758af116ba311c59b8e090be639545f78a55147e2e0c43389c3197200246628bc915e22d746238b371c121c3c08a84391aaa2bd453b8d0d1a420f0c4f28a5d14fe2d524ebc00b13ad355651f8e131352208c6aa4bd58b8e2a145f04a7b8cbe246c50a8d2d0ee61a6453d8bd5199130865a48b0d16d230847398b49161a2bb47418e051c2626a454b890d12163a747398b49028a22445868b3b0be62b4a74ecce5162e320c5788e9d16922bc45868b691236197c50a8d3b0b8e2a146d38be11b593a765658c4f06d62ab46d68e9317c130867358dc89567208c2b08e0a94f729ec34c8a15156539ce5a48b0d16d2384c42c8dd3190a39cc5a48dd318863a0c709885919ca22744de891b142a2c3453d865f1842) (ReplayFast.packedGroup 6 0x82c5a78c0f1b8a2b5c53e873114ea20b44c68aff141627dc31c8bfc979728f44a589231d06161448b8877030a2ab45c18bd317962e82575cbb516ae23044ae8aea988f2ed462388c1161e2d5a6bac92f16f224a46c94adf90b22de65e48b78976b2ed45d98c4515be35cc6ba487d90fa21e443f8cee99b32a545688dd093c32d9454c8bfb15f6278466c89e117f62bec5438ae71aba2bec58084cd150e2d9454c888d139e276c460888516ca343a442c88513ea2e744698e5b0a662d046228b071766272c51e839d163a2b6c64849cb939614cc46989f5111a273c4ed8a6b196617cc0ed8c65184e2fe4601808f0d061c24637890111ca345a659c53311a627d444689cf13b62d5c47f8cb311fe11045338bb311a627d44e789db10ea29ac2cb8837009a321c5df8cd31152300c6458a75016e02740d68d1b164a23946718cdf17760f9c0a8868304ea34546054cb39966309c3448683168a267453388e519be31c40a8874519a6302c53a8c02939731744e58c5f088223fc41b862b09ba32cc61386890d062d1446788e711d22b945928527004636025cecb01099a269c58b8b4115e133666778d0f150e2c0457384cd19b222146ae4cd99602133424c8cd9134e14cc4e68b9d1d2a334c0264cd9962e2d045784d179a2e346c66c83109b0322a46018ce314ea124c6054c9199220c6c6fe4885950e2b9c5a08885160d27865358b6515322fec57d889d08f203d44f08b65113a2fec57d8b011b022d9454c89cf08f22a840268cd31ca22bec58084cd168222744608bab188a323c44689cf154220dc4e585f311fe13740268cd3088211e44948b1512522ecc4e7889d16ae3a3c66f899d17262eb40c08da513de280c37f8bdb170a338c69d84ff07b2294425584651505323e4dc8ae7110a2c1a6c0cb871a1e36024f0ccef1a1e059c6c089b916022e1c57384cd16822c1c44289f50cf2216c4f0838309f6323c6498c9b17e626444cc88151bbe129468e49e1975a39444f08c090b0232c466d860d01a9336e4c88cdb007e31ac73b8ddf06b2232425283ef032a241c689488595ae2b64105888497572a545688d7910f52fee57d8bfb15f62eac6228e5315ce2a946ae8d6914312fee6408b01099a37345fd8c8316ca364457d8b01099a22745a08af119d6352a6b4c8a1114e35a46a84d5d95922c045c34a1994322a5c57d8d5d13fe2bec46088a5113a262c69881150ee232b422088ff191e1e8458084cd16822bc46ce8db100123abc56b845d0f5a30244f08e8f172534c66cf8bcf00a22d7c6208a0f188600246758eaf137e2bc250cca9713fe2bec46089cf1602133450c8115195a110447f8bfb0f4222745c98b4113162bc47478d9c94332bec58084cd152e2f3c5fd8afb1602133444e8b4115ae2bc47578d9d1b620022747c91b124e29d426e8b57161e2cdc7478bdb1432091c3e78d3b1a6234b469785c71982331c5988a6d183e25c45158b8312f13a3e48d8a7501a6098466e8b850ee6197c2c68e8e97f72c5c5a08af09abb2c5c5788b011ab934565358c93192e3454538843f17f62d12552cafb1ca62b9c5d58c4513fe297c5b28a991b222a944578b6515322a9457d8e5315ce36444608b01099a3a5c5f88b6515322a944ff8a5f179e343461b8a7d139e22345358aa108f22b5c41b804d1d5e321c4e58cd30012299c4718c0319862c4468d8a7501a633c43b98c10986f2d945a08af1162e343c4d34bf1970e2b22457ccef1a1e367c0ae8d8116021dc46568b87099a323c45787a10bd6126423c816717e230dc5d68c6114e227844e88a7514d22f6c1238c0915b22b5c51a8c91196e2c745088c0e981319e46044e978ee232b42f58aa1115d2a966ad8e5719dd30465088c109ca733a45438a97113a229c68789b89757396c59a8bab1c26343c6c04cf196de337447ec95b15c53a8e1fa8ea29763231408a88eb1b0a31bc0d18bb091df23bc47e8d429737245c5cd4d7f92320a8461a4ddd92323772711cb091c4535563928d54973728f42c28dfd17362aec1e48d7e96b724bc4cb8adf0a9204ec46288eb1b0a2eec13a83c30e722a145ad89bb01fa00245a68b9f198e2e8c2068c3319e230e40388c1a9cef11e473b49d3912a274c1b58e5318b92dc64eb8bda96a304ec5a88a3f16e1368e2d68c04927b295c0588699127939364768c6e9d77038475d4dd19af221ea746cd7910f5221651e8dfd1576324246dc0e111b5295639a8d098782342244dcb351c25394e2f9889718ca1be45fc4c21947e2e0a6e0c3c11b81221e2dd8b0c9b2f198c3058d96938f27cc4e348c39b0a376c66f88c297d729c421f8beb168924e61de8d40938f1eb45d84b7f83da09644e44e6380122e8c61c4cb394e210fc65948c1918231147318bb2917f2b5c56c8c9f993e2db445f48cd819601a46cb4d5599ca1f4c56548a998061f1461b4e638ad60d2457d8e63132e24c4499887b1af222a458084cc9317262c58084cc9af335e443f8ace9cc735345788b4116021332454ca971152228c44e8b41132e2bc44978b169153262c4cb88a9168239e65788d50931724a45798d9c9a1f249c4928d7910f539062f988131c8135466a88a969c5701f45f54b779c562dda648c86717412a8644680f508f2309a5f2c919082216145508be49d2b27d41758c369caf367c65685eb1cad)) (q (ReplayFast.packedGroup 6 0x2c4c4d489ff190633ac5788aa7168213340d58ea9022a253c4af894d0802302c60d8c1714fa348452e8e7112820fd449f80fd186a33f44a184de9ce330545bc89a9190627141a48ded19ca39c432f88a5114e366470d4ea9994e3722589c997176631140d584cd1625379e4948d0d14fa0fa45718de715ca100472a899b15e2399255ecbc90e1e076c556876f10ce2bf465c8a8900122c445a989a9129e25345838af5165e33ac5a48c83161a2d044978b69099a37240d58401188a302c60d8c1714fa2af475483f5130e26140d98ce3144a34ac64c4ce3982a2ecc7028401183627141a489a9152e3aa41fa81b314a22c5c6718bdb117a1b6c4e88c22957b305462280091982171c4e2834915f625444a68a8f18fe2af412a8ce11ae20d1447580fd07861ce45a24b59822a25d45978b49161a3aac4c64d3f888223fc6a78b49166e2cbc7048af119d6320c4ff892f125222043b88113177201ac69f8401170a13e45ac4d3f988e23fc59b8e0915e224bc4408bd3155a1dbc4338afd00122e7c2e3894b12ba306c60b8d3f188e23fc59b8e0915e224bc4408ceb1692353c70289a912be242c4ae8923127e2b2c6bf88d311722d6c7084d3f9ae2245c32f8255186a34fc5b382c71d5228bc66649579792259c4d48b4911fe2c3408a8e931bde37244ba8af51cc9259e5e48b531352259c62389a912be25744ab8c8319d62bc459b8e09022a25546d689f91b6a34324b3cb0715ea33ac6418caf1b5925566238b371c1204544848e5513f224a24abc95f12ba27fc4ab8115125234341f48ae315ca24246578e5515e1255e62388ff16922cdc4848e0915e232ba5acc5ab16b139964978e64962726a46e68c8292eb311c59b89a915de2c34494897513fe2c4a577caef18d925d660a8b49125228046b28997176631140d584cd168122d66238a4113de2d4c45a8c47148227bc59b8e09022a24a45868e551d56263245acaf1160e354c6368b0d12522cdc08a877108822e142d584f916b131b659d811518da2632494cb49165e29dc686492f9c0a26a403480cb1aa132be70289a90fa61c946a84e79935238140948069019636b473c4b2f979226a454b8b53160e2bd45978caf1ae125de4848d5596f238146aa89a895db37b45d78ce6941b21a45064c15988e2ed460a895f15da25dc4e0892f125235c45788b37169222d47364977988e24bc60a8aed166e2d24741897712ea255c4aa8967188e389459b4967921202c4542896718762b1459f49f799be2baa60acc15099a2d0457889f7126621f44988acf10f52fa62938be8982b30546ba8c4715da230459b84dd12ee25d457f8e6919b92bfe4998931197e311c57688c1150a2cdc57f84dd12ee25d44ac895712aa02640e98bd1188e2bb40e988c1150a21fc5808b3715fe17cc4bb897512ae255475d8c3d08022cfc6b98c47166e25dc4ba895712aa259c59f84011c4630f25e8cbd10ee630f459c840114ce149c59f8d8b15c93aee448883f1d76264a4b3c97712ea259a43fcb7910fe2bc44ce8933126224bc494887b18ee35e42e38d9b1b5a2a14740487f926627dc43e8931159e21ea562cac5181d26765e48933133a2bd44fb887d12622b3c43d499d988e2cdc4bb8975133a2de443f8c1515da23045ab8aff022a24cc498892f125221ec6ba8c771af211944fb8af1165224c4499887b1af227dc5788a47118230546ba8da3110a26fc57f8115179d2ca66f689ff1b46343466f8a7d172e19fc5e789be933b2cfc4ce88c091cb080468149db91c623944ed4e23988e2bb458088c1166e2bfc38784dd12ee25d45388e2311822d5c576895b19bd388e57288e7078639a466e883f0bca264a6d1cc4716f227dc5788aed166e137449789291b4633742c68dad1b36388a6d1cc47166e25dc4ba8e68910b24cc4988c7708ca31244428961149e368a442c67f09fe2e5a43fcc47166e25dc4ba887f167e22145948b79125e24a44ff8b050ac237b2582c933126221f4567887a96532f2457a893313ee21f44988acf10f52216623897712ea2bb44608b3710fe2cfc26e888508023372442cc151aea2214623897712ea2cdc43f8b3f126624c45788b41099a2c0457d84ab0ac2163c5948b0513ea2de457f81db125e24a46cb8ded13a222a24fac87d159e21ea6bacd75126624c46a3887a910b24cc4fb887d12622b3c43d487f97922304499893110f635e44fb8af5133b280457f811515da343413c899c9107273c62e49db93b604546868d2113d2278c0d18d39110631ba43cc115140234326b9c747133930566238c1515da230459b84dd12ee25d46b98b3f080221e466e49678b56259a677ca4319f130564608aed09ba21e460a8cdc90f3311c4ba89771cd22cda60ac0b112ae25544998931182a283c25e4e2592ee25d47124d73988e2cdc4bb89750b562a2c27c8a8e92cf2a2c27c8a8e964f2c9c4b38c04961f0fa46864e2395fe204c4bb897513f2388a4fbca97125e24a46f84aff988e25dc4ba8b67166d25a64b484de9b17239c5048d8a981f29042c68bd295332d9454c4b4f952e35745738ce89baf375c6e94b6b962a2c3426e4bcb9c2a2ecc62281ab099a39545788ceb11fe0bec5768bc71bd638145a98ae7161a26a44a7894d147a29c45e58d9d1ae204ec54f8ba11ba600242998b2d1622320c6fe882316d6) (q (ReplayFast.packedGroup 6 0x2ebc4df8bdf146a3abc67388670d3234fa6a9caf119d6354c4cb8bdf1766320c6228a3f16e606ac43384cd1512270c5db497592120dac6ce8af11c1204544ba4985930a30a26ebcbc71bae13340d58c451766265c6da8bc71bae13340d58c451766265c74189c11416372458688ff022a35bc5e38dd7099a06ac6228bb3132e3a0c4e08a0b1b922c344918e0513522e9c4c68561177a27fc5404bbd91fe04546864d6f9ade3a0c4e38d2915e226fc15e89231c0a28ec5de8e83138e34a457889bf057a38140f6806916962ff45428954977b26f46e984270f162d2c5fe8def12a935be4c68a011a19255668088671a7f2a244e18b6a9a533a0c4918e05135233ac6ce8c431a512dae35b8b6a97fb3a0c4918e0513522a066738adf1a53182c6e94ba7961a2e9c5b44a0b978e13340d58c451766265c47f8115161a36d45058401131a28046864a0b978e13340d58c451766265c3b98b0d1246255c5a58e931c4e3a841de840d18df3a8c62b4dd793823a0c4918e051352375c5a08af11b3a0dac63789a916822bc46758e05124636742998c830c1622e447f811516a62b9c09d8a3f16e600244338b111512270c50588ff022a2d4c573894f129a1dcc34c8bb714fa302a505cdc91c2a282c47f85f3161a29f46948561010a2632505c9c715ae1adc5b588ff05f62c3453a86930ac226945e1898d144628045058a6115022ff2637c9091b6a381449189a916822bc46ce88b911a623fc08a88c512be257469081a315c634fc6374b6b96d63062694c94f129a302c538843f1a5127064d48e831c26248c4e2834915f638145a98ae71c2233845a481ab11fe133408a8dd716822bc46758d9d0c1614cc1b58dc919062e1c51f8b730276219c54489c31b6a2ede34c89c715ae1adc5db8b6b94462dac4d049bb937627045a48b0d16d202c47358dc8938326a459789c113fe26ec4aa89ef140227cc6b78e15176631140d584cd16822bc46758c8316a62b9c56b8b0d12123abc43389c3177a26326b7cd6f14e236da6b7cd6f17fe2cda6b7c0b111012ef61fb8561177a35bc35b8d70938326ec4aa8b2f121202c41fb89a9129e257c4a6895d13822f1c4438b0d11b231b41f48a7d14822a145718bd3133600247368b1115e2304c675892f0ac2320a4e0c95f13822cdc53b8d0d022a2ffa46cc8ff022a34324aac955136a236405889ba91b322045868da716d125564dd8af112ae3954058866f110132be4d48ceb195e320a4ddc9bb12aa354c46c8a7b116a2cbc4dd895513522e345c08d71195e33ac64189b51232259c4a7895f129a25745868cbb14fa0fa40428be7131a2b8c1ce8a4713362be45b0893b187d32ee4dd88b5165e27e46864a7b937622d459789f912512e064d48caf19d6320c4da8d53165e27e45c0895f12ba0fa453d8cba9703343446cc8d90ee132ee571899a92ab26ec45a8b2f14ca25545784bb199ca2b2a5c6c9bb116a2cbc4fc8a0512ce26a44a7895f129a25745c6889917622bc46758caf188e320c0078cbb163a2e045f3856118592ec6708895f12ba395459b8e0917622ed245ac9bb16922c346d38b6892af2d245868da716d136d64af895d1b692a365a4801f029e2a324bcc90d1216061443b8c33122e152462749bb92ce2d4c4dd8b0715ea2cbc6d68c47030a2e7c556897912ae22d45e94979955a28fc55a8be1184235c44bc8917142a25fc6964c4790ee30cc48b8c46937726ec47f811512be25745c68899179e2b8c642890915ca0fa44738d0d1d0a3482642cb8d122e259c486890b190a30cc2a48d71194a2bc41768d58990b2e3448b8967129e24344af890b129a25742e6800f030a329458e8cbb155a04ec64249bb92ce253c4af894d12ba2d2459b8909137625744af88c31c0a0b544ae895f1b0a045468689ff14ae38146fa84a102020fec0db895d12be361408a8d0d13c627a469088c51c0a068c64e88e717ee2eec4ed85c1185526ee7048af1171a245c6b88549027630cc0078185163a32ec5568c8597ce2e0464289ba971b259c4a7895f129a257443b8b8d001e2c7465d8be7080a30b2642c5731859311e2a48d709b6f257c4ae88c2985722e46154967855a259a4dace05136a26a2668ca4719a22f326e5c95f12ba09e46e54bc99b7e2bb40e84b6b94ba34826fac2b1113a1b0a60acc151bea2daa5bccc1516d523365bc88cc9187230c5da4d9396f2364a6c2cd85176927064e08bb49bf330546fc4b5d97922d726e2cc151b8937b65bc8dec960730542b58b031b6e33724c7cc15131d266e4cd8bb49a9f353c6234adf95be321249acc151269312e60a8c4a994b30546524ce596f2339257acbc915e9313660a8c4c92f330544bc4c55982a315262ccc1518b1315e60a8c5698ff305463f4c4f982a313a4decadf137931e660a8c78962b305458a4ce795be339a59bcb37188d265e60a8996938b30544e24aed9352227c4528d509b7f26a445088a71aa125d64fc8d0c936b07b412c8d509a7f239c5724967988e2de456f89a912ce34fc4ab8b2f136a2bc459b8e551c1204544ba89291b7e27fc57649b5988e255c5978967135233ac64189ff125e26d46f78c6c936b2c344948881166e04544da4d3f988e26a445a8bd31a7e2ed408a8aad0ede00246658b11198a2e7c2e389a912be25745ac8abd1bce30544d489ff1abe) (ReplayFast.packedGroup 6 0x33dc6de84f718f630bc4b98a4d180e26546024e19950a38d45e38b0d16d2253c486890b129a386471a8b1f142602c458f8e3514262e7c5e38ced163e38d45868eab131a2c445e38a1308023792676ce5515e216146234e19989600247408e1919da15242c28c33001e2c745f38731131a3aac6d3890899db2c7c71a8ced0bae2c345b48da7114f2f1c58689091b5a3aac578898d15d21cc45d8c82319dd38665e38b0d16d2369c4848dad1d562bc44c68a4501621cc42008e1915d138d649189171d05329e6538dc89b7f36fc57889a91c6a2d245d88b0d1b4e2da25d8c9c5069236fc57889a91c6a2d245a084cd035631145d88b45114e22847238923137a39746e98b0d178e253c4a88dad147a222c2d18dc909da04ec07e8e931cc633fa445c8a11c8e248c4de8e5d1ba636fc5788b371c1217cc445888917dd2ec64508e47124626f472e8dd300fa2ec2726c9dd1c992ec66df8af11142391c49189bd1cba374c59b8e090be6222c4448bee914f36fc5788b371cba2284723892314e226f46e98e090be6222c4448bee9cbb39746df8af1135238d40588ca71b9139765e38dbf15e226a471a8b49161a3aac4c685851cb9391e7238e83114226a44538ce51596245c6df8af11c6a329c6e480b11bab37545e34e47935236fc5788e3516922c347238eab1319391e6df8af1135238d42008ca71b9138d645388a11c6a391c5d84e339aca2d044cb8e32965f242426a8ce69b8b371466f8a0d15d52f1e5e38b49165e26ec6f58dd3168623ac0a2895d12be36145a885f3177629dc4948d2117de00d44f24b51977625745e38b49165e257c6c28b5113762cdc7418b5315ce11046a78e09170a265c5788bb31a5227045748c4511022424523856103561634266892913e62b5c2748a3897772d0c4dd8bc7169237ac6e9814511d62574597895f1b0a231459b8a771d06248c4d4811502262ee4704806b009a2bc41e18d9d11a62eec1f08bee96a32d443b88c9d178e26ec59b8b51022a38245788bb9009a044c4af8b49165e27dc6f58dd314ee2d0c4768a091a860c2c5e4814517112d464af8bc716922cbc4fb8a011a1927de13c89f6978f26ec7418b5315ce2f1c47f8b0d022a2d4470a89bb16f637244ba8e831a522bc46d68b5115ea2a147538bfd17c22e9c4334e15965e385471b8bb315e231144e08ae9035624242668d0d140227cc56b84e9147e26346f78561147328e44338cfe9d4f3a0c4918e05121a3a9c5614ba791fe045458689c7137e13a451c8561174e26325bdca85161a2da45a888ff0e1e2d0c4dd8e83138a0d245a98b7b16a223fc5a189c50692257c4ae8dd7168213340d58c4512ae0cfc5ed8a0d15c62b924abcdd716822d4447f8115161a271c4df8957146a28ec5a58a8d1319255e6eb89571b5a2d4447f8115138e26fc1008d3f1bae2d0426681ab188a2d4447f870f168626ec4e2834912ae36b467f80091b8e29c441f8de296f72c1c57a8b4119d6270457484cd188636b40d58dd3147e3114475814517820f0c5478a7f0bca0fd45bd8b45001220fc6284d3f9bae2d045a888ff022a26ec7418699138e26fc15e8a3910ce2dcc4ab8b4a947328e469f4dd796a226ec741892315e2375a5b5c92316d52d465a888ff14ee2d0c4d489bb1d06384c4918e0516a6257c4ae8d53188a06ac2668b4115e22c1c6ce8d2913822ba45e488b7170e275c62e88e3134a354c62281ab099a2d045a98db5160d269670a8dc5134a266c5868e9314fa2c346688aee93372b8c4cd4d53978e26ec5d989971aa6348c5a089851b9234a46da8af49aa72f1c5d9899716a229f458688ff168626ec4e2834916a6354c5308bc71766265c4dd8b55178e2ecc4cb8a7d11fe045458689bb1d0628fc6e58bc71766265c5a88a7d161a23fc5a189c506921a646da8af517923aac4c68cd116e1372e6e48d2915e22bd46e5898d0ac22f4c43389c315fa30145188bcf18321adc4df4b55969627046da8af494c32d045788b071a522f246e58dc9131a275c34c8a609aa726ec5748db515e926165868e9312ae2d2a691cb531b6a2c1a530ccd117b53a9e034878b1d4d25d674189231c0a2434561842703da3a9a5a8c8ff0be629dc5a189bb16a229dc5a189bb12ea29846da8dea94c305146e94b5195ea33ac6218dd3028a2e225b5cea118dd29de5a189bb1d06248c702890d1586224445c8ea7937a351a4bacb0d12ea2bc46da8ea692eb23fc2f989bb19d6310c5c48dd295d33a0c4918e05135233ac6ce8c4315d2320a4e0ce83124638144d48ceb1b3a310c1b58dd2968726a44dd8e83124627141a48afb1c0a2d4c5a189bb13812d0e5838af5165e33ac6ce8d291692310c5a08dc9161a374c266853306d606ac6418dad19c23a4c7508c6f881a28fc3b98699168631ba6ebce051352367445b88b9169223fc08a895f12ba34840ae8ae317922b944ed8c5c93833a0c4e08dd716922cdc6f58dd312ea375c5a48deb1ba62cdc7418e0512be34a4213878b15e236b45fe8e0902762dcc51f811510ce0bb454489c3197a29dc4e389bf0d6e2dac2b08693105a2d4451189a114c211ec4c28d2292eb220453b89231c0a26a44ba8773124638144d48d53022a38245788ceb1b3a14cc6418699147e2dcc5a18aad16ce1dbc5aa4d5382762d4c57389a9138e354c09d89231352)))) (q (q (ReplayFast.packedGroup 6 0x37b474089769c233954732888112f22d246f58bc7129e24344858951158638444af8a71028a1ce46a38d8d00f6161461985cd156230e407e8ca492bf39545a48e1111d6399444089791bd62cdc4d4890d12be2b0c70582750bca0d146c68cdf15d6277446a8dbf1c0a234c45c88bb119e0a5419e8b1891ab36745788e0911aa22644488d4703b23a9451448d5875223547268a071cdd382e72a8b4912f239944408deb121a2b0c7058af11ae238dc72a8b4912f22bb470289a91c162bc46ce88b91c2223ac52b8ae9183a00245968cef19ae0f0a71bcd471bb32f1c2c28dd899df2f1c53e882319dd382e72a8b491c2223ac5e38e65110237ac59b8e0907521c3c1e18a7d059a38cc52284011c1616147418dd3112238da576c9a9113e22945768acb19ca22ac5784dd99bb22e6c65789089c6f235471b4cd794ae3a0c4598dbf1c0a1c3c29a87d509ae335c6a78c95191232d463188db11762c6658c81f09bb302c46ec8aa3188d2ace5e389a9175e38cc6738a451565399672a8b491bd62cdc7028e651d0634a46e98af1057638241d48dc5178e39545a48e6512ea24247538bfd122e39544af8a7f11ce337c5754a7f9caa2d24732897512123a9c5fe8e8316e600245d18b371a522bc4704870f1c0a37ac6e982bb129e25441e18a7f0bca3634276843f14dd371670888eb1122235471b4ab3978e1cc455949179046245a732cbc712f239545a48b371cca25e45e38dc5119a39545a48dc5178e25e4486890b150a19bc4848e811b863492466c8cd1cf2104454f4e6595e235c473289b51486242455a8009165a3ad43988e0c9a4b2ab46274dc59caa2d246e28e551692384459b8e09178e257c69286bf17aa2a9c48b8bcc9a4b2f1c51e8b371c1225e472a88cd156a00245968ba31a4a29f42c28cf89a4b2d2470884f311d61c3c1e185e514520d546c64dc58cde24225e6ce0d179a371248bcbc714fa33bc5968009150a3a024bcce551692248c74189790cde245c48449799caa248c7418881016239544408bc712463a0c2c28e551692248c7418979155a349448489231d0638d472a8b49166e39d46ea8caf08022bc4735c0d71c65370e35f8dc2919b38144d488cd1bd9370e09d89190a92370a692cbc7147a248c7418a491a4a3a0272acb0d16d239547358c4d12463a0c71a8bcb178e25444a689c505422f5c10c8aa90b0a21da4e2cc4d12463a0c5e58bc71352384c58689c506922bec67081ab099a2d045788e8b131a29146548e87135231345e589c506922bec67081ab099a2d0457889231d0638d45e38e1311fe204c5cf8b2d15ba2e5448b8b869d0f1b2c0048e81170e32bc35f8e869cd739ac6e44e8b961a3a2c5b44c4d9caa2f2c5868b691352384c4e2834915f631347418a131caa2c345b48cbd161a2da46d38b0d179639546268e271d063a4c7508b6b0432373a713ce831b5a2bc45748a8517962f1c3b986991046389c70f83bd05262c4463f84bd1d4532f67358dc8942733840d584cd16822bc469489c115d237245c38b7312963a4c00485c710ce284c65e8afd16ee2f1c5748a430e6233da5bbce8b1319373e5e38a3d1d0604ec5d08867197200245968951129a33ec3b98dcf041611ec59c8433005a341c5bb4c4d9caa2f2c5e389a9161a27141a48afb1c0a24344858c4d1caa2f2c4d48e13138a0d2457d8df919c206ac2668b4115e2390c6e48d551caa2f2c4e2834915f637e467081ab1c8637245868b691352384c4d18bc70d7e290c2a48b0d1d2624f24d1cda7170d35566578b9b170d31366b88c4d189e31e45788abb155a21b45a084cd0356338448c8add1bda23346aa8dc91b5a3a4c7404b9b978e02c454f4e43961a39ac5b44e659cca26a273cc9a91c0a39e46418ce719d607b47214df99caa2c345b48a851cd63a2c6e4898d080237e272acb0d16d239546d389089cab39545788bcb1c222e6c5e38a3d1caa2bc409d8ba100122e7c4d18ae90b0a37725cdce83122e35c24d1cbc7147a04ec5d08009165a2c345b4882319de1cc4745898c97972c345b48bcb1346263248bcbc7147a245c2c28b9b063611ec7168ba097972f2c4ca8ca71caa2bc45868bc7148a1cc42c28e0b19f215845968caf001224246f78e80979726546538e5515e22c7c5868b69178e3a0c5e589c115d2248c00485c710ce24245218a13197a2bf44a589a3131a37bc3988cf6934716ac4d184f9151d26564758b0d16d2265470c8eab165a2c446798bc711fe1c3c4e28349129e25345228731080233e4605882314e220fc57483c315e217947188b4099e73a2c4c64eab9c322c7c5e38b0d00122f2c755898d0e6233ca5e5ce5515e2307270cc9951c3223ac5e388ff0e1e2c340588dd50b0a39d42008877131a17347558ab11caa28a457883c3195e2f2c4844995963e2c3453e899514fa386458f8bc7161a2da450e895d165a2c446768eab131a2914654840119f633e46f284f710462ba45788c2f1d06248c5e38b0d1d5626345228b69149a30140028ea11b4e229a617cc2f199a369c4a58dac99db2c445968a7d178e2c345b48e5515e2369c1668909131a28f42008cf91bca208c574499599e60b344c64c1d9d0627045748b73121133ce2ea84bd0b062f1c5228ca90802382c6028585149a29447418c5512460fd46798c1c99ef2cb45e38a1d12ba) (q (ReplayFast.packedGroup 6 0x23d46d78b370882247c27c8b849be3395451e8a1d13720d2457d8d8319c225c448d8be11b1e252c6a38b01099a2d045788d4f0bae2cb46dd80091be2278448c8c7b1226110c6258d03123a24844bd8c52983739544dc834915f62cec58084cd1682337c60d8d41150d306e72a8a7d12362f846c78d4713720d2457d8d8319c22c042668b4115e22cdc6a78441147a36bc3cc85d7165a306c6dd8009170a37c45e189e11a060f245f24bc3966e14e42708b6697d325bc5278be8923f2cec3d28cde994b171c56a8915923a24845194be197c22dcc51f891b10ce0bb44e18915121e329448e891f17861a4c60c491590ce270c51f8915123a247c5e1869318312f865428be0922b39540048cc50b8e2cec51f894b13720d2457d8d8319c22c042668b41166e283c489891119be24545168a2318f625a44b88b670872058c26f879912da25ac5d18a86922b395459d89b906922bec0048a0f1226337c4888cc5160213345a089150872058c26f879912da25ac2d28ba3150d245672a8b3b13720d2457d8d8319c2252c0048a0f1226337c48889151982171c5b98a3f166e2d9c59e897118f628bc51089691d32230459d89b906922bec6c18ce1163e337c4338afd166e11041de897f19ba2c9c4338cb9138632546ab8d26992b1a4c5e14b27964e1e7c5c24e9989461dfc0dc4ba39caa10e4488891500122e8c5a68b7314e22b9c48d89b906922bec6c18ce1188a2c042668de91d3225e45868771192a325c5b18a8518b629e45f58a6f1c562d124b4c8671512002466282010b4a25a45994b739caa36ec2e38b72923739546a389b906922bec6c18ce1166e249c4928d0f1b62246c65f8b4f0012285472a89b906922bec58084cd16822924543892314e22b9c6a38d0f169e360c6708c4515e233ac6f48a191905285650a8c211a5e0d9c5b34a499caa26e41a48afb1a8e343c5a78927124a36c40048c491b06338448d8a49166e287451e8ba11706110c5b389711291306e3a38da49a830fa46d24d8f9caa26e41a48afb160213345a08af119d6363c64189c894e333a46ca8a971a1d2b860a88cde9a8f2c6c59b49799caa26e41a48afb160213345a08af119d6310c54c8e0512f224b46a3887a9b07395454a8ad111363a324c7ca91131d36e66dc88c0952323045488db89b4b230459d8da5163e2b924dccb3b1a9e2de2543cb0719d22a5c5438d0f137126ae4d58c831a1d220644f88a51aa1240e72a8a8514fa25cc27f84050b5a337c5b48a8f1206111436e88811b062b845208bd3199e0022570ce5519be39941a48afb16761c3c4758d5d15ce2b841e18c4514e21ce45a28d4104aa365407e8c1b199e12f26a0cd41128e305c5ec8d869a8335042f68c169b07360c460488189fe337c732834915f62cec3878a7d110213fc66f897316d22a3c59d870f11d629f45e085ad09fe337c2028a7d14e205142798a0d11f225cc5488b15164a2a3c57184ff09f22d5a506c34919be2cec57188c11caa2a645728cdd141a384c59a8c4517b61c846f549a99caa2c02702cdf1153137ae60b840d169a303a440ce5511d60f0c0a28b4f153139965718a91162925e6495892515e72bcc6f84cd99caa2cd47098cd891f723ec5b38b36950f2c1c5438ce9125a24ac54b8e8c9aa3354468789a7162e2726496892b1d1937466a88dd11a1e27226b2cdd11a1e36526d2cb3b12b6337a6f4ce551676353c5bc834915f635a45b24dd1925a24ac6e84db9963e36e466f48f592e62cf459b48f3982a23cc47a8de896af2d5c6d2898d1aca2de2586cbcf15ad3ad65218eb498832d7c6204d3d924234f266fcb57161a337a58fcb0d09b921e613c88789d330ab474c4d0f96ca343a47ec489172d37c66f88a969343247c49089a0931f2c5447e898e9c232a1c4dc8b41160d2a1e44e8b41160e2a1a5abcb57118339544604dbd90ce2bf46024a37946e36f272ace55163e38425a4c5ab170939567088e55169225e473288811bd62cdc70289a9129e25446c68e5512f22d246f58b371c0a17945618e831ba62ba457889091c2239547328881169237ac2f28ac31ba62ba43b98e83178e00246608b1116ba373a484c90909aa035c5594d8d9b1a1b4c5588e831ba62ba407e84ed15e230e45d7814317462d3425e8bc7121213546738a8501ae306c1478e3295d339545a48e831c2239944408ae9183a27041768b4d121236ac1b78c6e9b5736ac2188c6e95872b0c7088e551cca22044bc8b49054224344688e0915e237646b84bc7978e28f409d8ba09c13395473288811c220a8448c8b49166e382438783c3059a38cc2008dd4921b2464486890b12a225343ac8ab90432152449a4ac3978e384472a8e6511022d246f58b37121a25444a68ac314e22cac73a8b2b14e2384472a8e65110225e45a48deb1c0a26a44a7895115623a0c6e980fd09da30e40a1861f040e2d3455b8b1d183a2d745788dcf175e2cba73acd8d00fa351c48c85851cea375443b840110da061455b8aad16721f847408909195e39ac5784ab1978e26a44a78951129a01ec48c8d870b9a21b4007818515622adc55d8aad14de30e459c872d01fa06845cc8dec965729c45e38e111caa39944408979169237ac4d4894f121a254456181450e72351c6c6807b12322cac2c28d491baa17340c28ab1155a30e407e80dd1bdb) (ReplayFast.packedGroup 6 0x2bc46754db3914636cc57d8349162a1b740cb89d69b67310c6758af116822c04266492d914624b46d9834916f235845814db3988633ac5788b41099a2bec580492d988624b46d68b41099a2c0457d8349160622c46c98db31162364c5b98adf14062734034806d180536ce5ab8a41146636ca496caf119d533ee51e879919f525ce4b98af095cf2b9c674497392e62d0244ac4451129378639c8de0968f1b5c2328c05180e19b45a34e059c0a24b44958a969c0b38144938925152d225618f89d69b7b13345a08af098af2cb42ea8adb1436315c4608b84941f13846de8a0e959b05445c24a05940a2e1c5664d95832e1b744eb49f19b2a27c2622c89518892b465688dc09a1b226c6864b0d91362c32587c89b161d39367268a8a9107220c545487990f22a2a4edc9db1515271e44d89c694ab365452a4e419c822a2a6cfc89b1b3d2f3e44d8bce9c9736547254ddb9bb62a2a72cce5915152a5644d8bce98bb31745454d399a722a2a5edcbdb18892c266ca8b0899c3338454a4b45968a3112746ce8d172527b64f68a8a95a72b445694d2191363482469c89b1a19300e7468c0297f32b445fc4bf595a22fd262ac3e9131d2fa62d68be893a7274c5454c45988a2a524ebcb1f16d22a4c5474db3801236cc09d89d718a92b364698acc9a83249c4928c76966719fc5994a1b949a07d4602491d923a286c4938c76994b29346034d9590262a2a44dc11515153a360ed8a8a95a317cc5454a0f948213845e94eaf9b6200247574c0d965a00242708bd29b6714e46d94a3f947e2f4a5cfcb9f123a30325cfcb9f141e30c6487891118612cde56b8d5d06d635124b9cb0109992a4e4b98a929bc32a2c3878de091e723cc59b4b3f967e2cda6b1cd63166d275e2708d0291cb28d447248959516225444189d713b62f6c4c78348952b2a54568889b1d192a5e5d4887a99d333a454b8d0f1b292c8e1008b2292c7258c65248c18912098c5cb4b919516204c5c84d0b951604546854e7d95ce2a2c08a8e7c91d72c0467484cd15ce39f65a08e7c9a8f28ec0718c06946724b44958a0e9677244c4878c7a9bfb28f46fe831b1a052e167328cde91eb13fc7328cde9a132d04545811515ce2c1c4e38ad69a8b2a2c4098d4493e327c40cf8d08953b28f46d98a9d1b5d2a2e59b8441151623d45c28b3b151623d451987d51a8e23ac58f8a4d118235045e084f3150a33744818401180a2c6c6078a70970b13e45c24d41951623045268b3b11ea2c7c2228cdd1a822c6c6078a7095172cec58f8b3708822a2c2d58b851372246c2008e55166e2d9c58d8bb9000a29c45a68d6493730c7c66e4bb99caa2cec5cb848919bd350672a8a7d08023012460cb1b13de23046a08bb894672cec58f8a3319ba2c6c4dc834915f62cdc2208a851a9e23ec27c8b85149a2f0c53e8d4111822cf46ae89ad080226c46024bc39a9e110459d8b3709f22e145428b1f1466337458d8bc3181e29c259ecb1b11822934607840118092f0e48d88fb178627bc52684011809303e0028b4d181d353e5428b3b163e28cc66e8b1b13720d2459b8d471a9e110459e8c8d0b562e146d288ef1676337c2448a7d0802363c5cb48ef91de21a466c8a71188a29045ed891b14a22d226c7c00514e22d346b24b4994e235942008dbc9467353c222831f19192c6e58d8b369cab2cdc13181f516cd2a1e5228dae9acb29046d94a7193720d2457d8d5d169e29c25e1c8f5166e11045dc84f917092ee647a86dd13720d2457d8bb9178635745a78ae71ac92ee65dc88f50dba246c52688f5150e29144d88e5518092a1e4dc834915f62c042668b41150d23064dc834915f629045228d5d135926c652289b906922bec2ea8005165a2d344d88ae71aba37f418d8d029cab2cec58f8401088a337248dcb3b123535a672a8d6899e333c44604b4f9caa2d3a6aece551ab92fee72a8bfa9137395444d4dbb9caa36ea655ce55195536c672a8db096df2dbc4604cbf9caa32fa66eccdd11812c0672a8b0096fb39545be4c7d9caa31f2667ce55199d258672a8960989339546244ae595ca2302507ce55141d31de72a8c76977323042208b3b166e23d427c8b85068a351c4758b1f17720f0c2798cdd03ea230472a8b3b163e351c47588f5068a2ee41e184f319ba2cdc58d844109f22e144dc834915f610044818a331aba2d3c538cae7139229c2519ca4d148230140028b4d17a52ee60358bb91a1934f669e8a32923713fc66f4d479caa26e41a48afb1a8e246c5a48d5d169e2b9c6cac9c91b292d264608b3b163e2d2466e8441166e363c18f8a8a96932cec59b8d8f16ce10e42208a8b06de2d24680886715fa337c2d58b85080223f25a4cb3b166e363c2208a8b19be13fc5a44d8f9b1e230459d88f5163e2cdc2208a41170a306c72a8a2b144e26e41a48afb1b0633845f08b01099a2d046f88a87110224644b8894b054210c41de8d35173e33341638c3498371e7c66e4d8f9caa230459d89b906922bec58084cd1682246c5f08d8f183637c45438a1f0ee2360c670897111ea2c7c59b8d4f088237a42e38a851c5213e466e8939170937a65428bd2943f27fc6864ca5943e3292440ce551236363c6a389b906922bec6c18ce1160213345a08af1110233ac6218de91a9e25e45fd88b31aa2356c72b8c409be32cec6f88cdf147a))) (q (ReplayFast.packedGroup 6 0x28046864bf991ba021456448dd9592035c46e4a5594aa35445fc888f1c81237646e8b071aba2a1446f8e8100122cb467d8a4c91bb2b242d584f911b92b265648daf13f327e436e8197161e237646e8a9118e536be6d78d5c95932a146d78b0115922c1c5c38a1d1ac626345808a051b5e2b245b48b86931b26345708c07160d358e50e8d63160e29146708919158e1614208847b171d358e5808daf1592358c5c34c07960213345a08af1180e320c52186bf1d6a2cb455d8b210d96003c6184c0793f6301c5848d6c980f1c946034c319862359c6244a05940a1e9466f4a05940a2bc458084cd168128165808daf15922e1c5028d45148a26f464186bf1d6a175c5968dbb0d9617545bf8e17163d351658084cd1a8a2b5c522820b146e175c17c8b2d1b761b2c2ea8cdd14b62e443378e4b1aa2298c07388971cb2327c7268bdb144a33c42f08c0499bb320c35f866f1c2e365466e4e17851e385a5b4cb690dba2a3c0cb8a929ac71b740cb8d62937b2e446034a1d960236bc5648b87143a1b740cb8d62943b2c1c6d78a1d137a2c045648b87099a2d045788e05028a224250ecdaf0e6226f458084cd168228745788ae6912322445688d5113a60dac5fa8b64943b33845228a1d146e175c17c8b2d16da17545278c7d0cfe28ec6524a4f9b76293c4b78d471676292c63f4ae796022b245c384cd1c0a2b5c57389f11aa132966528c7e9adb065c6b14daf9b5e35b44518d9d139136be5428daf1b720fa4520898d19be2c042668daf14be271c6848ad911ca28d467f85a5155a00242e38867167e331454489a118ee244c5e2891108ae25c45a28de119c124462e38c771222243c1768a3512962b5463d8b7d144225a26dcca411b7133fe6dd84e90b8e33fa520ca85148236bc5798a6514fa23844718a3f19d529f65328daf15e629f44de8b01099a28fc6418d651b3e2a645b284ab188933ae4de8b01099a33ac64189ff118a297c54a8d9f1a162d9452e89cf1106232c44989ed134e277c44d88bf05da23926b2c9ff160213346708d9f1aca2a645b28a750802273c5a08c031d1a2dbc57880691aa129966d78b01099a29045798a7d14ca22946418561161a239400485c710ce2bf45cb4a659b5e2c042668a4119d62bcc53e8a6519c2275c54a856115f52a6654a8afa914b2c042668b4115e22292579caf3147e2a646414d6592b6359251fca41147e0ab42b0800910ce270c5cf4a9993fe3432579c9bd160213345208ceb15e62a6469088d313ce27cc446815d16c927ce58084cd1482234c4ff8c8313e6252c2b08ad915f6340c4b184ff15c62b92446c88d13b6317257dca4115b2340c00485c710ce2bf45cb4d6195f635826cecafb12e63672702c89f1c092b9e5738afb166d34266848ce89cfb39f4674489b95f6226c47549a995f626a2586cb0d15cd2d3e57d8b4e9abb2bec6ae8ae693af275c5fd48bf917e2b9a5edc9d717b5338657d8ce09753227c5d44b0195f62c026b6cafb1ad92d164eb8b4496cb2d9444f8c4095af2b5c5734ad995b22b9a583cafb19d22c042668b41160d36be5428ce915f62c042668daf15f62c042668a4119d638445918a870f4a333c7404a879646237c5438e809b5f26345a08b071b5e054466f4b1f963e33726d7ca3d131a337c6d78b2d00123a02667c8df14992a1e0048b2d150e333a591cb230f4a212c5718ae496472904591894b169a00147408a1d0012171c5968a871762333c5cb8a4f0956247469e4a4d999e0022641cafb160213345268c829acb2fa46b24a4d96822bc25cbcc05172e29345278c7f0912333a6dcc98d1b71227e57d889e96cb2d9457dcafb13af275c1a44d65949e171c52088e51aca2d1a5fcc3c106d63542675cdbb0b8e2f4a452c8a519d6310c5fc4b3b9a822cec48a8c7893af275c5428db316ae23d45208dfd170a33ec54e85d7181a31fa6fecdfd16f22da44eb8db316ae290447a8a851cca2a6c6fe8b151b662d5c47a89d7150a293460a8d6510ce225457e896516052a6e54d8c15151e11145818401141d2a6e5208d6509122a6a6fecdfd15ea35326d9cdfd1b662b344eb8a3d1696275c51e8a85165a00245e94b4b9b5e2e126d9caf51b65275e4eb8b4b01ae2d5c5c289d7169637f447a866f1b2a2c0c58a84011a9a2bd45228c57150d275e6748a851bfa2d045788b0713ae2e145ab87a5148a2a1c59685d511e6100458188951a9a2c525fcce05028a22445fc8ad31ba1275e4eb8d4d1629275e27c85ab13ad37f66fe88e7131d37f64c78dfd13d2315469c89db1bb62e146fe89ef10f22d5c47a8c550eea2c0c2008cab02ba3482479cb85172e30142448a4d11e532ae655805116be001465f88c1143631626fecc551a1921e643c898e969b2d3456d8dfc9b6713e42d589d71a9a2c52603c7d31aa12fd624c8bf495372a6c6034dd18a663542564cac915cd227e44f8b010999227e4528b4115e12296452889f1ba126f66d989bc96cb35a45b24c8399d626ac6418c81113a272458b4a3b8b4a351c51d8599144a2cca4b2c4011181258e4b28962955b219c5448009198a2ab40b185a5178a26846274db3988636cc1a48afb1ac136ce6218ceb1b662bc46d689bf188633ac6d98af11b5a228c4968b791d262f4c2e388b11b76364a4dfcaf1146a28f44df8bcf15e9358658084cd1682) (q (ReplayFast.packedGroup 2 0x21ec6b089a9168226ac57889fb14a92496492892717f235042eb8c491762054401189609b7b2c046de8d50935324944d48ba9099a37346214d0f97f22c042668d0f147a297c7578e7c947b2c1c6878a3d150a2fe46d8800917a5343e5fc8b4f1a1d22c64588bf8924b24945fc4927924e2fe65fc8ac911ba) (ReplayFast.packedGroup 1 0xd0f13f2249c5838d0f17f2320c5c888b11b792fe65fc8d410bae36c4365850114862e6435f820b1af5249e58389271162343c58084cd124a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000200040180050000004200060440000000040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000200040180050000004200060440000000040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  exact peel_all [8,34,47,48,58,66,102,106,113,114,129,134,160,162,175,176,186,201,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b51,b53,b56,b57,b64,b67,b80,b81,b87,b88,b93,b100,b117,b120,b121]) rfl
