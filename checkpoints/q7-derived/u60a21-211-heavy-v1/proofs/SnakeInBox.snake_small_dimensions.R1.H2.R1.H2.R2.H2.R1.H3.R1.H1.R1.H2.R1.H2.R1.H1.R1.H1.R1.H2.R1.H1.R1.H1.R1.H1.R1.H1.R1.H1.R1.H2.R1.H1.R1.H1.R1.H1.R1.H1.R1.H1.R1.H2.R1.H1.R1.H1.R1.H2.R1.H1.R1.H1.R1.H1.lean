import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 67626072694811)) (leaf 48934106603603)) (.fork (leaf 47834058006599) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70922862534689)) (leaf 118209782210711)) (.fork (leaf 62127843385361) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4440501)) (leaf 122608365592731)) (.fork (leaf 53008689) (leaf 4440549))) (.fork (.fork (leaf 4342099) (leaf 68725718491165)) (.fork (leaf 4538783) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 127005338443943)) (leaf 127008023060679)) (.fork (leaf 4522423) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4309357) (leaf 4555257)) (leaf 4309293)) (.fork (leaf 4243835) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 140203907735783)) (leaf 55056939)) (.fork (leaf 4374813) (leaf 4473271))) (.fork (.fork (leaf 69827243728991) (leaf 475322802985)) (.fork (leaf 139100905971885) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 454113813233)) (leaf 66526426865737)) (.fork (leaf 812149115309177476872504115208) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 980510172086854270676569718796)) (leaf 1129071441495734758279361364040)) (.fork (leaf 583) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58039191)) (leaf 66526426882133)) (.fork (leaf 4235779) (leaf 120406925860891))) (.fork (.fork (leaf 40132468775) (leaf 452771472107)) (.fork (leaf 940910596906454227163330347068) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 577)) (leaf 4260161)) (.fork (leaf 127008828317795) (leaf 136904298930389))) (.fork (.fork (leaf 43756789853) (leaf 106115691372703)) (.fork (leaf 871577492225609516479488393248) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 633)) (leaf 70926889394241)) (.fork (leaf 631) (leaf 47782756376))) (.fork (.fork (leaf 130307497500845) (leaf 4473289)) (.fork (leaf 53778831) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4538849)) (leaf 134702322458677)) (.fork (leaf 105014032031895) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4292893) (leaf 1262776220732490710621275799678)) (leaf 1138976170883411369896696709196)) (.fork (leaf 458543538941) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 812149115899509319876720754696)) (leaf 140200686117039)) (.fork (leaf 45636067449) (leaf 4334095))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 990414902064898750246649135120)) (.fork (leaf 4309265) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 457335431929)) (leaf 4530727)) (.fork (leaf 68725718556701) (leaf 4522489))) (.fork (.fork (leaf 62127843418129) (leaf 35736342700049)) (.fork (leaf 48934106505241) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 54843921)) (leaf 599)) (.fork (leaf 4309329) (leaf 51132995575837))) (.fork (.fork (leaf 53565813) (leaf 66524279119913)) (.fork (leaf 135804250415255) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4292973)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44535388905489) (leaf 44025258081))) (.fork (.fork (.fork (leaf 435992208065) (leaf 112705378295877)) (leaf 4522465)) (.fork (leaf 55073325) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440525)) (leaf 53332689952847)) (.fork (leaf 1005271995260933923337441165334) (leaf 62127843418185))) (.fork (.fork (leaf 119307280507017) (leaf 4456919)) (.fork (leaf 434515632827) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 55040553)) (leaf 121510330736837)) (.fork (leaf 140204578660475) (leaf 4456929))) (.fork (.fork (leaf 140203773452463) (leaf 1124119076506712518494186946630)) (.fork (leaf 455456154355) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 99517815234611)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4227417) (leaf 124808731320451))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 42414448713)) (.fork (leaf 52229017165851) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243741)) (leaf 95111849811981)) (.fork (leaf 623) (leaf 56498907))) (.fork (.fork (.fork (leaf 470893077275) (leaf 931005867666333557036501762104)) (leaf 31339772813337)) (.fork (leaf 70927023611969) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332287234073)) (leaf 123709622509769)) (.fork (leaf 66526426865689) (leaf 41743278143))) (.fork (.fork (leaf 122) (leaf 1109271653573446052925511303232)) (.fork (leaf 80823433846787) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 96211495673871)) (leaf 35737953542169)) (.fork (leaf 55528894341157) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 24740957888517)) (.fork (leaf 101716973494325) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4309347)) (leaf 4325755)) (.fork (leaf 29138736029701) (leaf 4538829))) (.fork (.fork (leaf 42682916941) (leaf 127008023109831)) (.fork (leaf 53331750395977) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53221707)) (leaf 57730333810761)) (.fork (leaf 106115691372719) (leaf 4227433))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4243805)) (leaf 14844816416771)) (.fork (leaf 30238247673863) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 43433863536647)) (leaf 653)) (.fork (leaf 693292364427837485998026178580) (leaf 56335047))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 18143888220177)) (.fork (leaf 55401045) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56875785)) (leaf 58384685)) (.fork (leaf 1247920940039705221736103870584) (leaf 139104127590573))) (.fork (.fork (leaf 25841275035655) (leaf 4506063)) (.fork (leaf 473846227747) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 66528305913909)) (leaf 871577492225609516479488393296)) (.fork (leaf 68727597867061) (leaf 226))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4358465)) (.fork (leaf 57645927) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4440571)) (leaf 35736342749201)) (.fork (leaf 62125695672361) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4563499) (leaf 458677773053)) (leaf 4358451)) (.fork (leaf 112711552868493) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 113810124972175)) (leaf 127005875314855)) (.fork (leaf 44535523123217) (leaf 12645390409731))) (.fork (.fork (leaf 55531042021381) (leaf 4325717)) (.fork (leaf 54532587) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 85221748859011)) (leaf 4325661)) (.fork (leaf 4440475) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 140204578889951) (leaf 35737416605713)) (.fork (leaf 4506055) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 34637770743847)) (leaf 112707257376845)) (.fork (leaf 70927023825015) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 123709622493337) (leaf 68725987057741)) (.fork (leaf 457066963705) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 673482905652448238364382052364)) (leaf 4555181)) (.fork (leaf 96214716899367) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4407727) (leaf 4407779)) (leaf 831958574674898568059919368264)) (.fork (leaf 58384761) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 99509896421429)) (leaf 4571547)) (.fork (leaf 53332555767837) (leaf 4260121))) (.fork (.fork (leaf 44535523156041) (leaf 4342113)) (.fork (leaf 35737416605737) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 68727732084829)) (leaf 629)) (.fork (leaf 117111747322053) (leaf 4243757))) (.fork (.fork (leaf 48453926946) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 132507057823917)) (leaf 4440493)) (.fork (leaf 53331750035473) (leaf 134702322327605))) (.fork (.fork (leaf 4292909) (leaf 66528306044981)) (.fork (leaf 464718308107) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 119311307448473)) (leaf 58384717)) (.fork (leaf 42334217707533) (leaf 4276553))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 54499815)) (leaf 25839664226311)) (.fork (leaf 58399683) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53025075)) (leaf 39035280089091)) (.fork (leaf 4374789) (leaf 55417431))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538755)) (.fork (leaf 4243763) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53332287348821)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4571529) (leaf 4243813))) (.fork (.fork (.fork (leaf 4456857) (leaf 58384767)) (leaf 4522389)) (.fork (leaf 55530505150469) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 464584073995)) (leaf 1049843277800734667185996464168)) (.fork (leaf 120406926319643) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 135805190037703) (leaf 4235779)) (.fork (leaf 54303183) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 625)) (leaf 123710025179351)) (.fork (leaf 461496689413) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 51809779796) (leaf 473711993635)) (leaf 87421577486363)) (.fork (leaf 59928820162629) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4555261)) (leaf 55958169)) (.fork (leaf 4489725) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 112706183635021) (leaf 65424633258007)) (.fork (leaf 1119166712108040132263515553860) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4563499)) (leaf 4276521)) (.fork (leaf 137997233119323) (leaf 51129237069837))) (.fork (.fork (leaf 94018647187587) (leaf 113811198828687)) (.fork (leaf 4440461) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 437468783299)) (leaf 56138415)) (.fork (leaf 437334549187) (leaf 4211027))) (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 4506061) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325753)) (leaf 139103322218701)) (.fork (leaf 21441483431939) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70926889590881)) (leaf 470758843163)) (.fork (leaf 655) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 106115557138605)) (leaf 445254361817)) (.fork (leaf 443643552467) (leaf 87421577519247))) (.fork (.fork (leaf 4391269) (leaf 1247920940039705221737177612408)) (.fork (leaf 792339658304644129070137081888) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571575)) (leaf 136904298930377)) (.fork (leaf 4530727) (leaf 58384765))) (.fork (.fork (leaf 476933612333) (leaf 57269049)) (.fork (leaf 1163737994057491022556762914902) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 836910939368709853920291733522)) (leaf 123709890928845)) (.fork (leaf 4588027) (leaf 99513654517813))) (.fork (.fork (leaf 67626206978075) (leaf 4424141)) (.fork (leaf 54494462076) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4424089)) (leaf 136905775440087)) (.fork (leaf 100617059377319) (leaf 442032743119))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4489665)) (leaf 732911280207620468745741565960)) (.fork (leaf 4497955) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 57629541)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 125906229502117))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1010224360840251973481186525208)) (.fork (leaf 822053845287203943693542785036) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384737)) (leaf 47833655336967)) (.fork (leaf 4522451) (leaf 4260217))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4522391)) (.fork (leaf 35737953558581) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 51129505521691)) (leaf 140204444672231)) (.fork (leaf 18143888236565) (leaf 116008879808643))) (.fork (.fork (leaf 58384665) (leaf 110512261177481)) (.fork (leaf 132507192058031) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 14844950634499)) (leaf 124808194449539)) (.fork (leaf 53205321) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 11545744547843)) (leaf 970605442699177659059233914888)) (.fork (leaf 16079734143533146123) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473303)) (leaf 461765157637)) (.fork (leaf 4407767) (leaf 53188935))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 48185458718)) (.fork (leaf 132507057627309) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4342041)) (leaf 439079592649)) (.fork (leaf 136905641205941) (leaf 451160662759))) (.fork (.fork (leaf 54352341) (leaf 1178595087991454503742496538716)) (.fork (leaf 138003407855771) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4374849)) (leaf 4571537)) (.fork (leaf 4325697) (leaf 139104933028021))) (.fork (.fork (leaf 140202833862871) (leaf 55777923)) (.fork (leaf 58186665) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 21442020302851)) (leaf 45501833335)) (.fork (leaf 444985893593) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4227381)) (leaf 46440415236)) (.fork (leaf 48856629288) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 66524279119897)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 54319569))) (.fork (.fork (leaf 4456959) (leaf 66526963769417)) (.fork (leaf 4522421) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 46734412161093)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58384725) (leaf 4342033))) (.fork (.fork (leaf 4571523) (leaf 96218744414255)) (.fork (leaf 139105067245805) (leaf 4391277)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4571567)) (leaf 4505997)) (.fork (leaf 4407711) (leaf 4473299))) (.fork (.fork (leaf 4489697) (leaf 1158778375661147563935220793428)) (.fork (leaf 68725718556749) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4342039)) (leaf 4309253)) (.fork (leaf 4227457) (leaf 4522487))) (.fork (.fork (.fork (leaf 4260137) (leaf 657)) (leaf 89620063739907)) (.fork (leaf 99517816021045) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53331750412305)) (leaf 4399639)) (.fork (leaf 124805644050563) (leaf 4587991))) (.fork (.fork (leaf 4538769) (leaf 125907840344261)) (.fork (leaf 58384647) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 139104664461493)) (leaf 45631544647683)) (.fork (leaf 99515801968661) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4571543) (leaf 56351433)) (.fork (leaf 458812007165) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 70927023824991)) (leaf 96218475782191)) (.fork (leaf 118208171548823) (leaf 4407707))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4440451)) (.fork (leaf 645) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4538831)) (leaf 4587989)) (.fork (leaf 4473239) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 140204577906811)) (leaf 72018749874179)) (.fork (leaf 4555177) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 18144022454287)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 54628696190))) (.fork (.fork (leaf 96210421899303) (leaf 96217938927759)) (.fork (leaf 812149115899509316028228730888) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 125908377215173)) (leaf 436126442177)) (.fork (leaf 14844279480323) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136905641074869)) (.fork (leaf 68727329169461) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 4260113)) (leaf 4473301)) (.fork (leaf 1188499817268455153417153937504) (leaf 432904823479))) (.fork (.fork (leaf 4276503) (leaf 1228113899115955196763739390064)) (.fork (leaf 4391267) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4374835)) (leaf 1247920940039705215139034103928)) (.fork (leaf 453979579121) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 53598585) (leaf 1188490447982663666200514658400)) (leaf 455590388467)) (.fork (leaf 4473335) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 5021876)) (leaf 469282267927)) (.fork (leaf 57105189) (leaf 4440469))) (.fork (.fork (leaf 4424185) (leaf 38655893521)) (.fork (leaf 4342105) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 58219437)) (leaf 1005271996146377638875499642902)) (.fork (leaf 647) (leaf 4456897))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4473257)) (leaf 4268551)) (.fork (leaf 4555201) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 120406926254107)) (leaf 4456953)) (.fork (leaf 4456905) (leaf 43354087511))) (.fork (.fork (leaf 53017886822) (leaf 4522493)) (.fork (leaf 5014110) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 42334217674757)) (leaf 4588031)) (.fork (leaf 1010214688548219814063071363096) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4325757) (leaf 53975463)) (leaf 139104127393965)) (.fork (leaf 101716972740661) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4268551)) (leaf 85214231765019)) (.fork (leaf 53332690018391) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 138003407790235) (leaf 5021748)) (.fork (leaf 4210967) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 99509359386645)) (leaf 4588001)) (.fork (leaf 990414902064898750246514917392) (leaf 89619526868995))) (.fork (.fork (leaf 4407775) (leaf 5218911)) (.fork (leaf 35738356211759) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 110512261243017)) (leaf 85218258313243)) (.fork (leaf 110511187435657) (leaf 54893079))) (.fork (.fork (leaf 56548065) (leaf 56711925)) (.fork (leaf 29140078370853) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4227369)) (leaf 40669405231)) (.fork (leaf 469013799703) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 135804116066455)) (leaf 4456945)) (.fork (leaf 136901614297269) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1010224360840251973481320742936)) (leaf 1188499817268446144018875940960)) (.fork (leaf 69823216672815) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4571585) (leaf 55024167)) (.fork (leaf 80814775779332) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 44535522664463)) (leaf 53332555767885)) (.fork (leaf 575) (leaf 4456873))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 122606218076311)) (.fork (leaf 4432411) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 137997098901595)) (leaf 4358453)) (.fork (leaf 58384693) (leaf 38521659407))) (.fork (.fork (leaf 4424177) (leaf 53746059)) (.fork (leaf 62129453998121) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 16084304263614980227)) (leaf 53331750412361)) (.fork (leaf 1242966761957119472988094644342) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 56924943)) (leaf 54680061)) (.fork (leaf 935920755438411884356153589818) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 69827109511223)) (leaf 134705544077493)) (.fork (leaf 31339638497305) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 136901614280873) (leaf 62129722466349)) (.fork (leaf 35736342732817) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1247920940039705221737177874552)) (leaf 51944013910)) (.fork (leaf 95115071037453) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4538779) (leaf 15976151900248694787)) (.fork (leaf 635) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 119311441666201)) (leaf 53331750412365)) (.fork (leaf 123709622509721) (leaf 50467438656))) (.fork (.fork (leaf 4276601) (leaf 4522461)) (.fork (leaf 4587977) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 87421577420827)) (leaf 70926889607285)) (.fork (leaf 1178595087991454503741959667804) (leaf 4227345))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 7129)) (leaf 123710025162911)) (.fork (leaf 85214097530891) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 62125695688749)) (leaf 4473241)) (.fork (leaf 35737416622125) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4571561) (leaf 57731139264581)) (.fork (leaf 1129071441495703231432567619656) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 70927023808609)) (leaf 140202833862815)) (.fork (leaf 4587981) (leaf 4424081))) (.fork (.fork (leaf 106115691307167) (leaf 41877512257)) (.fork (leaf 4325725) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 47380054034)) (leaf 4596271)) (.fork (leaf 4243811) (leaf 66528440148023))) (.fork (.fork (leaf 31339772813353) (leaf 57731139051561)) (.fork (leaf 99517413531813) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 469148033815)) (leaf 56171187)) (.fork (leaf 70927023349823) (leaf 55990941))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 585)) (leaf 125909315919971)) (.fork (leaf 4424129) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 643)) (leaf 111610833232003)) (.fork (leaf 66527500738601) (leaf 5014111))) (.fork (.fork (leaf 66526426882073) (leaf 467805692693)) (.fork (leaf 24740152582149) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1109271653573455062323789299776)) (leaf 4522491)) (.fork (leaf 1049843277800734667185862017064) (leaf 463107498759))) (.fork (.fork (leaf 139104664330421) (leaf 476799378221)) (.fork (leaf 1059748007188411278803332268172) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 1228113899115955198962762645616)) (leaf 671)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243797))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4374825)) (.fork (leaf 4407731) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4358445)) (leaf 57088803)) (.fork (leaf 123709622509781) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 54696447) (leaf 106115288703129)) (leaf 136903762026697)) (.fork (leaf 53959077) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 443777786579)) (leaf 58383297)) (.fork (leaf 136905775308983) (leaf 26941055115281))) (.fork (.fork (leaf 4506083) (leaf 742796666782183246296282071052)) (.fork (leaf 732911281978543928618877485064) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 30239724216359)) (leaf 120407194820635)) (.fork (leaf 464852542219) (leaf 64328208916533))) (.fork (.fork (leaf 70927023808577) (leaf 4260225)) (.fork (leaf 48933703852101) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 1158785629363652716749034913876)) (leaf 4227333)) (.fork (leaf 52212482138) (leaf 140203907735759))) (.fork (.fork (leaf 107211712913411) (leaf 136903761928345)) (.fork (leaf 4456887) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 445120127705)) (leaf 4440573)) (.fork (leaf 4276505) (leaf 39192829977))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4456849)) (leaf 58384669)) (.fork (leaf 130) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4465183)) (leaf 56892171)) (.fork (leaf 99509359501333) (leaf 66527500509225))) (.fork (.fork (leaf 139105067245789) (leaf 681)) (.fork (leaf 68726792233005) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 48934106112023)) (leaf 4210999)) (.fork (leaf 50601672770) (leaf 4260119))) (.fork (.fork (leaf 55530505183301) (leaf 85221614641283)) (.fork (leaf 121509793341517) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 56515293)) (leaf 139105067180253)) (.fork (leaf 105015642808479) (leaf 69825498701903))) (.fork (.fork (leaf 4243837) (leaf 4243789)) (.fork (leaf 46732801122309) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 107212249784323)) (leaf 98)) (.fork (leaf 4571573) (leaf 4571545))) (.fork (.fork (.fork (leaf 4506097) (leaf 732911281978543932467369508872)) (leaf 1084509830362490931463398277174)) (.fork (leaf 96218744217647) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 35736342732825)) (leaf 851768033450251791294591041608)) (.fork (leaf 131403384741935) (leaf 24740957921293))) (.fork (.fork (leaf 58384741) (leaf 132507191861423)) (.fork (leaf 123709622493385) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 140204578889967)) (leaf 639)) (.fork (leaf 53795217) (leaf 55530236715013))) (.fork (.fork (leaf 56367819) (leaf 55433817)) (.fork (leaf 4506001) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 29139004465157)) (leaf 250)) (.fork (leaf 464449839883) (leaf 29140078338053))) (.fork (.fork (leaf 55614063) (leaf 693292364427729395758477246472)) (.fork (leaf 4407759) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1178586625400023222798062420060)) (leaf 70926620958785)) (.fork (leaf 673482905652448238364382035976) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 55450203) (leaf 103916265447477)) (leaf 463241732871)) (.fork (leaf 56908557) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 693292363247137775041065943048)) (leaf 101717107974313)) (.fork (leaf 4211071) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 57056031) (leaf 139103053717709)) (.fork (leaf 4309317) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4522395)) (leaf 4391289)) (.fork (leaf 4243795) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 53926305) (leaf 54335955)) (.fork (leaf 4260215) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 112713163448397)) (leaf 136901614280857)) (.fork (leaf 121509793800269) (leaf 58384719))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 47245819920)) (.fork (leaf 827006209981051255601953816590) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 72019286745091)) (leaf 52822711)) (.fork (leaf 851768033450251791294590943256) (leaf 54483429))) (.fork (.fork (.fork (leaf 4227393) (leaf 85218258296859)) (leaf 67626341195803)) (.fork (leaf 4522463) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 1143928535577249675705230868558) (leaf 57252663))) (.fork (.fork (leaf 49796268086) (leaf 172)) (.fork (leaf 4424161) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 649)) (leaf 955748349207967563039883952259)) (.fork (leaf 140203907735727) (leaf 70925010083873))) (.fork (.fork (leaf 48934106603593) (leaf 1064700371882249584611865968782)) (.fork (leaf 85214231748619) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 58384705)) (leaf 18144022437905)) (.fork (leaf 1158785629363652716749034520660) (leaf 4505987))) (.fork (.fork (leaf 4325683) (leaf 69827109511255)) (.fork (leaf 4407703) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 461630923525)) (leaf 58006419)) (.fork (leaf 58203051) (leaf 57826173))) (.fork (.fork (.fork (leaf 57285435) (leaf 55531042086981)) (leaf 4301323)) (.fork (leaf 4424105) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53332555702301)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 96210421866511))) (.fork (.fork (leaf 44964896879) (leaf 460288582399)) (.fork (leaf 66526426767385) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 72018481422339)) (leaf 454248047345)) (.fork (leaf 70926889607261) (leaf 58384657))) (.fork (.fork (leaf 59930162520133) (leaf 55827081)) (.fork (leaf 970605443289509498214958530568) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1129071441495734758279226654792)) (leaf 473980461859)) (.fork (leaf 4538777) (leaf 452637237995))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53401953)) (.fork (leaf 1015176725534081272640691126410) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 46574649350)) (leaf 98416693764227)) (.fork (leaf 53330676293661) (leaf 133))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53332287348761)) (leaf 53582199)) (.fork (leaf 119307280507029) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 68726792429613)) (leaf 673482905652376172523805573128)) (.fork (leaf 56187573) (leaf 53328528777233))) (.fork (.fork (leaf 95111044505613) (leaf 127008828055651)) (.fork (leaf 56531679) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 15971647750865510403)) (leaf 1138976170883411369896697167948)) (.fork (leaf 57662313) (leaf 139105066262651))) (.fork (.fork (leaf 4587983) (leaf 435857973953)) (.fork (leaf 105015105871919) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 125909316690019)) (leaf 452368769771)) (.fork (leaf 4358441) (leaf 4440499))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 43085619283)) (.fork (leaf 4301323) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 62126769446957)) (leaf 443509318355)) (.fork (leaf 4489679) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 138003542139035)) (leaf 792339655980340863884071403552)) (.fork (leaf 46734143692805) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53762445)) (leaf 926053502972486242928262037558)) (.fork (leaf 4473319) (leaf 4456911))) (.fork (.fork (leaf 70926889525313) (leaf 26941189365777)) (.fork (leaf 615) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 990414902064898750246649167888)) (leaf 4358525)) (.fork (leaf 44) (leaf 734096635537178628))) (.fork (.fork (leaf 4440523) (leaf 4325657)) (.fork (leaf 52883652708) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4276569)) (leaf 54122937)) (.fork (leaf 4506031) (leaf 70926889607277))) (.fork (.fork (leaf 54663675) (leaf 4440517)) (.fork (leaf 99509627953173) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 43435608825863)) (leaf 105015105675311)) (.fork (leaf 4227437) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 58384681) (leaf 33538661785629)) (leaf 4227357)) (.fork (leaf 861672762837928402911926845516) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 124806046703747)) (leaf 105015105904687)) (.fork (leaf 58022805) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 134702591025205) (leaf 117110136316053)) (.fork (leaf 72019286728707) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4571571)) (leaf 46843117578)) (.fork (leaf 64328477483107) (leaf 470624609051))) (.fork (.fork (leaf 106115288719541) (leaf 673482905652448238364382052360)) (.fork (leaf 101716973658265) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 135805726941411)) (leaf 53332287332425)) (.fork (leaf 95117218521101) (leaf 59930430972003))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 18144022454295)) (.fork (leaf 4505993) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53331750395921)) (leaf 693292364427837485998026178568)) (.fork (leaf 457201197817) (leaf 466194883345))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 841863304062557166928214392852)) (leaf 4407803)) (.fork (leaf 140204713140347) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4506057)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 55810695))) (.fork (.fork (leaf 4440533) (leaf 124805778268291)) (.fork (leaf 1010224360840251973481320841240) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4243781)) (leaf 53330676293649)) (.fork (leaf 1079557465668652625655670014100) (leaf 51272843340))) (.fork (.fork (leaf 450892194535) (leaf 4522419)) (.fork (leaf 1228113899115955198964373258352) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 140200551833759)) (leaf 69827243728959)) (.fork (leaf 931005867408065628105368862776) (leaf 53328528793617))) (.fork (.fork (leaf 51407077454) (leaf 757673105447744466510940487698)) (.fork (leaf 54876693) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7c54c4b4580562a625a1c91b15312d063168a98967f0c4c54c4b3d8f1a2a6259dc4a715312ce60af8a98966f09fc54c4a9b95321be454d4b359532104454d4b3395321f0c54d4b319532067c54d4b2f95320d2454d4b2d9532004c54d4b2b9532249c54d4b29953218e454d4b2795320c7454d4b2595321ad42cb4b2395320f2c2cb4b218c1e01da58fc59f15312c7630789209637183c3fc4b198c1e143258bc60f06ed2c56307845706752c4e32d8a9a96230df454d4b0f808e2a6a586c8e915352c2e2fc8a9a96130ba454d4b07953600bc13749c5938a2a6a582ca9b0c6609ba581c8ad15352c062e88a9a95ff0acc54d4afd8e5a2a6a57dc44915352be607f8a9a95ef1fd454d4af58a122a6a579c1cb15352bc61ba8a9a95df2a6431e8a9a95db2a641918a9a95d71e5c54d4ae9953612d454c4ae79536218c54c4ae595361b5454c4ae395320fbc54d4ae1953602ac54c4adf953622e454c4add95360aec54c4adb953623c454c4ad9953609241374ad795361b1c137499f933e2a6a56aca9b04ba2a62569c3fb15352b460598a9a959f231c54d4acd8bca2a6a565c2c915352b263a08a9a958f183c0d44ac58b9a129427286a9044a1f6c092878b100a0f640384ac39546040a560c72704f52af619a848a95232a4427b82ac952f2abc2568791115e143c4728a96957f1fc42f184bb156a14541f48abf1522297455982db07f20ab419384f70836093c0848abc957f0a7c1b482ac957b120c0e14ab58fa2297455a4abb84861b0c5248a4d0fb12ae652f8ab78fa22ad641581c295672a3448589e913ce08dc0aa862115252ac6457850f11c92a7e106894c929321842c18262929b22144a689471292203c22f807d082d253654587cd01a21bf403e880f129a117a554caa912fa25e42e984ad115e143c3c88a9e955f174c554c1d1155b1d8c106888515562ab44a4894d15512ab655682810d1a1d8c172820d119601f4501845e955b034420b87cd1516251c4074aab9296253c554ca8b101e2a9e37e87cc954b0a7c1b483e895470f8418d80e50d5a241429980bb10e203343df4aa18762117a54fc58d152e288c472845f041a01f254ec20f00b92a664418a989537168c54cc6ab07852a5e4bc858d144225ec4654a9587aa279435e4a9387aa29d435e4a9191422a3e4218a8d92160c12545c60f0a592a2631384c6950f1e042634a8582b2131a541c847098d2a0627d84c694ff06ec2634a7d86da131a53dc1f7098d29e62638271031129de26387b3031129d6263833f031129ce291859694e307842cb4a6f8cd2165a536c38d0b2d29ae029859694d323e42cb4a67838a1ba2532c03b0dd1298e46f86e894c319243744a5f8dd2163c2034a5d8dd209842034a5b8dd202e42034a598dd2233c2034a578dd21d1c2034a55898e068c0614a53898e0d340614a51898e005c0614a4f898e24bc0614a4d8dd21bc419d4a4b8dd2103419d4a498dd2031c19d4a478dd21ef419d4a45912a165a521c36b0b2d29062cb803504dd28fe2cb875104dd28f619d80910dd128ee19d889f0dd128e619d85bf0dd128de19d829d0dd128d624080c2946704d40614a318aa6030a517c211018528b634a80c294570fdc0614a298186230c3d74a2781860b143d74a258186116c3d74a238186202c3d74a21818614943d74a1f81861bd419d4a1d8186103c19d4a1b8186032c19d4a1981861f0419d4a178632165a50ac33b0956030a509c33b02ca030a508c33b10b2030a507c33b0af6030a506c33b021e0002505c33b100e0002504c33b0a3a0002503c33b03b60002502c33b0cc60002501c33b07120002500c4ff031127fe0e0818893fb23740c449fb85b206224fcc06d031127de43c818893eb09dc0c449f38dde06224f8c40b031127be0c4893d098d27b60c4864f098d27ae199818893d3062413284c693cf062446984c693cb06243a684c693c70eec13749e1810a09ba4efc88f04dd27762d9826e93b71c3c13749d982ee101a4ebc58b080d275612f840693a71b7c20349d1880e14ac37449cf83ce101a4e6c18902161eba4e5c18910021eba4e4c1890a2e1eba4e3c18903aa1eba4e2c91f04dd270e09e826e938320bc13749bf8ab209ba4dec21904dd26ee34d826e93730ee413749b7911609ba4dac5af04dd26ce145826e93631c2413749af84de01ac2cb49ad8b3609ba4d5c26f04e6165a4d4c26f0812165a4d3c26f018a165a4d2c26f0f6a165a4d1c26f031e165a4d0c26f017a165a4cfc3e304dd26761f887ae933702b43d74999917a1eba4cbc5df0f5d265633287ae932723d43d749918c061eba4c7c2f50f5d26363d786a10185262e3d78083018526263d7870d0185261e3d780d9018526163d784e30185260e3d78357018526063d78027018525fe3d78917018525f63d7830b018525ee3d78785018525e63d784a3018525de3d7845d000125d63d78115000125ce3d7880d000125c63d78529000125be13782df0b2d25b6094826e92d7208c13749698a9209ba4b3c20504dd2596343826e92c70eac1374961800209f43d7495f890a00024aec82d0001256e10a800092b31a640004957803e00024aac90d0001254e00087e706752546000874f0675253e000881706752536000853d0675252e000839f0675252600080690675251e00088770675) (q (ReplayFast.packedGroup 6 0x21aa558ca27144a2ac254ac06315ca1dda546ca7914ee08dc5468b9115292ffe0668bfe99bf2fd43df4cdd9806192a66dc451068d33664b285a90ee1335e5af8a39146e164466acba70f59334e3b08aaa99a301643cd8556953b27145b689b315fa109c54e4ccf88062cc44394ccd933e257c29a4ccb971229b412b88ea99932e24536825711d5331e59187ad174e25225fbcbf7078d2f0e1a18bc3129133165b180f299872dec5268a471816240c61bcc37037d33065af89b50a0a052265fc8210de532f611b85c0997729142c44cb9948e29240ef4cb7969a105453987ea996b0afc49c8a60996729143b981749963053444d4caf96da291449a87ff097a1c144754cad96da29143cf4c1b866a1eaa560c2db1842078c0a3828f005215dc3f98ac10d7e2afc60d4aa594ea0f5455282ac97d72fac3d54cab82963212638cb6d148a31c42494ca996da29142488257097a23ac653cbe900152e3e2178b8f0b19329655e893498e72db4522841518e52cd63f88515166a0fa2612c3ff184a0cb2643cb69190d328e35f80f8994320d464fc353013d2cd653c8b34993b2c7c40285b4966b2cd44f286bd055a2e4464dc369046e0a7a64ccb11127d325e21b83cd0ad61df454a4c958e6e224a649ca830aad324632f8212991f1aa406e4c8d84ae155a645c2a1001227aa644c7d1097532165228c84990f1d643954c8596da1e7a641ca471492199a635c58718d5320652f841b17f2070a63fcb7b127d31f625b819298f711dc3794c6b948e29245258c6318d610c2630cb230b0e31840244c79956a12ea63bcb8b0d6531d62ae871103fd30c661887f098e7124c638cbc90b1131be3df86f7098131b604c83d5151a1702635cbb50ba931a655c84ba98cf10dc35e877d0799319624d8237053e0da41564c4f8836313c2aa4c63889e29040824bf5899e2fd25f9c17f17e5307e60f801c952f08b454b4c219842096a548ca910b552fe65fc848298c32f341354c5f8bc20cd40f64c5d916a24941564c5b817e000c228865098b309ec62bc5030d092f3e5a68a7316b61fac5e782a518ab0cd427e4c5388a2000a4fecb850c5e27f40da4c51878e0d4c1cb4c4f855a1fc41b48c30989b1e2c1ec4c4b815e312608c833c988f2de450f4c458826158c0e44c43866a1782549c437079a15ac3be8a92988309542e14c3f866a2232599cb4d178e144c45d836509f210ec3f58b33163b283c58e4b95972a0ab261ec2950c6930ee0928071091a08fc215862a966b2cd41564c39891a10aa61bc71d0ce130463158c10986b095445f4c338cbe1a5a618c3e90a292f4e54b822d120a14cc5e980ba97a32f444384c2f969a1faa555cb23155530b65d5865298570e5c614c3530519309e14a811b00c2159a612c11b00c220ea611c8c511f530864998c1f85062a4609b8bf997f22a441274c1d8c561afa603cc070acd30563158c14983718ac1c78c198aba10aa60bcbeb0bc1305611f838700e1304e55b879d0071304611f8070951f0da45478098981f21943994c0d896e181a605c8db153617b2604c6e30e91301e03087bf02361bdc26083fe980b0ffc08d806098070d4c09c4b3594ee0f54552c7f1151a2a9428a4a1f943e2934529819096672ccc59a8a429803034c4344bff90e22ff635680bb0a6624125fdc70309752fe608487f097ef0d4c1954bf58b262fce46881ef0c2e0f1454b4bf18fb61e2a5f7c4b703152fb65d5864297d70cd43ff4be988a2041a5f3cb2303092f9608c80f097c708a45f0c7bf032e1bdc3d34bd997b2251c4078417155210bc35689050a6602ec43880cd0f7d2f7e4f683a097bb2c9452d8a590656190c15f88bb0e7213e458a8a0f1426290a5edc1491332089a5ecca8b0f9a0344554842f0d5a241429980bb10e203343df4bd7955e232a5eac6ad0f7e2414066853310e202ea5e9c87117a303343df4ba7974e250a5e7cb7b04f2201458f8120979b2efc3ff4bcb937e2d7c1d9822697930d0c08c8810978f2e242c388ea95572d1c3d64aa192a22a845554bb996da2ee25e2ca0712992f0e432819c9763285c5e08bb110dd2f0650b8a73082a1cc25dfc33512852ef650b8a4b148e21bc5d887fc97771c744584bb982961e7a5dbc10708a214c25dac353078d2ece4328342976322c438e893a975f12dc2664bad85862eae38e81be975317845d3c33500212e961a3845100152e8e4a18ba1866a24d2558c97912f61634465863515612e7e457850e955f23941064a9789de2a5c3ef8167155d2a5e54b8179041a2e76502894c97370f541568a8d17330a7c1b44b9797221af25cac237053e0da41f485150fe12e4e21b856b07a92e464858620951b2a340aa4a8f951e024a5c7c791155d2ab63fd8aac971b16ec1484b8b8e2610b25c4c0df0fb92e1e27581b6970b24743184b83862a1e3a5c0c4a902c12dfe42b857896fb090c3614b7b87ba02825bcc8ab0b9d2dde22380fc96eb0dcc0204b7391c217c25b8c2e10eb92dbe23c812c96db20942a54b6b84121a225b4c3af00f52d9e06787c696cb13440d04b63925618ea5b0c3210f292d7e430858296bb094c3694a9989662a625adc16b15312d6642e8a9896af15f454c4b55849a2a625a9c6cd15312d46307867c969f183c1d24b4d95320f042cb4a45948a2a625a5c4e715312d260d98a98968f) (ReplayFast.packedGroup 6 0x6b46b74e1d884635ba70dc2d514f538662358a7a9c2f0eb459b4e158fd2290a709c3811bb538460258dda9c1f05cc5154e0d90ce28aa705c585162938260d388689c0f1e2c04e4e0581ca0c6a701c3e102052a5e4828a96951711f45454ce790522a2e1d88a8a9a472e246914be596f62f92687cd0f19cd31865b38c6098e72e146394e01970a31ca657cb89195d2ec65af8bb09abf2d9c6af4cc3970a330a64acb6319292ef65af8bbc9aaf2c346ab4d2b971a34aa66ccb5f19b12f6e5af8bda96ef2e144814c9d96c63272635cb7718d532665bd8c989bff2dec0024dfd971223aa6fdcb890cb937e65c485fc9bef2e241bf4df5970a017a6f9cb8505f937c65bb82969bdf2ddc2184ded96ee1c5a6f5cb770fc137a65b188a69bcf2d7c4374de596be16426f1cb5f0f4937865bf84869bbf2dfc10b4ddd96fe04ea6edc98b0ec937665af87709baf2da42834dd596c61c8a6e9cb8d092d37465bd846c9b9f2dec3aa4dcd96f604826e5cb7b05ad37265c286129b8f2e143ba4dc596c60efa6e1cb63011137065c284929b7f2e144814dbd96fa0d526ddcb73071536e65b988f69b6f2dcc0ef4db596e601426d9cb630b6936c65b985209b5f2e344844dad947a029a6d5cb69025d36a65c685949b4f2e3405f4da596c603ca6d1cb63055136865c281b49b3f2e142744d9d970a0d826cdcb7b031936665c682fe9b2f2e3430c4d9596e6021a6c9cb73077936465b988909b1f2dcc1104d8d96ee0f9a6c5cb850c5d36265c2802c9b0f2d7c1134d8596e61a926c1c9d10f4136065af88389aff2d7c2474d7d96be157a6bdcb5f029135e64f787209aef2c9403a4d7596e6199a6b9cb89009135c65af817c9adf27bc4884d55960a35526b6ca4f1702209a694ca451a5135ae5288b830d8933d65b68cf499fb2adc67e4ccd96ce33326b4c9c503b933fe5b38cfe990b2d0c6424c8396e6320a65ccb73197132ee5b68cba95572d9c5554c0b96f6302a667cb8d199d344e5b18d12964328645904ac795ae2b1a5efcb0717bd2a565c68a9499ef2d8c67b4bb9948a2ee2655cb43195534ce69983929acf2dcc1e4817b112135965bd89c713962c4c3d187b09ac729145a18d289ac32e241754d5f933e2bfc4834d5d96be292c52385bd1761310609288370fb532de4f68a4b148e2f0465b8c4107c9356e22885689ab32d8c2c88011068e0cd4228848b0a62224c51887749aaf2dec4368421127d35565b6805d045614ba5e9cb1f17a52f965268a471686321458f834317ca11b26a9ca5d18ed35465b4872a984f285c4a44ab196d21112557cb5f050e164269ac935148a34a25ffcbff0d0a1efc0e385030a8e34d455786f7041a130455883ff184e05e255cca6d0ff92e865d087aa9903320419385e307f212ec16d8b351571353e49a8d4d866a1b026a5c35d047d352623987db0cd61aa26a3cb7701cd33ce1408cf299631b8c3a48399196135160148d3b851e2a360a38c4f83c6308661080b1064e313c14f8a8d083634ec2aa4bf597ea1efa6a1c32707f12ffe3df8bff153d35063048d3f811634f62728ac1894a337e2e68c5798ae0ea466f4ab5824e34e669c8ab51a3e2b0269dcd1f05b534e659a8ab498af00fc342837118ad2f665ec86850a06282c13d4aa9955234e25eccbd91a7328240bc4c5799c209ea557cbc504f5254e4a98c57155d254e503827a954f2a9c554ccf3085e2aa2557cbd9154f28140bc4a8b954e2a2a69bcd37155e254c4a64d3792a234cc4654d35941a09ea670ca0d19c134ce6998d35018620cc19d4d359a6a1ebc3c480c29a6b0004427833a9a6734cc69a80010ae60cea69ac7af061a030a699c0c302860cea698c9b116ce267c42d8af30a6934be5c6826895432f141068a0b140e17dc47288291542232a696ccf31552283421781789a572c3414484969a532db42c44d27949629245bb84f097a72dec5268a47021a2d5c3aa4cd596ce2c8c5af8cd50f492a8e502894d041a282446588e514722a8c5e9844d065a2aac3704d2597122d7c2c3808f009234542c84d2396be00443ff8591050e0122690c5a10661347e4f489e719dd34765088a130aad346e5b182229a1f274456b8ae51a1d33d658280e1136607aa54fc0e514522ac454f4ab7941a09ec55b80f913ce27a435f8cf519de2ae267accf50c55346651c8a37169213125f9c0cd17e5287e5bc87b7143d345e50b8a6d02fa0bac68acc0f0339344e3538b2f11253446472854e9a1f1e845718195158e12741424d0d914619e44d64d0b88ca0f3c3a2899100b9342629b84649a0f119429b87449a0b1d641df4d038e7e23ea680c6a90fb533fe4cf81f099fb2c0457e832d0de620845e94a8f951e0ab267dc60f039d2fc604e86a917e133e65bb8a4914960a5a67bc43f15c6171a669cb6719a52ad62aa841b064e02c40f18147051e00a42bb87f30e4e1afc13d862b156a33d621584bb0aba178c1c74cf381a2105c3e6880f128e2a2a678cb8d086a333a677cb9519db2a945cb4ab7941a297c640827b064e03e435f862b085615741c785e307f212ec16d8b35156d33ae348839099d3140c1014ce793a22d9c56b8907023a228c3e98645158e2ba43d04c05980a159a672ca4516da1e7a5ccca4b148e29cc2d3873095672acc5cc82ac99c7071c2a34ce197b205e25c8ca4516da))) (q (q (ReplayFast.packedGroup 6 0x36167038d01071e3b4c60c8c4118ea3b3c608886d037208046c24f6b9a02323c66f81b918993da66b78f67872e371a7b2c08f1bcd3d8e51e8a3901d62ac264bc49b192d3d867668c009ebf297c7aecbf91d953d6e6ff8c9908022de27accc3117a2319454b811f1a613d5e7028f5597a22ff27a0cd371e82252c4a78eea9ea731ec52f8ecc9ea32a946188025151d3d3e7048a5f19213d3646b849b1d3e2e4c65e80251612390262dcc5b18b927264e389c91b42195c6cf4a0394062e6a7a5c547180d346e50c8a1b1a353d264f489e71e8f32f46368a0394ea2e5a7a0ca091e8134466888a030bce17dc0984a03940625327a2cab71e87151c6374f4197ae2e72682cb411de9316e4f489e709362a4a6accb851ab12cce4f68a6b1665335e5b38cd6998f2d9c6634d19971a2d245a98c5b1a3131c65c28c7099cf016c22f880f11960de46734a8b80b6117c40785e7008a2a2a5b1cb63167a341279fcb0516da0d8c2974ca9971232a25e5c96517952f1e5358bc6985f27b408c88a5185d3cf656d80b7100617fa79dcadb112e14642ff4dad8996217c6d64f3986a60fac6d64f3795b6171402685fe9b072b642a186451b053cd656d8543070a17fa799c9ed0e3a10ec6174f318e3a1b3c6d64f2f95b206546c14f2d95b2061c6c14f2b95b6075c2ff4f2993da0a946174f2793da02546174f2593da170c6174f238afe36b2695cb031a5533c63b58cf099672db46594bcf93da169c5e74f2194362d841584f1f971608ca78ecb8b02a53c6e4cf8b6707353c664cf8b670ce53c5e4cf8b67120d3c565c18a5101453c4e5b780c89e23271c5c0831e9e1f2e2c2574f0d9702293c2a6497396c225cc3dd4f0b960a2db402e4f09960a2db41ca4f07933e2d9c4834f05933e2d9c29a4f03960a2db40f54f01960a2db42974eff94362d842214efd94922dc42b84efb96da291425e4ef996da29144354ef796da29140ba4ef596462d9c3d64be796ce2f9a779cb67164609aa778cb6716461312777cb81149e082a4bbca4f17021a2a5baca4b16ea295436c4b7996f225dc46a4b1d92de11442768b1c9ddb25bc26580e316393bae02d845f101e17dc6734b2195aa1c743418b209dd325bc38e836516393b9e56a854516413b965b38d1896a32dbc5238b50969f2dbc5238b4e9dc726bc34881410d453b864d7876d0d453b7e4d788310d453b764d7821f0d4535de4e8871d0d0235da55ac7bf032e2ad42d0864c97e71efc5f981969a431efc55a8d2098130cb4604839909292a5e1968a97017614ca61ec179187a16325c7cb8f02f132c665881789db705e414a831a9db305e421784ac9937326c1564d4386de00e4381879c95230dbc16d8a911a852fd61b78039152218fa5fdcbfb06dd3006600836e9a7f0b6c2398d3f118a015260fc2db0072307c1fc4ca385b6106c6a14c2398460b6a6a0cd41058e0b6a560c12503fe2b0441b80dc9a7b34f41128124987304946278c38951b2a342db81fe991f07fc6478ac09a7709ec33f8d3b06ba328a6a2c27b00e2351442880f899d309ec3798ce917e9307613d8c1d01f13b5e2c680e50c693b56018858c997b32f404c4c219842149c2394ed38cd611ca6a5c67f00e234ec6a54ed18cfe01c462b891907b13b3e33f89190139337e66f83110cfd31360388c4d18ad32463f88c91038530ce61987f09d9b20ac0e14bf997f2070a765c039083618fa63dc0390fa21e7269ccd3918f5273e34888c9139d26b6348854113592b1e348841d158d3b2634882d09d8f1a441d34ec58d221d2a761c53701aa2b1a760c53703e53afe29b88ee9d7b14dc3024ebb8a6e01ca75cc53704753ade29b81fc94f704643a98a7a9487046421c8a429d6b04644a04a6188a2066c5304eb388a203b45214b1588a21b5c58a4eb188a20d62757c45105dd3ab622883de9d5711441f24ea9866a0abc07b4b37866a01e459b4ea7866a0c0a752c3350dd93a8e19a823c9d430cd40524aeb816e1f245754d69816e0b046b44e9f816e233274ec0b70bd53a6e05b81e493d7225c3dc89ea9d33225c05a89ce9d2f225c2698aea9d2b225c40d89ac97bf225c2378bde9d27225c2f44e91912e0b3a747c4cb040e2cda746c4cb0e36290a515c4cb097228aa745c4cb02da2c52744c4cb02b93a1e26582449d0b132c42a4e83899623b26b7c353004635ba740c3530a7e29ea6edc35305da376a73fc3530dba28aa73ec35302c539ee1a983d69af317141538d789cf317143a189ce9cef17140194e758b8a0e8a739c5c50dc939c62e2847a9cdf150c1a089ea9cdb150c16589ce9cd7150c00a8aea9cd3150c0fd8bde9ccf150c4048d689ccb150c3e98ac69cc7150c4944e618a861baa72fc54304cd39762a185fa9cb7150c43f4e598dc2091c15a4e578dc20f842264aad8dc222bc5564cf39196179c1bc81309a23232c2f38d1119e5395638e881914f5394e38e800f14c1394638e8881166d393e38e84f91485393638e82591455392e38e85dd1629392638e875e9c8f1c740b74e458e3a17ba721c9451af139063ab8bde9c7f048c5ef4e3d8caa2f7a71dc4c913d538e61fe89ce9c6f24b45754e3585a62baa719c1f9135938c623489ac9c5f04446b44e2d88b235a2715c73b1ad138a628f8d689c4f14ec6b44e25873a1d9a711c4db158d38860338ac69c3f) (ReplayFast.packedGroup 6 0x17d4625507394f23fca805d00b209941c676d8e569fb33f646474d7f9492292c0478d7ea0df26cc57d8f0a9573285c5258a47157141b65e68df8a0d72b245e5884d20661ae2834c677136a25946ec8d0119be214c6478c6b92ca25f44bd8b5d0a0a31ac0f48b81159e389a833d045107941965368f9ca0c72b443688e26a0c3141466c505f96ae03c475a8da69be3178c1c78a491496340463a8c2314a237b430a8df0a00b338469c8cbf038e381c8028d00a0bb40b48258c6ea0b731d42198c10a0b32b247fc50579df62e8c7e84c4b9896320a82acacb12d63242810c0a9154a40845cb50539bf22f347e8505195fa35547858b97004a2a92827ca25209b308c637904b9a0241268248546a033178c1c78c191c0e3404611902d18f620fc44e901918e9412670381c6a08f2e0426a8e2715a234f27f2ca0d1c0631bc7f25045981e37f2821ca49148e36c2807c8d7137e25948078f0aa0832e0426a8e2715a2310281fcc3118ca235c64d897b1542282c5e28e031cae33cc5648afb137e25947138f0b1aaa27d4676503d9862319433b8b35157e0e3c5248a4b0532376463a8b5d1afd40ee5dd8670a03329245258a4f14a240642ea8587176a37c281ccc431b6140de4718c609487290c36450359496291c6318cdea033292c5239018a0673a4c4bf8ac915f6399c7858d5513ea27aa818c50503d140be54d8da6a05b347c59a8c22a05728346908cb0a053381c4d1cc231a0135fe2c38dee9b7729245238c4b1b7535f66be89a31afd409e7eb8e0918ca316c6188c6f18f2151c0e38e071a02308c812ca7714f2325a811c9651b0d40864d9901f81c23c2280ec5812029406e6648ecea033318c767501787da2c4471e5015959225b4713501393c638f2808caff023e3f5c52e8a5913623c140b48ecd03d23004565896b068a3882807cae31c4d403678589b918de3092805ca7914ee402664d90011735401e5508b9f141a400a802d005144a25fc611500595422e7c5068c6f180a400e4bc8c3c98db31b465e900193ca2e5a7ffce571ffb25e476a4ffb9362357a7fcc96d116e389a7fbc0a91c4e3fd64d58e3c9fe713841848ff1972e2e4a7f7ca49148e36c27f6c11f1a123fac3a28f0a9897312c7794feb893613841848a929fd32e6c5478b531e66130c6d34fe798f213841848cee97e3151c6118bf1038d3f966028eda9fc7282c5e28a8b99e6252c4a7895115153f8676d8c6f18093f7e5fc8bfa9ebb29747ae4fdd986a29245238db09fb734f47ecc97f184531ee7eb8a5d1d9a31ea7ebc97f1a813f565268a4716b63742648c4bf1c413ce656d8f389c13382452e8c909fa737a475c87449fa308d47784fcf944628847254fcd94ae2fea7e5cacd1ba93f2655285549f8f347c2aa4fc580b634cc7454aa98bb2138471e4fb99b523f0c5ab864318723ee47d24aa7984a2a9c5548ed9129a2e7c5eb4fc39b523edc5ab8cbf187230727e0c007098631f47d28c251f5e2d147db4fbd9bf2320415b85130ffe2fbc7d28c1b199e198461c8c1d0a8e31bc7de8c249f7f2d247784fbd96923ed27ddc677136a38c438f8d7a9f7330747a18c24993330c45358b9a9edb328c7d98a910aaa30c4632826d080a26bc4368a6b17363dc453683ed10da2b447b6842919313ede2488efa9f6b21047784fb394ae2fe27d8c3631e053ebe69c8c6e9f5b2a1c6f94a89951237ca7d5cb470ec229044a48011177e3bca7d4ca251d013e9e53b8e0c9f4b34b45538aa91c953e8e6d38beb1ac13e867028fa11e82221c72b4fa19db2221c5564f9f8b0e35ca7cec5871bf9315e3c181af19d930ee6268d010bc6308c1c78bff183230426efcc7f1bfe377c20082f11ce62de26efcc7f1bfe10046ef4c4f989e06643238c3a958b2b1462b4f9792a631644be8ce91f2e3de45ec8bd712993e6e17d8d509f33327c6a84f8d95f23c12770cc5d18653d6e5888f5a9f131cdc0ec8c4118992f2e57d8da49f2f25f45828bff17b22e7c7cb88d7059a11843a28e9f093631947628ceb1cc62b0c5e88bfd1c0a25fc76c83b31a8230c46348c2312f625e44b28ed717963e244b28d011e9e30c462e8a3b16be08c4074883f189a323c7a98ee113c6006c26c8b931cce2ccc56887cb1a793b8677081a51cce2ba45648ad11cd2395c69e8bcf17253b867708b810b022ccc5c94ee19cce2ba45688e691a7a2e4c3e58b329f133e244b2897b15860ecc4be8acf19ce14146ec4f899cce3e4c7b98f8912ca25ec6808c3113f23b845c08a390c360c047a98f11189a3e3c7c68e569dc33b844ec8dd91d863e527c4cdd90a0a1c7c7c4866e9f2f3e5c1d98f0b15c22b8c1d9897f12ca2c1407780e11092376433688fd1d2a399c4fc8e6e9f2f0ecc7844f958a0a339a7c9cdd90d6e3e4657c8f049f1f1cdc5a388e31dea2fbc62984630ede36fc5188c949f1b3ae457d8de91bb236944ac87a91d8619ba7c5c1691e093e2656b8d0c9f0f27747184f85857a23fc0758f63193e20d40c18b63153634ba7c1cdd910923c227c0cc191c0e3b3c7c08f6f18813e0660c8e071d9e00346204f7f92f22e3a7becf7715593dee70189791da93de64a5894f1dd53dde4bc8c3c9a83340c6a08d011eeb381c5ff4bdf8b022f7a7b9cbd1152d3dc65898f2c9edf25ac5698e209edb1b444b683b49903178c6408d1f18d1)) (q (ReplayFast.packedGroup 6 0x30648638ecf038e151c6378c051db6337c7ae8c3118ca235c0fa8c9b154226cc8288a8f0cc20af46208e5715a22f2a862d0c118f22cd455f838f1832431c76781c70a8e31bc60290070b7a283476d8cdf1eba30c46328ce11542293452390c51eba430463c8b35157e0e3c60c90c71d9e071c6188c6519c22b448668b7b1eba430463c8b35157e0e3c60c90c71d9e071c2a38c6f180a401c2de8c3118ca235c64d89b320a22a3c628896f1bce24ec0ce8baf1c92303c2318dc112ee29ac6b050cd997e428485b846312de43346e050c59882431472b8ac9182a31e46188c6511ae326c6968bfd1366414457d8a8f1aaa3c0479f8b9716d642cc5f04c15997e428485b843d12de302c866cb811c4d431e63c8c3118ca418c86090c7219a31e46188c6520c63d7446b8b35157e0e3c64d8aa1141a26cc85e9051154a2a3c5cb8661057a35546208afb1c0e432c72b50cda19a428485b82b714823582863cf5d218231e46188c6520c625b459a8abf071e2a8450690c71eba25b463c8c3118ca235c64d89b3217a41445528b9b151e2e5c5358b531aaa2b8c7138b811829431e86390a1216e118c15b8a411b8e37046fe90bf1702095c80a8e1b1cae1f2c86450cf96b63c9a866cb7f1eba31e459a8abf071e30c463281f519c22a845068faf197e30140e38edb1c0e310433081d9151e395c5818ac91b49432e0e38f4b1db5432676d8c41180a338e7038ce318dd431e63c8c3118ca418c8608f5d166a2afc1c78ce1154228345268a471f5e34e465f8c05038e3b6c8038e070b7a31048628e57202a2e0461bcdc1186e302a862cc791862319408f8b351a5a29345238b1f207b40f421e84631b9e371c5ad844b1c3540f65fe8baf181a37945b187612107420c5f04c159b8230bc40850c1941a31e459a8abf071e30648608ecf038e151c6378c051db63f947f189b512ca30c4632867719be3d746708c15213a32fc8508e1d18ea1ca46ec4c1598f22cd455f838f1832430476781c70a8e31bc60290071fca3f8c4da89651862319433b90c319be338460a8a0d18f22cd455f838f1832430476781c70a8e31bc6028edb1fca3f8c4da89651862319433b90c319be3d7446b8c9b20a240fc5478c5118822f4c3f68c351ab6410c81e8ed0982b32fc850814b029e3be481e800b1fba3b4284ecf5d18f230c463288d71936414484e903e98a331945688e27170209446e08b9b102229ac5a98c2ea18343047ae8c7918a230546288b7f18f230c463290631eba2cd455f838f03ea40ac4918fe50a8e071c7038c410cc207645478e5915922c0c6d24c159fc626d460a90c52142387260acc3118ca418c59a8abf071e306433b8ce11a7232fc7f281c71fc642ec7038231182a3102862cc3118ca418c33b8b35157e0e3c7f190bb01d208c463a8ac1070e313270ec2b7029e31e459a8587178e33e43fb8e1a98a3430462889b51fc63f9470e8d3898a3430463c8c3118ca418c4b68f5d0cee2cd455f838f20562a8462890a11c3a118c7f190bb1b8e03a485f8dc1170240547ff844b0202386c3e58ac098a33d7463c8c3118ca19dc59a8abf071e33845248a4b1f5e34e465f8c051fca071c8038fe32176381c0748c750b0e04042b28c511bdd42fe7ae8c791862319459a8a0b140e2d0c6b18c710c8624d45c08e4d157a389c5188ad51b8931466288dc6a18331e46188c6520c625b47ae88d7166a2afc1c78c9b1366430485e90bf20a22a945cd8fe3151e2e5c0748b531aaa2b8c5358e2717023ccc33885131b823e743308ac09c3b3f942a381c71c0e31e459a8abf071e30c46329063188240ac4bc8e031daa052c77c8935157a428421e8f5d124629345238c0b17021f2c80a8e1b1cb22d0c4b6806508c6010c21e8f5d18f230c46328a5d14ea2a9412b844b0b0238746e48e2712ee2b545e990c4a0c725b483150c596c6371416e8f1ea1873f8c4da90baa18331e459a8abf071e30646188c650cee26cc85d8fe50a8e071c76790bf98f230c463288d7193626cc8288a8f1eba40ac491896d217a2a945cb8d5515da2b8c57d8e271cb22e0415e8fe9973629ac7f450bd92da26cc4e288d70b02278c7138ae715c638c40778f00a177408c7f14d5d9792371a5e0ca1718f22cd45e085bd1aba379c325819d21723a025e0cc79166a282c5038a4b148e38345158eab17d22f046648e1aa173303c66450b7a16e16f40a590b51bcd42de63c8b351416281c7068e0f19b62ecc6f3841f1df142d65d28ef8a167095c22580eb1ed142c65578a411bf935665af85bd1ab142be4d9876118122be4856cf91012e3c02855c2871bcd42a65d28d28950b2a146e350a78e4a3f7a852cd7f011e053c5d78de6a147105470d50a198f22cd45058a0718fa28ac84fc14b1df1427615e8a8ea137358460bcc171b6129ee6e0841514f542665818da4a12f3c044248dd8a12b344c5188dc6a127112c6e35091a05e36ca847c5651bdd423660b8d60a11729b46558b431c020cac6548fa8a11315940808deca10f21b46c7503ba0763702842cb411a51420e6988c24a10326d407d8dd8a0ff31f46944dbb8e6e36ea54aced30bae2a5283ecc6f0a8e071c7038d01184629dc53c8ff0a0f71bec63a4f759fb231d47ba507392fe31bc2a381c71c0e34046118a7720e541e62c08aa4a0ef2c246e950759682) (ReplayFast.packedGroup 6 0x408612586c918fa303c77c87051bf942768638fe71fea424c63c8b451a52002c5f48bc1166a2afc1c78c19141a3b3c66f81c70a8e31bc6028edb1c063f8c44e8c6b18e92f065368d60a0b7306482d8e0698d7161c6fc4fe798f22cd455f838f1832431c7f381c71d9e34846188c9b14da31ac6028faf13662f0484e836301c22bb457c8ab5172e302411a82571de22f346fe4c6b98f22cd455f838f1832431c7678e071fea424c6188c650cee283476d8e031fc625944da889d18ea31ac6ec4fe7a12631e46188c6511ae326c6708cbf1fce408463c8c3118ca33842a38cbf1fca403c7f1509b9492291c536909aa19730645508a0d1d9e432c0408c511cae0bdc5d98d629feb431c8498c79166a2afc1c78c191862319443a8c9b154228347fa90451d9e337c0e3854718de301476d8d252142401c1f9814f087a16f40a58ef90c8624d41958abd2192283463c8b35157e0e3c60c8ecf038e151c6378c051db6337c68090931862319443a8c9b1a6a368466f8c191492291c5bf90bf1b623b426d0c9fd1b422e5c5c182571a4e29ec6b750c9951e314486480a9219e29ac5cd4c5199be306404085ad0fae395c7688c4116860b8c64e50bf9542222426f90c51cad33b648a884b19d934965068c790a8e31bc6028edb212630c463288d7193634b45fe8ce1154232fc4d98fe7178241bc84e836315da2b8c57c900717c2309472b90210b7a08d43b08e2712de3352822ca6d15722ef4364828720893fd6863909318f22cd455f838f183230c463288750cee326c81589231fea42841f9843d0d3a34942a381c71c0e3b3c6808a6d12f2430c7018ed5217e40ac4bc8e031daa052c77c86431c0e424c63c8b35157e0e3c60c8c3118ca21d464d8a49148e34d46288b7f21a240ac491888909be3ad2868cdb1182142fe54790cf21922dfc3b480810c4a362472c8ed317060b7455d50cf97020ae40548c41219e2e6a69acb81015242cc5cd4c51968a29b44fe8ca9172d29ee3f28a7b18e93ad68628e589a4b31e46188c650cee3f9486150c993fa362c5cb891515493fd68498c791862319446b86771936430c7f28d3913663f9c5e09021213a03845728ae3172e389c7fa8aa497db2e046c450c7a12631e46188c65218e2fb47fc9063159243241e484f31a4a31e459a8abf071e29245238eb518a22d1463a8ac11a6a313462190be9a4b2a3c8608b9b14d6349453590a1056e3582864d09318f230c46328ff9159222dc5f690c710ea326c864909318f230c46328ff915922b5483188b717da431c5c28b351416281c75a8b451a5234d400586430656315466d8e491c9a31142de90d121262e1463c8c3118ca21d464d8a4d148e2d5c6e88dcf1dde2dfc53a908ca1a335b48598e811bce290465450c9951e43045528b9b172e29ac42589fd1b1216b437d90c921423492864c2b71ac12e665ad8b990b4e3aac79250bf8a3636c2692cc79166a2afc1c78c1919c22a845068cbf1f5e071c6028e0718223b6c63a8e5705c63492859ca6b182b2d4c7994eb598f22cd455f838f19c22a845068cbf1f5e071c6028e071db6310472b8b5717a62d2c08680f11d6a369a628cb451a52002c6ad8d7e96f7376c19550cd966234a2862cbd3188129ee3e28ed2a11b27f45cb4beda12631e46188c9b18ca26cc7f38bc1213a03845728b97154a176480950c798f2424c59a8abf071e30c4632902b12463fe445b906315aa2b8c564909d218e3f9472c85471a722d0c0e38e0718822fb484650c7a12631e46188c650cee431c8614bed97da34a2846d09318f22cd455f838f183230c46328875193629345238bd3151e43045528b9b172e2d6c6e78b7f100a27f41e48c10a18f20fc7f1509da12631e46188c6511ae26cc7f38f0a9b031ca46c04bc1a12631e46188c6511ae3f9c7844f899daa380a860c5d913c624545848e3ca047301483850798b7a112c6f38dc718af2ebc23149b792da26dc46b8c571e163c2457180e11c4e41e45cb49c39fc6270c0a89022a077292c523903b18c5424e84990c11eba31e459a8ce1141a292c5238f89178242747c490c11eba29b463c90c70d92303c6b0509d9c0e071c2a38fe518de3f8c60289b51db6427465f90a104960adc6318ccb21453e2684990c11eba2f0463c8c3118ca418c8608f5d0cee2cd455f838f154228347c48b7f1eba31e459a8abf071e30646188c6503ea19dc8158923141a19840ec8387151e426476d8c0518de151c0e38c11211639645648b031b493e266208e07038e151c7f28c6f2186422c60281a51f123b6c80a8e56a1173f8c11890c2a1332a8472b8ac9213130de4d99050a12743047ae8a6d18f230c46328ce1154228348498c371c0e071c2a38c6f180a3b6c8038bc12116381c0e385471fca3f8c63c8c3118ca19dc4df90bb04624234626508b997e428484584631cae37045c09014a12743047ae8c791862326c5258a47212631e459a86c91776303c3388cc914f5424e63190c7082a381c5cd81c713ca151c5cb8c6f199230145f490070a62424a863ca6d166a2afc1c78c3118ca292c5238c630ffa25bc820508da11a410a61bcc3118ca418c4b68b35157e0e3c5268a47208230dc62050c1a18231e459a8abf071e30648638ecf038e33848628cbf21420adc85b8a411ac143168628b7f141a31e459a8abf071e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9457180e11ad238a46458f6993c6390262fc66d11fa3a4c62f8e66a0cf235c7f48fd71c12317486390051a5a2ff45508a0d136625fc7fc9063153a2b545718ac91e16355479f907309c23d1c6028edb200e395c5128b4b18463f6c6808bd3021a381c21e81c7181a151c6e2875917c134566138d151ac1429685285871afe29048334987930e413a7f4cfd71c1231747f48c65186231ec8138c05200e431c8028f69218e40147f48c65186231ec5508a0d1fae382462e9027180a401c61689b3144a25b476d8e03215e3f8c84580e91a4a3f645e38101034a24c45ca897d12f62b247178dd91d8640c25cace570e6e371c2988c352085270e7498e2a93bb28346028edb154234b45768af915f630946dd8e569fd3431c7f490051382277446b8fd71c1231744e18c0512fe2e547858f091ab2038483e49c3a18e42bc7f486b11a4a1f8c8028677200e270c5128fd9113226dc83190c7144a3f6c5248a4b02020e1c6f6822f1886410a4dbcc7b186226dc64d4c5f95c63c2a7f4cfd71c1231748638fe9180a417463d897f209e317c8638c0512fe413c69090051366235c8158aa1217a41f45608d5518122bb457d8fab1ffd317e7eb8e0918ba431c4bc9005136619dc8158ed51c06422c69290c712fe348460288d7200a40ac55090bd20fa2b046aa8c0915da2bec6dd8ffe9fd3431c80288d70cee42bc506897f1db6401c7019063144a41347ed8c231fd23f8c84580e91a4a3f6462f8c7b186240fc64d8ac5186e410c5478d4305853eae3b08fab216e433c77a4bc78202292452585651bda1abc41e8bb51c92303c1cb8bc71b8e37cc1c389769a872eac5e94c5f944a431c8318fdb070e04046e38c5f208542be5c490ae9ab316044b68ae515c62f7e5ef8e2aa07b2bec780504d944a41325cac1af0f0641f2857cfd71c1231748639005215e31948138c31180a31ec8038fd71c1231745069027180a3b6c7018c2d1a6a3da64d98a2512da28348138c051db6126c8638aa11ed216f47eb8e0918b6431c5128c231a02381c0e3854712da409c6968b95059a1184762903d21723f6a5cac5bd1366126c5fe8b9515da2bf457c8cbd184a0af43b08d58972b3c046aa8f3f16d6319c5f0844b04ae1d647088be91bf13da672b8ac91ed211847338b810b021b445c98fdb16b629ac79986711b822dfc8354f6995f62b244d98fd71c12316c8638a251846340470381c70a8e25b424d8d2d17fa41bc7808d551e7e2dac6338be114ea112c12b8b930b0200947338cbd0d7203ac7b48b7f198942e63688ad11ccd30b65128fd71c1231748138c5b09362a845068c051db625b433689b311fa40cc72b8e930c16431c6118d011c0e071c2a38fd71c1231745828c2d1e0235540778c8b0b02278c7338ae71d2930b64b690c71a5a2ff45268a4715da2b8c57e8af115f2399c65e8be1184a2e0436882bd1fb6302c6168fd0a09b25fc8264bb1942e292c52385bd1762379c325819d21723ea2857d0af144a431c5ca8d431fd12e568639005136642bc5128bf10cee3f8c4b38d869a8725fc8264db79492291c6db500b9566402a7f4d0c7200a26cc51288d7023e2a845068c0512fe3b6c4b690631fb63fa451290c7180a25fc6118d011c0e071c2a390631fb6283476d89b311ae047c55090bd0b7a350c6188b951736414453587cb16b62a3c61786611a4d350e6a1896d12fa25ec4bf89b311ae34b45fe8afb20de40446aa8f3f184a322c5f0821d167608d434f8a7b218e17d4868906a94f72e9c6f24d43a07a395a7f4cc7b1862326c8288a8f1fd2160480e8e271cae2b540868bd31a862d2c53d4fe99862235c64d9051151e28346028edb15422a945cb8d5515da2b8c57d8e271cae2e040868fe894f729ec6d94ba7974e3bd2868c3b71a4940f65128d2d149a291c58f81d9207929ee606843c9a4f20446e04bf19fca25fc5f84da1941a3b6c70190c2a15f3f5c70490af18b934d67f189bf217543265a38dbaa15f431c80289b3200e30144bf8d21154240ac46b811f0cee25e476a8e03218642f483e8ac11aaa30245788afb1ffe42bc7d590b719a608d455a5047949e308c82350cf8faa13746fe8d151bc942de5f78bbf056e00445578dfc9527126c0d787831525268e66f897f13453fd64f18aa899870e1c6614db78e6e36da865c6db1bf934964bf8c3a9b77238c6dd4a0399360c242708a02958326e457c8d549a873f5c6968a5d14b20b8c3b08c3b184a26e457c8f0717f2172c6a15093845233927f3cc79166a282c5038ab914da092c5de85bd1455270e5068edb1c06270a7eac5a71fa9431e8638fe7208a31e459a8abf071e30648638ecf038e424c7f38c3115822a3c69290cb19be326c6768ff518ca21d485090b7029e29048678d7f1b3a12c463a4ac1a18e3f9c82290c71fce31e459a8abf071e306476781c71a4a2d14694800b19b62fa48554c518f3637ba84ecac91c4d42ae6b08df9148242aa7f3d0c71fce31e48498ff51862427454790a10496292c523814f18a2318c5c082b7193633b46328875166a2afc1c78a6d201e332c6fe896f1c36161c2d38ac118ea310425887d71b392b0670381c70a8e3f947f1889d1c4e2b445604c51966a2afc1c78c191492292c7678cdf038e151c6378fe5180a3f8c803889d18ea423e2c3908ea01f292c5238a6d0ffa) (ReplayFast.packedGroup 6 0x340470381c70a8e2fc47f18aa1141a31748138c0512ca271476d8c65186231ec24d8fe91a5a2ff45268a47134642044da814b0c1623f402b8ef91ce23ae4321893517562af485c8fdb2132302c5c087cb1cce2e4c5738ad515ba2b8c56489e31b9e395c6868b311b8a2d8c0de80ef16c236aa69aca25082a332c72a4c519492292c2b28c50979f330c5128fe9218e2a8450681a5046203a46928fd9179e04045128d351be12f3e63d8c3120ba31946028a6d1db6418c80a8fdb1cae358c5e7800b0c862fa48658e54985b25fc8274d3594da002c3218c7d17d2118c6fe8df30db6105472a4df19fd2052c77c4cc3944a3fa48638a491496268c0a580e91df23f6400585651ab6161c6f74985a18e28945f88fe3141a409c60289651db6126c5268a47130a23f402b8bad21723ae47ed909918162eac3388dc0930b409c6028da09b5736ac5f0509996fe19840ec9099197941ce8639021144a2fc47f18677136a368460289871312361c4b181e90a0a35f2517ca2f1929411e6538d609313262482750bb8cee3f8c4da90baa103431c8108a2517e23f8c4d189b512ce361a810cfd71c1231748109081208e41ca810d027180a401a823d0c71ffa3f8c7f4902b15422e7c50690470cee431c7fe8fe3200e301482e8c7b204226148638ffd1fc603a46618a4f14a22ffc6f98e070a62356c6f84cc3980a431c4c28c231a02381c0e3854718dd408680789b501f625bc6ec50479daa30f4602905d18f625fc4b290472042069411890151a4a395c5a18bc18e6e31c2810ca6d1fd2292c523902118c5403e8078fe8a1033f5c704908118b9422e5a0907ea103401c60290270cee3e22839d0c71ffa3f8c5508b9f141a268c4b3907318f630c482e8c65180a19dc8408c3ca0e73f5c7048c5d20e619dc86389a30bc60e3c8158aa1173e28344bc90631daa30f4701908b1a4a2f045278a5117fe330c7034bc1980a25fc8638c231a02381c0e3854718dd41ce8138c05200d3ff68158ffd1c05410e61a800a9987330c6204ae195c22b7c7184f89a05625e47c490c29fd3431c7f489a3208641cc60290070b7a29b45de5043a18e41cc6029007144a283476d8e0320863fa44d18a4914963f8c5e0889d1fb2159453685871bde20f46078dfc978328348398c051db6380c7f189651782410c4bf90c7200a26cc69a8c2d0c1619b40548e93203e322a5e0d073180a401c5128a0d1db6380c8218fd71c1231748638fe9134640145248a4b1fd6411433b8fe31a6a2f0444e81d31fb22ed48475073a08625fc7eb8e0918ba431c80289b3204e41cc46b8f0b1e122b9457180e11fee41f2821c97f218e40147f489b31a5a2ff45508a0d208628948278bf1184630146808edb1c0e071c2a38f15186e431c8218a2517e23fa44d190692086431c4bf904f144a308c6808e07038e151c78a8fa9093625945068c051db63f5c7048c5d1fd2268c80289b3154234b45258a4714da30bc785811708c22eb4631903b0d922eec5bf8c0f0ce241ac6648dfd1be6395c6338b871706142c15e80e11af234fc2eb8cbca0d32ec47f14c3798f630c46328c9b0cee235c61b906f1e163c245478e5715da2bc457c8b6b01c22f846128b970eb203ac11a8dd70482314c6698fe320d234d27d4c965218e40144d9867711ae3c244248dd89cfb2b8407080ef1a1a27e46454f15a18e410c5128bf11e2a3f8c73e8fa91e2a39f48639043144a2fc47f1897f18463fa48348c649f5330c463d896512fe431c5128c231a02381c0e38547141a413c6028edb1fae382462e8fe9134640146968bfd1542292c5238a6d1f52126c6178ec308c22eb4631903b0d922dfc6078cc920d6319c72b815b17293b0e24d89b31aaa3cfc7808c6717c22dac53a844b1992095c5c981d31ade00940758cbc972b0af465e506b92ca431c80289b320d52eb68638b8109aa399c4eecad11fb530be8578bef056e35827d4d0c71fd2268c536896512fe28946118d011c0e071c2a3904f200a26cc6968bfd1496291c46b904718c6092c2ea86c917763a146078671199237f46f98fa90e0a1f542c38a31185e3f645988b29053235446928be113ba3cfa78ad0c71fd241144d14e7da18e410c5128bf112fe40144d98b051a6a3f8c305866d11fa25947498e7d12fe431c5128c231a02381c0e38547209e3fa44d190051a5a292c5238ae3215e399c3298b811776318a73ecd551e02322c07789f313ea34345738e66a087431c8038c0520ba31ec8638fe913463f5c7048c5d200e3014813902b12f23b5470190431496291c4bf8fe312ca411c6318bbb0ce21b2460785d51cfa40ec6f9842514da33247ce8f14a087431c7f490451345362657c8f0aa0cf293c5288df29347178c1c78c191d9e2ffc4d14fe9a18e40147eb8e0918ba3fa4833849b18b6409c7f58c05200e22dc5128d89079234944b68a0d180a3b6c7eb8e0918ba431c5508a4d148e35a42308e9f1cce2ba456a8ad115923da47ed8e5717262d6c4029043175a373a6c4c8b7141a3f5c7048c5d204e301476d8feb18b6126c6b48a25116e25b48638aa1149a291c2308e931d3e399c2dc8ae915aa2b445648d891b163f6c72b8b8305462dfc69f82dd1ed22aec5c985b116b62eac6e750af97fa2bb45788af917c23f446124c2d9a6a3f8c4df8c5e9ad325b44d98f0b1e12)) (q (ReplayFast.packedGroup 6 0x26d462c897d17b230bc5e889b512fe350454b8b4711c641ac551833717de314c64f84630ede41a45f9908f11ae3fdc39b8df1192941ae5e88bfd12fa2f644a98ed9173e3de44a64c2fa076339c28281691bb230bc7c8503b936a3e4c42480971bb23e34617cd0900ad3ea62828dd8a0d30bec6434c378936314c5f48ee5199232f478ac15b18cd3b8e4b2897b136a19dc7718f959f2a37627fbcf4f18ca30c47a98feb18b9423e5788f3ea03f2b3c4b289b5059a11846758ac71cc6399c6c3832f13ea1de47884ee3959e2b5c4b289c5136a19dc7138e211bb2361c4fa832f0c8e1c7c3bc83011e2238c4771834a990f28f451c8c86a1973a742334f9392c62be44da8f01059a3b146758f929be328c46e34dab976e37f25b1cfd71f7640ac2de8a171bce0674607909895bb2ab472b8f411db12b9e632826d18fe2c345474f519862326c5478f5102b62e5a84cca6d1ac1428e2de8a171bce2ebc231907921463702738cf0118d7195c78150c38b9639e27bccf7917ad3f5e62c8ac29f772f644a9897b19e62532688cf791a2140ae2f1838f1832337c7678d0117fe25fc611508198b22f42670cce121023fa48158aa11f763fa48158aa11416281c63c8b35200e3ffc7078c05176625e476a8e031fc60ecc7eb4fbb9ffa3f8c7ff83b3200a268c5368d6300162fa46b04c71853235ea7ebcd631f5d2eb65248a471b6133867f4902b12f23b5470189fd8b523f8a7b7c00d1edd42068408fe90b5240ac7f18e0312f23b526f7c6e7103e389411c8d8ca10340ac5508fff210237bc6928ffd1fc63fa44fe905d19c228345508b9f175a30f45058a0721921cdc7eb9005168631c46948a4f1c9a190a670c68f18f527f660290069faf3f5c7048c5d204e41746908c0915f22c144da89671fae297452c90211d9a27846004bada0ba3fa45058a070dfe106463d90050e6e2d0c6b18c711766293c7074defa1023ff47f18231136a259c7eb8e091492292c8038c0518ba409c33b8d7b16ba1ca47ba85871bde053c63e8bad07663fa25d6cd63200942068158aa11ffe42045d6908118f230c463286771fd208c44fe8ce118f230146378547038e381c4b38c3118ca19dc4da8231166a2afc1c78fbb168634a463e8e1d21853eee1188a5d14b23eec5fc8bfa99c31a3c7ae4bad9fd22eb44da896718f22cd455f838f1862319433b8ce1168634a463e8e1d18d631bc2a381c71c0e31d407487291af531ae5a18d29001630d44b38c650cee2a845cf8a0d1492291c6028c3d17b603a463a8c4d0e6e36c2670cc79166a2afc1c78c311fd233841d98fae99c3259c60c8c650cee3fa45508b9f19c228345248a47180a30f420c8cbf038e381c608873717b636c407480af18ea303c6354bad8d1e3d72861cc75130b1ca46bd5081a0563f8c70189791da934d62e58fde9ecf0af47b34d9190da137c6c84d8b8e4a42ee4f08f2c9fab076460550c5a18a2a3a4fecaa1173e283476d8c3d1c063f8c4b389b517b5277643689e307da0ed27ddc9b512ce31e46188c650cee2a845cf8a0d15b227845ed8c3d180a3ebc5828fbaa06b0ae47134ba58b7a2d042fa8bb9174a3792810c99f023e38c40de8f0497e316f46558ba51bcd3fa67f48bf12042052c2de8ef90016336c5f48de714823582652c2e319492e666188b9b14da2e62652cb431956329464e4d7d8ec23bca6d0c9e11ee1403e7eb8a5d14b2431e2e58f6097e340845f890c71346285c8074bc39ac60b8c5e14bf19fae382462e8bf1204e30148034bf1954240ac5f8811f204225ec4be88b71ff240545718acf1ffe07a47f48b431a42401c7d58c09136205a47824d0f8b96343a849cb3921252fc68639007180a41745f88c7a9ddf2bfc7824bf1a00e348408f8fe91416281c80c864318fa118c8338e4ca033301477c8d2904522d0455a8d3118113e2658086bb1e0d40868638ffd1fd240847c48fe3113a3dd480c814b0aca2fc280cd0211f12431c7fe8fe3170a25fc8039019180a071c2a38c6e97e33fa45248a4b0b0e37bc0a78c7d1df13ff65068e031ffa3b6c4bf904f18093e268638f89144a2fc47f18eef1b4219dc47e8fd71c1231744b28a25218e316c6118d01134635f40058eab17d240d46658b81192e27747334d7d9fd2052c77c4da1a18e3e245128bf11fc626d46d08d87218e30144c3898912c607a42828d7c93bb169c4ee4e9b81023692777d0c71f1228945f88fe320423f5c7048c5d1fd22a8450689671dde19dc30588fd1d36126c62d9027011a301476d88b72172399c7ed8ae915aa2b2472b89fd1faa10f463e8caa9ddf3f5c7048c5d1dde431c7c48a2517e242ea777d027180a36827eacbd31faa32f45c989151ed127f65c28fd71c1231747f48a4d148e32ac3218bab1c922f4c65e89fd16fe302c6e78a7f1ddd27f64fe8d8b122a322a5e7cacf097e330e5638e2c9f133f5c7048f8918b9410e8218db0a0e72d048238d289eeb178c1c78f749f13401c60290270cee3e22810cfe9218e292c5239021144a2fc47f1907319862f3c0a58ef90016190c7558be918c62e0469a8c7b186231944b28e2715a23f6c2d38ccb1ca941ce8639021144a2fc47f18fd71c1231747f48a4b148e41cc6328c3118f6259484089852186052c47e8ef9175a002c7558c62a103408451290c71fae38248398c5b1846) (ReplayFast.packedGroup 6 0x29147038a3714760cdc5df8bb514da38544b78dd90e52351a639ccbf15f615444b29096a03f2cec5a08be1197e0d8c4d9901e970b31f423190669a8f351c63a4ec98a8e29dc53c8c9711ae047c54f8bfd1c0e340468189b115fe34c47828f0717c2025c7668c01055629b46368b3f1f2e32fc80fc88720793e5e54f8bfd17c6396e8238efa98af381c680897f1845324e51b8a3b169a29cc7274fcb8e0e3f2a516ca3d147228ec6018c9f1f362ac45168c92998f285c51c8cc6a1af2dfc44490d71ea6107c62b4a7b853634ba86cd0931a9e3542868ca3918a63ad2856cda510f637a25ebcaff1e0e3b344eb8c0098d70d8c6358f3e9a0f26c41b18d311a0e3c0a6bcc5e3071e30644bf8c23144e28a44a68f791af230742a34f799ef225445eb4d79973e25fc4bc8c6f184630145128c3c9f7726c478349a993623e224b9ca7100de196262bca1716ee315c6f34e759366182c3368e751d263cfc4b95097936619dc46b90969d332bfc4d88acb15ae252c4a381f5023e37a46d28f071a6221ec4b9881d0cf63a6479d903113ae39ac4d48e2096f72dec6564eb192fe308c5ea8a9ea1af2dfc4448f53195a31f42318dc0a02326d44b180fb09ae37625b1cb63202228e462c8ac317a232544bf8ac912fa25ec4e28bff17b240ac86b8ce915f6221c4d98eb121ae33a44d98b63110e404451c8c5915862f4464a8bff12fe308c564902b12d23eec4b489b3110e2bec5648d79215a434486c8a7b17953eee54b8fbb19d2221c4d98afb128e396c4b48ad712fe35044e28f971bb2361c42487290e3e40f446b82cd203e3fdc76489ad170a31ca7ddcfbb0b7a436c5e58b7f13ee423c1668461158e399c5b78b810f5234f486e8e6d187527de4bf8bf313ee2cec5d38c3a9d63339c75889b3110e2bec4bf8d4115922ffc81f90d3023e3a446848fbb109a1d145e58f0b16fe428c7fb4eb1952e3ac44d988870a0a259466c866d206623f2758cfbb0b7a285c75889b306520d8c7e94eb197e62cec5d38eb1109a1ae486d8e93134a355478589eb1e6a27c47354eb185f62bec51b8a3914762f2c6f48b7f10f62d8469f8f9b04820f6c7428eaf1d621a742ab90df14be2a1c3cd8a831dfa36f286fce55169a29cc75950dd942e17d45d38d71165e2cc449d8bab1b99436e86c86b893ef251c4438afb159225e45e58de910f61c1c444897313ee19ea5d3ca170bea2e9c6b850d9910e40cc4264a7b910e25a44a389b312f221ec4b99033103943464d98afb1fa637a404b884d1d223c1286bd01118b22b0c5e8897d12f62f6486b902b16c640448688c59192a2d040a58a391d6a2efc49a8ce4a1af339c86b8c59192a052c5b18ac32056434c7dd85bd142e29ec6f350d7952e2d0462c8c9514723ad40a58bbf126a339286acaf5065237a2869d03f1d2219b44d89060a11b19dc0fa8e211b0e0d6c6d24eb596823bc2868cc59192a052c5618f73219e3eec2de8a171bce29ee0ce8bb31df1404662c8bd117fa3b645cf897d17b23de44a9894c9a4f03bc6864e6d959226cc4438969211e0b342308ac70c8e39b2856c9b1023a118485649f792d22b5c4bd89c51cc6399c78889f720a33cd47354ef586a234fa85bcc651861396e3368d431d26423a867c9b50b5225a456b8ac9138a2bfc8678d31023a3a4472d8e671cca19b44268dd91f2a369438f87a9216e3432867caff136a16a44b48947159225e46a18dd90d6e3c144098e911cea21345ca50b793b23c4a6a1cac912f2182c02b8e751d722e5281fc9b115fe3e2a7cdca3d14723e6a85ecbcd1de1331e5a085f5198d37b651e8a3904522ce484989351d463534790cab11aa2026c79049b798ae36fa818cf0713aa39b25cacda51bd221ec4b94fd395f63f4c7804ec3823e3c1a5b1cb6318b232526bccaf9136234c46838f3e992b25e456e8bd11e822ff476b8b9e9f07285c4a44edf9726009465e50c395f226cc08b82cd1d8a430c7834ebb93b227e415c861b1e263aec76f4ee38766235c33b896512fa26d47718f829f2b25944da8dd91b0e1c7c3bc8acf15ae27147318e671f2a3434551c9f91e212b764bc8c5915b930be5698f949eaf380c62c8f569e632b6c7984c73803214e2835ca6d1ac13d565cf8f551db12b765ea8b8e96c73f5c62c8b6317a22ff47028add18b241ac6398b7320d632ac49a8d4d157a002c7578ead17d2052c5a1896512f626d45af8bff18b225fc6118d4112fa2f644a9902b185e2d9c58a8cfb147628e48348bf31eb234c408e8e910cda2a8c4c7868f1ea637c469e8f9519ce330414c8c8f14da3e72617d06b1956002c6298b4318b22f445ec8953152e2c5451c8ef098e725fc61d8cab18fa118c49a8d4d00163abc629864302962d0c5e889b517fe308c6a08bd912a640ac58a8a3b147241a45f98d05152e3d646988e910cda2d747a9873718e639542258dc696bb25943478dd91b0e2d744298c2e9a0b238c6824df1963e07646d94f95865e399261bc1b11c2531c63948c70954737646c38b5d10a630be2ab8587191d41ae4b2897b136a25fc8158ce91f2e0ecc8358ce9076625944bd89b512fa2f6461789b51f2e33a462c8bd117fa25f45ec8a9715463de45cf8ed912fe35047a78b47076625944bd89b512fa3b8c62e8c37048241a45f9908f059a407c6758f949547254c4a6506b9876))) (q (q (ReplayFast.packedGroup 6 0x28dc51c8a3b216e2b3c681898516ba323c7a9856519a2040472a8e1314fa2a046e4830f1ca13e366748f8d12d60ecc5678f569f1b2c144da8bff184625ac51c83b3159e3e345678d41216e25ac51c88fd13ee399c7328af9170222dc25f8f731ea63e3c61d4f8d930a3e346478f73168e3bc42c3906c966726fc4b58acf07663d5a650cb43147a28e43ac85611aa232846e24bc9979237ca4a3cb5b1ca9340e5a18a4512d6350451c88fd1a06399469e84bf163e30ec4a38e759a0a3dca5eace5717aa38125bbcc5919293d5e70a8e20a06f2d1c81b4d05968634144718c530ede32724a3cf4f216e317424d8a3d146e297c52d866d11fa3a446818d291a7a190c7288b57197a2c047b08f06935b35e46a08f4f156e151c502894d141240ac4d68e071a02308c5128a7714f2317464b8c6f180a1c547bd8a55151526b64d68acb205625ac4a38d791a823d3c502894d141228ec5ff8c5918463d5c4c58fd7151626d452a8b770b52126c7b98c5d1cea052c5a090d10016339273acce915f639d471689851bb22e4c647884913862e045994f579af228144a68a091eae35e462c8f4115962e7c81590d720223b5c5e88bfc935b40ac6bc8d411e9e2adc2a38a05129a28244d68e071a02308c5128a7714f231746378c97180a1c547bd90dd151526b66bc8a05129a28247eb89ad0b522a2a7abcf57151526b66bc8a05129a28248158fd7151626d46614c6b95e231aa716c9b3160a25ac56b89e30b02270c71680ef135940c64d9903093d70ecc6614fd397a22a5a5d3cba715593d6e1f68f5aa19b31f48668f329d6f371c01b8976a1af25ac30588fd21ae399273acafb00ae3ae48568e751bd1270e4e18f0098c32b3c4b584bf18c2388a818caf9159e27144b5888720623adc5608f011c5e025c2c08eef1916204a5d3cbd51db138ce5658e209f1b25ac4da8dd90e3e1adc56b8af91c663e326bccd791a02381c4a98bd9129a2e9c7bc50a39366423a663cbe117f936064da80e91b012e567bc894ca01b2d9c57c900c9d6f342475c8eb7128e2bfc5ca4f9f9ef22532818c2cd1d8a34c48184a439aea30426a1cafb13723c12828cad515323942818cacb15ae252c16684611d8a40c482849f7959e25b44bf88fd13ee16047334cc3959e25b46618d8711fa39943808e6696ef26d45678ad712da27142d48aff16ee2bfc4a3866d1a863a446984b779bb21adc38f8f051c6738cc732811c99872b3c4b681a51262330a86bc3451cf12e566988b949a8f0c242708c8a98c3343c73c49f78c1619b47498d551915343e25f896b13c2343a681c96b001a2b4c7324985936a03a44c24ba798b23d52719c9b51b0e376419286b71c6634247824e6d98b23d5270ac67712da385252ac677159e25b42d489b51c42385671387991b0d32ee5a18cba9b9b31645798af917e633a42b08c84943f374450f8dcca1bb2b2c4b585a91c421c047134c57968232ea5b1c637186140ae8158b6318ae43745028a09156e25342a38e15144a293c52a8c6f180a1c547bd8e6d1c0e38545d389b5144a2adc2a38d0118de301438a8f7b14ee340c7a7902d18ba29e464b8677131a29545288a4f14123ac42f1838f13ee2d1c4da8d011a063d3c62e8c970cee28e44718ef10ca62fbc5dd846318c21cdc6df4c619ea631844da8c970cee186c3478a6d1b0e25bc2884c6194da31842888c7512de1ca444e8d7a93ef30ec4fb8f531a8e3b8c65f4ba7956e151c70a8c6f153e309455b85471c0e340470a8a771a063d3c8168c5d14f2325c46b811f0cee2a7c5fe898d14aa29445278a3714763ac42f1838f1a622f8459e8ba7136a2be486b8f90974f32fc5228be3174e047c69889b50cee34046818ab70a8e28dc51d8a4517c62ddc7a98a6d148625bc7cf8cc6974f30ec5368a431df625bc0058c7117d2419463a4e6d9516285c536851104961b245d78c0f1bce0a1c6b950dd96c6381c6bc8d0093ef1de434789651b0d351e5a38b85970a34a280fd01f1bf93e5e53b8a791ec231b47cb85db16d232bc7d18abd18863a9c60d8a9b1b6a333c6e1891318ed3d861558f60a1b32f8c5bb4ec995e63b2286bc09707663c02663cd7b05f237625bbc737195a2f245bb4e159c0e34044bf8c2298e705a48638f1899a315946684f9f936a047c39486b70e3e31d47828ae1135e3e7c80fcca71df53e4e1d98f929d93216c67f4f2194da0fd46b94c71936a31c262bcb632056315c5b18e071af23402521ca430a2139ee73d8c9f1e41315e7038d011a063d3c8168c5d156e151c7a08a5f14b63ac462b8a2514ee29e454f8c9717fa31bc46b8c050e2a3ffc7648c25203e2adc2a38c5718de2a7c7038d011d62296c52f8f411a063d3c8168c5d144a301438a8fff1d92309453b8a79192e235c0fa8bfd14aa29445278a3d147231cc70a8a251e822adc2a38c6f180a1c547ff8a771a02340c8168a79153e2ff44c68a51149e331c61d90d700fe3d4c5c28d28a1af3d0455b854718de301438a8fff1e9e317464b81f5147a28e486b8ac919ee36945b08af517c22f8c86c4e15997e2bec4d98ac9110e2f2c6f48f3f207a41bc5bf8b6117c22dac7f98d511ea6327c1cb8df498e73dec7a08fff0cee28144a68ab714122a2c6398a05129a28247bd8a8b1e823ffc2d490d1001628e42f1838f1d6a26d46728705083e) (ReplayFast.packedGroup 6 0x31645ea89ad1ce628e48158ded19d226dc46b8f3f1f4242045fe4f3f93662bec51e8a391e7e40f45b58bf316763bc44b68cc3066e2d847cc49b793663d045ea8afb0b7a17d44bd897d144a35047a7849b17a231745fe896d15923e8486d8da5215a2dfc69f89b714ea2e4c716866f1316095c82949b792da3d3c85b8c5d1366319c07089c3170222dc7a9850b136e37926f6cb411d6a2e8c5dc498b97a22fcc5fe8fa121a9385670a8c050e2a35e47a08fff135a39cc6bc8d411e9e2adc8159025131631647038d01205a308c53b8a7918ba37b47a78c5d14f229dc55b8bd7195a32fa6f6cc3b17ae32fc5a08ded00fe2e147a94deda0aa43647c68bfd03ea2adc2a38ded17c22b2486a498b9af23e345e88bfc995b28e475a8bbf126a2d042fa8cad083e335a5ebcafb11ae26cc443901d1aaa3fc24acc8b30526390a829cb3b20a539ce7398d7912b228946118d011c0e31647b98f4117aa2bfc4bd897d1a8240ac5eb811f15fe27144b689b11a6240845f989af2126262c0054bd799d226e45eb88d717a22ff47d0901d1aaa33ba5ebc11f14be296c4d8903f17ae19ba4c5cbe91ac139ce6bc8959144a308c6808e0718b23dcc7a08bd515fe35044d6902b216e2f445fe896d159239cc6bc8f4112b228946118d011c0e31645ea8bd117fa2b24815896d1a823d3c62e8f7315fe25ec4be898b135a2dcc6f48d051482323a6f4cce913723e8486d8de9215a3694777896d102604747488d091fda42e41c1874513d63782777ceef12ba40c43374e73987639cc0a585bd1722002c66d8ead162e3792739cce913723e8486d90ad1b4a34fc5bf88891ea6142c6e3853119b63ab458b8d5d8b7a3792647c14b1722002c5f48d609a0b16f40a58de7033a2ecc5c84f8d9e823e345cf50299c2a30947b98a9f205231627ebd0c71e0d325662c8c9492b3385460287151af235047a0902b12b2381c680902d18462a7c8128fff1fae30924accc59192939ee73d81d29faf047c52f8a5b136240fc86c8bd792d62b2c5eb8e209f632bc47d84f8d92f23b5a4d6c97f1af228144a68a09205626b47c68a25184634047038c591fae25f4545897b0cde25646828959135a35e47c68a2518463404703897d12f619bc502894d14123f5c5458c8f1f1a35e4502894d141228946118d011c0e3f5c54589b51f1a35e45128c231a02381c62c897b12fa25644d6866f140a25345048fd7151635746bc8d410cee42dc5128c231a02381c62c860b11fa40ac4b390b90d1e3d4c3688ad11e9e31747308e73093628e4517866d1d2231645a18d311f162fcc6e685611a9e321a517cf73145e30ec4368d571eb632f45c982bd1a3135765128c231a822d0c51c8d5d1a7a2c7c3368e910cee42dc52f8a5b1a6231cc5f98ac5194135767b98cab0016314c7784c8f968635e45128c231a02381c62c902b12ce350451c89851982323c41f82311876357408f8c8517e634c47b98ef1177e24d46b14d5d968642dc7a981010e6e35746944d0599d226fc4b38a251846141468283b31bb134164df89671a823d3c33b860b0cda23f424d8e911d26341462e83b31ee642e48478b471a7a2fcc58f89eb197a0434772875918a61dbc6e249eb95fa35547858025191532165a18561190e327c1958c8496ef2bcc5bb4a2f96863bc44718bbf18a624d43b78a2f190925664d68d791f1a28946118d011c0e31644be897b0cde40ac502894d14123f5c54589671e822f544ac8d79135a3e345128c231a02381c62c8a05129a28247eb8a8b13d63d045ea897d12f619bc4da850519b1256667489bf0aa22564336903311f925666ec895919872bec56490db1bd127ae7a08bd512fa19b402b8e911d722f444bd85a9159219bc86a8bf31672158477b800b21a240fc54b4f8d9c2a301438a89ad1af228144a68ab7141240ac8128f7b0cee2a2c4b390d91f1a27ac62c8e0719863404611902d149e259c5e08cc0998732fc4df83b30a0a37624f5ceb11a02381c64a4bc19686350441f82311ea62f0461d4f8d9af226b470a8c050e2a28144a68a091ef62a2c7a08fff136a409433b902b12ce35e44bd897d1f1943664bd897d0cdd34164df8af91f1538566bc8ab70a8e31ba7c6c5a91f5219ba812cd791a823d3c62e9025184634047038c5919292dde3c98f04935b35e46a08f4f156e151c502894d1e82282481589ad16ee381c6808eb11846289453b8a7918ba325c6378c050e2a3dec7ff8a8b1f1a2d0c7038d01156e151c6118c6f0bc60e3c6a08f4f205a317453b8a79192e3dbc620811f153e2ff45288a4f12d628e460c89b5159e38846488e1518221a3c6828f53184a34c486c4f8d966632fa5bbcd791e8226b462c8b7717aa28144a68a091fae2a2c5ff902b136a3e344da8bff1af2316481589eb184625ac51c8acf1986047c7b78c911a7a30ec5628b1f19422fcc6988e74998735047a78c23136a330c3478acf12d6126c85b8f5318ba340c4c28c8f02022d745a18a45147a28dc58f84d503b236fc231867118fa3a3c659894696bb34f40068e23158e39cc2cc8f5b172610545e48d6293d727ac6744f8d9f1a308c4b58a3d146e28e451d8a45168632ac00586431d5e2c747598b5d0cee3dbc4c28d3d191e2c7c66889471ca12d766558c7d08c6002c7578bb30c862d0c0a58a45136a308c4b58d41147a)) (q (ReplayFast.packedGroup 6 0x36fe5368d60a117422c2314fd784523bea7f9cb0b05560d147964adf93ae276456f502993623b22739ce731b4d32565aa8a691f45409638c8cce944f2a2c4a650358d1e40d256fc9b115bd255e5658e2095bf2b5c08f8f071e322b9456f81bd1e5a255c71849db9626276c3d180f51e5928a64d68b3519123b341fa8b3518d228a45138e4b0a2637e27b0cb471de542566838a7914ee212c8608ff0937b26f47834d3d8c8e047c4d885cb1e0e2b945718f2d1356388285dc17b21753d9e77d834f1de13b7e099906e9a0f382453c8a77192e31727fbc9b105563b22646cb451a51430e5358dfc9ee72adc2a38f4115e22bec5f08e5717fa3812863c6511b4d30ce7528c55188e302a688cd371a21312e5cf8eb117fa3b627eccfe51fc53dae6518c310aa92e967ae8c7b20ba30148038d1f174a30ec8168ffd1682052c672800b19b62fa46ad8f6b205a340459a82310532337c8328fd89ed73f8c2de8de7142e35fc7b54ba5941a41746028edb1ffa3fa45508b41200e2e947f185a91cae238c6254c019a8232244d68a59180138266a08e09135a30cc6444cb192463d1638a8c051e8a34846584d4192fe35027fecffd135925464a7894b12a23baa7a1cc3118d3283463489ac9d8f29b42c3901e9d73254c5ec8b9499b314144da85a91592336486a8eb900ad3c4e7898ec7069539ce6bb84c2953f306454f8e7318322e7c4bc8f42953f2ab460e854712f230f46378c049ce734dc7398d109d632f4460e8cbe9e8730f46028c1d1e8539ce86790d31dd540ae5fa8ecb1af3295c5fc49ad92fe26b46bc902b1ce63ac45128c231a02381c62c8a9f023e16f48638a39168632ac005893518a6353466990691ee634c45f950c799d2431c4d9811f12f625f48618a3914760b8c64682e30b7a29ac6f2819d181e3582646c5bd144a37943258c03191a3a02861cc3b1f2205a4630866ea18f3dcc5a3876119ad323602c8c8c9e9f2cf45f94cdd92da2b3c6484f538896371a54fcd791d6228946118d011c0e316473989ad1a8240ac54f8c3b0b7a3d4c66e89b30b7a3d3c85b8c5d093628e451d8af9218e430c74e8ff71f0a325c5c9805904ae112c68385571dbe300c7b34cdd9ee62d1c3b08cd69ea726b475885bd1af228946118d011c0e35047a78c5d1ce628e451d8ce9029632ac0058be91d5e155c12b8c9714d635827c2caf914ea29ac6338cf51e2a2d2c15e8b531f45341e2c08af91ed2341c5848bf3197a2cf47c24ff7a16e3fdc7a9820f1e152a7e6bc8eb1144a308c6808e0718b239cc4d6902b05c616f454f85bd05c632ac0058cdb1bc92a7e6748a9f0b7a0b8c6a08f4f18ba28e451d8cdd0b7a0b8c6f28011175e2af42318d3d0e6e425269ecaf9136625b46a08f4f216e317424d8a5f14b63fdc7a98cf5041e11847f690b91e2e34f47b08c9d169632f266ecc6700b2095c66e8de4953f3dcc5a38cd699bb33742ab4eb19ce635e44d68ab71d6231647038d01205a308c5278a5114ee29e454f9025192a32fc81488d7023e35047a78c5d1fe63f5c7a98c3b0e6e0b8c6df853119b62fa44a48de514820a1c6fe5029a0522d1c7d54fd794be296c57c89b91fad3fce55b85471fe6083c8064c959af23ac462c8e07204a047c73989ad147240ac5a18c951a02308c8168d4114be296c4d890d913622d0c54f8bfd1e9e317455b854714be296c1718bc314823e5c7648be117c6424c0058cdb1bca0a1c80f50d9a1b230ea64ad02919a61d845df8011126a339420f8de49d633ac46808e071929405e4f19016a18f297c52d8af91372431c78350d998e643647668d0f18013c5624d8edf197a29d478a4e739af235047a7902b1ce638545128c231a02381c62c8ded18762f3c5a08b3b169233a44d98c5d17aa235c8478fa121022ff25eacf4117aa126c65e8bd1076e2ff47d0896d1592436c5e5508f9366423c5f94eb79d6e37ca5e7cd791ce638547a08a25184634047038c5917aa37b45e78d191dea28e45dc800b18a63bc277acce91f4242045fe4d199af2350468c8a25184634047038c59205630ec46b81f5147a28e477a8a391772002c6298ef09deb33a44d9908f207a2dac5f98ef5159240546a88ff917962e0464f8f5316fe0e5c6e04d199af228946118d011c0e40ac4d685bd147228ec6188d191af228946118d011c0e30ec51c8b63110e33a45dc800b18a63bc25b1ca751af228946118d011c0e31645648b6312f625f481590550cde235c0fa8a3d1472418c86a8d3d17e62d6c17d8ef51aa2327c1958183177233a457d89b3179642b46aa8b7f076e34fc5cb8a7b1979346668c888719d2052c5dc800b0c863abc72a82570aad346680e8b9a9deb28945b085011dea33da5e7c9ad1c2a16f46f68c3b1af23d045128c231a02381c62c8bd51ce635047a78a39147631745e78d791e8238545128c231a02381c62c8bd517a22ff4564902b12da35047a78c5d093637b461d8e7316ce346451c8bb90016314c7784d1999d226cc7d090db17962dfc1db8d1919792f3e64b8059179e221c6748bb900163abc12b8556979f35e462c8f412056126c5c98581192e01645ea8ac912da25ec4be8bcf1cce19bc35c90d517e628b419b832b18ae33a47728bd509362e4c76f8cbd17a2278c5848bfd1f4225b4564858117bd37b66bc8f411c2a28946118d011c0e) (ReplayFast.packedGroup 6 0x28947b54d4198e635027bdcf451ef5304e6098d40994728946518555157e32044d78c3118ca326c7d98a9117f23db40bd8c9913ca2c3c5cb8f2d0e4a172c54784f5118230244b88fbd11822d247da8bef056e37e27decfbd183e2aa47dc8b451f5e2a9a7dccc81152e2f447e08fb89813328c2aa8c311f662a444d78c6502f632645878f2d0e4a2a3c64d89e5172e2fe446084f50b962c1c7b68ad9157e32047de8c1f0bb238f42708c0916923ed43298bef177e3e94003893517fa3f0c5e84c0999022a5c5e88fc11f722bb45a28e351f5e25d45534fdb944a3f6a7ffcf451ffd396651285e3183e3f1c7654c5b944a2a42704cc5b1c1132c66588e58945728945154e0d944a383276acf451da934866908c089c33289470c4e1b944a386a740ca251d01341e5128e549c1f28947074d3f944a34fa726ca251c992ae65128ca298bb31747044c23944a308a6afca25157d2e664d88c31201e047c7838ae514ba3b3460090bb208a268a514c97b12fa047c5148fef02d233740f44a299f2240146b1800b19b62fa44b04fefa08a268a4b0cdf91ac229041438de6992325ac648495f95f226e47834fe7944a2afc1c78c191fce3b3a78dcb010b5a3c6c4af8d94972342dc63c8bb1200941c65c890709fc32a8472b8a0d1fc12e4603f8fe8966b34846968b35184a2a845068c091db6395c5c8800b0c862fa44b082571bf125865128e5514d635825c8cbb11f5e3be40a59006966b2cd463c90b7023e30c452e8a59172226c44b08fef19b62fa48554fef801634a45768b451e0e2a3c5fc82ab17f5258651289b1133e2a845068c79216e047c55f838f1832297452c8961144a26c45508a0d18f23d5485b811f18622afc1c78c1914ba296457f8cb71e0e3d745fc8bfb0556172c5478bb1197e071c60884551fde0fcc0578baf181e42aa4b0ce571db630146378faf0a8e2c1457c8f91038e3c1c0b48bf91d9e2fec4ea89d312c240825d8c8871fd125864b0896b03d239fe4b889751c692e465128b3518f242dc08f8c31157e0e3c60c8a5d14b229b45c88f45166a2a8473f8ef917622bfc63c8c31193634a477c8b31168a2ce45478a2918de2ad42a381c71c0e2e642488b969763052c7ff4b9197222bfc65b8f5d176231bc7d785471372071c7838bf917f6358415585cb0ffe2a3c6088c4308aa2eb25d8cc051762401a5c8ca2518f229b45508a0d216e047c6188abf071e306452e8a591cae3b6c6028c6f1f5e151c57c89b9038e3c1c5fc8bfb0556172c5478c111ac23fa45248a470ffe310c6d88455041e3d7265bc07f1fd139fe5128a171416281c005832b19b639fc2de8de69733289463c8c31142e326c85b8339157e0e3c4f288b317362e6465b8c411eba0a245868ced1b2d28a677c8c050296401a826cd211a5a3094604904d200d2cd65508a0d166a3b6c72b8fe9145216f4443900502962e440058cdb17d2379c5208d609453401c59aca25180a25fc6118d011c0e071c2a38c6e944b289459a8a2919c231e46af89a3157229b43648bbd181e0a1c6b94d5f9e8a2cd45148c791fd22a845128d5f1a42350459a8a291a0e28948038c791fd2297461d90671f2d30ee6048c3b17ae40141078c129abf3ffc03f8d5f203231ea683cd21145228948038d071812419c7cb4d5f9452221c7f44d079e8a28a459a8c791fd22a84683811f144a357c6a0908b166a28a463c8a2519c23fa452e8bd71826083c27990051eea358c5fb8d7e9abf3ffc03f8c7b1abe26e480cd01920092f5e5148b3518f240645eb9004a11734846a08f45166a28a463c8fe9144a401c5508a5d211630248588c1300fe083c7ff9005187626c46a08f451c122cd45148c7915423fa45128a5d2162304c107900500fe3ffc2f1838f18ba341c5ff8e0714f229dc6b18643131a2eac84a8c6d201a31046d08ecd180126366908d411e8a382459a8a29144a2a847f48a5d2162304c03f8fff200e422c6048c790bc60e3c6028c5d1a0e2ffc703898d0c862eac5298c41202e41f46908d41166a28a452e90b118262894803908b1812114c7a28935187e002c6ad8a2514522a847f4807f1ffe401c6028b3518f2178c6708d0710ea047c5ff8e071a0229446bf8ec91eea2ad437d8d9f16fe2114769803d157530ee5128a2919c22cd463c8a49148e26348078c3b05c635d41f98c7d1ac5368649b8da094a738245148c5d148e341c19c8a7914ee294c5278bd3163e302c6e88c6d16fe2bbc5808dd2a16328a459a8c79216234845128a29200e422c5eb8c08a163401480ccd21145228948038d07023e29445278df308c631f480c4bd79c123d1457c89b9166a28a45128ce118ba31e45508d07023e263453c8a7717ae3ffc85882e31c2a3c1a858ca25145233845288a4f1be614c466d8be92162252270ad00f1875422e8338f979a823d145128a2919c22cd47f48c79154229747cb8a29166a31e45288a4f211638247a28a251452338462e8aa11a0e29e453b8bd71ffe2d1c7d5508ba11640127cbcc1300fe083c7ff900519a6314c0058d62a0cf35047a28a2514523fa459a8c79154229741a790670faa13745128a2919c2336c5f48de7148235ca833c00b0a62419c609807f041e3ffc8028b4719c9422e8458df2a12f258c57d9096a1b316746bb500d94a6293c58f8b57021a372a863cc53218d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c2a386770b520ecc0e38e571f5e381c76790a1029e38046088c71211231d2700c46316861cdc7008f529d7b05a478c4d4192f625f40f44ec79fd2263c4c88c79216e047c4d88a5d14b23c640b48bf917e22fec56f8e209a7f28a46708fe91ffa34947f18d3f1ffa3f8c5148d2513462a845068ce11eaa3fa4505900f1a3e42dc816904f0cee34046028e071db6071c4c885a91dc632fc6388e5702963dd45a18ec69a7f34fc4d189b11fd242dc33b811f12be3c1c8028aed1322052c6388ec71ee934fe69f8c5d1ffa26c45058a5d14b2409c4c48987023e35047668ce71a7a300269fcc051a7e0ecc8024d3f9ffa3f8c6708fe91542283476d897f1b3e26442d48c7b1cae32ac5d988110016356c7558c7d1346292c5238c63082a386c2258c511b8e3dd45bf82f3053231c469f805704023af46ca4a2999c228a47f38c791ffa3f8c84c83b31fd14266802814b2132329c77c4fe79452347c6188fe70a8e071c7038d0118463f7c7ae8c271b562a3c84d85db196e349a613cd1f1fce151c0e38e071a02308c5148fdf1eba30c485b811f1362309c68f8fe70a8e071c7038d01184628a47ef8f5d18623fa45bf8ced151e176c6db8aff1fc136de85b811f13623c1a613cc2713623b246cf8c05156a2cfc67089b11d92367c6028ab505f63fa4107807f1a7236dc6934c27951e2c047834db79df2318649a8b279a9a2af45934d9f9fd2283476d8e031b3d2c9e3ac8b269a4f3fa47f0ccb11b3f1a3c7f14ced9862326c85b833914ba29645808ced1ba62fe45858bfa9fbf347c2a381c71c0e340461190b7023e30c44d88fdf213611545478b011e0d3d4e7a98e1a9fbf30c46d58a8f08aa426a7f3ca2919c23fa45508a0d1fb231bc6028edb0d1e16a41d98e571fce2a845068c6f180a3b6c7f485a91cae32ac0058c351492291c7ef872f1ae93f9e8028f5d0e6e426a593cb271b893f7e5248a471b6128a65508a0d1eaa357c1c78c191fd2292452389a31d9e071c2a38fd918de301476d868f0b520ecc7ae8e57197e1cdc85083f31b612c9e5938a291aa12cd659a8fdf1fce41346cf8fdf1fce413459a8fe11a4e29245238c611492291c6db8c270022310c6ba4db7934616f46f2864b00222ed46218d7f1b6e32e47ba8b7f100a23cc4e48fda98c330145cc8011188635d2693cd27137234945b689a318c22fc40b48f91023e42dc7c24fe19fbe3f9c82689b915f22cd47f48a5d1fc22904803820f180a41747618c131b6e0fcc0578baf181e2abc6fe4fe19fbe3f9c82689b915f22cd47f089490022310c5248a471ae93f867618c05200d367e5d88c051b3e3f8457c89b91d863fa45248a470f9e3b546ba83f3175e35727f0c97f1846340470381c70a8e3f826cfcfe91542221c72b4bb19542283476d8bb11cad3b0e692905d18ba403c761902693933fa452e905d18ba304c813865708a613cc43a89c91b3e1f1469f4fe7966a31e46188fe713ca2e6c5358961181e35827f3cc791862326c5cb896104ae303c6fc4d1594da3452693cb3514da309c0ce8c0f1ac13f7e59a8d2d1fbe2cd46af8d2d17fa2a845068d27166a3f9a693d0051a7231e485b8c3118de047c0608f55180a32fc76d81c7200e349c54789b1148629b4613819d181e3582521cb990c9624ec0088bb517562af46218d7f14863fec7648e5717c22f4c3ac8d130bb6013c6c24fdf984a3f9c7d74a439abe0e3c60c8a49148e34d45214d27936231e485b811f160236ac78b4ff393c23fca7f3c96117663f9c6f2841f1df125865058a07033a37942de8e0e9fcf282c5038cdb1df2052c7064b999bca16f48034b35966a0b8c6af838f183234b45068b99184a34848268edb18f242dc6188c6f0182151c0e38e07182234047f3896118f242dc0608a5d14b216b48538d271ace3f7a4b0ca8f169625847d78d630c8624d41958bab183642fc5e98c41208a0f244368f6f1b1e2fc423a8ed3009e333c6d387e51ed541166af838f183241147674fe79abe0e3c60c8b3505c634b45cc8c25209a31e46378547038e304461890b714ba29647f38b99209a3d7459a8b4b057a31e46858c309fcf2a3c8538bf917f62c2c85d8fe69ed72d4c7404961841e3fa2693cd5f071e30648228ecea14f297452c90a6985730ac55d4fe798de151c7f381c6a0bf2d2c82f8bd29a17326c7f78b9b13ca2e5c54282571bf12a163ff8be9183614c45428cce9fdf2d4c5358fa297332cd41718d5f071e306452e8a59173231e47f78c11038e342c6938d5f071e306460881c7154228347aa90b7023e25844eb89d3197e2c1457c89b91f2205a45f88f6b1fd241144b5898f1c413dae768896b2041349e5fc8bfa9b57297452c82ab1fbd342e5508a0d1eaa42dc08f895f197e25866b1800b17d2336c4b04d3594ba296469a4fef98f242dc08f8a5d14b226c45fc8bfb0b9634f478c816917e325f44bd81e894532d9478c4b99966a0b8c6928b9905c6349463289b114512e666188c5d13622e647c28b351ac6002c5f49027180a401c5f88a411ac13e1662e8e0909363494807899f200a2be478388131a121d147c290051fde31748138c0513da278c64b8d0b1e2a3fac63d82bd20f2401a7c2cb93191633d47f58f8518f541e612b9079089629046d58dc69a1734243a2811d160a342c6938f02a01328948048f6a98e7) (ReplayFast.packedGroup 6 0x291c5368ca91a0e10546228c629d93401465f8c79038e42dc6188e070cee09b46dd8c111d92357c1c78a4b148e40b428981d317762eac5da8c51149a291c26a8fd498a331046ab8c6318e2105463a8c511a0d40b65368d5f071e3e746388c749d9333b45474c4d98263d74821800b17d241aa676c2bd1a152e666028b9899cb29645a0814b19c92ef650b8a0b140e292c52387fd177a092c2de8a2a97332ec48024ba997522e62693cced1a4d41c65508a0d20e1413657e8f02a08741746028b3599c234fc4fe8cab20093d864718f609a3f282c5038a2a9a83259c4c28f74a0973d246378c232095296652c8d411809296652c8d1f18f2349459a8d9f1a7e27f463d90050e6e2d0c8214d419a3e31e459a8c2d19c1347e52c8b3519c234b45fe8d1f216e30c408f8d41209a2cd46268f5d1b3e34844d88b35189a3d746878ce11b3e30147d78d411a4233b46938d63126a357c1c78c1914b231bc2a381c71d923042826cffd209a3494816904f1fc6340460289bb1c0e34fc4fe81c7200a151c7838b0115e62f842b08b43151e176c59389351ded33b603f8fe89d9342dc08f8c311d922ad42b08b2716fe176c6768a8e989b313485b8677141a2cd46968ec7184a34846378edb1a7e27f42a38e031f5e071c7f18e07205e422459a8ce11abe0e3c6b18c7d1c022f1c4c28c74964f2cf45934ec79a823b1a626cd4114b22a845068b351eaa357c1c78c19182231340e3854718de301469f89fd145232fa6a0cc31216e29648448b351abe0e3c60c8d2d1a8236ac6a090b714b242245508a0d166a3d547618e07038e151c6378c051a7e27f45f88cbf1ede2b147618e07038e2a845068b351eaa151c6378c051a7e32fc4fe8b431b3e3d7439b9042958b40b45628b43208536ae6088d25189a071c2a38c6f180a30946cf89fd17e236ac7ae8f6f151e0af45bb4ec39a3e34046118d41186242dc8448b351abe0e3c6968ec31492347c6808c2318622cd47ee8d1f1a02308c85b811f18622cd46708b431d022d0c39b90429d033d746cf8c051a4236ac54785db1a5224d455e8c1b1b4e2a6c6988dc50eb22ad27eecd391a7e34846d58a8f1696176c6878d0b1eb929266378c05184a367c5f88dab1eba2a3c7b7873716ed3b0e6188b351fd227f46908dab151e3b0c6708a49148e11546d88fdd0e7a14c430e86511b8e333c285844b1d02354c5a98b3f1b4d3b0e7ae807f1a4d2dde82f8c409a1f083c7f44d4194b22cd46af838f183234b46a090b7023e30c48178a5921122cd46af838f183234b45fe8fe91362343c5bb8ec3136242dc08f8b77186229646af838f183228345248a471c063ff47f28edb1b56151c6028a8f038e2ad46088b3f207e05a46588f910bb634e46d8907f07e53b0e7f182f901d23b0c5508a0d19c23d546968bfd1492291c6ba8c311a3e357c1c78d0118ea308c6d58f5d151e11545d68101186a14c46e34d759c0e071c2a38c6f17c2301469f89fd197e2cf4694800b186a36c43978d749d87304469281c71b563d742a38a8f18de2f8459f8c0513fa0af46854d41984a34848268c6f1b3e34fc4fe8f5d0a8e34e40e38b4318221cdc821ca49148e410c694502f93223fa2687d0b7023e2ddc6188a59166a33846af838f1832282c5e28d0f180a402c6378ab51b56151c54781c7167e304481790b70cee3302817ca8b207e05a46588f910eb2176c7d7902f1ac5343e85b8677166a283476d8e0319823f8a817c935157a306c8178dc494b3422459a8a591ffa3f8c4b382311a1e42dc33b8cc11a81343e7f48b35131e29648268ffd1fc626ec84489671a1e422452c904d166a3ff47f18ce11d8630148078f1b0936367c63d897f1846340470381c70a8e34fc80289fd137608c44b38f891a12015c6604f8998ba403c5a18d2d17fa3e245bb8cbd17c22f8c65582bd18c1343e5f88d0f097e39e47114f1b937608c44b38677023e3c6c6a04ec394b2413459a8ffd1fc626ec844823112ce2dcc6708ec31312261c62e905d15c6409c8078c910cee047c78c81e912b635ea52cca5918de412463c90b7023e19dc8448b35218a27f46908d3519f62cd463c90b7218a27f46908d35023e3fec6584cfb9fc6259c11889bb1af63c644ad8d4094b331e485b811f0cee422459a8fe91a5a28346028c251db634d470189911a823f8c11889bb1e3735ec4ad8f1893fb3fa45508a0d1db6380c4fe8e56a18b31e485b867721122cd47f48a0d218a3c6c7ae8c79216e047c5b99089166a33846af838f14ba29644d88d351d92257c55a8faf05f62cf4672800b126a3ab455e8cfb1be231045fc8da117f5431669090c49a7f3fa45068edb1c060ecc7f150c59db6380c4c88fe3046236466608cdd17e13c6e63c90b7023e422459a8ce11b3e348469a895f1f5e052c5a18ce50c862eac6a08d35079231e485b80c1023e30c46af838f1e3636448624d419fd2263c6488d40945331e485b9089166a33846af838f14ba29640a58b4319ca002c49a8ead157a33ec6f88c411b422fe45fd50899542283459a8ce11abe0e3c60c8fe91a5a29245259089166a357c1c78c191fd22a845068a291a7e31e46188f531a6a36ac6088a8f038e151c7ec8c6f180a3b6c6cf85a91eba395c15e8b4b1a153d4e59a8ec71a7d42266128d21209a3b6c6cf8c791c0631bc4c88f5d216e)) (q (ReplayFast.packedGroup 6 0x47c52f8a5b16022fe45fd82ab1e2d349e5428df89eb331a47ac8bf293fb0af422585311b8d400e8018b9e94bb286c50e8d509af32ae46bc8c5a99c32ae42aa8b9b18612ec64bc8c6f184a2e3a81bcb89206d322664489ad935a296652c8bb119c229744fe8d27178a30147d78ec9168233940a58643126a0cac5d98ea31022292c5d88ce114ba27f46028bc51f5e3394861800a9497341c12b844b1ade292c11a84dd16f63bfc1e88dc694972ec46708a5d13fa30145e28faf19ca002c6298a5916823bc252ecbb119c229746028a4b1d92343c7d78ce518fa266252eca4b14ba2ec452c8a0d1db6367c69f8e031eba31ec8028fe320862e940058c531fd23d846924fe99fd2264433b8d91200d297662e8bb114ba42dc8138c13180a367a525ca59168e31745d89007149643245508c791ffa34947f1823112ce3a4c15e8d4120be19dc47e8fdb0936409c72e89dd180a2e4c59a8b5319f13a4e5258bb1154231e47fe8fe3200e259c52c90c91a4a08c47f48e9313de350433b860b11fa38246458e5d13c6264c1da817b1cf13a4e6a08a5921922a8463c8d251762338462e90071fd219dc33688fd0936319c64b8e931cc232f453f898f132640146ab814b1fb61f2c5ad8be499f324d460d8da69a83401c5d88aa118f23ff47f18ce11a8204042c38cf91ab6282a550cc31193642dc46b867714b243245508a0d176233847aa90071abe0e3c60c8ced151e25dc61890c31736326c4f28b9704ae2fa46fc4977801633944bb8a75172e282c0808a7f1a7232fc7ec81c712ce381c5238c1094ff2bf40ad8cf494172ec4670897714d62d342988a59168e2c8c5058dc71be629fc6968ce114b2292c59182b70a26303c5f78eed1c9e127c2b68307186e2aaa696cdfd0faa0a1c3828e110eb206c41878aab1c2e3cc432949778a6217cc52589771c31430e5258bb1163a2fa452c8b23169a29ac86186231d6525de2258dc71be607644bb4bb194b22ec45a38faa97632ec46968c051d9242ac7d78a59210a31f44cc4d2d9762401c52c8d2d17fa2a845068edb12fe41c472b8f5d18f62e6461190b7168241d48428d011a4a002c703905518a6356c0e38bf10a8e35fc7ba88a9103e265c7788be116ca3892855c20f1fd12ec65d8853119b62fa48554bb19762301450390a519c63174811840511ae26647d78baf215630b46378547038e30c464d89b313322fbc4cb8ab51f62401c52c8d5f071e306428987ff181e3a9c60d89610bea30440dc8d1f18de151c0e38e071862292c4d98999175e2fbc8038a591abe0e3c12b8aa520a62ad47d88025151e2d246858ef10cc213746208de712de277268fcd07172e347c64d8b971366296455a8fb102b62a3c5a48b530ed6354c6d44d1f82b62a3c5a48fee985b31e46168d1e9763281c8528ce318ba408c37380c1200e29646af838f18322a845cf8a0d1db62ec472b900518f230c47aa8c9b197e071c703898114b217d45d48c829303304482a898117e230f4454881f0b7a26645d78e891bce29046b0851303a6363412b8059089641e46b790531bb60f4477f4d8da00e06e46af838f1a0e2e5c0898d8d170637cc6e387cb16fe421c6204e25865238924cbca591fa32cec7e84999856e35846fc8a6b04ae386a671cd5f071e2a845068c7519c6381c6028f55038e2ec465f4ce39abe0e3c63a8ce29303401c0dc897d1fd226044cc8997133a37bc0f45023954228348138b912045281e52c90850c86282c5038e4d14b242140058be919b616f46f38a411ac1401e5258d5f071e306476781c70a8e31bc60290071496268c63c8d5f071e306476781c70a8e31bc6028aa1141a3d5485b867719be29647f489912142292c2de8a0d1abe0e3c60c8ecf038e151c6378c0515423d545de8bb1197e33940058cdb152a052c52c8b41195e407c5df87d51de142867ec8d9f13fa34fc7ae8cbf219242847688e1d148f31c463a4a959482379a5deca59168e3eaa525ca4b14da31145de4b999d923d745cc4ec994ba3b225e2cfe914162a545e24a4b99c229645258a47189a3014536902d20ee2d1c6548ce114b231346028a6d205a41dc7698dbb05ba142c1798abb18520e5c8394dbb968e36ec62e900b186231e4692904f209532a67d78cab1952002c3218d071d5610546228c629da729645a382bd1ac23fbc2898a851a0d413e63c904f18f231748138d5f148e31bc2a381c71c0e34047698c33004209b452e8d651d9a3002619cfdb09aa076461981ed13d2279c6e38dc1089610547f8500b94b22d1c6dd900b19da429c16e850b05e630ac8394ced94b22d1c67650738a160bcc6e35077989a30147f48a0b178a41dc536907314b141de7d78a958766221c6588a8aa14f357c1c78c1918f231bc2a381c7182230c454790a715fa381c6808c5d204e0ce47698021152a41dc5524a9598ba409c19c8d5f071e306463c8c3118de326c5478547172e071c0ad8e07182234048538a94a0ef009483b502d989a301452e902d189a3014536905d1eba31bc6878d3921420adc6b0505d989a30145368ce11fd23ff482e8fe318f611fc7d78cab00162fa46b0502d9a4e3b266098f5d20b9313652e8d9f189a283476d8e031fc63fa46708aa1132626444c78a5913fa2d1c69f8f551abe0e3c60c8ec913fa3384655800b1d56190c52c8b471496) (ReplayFast.packedGroup 6 0x285c7b24d379a6e32d2751cdd31616349a65aca5918ca3d0c4a98bd91cda3e7a69bcc65216a0e3c60c8ecf14da37f41fa8c309f1b29645118a211d1531a6645895e9d9b1c7c75d8e309af32de46bc4fcd9f9a26b25bcc9ad15663f32693c9ad18ca3b845128bfaa16b31947048c72972b1dcc77c4a338e6e0b8c5e18d631466283c32189351c9a2af450d8d129eef3b6c72b8aad172a3dda519cf2f1b8e28cc51a90b51bc93cbe3388a591f9d3fc652c8c1c963b2c7451d8a371d65254668890031ef62e765048a8b173938be5fc8ab315713de65108c07980e400a4d2ca5918b23d5475c4ec993de325c62e4e9194da10547928be91ac12dd66128bb11db2288c5108b9f1f3d351e52c8653066e393c64f8a1314ba392a74eca2314423e7a645c9ad14b2047c24d8c6518ba322c684874514fe32f474e89ef192e29ac51288131c12351c7658b5301c226cc7a18c73071e306460e854718de301476d8b751d223b2452c89ad023e126c6328c5d191634243a28a7f197a3a7451288131c12351c76589ef192e2d4c7a18c73071e306460e854718de301476d8b75110e0ecc50090c7144628844d28e571ef22532764cd55207a2bb45718ec912ca38ac5c08c150986369c15e8e57172a3df2764ca59023e31947048c73071e306460e854718de30147a190c7144628844d28fed980a3b6c72b8f7912993a7608f849b18ba322c684874514fe32f407089b319ea3c245768afb14b226b408f8c6518ba322c4f78c97144a083c76583b316a63d0c7048c73071e306460e854718de301476d8b75218e288c51089a51cae3de44a649a594b22884511811f18ca3d0c15e8da7162a1942863cbb120063df468882bd218e35f2645c11f1c122dd462e881318ce322c4d28e9d1fda26b408f8c65144a02a47648eca9c7f31bc5fe8c2517c235f40758c530ca2333a7f6c9ad1d3a26cc4d2811f18ca38244098c8b18ba319c5ba8a251a123b147f6811f18ca3a7462e8c67186213d44608df9135a296408f8c651d3a28941078ecb1e8626947048c73071e306460e854718de301428987ff1836333c15e8fcf1ef93fb67648ecb1fd63fb45728ae31c7e26ac7174ec994b2047c6328f431c1231cc1c78c19183a151c6378a0104ae30c427a8df9056e1ffc5f78c1b1f6a333c61282bd1d91331e6638ed89d933b645564e419402301476d8b9f1cae400c76c89fd184a314c7da49a795ca27c47814e9d9366047c704881319163174684874509363a7408e8b051e2a32f47d88afd161227ac79b898f132639ac4d38e4095832e547bf4a0196962d2470fcaad184a3b624d2c9ad023e319470488131916289444389a5161e3b845fd49a5823e38244098c8b15922bec6848745023a204c58290a320de3cdc4fa8e6b134a38ba5bac9ad14b22dd408f8c651c1231cc1c78c19183a151c6378c051e862e5474e8e391d72289470f8ecb18ba34243a28a011582319c57c89b91e163c544098c8b13be2c3c61884f51d923df44a88ff09d93047c6328e0918e60e3c60c8f431d3a0af47648ccf182219442e58be91e5e05ec80d4a0194b226b408f8c65144a387c7658b75172a3824639838f183230742a38c6f180a31747a18d090e8a126c4438f7d140226b452c8b75023e31947048c73071e306460e854718de30147a18b95110e3df44c98a251c3e3b2c74e8e391862317424d8ec514ea2e4c4ef8b0f1c7e3c5415e8d269403319c64b8a7f197a2d2c15e8fee9a4f23046934e1f95f226e462e820f1fd92dd64d6811f18ca2be44dc8a2518ba2dd452c8b9f023e319474e8e391e863824639838f183230742a38c6f180a3b6c57c89b918ba3b1440a8d090e8a126c4bc8c3d1f9e130c70f89ef1aaa325c4438e571e923c5465e8f0316160aac5008dae9c3f296408f8c651e862e7c7048c73071e306460e854718de30144bc8c3d1f9e288c5108b151d3a38e476d8c5d1d8a204c6338c8b0896277c5878e1f1326221c71f8e5713fa3c5270fc11f18ca30c457c89b918ba34243a28f0b1e023c545b588c109ea387a5bacecb041e3fb27a4cb5316960af46d34ee198ca295c6184b95944628845ca4ff195f2267c6848745023a2c144438ac921463cd47354fcd944a3f3461849e994ea319c62e49e7a012279c4f48ff09e7329ac6b04dfb96a619445358b4d1b4e36a42ed8a630e323b9c6fd8e1703a6287479c4c8999123b845478f4918e525d63688ad118fd316e4d68a5717f6316c5598a2495b70fd46838a6b1bed34ce6988be0a11b258c8464fab968e3eaa75dc7790f323aea68bcb5f1712345a81dc9632075362e585817b1b1540d64b2903498d726cc6354d7d968e35f2673cd3319cd36b656d8dac9e472b6c7914f3792ea3cda798ca1d1e61285650a8b749397272c5bc4c31991230c47664a2598621552857cc6f215d40864d89020945b0bec5164e55944a395281acad1206926f61e989bca12f154484b498592ce26126c0c9671b0141a659e90689ab3278c6ac4f63967e3d8a7d8c9b31f6138ce4b18e329ea33d4463450b992da42e27c8c9b91f213dfe7c68f7e9dd734dc7754ec994b2176c7648a6904ae37e428987ff1ca6306c6724ec994b22d2c2ed8bc51d92325465a4ce589ea333a764c1d3030637ec5418cce978b230427a8dfb17d6333a85dc5cb217542de4d68c69216e))) (q (q (ReplayFast.packedGroup 6 0x296469b85d71a4e2c2c6c18dd31d4624dc5648ddc9bf72c2c1a28d8294b32b6469349ad98ca3d0c6b18fa50c8540ae81589ac989729646254eb194b23ac254fca59153d39b652c8e6c95bb296456e4fcf94b23f3a7e2ca591f892fd65fa89ac9d1729647454d3b94b234ea765cecb13593d7e7af89ac983b296460e4e5394b2394a530ca5914c1382e52c8e0a97f72fec4d64b1594b22c526a2ca591a89392e52c8e4a98b3296462c4ce994b233a27d1cbfd1d3a3dfa563d0d312bd33665398f32a187052c77c4eb39e623942867c7d71b2d33ae52c90b5071e306460e854718de309467589ea965b21f46bb4cc7998e2ab2751ce6b1b5e22cc79b50bd8e4a349a675ca59216a0e3c60c8c1d0a8e31bc5fe8c2517a233ac6088c58938726b485a838f18ca289415e810d1d96310410782b9138527ae6458af91e0d33ae2e58d269a6f296485a838f183231947a18d3719d63ac46258bfd14973a747bf4ceb98ba33ac64b8491216a0e3c60c8cb51d9e3be40058be9199133ae6758a59135a31947a190b5071e306460e854718de292c4af89eb217a2dd48698ec5102a2bfc4f48a2518ba126c5a28cbd1d4629645988b2d216a0e3c60c8cb51d9e292c6328f43183a151c63790bd16ea433c50b8a73148a10547928cdb1d660c1c6f34ea39d9602044258ea299d742d41c78c19196a3b3c6758d28a06702044258b0b1ba5434e57f89b11e0d2f765928bdca19f29644af90b5071e30646328f43183a151c6378c0512f63b6c701897d215e433c8698ce6a17b32d485a838f183242f476749eb94b242d41c78c19196a3b3c6328c1d0a8e31bc62e8f4313d6296463290b5071e306460e854718de3d0c8198b751682430a4f5cc9713d633645638b7493d726b452c8a4b216a0e3c60c8cb51d9e319460e854718de289462e8f43093629d45398ee118622fec5638b750b960aac6088cbd1d2227ac1fa8f25168a0c5c3288df70b4e3e8c80f8dfb1b52144c0e986010296107c51f8a671c8e2eec5da8d6b153e345c6f58e6297db3ed461850c394da35c2819cc5d093629b46b88b45197a317e1558d269cc704fc4ecca150ff92b1e85a838f183232d476790bd968229cc67590bd1df533664d68c65144a317424d8b5916a62fec1558cbc99d727ac00550bd8e0a0d3c85e8df6a1b329c45aa90d893d729b46328be91bee0fd46184d7184ae3edc6538df697bb190c5ee8f939432287472850039f6a2f346fb4a4b9ac632d485a838f1832002c5f48ecf18ca30c453683f51bf932ae52c8fcf0c8632aa69bca59216a0e3c60c8cb51d9e31947a18c1d0a8e31bc69b8b7514962fbc15b8f211861257e52c8c651e8642d41c78c19183a151c6378c051db63df472b8e9c9a6f296457c8cb5216a0e3c60c8d37182226cc6458ecf18ca3d0c60e854718de30144bd8edb1c0631744be849b12be34c47828f0d1a4e30c45b2809719ce0aac65e8a6d07ea3c8415b85130ffe3e347238bbb1f4a400c7c98bfd1a222f8450b8b3f0e323aa43f78a150ffa036c7f78bc5192d292e52590b5071e306465a8ecf1ae20adc7904a4b98ca30c26b8c9ad14b232d485a838f183234dc6088fd113662c147678c651e8630742a38c6f180a25ec76d8e03144a31744be8baf1f1a35c452583b313d6295c7da8bfb15da2d245a38ad91e2a3c2c166846119d63dfc5fe8be11efa33644b28ac919ce3764563871f13b234324f5cc65186135c62fa8a171ae213745f34a4b94b231947a18f8d216a0e3c60c8c1d0a8e31bc60289509e1b26cc6458f8a9a6f29646328f43216a0e3c60c8c1d0a8e31bc4bd8d37215e26cc65a8e0712ca0ecc7868f7f17fa292c8518be113d640ec5ba8e6311fa31c463a858720a527ae52c89ad18ca42d41c78c19183a151c7868f7f17fa34dc85783b31e8631bc602897b1366292c8518be112ca32d47678edb1c06289462e897d1c12126c67385051bb2182c33688fd13d6317c443903298bf32f47bb8b3f18be3fac8618ecb0ffe0af460d8fef17da333a731cacf0766259462e8e63185e3e547338c5f13ea3fac7884bed986239f627a8c9698bf23f430589b3160a38247858f091cfa317a525ca59059a33ac230896518ca3d0c85a838f183230742a38c6f180a3b6c701897d14953c3652c90b5071e306465a8ecf18ca3d0c7e785132185292e7ca8dd90a0a339a861ca6d1ac142be52c8c651e8642d41c78c19183a151c6378c051db6380c68889511ef22a2e5118a8b129934de52c90b5071e306465a8ecf142e2dcc60e854718ca3d0c5368d37056e144c5f48bef175e39147238bbb1c923e9485790c3149632d469b82b7175e144c7238bbb216a0e3c60c8ecf14da285c78690b5071e306465a8ecf17da135469b85131c8a2dcc7708b509e1b1ff47b28a149497292c50a87fd0a2211c47864bed94b226b46328c5d196a2dcc69b8be9056e2ebc7a185131c8a391c5dd849b1f4a42d41c78c19183a151c5f790af2186325c5c985311d9e29b450b8a250cb214445b78a150fee37d45bf8bed12e619845fd8cbd1e2a2c2c4ef872520b6374a5f6cee116a1416e6c18674a18726b485a838f18323b3c5368a1718ca28944f490c3216a0e3c60c8ecf14da285c7038c5d1fd6083c67a8e9f011a292c63a905b142a1bec5f68510a1873b2c20a8f250cb22d645ad8b509497) (ReplayFast.packedGroup 6 0xaf433089a51eee381c44390b918813fbe6328c5d1fde30c464b88c1150a37e2730c97d12f631947a190b5071e306460e854718de301476d8e0319ce2d2c5a48f77207e2dd272fcd371cbe27846934e5f95e2126c6328c5d197a28947658d591cbe398469b8f4d1d922a4c56e90bd0e8a3b0475f811715fa356469382ab161629646d74add95ba2bbc5ac8bfb138624dc4ba8ad11bfd2b767648d3712da2b7420a8e9518ca3b245358b4d217a35644d98b05216a0e3c60c8a25164633ac15b851317de3b846188bfb10822b645f38d0d13423a3477485f5182232d27a6cc5d1a6e38244f48e6f0b023d32560cafd1366322c69382ab1e0d37fe25089cb1bfd2b765358f330a2633ae5358c6518620fd46fb4e9598ca42d41c78c19183a151c6378f4316e92a4e7648d370da2270e53590b5071e32d47038c41176a144c6b04af18936317465e8afd1ab226cc69b8e0914fe3c2c73789e31612264c7344e29882a3362663d0b5071e306460e854718ca3d0c5a58b3f198d35662308c651ab238a48518c31131e0ecc4438af106c6319462e8f15144a3fac76589b3191634c44e14e2998ca31746ac8f15144a3fac76589b3216a0e3c60c8c1d0a8e31bc7a18e2918ba356478a8a931fd62e342ad84611366322c69b8af91d2a2d9c6328c5d1e2a28947f58ecb110e1844675898f110e2be45b38ac115b933ae64b8b5314d633ac15e8b4b1b4e19445f48df707ea30c2675cb6d18ca3d0c85a838f183230742a38ceb174e3e8462c8bfd18222f8422a8b3f1fdd3a566aa8f010d3e278c2c08f05133e34dc4b6897b13662c146328f43216a0e3c60c8c1d0a8e31bc6028edb1c0625f40b488d919ce3a545678e2a9c5338a444383b30c22263c4808a01218e325c56e8e41186138a66328c5d1e2a28947f58ecb1c5230c457d8aed12be319485a838f183230742a38c6f1e8639f43288c531f6a2dd2714cc6518ba3c545498a251fd63b2c5c68d370ab61ae42308b05216a0e3c60c8c1d0a8e31bc7a18d550d3e16044f889a516ea381c5a48e2915922b444af8c41057a2d5c6d3865118a62fb2714cc651a6e25b45128e291c563cdc74b8ad917f6325463290b5071e306460e854718de30147a18b7f057a33147bb49c398ca42d41c78c19183a151c6378c5d1e8628048638c9715ba39067208e9c9cfb0af462e8f491cfa333a625cc65216a0e3c60c8c1d0a8e31bc6028c5d1e863ddc6188c4b18ca3d0c85a838f183230742a38c6f180a3ddc15e8b7509ea333c4e186509897325c5358f490ca22fa462549c398a636b256ecd3712da319485a838f183230742a38c6f180a3d0c56e8f7d1c0e270c5428df9118230c26acc97b08c22c1463290b5071e306460e854718de30145128c5d1e8634dc24d8fb11ad23b2c6ac88870766264c4c78d6b19ea27a46338b931a2e35ac4c7899312f62c1462e8d3709363cbc65e8b091ed23cf45758ad91a4d345e7bf89511efa345c4bd8d3716123da479e8aeb15b2349a68bccbd057a345c85a838f183230742a38b671c7d345e5d8899f1a2e2c3c6934d179ed23cf45754f2f910e42d41c78c19183a151c7978bfd17c203ac63290b5071e306460e854718de30147a18d17199e0af47bb4f2f98ca3d0c76c8b9f1d392b06225888716da31947a190b5071e30645608bfd17a231647978c651e860af45c74f2f99d6304422a8f2f1b8d2b066328f431db22e7c74e4b8f9f1a118c6e34d6b8766221c4bc8c6518ba3d0c24d8afd15f232f46b5849b18ba2bf465e8af915da0ecc44390c69ad7325c6b58ed9171e2e7c74e4d6b98ca42d41c78c19183a151c6378c051e862ff46128be101d635ac3288c531a2e25446be8f7c9ad7319485a838f183230742a38c6f180a3d0c66782bd1eed345e5108a23162a19427f6cc0d000d431e5a98c65216a0e3c60c8c1d0a8e31bc6028f43218e288c5108fed057a369c58a86509ab326cc62e8d3709363c2c7848d5901c227a45c94d699a6e382445b820f1ad136b65a48fb493d72d147db50bd9d9229ac6938d3702f62c2c85e89e11b06118453f867518ca30c476490b5071e306460e854718de30145128f431f4626b44fd89eb16fe16b41db8421004226c47658f771b5a2dd24d6cc65216a0e3c60c8c1d0a8e31bc6028f4315da2c045818af716ea3ddc4d68bfd17c212647788a3f97de0adc625c3f51bed3a8e4f08ea29f4742d41c78c1918ca3d0c7588c4b1f4527ee6e989fb1b3127ae4f58c65144a16b4765802108420edc5bf8a6b147e33ac68b8c651e8635ac76c8b9f158127ae6328a250b5a3b2c0108421076e2dfc5358f43216a0e3c6d68ba718b2381c62087cb176a19c46328a250b5a3b2c5bf8dc09b5b2c8c5358b471b5a381c65a4dad969a42d41c78c411a922d6c3e58bb5163e3c9c7948145166e28746d6803d1b89345e85a8d171c0e316467489eb1fa5345e59e838f188235245da8b1f007a05146e24d6ba16a0e3c60c8c1d0a8e31bc5fe8c251d622f84645902899d72dcc63290b5071e306460e8f43155a2e9c76c8ceb197d28fe6328a250b5a3b2c21083b714d628fc63290b5071e3d0c6948643176a310470389a4976b2d6c3e58f32947f319485a838f183230742a38c6f180a3d0c5a18f769bbb42d41c78c19183a151c6328f4316862ce46634ea3961605ec6c14a59938a)) (q (ReplayFast.packedGroup 6 0x204475b4fb796823edc868800a9e3f41cc78f4ea392ca31c285bc9b1216d3c7651e8a5f147208a45588d5101363c72770d0c316822ce47a18ab70a8e31bc632811f1efe2ff46128d3117c137766ee8df698bf297c52d8b758556366a79dcb9304ae002c5f48df89c6b2cfc5a48f58939727ac5a289351836369a6cdcbf917f5292e65e896b12ae3dbc56f8c411af20e3a7cfc967107e361a7c5c9b51f1539b64a98bd91cda3e7a81bcc75206e30424cdc99b1e1525365a5810d1b4d266e4cd8f0299e733cc4a64ed99db22e7c52550578452415a660c96704623302583c4f5199d420e5fe8cbd023e31bc8414d2b997a047c4d88b011e0934de65e88d713662bec4438e2713ea3c2a65acb3f01d636a27a5ca2314422c52509ca13141e393a5c9c4911df12df65a08eb5069e3bea85acc19071e2dfc179876b043630e44bf8ab9216a32245be87251ee22e4c4ef8fc896fb30641c78b7f05e61dac10d8c3912fe2ae45fc8c73193612246408d450a8e31bc6028b7d1e9630641c78b7f05e61dac10d8c3912fe31cc2448b7d1a8a151c6378cb51a6d3d2e7e48b971eee2e6c6448b13216a0ce45818acd13f62b9c1558b8114d6151c85a88d719020fd453f8df7056e144c5f78c7d1e662cc47da8a9717622f448618cbe96fb25fc55c8c8916262b645be90b5067209b40fa89d71e962e4c6958b03159a3f244fa897b1b322c1c6cd89cb1c693dc63d187251ee1272e4e581811e7616946ea4cb5959a09445734bb7976e37ca69bcc81180a3dda5c9c97f15722fe46398c9b172e322458990b5067232044fd8af716062c047bb83f5180a34848298ab49e9732043d18d451e963dda7d1ce2f186137d66648bb71be935a685a8d791b163222513ca231442289a64bcc6f197a047c5fe8c2520522f82851ccbd11ae428a65eccbd17d231746fc8f3904ae325a65eccbd001635a45a28d289ad335a47d149a5966e24d265ec49b18ca317465e89a5172634dc4f18d6912f63d0c85a838f183230742a38c6f180a3b6c7018a2512fa32d47d18b7518ba325c6328d2718612dd65ba89b118be3b845fd8ea318223fac08e8d091bf6015c6738d831592257c4b690af131e3ea26c1c49b18ca31744d28b93161228947708bfb18be34dc4f18feb023a360c5b7897d12f63d0c85a838f183230742a38c6f180a3b6c7018dfb19ce3b142b78cb513623a8c6088c9718622304580899f1c0e2c1c7358f2b182e319462e89a5192e30c44608d691f4632ec0058be91bf1305e4af83291baa2dfc0d58d490882305c6fc50af9a6e278c6328a251e8616048578e69146624547654feb98be2c044d88f069d47317c5808d371d46047478b4d2796823edc5d18fb4947f29ac51f49a59ad23e8c6328c31134a29ac1fa8df7056e31f4694500387ea400a4d2cc65134a317c85a838f183230742a38c6f1e86349c5a08b749a4f35a47d149a59a6e26944f08d26934b319453590b5071e28947a189a51c0e3fac6208c3107ea2e9c63289e915e242f463290b5071e306460e854718de30147a18b4116862dd47bb8ac7219640ca85ec84b144a42f485a838f18323d0c4d28c111c0e3fac6208d7717f62c2c5358c31135a0fd46fb82b70a262fbc63e8fa517fa319485a838f183230742a38c6f1e863bec7da8be316ea22cc81490cb1b5d2e9e6fb8ecb176a144a7f5cfeb18ca289469b8b0d1dc22fec49b8d829bbb2fa47924d7796b229ac43e8d770a263582578cd691f453fae63289e91ad242d41c78c19183a28947a1811d0cea3fac765903315e237747588cbf174e2cf45a38bf320522a5a6eecc65216a0e3c60c8c1d0a8e31bc7a18ddd16822d0c8148e1e95e32bc4694800b17d23ce2819cb032066349a7f5ccb50cea04746328d69216a0e3c60c8c1d1e86381c7f58e5f21a640a46ee8cbf1e9e2e9a7f5caf11e720adc63e8d289cbf35a47d18aed18ca29ac4f490b5071e306460e854718de3d0c79c8b411686144c6128bb51db231045568289161a27ea578cd691f4539a65848e689c13002c6944d699ad238245788c6518ba397c7f58d59191642d41c78c19183a151c6378c051e8634dc24d8e9f12da083c73390b915d22b245678f691eee26947308b931c0e29ac5a98c41021a369c3288be91ac135a662e8e5f1fd635a2704ce5f116e34da578cc6518ba397c7f58af11d3e126c65e8d59216a0e3c60c8c1d0a8e31bc6028f431a6e38244b688b7041e42e47338ae915aa2b247b48f77134a2e4c7378e07169a29ac85e8ac1188230445ba8b5b100a238c5918b471de6194c6298fcf1ca21dbc50e8f231b8639343ad812b141e351a72fcc5d1cbe31945128ecb1a6e25b44bc8d59216a0e3c60c8c1d0a8e31747a18e0909362a146258acf1fde40c44438e67170216047a68b930ce2144c3bd84c314ea29ac5a98ccf1b4e37dc5318b3f169231dc5d8850b1be93fbe6ac8c65144a3b2c5428c8b1e8642d41c78c19183a151c6378fef140234c46634e5f9e2a397a7a6cc5d1a6e126c5c0858121662e4a625cd5918ca28947658a85191625ec7a190b5071e306460e854718de301476d8e0312fa26946738e611c0e312c69b896d216a0e3c62e849b110e2b2485c8e67188216045ab8b931b4e29ac7a64c4b98962be47864f4d976a130a542cc65216a0e3c60c8c1d0a8e31bc6028f431a6e) (ReplayFast.packedGroup 6 0x266c5e88c59146a3194640838f183242dc8098ece94573ec45f050b79e862a3c57e8a35156e151c6378c6511ae26cc85b904d1e162dac5158b3d167630947d04a2b953a3d7c5368f4314ea2e6c4cd8bd118b2381c51a8a8f18ca32041c78a3d147228ac5849017170231045418fad1be637046fe844b03b239ea515c99b17a23164640838f18322824502901b056e074c5168a2a950728f451c853108c62fa47428dfd15062ac254ecf4313362a3c63288d719020e3c60c8a9d1e86266c5e88c5919020e3c60c8ae91d9e2a3c55b854718de4194574899b17a23164640838f18323b3c5c9800b17d2332a832d065210a3be40a58be31efe3ccc6124a9d953a3ac2832cf4319362e5c4cd8bd118b2381c51a8a8f18ca32041c78ab70a8e002c49a8be920ca31d437d81131d4e25645f04ea79d4e353459c8f1c95d3266c640838f18323d0c5748eb11b3a2a3c55b854718de3d047ff8b4116862ce45f08f33184a381403f8e569fff3d0c6328a8f21822e6c535899b19020e3c60c8ae91d623ffc58e8c9b14ea2e5c5e88c591c0e28d455b85471412281451c8a3b1a52002c32189351d5e39346a68ea70b7a052c78e855717c22e1c2c388b3052641ec7214b1d969a28245028b1d0016427c7d34fff9e86266c640838f18322ba47588c9b18ca2a3c8608b9b14ea2e5c5358bd118b2381c51a8339156e151c7ff8d29165e2d6c5768b3918822f844598b0c96b72d3451b8a3b16b6169c7938f291d1a3a9462a88e7143d2c3658690ce9fff3d0c6328a8f21822e6c0058be91e712ba67a18c65151e43045cd8f43151e2bf451a8c6511ae326c53a8cf5172d36767a18c65151e43045cd8c81071e266c5e88c591c0e36743eb8c4116b6020464d8a75172e2d3446b8c19147a28dc53f8eb115d23d0c4cd8c81071e306464d8c65151e43045cd8a75172e235c53f8eb117a231647038d9d0fae31040408f411ffe28e47a1899b19020e3c60c8c9b18ca2a3c8608b9b14ea2e5c46b8a7f1d6229ac5e88c591b3a16b46088d511c0e1f5c6208081156e151c637811f1e82329472b8ff91c0a2b8c61289b118be3c5a7ffcfff16b629ac5a68a3d146e2c7c5a18b37195d2ba65748b1f168626946b149bf95fa26fc7854ae999623e7c5ce4d9d9e86326c6328a8f21822e6c53a8b97146a0ce443a88b71ff236745748ae313fe365a4cdc99b18063bb47a18a8f18ca047c5808c5f1f753bb654b8eed18a628e475a4eed801642124cdcbfd1c0a380c51a8f43151e319446b8f41173e26cc57e8f0b13360ecc76b8fa1173a42dc54b8b470ec216f466b4c0397fa38147018f43151e32041c78c1919363d0452f8ce918062e747768ecf1d363d7c7bf8a5b12ca2a5c82085a91cae2d1c7c78415173627945cb82570896016466487ff03a62fa47538a2d1ade14c478f4f8f9e86381c632867719020e3c60c8a391f1e30446388c7502022edc832504197fa38147018c03173a3d0c7768ce919020e3c60c8ecf1d363d7c4b28f7f136a381c6328677208237643948c75020241945f485311be53a6e6748c81071e30647768ecf14da2ff47028e0318062e747a18a8f1e82296c4b2868f152e3a6c72b89b51c0e3d0c632867719020e3c60c8dd91b0e1ca43bc90369d371a3c7a18c6503ea2c0c5648e9a9ddb31146018f43146a2a3c6328a371476404c5cd8b4d14d6358415b8eed1d193e7e4da8f4318ca19dc3478f9e980733a45fe8f43180633a45fe8f43151e319408f8c81071e30646498ecf19fa3d0c5358a8f19020e3c60c8a391b3630442fa8be7177e348a67eccfd152e26c462f8f1698072e6c4bc8f43193627945cb8257151e28d46328c81071e30647a08b9f147228ec76b85bd00b2404c2ab8ecf180629b40e98d72992725e450b8c9312763d045cf8ed70b7a379a809c58116132c248094a35946a3d44640838f18323ac45e48a6b1dc2002c5f48d609dc33b846944a5b96023d0c632811f14be296c4dd8b751e0d3cce7a18c65023e317c8144a35946a3d0c5478bc914d6319408f8a391aa22a5c5808c5f13623c5a6a8cb411d6a2efc6574a359ea233a47038f43151e326c5e48a75172e212c7af8a6b19020e3c51a8d511ea233a4640838f18323ccc767897d17fa38147a18a8f179229ac5a68c6504da047c7a08a37147625ec56886d11aae30446b082b70a262ebc7468ee90b7a379417185f51ede395c54b903f0cdd35466208bb50a26358251acbfd1efd3cce7a88ab7197e33a47038bfd1e862a3c64d8bc914ea2e5c4258f5f14d632041c78a39082a3dfc6b082b70a262fa47428bef176a3ccc2988c41166237cc7788a3518be2a5a51acb0d1e86319419c8c81147a28e45188a350a1635446a48bf309422bdc4fd4bc99e862a3c5cd8c9b13ca2e5c4fa8f5119020e3c60c8c651e822adc51b8a39147642dc5e48f431736326c4f28f3b172d2f266748eb1197e2ff454b8ac31c0a2f245368d61056e2fbc7788b2b168e3a3472b896f142e2e742d4909c97933d0c5618e07151e319433b8c81071e30645048a05147228ec76782571792366c6088df9056e2fbc7418be70bea2e744c28c7519a238326cdcf4318ca297c52d8d8b1b352f265f48df8972b2e542258bc89f6f31147a18a8f216e3d0c64d8b9b13ca2e5c55b854718de3edc6128f7f2186112c3218bb31c92)))) (q (q (q (ReplayFast.packedGroup 6 0x19440038eaf1d0a347452e8e8aa02732f45c68f411e8600948094a69933629a47294f139eb22b945718c7e95471cdc7654fd3997e3f4a599cb331979381e7038e6c9f0f32f458289c11f0d386670c8a24a11b39e431487869ce32adc7384a558b52297c65e89b514aa2b2c4b18ad7160642346d282891e262a8a567ca97197a2b3c4b48e2115ae27143478e27136a361c7668dd89f3f2a3c5124c819d7a34ea5a8ccdd1979386664d8eb99e862e5a7aaca6d1bed3166005814b1df53af61fa8a6d1bed301e4cd8c0692a73f34512865112a6266c7e68a2516fe19846748ebd18b23d5475c4953960e254c5a4896f1c31254e3288b07199e298c4a98c1d18322d441c749538a8e254c6408651160e172c7cf49539c3225fc5358c731bee0e3c2898c191822254a558c719156125be5a98da696a325fc55c4f9f9ebe32043288e1916a6369c57689b11e2d320676c8c6f1849313e4b583450d253af652b8e071d7a313c1c7897f1571313e65e8ed91c0e30646208c1d182236842a385cb18de309275ecebd189e32047678f9f1eb232f45698b1318fe2e046df8a6d0a2639145dd8b510cb225bc7104f9f98820e3c4bf8ab89d7b266c7af897f18e60e3c60c8c1d1d9e30442a38dbf056e3e347e28bb10b9626c475e4ce996923ed45f782b707ea37e25eccc19071e25fc55c49539336254c5ec8e4a990330e45698f59183230e41c78b131572271c63f4d89867232f27acc26d197931962028cbca0d3030465e4ab791ae32f27afc11f1979297e0fa8cbc952f19dc65e4ebb98fa358a76cc99b1db12ee64cd8f4b00162ee2551c9c5136a19dc6c38dd91c4e1c7c7188ebb1545378e63e8d2894232d0c6944e6d933639b2513ca2712a126fe1d989be962b266c7c68951076626fa50cccdb143236ca66dc99b19b62c54507ca0f1422378a702cbe11d620ecc8514c47983a151c8414cd985ce33627a0ccbd11ae326c5478a7f172d279e6448c1519c13d0e53a8b9a9337266c5f48f431ac127965368d609e87266c5f48f43193629ac5cd89e5172e095c6fc4c5d93ce31727a3cf4718b9266e4cd800b1e822d2c6948c471c0a2a5c4d88a5f1ebe2adc8348c65197e3d62632cf4318ca235c501820f1b1138166238bfd1c0a380c640838f183241a46748c4717fa38147018f9f173a3d043b0899b169628245028e0d0b7a335a674cce91c0e3b3c81a899b1e822d2c5048a0514721d8450b8cd50b7a383281acb9d13363d045a58a5f1ebe1fb413a876f1e863194640838f14122814706903518822d5c0868b1e99d3297c7af8f4318ca235c62c8ce918d62fca7cfca5f1f3d41a67a08241141228148348e0c988f297c7af8ab70a8e3d0c63288d719020e3c60c8eb118d62f847a08241141228148348e0c9e83297c7af824119020e3c60c8f41188e3ac41078b6a9e83002c4cd8f41168a34a27a0cf4117fa381472b8dc5156e3a646748cbf1c0e373c57a8bf31e82381472b8a5f1ebe09047a18c6503ea3d045cf8c8112f201fc76b8f9b16c214046a4890f19ed373e6e28ce91d32297c7af8dcf159201fc7a18c6503ea035c6624dcf8ca2266c640838f1c0e31045ab8dcf16fe369a6e7cf4318ca2b2403f81f51b49311e005899b168a34a26e2ca5f1ebe3d0c63288d714063b7a74cca5f1ebe266c7a18c65023e2d2454b903f12f625e44be807f1d3219ba58fcb1f1b8a0b746238dcf08e2372a82cc07f20b1297e005899b14be2d146944a5f9336194430e85310482297c7b18b9514ea2d4c5a68b4b20d20af4697907318ed2d364cd8b9516a629d45a68f630ca218742988241147a28dc52f8dc91e86326c5ca8a75172e266c5a98b4d18ca235c55b8547147a28dc65f89b301c238d481e8fa114d63c943e58ee71c2e2cfc5a490829c6b266c5ca8b53169a2adc2a38f41147a28dc72b8e051c6a19847738e17167e2d248414e358ca2266c5ca8b5314ea3d8c5a6861d0a6228f451b8a5f1c6a1f2c7738e17167e333c63b850b1b8d38d64cd8b9516a629ac7924dc99b9238d44cd4dc99c2e3b9c33087cb1a5e37242858a311f3631da5cacf6313363d0c120857519020e3c60c8c65156e28245cd8e19089627f45ca8b7f0cc211543b5908f1c0e2c446088c41153a016477f8e110aca16f463a8ac3197e3dcc7718f4318ca07d4566888719893b8e6588ee295873d0c632867715863a8c5ce508f98b2423c6744b959ec6386422585311b8d3b8e7718b9ca11f3d0c5e88bfd18ca235c7d08a9d211d2c467a18c6504da32041c78c191c0e3044620886d162225d251acb5314e610547924f63941228147064b6b93363d0c63288d719362adc2a390a31366280c5f08f0916d603847b18b969f3f3e7c7af4a9d933618347b14a3b96723f5a4cdc99b17a23164640838f183228dc51d8a9d1ebe28d47588a45172a3b84005864317d23ce453684151c9e341c1bd901a9e732a747af899b19020e3c60c8a351d623b840058be917a231647678f391f6d2e564cd8c81071e306451a8eb1172a118c63e8ee0972b266c640838f18323d0c51a8eb1153a3d7c64d8a09140a2e546408f4313360e3c60c8a351d6227945cd8a6b1ac20adc8668512972b2e5c5ca8a891df239343214a359e862a3c63288d7193628d453f8b96946b3d0c4cd8a35156e151c63288d714563d0c53a8b9b151e) (ReplayFast.packedGroup 6 0x37661db8f769ae73e8c1fa87ff1ae525be5fe8afd15ee34e45f04f7b98fe2b347bb4cf58f0633d256bce7101c23862640ced91af23e8c69e8c251b5a2fbc15b8c8115ae2e047d18dad169235e47bd896f1bb22dfc7134f7b970235e472c8f7b17fa39647d18dad18a619445a490b517a22d5c8618fa31b5a2fbc15b8ebca18734ec2a38cbf18d62f8438c8da895af3af47674c819db23e8c6bc8d3d184a36b45f782b7169232042a38c6f15ad3dee61c84df15a53766330896e95af3b646bc8d3d1f4630947da8fa30ca62fbc85982b718ba23046fc49f998ca328a634c5cb18d1389e61c8ad395a606645898c7e9c1f124459c8bb3926a35340058eaf176605c430f8d1d14ba383a4b2c9b512ca31644be897b138a2b242d490611c4e339c4fc8ad71c621c7c6ec4c599c063b6c62c8c051f5e3dec7e786432185316662c8f7b12fe35bc7f88c19071e31cc8098c891e9626ac4f68cc9201227f465849ab9ef63d2c3288ff118320e3c6b7897f18e6404c64489b3157231646708e1913563d246584cc9910e40724d5cafb110e35527f8cff11c0535be7018d6f1356221c6588c591ef6380c4bf8c731db6301463785471a7633244f790091e8229ac20a8c1509863d22664cc9b172e3e3415b8cc89adf0e3c60c8edb180a31bc60e85469fe330742a38c6f180a3b6a4d5cc591ef6380c4bf90a313563fc460c838f18e63e2c76d8c9b180a31bc55a854705f634ec6b78d3b18e63e2c4f790091e9628d26b7cb97089603ac66482571ade074a7f8ce031db630146378c1d0a8d26ae4d98c591ef6380c4bf906f1e163c246588afd01c226ac1c78c191db630146378ff10a8d26ae6398c8919362e5c7a589fc98b325fc62c89ab071e31cc55c8e59041e280c4d98ae49357380c76d8c0518de151c60c8c1c95cb3c2c7848ae515c6038470c80a91c4e26ac71e4c599c0631644c18f7b1c063b6c6028c6f0a8e307469d8c19071e396482c8cab196131667d78c051db5260e70189831f5e31bc2a38c1d18320e3c72c8f7b18b23dec6558cb116062b2403f80811b4931666448b4518b22fa469b4983980a3b6a5cfcb4110823bc2775c84b1c312ff65fe8ed89eab30e46084df587ea37e26b6cd6d216532f64f08b0f0bb238f27b8c0971ce13f4e5808afd1fa542d67178fa313f727ec6d64b439c5e2d047d18fb513f7349c3298cf397de0adc56d4e2f9af225fc6398e2f19e6328c6b48b4507ea37dc15b8c7d1a5133ce6798d2112fe31cc64d8ab91db230946378547183a306469d89fb15da2d1459c8b4319122ad47bb872516160edc6e98d991b121b2c70c8b971842277c48a90b51ee232f285ace59187242d40e684d51be927ee76c8cf3184a31bc2a38d3b14da25fc6398e2f07ea37dc15b8c7d1a5131de3bd84c31b4e36a43858c76a03f08a42c3901e99e733cc637854713f62b945768af3156a3f5c0058be91af23e8c85d83f51eaa34ea4fdcd790b963eea679cc0519e63ddc4fd8d7899e730146798d7912f63b6c70185cb195626c478c81691dd6339c5cf8983187933ce69e8d78944725445118a2119e52c965aa8b25191a002c6298643168a29143b08fd113963acc3308b2097bb2d545ee4f0d95f23c3286aca6d178a333c62e84c3082a42ca4b7cc530ca22fbc4b78e1b160e3e8a596cb57021a369a54cca9916593d665808fbb055635e269bca6d1ac125b64b68ac91a6d27ee57f85cb1f752a5e2e58d209f1732247a080251e85381e7d18a3509ea317255bcfaf1f622ad24dfcab7137d2c5655b8b149497292c7034f5f9ebe3e2a826cab720993d2e4cd8f4a99832a5c6604f079ebe3c1a584cb091979416682c8cbca0c32a5c8304fbb9ebe3eea6c4cd8913f52ec64cd8bb09f632adc7d84f7993363de2655c99b195534ce7af8d329f1b266c7c650bba17632f24bacf5912e939fe73f8cbc934f2adc4d34a019336280253fcab714fd3dde4cd8f76a02f405c65e495792ae32f269ecd3d19793fce7f98cbc9b43368465e4d8b9b1632f24edc9db1979337666e8cbc9fef3d7c7fb4edf956e3b7a56fcadf197926f67af89bca12f425c65e50299ebe40a2635cab718d5350e7af8d4293533d7c4d44c91992232f252fca5f21a931c654b8c70930b2a5c4c24f7d93363df2719ce331979360654b8d80a07f3d7c81f4ae195c232f2810d0211979415682a8cbc9f97297c7e54fcf93363f3a6efcf591bbd3f164cd8fc49feb3fd465e50c1a18232f2837cab720dd407680e8cbc9f233d7c7c84d319ebe34c2710ce2119793dbe7b78cbc9e5b3cb465e4e279c4e32f2620cc411c0d33d655b8cf49aab2adc6aa4ecf9d9e39b26a5cd4b1cd9394e4cd8e5294c3266c5304e0b9336382a63acc751c0d30466088e6c9c97266c7254c3d933630f276dc99b1db538f671e8cbc9c6338c465e4f819cda3e0465e4bdb952e2f6a666cf5f199933fe7af8cfe9e333d7c78c4f179ebe3c5a785cab71e153c2655b8f089bb32a5c6ec4d939ebe3c1a782cf5f1e09375652f8dd49ba736246e94f03956e3c0a780cab71e0136be6c48dae98ff3d6463f4cf794be33da6d2ca5f1b49368e52f8da29b3336246cc4d979b12365a834d0691b25363e8348d8e9b0f2a5c6c34995956e32f44ca89931e123c2c0778ae098cb31944e689c7189d36ce3b786511b662a6c6d34e8b9336)) (q (ReplayFast.packedGroup 6 0xadc6fc4dc19b82319455c8ce11c3229ac4f18df71d760ada6e0ced9191243044bf8c7319c23d0c5358f411bee0adc63e8fc51b4230946b18fae9b4326c4580816919fd279e76c894f1cb23e8c6b68c891ae635146a58547218231bc4f38c2517d628fc4bf8ce0929f3b644a78fa307ea35b46448df9056e2fa45f7853117d6368463e8ed91912279c61281d91912358c6e08faf17021f2c4bf8c7319c23e2c5844da19a76151c6378f591849253e76c8d791f4635b46448d73129e1cdc6088d451a9630e42a38da118de0aac6128beb17de0adc596494f9af23e8c6b68c891ae62cb415b85130ffe2fbc4a78e4518862d3c5f58b0718de151c60e8d451a7630e46d08db91b620aac17187ef18b23484511898515192c1e76c8d6d19123d646124beb968e3ed2596cfa307ea37e26b6cd6d16963e8c1fa8b2d057a2fac583865117d237e2596cb2d1f460fd43288be91bf12cb67d183f51bf22ff46b68b4b165a39647d18bd11ae60adc2898e8518fa392462e84f513d625bc66785db1a8a151c65f8c6b17c135b66b98d6d1a8a151c6378c05182230646a58ba11cb22e347d18d7919ca0adc28987ff17d23a145f78c1b12a636b46788ab3184242cc76c896f210542ce62e8a6b21662ed45c08c39162624dc7bd877f15a2377a672cfa307ea37e27bdcb131ef535b66b68ba11cb211546728ed91742396422a87ff183640e44e88d78a0733e8c81c90250a8e420a6b6cdf907ea3e8a5d0cba11f4539267248d6c97432ff45d08c5917a235cc62d83f51bba25f44bd8c6f180a3a2c6ee8c6f180a3fd2745cd4b1d9e34ec65f8c6b17c22cfc30f8e8b18322dfc300851b184230e45e28ce71eee19044438ac915f6368a745cbeb204a18347454ff5a0b23dda6eec3f518b6295c5d08d730a8e34e460e8d451a7640e44d98b7f0a3630e45898ddd126e3fd47898ad717b12e866b98ba11af227ec2a38c1d1a8a34ec81c8b7f0a3630e4589893712e927ee76c8bfd1f4627ec5a28c6f1b5230927ebc2b718fa3f5a5d0c9d11af136a6698908317c6187c7eb8da9126a2ca46a68ab09b532d1438c8fd7174236a25e2cad31bbb2e044e3873519c229ac5a98ddca07335cc6a290391a752fae7d18c5d07ea29ac5a98df717d6369a81ccfa307ea40e47d18bc507ea33945358b531bee144c3ff8e452166310c60d8da7199e40945768b4514ce3b646d88b4f0f96420c72c8d39190226cc6128f711e0940e662e84f5199e19445f48df8978b3e8c5368bc518ba2d4c81c865109862fa461a8cd91bf229946d85039999e299c5318df90a261ffc66c903899cb3e8c5a490031f6a29ac6298c5d0ca23392640cc811f5d252e5e88bfc929f253c4a58fc499ff0aac67f49e39db229fc4f38faf1849279e58089b11af20aac78b4d7392fe35cc4f38ab91c32278c4bc8d691c5e3ebc4d980e1041e3c226b9c9e31ae632f44bc8c6f0a8e30744f18d73202e30e44bf89ed2012362c65186611f4623045838beb1bed32f672c8cbd1af1278e4bf8d7318e625e46b48e2f1f5e280c4f389ed13c627d44f8900918e625e46b48e2f1f5e280c72c8d8b1ae6328c55c8c6f0a8e2dcc6bc8bf9118237dc15b87ff18362c1c5bf8a9693cf39644bf8d8b171a35cc6518ab91ad225e46378547183a30646708d7917f205ec1fa8df70a261ffc4f38bb518362e0461c8f4919e22c4c61090bb02ae348463f8acd1cad362e6b98c891b1635e26b4cd731ad23e8c5008d731ad23e8c5f78dac94030adc6d68a3f18ba23046fc4e9d9f1631ca4bcced912f23a746128b491ae625fc65190029d3b3a746028edb1c0625ec4be8ce7136205a478c85cb1af13a7676c89791ae6415474e8a01184a42d47d18d7318b6400c4f089f8a16b3b6453689791d3a30946b990551402400e8018fa29d3b34f46bc49799ae632246c58d789caf3b6c72b8aad12f23a7461e4fab9f56288a640cc6b156935ce6b98c891af23e8c1fa8c8118de151c69d8a6d1bee0adc3ff8c1b17d242d47d78b7312fe31cc64d8b0f136629d451a8b971cb20384184820f1e112c3e67089df161e3e8c5f78dad1d0a31bc2a38faf18ba338427a8ccf16fe25bc55a8ab718d627d472c8a978cc20af460e8d4518721e8c63f8f8d1e5a2b3454b8f7c92df187c65a8b3f0c1a2ca45584c819db235e46b98c891f4632044b78c6919d230924b7cbfd1af235cc64490b51f460fd45e88cbf1a7234ec5368df7056e2fbc7e28f8d1b5a2ec42e589b11fa705a478c4d7397fa35e47d18bd11ae629b45358d3b18ba3f4c4ca8d27197d265653f89b316162e344bf8c7315723e2c70c89df132a38f26b9ced91ae625bc76c8d731c5e35e45c68b43184a3ebc7c5897f18e525be4b78e2f1af21c945858ad91f5e2c144d98afd14fe3ec47858e7f1b5e374c0108f0f06ce39dc79a898f1c6d25be4d48c2496871c944d88b011e2d3f4e5fe8ed91c5e35e43928b8d17a2151c65f8fd318de26cc6128cff12fe025c6398f8b209935ce6bc872516163e8c6b98bbf1fa23ed45a1896f168e37647508b8d1f1625fc6394dd9956e374c6028dd89d432ff46bc8fa3108235cc5df8be71f6a2d1c7e88b4312de3a843928b0b07ea2dcc5e88eb1197e3ebc69c8c191a7630145f08dd91b322e2c3658df71d5230842898b710b92391c5dd9069163228545b78a170ff9) (ReplayFast.packedGroup 6 0x2d5428d8b211d653efe6088b511982339a4a6ca610015395e60c8c1d0a8e253472b50d9a1b22d145228c531f7e36b41a78efb17ba298286cc00b21092f765388bdc9c0f4364703494d98de30124bacd7316fe146c4ba4b5796ae2532667cda7199e2d4c5aa8d0709ea2982648cc9115c63c1a4bac975188135b65478fcc983330646b9c38f1db235cc6b68d450a8e31bc5018c8920d63d646124d6d9ada31144bf8fa31ada3c8415b8baf20d635e46908c7315723e2c76c906b1af230946378547183a35b45368c211f463c842898e4717761ffc6218a171b6209e461c8b6f056e2ebc5018c8905122b345738b810a223d9450a4f8b9cae0b8c7c14ab99db22ae47d18d6d1e420adc63e906b1af230946908f8b1f5e358c76c906b1af230947d18d6d1e420adc5018d211db6380c4bd8a230ffe310c7438c6f0a8e30744be8c211912395c58d8acf1b6a36e472c844104f22bb26d8c9d91b612bb65768289187135e65018c891af20aac5808fba9f173b6c701897b140632244bf8a2318e63e2c4df4c2196fe308476c8d791f462dfc5018c8920d635b479082b718fa3bac5018c891af22c2c58082ab1ba6362448a8e1912fe2ae2775cc2512fe2ae47758afd15ee4352775ceeb16fe280c6448b0b1ba6365c4e98e3d1406322453f88b321a938f670c80a91c79308672c84890e6e0e1c576897f15712bb66b68a6d15da30845128c9b140632246bc8b0b1f4635b453682ab1b4236246e98e19172e27cc4608f2d1bee2b7c7e24c219842002c5f48d6098433b645128a03191235e4585906b184a34846378547183a306461c8c211f8e3ebc7a08f8b1e86277c1288e3c9f8f2bb47e38a03191235e45858d6d156a2ce46944ab5956a1b2c6cc8d9713ae3dec4fa8ce11d222cc46944aed9db235b45368a03191241ac5768afd160230947d78d61056e31f469450d59f5e28ec55a4eeb9406322448a8eea94072ff476c906b140643547d78c251af23e8c4bd897d180a35cc5e88cbf1a8a3ac472d8e591ada34e428d8c3915a62e044e3873519c229ac60a85131e4134e67d18a0321aa34e46b68f210ffe306c59f8c5c95a73b6c7018b7f0bb62b4c7bb903f19cd381e5aa8c76a1ab35b47d18b451e420adc63e8d2893b31fbc4ec4c778c862d1451d89eb18ed396e72d8d6d1f4629b486a4b3f9db241ac59f90829cb73b645fe845514062f446b98d45197e2d14835854718de30946b68d3117c6396a854ca172152252272dca6d1cb5280e76c906b1ae6280c7038b7f08aa3d544be897b1a8a151c6378c05184a35e457c89b314c63b6c7018f0d19ce264c5694a639e02025c7c84e07940635b45368fa321ab43547038a6317d237da7aac66108aa3d52501ce5912fe31cc5018ab91366083c57250c1910e41ba51fcc1b002141ae5fe8d7320d635142a38c6f180a3b6c7018a3f17a232fc4bd8d6d1b7e0adc5f78fd117c2428c86083b31f56395a835c97f1ada41ac76f90031f463ed45988e9110822f9c2fa8dbf056e3e347e88a3f18e6338455b8c0515b225944a84ab79f5e3e2c55b4edf9b5a3e8a835cbef056e41aa801cd732006351476f8e4d17de0adc8354edf947e3b7c7d78c051db6380c4bd897d1ae6400c6a28e5914462b3c56c8bef056e41aa567cedb1c0641845678ce6a0c326d48304edf9cb231ac76f8c05156a3f445f782b720d53b7e76f8bef056e41aa76fcd732006351472c8ad91dbe25fc5018c72a0d741ac6b6500397fa396451f8d6d17a2151c65f8c6b17c22cec53690029c9b17d45f388411f453f3e7e786431a51253e4bd8edb1c06253a509ca131f26393251fca3f1f45253e511815112ce16a46c34c5d9f46333c6d384f516a631725becc7d17de2df26b6cd6d13a235e256ccf611cad3f167e282b6a1832ff45e88547197e2f8444390a29adb35b47d190c115b2301451f8faf129e3e8c1fa8bef056e37e24a7cfd1156e3e2c4bf8c7295b32ff456c8fa3218221044a783f51ada32245e88d7312fa25ec76d8f771c06339c69d8a3f12da32fc6a28df9056e2fbc5f385f5144e26d48304d3b97fa25fc63990c11af23e8c6b68c8917a234ec4ca8a75197e349c62e496d92fe2ae453f896d1c3128fe6938b4118ba28fc7da4ad997fa3e8c860884107ea35b46448bd11ae62b646028d4b15b230144a78d7912d60d147104d4b9a9634ec6fc82b717de2f9c5cf85f512fe32fc74e8b149c4338845658e5695b343046bc8ad91f460fd46b68c6f0a8e34ec4f0896b1bf2319415b8c7317de2c145cf8fae94eb2ff469d90c11f460fd46b68bd114ea29ac7a08df7197e0adc5f78b9ea1833b64860894f184a348463785471a7638c476c90c1184a31bc2a38d3b183a34844a78fa307ea35e46b68c891bf20adc2898be918fa3ddc4bf8c7315722ed463785471a763f244b68b931f5d2ed662e8f4114d63ebc5da8c39126e2b341448ae71bc62e045988f249c63396482c8f76960b322458289b31f1638c4077904ca18335b47ac8c88929f3b647d183f51af235b4644894f1cb2430469d854712fa25ec6378c051db6380c67f89e71f460fd47b08bef056e37e267fcc251b42339c5fe854716162f444d88b0119fe3fdc1558adf012e2f847968e71167a26bc65f8fd71bed43064a78e591f460fd46bc8d6d191243044f08dc113ce3e8c1fa8f6117de))) (q (q (ReplayFast.packedGroup 6 0x307478c894b197e350c72b8ecf13722be44cf8b67138a285c5a58c111db226f45b48f91012e39c481582bd1cf225544e74f2b9e1a25f271cc2e31a29273e738902b1f9a273c71c8f2b15d62bbc4d38da7173638a42614e7993722be47c880971cf23c0a50bcc5917fa307478c894b197e40ec6888ecf142e30742a38b671a86395c17185db1ce62fec8418bf9204a28fc4a44d4393722be46a18887012e3c0281dcaf91ebe0ecc81d897c9edf2d2c7b78c4116ae3fb464e4b79939e2de471d4e799cf240844f98edc99a7334c3b08c53177e31243b780111c152ff678c8c1d1296309465f8bfd1f062bec60e8b8916923c644a58cbf1fa230742a38c9b169235f4329833718a6327c3288e5318a6194460e854716aa369c4d98887041e395c15e8a571d9526ce4d990a31e122f8465a8b969ca7394c4b78887041e395c3b08b571b660af462085db17ea276c608496f9366428c7848be112de2e5a6becd7d1e86221c72b4fd192fe395c3b08d7d18a62efc624876f0022382a57dcc2515f63f446298bbf18921dbc008897f1cae2d1c3b08e0a9fa330946be897f1cad3e0e5fe8c25183a151c7678f19129632fc7c190a317c23f445e689e495f7270472b8b470ec235f46298bbf18921dbc0088e0a9383270457d88871aaa3d1c7854a5f910e2b2452f4e0b941e346c705497f910e25fa5c4cb89180a30742a38c6e97132d7c60e8f19129632fc5c48b49110e395c3b08d7d18a61dbc328820f212228925c4cb89183a3c644a58cbf20de31644bd506f9cae25fe4bf89b315f641bc6aa901d20b21a7c737855aa1230af48484f43993626cc60e854721463c245f08b97046a3d0c66981af20de395a7c1cecf110e395c3b08d7d177e00447c14bfd983a151c6378f19184a288c62c8c1d0a8e31bc6028f191d9e2ff47e88bef056e36fa784c0e10f063c22688cc59183a151c6888c071ef22a2a511cc59183a252c65f8c0514462ff47e88bef056e0ecc6c08c750b0e37e25fecc1d0a8e2ff45114a5794ae2fe27a3c1af1e8d39ce5388b551696176c7394f199e322a3c7da8bdd186240a44eb8c1d0a8e255c6558e0f1a6540a678c8a8f186230742a38fb516ce40a464b8be314762ce430f800b0c8624d47578d4d14ba392c1fa8d1c9c1f28ec707800b0c862fa456d4bdd9e3235b250cc5cb182134c650c8d309ce716747394f199f6a3c645ee8b4513ae172c6088abd12ad2d165ee8fb518b22d145b3896917ba3ed462c8c1d0a8e2af472b8aff207e3f4c4be851b149525a6608896913622d148548e07142142a669490a900163ab458b49b193623b6451d800b0c8624d460d8ccf16fe275472b82bd021a40ac6208f81079221b4229897d1b1e3c4c66649699d9e3b647038a3a943325ac50c495798b2395c81f897d12d2255a4ead0551a6340fc4be4e0780162fa44f24aff95fe30742a38ecf207e381c7e9897d16fe11545658da500fe2fd25eecfb51e3230742a38b451f9e301c68889bb17ba3ed478c8d3113aa275c6b9897512c535ce5a28fcf1ae6176c4b14d3196e63ed460e8547168a3f3c6038d111e3234c44a78e570bb634cc51d800b0c8624d460d8cce9a633ed460e8547168a3f3c6b98d310bb63eaa5eecc110b9631bc6028bdd12ce08c46c38bdb187a34a42d4868f155a002c32189352056306c15e8cce97bb30742a38b451f9e29147678d311a662f8c51d800b0c862f745f48a6117662b6a4b1cc1d0a8e34c47d54fd39a623eaa4a7c9bb183a151c6378c05129e1e1c73c86289e33316478c8fd312c62af45798e569fa7304469e897d13623f4a50cc34512ad3c664b18c591e3228646088c91936232447e9897c9433258c55e8af31cad381e52b8e06957b2d1450882e30bb6002c49a8abd14313c6660e8547168a291476789b120522bcc72b8a11001624d45ee8d4d18362fec5f18be11e322fe45b28719156229746eb8b2919b606c46d34af395fe3eea4b1cc59183a151c5a28fcf180e34444b18c1d0a8e2d147e78c071a2226ec6c98aff1cae2bcc2ed8faa92c730444dd8d9315e63c645a28c1d0a8e05a40de897d17c6258c77d8c7115c2002c63a89af17d23e727d5cb4517c63bec0058643126a306c6674ba39afa2e8c508497b92f63eaa511c97b14452ff65fe8c191c093b6676c8c19188d325e64b8ed8a107420c76c4d339a662ff2758cc191d622ff26b9cd7313362a7a620cd7318813b3e60c8ece983b306460e4c759ae631d2608cc19182125f64be897b19cd2f865f08bfc9e5725ec7954f819ae63e025f1cbe317f9309660c8ed9183a151c6378c249f6b3b6460c8c1d0a8e3ed460c8b45183a151c7e78bb11d662d147b08dad18a638227dacc6f184a2d045478c311f6a314c00590849ec32d147b08d289d673acc86c89eb200230645918b451f9e29145a98c77142629bc5398b7d1d9e284482c8e56a0033f3464d90011735436686c8fbe98ef194c6d68c7693d730645a28a4513d6349c0058a6118a62f746be8ecf20b2395a759ceb320562c8c5a28fcf148a34a4005864318fa314c6d68ef314c22c9470d4eb3a1b23efa512ca251d953d864e8894c96fb002c6298dad14c1386e5aa8e1b14de284a7dfcc1912f625f45a28ecf18b230742a38fcf180e34447df8b4520ae29145be8007210a2c8c005864318a636b47b08a61199e) (ReplayFast.packedGroup 5 0x26a44dc903b209a025c6954d1585c63452688ca71135240ec68889bf1376326c1558fcc935340ec53889a918b229b44be8eb1183a252c81f8cbe935326a46084a6d94e240ec5368c1d1d62252c4f28cbe94db26a46084eb194da3ac24ddca71137640ec5808d92a07f29c481f8bc31cad27965e18a7113ca2d9c60e85471cae292c8418b3914762ee400586431c1e29845348a9897872f0c5088a41208d279660e85471d9e29c45b389e518fa0ada536cc1d0a8e34445368a7116ce26148418c7516723f3c59c8a3b203e190c7078a6894db29c45b38c1d0a8e3b3c53690831ac2329c8494c7d98fa28ec8414a71a07629c47d88c9b186230945af884107ea37e482982b717de2f9c2fa8c0518213ec66128b5f1f6229c25afcc25207629c462c8b5f193630c46888b6d07ea30742a38dbf20a62fac72b909712fa297c5f04b6d94e230945b68c1d0a8e3b3c6378a2296bf29c44df8d10980b316460e854718de2f846028b5f207631644438acb076e25f41948cf6993700940ad8c9a96bf395c5af897a9f6330742a38fb117c22cec11a90c119a6395a6dfcbef056e36fa4dfc9bf2075404e81d90131f9929c65388c251d6227445a08d291a4e253264dceb9193529c660e894b184a32fc5388bfb15b2316460e854718223304688905717c240ec57b9057148a2d045918c5917463d9c72b8f3120aa0edc4be83291f9637548288c4097f72fec6938bf8998333045a8897c95b32d0456c85f51de6314c5f7800b056e3bec3828df895b3344462c8c1d0a8e31bc6028ad91c6641844be4ad995b2314c00590849c6740ec52a8e3294e330744a58cbf14e2349c5fc8bfa9a4f2d046938ef119e63d9a778c8411de12b2e5658b0294e33b3c5388b411f9e29145918f6714262d646b88e549ecf2d0432986431ecd415e5a0905696072c0c1db8da4a07740ec60e8bfd1e32252c65f89b915f23d7c7cf8a8f1666270472b8d6d18623c5c50c8c1d0a8e0b8c6fa82b717d2303c6068baf1f1a382c5078b3d1c1a2f8450d8c6b1546344a6b6cf5f1ad927064e0897e96672ff460e8f1912962ccc65f4f5fa076316460e8f19129632fc5fe8f5f19222cca7afcc59183a2ff478c894b197e3d7c81d8c1d17fa3c644a58cbf19ba26e44cf896b15f22dcc7dd908d1f0e33d40778b79035e3c0a7ddcaf91f75337666e8c109ebf3c344be4c9199223d7c6988e5705c63dba7afcf0d12f9324660885cb19212cce57c8c591a222ccc7af897c96672ccc688503b98b230745fe8f19129632fc81d8d111e5627146a18e571a7a304471c8ece938b3c344be4f2b98b22ff460e8f19129632fc7958d6d17fa)) (q (ReplayFast.packedGroup 1 0x304435d8f1698b329c44d48c591a223c344be4d1194e226a481d8d111fe6404a688d03b135234445388ecf209a326c68a8e5715e60aac7e6504d94e2) (ReplayFast.packedGroup 0 0x103b14e22c044d489b918b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006050000010000040180011000004000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006050000010000040180011000004000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b116 : plus l z d 116 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 116 = true ↔ _s 51 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  exact peel_all [8,29,34,47,58,66,102,106,114,134,156,160,175,176,186,208,232,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b116,b117,b120,b121,b128]) rfl
