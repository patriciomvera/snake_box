import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 454113813233)) (leaf 139103322218701)) (.fork (leaf 123709085573265) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456849)) (leaf 53582199)) (.fork (leaf 931005867408065628105368862776) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4268551)) (leaf 141304224555201)) (.fork (leaf 1079557465668652625655670014100) (leaf 55417431))) (.fork (.fork (leaf 4538779) (leaf 1247920940039705221737177612408)) (.fork (leaf 80814775779332) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 56875785)) (leaf 4342049)) (.fork (leaf 100617059377319) (leaf 4243813))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 851768033450220264447797690392)) (.fork (leaf 4506001) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66528305913909)) (leaf 4456953)) (.fork (leaf 4374813) (leaf 4407707))) (.fork (.fork (leaf 141302345490653) (leaf 106115691389111)) (.fork (leaf 4227353) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 445120127705)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53205321) (leaf 127005875364007))) (.fork (.fork (leaf 141304358510783) (leaf 72018749874179)) (.fork (leaf 56908557) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 120406926254107)) (leaf 653)) (.fork (leaf 443643552467) (leaf 4260121))) (.fork (.fork (leaf 4391269) (leaf 141304358969537)) (.fork (leaf 822053845287203943693542785036) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 121510330736797)) (leaf 4407719)) (.fork (leaf 464852542219) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4587983) (leaf 136904835915977)) (.fork (leaf 69827243729007) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 136904835899561)) (leaf 136901614280857)) (.fork (leaf 631) (leaf 53328528793617))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 46732801155093)) (.fork (leaf 464718308107) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 21442020302851)) (leaf 105015105675311)) (.fork (leaf 1119166711812874212685653246020) (leaf 4571545))) (.fork (.fork (leaf 53598585) (leaf 125909315919971)) (.fork (leaf 112711552868493) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4440525)) (leaf 127005875314855)) (.fork (leaf 131403384741935) (leaf 120406925860891))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 69825498701855)) (.fork (leaf 24740152582149) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 72018481422339)) (leaf 4440557)) (.fork (leaf 55528894341157) (leaf 4456873))) (.fork (.fork (leaf 4325659) (leaf 113811198828687)) (.fork (leaf 85214231748619) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4260113)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709085556881) (leaf 50467438656))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4555265)) (.fork (leaf 4506061) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 649)) (leaf 127008023060679)) (.fork (leaf 812149115309177476872504115208) (leaf 112711552966797))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424105) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 836910939368709853920291733522)) (leaf 52231030431771)) (.fork (leaf 25840603750407) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 96217938927759)) (.fork (leaf 54303183) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1208304440598833875863278780520)) (leaf 629)) (.fork (leaf 44) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 43756789853) (leaf 38655893521)) (.fork (leaf 123709622493385) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 473711993635)) (leaf 34637770743823)) (.fork (leaf 123709622509721) (leaf 62129722662957))) (.fork (.fork (leaf 120407060602907) (leaf 1158778375661147563935220793428)) (.fork (leaf 4440531) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53221707)) (leaf 51132458639373)) (.fork (leaf 1252872095844639916863203786938) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4473257)) (leaf 4227357)) (.fork (leaf 85214097530891) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 643)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53330676293663) (leaf 53188935))) (.fork (.fork (leaf 48453926946) (leaf 125907840344261)) (.fork (leaf 72019286728707) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55040553)) (leaf 136904298930377)) (.fork (leaf 4473239) (leaf 451160662759))) (.fork (.fork (leaf 122606218076303) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 51129505521691)) (leaf 4571537)) (.fork (leaf 29138736029701) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440533) (leaf 53746059)) (.fork (leaf 645) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 96211495673871)) (leaf 4440573)) (.fork (leaf 469013799703) (leaf 106115288703145))) (.fork (.fork (leaf 4260137) (leaf 4268551)) (.fork (leaf 46734143692805) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4374849)) (leaf 134705544077493)) (.fork (leaf 96214716899371) (leaf 53332555800609))) (.fork (.fork (leaf 4538769) (leaf 1010224360840251973481186525208)) (.fork (leaf 4424169) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53332287234073)) (leaf 51944013910)) (.fork (leaf 990414902064898750246514917392) (leaf 463107498759))) (.fork (.fork (leaf 96214717030447) (leaf 85221614641283)) (.fork (leaf 970605443289509498214958530568) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 657)) (leaf 140204444672231)) (.fork (leaf 68727597867061) (leaf 4342021))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4374825)) (.fork (leaf 48934106603603) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4424089)) (leaf 4260193)) (.fork (leaf 42334217707533) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 4424193) (leaf 54680061)) (.fork (leaf 861672762837928402911926845516) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 99509896421429)) (leaf 96214716899343)) (.fork (leaf 1208302022488926717672722595944) (leaf 54319569))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 18143888220177)) (.fork (leaf 139103053652125) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 134705544192197)) (leaf 4260161)) (.fork (leaf 4473267) (leaf 4391245))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 96218744414255)) (.fork (leaf 35738356211759) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 7129)) (leaf 53332287332425)) (.fork (leaf 4588027) (leaf 134702322327605))) (.fork (.fork (leaf 31339772813353) (leaf 18144022454295)) (.fork (leaf 99509627953173) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4571571)) (leaf 35737953542169)) (.fork (leaf 673482905652448238364382035976) (leaf 39192829977))) (.fork (.fork (leaf 55450203) (leaf 4391281)) (.fork (leaf 140204713140347) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 135805726941411)) (leaf 30238650343447)) (.fork (leaf 123709890896077) (leaf 38521659407))) (.fork (.fork (leaf 119307280507017) (leaf 4235779)) (.fork (leaf 4301323) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 69823216607263)) (leaf 122608365592731)) (.fork (leaf 117111747322053) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 25841275035655) (leaf 4489627)) (.fork (leaf 4391241) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 56924943)) (leaf 25839664226311)) (.fork (leaf 4538777) (leaf 34638307647519))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4325687)) (.fork (leaf 55253571) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 625)) (leaf 35736342749201)) (.fork (leaf 58384665) (leaf 4456863))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140204577906811)) (leaf 67626341195803)) (.fork (leaf 58399683) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 693292363247137775041065943048)) (leaf 4473241)) (.fork (leaf 139103322218653) (leaf 41743278143))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 742796666782183246296282071052)) (.fork (leaf 54532587) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 46734412161093)) (leaf 4530727)) (.fork (leaf 96214716899367) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 53330676293657) (leaf 4243739)) (.fork (leaf 4325725) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 99517815234611)) (leaf 250)) (.fork (leaf 120406926319643) (leaf 54893079))) (.fork (.fork (leaf 139105067245789) (leaf 66524279119913)) (.fork (leaf 4407703) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58219437)) (leaf 58006419)) (.fork (leaf 4358513) (leaf 140204578693311))) (.fork (.fork (leaf 4563499) (leaf 4407803)) (.fork (leaf 4424129) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 29139004465157)) (leaf 53942691)) (.fork (leaf 4235779) (leaf 55810695))) (.fork (.fork (leaf 55531042021381) (leaf 62129722466349)) (.fork (leaf 141304358772929) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 35736342732825)) (leaf 4522491)) (.fork (leaf 48051224604) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 476933612333) (leaf 55827081)) (.fork (leaf 635) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 106115288703129)) (leaf 671)) (.fork (leaf 437334549187) (leaf 4538781))) (.fork (.fork (leaf 123709622493337) (leaf 47245819920)) (.fork (leaf 4391267) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 30 11 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 16084304263614980227)) (leaf 123710025179351)) (.fork (leaf 47834058006599) (leaf 4227345))) (.fork (.fork (leaf 470893077275) (leaf 792339655980340863884071403552)) (.fork (leaf 4211023) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 57629541)) (leaf 4399639)) (.fork (leaf 141304358969569) (leaf 56335047))) (.fork (.fork (leaf 122) (leaf 65424633258007)) (.fork (leaf 69825364418591) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 48934106112023)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4456857) (leaf 4506063)) (.fork (leaf 101716973658265) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 732911281978543932467369508872)) (leaf 4227333)) (.fork (leaf 58384693) (leaf 116008879808643))) (.fork (.fork (leaf 53332690051161) (leaf 136903761928345)) (.fork (leaf 57645927) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 30239724216359)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1010214688548219814063071363096) (leaf 4440565))) (.fork (.fork (leaf 51809779796) (leaf 35736342700049)) (.fork (leaf 130) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 141304224768237)) (leaf 4571547)) (.fork (leaf 128106594902153) (leaf 4440499))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 66528440164439)) (.fork (leaf 99517413531813) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 106115557138605)) (leaf 436126442177)) (.fork (leaf 95115071037453) (leaf 95119232573485))) (.fork (.fork (leaf 94018647187587) (leaf 52228882915351)) (.fork (leaf 1129071441495703231432567619656) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 585)) (leaf 118211393167559)) (.fork (leaf 128107132035209) (leaf 4292961))) (.fork (.fork (leaf 4374801) (leaf 128108608643239)) (.fork (leaf 134705812644067) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 822053844696854088489839919116)) (leaf 57088803)) (.fork (leaf 134704738771141) (leaf 18143888236557))) (.fork (.fork (leaf 35737953542185) (leaf 139104127393965)) (.fork (leaf 458543538941) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 140202699514015)) (leaf 114912858317001)) (.fork (leaf 57105189) (leaf 4334095))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 452771472107)) (.fork (leaf 940910596906454227163330347068) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1049843277800703140339202981928)) (leaf 4325661)) (.fork (leaf 4522423) (leaf 139105066262651))) (.fork (.fork (leaf 4407727) (leaf 106115691372703)) (.fork (leaf 105015105871919) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 87421711769627)) (leaf 123709890928845)) (.fork (leaf 114908697059465) (leaf 4243797))) (.fork (.fork (leaf 4587973) (leaf 69827109511255)) (.fork (leaf 53778831) (leaf 69827243663455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 15971647750865510403)) (leaf 4587989)) (.fork (leaf 141304224751841) (leaf 44025258081))) (.fork (.fork (leaf 136905775456473) (leaf 24740957888517)) (.fork (leaf 935920755438411884356153589818) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 54843921)) (leaf 99513654485013)) (.fork (leaf 53823291506) (leaf 29140078338053))) (.fork (.fork (leaf 40132468775) (leaf 681)) (.fork (leaf 139100905971885) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 68726792429613)) (leaf 454248047345)) (.fork (leaf 1247920940039705221736103870584) (leaf 4456929))) (.fork (.fork (leaf 128108608430249) (leaf 136905641074869)) (.fork (leaf 68727329169461) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 53975463)) (leaf 4440493)) (.fork (leaf 4210951) (leaf 136905775325399))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58384695)) (.fork (leaf 58384717) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 673482905652448238364382052364)) (leaf 69823350956063)) (.fork (leaf 623) (leaf 114912858316945))) (.fork (.fork (leaf 4243787) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 18144022454287)) (leaf 55958169)) (.fork (leaf 4325729) (leaf 141304358985967))) (.fork (.fork (leaf 47832447049751) (leaf 467805692693)) (.fork (leaf 35736342732817) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4440501)) (leaf 4276521)) (.fork (leaf 4530727) (leaf 136904298930389))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4325657)) (.fork (leaf 1059748007188411278803332268172) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1262776220732490710621275799678)) (leaf 85218258313243)) (.fork (leaf 118208171548823) (leaf 123709890863261))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4391243)) (.fork (leaf 4587977) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4563499)) (leaf 114912455172233)) (.fork (leaf 444985893593) (leaf 466194883345))) (.fork (.fork (leaf 42145980485) (leaf 57269049)) (.fork (leaf 4555201) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 110512261243017)) (leaf 42336097181701)) (.fork (leaf 136904298930329) (leaf 4505987))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4211015)) (.fork (leaf 141304358985975) (leaf 123710025179345))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66528440164409)) (leaf 39035280089091)) (.fork (leaf 99516339658901) (leaf 4440549))) (.fork (.fork (leaf 4571523) (leaf 48185458718)) (.fork (leaf 56531679) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4276581)) (leaf 31339772813337)) (.fork (leaf 35738356228129) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 54663675) (leaf 110512261177481)) (.fork (leaf 53332690001951) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 42334217674757)) (leaf 52822711)) (.fork (leaf 4276601) (leaf 4243789))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4506065)) (leaf 470758843163)) (.fork (leaf 4473335) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 61027123585063)) (leaf 123709622509769)) (.fork (leaf 53332689936415) (leaf 24740957921293))) (.fork (.fork (leaf 17044108140551) (leaf 172)) (.fork (leaf 792339658304644129070137081888) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1109271653573455062323789299776)) (leaf 1138976170883411369896697167948)) (.fork (leaf 58203051) (leaf 55530236715013))) (.fork (.fork (leaf 435992208065) (leaf 141304224751809)) (.fork (leaf 101716973494325) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4276569)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4342091) (leaf 47782756376))) (.fork (.fork (leaf 4588021) (leaf 43085619283)) (.fork (leaf 54494462076) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 127005338443943)) (leaf 136905775440087)) (.fork (leaf 53330676293661) (leaf 478410187567))) (.fork (.fork (leaf 4227393) (leaf 65426915254343)) (.fork (leaf 30238247673863) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 464584073995)) (leaf 111610833232003)) (.fork (leaf 58022805) (leaf 54628696190))) (.fork (.fork (leaf 49796268086) (leaf 698225385127853240133640929290)) (.fork (leaf 66526426767385) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53025075)) (leaf 58384685)) (.fork (leaf 99515801968661) (leaf 62129856700463))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4522391)) (.fork (leaf 52883652708) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 458677773053)) (leaf 871577492225609516479488393296)) (.fork (leaf 110511187435657) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 67626206978075) (leaf 4276579)) (.fork (leaf 46732801122309) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4292891)) (leaf 66526426865737)) (.fork (leaf 51407077454) (leaf 56498907))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 46440415236)) (.fork (leaf 53959077) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 69827109511223)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 58384741) (leaf 5021748)) (.fork (leaf 4522421) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 68727732084829)) (leaf 120407194820635)) (.fork (leaf 4587981) (leaf 58384765))) (.fork (.fork (leaf 16079800114231795843) (leaf 54335955)) (.fork (leaf 458812007165) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 54499815)) (leaf 4424093)) (.fork (leaf 136905641238745) (leaf 128108474425541))) (.fork (.fork (leaf 55614063) (leaf 99513654485043)) (.fork (leaf 827006209981051255601953816590) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 85221748859011)) (leaf 4407783)) (.fork (leaf 4473321) (leaf 442032743119))) (.fork (.fork (leaf 4325757) (leaf 435857973953)) (.fork (leaf 58384761) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 58384705)) (leaf 131407143362735)) (.fork (leaf 31339638497305) (leaf 139104933028021))) (.fork (.fork (leaf 57056031) (leaf 475322802985)) (.fork (leaf 4407759) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1010224360840251973481320742936)) (leaf 4210999)) (.fork (leaf 140204578660475) (leaf 58384657))) (.fork (.fork (leaf 4407775) (leaf 4538755)) (.fork (leaf 80823433846787) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4243805)) (leaf 4473301)) (.fork (leaf 18143888236565) (leaf 460154348287))) (.fork (.fork (leaf 56548065) (leaf 48932092846103)) (.fork (leaf 124808194449539) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53328528744465)) (leaf 4522397)) (.fork (leaf 4292909) (leaf 136903762043081))) (.fork (.fork (leaf 42817151055) (leaf 1129071441495734758279361364040)) (.fork (leaf 16079734143533146123) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 66524279119897)) (leaf 445254361817)) (.fork (leaf 4571549) (leaf 53328528777233))) (.fork (.fork (leaf 55530505183301) (leaf 117110136316053)) (.fork (leaf 134705007239381) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1247920940039705221737177874552)) (leaf 955748349207967563039883952259)) (.fork (leaf 457201197817) (leaf 95110776053773))) (.fork (.fork (leaf 57285435) (leaf 673482905652448238364382052360)) (.fork (leaf 1223161534459014884902752075886) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1129071441495734758279226654792)) (leaf 599)) (.fork (leaf 4325697) (leaf 226))) (.fork (.fork (leaf 69827243728991) (leaf 4424141)) (.fork (leaf 4505993) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342041)) (leaf 61026049810447)) (.fork (leaf 21441483431939) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4358521) (leaf 55433817)) (.fork (leaf 55073325) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 125909316690019)) (leaf 861672762837928402911926845468)) (.fork (leaf 4211071) (leaf 440556167885))) (.fork (.fork (leaf 134702591025205) (leaf 4342113)) (.fork (leaf 1010224360840251973481320841240) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 86322064891931)) (leaf 47833655336967)) (.fork (leaf 137997233119323) (leaf 4342033))) (.fork (.fork (leaf 4374809) (leaf 440690401997)) (.fork (leaf 437603017411) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 33538661785629)) (leaf 473980461859)) (.fork (leaf 4407711) (leaf 48933972287513))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141303956185305)) (.fork (leaf 1247920940039705215139034103928) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 461630923525)) (leaf 45501833335)) (.fork (leaf 4571573) (leaf 54483429))) (.fork (.fork (leaf 136903762026649) (leaf 732911280207620468745741565960)) (.fork (leaf 583) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4465183)) (leaf 85214231765019)) (.fork (leaf 56187573) (leaf 125906229502117))) (.fork (.fork (leaf 4292987) (leaf 4227441)) (.fork (leaf 434515632827) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 117110136348821)) (leaf 4588001)) (.fork (leaf 575) (leaf 470624609051))) (.fork (.fork (leaf 106115691307167) (leaf 141304358985919)) (.fork (leaf 473846227747) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 105015105872015)) (leaf 4210991)) (.fork (leaf 52212482138) (leaf 69825498701903))) (.fork (.fork (leaf 140202833862871) (leaf 4473289)) (.fork (leaf 52229017165851) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 577)) (leaf 140202833862815)) (.fork (leaf 106115691372719) (leaf 134702322065461))) (.fork (.fork (leaf 42334217805837) (leaf 122606218076311)) (.fork (leaf 4243835) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 633)) (leaf 1109271653573455062324326301760)) (.fork (leaf 99509359501333) (leaf 99513654517813))) (.fork (.fork (leaf 136901614280873) (leaf 693292364427729395758477246472)) (.fork (leaf 105015105904807) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 443777786579)) (leaf 469282267927)) (.fork (leaf 50601672770) (leaf 51272843340))) (.fork (.fork (leaf 139104664330421) (leaf 1109271653573446052925511303232)) (.fork (leaf 86322065793051) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4489665)) (leaf 1084509830362490931463398277174)) (.fork (leaf 105015642808479) (leaf 54155709))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4522461)) (.fork (leaf 134702322458677) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1178586625400023222798062420060)) (leaf 911196408632676376074215096368)) (.fork (leaf 130303739125805) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 841863304062557166928214392852)) (leaf 136903762026697)) (.fork (leaf 96218744217647) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 119311441272983)) (leaf 140200686117039)) (.fork (leaf 53008689) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 59930162520133) (leaf 18144022437911)) (.fork (leaf 114912858284177) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 990414902064898750246649167888)) (leaf 53332555767885)) (.fork (leaf 4276505) (leaf 4424081))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4506089)) (.fork (leaf 4276533) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 119311441666201)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 4211027))) (.fork (.fork (leaf 96210421899303) (leaf 4424073)) (.fork (leaf 457066963705) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287348821)) (leaf 4555181)) (.fork (leaf 822053845287203943693542834188) (leaf 55990941))) (.fork (.fork (leaf 54696447) (leaf 4309293)) (.fork (leaf 48856629288) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 47380054034)) (leaf 926053502972486242928262037558)) (.fork (leaf 4489725) (leaf 4473271))) (.fork (.fork (leaf 4506083) (leaf 1208304440598833875863278518376)) (.fork (leaf 68726792233005) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4260209)) (leaf 1158785629363639204299945443412)) (.fork (leaf 127008828317795) (leaf 139104127590573))) (.fork (.fork (leaf 140204578889951) (leaf 43488321625)) (.fork (leaf 35737953558581) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 871577492225609516479219892256)) (leaf 1143928535577245169356555534414)) (.fork (leaf 713101823203226734181224742928) (leaf 467671458581))) (.fork (.fork (leaf 107211712913411) (leaf 4358465)) (.fork (leaf 54876693) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4555241)) (leaf 56171187)) (.fork (leaf 4473317) (leaf 133))) (.fork (.fork (leaf 67626072629275) (leaf 4522465)) (.fork (leaf 99517816021045) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332555702301)) (leaf 105015105904687)) (.fork (leaf 68727060930605) (leaf 5014111))) (.fork (.fork (leaf 4571561) (leaf 139103053717709)) (.fork (leaf 615) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4243781)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 64328208916533))) (.fork (.fork (leaf 56367819) (leaf 476799378221)) (.fork (leaf 871577492225609516479488393248) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 931005867666333557036501762104)) (leaf 96218475782191)) (.fork (leaf 130303739076653) (leaf 452637237995))) (.fork (.fork (leaf 42682916941) (leaf 4440451)) (.fork (leaf 68725718556749) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 139104664461493)) (leaf 639)) (.fork (leaf 461496689413) (leaf 134702322573365))) (.fork (.fork (leaf 4588005) (leaf 121510062301261)) (.fork (leaf 4555177) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1158785629363652716749034913876)) (leaf 56892171)) (.fork (leaf 439213826761) (leaf 51132995575837))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4522493)) (.fork (leaf 58186665) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4366867)) (leaf 53330676293649)) (.fork (leaf 4522451) (leaf 4243757))) (.fork (.fork (leaf 53926305) (leaf 114912858317003)) (.fork (leaf 69826572574767) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 138003542139035)) (leaf 455590388467)) (.fork (leaf 4260169) (leaf 679))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 42414448713)) (.fork (leaf 98416693764227) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 469148033815)) (leaf 4309253)) (.fork (leaf 4243837) (leaf 4276553))) (.fork (.fork (leaf 123710025097375) (leaf 87421577486363)) (.fork (leaf 655) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53762445)) (leaf 931005867666333555936184696888)) (.fork (leaf 4374789) (leaf 57252663))) (.fork (.fork (leaf 450892194535) (leaf 14844413698051)) (.fork (leaf 4210967) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 58384737)) (leaf 136904835801289)) (.fork (leaf 53795217) (leaf 4522489))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 5218911)) (.fork (leaf 4432411) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 56515293)) (leaf 18144022437905)) (.fork (leaf 4358441) (leaf 124808731320451))) (.fork (.fork (leaf 53017886822) (leaf 68725987057741)) (.fork (leaf 29140078370853) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 136904835915945)) (leaf 693292364427837485998026178568)) (.fork (leaf 4210971) (leaf 35738221977645))) (.fork (.fork (leaf 58384681) (leaf 41877512257)) (.fork (leaf 4497955) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 137997098901595)) (leaf 4596271)) (.fork (leaf 1005271995260933923337441165334) (leaf 66528440148023))) (.fork (.fork (leaf 138003407790235) (leaf 123709890961617)) (.fork (leaf 5014110) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 812149115899509319876720754696)) (leaf 663578176264681548157429039108)) (.fork (leaf 1049843277800734667185862017064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 106115288719541) (leaf 68725718491165)) (.fork (leaf 4342093) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 30239724199943)) (leaf 139105067180253)) (.fork (leaf 4506031) (leaf 85218258280459))) (.fork (.fork (leaf 130307497500845) (leaf 141304224768245)) (.fork (leaf 98) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 2163392811492445440261135065858036871672676356)) (leaf 443509318355)) (.fork (leaf 1178595087991454503741959667804) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 28039358603267) (leaf 58384669)) (.fork (leaf 4210975) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4506057)) (leaf 101717107974313)) (.fork (leaf 45636067449) (leaf 96210421866511))) (.fork (.fork (leaf 4571585) (leaf 66526963769417)) (.fork (leaf 4309361) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 5021876)) (leaf 114912724066449)) (.fork (leaf 4440475) (leaf 51129237069837))) (.fork (.fork (leaf 54352341) (leaf 15976151900248694787)) (.fork (leaf 4424149) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 85218258296859)) (leaf 56138415)) (.fork (leaf 95117218521101) (leaf 432904823479))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 1015176725534081272640691126410) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4522395)) (leaf 439079592649)) (.fork (leaf 1242966761957119472988094644342) (leaf 4456897))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1064700371882249584611865968782)) (.fork (leaf 55530505150469) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 437468783299)) (leaf 55056939)) (.fork (leaf 4432411) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 44964896879) (leaf 55777923)) (.fork (leaf 4325759) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 58039191)) (leaf 851768033450251791294591041608)) (.fork (leaf 14844279480323) (leaf 4440469))) (.fork (.fork (leaf 140203773452463) (leaf 990414902064898750246649135120)) (.fork (leaf 4309265) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 55531042086981)) (leaf 970605442699177659059233914888)) (.fork (leaf 1188499817268455153417153937504) (leaf 136905775440055))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53401953)) (.fork (leaf 40669405231) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bae1aa8a3c95d3009c51e4ae791ca28f2572c62914792b8e3b18a3c95c3127c51e4adf82de28f256ec281147928fe51e86d9147d2b6e51e83fb147d2b6651e80d9147d2b5e51e81ab147d2b5651e8343147d2b4e51e8637147d2b4651e8317147d2b3e51e876f147d2b3651e869b0b052b2e51e83b50b052b2630b806c958f216c51e4ac58b1628f2561c27d14792b0630b84fe957f185c1b44abd8c2e112c19a4abb8cae28fa55cc36d147d2ade0238a3e956b230451f4ab38c0228fa558c2e9147d2abe51f802b04e125ce4b98a3e955b28fc31782709557222c51f4aa98b8a28fa553c2b3147d2a963878a3e954710e451f4aa1821a28fa54fc7d5147d2a7627e8a3e9537076451f4a9986ce28fa54bca3d0c7628fa54aca3d063a28fa549c773147d2a4651f84ad14792a3e51f86bb14792a3651e83d9147d2a2e51f80b114792a2651f889914792a1e51f85d314792a1651f82bb14792a0e51f88c514792a0651f825104e129fe51f86ad04e1259e4b38a3e94fb28fc1318a3c94f70f8c51f4a79817628fa53bc8a5147d29d62f08a3e94e70b2451f4a718e3e28fa537c617036929b62df849d09be1a5411b87b9026a1d843ee83c700d129a6384827a94bb0cbc2424a35946a13ac1564a41947e25cc5204a5b8626269c4d28a5b0d56229c280891514a217fc52e845694d71f442ef84b714ca140c1ea8a6b146a27ec53182db07c20ab419084eb081a095c08a8a6894d70a8c1ad82ac94d311ec0e74a658f5e27ec5324a678f5e299640781ce94c728c446c8991131e090c0b28623146d29864478a5f8a0222fa52ec8090735296e527831301521aac31985010afa22fc4e48a4384422442486c83b0ae209a2488c8631222242c48687eb08ae01d42014911945e1e9c07086df00ea1fac488845694b329545278a59094a223c2808769015228ec45f822100ea290c22b893913860992521c5c9094a223c28080a90ed2290a52cca4f14aa1da425280a9127a250c52bc265137e15f252ac5c9149f077c529c7430442218c5288a53121a24445274a5394a60a1c344874305ca088445380751346115a529c0e108061e9c517890b0fd529464878913149f28bc3f58a4d8dbe1e9a525c2a306b60f52524c3cd139627145244a458f5e14f440786e714892926476802f0ad615f449c8264948f0e6c22b4a4586c627dc0e74a438afa28ec4e488bf08ae088403a4a418446016251ec85f147928fe2c98a3d8d2e0eba51dca3b1272250413289c1114d28ee2be89bf138e099449d88a694730f0c4c686a2946f0f0c50986a2946b21fc519c825146323641824a2f8c2e144a516c625098928ae0b384c49453156c2624a278d3a1312512c3bd0989288e27784c4944307142624a1f806a131250ec8b50989286e2f784c4943308242624a17898a09cc0ca4a15898a1e540ca4a13898a0ce40ca4a118a1a160a507c1ef0b0528363338582941722e43654a098bea1b2a503c7370d95281642c86ca94071b4c3654a0187ea1b2a4ffc0d30d9527f632286ca93f71b2c13383ee93f31b2c45583ee93ef1b2c39283ee93eb13140d780c893e713141a480c893e3131400b80c893df131447b80c893db1b2c367833493d71b2c1f9833493d31b2c067833493cf1b2c3cc833493cb21d42c149e386ba160a4f0c583006609c24efc58305ae09c24eec5830e5e09c24edc583040e09c24ecc5830cea09c24ebc479019127560a480c893a714ec06449d187be03224e7c0c911421e4a4e6c0c9058a1e4a4e5c0c908a61e4a4e4c0c90fce1e4a4e3c0c90a1e1e4a4e2c0c903e21e4a4e1c0c906f61e4a4e0c0c900a21e4a4dfc0c9119a1e4a4dec0c90daa0cd24ddc0c907ee0cd24dcc0c901aa0cd24dbc0c90f3e0cd24dac6310b0526ce188858293631d9c2c149af866a128c06449ad866a05d406449ab866a20cc06449a9866a15a406449a7866a1f7c00049a5866a079c00049a3866a0dcc00049a18f9a06524cfc1cb032926761b08194933701940ca499990a606524cbc195120a13124cac1950c9a13124c9c32d032926460ca826b0989263e0ca88af098926360ca872b0989262e1d38270931301fc138498790da09c24c2c5a504e1260e14b827093031bc4138497f830e0fba4bec3ef0a221b2a4bdc1f707dd25e60ca81170f2525de0ca85050f2525d60ca81e30f2525ce475827092e309c4031858292df1614138496d84e209d42c1496b84e203342c1496984e2192c2c14967879e09c24b2c4b10f25258e2ba879292c30f6c3c9495f816a1e4a4aec89d0f25256e2ec879292b3197c3c9495791921e4a4aac60d0f25254e179879292a31e4c34880c8929f1e4c03e80c8929b1e4c43580c89297168c3c949498f261bbc06449478f2603c406449458f26137406449438f260d4406449418f260084064493f8f26237c064493d8f260c24064493b8f261d7406449398f26126c06449378f26115400049358f26047c00049338f261fa4000493184e20b7c2c1492f827609c2496c80304e124ae29682709253086413849278d0609c2492c39104e1248e000858f0f252486000827f0f25247e23e8000923b2044000491b8456000248cc01d0001245e00087c306692456000872d0669244e00087f50669244600085210669243e00083890669243600080610669242e00088510669) (ReplayFast.packedGroup 6 0x12fc5cecb9d0aa5295e189888f0d5618cc52b4bd7855a2f5c5324c5593060392629c9e516261dfa59ec9eb13ce28442cb871294c7298c59e82ac94bf2dec0c44a6193ca2c4c4214a3b939e27344e589c5062628ec530880904ca29443558a5f114d314602e8a8f0ead28e650b8a151463090c5188b3514712e5e06b8b96989f11141a04c4d924e16643a84c4b96921e3a624c741148d311e1f58ad7109531165868741187d31065898aad1881310e383858701fd31063d48aa30a2930fe565878f1692243261ecc33169624325b4c33d16d2243261dcb0509f2056261cc8010da130de12185b2986b27942bd81210efd30ce4f389e903d530c6579840114221f1a617c15f10f530b658989e50efd2eae197878c94d30b6c5d981f302ae0a6c01285650fa629a43528a6b1755292e50983c314960ab2615c37f18531a341654c2782b63002599c41f166615f2612c2351847297447d4c21804616244654bdb82da2f6a5b7cb1313ca12042008b6e983f220430183a093e71f4428189f307a92ede1f38bb7064d3076352810498370d3c05049f3942e27ca60ccac50fba16a24f9c9f3131a1a8c1568b35182f0d6c12182a2982b2ae44834c1189263042609c425076e30462ab8759147130363e889fb181a06ca607cb1b03d9303615688f1039e2254605c65b0451302634a80f2948b291425b4c07854a00244c94c058f5e12da601cb130efd30064f28b130efd2ffe4f389e90cc12ff6590890697f725ec4c985e30a3a066a5fcc4af033d2fde23686d097eb299425b4bf38a921bcc1094bbd977a1f425b7c48916de15ea5f8c79b0dae12fa5f7c097078628c42d94bed884a1a8c3ac83b697d7124c12182a306b60ab25ecc40d17b214f25e9cb390a7a103419085df07c212dc16d87af17a61a3a5f4c44313c2044a5c7c18f171d2ec65d8801a94ab08f452a4bb39766098251aca350b392e465c8847a97cf225447882ac97cb09ec5f1c4f70d012dc65798a1116021f1c5b882a717c30cbc2794bdf95d616a43c7874f17bb11140014bdb8f9e01325ecc2ad0fa22f5e1ad8bbc97ab0ddc0724bd3942a0f0c15687d10aae196c21288f111292f463b083c6979f02dc5e6c125066d26f658f89bc97970ffc2a781d697930cbc2ed4a37884a0edc2ab8759146d2f1e12e85b6978b2c6c3324b3996720ab25e1c2a10c6527ce4f982ac974f189c5d34bc184ba227a5dfc65b0d1d2ef61ea850296e72dcc4244bbb95e61f1a523cacb148d2ee6150812700b6154a5dbc12700b620825dac8a3119d2ece47c8bb1851a28d60a58b91972228d412b4baf8c4e1a925d6c3cd06260a845cfcb9f0aa52eae313837d1753152420b4a6794ce1dec01e4ba7849601a2519c35b1466025a5d2c4af0c212e8e45b8a3f0be12e863628726973f016c3cd81270dae12fc1f34b9d87ce049c02d4b9b869e05324f9ca150786292e3e88a311496140a4dec9bd13da27cc0cc4b9981d621025cbc849172b1a64060851911a52e4e37384b6972304543e84b8f915a07f430d83b114a92e36599841f0d32234c28c80c11092035c34081d309ee14ac1fc86d7065612fc36283e70e4e049c1c2805b02be154c43d82a1005e18cc1e6888f0222140451d880914a2229c45f822116d609ea5c5c7b90ec12e262578196970f2b2c0c84b8584762e0e3cd81a30dae1e1a5bdcb7b12161fac2018a59083e1a6446985190182212406b879a970326541c64b7f959a27e4192863f057e226c38c84ed157a26a44d689e296fb05644ae823896f728bc3d380e114b2107c34c88d30a32030442480d70f352de65a088a696ef1a643cd88d301ae146442480c096af2c4c4f289010682226c12e84ed00162d5a5bac5010d5609925b9c0d70f352d265a4890896e32c8413c87dd158a04c25b7c33d024a1fb2523caeb0f1d294648a8a4714a12db65568289070528ee18985ff06d6140444786ab0c6628ea5aecb1316b92dae4d2891096d320f40d44b6793660b445b28b53108d2d964d98a1108020b443894b63865e24225b0c9b313d6279c4238b530fb12d7e380889096bb056c3bf4b5b83621eb444d866d09112d661a783b296af1dfc24b89e296ab20f419e4b5391221c044804b51895e13225a7c70103912d3633687ed113620f43d6833d03622b542bd4b4b8bb62d261978012968f0d04222800a968b242419788fa94b7269c4d288a7122a2504528845714b60e6c51d88090c662d0c2ff4a61927224ec2be88a70c6629825a1c88f0a012d0645f822094ab06243df817714a92cfe1e182ad14622cf6151835a96772cd43514b3984860a8c1ad83d50a061f4259bc4250aae0f0a59ac8d90c4528c65188164946728cc0474b338ed22952527c0a9149d294e3eb8a529663185c40f4b2f8b5a0a7a596c6f708352cae27281be965323a43164b27861e1d92592c4a102e12c8e418856696430f240514b1f9112170a58ec43702152c6e1b28042963322ec2fb4b1785c21cf258ac47102792c4e402852e962308743424b0f872e01ca586c0dd0f452c2e26581ac961323d431c4b0786361dc2582c83b0ae12c0e12d86b8947b12a451e4b0182f628f257fc83714792bf62b68a3c95f7095451e4af98d6628f257bc61704212bd630b867895e728f41d6858295e328f4043858293cb279451e4aef89c228f2576c1bb1479)) (q (ReplayFast.packedGroup 6 0x6241508a5b117e2eb421f8333025e1e6c64f832515e22f545748607192d2f5619281d30a561b5c25f83e7024e016c410869911a61464060878717aa0d7c04b8b35064a2b9c629823b069a068c64c83a9066227ec4fc8acb161a291c26188bd10e132661938967106a146a59ac6c313da279c59a8ab50526123a59ac13501be2e8c563846716462a5c2474b8d9942297c340803f0b7e127426f80850c26271464a82db058e210460684251822194c199879111661f4451882a317ae12dc45188cf0d2a1ee43b0809d03a62004295830d01e608dc2d98a190a4a0afc1af85cb103226fc62e8a5916d608844d389a50da22ab45c68a5f03a620043688c0d084a2cd42ab83c3155a27b44f389831932326c4cc8c5f07ae04d464e8ba3012e2c8c552848e98bf27ac4f3867b17d21d54072866304252e36351879b0dae12fc1f381270312016c20f8bad171a154c088857d0542317c20e8a5b117e10fc6448a9518fa2a8c55286c3012e2b0c15e85a90e820e0c20285e4993f317452c841f0311300e55a8293091d2f565788a9517aa181c04b8a9f034608ec6014bd5952a2bc464b4c99964a037c5c08ab90269304660883b699432bc44e28a190a4a0afc19287d114be1a0401f85bf093a137c0428613192a0b6c1638841181a109451885b305462f5c25b88a3119e1a543dc8761013a074c400877b007a328464c8b250a560edc4df8c5d14b22dac11089a7134a2f5404e81d30a562dac11089a7134a124c59a88b3109e1a8c3cd86d7097e0f9c093818900b62eb45c685530afa0a8452d88bf087e327a5eac55707862634351879b0eb21b5c10288b3097e0f9c093818900b6107c5d68b8d0aa61a642be82a111a6296c28c88bf018210fc3c38bd51626325c4218ae70b822ba436181a3012e038c25c807b18c52f5655786d105121eec1c14c9f8b22327c64b8ae715d21b0c04b80e300f60d5a64fca5f013a074c40086d1155a0a2420e8382992f2c4c2bd4c9994be1a0401f85bf093a137c0428613138a325416d82c70fa228c41518bd70ef600f425b88a3119e1a543dc8761013a08dc4208c0d084a286429282bf06be134c64c8a5f0d0200fc2df849d09be021430989c5192a0b6c16387d114620a8c5eb84b71146233c34a87b9061a21046068425076e286429282bf0b9627ac4f38c970cf626d40f08971193e155c1e1898d0d461d643c88c7e9933326c64c86a299372cd464d855713060f0a650ca5f0d0200fc2df849d09be021430989c5192a0b6c16387d114620a8c5eb877b007a12dc45188cf0d2a1ee41868237108230342128a190a4a0afc08c835f0b9627ac4f387db19422c9464b867b136a07844b88c9d0e2a0f0c64f85569943297c340803f0b7e127426f80850c26271464a82db058e1f4451882a31082303421283b713f627e465089c514be1a0401f85bf093a137c0428613192a0b6c16387d114620a8c4208c0d084a27ec4fc898d07860ab42ab835b09260f543c88503039e203c075836313022f52650c6a3166a1d642ab865307862abc156835b07aa140c4c18b81156e0d8c075880f039d327e2498b350f222f543514c9d93da279c09a8ac715fa119a64dc3b713da279c59a87590aae194c1e18aaf17022a5c55c8135158e119a64cc1d30a5630342128af1137e25345b58221134e26944c683c30f36155c36b8493097e213c1f381270312016c5d68b8d0aa604442be82a118be164452d8c9909c600a445f85e5012a10fc4d881b115861b0a64cc6e10051325e52f8681007e16fc24e84df010a184c4e28c9505b60b1c3e88a3105462f5c3bd803d096e228c46786950f721d8404e81d30a5608dc4208c0d084a286429282bf06be134c57889bf129a2dac4f689e7134e26942e78447078604d42ab8ba3158e124c59a8b23109e1a8c3cd8189175a2e34088857d18be164447386e1036226c42f24c95937e263c1e18a5f0d0200fc2df849d09be021430989910f361a8c64a8b351082155c2128c0c992b27144e189c10e3a0b1c46782db0d2a25140c487b90afa1d8404e8b8c992727ac4f48b1d09cd324659089ed13ce046c57e8732991f26c44e28acb160a323c1dd88db0f0a191c48082bf1136149427689e3143a2862647c41118972c345658b0518961e12646c58d06552ce64c8898f1671293e527826499172c2411a4c7992fa29fc5478c7899132ab407a81fa948703dc18983cd0222273c51d8a42990f0ddc2034c29955a0ddc37181fb18520e7a5c7c0d7171d32165978a91151a235a641c94d03d132063498ad510e531fe4c184d098fb1a6446985190182212406b852b10021b5c36884bf15422eda63dc8bf0a6531e63c08a8d034229bc24a828e98ef220433b896e98eb015c1c08b3098e71fbc22e82a5077208bc39181fb00b2257c4aa894a98e301e4637c51d08b931b639c83aa98d71c744674c698d2a1ee2633c96703fd28ce51982ac98cb185c0ee4b8b813a1a545c54c63885e2a342dd4c49961a3122630c93d1286295c07b869911a61464060884901ae1e6a62fc04508ea050c528836b114d299629e840d064202e40f98157053600942b287d30e121a9413d862714ca105c25b85490bbe0df262ec0e108061e9c3f5890b145d2ce659c8a4b1675316e346837e98b325f45868a7f11aa04a444087b10c8229bc548878098af) (q (ReplayFast.packedGroup 6 0x2a4e28e8347152537c628e80ed14dd37be28e82029bdb14744614deb8a3a183a6f4c51d048d286609287311431278e092842713c5379e09285d09bcb049440b49fd888a069c4fe4de3888a03ec4f14abd888a1af455e4de1888a039a6efc4450a8d377622289029bb711143bb4dd9888a00ea6ebc44505dd375622283ca9ba711141e84add865e01bc56e4dd1865e02cc55e4dcf865e0c0a6e6c32f0465372e19782489b930cbc0534c83817a0b046414dc7817a0a3c5374dc5817a22a26e1c0bd0bd1370605e816a9b7f02f40fa4dbd90ee1fe44b74dbb90ee08926dcc877025536de43b85e69b6b21dc1674db3898e086c56e49d1898e12d44e84db1898e05f455e4cab869e007c6554daf869e149450c4dad869e10cc0804dab869e0bac6864da9869e1b044e84da7869e05ca6d2c34f08c1368e1a783c4996b16e41558cb49b4316e4390897a997716e418f8cba929716e4117894a9b3f16e417687489b3b16e40184d9b8b720c526ccc5b90fc5365e2dc85bc9b2b16e41c74d938b721b1a6c8c5b908e5363e2dc84da932714a419d89929b1b14a400a8a929b1714a42a2894a970314a41078b809b1314a43f08c829b0f14a43d88a6e9b0b14a44794d838a521b326c0c5290c0535fe294811c9afb14a442b4d7b8d86093c15b4d798d860f3421f4d778d86223c5294c5d914e17941b5814298f7229c2f28c7b18b935d638087f7143135ce380801113f935c6380885d15b935be38084ed13c535b6380825f13a135ae38085d7157935a6380873e9acf1c041f84d65877e32d26b1c735170135863fd8b809abf04cc5c04d5d8ca62e026adc19b132535661f2897a9aaf0b545494d55841625ba6a9c46312dd354600c8cba9a9f11346414d4d8e36320a6a5c5091905352628f8c829a8f204c4a54d4582a2252a6a1c6e914dd350626a8a6e9a7f017c5374d3d85b2286269dc465143134e604c81009a6f1e744fe4d3587262b72699c7c513c534c60c089d09a5f15e44e84d2d907e2742695c573157934a60d98840982b1d8404e4c25879a044252ac8d314a928be23a8a2e98b32024517c39b145d30f658c8c3c98f331e462c4b6f96522dba5b3cb0516cd31f65868c7c97b72c645ed4c21963230825b0cb0516c1309e5848a3f15ae30946134c439612310a601cb2f180531365828c4c96fb2c145be4c1996123062590cb211829349e59080049a4b2ca417f4b1d963a1082691cb1d0df9348658488849a3f2c144234d1d960a15fa68dcb050f0934664b887e49a2f24c42374d15964611fa689cb230a813446591814e9a1f2c3c0844d0d929e1d1a685cb050ea1342658784fa9a0f2c243834d05965e123a681cb2108cd340657881b099ff2cbc3644cfd96421cca67dcb21026133e6594861899ef2ca43a94cf596120eaa679cb09010533c6594848899df2c641ba4ced9632232a675cb1903d533a658c804c99cf2c242d44ce59632142a671cb2f11ad3386587813e99bf2cbc2c04cdd965e031266dcb2911cd336658480fe99af2ca40de4cd59652138a669cb2f06013346597861e999f2c640404ccd963221ba665cb190461332654b876c998f2c741e94cc5965218aa661cb29005133065828238997f25f43c04cbd960a207265dc94f0ee932e6582854a996f2c140ac4cb5932e1c12659cb1d0d6132c6566806a995f2c643304cad960a0632655c99711b928ee5568a3a995327bc5928806992f279464b4c8996263222641c9731905319e5868c6698032b9c6004bff96322ffa619cb19186530d65898c3494832c4c5204ba396422e8a623cb2f188d32065848c80959326dc5644a6f94fe29ba5c0caaf170131465978c5098c72c246314b5d93ca2d72653cae7184d30366068380994b2c640c5886e994727945738c9698fb259c55388d4978f04d440d87b8986326544f589e716ca30c45e383d0993b11142aa4c57930a21141d04bb995e60724380863f192d28ee589805896a72d4c5f44c91958a324252bca510a02295c150818894932c3c3864a4d961e10d2521ca430d021e6c0e984f70a56293452486d70442044425f8a3b07ce2ee40c44a498f36292436b8c570df5317e47d8c9b865e1a9a523c7bb1881326636e8be8966b08b414a8a30994311a43dc86690d2928e64e089c3121a30f43238bd9957a0d3c38c4c5d850e3172617c6c50e4e0e146174bb38536055c0f98bb301720c845ec82a314721034650853c972f0c841f04a438f362e5c5214bd58c262eb60428a5b89be2e3624e8a698b7e2f8a532c139122f245c5328b3914d1328659c82da922f27cc5324be3807e1a0452f4b7b96f61a0427b89a704f5296652c818896f72dec0c44a4d96d609ea5a0cb4117c629325a0c9a504f5296662e841f14b129365bd8188945f29345174c61982231842804c1198222d0448b8910982324544538c0d981a304406488150669304660887930ebe0322608c001105a0cd2606cc0d182200042af833498231e4c18580c8981b03240a98334992b2c344b388351536146a5ebcb2f04d929465b58221134e26942ff88bf101229444534a318fa228c41518bd7096e297c340803f0b7e127426f80850c262dac11089c51432149415f8c9505b60b1c4208c0d084a16cc45188cf0d2a08dc3dc8761013a074c2958c1119422e343cd86d7097e0f9c093805b0aa6) (ReplayFast.packedGroup 6 0x35244b68d5c9dfb1eec716496596762cda5b6cb6d12ca330a77dc107197125de5f8852b03a630546348bb512ee25d46614bcf979e385277ccedf1a5228dc77ac9c517d62ef45f88bf5171714ac5da8b8b03a539e676f8d2914a2251473a89a31cf228dc6ff8aa30ce622cc6128ef11c4a20a465c4ef39de63bd277bcb9d1c0d3bd64df8a5116862f0c5f88b9c9de729445f88b9d1c0e35e45518ee70cd636dc7174ef1934e2dac517cc5d121e244c48a8a2e9ddf381c5f88b9c9ddb2e445c94b2193f62c82775c2830cc6331a774ca6b06fa297c52d8bc71d1f3a3c5da4ee7820e32e2772c10719793b8e2a18a30922f3b7c4fd8df9122d3b865288c9f173a2edc7038c7d1af13b7e52f8c6b17aa31a47474edd93da279c5808d029db712f469f4c0b9ca6240468d4d299a5227ec6054ed98482384a76bc9c9138e35aa76ac9f717253b4e59c853c9da32bb47094ecf8ce6354c3818cb69d9b23bc6704ecb890e3882764c9c313822af2730cd791cc2294a763c8231c253b1649f89451786293a761ca9515ce2b8c75f8a651d830d647134ebf97ee2fc275ec9cb1b5d3aee541832f04b202b275cca151a593ade55a8cd097a32f4463485df176a0df45218ba9174d29b65e18a4e97c729b45f14eb597ce2efa759cab91a4d3ac65e38bd09d5f2a8c66c4ead954238a2755c1791c513a567038b749d4f2ea460a8dfb1d4e3a545e34ea9916604bc5508e27012638a2753cba9182a37ec0078bc69d4b37fc5ba4ea19c0e3a82751cb331c0a24e45274ea194a63a6c6bb4e9f984a23b46ff89391c013a7648789131c1d3a6e49c8bc297ab31ac5ea8c691d3330545214e979576394274ac92d14f634fa749c08b1a3d304e2498c12963f37e45cc4b21972237da693cd2716420fa458f4e9196e62e52747cc151d013a360098a5d0c8e368c745cac3137e3a266458e6d1cf928de51b8be69d0f35e470189bf1bfd3a1651e8067099a33ea741c945166624fc4df8e05149d3a060e98be50a5639fe5cf8e669cfb2b0c6734e7b927e293c73a89451bfe2dd45288baf178614ac5cf4e799cea25146ff8d771af22f0c5288e77973a2ebc7394e41937e2bc45768acb1586322c673888705a6390439d8d70931f26dc4dc8c8a932326444c78bef986e2fbc5098b3a93472fdc5f88b9d128a24fc5a18e659cca2f0a63dcc7b134617942ff81429347268c4884e75991a30ba739c52b17e139c65728e189cdf26fc6ff8d791586322c6738e6d910e3902735c14712da2032734cae5048208ec70c8b4518a5399e4a2893f14ad399670389bf16e928de4c8898f092628da731ce63128e251449f8e07178627244e389bf12222dd45bc4e63928e24fc5a18a4f1cc3270c4e08b791221397e4d9861d12192d6e4a68af116b52f7e5868acb17bd2d3658989e516992cc602b8b30987f2c3461f4c5980ae115c3f588a706d63162517c05708ae1fac2f28045145d31b65848ae318d931165758c44997f2a04346800d197d345e490868d0082345a72eca810a3a23f465f4e5b898e20e40564d01929a131c1458d009cb32a0c2dc80490c11395e54085290c8232fa5ddc9950e0210a45dd4cc98e0218d46644d198e02114468c4e558e021ad40564e53929a1c043d68d009ca32a040c98cbe9c9f26540488bba9c9b26542db8bba9c97070c6644e49929a1b946804e47929a03a46804e45929a102c6804c039556300a5b8c9950b2e2dc2721c9b9160e0aba720c9b9160e040a71fcb2d047d38f659681629c77259c586866e93e3259c58688d496db2c4c5b64b27964e27c40524e39962a03425e2c9791789303e4bc8c0e9c6f25d459284aa9c6b25d45928318962f2c5c0e84e33965a129a718cb2513de14c2499cb0712661e5a717caad16260162716caad16260e0a715c967161a2352714c967161a146a713caad162607ea712caad16261452711cb0b0ce1388658989e50975387e58989e51085387658989e50309386e595834a9c332b2c586878e970f2c345c34e1795962c344264e15961a2b2c1374e13961a2b2c2614e11964a27bc10f4937964a27bc0a049f593de2c943434b1b93d62c6c4fa86be963f2c7c49b88b09c1f015c22b87eb0bfe3162564ca7d0e0219fc5644af5962a279c57a4af7962a279c57b4cb192fa04943ff8cb09c1b25f419782171961382e4be87010cfa32c2704c97d026e32c2532c79b034629942c68648971f1e6c5c781a2991b1e6c5328c8c97430c9c5d08385091529561938a55018214625e1c189178615f2599cb33031130be61781889c0f062415083129c0b062420f84a49c070994361856b087d294e13286c30d56294a700c2650ad6044260bcc17055928d61b1803d0dce1dea5cbc36305b628d45cb4c1d86c600f451a863c97272e4c1b14b9997320d8a5d6c2db08d22eb4451805297630b6c01e8bb107c12e3616d840d172d2ed65da82da97ab2f5416382da94b7296c11b81349813084c6048b8c976709ec33d8bb306a630725d7c27b175e04126ffc02f0af930de61b80969bfb19a42344dfb8cf6238c04e4a6994d20c3433d4bd180d22f445f14c0b8fa2302c0e74bbf977e1f426fcc80f039d2e465c881ce9bef00f4206863c922f00f43d7877a97ef245c5fb496f8d1a149c4b74a6f8d1a103c5374df58d1a0e7a6f9c68d0e5125ee28e85e312f5)))) (q (q (ReplayFast.packedGroup 6 0x2e82792cef1173a3c743c888b30ce63e745fb8e2d02d220a45214e7984823ebe3a08c4a948703944b68cbc94bf177c1be8ba91bf6290c52f4cb38e16198c6594b359e3e3c6a6a5c92f1c5e38b45478a8d01ea320c6a58c071316358a78fc66b11a236dc78f8d88928f251c7964a5794a23ed45ba8f9d17ee3c8477e8dfe9a9b36dc6a64f1f951a38ba7d9cedf1a522f9c7da8f9d17ee29447d98f1d173a3a544978edf1a522f9c4c28fad1e3e0b2c6fa84d09e3f24bc2498e2f1c5a2a3407a8d4d17da15bc5098b369f5b2ab46db8dbb1c5e38b40728a8b0f9236f2534c9cb14d13ece7ce8bf7130a3eca77ac6b714f23622534ce671e5533ae4f489e719d52d265a48e1892ef251c7954b8b9e4223b47008ef7127e2e2a7dfca511c0e3a546128f1a964f10545934fb59f3a2fdc7da8fbf1f3a271452f89b5137e253476f8d2914a22d0c4f489eb12ee29a451b8ef5173a2f0c4a18efd02460b2c6cc8d9b1bea303c7de8c090c3a022c5b08d1f12e2191c0728b5916562c727dfcedf1a522f9c7ce8bf71f6a271452f89b5137e29445a18fbf1f5a3b7c6948be7129a27144598f1f14ae2ef459a89169f5b124c5f58a371dea2ef45ce89171c0e2f0c59a86dd1dfa30dc16587231bea37a47dc82531a0229f45638ac31dd23eb46bc4fbf9dbe34a47ce8bf71f6a271452f89b5137e29445a18fbf1f3a2fdc7da89c514be26d44df8f2114a208143c88f1f177a245c36e8faf1e7a37fc7dc82531a0229f45618e791af20b447dd8f249f7f2fac51b8ef5177a2e7448b8e0717861b7477e82cb0e4637d46f48fb904a6340453e8ac31cf235e41688aa31e4a2c8c6214fbd8506198c04f8cb29f772c8c7574fb9938a297c76f89fb13d6279c4fc8c990eaa30243318f63163d3ebe4598b9d1f5d3c7e4598f9d14c63c345ce8fae94af3e7477e8e2f14ae2a945ce89911e5529a64df8a5116863b7c69489c5129a25dc51b8ef5173a2f0c77e82cb18b63e7479f8ee71de125de7ce88b3109e3bf452b89771739297e2ef837d1752297c6fd8a691d023c7a7dacf9d1f6a2fda7dbc5fd187939e67ce894d1e7e3bc44df89c517ee177c1be8ba91cf133ae38b8cea9f6b26144df8edf1a5229445a18fb3146e3bd45ce8bc31dfa0b2c6fa84d09f6722cc3c88e2d02d203927d8cedf13f627e41008c090cc63d8c58f4faf937e29445a18efd17853bce79e8bc29cf339e45da8f291de52f462ef837d1752297c5d38e8117a13eb61498eae9f2b3ba47ca8a329f572b547294fa98476314a7d3c9fb13f23e9c4c08b9117253e9e5fa8bbd17d61e442684f05982e16842a18f049dc716847714fa58b2e3b727d1ce011de127ce4d98bf513e627a44f5808b16c2347c508864716a234f45ac8fa18ef22c727cecbf5177a2fac3c889fb13f23e727cfcc4f1a353e765c88b9313021342726c715178d2cf65808b3d0b2e374c7264f9b95f22eea7cccdab06493e5e6488bc69f2b2b1c4308f8b1a0210b27c9cbf5177a2fac3c8898509a13e465aa8e489f1f0a0c66b4f8d9bfe30927c5c9ed13ce2b1c57e8cfc9f0b3e1460b4f89956235727c3cb9d1d1d3c964f589e71e4a2fa27c2c295045a3c127c1c0391602393a7a7cf4f17053c264978f089e373c6c7784f818dba32647b382529eff26145fa8bbd17d61e442684f7d956a26141eb8d5c9ef721146664f79945633da7bbc9851ebd3dd63c8812f080e091471d4f7397ea27cc535837d177a2fac3c889fb13f230545f9866317223d8c5c94f719d762b725a6cb4d19e12d6e56380df16b53dbe38b82e318793db6045816116a2347a7b0cf61182d3dae5fa89f3134e26945fc89d102b6387a7b4cb9117253d967b28c989ecf2fe46808ad5192d3d965fa8bbd17d61e444f98a6b06fa27ec4fc875517e6198c7b18b9117253d8e4c084069ec30e942408f049ebf2fd45de8beb0f2213427aec551021e348a7adcdd31c893d6670f8285090e28c27abc3a5090228c27aac17903f13c967928cf09ea72b9464b4f51992e387c5728b851e9f32545db496597e214ac0e98c1518d22ed450a8a1712c93a666048bf31d313d3666d896318c53cce4a189411e76318c5398f329e1b3c347954e8f9c0e35e2604c5df06fa297c6048bf31d1d3d2e5088a309e93173c6034f4798fa2e827a2caa31c5d3d0e33989271a1622cc4148e2c9e1329e435b8d48934713e46264f3d938a3cf2615cc2b1df92fde52f8a5117ee30e44d181d3182a31a45da89c51e113d067918f2917e13cfe79088ed184a380470389c5137e2e746ff8f3d928a3caa79dcaa719b12ffe7108b451db12f3e5e78bfe9e7309045324c5f98be342279bca73125a3b6a79ac18318c53b9e7738a569e67060c0fc4f319d7e2e72797caa51c5d3cb64e58f2b976a2fc4794cc691e4f14ac60a81d29def30945f88ef69e1f22cc4938f0f1c5d3c965af866c9e472ce44f98bb49e4332346174f1f976a31a278ecedf1a522fac51b8bbd17e22fd429581d3182a31a45da8a15142e304a78dc92719813c6607a8e2c9e2b15bc78a4f179572357278aca71125e3522789c98b1ab93c4653981f89e1f2a346a44f0d942e2854785cc171e0b3c1459f4e7f94a23c1c5a14f099e12272c73f8bb49e1329445a18bf1173a3c1e5e189391d293c164c68b3a9e0723b47018d791e0324e46ff4eff815e) (q (ReplayFast.packedGroup 6 0x34a45f38ca3186a3b8c5f68c370b2239e42cf899d8b5636e46dd8c51133a1eaa65dc8791975369e7a18edf1a522f9c6928f1d173a39fc4d8894d138a29445a18bc31c0e2fac5de8a3709263c947ce8c9f122e3d5c6d38f251eae3e744e28bb518d230540e9852b128625045ce8e07177a3d0c76f8d2917ce29440618bd11b5e219c03c8df51bd231bc7a8863f169e3f2c7928f431f3a27145da8c69182a074c2958f571ea223ec5d5800b1bbe2f74627863f04023a6404f80c313623b7c6948be7193e27ec4fc8ac31f1a394c5db82990b5e3c046a84fcb9af23f2c4e28b230dd60e8c7748f8b186d3f2e79a81f9125a12f47e54da79b4e3c945de89171eae3d0c4d88edf1a522f9c7ce8c9f1586328c005863f189e3274729890d050a1d041718b37176e2f444c58b2b080e166c43380791b26360c6378d269b4f35e46d38fbf192e002c627890d0bfa2edc56c86dd169a2c8c22483711e6630dc774882b1b72300a6d3cedf1a523c945f38f1d173a39fc7ab8a371f3a27145da8c69182a074c2958a5116862f0c4a189411e8626c424989e513f22f447e68c97001618fc1928bf9189e37546d3845b121a2afc5658bcb164d2b664d88f251eae325c0058c4f1a3e2fe422d83251b4e23ec5d58dcf1936372c31f89e513f627e4593841109ae0a4456c8adb159e394c1428a311ef21124241802d1c8632ac5248e3e9ef32f047bc8bd69f7f3c947ab89c51f3a327c5728ae9176e30dc63e8db510563ccc59182931f7d2c9e4d88c4f1a3e0c1c0458de31a32284c1428b269f9b29445ce8e071af23c9464f8b9515ca2ba456f8ee1186e2e0c6da83a310563c42693ce2b151a2a3c4e28edf1a522f9c592828501be2cdc77488451a4d3f2e5398d869f932f1c60a4fc793d6279c1cc8a110e253f165538e2a943b3c9450e8ca29eb729947d4cadf1f51287679289eb13ce2b0c5738c351462287450f8f5b0e253f0e4d88f2515962b946298c35082228c468f8a1d16ad3d467928f51193d3c466318a9d06463c4466c4d258f2226142684b2799e22c9c6924b2b93d227ac59586631d32022c58e4daf9dbe27ec4fc82011d32198c7b18b1e96cf343c54e8a649f2b2c8c7a189b1138a3e741d186eb1f293efe5ad8ee897173e2c7744f8d8e82312426b8d1a9e032aa47154f3f984a3cfc7808e07127e3cb45ce4f439e863e747c689cb137e2e2c7788fbf19823e745ce89471f6624940fc84f9197132ce6cd86631966315436d8c0692ef2e046034e11937e2ca479289ed13ce329c31f8b4f1ad233145918ba319fa28847084ee794ee12f45378d4e9f1b3b7c6948be71f3a3c845288f011de23e3476f8d2917ce3b9c5288b430ce625dc3398efa92ef2f0c6608f9d173a25dc490892503f213e465c4ee79e3a3d0c7734f8d9cfe3e345ce89271e3a2dd43398efb1bfd3d0e30a8f2f13023682797c66b1b761342773cb9d129a3b9a737ce691cdd3f066fa829c9d33177c1be8e989f1b3e747808ef11e42294473f8b9d1e3a19cc7c68ee51d492cd61bb80e49aa3354461b4e798b3e336a7a8cf51172925de4e289769e2f2c941cc8861167e3ba44c18f16978327a44fd89e713f22f046ef8ce518660ad42d34f819e4a3d5c7c04eff8eaa30243318f631b413ed61d2848118253e864f489eb0aa23e8279cc93f1e593ece4a48f2c9f033c944da89eb13ce3e024bccf91194535467928ae91f3a27145da8c69182a074c2958c9f172a311c66e8af9146203e43e08b83175a1be40ce80711aa13c067908c251e023cfa4bac97512f2089a78dca8b1512354a7c6cf2112723e3478d4f259e4a0b2c6fa88b30926048c7ce8fb314be3ce44d98fb51dfe2e7473f85b113963b7c6948be713d227ac73c861d1812198c7b18da09cf32d8468f8a110c8e2cdc5ac8c551656198c58e8c089e4b3e747d98a5f1e7226cc7da8eff173a39fc2d88f25127e272c5da8c69182a074c2958e0717ee327c5ca8a511e8a38bc6bc8a9515322a845c18e79176d3ce67928eff173a381c6128ef1124e3ce449f8f9d17ee3c6c59a86150cd602bc6db8f199e32301a77fcf391e4a24fc76f8d2917ce3e745fb8f1d116638bc7168a8f151a03d477f89649e733c9449f8f9d17ee3ed464f8b9514a23ce44e58f2d17162ed45ce8c691c0e30540e9852b1f82245c5de8beb182e22cc7978f451c5e38b45198d79152a2a645508b1101ea2e0c5db8b3b0e7203e41208d09049a2f746248f431de13f0679c89cb1e4a24fc7ce8fb314be27a44f589e71f8216c44d982d116c22d9c68f89710c8e24045ac8daf16be265c21d8be91a462c942668c091dd2198c072859b10ce3eec6034fc19f3a3ed479c89cb17163c9449f8bf7155a3bc478d89270c2a19ac4688f1f1b6e38bc52b8e2c9f772ae45c04f1797d63c5c59f4a57951603d407e8c771336301a79ccf25127224fc76f8d2917ce3e745fb8fb5155a3c8473f8dff173a30947a08f1d122e22cc79c8ef1124e38bc7168f0f151603d407e8d531336259279ccedf1a522f9c5ce8f1d11663e746468fb314be2fdc52889b305a23d147178d79152a2a645508ba10e823ce461f4f259dbe34a45f38fb51e4223b45288e951c023c9476f8d2917ce29447da8e95173a3c744598fb31f3a295c6468a5f17ee3c8447685b113663d147178e03152a2a645508a651cf2) (ReplayFast.packedGroup 6 0x37d46c485ab19862a4436d8d5f180d31567338985166a31547b18bfa9f97294469289bf173a3a5450e8897165224bc58c898513963d0c76f8d2917ce3c947ce8c9f194e3f2c005863f092637745a787891dce278405f898b1e4a349465388fb14ba18fc6b48b4f0016377c64e8bdd17f23d0c2d88ae7137e3b7c6948be713f627e46248e150f6621c46498c9113a622346548c271902304c2f58e4e93172edc4c58c911dd2315c53c8c830cb128767928ae714a234944df8b9d1d2a24bc58c89cb1e863b7c6948be71f3a327c4fd89f9194e002c31f8bdd1bbe2d3c7e5849317d62ef448b8fb110ce01e477a8c6f1dd232444388c371c223c045db4fcb9e4a3494653863f169e002c6ef8bdd15ce29444df8b9d1d2a24bc4b98b19130a272c7a18f9d193e27ec4fc87911e123ba464888711c222edc4b38d530552101a708c7411c293a5e4c48e969dcf294469289bf173a3a544978897127a24ec4e58f251e863e7464f8ca70016313c5ee8f8d176e3b9c0fc81791c7604a46da8d891dea16ac53e8e111dd134967a18edf1a522f9c6928fcb143a39fc5ce8f1d025e1e4475c4a1d9f963d0c6928f2114a22d0c50e8d251e863e7452f89b31f9627bc5288c9f1e7a2e747038da7138a3e744a28bb518d230540e9852b1e7a2e747038943128234947a18a5f1f963b7c69489ef17ce29444f589e71f9a3e7479e8945040a213c7e74fcd89263f347ce8a5f14723f047c74fcd9af23f34434899d0016374c56c8be91b762c947c04da797a2369c6bc8b69176e31f40978db5092620ac5938f33001618fc5a78e3e943b37fc5e18b9d1df21e440978f9d191a297c4d98a5115b2002c50e8fc31e8e35e25b4c5fd16d23f0a7c0c5ab19893f3e4e28f9d176a31a460a81d30a56250c4a08b9d1c0e26cc7928c9f172a29447c78d7910d23ccc7888c63176e2e0c5c28b070efa2b947e18241175a002c47d8dd319363f1c7e78d089f1f27144d98f9d15862874005863f189e394c68f8b2510c2022c7748e9909b23e3a7e5cf9d1a4a297c7a18edf1a522f9c30e8e991f963e047ce8f431a4a297c30e8e991dbe29445a189fb13f2198c58f8f9d1e86349452f861d1d32198c4f789430f56166c6cc8d9b181e3ef258fcbc3173a3be43c88b1e9f9739fc5ce8f1d0f22198c3d54b1f9ec62c7a7dfcab91f7d3e067ce8f431a4a297c30e8e99177a2fac33187910f5527be7a18f9d1a4a297c76f8d2917ce379c4f78f9d1e86349452f8de7136629445a18c9f1f02245c59c8bbd1e463d045f58c69173a04bc60a8e071786074c2958fcb128625045ce8e0717d61e440978205138a3d0c7ce8a5f13663c9464f8b9514a228e47708d7915ca3f0c7ca800b11f63c446318dd319362e0c5c28b070efa3f1c1208d091f9e2eb27e5cbd11b4e35e47e5800b189e24342fe8c7d176d3f2e5f5812f1e86327c7e18c7d176d27be73f8b9d1e3a04bc3c88eb9991a39fc7928f2114a2269c4d28ad91d722d4c5728ae717423f147814b5380163e7452f89b31e4a27ac4f38c3518a6104469d8d1f13de2d4a56ccf9d14be26cc4f589e71ba632743ec8b2b15b13f3e0468a3094733e7452f89b313d6279c50e800b1ba632743ec8b2b15b325c42034de79dbe27ec4fc82d10c3a245c74c8bbd0cc62fac3c88f63172228d2795c9c512923caa6d3c9b11e4a2b0c57382e31b4e24347ab8ee3120206a47298b551bce2b626d3cca305c62da2692cf431dbe34a45f38f9d14a22d0c64f8d25092628dc78e8b9d1c0e39fc5e189b11b4e28e46d38f431dbe34a45f38d251e3a2e7473f89b114a22d0c5e18e0717d6124c7928f9d193e3f3c6d38b291e863b7c6948be71a4a3c745ce8e7f136229445a18bc31e4a27944fd8ac315ce3f2c22f843d1a4e314c005863f11f6313c6b48e531b96297464d8dcf1a36306473e8c8b09ae0c1c49b85d5118e39b45098a231c7a378c5678a4c9f973b7c69489851e4a2b9c5618b291e8626c44e28be71e3a28dc2498f9d193e27ec4fc8bd11f96002c31f88fb189e2f746ef8b4f1ad2394c5d58b250a6e3e345db829913163b8c6488d5100963ba45918bad108a0ff46668cd71bd61bd27e7cd791f9e2ef44348ca49f9f2f4421e83871d3226141418fcf1e9a002c31f8c4f17ba2d3c68d84d71ce22edc5c58f33105636ec2684fcf9dbe34a45f38c3709a201ec6dd85ab19b528e651c8d791f9e2614593800b0c7e313c5a7890d0bfa2edc71f8f3307823704655808919b633144d08f489f9f294476f8d2917ce3c745ce8e07147235e45f58bbd1f3a2f444348ca49c7f2c8c5c58bc0995720ac6dd80e4964f3d0c76f8d2917ce3d3461b807b193e2c9c7e18bb6991f314c61a8c8e964f3ccc63e8df30ab93f0e7928ae51f86325a51ccb291e8626c47928f9d15862b9c4c28a3915863d0c4d88fcb001618fc6278c9d1ca6347c5928f431f3a2cac04584071d3236ec14185ab198528e65e882e3147224342ea89010352394c5aa8de719462b6661a8a1f0fb53efe6fa8d5e9717271459180ef17153d367928ae91dc6325a652cca506f237ac6e086f51e99329676f89fb13f2329473ccdf9173126762498f251dbe34a45f38c97186a3b8c5f68c370b22267473c4d2795ce26c4208823b1d1a346a4c5cc3709a231c47804d519922337457c89369f973c9457384931dbe))) (q (ReplayFast.packedGroup 6 0x3c945ce8ef90f22289c7ce8f2113f627ac4f389f917e214ac0e98c151bf626d47b489c514d60df45d48bf10a56074c6fd89b5182a3e744f589e70f52038c75f8b211eb2094c7b24f699bfe3094778880b0a6a2c8475f8f5904a632643aa8bf30cc63d8c7b44fb99e7e297c7a08ef1136a202c29a891717ee3d641298fb89f07289c7ce8f2114a23e9c79f8ef11f06297c7ce8f2114a22d0c4e28c8d1cde271452f8f9d14a23cf420286e1173a2fdc7038d7915862b9c4bc8917177a3c5c7a54e6f9bfe2f0c6bc8b9d15863be47a087911cde2b0c52f89b50dba39146e98fb89cdf245c23b8bf715ce3d2c1cc886114623ba461a88fb1b9629747378ef9018e3d0476f89fb13f2136466687831cf139be5e88e6f1f462e827c1ce7f173a3e0c5ce8edf1a522f9c78e87910ce62df44b684d09f0737fc5ba89551dbe34a45f38f1d0f2219cc7a089fb13f232dc24c8f631bf22e625a9c98117313e8e09786731eea38ec4b6869f196d3d2e4da89eb13ce394c722863f1ba630d47a581e092f32b0c4da86dd1eae25e279dcf9d1e42294479d8f9d1e4223b449c84cf1f453cee6ff8c2516ea36962cc8ef09ef71bac7bd4e6f95ce3c8452888bd1cdd3d667ab8bf91eb23d9a792cf9d14a22d0c7038bc3184a133c7784f43838e3c6a513cf931e7e3bc44948edf1a5229445138b429a4b2fcc50ec70b196d3cbe5548a32944f289c4948b7d130a3cba513cbc3173a2f9c78e89850ce61e442038f09893232da746c84509b233327cbcf971465349e57389b10e82349c7348c531d1a002c5ee8f8c9f3b3e747848bd1144e28746928c8d137e3d0c76f8d2917ce3c9479088ed14a2369478e8a691e7204bc7018b4718fa2e826d2cd251e8616c47ce8f0917a2289c6d28985143a26fc5288c9f173a381c74a8d7912e624bc79d8d1f1a3a27842fe8bb7154e2d4c7c1849317d62ef477a4b53993e3d0c7ce8f0917a23c9450e8d250b623cec68e85fd176e259c4e58b9d1cce2ed46348c1503a614ac6d28a51137e3a544978973130a2e545ae8adf170632540948dc318ee14e47e24b478b622b942fe8b5d168e34727c1c967025e354c0e38e289f8b0aa43714f3b9a4a272c7ce8b9d1cce2ed46348c1503a614ac52889bf1d2a289c7038d7914e23c245e88a1d1e4a327c5ca89e913f6279c4fc801303522f246e68b5516ba2b945748adf176e169c5c18ce516463cec4158db519293c267928d25191a3e747848a6914a2289c4df8f2111da3ce47018edf1a522f9c78e812f1f8a2e8457287911b4a261450e8f4316ba002c64e8b2b080d3c265288a27173a381c6bc8da51e122fac5de84931a4a3d0c2d88f25137e3a544978973130a287464f8f8314a234944df8b9d1d2a36944978985143a3d0c7928f9d0c8e06a45ac8b5516562d745728b529f07347c4f08ef516ba2b945db8b5309a2259c1548c7710cd3bd65288d25137e3a545138e071af229c46d2892f130a28744e58f431dbe34a45f38f251f3a27b44f3800b0c7e2fe464e8b4f1656101c4338ef51b123ba459288970ade2e8c48b8b3709023e0a513cda5130a28746928c8d137e3c947a18edf1a522f9c7ce85b1194e2e6c0058931189e327468e8b2b0e822d4c78e8a691eea2e825a9ca51193e2e745db8e9512ce25cc203886700f231dc63781c71c752e6e2d88ca7168e347a6d2ca1d1a4a272c7928f431f3a27ec52f815b0b6226cc5b08d1f13b6284432389010352313c6ba8da517362d545a98a6115ca2b7c5138e230a7d3d461718bb89e232b445244a1d9e863b7c6948be71f3a27ec4fc8a1d14be187474c86631e223d0478e87911ec637e45cc4f11943a3d0c7ce8a5f05a2187474c845f17a230243318d25129e26fc5288b9d1c0e3a5449d893d0f56166c03c8d951bd237ac7888a1d1f3a3d0c52f861d1d32198c22f8bd10f5601e4637859b14a234944df8b9d1d2a24f449d89b31e4a327c653800b189e2f747c68bb71c7638ac0bc8a8d03f2368449586431be13c466bc886918c63c4466782150ffa24ca604c6631dbe27ec4fc8917177a2fac3c88f63172228d250ecf431dbe34a45f38f9d130a28745e883871d32198c6048b9d1e3a1e440724c099e863e7450e8bd1070e3a64331843d130a34944df89cb1e4a29447038e95125e302444b8f511dd22ee46bc8a711b123ec2604cf431f3a28745e880c31a4a272c48b8bbd17d61e447a18f9d070e3024331898501c92ee65738ca7184630627a8c92f130a3bd47d8c86701c9287650e8edf1a522f9c78e8791130a134250ecd25137e29445ce8e071d2a24bc50e8d7914e23ec444b88691b1210646624fb194a234944df8b9d1d2a381c50e8d7914e2272c7ce8e67176a31a460a81d30a5624bc7928f431dbe34a45f38c9f13da279c0ad85b11e12124c5f58bbd122e3ec443380791dea36246f48c6f1dd22c942b78fc5166e2edc2408ae51ea22ee41928ba316461ef46318b071b553c266928f2502b629444df8b9d1d2a29c449d893d13963e747338bb518d230540e9852b125e2c6464f8b9513f627b44f389f9040a04bc7848d491f8a3ba45928bb715ca2d74005863f11f62f746ef8b4f19362e8c5918c631e222c1c5c182411db234240968870943b294469289bf173a3a5450e8897125e399c4c28f431f3a3f2c30e8e990cc631542cd88671b76) (q (ReplayFast.packedGroup 6 0x396c5db4b8b98723f347484c619c1e3f340c18e911f062ebc61c8b950a562fc45db8e5b153a23bc630855d18b63bea630cfcb150a33842fc8c5b1df5396e5c18b850482396a706ce0d01552c5e5a08b7b1d0e24425f0cba917c22ea458b8ba918c230545c58b951342369c73b8c54962f35dc5d7852b1dde2c5c6bc8c111d3a2ea45d7852b1e912f865f08ba91b822d0c7428ba9168639cc5a18ba91dea3ccc7028baf182a2e9c5ca852b1dde3f4c58b4e739ce624e473b8eab1b6a19ac5d7852b17e22e7474a89c3138224444a08eef184a31742678efa9d5725047558c0d16613a166d38b951c092f866bb8baf0a563bbc5f08d7918223a7449c8e6097c32f0c5f88b9c9fa729cc553893916ea26d47e9812f0fde04a46da89991b2220ac29e8c4316461bac4348bc71bee2b1c4308e471ca62f8431f8e851f522e4c5c18643097220d46708e17150e25b472b4fd3954e38aa6e0cc1118f637047e98fcd149e2ebc2958b169fa72a9c7e98e631b293f4e2678c111c1e3aac6da866b1df53f465668a0f1bc53d2649c8bf1173a381c7304e77927a250c73b8e649b4f2dcc5d78c3898ab31545a18ba91ce62a9c5d48ef5128224e46d38cab025e1fbc6da8493133236444158baf0a562fc45ce8e951d92002c7d48b83097220d46708a85169a310a655ceab192a015c6068c59157a30940058e071f5229945ce4c5596862a9c5d48ef514e62ebc2958c55025e36d42498999162e20ac49c8c4317e2369c5ce8b4d1d2931565d48baf0a562d0c64a8b1717522ebc295893917e22e0c5ce8fa91d2a3b240054b4d936a270c591853d180a2efc5f38b4d178e2b1c13c88611f6239247228e470c7e374c6ed8be118aa33ec5088ad7186a28625a6c9b5164603bc1498df7186e1fc436e860716992c5e5e18bf1173939ce5e18b9d175e39ca6cbcb191b2e366c58b848d198e2fca4d0cc1118f63a746e089a1182231ec6e08e9d19562a9c71549a19c1e3aac3f78db5129619ac27c84cf1971338637c8ce099571fbc6da866b1b2a252a6e0ca791526383a5c5ce0516662d0c49c89431f9a3e0a630ce6f17ca31847a58fcd1d213d3660e8df713ee2e42652cac51ae1335e4978a771db5354621d8f24989726c46254e6d968a384a49bc7fd199d308e4d982d11a3d39c64c28e2f059637d4268498b93663b7a51cc7a91471296e1d1898b14b5312e57285fd16b6312c5b184111ce12f7e4b3898518ee0aa43714ec195323b02714ca9b1c512c2638b8b09117a2f7a65dc591197538a63b58e289e432b9c79088bd17ba1d3c60c4b7796ee35da62fcfa915be317a759c3d71d6530060ad8c0115ce308a712caff1c1535366a68e2496ef2ddc7024f959312354a5a8c45f16a13b86470882f1ae52c7e743891096f312f44968c7916f13d1e4c284d09f8726142688c711c55385e70b8c949c7f370c29c80e49a6f3a1c4884b51995a004c5a88b63170e05b469b4e5b95ca2d6c5b189329c2f361c0944ba595d62b2c5c48ba51b66385c679873b1cb534de0118d3698f312f4496898918f13cce5f28f4a964f2b9c61a4b69933222cc6448b3a95b3304c3c88ad89e1313443d5896d1e113e06609879115b313443d5898313020ddc5fd4fc195363f025a9cf751bf22d4a4cec1791c753f0641a8c6693971b843458d8a9a4b12346924b799b423502731c66b1b6a38aa77acef5182a398c6344a43891a2fcc385866314853b9e5c18b851b46306c7734ea581c601dc7524a399bfe21945ba49cf92e203924e6ccd910aa3482731c5df06fa2ea47318bb5139a273c4888e8714722ebc2954da79b4e2ebc2954e879d0e24545bc4e639cc62e745f88baf0a5528e65a18a39127e24e45f88bb5173a272c5e14f8f941e019c32a4a399b4e2ed44a28bf11f9f2e747324da7938a2e7c74a4ec59f9a3b144e489c71b4d3f364e189c11b4f3a1c48849ef8aba316c72a4eb98eaa3492732ce6516853e667cc8c2c926723ec6294d95924a041c2678d0a969326cc22f85fd169232b24bdca9d0646348268ac6630f552a4e7558db50cd6268a738c8fb18a52b065608e7096b72b945ad499997d62ef26dcca7f0f1637b46c28db91c6a266454985951a2a190c4bd4d1599c6345253cc59914f232546da866b1ca929e655385991256242c538893914f2342c34f8e290fde36d46ca882b126529e653889390c2a01546ca8de912653aae5538eaa9d9b2a741918ecc96b72d6c7384e4f9c322d6e15a8e129f57243461f8fab1201296e59186eb16b6296a4c5c607186d3b9e5268a490136390a499ccd91a4221544994c558caa07842468b1a9f972a7425c8d209f6326d456388611ca5388e0978e2a9deb2f946308b7b16823d2c74389109cf339e468d4b7d93660b444864fa393663b7c73ccc4f15ce002c6294edf88be24327cfcf9f001532c65078589196125e65f289791aed39564938cc09cdf24e45f28e6e9847308c6454a8395063952748ce911f053d2e5a189799d223812737cb7716653d961948d3e9ed310ec1d28f249e4322f47384fb9958a07946734ef98e1632da79dca7d158a34fc1948a5a9e4b33dc15c8cf89f0738145274faf95d63eba743ce9d16f131ee74e8c7a9d072ddc7414e759cea23b44a2893f1d0d289e7ce8a271f063c9479d8b9d1df21e447dc8f831e762714535837d1752) (ReplayFast.packedGroup 6 0x2fd46bc8bbd17e22464519852b16422aac0e98371182a3dfc5e389b314ea347c62185b117853466249899917ea2f9c5348f1d173a381c6bc8aa712322a7448b812918de37cc03c87f31a3211241b88c3718063ba268ccd2913322f9c78e8b9d1232245c64b8b550fda23ec5d5800b189e18fc4f289f919ee33c468c8d2913322f9c78e8b9d1232245c7038bf51f3a29444df89d516ea308c4b9895517be297a68cce7f13621b741428d1f1a32304c1838f7915b6378a786cc8d1efa29445fa8999177a04bc7b08f0516422b5c5d08e8e9efb323464f8a511efa34a45288f0d1af2381c5ce8be71e3a04bc75f8aa11c553df65db8ba11c0e35e47798ebe9d3b34a45f38f1d025e2fdc7a08aa115393c365538f0d025e38aa786cd2913322fd45f38bf71e3a2e747794e8f92323a3a587ca511dde35e27c3c95114d60df45d48f931bf52b5e6948be714a23cbc5de8a9d15ae2a9c7c34f2f9e5e3e4256bc95117ea2a745548991176a31a460a81d30a562fc24e2cc8d1a52294454a89c5152a2b5c64f8b0f1a52323456f8ae9152a2b5c7ce8a5117ce3c740978a9d177a2fc47a08a330a56074c60a8f7f136638ac5d08a651c0e3c34525898315623a744a88983156235745928ad715aa29ac1be89ed13d6279c7228f671ba610b45f48d031efa2f1a786c9511a522f9c78e833314d60df47ce8a631e1a305c5198bf1167614ac4c6889303a62cfc60a8f7f136630c45088b21167a025475b8bc6961f2e745db8e6712323e445de8bf5153a245c09787ef18de124c03c8b0f13061342587cd2917ce2cdc6038c3114be0ddc58749c59af2381c5ce8ba11f222f9c5de8f1d025e2a72587c9850dc53e465f5812f1c553a766ae895716e92a765fa8e2b14d13dfe4a88a6b06fa2ea47bf8dfa92333e74528807701c63992779cf9d14a221943d48e649f9f29447ce814500ee038c75f8fce94d332345288b43193e2edc5d08a691de639fa51ccbf7185e3e7451c8a509f033c0c79c8e029d2f23fc74b4a159bf22e627c4c9831f11285e11d8e209ca325fc72849519a522f9c4a88a17142a3e02652ca3d1949394653f812f1c5638ec5478a89038e394448c8d5293432aec4c087831ca137265758e14922b3cdc5d34e0f86ee1b8a487cbd7140e3372741c643025e38ac5478a8d1ca225b469f4e819c420d347094a0b941614fa748cae90c0e325a63dcc1118f53b365a18da7172a381277bcef71de131d65c68bbd0a793f2e4a189410df23f2c5428a731d9a31d2737c9b3136237ec7378be51d213a1e5a08b7b12223a1c5f28f4a977f2b94729863f18692e666358c051dea27e45cc4d2998d634a477a8bbf18092f564768c2f991a30ba635cc6b18d230545ea8e811d05244e489890f122a383a630cbe11752304463d8c611b9226846e48c6117c22ea45998b951b4e2ea46088c7b153a2ccc6088e9d1f222c3c4a689b5138227144f28ba9175e14ac5ca892514e6351c5b98bf11be22f945db8c15174e2b2c5728329178e2b1c4308fb11a02391c31f8ebb186a325c56e8a1b1a793e466088e9d16662e544a689b517522ebc295892514e6351c5b98b831be22f9460a8ba706522f1c56388611f212a7654e8ba9175e14ac5998b9517e224cc5db49a19c1e3f344d08b33175e2e542958da716662e545f88933176d27be5a08b7b163d2a7654e8baf0a562ccc5ca892514e629fc5b98bf117ca2e745d38bc3149e25cc2cc89ef19b221a437589cd1b0e350c53788d1068a353c6858e350e06266c6de49cd94e62a742cc89ef19b221a44e68d2112e624946ca866b11a201546dc8d889b2b24946604f919f223ea26e4cc61182231ec5f08ba91272133c6e48c61182231ec5398d95124a23446c38ba90ce6266449c8ef5148a30447e64a459d222f945d38643148937267078fcd1d223e0c5d78c39172a14ac5f88bb712661be46e4855d18b63bea6e4cfcb150a3b342fc8c5b1df524ce5728b83170a09044998dc916c62b02630cc1118f62f845d48c61189a31845f08ba916662e546d38ba9175e14ac5998c1118f624945398a7f1dea396c6088fcc9cb7396c54e897b12e639bc2cc8bf1182a2edc6348b1715ca0f745e48b8917152c5e58b8599124a34943398cc09a4b16644b98a9d124a29cc53f8c05133234944cc8493162a31a44b98a9d14e629fc4858b190c2a19ac46880551afa36246f48d21139a33646dc8b23019602bc0ea8e3917a625fc6fe8df918ee10c40b687030552365c6724d259a4a342c385870317e6291458a897f1bf235540b687cf1bd233945918cd8962f34fc6c38d430926266446886a10a7a3494685870b0e062fcc6de898113062e4c5e9858900462c5a4bdcbaf0a56293c5e18bf1173931367078fcd16662ebc5ca852b1342396c6d349a1975e14ac27c89a1149e16645388c4d12f637a402a49a197862fc45ce4b17939a33646fe8b2309ea33925c5c933069a2d6a72dcb33172a2fc472d8bb698c3304463d8be1175224e42678c61182224e45f08ba9175e2e2c6088c7b14e6133c6ca80551bd23f2c5d48baf0a562fc449c8ef5162e30544d0892514e636544688d870ce6266429e80551bd2124c26789c5171a27146348a73127230145a68df9148a310c63181a51d6a2a54555877d178e30dc6fe8fb10ac2108c57e8507098233fa4d0cf83172a))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec5a78a5d19223ba42238e7d17a23a3442284d917f92e6e48b8b9b088236ec6d74e7d887a17546408e7d0e7239fa639ca69176a31cc54e8c6f00f23f0c52f861d1a2a3a625b4ce2b18de01e468a4c73933204bc7154bfd97fa360c17b4a4b976a292c7718c9f18e62edc5508b69176a292c64f8c73176e319c55082d11f86297a639cee318e62c845f882010a563dcc0e94a4b973a32345508e229de729447038ef31af1388e5f38e231e392da648b8999025e38aa5dacbb516d229a45508a4b1d3a3c3473f89c518de286403c8f470b6205a44e78b60938b2ed45b48a69154238aa786ca5114d22a847ce894d1cca257c7158a1998de1c8c7134c739cce372c6348c1503a614ac5f84e9d976a2da45348b131d3a2e72698cdff16e9292e5da8b6914d2297c5508fc296d327ec4fc8b6917222e4a5b4cbf513321e444c084d098cf2fd45de8c1713321e44459812f1542389c6338b691496260c44186e29a3b269c4d281a9121a34744d885b11a612ed65da8c9f18e62edc6468a691d7e288c0d48c4f16aa286478689c5192d28665aa8ae716ba328c5938e7f143226c45618a1f1c89288e4868d1d1362288a639cc73133204bc7c889fb13f230f44988c9517222f245fb8b93130238ac7a18e3a979330f44d88bb5134e26945e48d1d0b6239fc6d48b9d064a3d6a5e4cc3d13622ed44f489a713f626944f389f90c8e004c0d48da9179237345aa815b186531ce7c88bb513d227ec4f389f917ea2f9c5fb8c7313f227ec6354c739e3a2e7461e89b11cfe16c40ad8d1d002606a45e48dcd16aa30ce6578c3318e6298261ecbb513d227ec4f389f9121a30f40098bc91b9a32bc22785a698e717ac2d34f919f22266409787911c7609143d54f9197ea2f445fb8b7917ce2ed46948f1d1f222e7463989c5192e002c627890d1a3a26c4511c5b11cfd31ce5fa8c7296f327ec4fc8c6a9efb34645db4bb5976a3e9c5344ee39f3a3b8c5284bb5976a3df27c0c4bd17812ed65fa89990f2204bc71d82450f552f0656b8de103f131c65858e3a9efb3df41718bd118e22f044a882e317a22fac5318bb518d230540e9852b17e23e025e0cbc118e52e6e17389390e8931ce5f38f1d173a378456b8d2912ce31cc5f38f1d173a124c4f589e71946002c31f8dd3193a2e6c6f08ad7130a2cac203807918de38ac4ce8a8d16f207e25cdca5f17d22cac4d987d9164a2e6c4b88a231cfe2cdc7d88ee91f7e1eaa639cbf7155a2a847158c73025231bc3918e27191203f46ad898318ed31d64a88f0b18e930be4a88c749d4b30bc7524c6b96a631aa74fcc2f1d3d299e5338c6a9dd325447744f03985e3c0a5d8c9510bbe2ec47698df6972f25445cb4a35946a31aa694ca371a5135ee5ea8d7a93a325444e84d2d92a234b26d4c9511b5137fe6178dfe991b32345d04d2f92a234ba50cc951143134ee4a88d3a9a7b254469e4d7592a235d2698c9511a6138065ea8e00975b25445d64d6d92a235b25c6c9511719380e5ea8e0297cf2f9c6944dcb92a22ed2535c95114d52f066358bbd13f627e45a94de194a224ec4a08e6495af294449e89431cc93e065ce812f14a238ac71d8aa117ee328c0058dd31f02399474a8941128626c40978e2b151a38ec4f589e702f207e476d8a5f1eea25c43ec4edb925a3b6a7c0cb9d14a22d0c49d8939127a2f0c5cd817903f226cc66b8a5e9a332a847154c7198e234647c089990f2204bc4fd89f91c5638ec550824517ee2b5c3714f819f4e29a2771c223051239927afc9851ebd2b5e5c88f2f93022e4a638cd291a323e745288b4317ea2f9c5348bf7154238ac0978c6f1e3a1c8c03c8b9d1c4e257c5e18fc314be16c40b489cf16c1346668c8c711e5e3e9c5344c7197ea29a47338f919f2226344c18c71025e1e4471d82450dc531c66948be709262fb42d08c371e0231c42684f919a522f9c7c8899715ae34a45f3854315b12b5e56b879100f2124c6378f01186d2b5e1bb87aa9f2334a44a88be7180e1fbc7808bef0b42150c0ae4f2f977a3c147974d19991a2e8468c8bbd1e0a3cba68ccc8d1a5231ac5ce8be71e3a2e844fd89f916a53df66948c2f17aa29447be8d191e1a29a47c88b9d17ce3d0478e812f15ae2a747718aa71f013e466948f0d14d23df45288e071af22a9c48c8f91177a2a7448b8be7025e3ed268ccd2912a229444e28c970016375455f8d19025e2d543f6800b1bc2375c6e98c4f0c7e2f046e58e2b12a229445538e75161e25446178a51154e35e47038b9d151e2d3c535837d17ea2ef45f8852b03a630545b2812f13f6112467b8cf11c762c2c7c589d7087627540878d1f1c36276429f4f8b92a230bc5288d7914d60df47818dff1f161b744a089431d4e3d525b2cb211f0e26cc68f85b11e063f1c59f89831aba3ec47264b0f976a31a460a81d30a562c3a6e5cc8d0f2208145aa87ed11f62eac6e58c9b0016327c5288bb7174229a47038bf51af22ef45f88919182e14ac59081d30892305467b8b651ef210ec5168a2b03b637f45698e4316cd37f64a88c691f3a112467b8a6b06fa29445a18f790876076c57e8bc31bfa2f1c4ad875b14ea341a5b2c9510016374c31f8a6b06fa2ea44f589e7167635d45b28dfb06ee26142034bc192a232340978205189e29ac1be8a511686327c5e08b2315ae2edc5d08a691c0e) (q (ReplayFast.packedGroup 6 0x3bb24f9c61d13e5250e4a1893d1e563ecc6984f2993222fc46e58f2895c72b8c5fa8a6914963cfc7788f6b130a387433989671c462a7471d8cb7006e3c6a70ec96715c62fd45348e1d14962c845e88be7144e327c5ca84931a523c7461b8dcb173a31a46a98eff1b4a305448b8bf715de17540e986070a562a7454d8b830a9a2f8a4b3cf6b14962b8c5fa8f3f1de22614534896717ce388c51389bf14a204bc0948c6f1e3a01e402a8b9d080e3a544b98c77085632da70ece1d0fde36845718a4b17ce38740978f1d173a31bc02a812917ea3cfc7788e231ed626245598e57067e30ec5e04e1d95c62fd45348aa91c552b8e5718f6a97c72f8c47d8e1c95c726643c8898509a12f8e5718be29c473dac5258a27137e3e744d38b6b125225547008a2e96433dac5258a27137e29445908f3f1de224a47118b9d1d2a35044cc867318763cb26a0cf9d1496289c4df8a511c462e7474a8953164229a479f8ef11ed624a46a08f6b164229a45258f3f1de2289c4df8a511c462e7474a8e8d0926354c48b8e671b9631a460a81d30a563bfc5fb8da5125238a46378055187538a65f38ae7193e2e547808e29186e2e0c5c28ca7057a3cba6a0cbc118f212f46d08d409d1b24a4339812f1d1a3cb2711cb2114d2292c79f8ef11ed624a45138e231f66251c5f38a8d1e3a3b6c339812f1c7607e448d8cb696432c845f88f2717ea266409786731ed6292c51389bf14a23e5c6d28c8d176a292c5fa89991f2e3694646812f18fa35ea5dacef1125232dc7158e3b154e246c7968e0296432fd44cc812f0ce63dac5258a27137e3e7464f8a51173a2edc7038e95184a25547968ef11d1b32dc48d8e3a9b4b289c4df8f9d14a2381c74a8c251b4a35e27cbcbf5133219cc7b58a4b144e26fc7ce8a511f2e3a345908bf5133204bc58c8f6b1496289c535837d13f627e47e08d1914ca3afc17d8ae318a6002c47d8dd514ba31947dc8bc717223a5c5c94f97991a3e5a77fca27137e3e745288e071d2a30941ce8ef09f2f381c74a8c2512aa3bc461d8cd717813a365fa8999018e04bc5de8f6b1496289c535837d1aa6323468c8ebf02b62b9c629863f169e3a347808f969e5b3e744a98edb1e593dae5288a4b144e26fc535837d17523e7464f89e913d63dac5258eff17ea26640978fc1176a294451389bf14d60df45d489fb13f239445ce8bf114ca14ac17d81d3174e34647158e3b17223afc54a8aa7161605e45c98c531d06002c47d8dd5193631947968e030e723c446004f6b976e32345348e071d2a354c5fa8c2517e225545908999177a3bc42958673073a074c75f8c151bf63d847b581611d723be47ae8bf29aa3116c57387f10e2e2dbc6a84f2d927624f40fc4e519f3a294474a895312aa2fd44cc812f13f627e471d817917222f045c98e511a7d3bfe5da8a27137e3e745288f3f17a23bc477f89bf1f3a294459c89991e5a19cc0978b9d1c763a5434f8955196d3bfe77f8be71e7e269c4fd8f1d1f66251c097899d1bf231647418b989dff2e7474a8fa1073a2fda7d0cf3f1de2297c51389bf1f3a29447038e671d2a354c4aa8599122e35e47d087551d323be430a866b1b76254477f4fa1994e2d543f6800b193a374c5fc8a5f13d6279c5f484011a7a0e9421d8fa11e4a3a6459182f11df22eb402a82151bd6333a5daca27176a3bdc5fa8be71e7e3bc46398ef717ea3cfc7788be7144e3e744fd8d5308ee202c5ce8ebf1e463c740ad8ca715ce04bc47d8325193629746e78fc114ca1ce463885d50e22231c6008ad11492343c26b8dab1c7931ce48b89bf1f3a294463987f1137e3e745288c6d025e3c745ce8e071d2a16646bc871715ce329c5b78b5518261fb47b44c6d82b6327c5ca8a511f8231b40ad89bf14a23ce45328c7d15be3ea470188fb0e2e2f8a636cb9d1c0e399c6e58c7d18d235e460a8ae7194e074c47d852b193629746364c7397ee0e7474a8b9d1e3a04bc68c4dab945636aa77bcb391dee14ac0e98c1518d23e9c6e54f2f91f62f8e64d8a5d18e1354e51389bf1f3a29447038e95184a354a638c73918e13c8e51389bf1f3a29447018d7b1aa71a2c7784d519aa234f277bca27137e3e745288ef717e22e7474a839d1aa629445f88b9d1c0e3e744df8e950b3235e43458999025e327c5ca815b15ce329c47d8c9b14ba3c8c4cc812f193e31b45ca4f2396423c8c7e08b830e7231c44cc8333177a2c6459187110baa2f8c6458a3315a22aa455a8d0f165a334a6a9cbf71f3a26fc5288bf1173a3a544aa8973133204bc4b389fb13f238ec0e38b911e5e354a638cc7119e92ed65288a271e9626fc535837d17523e7464f8b9514be37ec5fa81d3133214ac0978ef717e22e747038e950d1616641ce8b211af230e45738ca702b623ec64d8a5d18db1c5c7e08b830e7231b4638cad118e22922525ca4b17ea26643c884d1149627ec4fc898117222e4a525ca4b176a29a46398a8f152a2a345548a9b154e2de44cc8f750c3a3a643c886630f553dd65348c73154e2ed45258a8f152a2a345548a9b16f2266452f89851eea29a25bccbf7160a3e745bc8b9b17ce327c5ca8a51092634a478e8c371b962e746348e07182a35e40e9852b170639f430e845f1d322f445f38f1d173a198c3d5859b10ce01e4637899d1782368432189811cad39f652f8fa90c7e) (ReplayFast.packedGroup 6 0x3e745288e8f13da3e9c5f38f1d0f223d7c7528f5f17ce3c745718fa717ea1d045e78dc917ce3c743c886630f55372674c861d1cbe37245fa8bd115c61d044d989fb13f224344808013169e37344388c911dd226846fc8b989b93004c5b18dc89d4b3a947e78ae315ca26cc5fa89fb0b622d740058c4f1a3e187474c86631ec62852747cb9d1cce39fc74a8e8f1dc6255c575874117ee28d452f85b102b62d744c28e79001618fc47d8b5513c22f7464e8ddd1bbe297468e8e1118921ecc7a88d69169e3e9c5fa8a5f1f3a27b45288e9512ae255473f8be713f627e458c878910e2324c6488f9313a622346548c81184e304c2f58bba9ea32f441c38f510e963a647748c8105ba13445d68df5104e1e847dbc29d19a928d651a8ae2979f3e9c7af8ae30e822bac4d98be71e3a0ccc5fa845f179e3edc61f87b716461f747948ee9156a34145528bf7069a3e8a7afcbe71e3a1e447d38bf514be261426849ed9f4e2fd45f389ed14be26147af8d27173a3c743c884d09ebf3e9c5fa89ed14be26144df8a27129a2f9c5288b431f3a245c7af8daf0402030c3c8859b10ce01e474c8bd11e3a366c6c08d850cc62e745e1895d12c2331c3fe8da11782062c4968e5d07422adc55d8e369ebf3e9c5fa89ed14be26144df8a271ebe37943c884070cc62cac7b68e989bcb3e9c5fa89ed14be26fc5138ae3122e37942fe8bd10e8226147af8be714a2124c6948f1d1b962e747038ef31af22fdc52d8f571eb23d4c0b0800b1656313c2038e9300f23a646f589371f023332693c9bf144e2b8c7478ee31a4e2fda6f2cfa717ea27b452f898515c626fc5138f5f17ce27ec4fc890d1a3a191c4808013179a2d546f28da316b229746478b2b17ee31144df8a271ebe3e9c5fa8be71ede3edc7798b2306e211245ce8b7d1dd1311620387911e3a2e747798dc9188a39044384b7d9e523c745528ab5066634124f6cfa717ea27b477489fb16fa299c5f38e491f4e1e445df4e4989263c745ce8e8f1dc62b0c5fb8e49164a0e6459b898315722e044338bbf93f613444c08a149c932b8c5728f5f15e22b2c4d38e491c8e2efc5aa8a311ea6314c50d823b1ee127b64fd8fa716fa299c7af8bf517ce27b44f38861158e3b746808bf7085a3b8c5d18d03173a2c8c54b8afd1e3a3ca41998aa51a092df64df8a271ebe3e9c5fa8be715c627ac4f386dd05a22df472289bf144e2b8c7d38bf51f6217f45e88b7d0dba2f9c4fd8ac71dd229f41298c991ebe3d5c7b34c9997ee3bcc5ce8f1d134237e45cc4a7d9f4e2fd45638ee914fa26fc5138ae31f6217f45e88b7d05a23d7c5f38a5113d6279c64c8fc7108a28c44cb8f3d173a381c7338d791ef61d3417b8d93180e360c7594e459c8a374c64c8fc7130a28c45df8bf71de62e7478e879109a13cf64df8a511e3a3cf40638dff1ef635e27d8cb7d137e289c16886dd1ebe3e9c5fa8be713f627ac4f3890d120206a45af8fb11ca62d5464c8fc71dd22b545188c3517ee3bcc5ce8f1d1d2e37e45cc4b7d8dba2b8c4df8a271ebe2b0c729874112022df251ac74114693a967ce8a511d4a3c0a51ac15b136616c473c4edd9ebe2b8c4308ac71a022efc2168edd1461323e5718ae5137e289c5788c8f1ea53e9e7d38a349e6322f45d34f9995c62b940ad8c5300162f744fd89f91e4a0af44388e151c2606e426b8f98968f2b8c0618b469d1f3a3c5284fcf94a23e747e78d791c06381c1118f30946b28d4571899911662ce464f8b951e82372c52f8b9d18d230540e9852b13622fdc77f8ef313663ebc5718f41173a26c45fb8eff1de61d0451a8a5f13663b8c5de8de712a23c5a6f3cac31bce3eac26b8c0a9f5f39fc2d88faf04823b045c149b19e822e7451a8a5f13623d045ce8a3514be2ce46e58f3f133219cc5de8f9d14a2248c5718ae51e822e747038a3514be29444d98f3b15c62b9459c8dcb18d230540e9852b1e822e747038a35177a305c4cc8333193e2e545288d271af2246462b8a5f1bce26cc4f589e7189e374c7498c9918123a6262bc00b18ae3ea461a8a331706312c59d4f3b9cfe16c45ae800b189e2f7468f8c231f1a18746bc8e9912323022491ca2712463bc46d289bf0c7e3a545a7897312a6255461d8bc114fe3cec69f8ecf0652260c7748fa5167d26c65e889b115c62b947a08b9d02b6314c0058c4f177236942fe898a9363289c4d88e7e9773327c5ca8b391b9631a460a81d30a562b8c572815b18a6002c5ee8e4f04822e0c5de899906661e4445e8bb91b923ba43db8a33153e2ad467184d1112626044c18bfa98970e8c4498c5093632b8c57289b10bfa312c1a684d71f3e314a490caa51c4d28d64c289990f22134262bcae31e0a3d4a7c9c3ed130a0e847038f9314a227ec4fc8c5703163ba46488d7912322e4451a49239e822e7456bca271dfe36946538bf6928722f46e44f5f937e26c4513493d927a3d7c4df8e0112863bc456b8b9d17ce3c743398923124232da7caca811f29250e5288ad7173a250c7bb8ad7173a29444a18bf10a56074c60a8a6b06fa2ea46fd89f31e553d7e56b8b9d14a2250c7af8a6b06fa2b5c5ce8a5112862fc429581d3144e3e1c60a89f317e6198c7764f8794a22b5c5ce894317e214ac7c381d29f6f3edc5714f2b97e6198c776ca5115ae2e744a18be71e3a1e444fd89f91ec6))) (q (ReplayFast.packedGroup 6 0x3952582cfa7163e0df45d48baf0a562fc45ce8e07184a31ec6b189ef19132724517891096db3e9c77a89ed163e0df45d48e871bf62fac5d7852b17e2380c5f3849316da37dc1688c89160a2ab41658df512b2301c4c186e305523a6c5408ab7197e25bc3218d16980f0b2c6fa81231a52301c1bb86e313023a6a644cc891d36260c78c8beb155a2a0455b8bbd1f06255c4aa8b811abe25bc4338fc49f073e9c7608b1f06fa2ea47438dfb13662ebc2958bf1173a381c5278f830f7631045ca8e2714062e0c54a8aa11efa188461f8b3299132cdc75a8a11080232246ff8a95154230dc5998bbd045a20bc7cd86511d8d25661658df5024634a44ac8c0706ee1b8c4c08e9a92b30b2c6fa8459155a260c37182a91d362a0455b896f12b22e0278ccfa717ce2ab458f837d17522ebc2958bf1173a124c7178efd1c5a2a3c5458a4f01fa05a407a8eb5166e260c37188671702256463b4b6d9f4e2c7c1be8ba9175e14ac5f88b9d1a522ca42cd88670a7237d46e2829d16da245c5278223015e3c625b6cfa71b8a2c7c1be8ba9175e14ac5f88b9d1a522db45278a4104462a3c5468e2d190603d44b68976922f0a2477e4c2b95663a6a743cfa716822dec7998d3693db3e9c58f837d17522ebc2958bf1173a253452789c3122227047038c2513da3a1c1658df516513a1e7d38b1f06fa2ea47438dfb136a2ebc2958bf1173a253452787bb138627046b586511ba2004c7038e27148e2a845018f8d166527b65178405185627b2594c4d113023a6a4f6cfa7163e0df45d48baf0a562fc45ce894d149e041c2028cb895ef3e9c4e489c71b613b5676a8ef49d373bd45f58c591c062e4a58fcbeb1a5230ba599cbb71c0a2d0c5998fcd1f0539867038d791aee398458f8e9a9407294c67ecd791f993ee649d8941149d25ae7d38bae9ac73c1c63d4a639722298c5c649ef938e27045cfcb9f1e0d3d2e7d38be51e9627ba6acc99718262f9a7becb1b0e823df2599cbb7166638144e489c7168634da527ce651f9a293c5e18dc39392271c69b4a6d9cca2c7c7e68a6c96372c6c63780791b860ddc37189811ab12c6e637812f1a521fbc6038b1b133601e42684df99bf231ec6b18fcd1f05358e5f88b95176e2e0c70880f917ba193c6234df99f4e2fc45ce8b431d2a38145ca8b8301f2311c764864e963704bc69487ef180e31bc3918df3163637e43dd89f51306357a58dc12f1a521fbc6038b1b12d6358a58dcc6f0e46370c4c18b1b1c5d358e6378723025e34a43f78c0713ea370c4c18d6293eb2a3c713496b825e254c69487ef180e370c55682fd06b239644b58ab71ab125ae6e181291b1a25ac6b14df99f4e04bc5f58d29185e0df45d48baf0a562fc45ce89910fde244c4a54b1b951e358a49acb1f1f9a3a8a489c94112253b161168af915de0af44874c5997d627dc5de49919f4e2fac6948c2f06fa2ea473b8c10963f27244e38b1e922739944894ed59c063b545de4eb594262fb45f34c05980a3ad45198991185d2e5e77a89f717262e5c5318e0298532c4c6144c5f8476317a708caeb1c2130366068c58929325247624e59926a3962541c9bb150526be4d78b1a977b30145de8df89c072ef429e4b6d85122db2652cacd19493b7e4d98ede9dd7027c7754f0f873a3c3a730ce611c06244a7e6cc111f993c967d38295057a2bbc21d89bf138e2724509874f04ee1f2c2fd85170c9e3c9467b8cf913ea2b147dc8afd19ea337416e82f5137a33f45018af71b620732783cf07168529264dc89bb14912fd65c6853d167e2ef252fcb331f062fc45db4b3392722fc45db8b32980b301477acfa71de9384e2ac8e129bff2a946444e039af224ec4a08e03137e37fa76ccae11db13e9e7d38bcb14bd3e9e52f8fa717ea27b459489171e7e2f9c74c8be70cc63e745138b9d1e3a1e443d54e999d321d545718ef1144e2e7478e86730f223c22513cfa717ea289c52f8b29122e369456b8eff00160c945aa8bf917ee377c3f68ebd08760e946a88f989d7b3af42408d511f422f427ceca5f1f4e2ca448b89ed17ea3e7452889eb13ce0b444d38971142226945ce8e671cfe3a542d88c2312ae191c4808ebd16be101c4cb8be90b36219c2668c071f763ba24d2cbe71e3a1e4407249a79366269c4d289eb13ce1f645b082530b622742571cae314a227a44f589e7011626cc74986471202004c0d48b5916be2d8c5aa8b1d1a462fa43d9810f038231247818f531471297e7d38bf514be2614594891713da3cfc5f38a51134e27ec5b58b750552198c1bb8e991bf22e645408975127a3e744b9895512ae36f4161836f144525d674a8b9d1e3a25d44988929145e08047b68b2a92eb0fb44ba8f95155e25925bacfa717ea297c4c289ed1652245c79f8f9d14a2269c4fd8b6b16ea2e7473f8e9512aa255c6fc8b9919d63e9c5fa89ed1bc23e745288b75173a3a544aa8a5f130a35142034ceb945e33ac5e88f630316307c4334ceb95c617f46754b759f4e2fd452f898517ce3c743c880e49bc3294449d89411bc22dd46ff8947173933ae6758b471de62fda6a2cb05144e253c49e8f9d0f22166c43385391bea34a46cc8d811b7e351450e895714472f141134ceb818633ac5a58a2296533e9c4fd8b29130237e45cc4b2996522f9c6a98b9d1e3a1e442684b2995c62ca44f68fa717ea) (q (ReplayFast.packedGroup 6 0x2da257accc915ea046c61b8f01155237cc3f98d04964f2c9c7d48ca318262fb45c1854306ee30dc4498a9f1d3626be4c08ab30dc632946714be9935e2fa263fcc7f1a0a32966f780789fa3083457a4cc99bb6374c0f086550aee26ba510cfa715ce23ec52e8dd7136e26e467a89bb0c7e35a40058bdd13ca391c58f837d17523a1c6fd8baf0a562fc45108fa71dea3a1c58f837d1752375c4db88fb14ba2b9c4dc8c8b19ea1c445d389bb1936002c6ea8beb194e301c5ca8e471bf630545d7852b1c062c346328cc90c7e35a40058c4f15ce27945668fd1194a35c41838aff1a3e0ae47184cc99726332455d898118de04a45928b1f06fa2f9c2498e570f062f1c2cb8d61166d332664a8e3b170a2e0c5858a4894432ccc5658d7114420e2c71882bd1992384e7e88a011c252aee58f837d17ce124c5598abb186e046c5e34dd79f4e2fac58f837d1752002c55e89ad177a26ac6eb8baf0a562fc45f38493159e284c243817f166e14fc411862116663e9c58f837d17522ebc2958ca7180e2e545c18c9518de01e463f4acf9f4e3bd45f58e03163e0df45d48e871bf627940058abd135a3f445c98bbd135618fc6538c07172a2b9c5d7852b17e22f9c6098bed142235bc5658acf1666282c5c18a9b13020ddc71f8e2a941723ec64d800b1bae08ec3108a0b1499329e7d38ed70c7e329a723cfa71a322c7c1be8ba91d0e37ec5f389c313823f3476489b51ba23b340058e471f4e2b0c58f837d17522ebc2958bf113c62ccc4df8c07172a34647e68ecd1d0e37ec60a8b9d1c0e264462a8d7895873bd47d38b1f06fa2ea45d7852b17e2278c5998d191f9a3b344df8c07172a270c4e08dd100263b24005874f0ac62e744a68a4f1d0e37ec4da8c151f72381c61289911a522e9c5618fa7138627045ec85c71d92002c6e889b517ce391c55f4ac395862f846bc8e5f1a363f4c7d48cab17e62c0c6068b830fde1ff447781831b3d2b0e4df8ae715863ea47444e4795862c9c72383991825278e7d38b1f06fa2ea468c8fcd1d9a270c4e08ec9001634ac7438dfb136a2bc45f38acb15ca314c61a8497182628444f14d199f4e2c7c1be8ba9175e14ac5f88d1916663b6432889ed138627046b549ed9f4e2c7c1be8ba91d0e2ebc2958bf11a322ccc4f68ba7173a30642fe8b051caa36dc77d8a4f124e330260ccfa7163e0df45d48e87175e14ac5f88d1916663b645c483dd17ba1d3c3288ed713da2e9c60a8b9d17ce124c60c8fa7163e0df45d48e871bf62ebc2958bf11a322ccc76c8b63002627b476f8ba698332c1472a8c191f4e395458f837d17523a1c6fd8baf0a562fc468c8b331db22e241ee89ed174e2db460a8be709263d1416587231bea316c6f48a4319da3e9c58f837d17523a1c6fd8baf0a562fc468c8b331db22e2472a8f450596316c60a89ed174e37d452187231bde37a45518a751dea0f745b68b1f06fa2ea46fd8c1517d6380c13c8caf1c122ef45c987cf15662fcc3318ef517d6380c68286e3164626046108b9294eb2f1c1498a751d5d33b661b8ced16da2c7c5f58a751d5e2c8c3ad8ce9194210c45de4ced978e09e42838cec98333a845758c19178e32cc65c8bf317b62c8c2ea8c37154a2ad471787231bde34125edcbeb17b62ef265cc70b1b6e395465c4db79f4e395458f837d17522ebc2958bf1173a19ac6db8efd149e249c78f4cb39dea395458f837d17523a1c6fd8beb13da2e9c60a8e03132234a424687f117e637dc3858dbf0a7217745218c0f196618526dfcfa71caa2c7c1be8ba9175e14ac5f88b9d1b7e371465e8efd124e293a704ca0f147a38224b7cfa7163e0df45d48baf0a562fc45ce8e071d4235e46e14d199636346276ccfa71d0e2c7c1be8ba913da2e9c6fd8baf0a562fc45ce8e07184a2db476c896f138627044a689bf1f9a2a644888d6b149e301c091872312022e546c88de9195a2e0c5178e55197e22f47e58d7895333e9c7e68b431c0a2e5458f837d17522ebc2958bf1173a253452787bb138627046b586511d82389c5c18aa11db22cca4b7cfa7163e0df45d48e871bf627b45d38b6d1db22ebc2958bf1173a25bc4e489c7129e370c76b8d2b149e2d0c4808e05195a2e545828b8315320d6476082cb08b23e9c77a8c5b124e39547438b1f06fa2ea44f68ba7155a37ec5f58baf0a562fc45ce8fb91c0e30947018be71322124c685870309f2303453f8a7714de31dc6a6897f13362e4c6588b3692df3e9c7438b1f06fa2ea44f68ba716da2ebc2958bf1173a3c1c4b788231d8e2e1c57585fd1d4231ec29a8ef51f4e2c7c1be8ba91d0e2fac5d7852b13da2e9c5b68ed9180e2e545c18ec10e4637a41658c5b1bea048c6c88bf1173a380c4fb88231d8e2e4c5c38aeb0bfa3a845828fcb149e249c685898109321b8a4b7cbeb177932fe5b68beb170e208c5de4cb195fe32c2603ce051d462d0c7e64e559f4e2c7c1be8ba9175e14ac5f88b9d080a25661ce8a4e995b117c2fe89b3195a135c5c34db19f4e2bdc58f837d17522ebc2958bf1173a31ec6b189ef138636c25b6cbeb02da2ef24f6cfa7163e0df45d48baf0a562fc45ce89ed16da2c144ac8a4f080a39541658c5b1df539562028efc92b327b45b68b05073a25641ce89271e3e395252bc4e918253c7e4688615155a34a47178e2d14ae3c7a4acc2cb18b6) (ReplayFast.packedGroup 6 0x3a6a65ac913129621e42c88cb51126173472c8e9b177a2acc72b8a791a0a2c540c588ff16463d2c7308ba71666305457588bd16da32845e3843116022b146778db307b9254e6428953133e330a540ca811d3526ee75a8d19130a30a458f837d175226ec4ee8da71d9a2e5449a49bb99fa3ad468c8985185226ec57c8b1f06fa2ea45d7852b17e22e747038c2513222c9c67e8eb51a3226146148e4d15f23ad46668aed1e9a33747db8c151e95333658f837d17522ebc2958bf116652c9e7838dd7164e337466f8b230dda33347a58fb9182a2e9c6068ca108d6321c6dd8cce974b264469480e31749333657c8dd7164e33745918eb51a32261458f837d17523a1c5d384bd190e01e46f58ccc964f001c5fc8b1f06fa2ea452c8b951ea6369a783cb1f06fa2ea45d7852b17e22cca4ddcb1f06fa2ea45748aed1b4e29525d2c07712953d365768b1f06fa2ea4327800717ba2fe452c8b951b4e2d6c1a68e209f6f34644c28b1f06fa2fac7018b230892141c3058df7178e328459a844701b637d47db4e4d97d63932737caef15f233740038bf9194530a607a8c289f4f3e9c7374b519f4e2d42630cfa718c139de7d38e769deb3d3477a4ecd9f4e3b326d3cfa71b4d3cce7d38f3292f33e9c4bc4ed79f4e3b5a764cfa71d91307660e8ef49ba33e9c6e84bb39f4e2eca6fbcdf71de92ebe7d38bae9ae73e9c6b949fd9f4e27f2695cfa71a552e4e5c98ef4957b3e9c55e4d6b9f4e35aa5f2cfa717c936ce5658db313762e9267ecd19130a3ad41bb8cfd0dc52a0e5ca8dc3180d33f603c8c6f1c5525be67e896e9f6b3ed45f34d71950635c2726c561177933463da8cd09c8f3e9c58f837d17522ebc2958bf11c8e2eda6ddcdbb009d389650885891c4936366c68ce311263962615cc2b1a09391e58d8aa11c5534667d38b1f06fa2ea468c8e471c9a3e9c2498be71e0e2cdc7238b2712de2c7c1be8ba9175e14ac5f88d991dea31645f58e0317c237dc5f38f071826124c59b8e47164e25bc58f837d17523a1c6fd8ae51bae3e3c61b8aab00f634146f789869b332ccc5bf8c6f130d39366d38ecd172a2a4e6e18ea298b33e9c77a8beb1c062f846fb849317ce3c1c59b8c13163e0df45d48e871bf630545d7852b17e231645998ae513063e3c549859b10ce39347d38ef509262fac5f38f07166e380c5f08df7163e0df45d48e871bf62ebc2958bf118b22ccc57289871bd226446cc8c0f1b36260c7238b2712de346460a8b9d1f7234a45c08b25015e293c74a894f1f7a31845f989b30c3a022c7068b931f4e038c5f58b1f06fa2ea45d7852b17e22e747038c25132239745de882316922e9c43486431e6a3032726ce4d17012a4e2498be71e0e2cdc4c184d09f1f3bd44f28beb1c062f9c2498a9715622adc61b8b9313ba283c5668eca9c1b283c0338a3d1c1a3e3a4c3c9871d35316677a8beb1c06124c5f38f07166e391c593896f16fe31bc62c8b93130f261c03c84d097c33e9c5f38f071826121c2498b371c8e2c9c4b78b1f06fa2ea47438dfb182a2ebc2958bf1074a2f845498beb17ce3c1c609848715ca30b40058bdd1d8e2ef25f0cb3317c22dfc4d982d118de387c03c800b189e3a4c5f9866313061b8a549ca931f4e2f9c7838493166e391c593896f163e0df45d48e87175e14ac5f88c6f1bde2dfc5998dd716da30dc5d38aab15620e8c6824a9380f22f9c7838493166e260c2684f079f4e3bd45f58b1f06fa2ea45d7852b17e2391c593896f1e0e2ccc5bf8c6f00f23ad47018c5917260ddc4c086e294f301ec5598d0496ff2a9c7154acd959a2dfa5f0cfa71c8e25bc68c8b1f06fa2ea47438dfb175e14ac5f88b9d1f72381c61289911a522c145f0894f149e29e45498c0c9e0f3a1c7238b2712de2fac7838bbd1dea2b945f58eb51c0627dc7638b9306ee260458f837d17522f9c2498dd702da30dc5d38aab15660e8c6528d049e0f3e9c5728acb163e0df45d48e871bf628447238b2712de279468c8baf0a562fc45ce8d290ca22f7476b800b1e0e31844d98d6f135a125c6968e21136e26ec50d8d34994b329437149dd97ce16842a18c129baf2fac4178bbc96ff18fc5bf8dd5936e26ec6b84b279f4e329c6038b95163e0df45d48baf0a562f9c2498b271dea3e9c5f58ca7180e2e5457389e51c8e3a1c60a8b1f06fa2ea45d7852b1c062f9c249800b0c7e23ec1928bdd1baa29746eb89a913ba39bc6d489b7137226ec6b88c8b19ea2a5c5918711174e319462c8bbd1726208c7638ee1140e30dc62f898117062a7c63f8b371d6a2c046438bc710ce1e0c72b4dd79f4e23ec52e800b1baa18fc6538c07172a2b9c4f28b1f06fa2ea47438dfb175e14ac5f88dd7136e26e44dd8c8b19ea1c445108abb1f4e28847438b1f06fa2ea46eb89b711f6297457389b9191633d43888b231376002c6ec8bdd0c7e2fac6538c07172a27946fd8baf0a562f9c2498acb1ae22a5c7e88bdd13ca384a7e8cbbd10463b1c7708a07186e317c5c18a9f1fa233245088c7f166d2aee5998c6515762b345078d71140a332255dcef5163e0df45d487111646002c6ec8ae71bf630545f58e0317ce124c5c98abb15ea3e9c58f837d17522fac5de800b1bb2313c31f89e51bf630545d7852b13b6277c6b88fd11a3e376c6e982cd01162fa268fcd1f141618745c18bf31536)))) (q (q (ReplayFast.packedGroup 6 0x112432e8eb09b0334644c28be7092636042e78b371b163ad45478d111d35362e68c8d811a52173c4c989911226225c6c58985166a16446fa829d09262f9c59b8e8701c6336c5798991122634a468c88971b16038c2e7899306ee261459a859b00f237ac6c78a8b151217cc63b870319753a1e68c8d81112e2c7c1be8ba9175e14ac5f88b9d1c0e3a1c60a8ba71406124c5f58be71a3236042e78b371a52264c4c88913112e362c2c88985166a37d41bb88791aca111c58f837d178e2ca45418eb5129e301c5ca8ba9175e14ac5f88f210fba27747268e6e9e4330dc4498aa9177a2e0c59984911e41363e6c78879129e2ca44898b1f06fa2ea45d7852b17e22e747038c251a3226444b4892d08123d2c6068a83180e0ac45ca81b702f2247448f88ef166632ec5c18ba50d5239a47308ccb1e61360668c8d811afe26145948913163e0df45d48baf0a562fc45ce8e07184a26446948be513262cd41bb859b1b1e366c74d8cc3174a272c4b4892f125a362c7a58c0d1cc2253c43c895d1506301c0db8b95179605e448f88ef16663bac5c18e69178a22f4735818b174d272e4898d291322330c4e58d19130a2f944c98b350b362e9474d849317ce2cdc5948b1f06fa2ea45d7852b17e22e7475a8a8f152a395c58a818b11fe3d2c7308a83182a2e9c5e38b010fba2b145828e9b1a3226142498be717ca2cdc75a8a8f1cae23fc58f837d1e9630545e3818b17522e9c5948a83175e14ac5f88b9d1a52264c59a859b1226330c5d28e611bea0a7403c8ded1b360ddc6c08d7f132221e466285911aca21f461b8d1313ba148c5b88eeb178a089a582cd8b129a2c141718ce702aa0be45a78b5519f6287c6514cc39a3226146948be513262cd46fa829d0a72124c5f38b371226264466185911b1624bc6418a8d1d692f9668c898517022adc74d4a559c9a375c5d38a5517ca2dca662ccc512c23352594cd1916520b2c6fa898509a12ca65948cfd1226264469489171a96362a594cbeb1c062ca46fb4913963e0df45d48baf0a562fc45ce893b12252ca667e8b1f06fa2ea45d7852b17e22e745f38d19132234a42498985165214e46fa8dc512422c6c58f837d17522ebc2958bf1155a27c45994921986e24846ff87bb13262ac46af856f1226362a556cb290a72371468c898519fa2ab45bb8a7f125a31dc67b8e551ac636fa67bcd19125a3a1c60a8dd7163e0df45d48cf7174e12f47d6896f14e6371a5bbcdd716ee2c7c1be8ba9175e14ac5f88b9d17ce124c65e89bb163e0df45d48cfd1a32261465e8b0d165214e46e28ec1175e14ac5f88b9d17ce265460989f517ce26546098e87182a2c7c1be8ba9175e14ac5f88b9d1f72375c5868b771d8233f47038d19132234a42b783d71b162f1c523865d1bf2280a4facb81151e27d47388b110f7629b44a688651a1a30a475149bb966e26ec5518db11cc1358e2788e2c92df2c7c1be8ba9175e14ac5f88b9d1c0e25ba7d6cdd716ee36c652b864f000e2f747088db099ef320467b49f1954227c265ec991163e0df45d48baf0a562fc45ce8e07184a3ee46068d191252395427c8cbd130a3eb265ec66b1979320658f837d17ce34642498a9715fa2be45e38b3707ae2e0267bcaed16ee112466e864f000e2f746d885fd1c2933f64338b2896ef2f9c14a822d1825295e5f58a57177924865f38493124230da52bc2bd17ce3b1452b8c469a1b219458f837d17522ebc2958d0d172a2e0c5bb8dd701f20a5458f837d17522ebc2958bf1173a33f462382bd1cc134367028b431b852dde14a843b073a21944a68b1316ee0af439c8b0515ee3b5c22d81551a1a33dc1668c809a1b18146864c29852a2c7c1be8ba9175e14ac5f88b9d172a2edc5c18dd701f230a43278bdd19fa358c7088ea098532c7c1be8ba9175e14ac5f88b9d188e0af47304cfd938e272455e864e9a97346469488970446352a63ccd1918f23a6a723caed1d8d26265748eca9c1f34644c28e0f10ce3a6c559c98915652a0e58f837d1752369c7668a8296ef2c7c1be8ba9175e35dc5bb8e051c8e30e275acbeb1d6a346458f837d17522ebc2958bf11c062f9c249898506ee33f461489bb186e1b8c03c8def15e637dc6158b191d6a124c5f389bb186e2bcc68c898506ee1b8c03c8def1bda219c2cd894b150226bc74d494b99fa2c7c1be8ba9175e14ac5f88b331d6a264468c898506ee124c5f389bb186e1b8c2cd8b1f06fa2ea45d7852b17e22e744898d29129621e45798c2916da37a44498e6d15ca2b845c74e6d929e2fac7018df7163e0df45d48baf0a56224c5de8c07172a369c5c18fb5092239b464b4c2b98562ccc58f837d1752363452c8d19130a3ad41bb86e310ce2c7c1be8ba9141a2e9c7434a599b4e2e5452c4a0d9f6a34645f58b1f06fa380c2098bc716021e945598b93141a2eec31f8f5295672acc688c18b1cad363660a8f4a950325cc5408d190b9a3a6c5598e571a0a363447f8a711a212e3e61c8b8e9bd32c6475a8d19130a1b8c03c8def1bda37a46fa8c5119c632146b28ab5072a258c4b08d211a212bce68c898517d63ad41bb849317ce26ec61b86e300f237bc433859b19fa2bcc58f837d17522ebc2958bf1173a26446948cb51a323ad42498be7137630dc4c283770dc601e46f78a811bea0a74433859b12e6225c4a98d8d1566) (q (ReplayFast.packedGroup 6 0x2e7475f893f17ce30bc7b08c970c7e253476b8e9e95bf2e7456f8ae514ca32546464bb197ce253474f893f17622a945d4837d185e2ac460289c9171a265478a8c751e4a35ea5c6c94d1d3e27243278aa517520df45d8893f185e2ac46028b8d17ce2fd45518d7b1d8a2e4278ac8651e292a8e551886514752a966a48c24976330945d88aa510ca35ec4ab8be7129a3a7c612893f185e2e347038b9d17e214ac5d98b13132e31d46ff8949080208b47cd84c11d8a2e42589cc171626380c59d8ec3122a2bdc00389831f1235746028a971f0a0af45eb4bb186fa2ea47038b9d17e22ebc2954d49975e14ac5f88b9d1c0d2f5e07c8bd6954b2f9c4a68e9f184a24fc7a28e2f1c5a35ec55280f51a920df45d48e07173a2fc44b5852a9a9330bc6028c17167627247924be7927e2f9c6a4837d171a2ec41118a8e9a9330947038b9d17e214ac5d48bae951f38bc7168a8f151a03d470180af1a9225b46ae4be7984a2f9c75f8bf10a562ebc5d4837d1762253474f8f65129a3a7c6538d7b155629c403b807b19b13d966028ae913923d925f3cb9d1c0d393e57288231c9d2cfe59f8b9c972b2e547024b3f967e2fc2494c481074a35d2789cafb1599310e5398aab0746310a5f5c52b17e22e72772c6e11dc9245675f8ec114c92d0648a8b4094f729ec5f5495f92be2faa69bcd371e25346e68d89289c572f9c71549a39a36268a650cbe71c553b0669b8ec0982b328460a4f899f122faa741ce8317d533865bd8ce09f832f9c7e04b439a362d0c7844edb9db62faa64acbe719293c6e78d8bea9e6f3cdc5f54ec39a6e3b0a77ecd371df93b9668d8ee49e1f3c3c5f54f459a6e3d1278acf1517d53ab65f38eac9a9335245f54bc7978e3052754cea917d528ee69b8a3a9bf737ec5a04bf397e630525d3cba71681310e4d58c429aaf355c5f54d5d9aba2faa71dcbe71c7538be69b8e2e9c5b34dc7164d0b9a36342a683c9ab1a0d34165498d049c4f34dc7134c519526314266cc9ab19b1334e5498cd29e673ccc6674cd196860392509cb4309a132de68d8cb692932d0c4b884d09ccb39944a44ab197d62cbc6ff8ab11425305660a8b409c073344701492b9a3624ac3458cc09ccb24fc4a28e64922b2fac48a8dfa99af335c5f54cd1982e284c59d4f6580163d940ad8cd11a752b264e189c11ad5293637f8a4c936f26dc56489c31ad52a4e1998bea96871e445f54f33818e2faa69bc8b317d52dee2f68bea97cf04bc5f549ab840a2faa68dc67317d52af64db89b919e52566764800b1f513d962d08eca96b72f745ad4a7b94f624947b24ae795ce325a55aca9f0d5e2ad24afc7910ce63c22789caa51e26257c4ac4ce7989e26dc6734c4f989e2af44d4c9a91356346a6ffcbeb1166305c5198dff16752cfe5d7852a9427284c59f4ad995b22f9a5f7cbef17cd33462a18e20942f2b7c50b4ab5956a3342789caa51c5d2ac62b78ab11e2534ce5658d32987f117c61f4b4196822dec7998d369c17019c705495f92be38ba577caef023633724afc95f1c4d38167028b431f9a2a4a5ffc23b17fd27fe4ff8acc925324a461d4a4797d622cc5234f4f972a2fac0978bf11e9d27264e489c7157926b64d689a91add2ef65728b5b069a3882531ca6317793b1e5728ecb168a3b1a5f5cbeb10ce34644c284d097d72fac7018d811bee2ca47da8d19130a2c7c1be8ba9175e14ac5f88b9d17ce34a42498b4f186e2ba4609899306ee1b8c03c8c6f1bd629545bf8d111e9639845d38e4d14ad29566f5849317d62f9c6098d2913262d3c61b8e031b0237dc5948fb51d2229526f5cd19130a34a45f58c1313260ddc37180791bd631bc2498be7166e2d3c61b8e031b0237dc5948fb512262c7c1be8ba9175e14ac5f88b9d1c0e30944c88d59152a3c1c63c8dd69827304c55b8e9a98272fac5f389951826124c5a78c371c0636046fb8b291f6a34644c28b1f06fa2e0459283d71d36395c0c58f4b1d6230544c48c8115d23ed447d8b5517561fb45eb8a2b19f12d3e68c898509a22fac7018d811bee2ca47da8d19130a2f9c6948493169e2fac7018d811bee2ca458f837d17522ebc2958bf117ce34a42498eb5164a2f9c68c899515620f5c609898d1bde2fac7018d811bee2c7c1be8ba91a322aac6b38d8d178e0dc40f28979174e2acc74d4def931a2fac5f389951826346455880791bde2ca458f837d17522ebc2958bf119c6341459685b51d362ef45598f4b166630545d3817f090e208c5728ca116da10c469c8c2c9d6b2cdc4c98eb51c1e2aa45998fb51ea6002c5ee8d8a969f2d3c59b89931d6a383c4de8f5300162f746c549bd963e0df45d48baf0a562fc45548b32969f2ac45c04d8b963e0df45d48beb177a208c5ad8d8a9acf2c7c1be8ba9175e14ac5f88b3317d6380c6c08df716523ed468c89851ea618fc5aa8d67169e1fb467c81db137a3a6c58f837d1cae2c545d18fc91e9534e65fc8d38931b2ac44c680791bde31bc2cd8d9d15523f046718d050b6a38ca594cb291505375e71d817918192a5668c8eb5152a2be458f837d17522ebc2958bf1173a375c52b8cdd0cba3d2c7308c151ef62f1a6accd591d6a2a546884a5594aa356475a8a9515f22c7c1be8ba919ba11245d38f4a9d23001c5fc8e909a23001c5fc8c969b172e9c7a54a55963e0df45d48a549d63) (ReplayFast.packedGroup 6 0x305c76a4ba7974e2e4c5d88baf0a562fc45ce8dfb15ca257c4f789b31556257c4f78ae51722208c5e68c2d1886336452780771de92f367038741179a3122555ce771556381c3a08bcd1f1a38646b98900955730b45d7852b15560e8c6288d05165a2a446838b070646317c5c149ad935a35b46b58a1b157a1f747254e6593de39946fd8e07129e3a8270acb9117252d5e5ad8baf16e630e45ab8b5b175e2dcc61c8e151bf6008c507852b17e22e7473289e515ca2b2c6168ed713ee2e4276bced715f2250c45e865106622f745c489291c4a26b46b68a3d18361d3c6fb8d3d1ad62b4c5cb8a25145226e455e8d0f118e30545c14b57974e37ec5078bb1175e14ac5f88b9d13ca2b94616895f13de26cc5ab8e0715560e8c6828a91152e2b347d48c2d1886336452780771de93ea673b8d0706463ea45c14b5795ca2b2c3a08b57179a3e324a7c94f1346293a70acdfb0b12008c5078ae508be26cc2fe8e150ca22d7c6b489291c4a28f4718865496b72ebc5b98c3916b62e9c6fd89e515ca2b2c50b865117ba002c7658e21092e35d45088d6f13662d0c4f74a17942e2ec45d7852b15ca325c5cf8ee7142e2ebc2958ae5192e2e7c6fd89e5168631ec4d98f5314fe25c45094a7f94fe2ebc2958bf1173a2b2c616800b0c7e23ec6238de3135a35b464d8dd11046125c54b8a4918922e0c7038a9f14e6310c1d18d07149e334c2ca89731aad3b9e73b8b4318f63d4c773897114253b9e5d7852b17e22e744f28ae5159630b431f8325188e35b44118ad318923b9c7038a9f11de0e8c1918d07150a29c46708a4e99b329cc66c4a17975e14ac50b8b83185a2b944f28e8113fe3d4a740ca9f1bf6283c5728c9713ca2b2c7408d6d147a2a5c5cb84131a093a0657286510c7e3a0250bc9e515ca285c4ff8bfe96b72ebc5b98c3915ca325c2958bf1173a39945ad8dfb15ca008c7638dfb0ca22f745c48e2500163b2c69e4ec79c2a250c2fe8ea096b72d6c5c18b93175e2dcc61c8ae5192e37ec4f28acb185a2e440b688231c9e3b1c3288bdd16c635d43a7800b142238844d68d6d1f4e34bc51f8b0115f226e45848b97117a33cc60e88c7182b30545498ab496b7285c1208b5b001526164c28a1299b32aac1d18cd8985b30b47548e2e985b30b45ca4e2f975e30b45b98c39176e14ac7608e2f175e2dcc61c8aed131e2ebc2958bf1173a375477e8e2d149e20a44938d0a931f263c4f74e2f97e22e745c18ae1131e27bc6ea8efd1c5e38b452780fd01ea249c7878bef13363c6a4d4cc490e822f365ee8b63179a1d3c00989a8931f3b045d7852b17e22e0c5ce82411e8a381c624874117ba2d8c5e6874f002626a2695c985142526a64d4898f1a5527be5d88baf0a5631ec5cf89ef191130b66168e7b127e2ea46e14c2d985a28cc4c08a12985b30b47828ed51302284a616cc2d17623f047418cb715d22a9c7034e83974e3a0c5048e769f8332dc5d88fc115ce2e9c76d8a091ced2b9e65b8ae9154e381a574cae915ce0b8c2ea800b11f629746734fc1975e14ac57489e51bf63f045538e0715ce002c47d8f1319362eac5c98b85170638ec5c88b0b0dfe29345248d0915a6313c0dc890e954f2a9c6504cb797622ebc2958ae9192e2e7c63d8e3b02f21a7c73b8925196d2ea65d48b3f1d2938167a78e0492d72ea44b54c1594c63052766cba91d992e565d48da717293b9e7738b94972f2e5c5e34dfb975237ea4a0c94118b92ebe5d48bae9cf72ea473d4ba797522e9a73bce77128230325c1cb8317292e165c28b94976f2ea47028baf0a562fc45db4b3b972e0ddc3318b3b17e628946d64c2d985a297c2d0854315b1297e5198981142530b66168ba9175e14ac5748c9714be29ec4be882f1c8e3d4a4beca7b12fa27f47a94c2d946626045094ed79dae056c31f8c2c9f4f2ea42fe8dfb1f4e10445a84e4792fa311a4fec00b17ba391c4fe4a7b94f62b1441788e117222e4a53dca7b105e23846b84a7b97622ba453d8bf91ea62ea44a08e77174e002c31f88fb17ba2eac7238e111c0e2d0460689b714c62bec66e8cdf16461bb4799846b182926de5c88b929ae32e445c94bf994f62ba42fe8e1517ba002c7a94a7b9752250473b8ae917fe37ec5658bb1175e14ac64b8eef173e279463d8a7b15d22ffc4f28bf9000e3d4c565800b0c7e2f74723894313fa337457d8507136e35c253dcba714f6346c6064c4793fa002a703cba9175e14ac6238e0694f72e5c53d8f3719ae2f1c57e8a52958b2b1457489e517ba3b44723834d1c423c4c4fe4ac580163d4a789ca0f1e252bf657e8ac515de35c42604af997522ebc2958ea1188f2fc45ce4cdd99ba311c57c8afb1aea13a44fe4edb9db62a347154a3394663b5277aced51ec23bd2750cba9172e2ebc2958b9f18c23a824a0cba9128139de73b8ba997522e5e1be8a6394c62e5c4c08a129e8b291c5368f449bab10141ce8a4e992f3b5c31f8c969adb2b244d68dd51ad936b625987cf1b592fe65fc8b89177929b64328a4e96e72dcc5ca494192822ebc295494192822fc45ce4941928224ec5364bb19762380273bce771821317e1208c5e947b28f47054e079c0e280c6bc8d771272370c5e14a0982f238ea70cce15141238624ffca0113fd2ec66128bb106fa2ea46a44bb1984a381c5d88b9d1d7e2b7c6128e071762))) (q (ReplayFast.packedGroup 3 0x284461a8d3a98a730b45728ec90016125c629494d929a30b24e0c9c118592bc65788c2c9387270c616cc2d1a6e2aa46504d37976e34dc76089849a6f261469b89ee9d832ebc2958ec117062fc45708241173a3d144d48e069a6f30b45d7852b1a6e2fc45ce4985930a26045094985976e26145d78b7318722d6c5ab8ba716ae2e4c6fd8baf16e630e45728bb1136617f45c88823187d2ec65ab8b5b17622ebc2958bf1173a2dcc61c89e515ca2b2c6168b2f13de39dc5d7852b17e22e744928e151c9e19444948c1d12563b945274e779cee399465388bd1c2a05b44118e4f0ca20cc45ee8b890e9e26b44b88cd11676) (q (ReplayFast.packedGroup 2 0x2eba616cc2d15921944764874f0ac62bac624874104823a2a4e1c9c3129a24444e08baf1f9a101477e4baf975e2fac52749c1938225ac4a0852b1dde30927e6cc2d175e14ac7e68af1161a25647024af1976e3f346958af09f9b30b47668fcc95e327044e18af1185a37ec4da8ec9001637445728c531a66) (ReplayFast.packedGroup 1 0x5508fcd1c4e3f344e180931d592a864e18aa11f99270e4e18bb71f9a30b47038a47129a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180050000004100060540000100040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180050000004100060540000100040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have b40 : plus l z d 40 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 40 = true ↔ _s 39 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b52 : plus l z d 52 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 52 = true ↔ _s 51 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j21.mp) (eq.mp a))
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  exact peel_all [8,34,47,48,58,66,80,102,104,106,113,114,128,134,160,162,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b40,b51,b52,b53,b56,b57,b64,b67,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
